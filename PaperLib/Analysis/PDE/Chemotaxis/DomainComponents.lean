/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz

import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.Gluing

/-!
# Connected-Component Decomposition and Chemotaxis Gluing on Smooth Bounded Domains

This module decomposes any nonempty smooth bounded Euclidean domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) into
finitely many pairwise closure-disjoint smooth connected components `Comp i` (`i : Fin m`,
`0 < m`) separated by pairwise disjoint open neighborhoods `N i`, establishes restriction and
finite-cover gluing estimates for weak `W^{1,p}` extended norms, and reduces local classical
well-posedness and maximal continuation for quasilinear parabolic chemotaxis systems from general
smooth bounded domains to smooth connected domains.

## Main definitions

* `PaperLib.Analysis.PDE.MemDomainW1p`: weak first-order Sobolev membership on a Euclidean subset.
* `PaperLib.Analysis.PDE.domainW1pENorm`: extended weak `W^{1,p}` norm in `ℝ≥0∞`.
* `PaperLib.Analysis.PDE.IsChemotaxisClassicalSol`: classical `C⁰ × C^{2,1}` solution predicate for
  coupled quasilinear parabolic chemotaxis systems under homogeneous Neumann boundary conditions.
* `PaperLib.Analysis.PDE.domainBlowupNorm`: combined `L^∞(Ω) × W^{1,q}(Ω)` continuation norm.

## Main results

* `PaperLib.Analysis.PDE.domainW1pENorm_mono`,
  `PaperLib.Analysis.PDE.domainBlowupNorm_mono`,
  `PaperLib.Analysis.PDE.domainW1pENorm_le_sum_of_disjoint_iUnion`: monotonicity under open-set
  inclusion and finite-union subadditivity for `domainW1pENorm` and `domainBlowupNorm`.
* `PaperLib.Analysis.PDE.exists_finite_smoothConnectedComponents`: finite decomposition of any
  nonempty `IsSmoothBoundedDomain` (`n ≥ 2`) into pairwise closure-disjoint
  `IsSmoothConnectedDomain` components with pairwise disjoint open neighborhoods and local inward
  normal equivalence.
* `PaperLib.Analysis.PDE.chemotaxis_wellposedness_of_connected`: reduction of Horstmann–Winkler
  local classical well-posedness, chemical positivity, `W^{1,q}` bounds, blow-up alternative, and
  uniqueness from smooth connected domains to arbitrary nonempty smooth bounded domains.

## References

* M. E. Taylor, *Partial Differential Equations I. Basic Theory*, 2nd ed., Applied Mathematical
  Sciences 115, Springer, New York, 2011.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, Berlin, 2003.

## Tags

smooth domain, connected components, Sobolev gluing, chemotaxis, Neumann boundary condition
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace NNReal

/-! ### Weak `W^{1,p}` norm, classical chemotaxis predicate, and restriction/gluing bounds -/

section DomainPredicates

variable {n : ℕ}

/-- Weak first-order Sobolev membership `f ∈ W^{1,p}(Ω)` (`1 ≤ p ≤ ∞`) on a subset
`Ω ⊆ EuclideanSpace ℝ (Fin n)`: `f ∈ L^p(Ω)` admits a weak gradient `g ∈ L^p(Ω)` on `interior Ω`. -/
@[expose] def MemDomainW1p (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      MemLp g p (volume.restrict Ω) ∧
      TauCeti.HasWeakFDerivOn volume ⟨interior Ω, isOpen_interior⟩ f
        (fun x ↦ innerSL ℝ (g x))

/-- Extended weak `W^{1,p}(Ω)` norm `‖f‖_{L^p(Ω)} + ‖∇_w f‖_{L^p(Ω)}` in `ℝ≥0∞`, equal to `⊤`
outside `MemDomainW1p Ω p f`. -/
def domainW1pENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  @dite ℝ≥0∞ (MemDomainW1p Ω p f) (Classical.propDecidable _)
    (fun h ↦ eLpNorm f p (volume.restrict Ω) + eLpNorm h.2.2.choose p (volume.restrict Ω))
    (fun _ ↦ ⊤)

/-- Classical `C^0(closure Ω × [0, T)) ∩ C^{2,1}(closure Ω × (0, T))` solution of the coupled
parabolic chemotaxis system under homogeneous Neumann boundary conditions. -/
@[expose] def IsChemotaxisClassicalSol (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d₁ d₂ α : ℝ) (Φ : ℝ → ℝ) (f g : ℝ → ℝ → ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
    (∀ x ∈ closure Ω, u x 0 = u₀ x) ∧
    (∀ x ∈ closure Ω, v x 0 = v₀ x) ∧
    (∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, 0 ≤ u x t) ∧
    (∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, 0 < v x t) ∧
    ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
    ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Ico 0 T) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧ ContDiffAt ℝ 2 (fun y ↦ v y t) x) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun x ↦ u x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun x ↦ v x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Laplacian.laplacian (fun x ↦ u x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Laplacian.laplacian (fun x ↦ v x p.2) p.1)
      (closure Ω ×ˢ Ioo 0 T) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (u x)
      (d₁ * Laplacian.laplacian (fun y ↦ u y t) x -
        TauCeti.PDE.divVec (fun y ↦ (u y t * Φ (v y t)) • gradient (fun z ↦ v z t) y) x +
        f (u x t) (v x t)) t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, HasDerivAt (v x)
      (d₂ * Laplacian.laplacian (fun y ↦ v y t) x - α * v x t + g (u x t) (v x t)) t) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, ∀ ν : EuclideanSpace ℝ (Fin n),
      TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun y ↦ u y t) x) ν = 0 ∧
        inner ℝ (gradient (fun y ↦ v y t) x) ν = 0)

/-- Combined spatial `L^∞(Ω) × W^{1,q}(Ω)` continuation norm at time `t`. -/
@[expose] def domainBlowupNorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (q : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω) +
    domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t)

private lemma hasWeakFDerivOn_open_iff_int {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} :
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D ↔
      TauCeti.HasWeakFDerivOn volume ⟨interior Ω, isOpen_interior⟩ f D := by
  have heq : (⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin n))) = ⟨interior Ω, isOpen_interior⟩ :=
    Opens.ext hΩ.interior_eq.symm
  rw [heq]

/-- Outside `MemDomainW1p Ω p f`, `domainW1pENorm Ω p f = ⊤`. -/
theorem domainW1pENorm_of_not_mem {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : ¬ MemDomainW1p Ω p f) :
    domainW1pENorm Ω p f = ⊤ := by
  unfold domainW1pENorm
  split_ifs
  rfl

/-- `domainW1pENorm Ω p f < ⊤` if and only if `MemDomainW1p Ω p f`. -/
@[simp]
theorem domainW1pENorm_lt_top_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    domainW1pENorm Ω p f < ⊤ ↔ MemDomainW1p Ω p f := by
  constructor
  · intro hlt
    by_contra hnot
    rw [domainW1pENorm_of_not_mem hnot] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hmem
    unfold domainW1pENorm
    split_ifs
    exact ENNReal.add_lt_top.mpr ⟨hmem.2.1.eLpNorm_lt_top, hmem.2.2.choose_spec.1.eLpNorm_lt_top⟩

/-- On an open set `Ω`, any weak gradient `g ∈ L^p(Ω)` of `f ∈ L^p(Ω)` evaluates
`domainW1pENorm Ω p f = ‖f‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)}`. -/
theorem domainW1pENorm_eq_of_hasWeakFDerivOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f (fun x ↦ innerSL ℝ (g x))) :
    domainW1pENorm Ω p f =
      eLpNorm f p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω) := by
  have hmem : MemDomainW1p Ω p f :=
    ⟨hp, hf, g, hg, (hasWeakFDerivOn_open_iff_int hΩ).mp hweak⟩
  unfold domainW1pENorm
  split_ifs
  congr 1
  have hweak_ch : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f
      (fun x ↦ innerSL ℝ (hmem.2.2.choose x)) :=
    (hasWeakFDerivOn_open_iff_int hΩ).mpr hmem.2.2.choose_spec.2
  refine eLpNorm_congr_ae ?_
  filter_upwards [hweak_ch.ae_eq hweak] with x hx
  exact innerSL_inj.mp hx

/-- On an open set `Ω`, `MemDomainW1p Ω p f` is equivalent to representation by an element of
`TauCeti.W1p volume ⟨Ω, hΩ⟩ p`. -/
theorem memDomainW1p_iff_exists_w1p {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemDomainW1p Ω p f ↔
      ∃ V : TauCeti.W1p volume ⟨Ω, hΩ⟩ p,
        (TauCeti.W1p.value V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f := by
  constructor
  · rintro ⟨_, hf, g, hg, hweak⟩
    have hweak' : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f (fun x ↦ innerSL ℝ (g x)) :=
      (hasWeakFDerivOn_open_iff_int hΩ).mpr hweak
    have hD : MemLp (fun x ↦ innerSL ℝ (g x)) p (volume.restrict (⟨Ω, hΩ⟩ : Opens _)) := by
      refine hg.of_le ((innerSL ℝ).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [innerSL_apply_norm]
    obtain ⟨V, hV_val, _⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf hD hweak'
    exact ⟨V, hV_val⟩
  · rintro ⟨V, hV⟩
    refine ⟨Fact.out, (Lp.memLp (TauCeti.W1p.value V)).ae_eq hV,
      TauCeti.W1p.gradient V, Lp.memLp (TauCeti.W1p.gradient V), ?_⟩
    exact (hasWeakFDerivOn_open_iff_int hΩ).mp ((TauCeti.W1p.hasWeakFDerivOn V).congr_ae hV)

/-- Congruence of `domainW1pENorm` on an open set under a.e. equality. -/
theorem domainW1pENorm_congr_ae {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f₁ =ᵐ[volume.restrict Ω] f₂) :
    domainW1pENorm Ω p f₁ = domainW1pENorm Ω p f₂ := by
  by_cases hm₁ : MemDomainW1p Ω p f₁
  · rcases hm₁ with ⟨hp, hf₁, g, hg, hweak₁⟩
    have hweak₁' : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f₁ (fun x ↦ innerSL ℝ (g x)) :=
      (hasWeakFDerivOn_open_iff_int hΩ).mpr hweak₁
    have hweak₂' : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f₂ (fun x ↦ innerSL ℝ (g x)) :=
      hweak₁'.congr_ae h
    rw [domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp hf₁ hg hweak₁',
      domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp (hf₁.ae_eq h) hg hweak₂',
      eLpNorm_congr_ae h]
  · have hm₂ : ¬ MemDomainW1p Ω p f₂ := by
      rintro ⟨hp, hf₂, g, hg, hweak₂⟩
      have hweak₂' := (hasWeakFDerivOn_open_iff_int hΩ).mpr hweak₂
      exact hm₁ ⟨hp, hf₂.ae_eq h.symm, g, hg,
        (hasWeakFDerivOn_open_iff_int hΩ).mp (hweak₂'.congr_ae h.symm)⟩
    rw [domainW1pENorm_of_not_mem hm₁, domainW1pENorm_of_not_mem hm₂]

/-- Restriction of `MemDomainW1p` to an open subset `U ⊆ Ω`. -/
theorem memDomainW1p_mono {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hsub : U ⊆ Ω) {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemDomainW1p Ω p f) :
    MemDomainW1p U p f := by
  rcases hf with ⟨hp, hflp, g, hglp, hweak⟩
  have hweakΩ : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f (fun x ↦ innerSL ℝ (g x)) :=
    (hasWeakFDerivOn_open_iff_int hΩ).mpr hweak
  have hle : (⟨U, hU⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≤ ⟨Ω, hΩ⟩ := hsub
  exact ⟨hp, hflp.mono_measure (Measure.restrict_mono hsub le_rfl), g,
    hglp.mono_measure (Measure.restrict_mono hsub le_rfl),
    (hasWeakFDerivOn_open_iff_int hU).mp (hweakΩ.mono hle)⟩

/-- Monotonicity of `domainW1pENorm` under inclusion of open sets `U ⊆ Ω`. -/
theorem domainW1pENorm_mono {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hsub : U ⊆ Ω) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domainW1pENorm U p f ≤ domainW1pENorm Ω p f := by
  by_cases hmem : MemDomainW1p Ω p f
  · rcases hmem with ⟨hp, hflp, g, hglp, hweak⟩
    have hweakΩ : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f (fun x ↦ innerSL ℝ (g x)) :=
      (hasWeakFDerivOn_open_iff_int hΩ).mpr hweak
    have hle : (⟨U, hU⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≤ ⟨Ω, hΩ⟩ := hsub
    rw [domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp hflp hglp hweakΩ,
      domainW1pENorm_eq_of_hasWeakFDerivOn hU hp
        (hflp.mono_measure (Measure.restrict_mono hsub le_rfl))
        (hglp.mono_measure (Measure.restrict_mono hsub le_rfl))
        (hweakΩ.mono hle)]
    exact add_le_add (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl))
      (eLpNorm_mono_measure g (Measure.restrict_mono hsub le_rfl))
  · rw [domainW1pENorm_of_not_mem hmem]
    exact le_top

/-- Monotonicity of `domainBlowupNorm` under inclusion of open sets `U ⊆ Ω`. -/
theorem domainBlowupNorm_mono {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hsub : U ⊆ Ω) (q : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    domainBlowupNorm U q u v t ≤ domainBlowupNorm Ω q u v t :=
  add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
    (domainW1pENorm_mono hU hΩ hsub (ENNReal.ofReal q) (fun x ↦ v x t))

private lemma eLpNorm_iUnion_le_sum {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {Comp : ι → Set (EuclideanSpace ℝ (Fin n))} (hComp : ∀ i, MeasurableSet (Comp i))
    (hsub : ∀ i, Comp i ⊆ Ω) (hcovers : Ω ⊆ ⋃ i, Comp i)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : EuclideanSpace ℝ (Fin n) → F}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    eLpNorm g p (volume.restrict Ω) ≤
      ∑ i : ι, eLpNorm g p (volume.restrict (Comp i)) := by
  classical
  let f_ind : ι → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ (Comp i).indicator (fun y ↦ ‖g y‖)
  have hdom : ∀ᵐ x ∂volume.restrict Ω,
      ‖g x‖ ≤ ‖(∑ i : ι, f_ind i) x‖ := by
    filter_upwards [ae_restrict_mem hΩ] with x hxΩ
    rw [Finset.sum_apply]
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcovers hxΩ)
    have hsum_nn : 0 ≤ ∑ i : ι, f_ind i x :=
      Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
    rw [Real.norm_of_nonneg hsum_nn]
    calc ‖g x‖ = f_ind i₀ x := (indicator_of_mem hi₀ (fun y ↦ ‖g y‖)).symm
      _ ≤ ∑ i : ι, f_ind i x :=
          Finset.single_le_sum (fun i _ ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
            (Finset.mem_univ i₀)
  calc eLpNorm g p (volume.restrict Ω)
      ≤ eLpNorm (∑ i : ι, f_ind i) p (volume.restrict Ω) := eLpNorm_mono_ae hg hdom
    _ ≤ ∑ i : ι, eLpNorm (f_ind i) p (volume.restrict Ω) := eLpNorm_sum_le hp
    _ = ∑ i : ι, eLpNorm g p (volume.restrict (Comp i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [f_ind]
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (hComp i).nullMeasurableSet,
          Measure.restrict_restrict (hComp i), inter_eq_left.mpr (hsub i),
          eLpNorm_norm g (hg.mono_set (hsub i))]

/-- Finite-cover subadditivity of `domainW1pENorm`: if open sets `Comp i` (`i : ι`, finite) cover
an open set `Ω = ⋃ i, Comp i`, then `domainW1pENorm Ω p f ≤ ∑ i, domainW1pENorm (Comp i) p f`. -/
theorem domainW1pENorm_le_sum_of_disjoint_iUnion {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Comp : ι → Set (EuclideanSpace ℝ (Fin n))} (hComp : ∀ i, IsOpen (Comp i))
    (hUnion : Ω = ⋃ i, Comp i) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domainW1pENorm Ω p f ≤ ∑ i : ι, domainW1pENorm (Comp i) p f := by
  classical
  have : Fact (1 ≤ p) := ⟨hp⟩
  by_cases hall : ∀ i : ι, MemDomainW1p (Comp i) p f
  · have hsub : ∀ i, Comp i ⊆ Ω := fun i x hx ↦ hUnion ▸ mem_iUnion.mpr ⟨i, hx⟩
    let V : ι → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦ ⟨Comp i, hComp i⟩
    let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
    have hle : ∀ i, V i ≤ Ωo := hsub
    have hcov : Ωo ≤ ⨆ i, V i := by
      intro x hx
      rw [Opens.mem_iSup]
      exact mem_iUnion.mp (hUnion ▸ hx)
    choose w hw using fun i ↦ (memDomainW1p_iff_exists_w1p (hComp i) p).mp (hall i)
    obtain ⟨v, hv_val, hv_res, -⟩ := TauCeti.W1p.exists_glue hle hcov w hw
    have hgrad_i : ∀ i : ι,
        (TauCeti.W1p.gradient v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[volume.restrict (Comp i)] TauCeti.W1p.gradient (w i) := fun i ↦ by
      have h1 := TauCeti.W1p.gradient_restrictL_ae (hle i) v
      rw [hv_res i] at h1
      exact h1.symm
    have hv_val_symm : f =ᵐ[volume.restrict Ω] (TauCeti.W1p.value v : _ → ℝ) := hv_val.symm
    have hnorm_Ω : domainW1pENorm Ω p f =
        eLpNorm (TauCeti.W1p.value v) p (volume.restrict Ω) +
          eLpNorm (TauCeti.W1p.gradient v) p (volume.restrict Ω) := by
      rw [domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp
          ((Lp.memLp (TauCeti.W1p.value v)).ae_eq hv_val)
          (Lp.memLp (TauCeti.W1p.gradient v))
          ((TauCeti.W1p.hasWeakFDerivOn v).congr_ae hv_val),
        eLpNorm_congr_ae hv_val_symm]
    have hnorm_i : ∀ i : ι, domainW1pENorm (Comp i) p f =
        eLpNorm (TauCeti.W1p.value v) p (volume.restrict (Comp i)) +
          eLpNorm (TauCeti.W1p.gradient v) p (volume.restrict (Comp i)) := fun i ↦ by
      have hval_i : (TauCeti.W1p.value v : _ → ℝ) =ᵐ[volume.restrict (Comp i)] f :=
        ae_restrict_of_ae_restrict_of_subset (hsub i) hv_val
      rw [domainW1pENorm_eq_of_hasWeakFDerivOn (hComp i) hp
          ((Lp.memLp (TauCeti.W1p.value (w i))).ae_eq (hw i))
          (Lp.memLp (TauCeti.W1p.gradient (w i)))
          ((TauCeti.W1p.hasWeakFDerivOn (w i)).congr_ae (hw i)),
        eLpNorm_congr_ae (hw i).symm, eLpNorm_congr_ae (hval_i.trans (hw i).symm).symm,
        eLpNorm_congr_ae (hgrad_i i)]
    rw [hnorm_Ω, show (∑ i : ι, domainW1pENorm (Comp i) p f) =
        (∑ i : ι, eLpNorm (TauCeti.W1p.value v) p (volume.restrict (Comp i))) +
          ∑ i : ι, eLpNorm (TauCeti.W1p.gradient v) p (volume.restrict (Comp i)) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hnorm_i i]
    exact add_le_add
      (eLpNorm_iUnion_le_sum hΩ.measurableSet (fun i ↦ (hComp i).measurableSet) hsub
        (fun x hx ↦ hUnion ▸ hx) hp (Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable)
      (eLpNorm_iUnion_le_sum hΩ.measurableSet (fun i ↦ (hComp i).measurableSet) hsub
        (fun x hx ↦ hUnion ▸ hx) hp (Lp.memLp (TauCeti.W1p.gradient v)).aestronglyMeasurable)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have htop : domainW1pENorm (Comp i₀) p f = ⊤ := domainW1pENorm_of_not_mem hi₀
    have hle_sum : domainW1pENorm (Comp i₀) p f ≤ ∑ i : ι, domainW1pENorm (Comp i) p f :=
      Finset.single_le_sum (f := fun i ↦ domainW1pENorm (Comp i) p f)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
    rw [htop] at hle_sum
    exact le_top.trans hle_sum

end DomainPredicates

/-! ### Finite connected-component decomposition of smooth bounded domains -/

section SmoothDomainComponents

variable {n : ℕ}

private lemma isConnected_epigraphSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : E → ℝ} (_hg_cont : Continuous g)
    (hg_lt : ∀ z ∈ TauCeti.normalCylinder (E := E) a b, |g (WithLp.ofLp z).2| < a / 2) :
    IsConnected {z ∈ TauCeti.normalCylinder (E := E) a b |
      g (WithLp.ofLp z).2 < (WithLp.ofLp z).1} := by
  let S : Set (WithLp 2 (ℝ × E)) :=
    {z ∈ TauCeti.normalCylinder (E := E) a b | g (WithLp.ofLp z).2 < (WithLp.ofLp z).1}
  let sTop : ℝ := 3 * a / 4
  let z₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (sTop, (0 : E))
  have hz₀_cyl : z₀ ∈ TauCeti.normalCylinder (E := E) a b := by
    rw [TauCeti.mem_normalCylinder]
    refine ⟨by dsimp [z₀, sTop]; linarith, by dsimp [z₀, sTop]; linarith, ?_⟩
    simp [z₀, hb]
  have hz₀_S : z₀ ∈ S := ⟨hz₀_cyl, by
    have h0 := hg_lt z₀ hz₀_cyl
    dsimp [z₀, sTop] at h0 ⊢
    linarith [(abs_lt.mp h0).2]⟩
  -- Connect any `z ∈ S` to `z₀` via a vertical segment followed by a radial segment at `sTop`.
  have hjoin : ∀ z ∈ S, ∃ C_z : Set (WithLp 2 (ℝ × E)),
      C_z ⊆ S ∧ IsConnected C_z ∧ z ∈ C_z ∧ z₀ ∈ C_z := by
    intro z hz
    rcases hz with ⟨hz_cyl, hz_gt⟩
    obtain ⟨hs_low, hs_high, hy_lt⟩ := TauCeti.mem_normalCylinder.mp hz_cyl
    set s : ℝ := (WithLp.ofLp z).1
    set y : E := (WithLp.ofLp z).2
    have hs_low' : -a < s := hs_low
    have hs_high' : s < a := hs_high
    have hy_lt' : ‖y‖ < b := hy_lt
    have hgy_lt : |g y| < a / 2 := hg_lt z hz_cyl
    let γ₁ : ℝ → WithLp 2 (ℝ × E) := fun θ ↦ WithLp.toLp 2 ((1 - θ) * s + θ * sTop, y)
    let γ₂ : ℝ → WithLp 2 (ℝ × E) := fun θ ↦ WithLp.toLp 2 (sTop, (1 - θ) • y)
    have hγ₁_cont : Continuous γ₁ :=
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        ((((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).prodMk continuous_const)
    have hγ₂_cont : Continuous γ₂ :=
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (continuous_const.prodMk ((continuous_const.sub continuous_id).smul continuous_const))
    have hγ₁_S : γ₁ '' Icc (0 : ℝ) 1 ⊆ S := by
      rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have h1m : 0 ≤ 1 - θ := by linarith
      refine ⟨TauCeti.mem_normalCylinder.mpr ⟨?_, ?_, hy_lt'⟩, ?_⟩
      · dsimp [γ₁, sTop]; nlinarith
      · dsimp [γ₁, sTop]; nlinarith
      · dsimp [γ₁, sTop]
        have hg_top : g y < 3 * a / 4 := by linarith [(abs_lt.mp hgy_lt).2]
        by_cases hθ_zero : θ = 0
        · subst hθ_zero; simpa using hz_gt
        · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_zero)
          nlinarith
    have hγ₂_S : γ₂ '' Icc (0 : ℝ) 1 ⊆ S := by
      rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have h1m : 0 ≤ 1 - θ := by linarith
      have hcyl : γ₂ θ ∈ TauCeti.normalCylinder (E := E) a b := by
        rw [TauCeti.mem_normalCylinder]
        refine ⟨by dsimp [γ₂, sTop]; linarith, by dsimp [γ₂, sTop]; linarith, ?_⟩
        dsimp [γ₂]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1m]
        calc (1 - θ) * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
          _ < b := by simpa only [one_mul] using hy_lt'
      refine ⟨hcyl, ?_⟩
      have hg_θ := hg_lt (γ₂ θ) hcyl
      dsimp [γ₂, sTop] at hg_θ ⊢
      linarith [(abs_lt.mp hg_θ).2]
    have hIcc_conn : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
    have hc₁ : IsConnected (γ₁ '' Icc 0 1) := hIcc_conn.image γ₁ hγ₁_cont.continuousOn
    have hc₂ : IsConnected (γ₂ '' Icc 0 1) := hIcc_conn.image γ₂ hγ₂_cont.continuousOn
    have hmid : (γ₁ '' Icc 0 1 ∩ γ₂ '' Icc 0 1).Nonempty :=
      ⟨WithLp.toLp 2 (sTop, y),
        ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ₁]⟩,
        ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ₂]⟩⟩
    refine ⟨γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1, union_subset hγ₁_S hγ₂_S,
      IsConnected.union hmid hc₁ hc₂, Or.inl ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩,
      Or.inr ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ₂, z₀]⟩⟩
    apply WithLp.ofLp_injective
    ext <;> simp [γ₁, s, y]
  refine ⟨⟨z₀, hz₀_S⟩, isPreconnected_of_forall_pair fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  obtain ⟨C₁, hC₁_sub, hC₁_conn, hz₁_C, hz₀_C₁⟩ := hjoin z₁ hz₁
  obtain ⟨C₂, hC₂_sub, hC₂_conn, hz₂_C, hz₀_C₂⟩ := hjoin z₂ hz₂
  exact ⟨C₁ ∪ C₂, union_subset hC₁_sub hC₂_sub, Or.inl hz₁_C, Or.inr hz₂_C,
    (IsConnected.union ⟨z₀, hz₀_C₁, hz₀_C₂⟩ hC₁_conn hC₂_conn).isPreconnected⟩

private lemma exists_connected_nhds_inter_of_frontier (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x₀ ∈ U ∧ IsConnected (U ∩ Ω) := by
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
    (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
  obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, -, -, -, hg_lt, hmem_Ω, -, -⟩ :=
    TauCeti.PDE.exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0
      hgrad hchart
  let S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    {z ∈ TauCeti.normalCylinder a b | g (WithLp.ofLp z).2 < (WithLp.ofLp z).1}
  let U : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' TauCeti.normalCylinder a b
  have hU_open : IsOpen U := e.symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder a b)
  have hx₀U : x₀ ∈ U :=
    ⟨0, TauCeti.zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩
  have hUΩ : U ∩ Ω = e.symm '' S := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hxΩ⟩
      exact ⟨z, ⟨hz, (hmem_Ω z hz).mp hxΩ⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz_gt⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hmem_Ω z hz).mpr hz_gt⟩
  refine ⟨U, hU_open, hx₀U, ?_⟩
  rw [hUΩ]
  exact (isConnected_epigraphSlice ha hb hg_cd.continuous hg_lt).image _
    e.symm.continuous.continuousOn

private lemma exists_pairwise_disjoint_open_nhds {m : ℕ}
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ i, IsCompact (K i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ N : Fin m → Set (EuclideanSpace ℝ (Fin n)),
      (∀ i, IsOpen (N i) ∧ K i ⊆ N i) ∧ (∀ i j, i ≠ j → Disjoint (N i) (N j)) := by
  classical
  -- For each `i` and `x ∈ K i`, `K_other i` is closed and misses `x`, giving a safe radius `r i x`.
  let K_other : Fin m → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ ⋃ j ∈ Finset.univ.erase i, K j
  have hKo_closed : ∀ i, IsClosed (K_other i) := fun i ↦
    isClosed_biUnion_finset fun j _ ↦ (hK j).isClosed
  have hr_ex : ∀ (i : Fin m) (x : K i),
      ∃ r > 0, Disjoint (Metric.ball x.1 r) (K_other i) := by
    intro i x
    have hx_not : x.1 ∉ K_other i := by
      intro hmem
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp (hdisj i j (Finset.ne_of_mem_erase hj).symm) x.2 hxj
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hKo_closed i).isOpen_compl x.1 hx_not
    exact ⟨r, hr, Set.disjoint_left.mpr fun y hy hyK ↦ hsub hy hyK⟩
  choose r hr_pos hr_disj using hr_ex
  let N : Fin m → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ ⋃ x : K i, Metric.ball x.1 (r i x / 2)
  refine ⟨N, fun i ↦ ⟨isOpen_iUnion fun x ↦ Metric.isOpen_ball, fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos i ⟨y, hy⟩))⟩⟩, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro z hz_i hz_j
  obtain ⟨x, hx⟩ := mem_iUnion.mp hz_i
  obtain ⟨y, hy⟩ := mem_iUnion.mp hz_j
  rcases le_total (r i x) (r j y) with hle | hle
  · have hxy : x.1 ∈ Metric.ball y.1 (r j y) := by
      rw [Metric.mem_ball]
      calc dist x.1 y.1 ≤ dist x.1 z + dist z y.1 := dist_triangle x.1 z y.1
        _ = dist z x.1 + dist z y.1 := by rw [dist_comm x.1 z]
        _ < r i x / 2 + r j y / 2 := add_lt_add hx hy
        _ ≤ r j y := by linarith
    have hx_Ko : x.1 ∈ K_other j :=
      mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, x.2⟩
    exact Set.disjoint_left.mp (hr_disj j y) hxy hx_Ko
  · have hyx : y.1 ∈ Metric.ball x.1 (r i x) := by
      rw [Metric.mem_ball]
      calc dist y.1 x.1 ≤ dist y.1 z + dist z x.1 := dist_triangle y.1 z x.1
        _ = dist z y.1 + dist z x.1 := by rw [dist_comm y.1 z]
        _ < r j y / 2 + r i x / 2 := add_lt_add hy hx
        _ ≤ r i x := by linarith
    have hy_Ko : y.1 ∈ K_other i :=
      mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, y.2⟩
    exact Set.disjoint_left.mp (hr_disj i x) hyx hy_Ko

/-- **Finite connected-component decomposition of smooth bounded Euclidean domains**: every
nonempty `IsSmoothBoundedDomain Ω` (`n ≥ 2`) is the union of `m ≥ 1` pairwise closure-disjoint
`IsSmoothConnectedDomain` components `Comp i` (`i : Fin m`), separated by pairwise disjoint open
neighborhoods `N i ⊇ closure (Comp i)` on which `HasInwardUnitNormalAt Ω` agrees with
`HasInwardUnitNormalAt (Comp i)`. -/
theorem exists_finite_smoothConnectedComponents (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_ne : Ω.Nonempty) :
    ∃ (m : ℕ) (_hm : 0 < m) (Comp N : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, TauCeti.PDE.IsSmoothConnectedDomain (Comp i)) ∧
      (Ω = ⋃ i, Comp i) ∧
      (closure Ω = ⋃ i, closure (Comp i)) ∧
      (frontier Ω = ⋃ i, frontier (Comp i)) ∧
      (∀ i, IsOpen (N i) ∧ closure (Comp i) ⊆ N i) ∧
      (∀ i j, i ≠ j → Disjoint (N i) (N j)) ∧
      (∀ i, ∀ x ∈ frontier (Comp i), ∀ ν : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.HasInwardUnitNormalAt Ω ν x ↔
          TauCeti.PDE.HasInwardUnitNormalAt (Comp i) ν x) := by
  classical
  -- Cover compact `closure Ω` by open neighborhoods whose intersection with `Ω` is connected.
  have hcov_ex : ∀ q : closure Ω, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ q.1 ∈ U ∧ IsPreconnected (U ∩ Ω) := by
    intro ⟨q, hq⟩
    by_cases hqΩ : q ∈ Ω
    · let Cq := connectedComponentIn Ω q
      have hCq_open : IsOpen Cq := hΩ.isOpen.connectedComponentIn
      have hCq_sub : Cq ⊆ Ω := connectedComponentIn_subset Ω q
      refine ⟨Cq, hCq_open, mem_connectedComponentIn hqΩ, ?_⟩
      rw [inter_eq_left.mpr hCq_sub]
      exact (isConnected_connectedComponentIn_iff.mpr hqΩ).isPreconnected
    · have hqfr : q ∈ frontier Ω := ⟨hq, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨U, hUo, hqU, hUconn⟩ := exists_connected_nhds_inter_of_frontier hn hΩ hqfr
      exact ⟨U, hUo, hqU, hUconn.isPreconnected⟩
  choose U hU_open hqU hU_pre using hcov_ex
  obtain ⟨t, ht⟩ := hΩ.isCompact_closure.elim_finite_subcover U hU_open fun q hq ↦
    mem_iUnion.mpr ⟨⟨q, hq⟩, hqU ⟨q, hq⟩⟩
  -- Collect the finitely many nonempty connected components hit by `{U q ∩ Ω | q ∈ t}`.
  let t_ne : Finset (closure Ω) := t.filter fun q ↦ (U q ∩ Ω).Nonempty
  let compOf : closure Ω → Set (EuclideanSpace ℝ (Fin n)) := fun q ↦
    if h : (U q ∩ Ω).Nonempty then connectedComponentIn Ω h.some else ∅
  let S_fin : Finset (Set (EuclideanSpace ℝ (Fin n))) := t_ne.image compOf
  have hΩ_eq_S : Ω = ⋃ C ∈ S_fin, C := by
    ext x
    constructor
    · intro hxΩ
      obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.mp (ht (subset_closure hxΩ))
      have hne : (U q ∩ Ω).Nonempty := ⟨x, hxq, hxΩ⟩
      have hq_ne : q ∈ t_ne := Finset.mem_filter.mpr ⟨hqt, hne⟩
      have hchoose := hne.some_mem
      have hsub_comp : U q ∩ Ω ⊆ connectedComponentIn Ω hne.some :=
        (hU_pre q).subset_connectedComponentIn hchoose inter_subset_right
      have hxC : x ∈ compOf q := by
        dsimp only [compOf]
        rw [dite_eq_left hne]
        exact hsub_comp ⟨hxq, hxΩ⟩
      exact mem_iUnion₂.mpr ⟨compOf q, Finset.mem_image_of_mem compOf hq_ne, hxC⟩
    · intro hx
      obtain ⟨C, hCS, hxC⟩ := mem_iUnion₂.mp hx
      obtain ⟨q, hq_ne, rfl⟩ := Finset.mem_image.mp hCS
      have hne : (U q ∩ Ω).Nonempty := (Finset.mem_filter.mp hq_ne).2
      dsimp only [compOf] at hxC
      rw [dite_eq_left hne] at hxC
      exact connectedComponentIn_subset Ω hne.some hxC
  have hS_ne : S_fin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    have hx₀' := hΩ_eq_S ▸ hx₀
    obtain ⟨C, hCS, -⟩ := mem_iUnion₂.mp hx₀'
    exact ⟨C, hCS⟩
  let m : ℕ := S_fin.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hS_ne
  let eqv : Fin m ≃ S_fin := S_fin.equivFin.symm
  let Comp : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ (eqv i).1
  have hComp_rep : ∀ i : Fin m, ∃ y ∈ Ω, Comp i = connectedComponentIn Ω y := by
    intro i
    obtain ⟨q, hq_ne, hEq⟩ := Finset.mem_image.mp (eqv i).2
    have hne : (U q ∩ Ω).Nonempty := (Finset.mem_filter.mp hq_ne).2
    refine ⟨hne.some, hne.some_mem.2, ?_⟩
    change (eqv i).1 = _
    rw [← hEq]
    dsimp only [compOf]
    exact dite_eq_left hne
  have hComp_open : ∀ i, IsOpen (Comp i) := fun i ↦ by
    obtain ⟨y, -, hEq⟩ := hComp_rep i
    rw [hEq]
    exact hΩ.isOpen.connectedComponentIn
  have hComp_conn : ∀ i, IsConnected (Comp i) := fun i ↦ by
    obtain ⟨y, hy, hEq⟩ := hComp_rep i
    rw [hEq]
    exact isConnected_connectedComponentIn_iff.mpr hy
  have hComp_sub : ∀ i, Comp i ⊆ Ω := fun i ↦ by
    obtain ⟨y, -, hEq⟩ := hComp_rep i
    rw [hEq]
    exact connectedComponentIn_subset Ω y
  have hComp_disj : ∀ i j, i ≠ j → Disjoint (Comp i) (Comp j) := by
    intro i j hij
    obtain ⟨y₁, -, hEq₁⟩ := hComp_rep i
    obtain ⟨y₂, -, hEq₂⟩ := hComp_rep j
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hij
    apply eqv.injective
    apply Subtype.ext
    change Comp i = Comp j
    rw [hEq₁] at hz₁
    rw [hEq₂] at hz₂
    rw [hEq₁, hEq₂]
    exact (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm
  have hΩ_union : Ω = ⋃ i : Fin m, Comp i := by
    rw [hΩ_eq_S]
    ext x
    simp only [mem_iUnion, Comp]
    exact ⟨fun ⟨C, hCS, hxC⟩ ↦ ⟨eqv.symm ⟨C, hCS⟩, by simpa using hxC⟩,
      fun ⟨i, hxi⟩ ↦ ⟨(eqv i).1, (eqv i).2, hxi⟩⟩
  have hcl_union : closure Ω = ⋃ i : Fin m, closure (Comp i) := by
    rw [hΩ_union, closure_iUnion_of_finite]
  have hComp_fr_sub : ∀ i, frontier (Comp i) ⊆ frontier Ω := by
    intro i x hx
    refine ⟨closure_mono (hComp_sub i) hx.1, ?_⟩
    rw [hΩ.isOpen.interior_eq]
    intro hxΩ
    rw [hΩ_union, mem_iUnion] at hxΩ
    obtain ⟨j, hxj⟩ := hxΩ
    by_cases hij : i = j
    · subst hij
      exact hx.2 ((hComp_open i).interior_eq.symm ▸ hxj)
    · exact False.elim (Set.disjoint_left.mp
        ((hComp_disj j i (Ne.symm hij)).closure_right (hComp_open j)) hxj hx.1)
  have hcl_disj : ∀ i j, i ≠ j → Disjoint (closure (Comp i)) (closure (Comp j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx_i hx_j
    have hx_not_i : x ∉ Comp i := fun hxi ↦
      Set.disjoint_left.mp ((hComp_disj i j hij).closure_right (hComp_open i)) hxi hx_j
    have hx_fr_i : x ∈ frontier (Comp i) := ⟨hx_i, by rwa [(hComp_open i).interior_eq]⟩
    have hx_fr_Ω : x ∈ frontier Ω := hComp_fr_sub i hx_fr_i
    obtain ⟨W, hWo, hxW, hW_conn⟩ := exists_connected_nhds_inter_of_frontier hn hΩ hx_fr_Ω
    obtain ⟨z₁, hz₁W, hz₁i⟩ := mem_closure_iff.mp hx_i W hWo hxW
    obtain ⟨z₂, hz₂W, hz₂j⟩ := mem_closure_iff.mp hx_j W hWo hxW
    obtain ⟨y₁, -, hEq₁⟩ := hComp_rep i
    have hsub₁ : W ∩ Ω ⊆ Comp i := by
      have hz₁_in : z₁ ∈ connectedComponentIn Ω y₁ := hEq₁ ▸ hz₁i
      have hcomp_z₁ : connectedComponentIn Ω z₁ = Comp i :=
        (connectedComponentIn_eq hz₁_in).symm.trans hEq₁.symm
      rw [← hcomp_z₁]
      exact hW_conn.isPreconnected.subset_connectedComponentIn ⟨hz₁W, hComp_sub i hz₁i⟩
        inter_subset_right
    exact Set.disjoint_left.mp (hComp_disj i j hij) (hsub₁ ⟨hz₂W, hComp_sub j hz₂j⟩) hz₂j
  obtain ⟨N, hN_open_sub, hN_disj⟩ := exists_pairwise_disjoint_open_nhds
    (fun i ↦ (hΩ.isBounded.subset (hComp_sub i)).isCompact_closure) hcl_disj
  have hN_inter_Ω : ∀ i, N i ∩ Ω = Comp i := by
    intro i
    ext x
    constructor
    · rintro ⟨hxN, hxΩ⟩
      rw [hΩ_union, mem_iUnion] at hxΩ
      obtain ⟨j, hxj⟩ := hxΩ
      by_cases hij : i = j
      · exact hij ▸ hxj
      · exact (Set.disjoint_left.mp (hN_disj i j hij) hxN
          ((hN_open_sub j).2 (subset_closure hxj))).elim
    · intro hxi
      exact ⟨(hN_open_sub i).2 (subset_closure hxi), hComp_sub i hxi⟩
  have hN_inter_cl : ∀ i, N i ∩ closure Ω = closure (Comp i) := by
    intro i
    ext x
    constructor
    · rintro ⟨hxN, hxcl⟩
      rw [hcl_union, mem_iUnion] at hxcl
      obtain ⟨j, hxj⟩ := hxcl
      by_cases hij : i = j
      · exact hij ▸ hxj
      · exact (Set.disjoint_left.mp (hN_disj i j hij) hxN ((hN_open_sub j).2 hxj)).elim
    · intro hxi
      exact ⟨(hN_open_sub i).2 hxi, closure_mono (hComp_sub i) hxi⟩
  have hN_inter_fr : ∀ i, N i ∩ frontier Ω = frontier (Comp i) := by
    intro i
    ext x
    constructor
    · rintro ⟨hxN, hxcl, hxint⟩
      have hcl_i : x ∈ closure (Comp i) := by
        have : x ∈ N i ∩ closure Ω := ⟨hxN, hxcl⟩
        rwa [hN_inter_cl i] at this
      refine ⟨hcl_i, ?_⟩
      rw [(hComp_open i).interior_eq]
      exact fun hxi ↦ hxint (hΩ.isOpen.interior_eq.symm ▸ hComp_sub i hxi)
    · intro hxfr
      exact ⟨(hN_open_sub i).2 hxfr.1, hComp_fr_sub i hxfr⟩
  have hfr_union : frontier Ω = ⋃ i : Fin m, frontier (Comp i) := by
    ext x
    constructor
    · intro hxfr
      have hxcl : x ∈ ⋃ i, closure (Comp i) := hcl_union ▸ hxfr.1
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxcl
      have hxN : x ∈ N i := (hN_open_sub i).2 hxi
      exact mem_iUnion.mpr ⟨i, hN_inter_fr i ▸ ⟨hxN, hxfr⟩⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact hComp_fr_sub i hxi
  have hComp_smooth : ∀ i, TauCeti.PDE.IsSmoothConnectedDomain (Comp i) := by
    intro i
    refine TauCeti.PDE.isSmoothConnectedDomain_iff.mpr ⟨?_, hComp_conn i⟩
    refine TauCeti.PDE.isSmoothBoundedDomain_iff.mpr
      ⟨hComp_open i, hΩ.isBounded.subset (hComp_sub i), fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ (hComp_fr_sub i hx₀)
    refine ⟨V ∩ N i, φ, hV.inter (hN_open_sub i).1, ⟨hx₀V, (hN_open_sub i).2 hx₀.1⟩,
      hφ, hφ0, hgrad, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxV, hxN⟩, hxi⟩
      have hxVΩ : x ∈ V ∩ Ω := ⟨hxV, hComp_sub i hxi⟩
      rw [hchart] at hxVΩ
      exact ⟨⟨hxV, hxN⟩, hxVΩ.2⟩
    · rintro ⟨⟨hxV, hxN⟩, hxφ⟩
      have hxVΩ : x ∈ V ∩ Ω := hchart.symm ▸ ⟨hxV, hxφ⟩
      exact ⟨⟨hxV, hxN⟩, hN_inter_Ω i ▸ ⟨hxN, hxVΩ.2⟩⟩
  have hNormal : ∀ i, ∀ x ∈ frontier (Comp i), ∀ ν : EuclideanSpace ℝ (Fin n),
      TauCeti.PDE.HasInwardUnitNormalAt Ω ν x ↔
        TauCeti.PDE.HasInwardUnitNormalAt (Comp i) ν x := by
    intro i x hxfr ν
    have hxN : x ∈ N i := (hN_open_sub i).2 hxfr.1
    have hNi_nhds : N i ∈ 𝓝 x := (hN_open_sub i).1.mem_nhds hxN
    rw [TauCeti.PDE.hasInwardUnitNormalAt_iff, TauCeti.PDE.hasInwardUnitNormalAt_iff]
    constructor
    · rintro ⟨_, hnorm, ⟨ε, hε, hray⟩, htan⟩
      have hray_cont : ContinuousAt (fun r : ℝ ↦ x + r • ν) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
        (hray_cont.preimage_mem_nhds (by simpa using hNi_nhds))
      refine ⟨hxfr, hnorm, ⟨min ε δ, lt_min hε hδ, fun r hr ↦ ?_⟩, fun τ hτ ↦ ?_⟩
      · have hrN : x + r • ν ∈ N i := hδ_sub (by
          simpa [Real.dist_eq, abs_of_pos hr.1] using lt_of_lt_of_le hr.2 (min_le_right ε δ))
        have hrΩ : x + r • ν ∈ Ω := hray r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left ε δ)⟩
        exact hN_inter_Ω i ▸ ⟨hrN, hrΩ⟩
      · obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan τ hτ
        have hγN : γ ⁻¹' N i ∈ 𝓝 (0 : ℝ) :=
          hγd.continuousAt.preimage_mem_nhds (by simpa [hγ0] using hNi_nhds)
        refine ⟨γ, hγ0, hγd, ?_⟩
        filter_upwards [hγN, hγfr] with r hrN hrfr
        exact hN_inter_fr i ▸ ⟨hrN, hrfr⟩
    · rintro ⟨_, hnorm, ⟨ε, hε, hray⟩, htan⟩
      refine ⟨hComp_fr_sub i hxfr, hnorm,
        ⟨ε, hε, fun r hr ↦ hComp_sub i (hray r hr)⟩, fun τ hτ ↦ ?_⟩
      obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan τ hτ
      exact ⟨γ, hγ0, hγd, hγfr.mono fun r hr ↦ hComp_fr_sub i hr⟩
  exact ⟨m, hm_pos, Comp, N, hComp_smooth, hΩ_union, hcl_union, hfr_union,
    hN_open_sub, hN_disj, hNormal⟩

/-! ### Componentwise gluing of maximal classical chemotaxis solutions -/

private lemma isChemotaxisClassicalSol_restrict {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Comp : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hsub : ∀ i, Comp i ⊆ Ω)
    (hfr_sub : ∀ i, frontier (Comp i) ⊆ frontier Ω)
    (hNormal : ∀ i, ∀ x ∈ frontier (Comp i), ∀ ν : EuclideanSpace ℝ (Fin n),
      TauCeti.PDE.HasInwardUnitNormalAt Ω ν x ↔
        TauCeti.PDE.HasInwardUnitNormalAt (Comp i) ν x)
    {d₁ d₂ α : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (hsol : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T) (i : Fin m) :
    IsChemotaxisClassicalSol (Comp i) d₁ d₂ α Φ f g u₀ v₀ u v T := by
  have hcl : closure (Comp i) ⊆ closure Ω := closure_mono (hsub i)
  rcases hsol with
    ⟨hT, hu0, hv0, hunn, hvpos, huc, hvc, hc2, hgu, hgv, hlu, hlv, hdu, hdv, hbc⟩
  exact ⟨hT,
    fun x hx ↦ hu0 x (hcl hx),
    fun x hx ↦ hv0 x (hcl hx),
    fun x hx t ht ↦ hunn x (hcl hx) t ht,
    fun x hx t ht ↦ hvpos x (hcl hx) t ht,
    huc.mono (prod_mono hcl Subset.rfl),
    hvc.mono (prod_mono hcl Subset.rfl),
    fun t ht x hx ↦ hc2 t ht x (hcl hx),
    hgu.mono (prod_mono hcl Subset.rfl),
    hgv.mono (prod_mono hcl Subset.rfl),
    hlu.mono (prod_mono hcl Subset.rfl),
    hlv.mono (prod_mono hcl Subset.rfl),
    fun x hx t ht ↦ hdu x (hsub i hx) t ht,
    fun x hx t ht ↦ hdv x (hsub i hx) t ht,
    fun x hx t ht ν hν ↦ hbc x (hfr_sub i hx) t ht ν ((hNormal i x hx ν).mpr hν)⟩

private lemma laplacian_congr_eventuallyEq {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : f₁ =ᶠ[𝓝 x] f₂) :
    Laplacian.laplacian f₁ x = Laplacian.laplacian f₂ x := by
  have h1 : fderiv ℝ f₁ =ᶠ[𝓝 x] fderiv ℝ f₂ :=
    h.eventuallyEq_nhds.mono fun y hy ↦ hy.fderiv_eq
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, h1.fderiv_eq]

/-- **Connected-component reduction for Horstmann–Winkler local classical well-posedness**: if
local classical well-posedness, local chemical lower bounds, finite-horizon `W^{1,q}` bounds, the
blow-up alternative, and classical uniqueness hold on every `IsSmoothConnectedDomain`, then they
hold on every nonempty `IsSmoothBoundedDomain`. -/
theorem chemotaxis_wellposedness_of_connected (hn : 2 ≤ n)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v)
    (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    (hconn_thm : ∀ {C : Set (EuclideanSpace ℝ (Fin n))},
      TauCeti.PDE.IsSmoothConnectedDomain C →
      ∀ {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u₀ (closure C) → (∀ x ∈ closure C, 0 ≤ u₀ x) →
        ContinuousOn v₀ (closure C) → (∀ x ∈ closure C, 0 < v₀ x) →
        MemDomainW1p C (ENNReal.ofReal q) v₀ →
        ∃ (Tmax : ℝ≥0∞) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          0 < Tmax ∧
          (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
            IsChemotaxisClassicalSol C d₁ d₂ α Φ f g u₀ v₀ u v T ∧
            (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure C, η ≤ v x t) ∧
            (∃ K : ℝ≥0, ∀ t ∈ Ico 0 T,
              domainW1pENorm C (ENNReal.ofReal q) (fun x ↦ v x t) ≤ K)) ∧
          (∀ T : ℝ, 0 < T → ENNReal.ofReal T = Tmax →
            Tendsto (fun t : ℝ ↦ domainBlowupNorm C q u v t) (𝓝[<] T) (𝓝 ⊤)) ∧
          (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax →
            ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
              IsChemotaxisClassicalSol C d₁ d₂ α Φ f g u₀ v₀ u' v' T →
                ∀ x ∈ closure C, ∀ t ∈ Ico 0 T, u' x t = u x t ∧ v' x t = v x t))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_ne : Ω.Nonempty)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω)) (hu₀_nn : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemDomainW1p Ω (ENNReal.ofReal q) v₀) :
    ∃ (Tmax : ℝ≥0∞) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 < Tmax ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax →
        IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T ∧
        (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, η ≤ v x t) ∧
        (∃ K : ℝ≥0, ∀ t ∈ Ico 0 T,
          domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t) ≤ K)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T = Tmax →
        Tendsto (fun t : ℝ ↦ domainBlowupNorm Ω q u v t) (𝓝[<] T) (𝓝 ⊤)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax →
        ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u' v' T →
            ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u' x t = u x t ∧ v' x t = v x t) := by
  classical
  have _ := hd₁; have _ := hd₂; have _ := hΦ; have _ := hf
  have _ := hg; have _ := hf_nn; have _ := hg_nn
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ENNReal.one_le_ofReal.mpr (by linarith)
  obtain ⟨m, hm_pos, Comp, N, hComp, hΩ_union, hcl_union, hfr_union, hN_open, hN_disj, hNormal⟩ :=
    exists_finite_smoothConnectedComponents hn hΩ hΩ_ne
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hComp_sub : ∀ i, Comp i ⊆ Ω := fun i x hx ↦ hΩ_union ▸ mem_iUnion.mpr ⟨i, hx⟩
  have hcl_sub : ∀ i, closure (Comp i) ⊆ closure Ω := fun i ↦ closure_mono (hComp_sub i)
  have hfr_sub : ∀ i, frontier (Comp i) ⊆ frontier Ω := fun i x hx ↦
    hfr_union ▸ mem_iUnion.mpr ⟨i, hx⟩
  -- Solve on each smooth connected component `Comp i`.
  have hsol_ex : ∀ i : Fin m,
      ∃ (Tmax_i : ℝ≥0∞) (u_i v_i : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        0 < Tmax_i ∧
        (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax_i →
          IsChemotaxisClassicalSol (Comp i) d₁ d₂ α Φ f g u₀ v₀ u_i v_i T ∧
          (∃ η > 0, ∀ t ∈ Ico 0 T, ∀ x ∈ closure (Comp i), η ≤ v_i x t) ∧
          (∃ K : ℝ≥0, ∀ t ∈ Ico 0 T,
            domainW1pENorm (Comp i) (ENNReal.ofReal q) (fun x ↦ v_i x t) ≤ K)) ∧
        (∀ T : ℝ, 0 < T → ENNReal.ofReal T = Tmax_i →
          Tendsto (fun t : ℝ ↦ domainBlowupNorm (Comp i) q u_i v_i t) (𝓝[<] T) (𝓝 ⊤)) ∧
        (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax_i →
          ∀ u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            IsChemotaxisClassicalSol (Comp i) d₁ d₂ α Φ f g u₀ v₀ u' v' T →
              ∀ x ∈ closure (Comp i), ∀ t ∈ Ico 0 T, u' x t = u_i x t ∧ v' x t = v_i x t) :=
    fun i ↦ hconn_thm (hComp i)
      (hu₀_cont.mono (hcl_sub i)) (fun x hx ↦ hu₀_nn x (hcl_sub i hx))
      (hv₀_cont.mono (hcl_sub i)) (fun x hx ↦ hv₀_pos x (hcl_sub i hx))
      (memDomainW1p_mono (hComp i).isOpen hΩ.isOpen (hComp_sub i) hv₀_w1q)
  choose Tmax_i u_i v_i hTi_pos hTi_loc hTi_blow hTi_uniq using hsol_ex
  let Tmax : ℝ≥0∞ := ⨅ i : Fin m, Tmax_i i
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ ∑ i : Fin m, if x ∈ N i then u_i i x t else 0
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ ∑ i : Fin m, if x ∈ N i then v_i i x t else 0
  have hu_on_N : ∀ (i : Fin m) {y : EuclideanSpace ℝ (Fin n)}, y ∈ N i →
      ∀ t : ℝ, u y t = u_i i y t := by
    intro i y hy t
    dsimp only [u]
    rw [Finset.sum_eq_single i]
    · simp [hy]
    · intro j _ hji
      have hy_not : y ∉ N j := Set.disjoint_left.mp (hN_disj i j hji.symm) hy
      simp [hy_not]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hv_on_N : ∀ (i : Fin m) {y : EuclideanSpace ℝ (Fin n)}, y ∈ N i →
      ∀ t : ℝ, v y t = v_i i y t := by
    intro i y hy t
    dsimp only [v]
    rw [Finset.sum_eq_single i]
    · simp [hy]
    · intro j _ hji
      have hy_not : y ∉ N j := Set.disjoint_left.mp (hN_disj i j hji.symm) hy
      simp [hy_not]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hu_nhds : ∀ (i : Fin m) {x : EuclideanSpace ℝ (Fin n)}, x ∈ closure (Comp i) →
      ∀ t : ℝ, (fun y ↦ u y t) =ᶠ[𝓝 x] (fun y ↦ u_i i y t) := by
    intro i x hx t
    filter_upwards [(hN_open i).1.mem_nhds ((hN_open i).2 hx)] with y hy
    exact hu_on_N i hy t
  have hv_nhds : ∀ (i : Fin m) {x : EuclideanSpace ℝ (Fin n)}, x ∈ closure (Comp i) →
      ∀ t : ℝ, (fun y ↦ v y t) =ᶠ[𝓝 x] (fun y ↦ v_i i y t) := by
    intro i x hx t
    filter_upwards [(hN_open i).1.mem_nhds ((hN_open i).2 hx)] with y hy
    exact hv_on_N i hy t
  have hTmax_pos : 0 < Tmax := by
    obtain ⟨i_min, -, hi_min⟩ := Finset.exists_min_image Finset.univ Tmax_i Finset.univ_nonempty
    have hEq : Tmax = Tmax_i i_min :=
      le_antisymm (iInf_le Tmax_i i_min) (le_iInf fun j ↦ hi_min j (Finset.mem_univ j))
    exact hEq ▸ hTi_pos i_min
  -- Helper gluing `ContinuousOn` across `closure Ω = ⋃ i, closure (Comp i)`.
  have hGlueCont : ∀ {β : Type} [TopologicalSpace β] {J : Set ℝ}
      {F : EuclideanSpace ℝ (Fin n) × ℝ → β}
      {F_i : Fin m → EuclideanSpace ℝ (Fin n) × ℝ → β},
      (∀ i, ∀ p ∈ closure (Comp i) ×ˢ J, F p = F_i i p) →
      (∀ i, ContinuousOn (F_i i) (closure (Comp i) ×ˢ J)) →
      ContinuousOn F (closure Ω ×ˢ J) := by
    intro β _ J F F_i hEq hCi p hp
    have hp1 : p.1 ∈ ⋃ i, closure (Comp i) := hcl_union ▸ hp.1
    obtain ⟨i, hpi⟩ := mem_iUnion.mp hp1
    have hFp : ContinuousWithinAt F (closure (Comp i) ×ˢ J) p :=
      (hCi i p ⟨hpi, hp.2⟩).congr (fun z hz ↦ hEq i z hz) (hEq i p ⟨hpi, hp.2⟩)
    refine hFp.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    refine ⟨N i ×ˢ univ, (hN_open i).1.prod isOpen_univ, ⟨(hN_open i).2 hpi, trivial⟩, ?_⟩
    rintro ⟨y, s⟩ ⟨⟨hyN, -⟩, ⟨hycl, hsJ⟩⟩
    refine ⟨?_, hsJ⟩
    rw [hcl_union, mem_iUnion] at hycl
    obtain ⟨j, hyj⟩ := hycl
    by_cases hij : i = j
    · exact hij ▸ hyj
    · exact (Set.disjoint_left.mp (hN_disj i j hij) hyN ((hN_open j).2 hyj)).elim
  refine ⟨Tmax, u, v, hTmax_pos, ?_, ?_, ?_⟩
  · -- Clause 1: Classical solution, chemical lower bound, and `W^{1,q}` bound for `T < Tmax`.
    intro T hT hT_lt
    have hlt_i : ∀ i : Fin m, ENNReal.ofReal T < Tmax_i i :=
      fun i ↦ lt_of_lt_of_le hT_lt (iInf_le Tmax_i i)
    have hsol_i : ∀ i, IsChemotaxisClassicalSol (Comp i) d₁ d₂ α Φ f g u₀ v₀ (u_i i) (v_i i) T :=
      fun i ↦ (hTi_loc i T hT (hlt_i i)).1
    choose η_i hη_pos hη_le using fun i ↦ (hTi_loc i T hT (hlt_i i)).2.1
    choose K_i hK_le using fun i ↦ (hTi_loc i T hT (hlt_i i)).2.2
    refine ⟨?_, ?_, ?_⟩
    · -- Verify all 15 conjuncts of `IsChemotaxisClassicalSol Ω`.
      refine ⟨hT,
        fun x hx ↦ ?_, fun x hx ↦ ?_,
        fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
        hGlueCont (F_i := fun i ↦ Function.uncurry (u_i i))
          (fun i p hp ↦ hu_on_N i ((hN_open i).2 hp.1) p.2)
          (fun i ↦ (hsol_i i).2.2.2.2.2.1),
        hGlueCont (F_i := fun i ↦ Function.uncurry (v_i i))
          (fun i p hp ↦ hv_on_N i ((hN_open i).2 hp.1) p.2)
          (fun i ↦ (hsol_i i).2.2.2.2.2.2.1),
        fun t ht x hx ↦ ?_,
        hGlueCont (F_i := fun i p ↦ gradient (fun y ↦ u_i i y p.2) p.1)
          (fun i p hp ↦ by
            change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ u y p.2) p.1) = _
            rw [(hu_nhds i hp.1 p.2).fderiv_eq]; rfl)
          (fun i ↦ (hsol_i i).2.2.2.2.2.2.2.2.1),
        hGlueCont (F_i := fun i p ↦ gradient (fun y ↦ v_i i y p.2) p.1)
          (fun i p hp ↦ by
            change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ v y p.2) p.1) = _
            rw [(hv_nhds i hp.1 p.2).fderiv_eq]; rfl)
          (fun i ↦ (hsol_i i).2.2.2.2.2.2.2.2.2.1),
        hGlueCont (F_i := fun i p ↦ Laplacian.laplacian (fun y ↦ u_i i y p.2) p.1)
          (fun i p hp ↦ laplacian_congr_eventuallyEq (hu_nhds i hp.1 p.2))
          (fun i ↦ (hsol_i i).2.2.2.2.2.2.2.2.2.2.1),
        hGlueCont (F_i := fun i p ↦ Laplacian.laplacian (fun y ↦ v_i i y p.2) p.1)
          (fun i p hp ↦ laplacian_congr_eventuallyEq (hv_nhds i hp.1 p.2))
          (fun i ↦ (hsol_i i).2.2.2.2.2.2.2.2.2.2.2.1),
        fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ν hν ↦ ?_⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcl_union ▸ hx)
        rw [hu_on_N i ((hN_open i).2 hxi) 0]
        exact (hsol_i i).2.1 x hxi
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcl_union ▸ hx)
        rw [hv_on_N i ((hN_open i).2 hxi) 0]
        exact (hsol_i i).2.2.1 x hxi
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcl_union ▸ hx)
        rw [hu_on_N i ((hN_open i).2 hxi) t]
        exact (hsol_i i).2.2.2.1 x hxi t ht
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcl_union ▸ hx)
        rw [hv_on_N i ((hN_open i).2 hxi) t]
        exact (hsol_i i).2.2.2.2.1 x hxi t ht
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcl_union ▸ hx)
        obtain ⟨hcu, hcv⟩ := (hsol_i i).2.2.2.2.2.2.2.1 t ht x hxi
        exact ⟨hcu.congr_of_eventuallyEq (hu_nhds i hxi t),
          hcv.congr_of_eventuallyEq (hv_nhds i hxi t)⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hΩ_union ▸ hx)
        have hxcl : x ∈ closure (Comp i) := subset_closure hxi
        have hxN : x ∈ N i := (hN_open i).2 hxcl
        have hdu_i := (hsol_i i).2.2.2.2.2.2.2.2.2.2.2.2.1 x hxi t ht
        have heq_t : u x = u_i i x := funext (hu_on_N i hxN)
        have hlap : Laplacian.laplacian (fun y ↦ u y t) x =
            Laplacian.laplacian (fun y ↦ u_i i y t) x :=
          laplacian_congr_eventuallyEq (hu_nhds i hxcl t)
        have hflux_ev :
            (fun y ↦ (u y t * Φ (v y t)) • gradient (fun z ↦ v z t) y) =ᶠ[𝓝 x]
              (fun y ↦ (u_i i y t * Φ (v_i i y t)) • gradient (fun z ↦ v_i i z t) y) := by
          filter_upwards [(hN_open i).1.mem_nhds hxN] with y hy
          have hvy_ev : (fun z ↦ v z t) =ᶠ[𝓝 y] (fun z ↦ v_i i z t) := by
            filter_upwards [(hN_open i).1.mem_nhds hy] with z hz
            exact hv_on_N i hz t
          have hgr_y : gradient (fun z ↦ v z t) y = gradient (fun z ↦ v_i i z t) y := by
            change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun z ↦ v z t) y) = _
            rw [hvy_ev.fderiv_eq]; rfl
          rw [hu_on_N i hy t, hv_on_N i hy t, hgr_y]
        have hdiv :
            TauCeti.PDE.divVec (fun y ↦ (u y t * Φ (v y t)) • gradient (fun z ↦ v z t) y) x =
              TauCeti.PDE.divVec
                (fun y ↦ (u_i i y t * Φ (v_i i y t)) • gradient (fun z ↦ v_i i z t) y) x := by
          rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
            TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
            hflux_ev.fderiv_eq]
        rw [heq_t, hlap, hdiv, hv_on_N i hxN t]
        exact hdu_i
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hΩ_union ▸ hx)
        have hxcl : x ∈ closure (Comp i) := subset_closure hxi
        have hxN : x ∈ N i := (hN_open i).2 hxcl
        have hdv_i := (hsol_i i).2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hxi t ht
        have heq_t : v x = v_i i x := funext (hv_on_N i hxN)
        have hlap : Laplacian.laplacian (fun y ↦ v y t) x =
            Laplacian.laplacian (fun y ↦ v_i i y t) x :=
          laplacian_congr_eventuallyEq (hv_nhds i hxcl t)
        rw [heq_t, hlap, hu_on_N i hxN t]
        exact hdv_i
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hfr_union ▸ hx)
        have hgru : gradient (fun y ↦ u y t) x = gradient (fun y ↦ u_i i y t) x := by
          change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ u y t) x) = _
          rw [(hu_nhds i hxi.1 t).fderiv_eq]; rfl
        have hgrv : gradient (fun y ↦ v y t) x = gradient (fun y ↦ v_i i y t) x := by
          change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ v y t) x) = _
          rw [(hv_nhds i hxi.1 t).fderiv_eq]; rfl
        rw [hgru, hgrv]
        exact (hsol_i i).2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hxi t ht ν ((hNormal i x hxi ν).mp hν)
    · -- Uniform positive chemical lower bound on `closure Ω × [0, T)`.
      obtain ⟨i_η, -, hi_η⟩ := Finset.exists_min_image Finset.univ η_i Finset.univ_nonempty
      refine ⟨η_i i_η, hη_pos i_η, fun t ht x hx ↦ ?_⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcl_union ▸ hx)
      rw [hv_on_N i ((hN_open i).2 hxi) t]
      exact (hi_η i (Finset.mem_univ i)).trans (hη_le i t ht x hxi)
    · -- Uniform `W^{1,q}(Ω)` bound via finite-cover gluing.
      refine ⟨∑ i : Fin m, K_i i, fun t ht ↦ ?_⟩
      calc domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v x t)
          ≤ ∑ i : Fin m, domainW1pENorm (Comp i) (ENNReal.ofReal q) (fun x ↦ v x t) :=
            domainW1pENorm_le_sum_of_disjoint_iUnion hΩ.isOpen
              (fun i ↦ (hComp i).isOpen) hΩ_union hq1 _
        _ ≤ ∑ i : Fin m, (K_i i : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hae : (fun x ↦ v x t) =ᵐ[volume.restrict (Comp i)] (fun x ↦ v_i i x t) := by
              filter_upwards [ae_restrict_mem (hComp i).isOpen.measurableSet] with x hx
              exact hv_on_N i ((hN_open i).2 (subset_closure hx)) t
            rw [domainW1pENorm_congr_ae (hComp i).isOpen hae]
            exact hK_le i t ht
        _ = ↑(∑ i : Fin m, K_i i) := by push_cast; rfl
  · -- Clause 2: Blow-up alternative at finite `Tmax = ofReal T`.
    intro T hT hT_eq
    obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ Tmax_i Finset.univ_nonempty
    have hTmax_eq_i₀ : Tmax = Tmax_i i₀ :=
      le_antisymm (iInf_le Tmax_i i₀) (le_iInf fun j ↦ hi₀_min j (Finset.mem_univ j))
    have hblow_i₀ := hTi_blow i₀ T hT (hT_eq.trans hTmax_eq_i₀)
    have hle_blow : ∀ t : ℝ,
        domainBlowupNorm (Comp i₀) q (u_i i₀) (v_i i₀) t ≤ domainBlowupNorm Ω q u v t := by
      intro t
      have hae_u : (fun x ↦ u_i i₀ x t) =ᵐ[volume.restrict (Comp i₀)] (fun x ↦ u x t) := by
        filter_upwards [ae_restrict_mem (hComp i₀).isOpen.measurableSet] with x hx
        exact (hu_on_N i₀ ((hN_open i₀).2 (subset_closure hx)) t).symm
      have hae_v : (fun x ↦ v_i i₀ x t) =ᵐ[volume.restrict (Comp i₀)] (fun x ↦ v x t) := by
        filter_upwards [ae_restrict_mem (hComp i₀).isOpen.measurableSet] with x hx
        exact (hv_on_N i₀ ((hN_open i₀).2 (subset_closure hx)) t).symm
      have hEq_i₀ : domainBlowupNorm (Comp i₀) q (u_i i₀) (v_i i₀) t =
          domainBlowupNorm (Comp i₀) q u v t := by
        unfold domainBlowupNorm
        rw [eLpNorm_congr_ae hae_u, domainW1pENorm_congr_ae (hComp i₀).isOpen hae_v]
      rw [hEq_i₀]
      exact domainBlowupNorm_mono (hComp i₀).isOpen hΩ.isOpen (hComp_sub i₀) q u v t
    exact tendsto_nhds_top_mono hblow_i₀ (Eventually.of_forall hle_blow)
  · -- Clause 3: Classical uniqueness on `closure Ω × [0, T)`.
    intro T hT hT_le u' v' hsol' x hx t ht
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcl_union ▸ hx)
    have hsol'_i : IsChemotaxisClassicalSol (Comp i) d₁ d₂ α Φ f g u₀ v₀ u' v' T :=
      isChemotaxisClassicalSol_restrict hComp_sub hfr_sub hNormal hsol' i
    have hEq := hTi_uniq i T hT (hT_le.trans (iInf_le Tmax_i i)) u' v' hsol'_i x hxi t ht
    rwa [← hu_on_N i ((hN_open i).2 hxi) t, ← hv_on_N i ((hN_open i).2 hxi) t] at hEq

end SmoothDomainComponents

end PaperLib.Analysis.PDE

end
