module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Calculus.FDeriv.InfDist

/-!
# Inner Parallel Sets and Boundary Coarea Theory

This module develops the metric, convex-geometric, and BV-coarea foundations of inner parallel
sets `ConvexBoundary.innerParallelSet Ω t = {x ∈ Ω | t < Metric.boundaryDist Ω x}` in metric
spaces, real normed spaces, and finite-dimensional real inner product spaces `E`, using the
canonical inradius `TauCeti.PDE.domainInradius`:

1. **Inner parallel sets and inradius transitions** (`ConvexBoundary.innerParallelSet`,
   `ConvexBoundary.innerParallelOpen`): closed-ball characterization, closure and frontier inclusion
   (`frontier (Ω_t) ⊆ Ω` and `δ_Ω = t` on `frontier (Ω_t)` for `t > 0`), preservation of
   convexity (`ConvexBoundary.convex_innerParallelSet`), antitonicity of De Giorgi perimeter
   (`ConvexBoundary.perimeter_innerParallelSet_anti`), and emptiness/nonemptiness transitions
   across `t = TauCeti.PDE.domainInradius Ω`.
2. **Eikonal equation and variation measure of `Metric.boundaryDist`**
   (`ConvexBoundary.norm_fderiv_boundaryDist_ae_eq_one`,
   `ConvexBoundary.variationMeasure_boundaryDist_eq`): `‖D δ_Ω‖ = 1` a.e. on `Ω`, identifying the
   variation measure `|D δ_Ω|` on `Ω` with the subtype pullback `volume.comap ((↑) : Ω → E)`.
3. **General boundary coarea formulas**: for bounded open convex `Ω ⊆ E` with `Ωᶜ.Nonempty` and
   `R = TauCeti.PDE.domainInradius Ω`, both the nonnegative `∫⁻` coarea formula
   (`ConvexBoundary.lintegral_eq_setLIntegral_boundary_innerParallelSet`) and the Bochner
   `IntegrableOn` coarea formula
   (`ConvexBoundary.setIntegral_eq_intervalIntegral_frontier_innerParallelSet`) integrating over
   `frontier (innerParallelSet Ω t)` against `μHE[dim E - 1]` for `t ∈ (0, R)`.

## Main declarations

- `ConvexBoundary.innerParallelSet`, `ConvexBoundary.innerParallelSet_def`,
  `ConvexBoundary.mem_innerParallelSet`, `ConvexBoundary.innerParallelOpen`,
  `ConvexBoundary.coe_innerParallelOpen`, `ConvexBoundary.mem_innerParallelOpen`.
- `ConvexBoundary.mem_innerParallelSet_iff_exists_closedBall`,
  `ConvexBoundary.closedBall_subset_of_mem_innerParallelSet`,
  `ConvexBoundary.closure_innerParallelSet_subset`,
  `ConvexBoundary.frontier_innerParallelSet_subset`,
  `ConvexBoundary.boundaryDist_eq_of_mem_frontier_innerParallelSet`.
- `ConvexBoundary.innerParallelSet_eq_empty_of_domainInradius_le`,
  `ConvexBoundary.innerParallelSet_nonempty_of_lt_domainInradius`.
- `ConvexBoundary.convex_innerParallelSet`, `ConvexBoundary.perimeter_innerParallelSet_anti`,
  `ConvexBoundary.perimeter_innerParallelSet_antitoneOn`,
  `ConvexBoundary.perimeter_innerParallelSet_le`,
  `ConvexBoundary.euclideanHausdorffMeasure_frontier_innerParallelSet_le`.
- `ConvexBoundary.norm_fderiv_boundaryDist_ae_eq_one`,
  `ConvexBoundary.enorm_fderiv_boundaryDist_ae_eq_one`,
  `ConvexBoundary.variationMeasure_boundaryDist_eq`,
  `ConvexBoundary.lintegral_eq_setLIntegral_boundary_innerParallelSet`,
  `ConvexBoundary.setIntegral_eq_intervalIntegral_frontier_innerParallelSet`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexBoundary

section InnerParallel

variable {X : Type*} [PseudoMetricSpace X]

/-- The open `t`-inner parallel set `Ω_t = {x ∈ Ω | t < δ_Ω(x)}` of a subset `Ω ⊆ X`, defined
via `Metric.boundaryDist`. -/
def innerParallelSet (Ω : Set X) (t : ℝ) : Set X :=
  {x ∈ Ω | t < Metric.boundaryDist Ω x}

/-- Definitional unfolding of `ConvexBoundary.innerParallelSet`. -/
theorem innerParallelSet_def (Ω : Set X) (t : ℝ) :
    innerParallelSet Ω t = {x ∈ Ω | t < Metric.boundaryDist Ω x} := by
  rw [innerParallelSet]

/-- Membership criterion for `ConvexBoundary.innerParallelSet`. -/
@[simp, grind =]
theorem mem_innerParallelSet {Ω : Set X} {t : ℝ} {x : X} :
    x ∈ innerParallelSet Ω t ↔ x ∈ Ω ∧ t < Metric.boundaryDist Ω x := by
  rw [innerParallelSet_def]; rfl

/-- Every inner parallel set `innerParallelSet Ω t` is contained in `Ω`. -/
theorem innerParallelSet_subset (Ω : Set X) (t : ℝ) : innerParallelSet Ω t ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- Inner parallel sets are antitone in the depth parameter `t : ℝ`. -/
theorem innerParallelSet_anti (Ω : Set X) : Antitone (innerParallelSet Ω) :=
  fun _ _ hst _ hx ↦ ⟨hx.1, lt_of_le_of_lt hst hx.2⟩

/-- For strictly negative depth `t < 0`, `innerParallelSet Ω t = Ω`. -/
theorem innerParallelSet_of_neg (Ω : Set X) {t : ℝ} (ht : t < 0) :
    innerParallelSet Ω t = Ω := by
  ext x
  simp only [mem_innerParallelSet, and_iff_left_iff_imp]
  intro _
  exact lt_of_lt_of_le ht (Metric.boundaryDist_nonneg Ω x)

/-- At `t = 0`, for an open set `Ω` with nonempty complement, `innerParallelSet Ω 0 = Ω`. -/
@[simp, grind =]
theorem innerParallelSet_zero_of_isOpen {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    innerParallelSet Ω 0 = Ω := by
  ext x
  simp only [mem_innerParallelSet, Metric.boundaryDist_pos_iff_of_isOpen hΩ hΩc, and_self]

/-- For an open set `Ω`, every inner parallel set `innerParallelSet Ω t` is open. -/
theorem isOpen_innerParallelSet {Ω : Set X} (hΩ : IsOpen Ω) (t : ℝ) :
    IsOpen (innerParallelSet Ω t) :=
  hΩ.inter (isOpen_lt continuous_const (Metric.continuous_boundaryDist Ω))

/-- The inner parallel set of an open set `Ω : Opens X` bundled as an `Opens X`. -/
def innerParallelOpen (Ω : Opens X) (t : ℝ) : Opens X :=
  ⟨innerParallelSet (Ω : Set X) t, isOpen_innerParallelSet Ω.isOpen t⟩

/-- Coercion of `ConvexBoundary.innerParallelOpen` to `Set X`. -/
@[simp, grind =]
theorem coe_innerParallelOpen (Ω : Opens X) (t : ℝ) :
    (innerParallelOpen Ω t : Set X) = innerParallelSet (Ω : Set X) t := by
  rw [innerParallelOpen]; rfl

/-- Membership criterion for `ConvexBoundary.innerParallelOpen`. -/
@[simp, grind =]
theorem mem_innerParallelOpen {Ω : Opens X} {t : ℝ} {x : X} :
    x ∈ innerParallelOpen Ω t ↔ x ∈ (Ω : Set X) ∧ t < Metric.boundaryDist (Ω : Set X) x := by
  rw [← SetLike.mem_coe, coe_innerParallelOpen, mem_innerParallelSet]

/-- Closed-ball characterization of `innerParallelSet Ω t` for `Ω` with `Ωᶜ.Nonempty` and `t ≥ 0`:
`x ∈ Ω_t` if and only if `closedBall x (t + δ) ⊆ Ω` for some `δ > 0`. -/
theorem mem_innerParallelSet_iff_exists_closedBall {Ω : Set X}
    (hΩc : Ωᶜ.Nonempty) {t : ℝ} (ht : 0 ≤ t) {x : X} :
    x ∈ innerParallelSet Ω t ↔ ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x (t + δ) ⊆ Ω := by
  constructor
  · rintro ⟨_, hlt⟩
    refine ⟨(Metric.boundaryDist Ω x - t) / 2, half_pos (sub_pos.mpr hlt), fun y hy ↦ ?_⟩
    by_contra hyΩ
    have hle := Metric.boundaryDist_le_dist_of_notMem (x := x) hyΩ
    have hdist : dist x y ≤ t + (Metric.boundaryDist Ω x - t) / 2 := by
      simpa [Metric.mem_closedBall, dist_comm] using hy
    linarith
  · rintro ⟨δ, hδ, hsub⟩
    have hxΩ : x ∈ Ω := hsub (Metric.mem_closedBall_self (by linarith))
    refine ⟨hxΩ, ?_⟩
    have hle : t + δ ≤ Metric.boundaryDist Ω x := by
      rw [Metric.boundaryDist_def, Metric.le_infDist hΩc]
      intro y hy
      by_contra hlt
      exact hy (hsub (by rw [Metric.mem_closedBall, dist_comm]; exact (lt_of_not_ge hlt).le))
    linarith

/-- For `x ∈ innerParallelSet Ω t` with `0 ≤ t`, `closedBall x t ⊆ Ω` (requiring `Ωᶜ.Nonempty`). -/
theorem closedBall_subset_of_mem_innerParallelSet {Ω : Set X}
    (hΩc : Ωᶜ.Nonempty) {t : ℝ} (ht : 0 ≤ t) {x : X} (hx : x ∈ innerParallelSet Ω t) :
    Metric.closedBall x t ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (mem_innerParallelSet_iff_exists_closedBall hΩc ht).mp hx
  exact (Metric.closedBall_subset_closedBall (by linarith)).trans hsub

/-- For strictly positive depth `t > 0`, the closure of `innerParallelSet Ω t` is contained in
`Ω`. -/
theorem closure_innerParallelSet_subset {Ω : Set X} (hΩc : Ωᶜ.Nonempty)
    {t : ℝ} (ht : 0 < t) : closure (innerParallelSet Ω t) ⊆ Ω := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp hy t ht
  exact closedBall_subset_of_mem_innerParallelSet hΩc ht.le hx (Metric.mem_closedBall.mpr hxy.le)

/-- For strictly positive depth `t > 0`, the topological frontier of `innerParallelSet Ω t` is
contained in `Ω`. -/
theorem frontier_innerParallelSet_subset {Ω : Set X} (hΩc : Ωᶜ.Nonempty)
    {t : ℝ} (ht : 0 < t) : frontier (innerParallelSet Ω t) ⊆ Ω :=
  frontier_subset_closure.trans (closure_innerParallelSet_subset hΩc ht)

/-- For any open set `Ω` and `0 < t`, every point on `frontier (innerParallelSet Ω t)` satisfies
`Metric.boundaryDist Ω x = t`. -/
theorem boundaryDist_eq_of_mem_frontier_innerParallelSet {Ω : Set X} (hΩ : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) {t : ℝ} (ht : 0 < t) {x : X}
    (hx : x ∈ frontier (innerParallelSet Ω t)) :
    Metric.boundaryDist Ω x = t := by
  have hxΩ : x ∈ Ω := frontier_innerParallelSet_subset hΩc ht hx
  have hle : Metric.boundaryDist Ω x ≤ t := by
    by_contra hlt
    push Not at hlt
    exact hx.2 (by rw [(isOpen_innerParallelSet hΩ t).interior_eq]; exact ⟨hxΩ, hlt⟩)
  have hge : t ≤ Metric.boundaryDist Ω x := by
    have hsub : innerParallelSet Ω t ⊆ {y : X | t ≤ Metric.boundaryDist Ω y} :=
      fun _ hy ↦ hy.2.le
    exact closure_minimal hsub (isClosed_le continuous_const (Metric.continuous_boundaryDist Ω))
      hx.1
  exact le_antisymm hle hge

/-- For a bounded set `Ω` and `TauCeti.PDE.domainInradius Ω ≤ t`, `innerParallelSet Ω t = ∅`. -/
theorem innerParallelSet_eq_empty_of_domainInradius_le {Ω : Set X} (hΩ : Bornology.IsBounded Ω)
    {t : ℝ} (ht : TauCeti.PDE.domainInradius Ω ≤ t) : innerParallelSet Ω t = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hle := (TauCeti.PDE.boundaryDist_le_domainInradius hΩ hx.1).trans ht
  exact not_lt_of_ge hle hx.2

/-- For a nonempty set `Ω` and `t < TauCeti.PDE.domainInradius Ω`, `innerParallelSet Ω t` is
nonempty. -/
theorem innerParallelSet_nonempty_of_lt_domainInradius {Ω : Set X} (hΩ_ne : Ω.Nonempty)
    {t : ℝ} (ht : t < TauCeti.PDE.domainInradius Ω) :
    (innerParallelSet Ω t).Nonempty := by
  rw [TauCeti.PDE.domainInradius_def] at ht
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hΩ_ne.image _) ht
  exact ⟨x, hx, hlt⟩

end InnerParallel

section InnerParallelNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Convexity of inner parallel sets**: if `Ω` is convex in a real normed space `E`,
then `innerParallelSet Ω t` is convex for every `t : ℝ`. -/
theorem convex_innerParallelSet {Ω : Set E} (hΩ : Convex ℝ Ω) (_hΩ_open : IsOpen Ω) (t : ℝ) :
    Convex ℝ (innerParallelSet Ω t) := by
  by_cases hΩc : Ωᶜ.Nonempty
  · rcases lt_or_ge t 0 with ht | ht
    · rwa [innerParallelSet_of_neg Ω ht]
    · intro x hx y hy a b ha hb hab
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := (mem_innerParallelSet_iff_exists_closedBall hΩc ht).mp hx
      obtain ⟨δ₂, hδ₂, hsub₂⟩ := (mem_innerParallelSet_iff_exists_closedBall hΩc ht).mp hy
      refine (mem_innerParallelSet_iff_exists_closedBall hΩc ht).mpr
        ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
      set w : E := z - (a • x + b • y)
      have hw_norm : ‖w‖ ≤ t + min δ₁ δ₂ := by
        simpa [w, Metric.mem_closedBall, dist_eq_norm] using hz
      have hxw : x + w ∈ Metric.closedBall x (t + δ₁) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hw_norm.trans (add_le_add_right (min_le_left _ _) _)
      have hyw : y + w ∈ Metric.closedBall y (t + δ₂) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hw_norm.trans (add_le_add_right (min_le_right _ _) _)
      have hz_eq : z = a • (x + w) + b • (y + w) := by
        rw [smul_add, smul_add]
        calc z = (a • x + b • y) + w := by simp [w]
          _ = (a • x + b • y) + (a + b) • w := by rw [hab, one_smul]
          _ = (a • x + a • w) + (b • y + b • w) := by rw [add_smul]; abel
      rw [hz_eq]
      exact hΩ (hsub₁ hxw) (hsub₂ hyw) ha hb hab
  · have huniv : Ω = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hΩc)
    rcases lt_or_ge t 0 with ht | ht
    · rw [innerParallelSet_of_neg Ω ht]
      exact hΩ
    · have hempty : innerParallelSet Ω t = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        have hlt : t < 0 := by simpa [huniv] using hx.2
        linarith
      rw [hempty]
      exact convex_empty

end InnerParallelNormed

section InnerParallelPerimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Monotonicity of perimeter along inner parallel sets**: for any bounded open convex set
`Ω ⊆ E`, `t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)` is antitone on `ℝ`. -/
theorem perimeter_innerParallelSet_anti {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    Antitone (fun t : ℝ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)) := by
  intro t₁ t₂ hle
  have hconv : Convex ℝ (innerParallelSet Ω t₂) := convex_innerParallelSet hΩ hΩ_open t₂
  have hsub : innerParallelSet Ω t₂ ⊆ innerParallelSet Ω t₁ := innerParallelSet_anti Ω hle
  have hmeas : NullMeasurableSet (innerParallelSet Ω t₁) volume :=
    (isOpen_innerParallelSet hΩ_open t₁).measurableSet.nullMeasurableSet
  have hfin : volume (innerParallelSet Ω t₁) ≠ ∞ :=
    (hΩ_bdd.subset (innerParallelSet_subset Ω t₁)).measure_lt_top.ne
  exact hconv.perimeter_le_of_subset hsub hmeas hfin

/-- `AntitoneOn (Ici 0)` version of `ConvexBoundary.perimeter_innerParallelSet_anti`. -/
theorem perimeter_innerParallelSet_antitoneOn {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    AntitoneOn (fun t : ℝ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)) (Ici 0) :=
  (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).antitoneOn _

/-- For any bounded open convex set `Ω ⊆ E` and any `t : ℝ`,
`TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) ≤ TauCeti.perimeter volume ⊤ Ω`. -/
theorem perimeter_innerParallelSet_le {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (t : ℝ) :
    TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) ≤ TauCeti.perimeter volume ⊤ Ω :=
  (convex_innerParallelSet hΩ hΩ_open t).perimeter_le_of_subset (innerParallelSet_subset Ω t)
    hΩ_open.measurableSet.nullMeasurableSet hΩ_bdd.measure_lt_top.ne

/-- Boundary Hausdorff-measure monotonicity for inner parallel sets of a bounded open convex
set `Ω`. -/
theorem euclideanHausdorffMeasure_frontier_innerParallelSet_le {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (t : ℝ) :
    μHE[finrank ℝ E - 1] (frontier (innerParallelSet Ω t)) ≤
      μHE[finrank ℝ E - 1] (frontier Ω) := by
  rw [← (convex_innerParallelSet hΩ hΩ_open t).perimeter_eq_euclideanHausdorffMeasure_frontier
      (isOpen_innerParallelSet hΩ_open t),
    ← hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier hΩ_open]
  exact perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd t

end InnerParallelPerimeter

section EikonalAndGeneralCoarea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Eikonal equation a.e. on an open set**: for any open `Ω ⊆ E` with `Ωᶜ.Nonempty`,
`‖fderiv ℝ (Metric.boundaryDist Ω) x‖ = 1` almost everywhere on `Ω`. -/
theorem norm_fderiv_boundaryDist_ae_eq_one {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    (fun x : E ↦ ‖fderiv ℝ (Metric.boundaryDist Ω) x‖) =ᵐ[volume.restrict Ω] 1 := by
  have hae := TauCeti.norm_fderiv_infDist_ae_eq_indicator (μ := volume) hΩc
  have hcl : (closure Ωᶜ)ᶜ = Ω := by
    rw [hΩ_open.isClosed_compl.closure_eq, compl_compl]
  rw [hcl] at hae
  have hres : (fun x : E ↦ ‖fderiv ℝ (Metric.infDist · Ωᶜ) x‖) =ᵐ[volume.restrict Ω]
      Ω.indicator 1 := ae_restrict_of_ae hae
  filter_upwards [hres, ae_restrict_mem hΩ_open.measurableSet] with x hx hxΩ
  change ‖fderiv ℝ (Metric.boundaryDist Ω) x‖ = 1
  rw [show Metric.boundaryDist Ω = (Metric.infDist · Ωᶜ) from rfl, hx, indicator_of_mem hxΩ,
    Pi.one_apply]

/-- Extended-nonnegative norm form of the eikonal equation on an open set `Ω` with `Ωᶜ.Nonempty`. -/
theorem enorm_fderiv_boundaryDist_ae_eq_one {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    (fun x : E ↦ ‖fderiv ℝ (Metric.boundaryDist Ω) x‖ₑ) =ᵐ[volume.restrict Ω] 1 := by
  filter_upwards [norm_fderiv_boundaryDist_ae_eq_one hΩ_open hΩc] with x hx
  rw [← ofReal_norm]
  simp only [Pi.one_apply] at hx ⊢
  rw [hx, ENNReal.ofReal_one]

/-- **Variation measure of the boundary distance**: for any open `Ω : Opens E` with
`(Ω : Set E)ᶜ.Nonempty`, `TauCeti.variationMeasure volume Ω (Metric.boundaryDist Ω)` equals
`volume.comap ((↑) : Ω → E)`. -/
theorem variationMeasure_boundaryDist_eq (Ω : Opens E) (hΩc : (Ω : Set E)ᶜ.Nonempty) :
    TauCeti.variationMeasure volume Ω (Metric.boundaryDist (Ω : Set E)) =
      volume.comap ((↑) : Ω → E) := by
  set u : E → ℝ := Metric.boundaryDist (Ω : Set E)
  have hloc : LocallyIntegrableOn u Ω volume :=
    (Metric.continuous_boundaryDist (Ω : Set E)).continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet
  have hlip : LipschitzWith 1 u := Metric.lipschitzWith_one_boundaryDist (Ω : Set E)
  have htv (V : Opens E) (hV : V ≤ Ω) :
      TauCeti.totalVariationOn volume V u = volume (V : Set E) := by
    rw [(hlip.locallyLipschitz.locallyLipschitzOn (s := (V : Set E))
      ).totalVariationOn_eq_setLIntegral_enorm_fderiv]
    have hae := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV)
      (enorm_fderiv_boundaryDist_ae_eq_one Ω.isOpen hΩc)
    rw [lintegral_congr_ae hae]
    simp
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ := by
    intro K hK hKΩ
    obtain ⟨r, -, hKr⟩ := hK.isBounded.subset_ball_lt 0 0
    let U : Opens E := Ω ⊓ ⟨Metric.ball 0 r, isOpen_ball⟩
    refine ⟨U, fun x hx ↦ ⟨hKΩ hx, hKr hx⟩, ?_⟩
    rw [htv U inf_le_left]
    exact ((isBounded_ball.subset inter_subset_right).measure_lt_top).ne
  have hemb : IsOpenEmbedding ((↑) : Ω → E) := Ω.isOpen.isOpenEmbedding_subtypeVal
  have hme : MeasurableEmbedding ((↑) : Ω → E) := hemb.measurableEmbedding
  have : (volume.comap ((↑) : Ω → E)).OuterRegular :=
    Measure.OuterRegular.comap' volume hemb.continuous hme
  refine (TauCeti.eq_variationMeasure hloc hfin fun V hV ↦ ?_).symm
  rw [hme.comap_apply, htv V hV]
  congr 1
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hV hx⟩, hx, rfl⟩⟩

private lemma map_restrict_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {f : α → β} (hf : Measurable f) {B : Set β} (hB : MeasurableSet B) :
    (ν.restrict (f ⁻¹' B)).map f = (ν.map f).restrict B := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs),
    Measure.restrict_apply hs, Measure.map_apply hf (hs.inter hB), preimage_inter]

private lemma map_variationMeasure_indicator_boundaryDist (Ω : Opens E)
    (hΩ : Convex ℝ (Ω : Set E)) (hΩ_bdd : Bornology.IsBounded (Ω : Set E))
    (hΩc : (Ω : Set E)ᶜ.Nonempty) (t : ℝ) :
    (TauCeti.variationMeasure volume Ω
        ({x : E | t < Metric.boundaryDist (Ω : Set E) x}.indicator 1)).map ((↑) : Ω → E) =
      if t ∈ Ioo (0 : ℝ) (TauCeti.PDE.domainInradius (Ω : Set E)) then
        (μHE[finrank ℝ E - 1] : Measure E).restrict
          (frontier (innerParallelSet (Ω : Set E) t))
      else 0 := by
  set u : E → ℝ := Metric.boundaryDist (Ω : Set E)
  set s : Set E := innerParallelSet (Ω : Set E) t
  have hae : ({x : E | t < u x}.indicator (1 : E → ℝ)) =ᵐ[volume.restrict Ω]
      s.indicator (1 : E → ℝ) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    by_cases hlt : t < u x
    · have hxs : x ∈ s := ⟨hx, hlt⟩
      simp [hlt, hxs]
    · have hxs : x ∉ s := fun h ↦ hlt h.2
      simp [hlt, hxs]
  rw [TauCeti.variationMeasure_congr_ae hae]
  have hs_conv : Convex ℝ s := convex_innerParallelSet hΩ Ω.isOpen t
  have hs_open : IsOpen s := isOpen_innerParallelSet Ω.isOpen t
  have hs_bdd : Bornology.IsBounded s := hΩ_bdd.subset (innerParallelSet_subset (Ω : Set E) t)
  have hloc : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) (⊤ : Opens E) volume :=
    ((integrableOn_const hs_bdd.measure_lt_top.ne).integrable_indicator
      hs_open.measurableSet).locallyIntegrable.locallyIntegrableOn _
  have hfin : ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn volume U (s.indicator (1 : E → ℝ)) ≠ ∞ := by
    intro K _ _
    refine ⟨⊤, subset_univ K, ?_⟩
    rw [← TauCeti.perimeter_def]
    exact (hs_conv.perimeter_lt_top hs_bdd).ne
  have hincl : ((↑) : Ω → E) =
      ((↑) : (⊤ : Opens E) → E) ∘ Set.inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) :=
    rfl
  rw [hincl, ← Measure.map_map continuous_subtype_val.measurable
      (continuous_inclusion _).measurable,
    TauCeti.map_inclusion_variationMeasure hloc hfin (le_top : Ω ≤ ⊤)]
  refine Eq.trans (map_restrict_preimage _ continuous_subtype_val.measurable
      Ω.isOpen.measurableSet) ?_
  change ((TauCeti.variationMeasure volume ⊤ (s.indicator (1 : E → ℝ))).map
      ((↑) : (⊤ : Opens E) → E)).restrict (Ω : Set E) = _
  rw [hs_conv.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hs_open,
    Measure.restrict_restrict Ω.isOpen.measurableSet,
    show (Ω : Set E) ∩ frontier s = frontier s ∩ (Ω : Set E) from inter_comm _ _]
  split_ifs with ht
  · rw [inter_eq_left.mpr (frontier_innerParallelSet_subset hΩc ht.1)]
  · rw [mem_Ioo, not_and_or] at ht
    rcases ht with ht0 | htR
    · push Not at ht0
      have hs_eq : s = (Ω : Set E) := by
        rcases lt_or_eq_of_le ht0 with hlt | rfl
        · exact innerParallelSet_of_neg (Ω : Set E) hlt
        · exact innerParallelSet_zero_of_isOpen Ω.isOpen hΩc
      have hinter : frontier (Ω : Set E) ∩ (Ω : Set E) = ∅ := by
        refine eq_empty_of_forall_notMem fun x ⟨hx_fr, hx_mem⟩ ↦ ?_
        exact hx_fr.2 (Ω.isOpen.interior_eq.symm ▸ hx_mem)
      rw [hs_eq, hinter, Measure.restrict_empty]
    · push Not at htR
      have hs_eq : s = ∅ := innerParallelSet_eq_empty_of_domainInradius_le hΩ_bdd htR
      rw [hs_eq, frontier_empty, empty_inter, Measure.restrict_empty]

private lemma lintegral_eq_setLIntegral_boundary_innerParallelSet_measurable
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in Ω, h x ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
        ∫⁻ x in frontier (innerParallelSet Ω t), h x ∂μHE[finrank ℝ E - 1] := by
  let Ω_op : Opens E := ⟨Ω, hΩ_open⟩
  set u : E → ℝ := Metric.boundaryDist Ω
  have hloc : LocallyIntegrableOn u Ω_op volume :=
    (Metric.continuous_boundaryDist Ω).continuousOn.locallyIntegrableOn hΩ_open.measurableSet
  have hlip : LipschitzWith 1 u := Metric.lipschitzWith_one_boundaryDist Ω
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω_op : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ := by
    intro K hK hKΩ
    obtain ⟨r, -, hKr⟩ := hK.isBounded.subset_ball_lt 0 0
    let U : Opens E := Ω_op ⊓ ⟨Metric.ball 0 r, isOpen_ball⟩
    refine ⟨U, fun x hx ↦ ⟨hKΩ hx, hKr hx⟩, ?_⟩
    rw [(hlip.locallyLipschitz.locallyLipschitzOn (s := (U : Set E))
      ).totalVariationOn_eq_setLIntegral_enorm_fderiv]
    have hle : ∫⁻ x in (U : Set E), ‖fderiv ℝ u x‖ₑ ∂volume ≤
        ∫⁻ _ in (U : Set E), (1 : ℝ≥0∞) ∂volume := by
      refine setLIntegral_mono' U.isOpen.measurableSet fun x _ ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x))
    refine ne_top_of_le_ne_top ?_ hle
    rw [setLIntegral_const, one_mul]
    exact (isBounded_ball.subset inter_subset_right).measure_lt_top.ne
  rw [← lintegral_subtype_comap hΩ_open.measurableSet h]
  change ∫⁻ y : Ω_op, (h ∘ ((↑) : Ω_op → E)) y ∂volume.comap ((↑) : Ω_op → E) = _
  rw [← variationMeasure_boundaryDist_eq Ω_op hΩc]
  change ∫⁻ y : Ω_op, (h ∘ ((↑) : Ω_op → E)) y ∂TauCeti.variationMeasure volume Ω_op u = _
  rw [TauCeti.lintegral_variationMeasure_eq_lintegral_lintegral hloc hfin
      (hh.comp measurable_subtype_coe).aemeasurable]
  have hslice (t : ℝ) :
      (∫⁻ y : Ω_op, (h ∘ ((↑) : Ω_op → E)) y
        ∂TauCeti.variationMeasure volume Ω_op ({x : E | t < u x}.indicator 1)) =
      (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)).indicator
        (fun τ ↦ ∫⁻ x in frontier (innerParallelSet Ω τ), h x ∂μHE[finrank ℝ E - 1]) t := by
    change (∫⁻ y : Ω_op, h y
        ∂TauCeti.variationMeasure volume Ω_op ({x : E | t < u x}.indicator 1)) = _
    rw [← lintegral_map hh measurable_subtype_coe]
    have hmap := map_variationMeasure_indicator_boundaryDist Ω_op hΩ hΩ_bdd hΩc t
    change (TauCeti.variationMeasure volume Ω_op ({x : E | t < u x}.indicator 1)).map
        ((↑) : Ω_op → E) =
      if t ∈ Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω) then
        (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier (innerParallelSet Ω t))
      else 0 at hmap
    rw [hmap]
    by_cases ht : t ∈ Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)
    · simp [ht]
    · simp [ht]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo]

private lemma measurable_setLIntegral_boundary_innerParallelSet
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {h : E → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun t : ℝ ↦
      (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)).indicator
        (fun τ ↦ ∫⁻ x in frontier (innerParallelSet Ω τ), h x ∂μHE[finrank ℝ E - 1]) t := by
  let Ω_op : Opens E := ⟨Ω, hΩ_open⟩
  set u : E → ℝ := Metric.boundaryDist Ω
  have hum : AEMeasurable u (volume.restrict Ω_op) :=
    (Metric.continuous_boundaryDist Ω).aemeasurable
  have hmeas_var := TauCeti.measurable_variationMeasure_indicator_setOf_lt (Ω := Ω_op) hum
  have hmeas_int : Measurable fun ν : Measure Ω_op ↦ ∫⁻ y : Ω_op, h y ∂ν :=
    Measure.measurable_lintegral (hh.comp measurable_subtype_coe)
  have heq : (fun t : ℝ ↦ (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)).indicator
      (fun τ ↦ ∫⁻ x in frontier (innerParallelSet Ω τ), h x ∂μHE[finrank ℝ E - 1]) t) =
      fun t : ℝ ↦ ∫⁻ y : Ω_op, h y
        ∂TauCeti.variationMeasure volume Ω_op ({x : E | t < u x}.indicator 1) := by
    ext t
    rw [← lintegral_map hh measurable_subtype_coe]
    have hmap := map_variationMeasure_indicator_boundaryDist Ω_op hΩ hΩ_bdd hΩc t
    change (TauCeti.variationMeasure volume Ω_op ({x : E | t < u x}.indicator 1)).map
        ((↑) : Ω_op → E) =
      if t ∈ Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω) then
        (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier (innerParallelSet Ω t))
      else 0 at hmap
    rw [hmap]
    by_cases ht : t ∈ Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω) <;> simp [ht]
  rw [heq]
  exact hmeas_int.comp hmeas_var

private lemma ae_measure_frontier_innerParallelSet_null_of_volume_null
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {N : Set E} (hN_meas : MeasurableSet N) (hN_vol : volume N = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)),
      μHE[finrank ℝ E - 1] (frontier (innerParallelSet Ω t) ∩ N) = 0 := by
  have hco := lintegral_eq_setLIntegral_boundary_innerParallelSet_measurable hΩ hΩ_open hΩ_bdd hΩc
    (measurable_one.indicator hN_meas)
  have hzero_lhs : ∫⁻ x in Ω, N.indicator (1 : E → ℝ≥0∞) x ∂volume = 0 := by
    rw [setLIntegral_indicator hN_meas]
    simp [measure_mono_null inter_subset_left hN_vol]
  have hval (t : ℝ) :
      ∫⁻ x in frontier (innerParallelSet Ω t), N.indicator (1 : E → ℝ≥0∞) x
        ∂μHE[finrank ℝ E - 1] =
      μHE[finrank ℝ E - 1] (frontier (innerParallelSet Ω t) ∩ N) := by
    rw [setLIntegral_indicator hN_meas]
    simp [inter_comm]
  have hmeas_ind := measurable_setLIntegral_boundary_innerParallelSet hΩ hΩ_open hΩ_bdd hΩc
    (measurable_one.indicator hN_meas)
  have hzero_rhs : ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
      μHE[finrank ℝ E - 1] (frontier (innerParallelSet Ω t) ∩ N) ∂volume = 0 := by
    simpa [hval, hzero_lhs] using hco.symm
  have hae_meas : AEMeasurable
      (fun t ↦ μHE[finrank ℝ E - 1] (frontier (innerParallelSet Ω t) ∩ N))
      (volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))) := by
    have hcongr : (fun t : ℝ ↦ (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)).indicator
        (fun τ ↦ ∫⁻ x in frontier (innerParallelSet Ω τ), N.indicator (1 : E → ℝ≥0∞) x
          ∂μHE[finrank ℝ E - 1]) t) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))]
        fun t ↦ μHE[finrank ℝ E - 1] (frontier (innerParallelSet Ω t) ∩ N) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [indicator_of_mem ht, hval]
    exact hmeas_ind.aemeasurable.congr hcongr
  exact (lintegral_eq_zero_iff' hae_meas).mp hzero_rhs

/-- **General nonnegative boundary coarea formula**: for any bounded open convex set `Ω ⊆ E` with
`Ωᶜ.Nonempty`, `R = TauCeti.PDE.domainInradius Ω`, and any `h : E → ℝ≥0∞` that is `AEMeasurable`
on `volume.restrict Ω`, the volume integral equals
`∫⁻ t in Ioo 0 R, ∫⁻ x in frontier (innerParallelSet Ω t), h x ∂μHE[dim E - 1]`. -/
theorem lintegral_eq_setLIntegral_boundary_innerParallelSet
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {h : E → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict Ω)) :
    ∫⁻ x in Ω, h x ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
        ∫⁻ x in frontier (innerParallelSet Ω t), h x ∂μHE[finrank ℝ E - 1] := by
  let h₀ : E → ℝ≥0∞ := hh.mk h
  have hh₀ : Measurable h₀ := hh.measurable_mk
  have hae_eq : h =ᵐ[volume.restrict Ω] h₀ := hh.ae_eq_mk
  let S₀ : Set E := {x ∈ Ω | h x ≠ h₀ x}
  have hS₀_null : volume S₀ = 0 := by
    have hres : volume.restrict Ω {x : E | h x ≠ h₀ x} = 0 := ae_iff.mp hae_eq
    rw [Measure.restrict_apply₀'] at hres
    · refine le_antisymm ?_ zero_le
      calc volume S₀ ≤ volume ({x : E | h x ≠ h₀ x} ∩ Ω) :=
            measure_mono fun x hx ↦ ⟨hx.2, hx.1⟩
        _ = 0 := hres
    · exact hΩ_open.measurableSet.nullMeasurableSet
  let N : Set E := toMeasurable volume S₀
  have hN_sub : S₀ ⊆ N := subset_toMeasurable volume S₀
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume S₀
  have hN_vol : volume N = 0 := (measure_toMeasurable S₀).trans hS₀_null
  have hae_t := ae_measure_frontier_innerParallelSet_null_of_volume_null
    hΩ hΩ_open hΩ_bdd hΩc hN_meas hN_vol
  have hae_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)),
      ∫⁻ x in frontier (innerParallelSet Ω t), h x ∂μHE[finrank ℝ E - 1] =
      ∫⁻ x in frontier (innerParallelSet Ω t), h₀ x ∂μHE[finrank ℝ E - 1] := by
    filter_upwards [hae_t, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    refine lintegral_congr_ae ?_
    have hsub_fr : frontier (innerParallelSet Ω t) ⊆ Ω :=
      frontier_innerParallelSet_subset hΩc ht_mem.1
    have hnull_fr : (μHE[finrank ℝ E - 1].restrict (frontier (innerParallelSet Ω t))) N = 0 := by
      rw [Measure.restrict_apply hN_meas, inter_comm]
      exact ht
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet,
      measure_eq_zero_iff_ae_notMem.mp hnull_fr] with x hx_fr hxN
    by_contra hne
    exact hxN (hN_sub ⟨hsub_fr hx_fr, hne⟩)
  calc ∫⁻ x in Ω, h x ∂volume
      = ∫⁻ x in Ω, h₀ x ∂volume := lintegral_congr_ae hae_eq
    _ = ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
          ∫⁻ x in frontier (innerParallelSet Ω t), h₀ x ∂μHE[finrank ℝ E - 1] :=
        lintegral_eq_setLIntegral_boundary_innerParallelSet_measurable
          hΩ hΩ_open hΩ_bdd hΩc hh₀
    _ = ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
          ∫⁻ x in frontier (innerParallelSet Ω t), h x ∂μHE[finrank ℝ E - 1] :=
        lintegral_congr_ae (ae_eq_symm hae_slice)

/-- **Bochner boundary coarea formula**: for any bounded open convex set `Ω ⊆ E` with
`Ωᶜ.Nonempty`, `R = TauCeti.PDE.domainInradius Ω`, and `h : E → ℝ` with `IntegrableOn h Ω volume`,
`h` is integrable on `frontier (innerParallelSet Ω t)` for almost every `t ∈ (0, R)` and
`∫ x in Ω, h x` equals
`∫ t in 0..R, ∫ x in frontier (innerParallelSet Ω t), h x ∂μHE[dim E - 1]`. -/
theorem setIntegral_eq_intervalIntegral_frontier_innerParallelSet
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {h : E → ℝ} (hh : IntegrableOn h Ω volume) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)),
      IntegrableOn h (frontier (innerParallelSet Ω t)) μHE[finrank ℝ E - 1]) ∧
    ∫ x in Ω, h x ∂volume =
      ∫ t in (0 : ℝ)..TauCeti.PDE.domainInradius Ω,
        ∫ x in frontier (innerParallelSet Ω t), h x ∂μHE[finrank ℝ E - 1] := by
  let h₀ : E → ℝ := hh.aestronglyMeasurable.mk h
  have hh₀_meas : Measurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_eq : h =ᵐ[volume.restrict Ω] h₀ := hh.aestronglyMeasurable.ae_eq_mk
  let S₀ : Set E := {x ∈ Ω | h x ≠ h₀ x}
  have hS₀_null : volume S₀ = 0 := by
    have hres : volume.restrict Ω {x : E | h x ≠ h₀ x} = 0 := ae_iff.mp hae_eq
    rw [Measure.restrict_apply₀'] at hres
    · refine le_antisymm ?_ zero_le
      calc volume S₀ ≤ volume ({x : E | h x ≠ h₀ x} ∩ Ω) :=
            measure_mono fun x hx ↦ ⟨hx.2, hx.1⟩
        _ = 0 := hres
    · exact hΩ_open.measurableSet.nullMeasurableSet
  let N : Set E := toMeasurable volume S₀
  have hN_sub : S₀ ⊆ N := subset_toMeasurable volume S₀
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume S₀
  have hN_vol : volume N = 0 := (measure_toMeasurable S₀).trans hS₀_null
  have hae_t := ae_measure_frontier_innerParallelSet_null_of_volume_null
    hΩ hΩ_open hΩ_bdd hΩc hN_meas hN_vol
  let hp : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h₀ x)
  let hn : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (-h₀ x)
  have hhp_meas : Measurable hp := hh₀_meas.ennreal_ofReal
  have hhn_meas : Measurable hn := hh₀_meas.neg.ennreal_ofReal
  have hh₀_int : IntegrableOn h₀ Ω volume := hh.congr_fun_ae hae_eq
  have hhp_lt : ∫⁻ x in Ω, hp x ∂volume < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' hΩ_open.measurableSet fun x _ ↦ ?_) hh₀_int.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hhn_lt : ∫⁻ x in Ω, hn x ∂volume < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' hΩ_open.measurableSet fun x _ ↦ ?_) hh₀_int.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hco_p := lintegral_eq_setLIntegral_boundary_innerParallelSet_measurable
    hΩ hΩ_open hΩ_bdd hΩc hhp_meas
  have hco_n := lintegral_eq_setLIntegral_boundary_innerParallelSet_measurable
    hΩ hΩ_open hΩ_bdd hΩc hhn_meas
  let Ip : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ x in frontier (innerParallelSet Ω t), hp x ∂μHE[finrank ℝ E - 1]
  let In : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ x in frontier (innerParallelSet Ω t), hn x ∂μHE[finrank ℝ E - 1]
  have hIp_meas :
      AEMeasurable Ip (volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))) := by
    have hcongr : (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)).indicator Ip =ᵐ[
        volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))] Ip := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact indicator_of_mem ht Ip
    exact (measurable_setLIntegral_boundary_innerParallelSet
      hΩ hΩ_open hΩ_bdd hΩc hhp_meas).aemeasurable.congr hcongr
  have hIn_meas :
      AEMeasurable In (volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))) := by
    have hcongr : (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)).indicator In =ᵐ[
        volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))] In := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact indicator_of_mem ht In
    exact (measurable_setLIntegral_boundary_innerParallelSet
      hΩ hΩ_open hΩ_bdd hΩc hhn_meas).aemeasurable.congr hcongr
  have hae_p_lt :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)), Ip t < ∞ :=
    ae_lt_top' hIp_meas (hco_p ▸ hhp_lt).ne
  have hae_n_lt :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)), In t < ∞ :=
    ae_lt_top' hIn_meas (hco_n ▸ hhn_lt).ne
  have hae_int : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)),
      IntegrableOn h (frontier (innerParallelSet Ω t)) μHE[finrank ℝ E - 1] := by
    filter_upwards [hae_t, hae_p_lt, hae_n_lt, ae_restrict_mem measurableSet_Ioo]
      with t ht hpt hnt ht_mem
    have hsub_fr : frontier (innerParallelSet Ω t) ⊆ Ω :=
      frontier_innerParallelSet_subset hΩc ht_mem.1
    have hnull_fr : (μHE[finrank ℝ E - 1].restrict (frontier (innerParallelSet Ω t))) N = 0 := by
      rw [Measure.restrict_apply hN_meas, inter_comm]
      exact ht
    have hae_h_h₀ : h =ᵐ[μHE[finrank ℝ E - 1].restrict (frontier (innerParallelSet Ω t))] h₀ := by
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet,
        measure_eq_zero_iff_ae_notMem.mp hnull_fr] with x hx_fr hxN
      by_contra hne
      exact hxN (hN_sub ⟨hsub_fr hx_fr, hne⟩)
    refine ⟨hh₀_meas.aestronglyMeasurable.congr hae_h_h₀.symm, ?_⟩
    rw [hasFiniteIntegral_congr hae_h_h₀]
    change ∫⁻ x in frontier (innerParallelSet Ω t), ‖h₀ x‖ₑ ∂μHE[finrank ℝ E - 1] < ∞
    have hle_sum : ∫⁻ x in frontier (innerParallelSet Ω t), ‖h₀ x‖ₑ ∂μHE[finrank ℝ E - 1] ≤
        Ip t + In t := by
      rw [← lintegral_add_left hhp_meas]
      refine setLIntegral_mono' isClosed_frontier.measurableSet fun x _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total (h₀ x) 0 with hle | hge
      · rw [abs_of_nonpos hle, show hp x = 0 from ENNReal.ofReal_of_nonpos hle, zero_add]
      · rw [abs_of_nonneg hge, show hn x = 0 from ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hge),
          add_zero]
    exact hle_sum.trans_lt (ENNReal.add_lt_top.mpr ⟨hpt, hnt⟩)
  refine ⟨hae_int, ?_⟩
  have hI_p :
      IntegrableOn (fun t ↦ (Ip t).toReal) (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)) volume :=
    ⟨hIp_meas.ennreal_toReal.aestronglyMeasurable, by
      rw [hasFiniteIntegral_def]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_) (hco_p ▸ hhp_lt)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le⟩
  have hI_n :
      IntegrableOn (fun t ↦ (In t).toReal) (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)) volume :=
    ⟨hIn_meas.ennreal_toReal.aestronglyMeasurable, by
      rw [hasFiniteIntegral_def]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_) (hco_n ▸ hhn_lt)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le⟩
  have hae_diff : (fun t ↦ ∫ x in frontier (innerParallelSet Ω t), h x ∂μHE[finrank ℝ E - 1]) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))]
      fun t ↦ (Ip t).toReal - (In t).toReal := by
    filter_upwards [hae_t, hae_p_lt, hae_n_lt, hae_int, ae_restrict_mem measurableSet_Ioo]
      with t ht hpt hnt hint_h ht_mem
    have hsub_fr : frontier (innerParallelSet Ω t) ⊆ Ω :=
      frontier_innerParallelSet_subset hΩc ht_mem.1
    have hnull_fr : (μHE[finrank ℝ E - 1].restrict (frontier (innerParallelSet Ω t))) N = 0 := by
      rw [Measure.restrict_apply hN_meas, inter_comm]
      exact ht
    have hae_h_h₀ : h =ᵐ[μHE[finrank ℝ E - 1].restrict (frontier (innerParallelSet Ω t))] h₀ := by
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet,
        measure_eq_zero_iff_ae_notMem.mp hnull_fr] with x hx_fr hxN
      by_contra hne
      exact hxN (hN_sub ⟨hsub_fr hx_fr, hne⟩)
    have hint_h₀ : IntegrableOn h₀ (frontier (innerParallelSet Ω t)) μHE[finrank ℝ E - 1] :=
      hint_h.congr_fun_ae hae_h_h₀
    rw [integral_congr_ae hae_h_h₀]
    simpa [Ip, In, hp, hn] using integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_h₀
  rw [intervalIntegral.integral_of_le (TauCeti.PDE.domainInradius_nonneg Ω),
    integral_Ioc_eq_integral_Ioo, integral_congr_ae hae_diff, integral_sub hI_p hI_n,
    integral_toReal hIp_meas hae_p_lt, integral_toReal hIn_meas hae_n_lt, ← hco_p, ← hco_n,
    integral_congr_ae hae_eq,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh₀_int]

end EikonalAndGeneralCoarea

end ConvexBoundary

end
