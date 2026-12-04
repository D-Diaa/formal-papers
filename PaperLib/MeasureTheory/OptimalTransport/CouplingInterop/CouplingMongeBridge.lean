module

public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Gluing
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Monge

/-!
# Interoperability Bridge for TauCeti Optimal-Transport Couplings and Monge Maps

Canonical cross-stack interoperability layer bridging raw `MeasureTheory.Measure` marginal
conditions, bundled `TauCeti.Coupling` probability couplings, gluing composition, and
deterministic Monge transport plans (`TauCeti.graphPlan` and `TauCeti.mongeCost`):

1. **Bidirectional marginal characterizations**: equivalences between `TauCeti.IsCoupling`,
   pushforward marginal equations (`π.map Prod.fst = μ ∧ π.map Prod.snd = ν`), rectangle
   evaluations, `MeasurePreserving` projections, Lebesgue integral marginal preservation, and
   an explicit equivalence `couplingEquivSubtype` between `TauCeti.Coupling μ ν` and raw
   coupled measures.
2. **Product, diagonal, symmetrized, and pushforward constructors**: bundled `diagonalCoupling`,
   `symmetrizedCoupling`, `mapCoupling`, and `swapCouplingEquiv` on `TauCeti.Coupling`, with full
   functoriality (`mapCoupling_id_toMeasure`, `mapCoupling_comp_toMeasure`, `mapCoupling_swap`,
   `mapCoupling_prod`), zero-cost optimality of the diagonal coupling
   (`diagonalCoupling_zero_cost`), and exact product/symmetrized cost identities.
3. **Gluing-compatible composition**: coupling composition on `StandardBorelSpace` and countable
   intermediate spaces with subadditive cost transfer (`exists_glued_coupling_lintegral_le`),
   plus deterministic gluing with a Monge transport map (`glue_deterministic_marginal_eq`).
4. **Monge-map-to-coupling equivalence and cost identities**: `mongeMap_induces_coupling`,
   exact graph-plan cost identities (`lintegral_mongeMap_coupling_eq`), Kantorovich-optimality
   characterization (`mongeMap_isOptimalCoupling_iff`), and `p`-Wasserstein Monge-cost bridges.
5. **Non-vacuity and sharpness witnesses**: concrete couplings on `Bool` and `ℝ` exhibiting
   diagonal zero-cost optimality, strict suboptimality of the product coupling, and a
   deterministic involution Monge map attaining positive optimal cost.

## Main declarations

* `MeasureTheory.OptimalTransport.CouplingInterop.isCoupling_iff_marginal_fst_snd`
* `MeasureTheory.OptimalTransport.CouplingInterop.isCoupling_iff_measurePreserving_fst_snd`
* `MeasureTheory.OptimalTransport.CouplingInterop.couplingEquivSubtype`
* `MeasureTheory.OptimalTransport.CouplingInterop.diagonalCoupling_zero_cost`
* `MeasureTheory.OptimalTransport.CouplingInterop.diagonalProbabilityCoupling`
* `MeasureTheory.OptimalTransport.CouplingInterop.symmetrizedCoupling`
* `MeasureTheory.OptimalTransport.CouplingInterop.mapCoupling`
* `MeasureTheory.OptimalTransport.CouplingInterop.exists_glued_coupling_lintegral_le`
* `MeasureTheory.OptimalTransport.CouplingInterop.mongeMap_induces_coupling`
* `MeasureTheory.OptimalTransport.CouplingInterop.lintegral_mongeMap_coupling_eq`
* `MeasureTheory.OptimalTransport.CouplingInterop.mongeMap_isOptimalCoupling_iff`
* `MeasureTheory.OptimalTransport.CouplingInterop.wassersteinEDist_rpow_eq_mongeCost_bridge`
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace MeasureTheory.OptimalTransport.CouplingInterop

section MarginalCharacterizations

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}

/-- A product measure `π` is a `TauCeti.IsCoupling` of `μ` and `ν` if and only if its pushforwards
along `Prod.fst` and `Prod.snd` equal `μ` and `ν` respectively. -/
theorem isCoupling_iff_marginal_fst_snd :
    TauCeti.IsCoupling π μ ν ↔ π.map Prod.fst = μ ∧ π.map Prod.snd = ν :=
  ⟨fun h ↦ ⟨h.fst_eq, h.snd_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Marginal characterization of `TauCeti.IsCoupling` via `MeasurePreserving` projections. -/
theorem isCoupling_iff_measurePreserving_fst_snd :
    TauCeti.IsCoupling π μ ν ↔
      MeasurePreserving Prod.fst π μ ∧ MeasurePreserving Prod.snd π ν :=
  ⟨fun h ↦ ⟨h.measurePreserving_fst, h.measurePreserving_snd⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.map_eq, h2.map_eq⟩⟩

/-- Marginal characterization of `TauCeti.IsCoupling` via measurable cylinder rectangles
`s ×ˢ univ` and `univ ×ˢ t`. -/
theorem isCoupling_iff_measure_prod_univ_and_univ_prod :
    TauCeti.IsCoupling π μ ν ↔
      (∀ s : Set X, MeasurableSet s → π (s ×ˢ univ) = μ s) ∧
      (∀ t : Set Y, MeasurableSet t → π (univ ×ˢ t) = ν t) :=
  ⟨fun h ↦ ⟨fun _ hs ↦ h.measure_prod_univ hs, fun _ ht ↦ h.measure_univ_prod ht⟩,
    fun ⟨h1, h2⟩ ↦ TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod h1 h2⟩

/-- Marginal characterization of `TauCeti.IsCoupling` via Lebesgue integrals of measurable test
functions depending on a single coordinate. -/
theorem isCoupling_iff_forall_lintegral_comp :
    TauCeti.IsCoupling π μ ν ↔
      (∀ f : X → ℝ≥0∞, Measurable f → ∫⁻ z, f z.1 ∂π = ∫⁻ x, f x ∂μ) ∧
      (∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ z, g z.2 ∂π = ∫⁻ y, g y ∂ν) := by
  constructor
  · intro h
    exact ⟨fun f hf ↦ h.lintegral_comp_fst hf.aemeasurable,
      fun g hg ↦ h.lintegral_comp_snd hg.aemeasurable⟩
  · rintro ⟨hf, hg⟩
    rw [isCoupling_iff_measure_prod_univ_and_univ_prod]
    refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 := hf (s.indicator fun _ ↦ (1 : ℝ≥0∞)) (measurable_const.indicator hs)
      have hset : (fun z : X × Y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1) =
          (s ×ˢ (univ : Set Y)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ⟨x, y⟩
        by_cases hx : x ∈ s <;> simp [hx]
      rw [hset, lintegral_indicator (hs.prod MeasurableSet.univ),
        lintegral_indicator hs] at h1
      simpa using h1
    · have h2 := hg (t.indicator fun _ ↦ (1 : ℝ≥0∞)) (measurable_const.indicator ht)
      have hset : (fun z : X × Y ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2) =
          ((univ : Set X) ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ⟨x, y⟩
        by_cases hy : y ∈ t <;> simp [hy]
      rw [hset, lintegral_indicator (MeasurableSet.univ.prod ht),
        lintegral_indicator ht] at h2
      simpa using h2

/-- Bundled probability couplings `TauCeti.Coupling μ ν` are in canonical bijection with raw
measures `π : Measure (X × Y)` satisfying `TauCeti.IsCoupling π μ.toMeasure ν.toMeasure`. -/
noncomputable def couplingEquivSubtype (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    TauCeti.Coupling μ ν ≃
      {π : Measure (X × Y) // TauCeti.IsCoupling π μ.toMeasure ν.toMeasure} where
  toFun π := ⟨π.1.toMeasure, π.2⟩
  invFun π := ⟨⟨π.1, π.2.isProbabilityMeasure⟩, π.2⟩
  left_inv π := by
    apply TauCeti.Coupling.ext
    rfl
  right_inv π := by
    apply Subtype.ext
    rfl

/-- Evaluation of `couplingEquivSubtype` extracts the underlying raw measure. -/
@[simp]
theorem couplingEquivSubtype_apply (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : TauCeti.Coupling μ ν) :
    ((couplingEquivSubtype μ ν π :
      {ρ : Measure (X × Y) // TauCeti.IsCoupling ρ μ.toMeasure ν.toMeasure}) : Measure (X × Y)) =
      π.1.toMeasure := by
  rfl

/-- Evaluation of `(couplingEquivSubtype μ ν).symm` preserves the underlying raw measure. -/
@[simp]
theorem couplingEquivSubtype_symm_apply (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : {ρ : Measure (X × Y) // TauCeti.IsCoupling ρ μ.toMeasure ν.toMeasure}) :
    ((couplingEquivSubtype μ ν).symm π).1.toMeasure = π.1 := by
  rfl

/-- Coordinate swap defines a canonical equivalence between `TauCeti.Coupling μ ν` and
`TauCeti.Coupling ν μ`. -/
noncomputable def swapCouplingEquiv (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    TauCeti.Coupling μ ν ≃ TauCeti.Coupling ν μ where
  toFun := TauCeti.Coupling.swap
  invFun := TauCeti.Coupling.swap
  left_inv := TauCeti.Coupling.swap_swap
  right_inv := TauCeti.Coupling.swap_swap

/-- Forward evaluation of `swapCouplingEquiv`. -/
@[simp]
theorem swapCouplingEquiv_apply (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : TauCeti.Coupling μ ν) :
    swapCouplingEquiv μ ν π = π.swap := by
  rfl

/-- Inverse evaluation of `swapCouplingEquiv`. -/
@[simp]
theorem swapCouplingEquiv_symm_apply (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : TauCeti.Coupling ν μ) :
    (swapCouplingEquiv μ ν).symm π = π.swap := by
  rfl

end MarginalCharacterizations

section DiagonalProductSymmetrized

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

/-- Any cost function that is almost-everywhere measurable with respect to `μ.diagonalCoupling`
and vanishes along the diagonal has zero integral against `μ.diagonalCoupling`. -/
theorem diagonalCoupling_zero_cost {μ : Measure X} {c : X × X → ℝ≥0∞}
    (hc_meas : AEMeasurable c μ.diagonalCoupling)
    (hc_diag : ∀ x : X, c (x, x) = 0) :
    ∫⁻ z, c z ∂μ.diagonalCoupling = 0 := by
  have hdiag : μ.diagonalCoupling = μ.map (fun x : X ↦ (x, x)) :=
    μ.measurePreserving_diagonal.map_eq.symm
  rw [hdiag] at hc_meas ⊢
  rw [lintegral_map' hc_meas (measurable_id.prodMk measurable_id).aemeasurable]
  simp [hc_diag]

/-- Any cost vanishing along the diagonal has zero optimal transport cost from `μ` to `μ`, and
`μ.diagonalCoupling` is an optimal coupling. -/
theorem isOptimalCoupling_diagonalCoupling {c : X × X → ℝ≥0∞} {μ : Measure X}
    (hc_meas : AEMeasurable c μ.diagonalCoupling) (hc_diag : ∀ x : X, c (x, x) = 0) :
    TauCeti.IsOptimalCoupling c μ.diagonalCoupling μ μ := by
  rw [TauCeti.isOptimalCoupling_iff]
  refine ⟨μ.isCoupling_diagonalCoupling, fun σ _ ↦ ?_⟩
  rw [diagonalCoupling_zero_cost hc_meas hc_diag]
  exact zero_le

/-- Optimal transport cost from `μ` to itself vanishes whenever the cost vanishes on the
diagonal. -/
theorem transportCost_self_eq_zero_of_diag_zero {c : X × X → ℝ≥0∞} {μ : Measure X}
    (hc_meas : AEMeasurable c μ.diagonalCoupling) (hc_diag : ∀ x : X, c (x, x) = 0) :
    TauCeti.transportCost c μ μ = 0 := by
  have hopt := isOptimalCoupling_diagonalCoupling hc_meas hc_diag
  rw [← hopt.lintegral_eq, diagonalCoupling_zero_cost hc_meas hc_diag]

/-- The bundled diagonal coupling of a probability measure `μ : ProbabilityMeasure X` with
itself. -/
noncomputable def diagonalProbabilityCoupling (μ : ProbabilityMeasure X) :
    TauCeti.Coupling μ μ :=
  ⟨⟨μ.toMeasure.diagonalCoupling, inferInstance⟩, μ.toMeasure.isCoupling_diagonalCoupling⟩

/-- The underlying raw measure of `diagonalProbabilityCoupling μ` is
`μ.toMeasure.diagonalCoupling`. -/
@[simp]
theorem diagonalProbabilityCoupling_toMeasure (μ : ProbabilityMeasure X) :
    (diagonalProbabilityCoupling μ).1.toMeasure = μ.toMeasure.diagonalCoupling := by
  rfl

/-- The diagonal coupling is invariant under coordinate swap. -/
@[simp]
theorem swap_diagonalProbabilityCoupling (μ : ProbabilityMeasure X) :
    (diagonalProbabilityCoupling μ).swap = diagonalProbabilityCoupling μ := by
  apply TauCeti.Coupling.ext
  rw [TauCeti.Coupling.coe_swap, ProbabilityMeasure.toMeasure_map,
    diagonalProbabilityCoupling_toMeasure, ← μ.toMeasure.measurePreserving_diagonal.map_eq,
    Measure.map_map measurable_swap (by fun_prop)]
  rfl

/-- The integral of a measurable cost against the independent product coupling evaluates by Tonelli
to the iterated integral over the two marginals. -/
theorem lintegral_prodCoupling {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ∫⁻ z, c z ∂(TauCeti.Coupling.prod μ ν).1.toMeasure =
      ∫⁻ x, ∫⁻ y, c (x, y) ∂ν.toMeasure ∂μ.toMeasure := by
  simp only [TauCeti.Coupling.coe_prod, ProbabilityMeasure.toMeasure_prod]
  exact lintegral_prod c hc.aemeasurable

/-- Transport cost between probability measures is bounded above by the product-coupling expected
cost. -/
theorem transportCost_le_lintegral_prod {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.transportCost c μ ν ≤ ∫⁻ x, ∫⁻ y, c (x, y) ∂ν ∂μ := by
  calc
    TauCeti.transportCost c μ ν ≤ ∫⁻ z, c z ∂(μ.prod ν) :=
      TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) c
    _ = ∫⁻ x, ∫⁻ y, c (x, y) ∂ν ∂μ := lintegral_prod c hc.aemeasurable

/-- Symmetrization of a raw measure on `X × X`: `(1/2) • π + (1/2) • π.map Prod.swap`. -/
noncomputable def symmetrizedCoupling (π : Measure (X × X)) : Measure (X × X) :=
  (2⁻¹ : ℝ≥0∞) • π + (2⁻¹ : ℝ≥0∞) • π.map Prod.swap

/-- Definitional unfolding of `symmetrizedCoupling`. -/
theorem symmetrizedCoupling_def (π : Measure (X × X)) :
    symmetrizedCoupling π = (2⁻¹ : ℝ≥0∞) • π + (2⁻¹ : ℝ≥0∞) • π.map Prod.swap := by
  rfl

/-- Symmetrizing a self-coupling of `μ` preserves both marginals. -/
theorem isCoupling_symmetrizedCoupling {π : Measure (X × X)} {μ : Measure X}
    (hπ : TauCeti.IsCoupling π μ μ) :
    TauCeti.IsCoupling (symmetrizedCoupling π) μ μ := by
  have h12 : ((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0)) = 1 := by
    ext
    norm_num
  have h := hπ.smul_add_smul hπ.swap h12
  simpa [symmetrizedCoupling_def, ENNReal.smul_def] using h

/-- Symmetrizing a general coupling of `μ` and `ν` yields a self-coupling of the midpoint measure
`(1/2) • μ + (1/2) • ν`. -/
theorem isCoupling_symmetrizedCoupling_midpoint {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.IsCoupling (symmetrizedCoupling π)
      ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν)
      ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) := by
  rw [symmetrizedCoupling_def]
  have h1 := hπ.smul (2⁻¹ : ℝ≥0∞)
  have h2 := hπ.swap.smul (2⁻¹ : ℝ≥0∞)
  have hadd := h1.add h2
  simpa [add_comm] using hadd

/-- `symmetrizedCoupling π` is invariant under coordinate swap. -/
@[simp]
theorem map_swap_symmetrizedCoupling (π : Measure (X × X)) :
    (symmetrizedCoupling π).map Prod.swap = symmetrizedCoupling π := by
  rw [symmetrizedCoupling_def, Measure.map_add _ _ measurable_swap,
    Measure.map_smul, Measure.map_smul,
    Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id, add_comm]
  · exact measurable_swap.aemeasurable
  · exact measurable_swap.aemeasurable

/-- For a symmetric measurable cost `c (x, y) = c (y, x)`, symmetrizing a coupling does not change
its expected transport cost. -/
theorem lintegral_symmetrizedCoupling_of_symm {π : Measure (X × X)} {c : X × X → ℝ≥0∞}
    (hc_meas : Measurable c) (hc_symm : ∀ x y : X, c (x, y) = c (y, x)) :
    ∫⁻ z, c z ∂symmetrizedCoupling π = ∫⁻ z, c z ∂π := by
  rw [symmetrizedCoupling_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_map hc_meas measurable_swap]
  have hswap : (fun z : X × X ↦ c z.swap) = c := by
    ext ⟨x, y⟩
    exact hc_symm y x
  rw [hswap, smul_eq_mul, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Bundled symmetrization of a self-coupling `π : TauCeti.Coupling μ μ`. -/
noncomputable def symmetrizedProbabilityCoupling {μ : ProbabilityMeasure X}
    (π : TauCeti.Coupling μ μ) : TauCeti.Coupling μ μ :=
  ⟨⟨symmetrizedCoupling π.1.toMeasure, (isCoupling_symmetrizedCoupling π.2).isProbabilityMeasure⟩,
    isCoupling_symmetrizedCoupling π.2⟩

/-- Underlying raw measure of `symmetrizedProbabilityCoupling`. -/
@[simp]
theorem symmetrizedProbabilityCoupling_toMeasure {μ : ProbabilityMeasure X}
    (π : TauCeti.Coupling μ μ) :
    (symmetrizedProbabilityCoupling π).1.toMeasure = symmetrizedCoupling π.1.toMeasure := by
  rfl

/-- `symmetrizedProbabilityCoupling` is fixed by coordinate swap. -/
@[simp]
theorem swap_symmetrizedProbabilityCoupling {μ : ProbabilityMeasure X}
    (π : TauCeti.Coupling μ μ) :
    (symmetrizedProbabilityCoupling π).swap = symmetrizedProbabilityCoupling π := by
  apply TauCeti.Coupling.ext
  rw [TauCeti.Coupling.coe_swap, ProbabilityMeasure.toMeasure_map,
    symmetrizedProbabilityCoupling_toMeasure]
  exact map_swap_symmetrizedCoupling _

/-- Pushforward of a bundled probability coupling along measurable maps `f : X → X'` and
`g : Y → Y'`. -/
noncomputable def mapCoupling {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g)
    (π : TauCeti.Coupling μ ν) :
    TauCeti.Coupling (μ.map f) (ν.map g) :=
  ⟨π.1.map (Prod.map f g), by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map]
    exact π.2.map hf hg⟩

/-- Underlying probability measure of `mapCoupling`. -/
@[simp]
theorem coe_mapCoupling {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g)
    (π : TauCeti.Coupling μ ν) :
    (mapCoupling hf hg π : ProbabilityMeasure (X' × Y')) = π.1.map (Prod.map f g) := by
  rfl

/-- Underlying raw measure of `mapCoupling`. -/
theorem mapCoupling_toMeasure {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g)
    (π : TauCeti.Coupling μ ν) :
    (mapCoupling hf hg π).1.toMeasure = π.1.toMeasure.map (Prod.map f g) := by
  simp [coe_mapCoupling, ProbabilityMeasure.toMeasure_map]

/-- Functorial identity law for `mapCoupling`: pushing forward along `(id, id)` leaves the
underlying measure unchanged. -/
theorem mapCoupling_id_toMeasure {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (π : TauCeti.Coupling μ ν) :
    (mapCoupling measurable_id measurable_id π).1.toMeasure = π.1.toMeasure := by
  simp [Prod.map_id]

/-- Functorial composition law for `mapCoupling` on underlying measures. -/
theorem mapCoupling_comp_toMeasure {X'' Y'' : Type*} [MeasurableSpace X''] [MeasurableSpace Y'']
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : X → X'} {g : Y → Y'} {f' : X' → X''} {g' : Y' → Y''}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (π : TauCeti.Coupling μ ν) :
    (mapCoupling hf' hg' (mapCoupling hf hg π)).1.toMeasure =
      (mapCoupling (hf'.comp hf) (hg'.comp hg) π).1.toMeasure := by
  simp only [mapCoupling_toMeasure,
    Measure.map_map (hf'.prodMap hg') (hf.prodMap hg)]
  rfl

/-- Pushing forward a product coupling along `(f, g)` yields the product of the pushed-forward
marginals. -/
@[simp]
theorem mapCoupling_prod {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g) :
    mapCoupling hf hg (TauCeti.Coupling.prod μ ν) =
      TauCeti.Coupling.prod (μ.map f) (ν.map g) := by
  apply TauCeti.Coupling.ext
  simp only [mapCoupling_toMeasure, TauCeti.Coupling.coe_prod,
    ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
  exact (Measure.map_prod_map μ.toMeasure ν.toMeasure hf hg).symm

/-- Pushing forward commutes with coordinate swap. -/
@[simp]
theorem mapCoupling_swap {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g)
    (π : TauCeti.Coupling μ ν) :
    (mapCoupling hf hg π).swap = mapCoupling hg hf π.swap := by
  apply TauCeti.Coupling.ext
  simp only [TauCeti.Coupling.coe_swap, mapCoupling_toMeasure, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_swap (hf.prodMap hg),
    Measure.map_map (hg.prodMap hf) measurable_swap]
  rfl

/-- Pushing forward the diagonal coupling along `(f, f)` produces the diagonal coupling of
`μ.map f`. -/
@[simp]
theorem mapCoupling_diagonal {μ : ProbabilityMeasure X} {f : X → X'} (hf : Measurable f) :
    mapCoupling hf hf (diagonalProbabilityCoupling μ) =
      diagonalProbabilityCoupling (μ.map f) := by
  apply TauCeti.Coupling.ext
  simp only [mapCoupling_toMeasure, diagonalProbabilityCoupling_toMeasure,
    ProbabilityMeasure.toMeasure_map]
  rw [← μ.toMeasure.measurePreserving_diagonal.map_eq,
    ← (μ.toMeasure.map f).measurePreserving_diagonal.map_eq,
    Measure.map_map (hf.prodMap hf) (by fun_prop),
    Measure.map_map (by fun_prop) hf]
  rfl

/-- Expected cost under a pushed-forward coupling pulls back along `Prod.map f g`. -/
theorem lintegral_mapCoupling {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g)
    (π : TauCeti.Coupling μ ν) {c : X' × Y' → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ z, c z ∂(mapCoupling hf hg π).1.toMeasure =
      ∫⁻ z, c (f z.1, g z.2) ∂π.1.toMeasure := by
  rw [mapCoupling_toMeasure, lintegral_map hc (hf.prodMap hg)]
  rfl

end DiagonalProductSymmetrized

section GluingComposition

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Gluing composition of couplings with subadditive cost transfer on `StandardBorelSpace Z`:
given couplings `π` of `(μ, ρ)` and `σ` of `(ρ, ν)`, there exists a coupling `ζ` of `(μ, ν)`
whose cost is bounded by the sum of the costs of `π` and `σ`. -/
theorem exists_glued_coupling_lintegral_le [StandardBorelSpace Z]
    {π : Measure (X × Y)} {σ : Measure (Y × Z)}
    {μ : Measure X} {ρ : Measure Y} {ν : Measure Z} [IsFiniteMeasure ν]
    (hπ : TauCeti.IsCoupling π μ ρ) (hσ : TauCeti.IsCoupling σ ρ ν)
    {c : X × Z → ℝ≥0∞} {c₁ : X × Y → ℝ≥0∞} {c₂ : Y × Z → ℝ≥0∞}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (hle : ∀ x y z, c (x, z) ≤ c₁ (x, y) + c₂ (y, z)) :
    ∃ ζ : Measure (X × Z), TauCeti.IsCoupling ζ μ ν ∧
      ∫⁻ z, c z ∂ζ ≤ ∫⁻ z, c₁ z ∂π + ∫⁻ z, c₂ z ∂σ := by
  have : IsFiniteMeasure σ := hσ.isFiniteMeasure_of_right
  have hπσ : π.snd = σ.fst := by rw [hπ.snd_eq, hσ.fst_eq]
  have hglue := MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := π) (σ := σ) hπσ
  obtain ⟨ζ, hfst, hsnd, hcost⟩ :=
    MeasureTheory.Measure.exists_comp_lintegral_le_of_exists_glue hglue hc₁ hc₂ hle
  refine ⟨ζ, ⟨?_, ?_⟩, hcost⟩
  · rw [hfst, hπ.fst_eq]
  · rw [hsnd, hσ.snd_eq]

/-- Bundled `TauCeti.Coupling` gluing composition with subadditive cost transfer. -/
theorem exists_glued_probabilityCoupling_lintegral_le [StandardBorelSpace Z]
    {μ : ProbabilityMeasure X} {ρ : ProbabilityMeasure Y} {ν : ProbabilityMeasure Z}
    (π : TauCeti.Coupling μ ρ) (σ : TauCeti.Coupling ρ ν)
    {c : X × Z → ℝ≥0∞} {c₁ : X × Y → ℝ≥0∞} {c₂ : Y × Z → ℝ≥0∞}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (hle : ∀ x y z, c (x, z) ≤ c₁ (x, y) + c₂ (y, z)) :
    ∃ ζ : TauCeti.Coupling μ ν,
      ∫⁻ z, c z ∂ζ.1.toMeasure ≤ ∫⁻ z, c₁ z ∂π.1.toMeasure + ∫⁻ z, c₂ z ∂σ.1.toMeasure := by
  obtain ⟨ζ, hζ, hcost⟩ :=
    exists_glued_coupling_lintegral_le π.2 σ.2 hc₁ hc₂ hle
  exact ⟨(couplingEquivSubtype μ ν).symm ⟨ζ, hζ⟩, hcost⟩

/-- Gluing composition over a countable intermediate space with subadditive cost transfer. -/
theorem exists_glued_coupling_lintegral_le_of_countable_middle [Countable Y]
    [MeasurableSingletonClass Y]
    {π : Measure (X × Y)} {σ : Measure (Y × Z)}
    {μ : Measure X} {ρ : Measure Y} {ν : Measure Z} [IsFiniteMeasure ν]
    (hπ : TauCeti.IsCoupling π μ ρ) (hσ : TauCeti.IsCoupling σ ρ ν)
    {c : X × Z → ℝ≥0∞} {c₁ : X × Y → ℝ≥0∞} {c₂ : Y × Z → ℝ≥0∞}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (hle : ∀ x y z, c (x, z) ≤ c₁ (x, y) + c₂ (y, z)) :
    ∃ ζ : Measure (X × Z), TauCeti.IsCoupling ζ μ ν ∧
      ∫⁻ z, c z ∂ζ ≤ ∫⁻ z, c₁ z ∂π + ∫⁻ z, c₂ z ∂σ := by
  have : IsFiniteMeasure σ := hσ.isFiniteMeasure_of_right
  have hπσ : π.snd = σ.fst := by rw [hπ.snd_eq, hσ.fst_eq]
  have hglue := MeasureTheory.Measure.exists_glue_of_countable_middle π σ hπσ
  obtain ⟨ζ, hfst, hsnd, hcost⟩ :=
    MeasureTheory.Measure.exists_comp_lintegral_le_of_exists_glue hglue hc₁ hc₂ hle
  refine ⟨ζ, ⟨?_, ?_⟩, hcost⟩
  · rw [hfst, hπ.fst_eq]
  · rw [hsnd, hσ.snd_eq]

/-- Gluing a coupling `π` of `(μ, ρ)` with a deterministic transport kernel `T : Y → Z` produces
the explicit pushforward `(x, y) ↦ (x, T y)` coupling of `(μ, ρ.map T)`. -/
theorem glue_deterministic_marginal_eq {π : Measure (X × Y)} {μ : Measure X} {ρ : Measure Y}
    [SFinite π] (hπ : TauCeti.IsCoupling π μ ρ) {T : Y → Z} (hT : Measurable T) :
    (MeasureTheory.Measure.glue π (ProbabilityTheory.Kernel.deterministic T hT)).map
      (Prod.map id Prod.snd) = π.map (Prod.map id T) ∧
      TauCeti.IsCoupling (π.map (Prod.map id T)) μ (ρ.map T) := by
  refine ⟨?_, hπ.map_right hT⟩
  rw [MeasureTheory.Measure.glue_deterministic (π := π) hT,
    Measure.map_map (measurable_id.prodMap measurable_snd) (by fun_prop)]
  rfl

end GluingComposition

section MongeTransportBridge

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The underlying raw measure of the bundled graph coupling `TauCeti.Coupling.graph hT` is
`TauCeti.graphPlan T μ.toMeasure`. -/
theorem graphCoupling_toMeasure {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {T : X → Y} (hT : ProbabilityTheory.HasLaw T ν.toMeasure μ.toMeasure) :
    (TauCeti.Coupling.graph hT).1.toMeasure = TauCeti.graphPlan T μ.toMeasure := by
  rw [TauCeti.Coupling.coe_graph, TauCeti.toMeasure_map_prodMk_self]

/-- Every almost-everywhere measurable Monge transport map `T` pushing `μ` forward to `ν` induces
a coupling supported on its graph `TauCeti.graphPlan T μ`. -/
theorem mongeMap_induces_coupling {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : ProbabilityTheory.HasLaw T ν μ) :
    TauCeti.IsCoupling (TauCeti.graphPlan T μ) μ ν :=
  TauCeti.isCoupling_graphPlan hT

/-- The bundled graph coupling of the identity Monge map equals the bundled diagonal coupling. -/
theorem graphCoupling_id (μ : ProbabilityMeasure X) :
    TauCeti.Coupling.graph (T := id)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩ = diagonalProbabilityCoupling μ := by
  apply TauCeti.Coupling.ext
  rw [graphCoupling_toMeasure, TauCeti.graphPlan_def,
    diagonalProbabilityCoupling_toMeasure, ← μ.toMeasure.measurePreserving_diagonal.map_eq]
  rfl

/-- Pushing forward a Monge-induced graph coupling on the right along a second transport map `S`
agrees with the graph coupling induced by the composition `S ∘ T`. -/
theorem mapCoupling_right_graphCoupling
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {ρ : ProbabilityMeasure Z}
    {T : X → Y} {S : Y → Z} (hT : ProbabilityTheory.HasLaw T ν.toMeasure μ.toMeasure)
    (hS : Measurable S) (hS_law : ν.toMeasure.map S = ρ.toMeasure) :
    (mapCoupling measurable_id hS (TauCeti.Coupling.graph hT)).1.toMeasure =
      (TauCeti.Coupling.graph (T := S ∘ T) (ν := ρ)
        ⟨hS.aemeasurable.comp_aemeasurable hT.aemeasurable, by
          rw [← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hT.aemeasurable,
            hT.map_eq, hS_law]⟩).1.toMeasure := by
  rw [mapCoupling_toMeasure, graphCoupling_toMeasure, graphCoupling_toMeasure]
  have hSae : AEMeasurable S (μ.toMeasure.map T) := by
    rw [hT.map_eq]
    exact hS.aemeasurable
  exact TauCeti.map_prodMap_id_graphPlan hSae hT.aemeasurable

/-- Exact equivalence between `TauCeti.IsCoupling (TauCeti.graphPlan T μ) μ ν` and `HasLaw T ν μ`
for an a.e. measurable map `T`. -/
theorem isCoupling_graphPlan_iff_hasLaw {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : AEMeasurable T μ) :
    TauCeti.IsCoupling (TauCeti.graphPlan T μ) μ ν ↔ ProbabilityTheory.HasLaw T ν μ :=
  TauCeti.isCoupling_graphPlan_iff hT

/-- Characterization of couplings supported on the graph of an a.e. measurable transport map `T`:
when `Y` has a measurable diagonal (`[MeasurableEq Y]`), a coupling `π` equals `graphPlan T μ` if
and only if `z.2 = T z.1` holds `π`-almost everywhere. -/
theorem eq_graphPlan_iff_ae_snd_eq [MeasurableEq Y] {π : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (hπ : TauCeti.IsCoupling π μ ν) {T : X → Y} (hT : AEMeasurable T μ) :
    π = TauCeti.graphPlan T μ ↔ ∀ᵐ z ∂π, z.2 = T z.1 := by
  have hfst : π.fst = μ := hπ.fst_eq
  rw [← hfst] at hT ⊢
  exact TauCeti.eq_graphPlan_iff hT

/-- Deterministic-pushforward cost identity: integrating a cost against `TauCeti.Coupling.graph hT`
equals `TauCeti.transportMapCost c μ.toMeasure T`. -/
theorem lintegral_mongeMap_coupling_eq {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {T : X → Y} (hT : ProbabilityTheory.HasLaw T ν.toMeasure μ.toMeasure)
    {c : X × Y → ℝ≥0∞} (hc : AEMeasurable c (TauCeti.graphPlan T μ.toMeasure)) :
    ∫⁻ z, c z ∂(TauCeti.Coupling.graph hT).1.toMeasure =
      TauCeti.transportMapCost c μ.toMeasure T := by
  rw [graphCoupling_toMeasure,
    TauCeti.transportMapCost_eq_lintegral_graphPlan hT.aemeasurable hc]

/-- Kantorovich transport cost is bounded above by the deterministic Monge transport cost of any
map pushing `μ` to `ν`. -/
theorem transportCost_le_transportMapCost_of_hasLaw {μ : Measure X} {ν : Measure Y}
    {T : X → Y} (hT : ProbabilityTheory.HasLaw T ν μ) (c : X × Y → ℝ≥0∞) :
    TauCeti.transportCost c μ ν ≤ TauCeti.transportMapCost c μ T :=
  (TauCeti.transportCost_le_mongeCost c μ ν).trans (TauCeti.mongeCost_le_transportMapCost hT c)

/-- A deterministic transport map `T` with `HasLaw T ν μ` is Kantorovich-optimal if and only if its
graph plan is an optimal Kantorovich coupling. -/
theorem mongeMap_isOptimalCoupling_iff {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : ProbabilityTheory.HasLaw T ν μ) {c : X × Y → ℝ≥0∞}
    (hc : AEMeasurable c (TauCeti.graphPlan T μ)) :
    TauCeti.IsKantorovichOptimalTransportMap c μ ν T ↔
      TauCeti.IsOptimalCoupling c (TauCeti.graphPlan T μ) μ ν :=
  TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT hc

/-- `p`-Wasserstein distance between `μ` and `ν` is bounded above by the `L^p(μ)` displacement of
any transport map `T` with `HasLaw T ν μ`. -/
theorem wassersteinEDist_le_eLpNorm_of_hasLaw [EDist X] {μ ν : Measure X} {T : X → X}
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hT : ProbabilityTheory.HasLaw T ν μ) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p μ ν ≤ eLpNorm (fun x ↦ edist x (T x)) p μ := by
  rw [← hT.map_eq]
  exact TauCeti.wassersteinEDist_map_le hd hT.aemeasurable p

/-- Bridge to Pratelli's Monge-Wasserstein identity: on an atomless Polish probability space,
`W_p(μ, ν)^p` equals the infimum of deterministic Monge transport costs `mongeCost`. -/
theorem wassersteinEDist_rpow_eq_mongeCost_bridge {E : Type*} [MeasurableSpace E]
    [PseudoEMetricSpace E] [PolishSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal =
      TauCeti.mongeCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) μ ν :=
  TauCeti.wassersteinEDist_rpow_eq_mongeCost hp0 hp

end MongeTransportBridge

section Witnesses

/-- Concrete non-vacuity and sharpness witness on `Bool`: the diagonal coupling of the uniform
measure on `Bool` attains zero discrete cost, the independent product coupling has strictly
positive cost `1 / 2`, and the deterministic involution `Bool.not` induces a coupling with
deterministic Monge cost `1`. -/
theorem bool_uniform_coupling_witness :
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let c : Bool × Bool → ℝ≥0∞ := fun z ↦ if z.1 = z.2 then 0 else 1
    TauCeti.IsOptimalCoupling c μ.diagonalCoupling μ μ ∧
      ∫⁻ z, c z ∂μ.diagonalCoupling = 0 ∧
      ∫⁻ z, c z ∂(μ.prod μ) = 2⁻¹ ∧
      TauCeti.IsCoupling (TauCeti.graphPlan Bool.not μ) μ μ ∧
      TauCeti.transportMapCost c μ Bool.not = 1 := by
  intro μ c
  have hc_meas : Measurable c := Measurable.of_discrete
  have hdiag_zero : ∀ b : Bool, c (b, b) = 0 := fun b ↦ by simp [c]
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hopt : TauCeti.IsOptimalCoupling c μ.diagonalCoupling μ μ :=
    isOptimalCoupling_diagonalCoupling hc_meas.aemeasurable hdiag_zero
  have hzero : ∫⁻ z, c z ∂μ.diagonalCoupling = 0 :=
    diagonalCoupling_zero_cost hc_meas.aemeasurable hdiag_zero
  have hprod : ∫⁻ z, c z ∂(μ.prod μ) = 2⁻¹ := by
    rw [lintegral_prod c hc_meas.aemeasurable]
    simp [μ, c, ENNReal.inv_two_add_inv_two, ← mul_add]
  have hnot_law : ProbabilityTheory.HasLaw Bool.not μ μ := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    rw [show μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true from rfl,
      Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_dirac' Measurable.of_discrete,
      Measure.map_dirac' Measurable.of_discrete]
    simp [add_comm]
  have hcoup_not : TauCeti.IsCoupling (TauCeti.graphPlan Bool.not μ) μ μ :=
    (isCoupling_graphPlan_iff_hasLaw hnot_law.aemeasurable).2 hnot_law
  have hcost_not : TauCeti.transportMapCost c μ Bool.not = 1 := by
    rw [TauCeti.transportMapCost_def]
    simp [μ, c, ENNReal.inv_two_add_inv_two]
  exact ⟨hopt, hzero, hprod, hcoup_not, hcost_not⟩

/-- Concrete Dirac-shift witness on `ℝ`: the translation `x ↦ x + 1` pushes `δ₀` to `δ₁`,
induces the unique bundled coupling `δ_{(0, 1)}`, and attains optimal `W_1` distance `1`. -/
theorem real_dirac_monge_witness :
    let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    let ν : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
    let T : ℝ → ℝ := fun x ↦ x + 1
    have hT : ProbabilityTheory.HasLaw T ν.toMeasure μ.toMeasure :=
      ⟨(measurable_id.add measurable_const).aemeasurable, by
        have hTm : Measurable T := measurable_id.add measurable_const
        change (Measure.dirac (0 : ℝ)).map T = Measure.dirac (1 : ℝ)
        rw [Measure.map_dirac' hTm]
        simp [T]⟩
    (TauCeti.Coupling.graph hT).1.toMeasure = Measure.dirac (0, 1) ∧
      TauCeti.transportMapCost (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ.toMeasure T = 1 ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ.toMeasure ν.toMeasure T := by
  intro μ ν T hT
  have hmeas_edist : Measurable (fun z : ℝ × ℝ ↦ edist z.1 z.2) :=
    continuous_edist.measurable
  refine ⟨?_, ?_, ?_⟩
  · rw [graphCoupling_toMeasure]
    change TauCeti.graphPlan T (Measure.dirac (0 : ℝ)) = Measure.dirac (0, 1)
    rw [TauCeti.graphPlan_dirac hT.aemeasurable]
    simp [T]
  · change TauCeti.transportMapCost (fun z : ℝ × ℝ ↦ edist z.1 z.2) (Measure.dirac (0 : ℝ)) T = 1
    rw [TauCeti.transportMapCost_dirac]
    simp [T, edist_dist]
  · rw [mongeMap_isOptimalCoupling_iff hT hmeas_edist.aemeasurable]
    exact (TauCeti.isCoupling_graphPlan hT).isOptimalCoupling_dirac_left

end Witnesses

end MeasureTheory.OptimalTransport.CouplingInterop

end
