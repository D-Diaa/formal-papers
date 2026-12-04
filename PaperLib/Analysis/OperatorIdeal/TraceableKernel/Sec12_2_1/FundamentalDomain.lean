module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Real

/-!
# Topological Fundamental Domains and Discrete-Group Unfolding

This module formalizes topological fundamental domains for continuous group actions on topological
measure spaces, connects them to Mathlib's `MeasureTheory.IsFundamentalDomain`, establishes the
canonical homeomorphism between `interior D` and an open full-measure subset of the orbit quotient
`X / G`, derives discrete-group quotient unfolding formulas for counting measure on countable
groups, and constructs concrete non-degenerate witnesses both on `(ℝ, AddSubgroup.zmultiples 1)`
with `D = Set.Icc (0 : ℝ) 1` and on `(Multiplicative ℝ, Subgroup.zpowers (Multiplicative.ofAdd 1))`
with `D = Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1` and `Measure.map Multiplicative.ofAdd volume`.

## Main declarations

- `MeasureTheory.IsTopologicalFundamentalDomain`,
  `MeasureTheory.IsAddTopologicalFundamentalDomain`: topological fundamental domains with
  nonempty interior, connected carrier, disjoint interior translates, full covering, and
  measure-zero overlap of translates.
- `MeasureTheory.IsTopologicalFundamentalDomain.toIsFundamentalDomain`,
  `MeasureTheory.IsAddTopologicalFundamentalDomain.toIsAddFundamentalDomain`: bridge to Mathlib's
  `MeasureTheory.IsFundamentalDomain`.
- `MeasureTheory.IsTopologicalFundamentalDomain.pairwise_disjoint_interior_smul`,
  `MeasureTheory.IsTopologicalFundamentalDomain.injOn_quotientMk_interior`,
  `MeasureTheory.IsTopologicalFundamentalDomain.isOpen_image_interior`,
  `MeasureTheory.IsTopologicalFundamentalDomain.interiorHomeomorph`,
  `MeasureTheory.IsTopologicalFundamentalDomain.measure_compl_image_interior_eq_zero`:
  openness, injectivity, interior homeomorphism onto `π '' interior D`, and full-measure property
  under `μX (D \ interior D) = 0`.
- `MeasureTheory.IsFundamentalDomain.lintegral_eq_lintegral_count_orbit_of_aemeasurable`,
  `MeasureTheory.IsTopologicalFundamentalDomain.aemeasurable_orbitCountLIntegral`,
  `MeasureTheory.IsTopologicalFundamentalDomain.lintegral_eq_lintegral_count_orbit`,
  `MeasureTheory.IsFundamentalDomain.integral_eq_integral_count_orbit`: discrete-group unfolding
  and quotient integration formulas against `((μX.restrict D).map π)`.
- `MeasureTheory.isAddTopologicalFundamentalDomain_Icc_zmultiples_real`,
  `MeasureTheory.volume_Icc_diff_interior_eq_zero`,
  `MeasureTheory.isTopologicalFundamentalDomain_Icc_zpowers_multiplicative_real`,
  `MeasureTheory.measure_map_ofAdd_Icc_diff_interior_eq_zero`,
  `MeasureTheory.isMulLeftInvariant_map_ofAdd_volume`,
  `MeasureTheory.isFundamentalDomain_Icc_zpowers_multiplicative_real`: concrete non-degenerate
  additive and multiplicative witnesses on `ℝ` and `Multiplicative ℝ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory

/-! ### Topological Fundamental Domains -/

/-- A subset `D` of a topological measure space `(X, μX)` is a *topological additive fundamental
domain* for an additive group action `G ↷ X` if `D` is nonempty, connected, null-measurable, has
nonempty interior, its translates cover `X`, translates of `interior D` by nonzero elements are
disjoint from `interior D`, and overlaps `D ∩ (g +ᵥ D)` for `g ≠ 0` have `μX`-measure zero. -/
structure IsAddTopologicalFundamentalDomain (G : Type*) {X : Type*} [AddGroup G] [AddAction G X]
    [TopologicalSpace X] [MeasurableSpace X] (D : Set X) (μX : Measure X) : Prop where
  /-- The domain `D` is nonempty. -/
  nonempty : D.Nonempty
  /-- The domain `D` is connected. -/
  isConnected : IsConnected D
  /-- The interior of `D` is nonempty. -/
  interior_nonempty : (interior D).Nonempty
  /-- The domain `D` is null-measurable with respect to `μX`. -/
  nullMeasurableSet : NullMeasurableSet D μX
  /-- The translates of `D` cover `X`. -/
  iUnion_vadd_eq_univ : ⋃ g : G, g +ᵥ D = Set.univ
  /-- Distinct translates of `interior D` are disjoint from `interior D`. -/
  disjoint_interior_vadd : ∀ g : G, g ≠ 0 → Disjoint (interior D) (g +ᵥ interior D)
  /-- Overlaps `D ∩ (g +ᵥ D)` for `g ≠ 0` have `μX`-measure zero. -/
  measure_inter_vadd_eq_zero : ∀ g : G, g ≠ 0 → μX (D ∩ (g +ᵥ D)) = 0

/-- A subset `D` of a topological measure space `(X, μX)` is a *topological fundamental domain* for
a group action `G ↷ X` if `D` is nonempty, connected, null-measurable, has nonempty interior, its
translates cover `X`, translates of `interior D` by non-identity elements are disjoint from
`interior D`, and overlaps `D ∩ (g • D)` for `g ≠ 1` have `μX`-measure zero. -/
@[to_additive existing IsAddTopologicalFundamentalDomain]
structure IsTopologicalFundamentalDomain (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [MeasurableSpace X] (D : Set X) (μX : Measure X) : Prop where
  /-- The domain `D` is nonempty. -/
  nonempty : D.Nonempty
  /-- The domain `D` is connected. -/
  isConnected : IsConnected D
  /-- The interior of `D` is nonempty. -/
  interior_nonempty : (interior D).Nonempty
  /-- The domain `D` is null-measurable with respect to `μX`. -/
  nullMeasurableSet : NullMeasurableSet D μX
  /-- The translates of `D` cover `X`. -/
  iUnion_smul_eq_univ : ⋃ g : G, g • D = Set.univ
  /-- Distinct translates of `interior D` are disjoint from `interior D`. -/
  disjoint_interior_smul : ∀ g : G, g ≠ 1 → Disjoint (interior D) (g • interior D)
  /-- Overlaps `D ∩ (g • D)` for `g ≠ 1` have `μX`-measure zero. -/
  measure_inter_smul_eq_zero : ∀ g : G, g ≠ 1 → μX (D ∩ (g • D)) = 0

namespace IsTopologicalFundamentalDomain

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [MeasurableSpace X]
  {D : Set X} {μX : Measure X}

/-- Every topological fundamental domain for a measure-preserving action is a measurable fundamental
domain in the sense of `MeasureTheory.IsFundamentalDomain`. -/
@[to_additive IsAddTopologicalFundamentalDomain.toIsAddFundamentalDomain
/-- Every topological additive fundamental domain for a measure-preserving action is
a measurable additive fundamental domain in the sense of `MeasureTheory.IsAddFundamentalDomain`. -/]
theorem toIsFundamentalDomain [MeasurableConstSMul G X] [SMulInvariantMeasure G X μX]
    (hD : IsTopologicalFundamentalDomain G D μX) : IsFundamentalDomain G D μX := by
  refine IsFundamentalDomain.mk'' hD.nullMeasurableSet ?_ ?_ fun g ↦
    (measurePreserving_smul g μX).quasiMeasurePreserving
  · refine Eventually.of_forall fun x ↦ ?_
    have hx : x ∈ ⋃ g : G, g • D := hD.iUnion_smul_eq_univ ▸ mem_univ x
    obtain ⟨g, y, hyD, rfl⟩ := mem_iUnion.mp hx
    exact ⟨g⁻¹, by simpa [inv_smul_smul] using hyD⟩
  · intro g hg
    change μX (g • D ∩ D) = 0
    rw [inter_comm]
    exact hD.measure_inter_smul_eq_zero g hg

/-- All translates `g • interior D` of the interior of a topological fundamental domain are
pairwise disjoint. -/
@[to_additive /-- All translates `g +ᵥ interior D` of the interior of a topological additive
fundamental domain are pairwise disjoint. -/]
theorem pairwise_disjoint_interior_smul (hD : IsTopologicalFundamentalDomain G D μX) :
    Pairwise (Function.onFun Disjoint fun g : G ↦ g • interior D) := by
  intro g₁ g₂ hne
  rw [Function.onFun, disjoint_left]
  intro x hx₁ hx₂
  have h1 : g₁⁻¹ • x ∈ interior D := mem_smul_set_iff_inv_smul_mem.mp hx₁
  have h2 : g₁⁻¹ • x ∈ (g₁⁻¹ * g₂) • interior D := by
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx₂
    exact ⟨y, hy, mul_smul g₁⁻¹ g₂ y⟩
  have hne' : g₁⁻¹ * g₂ ≠ 1 := by
    intro heq
    exact hne (eq_of_inv_mul_eq_one heq)
  exact (hD.disjoint_interior_smul (g₁⁻¹ * g₂) hne').le_bot ⟨h1, h2⟩

/-- The orbit-quotient map `X → X / G` is injective on `interior D`. -/
@[to_additive /-- The orbit-quotient map `X → X / G` is injective on `interior D`. -/]
theorem injOn_quotientMk_interior (hD : IsTopologicalFundamentalDomain G D μX) :
    Set.InjOn (Quotient.mk (MulAction.orbitRel G X)) (interior D) := by
  intro x hx y hy hxy
  obtain ⟨g, hg⟩ : MulAction.orbitRel G X x y := Quotient.exact hxy
  dsimp only at hg
  by_cases hg1 : g = 1
  · subst hg1
    simpa using hg.symm
  · exfalso
    have hmem : x ∈ g • interior D := ⟨y, hy, hg⟩
    exact (hD.disjoint_interior_smul g hg1).le_bot ⟨hx, hmem⟩

omit [MeasurableSpace X] in
/-- The image of `interior D` in the orbit quotient `X / G` is open. -/
@[to_additive /-- The image of `interior D` in the orbit quotient `X / G` is open. -/]
theorem isOpen_image_interior [ContinuousConstSMul G X] :
    IsOpen (Quotient.mk (MulAction.orbitRel G X) '' interior D) :=
  isOpenMap_quotient_mk'_mul _ isOpen_interior

/-- The restriction of the orbit-quotient map to `interior D` is a homeomorphism onto the open
subset `π '' interior D` of `X / G`. -/
@[to_additive /-- The restriction of the orbit-quotient map to `interior D` is a homeomorphism onto
the open subset `π '' interior D` of `X / G`. -/]
def interiorHomeomorph [ContinuousConstSMul G X]
    (hD : IsTopologicalFundamentalDomain G D μX) :
    interior D ≃ₜ (Quotient.mk (MulAction.orbitRel G X) '' interior D) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  let f : interior D → (π '' interior D) := fun x ↦ ⟨π x.1, mem_image_of_mem π x.2⟩
  have hf_cont : Continuous f := (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun ⟨q, x, hx, hxq⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxq⟩⟩
    exact hD.injOn_quotientMk_interior x.2 y.2 (congrArg Subtype.val hxy)
  have hf_open : IsOpenMap f := by
    intro U hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVopen, rfl⟩ := hU
    have hsub : IsOpen (V ∩ interior D) := hVopen.inter isOpen_interior
    have himg : f '' ((Subtype.val : interior D → X) ⁻¹' V) =
        (Subtype.val : (π '' interior D) → Quotient (MulAction.orbitRel G X)) ⁻¹'
          (π '' (V ∩ interior D)) := by
      ext ⟨q, hq⟩
      simp only [mem_image, mem_preimage, Subtype.exists, mem_inter_iff]
      constructor
      · rintro ⟨x, hxD, hxV, hEq⟩
        exact ⟨x, ⟨hxV, hxD⟩, congrArg Subtype.val hEq⟩
      · rintro ⟨x, ⟨hxV, hxD⟩, hxq⟩
        exact ⟨x, hxD, hxV, Subtype.ext hxq⟩
    rw [himg]
    exact (isOpenMap_quotient_mk'_mul _ hsub).preimage continuous_subtype_val
  exact (Equiv.ofBijective f hf_bij).toHomeomorphOfContinuousOpen hf_cont hf_open

@[to_additive (attr := simp, grind =)]
theorem interiorHomeomorph_apply [ContinuousConstSMul G X]
    (hD : IsTopologicalFundamentalDomain G D μX) (x : interior D) :
    (hD.interiorHomeomorph x : Quotient (MulAction.orbitRel G X)) =
      Quotient.mk (MulAction.orbitRel G X) x.1 :=
  rfl

@[to_additive (attr := simp)]
theorem quotientMk_interiorHomeomorph_symm [ContinuousConstSMul G X]
    (hD : IsTopologicalFundamentalDomain G D μX)
    (y : Quotient.mk (MulAction.orbitRel G X) '' interior D) :
    Quotient.mk (MulAction.orbitRel G X) (hD.interiorHomeomorph.symm y).1 = y.1 :=
  congrArg Subtype.val (hD.interiorHomeomorph.apply_symm_apply y)

section QuotientMeasure

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- If the boundary `D \ interior D` has `μX`-measure zero, then the open subset `π '' interior D`
has full measure with respect to the pushforward measure `((μX.restrict D).map π)`. -/
@[to_additive /-- If the boundary `D \ interior D` has `μX`-measure zero, then the open subset
`π '' interior D` has full measure with respect to the pushforward measure
`((μX.restrict D).map π)`. -/]
theorem measure_compl_image_interior_eq_zero [ContinuousConstSMul G X] [BorelSpace X]
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    (hbd : μX (D \ interior D) = 0) :
    ((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X)))
      (Quotient.mk (MulAction.orbitRel G X) '' interior D)ᶜ = 0 := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ : Measurable π := hπ_cont.measurable
  have hU : MeasurableSet (π '' interior D) :=
    (isOpen_image_interior (G := G) (D := D)).measurableSet
  rw [Measure.map_apply hπ hU.compl, Measure.restrict_apply (hU.compl.preimage hπ)]
  refine measure_mono_null ?_ hbd
  intro x ⟨hxpre, hxD⟩
  exact ⟨hxD, fun hxint ↦ hxpre (mem_image_of_mem π hxint)⟩

end QuotientMeasure

end IsTopologicalFundamentalDomain

/-! ### Discrete-Group Unfolding and Quotient Integration -/

section DiscreteUnfolding

section OrbitSumAux

variable {G X : Type*} [Group G] [MulAction G X]

@[to_additive]
private theorem tsum_smul_quotientOut (f : X → ℝ≥0∞) (x : X) :
    ∑' g : G, f (g • (Quotient.mk (MulAction.orbitRel G X) x).out) = ∑' g : G, f (g • x) := by
  have horb : MulAction.orbitRel G X (Quotient.mk (MulAction.orbitRel G X) x).out x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) x))
  obtain ⟨s, hs⟩ := horb
  dsimp only at hs
  rw [← hs]
  have heq : (fun g : G ↦ f (g • (s • x))) = fun g : G ↦ f ((g * s) • x) := by
    ext g
    rw [mul_smul]
  rw [heq]
  exact (Equiv.mulRight s).tsum_eq (fun g : G ↦ f (g • x))

@[to_additive]
private theorem tsum_smul_quotientOut_banach {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : X → E) (x : X) :
    ∑' g : G, f (g • (Quotient.mk (MulAction.orbitRel G X) x).out) = ∑' g : G, f (g • x) := by
  have horb : MulAction.orbitRel G X (Quotient.mk (MulAction.orbitRel G X) x).out x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) x))
  obtain ⟨s, hs⟩ := horb
  dsimp only at hs
  rw [← hs]
  have heq : (fun g : G ↦ f (g • (s • x))) = fun g : G ↦ f ((g * s) • x) := by
    ext g
    rw [mul_smul]
  rw [heq]
  exact (Equiv.mulRight s).tsum_eq (fun g : G ↦ f (g • x))

end OrbitSumAux

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
  [TopologicalSpace X] [ContinuousConstSMul G X]
  [MeasurableSpace X] [BorelSpace X]
  {D : Set X} {μX : Measure X} [SMulInvariantMeasure G X μX]

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Unfolding formula for nonnegative measurable functions against the pushforward measure
`((μX.restrict D).map π)` of a fundamental domain `D`, given a.e.-measurability of the
orbit sum on the quotient. -/
@[to_additive /-- Unfolding formula for nonnegative measurable functions against the pushforward
measure `((μX.restrict D).map π)` of an additive fundamental domain `D`, given a.e.-measurability
of the orbit sum on the quotient. -/]
theorem IsFundamentalDomain.lintegral_eq_lintegral_count_orbit_of_aemeasurable
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (hD : IsFundamentalDomain G D μX) {f : X → ℝ≥0∞} (hf : AEMeasurable f μX)
    (hF : AEMeasurable
      (fun q : Quotient (MulAction.orbitRel G X) ↦ ∫⁻ g : G, f (g • q.out) ∂Measure.count)
      ((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X)))) :
    ∫⁻ x : X, f x ∂μX =
      ∫⁻ q : Quotient (MulAction.orbitRel G X),
        (∫⁻ g : G, f (g • q.out) ∂Measure.count)
          ∂((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X))) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ : AEMeasurable π (μX.restrict D) := hπ_cont.measurable.aemeasurable
  rw [lintegral_map' hF hπ]
  simp_rw [lintegral_count, tsum_smul_quotientOut]
  have htsum := lintegral_tsum (μ := μX.restrict D) (f := fun (g : G) (x : X) ↦ f (g • x))
    fun g : G ↦
      (hf.comp_quasiMeasurePreserving (measurePreserving_smul g μX).quasiMeasurePreserving).restrict
  rw [htsum]
  exact hD.lintegral_eq_tsum'' f

omit [SMulInvariantMeasure G X μX] in
attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- For a topological fundamental domain with `μX (D \ interior D) = 0`, the orbit-counting
integral `q ↦ ∫⁻ g, f (g • q.out) ∂Measure.count` of any Borel measurable `f : X → ℝ≥0∞` is
automatically a.e.-measurable on `X / G` with respect to `((μX.restrict D).map π)`. -/
@[to_additive /-- For a topological additive fundamental domain with `μX (D \ interior D) = 0`,
the orbit-counting integral `q ↦ ∫⁻ g, f (g +ᵥ q.out) ∂Measure.count` of any Borel measurable
`f : X → ℝ≥0∞` is automatically a.e.-measurable on `X / G` with respect to
`((μX.restrict D).map π)`. -/]
theorem IsTopologicalFundamentalDomain.aemeasurable_orbitCountLIntegral
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (hD : IsTopologicalFundamentalDomain G D μX) (hbd : μX (D \ interior D) = 0)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable
      (fun q : Quotient (MulAction.orbitRel G X) ↦ ∫⁻ g : G, f (g • q.out) ∂Measure.count)
      ((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X))) := by
  classical
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  let U : Set (Quotient (MulAction.orbitRel G X)) := π '' interior D
  let h : X → ℝ≥0∞ := fun x ↦ ∑' g : G, f (g • x)
  have hh_meas : Measurable h :=
    Measurable.tsum fun g ↦ hf.comp (continuous_const_smul g).measurable
  let F₀ : Quotient (MulAction.orbitRel G X) → ℝ≥0∞ := fun q ↦
    if hq : q ∈ U then h (hD.interiorHomeomorph.symm ⟨q, hq⟩).1 else 0
  have hF₀_meas : Measurable F₀ :=
    Measurable.dite
      (hh_meas.comp (continuous_subtype_val.measurable.comp
        hD.interiorHomeomorph.symm.continuous.measurable))
      measurable_const (IsTopologicalFundamentalDomain.isOpen_image_interior (G := G)
        (D := D)).measurableSet
  refine ⟨F₀, hF₀_meas, ?_⟩
  filter_upwards
    [compl_mem_ae_iff.mpr
      (IsTopologicalFundamentalDomain.measure_compl_image_interior_eq_zero (G := G) hbd)] with q hq
  have hqU : q ∈ U := by simpa [U] using hq
  simp only [F₀, dite_eq_left hqU, lintegral_count]
  let x : X := (hD.interiorHomeomorph.symm ⟨q, hqU⟩).1
  have hπx : π x = q := hD.quotientMk_interiorHomeomorph_symm ⟨q, hqU⟩
  have hsum := tsum_smul_quotientOut (G := G) f x
  rw [show Quotient.mk (MulAction.orbitRel G X) x = q from hπx] at hsum
  exact hsum

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Full measurable unfolding formula for a topological fundamental domain with null boundary
`μX (D \ interior D) = 0`. -/
@[to_additive /-- Full measurable unfolding formula for a topological additive fundamental domain
with null boundary `μX (D \ interior D) = 0`. -/]
theorem IsTopologicalFundamentalDomain.lintegral_eq_lintegral_count_orbit
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (hD : IsTopologicalFundamentalDomain G D μX) (hbd : μX (D \ interior D) = 0)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : X, f x ∂μX =
      ∫⁻ q : Quotient (MulAction.orbitRel G X),
        (∫⁻ g : G, f (g • q.out) ∂Measure.count)
          ∂((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X))) :=
  hD.toIsFundamentalDomain.lintegral_eq_lintegral_count_orbit_of_aemeasurable hf.aemeasurable
    (hD.aemeasurable_orbitCountLIntegral hbd hf)

attribute [-instance] Quot.instMeasurableSpace Quotient.instMeasurableSpace in
/-- Bochner-integral unfolding formula for a fundamental domain `D` of a countable discrete group
action with counting measure `Measure.count`. -/
@[to_additive /-- Bochner-integral unfolding formula for an additive fundamental domain `D` of a
countable discrete additive group action with counting measure `Measure.count`. -/]
theorem IsFundamentalDomain.integral_eq_integral_count_orbit
    [MeasurableSpace (Quotient (MulAction.orbitRel G X))]
    [BorelSpace (Quotient (MulAction.orbitRel G X))]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hD : IsFundamentalDomain G D μX) {f : X → E} (hf : Integrable f μX)
    (hF : AEStronglyMeasurable
      (fun q : Quotient (MulAction.orbitRel G X) ↦ ∫ g : G, f (g • q.out) ∂Measure.count)
      ((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X)))) :
    ∫ x : X, f x ∂μX =
      ∫ q : Quotient (MulAction.orbitRel G X),
        (∫ g : G, f (g • q.out) ∂Measure.count)
          ∂((μX.restrict D).map (Quotient.mk (MulAction.orbitRel G X))) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ : AEMeasurable π (μX.restrict D) := hπ_cont.measurable.aemeasurable
  have hfin_tsum : (∑' g : G, ∫⁻ x in D, ‖f (g • x)‖ₑ ∂μX) ≠ ⊤ := by
    rw [← hD.lintegral_eq_tsum'' (fun x ↦ ‖f x‖ₑ)]
    exact hf.2.ne
  have hae_fin : ∀ᵐ x ∂(μX.restrict D), (∑' g : G, ‖f (g • x)‖ₑ) < ⊤ := by
    have hlt : (∫⁻ x in D, ∑' g : G, ‖f (g • x)‖ₑ ∂μX) < ⊤ := by
      have htsum := lintegral_tsum (μ := μX.restrict D) (f := fun (g : G) (x : X) ↦ ‖f (g • x)‖ₑ)
        fun g : G ↦
          (hf.1.eNorm.comp_quasiMeasurePreserving
            (measurePreserving_smul g μX).quasiMeasurePreserving).restrict
      rw [htsum]
      exact hfin_tsum.lt_top
    exact ae_lt_top'
      (AEMeasurable.tsum fun g ↦
        (hf.1.eNorm.comp_quasiMeasurePreserving
          (measurePreserving_smul g μX).quasiMeasurePreserving).restrict)
      hlt.ne
  have hae_eq : ∀ᵐ x ∂(μX.restrict D),
      (∫ g : G, f (g • (π x).out) ∂Measure.count) = ∑' g : G, f (g • x) := by
    filter_upwards [hae_fin] with x hx
    have hint : Integrable (fun g : G ↦ f (g • (π x).out)) Measure.count := by
      refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_count,
        tsum_smul_quotientOut (G := G) (fun y ↦ ‖f y‖ₑ) x]
      exact hx
    rw [integral_countable hint]
    simp_rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact tsum_smul_quotientOut_banach (G := G) f x
  rw [integral_map hπ hF, integral_congr_ae hae_eq]
  have hint_tsum := integral_tsum (μ := μX.restrict D) (f := fun (g : G) (x : X) ↦ f (g • x))
    (fun g ↦
      (hf.1.comp_quasiMeasurePreserving
        (measurePreserving_smul g μX).quasiMeasurePreserving).restrict)
    hfin_tsum
  rw [hint_tsum]
  exact hD.integral_eq_tsum'' f hf

end DiscreteUnfolding

/-! ### Concrete Non-Vacuity Witnesses on `ℝ` and `Multiplicative ℝ` -/

section ConcreteWitness

/-- The closed unit interval `[0, 1]` is a topological additive fundamental domain for the integer
translation action of `AddSubgroup.zmultiples (1 : ℝ)` on `ℝ` with Lebesgue measure. -/
theorem isAddTopologicalFundamentalDomain_Icc_zmultiples_real :
    IsAddTopologicalFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) (Set.Icc (0 : ℝ) 1)
      (volume : Measure ℝ) where
  nonempty := ⟨0, by norm_num⟩
  isConnected := isConnected_Icc zero_le_one
  interior_nonempty := by
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  nullMeasurableSet := measurableSet_Icc.nullMeasurableSet
  iUnion_vadd_eq_univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
    let n : ℤ := ⌊x⌋
    refine ⟨⟨n • (1 : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩, x - n, ?_, ?_⟩
    · refine ⟨sub_nonneg.mpr (Int.floor_le x), ?_⟩
      linarith [Int.lt_floor_add_one x]
    · simp only [AddSubgroup.vadd_def, vadd_eq_add, zsmul_eq_mul, mul_one, add_sub_cancel]
  disjoint_interior_vadd := by
    rintro ⟨y, hy⟩ hne
    rw [AddSubgroup.mem_zmultiples_iff] at hy
    obtain ⟨n, rfl⟩ := hy
    have hn : n ≠ 0 := by
      intro h0
      subst h0
      exact hne (Subtype.ext (by simp))
    rw [interior_Icc, disjoint_left]
    intro x hx1 hx2
    obtain ⟨z, hz, hzx⟩ := mem_vadd_set.mp hx2
    simp only [AddSubgroup.vadd_def, vadd_eq_add, zsmul_eq_mul, mul_one] at hzx
    have hcase : n ≤ -1 ∨ 1 ≤ n := by omega
    rcases hcase with hle | hge
    · have hle' : (n : ℝ) ≤ -1 := by exact_mod_cast hle
      linarith [hx1.1, hz.2]
    · have hge' : (1 : ℝ) ≤ n := by exact_mod_cast hge
      linarith [hx1.2, hz.1]
  measure_inter_vadd_eq_zero := by
    rintro ⟨y, hy⟩ hne
    rw [AddSubgroup.mem_zmultiples_iff] at hy
    obtain ⟨n, rfl⟩ := hy
    have hn : n ≠ 0 := by
      intro h0
      subst h0
      exact hne (Subtype.ext (by simp))
    have hsub : Set.Icc (0 : ℝ) 1 ∩
        ((⟨n • (1 : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩ :
          AddSubgroup.zmultiples (1 : ℝ)) +ᵥ Set.Icc (0 : ℝ) 1) ⊆ ({0, 1} : Set ℝ) := by
      intro x ⟨hx1, hx2⟩
      obtain ⟨z, hz, hzx⟩ := mem_vadd_set.mp hx2
      simp only [AddSubgroup.vadd_def, vadd_eq_add, zsmul_eq_mul, mul_one] at hzx
      have hcase : n ≤ -1 ∨ 1 ≤ n := by omega
      rcases hcase with hle | hge
      · have hle' : (n : ℝ) ≤ -1 := by exact_mod_cast hle
        have hx0 : x = 0 := by linarith [hx1.1, hz.2]
        exact Or.inl hx0
      · have hge' : (1 : ℝ) ≤ n := by exact_mod_cast hge
        have hx1' : x = 1 := by linarith [hx1.2, hz.1]
        exact Or.inr hx1'
    refine measure_mono_null hsub ?_
    exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume

/-- The boundary `[0, 1] \ (0, 1)` of `[0, 1]` has Lebesgue measure zero. -/
theorem volume_Icc_diff_interior_eq_zero :
    (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1 \ interior (Set.Icc (0 : ℝ) 1)) = 0 := by
  rw [interior_Icc]
  have hsub : Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
    intro x ⟨hx1, hx2⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact hx2 ⟨lt_of_le_of_ne hx1.1 (Ne.symm hne.1), lt_of_le_of_ne hx1.2 hne.2⟩
  exact measure_mono_null hsub ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)

private theorem interior_image_ofAdd_Icc :
    interior (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) =
      Multiplicative.ofAdd '' interior (Set.Icc (0 : ℝ) 1) := by
  simpa using ((Homeomorph.ofAdd (X := ℝ)).image_interior (Set.Icc (0 : ℝ) 1)).symm

private theorem measurableSet_image_ofAdd_Icc :
    MeasurableSet (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) := by
  have hpre : Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1 =
      Multiplicative.toAdd ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp
  rw [hpre]
  exact measurableSet_Icc.preimage continuous_toAdd.measurable

/-- The image of `[0, 1]` under `Multiplicative.ofAdd` is a topological fundamental domain for the
multiplicative action of `Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))` on `Multiplicative ℝ`
with the pushforward Lebesgue measure `Measure.map Multiplicative.ofAdd volume`. -/
theorem isTopologicalFundamentalDomain_Icc_zpowers_multiplicative_real :
    IsTopologicalFundamentalDomain (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)))
      (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)
      (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)) where
  nonempty := isAddTopologicalFundamentalDomain_Icc_zmultiples_real.nonempty.image
    Multiplicative.ofAdd
  isConnected := isAddTopologicalFundamentalDomain_Icc_zmultiples_real.isConnected.image
    Multiplicative.ofAdd continuous_ofAdd.continuousOn
  interior_nonempty := by
    rw [interior_image_ofAdd_Icc]
    exact isAddTopologicalFundamentalDomain_Icc_zmultiples_real.interior_nonempty.image
      Multiplicative.ofAdd
  nullMeasurableSet := measurableSet_image_ofAdd_Icc.nullMeasurableSet
  iUnion_smul_eq_univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
    have hx : Multiplicative.toAdd x ∈
        ⋃ g : AddSubgroup.zmultiples (1 : ℝ), g +ᵥ Set.Icc (0 : ℝ) 1 :=
      isAddTopologicalFundamentalDomain_Icc_zmultiples_real.iUnion_vadd_eq_univ ▸ mem_univ _
    obtain ⟨⟨y, hy⟩, z, hz, hyz⟩ := mem_iUnion.mp hx
    rw [AddSubgroup.mem_zmultiples_iff] at hy
    obtain ⟨n, rfl⟩ := hy
    simp only [AddSubgroup.vadd_def, vadd_eq_add] at hyz
    refine ⟨⟨Multiplicative.ofAdd (n • (1 : ℝ)),
      Subgroup.mem_zpowers_iff.mpr ⟨n, by rw [← ofAdd_zsmul]⟩⟩,
      Multiplicative.ofAdd z, mem_image_of_mem _ hz, ?_⟩
    change Multiplicative.ofAdd (n • (1 : ℝ)) * Multiplicative.ofAdd z = x
    rw [← ofAdd_add, hyz, ofAdd_toAdd]
  disjoint_interior_smul := by
    rintro ⟨y, hy⟩ hne
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hy_eq : y = Multiplicative.ofAdd (n • (1 : ℝ)) := by rw [← hn, ofAdd_zsmul]
    let g₀ : AddSubgroup.zmultiples (1 : ℝ) :=
      ⟨n • (1 : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩
    have hg₀ : g₀ ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext
      have hn0 : n • (1 : ℝ) = 0 := congrArg Subtype.val h0
      change y = 1
      rw [hy_eq, hn0]
      rfl
    rw [interior_image_ofAdd_Icc, disjoint_left]
    intro x hx1 hx2
    obtain ⟨u, hu, hux⟩ := hx1
    obtain ⟨z, hz, hzx⟩ := mem_smul_set.mp hx2
    obtain ⟨v, hv, hvz⟩ := hz
    have hdisj :=
      isAddTopologicalFundamentalDomain_Icc_zmultiples_real.disjoint_interior_vadd g₀ hg₀
    rw [disjoint_left] at hdisj
    refine hdisj hu ⟨v, hv, ?_⟩
    have hmul : Multiplicative.ofAdd u =
        Multiplicative.ofAdd (n • (1 : ℝ)) * Multiplicative.ofAdd v := by
      rw [hux, ← hzx, Subgroup.smul_def, smul_eq_mul, ← hy_eq, hvz]
    have hadd : Multiplicative.ofAdd u = Multiplicative.ofAdd (n • (1 : ℝ) + v) := by
      simpa [← ofAdd_add] using hmul
    exact Multiplicative.ofAdd.injective hadd |>.symm
  measure_inter_smul_eq_zero := by
    rintro ⟨y, hy⟩ hne
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hy_eq : y = Multiplicative.ofAdd (n • (1 : ℝ)) := by rw [← hn, ofAdd_zsmul]
    let g₀ : AddSubgroup.zmultiples (1 : ℝ) :=
      ⟨n • (1 : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩
    have hg₀ : g₀ ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext
      have hn0 : n • (1 : ℝ) = 0 := congrArg Subtype.val h0
      change y = 1
      rw [hy_eq, hn0]
      rfl
    have hsmul_meas : MeasurableSet
        ((⟨y, hy⟩ : Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) •
          (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)) := by
      have hpre :
          ((⟨y, hy⟩ : Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) •
            (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)) =
            (fun x : Multiplicative ℝ ↦ y⁻¹ * x) ⁻¹'
              (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) := by
        ext x
        simp [mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, smul_eq_mul]
      rw [hpre]
      exact measurableSet_image_ofAdd_Icc.preimage (continuous_const_mul y⁻¹).measurable
    rw [Measure.map_apply continuous_ofAdd.measurable
      (measurableSet_image_ofAdd_Icc.inter hsmul_meas)]
    refine measure_mono_null ?_
      (isAddTopologicalFundamentalDomain_Icc_zmultiples_real.measure_inter_vadd_eq_zero g₀ hg₀)
    intro x ⟨hx1, hx2⟩
    refine ⟨by simpa using hx1, ?_⟩
    obtain ⟨z, hz, hzx⟩ := mem_smul_set.mp hx2
    obtain ⟨v, hv, hvz⟩ := hz
    refine ⟨v, hv, ?_⟩
    have hmul : Multiplicative.ofAdd x =
        Multiplicative.ofAdd (n • (1 : ℝ)) * Multiplicative.ofAdd v := by
      simpa [Subgroup.smul_def, smul_eq_mul, hy_eq, hvz] using hzx.symm
    have hadd : Multiplicative.ofAdd x = Multiplicative.ofAdd (n • (1 : ℝ) + v) := by
      simpa [← ofAdd_add] using hmul
    exact Multiplicative.ofAdd.injective hadd |>.symm

/-- The boundary `(ofAdd '' [0, 1]) \ interior (ofAdd '' [0, 1])` has measure zero with respect
to `Measure.map Multiplicative.ofAdd volume`. -/
theorem measure_map_ofAdd_Icc_diff_interior_eq_zero :
    (Measure.map Multiplicative.ofAdd (volume : Measure ℝ))
      ((Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) \
        interior (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)) = 0 := by
  rw [Measure.map_apply continuous_ofAdd.measurable
    (measurableSet_image_ofAdd_Icc.diff measurableSet_interior)]
  refine measure_mono_null ?_ volume_Icc_diff_interior_eq_zero
  intro x ⟨hx1, hx2⟩
  refine ⟨by simpa using hx1, fun hxint ↦ hx2 ?_⟩
  rw [interior_image_ofAdd_Icc]
  exact mem_image_of_mem Multiplicative.ofAdd hxint

/-- The pushforward Lebesgue measure `Measure.map Multiplicative.ofAdd volume` is left-invariant
on `Multiplicative ℝ`. -/
theorem isMulLeftInvariant_map_ofAdd_volume :
    (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)).IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_const_mul g).measurable hs,
    Measure.map_apply continuous_ofAdd.measurable
      (hs.preimage (continuous_const_mul g).measurable),
    Measure.map_apply continuous_ofAdd.measurable hs]
  have hpre :
      (Multiplicative.ofAdd ⁻¹' ((fun x : Multiplicative ℝ ↦ g * x) ⁻¹' s)) =
        (fun x : ℝ ↦ g.toAdd + x) ⁻¹' (Multiplicative.ofAdd ⁻¹' s) := by
    ext x
    simp only [mem_preimage]
    rw [show g * Multiplicative.ofAdd x = Multiplicative.ofAdd (g.toAdd + x) by
      rw [ofAdd_add, ofAdd_toAdd]]
  rw [hpre, measure_preimage_add]

/-- The image of `[0, 1]` under `Multiplicative.ofAdd` is a measurable fundamental domain for
`Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))` on `Multiplicative ℝ` with respect to
`Measure.map Multiplicative.ofAdd volume`. -/
theorem isFundamentalDomain_Icc_zpowers_multiplicative_real :
    IsFundamentalDomain (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)))
      (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)
      (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)) :=
  have : (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)).IsMulLeftInvariant :=
    isMulLeftInvariant_map_ofAdd_volume
  isTopologicalFundamentalDomain_Icc_zpowers_multiplicative_real.toIsFundamentalDomain

end ConcreteWitness

end MeasureTheory
