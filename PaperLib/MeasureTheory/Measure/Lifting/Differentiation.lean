module

public import PaperLib.MeasureTheory.Measure.Lifting.Defs
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Measure Lifting Density Differentiation and Weak Set Density

This module develops density differentiation along a measure lifting and weak set densities in
topological vector spaces on top of `PaperLib.MeasureTheory.Measure.Lifting.Defs`:

1. **Scalar density differentiation (`PaperLib.MeasureTheory.liftingQuotient`)**: for any
   integrable real function `f` on a finite measure space `(Ω, μ)` equipped with a measure lifting
   `ρ`, the lifting averages `(∫ x in A, f x ∂μ) / μ.real A` converge to `f t` along
   `ρ.LiftingSet t` for `μ`-almost every `t : Ω`
   (`PaperLib.MeasureTheory.tendsto_liftingQuotient_of_integrable`), with an immediate consequence
   for set measures given by indefinite integrals
   (`PaperLib.MeasureTheory.tendsto_div_measure_of_integrable`).
2. **Weak set density (`PaperLib.MeasureTheory.weakSetDensity`)**: for a vector-valued set function
   `ν : Set Ω → E`, the weak set density at `t : Ω` is the preimage under `toWeakSpace ℝ E` of
   the intersection over `A ∈ ρ.nhdsSets t` of the weak closures of the normalized quotient images
   `{(μ.real B)⁻¹ • ν B : B ∈ ρ.nhdsSets t, B ⊆ A}`. By Kelley's net cluster-point theorem,
   membership in `weakSetDensity μ ρ ν t` is equivalent to `toWeakSpace ℝ E x` being a weak
   cluster point of the net `A ↦ toWeakSpace ℝ E ((μ.real A)⁻¹ • ν A)` along `ρ.LiftingSet t`
   (`PaperLib.MeasureTheory.mem_weakSetDensity_iff_mapClusterPt`).

## Main definitions

- `PaperLib.MeasureTheory.liftingQuotient`: real-valued average `(∫ x in A, f x ∂μ) / μ.real A`.
- `PaperLib.MeasureTheory.vectorSetQuotient`: normalized vector quotient `(μ.real A)⁻¹ • ν A`.
- `PaperLib.MeasureTheory.vectorSetQuotientImage`: image of `vectorSetQuotient μ ν` over lifting
  neighborhoods `B ∈ ρ.nhdsSets t` with `B ⊆ A`.
- `PaperLib.MeasureTheory.weakSetDensity`: weak set density of `ν` at `t` with respect to `ρ`.

## Main results

- `PaperLib.MeasureTheory.tendsto_liftingQuotient_of_integrable`: `μ`-almost-everywhere convergence
  of `liftingQuotient μ f A.1` to `f t` along `ρ.LiftingSet t` for `Integrable f μ`.
- `PaperLib.MeasureTheory.tendsto_div_measure_of_integrable`: `μ`-almost-everywhere convergence of
  `ν A.1 / μ.real A.1` to `f t` when `ν` agrees with the indefinite integral of `f` on measurable
  sets.
- `PaperLib.MeasureTheory.mem_weakSetDensity_iff_mapClusterPt`: equivalence between membership in
  `weakSetDensity μ ρ ν t` and `MapClusterPt` in `WeakSpace ℝ E` along `ρ.LiftingSet t`.
- `PaperLib.MeasureTheory.mem_weakSetDensity_of_tendsto`,
  `PaperLib.MeasureTheory.weakSetDensity_eq_singleton_of_tendsto`: weak-limit inclusion and
  singleton collapse in spaces with separating continuous dual.
- `PaperLib.MeasureTheory.tendsto_liftingQuotient_dirac`,
  `PaperLib.MeasureTheory.weakSetDensity_dirac`: canonical evaluations on Dirac measure liftings.

## References

- A. Ionescu Tulcea and C. Ionescu Tulcea, *Topics in the Theory of Lifting*, Springer, 1969,
  `doi:10.1007/978-3-642-88507-5`.
- D. Maharam, *On a Theorem of Von Neumann*, Proc. Amer. Math. Soc. 9 (1958), 987–994,
  `doi:10.1090/s0002-9939-1958-0105479-6`.
- D. H. Fremlin, *Measure Theory, Vol. 4*, Torres Fremlin, 2003.
- V. I. Bogachev, *Measure Theory, Vol. I, II*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
-/

public section

open Set Filter MeasureTheory
open scoped symmDiff

namespace PaperLib.MeasureTheory

section DensityDifferentiation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The lifting average `(∫ x in A, f x ∂μ) / μ.real A` of a real-valued function `f` on a set
`A` with respect to a measure `μ`. -/
noncomputable def liftingQuotient (μ : Measure Ω) (f : Ω → ℝ) (A : Set Ω) : ℝ :=
  (∫ x in A, f x ∂μ) / μ.real A

/-- Definitional unfolding of `PaperLib.MeasureTheory.liftingQuotient`. -/
theorem liftingQuotient_def (μ : Measure Ω) (f : Ω → ℝ) (A : Set Ω) :
    liftingQuotient μ f A = (∫ x in A, f x ∂μ) / μ.real A := by rfl

/-- Evaluation formula for `PaperLib.MeasureTheory.liftingQuotient`. -/
theorem liftingQuotient_apply (μ : Measure Ω) (f : Ω → ℝ) (A : Set Ω) :
    liftingQuotient μ f A = (∫ x in A, f x ∂μ) / μ.real A := by rfl

private lemma le_liftingQuotient_of_subset {μ : Measure Ω} [IsFiniteMeasure μ]
    (ρ : MeasureLifting μ) {f : Ω → ℝ} (hf : Integrable f μ) {E : Set Ω}
    (hE : MeasurableSet E) {c : ℝ} (hc : ∀ᵐ x ∂μ, x ∈ E → c ≤ f x) {A : Set Ω}
    (hA_meas : MeasurableSet A) (hA_pos : 0 < μ.real A) (hA_sub : A ⊆ ρ E) :
    c ≤ liftingQuotient μ f A := by
  have h_ae : ∀ᵐ x ∂(μ.restrict A), c ≤ f x := by
    filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae (ρ.ae_eq hE),
      ae_restrict_of_ae hc] with x hxA hxρ hxc
    exact hxc (hxρ.mp (hA_sub hxA))
  have hint_const : IntegrableOn (fun _ : Ω ↦ c) A μ :=
    integrableOn_const (measure_lt_top μ A).ne
  have hint_le : ∫ _ in A, c ∂μ ≤ ∫ x in A, f x ∂μ :=
    setIntegral_mono_ae_restrict hint_const hf.integrableOn h_ae
  rw [liftingQuotient_apply, le_div_iff₀ hA_pos]
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using hint_le

private lemma liftingQuotient_le_of_subset {μ : Measure Ω} [IsFiniteMeasure μ]
    (ρ : MeasureLifting μ) {f : Ω → ℝ} (hf : Integrable f μ) {E : Set Ω}
    (hE : MeasurableSet E) {c : ℝ} (hc : ∀ᵐ x ∂μ, x ∈ E → f x ≤ c) {A : Set Ω}
    (hA_meas : MeasurableSet A) (hA_pos : 0 < μ.real A) (hA_sub : A ⊆ ρ E) :
    liftingQuotient μ f A ≤ c := by
  have hc_neg : ∀ᵐ x ∂μ, x ∈ E → -c ≤ (-f) x := by
    filter_upwards [hc] with x hx hxE
    exact neg_le_neg (hx hxE)
  have h_neg := le_liftingQuotient_of_subset ρ hf.neg hE hc_neg hA_meas hA_pos hA_sub
  simp only [liftingQuotient_apply, Pi.neg_apply, integral_neg, neg_div] at h_neg
  exact neg_le_neg_iff.mp h_neg

/-- Density differentiation along a measure lifting: for any integrable function `f : Ω → ℝ` on a
finite measure space `(Ω, μ)` equipped with a measure lifting `ρ`, there exists a measurable
`μ`-null set `Z` such that for every `t ∉ Z`, `liftingQuotient μ f A.1` converges to `f t` along
the directed family `ρ.LiftingSet t`. -/
theorem tendsto_liftingQuotient_of_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    (ρ : MeasureLifting μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∃ Z : Set Ω, MeasurableSet Z ∧ μ Z = 0 ∧
      ∀ t ∉ Z, Filter.Tendsto (fun A : ρ.LiftingSet t ↦ liftingQuotient μ f A.1)
        Filter.atTop (nhds (f t)) := by
  let g : Ω → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  let U : ℚ → Set Ω := fun q ↦ {x : Ω | (q : ℝ) < g x}
  let L : ℚ → Set Ω := fun q ↦ {x : Ω | g x < (q : ℝ)}
  have hU_meas : ∀ q : ℚ, MeasurableSet (U q) := fun q ↦ measurableSet_lt measurable_const hg_meas
  have hL_meas : ∀ q : ℚ, MeasurableSet (L q) := fun q ↦ measurableSet_lt hg_meas measurable_const
  let Z : Set Ω := N₀ ∪ ⋃ q : ℚ, (ρ (U q) ∆ U q ∪ ρ (L q) ∆ L q)
  refine ⟨Z, ?_, ?_, ?_⟩
  · refine hN₀_meas.union (MeasurableSet.iUnion fun q ↦ ?_)
    exact ((ρ.measurableSet_apply (hU_meas q)).symmDiff (hU_meas q)).union
      ((ρ.measurableSet_apply (hL_meas q)).symmDiff (hL_meas q))
  · refine measure_union_null hN₀_zero (measure_iUnion_null fun q ↦ measure_union_null ?_ ?_)
    · exact measure_symmDiff_eq_zero_iff.mpr (ρ.ae_eq (hU_meas q))
    · exact measure_symmDiff_eq_zero_iff.mpr (ρ.ae_eq (hL_meas q))
  · intro t htZ
    have hft : f t = g t := by
      by_contra hne
      exact htZ (Or.inl (hN₀_sub hne))
    have htU : ∀ q : ℚ, (q : ℝ) < g t → t ∈ ρ (U q) := by
      intro q hq
      by_contra ht_not
      have hmem : t ∈ ρ (U q) ∆ U q := Or.inr ⟨hq, ht_not⟩
      exact htZ (Or.inr (Set.mem_iUnion.mpr ⟨q, Or.inl hmem⟩))
    have htL : ∀ q : ℚ, g t < (q : ℝ) → t ∈ ρ (L q) := by
      intro q hq
      by_contra ht_not
      have hmem : t ∈ ρ (L q) ∆ L q := Or.inr ⟨hq, ht_not⟩
      exact htZ (Or.inr (Set.mem_iUnion.mpr ⟨q, Or.inr hmem⟩))
    rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    rw [Filter.eventually_atTop]
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self (g t) hε)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (g t) hε)
    have hA₁_mem : ρ (U q₁) ∈ ρ.nhdsSets t :=
      (ρ.mem_nhdsSets_iff t (ρ (U q₁))).mpr ⟨⟨U q₁, hU_meas q₁, rfl⟩, htU q₁ hq₁_hi⟩
    have hA₂_mem : ρ (L q₂) ∈ ρ.nhdsSets t :=
      (ρ.mem_nhdsSets_iff t (ρ (L q₂))).mpr ⟨⟨L q₂, hL_meas q₂, rfl⟩, htL q₂ hq₂_lo⟩
    let A₁ : ρ.LiftingSet t := ⟨ρ (U q₁), hA₁_mem⟩
    let A₂ : ρ.LiftingSet t := ⟨ρ (L q₂), hA₂_mem⟩
    obtain ⟨A₀, hA₀₁, hA₀₂⟩ := exists_ge_ge A₁ A₂
    refine ⟨A₀, fun A hA ↦ ?_⟩
    have hsub₁ : A.1 ⊆ ρ (U q₁) := MeasureLifting.LiftingSet.le_iff.mp (hA₀₁.trans hA)
    have hsub₂ : A.1 ⊆ ρ (L q₂) := MeasureLifting.LiftingSet.le_iff.mp (hA₀₂.trans hA)
    have h_lo : (q₁ : ℝ) ≤ liftingQuotient μ f A.1 := by
      refine le_liftingQuotient_of_subset ρ hf (hU_meas q₁) ?_
        (ρ.measurableSet_of_mem_nhdsSets A.2) (ρ.real_measure_pos_of_mem_nhdsSets A.2) hsub₁
      filter_upwards [hfg] with x hxfg hxU
      exact hxfg ▸ le_of_lt hxU
    have h_hi : liftingQuotient μ f A.1 ≤ (q₂ : ℝ) := by
      refine liftingQuotient_le_of_subset ρ hf (hL_meas q₂) ?_
        (ρ.measurableSet_of_mem_nhdsSets A.2) (ρ.real_measure_pos_of_mem_nhdsSets A.2) hsub₂
      filter_upwards [hfg] with x hxfg hxL
      exact hxfg ▸ le_of_lt hxL
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, hft]
    exact ⟨by linarith, by linarith⟩

/-- Set-measure form of lifting differentiation: if `ν : Set Ω → ℝ` agrees with the indefinite
integral `A ↦ ∫ x in A, f x ∂μ` on measurable sets for an integrable function `f : Ω → ℝ`, then
`ν A.1 / μ.real A.1` converges to `f t` along `ρ.LiftingSet t` for `μ`-almost every `t : Ω`. -/
theorem tendsto_div_measure_of_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    (ρ : MeasureLifting μ) {ν : Set Ω → ℝ} {f : Ω → ℝ} (hf : Integrable f μ)
    (hν : ∀ A, MeasurableSet A → ν A = ∫ x in A, f x ∂μ) :
    ∃ Z : Set Ω, MeasurableSet Z ∧ μ Z = 0 ∧
      ∀ t ∉ Z, Filter.Tendsto (fun A : ρ.LiftingSet t ↦ ν A.1 / μ.real A.1)
        Filter.atTop (nhds (f t)) := by
  obtain ⟨Z, hZ_meas, hZ_zero, hlim⟩ := tendsto_liftingQuotient_of_integrable ρ hf
  refine ⟨Z, hZ_meas, hZ_zero, fun t htZ ↦ ?_⟩
  have heq : (fun A : ρ.LiftingSet t ↦ ν A.1 / μ.real A.1) =
      (fun A : ρ.LiftingSet t ↦ liftingQuotient μ f A.1) := by
    ext A
    rw [liftingQuotient_apply, hν A.1 (ρ.measurableSet_of_mem_nhdsSets A.2)]
  rw [heq]
  exact hlim t htZ

end DensityDifferentiation

section WeakSetDensity

variable {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]

/-- The vector-valued set quotient `(μ.real A)⁻¹ • ν A` of a set function `ν : Set Ω → E` on a
set `A` with respect to a measure `μ`. -/
noncomputable def vectorSetQuotient (μ : Measure Ω) (ν : Set Ω → E) (A : Set Ω) : E :=
  (μ.real A)⁻¹ • ν A

/-- Definitional unfolding of `PaperLib.MeasureTheory.vectorSetQuotient`. -/
theorem vectorSetQuotient_def (μ : Measure Ω) (ν : Set Ω → E) (A : Set Ω) :
    vectorSetQuotient μ ν A = (μ.real A)⁻¹ • ν A := by rfl

/-- Evaluation formula for `PaperLib.MeasureTheory.vectorSetQuotient`. -/
theorem vectorSetQuotient_apply (μ : Measure Ω) (ν : Set Ω → E) (A : Set Ω) :
    vectorSetQuotient μ ν A = (μ.real A)⁻¹ • ν A := by rfl

/-- When `E = ℝ` and `ν A = ∫ x in A, f x ∂μ`, `vectorSetQuotient μ ν A` coincides with
`liftingQuotient μ f A`. -/
theorem vectorSetQuotient_eq_liftingQuotient (μ : Measure Ω) {ν : Set Ω → ℝ} {f : Ω → ℝ}
    {A : Set Ω} (hν : ν A = ∫ x in A, f x ∂μ) :
    vectorSetQuotient μ ν A = liftingQuotient μ f A := by
  rw [vectorSetQuotient_apply, liftingQuotient_apply, hν, smul_eq_mul, inv_mul_eq_div]

/-- The image of `vectorSetQuotient μ ν` over all lifting neighborhoods `B ∈ ρ.nhdsSets t`
contained in `A`. -/
noncomputable def vectorSetQuotientImage (μ : Measure Ω) (ρ : MeasureLifting μ) (ν : Set Ω → E)
    (t : Ω) (A : Set Ω) : Set E :=
  (fun B : Set Ω ↦ vectorSetQuotient μ ν B) '' {B ∈ ρ.nhdsSets t | B ⊆ A}

/-- Definitional unfolding of `PaperLib.MeasureTheory.vectorSetQuotientImage`. -/
theorem vectorSetQuotientImage_def (μ : Measure Ω) (ρ : MeasureLifting μ) (ν : Set Ω → E)
    (t : Ω) (A : Set Ω) :
    vectorSetQuotientImage μ ρ ν t A =
      (fun B : Set Ω ↦ vectorSetQuotient μ ν B) '' {B ∈ ρ.nhdsSets t | B ⊆ A} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.vectorSetQuotientImage`. -/
theorem mem_vectorSetQuotientImage_iff (μ : Measure Ω) (ρ : MeasureLifting μ) (ν : Set Ω → E)
    (t : Ω) (A : Set Ω) (y : E) :
    y ∈ vectorSetQuotientImage μ ρ ν t A ↔
      ∃ B ∈ ρ.nhdsSets t, B ⊆ A ∧ vectorSetQuotient μ ν B = y := by
  simp [vectorSetQuotientImage_def, and_assoc]

/-- Monotonicity of `vectorSetQuotientImage` in the bounding neighborhood `A`. -/
theorem vectorSetQuotientImage_mono (μ : Measure Ω) (ρ : MeasureLifting μ) (ν : Set Ω → E)
    (t : Ω) {A₁ A₂ : Set Ω} (hA : A₁ ⊆ A₂) :
    vectorSetQuotientImage μ ρ ν t A₁ ⊆ vectorSetQuotientImage μ ρ ν t A₂ := by
  intro y hy
  rcases (mem_vectorSetQuotientImage_iff μ ρ ν t A₁ y).mp hy with ⟨B, hB, hBA, rfl⟩
  exact (mem_vectorSetQuotientImage_iff μ ρ ν t A₂ _).mpr ⟨B, hB, hBA.trans hA, rfl⟩

variable [TopologicalSpace E]

/-- The weak set density of `ν : Set Ω → E` at `t : Ω` with respect to a measure lifting `ρ`: the
set of points `x : E` whose weak image `toWeakSpace ℝ E x` lies in the weak closure of
`vectorSetQuotientImage μ ρ ν t A` for every `A ∈ ρ.nhdsSets t`. -/
noncomputable def weakSetDensity (μ : Measure Ω) (ρ : MeasureLifting μ) (ν : Set Ω → E)
    (t : Ω) : Set E :=
  toWeakSpace ℝ E ⁻¹'
    ⋂ A ∈ ρ.nhdsSets t, closure (toWeakSpace ℝ E '' vectorSetQuotientImage μ ρ ν t A)

/-- Definitional unfolding of `PaperLib.MeasureTheory.weakSetDensity`. -/
theorem weakSetDensity_def (μ : Measure Ω) (ρ : MeasureLifting μ) (ν : Set Ω → E) (t : Ω) :
    weakSetDensity μ ρ ν t =
      toWeakSpace ℝ E ⁻¹'
        ⋂ A ∈ ρ.nhdsSets t, closure (toWeakSpace ℝ E '' vectorSetQuotientImage μ ρ ν t A) := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.weakSetDensity`. -/
theorem mem_weakSetDensity_iff (μ : Measure Ω) (ρ : MeasureLifting μ) (ν : Set Ω → E)
    (t : Ω) (x : E) :
    x ∈ weakSetDensity μ ρ ν t ↔
      ∀ A ∈ ρ.nhdsSets t,
        toWeakSpace ℝ E x ∈ closure (toWeakSpace ℝ E '' vectorSetQuotientImage μ ρ ν t A) := by
  simp [weakSetDensity_def]

private lemma image_toWeakSpace_vectorSetQuotientImage (μ : Measure Ω) (ρ : MeasureLifting μ)
    (ν : Set Ω → E) (t : Ω) (A : ρ.LiftingSet t) :
    toWeakSpace ℝ E '' vectorSetQuotientImage μ ρ ν t A.1 =
      (fun B : ρ.LiftingSet t ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν B.1)) '' Set.Ici A := by
  ext y
  simp only [Set.mem_image, mem_vectorSetQuotientImage_iff, MeasureLifting.LiftingSet.mem_Ici_iff]
  constructor
  · rintro ⟨_, ⟨B, hB, hBA, rfl⟩, rfl⟩
    exact ⟨⟨B, hB⟩, hBA, rfl⟩
  · rintro ⟨⟨B, hB⟩, hBA, rfl⟩
    exact ⟨vectorSetQuotient μ ν B, ⟨B, hB, hBA, rfl⟩, rfl⟩

/-- Expressing `toWeakSpace ℝ E '' vectorSetQuotientImage μ ρ ν t A.1` as the range of the weak
quotient map restricted to the localized lifting section `MeasureLifting.LiftingSet.sub ρ t A`. -/
theorem image_toWeakSpace_vectorSetQuotientImage_eq_range (μ : Measure Ω)
    (ρ : MeasureLifting μ) (ν : Set Ω → E) (t : Ω) (A : ρ.LiftingSet t) :
    toWeakSpace ℝ E '' vectorSetQuotientImage μ ρ ν t A.1 =
      Set.range (fun B : MeasureLifting.LiftingSet.sub ρ t A ↦
        toWeakSpace ℝ E (vectorSetQuotient μ ν B.1.1)) := by
  rw [image_toWeakSpace_vectorSetQuotientImage, Set.image_eq_range]

/-- Kelley's cluster-point characterization of `PaperLib.MeasureTheory.weakSetDensity`: for any
measure lifting `ρ` on `(Ω, μ)` and set function `ν : Set Ω → E` into a real topological vector
space `E`, a point `x : E` belongs to `weakSetDensity μ ρ ν t` if and only if `toWeakSpace ℝ E x`
is a cluster point of the net `A ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν A.1)` along
`ρ.LiftingSet t`. -/
theorem mem_weakSetDensity_iff_mapClusterPt {μ : Measure Ω} (ρ : MeasureLifting μ)
    (ν : Set Ω → E) (t : Ω) (x : E) :
    x ∈ weakSetDensity μ ρ ν t ↔
      MapClusterPt (toWeakSpace ℝ E x) Filter.atTop
        (fun A : ρ.LiftingSet t ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν A.1)) := by
  rw [mapClusterPt_atTop_iff_forall_mem_closure, mem_weakSetDensity_iff]
  constructor
  · intro hx A
    rw [← image_toWeakSpace_vectorSetQuotientImage]
    exact hx A.1 A.2
  · intro hx A hA
    have hmem := hx ⟨A, hA⟩
    rwa [image_toWeakSpace_vectorSetQuotientImage μ ρ ν t ⟨A, hA⟩]

/-- Any weak limit of the net `A ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν A.1)` along
`ρ.LiftingSet t` belongs to `weakSetDensity μ ρ ν t`. -/
theorem mem_weakSetDensity_of_tendsto {μ : Measure Ω} (ρ : MeasureLifting μ)
    (ν : Set Ω → E) (t : Ω) {x : E}
    (hx : Filter.Tendsto (fun A : ρ.LiftingSet t ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν A.1))
      Filter.atTop (nhds (toWeakSpace ℝ E x))) :
    x ∈ weakSetDensity μ ρ ν t :=
  (mem_weakSetDensity_iff_mapClusterPt ρ ν t x).mpr hx.mapClusterPt

/-- In a space with separating continuous dual (in particular any Hausdorff locally convex space),
if the net `A ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν A.1)` converges weakly to `x`, then
`weakSetDensity μ ρ ν t` is the singleton `{x}`. -/
theorem weakSetDensity_eq_singleton_of_tendsto [SeparatingDual ℝ E] {μ : Measure Ω}
    (ρ : MeasureLifting μ) (ν : Set Ω → E) (t : Ω) {x : E}
    (hx : Filter.Tendsto (fun A : ρ.LiftingSet t ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν A.1))
      Filter.atTop (nhds (toWeakSpace ℝ E x))) :
    weakSetDensity μ ρ ν t = {x} := by
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have hcl : MapClusterPt (toWeakSpace ℝ E y) Filter.atTop
        (fun A : ρ.LiftingSet t ↦ toWeakSpace ℝ E (vectorSetQuotient μ ν A.1)) :=
      (mem_weakSetDensity_iff_mapClusterPt ρ ν t y).mp hy
    by_contra hne
    exact clusterPt_iff_not_disjoint.mp (hcl.clusterPt.mono hx)
      (disjoint_nhds_nhds.mpr ((toWeakSpace ℝ E).injective.ne hne))
  · rintro rfl
    exact mem_weakSetDensity_of_tendsto ρ ν t hx

end WeakSetDensity

section Dirac

private lemma eq_univ_of_mem_dirac_nhdsSets {Ω : Type*} [MeasurableSpace Ω] {x t : Ω}
    {A : Set Ω} (hA : A ∈ (MeasureLifting.dirac x).nhdsSets t) : A = Set.univ := by
  rcases ((MeasureLifting.dirac x).mem_nhdsSets_iff t A).mp hA with ⟨⟨E, _, rfl⟩, ht⟩
  rw [MeasureLifting.dirac_apply] at ht ⊢
  ext y
  simp [show x ∈ E from ht]

/-- On a measurable space with measurable singletons equipped with a Dirac mass `Measure.dirac x`
and its canonical lifting `MeasureLifting.dirac x`, `liftingQuotient` converges everywhere to
`f x`. -/
theorem tendsto_liftingQuotient_dirac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (x t : Ω) (f : Ω → ℝ) :
    Filter.Tendsto
      (fun A : (MeasureLifting.dirac x).LiftingSet t ↦ liftingQuotient (Measure.dirac x) f A.1)
      Filter.atTop (nhds (f x)) := by
  have hconst :
      (fun A : (MeasureLifting.dirac x).LiftingSet t ↦
        liftingQuotient (Measure.dirac x) f A.1) = fun _ ↦ f x := by
    ext A
    rw [eq_univ_of_mem_dirac_nhdsSets A.2, liftingQuotient_apply, setIntegral_univ,
      integral_dirac, Measure.real_def, measure_univ, ENNReal.toReal_one, div_one]
  rw [hconst]
  exact tendsto_const_nhds

/-- For a Dirac mass `Measure.dirac x` and its canonical lifting `MeasureLifting.dirac x`, the
weak set density in any space with separating continuous dual collapses to `{ν Set.univ}`. -/
theorem weakSetDensity_dirac {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [SeparatingDual ℝ E] (x t : Ω) (ν : Set Ω → E) :
    weakSetDensity (Measure.dirac x) (MeasureLifting.dirac x) ν t = {ν Set.univ} := by
  refine weakSetDensity_eq_singleton_of_tendsto (MeasureLifting.dirac x) ν t ?_
  have hconst :
      (fun A : (MeasureLifting.dirac x).LiftingSet t ↦
        toWeakSpace ℝ E (vectorSetQuotient (Measure.dirac x) ν A.1)) =
      fun _ ↦ toWeakSpace ℝ E (ν Set.univ) := by
    ext A
    rw [eq_univ_of_mem_dirac_nhdsSets A.2, vectorSetQuotient_apply, Measure.real_def,
      measure_univ, ENNReal.toReal_one, inv_one, one_smul]
  rw [hconst]
  exact tendsto_const_nhds

end Dirac

end PaperLib.MeasureTheory
