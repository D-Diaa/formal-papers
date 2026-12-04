module

public import PaperLib.MeasureTheory.Geometric.Varifold
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Integral
public import TauCeti.Analysis.InnerProductSpace.Comass

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentCone
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# Oriented Rectifiable Sets, Integration Currents, and the Rectifiable / Integral Current Hierarchy

Core definitions and foundational API for oriented countably rectifiable sets, integration
`k`-currents, and the rectifiable / integer-multiplicity rectifiable / integral `k`-current
hierarchy on open domains `Ω : Opens E` of a finite-dimensional real inner product space `E`:

1. **Borel structure and orthonormal blade norm on `⋀[ℝ]^k E`**:
   `exteriorPower.instMeasurableSpace`, `exteriorPower.instBorelSpace`, and
   `exteriorPower.norm_ιMulti_of_orthonormal`.
2. **Simple unit `k`-vector orientations (`MeasureTheory.IsSimpleUnitOrientationOn`)**:
   `(μHE[k].restrict (Ω ∩ M))`-strongly measurable `k`-vector fields `ξ : E → ⋀[ℝ]^k E` equal
   `μHE[k]`-almost everywhere on `Ω ∩ M` to `v₁ ∧ ⋯ ∧ vₖ` for an orthonormal `k`-frame in an
   approximate tangent `k`-plane of `M`, with monotonicity, negation, a.e. congruence, unit
   Hilbert and dual-comass norms, positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`,
   and Borel measurable existence
   (`TauCeti.CountablyRectifiable.exists_measurable_simpleUnitOrientation`).
3. **Rectifiable integration `k`-currents (`Distribution.rectifiableIntegrationCurrent`)**:
   bilinear form–vector pairing `Distribution.formVectorPairingCLM` and continuous linear
   functionals `ω ↦ ∫ x in (Ω : Set E) ∩ M, θ x * ⟨ξ x, ω x⟩ ∂μHE[k]` via
   `TestFunction.integralAgainstBilinCLM` when `x ↦ θ x • ξ x` is locally
   `(μHE[k].restrict M)`-integrable on `Ω` (and `0` otherwise), with scalar linearity, restriction
   compatibility, and almost-everywhere congruence on `(Ω : Set E) ∩ M`.
4. **Rectifiable, integer-multiplicity rectifiable, and integral `k`-currents**:
   `Distribution.IsRectifiableCurrentOn`, `Distribution.IsIntegerRectifiableCurrentOn`, and
   `Distribution.IsIntegralCurrentOn`, with degree-`0` and degree-`(m + 1)` characterizations,
   hierarchy inclusions, negation and scalar closure, and boundary closure (`∂ ∘ ∂ = 0`).

## Main declarations

- `exteriorPower.instMeasurableSpace`, `exteriorPower.instBorelSpace`,
  `exteriorPower.norm_ιMulti_of_orthonormal`
- `MeasureTheory.IsSimpleUnitOrientationOn`,
  `MeasureTheory.IsSimpleUnitOrientationOn.ae_norm_eq_one`,
  `MeasureTheory.isSimpleUnitOrientationOn_univ_fin_two`,
  `MeasureTheory.not_isSimpleUnitOrientationOn_zero_univ_fin_two`,
  `TauCeti.CountablyRectifiable.exists_measurable_simpleUnitOrientation`
- `Distribution.formVectorPairingCLM`, `Distribution.rectifiableIntegrationCurrent`,
  `Distribution.rectifiableIntegrationCurrent_apply`,
  `Distribution.rectifiableIntegrationCurrent_comp_monoCLM`
- `Distribution.IsRectifiableCurrentOn`, `Distribution.IsIntegerRectifiableCurrentOn`,
  `Distribution.IsIntegralCurrentOn`, `Distribution.IsIntegralCurrentOn.comp_extDerivCLM`
-/

@[expose] public section

open Set Filter Metric Module Topology TopologicalSpace MeasureTheory Measure
  TestFunction InnerProductSpace
open scoped ENNReal NNReal Distributions RealInnerProductSpace

namespace exteriorPower

/-- Borel measurable space structure on `⋀[ℝ]^k E` for a finite-dimensional real inner product
space `E`. -/
noncomputable instance instMeasurableSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} : MeasurableSpace (⋀[ℝ]^k E) := borel _

/-- `⋀[ℝ]^k E` equipped with its Borel σ-algebra is a Borel measurable space. -/
instance instBorelSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} : BorelSpace (⋀[ℝ]^k E) := ⟨rfl⟩

/-- The simple `k`-vector `v₁ ∧ ⋯ ∧ vₖ` of an orthonormal `k`-tuple `v : Fin k → E` has Hilbert
norm `1`. -/
theorem norm_ιMulti_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {v : Fin k → E}
    (hv : Orthonormal ℝ v) : ‖exteriorPower.ιMulti ℝ k v‖ = 1 := by
  have hsq := exteriorPower.norm_ιMulti_sq v
  rw [Matrix.gram_eq_one_iff_orthonormal.mpr hv, Matrix.det_one] at hsq
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (exteriorPower.ιMulti ℝ k v)])

end exteriorPower

/-! ### Simple Unit `k`-Vector Orientations -/

private lemma continuous_ιMulti {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) :
    Continuous (exteriorPower.ιMulti ℝ k : (Fin k → E) → ⋀[ℝ]^k E) :=
  (exteriorPower.ιMulti ℝ k).toMultilinearMap.continuous_of_finiteDimensional

namespace MeasureTheory

section SimpleUnitOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A map `ξ : E → ⋀[ℝ]^k E` is a *measurable simple unit `k`-vector orientation* of `M ⊆ E` on
`Ω ⊆ E` if `ξ` is `(μHE[k].restrict (Ω ∩ M))`-strongly measurable and, for `μHE[k]`-almost every
`x ∈ Ω ∩ M`, there exist an approximate tangent `k`-plane `P` of `M` at `x` and an orthonormal
`k`-tuple `v : Fin k → E` in `P` such that `ξ x = v₁ ∧ ⋯ ∧ vₖ`. -/
def IsSimpleUnitOrientationOn (k : ℕ) (Ω : Set E) (M : Set E) (ξ : E → ⋀[ℝ]^k E) : Prop :=
  AEStronglyMeasurable ξ (μHE[k].restrict (Ω ∩ M)) ∧
    ∀ᵐ x ∂μHE[k], x ∈ Ω ∩ M → ∃ (P : Submodule ℝ E) (v : Fin k → E),
      IsApproximateTangentPlaneAt k M x P ∧ Orthonormal ℝ v ∧ (∀ i, v i ∈ P) ∧
      ξ x = exteriorPower.ιMulti ℝ k v

/-- Unfolding definition of `MeasureTheory.IsSimpleUnitOrientationOn`. -/
theorem isSimpleUnitOrientationOn_def (k : ℕ) (Ω M : Set E) (ξ : E → ⋀[ℝ]^k E) :
    IsSimpleUnitOrientationOn k Ω M ξ = (AEStronglyMeasurable ξ (μHE[k].restrict (Ω ∩ M)) ∧
      ∀ᵐ x ∂μHE[k], x ∈ Ω ∩ M → ∃ (P : Submodule ℝ E) (v : Fin k → E),
        IsApproximateTangentPlaneAt k M x P ∧ Orthonormal ℝ v ∧ (∀ i, v i ∈ P) ∧
        ξ x = exteriorPower.ιMulti ℝ k v) := rfl

/-- Characterization of `MeasureTheory.IsSimpleUnitOrientationOn`. -/
@[grind =] theorem isSimpleUnitOrientationOn_iff {k : ℕ} {Ω M : Set E} {ξ : E → ⋀[ℝ]^k E} :
    IsSimpleUnitOrientationOn k Ω M ξ ↔ AEStronglyMeasurable ξ (μHE[k].restrict (Ω ∩ M)) ∧
      ∀ᵐ x ∂μHE[k], x ∈ Ω ∩ M → ∃ (P : Submodule ℝ E) (v : Fin k → E),
        IsApproximateTangentPlaneAt k M x P ∧ Orthonormal ℝ v ∧ (∀ i, v i ∈ P) ∧
        ξ x = exteriorPower.ιMulti ℝ k v := Iff.rfl

namespace IsSimpleUnitOrientationOn

/-- Monotonicity of `IsSimpleUnitOrientationOn` with respect to the domain `Ω`. -/
theorem mono {k : ℕ} {Ω₁ Ω₂ M : Set E} {ξ : E → ⋀[ℝ]^k E}
    (h : IsSimpleUnitOrientationOn k Ω₂ M ξ) (hΩ : Ω₁ ⊆ Ω₂) :
    IsSimpleUnitOrientationOn k Ω₁ M ξ :=
  ⟨h.1.mono_measure (Measure.restrict_mono (inter_subset_inter_left M hΩ) le_rfl),
    h.2.mono fun _ hx hx₁ ↦ hx ⟨hΩ hx₁.1, hx₁.2⟩⟩

/-- Negating a simple unit `k`-vector orientation for `1 ≤ k` yields another simple unit
`k`-vector orientation by reversing the first basis vector. -/
theorem neg {k : ℕ} {Ω M : Set E} {ξ : E → ⋀[ℝ]^k E} (hk : 1 ≤ k)
    (h : IsSimpleUnitOrientationOn k Ω M ξ) : IsSimpleUnitOrientationOn k Ω M (-ξ) := by
  refine ⟨h.1.neg, h.2.mono fun x hx hxΩM ↦ ?_⟩
  obtain ⟨P, v, hP, hv, hvP, hξ⟩ := hx hxΩM
  let i₀ : Fin k := ⟨0, hk⟩
  let v' : Fin k → E := Function.update v i₀ (-v i₀)
  have hv' : Orthonormal ℝ v' := ⟨fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hi <;> simp [v', hv.1, *],
    fun {i j} hij ↦ by
      rcases eq_or_ne i i₀ with rfl | hi <;> rcases eq_or_ne j i₀ with rfl | hj
      · exact absurd rfl hij
      all_goals simp [v', hv.2 hij, *]⟩
  refine ⟨P, v', hP, hv', fun i ↦ ?_, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · simpa [v'] using P.neg_mem (hvP i₀)
    · simpa [v', hi] using hvP i
  · rw [Pi.neg_apply, hξ]
    have hsmul := (exteriorPower.ιMulti ℝ k).toMultilinearMap.map_update_smul v i₀ (-1 : ℝ) (v i₀)
    simp only [neg_one_smul, Function.update_eq_self] at hsmul; exact hsmul.symm

/-- Congruence of `IsSimpleUnitOrientationOn` under `(μHE[k].restrict (Ω ∩ M))`-a.e. equality
when `Ω ∩ M` is `μHE[k]`-null-measurable. -/
theorem congr_ae {k : ℕ} {Ω M : Set E} {ξ₁ ξ₂ : E → ⋀[ℝ]^k E}
    (h : IsSimpleUnitOrientationOn k Ω M ξ₁) (hΩM : NullMeasurableSet (Ω ∩ M) μHE[k])
    (heq : ξ₁ =ᵐ[μHE[k].restrict (Ω ∩ M)] ξ₂) : IsSimpleUnitOrientationOn k Ω M ξ₂ := by
  refine ⟨h.1.congr heq, ?_⟩
  filter_upwards [h.2, (ae_restrict_iff'₀ hΩM).mp heq] with x hx hxeq hxΩM
  obtain ⟨P, v, hP, hv, hvP, hξ₁⟩ := hx hxΩM
  exact ⟨P, v, hP, hv, hvP, (hxeq hxΩM).symm.trans hξ₁⟩

/-- A simple unit `k`-vector orientation has Hilbert norm `1` and dual-comass norm `1` at
`μHE[k]`-almost every `x ∈ Ω ∩ M`. -/
theorem ae_norm_eq_one {k : ℕ} {Ω M : Set E} {ξ : E → ⋀[ℝ]^k E}
    (h : IsSimpleUnitOrientationOn k Ω M ξ) :
    ∀ᵐ x ∂μHE[k], x ∈ Ω ∩ M → ‖ξ x‖ = 1 ∧ ‖exteriorPower.formDualEquiv ℝ E k (ξ x)‖ = 1 := by
  filter_upwards [h.2] with x hx hxΩM
  obtain ⟨_, v, _, hv, _, hξ⟩ := hx hxΩM
  rw [hξ, exteriorPower.norm_formDualEquiv_ιMulti, exteriorPower.norm_ιMulti_of_orthonormal hv]
  exact ⟨rfl, rfl⟩

end IsSimpleUnitOrientationOn

/-- Every `k`-vector field is vacuously a simple unit orientation on the empty domain `∅`. -/
@[simp] theorem isSimpleUnitOrientationOn_empty_left (k : ℕ) (M : Set E) (ξ : E → ⋀[ℝ]^k E) :
    IsSimpleUnitOrientationOn k (∅ : Set E) M ξ :=
  ⟨by simp, Eventually.of_forall fun _ hx ↦ False.elim hx.1⟩

/-- Every `k`-vector field is vacuously a simple unit orientation of the empty set `∅`. -/
@[simp] theorem isSimpleUnitOrientationOn_empty_right (k : ℕ) (Ω : Set E) (ξ : E → ⋀[ℝ]^k E) :
    IsSimpleUnitOrientationOn k Ω (∅ : Set E) ξ :=
  ⟨by simp, Eventually.of_forall fun _ hx ↦ False.elim hx.2⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the constant standard bivector `e₀ ∧ e₁` is a
measurable simple unit `2`-vector orientation of `univ` on `univ`. -/
theorem isSimpleUnitOrientationOn_univ_fin_two :
    IsSimpleUnitOrientationOn 2 (univ : Set (EuclideanSpace ℝ (Fin 2))) univ
      (fun _ ↦ exteriorPower.ιMulti ℝ 2 (EuclideanSpace.basisFun (Fin 2) ℝ)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  exact ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ _ ↦
    ⟨⊤, b, isApproximateTangentPlaneAt_submodule (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (by rw [finrank_top, finrank_euclideanSpace_fin]) Submodule.mem_top, b.orthonormal,
      fun _ ↦ Submodule.mem_top, rfl⟩⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the zero bivector field is not a simple unit
`2`-vector orientation of `univ` on `univ`. -/
theorem not_isSimpleUnitOrientationOn_zero_univ_fin_two :
    ¬ IsSimpleUnitOrientationOn 2 (univ : Set (EuclideanSpace ℝ (Fin 2))) univ
      (0 : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have hae := h.ae_norm_eq_one
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hae
  have h0 : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
    refine measure_mono_null (fun x _ ↦ ?_) (ae_iff.mp hae)
    intro hall; have h1 := (hall ⟨trivial, trivial⟩).1; simp at h1
  exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne' h0

end SimpleUnitOrientation

end MeasureTheory

/-! ### Existence of Borel Simple Unit Orientations on Rectifiable Sets -/

private lemma exists_measurable_patch_orientation {U V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace U] [BorelSpace U]
    [MeasurableSpace V] [BorelSpace V] {f : U → V} {s : Set U} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hs : MeasurableSet s)
    (hi : AntilipschitzWith L (s.domRestrict f)) :
    ∃ ξ : V → ⋀[ℝ]^(finrank ℝ U) V, Measurable ξ ∧
      ∀ᵐ y ∂(μHE[finrank ℝ U] : Measure V), y ∈ f '' s →
        ∃ (P : Submodule ℝ V) (v : Fin (finrank ℝ U) → V),
          finrank ℝ P = finrank ℝ U ∧ Orthonormal ℝ v ∧ (∀ i, v i ∈ P) ∧
          ξ y = exteriorPower.ιMulti ℝ (finrank ℝ U) v ∧
          ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f '' s, dist z y < r →
            infDist (z - y) (P : Set V) ≤ ε * dist z y := by
  let k := finrank ℝ U
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  have hi' : AntilipschitzWith L (s.domRestrict g) := fun x y ↦ by
    simpa only [domRestrict_apply, ← hfg x.property, ← hfg y.property] using hi x y
  rw [image_congr hfg]
  have he : MeasurableEmbedding (s.domRestrict g) :=
    hg.continuous.continuousOn.measurableEmbedding hs (injOn_iff_injective.mpr hi'.injective)
  let b : OrthonormalBasis (Fin k) ℝ U := stdOrthonormalBasis ℝ U
  let rawVec (i : Fin k) (u : U) : V := fderiv ℝ g u (b i)
  have hraw_m (i : Fin k) : Measurable (rawVec i) :=
    (measurable_fderiv ℝ g).apply_continuousLinearMap (b i)
  let gsVec (i : Fin k) (u : U) : V := gramSchmidtNormed ℝ (fun j ↦ rawVec j u) i
  have hAm : Measurable (fun u : s ↦ exteriorPower.ιMulti ℝ k (fun i ↦ gsVec i u.1)) :=
    (continuous_ιMulti k).measurable.comp (measurable_pi_iff.mpr fun i ↦
      (Measurable.gramSchmidtNormed hraw_m i).comp measurable_subtype_coe)
  obtain ⟨ξ, hξm, hξ⟩ := he.exists_measurable_extend hAm (fun _ ↦ ⟨0⟩)
  refine ⟨ξ, hξm, ?_⟩
  filter_upwards [hg.ae_exists_fderiv_range_forall_infDist_le hi'] with y hy hyimg
  obtain ⟨u, hu, rfl, hdim, hcone⟩ := hy hyimg
  have hinj : Function.Injective (fderiv ℝ g u).toLinearMap := by
    refine LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)
    have hrank := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g u).toLinearMap
    have hdim' : finrank ℝ ↥(LinearMap.range (fderiv ℝ g u).toLinearMap) = finrank ℝ U := hdim
    omega
  have hli : LinearIndependent ℝ (fun j : Fin k ↦ rawVec j u) :=
    b.toBasis.linearIndependent.map' (fderiv ℝ g u).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have hmem (i : Fin k) : gsVec i u ∈ (fderiv ℝ g u).range := by
    have hsp : gsVec i u ∈ Submodule.span ℝ (range fun j : Fin k ↦ rawVec j u) := by
      rw [← span_gramSchmidt ℝ (fun j : Fin k ↦ rawVec j u),
        ← span_gramSchmidtNormed_range (𝕜 := ℝ) (fun j : Fin k ↦ rawVec j u)]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨b j, rfl⟩) hsp
  exact ⟨(fderiv ℝ g u).range, fun i ↦ gsVec i u, hdim, gramSchmidtNormed_orthonormal hli, hmem,
    congrFun hξ ⟨u, hu⟩, hcone⟩

namespace TauCeti.CountablyRectifiable

section MeasurableOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_measurable_cover_orientation {k : ℕ} {M : Set E}
    (hM : TauCeti.CountablyRectifiable k M) :
    ∃ (T : ℕ → Set E) (ξ : ℕ → E → ⋀[ℝ]^k E),
      (∀ n, MeasurableSet (T n)) ∧ (∀ n, Measurable (ξ n)) ∧ μHE[k] (M \ ⋃ n, T n) = 0 ∧
      ∀ n, ∀ y ∈ T n, ∃ (P : Submodule ℝ E) (v : Fin k → E),
        finrank ℝ P = k ∧ Orthonormal ℝ v ∧ (∀ i, v i ∈ P) ∧ ξ n y = exteriorPower.ιMulti ℝ k v ∧
        ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ T n, dist z y < r →
          infDist (z - y) (P : Set E) ≤ ε * dist z y := by
  classical
  obtain ⟨A, f, hAm, hbi, hcover⟩ := hM.exists_bilipschitz_cover
  choose K L hLip hAnti using hbi
  have hex (n : ℕ) : ∃ ξ : E → ⋀[ℝ]^k E, Measurable ξ ∧
      ∀ᵐ y ∂(μHE[k] : Measure E), y ∈ f n '' A n →
        ∃ (P : Submodule ℝ E) (v : Fin k → E),
          finrank ℝ P = k ∧ Orthonormal ℝ v ∧ (∀ i, v i ∈ P) ∧ ξ y = exteriorPower.ιMulti ℝ k v ∧
          ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f n '' A n, dist z y < r →
            infDist (z - y) (P : Set E) ≤ ε * dist z y := by
    have hp := exists_measurable_patch_orientation (hLip n).lipschitzOnWith (hAm n) (hAnti n)
    rwa [finrank_euclideanSpace_fin] at hp
  choose ξ hξm hξ using hex
  have hSm (n : ℕ) : MeasurableSet (f n '' A n) :=
    (hAm n).image_of_continuousOn_injOn (hLip n).continuous.continuousOn
      (injOn_iff_injective.mpr (hAnti n).injective)
  choose B hBae hBm hB using fun n ↦ (hξ n).exists_measurable_mem
  refine ⟨fun n ↦ f n '' A n ∩ B n, ξ, fun n ↦ (hSm n).inter (hBm n), hξm, ?_, fun n y hy ↦ ?_⟩
  · refine ae_subset.mp ((ae_subset.mpr hcover).trans (.countable_iUnion fun n ↦ ?_))
    filter_upwards [hBae n] with y hy hys using ⟨hys, hy⟩
  · obtain ⟨P, v, hdim, horth, hmem, hξy, hcone⟩ := hB n y hy.2 hy.1
    exact ⟨P, v, hdim, horth, hmem, hξy, fun ε hε ↦
      let ⟨r, hr, hloc⟩ := hcone ε hε; ⟨r, hr, fun z hz ↦ hloc z hz.1⟩⟩

/-- **Existence of Borel simple unit `k`-vector orientations.** Every `μHE[k]`-null-measurable
countably `k`-rectifiable subset `M ⊆ E` with locally finite `μHE[k].restrict M` measure admits a
Borel measurable simple unit `k`-vector orientation `ξ : E → ⋀[ℝ]^k E` on `univ`. -/
theorem exists_measurable_simpleUnitOrientation {k : ℕ} {M : Set E}
    (hM : TauCeti.CountablyRectifiable k M) (hMm : NullMeasurableSet M μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] :
    ∃ ξ : E → ⋀[ℝ]^k E, Measurable ξ ∧ MeasureTheory.IsSimpleUnitOrientationOn k univ M ξ := by
  classical
  obtain ⟨T, A, hTm, hAm, hcover, hcone⟩ := hM.exists_measurable_cover_orientation
  let S := ⋃ n, T n
  have hindex (x : S) : ∃ n, (x : E) ∈ T n := mem_iUnion.mp x.property
  have hFm : Measurable (fun x : S ↦ A (Nat.find (hindex x)) x) := Measurable.find
    (fun n ↦ (hAm n).comp measurable_subtype_coe)
    (fun n ↦ (hTm n).preimage measurable_subtype_coe) hindex
  obtain ⟨ξ, hξm, hξ⟩ :=
    (MeasurableEmbedding.subtype_coe (.iUnion hTm)).exists_measurable_extend hFm (fun _ ↦ ⟨0⟩)
  have hzero (n : ℕ) : ∀ᵐ x ∂μHE[k], x ∉ M \ T n → Tendsto (fun r ↦
      μHE[k] ((M \ T n) ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    have : IsLocallyFiniteMeasure (μHE[k].restrict (M \ T n)) := by
      rw [Set.sdiff_eq, inter_comm, ← Measure.restrict_restrict (hTm n).compl]; infer_instance
    exact
      TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure
        k (hMm.diff (hTm n).nullMeasurableSet)
  refine ⟨ξ, hξm, hξm.aestronglyMeasurable, ?_⟩
  filter_upwards [ae_subset.mpr hcover, ae_all_iff.mpr hzero,
    hM.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hMm] with x hcov hz hd ⟨_, hxM⟩
  have hxS : x ∈ S := hcov hxM
  let n := Nat.find (hindex ⟨x, hxS⟩)
  have hxn : x ∈ T n := Nat.find_spec (hindex ⟨x, hxS⟩)
  obtain ⟨P, v, hdim, horth, hmem, hAn, hP⟩ := hcone n x hxn
  refine ⟨P, v, MeasureTheory.isApproximateTangentPlaneAt_iff.mpr
    ⟨hdim, by rw [(hd hxM).limsup_eq]; exact zero_lt_one, fun ε hε ↦ ?_⟩,
    horth, hmem, (congrFun hξ ⟨x, hxS⟩).trans hAn⟩
  obtain ⟨δ, hδ, hlocal⟩ := hP ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz n fun h ↦ h.2 hxn)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)] with r hr
  gcongr; intro z hz'
  exact ⟨⟨hz'.1.1, fun hzT ↦
    (not_lt_of_ge (hlocal z hzT ((mem_closedBall.mp hz'.1.2).trans_lt hr))) hz'.2⟩, hz'.1.2⟩

end MeasurableOrientation

end TauCeti.CountablyRectifiable

/-! ### Integration `k`-Currents and the Rectifiable / Integral Current Hierarchy -/

namespace Distribution

section PairingBilin

/-- Continuous bilinear pairing `(ω, ξ) ↦ exteriorPower.formDualEquiv ℝ E k ξ ω` between
alternating `k`-forms `E [⋀^Fin k]→L[ℝ] ℝ` and `k`-vectors `⋀[ℝ]^k E`. -/
noncomputable def formVectorPairingCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (⋀[ℝ]^k E) →L[ℝ] ℝ :=
  ((exteriorPower.formDualEquiv ℝ E k).toLinearMap.toContinuousLinearMap).flip

/-- Unfolding definition of `Distribution.formVectorPairingCLM`. -/
theorem formVectorPairingCLM_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    formVectorPairingCLM E k =
      ((exteriorPower.formDualEquiv ℝ E k).toLinearMap.toContinuousLinearMap).flip := rfl

/-- Pointwise evaluation of `Distribution.formVectorPairingCLM`. -/
@[simp, grind =] theorem formVectorPairingCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    (ω : E [⋀^Fin k]→L[ℝ] ℝ) (ξ : ⋀[ℝ]^k E) :
    formVectorPairingCLM E k ω ξ = exteriorPower.formDualEquiv ℝ E k ξ ω := rfl

end PairingBilin

section IntegrationCurrent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **integration `k`-current** `⟦M, ξ, θ⟧_Ω` on test `k`-forms `𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)`.
When `x ↦ θ x • ξ x` is locally `(μHE[k].restrict M)`-integrable on `Ω`, it evaluates on `ω` as
`∫ x in (Ω : Set E) ∩ M, θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂μHE[k]`; otherwise
it is `0`. -/
noncomputable def rectifiableIntegrationCurrent {k : ℕ} (Ω : Opens E) (M : Set E)
    (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ) : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  integralAgainstBilinCLM (formVectorPairingCLM E k) (μHE[k].restrict M) (fun x ↦ θ x • ξ x)

/-- Unfolding definition of `Distribution.rectifiableIntegrationCurrent`. -/
theorem rectifiableIntegrationCurrent_def {k : ℕ} (Ω : Opens E) (M : Set E)
    (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ) :
    rectifiableIntegrationCurrent Ω M ξ θ =
      integralAgainstBilinCLM (formVectorPairingCLM E k) (μHE[k].restrict M)
        (fun x ↦ θ x • ξ x) := rfl

/-- Evaluation of `rectifiableIntegrationCurrent` under local integrability of `x ↦ θ x • ξ x`. -/
theorem rectifiableIntegrationCurrent_apply {k : ℕ} {Ω : Opens E} {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ}
    (h : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M))
    (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) :
    rectifiableIntegrationCurrent Ω M ξ θ ω =
      ∫ x in (Ω : Set E) ∩ M, θ x * exteriorPower.formDualEquiv ℝ E k (ξ x) (ω x) ∂μHE[k] := by
  rw [rectifiableIntegrationCurrent_def, integralAgainstBilinCLM_eq_integral h,
    ← Measure.restrict_restrict Ω.isOpen.measurableSet]
  have hcompl : ∀ x ∉ (Ω : Set E), formVectorPairingCLM E k (ω x) (θ x • ξ x) = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ω.tsupport_subset h), map_zero, zero_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  congr 1; ext x; simp [formVectorPairingCLM_apply]

/-- When `x ↦ θ x • ξ x` is not locally `(μHE[k].restrict M)`-integrable on `Ω`,
`rectifiableIntegrationCurrent Ω M ξ θ` vanishes. -/
theorem rectifiableIntegrationCurrent_of_not_locallyIntegrableOn {k : ℕ} {Ω : Opens E} {M : Set E}
    {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ}
    (h : ¬ LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M)) :
    rectifiableIntegrationCurrent Ω M ξ θ = 0 :=
  integralAgainstBilinCLM_eq_zero h

/-- The rectifiable integration current over the empty set `∅` vanishes. -/
@[simp] theorem rectifiableIntegrationCurrent_empty {k : ℕ} (Ω : Opens E)
    (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ) :
    rectifiableIntegrationCurrent Ω (∅ : Set E) ξ θ = 0 := by
  ext ω
  have hloc : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict (∅ : Set E)) := by
    rw [Measure.restrict_empty, locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    exact fun _ _ _ ↦ by simp [IntegrableOn]
  rw [rectifiableIntegrationCurrent_apply hloc, inter_empty, setIntegral_empty, zero_apply]

/-- The rectifiable integration current with zero orientation field `0` vanishes. -/
@[simp] theorem rectifiableIntegrationCurrent_zero_left {k : ℕ} (Ω : Opens E) (M : Set E)
    (θ : E → ℝ) : rectifiableIntegrationCurrent Ω M (0 : E → ⋀[ℝ]^k E) θ = 0 := by
  ext ω
  rw [rectifiableIntegrationCurrent_apply
    (by simpa only [Pi.zero_apply, smul_zero] using locallyIntegrableOn_zero)]; simp

/-- The rectifiable integration current with zero multiplicity `0` vanishes. -/
@[simp] theorem rectifiableIntegrationCurrent_zero_right {k : ℕ} (Ω : Opens E) (M : Set E)
    (ξ : E → ⋀[ℝ]^k E) : rectifiableIntegrationCurrent Ω M ξ (0 : E → ℝ) = 0 := by
  ext ω
  rw [rectifiableIntegrationCurrent_apply
    (by simpa only [Pi.zero_apply, zero_smul] using locallyIntegrableOn_zero)]; simp

/-- Scalar-multiple homogeneity in the multiplicity `θ`. -/
@[simp] theorem rectifiableIntegrationCurrent_smul {k : ℕ} (Ω : Opens E) (M : Set E)
    (ξ : E → ⋀[ℝ]^k E) (c : ℝ) (θ : E → ℝ) :
    rectifiableIntegrationCurrent Ω M ξ (c • θ) = c • rectifiableIntegrationCurrent Ω M ξ θ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hfun : (fun x ↦ (c • θ) x • ξ x) = c • fun x ↦ θ x • ξ x := funext fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; exact mul_smul c (θ x) (ξ x)
  by_cases h : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M)
  · ext ω
    rw [smul_apply, smul_eq_mul, rectifiableIntegrationCurrent_apply (hfun ▸ h.smul c),
      rectifiableIntegrationCurrent_apply h, ← integral_const_mul]
    congr 1; ext x; simp [mul_assoc]
  · have hcθ : ¬ LocallyIntegrableOn (fun x ↦ (c • θ) x • ξ x) Ω (μHE[k].restrict M) := fun h' ↦
      h (((locallyIntegrableOn_smul_iff c).mp (hfun ▸ h')).resolve_left hc)
    rw [rectifiableIntegrationCurrent_of_not_locallyIntegrableOn h,
      rectifiableIntegrationCurrent_of_not_locallyIntegrableOn hcθ, smul_zero]

/-- Negating the multiplicity `θ` negates `rectifiableIntegrationCurrent`. -/
@[simp] theorem rectifiableIntegrationCurrent_neg_right {k : ℕ} (Ω : Opens E) (M : Set E)
    (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ) :
    rectifiableIntegrationCurrent Ω M ξ (-θ) = -rectifiableIntegrationCurrent Ω M ξ θ := by
  rw [← neg_one_smul ℝ θ, rectifiableIntegrationCurrent_smul]; ext ω; simp

/-- Negating the orientation field `ξ` negates `rectifiableIntegrationCurrent`. -/
@[simp] theorem rectifiableIntegrationCurrent_neg_left {k : ℕ} (Ω : Opens E) (M : Set E)
    (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ) :
    rectifiableIntegrationCurrent Ω M (-ξ) θ = -rectifiableIntegrationCurrent Ω M ξ θ := by
  have hfun : (fun x ↦ θ x • (-ξ) x) = -fun x ↦ θ x • ξ x := by ext x; simp
  by_cases h : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M)
  · ext ω
    rw [_root_.neg_apply, rectifiableIntegrationCurrent_apply (hfun ▸ h.neg),
      rectifiableIntegrationCurrent_apply h, ← integral_neg]
    congr 1; ext x; simp
  · have hneg : ¬ LocallyIntegrableOn (fun x ↦ θ x • (-ξ) x) Ω (μHE[k].restrict M) := fun h' ↦
      h (locallyIntegrableOn_neg_iff.mp (hfun ▸ h'))
    rw [rectifiableIntegrationCurrent_of_not_locallyIntegrableOn h,
      rectifiableIntegrationCurrent_of_not_locallyIntegrableOn hneg, neg_zero]

/-- Almost-everywhere congruence of `rectifiableIntegrationCurrent` on `(Ω : Set E) ∩ M`. -/
theorem rectifiableIntegrationCurrent_congr_ae {k : ℕ} {Ω : Opens E} {M : Set E}
    {ξ₁ ξ₂ : E → ⋀[ℝ]^k E} {θ₁ θ₂ : E → ℝ}
    (heq : (fun x ↦ θ₁ x • ξ₁ x) =ᵐ[μHE[k].restrict ((Ω : Set E) ∩ M)] (fun x ↦ θ₂ x • ξ₂ x)) :
    rectifiableIntegrationCurrent Ω M ξ₁ θ₁ = rectifiableIntegrationCurrent Ω M ξ₂ θ₂ := by
  have heq' : (fun x ↦ θ₁ x • ξ₁ x) =ᵐ[(μHE[k].restrict M).restrict Ω] (fun x ↦ θ₂ x • ξ₂ x) := by
    rwa [Measure.restrict_restrict Ω.isOpen.measurableSet]
  by_cases h₁ : LocallyIntegrableOn (fun x ↦ θ₁ x • ξ₁ x) Ω (μHE[k].restrict M)
  · ext ω
    rw [rectifiableIntegrationCurrent_apply h₁, rectifiableIntegrationCurrent_apply (h₁.congr heq')]
    refine integral_congr_ae (heq.mono fun x hx ↦ ?_)
    simpa only [map_smul, smul_apply, smul_eq_mul] using
      congrArg (fun v ↦ exteriorPower.formDualEquiv ℝ E k v (ω x)) hx
  · rw [rectifiableIntegrationCurrent_of_not_locallyIntegrableOn h₁,
      rectifiableIntegrationCurrent_of_not_locallyIntegrableOn fun h ↦ h₁ (h.congr heq'.symm)]

/-- Restricting `M` to `(Ω : Set E) ∩ M` leaves `rectifiableIntegrationCurrent` unchanged. -/
@[simp] theorem rectifiableIntegrationCurrent_inter_domain {k : ℕ} (Ω : Opens E) (M : Set E)
    (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ) :
    rectifiableIntegrationCurrent Ω ((Ω : Set E) ∩ M) ξ θ =
      rectifiableIntegrationCurrent Ω M ξ θ := by
  have hloc_iff : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict ((Ω : Set E) ∩ M)) ↔
      LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) := by
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed,
      locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    refine forall_congr' fun K ↦ imp_congr_right fun hKΩ ↦ imp_congr_right fun hK ↦ ?_
    have hset : K ∩ ((Ω : Set E) ∩ M) = K ∩ M := by
      ext x; simp only [mem_inter_iff]
      exact ⟨fun ⟨hxK, _, hxM⟩ ↦ ⟨hxK, hxM⟩, fun ⟨hxK, hxM⟩ ↦ ⟨hxK, hKΩ hxK, hxM⟩⟩
    rw [IntegrableOn, IntegrableOn, Measure.restrict_restrict hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, hset]
  by_cases h : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M)
  · ext ω
    rw [rectifiableIntegrationCurrent_apply (hloc_iff.mpr h),
      rectifiableIntegrationCurrent_apply h, ← inter_assoc, inter_self]
  · rw [rectifiableIntegrationCurrent_of_not_locallyIntegrableOn (mt hloc_iff.mp h),
      rectifiableIntegrationCurrent_of_not_locallyIntegrableOn h]

/-- Compatibility of `rectifiableIntegrationCurrent` with restriction to an open subset `Ω' ≤ Ω`. -/
theorem rectifiableIntegrationCurrent_comp_monoCLM {k : ℕ} {Ω Ω' : Opens E} (hΩ : Ω' ≤ Ω)
    (M : Set E) (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ)
    (hloc : LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M)) :
    rectifiableIntegrationCurrent Ω M ξ θ ∘L
        (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) =
      rectifiableIntegrationCurrent Ω' M ξ θ := by
  ext ω
  rw [ContinuousLinearMap.comp_apply, rectifiableIntegrationCurrent_def,
    rectifiableIntegrationCurrent_def, integralAgainstBilinCLM_eq_integral hloc,
    integralAgainstBilinCLM_eq_integral (hloc.mono_set hΩ)]
  congr 1; ext x; simp [monoCLM_apply, hΩ]

end IntegrationCurrent

section CurrentHierarchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A continuous linear functional `T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ` is a *rectifiable
`k`-current* on `Ω` if `T = rectifiableIntegrationCurrent Ω M ξ θ` for a Borel measurable countably
`k`-rectifiable set `M ⊆ Ω`, a Borel measurable simple unit `k`-vector orientation `ξ` of `M` on
`Ω`, and a Borel measurable multiplicity `θ : E → ℝ` with `x ↦ θ x • ξ x` locally
`(μHE[k].restrict M)`-integrable on `Ω`. -/
def IsRectifiableCurrentOn (k : ℕ) (Ω : Opens E)
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) : Prop :=
  ∃ (M : Set E) (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ),
    MeasurableSet M ∧ M ⊆ Ω ∧ TauCeti.CountablyRectifiable k M ∧
    Measurable ξ ∧ MeasureTheory.IsSimpleUnitOrientationOn k Ω M ξ ∧
    Measurable θ ∧ LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) ∧
    T = rectifiableIntegrationCurrent Ω M ξ θ

/-- A continuous linear functional `T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ` is an
*integer-multiplicity rectifiable `k`-current* on `Ω` if it is represented as
`rectifiableIntegrationCurrent Ω M ξ θ` as in `IsRectifiableCurrentOn` with `θ x ∈ ℤ` for
`μHE[k]`-almost every `x ∈ M`. -/
def IsIntegerRectifiableCurrentOn (k : ℕ) (Ω : Opens E)
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) : Prop :=
  ∃ (M : Set E) (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ),
    MeasurableSet M ∧ M ⊆ Ω ∧ TauCeti.CountablyRectifiable k M ∧
    Measurable ξ ∧ MeasureTheory.IsSimpleUnitOrientationOn k Ω M ξ ∧
    Measurable θ ∧ LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) ∧
    (∀ᵐ x ∂μHE[k], x ∈ M → ∃ z : ℤ, θ x = z) ∧ T = rectifiableIntegrationCurrent Ω M ξ θ

/-- A continuous linear functional `T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ` is an *integral
`k`-current* on `Ω` if `T` is an integer-multiplicity rectifiable `k`-current on `Ω` and, when
`k = m + 1`, its distributional boundary `T ∘L TestFunction.extDerivCLM` is an integer-multiplicity
rectifiable `m`-current on `Ω`. -/
def IsIntegralCurrentOn :
    {k : ℕ} → (Ω : Opens E) → (𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) → Prop
  | 0, Ω, T => IsIntegerRectifiableCurrentOn 0 Ω T
  | m + 1, Ω, T => IsIntegerRectifiableCurrentOn (m + 1) Ω T ∧
      IsIntegerRectifiableCurrentOn m Ω (T ∘L extDerivCLM)

/-- Unfolding definition of `Distribution.IsRectifiableCurrentOn`. -/
theorem isRectifiableCurrentOn_def (k : ℕ) (Ω : Opens E)
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    IsRectifiableCurrentOn k Ω T = (∃ (M : Set E) (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ),
      MeasurableSet M ∧ M ⊆ Ω ∧ TauCeti.CountablyRectifiable k M ∧
      Measurable ξ ∧ MeasureTheory.IsSimpleUnitOrientationOn k Ω M ξ ∧
      Measurable θ ∧ LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) ∧
      T = rectifiableIntegrationCurrent Ω M ξ θ) := rfl

/-- Characterization of `Distribution.IsRectifiableCurrentOn`. -/
@[grind =] theorem isRectifiableCurrentOn_iff {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} :
    IsRectifiableCurrentOn k Ω T ↔ ∃ (M : Set E) (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ),
      MeasurableSet M ∧ M ⊆ Ω ∧ TauCeti.CountablyRectifiable k M ∧
      Measurable ξ ∧ MeasureTheory.IsSimpleUnitOrientationOn k Ω M ξ ∧
      Measurable θ ∧ LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) ∧
      T = rectifiableIntegrationCurrent Ω M ξ θ := Iff.rfl

/-- Unfolding definition of `Distribution.IsIntegerRectifiableCurrentOn`. -/
theorem isIntegerRectifiableCurrentOn_def (k : ℕ) (Ω : Opens E)
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    IsIntegerRectifiableCurrentOn k Ω T = (∃ (M : Set E) (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ),
      MeasurableSet M ∧ M ⊆ Ω ∧ TauCeti.CountablyRectifiable k M ∧
      Measurable ξ ∧ MeasureTheory.IsSimpleUnitOrientationOn k Ω M ξ ∧
      Measurable θ ∧ LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ z : ℤ, θ x = z) ∧
      T = rectifiableIntegrationCurrent Ω M ξ θ) := rfl

/-- Characterization of `Distribution.IsIntegerRectifiableCurrentOn`. -/
@[grind =] theorem isIntegerRectifiableCurrentOn_iff {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} :
    IsIntegerRectifiableCurrentOn k Ω T ↔ ∃ (M : Set E) (ξ : E → ⋀[ℝ]^k E) (θ : E → ℝ),
      MeasurableSet M ∧ M ⊆ Ω ∧ TauCeti.CountablyRectifiable k M ∧
      Measurable ξ ∧ MeasureTheory.IsSimpleUnitOrientationOn k Ω M ξ ∧
      Measurable θ ∧ LocallyIntegrableOn (fun x ↦ θ x • ξ x) Ω (μHE[k].restrict M) ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ z : ℤ, θ x = z) ∧
      T = rectifiableIntegrationCurrent Ω M ξ θ := Iff.rfl

/-- Unfolding identity for `Distribution.IsIntegralCurrentOn` in degree `0`. -/
theorem isIntegralCurrentOn_finZero_def (Ω : Opens E)
    (T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    IsIntegralCurrentOn Ω T = IsIntegerRectifiableCurrentOn 0 Ω T := rfl

/-- Unfolding identity for `Distribution.IsIntegralCurrentOn` in degree `m + 1`. -/
theorem isIntegralCurrentOn_succ_def {m : ℕ} (Ω : Opens E)
    (T : 𝓓(Ω, E [⋀^Fin (m + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    IsIntegralCurrentOn Ω T = (IsIntegerRectifiableCurrentOn (m + 1) Ω T ∧
      IsIntegerRectifiableCurrentOn m Ω (T ∘L extDerivCLM)) := rfl

/-- Degree-zero characterization of `Distribution.IsIntegralCurrentOn`. -/
@[simp, grind =] theorem isIntegralCurrentOn_finZero_iff {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ} :
    IsIntegralCurrentOn Ω T ↔ IsIntegerRectifiableCurrentOn 0 Ω T := Iff.rfl

/-- Positive-degree characterization of `Distribution.IsIntegralCurrentOn`. -/
@[simp, grind =] theorem isIntegralCurrentOn_succ_iff {m : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin (m + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} :
    IsIntegralCurrentOn Ω T ↔ IsIntegerRectifiableCurrentOn (m + 1) Ω T ∧
      IsIntegerRectifiableCurrentOn m Ω (T ∘L extDerivCLM) := Iff.rfl

/-- Every integer-multiplicity rectifiable `k`-current is a rectifiable `k`-current. -/
theorem IsIntegerRectifiableCurrentOn.isRectifiableCurrentOn {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiableCurrentOn k Ω T) :
    IsRectifiableCurrentOn k Ω T :=
  let ⟨M, ξ, θ, hMm, hMΩ, hMr, hξm, hξo, hθm, hloc, _, hTeq⟩ := hT
  ⟨M, ξ, θ, hMm, hMΩ, hMr, hξm, hξo, hθm, hloc, hTeq⟩

/-- Every integral `k`-current is an integer-multiplicity rectifiable `k`-current. -/
theorem IsIntegralCurrentOn.isIntegerRectifiableCurrentOn {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T) :
    IsIntegerRectifiableCurrentOn k Ω T := by cases k; exacts [hT, hT.1]

/-- Every integral `k`-current is a rectifiable `k`-current. -/
theorem IsIntegralCurrentOn.isRectifiableCurrentOn {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T) :
    IsRectifiableCurrentOn k Ω T :=
  hT.isIntegerRectifiableCurrentOn.isRectifiableCurrentOn

/-- The zero `k`-current is integer-multiplicity rectifiable on every open domain `Ω`. -/
@[simp] theorem isIntegerRectifiableCurrentOn_zero (k : ℕ) (Ω : Opens E) :
    IsIntegerRectifiableCurrentOn k Ω (0 : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ⟨∅, 0, 0, .empty, empty_subset _, .empty, measurable_const,
    MeasureTheory.isSimpleUnitOrientationOn_empty_right k (Ω : Set E) 0, measurable_const,
    by simpa only [Pi.zero_apply, zero_smul] using locallyIntegrableOn_zero,
    Eventually.of_forall fun _ hx ↦ False.elim hx, by simp⟩

/-- The zero `k`-current is rectifiable on every open domain `Ω`. -/
@[simp] theorem isRectifiableCurrentOn_zero (k : ℕ) (Ω : Opens E) :
    IsRectifiableCurrentOn k Ω (0 : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
  (isIntegerRectifiableCurrentOn_zero k Ω).isRectifiableCurrentOn

/-- The zero `k`-current is an integral `k`-current on every open domain `Ω`. -/
@[simp] theorem isIntegralCurrentOn_zero {k : ℕ} (Ω : Opens E) :
    IsIntegralCurrentOn Ω (0 : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  cases k with
  | zero => exact isIntegerRectifiableCurrentOn_zero 0 Ω
  | succ m =>
    rw [isIntegralCurrentOn_succ_iff, ContinuousLinearMap.zero_comp]
    exact ⟨isIntegerRectifiableCurrentOn_zero (m + 1) Ω, isIntegerRectifiableCurrentOn_zero m Ω⟩

/-- Scalar-multiple closure of rectifiable `k`-currents. -/
theorem IsRectifiableCurrentOn.smul {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsRectifiableCurrentOn k Ω T) (c : ℝ) :
    IsRectifiableCurrentOn k Ω (c • T) := by
  obtain ⟨M, ξ, θ, hMm, hMΩ, hMr, hξm, hξo, hθm, hloc, rfl⟩ := hT
  have hfun : (fun x ↦ (c • θ) x • ξ x) = c • fun x ↦ θ x • ξ x := funext fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; exact mul_smul c (θ x) (ξ x)
  exact ⟨M, ξ, c • θ, hMm, hMΩ, hMr, hξm, hξo, hθm.const_smul c, hfun ▸ hloc.smul c,
    (rectifiableIntegrationCurrent_smul Ω M ξ c θ).symm⟩

/-- Negation closure of rectifiable `k`-currents. -/
theorem IsRectifiableCurrentOn.neg {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsRectifiableCurrentOn k Ω T) :
    IsRectifiableCurrentOn k Ω (-T) := by
  rw [← neg_one_smul ℝ T]; exact hT.smul (-1)

/-- Integer-scalar-multiple closure of integer-multiplicity rectifiable `k`-currents. -/
theorem IsIntegerRectifiableCurrentOn.zsmul {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiableCurrentOn k Ω T) (m : ℤ) :
    IsIntegerRectifiableCurrentOn k Ω (m • T) := by
  obtain ⟨M, ξ, θ, hMm, hMΩ, hMr, hξm, hξo, hθm, hloc, hint, rfl⟩ := hT
  have hfun : (fun x ↦ ((m : ℝ) • θ) x • ξ x) = (m : ℝ) • fun x ↦ θ x • ξ x := funext fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; exact mul_smul (m : ℝ) (θ x) (ξ x)
  refine ⟨M, ξ, (m : ℝ) • θ, hMm, hMΩ, hMr, hξm, hξo, hθm.const_smul (m : ℝ),
    hfun ▸ hloc.smul (m : ℝ), ?_, by rw [rectifiableIntegrationCurrent_smul]; ext ω; simp⟩
  filter_upwards [hint] with x hx hxM
  obtain ⟨z, hz⟩ := hx hxM; exact ⟨m * z, by simp [hz]⟩

/-- Negation closure of integer-multiplicity rectifiable `k`-currents. -/
theorem IsIntegerRectifiableCurrentOn.neg {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiableCurrentOn k Ω T) :
    IsIntegerRectifiableCurrentOn k Ω (-T) := by simpa using hT.zsmul (-1)

/-- Integer-scalar-multiple closure of integral `k`-currents. -/
theorem IsIntegralCurrentOn.zsmul {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T) (m : ℤ) :
    IsIntegralCurrentOn Ω (m • T) := by
  cases k with
  | zero => exact IsIntegerRectifiableCurrentOn.zsmul hT m
  | succ k =>
    rw [isIntegralCurrentOn_succ_iff] at hT ⊢
    refine ⟨hT.1.zsmul m, ?_⟩
    rw [show (m • T) ∘L extDerivCLM = m • (T ∘L extDerivCLM) by ext ω; simp]
    exact hT.2.zsmul m

/-- Negation closure of integral `k`-currents. -/
theorem IsIntegralCurrentOn.neg {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T) :
    IsIntegralCurrentOn Ω (-T) := by simpa using hT.zsmul (-1)

/-- The boundary `T ∘L extDerivCLM` of an integral `(k + 1)`-current is an integral `k`-current,
since `(T ∘L extDerivCLM) ∘L extDerivCLM = 0`. -/
theorem IsIntegralCurrentOn.comp_extDerivCLM {k : ℕ} {Ω : Opens E}
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T) :
    IsIntegralCurrentOn Ω (T ∘L extDerivCLM) := by
  cases k with
  | zero => exact hT.2
  | succ m =>
    refine ⟨hT.2, ?_⟩
    rw [ContinuousLinearMap.comp_assoc, extDerivCLM_comp_extDerivCLM,
      ContinuousLinearMap.comp_zero]
    exact isIntegerRectifiableCurrentOn_zero m Ω

end CurrentHierarchy

end Distribution
