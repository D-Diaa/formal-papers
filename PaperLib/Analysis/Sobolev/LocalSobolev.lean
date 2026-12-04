module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Local `L^p` Spaces and Local Sobolev Spaces

This file defines local `L^p` membership `MemLpOnCompacts` on arbitrary topological measure
spaces and local Sobolev membership `MemLocalWkp` on finite-dimensional real inner product
spaces, connecting `MemLpOnCompacts 1` to `LocallyIntegrable` and showing that every locally
`W^{k,p}` function is locally `L^p`.

## Main Definitions

* `MeasureTheory.MemLpOnCompacts`: `f : E → F` belongs to `L^p(K, μ)` for every compact `K ⊆ E`.
* `MeasureTheory.MemLocalWkp`: `f : E → ℝ` agrees almost everywhere on every bounded open set
  `U` with a function in `TauCeti.Wkp mu U p k`.
-/

open scoped ENNReal

noncomputable section

public section

namespace MeasureTheory

section MemLpOnCompacts

variable {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup F]

/-- Local `L^p` membership: `f : E → F` is `p`-integrable with respect to `μ` on every
compact subset `K` of `E`. -/
@[expose]
def MemLpOnCompacts (p : ℝ≥0∞) (f : E → F) (μ : Measure E := by volume_tac) : Prop :=
  ∀ K : Set E, IsCompact K → MemLp f p (μ.restrict K)

theorem memLpOnCompacts_def (p : ℝ≥0∞) (f : E → F) (μ : Measure E) :
    MemLpOnCompacts p f μ ↔ ∀ K : Set E, IsCompact K → MemLp f p (μ.restrict K) :=
  Iff.rfl

@[simp, grind =]
theorem memLpOnCompacts_iff (p : ℝ≥0∞) (f : E → F) (μ : Measure E) :
    MemLpOnCompacts p f μ ↔ ∀ K : Set E, IsCompact K → MemLp f p (μ.restrict K) :=
  Iff.rfl

theorem MemLpOnCompacts.memLp_restrict {p : ℝ≥0∞} {f : E → F} {μ : Measure E}
    (hf : MemLpOnCompacts p f μ) {K : Set E} (hK : IsCompact K) :
    MemLp f p (μ.restrict K) :=
  hf K hK

/-- The zero function is locally `L^p`. -/
theorem memLpOnCompacts_zero (p : ℝ≥0∞) (μ : Measure E) :
    MemLpOnCompacts p (0 : E → F) μ :=
  fun _ _ ↦ MemLp.zero

/-- Constant functions are locally `L^p` for measures finite on compact sets. -/
theorem memLpOnCompacts_const {μ : Measure E} [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞) (c : F) :
    MemLpOnCompacts p (fun _ : E ↦ c) μ := by
  intro K hK
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact memLp_const c

/-- Closure of local `L^p` membership under addition. -/
theorem MemLpOnCompacts.add {p : ℝ≥0∞} {f g : E → F} {μ : Measure E}
    (hf : MemLpOnCompacts p f μ) (hg : MemLpOnCompacts p g μ) :
    MemLpOnCompacts p (f + g) μ :=
  fun K hK ↦ (hf K hK).add (hg K hK)

/-- Closure of local `L^p` membership under subtraction. -/
theorem MemLpOnCompacts.sub {p : ℝ≥0∞} {f g : E → F} {μ : Measure E}
    (hf : MemLpOnCompacts p f μ) (hg : MemLpOnCompacts p g μ) :
    MemLpOnCompacts p (f - g) μ :=
  fun K hK ↦ (hf K hK).sub (hg K hK)

/-- Closure of local `L^p` membership under negation. -/
theorem MemLpOnCompacts.neg {p : ℝ≥0∞} {f : E → F} {μ : Measure E}
    (hf : MemLpOnCompacts p f μ) :
    MemLpOnCompacts p (-f) μ :=
  fun K hK ↦ (hf K hK).neg

/-- Closure of local `L^p` membership under scalar multiplication. -/
theorem MemLpOnCompacts.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {p : ℝ≥0∞} {f : E → F} {μ : Measure E}
    (hf : MemLpOnCompacts p f μ) (c : 𝕜) :
    MemLpOnCompacts p (c • f) μ :=
  fun K hK ↦ (hf K hK).const_smul c

/-- Almost-everywhere congruence for local `L^p` membership. -/
theorem MemLpOnCompacts.congr_ae {p : ℝ≥0∞} {f g : E → F} {μ : Measure E}
    (hf : MemLpOnCompacts p f μ) (hfg : f =ᵐ[μ] g) :
    MemLpOnCompacts p g μ :=
  fun K hK ↦ (hf K hK).ae_eq (ae_restrict_of_ae hfg)

/-- Exponent monotonicity of local `L^p` membership on compactly finite measures. -/
theorem MemLpOnCompacts.mono_exponent {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {p q : ℝ≥0∞} {f : E → F} (hf : MemLpOnCompacts p f μ) (hqp : q ≤ p) :
    MemLpOnCompacts q f μ := by
  intro K hK
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hf K hK).mono_exponent hqp

/-- Every locally `L^p` function with `1 ≤ p` is locally integrable on locally compact spaces. -/
theorem MemLpOnCompacts.locallyIntegrable {μ : Measure E}
    [LocallyCompactSpace E] [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} {f : E → F} (hf : MemLpOnCompacts p f μ) (hp : 1 ≤ p) :
    LocallyIntegrable f μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact memLp_one_iff_integrable.mp (hf.mono_exponent hp K hK)

/-- On locally compact spaces, local `L^1` membership coincides with local integrability. -/
theorem memLpOnCompacts_one_iff_locallyIntegrable [LocallyCompactSpace E]
    (f : E → F) (μ : Measure E) :
    MemLpOnCompacts 1 f μ ↔ LocallyIntegrable f μ := by
  rw [memLpOnCompacts_iff, locallyIntegrable_iff]
  refine ⟨fun h K hK ↦ memLp_one_iff_integrable.mp (h K hK), ?_⟩
  exact fun h K hK ↦ memLp_one_iff_integrable.mpr (h K hK)

end MemLpOnCompacts

section MemLocalWkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local Sobolev membership: `f : E → ℝ` agrees almost everywhere on every bounded open set
`U` with the trace value of a Sobolev function in `TauCeti.Wkp mu U p k`. -/
@[expose]
def MemLocalWkp (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) (f : E → ℝ) : Prop :=
  ∀ U : TopologicalSpace.Opens E, Bornology.IsBounded (U : Set E) →
    ∃ u : TauCeti.Wkp mu U p k, TauCeti.Wkp.value k u =ᵐ[mu.restrict U] f

theorem memLocalWkp_def (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) (f : E → ℝ) :
    MemLocalWkp mu p k f ↔
      ∀ U : TopologicalSpace.Opens E, Bornology.IsBounded (U : Set E) →
        ∃ u : TauCeti.Wkp mu U p k, TauCeti.Wkp.value k u =ᵐ[mu.restrict U] f :=
  Iff.rfl

@[simp]
theorem memLocalWkp_iff (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) (f : E → ℝ) :
    MemLocalWkp mu p k f ↔
      ∀ U : TopologicalSpace.Opens E, Bornology.IsBounded (U : Set E) →
        ∃ u : TauCeti.Wkp mu U p k, TauCeti.Wkp.value k u =ᵐ[mu.restrict U] f :=
  Iff.rfl

/-- Positive witness: the zero function belongs to `W^{k,p}_{\mathrm{loc}}`. -/
theorem memLocalWkp_zero (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) :
    MemLocalWkp mu p k (0 : E → ℝ) := by
  intro U _
  refine ⟨0, ?_⟩
  have hval : TauCeti.Wkp.value k (0 : TauCeti.Wkp mu U p k) = 0 := by
    rw [← TauCeti.Wkp.valueL_apply, map_zero]
  rw [hval]
  exact Lp.coeFn_zero ℝ p (mu.restrict U)

/-- Closure of local Sobolev membership under addition. -/
theorem MemLocalWkp.add {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f g : E → ℝ}
    (hf : MemLocalWkp mu p k f) (hg : MemLocalWkp mu p k g) :
    MemLocalWkp mu p k (f + g) := by
  intro U hU
  obtain ⟨u, hu⟩ := hf U hU
  obtain ⟨v, hv⟩ := hg U hU
  refine ⟨u + v, ?_⟩
  rw [TauCeti.Wkp.value_add]
  filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value k u) (TauCeti.Wkp.value k v), hu, hv]
    with x hx hux hvx
  rw [hx, Pi.add_apply, hux, hvx, Pi.add_apply]

/-- Closure of local Sobolev membership under real scalar multiplication. -/
theorem MemLocalWkp.smul {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f : E → ℝ}
    (hf : MemLocalWkp mu p k f) (c : ℝ) :
    MemLocalWkp mu p k (c • f) := by
  intro U hU
  obtain ⟨u, hu⟩ := hf U hU
  refine ⟨c • u, ?_⟩
  rw [TauCeti.Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value k u), hu] with x hx hux
  rw [hx, Pi.smul_apply, hux, Pi.smul_apply]

/-- Closure of local Sobolev membership under negation. -/
theorem MemLocalWkp.neg {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f : E → ℝ}
    (hf : MemLocalWkp mu p k f) :
    MemLocalWkp mu p k (-f) := by
  simpa using hf.smul (-1 : ℝ)

/-- Closure of local Sobolev membership under subtraction. -/
theorem MemLocalWkp.sub {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f g : E → ℝ}
    (hf : MemLocalWkp mu p k f) (hg : MemLocalWkp mu p k g) :
    MemLocalWkp mu p k (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Almost-everywhere congruence for local Sobolev membership. -/
theorem MemLocalWkp.congr_ae {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f g : E → ℝ}
    (hf : MemLocalWkp mu p k f) (hfg : f =ᵐ[mu] g) :
    MemLocalWkp mu p k g := by
  intro U hU
  obtain ⟨u, hu⟩ := hf U hU
  exact ⟨u, hu.trans (ae_restrict_of_ae hfg)⟩

/-- Every locally `W^{k,p}` function is locally `L^p`. -/
theorem MemLocalWkp.memLpOnCompacts {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f : E → ℝ}
    (hf : MemLocalWkp mu p k f) :
    MemLpOnCompacts p f mu := by
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
  let U : TopologicalSpace.Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  obtain ⟨u, hu⟩ := hf U Metric.isBounded_ball
  have hmemU : MemLp f p (mu.restrict U) := (Lp.memLp (TauCeti.Wkp.value k u)).ae_eq hu
  exact hmemU.mono_measure (Measure.restrict_mono hKR le_rfl)

/-- Every locally `W^{k,p}` function is locally integrable. -/
theorem MemLocalWkp.locallyIntegrable {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f : E → ℝ}
    (hf : MemLocalWkp mu p k f) :
    LocallyIntegrable f mu :=
  hf.memLpOnCompacts.locallyIntegrable Fact.out

end MemLocalWkp

section Witnesses

/-- Positive witness: the constant function `1` is locally `L^2` on `ℝ`. -/
theorem memLpOnCompacts_const_real :
    MemLpOnCompacts 2 (fun _ : ℝ ↦ (1 : ℝ)) volume :=
  memLpOnCompacts_const 2 (1 : ℝ)

/-- Negative witness: `x ↦ x⁻¹` is not locally `L^1` on `ℝ`. -/
theorem not_memLpOnCompacts_inv_real :
    ¬ MemLpOnCompacts 1 (fun x : ℝ ↦ x⁻¹) volume := by
  intro h
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Icc 0 1) volume :=
    memLp_one_iff_integrable.mp (h (Set.Icc 0 1) isCompact_Icc)
  have hint_oo : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 1) volume :=
    hint.mono_set Set.Ioo_subset_Icc_self
  have heq : Set.EqOn (fun x : ℝ ↦ x⁻¹) (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    intro x _
    exact (Real.rpow_neg_one x).symm
  have hiff := intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) (t := 1) zero_lt_one
  exact (lt_irrefl (-1 : ℝ)) (hiff.mp (hint_oo.congr_fun heq measurableSet_Ioo))

/-- Any function failing local `L^p` membership fails local `W^{k,p}` membership. -/
theorem not_memLocalWkp_of_not_memLpOnCompacts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {f : E → ℝ} (h : ¬ MemLpOnCompacts p f mu) :
    ¬ MemLocalWkp mu p k f :=
  fun hf ↦ h hf.memLpOnCompacts

/-- Negative witness: `x ↦ x⁻¹` does not belong to `W^{k,1}_{\mathrm{loc}}(ℝ)`. -/
theorem not_memLocalWkp_inv_real (k : ℕ) :
    ¬ MemLocalWkp (volume : Measure ℝ) 1 k (fun x : ℝ ↦ x⁻¹) :=
  not_memLocalWkp_of_not_memLpOnCompacts not_memLpOnCompacts_inv_real

end Witnesses

end MeasureTheory

end
