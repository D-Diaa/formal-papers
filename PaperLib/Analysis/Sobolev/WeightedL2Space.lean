module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Polynomial (Agmon-weighted) `L²` Spaces

This module develops polynomial (Agmon-weighted) `L²` spaces `L²_β(E, F)` on a normed space `E`
equipped with a reference measure `volume`, with weight function `w_β(x) = (1 + ‖x‖) ^ β` and
weighted measure `μ_β = (1 + ‖x‖) ^ (2 * β) · volume`.

Using `TauCeti.weightL2Isometry`, multiplication by `w_β` yields a linear isometric equivalence
`PolyWeightedL2 E F β ≃ₗᵢ[𝕜] Lp F 2 volume`. From this we establish Peetre inequalities,
monotonicity embeddings across weights, the `L²_β`–`L²_{-β}` duality pairing, spatial translation
bounds, and inclusion of compactly supported continuous functions and Schwartz functions. All
results rely solely on standard Lean axioms.

## Main definitions

* `MeasureTheory.agmonWeight`: the polynomial weight `x ↦ (1 + ‖x‖) ^ β`.
* `MeasureTheory.agmonWeightSq`: the squared density `x ↦ (1 + ‖x‖) ^ (2 * β)`.
* `MeasureTheory.agmonWeightMeasure`: the weighted measure `volume.withDensity (ofReal ∘ w_β²)`.
* `MeasureTheory.PolyWeightedL2`: the weighted space `Lp F 2 (agmonWeightMeasure β)`.
* `MeasureTheory.polyWeightedL2Equiv`: isometric equivalence `PolyWeightedL2 E F β ≃ₗᵢ[𝕜] Lp F 2`.
* `MeasureTheory.polyWeightedL2ZeroEquiv`: isometric identification at weight `β = 0`.
* `MeasureTheory.polyWeightedL2Inclusion`: contractive embedding `L²_{β₂} →L[𝕜] L²_{β₁}` for
  `β₁ ≤ β₂`.
* `MeasureTheory.polyWeightedL2Pairing`: duality pairing `L²_β × L²_{-β} → ℝ`.
* `MeasureTheory.MemPolyWeightedL2`: membership predicate `MemLp f 2 (agmonWeightMeasure β)`.
* `MeasureTheory.polyWeightedL2Norm`: real-valued weighted `L²` seminorm.

## Source correspondence

This module corresponds 1-to-1 with `WeightedL2Space.tex`:
* `pwl2:def-weight` — `MeasureTheory.agmonWeight`, `MeasureTheory.agmonWeightSq`.
* `pwl2:lem-weight-basic` — basic positivity, additivity, monotonicity, and regularity of weights.
* `pwl2:lem-peetre` — `MeasureTheory.agmonWeight_add_le`, `MeasureTheory.agmonWeight_sub_le`.
* `pwl2:def-measure` — `MeasureTheory.agmonWeightMeasure`.
* `pwl2:prop-measure-props` — mutual absolute continuity, sigma-finiteness, compact finiteness,
  and temperate growth of `MeasureTheory.agmonWeightMeasure`.
* `pwl2:def-space` — `MeasureTheory.PolyWeightedL2`, `MeasureTheory.MemPolyWeightedL2`,
  `MeasureTheory.polyWeightedL2Norm`.
* `pwl2:thm-isometry` — `MeasureTheory.polyWeightedL2Equiv`,
  `MeasureTheory.coeFn_polyWeightedL2Equiv`, `MeasureTheory.coeFn_polyWeightedL2Equiv_symm`,
  `MeasureTheory.polyWeightedL2ZeroEquiv`.
* `pwl2:prop-inclusion` — `MeasureTheory.polyWeightedL2Inclusion`,
  `MeasureTheory.norm_polyWeightedL2Inclusion_le`.
* `pwl2:prop-pairing` — `MeasureTheory.polyWeightedL2Pairing`,
  `MeasureTheory.polyWeightedL2Pairing_eq_integral`, `MeasureTheory.abs_polyWeightedL2Pairing_le`.
* `pwl2:prop-mem-norm` — `MeasureTheory.memPolyWeightedL2_iff_mul_weight`,
  `MeasureTheory.polyWeightedL2Norm_add_le`, `MeasureTheory.polyWeightedL2Norm_mono`.
* `pwl2:thm-translation` — `MeasureTheory.eLpNorm_comp_sub_right_agmonWeightMeasure_le`,
  `MeasureTheory.MemPolyWeightedL2.comp_sub_right`,
  `MeasureTheory.polyWeightedL2Norm_comp_sub_right_le`.
* `pwl2:prop-dense-classes` — `HasCompactSupport.memPolyWeightedL2`,
  `SchwartzMap.memPolyWeightedL2`.
* `pwl2:prop-nonvacuity` — `MeasureTheory.exists_nonzero_polyWeightedL2`.
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### Agmon polynomial weights -/

section AgmonWeight

variable {E : Type*} [NormedAddCommGroup E]

/-- The polynomial (Agmon) weight `x ↦ (1 + ‖x‖) ^ β` on a normed additive commutative group. -/
noncomputable def agmonWeight (β : ℝ) (x : E) : ℝ := (1 + ‖x‖) ^ β

/-- Definitional unfolding of `agmonWeight`. -/
theorem agmonWeight_def (β : ℝ) (x : E) : agmonWeight β x = (1 + ‖x‖) ^ β := by rfl

private theorem one_add_norm_pos (x : E) : 0 < 1 + ‖x‖ :=
  lt_add_of_pos_of_le zero_lt_one (norm_nonneg x)

private theorem one_le_one_add_norm (x : E) : 1 ≤ 1 + ‖x‖ :=
  le_add_of_nonneg_right (norm_nonneg x)

/-- At exponent `0`, the Agmon weight is identically `1`. -/
@[simp]
theorem agmonWeight_zero (x : E) : agmonWeight 0 x = 1 := by
  rw [agmonWeight_def, Real.rpow_zero]

/-- The Agmon weight is strictly positive everywhere. -/
theorem agmonWeight_pos (β : ℝ) (x : E) : 0 < agmonWeight β x := by
  rw [agmonWeight_def]; exact Real.rpow_pos_of_pos (one_add_norm_pos x) β

/-- The Agmon weight is nonnegative everywhere. -/
theorem agmonWeight_nonneg (β : ℝ) (x : E) : 0 ≤ agmonWeight β x := (agmonWeight_pos β x).le

/-- For nonnegative exponents, the Agmon weight is at least `1`. -/
theorem one_le_agmonWeight {β : ℝ} (hβ : 0 ≤ β) (x : E) : 1 ≤ agmonWeight β x := by
  rw [agmonWeight_def]; exact Real.one_le_rpow (one_le_one_add_norm x) hβ

/-- Negating the exponent inverts the Agmon weight. -/
theorem agmonWeight_neg (β : ℝ) (x : E) : agmonWeight (-β) x = (agmonWeight β x)⁻¹ := by
  rw [agmonWeight_def, agmonWeight_def, Real.rpow_neg (one_add_norm_pos x).le]

/-- The Agmon weight converts addition of exponents into multiplication. -/
theorem agmonWeight_add (β₁ β₂ : ℝ) (x : E) :
    agmonWeight (β₁ + β₂) x = agmonWeight β₁ x * agmonWeight β₂ x := by
  rw [agmonWeight_def, agmonWeight_def, agmonWeight_def, Real.rpow_add (one_add_norm_pos x)]

/-- The Agmon weight is monotone in the exponent `β`. -/
theorem agmonWeight_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (x : E) :
    agmonWeight β₁ x ≤ agmonWeight β₂ x := by
  rw [agmonWeight_def, agmonWeight_def]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) hβ

/-- The Agmon weight is continuous in the spatial variable. -/
theorem continuous_agmonWeight (β : ℝ) : Continuous (agmonWeight (E := E) β) := by
  unfold agmonWeight
  exact (continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (one_add_norm_pos x).ne'

/-- The Agmon weight is measurable with respect to any `OpensMeasurableSpace`. -/
theorem measurable_agmonWeight [MeasurableSpace E] [OpensMeasurableSpace E] (β : ℝ) :
    Measurable (agmonWeight (E := E) β) :=
  (continuous_agmonWeight β).measurable

private theorem one_add_norm_add_le (x y : E) : 1 + ‖x + y‖ ≤ (1 + ‖y‖) * (1 + ‖x‖) := by
  have h1 := norm_add_le x y
  have h2 := mul_nonneg (norm_nonneg y) (norm_nonneg x)
  nlinarith

/-- **Peetre's inequality** for addition:
`(1 + ‖x + y‖) ^ β ≤ (1 + ‖y‖) ^ |β| * (1 + ‖x‖) ^ β`. -/
theorem agmonWeight_add_le (β : ℝ) (x y : E) :
    agmonWeight β (x + y) ≤ agmonWeight |β| y * agmonWeight β x := by
  rcases le_or_gt 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ, agmonWeight_def, agmonWeight_def, agmonWeight_def,
      ← Real.mul_rpow (one_add_norm_pos y).le (one_add_norm_pos x).le]
    exact Real.rpow_le_rpow (one_add_norm_pos (x + y)).le (one_add_norm_add_le x y) hβ
  · have hmul : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x + y‖) := by
      simpa [add_neg_cancel_right, norm_neg] using one_add_norm_add_le (x + y) (-y)
    have hpow : agmonWeight (-β) x ≤ agmonWeight (-β) y * agmonWeight (-β) (x + y) := by
      rw [agmonWeight_def, agmonWeight_def, agmonWeight_def,
        ← Real.mul_rpow (one_add_norm_pos y).le (one_add_norm_pos (x + y)).le]
      exact Real.rpow_le_rpow (one_add_norm_pos x).le hmul (by linarith)
    rw [agmonWeight_neg β x, agmonWeight_neg β (x + y), ← abs_of_neg hβ] at hpow
    have hx := agmonWeight_pos β x
    have hxy := agmonWeight_pos β (x + y)
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hx.le) hxy.le
    calc agmonWeight β (x + y)
        = agmonWeight β x * (agmonWeight β x)⁻¹ * agmonWeight β (x + y) := by
            rw [mul_inv_cancel₀ hx.ne', one_mul]
      _ ≤ agmonWeight β x * (agmonWeight |β| y * (agmonWeight β (x + y))⁻¹) *
            agmonWeight β (x + y) := hstep
      _ = agmonWeight |β| y * agmonWeight β x := by
            rw [mul_assoc, mul_assoc (agmonWeight |β| y), inv_mul_cancel₀ hxy.ne', mul_one,
              mul_comm]

/-- **Peetre's inequality** for subtraction:
`(1 + ‖x - y‖) ^ β ≤ (1 + ‖y‖) ^ |β| * (1 + ‖x‖) ^ β`. -/
theorem agmonWeight_sub_le (β : ℝ) (x y : E) :
    agmonWeight β (x - y) ≤ agmonWeight |β| y * agmonWeight β x := by
  have hneg : agmonWeight |β| (-y) = agmonWeight |β| y := by
    rw [agmonWeight_def, agmonWeight_def, norm_neg]
  simpa [sub_eq_add_neg, hneg] using agmonWeight_add_le β x (-y)

/-- The squared polynomial weight `x ↦ (1 + ‖x‖) ^ (2 * β)`, used as the Radon–Nikodym density
of the weighted `L²` measure. -/
noncomputable def agmonWeightSq (β : ℝ) (x : E) : ℝ := (1 + ‖x‖) ^ (2 * β)

/-- Definitional unfolding of `agmonWeightSq`. -/
theorem agmonWeightSq_def (β : ℝ) (x : E) : agmonWeightSq β x = (1 + ‖x‖) ^ (2 * β) := by rfl

/-- `agmonWeightSq β x` equals the square of `agmonWeight β x`. -/
theorem agmonWeightSq_eq_sq (β : ℝ) (x : E) : agmonWeightSq β x = (agmonWeight β x) ^ 2 := by
  rw [agmonWeightSq_def, agmonWeight_def, sq, ← Real.rpow_add (one_add_norm_pos x), two_mul]

/-- The square root of `agmonWeightSq β x` is `agmonWeight β x`. -/
@[simp]
theorem sqrt_agmonWeightSq (β : ℝ) (x : E) : √(agmonWeightSq β x) = agmonWeight β x := by
  rw [agmonWeightSq_eq_sq, Real.sqrt_sq (agmonWeight_nonneg β x)]

/-- `agmonWeightSq` is strictly positive everywhere. -/
theorem agmonWeightSq_pos (β : ℝ) (x : E) : 0 < agmonWeightSq β x := by
  rw [agmonWeightSq_eq_sq]; exact sq_pos_of_pos (agmonWeight_pos β x)

/-- `agmonWeightSq` is nonnegative everywhere. -/
theorem agmonWeightSq_nonneg (β : ℝ) (x : E) : 0 ≤ agmonWeightSq β x := (agmonWeightSq_pos β x).le

/-- `agmonWeightSq` is monotone in the exponent `β`. -/
theorem agmonWeightSq_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (x : E) :
    agmonWeightSq β₁ x ≤ agmonWeightSq β₂ x := by
  rw [agmonWeightSq_def, agmonWeightSq_def]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) (by linarith)

/-- `agmonWeightSq` is continuous in the spatial variable. -/
theorem continuous_agmonWeightSq (β : ℝ) : Continuous (agmonWeightSq (E := E) β) := by
  have heq : agmonWeightSq (E := E) β = agmonWeight (E := E) (2 * β) := by
    funext x; rw [agmonWeightSq_def, agmonWeight_def]
  rw [heq]; exact continuous_agmonWeight (2 * β)

/-- `agmonWeightSq` is measurable with respect to any `OpensMeasurableSpace`. -/
theorem measurable_agmonWeightSq [MeasurableSpace E] [OpensMeasurableSpace E] (β : ℝ) :
    Measurable (agmonWeightSq (E := E) β) :=
  (continuous_agmonWeightSq β).measurable

/-- At exponent `0`, `agmonWeightSq` is identically `1`. -/
@[simp]
theorem agmonWeightSq_zero (x : E) : agmonWeightSq 0 x = 1 := by
  rw [agmonWeightSq_eq_sq, agmonWeight_zero, one_pow]

end AgmonWeight

/-! ### Polynomial-weighted measure -/

section WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- The polynomial-weighted measure `(1 + ‖x‖) ^ (2 * β) · volume`. -/
noncomputable def agmonWeightMeasure (β : ℝ) : Measure E :=
  volume.withDensity fun x ↦ ENNReal.ofReal (agmonWeightSq β x)

/-- Definitional unfolding of `agmonWeightMeasure`. -/
theorem agmonWeightMeasure_def (β : ℝ) :
    agmonWeightMeasure (E := E) β =
      volume.withDensity fun x ↦ ENNReal.ofReal (agmonWeightSq β x) := by rfl

/-- At exponent `0`, the Agmon-weighted measure is `volume`. -/
@[simp]
theorem agmonWeightMeasure_zero : agmonWeightMeasure (E := E) 0 = volume := by
  rw [agmonWeightMeasure_def]; simp [agmonWeightSq_zero]

/-- The Agmon-weighted measure is monotone in the weight exponent `β`. -/
theorem agmonWeightMeasure_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    agmonWeightMeasure (E := E) β₁ ≤ agmonWeightMeasure (E := E) β₂ := by
  rw [agmonWeightMeasure_def, agmonWeightMeasure_def]
  exact withDensity_mono
    (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (agmonWeightSq_mono hβ x))

/-- The Agmon-weighted measure is absolutely continuous with respect to `volume`. -/
theorem agmonWeightMeasure_absolutelyContinuous_volume (β : ℝ) :
    agmonWeightMeasure (E := E) β ≪ volume := by
  rw [agmonWeightMeasure_def]; exact withDensity_absolutelyContinuous volume _

/-- `volume` is absolutely continuous with respect to `agmonWeightMeasure β`, because the density
`(1 + ‖x‖) ^ (2 * β)` is strictly positive everywhere. -/
theorem volume_absolutelyContinuous_agmonWeightMeasure [OpensMeasurableSpace E] (β : ℝ) :
    (volume : Measure E) ≪ agmonWeightMeasure (E := E) β := by
  rw [agmonWeightMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal (measurable_agmonWeightSq β).aemeasurable
    (Filter.Eventually.of_forall fun x ↦ agmonWeightSq_pos β x)

/-- If `volume` is `σ`-finite, then so is `agmonWeightMeasure β`. -/
instance instSigmaFinite_agmonWeightMeasure [SigmaFinite (volume : Measure E)] (β : ℝ) :
    SigmaFinite (agmonWeightMeasure (E := E) β) := by
  rw [agmonWeightMeasure_def]; exact SigmaFinite.withDensity_ofReal (agmonWeightSq (E := E) β)

/-- If `volume` is finite on compacts, then so is `agmonWeightMeasure β`, since the continuous
density `agmonWeightSq β` is bounded on every compact set. -/
instance instIsFiniteMeasureOnCompacts_agmonWeightMeasure [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] (β : ℝ) :
    IsFiniteMeasureOnCompacts (agmonWeightMeasure (E := E) β) where
  lt_top_of_isCompact K hK := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (continuous_agmonWeightSq (E := E) β).continuousOn
    rw [agmonWeightMeasure_def, withDensity_apply _ hK.isClosed.measurableSet]
    calc ∫⁻ x in K, ENNReal.ofReal (agmonWeightSq β x) ∂volume
        ≤ ∫⁻ _ in K, ENNReal.ofReal M ∂volume := by
          refine setLIntegral_mono' hK.isClosed.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have := hM x hx
          rwa [Real.norm_eq_abs, abs_of_pos (agmonWeightSq_pos β x)] at this
      _ = ENNReal.ofReal M * volume K := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- If `volume` has temperate growth, then `agmonWeightMeasure β` also has temperate growth for
every real exponent `β`. -/
instance instHasTemperateGrowth_agmonWeightMeasure [OpensMeasurableSpace E]
    [hvol : (volume : Measure E).HasTemperateGrowth] (β : ℝ) :
    (agmonWeightMeasure (E := E) β).HasTemperateGrowth := by
  obtain ⟨k, hk⟩ := hvol.exists_integrable
  let m : ℕ := ⌈max (2 * β) 0⌉₊
  refine ⟨⟨k + m, ?_⟩⟩
  have hm : 2 * β ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  rw [agmonWeightMeasure_def, integrable_withDensity_iff (measurable_agmonWeightSq β).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hk.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hc1 : Continuous (fun x : E ↦ (1 + ‖x‖) ^ (-((k + m : ℕ) : ℝ))) :=
      (continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (one_add_norm_pos x).ne'
    have hc2 : Continuous (fun x : E ↦ (ENNReal.ofReal (agmonWeightSq β x)).toReal) := by
      have : (fun x : E ↦ (ENNReal.ofReal (agmonWeightSq β x)).toReal) = agmonWeightSq β := by
        funext x; exact ENNReal.toReal_ofReal (agmonWeightSq_nonneg β x)
      rw [this]; exact continuous_agmonWeightSq β
    exact (hc1.mul hc2).aestronglyMeasurable
  · rw [ENNReal.toReal_ofReal (agmonWeightSq_nonneg β x), mul_comm, agmonWeightSq_def,
      ← Real.rpow_add (one_add_norm_pos x), Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (one_add_norm_pos x) _)]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) ?_
    push_cast; linarith

end WeightedMeasure

/-! ### Weighted `L²` space, isometry, monotonicity, and duality pairing -/

/-- The polynomial-weighted `L²` space `L²_β(E, F) = Lp F 2 (agmonWeightMeasure β)`. -/
public abbrev PolyWeightedL2 (E F : Type*) [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (β : ℝ) : Type _ :=
  Lp F 2 (agmonWeightMeasure (E := E) β)

section IsometryAndZeroEquiv

variable {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E] [NormedAddCommGroup F]

private noncomputable def lpCongrMeasure (𝕜 : Type*) {α G : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup G] [Module 𝕜 G] [IsBoundedSMul 𝕜 G] [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) : Lp G 2 μ ≃ₗᵢ[𝕜] Lp G 2 ν := by
  subst h; exact LinearIsometryEquiv.refl 𝕜 (Lp G 2 μ)

private theorem coeFn_lpCongrMeasure (𝕜 : Type*) {α G : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup G] [Module 𝕜 G] [IsBoundedSMul 𝕜 G] [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) (f : Lp G 2 μ) :
    (lpCongrMeasure 𝕜 h f : α → G) = (f : α → G) := by subst h; rfl

private theorem coeFn_lpCongrMeasure_symm (𝕜 : Type*) {α G : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup G] [Module 𝕜 G] [IsBoundedSMul 𝕜 G] [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) (g : Lp G 2 ν) :
    ((lpCongrMeasure 𝕜 h).symm g : α → G) = (g : α → G) := by subst h; rfl

section Equiv

variable (𝕜 : Type*) [NormedRing 𝕜] [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [SMulCommClass ℝ 𝕜 F] [OpensMeasurableSpace E]

/-- Multiplication by the polynomial weight `x ↦ (1 + ‖x‖) ^ β` defines a linear isometric
equivalence `PolyWeightedL2 E F β ≃ₗᵢ[𝕜] Lp F 2 volume`. -/
noncomputable def polyWeightedL2Equiv (β : ℝ) :
    PolyWeightedL2 E F β ≃ₗᵢ[𝕜] Lp F 2 (volume : Measure E) :=
  (lpCongrMeasure 𝕜 (agmonWeightMeasure_def (E := E) β)).trans
    (TauCeti.weightL2Isometry 𝕜 (volume : Measure E) (agmonWeightSq (E := E) β)
      (Filter.Eventually.of_forall fun x ↦ agmonWeightSq_pos β x)
      (measurable_agmonWeightSq β).aemeasurable)

/-- Almost-everywhere formula for the forward map `polyWeightedL2Equiv`. -/
theorem coeFn_polyWeightedL2Equiv (β : ℝ) (f : PolyWeightedL2 E F β) :
    (polyWeightedL2Equiv 𝕜 β f : E → F) =ᵐ[volume] fun x ↦ agmonWeight β x • (f : E → F) x := by
  change (TauCeti.weightL2Isometry 𝕜 (volume : Measure E) (agmonWeightSq (E := E) β)
      (Filter.Eventually.of_forall fun x ↦ agmonWeightSq_pos β x)
      (measurable_agmonWeightSq β).aemeasurable
      (lpCongrMeasure 𝕜 (agmonWeightMeasure_def (E := E) β) f) : E → F) =ᵐ[volume] _
  filter_upwards [TauCeti.coeFn_weightL2Isometry 𝕜 (volume : Measure E)
    (agmonWeightSq (E := E) β) (Filter.Eventually.of_forall fun x ↦ agmonWeightSq_pos β x)
    (measurable_agmonWeightSq β).aemeasurable
    (lpCongrMeasure 𝕜 (agmonWeightMeasure_def (E := E) β) f)] with x hx
  have hcast := congr_fun (coeFn_lpCongrMeasure 𝕜 (agmonWeightMeasure_def (E := E) β) f) x
  simpa [sqrt_agmonWeightSq, hcast] using hx

/-- Almost-everywhere formula for the inverse map `(polyWeightedL2Equiv 𝕜 β).symm`. -/
theorem coeFn_polyWeightedL2Equiv_symm (β : ℝ) (g : Lp F 2 (volume : Measure E)) :
    ((polyWeightedL2Equiv 𝕜 β).symm g : E → F) =ᵐ[volume]
      fun x ↦ agmonWeight (-β) x • (g : E → F) x := by
  change ((lpCongrMeasure 𝕜 (agmonWeightMeasure_def (E := E) β)).symm
      ((TauCeti.weightL2Isometry 𝕜 (volume : Measure E) (agmonWeightSq (E := E) β)
        (Filter.Eventually.of_forall fun x ↦ agmonWeightSq_pos β x)
        (measurable_agmonWeightSq β).aemeasurable).symm g) : E → F) =ᵐ[volume] _
  filter_upwards [TauCeti.coeFn_weightL2Isometry_symm 𝕜 (volume : Measure E)
    (agmonWeightSq (E := E) β) (Filter.Eventually.of_forall fun x ↦ agmonWeightSq_pos β x)
    (measurable_agmonWeightSq β).aemeasurable g] with x hx
  have hcast := congr_fun
    (coeFn_lpCongrMeasure_symm (G := F) 𝕜 (agmonWeightMeasure_def (E := E) β)
      ((TauCeti.weightL2Isometry 𝕜 (volume : Measure E) (agmonWeightSq (E := E) β)
        (Filter.Eventually.of_forall fun x ↦ agmonWeightSq_pos β x)
        (measurable_agmonWeightSq β).aemeasurable).symm g)) x
  simpa [sqrt_agmonWeightSq, agmonWeight_neg, hcast] using hx

/-- Unfolding characterization of `polyWeightedL2Equiv`: its image is the `L²(volume)` element
represented almost everywhere by `x ↦ agmonWeight β x • f x`. -/
theorem polyWeightedL2Equiv_def (β : ℝ) (f : PolyWeightedL2 E F β)
    (g : Lp F 2 (volume : Measure E)) :
    polyWeightedL2Equiv 𝕜 β f = g ↔
      (g : E → F) =ᵐ[volume] fun x ↦ agmonWeight β x • (f : E → F) x := by
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ h.symm.trans (coeFn_polyWeightedL2Equiv 𝕜 β f),
    fun h ↦ (coeFn_polyWeightedL2Equiv 𝕜 β f).trans h.symm⟩

end Equiv

section ZeroEquiv

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

/-- Canonical linear isometric identification `PolyWeightedL2 E F 0 ≃ₗᵢ[𝕜] Lp F 2 volume`
induced by `agmonWeightMeasure 0 = volume`. -/
noncomputable def polyWeightedL2ZeroEquiv :
    PolyWeightedL2 E F 0 ≃ₗᵢ[𝕜] Lp F 2 (volume : Measure E) :=
  lpCongrMeasure 𝕜 (agmonWeightMeasure_zero (E := E))

/-- The weight-`0` equivalence acts as the identity on representatives. -/
theorem coeFn_polyWeightedL2ZeroEquiv (f : PolyWeightedL2 E F 0) :
    (polyWeightedL2ZeroEquiv 𝕜 f : E → F) = (f : E → F) :=
  coeFn_lpCongrMeasure 𝕜 (agmonWeightMeasure_zero (E := E)) f

/-- The inverse of the weight-`0` equivalence acts as the identity on representatives. -/
theorem coeFn_polyWeightedL2ZeroEquiv_symm (g : Lp F 2 (volume : Measure E)) :
    ((polyWeightedL2ZeroEquiv 𝕜).symm g : E → F) = (g : E → F) :=
  coeFn_lpCongrMeasure_symm 𝕜 (agmonWeightMeasure_zero (E := E)) g

/-- Unfolding characterization of `polyWeightedL2ZeroEquiv`: its image is the `L²(volume)` element
with the same `volume`-almost-everywhere representative as `f`. -/
theorem polyWeightedL2ZeroEquiv_def (f : PolyWeightedL2 E F 0)
    (g : Lp F 2 (volume : Measure E)) :
    polyWeightedL2ZeroEquiv 𝕜 f = g ↔ (g : E → F) =ᵐ[volume] (f : E → F) := by
  rw [Lp.ext_iff, coeFn_polyWeightedL2ZeroEquiv]
  exact ⟨Filter.EventuallyEq.symm, Filter.EventuallyEq.symm⟩

end ZeroEquiv

section Inclusion

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]

private noncomputable def polyWeightedL2InclusionLinearMap {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    PolyWeightedL2 E F β₂ →ₗ[𝕜] PolyWeightedL2 E F β₁ where
  toFun f := ((Lp.memLp f).mono_measure (agmonWeightMeasure_mono hβ)).toLp (f : E → F)
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_add f g).filter_mono
      (Measure.absolutelyContinuous_of_le (agmonWeightMeasure_mono hβ)).ae_le
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_smul c f).filter_mono
      (Measure.absolutelyContinuous_of_le (agmonWeightMeasure_mono hβ)).ae_le

/-- Contractive monotonicity inclusion `PolyWeightedL2 E F β₂ →L[𝕜] PolyWeightedL2 E F β₁`
for `β₁ ≤ β₂`. -/
noncomputable def polyWeightedL2Inclusion {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    PolyWeightedL2 E F β₂ →L[𝕜] PolyWeightedL2 E F β₁ :=
  (polyWeightedL2InclusionLinearMap 𝕜 hβ).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    change ‖((Lp.memLp f).mono_measure (agmonWeightMeasure_mono hβ)).toLp (f : E → F)‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure (f : E → F) (agmonWeightMeasure_mono hβ))

/-- Explicit representative formula for `polyWeightedL2Inclusion`. -/
theorem polyWeightedL2Inclusion_apply {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (f : PolyWeightedL2 E F β₂) :
    polyWeightedL2Inclusion 𝕜 hβ f =
      ((Lp.memLp f).mono_measure (agmonWeightMeasure_mono hβ)).toLp (f : E → F) := by rfl

/-- Almost-everywhere equality `polyWeightedL2Inclusion 𝕜 hβ f =ᵐ[volume] f`. -/
theorem coeFn_polyWeightedL2Inclusion [OpensMeasurableSpace E] {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (f : PolyWeightedL2 E F β₂) :
    (polyWeightedL2Inclusion 𝕜 hβ f : E → F) =ᵐ[volume] (f : E → F) :=
  (((Lp.memLp f).mono_measure (agmonWeightMeasure_mono hβ)).coeFn_toLp).filter_mono
    (volume_absolutelyContinuous_agmonWeightMeasure β₁).ae_le

/-- The monotonicity inclusion does not increase norms. -/
theorem norm_polyWeightedL2Inclusion_apply_le {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (f : PolyWeightedL2 E F β₂) :
    ‖polyWeightedL2Inclusion 𝕜 hβ f‖ ≤ ‖f‖ := by
  rw [polyWeightedL2Inclusion_apply, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure (f : E → F) (agmonWeightMeasure_mono hβ))

/-- The operator norm of `polyWeightedL2Inclusion` is at most `1`. -/
theorem norm_polyWeightedL2Inclusion_le {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    ‖polyWeightedL2Inclusion (E := E) (F := F) 𝕜 hβ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_polyWeightedL2Inclusion_apply_le 𝕜 hβ f

end Inclusion

end IsometryAndZeroEquiv

section DualityPairing

variable {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The duality pairing between `PolyWeightedL2 E F β` and `PolyWeightedL2 E F (-β)`, defined via
the isometric equivalence with unweighted `L²(volume)`. -/
noncomputable def polyWeightedL2Pairing (β : ℝ) (f : PolyWeightedL2 E F β)
    (g : PolyWeightedL2 E F (-β)) : ℝ :=
  ⟪polyWeightedL2Equiv ℝ β f, polyWeightedL2Equiv ℝ (-β) g⟫_ℝ

/-- Definitional unfolding of `polyWeightedL2Pairing`. -/
theorem polyWeightedL2Pairing_def (β : ℝ) (f : PolyWeightedL2 E F β)
    (g : PolyWeightedL2 E F (-β)) :
    polyWeightedL2Pairing β f g =
      ⟪polyWeightedL2Equiv ℝ β f, polyWeightedL2Equiv ℝ (-β) g⟫_ℝ := by rfl

/-- The duality pairing equals the unweighted `L²` integral of pointwise inner products, as the
opposite weights `w_β` and `w_{-β}` cancel almost everywhere. -/
theorem polyWeightedL2Pairing_eq_integral (β : ℝ) (f : PolyWeightedL2 E F β)
    (g : PolyWeightedL2 E F (-β)) :
    polyWeightedL2Pairing β f g = ∫ x, ⟪(f : E → F) x, (g : E → F) x⟫_ℝ ∂volume := by
  rw [polyWeightedL2Pairing_def, L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_polyWeightedL2Equiv ℝ β f,
    coeFn_polyWeightedL2Equiv ℝ (-β) g] with x hf hg
  rw [hf, hg, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← agmonWeight_add, add_neg_cancel, agmonWeight_zero, one_mul]

/-- Cauchy–Schwarz bound for the `L²_β`–`L²_{-β}` duality pairing. -/
theorem abs_polyWeightedL2Pairing_le (β : ℝ) (f : PolyWeightedL2 E F β)
    (g : PolyWeightedL2 E F (-β)) : |polyWeightedL2Pairing β f g| ≤ ‖f‖ * ‖g‖ := by
  rw [polyWeightedL2Pairing_def]
  simpa using abs_real_inner_le_norm (polyWeightedL2Equiv ℝ β f) (polyWeightedL2Equiv ℝ (-β) g)

/-- Left additivity of `polyWeightedL2Pairing`. -/
theorem polyWeightedL2Pairing_add_left (β : ℝ) (f₁ f₂ : PolyWeightedL2 E F β)
    (g : PolyWeightedL2 E F (-β)) :
    polyWeightedL2Pairing β (f₁ + f₂) g =
      polyWeightedL2Pairing β f₁ g + polyWeightedL2Pairing β f₂ g := by
  simp only [polyWeightedL2Pairing_def, map_add, inner_add_left]

/-- Right additivity of `polyWeightedL2Pairing`. -/
theorem polyWeightedL2Pairing_add_right (β : ℝ) (f : PolyWeightedL2 E F β)
    (g₁ g₂ : PolyWeightedL2 E F (-β)) :
    polyWeightedL2Pairing β f (g₁ + g₂) =
      polyWeightedL2Pairing β f g₁ + polyWeightedL2Pairing β f g₂ := by
  simp only [polyWeightedL2Pairing_def, map_add, inner_add_right]

/-- Left homogeneity of `polyWeightedL2Pairing`. -/
theorem polyWeightedL2Pairing_smul_left (β : ℝ) (c : ℝ) (f : PolyWeightedL2 E F β)
    (g : PolyWeightedL2 E F (-β)) :
    polyWeightedL2Pairing β (c • f) g = c * polyWeightedL2Pairing β f g := by
  simp only [polyWeightedL2Pairing_def, map_smul, real_inner_smul_left]

/-- Right homogeneity of `polyWeightedL2Pairing`. -/
theorem polyWeightedL2Pairing_smul_right (β : ℝ) (c : ℝ) (f : PolyWeightedL2 E F β)
    (g : PolyWeightedL2 E F (-β)) :
    polyWeightedL2Pairing β f (c • g) = c * polyWeightedL2Pairing β f g := by
  simp only [polyWeightedL2Pairing_def, map_smul, real_inner_smul_right]

end DualityPairing

/-! ### Function-level predicates, norms, and translation bounds -/

section FunctionLevel

variable {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E] [NormedAddCommGroup F]

/-- Function-level membership in the polynomial-weighted `L²` space of exponent `β`. -/
def MemPolyWeightedL2 (β : ℝ) (f : E → F) : Prop :=
  MemLp f 2 (agmonWeightMeasure (E := E) β)

/-- Unfolding characterization of `MemPolyWeightedL2`. -/
@[simp]
theorem memPolyWeightedL2_iff (β : ℝ) (f : E → F) :
    MemPolyWeightedL2 β f ↔ MemLp f 2 (agmonWeightMeasure (E := E) β) := by rfl

/-- Weight-in-the-function characterization of `MemPolyWeightedL2`: a function lies in `L²_β`
if and only if `x ↦ (1 + ‖x‖) ^ β • f x` lies in unweighted `L²(volume)`. -/
theorem memPolyWeightedL2_iff_mul_weight [NormedSpace ℝ F] [OpensMeasurableSpace E]
    (β : ℝ) (f : E → F) :
    MemPolyWeightedL2 β f ↔ MemLp (fun x ↦ agmonWeight β x • f x) 2 (volume : Measure E) := by
  rw [memPolyWeightedL2_iff]
  have hmeas_iff : AEStronglyMeasurable f (agmonWeightMeasure (E := E) β) ↔
      AEStronglyMeasurable (fun x ↦ agmonWeight β x • f x) (volume : Measure E) := by
    refine ⟨fun hf ↦ (measurable_agmonWeight β).aestronglyMeasurable.smul
      (hf.mono_ac (volume_absolutelyContinuous_agmonWeightMeasure β)), fun hwf ↦ ?_⟩
    have hinv : AEStronglyMeasurable
        (fun x ↦ agmonWeight (-β) x • (agmonWeight β x • f x)) (volume : Measure E) :=
      (measurable_agmonWeight (-β)).aestronglyMeasurable.smul hwf
    have heq : (fun x ↦ agmonWeight (-β) x • (agmonWeight β x • f x)) = f := by
      funext x; rw [smul_smul, ← agmonWeight_add, neg_add_cancel, agmonWeight_zero, one_smul]
    rw [heq] at hinv
    exact hinv.mono_ac (agmonWeightMeasure_absolutelyContinuous_volume β)
  by_cases hf : AEStronglyMeasurable f (agmonWeightMeasure (E := E) β)
  · have hfvol := hf.mono_ac (volume_absolutelyContinuous_agmonWeightMeasure β)
    have hnorm : eLpNorm (fun x ↦ agmonWeight β x • f x) 2 (volume : Measure E) =
        eLpNorm f 2 (agmonWeightMeasure (E := E) β) := by
      simpa [agmonWeightMeasure_def, sqrt_agmonWeightSq] using
        TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (volume : Measure E)
          (agmonWeightSq (E := E) β) (measurable_agmonWeightSq β).aemeasurable hfvol
    rw [memLp_iff, memLp_iff, hnorm]
  · exact ⟨fun h ↦ absurd h.aestronglyMeasurable hf,
      fun h ↦ absurd (hmeas_iff.mpr h.aestronglyMeasurable) hf⟩

/-- Monotonicity of `MemPolyWeightedL2` in the weight exponent. -/
theorem MemPolyWeightedL2.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {f : E → F}
    (hf : MemPolyWeightedL2 β₂ f) : MemPolyWeightedL2 β₁ f :=
  ((memPolyWeightedL2_iff β₂ f).mp hf).mono_measure (agmonWeightMeasure_mono hβ)

/-- `MemPolyWeightedL2` is closed under addition. -/
theorem MemPolyWeightedL2.add {β : ℝ} {f g : E → F}
    (hf : MemPolyWeightedL2 β f) (hg : MemPolyWeightedL2 β g) : MemPolyWeightedL2 β (f + g) :=
  MemLp.add ((memPolyWeightedL2_iff β f).mp hf) ((memPolyWeightedL2_iff β g).mp hg)

/-- `MemPolyWeightedL2` is closed under scalar multiplication. -/
theorem MemPolyWeightedL2.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {β : ℝ} (c : 𝕜) {f : E → F} (hf : MemPolyWeightedL2 β f) : MemPolyWeightedL2 β (c • f) :=
  MemLp.const_smul ((memPolyWeightedL2_iff β f).mp hf) c

/-- `MemPolyWeightedL2` is closed under negation. -/
theorem MemPolyWeightedL2.neg {β : ℝ} {f : E → F} (hf : MemPolyWeightedL2 β f) :
    MemPolyWeightedL2 β (-f) :=
  MemLp.neg ((memPolyWeightedL2_iff β f).mp hf)

/-- `MemPolyWeightedL2` is closed under subtraction. -/
theorem MemPolyWeightedL2.sub {β : ℝ} {f g : E → F}
    (hf : MemPolyWeightedL2 β f) (hg : MemPolyWeightedL2 β g) : MemPolyWeightedL2 β (f - g) :=
  MemLp.sub ((memPolyWeightedL2_iff β f).mp hf) ((memPolyWeightedL2_iff β g).mp hg)

/-- `MemPolyWeightedL2` is preserved under `volume`-almost-everywhere equality. -/
theorem MemPolyWeightedL2.congr_ae {β : ℝ} {f g : E → F}
    (hf : MemPolyWeightedL2 β f) (hfg : f =ᵐ[volume] g) : MemPolyWeightedL2 β g :=
  MemLp.ae_eq (hfg.filter_mono (agmonWeightMeasure_absolutelyContinuous_volume β).ae_le)
    ((memPolyWeightedL2_iff β f).mp hf)

/-- The real-valued polynomial-weighted `L²` seminorm of a function `f : E → F`. -/
noncomputable def polyWeightedL2Norm (β : ℝ) (f : E → F) : ℝ :=
  (eLpNorm f 2 (agmonWeightMeasure (E := E) β)).toReal

/-- Definitional unfolding of `polyWeightedL2Norm`. -/
theorem polyWeightedL2Norm_def (β : ℝ) (f : E → F) :
    polyWeightedL2Norm β f = (eLpNorm f 2 (agmonWeightMeasure (E := E) β)).toReal := by rfl

/-- `polyWeightedL2Norm` is always nonnegative. -/
theorem polyWeightedL2Norm_nonneg (β : ℝ) (f : E → F) : 0 ≤ polyWeightedL2Norm β f :=
  ENNReal.toReal_nonneg

/-- The weighted `L²` seminorm of the zero function is `0`. -/
@[simp]
theorem polyWeightedL2Norm_zero (β : ℝ) : polyWeightedL2Norm β (0 : E → F) = 0 := by
  rw [polyWeightedL2Norm_def, eLpNorm_zero, ENNReal.toReal_zero]

/-- Homogeneity of `polyWeightedL2Norm` under scalar multiplication. -/
theorem polyWeightedL2Norm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (β : ℝ) (c : 𝕜) (f : E → F) :
    polyWeightedL2Norm β (c • f) = ‖c‖ * polyWeightedL2Norm β f := by
  simp [polyWeightedL2Norm_def, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm]

/-- Triangle inequality for `polyWeightedL2Norm` on `MemPolyWeightedL2` functions. -/
theorem polyWeightedL2Norm_add_le {β : ℝ} {f g : E → F}
    (hf : MemPolyWeightedL2 β f) (hg : MemPolyWeightedL2 β g) :
    polyWeightedL2Norm β (f + g) ≤ polyWeightedL2Norm β f + polyWeightedL2Norm β g := by
  have hf' := (memPolyWeightedL2_iff β f).mp hf
  have hg' := (memPolyWeightedL2_iff β g).mp hg
  rw [polyWeightedL2Norm_def, polyWeightedL2Norm_def, polyWeightedL2Norm_def,
    ← ENNReal.toReal_add hf'.eLpNorm_ne_top hg'.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf'.eLpNorm_ne_top, hg'.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

/-- Monotonicity of `polyWeightedL2Norm` in the weight exponent for `f ∈ L²_{β₂}`. -/
theorem polyWeightedL2Norm_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {f : E → F}
    (hf : MemPolyWeightedL2 β₂ f) : polyWeightedL2Norm β₁ f ≤ polyWeightedL2Norm β₂ f := by
  rw [polyWeightedL2Norm_def, polyWeightedL2Norm_def]
  exact ENNReal.toReal_mono ((memPolyWeightedL2_iff β₂ f).mp hf).eLpNorm_ne_top
    (eLpNorm_mono_measure f (agmonWeightMeasure_mono hβ))

/-- The norm of `hf.toLp f` in `PolyWeightedL2 E F β` equals `polyWeightedL2Norm β f`. -/
theorem norm_toLp_eq_polyWeightedL2Norm {β : ℝ} {f : E → F}
    (hf : MemLp f 2 (agmonWeightMeasure (E := E) β)) :
    ‖hf.toLp f‖ = polyWeightedL2Norm β f := by
  rw [Lp.norm_toLp, polyWeightedL2Norm_def]

private theorem map_sub_right_agmonWeightMeasure_le [(volume : Measure E).IsAddRightInvariant]
    [BorelSpace E] (β : ℝ) (a : E) :
    (agmonWeightMeasure (E := E) β).map (fun x ↦ x - a) ≤
      ENNReal.ofReal (agmonWeightSq |β| a) • agmonWeightMeasure (E := E) β := by
  let e : E ≃ᵐ E := (Homeomorph.subRight a).toMeasurableEquiv
  have hvol : (volume : Measure E).map e = volume := by
    have hfun : (e : E → E) = (· + (-a)) := funext fun x ↦ sub_eq_add_neg x a
    rw [hfun]; exact map_add_right_eq_self (volume : Measure E) (-a)
  have hmap : (agmonWeightMeasure (E := E) β).map (fun x ↦ x - a) =
      volume.withDensity fun y ↦ ENNReal.ofReal (agmonWeightSq β (y + a)) := by
    change (agmonWeightMeasure (E := E) β).map e = _
    rw [agmonWeightMeasure_def, MeasurableEquiv.map_withDensity, hvol]; rfl
  rw [hmap, agmonWeightMeasure_def, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (agmonWeightSq_nonneg |β| a)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [agmonWeightSq_eq_sq, agmonWeightSq_eq_sq, agmonWeightSq_eq_sq, ← mul_pow]
  exact pow_le_pow_left₀ (agmonWeight_nonneg β (y + a)) (agmonWeight_add_le β y a) 2

/-- Spatial translation bound for the extended `L²_β` seminorm under any right-translation-invariant
reference measure. -/
theorem eLpNorm_comp_sub_right_agmonWeightMeasure_le [(volume : Measure E).IsAddRightInvariant]
    [BorelSpace E] (β : ℝ) (a : E) (f : E → F) :
    eLpNorm (fun x ↦ f (x - a)) 2 (agmonWeightMeasure (E := E) β) ≤
      ENNReal.ofReal (agmonWeight |β| a) * eLpNorm f 2 (agmonWeightMeasure (E := E) β) := by
  by_cases hf : AEStronglyMeasurable f (agmonWeightMeasure (E := E) β)
  · have hle := map_sub_right_agmonWeightMeasure_le (E := E) β a
    have hmap_ac : (agmonWeightMeasure (E := E) β).map (fun x ↦ x - a) ≪
        agmonWeightMeasure (E := E) β :=
      (Measure.absolutelyContinuous_of_le hle).trans fun s hs ↦ by simp [hs]
    have hmeas_sub : Measurable (fun x : E ↦ x - a) :=
      (continuous_id.sub continuous_const).measurable
    change eLpNorm (f ∘ fun x ↦ x - a) 2 (agmonWeightMeasure (E := E) β) ≤ _
    rw [(eLpNorm_map_measure (hf.mono_ac hmap_ac) hmeas_sub.aemeasurable).symm]
    calc eLpNorm f 2 ((agmonWeightMeasure (E := E) β).map (fun x ↦ x - a))
        ≤ eLpNorm f 2 (ENNReal.ofReal (agmonWeightSq |β| a) • agmonWeightMeasure (E := E) β) :=
          eLpNorm_mono_measure f hle
      _ = ENNReal.ofReal (agmonWeightSq |β| a) ^ (1 / (2 : ℝ≥0∞)).toReal *
            eLpNorm f 2 (agmonWeightMeasure (E := E) β) := by
          simpa [smul_eq_mul] using eLpNorm_smul_measure_of_ne_zero
            (ENNReal.ofReal_pos.mpr (agmonWeightSq_pos |β| a)).ne' f 2
            (agmonWeightMeasure (E := E) β)
      _ = ENNReal.ofReal (agmonWeight |β| a) * eLpNorm f 2 (agmonWeightMeasure (E := E) β) := by
          congr 1
          have hhalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
          rw [hhalf, ENNReal.ofReal_rpow_of_pos (agmonWeightSq_pos |β| a),
            ← Real.sqrt_eq_rpow, sqrt_agmonWeightSq]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (agmonWeight_pos |β| a)).ne']
    exact le_top

/-- `MemPolyWeightedL2` is invariant under spatial translations when `volume` is right-invariant. -/
theorem MemPolyWeightedL2.comp_sub_right [(volume : Measure E).IsAddRightInvariant]
    [BorelSpace E] {β : ℝ} {f : E → F} (hf : MemPolyWeightedL2 β f) (a : E) :
    MemPolyWeightedL2 β (fun x ↦ f (x - a)) := by
  rw [memPolyWeightedL2_iff, memLp_iff]
  exact (eLpNorm_comp_sub_right_agmonWeightMeasure_le β a f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((memPolyWeightedL2_iff β f).mp hf).eLpNorm_lt_top)

/-- Spatial translation bound for the real-valued seminorm `polyWeightedL2Norm`. -/
theorem polyWeightedL2Norm_comp_sub_right_le [(volume : Measure E).IsAddRightInvariant]
    [BorelSpace E] (β : ℝ) (a : E) (f : E → F) :
    polyWeightedL2Norm β (fun x ↦ f (x - a)) ≤ agmonWeight |β| a * polyWeightedL2Norm β f := by
  by_cases hf : eLpNorm f 2 (agmonWeightMeasure (E := E) β) = ⊤
  · have hshift : eLpNorm (fun x ↦ f (x - a)) 2 (agmonWeightMeasure (E := E) β) = ⊤ := by
      by_contra hne
      have hback := eLpNorm_comp_sub_right_agmonWeightMeasure_le β (-a) (fun x ↦ f (x - a))
      have hback_eq : (fun x ↦ f (x - (-a) - a)) = f := funext fun x ↦ by simp
      rw [hback_eq, hf] at hback
      exact (lt_of_le_of_lt hback
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hne))).ne rfl
    simp [polyWeightedL2Norm_def, hf, hshift]
  · rw [polyWeightedL2Norm_def, polyWeightedL2Norm_def,
      ← ENNReal.toReal_ofReal (agmonWeight_nonneg |β| a), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
      (eLpNorm_comp_sub_right_agmonWeightMeasure_le β a f)

end FunctionLevel

/-! ### Non-vacuity witness -/

/-- For every real weight exponent `β`, the polynomial-weighted space `PolyWeightedL2 ℝ ℝ β`
contains a nonzero element with strictly positive norm. -/
theorem exists_nonzero_polyWeightedL2 (β : ℝ) :
    ∃ f : PolyWeightedL2 ℝ ℝ β, f ≠ 0 ∧ 0 < ‖f‖ := by
  let g : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) fun _ ↦ 1
  have hmeas_lt : agmonWeightMeasure (E := ℝ) β (Set.Icc (0 : ℝ) 1) < ⊤ :=
    isCompact_Icc.measure_lt_top
  have hg : MemLp g 2 (agmonWeightMeasure (E := ℝ) β) :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℝ) (Or.inr hmeas_lt.ne)
  refine ⟨hg.toLp g, ?_⟩
  have hne : hg.toLp g ≠ 0 := by
    intro hzero
    have hae_w : g =ᵐ[agmonWeightMeasure (E := ℝ) β] (0 : ℝ → ℝ) := by
      filter_upwards [hg.coeFn_toLp, hzero ▸ (Lp.coeFn_zero ℝ 2 (agmonWeightMeasure (E := ℝ) β))]
        with x h1 h2
      exact h1.symm.trans h2
    have hae_vol := hae_w.filter_mono (volume_absolutelyContinuous_agmonWeightMeasure β).ae_le
    have hint : ∫ x : ℝ, g x ∂volume = 0 := by rw [integral_congr_ae hae_vol]; simp
    have hint1 : ∫ x : ℝ, g x ∂volume = 1 := by simp [g, integral_indicator measurableSet_Icc]
    linarith
  exact ⟨hne, norm_pos_iff.mpr hne⟩

end MeasureTheory

/-! ### Inclusion of compactly supported continuous functions and Schwartz functions -/

namespace HasCompactSupport

open MeasureTheory

/-- Every continuous function with compact support lies in `MemPolyWeightedL2 β` for all `β : ℝ`,
provided `volume` is finite on compact sets. -/
theorem memPolyWeightedL2 {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    [NormedAddCommGroup F] {f : E → F} (hsupp : HasCompactSupport f) (hcont : Continuous f)
    (β : ℝ) : MemPolyWeightedL2 β f :=
  (memPolyWeightedL2_iff β f).mpr (hcont.memLp_of_hasCompactSupport hsupp)

end HasCompactSupport

namespace SchwartzMap

open MeasureTheory

/-- Every Schwartz function lies in `MemPolyWeightedL2 β` for all `β : ℝ` whenever `volume` has
temperate growth (in particular, on any finite-dimensional real normed space with additive Haar
measure). -/
theorem memPolyWeightedL2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [OpensMeasurableSpace E] [(volume : Measure E).HasTemperateGrowth] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopologyEither E F] (f : 𝓢(E, F)) (β : ℝ) :
    MemPolyWeightedL2 β (f : E → F) :=
  (memPolyWeightedL2_iff β (f : E → F)).mpr (f.memLp 2 (agmonWeightMeasure (E := E) β))

end SchwartzMap
