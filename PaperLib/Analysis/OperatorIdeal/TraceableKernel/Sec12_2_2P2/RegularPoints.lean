module

public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Group.Quotient

import Mathlib.MeasureTheory.Group.Action

/-!
# Regular and Lebesgue Points for Product Kernels on Topological Groups

Develops shrinking neighborhood-basis averages, two-variable Lebesgue and regular points for
complex-valued kernels on a product topological group $G \times G$, stability under
multiplication by continuous weights, exact pushforward identities for quotient groups $G / H$
equipped with a fundamental domain $D \subseteq G$, and null-set pullbacks under
$\pi \times \pi : G \times G \to (G / H) \times (G / H)$ via second countability.

## Main declarations

- `MeasureTheory.IsShrinkingMeasureBasis`: shrinking measurable neighborhood basis at $1 \in G$
  with positive finite measure.
- `MeasureTheory.prodNeighborhoodAvg`: average of a two-variable kernel over
  $(x \cdot U_k) \times (y \cdot U_k)$ with respect to $\mu_G \otimes \mu_G$.
- `MeasureTheory.IsProdLebesguePoint`, `MeasureTheory.IsProdRegularPoint`,
  `MeasureTheory.prodRegularVal`: two-variable $L^1$-Lebesgue points, regular points, and their
  unique regularized value.
- `MeasureTheory.IsProdLebesguePoint.unique`,
  `MeasureTheory.IsProdLebesguePoint.tendsto_prodNeighborhoodAvg`,
  `MeasureTheory.IsProdLebesguePoint.tendsto_norm_avg`,
  `MeasureTheory.IsProdLebesguePoint.continuousAt_mul`,
  `MeasureTheory.IsProdLebesguePoint.continuous_mul`,
  `MeasureTheory.tendsto_prodNeighborhoodAvg_continuous_mul_of_bounded`: limit characterization
  and stability under multiplication by continuous weights.
- `MeasureTheory.measure_quotientMk_image_eq`,
  `MeasureTheory.measurePreserving_quotientMk_restrict_smul`,
  `MeasureTheory.setIntegral_prod_comp_quotientMk`,
  `MeasureTheory.setIntegral_prod_comp_quotientMk_of_isOpen`,
  `MeasureTheory.isShrinkingMeasureBasis_quotientMk_image`,
  `MeasureTheory.prodNeighborhoodAvg_comp_quotientMk_eq`,
  `MeasureTheory.prodNeighborhoodAvg_comp_quotientMk_eq_of_isOpen`,
  `MeasureTheory.isProdLebesguePoint_comp_quotientMk_iff`,
  `MeasureTheory.isProdLebesguePoint_comp_quotientMk_iff_of_isOpen`,
  `MeasureTheory.isProdRegularPoint_comp_quotientMk_iff`,
  `MeasureTheory.isProdRegularPoint_comp_quotientMk_iff_of_isOpen`,
  `MeasureTheory.prodRegularVal_comp_quotientMk_eq`,
  `MeasureTheory.prodRegularVal_comp_quotientMk_eq_of_isOpen`: quotient pushforward of product
  averages and Lebesgue/regular points.
- `MeasureTheory.measure_eq_zero_of_locally_null`,
  `MeasureTheory.quasiMeasurePreserving_quotientMk_of_measurePreserving_restrict`,
  `MeasureTheory.quasiMeasurePreserving_prodMap_quotientMk`,
  `MeasureTheory.measure_preimage_prodMap_quotientMk_eq_zero`,
  `MeasureTheory.ae_comp_prodMap_quotientMk`: locally negligible sets are negligible in second
  countable spaces and null-set pullback under $\pi \times \pi$.
- `MeasureTheory.isShrinkingMeasureBasis_multiplicativeReal`,
  `MeasureTheory.isProdLebesguePoint_continuous_multiplicativeReal`: concrete non-vacuity
  witness on `Multiplicative ℝ`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory

/-! ### Shrinking Neighborhood Bases and Two-Variable Regular Points -/

section ShrinkingBasis

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A sequence of sets `U : ℕ → Set G` forms a shrinking measure basis at `1 : G` for `μG` if
each `U k` is measurable with `0 < μG (U k) < ∞`, and `U k` is eventually contained in every
neighborhood of `1`. -/
def IsShrinkingMeasureBasis (μG : Measure G) (U : ℕ → Set G) : Prop :=
  (∀ k, MeasurableSet (U k)) ∧
  (∀ k, 0 < μG (U k)) ∧
  (∀ k, μG (U k) ≠ ∞) ∧
  (∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V)

theorem isShrinkingMeasureBasis_def (μG : Measure G) (U : ℕ → Set G) :
    IsShrinkingMeasureBasis μG U =
      ((∀ k, MeasurableSet (U k)) ∧
      (∀ k, 0 < μG (U k)) ∧
      (∀ k, μG (U k) ≠ ∞) ∧
      (∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V)) :=
  rfl

@[simp, grind =]
theorem isShrinkingMeasureBasis_iff {μG : Measure G} {U : ℕ → Set G} :
    IsShrinkingMeasureBasis μG U ↔
      (∀ k, MeasurableSet (U k)) ∧
      (∀ k, 0 < μG (U k)) ∧
      (∀ k, μG (U k) ≠ ∞) ∧
      (∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V) :=
  Iff.rfl

/-- Every set in a shrinking measure basis is measurable. -/
theorem IsShrinkingMeasureBasis.measurableSet {μG : Measure G} {U : ℕ → Set G}
    (hU : IsShrinkingMeasureBasis μG U) (k : ℕ) : MeasurableSet (U k) :=
  hU.1 k

/-- Every set in a shrinking measure basis has strictly positive measure. -/
theorem IsShrinkingMeasureBasis.measure_pos {μG : Measure G} {U : ℕ → Set G}
    (hU : IsShrinkingMeasureBasis μG U) (k : ℕ) : 0 < μG (U k) :=
  hU.2.1 k

/-- Every set in a shrinking measure basis has finite measure. -/
theorem IsShrinkingMeasureBasis.measure_ne_top {μG : Measure G} {U : ℕ → Set G}
    (hU : IsShrinkingMeasureBasis μG U) (k : ℕ) : μG (U k) ≠ ∞ :=
  hU.2.2.1 k

/-- A shrinking measure basis is eventually contained in every neighborhood of `1`. -/
theorem IsShrinkingMeasureBasis.eventually_subset {μG : Measure G} {U : ℕ → Set G}
    (hU : IsShrinkingMeasureBasis μG U) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∀ᶠ k in atTop, U k ⊆ V :=
  hU.2.2.2 V hV

/-- For a shrinking measure basis, `μG.real (U k)` is strictly positive for every `k`. -/
theorem IsShrinkingMeasureBasis.measureReal_pos {μG : Measure G} {U : ℕ → Set G}
    (hU : IsShrinkingMeasureBasis μG U) (k : ℕ) : 0 < μG.real (U k) :=
  ENNReal.toReal_pos (hU.measure_pos k).ne' (hU.measure_ne_top k)

end ShrinkingBasis

section ProdAverages

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- The product neighborhood average of `f : G × G → ℂ` over `(x • U k) ×ˢ (y • U k)` with respect
to `μG.prod μG`. -/
noncomputable def prodNeighborhoodAvg (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) (k : ℕ) : ℂ :=
  ((μG.real (U k) ^ 2 : ℝ) : ℂ)⁻¹ *
    ∫ p in (x • U k) ×ˢ (y • U k), f p ∂(μG.prod μG)

theorem prodNeighborhoodAvg_def (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) (k : ℕ) :
    prodNeighborhoodAvg μG U f x y k =
      ((μG.real (U k) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), f p ∂(μG.prod μG) :=
  rfl

@[simp, grind =]
theorem prodNeighborhoodAvg_apply (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) (k : ℕ) :
    prodNeighborhoodAvg μG U f x y k =
      ((μG.real (U k) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), f p ∂(μG.prod μG) :=
  rfl

private lemma measureReal_prod_smul_eq_sq {μG : Measure G} [μG.IsMulLeftInvariant]
    [SigmaFinite μG] [MeasurableConstSMul G G] (U : ℕ → Set G) (x y : G) (k : ℕ) :
    (μG.prod μG).real ((x • U k) ×ˢ (y • U k)) = μG.real (U k) ^ 2 := by
  rw [measureReal_prod_prod, measureReal_def, measureReal_def, measure_smul, measure_smul,
    ← measureReal_def, sq]

/-- Under left-invariance of `μG`, `prodNeighborhoodAvg` equals the Mathlib set average
`⨍ p in (x • U k) ×ˢ (y • U k), f p ∂(μG.prod μG)`. -/
theorem prodNeighborhoodAvg_eq_setAverage (μG : Measure G) [μG.IsMulLeftInvariant]
    [SigmaFinite μG] [MeasurableConstSMul G G] (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) (k : ℕ) :
    prodNeighborhoodAvg μG U f x y k =
      ⨍ p in (x • U k) ×ˢ (y • U k), f p ∂(μG.prod μG) := by
  rw [prodNeighborhoodAvg_def, setAverage_eq, measureReal_prod_smul_eq_sq, Complex.real_smul,
    Complex.ofReal_inv]

/-- A pair `(x, y) : G × G` is a two-variable $L^1$-Lebesgue point of `f` with value `l` along
the basis `U` if `f` is eventually integrable on `(x • U k) ×ˢ (y • U k)` and the $L^1$ deviation
averages around `l` converge to `0`. -/
def IsProdLebesguePoint (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) (l : ℂ) : Prop :=
  (∀ᶠ k in atTop, IntegrableOn f ((x • U k) ×ˢ (y • U k)) (μG.prod μG)) ∧
  Tendsto (fun k ↦ (μG.real (U k) ^ 2)⁻¹ *
    ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) atTop (𝓝 0)

theorem isProdLebesguePoint_def (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) (l : ℂ) :
    IsProdLebesguePoint μG U f x y l =
      ((∀ᶠ k in atTop, IntegrableOn f ((x • U k) ×ˢ (y • U k)) (μG.prod μG)) ∧
      Tendsto (fun k ↦ (μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isProdLebesguePoint_iff {μG : Measure G} {U : ℕ → Set G}
    {f : G × G → ℂ} {x y : G} {l : ℂ} :
    IsProdLebesguePoint μG U f x y l ↔
      (∀ᶠ k in atTop, IntegrableOn f ((x • U k) ×ˢ (y • U k)) (μG.prod μG)) ∧
      Tendsto (fun k ↦ (μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) atTop (𝓝 0) :=
  Iff.rfl

/-- A pair `(x, y) : G × G` is a two-variable regular point of `f` along `U` if there exists a
Lebesgue value `l : ℂ` witnessing `IsProdLebesguePoint μG U f x y l`. -/
def IsProdRegularPoint (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) : Prop :=
  ∃ l : ℂ, IsProdLebesguePoint μG U f x y l

theorem isProdRegularPoint_def (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) :
    IsProdRegularPoint μG U f x y = ∃ l : ℂ, IsProdLebesguePoint μG U f x y l :=
  rfl

@[simp, grind =]
theorem isProdRegularPoint_iff {μG : Measure G} {U : ℕ → Set G}
    {f : G × G → ℂ} {x y : G} :
    IsProdRegularPoint μG U f x y ↔ ∃ l : ℂ, IsProdLebesguePoint μG U f x y l :=
  Iff.rfl

/-- The regularized value of `f` at `(x, y)` along `U`: equals the unique Lebesgue value when
`(x, y)` is a regular point, and `0` otherwise. -/
noncomputable def prodRegularVal (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) : ℂ :=
  @dite _ (IsProdRegularPoint μG U f x y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

theorem prodRegularVal_def (μG : Measure G) (U : ℕ → Set G)
    (f : G × G → ℂ) (x y : G) :
    prodRegularVal μG U f x y =
      @dite _ (IsProdRegularPoint μG U f x y) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- At a non-regular point, `prodRegularVal` defaults to `0`. -/
theorem prodRegularVal_of_not_isProdRegularPoint {μG : Measure G} {U : ℕ → Set G}
    {f : G × G → ℂ} {x y : G} (h : ¬ IsProdRegularPoint μG U f x y) :
    prodRegularVal μG U f x y = 0 := by
  rw [prodRegularVal_def]
  exact @dite_eq_right_iff _ (IsProdRegularPoint μG U f x y) (Classical.propDecidable _) _ _ |>.mpr
    fun hreg ↦ absurd hreg h

end ProdAverages

section ProdLebesgueLimit

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

private lemma measure_prod_smul_ne_top {μG : Measure G} {U : ℕ → Set G}
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U) (x y : G) (k : ℕ) :
    (μG.prod μG) ((x • U k) ×ˢ (y • U k)) ≠ ∞ := by
  rw [Measure.prod_prod, measure_smul, measure_smul]
  exact ENNReal.mul_ne_top (hU.measure_ne_top k) (hU.measure_ne_top k)

/-- At a two-variable Lebesgue point, the neighborhood averages converge to the Lebesgue value
`l`. -/
theorem IsProdLebesguePoint.tendsto_prodNeighborhoodAvg {μG : Measure G} {U : ℕ → Set G}
    {f : G × G → ℂ} {x y : G} {l : ℂ}
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U) (hl : IsProdLebesguePoint μG U f x y l) :
    Tendsto (prodNeighborhoodAvg μG U f x y) atTop (𝓝 l) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hl.2
  filter_upwards [hl.1] with k hk
  have hpos : 0 < μG.real (U k) ^ 2 := sq_pos_of_pos (hU.measureReal_pos k)
  have hfin : (μG.prod μG) ((x • U k) ×ˢ (y • U k)) ≠ ∞ :=
    measure_prod_smul_ne_top hU x y k
  have hmeas : (μG.prod μG).real ((x • U k) ×ˢ (y • U k)) = μG.real (U k) ^ 2 :=
    measureReal_prod_smul_eq_sq U x y k
  have hsub : prodNeighborhoodAvg μG U f x y k - l =
      ((μG.real (U k) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), (f p - l) ∂(μG.prod μG) := by
    rw [prodNeighborhoodAvg_def, integral_sub hk (integrableOn_const hfin),
      setIntegral_const, hmeas, Complex.real_smul, mul_sub]
    have hne : ((μG.real (U k) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [inv_mul_cancel_left₀ hne]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hsub, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hpos.le)

/-- Uniqueness of the two-variable Lebesgue value at `(x, y)` for a shrinking measure basis and
left-invariant σ-finite measure. -/
theorem IsProdLebesguePoint.unique {μG : Measure G} {U : ℕ → Set G}
    {f : G × G → ℂ} {x y : G} {l₁ l₂ : ℂ}
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U)
    (h₁ : IsProdLebesguePoint μG U f x y l₁)
    (h₂ : IsProdLebesguePoint μG U f x y l₂) : l₁ = l₂ :=
  tendsto_nhds_unique (h₁.tendsto_prodNeighborhoodAvg hU) (h₂.tendsto_prodNeighborhoodAvg hU)

/-- At a two-variable Lebesgue point with value `l`, `prodRegularVal` equals `l`. -/
theorem IsProdLebesguePoint.prodRegularVal_eq {μG : Measure G} {U : ℕ → Set G}
    {f : G × G → ℂ} {x y : G} {l : ℂ}
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U) (hl : IsProdLebesguePoint μG U f x y l) :
    prodRegularVal μG U f x y = l := by
  have hreg : IsProdRegularPoint μG U f x y := ⟨l, hl⟩
  have hd : prodRegularVal μG U f x y = hreg.choose := by
    rw [prodRegularVal_def]
    exact @dite_eq_left_of_eq_true _ (IsProdRegularPoint μG U f x y) (Classical.propDecidable _) _ _
      (eq_true hreg)
  rw [hd]
  exact hreg.choose_spec.unique hU hl

/-- At a two-variable Lebesgue point with value `l`, the $L^1$-norm averages of `f` converge to
`‖l‖`. -/
theorem IsProdLebesguePoint.tendsto_norm_avg {μG : Measure G} {U : ℕ → Set G}
    {f : G × G → ℂ} {x y : G} {l : ℂ}
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U) (hl : IsProdLebesguePoint μG U f x y l) :
    Tendsto (fun k ↦ (μG.real (U k) ^ 2)⁻¹ *
      ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG)) atTop (𝓝 ‖l‖) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hl.2
  filter_upwards [hl.1] with k hk
  have hpos : 0 < μG.real (U k) ^ 2 := sq_pos_of_pos (hU.measureReal_pos k)
  have hfin : (μG.prod μG) ((x • U k) ×ˢ (y • U k)) ≠ ∞ :=
    measure_prod_smul_ne_top hU x y k
  have hmeas : (μG.prod μG).real ((x • U k) ×ˢ (y • U k)) = μG.real (U k) ^ 2 :=
    measureReal_prod_smul_eq_sq U x y k
  have hsub : (μG.real (U k) ^ 2)⁻¹ *
      ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG) - ‖l‖ =
      (μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), (‖f p‖ - ‖l‖) ∂(μG.prod μG) := by
    rw [integral_sub hk.norm (integrableOn_const hfin), setIntegral_const, hmeas, smul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hpos.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hsub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
  calc
    |∫ p in (x • U k) ×ˢ (y • U k), (‖f p‖ - ‖l‖) ∂(μG.prod μG)|
        ≤ ∫ p in (x • U k) ×ˢ (y • U k), |‖f p‖ - ‖l‖| ∂(μG.prod μG) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := (μG.prod μG).restrict ((x • U k) ×ˢ (y • U k)))
              (fun p ↦ ‖f p‖ - ‖l‖)
    _ ≤ ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG) := by
          refine setIntegral_mono_on (hk.norm.sub (integrableOn_const hfin)).norm
            (hk.sub (integrableOn_const hfin)).norm
            (((hU.measurableSet k).const_smul x).prod ((hU.measurableSet k).const_smul y)) ?_
          intro p _
          exact abs_norm_sub_norm_le (f p) l

private lemma eventually_prod_smul_subset_nhds [IsTopologicalGroup G]
    {μG : Measure G} {U : ℕ → Set G} (hU : IsShrinkingMeasureBasis μG U)
    {x y : G} {W : Set (G × G)} (hW : W ∈ 𝓝 (x, y)) :
    ∀ᶠ k in atTop, (x • U k) ×ˢ (y • U k) ⊆ W := by
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  rcases hW with ⟨Vx, hVx, Vy, hVy, hVsub⟩
  have hVx1 : (x * ·) ⁻¹' Vx ∈ 𝓝 (1 : G) := by
    rw [← Filter.mem_map, map_mul_left_nhds_one]
    exact hVx
  have hVy1 : (y * ·) ⁻¹' Vy ∈ 𝓝 (1 : G) := by
    rw [← Filter.mem_map, map_mul_left_nhds_one]
    exact hVy
  filter_upwards [hU.eventually_subset hVx1, hU.eventually_subset hVy1] with k hkx hky
  refine (Set.prod_mono ?_ ?_).trans hVsub
  · rintro _ ⟨u, hu, rfl⟩
    exact hkx hu
  · rintro _ ⟨v, hv, rfl⟩
    exact hky hv

/-- Stability of two-variable Lebesgue points under multiplication by a function continuous at
`(x, y)`. -/
theorem IsProdLebesguePoint.continuousAt_mul {μG : Measure G} {U : ℕ → Set G}
    {φ f : G × G → ℂ} {x y : G} {l : ℂ}
    [IsTopologicalGroup G] [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U)
    (hφ_cont : ContinuousAt φ (x, y))
    (hφ_meas : ∀ᶠ k in atTop,
      AEStronglyMeasurable φ ((μG.prod μG).restrict ((x • U k) ×ˢ (y • U k))))
    (hl : IsProdLebesguePoint μG U f x y l) :
    IsProdLebesguePoint μG U (fun p ↦ φ p * f p) x y (φ (x, y) * l) := by
  have h_ball : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ p ∈ (x • U k) ×ˢ (y • U k), ‖φ p - φ (x, y)‖ ≤ ε := by
    intro ε hε
    have hmem : {p : G × G | ‖φ p - φ (x, y)‖ ≤ ε} ∈ 𝓝 (x, y) := by
      have hopen : Metric.ball (φ (x, y)) ε ∈ 𝓝 (φ (x, y)) := Metric.ball_mem_nhds _ hε
      refine Filter.mem_of_superset (hφ_cont.preimage_mem_nhds hopen) fun p hp ↦ ?_
      have hlt : dist (φ p) (φ (x, y)) < ε := Metric.mem_ball.mp hp
      rw [Set.mem_ofPred_eq, ← dist_eq_norm]
      exact hlt.le
    filter_upwards [eventually_prod_smul_subset_nhds hU hmem] with k hk p hp
    exact hk hp
  have h_int : ∀ᶠ k in atTop,
      IntegrableOn (fun p ↦ φ p * f p) ((x • U k) ×ˢ (y • U k)) (μG.prod μG) := by
    filter_upwards [hl.1, hφ_meas, h_ball 1 one_pos] with k hfk hφk hbk
    refine hfk.bdd_mul (c := 1 + ‖φ (x, y)‖) hφk ?_
    refine (ae_restrict_iff' (((hU.measurableSet k).const_smul x).prod
      ((hU.measurableSet k).const_smul y))).2 (ae_of_all _ fun p hp ↦ ?_)
    have hle := hbk p hp
    calc
      ‖φ p‖ = ‖(φ p - φ (x, y)) + φ (x, y)‖ := by ring_nf
      _ ≤ ‖φ p - φ (x, y)‖ + ‖φ (x, y)‖ := norm_add_le _ _
      _ ≤ 1 + ‖φ (x, y)‖ := by linarith
  refine ⟨h_int, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnorm_lim := hl.tendsto_norm_avg hU
  have hbound : ∀ᶠ k in atTop,
      (μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG) ≤ ‖l‖ + 1 := by
    have hmem : Set.Iic (‖l‖ + 1) ∈ 𝓝 ‖l‖ := Iic_mem_nhds (lt_add_one ‖l‖)
    exact hnorm_lim.eventually hmem
  set M : ℝ := ‖l‖ + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have h2_ev : ∀ᶠ k in atTop,
      ‖φ (x, y)‖ * ((μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) < ε / 2 := by
    have ht : Tendsto (fun k ↦ ‖φ (x, y)‖ * ((μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG))) atTop (𝓝 0) := by
      simpa using hl.2.const_mul ‖φ (x, y)‖
    exact ht.eventually (Iio_mem_nhds (half_pos hε))
  have h_all : ∀ᶠ k in atTop,
      dist ((μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), ‖φ p * f p - φ (x, y) * l‖ ∂(μG.prod μG)) 0 < ε := by
    filter_upwards [hl.1, h_int, h_ball δ hδ_pos, hbound, h2_ev] with k hfk hφfk hbk hMk h2k
    have hpos : 0 < μG.real (U k) ^ 2 := sq_pos_of_pos (hU.measureReal_pos k)
    have hfin : (μG.prod μG) ((x • U k) ×ˢ (y • U k)) ≠ ∞ :=
      measure_prod_smul_ne_top hU x y k
    have hS : MeasurableSet ((x • U k) ×ˢ (y • U k)) :=
      ((hU.measurableSet k).const_smul x).prod ((hU.measurableSet k).const_smul y)
    have hnonneg : 0 ≤ (μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k), ‖φ p * f p - φ (x, y) * l‖ ∂(μG.prod μG) :=
      mul_nonneg (inv_nonneg.mpr hpos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hint1 : IntegrableOn (fun p ↦ ‖φ p * f p - φ (x, y) * l‖)
        ((x • U k) ×ˢ (y • U k)) (μG.prod μG) :=
      (hφfk.sub (integrableOn_const hfin)).norm
    have hint2a : IntegrableOn (fun p ↦ δ * ‖f p‖) ((x • U k) ×ˢ (y • U k)) (μG.prod μG) :=
      hfk.norm.const_mul δ
    have hint2b : IntegrableOn (fun p ↦ ‖φ (x, y)‖ * ‖f p - l‖)
        ((x • U k) ×ˢ (y • U k)) (μG.prod μG) :=
      (hfk.sub (integrableOn_const hfin)).norm.const_mul ‖φ (x, y)‖
    have hint2 : IntegrableOn (fun p ↦ δ * ‖f p‖ + ‖φ (x, y)‖ * ‖f p - l‖)
        ((x • U k) ×ˢ (y • U k)) (μG.prod μG) :=
      hint2a.add hint2b
    have hle_int :
        ∫ p in (x • U k) ×ˢ (y • U k), ‖φ p * f p - φ (x, y) * l‖ ∂(μG.prod μG) ≤
          ∫ p in (x • U k) ×ˢ (y • U k), (δ * ‖f p‖ + ‖φ (x, y)‖ * ‖f p - l‖) ∂(μG.prod μG) := by
      refine setIntegral_mono_on hint1 hint2 hS fun p hp ↦ ?_
      have hsplit : φ p * f p - φ (x, y) * l =
          (φ p - φ (x, y)) * f p + φ (x, y) * (f p - l) := by ring
      rw [hsplit]
      calc
        ‖(φ p - φ (x, y)) * f p + φ (x, y) * (f p - l)‖
            ≤ ‖(φ p - φ (x, y)) * f p‖ + ‖φ (x, y) * (f p - l)‖ := norm_add_le _ _
        _ = ‖φ p - φ (x, y)‖ * ‖f p‖ + ‖φ (x, y)‖ * ‖f p - l‖ := by rw [norm_mul, norm_mul]
        _ ≤ δ * ‖f p‖ + ‖φ (x, y)‖ * ‖f p - l‖ := by
              gcongr
              exact hbk p hp
    have hsum :
        ∫ p in (x • U k) ×ˢ (y • U k), (δ * ‖f p‖ + ‖φ (x, y)‖ * ‖f p - l‖) ∂(μG.prod μG) =
          δ * ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG) +
          ‖φ (x, y)‖ * ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG) := by
      rw [integral_add hint2a hint2b, integral_const_mul, integral_const_mul]
    calc
      (μG.real (U k) ^ 2)⁻¹ *
          ∫ p in (x • U k) ×ˢ (y • U k), ‖φ p * f p - φ (x, y) * l‖ ∂(μG.prod μG)
          ≤ (μG.real (U k) ^ 2)⁻¹ *
            (δ * ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG) +
            ‖φ (x, y)‖ * ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) := by
              rw [← hsum]
              exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hpos.le)
      _ = δ * ((μG.real (U k) ^ 2)⁻¹ *
            ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG)) +
          ‖φ (x, y)‖ * ((μG.real (U k) ^ 2)⁻¹ *
            ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) := by ring
      _ ≤ δ * M + ‖φ (x, y)‖ * ((μG.real (U k) ^ 2)⁻¹ *
            ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) := by
              gcongr
      _ = ε / 2 + ‖φ (x, y)‖ * ((μG.real (U k) ^ 2)⁻¹ *
            ∫ p in (x • U k) ×ˢ (y • U k), ‖f p - l‖ ∂(μG.prod μG)) := by
              have hδM : δ * M = ε / 2 := by
                dsimp only [δ]
                field_simp [hM_pos.ne']
              rw [hδM]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact Filter.eventually_atTop.mp h_all

/-- Stability of two-variable Lebesgue points under multiplication by a continuous weight
`φ : G × G → ℂ`. -/
theorem IsProdLebesguePoint.continuous_mul {μG : Measure G} {U : ℕ → Set G}
    {φ f : G × G → ℂ} {x y : G} {l : ℂ}
    [IsTopologicalGroup G] [OpensMeasurableSpace (G × G)]
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U)
    (hφ : Continuous φ)
    (hl : IsProdLebesguePoint μG U f x y l) :
    IsProdLebesguePoint μG U (fun p ↦ φ p * f p) x y (φ (x, y) * l) :=
  hl.continuousAt_mul hU hφ.continuousAt
    (Eventually.of_forall fun _ ↦ hφ.aestronglyMeasurable)

/-- Neighborhood averages of `φ * f` converge to `φ (x, y) * l` at any two-variable Lebesgue
point of `f` when `φ` is continuous. -/
theorem tendsto_prodNeighborhoodAvg_continuous_mul {μG : Measure G} {U : ℕ → Set G}
    {φ f : G × G → ℂ} {x y : G} {l : ℂ}
    [IsTopologicalGroup G] [OpensMeasurableSpace (G × G)]
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U)
    (hφ : Continuous φ)
    (hl : IsProdLebesguePoint μG U f x y l) :
    Tendsto (prodNeighborhoodAvg μG U (fun p ↦ φ p * f p) x y) atTop (𝓝 (φ (x, y) * l)) :=
  (hl.continuous_mul hU hφ).tendsto_prodNeighborhoodAvg hU

/-- Multiplication by a continuous weight `φ` multiplies `prodRegularVal` by `φ (x, y)` at any
regular point. -/
theorem prodRegularVal_continuous_mul {μG : Measure G} {U : ℕ → Set G}
    {φ f : G × G → ℂ} {x y : G}
    [IsTopologicalGroup G] [OpensMeasurableSpace (G × G)]
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U)
    (hφ : Continuous φ)
    (hreg : IsProdRegularPoint μG U f x y) :
    prodRegularVal μG U (fun p ↦ φ p * f p) x y =
      φ (x, y) * prodRegularVal μG U f x y := by
  rcases hreg with ⟨l, hl⟩
  rw [(hl.continuous_mul hU hφ).prodRegularVal_eq hU, hl.prodRegularVal_eq hU]

/-- When `φ` is continuous and nonvanishing at `(x, y)`, `(x, y)` is a two-variable regular point
of `φ * f` if and only if it is a two-variable regular point of `f`. -/
theorem isProdRegularPoint_continuous_mul_iff {μG : Measure G} {U : ℕ → Set G}
    {φ f : G × G → ℂ} {x y : G}
    [IsTopologicalGroup G] [OpensMeasurableSpace (G × G)]
    [μG.IsMulLeftInvariant] [SigmaFinite μG] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U)
    (hφ : Continuous φ) (hφ_ne : φ (x, y) ≠ 0) :
    IsProdRegularPoint μG U (fun p ↦ φ p * f p) x y ↔
      IsProdRegularPoint μG U f x y := by
  constructor
  · rintro ⟨l, hl⟩
    have hinv_cont : ContinuousAt (fun p ↦ (φ p)⁻¹) (x, y) :=
      hφ.continuousAt.inv₀ hφ_ne
    have hinv_meas : ∀ᶠ k in atTop,
        AEStronglyMeasurable (fun p ↦ (φ p)⁻¹)
          ((μG.prod μG).restrict ((x • U k) ×ˢ (y • U k))) :=
      Eventually.of_forall fun _ ↦ hφ.measurable.inv.aestronglyMeasurable
    have hmul := hl.continuousAt_mul hU hinv_cont hinv_meas
    have hne_nhds : {p : G × G | φ p ≠ 0} ∈ 𝓝 (x, y) :=
      hφ.continuousAt.eventually_ne hφ_ne
    have hne_ev : ∀ᶠ k in atTop, ∀ p ∈ (x • U k) ×ˢ (y • U k), φ p ≠ 0 :=
      eventually_prod_smul_subset_nhds hU hne_nhds
    refine ⟨(φ (x, y))⁻¹ * l, ?_, ?_⟩
    · filter_upwards [hmul.1, hne_ev] with k hk hkne
      refine hk.congr_fun (fun p hp ↦ ?_)
        (((hU.measurableSet k).const_smul x).prod ((hU.measurableSet k).const_smul y))
      simp [inv_mul_cancel_left₀ (hkne p hp)]
    · refine hmul.2.congr' ?_
      filter_upwards [hne_ev] with k hkne
      congr 1
      refine setIntegral_congr_fun
        (((hU.measurableSet k).const_smul x).prod ((hU.measurableSet k).const_smul y))
        fun p hp ↦ ?_
      simp [inv_mul_cancel_left₀ (hkne p hp)]
  · rintro ⟨l, hl⟩
    exact ⟨φ (x, y) * l, hl.continuous_mul hU hφ⟩

/-- Plain-average stability under continuous weights: if the neighborhood averages of `f` converge
to `l` and the $L^1$-norm averages of `f` are eventually bounded, then the neighborhood averages
of `φ * f` converge to `φ (x, y) * l`. -/
theorem tendsto_prodNeighborhoodAvg_continuous_mul_of_bounded {μG : Measure G} {U : ℕ → Set G}
    {φ f : G × G → ℂ} {x y : G} {l : ℂ} {C : ℝ}
    [IsTopologicalGroup G] [OpensMeasurableSpace (G × G)] [MeasurableConstSMul G G]
    (hU : IsShrinkingMeasureBasis μG U)
    (hφ : Continuous φ)
    (h_int : ∀ᶠ k in atTop, IntegrableOn f ((x • U k) ×ˢ (y • U k)) (μG.prod μG))
    (h_avg : Tendsto (prodNeighborhoodAvg μG U f x y) atTop (𝓝 l))
    (h_bdd : ∀ᶠ k in atTop, (μG.real (U k) ^ 2)⁻¹ *
      ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG) ≤ C) :
    Tendsto (prodNeighborhoodAvg μG U (fun p ↦ φ p * f p) x y) atTop (𝓝 (φ (x, y) * l)) := by
  have h1 : Tendsto (fun k ↦ φ (x, y) * prodNeighborhoodAvg μG U f x y k)
      atTop (𝓝 (φ (x, y) * l)) := h_avg.const_mul (φ (x, y))
  have h2 : Tendsto (fun k ↦ prodNeighborhoodAvg μG U (fun p ↦ φ p * f p) x y k -
      φ (x, y) * prodNeighborhoodAvg μG U f x y k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := max C 0 + 1
    have hM_pos : 0 < M := by positivity
    set δ : ℝ := ε / M
    have hδ_pos : 0 < δ := by positivity
    have h_ball : ∀ᶠ k in atTop, ∀ p ∈ (x • U k) ×ˢ (y • U k), ‖φ p - φ (x, y)‖ ≤ δ / 2 := by
      have hmem : {p : G × G | ‖φ p - φ (x, y)‖ ≤ δ / 2} ∈ 𝓝 (x, y) := by
        have hopen : Metric.ball (φ (x, y)) (δ / 2) ∈ 𝓝 (φ (x, y)) :=
          Metric.ball_mem_nhds _ (half_pos hδ_pos)
        refine Filter.mem_of_superset (hφ.continuousAt.preimage_mem_nhds hopen) fun p hp ↦ ?_
        have hlt : dist (φ p) (φ (x, y)) < δ / 2 := Metric.mem_ball.mp hp
        rw [Set.mem_ofPred_eq, ← dist_eq_norm]
        exact hlt.le
      filter_upwards [eventually_prod_smul_subset_nhds hU hmem] with k hk p hp
      exact hk hp
    have h_all : ∀ᶠ k in atTop,
        dist (prodNeighborhoodAvg μG U (fun p ↦ φ p * f p) x y k -
          φ (x, y) * prodNeighborhoodAvg μG U f x y k) 0 < ε := by
      filter_upwards [h_int, h_bdd, h_ball] with k hfk hCk hbk
      have hpos : 0 < μG.real (U k) ^ 2 := sq_pos_of_pos (hU.measureReal_pos k)
      have hS : MeasurableSet ((x • U k) ×ˢ (y • U k)) :=
        ((hU.measurableSet k).const_smul x).prod ((hU.measurableSet k).const_smul y)
      have hφfk : IntegrableOn (fun p ↦ φ p * f p) ((x • U k) ×ˢ (y • U k)) (μG.prod μG) := by
        refine hfk.bdd_mul (c := δ / 2 + ‖φ (x, y)‖) hφ.aestronglyMeasurable ?_
        refine (ae_restrict_iff' hS).2 (ae_of_all _ fun p hp ↦ ?_)
        have hle := hbk p hp
        calc
          ‖φ p‖ = ‖(φ p - φ (x, y)) + φ (x, y)‖ := by ring_nf
          _ ≤ ‖φ p - φ (x, y)‖ + ‖φ (x, y)‖ := norm_add_le _ _
          _ ≤ δ / 2 + ‖φ (x, y)‖ := by linarith
      have hdiff : prodNeighborhoodAvg μG U (fun p ↦ φ p * f p) x y k -
          φ (x, y) * prodNeighborhoodAvg μG U f x y k =
          ((μG.real (U k) ^ 2 : ℝ) : ℂ)⁻¹ *
            ∫ p in (x • U k) ×ˢ (y • U k), (φ p - φ (x, y)) * f p ∂(μG.prod μG) := by
        rw [prodNeighborhoodAvg_def, prodNeighborhoodAvg_def]
        have hcm : φ (x, y) * (((μG.real (U k) ^ 2 : ℝ) : ℂ)⁻¹ *
            ∫ p in (x • U k) ×ˢ (y • U k), f p ∂(μG.prod μG)) =
            ((μG.real (U k) ^ 2 : ℝ) : ℂ)⁻¹ *
              ∫ p in (x • U k) ×ˢ (y • U k), φ (x, y) * f p ∂(μG.prod μG) := by
          rw [integral_const_mul]
          ring
        rw [hcm, ← mul_sub, ← integral_sub hφfk (hfk.const_mul (φ (x, y)))]
        congr 1
        refine setIntegral_congr_fun hS fun p _ ↦ by ring
      rw [dist_zero_right, hdiff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      have hint_sub : IntegrableOn (fun p ↦ ‖(φ p - φ (x, y)) * f p‖)
          ((x • U k) ×ˢ (y • U k)) (μG.prod μG) := by
        have h1' : IntegrableOn (fun p ↦ φ p * f p - φ (x, y) * f p)
            ((x • U k) ×ˢ (y • U k)) (μG.prod μG) :=
          hφfk.sub (hfk.const_mul (φ (x, y)))
        exact h1'.norm.congr (ae_of_all _ fun p ↦ by simp [sub_mul])
      have hle_int :
          ∫ p in (x • U k) ×ˢ (y • U k), ‖(φ p - φ (x, y)) * f p‖ ∂(μG.prod μG) ≤
            (δ / 2) * ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_sub (hfk.norm.const_mul (δ / 2)) hS fun p hp ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbk p hp) (norm_nonneg _)
      have hCM : C ≤ M := by
        dsimp only [M]
        linarith [le_max_left C (0 : ℝ)]
      calc
        (μG.real (U k) ^ 2)⁻¹ *
            ‖∫ p in (x • U k) ×ˢ (y • U k), (φ p - φ (x, y)) * f p ∂(μG.prod μG)‖
            ≤ (μG.real (U k) ^ 2)⁻¹ *
              ∫ p in (x • U k) ×ˢ (y • U k), ‖(φ p - φ (x, y)) * f p‖ ∂(μG.prod μG) :=
                mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                  (inv_nonneg.mpr hpos.le)
        _ ≤ (μG.real (U k) ^ 2)⁻¹ *
              ((δ / 2) * ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG)) :=
                mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hpos.le)
        _ = (δ / 2) * ((μG.real (U k) ^ 2)⁻¹ *
              ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG)) := by ring
        _ ≤ (δ / 2) * M := by
              have hleM : (μG.real (U k) ^ 2)⁻¹ *
                  ∫ p in (x • U k) ×ˢ (y • U k), ‖f p‖ ∂(μG.prod μG) ≤ M :=
                hCk.trans hCM
              exact mul_le_mul_of_nonneg_left hleM (half_pos hδ_pos).le
        _ = ε / 2 := by
              dsimp only [δ]
              field_simp [hM_pos.ne']
        _ < ε := half_lt_self hε
    exact Filter.eventually_atTop.mp h_all
  have hsum := h2.add h1
  simpa only [zero_add, sub_add_cancel] using hsum

end ProdLebesgueLimit

/-! ### Quotient Pushforward of Neighborhood Averages -/

section QuotientMeasurability

private lemma measurable_quotientMk {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] :
    Measurable (QuotientGroup.mk : G → G ⧸ H) :=
  QuotientGroup.continuous_mk.measurable

/-- For an open set `A ⊆ G`, its quotient image `QuotientGroup.mk '' A` is Borel measurable. -/
theorem measurableSet_quotientMk_image_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] {A : Set G} (hA : IsOpen A) :
    MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' A) :=
  (QuotientGroup.isOpenMap_coe _ hA).measurableSet

/-- If `QuotientGroup.mk` is measure-preserving from `μG.restrict D` to `μQ` and injective on `D`,
then for any subset `A ⊆ D` with measurable quotient image, `μQ (mk '' A) = μG A`. -/
theorem measure_quotientMk_image_eq {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {μG : Measure G} {μQ : Measure (G ⧸ H)} {D A : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hAD : A ⊆ D)
    (hImg : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' A)) :
    μQ ((QuotientGroup.mk : G → G ⧸ H) '' A) = μG A := by
  have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' A) ∩ D = A := by
    ext g
    constructor
    · rintro ⟨⟨a, ha, hga⟩, hgD⟩
      have hEq : a = g := hinj (hAD ha) hgD hga
      exact hEq ▸ ha
    · intro hg
      exact ⟨⟨g, hg, rfl⟩, hAD hg⟩
  calc
    μQ ((QuotientGroup.mk : G → G ⧸ H) '' A)
        = (μG.restrict D) ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
            ((QuotientGroup.mk : G → G ⧸ H) '' A)) := by
          rw [← hmp.measure_preimage hImg.nullMeasurableSet]
    _ = μG ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' A) ∩ D) := by
          rw [Measure.restrict_apply (measurable_quotientMk hImg)]
    _ = μG A := by rw [hpre]

/-- Pushing forward a shrinking measure basis `U` contained in a fundamental domain `D` yields a
shrinking measure basis on the quotient group `G ⧸ H`. -/
theorem isShrinkingMeasureBasis_quotientMk_image {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {μG : Measure G} {μQ : Measure (G ⧸ H)} {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D)
    (hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k))
    (hU : IsShrinkingMeasureBasis μG U) :
    IsShrinkingMeasureBasis μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) := by
  refine ⟨hUImg, ?_, ?_, ?_⟩
  · intro k
    rw [measure_quotientMk_image_eq hmp hinj (hUD k) (hUImg k)]
    exact hU.measure_pos k
  · intro k
    rw [measure_quotientMk_image_eq hmp hinj (hUD k) (hUImg k)]
    exact hU.measure_ne_top k
  · intro V hV
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' V ∈ 𝓝 (1 : G) :=
      QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hV)
    filter_upwards [hU.eventually_subset hpre] with k hk
    exact Set.image_subset_iff.mpr hk

end QuotientMeasurability

section QuotientPushforward

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [H.Normal]
  [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- Under a fundamental domain `D` where `QuotientGroup.mk` is injective and measure-preserving
from `μG.restrict D` to `μQ`, left-translated subsets `x • A` (for `A ⊆ D` with measurable image)
push forward under `QuotientGroup.mk` to `μQ.restrict (mk x • (mk '' A))`. -/
theorem measurePreserving_quotientMk_restrict_smul {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [μQ.IsMulLeftInvariant]
    {D A : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hAD : A ⊆ D)
    (hImg : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' A)) (x : G) :
    MeasurePreserving (QuotientGroup.mk : G → G ⧸ H)
      (μG.restrict (x • A))
      (μQ.restrict ((QuotientGroup.mk x : G ⧸ H) •
        ((QuotientGroup.mk : G → G ⧸ H) '' A))) := by
  refine ⟨measurable_quotientMk, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_quotientMk hs,
    Measure.restrict_apply (measurable_quotientMk hs),
    Measure.restrict_apply hs]
  have h1 : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' s ∩ (x • A) =
      x • ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
        (((QuotientGroup.mk x : G ⧸ H)⁻¹ • s)) ∩ A) := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨hg, a, ha, rfl⟩
      refine ⟨a, ⟨?_, ha⟩, rfl⟩
      refine ⟨QuotientGroup.mk (x * a), hg, ?_⟩
      change (QuotientGroup.mk x : G ⧸ H)⁻¹ * (QuotientGroup.mk x * QuotientGroup.mk a) = _
      simp
    · rintro ⟨a, ⟨⟨q, hq, hqa⟩, ha⟩, rfl⟩
      refine ⟨?_, a, ha, rfl⟩
      have hq' : q = QuotientGroup.mk (x * a) := by
        have : (QuotientGroup.mk x : G ⧸ H) *
            ((QuotientGroup.mk x : G ⧸ H)⁻¹ * q) =
            (QuotientGroup.mk x : G ⧸ H) * QuotientGroup.mk a :=
          congrArg ((QuotientGroup.mk x : G ⧸ H) * ·) hqa
        simpa [← QuotientGroup.mk_mul] using this
      exact hq' ▸ hq
  have h2 : s ∩ ((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' A)) =
      (QuotientGroup.mk x : G ⧸ H) •
        ((((QuotientGroup.mk x : G ⧸ H)⁻¹ • s)) ∩
          ((QuotientGroup.mk : G → G ⧸ H) '' A)) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_smul_set]
    constructor
    · rintro ⟨hq, q', hq', rfl⟩
      exact ⟨q', ⟨⟨(QuotientGroup.mk x : G ⧸ H) • q', hq, by simp⟩, hq'⟩, rfl⟩
    · rintro ⟨q', ⟨⟨r, hr, hrq⟩, hq'⟩, rfl⟩
      refine ⟨?_, q', hq', rfl⟩
      have : r = (QuotientGroup.mk x : G ⧸ H) • q' := by
        simp [← hrq]
      exact this ▸ hr
  rw [h1, h2, measure_smul, measure_smul]
  set t : Set (G ⧸ H) := (QuotientGroup.mk x : G ⧸ H)⁻¹ • s
  have ht : MeasurableSet t := hs.const_smul (QuotientGroup.mk x)⁻¹
  have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      (t ∩ ((QuotientGroup.mk : G → G ⧸ H) '' A)) ∩ D =
      (QuotientGroup.mk : G → G ⧸ H) ⁻¹' t ∩ A := by
    ext g
    constructor
    · rintro ⟨⟨hg, ⟨a, ha, hga⟩⟩, hgD⟩
      have hEq : a = g := hinj (hAD ha) hgD hga
      exact ⟨hg, hEq ▸ ha⟩
    · rintro ⟨hg, hgA⟩
      exact ⟨⟨hg, ⟨g, hgA, rfl⟩⟩, hAD hgA⟩
  calc
    μG ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' t ∩ A)
        = μG ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
            (t ∩ ((QuotientGroup.mk : G → G ⧸ H) '' A)) ∩ D) := by rw [hpre]
    _ = (μG.restrict D) ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          (t ∩ ((QuotientGroup.mk : G → G ⧸ H) '' A))) := by
          rw [Measure.restrict_apply (measurable_quotientMk (ht.inter hImg))]
    _ = μQ (t ∩ ((QuotientGroup.mk : G → G ⧸ H) '' A)) := by
          rw [hmp.measure_preimage (ht.inter hImg).nullMeasurableSet]

private lemma measurePreserving_prodMap_quotientMk_restrict_smul {μG : Measure G}
    {μQ : Measure (G ⧸ H)} [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D A : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hAD : A ⊆ D)
    (hImg : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' A)) (x y : G) :
    MeasurePreserving (Prod.map (QuotientGroup.mk : G → G ⧸ H) QuotientGroup.mk)
      ((μG.prod μG).restrict ((x • A) ×ˢ (y • A)))
      ((μQ.prod μQ).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' A)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' A)))) := by
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  exact (measurePreserving_quotientMk_restrict_smul hmp hinj hAD hImg x).prod
    (measurePreserving_quotientMk_restrict_smul hmp hinj hAD hImg y)

/-- Exact integral pushforward on product neighborhoods under
`QuotientGroup.mk × QuotientGroup.mk`. -/
theorem setIntegral_prod_comp_quotientMk {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D)
    (hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (x y : G) (k : ℕ)
    (hu : AEStronglyMeasurable u
      ((μQ.prod μQ).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k))))) :
    ∫ p in (x • U k) ×ˢ (y • U k), u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) ∂(μG.prod μG) =
      ∫ q in ((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
        ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)),
        u q ∂(μQ.prod μQ) := by
  have hmp_prod :=
    measurePreserving_prodMap_quotientMk_restrict_smul hmp hinj (hUD k) (hUImg k) x y
  rw [← hmp_prod.map_eq] at hu ⊢
  exact (integral_map hmp_prod.measurable.aemeasurable hu).symm

private lemma measurableEmbedding_quotientMk_subtype_smul
    {D A : Set G} (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hAD : A ⊆ D) (hA : IsOpen A) (x : G) :
    MeasurableEmbedding (fun g : ↑(x • A) ↦ (QuotientGroup.mk g.1 : G ⧸ H)) := by
  have hopen : IsOpen (x • A) := hA.smul x
  have hcont : Continuous (fun g : ↑(x • A) ↦ (QuotientGroup.mk g.1 : G ⧸ H)) :=
    QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hinj' : Function.Injective (fun g : ↑(x • A) ↦ (QuotientGroup.mk g.1 : G ⧸ H)) := by
    rintro ⟨g₁, a₁, ha₁, rfl⟩ ⟨g₂, a₂, ha₂, rfl⟩ hEq
    have hq : (QuotientGroup.mk a₁ : G ⧸ H) = QuotientGroup.mk a₂ := by
      have : (QuotientGroup.mk x : G ⧸ H)⁻¹ * (QuotientGroup.mk x * QuotientGroup.mk a₁) =
          (QuotientGroup.mk x : G ⧸ H)⁻¹ * (QuotientGroup.mk x * QuotientGroup.mk a₂) :=
        congrArg ((QuotientGroup.mk x : G ⧸ H)⁻¹ * ·) (by simpa [QuotientGroup.mk_mul] using hEq)
      simpa using this
    exact Subtype.ext (congrArg (x • ·) (hinj (hAD ha₁) (hAD ha₂) hq))
  have hisOpen : IsOpenMap (fun g : ↑(x • A) ↦ (QuotientGroup.mk g.1 : G ⧸ H)) := by
    intro s hs
    have : (fun g : ↑(x • A) ↦ (QuotientGroup.mk g.1 : G ⧸ H)) '' s =
        (QuotientGroup.mk : G → G ⧸ H) '' (Subtype.val '' s) := by
      ext q
      simp
    rw [this]
    exact QuotientGroup.isOpenMap_coe _ (hopen.isOpenMap_subtype_val _ hs)
  exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj'
    hisOpen).measurableEmbedding

private lemma measurableEmbedding_prodMap_quotientMk_subtype_smul
    {D A : Set G} (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hAD : A ⊆ D) (hA : IsOpen A) (x y : G) :
    MeasurableEmbedding
      (fun p : ↑((x • A) ×ˢ (y • A)) ↦
        ((QuotientGroup.mk p.1.1 : G ⧸ H), (QuotientGroup.mk p.1.2 : G ⧸ H))) :=
  ((measurableEmbedding_quotientMk_subtype_smul hinj hAD hA x).prodMap
    (measurableEmbedding_quotientMk_subtype_smul hinj hAD hA y)).comp
      (MeasurableEquiv.Set.prod (x • A) (y • A)).measurableEmbedding

private lemma map_prodMap_quotientMk_comap_subtype {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D A : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hAD : A ⊆ D) (hA : IsOpen A) (x y : G) :
    Measure.map
      (fun p : ↑((x • A) ×ˢ (y • A)) ↦
        ((QuotientGroup.mk p.1.1 : G ⧸ H), (QuotientGroup.mk p.1.2 : G ⧸ H)))
      (Measure.comap Subtype.val (μG.prod μG)) =
      (μQ.prod μQ).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' A)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' A))) := by
  have hS : MeasurableSet ((x • A) ×ˢ (y • A)) :=
    (hA.smul x).measurableSet.prod (hA.smul y).measurableSet
  have hmp_prod := measurePreserving_prodMap_quotientMk_restrict_smul hmp hinj hAD
    (measurableSet_quotientMk_image_of_isOpen hA) x y
  have hcomp : (fun p : ↑((x • A) ×ˢ (y • A)) ↦
      ((QuotientGroup.mk p.1.1 : G ⧸ H), (QuotientGroup.mk p.1.2 : G ⧸ H))) =
      (Prod.map (QuotientGroup.mk : G → G ⧸ H) QuotientGroup.mk) ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map hmp_prod.measurable measurable_subtype_coe,
    map_comap_subtype_coe hS, hmp_prod.map_eq]

/-- Exact integral pushforward on open product neighborhoods under
`QuotientGroup.mk × QuotientGroup.mk` without requiring `AEStronglyMeasurable u`. -/
theorem setIntegral_prod_comp_quotientMk_of_isOpen {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (x y : G) (k : ℕ) :
    ∫ p in (x • U k) ×ˢ (y • U k), u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) ∂(μG.prod μG) =
      ∫ q in ((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
        ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)),
        u q ∂(μQ.prod μQ) := by
  have hS : MeasurableSet ((x • U k) ×ˢ (y • U k)) :=
    ((hUopen k).smul x).measurableSet.prod ((hUopen k).smul y).measurableSet
  have hemb := measurableEmbedding_prodMap_quotientMk_subtype_smul hinj (hUD k) (hUopen k) x y
  have hmap := map_prodMap_quotientMk_comap_subtype hmp hinj (hUD k) (hUopen k) x y
  rw [← hmap, hemb.integral_map u]
  exact (integral_subtype_comap hS
    (fun p : G × G ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2))).symm

/-- Product neighborhood averages of a quotient-invariant kernel `u ∘ (mk × mk)` on `G × G` equal
the product neighborhood averages of `u` on `(G ⧸ H) × (G ⧸ H)`. -/
theorem prodNeighborhoodAvg_comp_quotientMk_eq {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D)
    (hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k))
    (u : (G ⧸ H) × (G ⧸ H) → ℂ) (x y : G) (k : ℕ)
    (hu : AEStronglyMeasurable u
      ((μQ.prod μQ).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k))))) :
    prodNeighborhoodAvg μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y k =
      prodNeighborhoodAvg μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) k := by
  rw [prodNeighborhoodAvg_def, prodNeighborhoodAvg_def]
  have hmeas : μQ.real ((QuotientGroup.mk : G → G ⧸ H) '' U k) = μG.real (U k) := by
    rw [measureReal_def, measureReal_def,
      measure_quotientMk_image_eq hmp hinj (hUD k) (hUImg k)]
  rw [hmeas, setIntegral_prod_comp_quotientMk hmp hinj hUD hUImg u x y k hu]

/-- Equivalence of two-variable Lebesgue points for `u ∘ (mk × mk)` on `G × G` and `u` on
`(G ⧸ H) × (G ⧸ H)`. -/
theorem isProdLebesguePoint_comp_quotientMk_iff {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D)
    (hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k))
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G} {l : ℂ}
    (hu : ∀ᶠ k in atTop, AEStronglyMeasurable u
      ((μQ.prod μQ).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k))))) :
    IsProdLebesguePoint μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y l ↔
      IsProdLebesguePoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) l := by
  have hmeas_eq : ∀ k, μQ.real ((QuotientGroup.mk : G → G ⧸ H) '' U k) = μG.real (U k) := by
    intro k
    rw [measureReal_def, measureReal_def,
      measure_quotientMk_image_eq hmp hinj (hUD k) (hUImg k)]
  have hint_iff :
      (∀ᶠ k in atTop, IntegrableOn (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2))
        ((x • U k) ×ˢ (y • U k)) (μG.prod μG)) ↔
      (∀ᶠ k in atTop, IntegrableOn u
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)))
        (μQ.prod μQ)) := by
    refine Filter.eventually_congr ?_
    filter_upwards [hu] with k huk
    exact (measurePreserving_prodMap_quotientMk_restrict_smul hmp hinj (hUD k) (hUImg k) x
      y).integrable_comp huk
  have hlim_eq :
      (fun k ↦ (μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k),
          ‖u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) - l‖ ∂(μG.prod μG)) =ᶠ[atTop]
      (fun k ↦ (μQ.real ((QuotientGroup.mk : G → G ⧸ H) '' U k) ^ 2)⁻¹ *
        ∫ q in ((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
          ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)),
          ‖u q - l‖ ∂(μQ.prod μQ)) := by
    filter_upwards [hu] with k huk
    rw [hmeas_eq k]
    congr 1
    exact setIntegral_prod_comp_quotientMk hmp hinj hUD hUImg (fun q ↦ ‖u q - l‖) x y k
      (huk.sub aestronglyMeasurable_const).norm
  rw [isProdLebesguePoint_iff, isProdLebesguePoint_iff, hint_iff,
    Filter.tendsto_congr' hlim_eq]

/-- Equivalence of two-variable Lebesgue points for `u ∘ (mk × mk)` on `G × G` and `u` on
`(G ⧸ H) × (G ⧸ H)` when each `U k` is open, without requiring `AEStronglyMeasurable u`. -/
theorem isProdLebesguePoint_comp_quotientMk_iff_of_isOpen {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G} {l : ℂ} :
    IsProdLebesguePoint μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y l ↔
      IsProdLebesguePoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) l := by
  have hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k) := fun k ↦
    measurableSet_quotientMk_image_of_isOpen (hUopen k)
  have hmeas_eq : ∀ k, μQ.real ((QuotientGroup.mk : G → G ⧸ H) '' U k) = μG.real (U k) := by
    intro k
    rw [measureReal_def, measureReal_def,
      measure_quotientMk_image_eq hmp hinj (hUD k) (hUImg k)]
  have hint_iff : ∀ k,
      IntegrableOn (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2))
        ((x • U k) ×ˢ (y • U k)) (μG.prod μG) ↔
      IntegrableOn u
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)))
        (μQ.prod μQ) := by
    intro k
    have hS : MeasurableSet ((x • U k) ×ˢ (y • U k)) :=
      ((hUopen k).smul x).measurableSet.prod ((hUopen k).smul y).measurableSet
    have hemb := measurableEmbedding_prodMap_quotientMk_subtype_smul hinj (hUD k) (hUopen k) x y
    have hmap := map_prodMap_quotientMk_comap_subtype hmp hinj (hUD k) (hUopen k) x y
    calc
      IntegrableOn (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2))
          ((x • U k) ×ˢ (y • U k)) (μG.prod μG)
          ↔ Integrable (fun p : ↑((x • U k) ×ˢ (y • U k)) ↦
              u (QuotientGroup.mk p.1.1, QuotientGroup.mk p.1.2))
              (Measure.comap Subtype.val (μG.prod μG)) := by
            rw [IntegrableOn, ← map_comap_subtype_coe hS]
            exact (MeasurableEmbedding.subtype_coe hS).integrable_map_iff
      _ ↔ Integrable u
            (Measure.map
              (fun p : ↑((x • U k) ×ˢ (y • U k)) ↦
                ((QuotientGroup.mk p.1.1 : G ⧸ H), (QuotientGroup.mk p.1.2 : G ⧸ H)))
              (Measure.comap Subtype.val (μG.prod μG))) :=
            hemb.integrable_map_iff.symm
      _ ↔ IntegrableOn u
            (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
             ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)))
            (μQ.prod μQ) := by rw [hmap]; rfl
  have hlim_eq :
      (fun k ↦ (μG.real (U k) ^ 2)⁻¹ *
        ∫ p in (x • U k) ×ˢ (y • U k),
          ‖u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) - l‖ ∂(μG.prod μG)) =
      (fun k ↦ (μQ.real ((QuotientGroup.mk : G → G ⧸ H) '' U k) ^ 2)⁻¹ *
        ∫ q in ((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
          ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)),
          ‖u q - l‖ ∂(μQ.prod μQ)) := by
    funext k
    rw [hmeas_eq k,
      setIntegral_prod_comp_quotientMk_of_isOpen hmp hinj hUD hUopen (fun q ↦ ‖u q - l‖) x y k]
  rw [isProdLebesguePoint_iff, isProdLebesguePoint_iff, hlim_eq]
  simp only [hint_iff]

/-- Equivalence of two-variable regular points for `u ∘ (mk × mk)` on `G × G` and `u` on
`(G ⧸ H) × (G ⧸ H)`. -/
theorem isProdRegularPoint_comp_quotientMk_iff {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D)
    (hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k))
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G}
    (hu : ∀ᶠ k in atTop, AEStronglyMeasurable u
      ((μQ.prod μQ).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k))))) :
    IsProdRegularPoint μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y ↔
      IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  simp only [isProdRegularPoint_iff]
  exact exists_congr fun l ↦
    isProdLebesguePoint_comp_quotientMk_iff hmp hinj hUD hUImg hu

/-- Exact equality of regularized values `prodRegularVal` for `u ∘ (mk × mk)` on `G × G` and `u`
on `(G ⧸ H) × (G ⧸ H)`. -/
theorem prodRegularVal_comp_quotientMk_eq {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D)
    (hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k))
    (hU : IsShrinkingMeasureBasis μG U)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G}
    (hu : ∀ᶠ k in atTop, AEStronglyMeasurable u
      ((μQ.prod μQ).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
         ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k))))) :
    prodRegularVal μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y =
      prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  by_cases hreg : IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
      (QuotientGroup.mk x) (QuotientGroup.mk y)
  · rcases hreg with ⟨l, hl⟩
    have hlG : IsProdLebesguePoint μG U
        (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y l :=
      (isProdLebesguePoint_comp_quotientMk_iff hmp hinj hUD hUImg hu).2 hl
    have hUQ := isShrinkingMeasureBasis_quotientMk_image hmp hinj hUD hUImg hU
    rw [hlG.prodRegularVal_eq hU, hl.prodRegularVal_eq hUQ]
  · have hnotG : ¬ IsProdRegularPoint μG U
        (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y :=
      fun h ↦ hreg
        ((isProdRegularPoint_comp_quotientMk_iff hmp hinj hUD hUImg hu).1 h)
    rw [prodRegularVal_of_not_isProdRegularPoint hnotG,
      prodRegularVal_of_not_isProdRegularPoint hreg]

/-- Product neighborhood averages of `u ∘ (mk × mk)` on `G × G` equal those of `u` on
`(G ⧸ H) × (G ⧸ H)` when each `U k` is open, without requiring `AEStronglyMeasurable u`. -/
theorem prodNeighborhoodAvg_comp_quotientMk_eq_of_isOpen {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (u : (G ⧸ H) × (G ⧸ H) → ℂ) (x y : G) (k : ℕ) :
    prodNeighborhoodAvg μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y k =
      prodNeighborhoodAvg μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) k := by
  rw [prodNeighborhoodAvg_def, prodNeighborhoodAvg_def]
  have hmeas : μQ.real ((QuotientGroup.mk : G → G ⧸ H) '' U k) = μG.real (U k) := by
    rw [measureReal_def, measureReal_def,
      measure_quotientMk_image_eq hmp hinj (hUD k)
        (measurableSet_quotientMk_image_of_isOpen (hUopen k))]
  rw [hmeas, setIntegral_prod_comp_quotientMk_of_isOpen hmp hinj hUD hUopen u x y k]

/-- Equivalence of two-variable regular points for `u ∘ (mk × mk)` on `G × G` and `u` on
`(G ⧸ H) × (G ⧸ H)` when each `U k` is open. -/
theorem isProdRegularPoint_comp_quotientMk_iff_of_isOpen {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G} :
    IsProdRegularPoint μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y ↔
      IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  simp only [isProdRegularPoint_iff]
  exact exists_congr fun l ↦
    isProdLebesguePoint_comp_quotientMk_iff_of_isOpen hmp hinj hUD hUopen

/-- Exact equality of regularized values `prodRegularVal` for `u ∘ (mk × mk)` on `G × G` and `u`
on `(G ⧸ H) × (G ⧸ H)` when each `U k` is open. -/
theorem prodRegularVal_comp_quotientMk_eq_of_isOpen {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (hU : IsShrinkingMeasureBasis μG U)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G} :
    prodRegularVal μG U (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y =
      prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  have hUImg : ∀ k, MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U k) := fun k ↦
    measurableSet_quotientMk_image_of_isOpen (hUopen k)
  by_cases hreg : IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
      (QuotientGroup.mk x) (QuotientGroup.mk y)
  · rcases hreg with ⟨l, hl⟩
    have hlG : IsProdLebesguePoint μG U
        (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y l :=
      (isProdLebesguePoint_comp_quotientMk_iff_of_isOpen hmp hinj hUD hUopen).2 hl
    have hUQ := isShrinkingMeasureBasis_quotientMk_image hmp hinj hUD hUImg hU
    rw [hlG.prodRegularVal_eq hU, hl.prodRegularVal_eq hUQ]
  · have hnotG : ¬ IsProdRegularPoint μG U
        (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y :=
      fun h ↦ hreg
        ((isProdRegularPoint_comp_quotientMk_iff_of_isOpen hmp hinj hUD hUopen).1 h)
    rw [prodRegularVal_of_not_isProdRegularPoint hnotG,
      prodRegularVal_of_not_isProdRegularPoint hreg]

end QuotientPushforward

/-! ### Locally Negligible Sets and Null-Set Pullback under $\pi \times \pi$ -/

section LocallyNull

/-- In a second countable topological space, a locally negligible set is globally negligible. -/
theorem measure_eq_zero_of_locally_null {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hloc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ μ (s ∩ V) = 0) :
    μ s = 0 := by
  choose V hVopen hxV hVnull using hloc
  obtain ⟨T, hTcount, hTunion⟩ :=
    TopologicalSpace.isOpen_iUnion_countable V hVopen
  have hcover : s ⊆ ⋃ x ∈ T, (s ∩ V x) := by
    intro y hy
    have hyU : y ∈ ⋃ x : X, V x := Set.mem_iUnion.mpr ⟨y, hxV y⟩
    rw [← hTunion] at hyU
    rcases Set.mem_iUnion₂.mp hyU with ⟨x, hxT, hyVx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxT, hy, hyVx⟩
  exact measure_mono_null hcover ((measure_biUnion_null_iff hTcount).2 fun x _ ↦ hVnull x)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [H.Normal]
  [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- If `QuotientGroup.mk` is measure-preserving from `μG.restrict D` to `μQ` where `D` has
nonempty interior, and `G` is second countable with left-invariant measures `μG` and `μQ`, then
`QuotientGroup.mk` is quasi-measure-preserving from `μG` to `μQ`. -/
theorem quasiMeasurePreserving_quotientMk_of_measurePreserving_restrict
    {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [μQ.IsMulLeftInvariant]
    {D : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hD_int : (interior D).Nonempty) :
    QuasiMeasurePreserving (QuotientGroup.mk : G → G ⧸ H) μG μQ := by
  refine ⟨measurable_quotientMk.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply measurable_quotientMk hs]
  rcases hD_int with ⟨d₀, hd₀⟩
  refine measure_eq_zero_of_locally_null fun x ↦ ?_
  refine ⟨(x * d₀⁻¹) • interior D, isOpen_interior.smul (x * d₀⁻¹), ?_, ?_⟩
  · refine ⟨d₀, hd₀, ?_⟩
    simp [smul_eq_mul]
  · have hsub : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' s ∩ ((x * d₀⁻¹) • interior D) ⊆
        (x * d₀⁻¹) • ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          (((QuotientGroup.mk (x * d₀⁻¹) : G ⧸ H)⁻¹ • s)) ∩ D) := by
      rintro g ⟨hg, d, hd, rfl⟩
      refine ⟨d, ⟨?_, interior_subset hd⟩, rfl⟩
      refine ⟨QuotientGroup.mk ((x * d₀⁻¹) * d), hg, ?_⟩
      change (QuotientGroup.mk (x * d₀⁻¹) : G ⧸ H)⁻¹ *
        (QuotientGroup.mk (x * d₀⁻¹) * QuotientGroup.mk d) = _
      simp [mul_assoc]
    refine measure_mono_null hsub ?_
    rw [measure_smul]
    set t : Set (G ⧸ H) := (QuotientGroup.mk (x * d₀⁻¹) : G ⧸ H)⁻¹ • s
    have ht : MeasurableSet t := hs.const_smul (QuotientGroup.mk (x * d₀⁻¹))⁻¹
    rw [← Measure.restrict_apply (measurable_quotientMk ht),
      hmp.measure_preimage ht.nullMeasurableSet]
    exact measure_smul_null hs0 _

/-- The product quotient map `Prod.map QuotientGroup.mk QuotientGroup.mk` is
quasi-measure-preserving from `μG.prod μG` to `μQ.prod μQ`. -/
theorem quasiMeasurePreserving_prodMap_quotientMk
    {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hD_int : (interior D).Nonempty) :
    QuasiMeasurePreserving (Prod.map (QuotientGroup.mk : G → G ⧸ H) QuotientGroup.mk)
      (μG.prod μG) (μQ.prod μQ) :=
  let hqmp := quasiMeasurePreserving_quotientMk_of_measurePreserving_restrict hmp hD_int
  hqmp.prodMap hqmp

/-- Preimage of a `(μQ.prod μQ)`-null set under `Prod.map QuotientGroup.mk QuotientGroup.mk` is
`(μG.prod μG)`-null. -/
theorem measure_preimage_prodMap_quotientMk_eq_zero
    {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hD_int : (interior D).Nonempty)
    {s : Set ((G ⧸ H) × (G ⧸ H))} (hs : (μQ.prod μQ) s = 0) :
    (μG.prod μG) ((Prod.map (QuotientGroup.mk : G → G ⧸ H) QuotientGroup.mk) ⁻¹' s) = 0 :=
  (quasiMeasurePreserving_prodMap_quotientMk hmp hD_int).preimage_null hs

/-- Pullback of almost-everywhere properties along `Prod.map QuotientGroup.mk QuotientGroup.mk`. -/
theorem ae_comp_prodMap_quotientMk
    {μG : Measure G} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G}
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hD_int : (interior D).Nonempty)
    {P : (G ⧸ H) × (G ⧸ H) → Prop} (hP : ∀ᵐ q ∂(μQ.prod μQ), P q) :
    ∀ᵐ p ∂(μG.prod μG), P (QuotientGroup.mk p.1, QuotientGroup.mk p.2) :=
  (quasiMeasurePreserving_prodMap_quotientMk hmp hD_int).ae hP

end LocallyNull

/-! ### Concrete Non-Vacuity Witness on `Multiplicative ℝ` -/

section Witness

/-- Borel measurable structure on `Multiplicative ℝ`, transferred from `ℝ`. -/
local instance instMeasurableSpaceMultiplicativeReal : MeasurableSpace (Multiplicative ℝ) :=
  borel (Multiplicative ℝ)

/-- Borel space witness for `Multiplicative ℝ`. -/
local instance instBorelSpaceMultiplicativeReal : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩

/-- Canonical Haar measure on `Multiplicative ℝ`, obtained by pushing forward Lebesgue measure on
`ℝ` along `Multiplicative.ofAdd`. -/
noncomputable def multiplicativeRealMeasure : Measure (Multiplicative ℝ) :=
  Measure.map Multiplicative.ofAdd (volume : Measure ℝ)

theorem multiplicativeRealMeasure_def :
    multiplicativeRealMeasure = Measure.map Multiplicative.ofAdd (volume : Measure ℝ) :=
  rfl

@[simp, grind =]
theorem multiplicativeRealMeasure_apply (s : Set (Multiplicative ℝ)) (hs : MeasurableSet s) :
    multiplicativeRealMeasure s = volume (Multiplicative.ofAdd ⁻¹' s) := by
  rw [multiplicativeRealMeasure_def, Measure.map_apply continuous_ofAdd.measurable hs]

private def ofAddMeasurableEquiv : ℝ ≃ᵐ Multiplicative ℝ where
  toEquiv := Multiplicative.ofAdd
  measurable_toFun := continuous_ofAdd.measurable
  measurable_invFun := continuous_toAdd.measurable

private lemma isMulLeftInvariant_multiplicativeRealMeasure :
    multiplicativeRealMeasure.IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  rw [multiplicativeRealMeasure_def, Measure.map_map (continuous_const_mul g).measurable
    continuous_ofAdd.measurable]
  have hcomp : ((fun x ↦ g * x) ∘ Multiplicative.ofAdd) =
      Multiplicative.ofAdd ∘ (fun x : ℝ ↦ Multiplicative.toAdd g + x) := by
    ext x
    simp [ofAdd_add]
  rw [hcomp, ← Measure.map_map continuous_ofAdd.measurable (continuous_const_add _).measurable,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]

private lemma sigmaFinite_multiplicativeRealMeasure :
    SigmaFinite multiplicativeRealMeasure := by
  rw [multiplicativeRealMeasure_def]
  exact ofAddMeasurableEquiv.sigmaFinite_map

/-- Shrinking symmetric open intervals around `1` in `Multiplicative ℝ`. -/
noncomputable def multiplicativeRealBasis (k : ℕ) : Set (Multiplicative ℝ) :=
  Multiplicative.ofAdd '' Set.Ioo (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1))

theorem multiplicativeRealBasis_def (k : ℕ) :
    multiplicativeRealBasis k =
      Multiplicative.ofAdd '' Set.Ioo (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1)) :=
  rfl

@[simp, grind =]
theorem mem_multiplicativeRealBasis_iff {k : ℕ} {x : Multiplicative ℝ} :
    x ∈ multiplicativeRealBasis k ↔
      Multiplicative.toAdd x ∈ Set.Ioo (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1)) := by
  rw [multiplicativeRealBasis_def]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · intro hx
    exact ⟨Multiplicative.toAdd x, hx, by simp⟩

/-- Concrete witness of `IsShrinkingMeasureBasis` on `Multiplicative ℝ`. -/
theorem isShrinkingMeasureBasis_multiplicativeReal :
    IsShrinkingMeasureBasis multiplicativeRealMeasure multiplicativeRealBasis := by
  have hopen : ∀ k, IsOpen (multiplicativeRealBasis k) := fun k ↦
    isOpenMap_ofAdd _ isOpen_Ioo
  have hmeas_eq : ∀ k, multiplicativeRealMeasure (multiplicativeRealBasis k) =
      ENNReal.ofReal (2 / ((k : ℝ) + 1)) := by
    intro k
    rw [multiplicativeRealMeasure_def,
      Measure.map_apply continuous_ofAdd.measurable (hopen k).measurableSet,
      multiplicativeRealBasis_def,
      Set.preimage_image_eq _ Multiplicative.ofAdd.injective,
      Real.volume_Ioo]
    congr 1
    ring
  refine ⟨fun k ↦ (hopen k).measurableSet, ?_, ?_, ?_⟩
  · intro k
    rw [hmeas_eq k, ENNReal.ofReal_pos]
    positivity
  · intro k
    rw [hmeas_eq k]
    exact ENNReal.ofReal_ne_top
  · intro V hV
    have hV' : Multiplicative.ofAdd ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      continuous_ofAdd.continuousAt.preimage_mem_nhds (by simpa using hV)
    rcases Metric.mem_nhds_iff.mp hV' with ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      constructor <;> linarith [ht.1, ht.2]
    exact hball ht_ball

/-- Every point `(x, y)` of `Multiplicative ℝ × Multiplicative ℝ` is a two-variable Lebesgue point
of any continuous function `f : Multiplicative ℝ × Multiplicative ℝ → ℂ` with regularized value
`f (x, y)`. -/
theorem isProdLebesguePoint_continuous_multiplicativeReal
    (f : Multiplicative ℝ × Multiplicative ℝ → ℂ) (hf : Continuous f)
    (x y : Multiplicative ℝ) :
    IsProdLebesguePoint multiplicativeRealMeasure multiplicativeRealBasis f x y (f (x, y)) ∧
      prodRegularVal multiplicativeRealMeasure multiplicativeRealBasis f x y = f (x, y) := by
  have _ : multiplicativeRealMeasure.IsMulLeftInvariant :=
    isMulLeftInvariant_multiplicativeRealMeasure
  have _ : SigmaFinite multiplicativeRealMeasure :=
    sigmaFinite_multiplicativeRealMeasure
  have hU := isShrinkingMeasureBasis_multiplicativeReal
  have h1 : IsProdLebesguePoint multiplicativeRealMeasure multiplicativeRealBasis
      (fun _ ↦ (1 : ℂ)) x y 1 := by
    refine ⟨Eventually.of_forall fun k ↦
      integrableOn_const (measure_prod_smul_ne_top hU x y k), ?_⟩
    simp only [sub_self, norm_zero, integral_zero, mul_zero]
    exact tendsto_const_nhds
  have hmul : IsProdLebesguePoint multiplicativeRealMeasure multiplicativeRealBasis
      (fun p ↦ f p * 1) x y (f (x, y) * 1) :=
    h1.continuous_mul hU hf
  simp only [mul_one] at hmul
  exact ⟨hmul, hmul.prodRegularVal_eq hU⟩

end Witness

end MeasureTheory
