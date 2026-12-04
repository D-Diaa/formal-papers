module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Internal Ball Geometry, Spherical Moments, and Pointwise Differentiable BBM Limit

Geometric foundations, difference-quotient integrals, rotationally invariant spherical moment
constants, polar ball radial integrals, and pointwise `s → 1⁻` ball difference-quotient limits on
arbitrary open sets `Ω ⊆ E`.

## Main declarations

* `internalBall`, `interiorExhaustion`:
  extended-distance internal balls and quantitative interior exhaustions.
* `internalBall_univ`, `internalBall_eq_ball`, `internalBall_subset`, `mem_internalBall_self`,
  `convex_internalBall`, `segment_mem_internalBall`, `segment_mem_of_mem_internalBall`:
  geometric and convexity properties of internal balls.
* `isOpen_interiorExhaustion`, `isBounded_interiorExhaustion`,
  `isCompact_closure_interiorExhaustion`, `measure_interiorExhaustion_lt_top`,
  `interiorExhaustion_anti`, `closure_interiorExhaustion_subset`, `iUnion_interiorExhaustion_eq`:
  openness, compactness, finite measure, monotonicity, and exhaustion union properties.
* `innerDiffIntegral`, `innerDiffLIntegral`, `mixedDiffLIntegral`:
  inner and mixed difference-quotient integrals with `ℝ≥0∞`-to-Bochner integrability bridges.
* `sphericalMomentConst`, `integral_abs_inner_rpow_toSphere`, `sphericalMomentConst_pos`,
  `integral_inner_mul_inner_toSphere`, `sphericalMomentConst_two`:
  spherical BBM moment constant, rotational invariance, positivity, and quadratic moments.
* `integrableOn_norm_rpow_ball`, `setIntegral_norm_rpow_ball`,
  `integrableOn_norm_sub_rpow_ball`, `setIntegral_norm_sub_rpow_ball`:
  polar ball radial integrability and explicit integral evaluations.
* `tendsto_innerDiffIntegral_ball_of_hasFDerivAt`, `tendsto_innerDiffIntegral_ball_of_contDiffOn`:
  pointwise `s → 1⁻` ball difference-quotient limits for Fréchet differentiable and `C¹` functions.
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Internal balls -/

section InternalGeometry

variable {E : Type*} [PseudoMetricSpace E]

/-- Unrestricted `τ`-internal ball `{y | edist y x < ENNReal.ofReal τ * Metric.infEDist x Ωᶜ}`. -/
def internalBall (Ω : Set E) (τ : ℝ) (x : E) : Set E :=
  {y | edist y x < ENNReal.ofReal τ * Metric.infEDist x Ωᶜ}

theorem internalBall_def (Ω : Set E) (τ : ℝ) (x : E) :
    internalBall Ω τ x = {y | edist y x < ENNReal.ofReal τ * Metric.infEDist x Ωᶜ} := by rfl

@[simp, grind =] theorem mem_internalBall_iff {Ω : Set E} {τ : ℝ} {x y : E} :
    y ∈ internalBall Ω τ x ↔ edist y x < ENNReal.ofReal τ * Metric.infEDist x Ωᶜ := by rfl

theorem isOpen_internalBall (Ω : Set E) (τ : ℝ) (x : E) : IsOpen (internalBall Ω τ x) :=
  Metric.isOpen_eball

theorem measurableSet_internalBall [MeasurableSpace E] [OpensMeasurableSpace E]
    (Ω : Set E) (τ : ℝ) (x : E) : MeasurableSet (internalBall Ω τ x) :=
  (isOpen_internalBall Ω τ x).measurableSet

@[simp] theorem internalBall_zero (Ω : Set E) (x : E) : internalBall Ω 0 x = ∅ := by ext y; simp

/-- On `Ω = Set.univ`, `internalBall Set.univ τ x = Set.univ` for every `τ > 0`. -/
theorem internalBall_univ {τ : ℝ} (hτ : 0 < τ) (x : E) :
    internalBall (Set.univ : Set E) τ x = Set.univ := by
  ext y; simp only [mem_internalBall_iff, compl_univ, Metric.infEDist_empty, mem_univ, iff_true]
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hτ).ne']; exact edist_lt_top y x

/-- When `Ωᶜ.Nonempty` and `0 ≤ τ`, `internalBall Ω τ x = Metric.ball x (τ * infDist x Ωᶜ)`. -/
theorem internalBall_eq_ball {Ω : Set E} (hΩ : Ωᶜ.Nonempty) {τ : ℝ} (hτ : 0 ≤ τ) (x : E) :
    internalBall Ω τ x = Metric.ball x (τ * Metric.infDist x Ωᶜ) := by
  ext y; rw [mem_internalBall_iff, Metric.mem_ball, edist_dist,
    ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hΩ), ← Metric.infDist, ← ENNReal.ofReal_mul hτ]
  by_cases hp : 0 < τ * Metric.infDist x Ωᶜ
  · exact ENNReal.ofReal_lt_ofReal_iff hp
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hp)]; simp only [not_lt_zero, false_iff, not_lt]
    exact (le_of_not_gt hp).trans dist_nonneg

/-- Whenever `τ ≤ 1`, `internalBall Ω τ x ⊆ Ω`. -/
theorem internalBall_subset {Ω : Set E} {τ : ℝ} (hτ : τ ≤ 1) (x : E) :
    internalBall Ω τ x ⊆ Ω := fun y hy ↦ by
  by_contra hyΩ
  exact lt_irrefl (Metric.infEDist x Ωᶜ) <|
    ((edist_comm x y ▸ Metric.infEDist_le_edist_of_mem hyΩ).trans_lt
      (mem_internalBall_iff.mp hy)).trans_le <|
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hτ) zero_le).trans_eq (by simp)

/-- For open `Ω`, `x ∈ Ω`, and `0 < τ`, `x ∈ internalBall Ω τ x`. -/
theorem mem_internalBall_self {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    {τ : ℝ} (hτ : 0 < τ) : x ∈ internalBall Ω τ x := by
  rw [mem_internalBall_iff, edist_self]
  have hpos : 0 < Metric.infEDist x Ωᶜ := by
    rw [Metric.infEDist_pos_iff_notMem_closure, hΩ.isClosed_compl.closure_eq]; simpa using hx
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hτ).ne' hpos.ne'

end InternalGeometry

section NormedConvex

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every unrestricted internal ball in a real normed space is convex. -/
theorem convex_internalBall (Ω : Set E) (τ : ℝ) (x : E) : Convex ℝ (internalBall Ω τ x) := by
  by_cases htop : ENNReal.ofReal τ * Metric.infEDist x Ωᶜ = ⊤
  · rw [show internalBall Ω τ x = Set.univ by ext y; simp [htop, edist_lt_top]]; exact convex_univ
  · have : internalBall Ω τ x = Metric.ball x (ENNReal.ofReal τ * Metric.infEDist x Ωᶜ).toReal := by
      ext y; rw [mem_internalBall_iff, Metric.mem_ball, edist_dist]
      by_cases h0 : ENNReal.ofReal τ * Metric.infEDist x Ωᶜ = 0
      · simp [h0, not_lt.mpr dist_nonneg]
      · rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
    rw [this]; exact convex_ball x _

/-- Segment preservation inside `internalBall Ω τ x` for `t ∈ [0, 1]`. -/
theorem segment_mem_internalBall {Ω : Set E} {τ : ℝ} {x y : E}
    (hy : y ∈ internalBall Ω τ x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ internalBall Ω τ x :=
  convex_internalBall Ω τ x
    (by
      rw [mem_internalBall_iff, edist_self]
      exact lt_of_le_of_lt zero_le (mem_internalBall_iff.mp hy))
    hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Segment inclusion in `Ω` from `y ∈ internalBall Ω τ x` when `τ ≤ 1`. -/
theorem segment_mem_of_mem_internalBall {Ω : Set E} {τ : ℝ} (hτ : τ ≤ 1) {x y : E}
    (hy : y ∈ internalBall Ω τ x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ Ω := internalBall_subset hτ x (segment_mem_internalBall hy ht)

end NormedConvex

/-! ### Quantitative interior exhaustions -/

section Exhaustion

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `lam`-interior exhaustion `{x ∈ Ω | ENNReal.ofReal lam < infEDist x Ωᶜ} ∩ ball 0 lam⁻¹`. -/
def interiorExhaustion (Ω : Set E) (lam : ℝ) : Set E :=
  {x ∈ Ω | ENNReal.ofReal lam < Metric.infEDist x Ωᶜ} ∩ Metric.ball 0 lam⁻¹

theorem interiorExhaustion_def (Ω : Set E) (lam : ℝ) :
    interiorExhaustion Ω lam =
      {x ∈ Ω | ENNReal.ofReal lam < Metric.infEDist x Ωᶜ} ∩ Metric.ball 0 lam⁻¹ := by rfl

@[simp, grind =] theorem mem_interiorExhaustion_iff {Ω : Set E} {lam : ℝ} {x : E} :
    x ∈ interiorExhaustion Ω lam ↔
      x ∈ Ω ∧ ENNReal.ofReal lam < Metric.infEDist x Ωᶜ ∧ ‖x‖ < lam⁻¹ := by
  simp only [interiorExhaustion_def, mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff, and_assoc]

theorem interiorExhaustion_subset (Ω : Set E) (lam : ℝ) : interiorExhaustion Ω lam ⊆ Ω :=
  fun _ hx ↦ (mem_interiorExhaustion_iff.mp hx).1

theorem isBounded_interiorExhaustion (Ω : Set E) (lam : ℝ) :
    Bornology.IsBounded (interiorExhaustion Ω lam) :=
  Metric.isBounded_ball.subset (by rw [interiorExhaustion_def]; exact inter_subset_right)

/-- For open `Ω`, `interiorExhaustion Ω lam` is open. -/
theorem isOpen_interiorExhaustion {Ω : Set E} (hΩ : IsOpen Ω) (lam : ℝ) :
    IsOpen (interiorExhaustion Ω lam) := by
  rw [show interiorExhaustion Ω lam =
    (Ω ∩ (Metric.infEDist · Ωᶜ) ⁻¹' Set.Ioi (ENNReal.ofReal lam)) ∩ Metric.ball 0 lam⁻¹ by
      rw [interiorExhaustion_def]; rfl]
  exact (hΩ.inter (isOpen_Ioi.preimage Metric.continuous_infEDist)).inter Metric.isOpen_ball

theorem measurableSet_interiorExhaustion [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) (lam : ℝ) : MeasurableSet (interiorExhaustion Ω lam) :=
  (isOpen_interiorExhaustion hΩ lam).measurableSet

/-- In a proper space, `closure (interiorExhaustion Ω lam)` is compact. -/
theorem isCompact_closure_interiorExhaustion [ProperSpace E] (Ω : Set E) (lam : ℝ) :
    IsCompact (closure (interiorExhaustion Ω lam)) :=
  (isBounded_interiorExhaustion Ω lam).isCompact_closure

/-- Under a locally finite Borel measure on a proper space, `interiorExhaustion Ω lam` has finite
measure. -/
theorem measure_interiorExhaustion_lt_top [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (Ω : Set E) (lam : ℝ) :
    μ (interiorExhaustion Ω lam) < ⊤ :=
  lt_of_le_of_lt (measure_mono subset_closure)
    (isCompact_closure_interiorExhaustion Ω lam).measure_lt_top

/-- `interiorExhaustion Ω` is antitone on `(0, ∞)`. -/
theorem interiorExhaustion_anti (Ω : Set E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    interiorExhaustion Ω r₂ ⊆ interiorExhaustion Ω r₁ := fun _ hx ↦ by
  rcases mem_interiorExhaustion_iff.mp hx with ⟨hxΩ, hdist, hnorm⟩
  exact mem_interiorExhaustion_iff.mpr
    ⟨hxΩ, (ENNReal.ofReal_le_ofReal hle).trans_lt hdist, hnorm.trans_le (inv_anti₀ hr₁ hle)⟩

/-- For `0 < r₁ < r₂`, `closure (interiorExhaustion Ω r₂) ⊆ interiorExhaustion Ω r₁`. -/
theorem closure_interiorExhaustion_subset (Ω : Set E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    closure (interiorExhaustion Ω r₂) ⊆ interiorExhaustion Ω r₁ := by
  have hsub : interiorExhaustion Ω r₂ ⊆
      (Metric.infEDist · Ωᶜ) ⁻¹' Set.Ici (ENNReal.ofReal r₂) ∩ Metric.closedBall 0 r₂⁻¹ :=
    fun _ hx ↦
      let ⟨_, hd, hn⟩ := mem_interiorExhaustion_iff.mp hx
      ⟨hd.le, mem_closedBall_zero_iff.mpr hn.le⟩
  intro x hx
  rcases closure_minimal hsub
      ((isClosed_Ici.preimage Metric.continuous_infEDist).inter Metric.isClosed_closedBall) hx
    with ⟨hd, hn⟩
  have hgt : ENNReal.ofReal r₁ < Metric.infEDist x Ωᶜ :=
    ((ENNReal.ofReal_lt_ofReal_iff (hr₁.trans hlt)).mpr hlt).trans_le hd
  refine mem_interiorExhaustion_iff.mpr ⟨?_, hgt,
    (mem_closedBall_zero_iff.mp hn).trans_lt (inv_strictAnti₀ hr₁ hlt)⟩
  by_contra hxΩ; rw [Metric.infEDist_zero_of_mem hxΩ] at hgt; exact not_lt_zero hgt

/-- For open `Ω`, `⋃ k : ℕ, interiorExhaustion Ω (1 / (k + 1 : ℝ)) = Ω`. -/
theorem iUnion_interiorExhaustion_eq {Ω : Set E} (hΩ : IsOpen Ω) :
    (⋃ k : ℕ, interiorExhaustion Ω (1 / (k + 1 : ℝ))) = Ω := by
  refine Subset.antisymm (iUnion_subset fun _ ↦ interiorExhaustion_subset Ω _) fun x hx ↦ ?_
  have hnot : x ∉ closure Ωᶜ := by rw [hΩ.isClosed_compl.closure_eq]; simpa using hx
  obtain ⟨ε, hε, hε_lt⟩ := Metric.exists_real_pos_lt_infEDist_of_notMem_closure hnot
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ ε⁻¹)
  have hlt_k : max ‖x‖ ε⁻¹ < (k + 1 : ℝ) := hk.trans (by linarith)
  have hrecip : 1 / (k + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
    simpa [mul_inv_cancel₀ hε.ne'] using
      mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hlt_k) hε
  exact mem_iUnion.mpr ⟨k, mem_interiorExhaustion_iff.mpr
    ⟨hx, ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hrecip).trans hε_lt,
      by rw [one_div, inv_inv]; exact (le_max_left _ _).trans_lt hlt_k⟩⟩

end Exhaustion

/-! ### Difference-quotient integrals and `lintegral` bridges -/

section BBMFunctionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Inner fractional `q`-difference-quotient Bochner integral over `S` at base point `x`. -/
def innerDiffIntegral (μ : Measure E) (S : Set E) (s q : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y in S, |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) ∂μ

theorem innerDiffIntegral_def (μ : Measure E) (S : Set E) (s q : ℝ) (f : E → ℝ) (x : E) :
    innerDiffIntegral μ S s q f x =
      ∫ y in S, |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) ∂μ := by rfl

theorem innerDiffIntegral_nonneg (μ : Measure E) (S : Set E) (s q : ℝ) (f : E → ℝ) (x : E) :
    0 ≤ innerDiffIntegral μ S s q f x := by
  rw [innerDiffIntegral_def]; exact setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

@[simp] theorem innerDiffIntegral_empty (μ : Measure E) (s q : ℝ) (f : E → ℝ) (x : E) :
    innerDiffIntegral μ ∅ s q f x = 0 := by simp [innerDiffIntegral_def]

/-- Extended (`ℝ≥0∞`) inner fractional `q`-difference-quotient integral over `S` at `x`. -/
def innerDiffLIntegral (μ : Measure E) (S : Set E) (s q : ℝ) (f : E → ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in S, ENNReal.ofReal (|f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)) ∂μ

theorem innerDiffLIntegral_def (μ : Measure E) (S : Set E) (s q : ℝ) (f : E → ℝ) (x : E) :
    innerDiffLIntegral μ S s q f x =
      ∫⁻ y in S,
        ENNReal.ofReal (|f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)) ∂μ := by rfl

@[simp] theorem innerDiffLIntegral_empty (μ : Measure E) (s q : ℝ) (f : E → ℝ) (x : E) :
    innerDiffLIntegral μ ∅ s q f x = 0 := by simp [innerDiffLIntegral_def]

theorem innerDiffLIntegral_mono_set (μ : Measure E) {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂)
    (s q : ℝ) (f : E → ℝ) (x : E) :
    innerDiffLIntegral μ S₁ s q f x ≤ innerDiffLIntegral μ S₂ s q f x := by
  rw [innerDiffLIntegral_def, innerDiffLIntegral_def]; exact lintegral_mono_set hS

/-- Extended (`ℝ≥0∞`) mixed-integrability fractional seminorm power over `D` with radius `r`. -/
def mixedDiffLIntegral (μ : Measure E) (D : Set E) (r : E → ℝ) (s p q : ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in D, (innerDiffLIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q) ∂μ

theorem mixedDiffLIntegral_def (μ : Measure E) (D : Set E) (r : E → ℝ) (s p q : ℝ) (f : E → ℝ) :
    mixedDiffLIntegral μ D r s p q f =
      ∫⁻ x in D, (innerDiffLIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q) ∂μ := by rfl

@[simp] theorem mixedDiffLIntegral_empty (μ : Measure E) (r : E → ℝ) (s p q : ℝ) (f : E → ℝ) :
    mixedDiffLIntegral μ ∅ r s p q f = 0 := by simp [mixedDiffLIntegral_def]

theorem mixedDiffLIntegral_mono_set (μ : Measure E) {D₁ D₂ : Set E} (hD : D₁ ⊆ D₂)
    (r : E → ℝ) (s p q : ℝ) (f : E → ℝ) :
    mixedDiffLIntegral μ D₁ r s p q f ≤ mixedDiffLIntegral μ D₂ r s p q f := by
  rw [mixedDiffLIntegral_def, mixedDiffLIntegral_def]; exact lintegral_mono_set hD

theorem mixedDiffLIntegral_mono_radius (μ : Measure E) {D : Set E} (hD : MeasurableSet D)
    {r₁ r₂ : E → ℝ} (hr : ∀ x ∈ D, r₁ x ≤ r₂ x) (s : ℝ) {p q : ℝ} (hpq : 0 ≤ p / q) (f : E → ℝ) :
    mixedDiffLIntegral μ D r₁ s p q f ≤ mixedDiffLIntegral μ D r₂ s p q f := by
  rw [mixedDiffLIntegral_def, mixedDiffLIntegral_def]
  exact setLIntegral_mono' hD fun x hx ↦
    ENNReal.rpow_le_rpow
      (innerDiffLIntegral_mono_set μ (Metric.ball_subset_ball (hr x hx)) s q f x) hpq

/-- For an `AEStronglyMeasurable` inner integrand, `innerDiffIntegral` equals
`(innerDiffLIntegral ...).toReal`. -/
theorem innerDiffIntegral_eq_toReal_innerDiffLIntegral {μ : Measure E} {S : Set E}
    {s q : ℝ} {f : E → ℝ} {x : E}
    (hmeas : AEStronglyMeasurable
      (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)) (μ.restrict S)) :
    innerDiffIntegral μ S s q f x = (innerDiffLIntegral μ S s q f x).toReal := by
  rw [innerDiffIntegral_def, innerDiffLIntegral_def]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) hmeas

/-- Bochner integrability of the inner difference integrand on `S` is equivalent to finiteness of
`innerDiffLIntegral`. -/
theorem integrableOn_innerDiff_iff_innerDiffLIntegral_ne_top {μ : Measure E} {S : Set E}
    {s q : ℝ} {f : E → ℝ} {x : E}
    (hmeas : AEStronglyMeasurable
      (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)) (μ.restrict S)) :
    IntegrableOn
        (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)) S μ ↔
      innerDiffLIntegral μ S s q f x ≠ ⊤ := by
  have hnn : ∀ y : E, 0 ≤ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) :=
    fun _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hmeas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr ?_⟩⟩
  · rw [innerDiffLIntegral_def]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mp h.hasFiniteIntegral).ne
  · rw [← innerDiffLIntegral_def]; exact lt_top_iff_ne_top.mpr h

/-- Measurability of `x ↦ innerDiffLIntegral μ (Metric.ball x (r x)) s q f x`. -/
theorem measurable_innerDiffLIntegral_ball [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SigmaFinite μ] {r : E → ℝ} (hr : Measurable r) (s q : ℝ)
    {f : E → ℝ} (hf : Measurable f) :
    Measurable fun x : E ↦ innerDiffLIntegral μ (Metric.ball x (r x)) s q f x := by
  set S : Set (E × E) := {p : E × E | dist p.2 p.1 < r p.1}
  have hS : MeasurableSet S := measurableSet_lt
    (continuous_dist.measurable.comp (measurable_snd.prodMk measurable_fst))
    (hr.comp measurable_fst)
  set F : E × E → ℝ≥0∞ := S.indicator fun p ↦
    ENNReal.ofReal (|f p.1 - f p.2| ^ q / ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
  have hF : Measurable F :=
    (((continuous_abs.measurable.comp
        ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).pow_const q).div
      (((measurable_fst.sub measurable_snd).norm).pow_const _)).ennreal_ofReal.indicator hS
  rw [show (fun x : E ↦ innerDiffLIntegral μ (Metric.ball x (r x)) s q f x) =
      fun x : E ↦ ∫⁻ y, F (x, y) ∂μ by
    ext x; rw [innerDiffLIntegral_def, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball x (r x)
    · have hm : (x, y) ∈ S := hy; simp [F, hy, hm]
    · have hn : (x, y) ∉ S := hy; simp [F, hy, hn]]
  exact hF.lintegral_prod_right'

/-- Bridge from finite `mixedDiffLIntegral` to a.e. inner integrability, outer Bochner
integrability, and exact equality with `(mixedDiffLIntegral ...).toReal`. -/
theorem integrableOn_and_setIntegral_eq_toReal_mixedDiffLIntegral {μ : Measure E} {D : Set E}
    {r : E → ℝ} {s p q : ℝ} (hp : 0 < p) (hq : 0 < q) {f : E → ℝ}
    (hmeas_inner : ∀ᵐ x ∂μ.restrict D,
      AEStronglyMeasurable
        (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
        (μ.restrict (Metric.ball x (r x))))
    (hmeas_L : AEMeasurable
      (fun x ↦ innerDiffLIntegral μ (Metric.ball x (r x)) s q f x) (μ.restrict D))
    (hfin : mixedDiffLIntegral μ D r s p q f ≠ ⊤) :
    (∀ᵐ x ∂μ.restrict D, IntegrableOn
        (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
        (Metric.ball x (r x)) μ) ∧
      IntegrableOn (fun x ↦ (innerDiffIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q)) D μ ∧
      ∫ x in D, (innerDiffIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q) ∂μ =
        (mixedDiffLIntegral μ D r s p q f).toReal := by
  have hpq : 0 < p / q := div_pos hp hq
  have hae_fin : ∀ᵐ x ∂μ.restrict D, innerDiffLIntegral μ (Metric.ball x (r x)) s q f x ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hmeas_L.pow_const (p / q))
      (by rw [← mixedDiffLIntegral_def]; exact hfin)] with x hx htop
    rw [htop, ENNReal.top_rpow_of_pos hpq] at hx; exact lt_irrefl ⊤ hx
  have hmeas_outer : AEStronglyMeasurable
      (fun x ↦ (innerDiffIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q)) (μ.restrict D) :=
    ((hmeas_L.ennreal_toReal.pow_const (p / q)).congr <| by
      filter_upwards [hmeas_inner] with x hmx
      rw [innerDiffIntegral_eq_toReal_innerDiffLIntegral hmx]).aestronglyMeasurable
  have hlint_eq : ∫⁻ x in D,
      ENNReal.ofReal ((innerDiffIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q)) ∂μ =
      mixedDiffLIntegral μ D r s p q f := by
    rw [mixedDiffLIntegral_def]; refine lintegral_congr_ae ?_
    filter_upwards [hmeas_inner, hae_fin] with x hmx hfx
    rw [← ENNReal.ofReal_rpow_of_nonneg (innerDiffIntegral_nonneg μ _ s q f x) hpq.le,
      innerDiffIntegral_eq_toReal_innerDiffLIntegral hmx, ENNReal.ofReal_toReal hfx]
  have hnn : ∀ x : E, 0 ≤ (innerDiffIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q) :=
    fun x ↦ Real.rpow_nonneg (innerDiffIntegral_nonneg μ _ s q f x) _
  exact ⟨by filter_upwards [hmeas_inner, hae_fin] with x hmx hfx
            exact (integrableOn_innerDiff_iff_innerDiffLIntegral_ne_top hmx).mpr hfx,
    ⟨hmeas_outer, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr
      (hlint_eq ▸ lt_top_iff_ne_top.mpr hfin)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas_outer, hlint_eq]⟩

/-- Converting an `ENNReal.ofReal C` bound on `mixedDiffLIntegral` to Bochner integrability and
a real bound `≤ C`. -/
theorem setIntegral_innerDiffIntegral_rpow_le_of_mixedDiffLIntegral_le {μ : Measure E} {D : Set E}
    {r : E → ℝ} {s p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C) {f : E → ℝ}
    (hmeas_inner : ∀ᵐ x ∂μ.restrict D,
      AEStronglyMeasurable
        (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
        (μ.restrict (Metric.ball x (r x))))
    (hmeas_L : AEMeasurable
      (fun x ↦ innerDiffLIntegral μ (Metric.ball x (r x)) s q f x) (μ.restrict D))
    (hle : mixedDiffLIntegral μ D r s p q f ≤ ENNReal.ofReal C) :
    IntegrableOn (fun x ↦ (innerDiffIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q)) D μ ∧
      ∫ x in D, (innerDiffIntegral μ (Metric.ball x (r x)) s q f x) ^ (p / q) ∂μ ≤ C := by
  obtain ⟨_, hint, heq⟩ := integrableOn_and_setIntegral_eq_toReal_mixedDiffLIntegral hp hq
    hmeas_inner hmeas_L (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  exact ⟨hint, heq ▸ (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hC)⟩

end BBMFunctionals

/-! ### Spherical moment constant and polar ball radial integrals -/

section SphericalConstant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `q`-th spherical BBM moment constant `∫ ω : sphere 0 1, |⟪e₀, ω⟫_ℝ| ^ q ∂μ.toSphere` for a
canonical unit vector `e₀` when `E` is nontrivial, and `0` otherwise. -/
def sphericalMomentConst (μ : Measure E) (q : ℝ) : ℝ := by
  classical
  exact if h : ∃ e : E, ‖e‖ = 1 then
    ∫ ω : Metric.sphere (0 : E) 1, |⟪h.choose, (ω : E)⟫_ℝ| ^ q ∂μ.toSphere
  else 0

theorem sphericalMomentConst_nonneg (μ : Measure E) (q : ℝ) : 0 ≤ sphericalMomentConst μ q := by
  classical
  unfold sphericalMomentConst; split_ifs with h
  · exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  · exact le_rfl

theorem sphericalMomentConst_of_subsingleton [Subsingleton E] (μ : Measure E) (q : ℝ) :
    sphericalMomentConst μ q = 0 := by
  classical
  have hnot : ¬ ∃ e : E, ‖e‖ = 1 := by
    rintro ⟨e, he⟩; rw [Subsingleton.elim e 0] at he; simp at he
  simp [sphericalMomentConst, hnot]

omit [MeasurableSpace E] in
private theorem exists_unit_vector [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private theorem integral_toSphere_comp_linearIsometryEquiv [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (R : E ≃ₗᵢ[ℝ] E) (F : Metric.sphere (0 : E) 1 → ℝ) :
    ∫ ω : Metric.sphere (0 : E) 1, F (Subtype.map R (fun _ hx ↦ by simpa using hx) ω) ∂μ.toSphere =
      ∫ ω : Metric.sphere (0 : E) 1, F ω ∂μ.toSphere := by
  have hμ := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E)
  have hmap : Measure.map R μ = μ := by
    conv_lhs => rw [hμ]
    rw [Measure.map_smul, R.measurePreserving.map_eq, ← hμ]
    exact R.continuous.measurable.aemeasurable
  let eR : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 :=
    { toFun := Subtype.map R fun _ hx ↦ by simpa using hx
      invFun := Subtype.map R.symm fun _ hx ↦ by simpa using hx
      left_inv := fun _ ↦ Subtype.ext (R.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (R.apply_symm_apply _)
      continuous_toFun := R.continuous.subtype_map _
      continuous_invFun := R.symm.continuous.subtype_map _ }
  have hmp : MeasurePreserving eR μ.toSphere μ.toSphere := by
    refine ⟨eR.continuous.measurable, ?_⟩
    change Measure.map (Subtype.map R fun _ hx ↦ by simpa using hx) μ.toSphere = μ.toSphere
    rw [LinearIsometryEquiv.map_toSphere R μ, hmap]
  exact hmp.integral_comp eR.measurableEmbedding F

/-- Rotational invariance of `sphericalMomentConst` across all unit vectors `‖e‖ = 1`. -/
theorem sphericalMomentConst_eq_integral [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (q : ℝ) {e : E} (he : ‖e‖ = 1) :
    sphericalMomentConst μ q =
      ∫ ω : Metric.sphere (0 : E) 1, |⟪e, (ω : E)⟫_ℝ| ^ q ∂μ.toSphere := by
  classical
  have hex : ∃ u : E, ‖u‖ = 1 := ⟨e, he⟩
  simp only [sphericalMomentConst, hex, ↓reduceDIte]
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e - hex.choose))ᗮ.reflection
  have hR : R e = hex.choose := Submodule.reflection_sub (he.trans hex.choose_spec.symm)
  rw [← integral_toSphere_comp_linearIsometryEquiv μ R
    fun ω : Metric.sphere (0 : E) 1 ↦ |⟪hex.choose, (ω : E)⟫_ℝ| ^ q]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change |⟪hex.choose, R (ω : E)⟫_ℝ| ^ q = |⟪e, (ω : E)⟫_ℝ| ^ q
  rw [← hR, R.inner_map_map]

@[simp] theorem sphericalMomentConst_zero [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    sphericalMomentConst μ 0 = μ.toSphere.real Set.univ := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E); rw [sphericalMomentConst_eq_integral μ 0 he]; simp

/-- **Rotational invariance and homogeneity**: for `0 < q` and `v : E`,
`∫ ω : sphere 0 1, |⟪v, ω⟫_ℝ| ^ q ∂μ.toSphere = sphericalMomentConst μ q * ‖v‖ ^ q`. -/
theorem integral_abs_inner_rpow_toSphere [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {q : ℝ} (hq : 0 < q) (v : E) :
    ∫ ω : Metric.sphere (0 : E) 1, |⟪v, (ω : E)⟫_ℝ| ^ q ∂μ.toSphere =
      sphericalMomentConst μ q * ‖v‖ ^ q := by
  by_cases hv : v = 0
  · subst hv; simp [Real.zero_rpow hq.ne']
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    have hpt : ∀ ω : Metric.sphere (0 : E) 1,
        |⟪v, (ω : E)⟫_ℝ| ^ q = ‖v‖ ^ q * |⟪u, (ω : E)⟫_ℝ| ^ q := fun ω ↦ by
      conv_lhs => rw [hv_eq]
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hv_pos,
        Real.mul_rpow hv_pos.le (abs_nonneg _)]
    simp_rw [hpt, integral_const_mul, ← sphericalMomentConst_eq_integral μ q hu, mul_comm]

/-- **Strict positivity** of `sphericalMomentConst μ q` for `0 ≤ q` on nontrivial `E`. -/
theorem sphericalMomentConst_pos [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {q : ℝ} (hq : 0 ≤ q) :
    0 < sphericalMomentConst μ q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · rw [sphericalMomentConst_zero, Measure.toSphere_real_apply_univ]
    exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_ne_zero μ (Metric.nonempty_ball.mpr zero_lt_one))
      measure_ball_lt_top.ne)
  · obtain ⟨e, he⟩ := exists_unit_vector (E := E); rw [sphericalMomentConst_eq_integral μ q he]
    set U : Set (Metric.sphere (0 : E) 1) := {ω | (1 / 2 : ℝ) < ⟪e, (ω : E)⟫_ℝ}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    have heU : (⟨e, mem_sphere_zero_iff_norm.mpr he⟩ : Metric.sphere (0 : E) 1) ∈ U := by
      change (1 / 2 : ℝ) < ⟪e, e⟫_ℝ; rw [real_inner_self_eq_norm_sq, he]; norm_num
    have hU_pos : 0 < μ.toSphere.real U :=
      ENNReal.toReal_pos (hU.measure_ne_zero μ.toSphere ⟨_, heU⟩) (measure_ne_top μ.toSphere U)
    have hg : Integrable (fun ω : Metric.sphere (0 : E) 1 ↦ |⟪e, (ω : E)⟫_ℝ| ^ q) μ.toSphere :=
      (((continuous_const.inner continuous_subtype_val).abs).rpow_const fun _ ↦
        Or.inr hq_pos.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact lt_of_lt_of_le (mul_pos (by positivity) hU_pos) <|
      (show (1 / 2 : ℝ) ^ q * μ.toSphere.real U = ∫ _ in U, (1 / 2 : ℝ) ^ q ∂μ.toSphere by
        rw [setIntegral_const, smul_eq_mul, mul_comm]).le.trans <|
      (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hg.integrableOn
        hU.measurableSet fun ω hω ↦
          Real.rpow_le_rpow (by positivity) (lt_of_lt_of_le hω (le_abs_self _)).le hq_pos.le).trans
        (setIntegral_le_integral hg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))

/-- **Quadratic directional moment identity**: for all `v e : E`,
`∫ ω : sphere 0 1, ⟪v, ω⟫_ℝ * ⟪e, ω⟫_ℝ ∂μ.toSphere = sphericalMomentConst μ 2 * ⟪v, e⟫_ℝ`. -/
theorem integral_inner_mul_inner_toSphere [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (v e : E) :
    ∫ ω : Metric.sphere (0 : E) 1, ⟪v, (ω : E)⟫_ℝ * ⟪e, (ω : E)⟫_ℝ ∂μ.toSphere =
      sphericalMomentConst μ 2 * ⟪v, e⟫_ℝ := by
  by_cases he : e = 0
  · subst he; simp
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
    set u : E := ‖e‖⁻¹ • e
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he_pos), inv_mul_cancel₀ he_pos.ne']
    have he_eq : e = ‖e‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ he_pos.ne']
    set w : E := v - ⟪v, u⟫_ℝ • u
    have hcross : ∫ ω : Metric.sphere (0 : E) 1,
        ⟪w, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ ∂μ.toSphere = 0 := by
      set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ u)ᗮ.reflection
      have hRu : R u = -u := Submodule.reflection_orthogonalComplement_singleton_eq_neg u
      have hRw : R w = w := Submodule.reflection_mem_subspace_eq_self <|
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
          simp [w, inner_sub_left, inner_smul_left, hu])
      have hneg : ∫ ω : Metric.sphere (0 : E) 1, ⟪w, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ ∂μ.toSphere =
          -(∫ ω : Metric.sphere (0 : E) 1, ⟪w, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ ∂μ.toSphere) := by
        rw [← integral_neg, ← integral_toSphere_comp_linearIsometryEquiv μ R
          fun ω : Metric.sphere (0 : E) 1 ↦ ⟪w, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        change ⟪w, R (ω : E)⟫_ℝ * ⟪u, R (ω : E)⟫_ℝ = -(⟪w, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ)
        have h1 : ⟪w, R (ω : E)⟫_ℝ = ⟪w, (ω : E)⟫_ℝ := by
          conv_lhs => rw [← hRw]; exact R.inner_map_map w (ω : E)
        have h2 : ⟪u, R (ω : E)⟫_ℝ = -⟪u, (ω : E)⟫_ℝ := by
          have hsym := R.inner_map_map u (ω : E); rw [hRu, inner_neg_left] at hsym; linarith
        rw [h1, h2, mul_neg]
      linarith
    have hunit : ∫ ω : Metric.sphere (0 : E) 1, ⟪v, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ ∂μ.toSphere =
        sphericalMomentConst μ 2 * ⟪v, u⟫_ℝ := by
      rw [show (fun ω : Metric.sphere (0 : E) 1 ↦ ⟪v, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ) =
          fun ω : Metric.sphere (0 : E) 1 ↦
            ⟪v, u⟫_ℝ * (⟪u, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ) + ⟪w, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ by
          ext ω; conv_lhs => rw [show v = ⟪v, u⟫_ℝ • u + w by simp [w]]
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring,
        integral_add
          ((by fun_prop : Continuous fun ω : Metric.sphere (0 : E) 1 ↦
            ⟪v, u⟫_ℝ * (⟪u, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((by fun_prop : Continuous fun ω : Metric.sphere (0 : E) 1 ↦
            ⟪w, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)),
        hcross, add_zero, integral_const_mul, sphericalMomentConst_eq_integral μ 2 hu, mul_comm]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [← sq, ← sq_abs, Real.rpow_two]
    calc ∫ ω : Metric.sphere (0 : E) 1, ⟪v, (ω : E)⟫_ℝ * ⟪e, (ω : E)⟫_ℝ ∂μ.toSphere
        = ∫ ω : Metric.sphere (0 : E) 1, ‖e‖ * (⟪v, (ω : E)⟫_ℝ * ⟪u, (ω : E)⟫_ℝ) ∂μ.toSphere := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; conv_lhs => rw [he_eq]
          rw [inner_smul_left, RCLike.conj_to_real]; ring
      _ = ‖e‖ * (sphericalMomentConst μ 2 * ⟪v, u⟫_ℝ) := by rw [integral_const_mul, hunit]
      _ = sphericalMomentConst μ 2 * ⟪v, e⟫_ℝ := by
          rw [show ⟪v, u⟫_ℝ = ‖e‖⁻¹ * ⟪v, e⟫_ℝ by simp [u, inner_smul_right]]
          field_simp [he_pos.ne']

/-- Exact quadratic spherical moment:
`sphericalMomentConst μ 2 = μ.toSphere.real Set.univ / Module.finrank ℝ E`. -/
theorem sphericalMomentConst_two [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    sphericalMomentConst μ 2 = μ.toSphere.real Set.univ / (Module.finrank ℝ E : ℝ) := by
  set b := stdOrthonormalBasis ℝ E
  have hsum : ∀ ω : Metric.sphere (0 : E) 1,
      ∑ i : Fin (Module.finrank ℝ E), |⟪b i, (ω : E)⟫_ℝ| ^ (2 : ℝ) = 1 := fun ω ↦ by
    have hsq := b.sum_sq_inner_right (ω : E); rw [norm_eq_of_mem_sphere ω, one_pow] at hsq
    simpa [Real.rpow_two, sq_abs] using hsq
  have htotal : μ.toSphere.real Set.univ = (Module.finrank ℝ E : ℝ) * sphericalMomentConst μ 2 :=
    calc μ.toSphere.real Set.univ
        = ∫ ω : Metric.sphere (0 : E) 1,
            ∑ i : Fin (Module.finrank ℝ E), |⟪b i, (ω : E)⟫_ℝ| ^ (2 : ℝ) ∂μ.toSphere := by
          rw [integral_congr_ae (ae_of_all _ hsum)]; simp
      _ = ∑ i : Fin (Module.finrank ℝ E),
            ∫ ω : Metric.sphere (0 : E) 1, |⟪b i, (ω : E)⟫_ℝ| ^ (2 : ℝ) ∂μ.toSphere :=
          integral_finsetSum Finset.univ fun i _ ↦
            (by simpa [Real.rpow_two, sq_abs] using
              (by fun_prop : Continuous fun ω : Metric.sphere (0 : E) 1 ↦ ⟪b i, (ω : E)⟫_ℝ ^ 2) :
              Continuous fun ω : Metric.sphere (0 : E) 1 ↦ |⟪b i, (ω : E)⟫_ℝ| ^ (2 : ℝ))
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      _ = (Module.finrank ℝ E : ℝ) * sphericalMomentConst μ 2 := by
          simp_rw [← sphericalMomentConst_eq_integral μ 2 (b.orthonormal.1 _)]; simp
  rw [htotal, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

end SphericalConstant

/-! ### Polar ball radial integral helpers -/

section PolarBallHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem indicator_ball_sub_eq (x : E) (δ : ℝ) (F : E → ℝ) :
    (Metric.ball x δ).indicator (fun y ↦ F (y - x)) =
      fun y ↦ (Metric.ball (0 : E) δ).indicator F (y + -x) := by
  ext y
  have hmem : y ∈ Metric.ball x δ ↔ y + -x ∈ Metric.ball (0 : E) δ := by
    simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  by_cases hy : y ∈ Metric.ball x δ
  · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy), ← sub_eq_add_neg]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy)]

/-- Integrability of `h ↦ ‖h‖ ^ (α - finrank ℝ E)` on `Metric.ball 0 δ` for `0 < α`. -/
theorem integrableOn_norm_rpow_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (δ : ℝ) :
    IntegrableOn (fun h : E ↦ ‖h‖ ^ (α - (Module.finrank ℝ E : ℝ))) (Metric.ball (0 : E) δ) μ := by
  rw [MeasureTheory.integrableOn_fun_norm_addHaar μ
    (f := fun t : ℝ ↦ t ^ (α - (Module.finrank ℝ E : ℝ)))]
  have hcongr : EqOn (fun t : ℝ ↦ t ^ (Module.finrank ℝ E - 1) • t ^ (α - (Module.finrank ℝ E : ℝ)))
      (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioo 0 δ) := fun t ht ↦ by
    dsimp only; rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add ht.1,
      Nat.cast_sub Module.finrank_pos, Nat.cast_one]; congr 1; ring
  rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
  by_cases hδ : 0 ≤ δ
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))
  · rw [Set.Ioo_eq_empty (by linarith)]; exact integrableOn_empty

/-- Explicit polar ball radial integral: for `0 < α` and `0 < δ`,
`∫ h in ball 0 δ, ‖h‖ ^ (α - finrank ℝ E) ∂μ = μ.toSphere.real Set.univ * δ ^ α / α`. -/
theorem setIntegral_norm_rpow_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∫ h in Metric.ball (0 : E) δ, ‖h‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ =
      μ.toSphere.real Set.univ * δ ^ α / α := by
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo (integrableOn_norm_rpow_ball μ hα δ)]
  have hinner : EqOn
      (fun t : ℝ ↦ t ^ (Module.finrank ℝ E - 1) •
        ∫ θ : Metric.sphere (0 : E) 1,
          ‖t • (θ : E)‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ.toSphere)
      (fun t : ℝ ↦ μ.toSphere.real Set.univ * t ^ (α - 1)) (Set.Ioo 0 δ) := fun t ht ↦ by
    dsimp only; simp_rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.1.le]
    rw [integral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm (t ^ (Module.finrank ℝ E - 1)), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add ht.1, Nat.cast_sub Module.finrank_pos, Nat.cast_one]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
    integral_rpow (Or.inl (by linarith : -1 < α - 1)),
    show α - 1 + 1 = α by ring, Real.zero_rpow hα.ne', sub_zero, mul_div_assoc]

/-- Translated radial integrability on `Metric.ball x δ` for `0 < α`. -/
theorem integrableOn_norm_sub_rpow_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (x : E) (δ : ℝ) :
    IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ))) (Metric.ball x δ) μ := by
  rw [show (fun y : E ↦ ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ))) =
        fun y : E ↦ ‖y - x‖ ^ (α - (Module.finrank ℝ E : ℝ)) from
      funext fun _ ↦ congrArg (· ^ _) (norm_sub_rev _ _),
    ← integrable_indicator_iff measurableSet_ball,
    indicator_ball_sub_eq x δ (fun h : E ↦ ‖h‖ ^ (α - (Module.finrank ℝ E : ℝ)))]
  exact ((integrableOn_norm_rpow_ball μ hα δ).integrable_indicator
    measurableSet_ball).comp_add_right (-x)

/-- Translated polar ball radial integral on `Metric.ball x δ` for `0 < α` and `0 < δ`. -/
theorem setIntegral_norm_sub_rpow_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (x : E) :
    ∫ y in Metric.ball x δ, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ =
      μ.toSphere.real Set.univ * δ ^ α / α := by
  rw [show (fun y : E ↦ ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ))) =
        fun y : E ↦ ‖y - x‖ ^ (α - (Module.finrank ℝ E : ℝ)) from
      funext fun _ ↦ congrArg (· ^ _) (norm_sub_rev _ _),
    ← integral_indicator measurableSet_ball,
    indicator_ball_sub_eq x δ (fun h : E ↦ ‖h‖ ^ (α - (Module.finrank ℝ E : ℝ))),
    integral_add_right_eq_self (μ := μ)
      ((Metric.ball (0 : E) δ).indicator fun h : E ↦ ‖h‖ ^ (α - (Module.finrank ℝ E : ℝ))) (-x),
    integral_indicator measurableSet_ball, setIntegral_norm_rpow_ball μ hα hδ]

end PolarBallHelpers

/-! ### Pointwise `s → 1⁻` ball difference-quotient limit -/

section PointwiseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem div_norm_rpow_le {q s C a : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {z : E}
    (ha0 : 0 ≤ a) (ha : a ≤ C * ‖z‖ ^ q) :
    a / ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) ≤
      C * ‖z‖ ^ (q * (1 - s) - (Module.finrank ℝ E : ℝ)) := by
  by_cases hz : z = 0
  · subst hz; simp only [norm_zero, Real.zero_rpow hq.ne', mul_zero] at ha
    rw [le_antisymm ha ha0, zero_div]; positivity
  · have hnp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    exact (div_le_div_of_nonneg_right ha (Real.rpow_nonneg hnp.le _)).trans_eq <| by
      rw [mul_div_assoc, ← Real.rpow_sub hnp]; congr 2; ring

private theorem abs_rpow_sub_abs_rpow_le {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    abs (|a| ^ q - |b| ^ q) ≤ q * (|a| + |b|) ^ (q - 1) * |a - b| := by
  have hkey : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ^ q - u ^ q ≤ q * (u + v) ^ (q - 1) * (v - u) := by
    intro u v hu huv; rcases huv.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
        (fun t : ℝ ↦ q * t ^ (q - 1)) hlt
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
        (fun _ ht ↦ by
          simpa using Real.hasDerivAt_rpow_const (p := q) (Or.inl (lt_of_le_of_lt hu ht.1).ne'))
      rw [show v ^ q - u ^ q = q * c ^ (q - 1) * (v - u) by
        have hvu := sub_ne_zero.mpr hlt.ne'; field_simp [hvu] at hslope; linarith]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hu.trans hc.1.le) (by linarith [hc.2]) (sub_nonneg.mpr hq))
        (by linarith)) (sub_nonneg.mpr huv)
  rcases le_total |a| |b| with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr
      (Real.rpow_le_rpow (abs_nonneg a) hab (by linarith))), neg_sub]
    exact (hkey _ _ (abs_nonneg a) hab).trans (mul_le_mul_of_nonneg_left
      (by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub b a)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)))
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hba (by linarith)))]
    exact (hkey _ _ (abs_nonneg b) hba).trans <| by
      rw [add_comm |b| |a|]
      exact mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub a b)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))

private theorem integrableOn_and_setIntegral_linearModel [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {q s δ : ℝ} (hq : 0 < q) (hs : s < 1) (hδ : 0 < δ)
    (v : E) :
    IntegrableOn
        (fun h : E ↦ |⟪v, h⟫_ℝ| ^ q / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
        (Metric.ball (0 : E) δ) μ ∧
      (1 - s) * ∫ h in Metric.ball (0 : E) δ,
          |⟪v, h⟫_ℝ| ^ q / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) ∂μ =
        sphericalMomentConst μ q / q * ‖v‖ ^ q * δ ^ (q * (1 - s)) := by
  have hα : 0 < q * (1 - s) := mul_pos hq (sub_pos.mpr hs)
  have hint : IntegrableOn
      (fun h : E ↦ |⟪v, h⟫_ℝ| ^ q / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
      (Metric.ball (0 : E) δ) μ := by
    refine ((integrableOn_norm_rpow_ball μ hα δ).const_mul (‖v‖ ^ q)).mono'
      ((((continuous_const.inner continuous_id).abs.measurable).pow_const q).div
        (continuous_norm.measurable.pow_const _)).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact div_norm_rpow_le hq (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
      ((Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm v h) hq.le).trans_eq
        (Real.mul_rpow (norm_nonneg v) (norm_nonneg h)))
  refine ⟨hint, ?_⟩
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  have hinner : EqOn
      (fun t : ℝ ↦ t ^ (Module.finrank ℝ E - 1) •
        ∫ θ : Metric.sphere (0 : E) 1,
          |⟪v, t • (θ : E)⟫_ℝ| ^ q / ‖t • (θ : E)‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)
            ∂μ.toSphere)
      (fun t : ℝ ↦ (sphericalMomentConst μ q * ‖v‖ ^ q) * t ^ (q * (1 - s) - 1))
      (Set.Ioo 0 δ) := fun t ht ↦ by
    dsimp only
    have hpt : ∀ θ : Metric.sphere (0 : E) 1,
        |⟪v, t • (θ : E)⟫_ℝ| ^ q / ‖t • (θ : E)‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) =
          t ^ (q * (1 - s) - (Module.finrank ℝ E : ℝ)) * |⟪v, (θ : E)⟫_ℝ| ^ q := fun θ ↦ by
      rw [inner_smul_right, abs_mul, abs_of_pos ht.1, Real.mul_rpow ht.1.le (abs_nonneg _),
        norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg ht.1.le,
        mul_div_right_comm, ← Real.rpow_sub ht.1]; congr 2; ring
    simp_rw [hpt]; rw [integral_const_mul, integral_abs_inner_rpow_toSphere μ hq v, smul_eq_mul]
    have hpow : t ^ (Module.finrank ℝ E - 1) * t ^ (q * (1 - s) - (Module.finrank ℝ E : ℝ)) =
        t ^ (q * (1 - s) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht.1, Nat.cast_sub Module.finrank_pos, Nat.cast_one]
      congr 1; ring
    linarith [show t ^ (Module.finrank ℝ E - 1) *
        (t ^ (q * (1 - s) - (Module.finrank ℝ E : ℝ)) * (sphericalMomentConst μ q * ‖v‖ ^ q)) =
        (sphericalMomentConst μ q * ‖v‖ ^ q) *
          (t ^ (Module.finrank ℝ E - 1) * t ^ (q * (1 - s) - (Module.finrank ℝ E : ℝ))) by ring,
      congrArg ((sphericalMomentConst μ q * ‖v‖ ^ q) * ·) hpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
    integral_rpow (Or.inl (by linarith : -1 < q * (1 - s) - 1)),
    show q * (1 - s) - 1 + 1 = q * (1 - s) by ring, Real.zero_rpow hα.ne', sub_zero]
  field_simp [(sub_pos.mpr hs).ne', hq.ne']

omit [FiniteDimensional ℝ E] in
private theorem exteriorAnnulus_bound (μ : Measure E) {q r δ s : ℝ} (hq : 0 < q) (hs0 : 0 < s)
    (hs1 : s < 1) (hδ_pos : 0 < δ) (hδ_lt_1 : δ < 1) {f : E → ℝ} {x : E}
    (hdiff_int : IntegrableOn (fun y ↦ |f x - f y| ^ q) (Metric.ball x r) μ)
    (hg_meas : AEStronglyMeasurable
      (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
      (μ.restrict (Metric.ball x r))) :
    IntegrableOn
        (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
        (Metric.ball x r \ Metric.ball x δ) μ ∧
      (1 - s) * innerDiffIntegral μ (Metric.ball x r \ Metric.ball x δ) s q f x ≤
        (1 - s) * δ ^ (-((Module.finrank ℝ E : ℝ) + q)) *
          ∫ y in Metric.ball x r, |f x - f y| ^ q ∂μ := by
  set g : E → ℝ := fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)
  have h_dom :=
    (hdiff_int.mono_set (sdiff_subset : Metric.ball x r \ Metric.ball x δ ⊆ _)).const_mul
      (δ ^ (-((Module.finrank ℝ E : ℝ) + q)))
  have h_pt : ∀ y ∈ Metric.ball x r \ Metric.ball x δ,
      g y ≤ δ ^ (-((Module.finrank ℝ E : ℝ) + q)) * |f x - f y| ^ q := fun y hy ↦ by
    have hdist_ge : δ ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < δ := hy.2; rw [dist_eq_norm, norm_sub_rev] at hnot
      exact le_of_not_gt hnot
    have hpow_ge : δ ^ ((Module.finrank ℝ E : ℝ) + q) ≤
        ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) :=
      (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt_1.le (by nlinarith)).trans
        (Real.rpow_le_rpow hδ_pos.le hdist_ge (by positivity))
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos hδ_pos _) hpow_ge).trans_eq
      (by rw [Real.rpow_neg hδ_pos.le, div_eq_inv_mul])
  have hmeas_ann : MeasurableSet (Metric.ball x r \ Metric.ball x δ) :=
    measurableSet_ball.diff measurableSet_ball
  have hg_int : IntegrableOn g (Metric.ball x r \ Metric.ball x δ) μ :=
    h_dom.mono' (hg_meas.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
      ((ae_restrict_iff' hmeas_ann).mpr (ae_of_all _ fun y hy ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))]; exact h_pt y hy))
  refine ⟨hg_int, ?_⟩
  rw [innerDiffIntegral_def]
  have h1 : ∫ y in Metric.ball x r \ Metric.ball x δ, g y ∂μ ≤
      δ ^ (-((Module.finrank ℝ E : ℝ) + q)) * ∫ y in Metric.ball x r, |f x - f y| ^ q ∂μ :=
    (setIntegral_mono_on hg_int h_dom hmeas_ann h_pt).trans <| by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hdiff_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Eventually.of_forall sdiff_subset)) (Real.rpow_nonneg hδ_pos.le _)
  linarith [mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hs1).le]

private theorem innerBall_linearization_bound [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {q δ s ε : ℝ} (hq : 1 ≤ q) (hs1 : s < 1)
    (hδ_pos : 0 < δ) (hδ_lt_1 : δ < 1) (hε_pos : 0 < ε) {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hg_meas : AEStronglyMeasurable
      (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
      (μ.restrict (Metric.ball x δ)))
    (happrox : ∀ y ∈ Metric.ball x δ, |f y - f x - f' (y - x)| ≤ ε * ‖y - x‖) :
    IntegrableOn
        (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
        (Metric.ball x δ) μ ∧
      |(1 - s) * innerDiffIntegral μ (Metric.ball x δ) s q f x -
        sphericalMomentConst μ q / q * ‖f'‖ ^ q * δ ^ (q * (1 - s))| ≤
        (2 * ‖f'‖ + ε) ^ (q - 1) * ε * μ.toSphere.real Set.univ := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hα : 0 < q * (1 - s) := mul_pos hq_pos h1s_pos
  set v : E := (InnerProductSpace.toDual ℝ E).symm f'
  have hv_apply : ∀ h : E, f' h = ⟪v, h⟫_ℝ := fun _ ↦ (InnerProductSpace.toDual_symm_apply).symm
  have hv_norm : ‖v‖ = ‖f'‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map f'
  set g : E → ℝ := fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)
  set F : E → ℝ := fun h ↦ |⟪v, h⟫_ℝ| ^ q / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)
  set g_lin : E → ℝ := fun y ↦ F (y - x)
  have hg_in_int : IntegrableOn g (Metric.ball x δ) μ := by
    refine ((integrableOn_norm_sub_rpow_ball μ hα x δ).const_mul ((‖f'‖ + ε) ^ q)).mono' hg_meas
      ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun y hy ↦ ?_))
    rw [Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
    have habs : |f x - f y| ≤ (‖f'‖ + ε) * ‖x - y‖ := by
      have hop : |f' (y - x)| ≤ ‖f'‖ * ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using f'.le_opNorm (y - x)
      rw [abs_sub_comm, norm_sub_rev]
      linarith [happrox y hy, abs_sub_abs_le_abs_sub (f y - f x) (f' (y - x))]
    exact div_norm_rpow_le hq_pos (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
      ((Real.rpow_le_rpow (abs_nonneg _) habs hq_pos.le).trans_eq
        (Real.mul_rpow (by positivity) (norm_nonneg _)))
  obtain ⟨hlin0_int, hlin0_eq⟩ := integrableOn_and_setIntegral_linearModel μ hq_pos hs1 hδ_pos v
  have hlin_int : IntegrableOn g_lin (Metric.ball x δ) μ := by
    rw [← integrable_indicator_iff measurableSet_ball, indicator_ball_sub_eq x δ F]
    exact (hlin0_int.integrable_indicator measurableSet_ball).comp_add_right (-x)
  have hlin_eq : (1 - s) * ∫ y in Metric.ball x δ, g_lin y ∂μ =
      sphericalMomentConst μ q / q * ‖f'‖ ^ q * δ ^ (q * (1 - s)) := by
    rw [← integral_indicator measurableSet_ball, indicator_ball_sub_eq x δ F,
      integral_add_right_eq_self (μ := μ) ((Metric.ball (0 : E) δ).indicator F) (-x),
      integral_indicator measurableSet_ball, hlin0_eq, hv_norm]
  refine ⟨hg_in_int, ?_⟩
  rw [innerDiffIntegral_def, ← hlin_eq, ← mul_sub, ← integral_sub hg_in_int hlin_int,
    abs_mul, abs_of_pos h1s_pos]
  set K : ℝ := q * (2 * ‖f'‖ + ε) ^ (q - 1) * ε
  have hpt_err : ∀ y ∈ Metric.ball x δ,
      |g y - g_lin y| ≤ K * ‖x - y‖ ^ (q * (1 - s) - (Module.finrank ℝ E : ℝ)) := fun y hy ↦ by
    have hop : |f' (y - x)| ≤ ‖f'‖ * ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using f'.le_opNorm (y - x)
    have hsum : |f y - f x| + |f' (y - x)| ≤ (2 * ‖f'‖ + ε) * ‖y - x‖ := by
      linarith [happrox y hy, abs_sub_abs_le_abs_sub (f y - f x) (f' (y - x))]
    have hnum : abs (|f x - f y| ^ q - |f' (y - x)| ^ q) ≤ K * ‖x - y‖ ^ q := by
      rw [abs_sub_comm (f x) (f y)]
      refine (abs_rpow_sub_abs_rpow_le hq (f y - f x) (f' (y - x))).trans <|
        (mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hsum (sub_nonneg.mpr hq)) hq_pos.le)
          (happrox y hy) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), norm_sub_rev]
      by_cases hyx : y = x
      · subst hyx; simp [Real.zero_rpow hq_pos.ne']
      · have hnp : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
        calc q * ((2 * ‖f'‖ + ε) ^ (q - 1) * ‖x - y‖ ^ (q - 1)) * (ε * ‖x - y‖)
            = K * (‖x - y‖ ^ (q - 1) * ‖x - y‖) := by ring
          _ = K * ‖x - y‖ ^ q := by rw [← Real.rpow_add_one hnp, sub_add_cancel]
    rw [show |g y - g_lin y| = abs (|f x - f y| ^ q - |f' (y - x)| ^ q) /
          ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q) by
      simp only [g, g_lin, F, ← hv_apply, norm_sub_rev y x, ← sub_div, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]]
    exact div_norm_rpow_le hq_pos (by positivity) (abs_nonneg _) hnum
  have hnorm_int : |∫ y in Metric.ball x δ, (g y - g_lin y) ∂μ| ≤
      K * (μ.toSphere.real Set.univ * δ ^ (q * (1 - s)) / (q * (1 - s))) :=
    calc |∫ y in Metric.ball x δ, (g y - g_lin y) ∂μ|
        ≤ ∫ y in Metric.ball x δ, |g y - g_lin y| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun y ↦ g y - g_lin y
      _ ≤ ∫ y in Metric.ball x δ, K * ‖x - y‖ ^ (q * (1 - s) - (Module.finrank ℝ E : ℝ)) ∂μ :=
          setIntegral_mono_on (hg_in_int.sub hlin_int).abs
            ((integrableOn_norm_sub_rpow_ball μ hα x δ).const_mul K) measurableSet_ball hpt_err
      _ = K * (μ.toSphere.real Set.univ * δ ^ (q * (1 - s)) / (q * (1 - s))) := by
          rw [integral_const_mul, setIntegral_norm_sub_rpow_ball μ hα hδ_pos x]
  calc (1 - s) * |∫ y in Metric.ball x δ, (g y - g_lin y) ∂μ|
      ≤ (1 - s) * (K * (μ.toSphere.real Set.univ * δ ^ (q * (1 - s)) / (q * (1 - s)))) :=
        mul_le_mul_of_nonneg_left hnorm_int h1s_pos.le
    _ = ((2 * ‖f'‖ + ε) ^ (q - 1) * ε * μ.toSphere.real Set.univ) * δ ^ (q * (1 - s)) := by
        simp only [K]; field_simp [hq_pos.ne', h1s_pos.ne']
    _ ≤ (2 * ‖f'‖ + ε) ^ (q - 1) * ε * μ.toSphere.real Set.univ := by
        simpa using mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hδ_pos.le hδ_lt_1.le hα.le) (by positivity)

/-- **Pointwise `s → 1⁻` ball difference-quotient limit for Fréchet differentiable functions**:
if `f ∈ L^q(B(x, r))` (`1 ≤ q`) is Fréchet differentiable at `x` with derivative `f'`, then
`(1 - s) * innerDiffIntegral μ (Metric.ball x r) s q f x → sphericalMomentConst μ q / q * ‖f'‖ ^ q`
as `s → 1⁻`. -/
theorem tendsto_innerDiffIntegral_ball_of_hasFDerivAt [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf_Lp : MemLp f (ENNReal.ofReal q) (μ.restrict (Metric.ball x r)))
    (hf_deriv : HasFDerivAt f f' x) :
    Tendsto (fun s ↦ (1 - s) * innerDiffIntegral μ (Metric.ball x r) s q f x)
      (𝓝[<] 1) (𝓝 (sphericalMomentConst μ q / q * ‖f'‖ ^ q)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  set L : ℝ := sphericalMomentConst μ q / q * ‖f'‖ ^ q
  have : IsFiniteMeasure (μ.restrict (Metric.ball x r)) :=
    ⟨by simpa using measure_ball_lt_top (μ := μ) (x := x) (r := r)⟩
  have hdiff_int : IntegrableOn (fun y ↦ |f x - f y| ^ q) (Metric.ball x r) μ := by
    simpa only [IntegrableOn, Pi.sub_apply, ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
      ((memLp_const (f x)).sub hf_Lp).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  set C_ext : ℝ := ∫ y in Metric.ball x r, |f x - f y| ^ q ∂μ
  rw [Metric.tendsto_nhds]; intro η hη
  set M : ℝ := (2 * ‖f'‖ + 1) ^ (q - 1) * μ.toSphere.real Set.univ + 1
  have hM_pos : 0 < M := by positivity
  set ε : ℝ := min 1 (η / (3 * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη (by positivity))
  have hε_bound : (2 * ‖f'‖ + ε) ^ (q - 1) * ε * μ.toSphere.real Set.univ < η / 3 := by
    have h1 : (2 * ‖f'‖ + ε) ^ (q - 1) ≤ (2 * ‖f'‖ + 1) ^ (q - 1) :=
      Real.rpow_le_rpow (by positivity) (by linarith [min_le_left 1 (η / (3 * M))])
        (sub_nonneg.mpr hq)
    calc (2 * ‖f'‖ + ε) ^ (q - 1) * ε * μ.toSphere.real Set.univ
        ≤ ((2 * ‖f'‖ + 1) ^ (q - 1) * μ.toSphere.real Set.univ) * ε := by
          rw [mul_right_comm ((2 * ‖f'‖ + 1) ^ (q - 1))]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hε_pos.le)
            ENNReal.toReal_nonneg
      _ < M * ε := mul_lt_mul_of_pos_right (by linarith) hε_pos
      _ ≤ M * (η / (3 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = η / 3 := by field_simp [hM_pos.ne']
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hf_deriv.isLittleO.bound hε_pos)
  set δ : ℝ := min (min r 1) δ₀ / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hδ_lt_r : δ < r := by linarith [hδ_def, (min_le_left (min r 1) δ₀).trans (min_le_left r 1)]
  have hδ_lt_1 : δ < 1 := by linarith [hδ_def, (min_le_left (min r 1) δ₀).trans (min_le_right r 1)]
  have happrox : ∀ y ∈ Metric.ball x δ, |f y - f x - f' (y - x)| ≤ ε * ‖y - x‖ := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using
      hδ₀ (lt_trans hy (by linarith [hδ_def, min_le_right (min r 1) δ₀]))
  have h_ext_ev : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      (1 - s) * δ ^ (-((Module.finrank ℝ E : ℝ) + q)) * C_ext < η / 3 := by
    have h0 := (by fun_prop : Continuous fun s : ℝ ↦
      (1 - s) * δ ^ (-((Module.finrank ℝ E : ℝ) + q)) * C_ext).tendsto 1
    simp only [sub_self, zero_mul] at h0
    exact (h0.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by linarith))
  have h_lin_ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), |L * δ ^ (q * (1 - s)) - L| < η / 3 := by
    have hcont : Continuous fun s : ℝ ↦ L * δ ^ (q * (1 - s)) :=
      continuous_const.mul (continuous_const.rpow
        (continuous_const.mul (continuous_const.sub continuous_id)) fun _ ↦ Or.inl hδ_pos.ne')
    have h0 := hcont.tendsto 1; simp only [sub_self, mul_zero, Real.rpow_zero, mul_one] at h0
    filter_upwards [(Metric.tendsto_nhds.mp (h0.mono_left nhdsWithin_le_nhds))
      (η / 3) (by linarith)] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h_ext_ev, h_lin_ev] with s hs h_ext_lt h_lin_lt
  have hg_meas : AEStronglyMeasurable
      (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))
      (μ.restrict (Metric.ball x r)) := by
    have h2 : Measurable fun y : E ↦ (‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))⁻¹ :=
      (((measurable_const.sub measurable_id).norm).pow_const _).inv
    rw [show (fun y ↦ |f x - f y| ^ q / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q)) =
        fun y ↦ |f x - f y| ^ q * (‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * q))⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact hdiff_int.aestronglyMeasurable.mul h2.aestronglyMeasurable
  obtain ⟨hg_ann_int, h_ext_le⟩ :=
    exteriorAnnulus_bound μ hq_pos hs.1 hs.2 hδ_pos hδ_lt_1 hdiff_int hg_meas
  have h_in_sub : Metric.ball x δ ⊆ Metric.ball x r := Metric.ball_subset_ball hδ_lt_r.le
  obtain ⟨hg_in_int, h_in_err⟩ := innerBall_linearization_bound μ hq hs.2 hδ_pos hδ_lt_1 hε_pos
    (hg_meas.mono_measure (Measure.restrict_mono h_in_sub le_rfl)) happrox
  have hsplit : innerDiffIntegral μ (Metric.ball x r) s q f x =
      innerDiffIntegral μ (Metric.ball x δ) s q f x +
        innerDiffIntegral μ (Metric.ball x r \ Metric.ball x δ) s q f x := by
    simp only [innerDiffIntegral_def]
    rw [← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_ball) hg_in_int hg_ann_int,
      union_sdiff_cancel h_in_sub]
  have h_ext_nn : 0 ≤ (1 - s) * innerDiffIntegral μ (Metric.ball x r \ Metric.ball x δ) s q f x :=
    mul_nonneg (sub_pos.mpr hs.2).le (innerDiffIntegral_nonneg _ _ _ _ _ _)
  set A := (1 - s) * innerDiffIntegral μ (Metric.ball x δ) s q f x
  set B := (1 - s) * innerDiffIntegral μ (Metric.ball x r \ Metric.ball x δ) s q f x
  rw [Real.dist_eq, hsplit, mul_add, show A + B - L = (A - L * δ ^ (q * (1 - s))) +
    (L * δ ^ (q * (1 - s)) - L) + B by ring]
  have htri : |A - L * δ ^ (q * (1 - s)) + (L * δ ^ (q * (1 - s)) - L) + B| ≤
      |A - L * δ ^ (q * (1 - s))| + |L * δ ^ (q * (1 - s)) - L| + |B| :=
    (abs_add_le _ B).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_of_nonneg h_ext_nn] at htri
  linarith

/-- Pointwise `s → 1⁻` ball difference-quotient limit for `ContDiffOn ℝ 1 f Ω` on any ball whose
closure lies in `Ω`. -/
theorem tendsto_innerDiffIntegral_ball_of_contDiffOn [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {q r : ℝ}
    (hq : 1 ≤ q) (hr : 0 < r) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) {x : E}
    (hx : x ∈ Ω) (hball : Metric.closedBall x r ⊆ Ω) :
    Tendsto (fun s ↦ (1 - s) * innerDiffIntegral μ (Metric.ball x r) s q f x)
      (𝓝[<] 1) (𝓝 (sphericalMomentConst μ q / q * ‖fderiv ℝ f x‖ ^ q)) := by
  have hderiv := ((hf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
  have hcb := hf.continuousOn.mono hball
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcb
  have : IsFiniteMeasure (μ.restrict (Metric.ball x r)) :=
    ⟨by simpa using measure_ball_lt_top (μ := μ) (x := x) (r := r)⟩
  exact tendsto_innerDiffIntegral_ball_of_hasFDerivAt μ hq hr
    (MemLp.of_bound
      ((hcb.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      C ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun y hy ↦
        hC y (Metric.ball_subset_closedBall hy)))) hderiv

end PointwiseLimit

end FractionalSobolev
