module

public import PaperLib.Statistics.ExponentialFamily.AlphaMaximization
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Linear Mixture and Exponential Linear Mixture Families

Coordinate-free theory of linear mixture (LM) families and exponential linear mixture (ELM)
families on finite-dimensional real inner product spaces. Given a canonical kernel density
`k₀ : E → Y → ℝ` and a mixing probability measure `τ` on continuous linear operators `F →L[ℝ] E`,
a linear mixture density is `y ↦ ∫ ℓ, k₀ (ℓ ξ) y ∂τ`. All theorems are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Core definitions: `ProbabilityTheory.linearMixtureDensity`, `ProbabilityTheory.lmCondWeight`,
  `ProbabilityTheory.lmMarginalWeight`, `ProbabilityTheory.lmAdjointGradA`,
  `ProbabilityTheory.lmWeightedGradA`, `ProbabilityTheory.lmRegLogRatioObj`,
  `ProbabilityTheory.IsDirectionallyContinuousOn`,
  `ProbabilityTheory.ContinuousOn.isDirectionallyContinuousOn`,
  `ProbabilityTheory.exists_isDirectionallyContinuousOn_witness`.
- Basic LM properties: `ProbabilityTheory.image_subset_interior_euclidNatDomain_of_surjective`,
  `ProbabilityTheory.linearMixtureDensity_pos`, `ProbabilityTheory.lmCondWeight_nonneg`,
  `ProbabilityTheory.lmMarginalWeight_nonneg`, `ProbabilityTheory.lmCondWeight_integral_eq`,
  `ProbabilityTheory.integrable_lmCondWeight_prod`, `ProbabilityTheory.integrable_lmMarginalWeight`,
  `ProbabilityTheory.integral_lmMarginalWeight_eq_one`, `ProbabilityTheory.lmMarginalWeight_pos`.
- Monotonic decrease conditions: `ProbabilityTheory.lm_pointwise_logRatio_ge`,
  `ProbabilityTheory.lm_logRatio_ge_sum`, `ProbabilityTheory.lm_monotonic_decrease_of_tau_and_xi`,
  `ProbabilityTheory.lmRegLogRatioObj_self`,
  `ProbabilityTheory.lm_xi_cond_of_isMaxOn_regLogRatioObj`.
- Core ELM argmax equivalence: `ProbabilityTheory.lmRegLogRatioObj_sub_ge_inner`,
  `ProbabilityTheory.isMaxOn_lmRegLogRatioObj_of_eq`,
  `ProbabilityTheory.eq_of_isMaxOn_lmRegLogRatioObj`,
  `ProbabilityTheory.isMaxOn_lmRegLogRatioObj_iff`,
  `ProbabilityTheory.inner_sub_lmWeightedGradA_pos`,
  `ProbabilityTheory.injOn_lmWeightedGradA`.
-/

public section

open MeasureTheory Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Core definitions -/

section CoreDefinitions

variable {Y : Type*} {E : Type*} {F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Linear mixture density `y ↦ ∫ ℓ, k₀ (ℓ ξ) y ∂τ` obtained by integrating a canonical kernel
`k₀ : E → Y → ℝ` against a mixing measure `τ` on continuous linear operators `F →L[ℝ] E`. -/
noncomputable def linearMixtureDensity [MeasurableSpace (F →L[ℝ] E)]
    (k₀ : E → Y → ℝ) (τ : Measure (F →L[ℝ] E)) (ξ : F) (y : Y) : ℝ :=
  ∫ ℓ, k₀ (ℓ ξ) y ∂τ

lemma linearMixtureDensity_def [MeasurableSpace (F →L[ℝ] E)]
    (k₀ : E → Y → ℝ) (τ : Measure (F →L[ℝ] E)) (ξ : F) :
    linearMixtureDensity k₀ τ ξ = fun y ↦ ∫ ℓ, k₀ (ℓ ξ) y ∂τ := by rfl

@[simp, grind =] lemma linearMixtureDensity_apply [MeasurableSpace (F →L[ℝ] E)]
    (k₀ : E → Y → ℝ) (τ : Measure (F →L[ℝ] E)) (ξ : F) (y : Y) :
    linearMixtureDensity k₀ τ ξ y = ∫ ℓ, k₀ (ℓ ξ) y ∂τ := by rfl

/-- Conditional operator weight
`φ(ℓ, y) = φCheck y * (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y)` combining an observation
weight `φCheck` with the posterior density of `ℓ` given `y`. -/
noncomputable def lmCondWeight [MeasurableSpace (F →L[ℝ] E)]
    (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E)) (ξ₀ : F) (φCheck : Y → ℝ)
    (ℓ : F →L[ℝ] E) (y : Y) : ℝ :=
  φCheck y * (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y)

lemma lmCondWeight_def [MeasurableSpace (F →L[ℝ] E)]
    (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E)) (ξ₀ : F) (φCheck : Y → ℝ) (ℓ : F →L[ℝ] E) :
    lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ =
      fun y ↦ φCheck y * (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) := by rfl

@[simp, grind =] lemma lmCondWeight_apply [MeasurableSpace (F →L[ℝ] E)]
    (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E)) (ξ₀ : F) (φCheck : Y → ℝ)
    (ℓ : F →L[ℝ] E) (y : Y) :
    lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y =
      φCheck y * (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) := by rfl

/-- Marginal operator weight `φ̃(ℓ) = ∫ y, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y ∂ν`. -/
noncomputable def lmMarginalWeight [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    (ν : Measure Y) (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E)) (ξ₀ : F)
    (φCheck : Y → ℝ) (ℓ : F →L[ℝ] E) : ℝ :=
  ∫ y, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y ∂ν

lemma lmMarginalWeight_def [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    (ν : Measure Y) (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E)) (ξ₀ : F) (φCheck : Y → ℝ) :
    lmMarginalWeight ν k₀ τ₀ ξ₀ φCheck =
      fun ℓ ↦ ∫ y, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y ∂ν := by rfl

@[simp, grind =] lemma lmMarginalWeight_apply [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    (ν : Measure Y) (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E)) (ξ₀ : F)
    (φCheck : Y → ℝ) (ℓ : F →L[ℝ] E) :
    lmMarginalWeight ν k₀ τ₀ ξ₀ φCheck ℓ =
      ∫ y, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y ∂ν := by rfl

/-- Pulled-back exponential-family mean parameter `∇_ξ (A ∘ ℓ)(ξ) = ℓ† (euclidExpMean ν h S (ℓ ξ))`
for a continuous linear operator `ℓ : F →L[ℝ] E`. -/
noncomputable def lmAdjointGradA [MeasurableSpace Y] [CompleteSpace E] [CompleteSpace F]
    (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ℓ : F →L[ℝ] E) (ξ : F) : F :=
  ContinuousLinearMap.adjoint ℓ (euclidExpMean ν h S (ℓ ξ))

lemma lmAdjointGradA_def [MeasurableSpace Y] [CompleteSpace E] [CompleteSpace F]
    (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ℓ : F →L[ℝ] E) :
    lmAdjointGradA ν h S ℓ =
      fun ξ ↦ ContinuousLinearMap.adjoint ℓ (euclidExpMean ν h S (ℓ ξ)) := by rfl

@[simp, grind =] lemma lmAdjointGradA_apply [MeasurableSpace Y] [CompleteSpace E] [CompleteSpace F]
    (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ℓ : F →L[ℝ] E) (ξ : F) :
    lmAdjointGradA ν h S ℓ ξ =
      ContinuousLinearMap.adjoint ℓ (euclidExpMean ν h S (ℓ ξ)) := by rfl

/-- Weighted average `ξ ↦ ∫ ℓ, w ℓ • lmAdjointGradA ν h S ℓ ξ ∂τ₀` of the pulled-back
exponential-family mean parameters against operator weight `w` and mixing measure `τ₀`. -/
noncomputable def lmWeightedGradA [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    [CompleteSpace E] [CompleteSpace F]
    (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (τ₀ : Measure (F →L[ℝ] E))
    (w : (F →L[ℝ] E) → ℝ) (ξ : F) : F :=
  ∫ ℓ, w ℓ • lmAdjointGradA ν h S ℓ ξ ∂τ₀

lemma lmWeightedGradA_def [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    [CompleteSpace E] [CompleteSpace F]
    (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (τ₀ : Measure (F →L[ℝ] E))
    (w : (F →L[ℝ] E) → ℝ) :
    lmWeightedGradA ν h S τ₀ w = fun ξ ↦ ∫ ℓ, w ℓ • lmAdjointGradA ν h S ℓ ξ ∂τ₀ := by rfl

@[simp, grind =] lemma lmWeightedGradA_apply [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    [CompleteSpace E] [CompleteSpace F]
    (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (τ₀ : Measure (F →L[ℝ] E))
    (w : (F →L[ℝ] E) → ℝ) (ξ : F) :
    lmWeightedGradA ν h S τ₀ w ξ = ∫ ℓ, w ℓ • lmAdjointGradA ν h S ℓ ξ ∂τ₀ := by rfl

/-- Regularized log-ratio maximization objective for a linear mixture family with operator weight
`φ` and regularization weight `b₀`. -/
noncomputable def lmRegLogRatioObj [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    (ν : Measure Y) (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E))
    (φ : (F →L[ℝ] E) → Y → ℝ) (b₀ : (F →L[ℝ] E) → ℝ) (ξ₀ ξ : F) : ℝ :=
  ∫ y, (∫ ℓ, (φ ℓ y + b₀ ℓ * k₀ (ℓ ξ₀) y) *
    Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν

lemma lmRegLogRatioObj_def [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    (ν : Measure Y) (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E))
    (φ : (F →L[ℝ] E) → Y → ℝ) (b₀ : (F →L[ℝ] E) → ℝ) (ξ₀ : F) :
    lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀ =
      fun ξ ↦ ∫ y, (∫ ℓ, (φ ℓ y + b₀ ℓ * k₀ (ℓ ξ₀) y) *
        Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν := by rfl

@[simp, grind =] lemma lmRegLogRatioObj_apply [MeasurableSpace Y] [MeasurableSpace (F →L[ℝ] E)]
    (ν : Measure Y) (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E))
    (φ : (F →L[ℝ] E) → Y → ℝ) (b₀ : (F →L[ℝ] E) → ℝ) (ξ₀ ξ : F) :
    lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀ ξ =
      ∫ y, (∫ ℓ, (φ ℓ y + b₀ ℓ * k₀ (ℓ ξ₀) y) *
        Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν := by rfl

end CoreDefinitions

section DirectionalContinuity

variable {F : Type*} {G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]

/-- A map `g : F → G` is directionally continuous on `O ⊆ F` if for every `ξ ∈ O` and every unit
vector `x ∈ F`, `g (ξ + t • x) → g ξ` as `t → 0⁺`. -/
def IsDirectionallyContinuousOn (g : F → G) (O : Set F) : Prop :=
  ∀ ξ ∈ O, ∀ x : F, ‖x‖ = 1 → Tendsto (fun t : ℝ ↦ g (ξ + t • x)) (𝓝[>] 0) (𝓝 (g ξ))

lemma isDirectionallyContinuousOn_def (g : F → G) (O : Set F) :
    IsDirectionallyContinuousOn g O =
      (∀ ξ ∈ O, ∀ x : F, ‖x‖ = 1 → Tendsto (fun t : ℝ ↦ g (ξ + t • x)) (𝓝[>] 0) (𝓝 (g ξ))) := by
  rfl

@[simp, grind =] lemma isDirectionallyContinuousOn_iff (g : F → G) (O : Set F) :
    IsDirectionallyContinuousOn g O ↔
      ∀ ξ ∈ O, ∀ x : F, ‖x‖ = 1 → Tendsto (fun t : ℝ ↦ g (ξ + t • x)) (𝓝[>] 0) (𝓝 (g ξ)) := by
  rfl

/-- Any map continuous on an open set `O` is directionally continuous on `O`. -/
theorem ContinuousOn.isDirectionallyContinuousOn {g : F → G} {O : Set F}
    (hg : ContinuousOn g O) (hO : IsOpen O) : IsDirectionallyContinuousOn g O := by
  intro ξ hξ x _
  have hc : Continuous (fun t : ℝ ↦ ξ + t • x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact ((hg.continuousAt (hO.mem_nhds hξ)).tendsto.comp
    (by simpa using hc.tendsto 0)).mono_left nhdsWithin_le_nhds

/-- Non-vacuity witness for `IsDirectionallyContinuousOn`. -/
theorem exists_isDirectionallyContinuousOn_witness :
    IsDirectionallyContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ioo 0 2) :=
  ContinuousOn.isDirectionallyContinuousOn (continuous_pow 2).continuousOn isOpen_Ioo
end DirectionalContinuity

/-! ### Basic LM properties and surjective linear images -/

section BasicLM

variable {Y : Type*} {E : Type*} {F : Type*}
  [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The image of an open subset `O ⊆ F` under a surjective continuous linear operator
`ℓ : F →L[ℝ] E` lying inside `euclidNatDomain ν h S` is contained in its interior. -/
theorem image_subset_interior_euclidNatDomain_of_surjective
    [CompleteSpace E] [CompleteSpace F]
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    {O : Set F} (hO : IsOpen O) {ℓ : F →L[ℝ] E} (hsurj : Function.Surjective ℓ)
    (hsub : ℓ '' O ⊆ euclidNatDomain ν h S) :
    ℓ '' O ⊆ interior (euclidNatDomain ν h S) :=
  interior_maximal hsub (ℓ.isOpenMap hsurj O hO)

omit [MeasurableSpace Y] in
/-- A linear mixture density is strictly positive at `y` whenever the canonical kernel is
`τ`-a.e. strictly positive and integrable against a nonzero measure `τ`. -/
lemma linearMixtureDensity_pos [MeasurableSpace (F →L[ℝ] E)]
    {k₀ : E → Y → ℝ} {τ : Measure (F →L[ℝ] E)} [NeZero τ] {ξ : F} {y : Y}
    (hint : Integrable (fun ℓ ↦ k₀ (ℓ ξ) y) τ)
    (hpos : ∀ᵐ ℓ ∂τ, 0 < k₀ (ℓ ξ) y) :
    0 < linearMixtureDensity k₀ τ ξ y := by
  rw [linearMixtureDensity_apply]
  have hnn : 0 ≤ᵐ[τ] fun ℓ ↦ k₀ (ℓ ξ) y := hpos.mono fun _ h ↦ h.le
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support (fun ℓ ↦ k₀ (ℓ ξ) y) =ᵐ[τ] Set.univ := by
    filter_upwards [hpos] with ℓ hℓ
    exact ⟨fun _ ↦ mem_univ ℓ, fun _ ↦ hℓ.ne'⟩
  rw [measure_congr hsupp]
  exact pos_iff_ne_zero.mpr (NeZero.ne (τ Set.univ))

omit [MeasurableSpace Y] in
/-- Nonnegativity of the conditional operator weight `lmCondWeight`. -/
lemma lmCondWeight_nonneg [MeasurableSpace (F →L[ℝ] E)]
    {k₀ : E → Y → ℝ} {τ₀ : Measure (F →L[ℝ] E)} {ξ₀ : F} {φCheck : Y → ℝ}
    {ℓ : F →L[ℝ] E} {y : Y}
    (hφ : 0 ≤ φCheck y) (hk : 0 ≤ k₀ (ℓ ξ₀) y) (hmix : 0 ≤ linearMixtureDensity k₀ τ₀ ξ₀ y) :
    0 ≤ lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y := by
  rw [lmCondWeight_apply]
  exact mul_nonneg hφ (div_nonneg hk hmix)

/-- Nonnegativity of the marginal operator weight `lmMarginalWeight`. -/
lemma lmMarginalWeight_nonneg [MeasurableSpace (F →L[ℝ] E)]
    {ν : Measure Y} {k₀ : E → Y → ℝ} {τ₀ : Measure (F →L[ℝ] E)} {ξ₀ : F}
    {φCheck : Y → ℝ} {ℓ : F →L[ℝ] E}
    (hnn : ∀ᵐ y ∂ν, 0 ≤ lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y) :
    0 ≤ lmMarginalWeight ν k₀ τ₀ ξ₀ φCheck ℓ := by
  rw [lmMarginalWeight_apply]
  exact integral_nonneg_of_ae hnn

omit [MeasurableSpace Y] in
/-- Integrating the conditional operator weight over `ℓ` recovers `φCheck y`. -/
lemma lmCondWeight_integral_eq [MeasurableSpace (F →L[ℝ] E)]
    {k₀ : E → Y → ℝ} {τ₀ : Measure (F →L[ℝ] E)} {ξ₀ : F} {φCheck : Y → ℝ} {y : Y}
    (hmix : linearMixtureDensity k₀ τ₀ ξ₀ y ≠ 0) :
    ∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y ∂τ₀ = φCheck y := by
  have hrew : (fun ℓ ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y) =
      fun ℓ ↦ (φCheck y / linearMixtureDensity k₀ τ₀ ξ₀ y) * k₀ (ℓ ξ₀) y := by
    ext ℓ; rw [lmCondWeight_apply]; ring
  rw [hrew, integral_const_mul, ← linearMixtureDensity_apply, div_mul_cancel₀ _ hmix]

/-- Joint integrability of `lmCondWeight` on `Y × (F →L[ℝ] E)` with respect to `ν.prod τ₀`. -/
theorem integrable_lmCondWeight_prod [MeasurableSpace (F →L[ℝ] E)]
    {ν : Measure Y} {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {k₀ : E → Y → ℝ} {ξ₀ : F} {φCheck : Y → ℝ}
    (hφ_nn : ∀ y, 0 ≤ φCheck y) (hφ_int : Integrable φCheck ν)
    (hk_nn : ∀ (ℓ : F →L[ℝ] E) y, 0 ≤ k₀ (ℓ ξ₀) y)
    (hmeas : AEStronglyMeasurable
      (fun p : Y × (F →L[ℝ] E) ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck p.2 p.1) (ν.prod τ₀))
    (hmix_pos : ∀ᵐ y ∂ν, 0 < linearMixtureDensity k₀ τ₀ ξ₀ y)
    (hk_int : ∀ᵐ y ∂ν, Integrable (fun ℓ ↦ k₀ (ℓ ξ₀) y) τ₀) :
    Integrable (fun p : Y × (F →L[ℝ] E) ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck p.2 p.1) (ν.prod τ₀) := by
  refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · filter_upwards [hmix_pos, hk_int] with y hy hky
    have hrew : (fun ℓ ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y) =
        fun ℓ ↦ (φCheck y / linearMixtureDensity k₀ τ₀ ξ₀ y) * k₀ (ℓ ξ₀) y := by
      ext ℓ; rw [lmCondWeight_apply]; ring
    rw [hrew]; exact hky.const_mul _
  · refine hφ_int.congr ?_
    filter_upwards [hmix_pos] with y hy
    have hnorm : (fun ℓ ↦ ‖lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y‖) =
        fun ℓ ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y := by
      ext ℓ; exact Real.norm_of_nonneg (lmCondWeight_nonneg (hφ_nn y) (hk_nn ℓ y) hy.le)
    rw [hnorm, lmCondWeight_integral_eq hy.ne']

/-- Integrability of the marginal operator weight `lmMarginalWeight` with respect to `τ₀`. -/
theorem integrable_lmMarginalWeight [MeasurableSpace (F →L[ℝ] E)]
    {ν : Measure Y} [SFinite ν] {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {k₀ : E → Y → ℝ} {ξ₀ : F} {φCheck : Y → ℝ}
    (hprod : Integrable
      (fun p : Y × (F →L[ℝ] E) ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck p.2 p.1) (ν.prod τ₀)) :
    Integrable (lmMarginalWeight ν k₀ τ₀ ξ₀ φCheck) τ₀ := by
  rw [lmMarginalWeight_def]
  exact hprod.integral_prod_right

/-- The marginal operator weight `lmMarginalWeight` integrates to `1` whenever `φCheck` does. -/
theorem integral_lmMarginalWeight_eq_one [MeasurableSpace (F →L[ℝ] E)]
    {ν : Measure Y} [SFinite ν] {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {k₀ : E → Y → ℝ} {ξ₀ : F} {φCheck : Y → ℝ}
    (hφ_one : ∫ y, φCheck y ∂ν = 1)
    (hprod : Integrable
      (fun p : Y × (F →L[ℝ] E) ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck p.2 p.1) (ν.prod τ₀))
    (hmix_pos : ∀ᵐ y ∂ν, 0 < linearMixtureDensity k₀ τ₀ ξ₀ y) :
    ∫ ℓ, lmMarginalWeight ν k₀ τ₀ ξ₀ φCheck ℓ ∂τ₀ = 1 := by
  rw [lmMarginalWeight_def, ← integral_prod_symm _ hprod, integral_prod _ hprod]
  calc
    ∫ y, ∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y ∂τ₀ ∂ν
      = ∫ y, φCheck y ∂ν := integral_congr_ae <| hmix_pos.mono fun y hy ↦
          lmCondWeight_integral_eq hy.ne'
    _ = 1 := hφ_one

/-- Strict positivity of `lmMarginalWeight` at `ℓ` whenever `k₀ (ℓ ξ₀)` is strictly positive,
the mixture density is `ν`-a.e. positive, `lmCondWeight` is integrable in `y`, and `φCheck` is a
nonnegative function with positive integral. -/
theorem lmMarginalWeight_pos [MeasurableSpace (F →L[ℝ] E)]
    {ν : Measure Y} {k₀ : E → Y → ℝ} {τ₀ : Measure (F →L[ℝ] E)} {ξ₀ : F}
    {φCheck : Y → ℝ} {ℓ : F →L[ℝ] E}
    (hφ_nn : ∀ y, 0 ≤ φCheck y) (hφ_int : Integrable φCheck ν) (hφ_pos : 0 < ∫ y, φCheck y ∂ν)
    (hk_pos : ∀ y, 0 < k₀ (ℓ ξ₀) y)
    (hmix_pos : ∀ᵐ y ∂ν, 0 < linearMixtureDensity k₀ τ₀ ξ₀ y)
    (hint : Integrable (lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ) ν) :
    0 < lmMarginalWeight ν k₀ τ₀ ξ₀ φCheck ℓ := by
  rw [lmMarginalWeight_apply]
  have hnn : 0 ≤ᵐ[ν] lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ :=
    hmix_pos.mono fun y hy ↦ lmCondWeight_nonneg (hφ_nn y) (hk_pos y).le hy.le
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp_φ : 0 < ν (Function.support φCheck) :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hφ_nn) hφ_int).mp hφ_pos
  have hsub : Function.support φCheck ∩ {y | 0 < linearMixtureDensity k₀ τ₀ ξ₀ y} ⊆
      Function.support (lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ) := by
    intro y ⟨hyφ, hymix⟩
    simp only [Function.mem_support, ne_eq, lmCondWeight_apply] at hyφ ⊢
    exact mul_ne_zero hyφ (div_ne_zero (hk_pos y).ne' hymix.ne')
  have hnull : ν {y | ¬ 0 < linearMixtureDensity k₀ τ₀ ξ₀ y} = 0 := ae_iff.mp hmix_pos
  have heq : ν (Function.support φCheck ∩ {y | 0 < linearMixtureDensity k₀ τ₀ ξ₀ y}) =
      ν (Function.support φCheck) := by
    have hunion : Function.support φCheck ⊆
        (Function.support φCheck ∩ {y | 0 < linearMixtureDensity k₀ τ₀ ξ₀ y}) ∪
          {y | ¬ 0 < linearMixtureDensity k₀ τ₀ ξ₀ y} := by
      intro y hy
      by_cases h : 0 < linearMixtureDensity k₀ τ₀ ξ₀ y
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc
      ν (Function.support φCheck)
        ≤ ν ((Function.support φCheck ∩ {y | 0 < linearMixtureDensity k₀ τ₀ ξ₀ y}) ∪
            {y | ¬ 0 < linearMixtureDensity k₀ τ₀ ξ₀ y}) := measure_mono hunion
      _ ≤ ν (Function.support φCheck ∩ {y | 0 < linearMixtureDensity k₀ τ₀ ξ₀ y}) +
            ν {y | ¬ 0 < linearMixtureDensity k₀ τ₀ ξ₀ y} := measure_union_le _ _
      _ = ν (Function.support φCheck ∩ {y | 0 < linearMixtureDensity k₀ τ₀ ξ₀ y}) := by
          rw [hnull, add_zero]
  exact lt_of_lt_of_le (heq ▸ hsupp_φ) (measure_mono hsub)

end BasicLM

/-! ### Monotonic decrease conditions for linear mixture families -/

section MonotonicDecrease

variable {Y : Type*} {E : Type*} {F : Type*}
  [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace (F →L[ℝ] E)]

omit [MeasurableSpace Y] in
/-- Pointwise Jensen lower bound for the log-ratio of two linear mixture densities with equivalent
mixing measures `τ = τ₀.withDensity (ENNReal.ofReal ∘ D)`. -/
theorem lm_pointwise_logRatio_ge
    {k₀ : E → Y → ℝ} {τ τ₀ : Measure (F →L[ℝ] E)} {D : (F →L[ℝ] E) → ℝ}
    {ξ₀ ξ : F} {y : Y}
    (hD_meas : Measurable D) (hD_pos : ∀ᵐ ℓ ∂τ₀, 0 < D ℓ)
    (hτ_eq : τ = τ₀.withDensity (fun ℓ ↦ ENNReal.ofReal (D ℓ)))
    (hk₀_pos : ∀ᵐ ℓ ∂τ₀, 0 < k₀ (ℓ ξ₀) y) (hk_pos : ∀ᵐ ℓ ∂τ₀, 0 < k₀ (ℓ ξ) y)
    (hk₀_int : Integrable (fun ℓ ↦ k₀ (ℓ ξ₀) y) τ₀)
    (hk_int : Integrable (fun ℓ ↦ k₀ (ℓ ξ) y) τ)
    (hmix₀_pos : 0 < linearMixtureDensity k₀ τ₀ ξ₀ y)
    (hmix_pos : 0 < linearMixtureDensity k₀ τ ξ y)
    (hlog_int : Integrable (fun ℓ ↦
      (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) *
        Real.log ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ)) τ₀) :
    ∫ ℓ, (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) *
        Real.log ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) ∂τ₀ ≤
      Real.log (linearMixtureDensity k₀ τ ξ y / linearMixtureDensity k₀ τ₀ ξ₀ y) := by
  set M₀ := linearMixtureDensity k₀ τ₀ ξ₀ y
  set M := linearMixtureDensity k₀ τ ξ y
  set R := M / M₀
  have hR_pos : 0 < R := div_pos hmix_pos hmix₀_pos
  have hq_int : Integrable (fun ℓ ↦ k₀ (ℓ ξ₀) y / M₀) τ₀ := hk₀_int.div_const M₀
  have hq_one : ∫ ℓ, k₀ (ℓ ξ₀) y / M₀ ∂τ₀ = 1 := by
    rw [integral_div, ← linearMixtureDensity_apply, div_self hmix₀_pos.ne']
  have hDk_int : Integrable (fun ℓ ↦ D ℓ * k₀ (ℓ ξ) y) τ₀ := by
    rw [hτ_eq] at hk_int
    have hnn_eq : (fun ℓ ↦ ENNReal.ofReal (D ℓ)) = fun ℓ ↦ (Real.toNNReal (D ℓ) : ENNReal) := by
      ext ℓ; rfl
    rw [hnn_eq] at hk_int
    have h1 := (integrable_withDensity_iff_integrable_smul₀
      hD_meas.real_toNNReal.aemeasurable).mp hk_int
    refine h1.congr ?_
    filter_upwards [hD_pos] with ℓ hℓ
    simp only [NNReal.smul_def, Real.coe_toNNReal _ hℓ.le, smul_eq_mul]
  have hM_eq : ∫ ℓ, D ℓ * k₀ (ℓ ξ) y ∂τ₀ = M := by
    have h1 : M = ∫ ℓ, k₀ (ℓ ξ) y ∂(τ₀.withDensity (fun ℓ ↦ ENNReal.ofReal (D ℓ))) := by
      simp only [M, linearMixtureDensity_apply, hτ_eq]
    rw [h1, integral_withDensity_eq_integral_toReal_smul hD_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hD_pos] with ℓ hℓ
    simp only [ENNReal.toReal_ofReal hℓ.le, smul_eq_mul]
  have hqr_int :
      Integrable (fun ℓ ↦ (k₀ (ℓ ξ₀) y / M₀) * ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ)) τ₀ := by
    refine (hDk_int.div_const M₀).congr ?_
    filter_upwards [hk₀_pos] with ℓ hℓ
    field_simp [hℓ.ne', hmix₀_pos.ne']
  have hqr_eq : ∫ ℓ, (k₀ (ℓ ξ₀) y / M₀) * ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) ∂τ₀ = R := by
    have hcongr : ∫ ℓ, (k₀ (ℓ ξ₀) y / M₀) * ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) ∂τ₀ =
        ∫ ℓ, D ℓ * k₀ (ℓ ξ) y / M₀ ∂τ₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hk₀_pos] with ℓ hℓ
      field_simp [hℓ.ne', hmix₀_pos.ne']
    rw [hcongr, integral_div, hM_eq]
  have hpt : ∀ᵐ ℓ ∂τ₀,
      (k₀ (ℓ ξ₀) y / M₀) * Real.log ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) -
        (k₀ (ℓ ξ₀) y / M₀) * Real.log R ≤
      (1 / R) * ((k₀ (ℓ ξ₀) y / M₀) * ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ)) -
        (k₀ (ℓ ξ₀) y / M₀) := by
    filter_upwards [hD_pos, hk₀_pos, hk_pos] with ℓ hD hk₀ hk
    have hr_pos : 0 < (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ := mul_pos (div_pos hk hk₀) hD
    have hlog_ineq : Real.log (((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) / R) ≤
        ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) / R - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hr_pos hR_pos)
    rw [Real.log_div hr_pos.ne' hR_pos.ne'] at hlog_ineq
    have hq_nn : 0 ≤ k₀ (ℓ ξ₀) y / M₀ := div_nonneg hk₀.le hmix₀_pos.le
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq hq_nn
    linarith [show (k₀ (ℓ ξ₀) y / M₀) * (((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) / R - 1) =
      (1 / R) * ((k₀ (ℓ ξ₀) y / M₀) * ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ)) -
        (k₀ (ℓ ξ₀) y / M₀) from by ring]
  have hint_lhs : Integrable (fun ℓ ↦
      (k₀ (ℓ ξ₀) y / M₀) * Real.log ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) -
        (k₀ (ℓ ξ₀) y / M₀) * Real.log R) τ₀ :=
    hlog_int.sub (hq_int.mul_const _)
  have hint_rhs : Integrable (fun ℓ ↦
      (1 / R) * ((k₀ (ℓ ξ₀) y / M₀) * ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ)) -
        (k₀ (ℓ ξ₀) y / M₀)) τ₀ :=
    (hqr_int.const_mul _).sub hq_int
  have hineq := integral_mono_ae hint_lhs hint_rhs hpt
  rw [integral_sub hlog_int (hq_int.mul_const _), integral_mul_const, hq_one, one_mul,
    integral_sub (hqr_int.const_mul _) hq_int, integral_const_mul, hqr_eq, hq_one,
    one_div_mul_cancel hR_pos.ne', sub_self] at hineq
  linarith

/-- Integral lower bound decomposing the log-ratio of linear mixture densities into the sum of
a mixing-measure Radon-Nikodym term and a conditional kernel log-ratio term. -/
theorem lm_logRatio_ge_sum
    {ν : Measure Y} {k₀ : E → Y → ℝ} {τ τ₀ : Measure (F →L[ℝ] E)}
    {D : (F →L[ℝ] E) → ℝ} {φCheck : Y → ℝ} {ξ₀ ξ : F}
    (hφ_nn : ∀ y, 0 ≤ φCheck y)
    (hD_meas : Measurable D) (hD_pos : ∀ᵐ ℓ ∂τ₀, 0 < D ℓ)
    (hτ_eq : τ = τ₀.withDensity (fun ℓ ↦ ENNReal.ofReal (D ℓ)))
    (hk₀_pos : ∀ᵐ y ∂ν, ∀ᵐ ℓ ∂τ₀, 0 < k₀ (ℓ ξ₀) y)
    (hk_pos : ∀ᵐ y ∂ν, ∀ᵐ ℓ ∂τ₀, 0 < k₀ (ℓ ξ) y)
    (hk₀_int : ∀ᵐ y ∂ν, Integrable (fun ℓ ↦ k₀ (ℓ ξ₀) y) τ₀)
    (hk_int : ∀ᵐ y ∂ν, Integrable (fun ℓ ↦ k₀ (ℓ ξ) y) τ)
    (hmix₀_pos : ∀ᵐ y ∂ν, 0 < linearMixtureDensity k₀ τ₀ ξ₀ y)
    (hmix_pos : ∀ᵐ y ∂ν, 0 < linearMixtureDensity k₀ τ ξ y)
    (hlogD_int_inner : ∀ᵐ y ∂ν,
      Integrable (fun ℓ ↦ (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) * Real.log (D ℓ)) τ₀)
    (hlogK_int_inner : ∀ᵐ y ∂ν, Integrable (fun ℓ ↦
      (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) *
        Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y)) τ₀)
    (hlogD_int : Integrable (fun y ↦
      ∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (D ℓ) ∂τ₀) ν)
    (hlogK_int : Integrable (fun y ↦
      ∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y *
        Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ν)
    (hmix_log_int : Integrable (fun y ↦
      φCheck y * Real.log (linearMixtureDensity k₀ τ ξ y / linearMixtureDensity k₀ τ₀ ξ₀ y)) ν) :
    (∫ y, (∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (D ℓ) ∂τ₀) ∂ν) +
      (∫ y, (∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y *
        Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν) ≤
      ∫ y, φCheck y *
        Real.log (linearMixtureDensity k₀ τ ξ y / linearMixtureDensity k₀ τ₀ ξ₀ y) ∂ν := by
  rw [← integral_add hlogD_int hlogK_int]
  refine integral_mono_ae (hlogD_int.add hlogK_int) hmix_log_int ?_
  filter_upwards [hk₀_pos, hk_pos, hk₀_int, hk_int, hmix₀_pos, hmix_pos,
    hlogD_int_inner, hlogK_int_inner] with y hk₀y hky hk₀iy hkiy hm₀y hmy hlDy hlKy
  have hlog_comb : Integrable (fun ℓ ↦
      (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) *
        Real.log ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ)) τ₀ := by
    refine (hlKy.add hlDy).congr ?_
    filter_upwards [hD_pos, hk₀y, hky] with ℓ hD hk₀ hk
    dsimp only [Pi.add_apply]
    rw [Real.log_mul (div_pos hk hk₀).ne' hD.ne', mul_add]
  have hpt := lm_pointwise_logRatio_ge hD_meas hD_pos hτ_eq hk₀y hky hk₀iy hkiy hm₀y hmy hlog_comb
  have hsplit : (∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (D ℓ) ∂τ₀) +
      (∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) =
      φCheck y * ∫ ℓ, (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) *
        Real.log ((k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) * D ℓ) ∂τ₀ := by
    have h1 : (fun ℓ ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (D ℓ)) =
        fun ℓ ↦ φCheck y * ((k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) * Real.log (D ℓ)) := by
      ext ℓ; rw [lmCondWeight_apply]; ring
    have h2 : (fun ℓ ↦ lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y)) =
        fun ℓ ↦ φCheck y * ((k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) *
          Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y)) := by
      ext ℓ; rw [lmCondWeight_apply]; ring
    rw [h1, h2, integral_const_mul, integral_const_mul, ← mul_add,
      ← integral_add hlDy hlKy]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hD_pos, hk₀y, hky] with ℓ hD hk₀ hk
    rw [Real.log_mul (div_pos hk hk₀).ne' hD.ne']; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left hpt (hφ_nn y)

/-- Monotonic decrease condition for linear mixture families: if both the Radon-Nikodym update
condition on `τ` and the conditional kernel log-ratio condition on `ξ` are nonnegative, then the
linear mixture log-ratio integral is nonnegative. -/
theorem lm_monotonic_decrease_of_tau_and_xi
    {ν : Measure Y} {k₀ : E → Y → ℝ} {τ τ₀ : Measure (F →L[ℝ] E)}
    {D : (F →L[ℝ] E) → ℝ} {φCheck : Y → ℝ} {ξ₀ ξ : F}
    (hφ_nn : ∀ y, 0 ≤ φCheck y)
    (hD_meas : Measurable D) (hD_pos : ∀ᵐ ℓ ∂τ₀, 0 < D ℓ)
    (hτ_eq : τ = τ₀.withDensity (fun ℓ ↦ ENNReal.ofReal (D ℓ)))
    (hk₀_pos : ∀ᵐ y ∂ν, ∀ᵐ ℓ ∂τ₀, 0 < k₀ (ℓ ξ₀) y)
    (hk_pos : ∀ᵐ y ∂ν, ∀ᵐ ℓ ∂τ₀, 0 < k₀ (ℓ ξ) y)
    (hk₀_int : ∀ᵐ y ∂ν, Integrable (fun ℓ ↦ k₀ (ℓ ξ₀) y) τ₀)
    (hk_int : ∀ᵐ y ∂ν, Integrable (fun ℓ ↦ k₀ (ℓ ξ) y) τ)
    (hmix₀_pos : ∀ᵐ y ∂ν, 0 < linearMixtureDensity k₀ τ₀ ξ₀ y)
    (hmix_pos : ∀ᵐ y ∂ν, 0 < linearMixtureDensity k₀ τ ξ y)
    (hlogD_int_inner : ∀ᵐ y ∂ν,
      Integrable (fun ℓ ↦ (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) * Real.log (D ℓ)) τ₀)
    (hlogK_int_inner : ∀ᵐ y ∂ν, Integrable (fun ℓ ↦
      (k₀ (ℓ ξ₀) y / linearMixtureDensity k₀ τ₀ ξ₀ y) *
        Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y)) τ₀)
    (hlogD_int : Integrable (fun y ↦
      ∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (D ℓ) ∂τ₀) ν)
    (hlogK_int : Integrable (fun y ↦
      ∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y *
        Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ν)
    (hmix_log_int : Integrable (fun y ↦
      φCheck y * Real.log (linearMixtureDensity k₀ τ ξ y / linearMixtureDensity k₀ τ₀ ξ₀ y)) ν)
    (hτ_cond : 0 ≤ ∫ y, (∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y * Real.log (D ℓ) ∂τ₀) ∂ν)
    (hξ_cond : 0 ≤ ∫ y, (∫ ℓ, lmCondWeight k₀ τ₀ ξ₀ φCheck ℓ y *
      Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν) :
    0 ≤ ∫ y, φCheck y *
      Real.log (linearMixtureDensity k₀ τ ξ y / linearMixtureDensity k₀ τ₀ ξ₀ y) ∂ν :=
  (add_nonneg hτ_cond hξ_cond).trans <|
    lm_logRatio_ge_sum hφ_nn hD_meas hD_pos hτ_eq hk₀_pos hk_pos hk₀_int hk_int
      hmix₀_pos hmix_pos hlogD_int_inner hlogK_int_inner hlogD_int hlogK_int hmix_log_int

/-- The regularized log-ratio objective vanishes at the reference parameter `ξ₀`. -/
lemma lmRegLogRatioObj_self
    (ν : Measure Y) (k₀ : E → Y → ℝ) (τ₀ : Measure (F →L[ℝ] E))
    (φ : (F →L[ℝ] E) → Y → ℝ) (b₀ : (F →L[ℝ] E) → ℝ) (ξ₀ : F) :
    lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀ ξ₀ = 0 := by
  rw [lmRegLogRatioObj_apply]
  have hzero : ∀ (ℓ : F →L[ℝ] E) (y : Y),
      Real.log (k₀ (ℓ ξ₀) y / k₀ (ℓ ξ₀) y) = 0 := fun ℓ y ↦ by
    by_cases h : k₀ (ℓ ξ₀) y = 0
    · simp [h]
    · simp [div_self h]
  simp [hzero]

/-- Any maximizer `ξ ∈ O` of the regularized log-ratio objective `lmRegLogRatioObj` over a set `O`
containing `ξ₀` satisfies the nonnegativity condition on the unregularized log-ratio integral. -/
theorem lm_xi_cond_of_isMaxOn_regLogRatioObj
    {ν : Measure Y} [SFinite ν] {k₀ : E → Y → ℝ} {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {φ : (F →L[ℝ] E) → Y → ℝ} {b₀ : (F →L[ℝ] E) → ℝ} {O : Set F} {ξ₀ ξ : F}
    (hξ₀ : ξ₀ ∈ O) (hmax : IsMaxOn (lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀) O ξ)
    (hb₀ : ∀ ℓ, 0 ≤ b₀ ℓ)
    (hk₀_pdf : ∀ᵐ ℓ ∂τ₀, (∀ y, 0 < k₀ (ℓ ξ₀) y) ∧
      Integrable (k₀ (ℓ ξ₀)) ν ∧ ∫ y, k₀ (ℓ ξ₀) y ∂ν = 1)
    (hk_pdf : ∀ᵐ ℓ ∂τ₀, (∀ y, 0 < k₀ (ℓ ξ) y) ∧
      Integrable (k₀ (ℓ ξ)) ν ∧ ∫ y, k₀ (ℓ ξ) y ∂ν = 1)
    (hφ_log_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦
      φ p.2 p.1 * Real.log (k₀ (p.2 ξ) p.1 / k₀ (p.2 ξ₀) p.1)) (ν.prod τ₀))
    (hb_log_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦
      b₀ p.2 * k₀ (p.2 ξ₀) p.1 * Real.log (k₀ (p.2 ξ) p.1 / k₀ (p.2 ξ₀) p.1)) (ν.prod τ₀)) :
    0 ≤ ∫ y, (∫ ℓ, φ ℓ y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν := by
  have hobj_nn : 0 ≤ lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀ ξ := by
    have h : lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀ ξ₀ ≤ lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀ ξ :=
      hmax hξ₀
    rwa [lmRegLogRatioObj_self] at h
  have hsum_eq : lmRegLogRatioObj ν k₀ τ₀ φ b₀ ξ₀ ξ =
      (∫ y, (∫ ℓ, φ ℓ y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν) +
        ∫ y, (∫ ℓ, b₀ ℓ * k₀ (ℓ ξ₀) y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν := by
    have hadd_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦
        φ p.2 p.1 * Real.log (k₀ (p.2 ξ) p.1 / k₀ (p.2 ξ₀) p.1) +
          b₀ p.2 * k₀ (p.2 ξ₀) p.1 * Real.log (k₀ (p.2 ξ) p.1 / k₀ (p.2 ξ₀) p.1)) (ν.prod τ₀) :=
      hφ_log_int.add hb_log_int
    rw [lmRegLogRatioObj_apply, ← integral_prod _ hφ_log_int, ← integral_prod _ hb_log_int,
      ← integral_add hφ_log_int hb_log_int, integral_prod _ hadd_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun ℓ ↦ ?_)
    ring
  have hkl_nonpos : ∫ y, (∫ ℓ, b₀ ℓ * k₀ (ℓ ξ₀) y *
      Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂τ₀) ∂ν ≤ 0 := by
    rw [← integral_prod _ hb_log_int, integral_prod_symm _ hb_log_int]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hk₀_pdf, hk_pdf, hb_log_int.prod_left_ae] with ℓ hk₀ hk hℓ_int
    have hpt : ∀ y, b₀ ℓ * k₀ (ℓ ξ₀) y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ≤
        b₀ ℓ * (k₀ (ℓ ξ) y - k₀ (ℓ ξ₀) y) := fun y ↦ by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hk.1 y) (hk₀.1 y))
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hb₀ ℓ) (hk₀.1 y).le)
      calc
        b₀ ℓ * k₀ (ℓ ξ₀) y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y)
          ≤ b₀ ℓ * k₀ (ℓ ξ₀) y * (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y - 1) := hmul
        _ = b₀ ℓ * (k₀ (ℓ ξ) y - k₀ (ℓ ξ₀) y) := by
          field_simp [(hk₀.1 y).ne']
    have hrhs_int : Integrable (fun y ↦ b₀ ℓ * (k₀ (ℓ ξ) y - k₀ (ℓ ξ₀) y)) ν :=
      (hk.2.1.sub hk₀.2.1).const_mul (b₀ ℓ)
    calc
      ∫ y, b₀ ℓ * k₀ (ℓ ξ₀) y * Real.log (k₀ (ℓ ξ) y / k₀ (ℓ ξ₀) y) ∂ν
        ≤ ∫ y, b₀ ℓ * (k₀ (ℓ ξ) y - k₀ (ℓ ξ₀) y) ∂ν := integral_mono hℓ_int hrhs_int hpt
      _ = b₀ ℓ * ((∫ y, k₀ (ℓ ξ) y ∂ν) - ∫ y, k₀ (ℓ ξ₀) y ∂ν) := by
        rw [integral_const_mul, integral_sub hk.2.1 hk₀.2.1]
      _ = 0 := by rw [hk.2.2, hk₀.2.2, sub_self, mul_zero]
  linarith

end MonotonicDecrease

/-! ### Core ELM argmax equivalence -/

section CoreELMArgmax

variable {Y : Type*} {E : Type*} {F : Type*}
  [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace (F →L[ℝ] E)] [BorelSpace (F →L[ℝ] E)]

omit [MeasurableSpace (F →L[ℝ] E)] [BorelSpace (F →L[ℝ] E)] in
/-- Continuity of `ℓ ↦ lmAdjointGradA ν h S ℓ ξ` on the open set where `ℓ ξ` lies in the
interior of the natural parameter domain. -/
private lemma continuousOn_lmAdjointGradA_op
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) (ξ : F) :
    ContinuousOn (fun ℓ : F →L[ℝ] E ↦ lmAdjointGradA ν h S ℓ ξ)
      {ℓ : F →L[ℝ] E | ℓ ξ ∈ interior (euclidNatDomain ν h S)} := by
  have h1 : ContinuousOn (fun ℓ : F →L[ℝ] E ↦ ContinuousLinearMap.adjoint ℓ)
      {ℓ | ℓ ξ ∈ interior (euclidNatDomain ν h S)} :=
    ContinuousLinearMap.adjoint.continuous.continuousOn
  have h2 : ContinuousOn (fun ℓ : F →L[ℝ] E ↦ euclidExpMean ν h S (ℓ ξ))
      {ℓ | ℓ ξ ∈ interior (euclidNatDomain ν h S)} :=
    (continuousOn_euclidExpMean hh_meas hh_nn hS).comp
      (ContinuousLinearMap.apply ℝ E ξ).continuous.continuousOn (fun _ hℓ ↦ hℓ)
  simpa only [lmAdjointGradA_apply] using ContinuousOn.clm_apply h1 h2

/-- `AEStronglyMeasurable` of `ℓ ↦ lmAdjointGradA ν h S ℓ ξ` whenever `ℓ ξ` lies a.e. in the
interior of the natural parameter domain. -/
lemma aestronglyMeasurable_lmAdjointGradA
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {τ₀ : Measure (F →L[ℝ] E)} {ξ : F}
    (hξ : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S)) :
    AEStronglyMeasurable (fun ℓ : F →L[ℝ] E ↦ lmAdjointGradA ν h S ℓ ξ) τ₀ := by
  set U : Set (F →L[ℝ] E) := {ℓ | ℓ ξ ∈ interior (euclidNatDomain ν h S)}
  have hU_open : IsOpen U :=
    isOpen_interior.preimage (ContinuousLinearMap.apply ℝ E ξ).continuous
  have hcont : ContinuousOn (fun ℓ : F →L[ℝ] E ↦ lmAdjointGradA ν h S ℓ ξ) U :=
    continuousOn_lmAdjointGradA_op hh_meas hh_nn hS ξ
  have hmeas_ind : AEStronglyMeasurable
      (U.indicator (fun ℓ : F →L[ℝ] E ↦ lmAdjointGradA ν h S ℓ ξ)) τ₀ :=
    (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
      (hcont.aestronglyMeasurable hU_open.measurableSet)
  refine hmeas_ind.congr ?_
  filter_upwards [hξ] with ℓ hℓ
  exact Set.indicator_of_mem (s := U) hℓ _

omit [FiniteDimensional ℝ F] in
/-- `AEStronglyMeasurable` of `ℓ ↦ euclidLogPartition ν h S (ℓ ξ)` whenever `ℓ ξ` lies a.e. in
the interior of the natural parameter domain. -/
lemma aestronglyMeasurable_euclidLogPartition_apply
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {τ₀ : Measure (F →L[ℝ] E)} {ξ : F}
    (hξ : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S)) :
    AEStronglyMeasurable (fun ℓ : F →L[ℝ] E ↦ euclidLogPartition ν h S (ℓ ξ)) τ₀ := by
  set U : Set (F →L[ℝ] E) := {ℓ | ℓ ξ ∈ interior (euclidNatDomain ν h S)}
  have hU_open : IsOpen U :=
    isOpen_interior.preimage (ContinuousLinearMap.apply ℝ E ξ).continuous
  have hA_cont : ContinuousOn (euclidLogPartition ν h S) (interior (euclidNatDomain ν h S)) :=
    fun _ hζ ↦
      (hasGradientAt_euclidLogPartition hh_meas hh_nn hS hζ).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun ℓ : F →L[ℝ] E ↦ euclidLogPartition ν h S (ℓ ξ)) U :=
    hA_cont.comp (ContinuousLinearMap.apply ℝ E ξ).continuous.continuousOn (fun _ hℓ ↦ hℓ)
  have hmeas_ind : AEStronglyMeasurable
      (U.indicator (fun ℓ : F →L[ℝ] E ↦ euclidLogPartition ν h S (ℓ ξ))) τ₀ :=
    (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
      (hcont.aestronglyMeasurable hU_open.measurableSet)
  refine hmeas_ind.congr ?_
  filter_upwards [hξ] with ℓ hℓ
  exact Set.indicator_of_mem (s := U) hℓ _

omit [FiniteDimensional ℝ F] in
/-- Joint `AEStronglyMeasurable` of `(y, ℓ) ↦ euclidExpPDF ν h S (ℓ ξ) y` on `ν.prod τ₀`. -/
lemma aestronglyMeasurable_euclidExpPDF_prod
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {τ₀ : Measure (F →L[ℝ] E)} {ξ : F}
    (hξ : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S)) :
    AEStronglyMeasurable
      (fun p : Y × (F →L[ℝ] E) ↦ euclidExpPDF ν h S (p.2 ξ) p.1) (ν.prod τ₀) := by
  have h1 : AEStronglyMeasurable (fun p : Y × (F →L[ℝ] E) ↦ h p.1) (ν.prod τ₀) :=
    (hh_meas.comp measurable_fst).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun p : Y × (F →L[ℝ] E) ↦ ⟪p.2 ξ, S p.1⟫) (ν.prod τ₀) := by
    have hpair : Measurable (fun p : Y × (F →L[ℝ] E) ↦ (p.2 ξ, S p.1)) :=
      ((ContinuousLinearMap.apply ℝ E ξ).continuous.measurable.comp measurable_snd).prodMk
        (hS.comp measurable_fst)
    exact (continuous_inner.measurable.comp hpair).aestronglyMeasurable
  have h3 : AEStronglyMeasurable
      (fun p : Y × (F →L[ℝ] E) ↦ euclidLogPartition ν h S (p.2 ξ)) (ν.prod τ₀) :=
    (aestronglyMeasurable_euclidLogPartition_apply hh_meas hh_nn hS hξ).comp_snd
  have hexp : AEStronglyMeasurable
      (fun p : Y × (F →L[ℝ] E) ↦ Real.exp (⟪p.2 ξ, S p.1⟫ - euclidLogPartition ν h S (p.2 ξ)))
      (ν.prod τ₀) :=
    Real.continuous_exp.comp_aestronglyMeasurable (h2.sub h3)
  refine (h1.mul hexp).congr (ae_of_all _ fun p ↦ ?_)
  simp only [Pi.mul_apply, euclidExpPDF_apply]

omit [FiniteDimensional ℝ F] in
/-- Joint `AEStronglyMeasurable` of
`(y, ℓ) ↦ Real.log (euclidExpPDF (ℓ ξ') y / euclidExpPDF (ℓ ξ) y)` on `ν.prod τ₀`. -/
private lemma aestronglyMeasurable_log_ratio_prod
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ y, 0 < h y)
    {S : Y → E} (hS : Measurable S) {τ₀ : Measure (F →L[ℝ] E)} {ξ ξ' : F}
    (hξ : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S))
    (hξ' : ∀ᵐ ℓ ∂τ₀, ℓ ξ' ∈ interior (euclidNatDomain ν h S)) :
    AEStronglyMeasurable (fun p : Y × (F →L[ℝ] E) ↦
      Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ) p.1)) (ν.prod τ₀) := by
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  have h1 : AEStronglyMeasurable
      (fun p : Y × (F →L[ℝ] E) ↦ ⟪S p.1, p.2 ξ' - p.2 ξ⟫) (ν.prod τ₀) := by
    have hpair : Measurable (fun p : Y × (F →L[ℝ] E) ↦ (S p.1, p.2 ξ' - p.2 ξ)) :=
      (hS.comp measurable_fst).prodMk
        (((ContinuousLinearMap.apply ℝ E ξ').continuous.measurable.comp measurable_snd).sub
          ((ContinuousLinearMap.apply ℝ E ξ).continuous.measurable.comp measurable_snd))
    exact (continuous_inner.measurable.comp hpair).aestronglyMeasurable
  have h2 : AEStronglyMeasurable
      (fun p : Y × (F →L[ℝ] E) ↦ euclidLogPartition ν h S (p.2 ξ') -
        euclidLogPartition ν h S (p.2 ξ)) (ν.prod τ₀) :=
    ((aestronglyMeasurable_euclidLogPartition_apply hh_meas hh_nn hS hξ').sub
      (aestronglyMeasurable_euclidLogPartition_apply hh_meas hh_nn hS hξ)).comp_snd
  refine (h1.sub h2).congr (ae_of_all _ fun p ↦ ?_)
  exact (euclidExpPDF_log_ratio_eq ν S (p.2 ξ) (p.2 ξ') (hh_pos p.1)).symm

omit [MeasurableSpace (F →L[ℝ] E)] [BorelSpace (F →L[ℝ] E)] in
/-- Pointwise absolute log-ratio bound for an exponential linear mixture component. -/
private lemma abs_euclidExpPDF_log_ratio_le
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {ℓ : F →L[ℝ] E} {ξ ξ' : F}
    (hξ : ℓ ξ ∈ interior (euclidNatDomain ν h S))
    (hξ' : ℓ ξ' ∈ interior (euclidNatDomain ν h S)) (y : Y) :
    |Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y)| ≤
      (‖ℓ‖ * ‖S y‖ + ‖lmAdjointGradA ν h S ℓ ξ‖ + ‖lmAdjointGradA ν h S ℓ ξ'‖) * ‖ξ' - ξ‖ := by
  have hlow := euclidExpPDF_log_ratio_ge hnd hξ hξ' y
  have hup := euclidExpPDF_log_ratio_ge hnd hξ' hξ y
  have hlog_neg : Real.log (euclidExpPDF ν h S (ℓ ξ) y / euclidExpPDF ν h S (ℓ ξ') y) =
      -Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y) := by
    rw [← Real.log_inv, inv_div]
  have h1 : ⟪S y - euclidExpMean ν h S (ℓ ξ'), ℓ ξ' - ℓ ξ⟫ =
      ⟪ContinuousLinearMap.adjoint ℓ (S y) - lmAdjointGradA ν h S ℓ ξ', ξ' - ξ⟫ := by
    rw [← map_sub ℓ, ← ContinuousLinearMap.adjoint_inner_left, map_sub, lmAdjointGradA_apply]
  have h2 : ⟪S y - euclidExpMean ν h S (ℓ ξ), ℓ ξ - ℓ ξ'⟫ =
      -⟪ContinuousLinearMap.adjoint ℓ (S y) - lmAdjointGradA ν h S ℓ ξ, ξ' - ξ⟫ := by
    rw [← map_sub ℓ, ← ContinuousLinearMap.adjoint_inner_left, map_sub, lmAdjointGradA_apply,
      ← neg_sub ξ' ξ, inner_neg_right]
  have hbd_adj : ‖ContinuousLinearMap.adjoint ℓ (S y)‖ ≤ ‖ℓ‖ * ‖S y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have hbd1 : |⟪ContinuousLinearMap.adjoint ℓ (S y) - lmAdjointGradA ν h S ℓ ξ', ξ' - ξ⟫| ≤
      (‖ℓ‖ * ‖S y‖ + ‖lmAdjointGradA ν h S ℓ ξ‖ + ‖lmAdjointGradA ν h S ℓ ξ'‖) * ‖ξ' - ξ‖ :=
    (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith [hbd_adj, norm_nonneg (lmAdjointGradA ν h S ℓ ξ)]))
      (norm_nonneg _)
  have hbd2 : |⟪ContinuousLinearMap.adjoint ℓ (S y) - lmAdjointGradA ν h S ℓ ξ, ξ' - ξ⟫| ≤
      (‖ℓ‖ * ‖S y‖ + ‖lmAdjointGradA ν h S ℓ ξ‖ + ‖lmAdjointGradA ν h S ℓ ξ'‖) * ‖ξ' - ξ‖ :=
    (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith [hbd_adj, norm_nonneg (lmAdjointGradA ν h S ℓ ξ')]))
      (norm_nonneg _)
  rw [h1] at hlow
  rw [h2, hlog_neg] at hup
  rw [abs_le]
  exact ⟨(neg_le_of_abs_le hbd1).trans hlow, by linarith [le_of_abs_le hbd2]⟩

/-- Integrability of `φ(ℓ, y) * log (p(ℓ ξ', y) / p(ℓ ξ, y))` on `ν.prod τ₀`. -/
private lemma integrable_phi_mul_log_ratio_prod
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {φ : (F →L[ℝ] E) → Y → ℝ} {O : Set F}
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hφ_nn : ∀ ℓ y, 0 ≤ φ ℓ y)
    (hφ_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1) (ν.prod τ₀))
    (hφS_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 * ‖p.2‖ * ‖S p.1‖) (ν.prod τ₀))
    (hwGrad_int : ∀ ξ ∈ O, Integrable
      (fun ℓ ↦ (∫ y, φ ℓ y ∂ν) * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    {ξ ξ' : F} (hξ : ξ ∈ O) (hξ' : ξ' ∈ O) :
    Integrable (fun p : Y × (F →L[ℝ] E) ↦
      φ p.2 p.1 * Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ) p.1))
      (ν.prod τ₀) := by
  have ⟨_, hh_meas, hh_pos, hS, _⟩ := (isNonDegenerateExpFamily_iff ν h S).mp hnd
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  have hξ_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ)
  have hξ'_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ' ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ')
  have hprod_ae : ∀ᵐ p : Y × (F →L[ℝ] E) ∂(ν.prod τ₀),
      p.2 ξ ∈ interior (euclidNatDomain ν h S) ∧ p.2 ξ' ∈ interior (euclidNatDomain ν h S) :=
    Measure.quasiMeasurePreserving_snd.ae (hξ_ae.and hξ'_ae)
  have hφ_grad_int : ∀ ζ ∈ O, Integrable
      (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 * ‖lmAdjointGradA ν h S p.2 ζ‖) (ν.prod τ₀) := by
    intro ζ hζ
    have hζ_ae : ∀ᵐ ℓ ∂τ₀, ℓ ζ ∈ interior (euclidNatDomain ν h S) :=
      hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hζ)
    have hmeas : AEStronglyMeasurable
        (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 * ‖lmAdjointGradA ν h S p.2 ζ‖) (ν.prod τ₀) :=
      hφ_int.aestronglyMeasurable.mul
        ((aestronglyMeasurable_lmAdjointGradA hh_meas hh_nn hS hζ_ae).norm.comp_snd)
    refine (integrable_prod_iff' hmeas).mpr ⟨hφ_int.prod_left_ae.mono fun _ hℓ ↦ ?_, ?_⟩
    · dsimp only
      exact hℓ.mul_const _
    refine (hwGrad_int ζ hζ).congr (ae_of_all _ fun ℓ ↦ ?_)
    dsimp only
    have hnorm : (fun y ↦ ‖φ ℓ y * ‖lmAdjointGradA ν h S ℓ ζ‖‖) =
        fun y ↦ φ ℓ y * ‖lmAdjointGradA ν h S ℓ ζ‖ := by
      ext y; exact Real.norm_of_nonneg (mul_nonneg (hφ_nn ℓ y) (norm_nonneg _))
    rw [hnorm, integral_mul_const]
  have hdom : Integrable (fun p : Y × (F →L[ℝ] E) ↦
      (φ p.2 p.1 * ‖p.2‖ * ‖S p.1‖ +
        φ p.2 p.1 * ‖lmAdjointGradA ν h S p.2 ξ‖ +
        φ p.2 p.1 * ‖lmAdjointGradA ν h S p.2 ξ'‖) * ‖ξ' - ξ‖) (ν.prod τ₀) :=
    ((hφS_int.add (hφ_grad_int ξ hξ)).add (hφ_grad_int ξ' hξ')).mul_const _
  have hmeas : AEStronglyMeasurable (fun p : Y × (F →L[ℝ] E) ↦
      φ p.2 p.1 * Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ) p.1))
      (ν.prod τ₀) :=
    hφ_int.aestronglyMeasurable.mul
      (aestronglyMeasurable_log_ratio_prod hh_meas hh_pos hS hξ_ae hξ'_ae)
  refine hdom.mono' hmeas ?_
  filter_upwards [hprod_ae] with p ⟨hpξ, hpξ'⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn p.2 p.1)]
  calc
    φ p.2 p.1 * |Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ) p.1)|
      ≤ φ p.2 p.1 * ((‖p.2‖ * ‖S p.1‖ + ‖lmAdjointGradA ν h S p.2 ξ‖ +
          ‖lmAdjointGradA ν h S p.2 ξ'‖) * ‖ξ' - ξ‖) :=
        mul_le_mul_of_nonneg_left (abs_euclidExpPDF_log_ratio_le hnd hpξ hpξ' p.1) (hφ_nn p.2 p.1)
    _ = (φ p.2 p.1 * ‖p.2‖ * ‖S p.1‖ + φ p.2 p.1 * ‖lmAdjointGradA ν h S p.2 ξ‖ +
          φ p.2 p.1 * ‖lmAdjointGradA ν h S p.2 ξ'‖) * ‖ξ' - ξ‖ := by ring

/-- Integrability of `w(ℓ) * p(ℓ ξ₀, y) * log (p(ℓ ξ, y) / p(ℓ ξ₀, y))` on `ν.prod τ₀`. -/
private lemma integrable_w_pdf_log_ratio_prod
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {w : (F →L[ℝ] E) → ℝ} {O : Set F}
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_int : Integrable w τ₀)
    (hwGrad_int : ∀ ξ ∈ O, Integrable (fun ℓ ↦ w ℓ * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    {ξ₀ ξ : F} (hξ₀ : ξ₀ ∈ O) (hξ : ξ ∈ O) :
    Integrable (fun p : Y × (F →L[ℝ] E) ↦
      w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
        Real.log (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1))
      (ν.prod τ₀) := by
  have ⟨_, hh_meas, hh_pos, hS, _⟩ := (isNonDegenerateExpFamily_iff ν h S).mp hnd
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  have hξ₀_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ₀ ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ₀)
  have hξ_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ)
  set g : Y × (F →L[ℝ] E) → ℝ := fun p ↦
    w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
      Real.log (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
  have hg_meas : AEStronglyMeasurable g (ν.prod τ₀) :=
    ((hw_int.aestronglyMeasurable.comp_snd).mul
      (aestronglyMeasurable_euclidExpPDF_prod hh_meas hh_nn hS hξ₀_ae)).mul
      (aestronglyMeasurable_log_ratio_prod hh_meas hh_pos hS hξ₀_ae hξ_ae)
  have hg_le_wp : ∀ p, g p ≤ w p.2 * euclidExpPDF ν h S (p.2 ξ) p.1 := fun p ↦ by
    have hp₀ := euclidExpPDF_pos ν S (p.2 ξ₀) (hh_pos p.1)
    have hp := euclidExpPDF_pos ν S (p.2 ξ) (hh_pos p.1)
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp hp₀)) (mul_nonneg (hw_nn p.2) hp₀.le)
    calc
      g p ≤ w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
          (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1 - 1) := hmul
      _ = w p.2 * euclidExpPDF ν h S (p.2 ξ) p.1 - w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 := by
          field_simp [hp₀.ne']
      _ ≤ w p.2 * euclidExpPDF ν h S (p.2 ξ) p.1 := by linarith [mul_nonneg (hw_nn p.2) hp₀.le]
  have hwp_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦
      w p.2 * euclidExpPDF ν h S (p.2 ξ) p.1) (ν.prod τ₀) := by
    have hm : AEStronglyMeasurable (fun p : Y × (F →L[ℝ] E) ↦
        w p.2 * euclidExpPDF ν h S (p.2 ξ) p.1) (ν.prod τ₀) :=
      (hw_int.aestronglyMeasurable.comp_snd).mul
        (aestronglyMeasurable_euclidExpPDF_prod hh_meas hh_nn hS hξ_ae)
    refine (integrable_prod_iff' hm).mpr ⟨hξ_ae.mono fun ℓ hℓ ↦
      (integrable_euclidExpPDF (interior_subset hℓ)).const_mul (w ℓ), ?_⟩
    refine hw_int.congr (hξ_ae.mono fun ℓ hℓ ↦ ?_)
    dsimp only
    have hnorm : (fun y ↦ ‖w ℓ * euclidExpPDF ν h S (ℓ ξ) y‖) =
        fun y ↦ w ℓ * euclidExpPDF ν h S (ℓ ξ) y := by
      ext y; exact Real.norm_of_nonneg (mul_nonneg (hw_nn ℓ) (euclidExpPDF_nonneg ν S _ (hh_nn y)))
    rw [hnorm, integral_const_mul, integral_euclidExpPDF_eq_one (interior_subset hℓ), mul_one]
  have hpos_int : Integrable (fun p ↦ max (g p) 0) (ν.prod τ₀) :=
    hwp_int.mono' (hg_meas.sup aestronglyMeasurable_const) (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (hg_le_wp p) (mul_nonneg (hw_nn p.2) (euclidExpPDF_nonneg ν S _ (hh_nn p.1))))
  have hgℓ_int :
      ∀ ℓ, ℓ ξ₀ ∈ interior (euclidNatDomain ν h S) → Integrable (fun y ↦ g (y, ℓ)) ν := by
    intro ℓ hℓ₀
    have hrew : (fun y ↦ g (y, ℓ)) = fun y ↦
        w ℓ * (⟪euclidExpPDF ν h S (ℓ ξ₀) y • S y, ℓ ξ - ℓ ξ₀⟫ -
          euclidExpPDF ν h S (ℓ ξ₀) y *
            (euclidLogPartition ν h S (ℓ ξ) - euclidLogPartition ν h S (ℓ ξ₀))) := by
      ext y; simp only [g]
      rw [euclidExpPDF_log_ratio_eq ν S (ℓ ξ₀) (ℓ ξ) (hh_pos y), inner_smul_left]
      simp only [conj_trivial]; ring
    rw [hrew]
    exact (((integrable_euclidExpPDF_smul_stat hh_meas hh_nn hS hℓ₀).inner_const _).sub
      ((integrable_euclidExpPDF (interior_subset hℓ₀)).mul_const _)).const_mul (w ℓ)
  have hneg_int : Integrable (fun p ↦ max (-g p) 0) (ν.prod τ₀) := by
    have hm : AEStronglyMeasurable (fun p ↦ max (-g p) 0) (ν.prod τ₀) :=
      hg_meas.neg.sup aestronglyMeasurable_const
    refine (integrable_prod_iff' hm).mpr
      ⟨hξ₀_ae.mono fun ℓ hℓ₀ ↦ (hgℓ_int ℓ hℓ₀).neg.sup (integrable_zero _ _ _), ?_⟩
    have hdom : Integrable (fun ℓ ↦
        w ℓ + (w ℓ * ‖lmAdjointGradA ν h S ℓ ξ₀‖ + w ℓ * ‖lmAdjointGradA ν h S ℓ ξ‖) *
          ‖ξ - ξ₀‖) τ₀ :=
      hw_int.add (((hwGrad_int ξ₀ hξ₀).add (hwGrad_int ξ hξ)).mul_const _)
    refine hdom.mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hξ₀_ae, hξ_ae, hpos_int.prod_left_ae] with ℓ hℓ₀ hℓ hposℓ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_eq : (fun y ↦ ‖max (-g (y, ℓ)) 0‖) = fun y ↦ max (g (y, ℓ)) 0 - g (y, ℓ) := by
      ext y; rw [Real.norm_of_nonneg (le_max_right _ _)]
      rcases le_total (g (y, ℓ)) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_self]
    rw [hnorm_eq, integral_sub hposℓ (hgℓ_int ℓ hℓ₀)]
    have hpos_le : ∫ y, max (g (y, ℓ)) 0 ∂ν ≤ w ℓ := by
      have hwpℓ : Integrable (fun y ↦ w ℓ * euclidExpPDF ν h S (ℓ ξ) y) ν :=
        (integrable_euclidExpPDF (interior_subset hℓ)).const_mul (w ℓ)
      calc
        ∫ y, max (g (y, ℓ)) 0 ∂ν
          ≤ ∫ y, w ℓ * euclidExpPDF ν h S (ℓ ξ) y ∂ν :=
            integral_mono hposℓ hwpℓ fun y ↦ max_le (hg_le_wp (y, ℓ))
              (mul_nonneg (hw_nn ℓ) (euclidExpPDF_nonneg ν S _ (hh_nn y)))
        _ = w ℓ := by
            rw [integral_const_mul, integral_euclidExpPDF_eq_one (interior_subset hℓ), mul_one]
    have hkl_ge : -((w ℓ * ‖lmAdjointGradA ν h S ℓ ξ₀‖ + w ℓ * ‖lmAdjointGradA ν h S ℓ ξ‖) *
        ‖ξ - ξ₀‖) ≤ ∫ y, g (y, ℓ) ∂ν := by
      have hpull : ∫ y, g (y, ℓ) ∂ν = w ℓ * ∫ y,
          Real.log (euclidExpPDF ν h S (ℓ ξ) y / euclidExpPDF ν h S (ℓ ξ₀) y) *
            euclidExpPDF ν h S (ℓ ξ₀) y ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); simp only [g]; ring
      rw [hpull]
      have hkl := (euclidExpPDF_kl_ge_inner hh_meas hh_pos hS hℓ₀ hℓ).1
      have hadj : ⟪euclidExpMean ν h S (ℓ ξ₀) - euclidExpMean ν h S (ℓ ξ), ℓ ξ - ℓ ξ₀⟫ =
          ⟪lmAdjointGradA ν h S ℓ ξ₀ - lmAdjointGradA ν h S ℓ ξ, ξ - ξ₀⟫ := by
        rw [← map_sub ℓ, ← ContinuousLinearMap.adjoint_inner_left, map_sub,
          lmAdjointGradA_apply, lmAdjointGradA_apply]
      rw [hadj] at hkl
      have hcs : -(‖lmAdjointGradA ν h S ℓ ξ₀‖ + ‖lmAdjointGradA ν h S ℓ ξ‖) * ‖ξ - ξ₀‖ ≤
          ⟪lmAdjointGradA ν h S ℓ ξ₀ - lmAdjointGradA ν h S ℓ ξ, ξ - ξ₀⟫ := by
        have h1 := neg_le_of_abs_le (abs_real_inner_le_norm
          (lmAdjointGradA ν h S ℓ ξ₀ - lmAdjointGradA ν h S ℓ ξ) (ξ - ξ₀))
        have h2 := norm_sub_le (lmAdjointGradA ν h S ℓ ξ₀) (lmAdjointGradA ν h S ℓ ξ)
        nlinarith [norm_nonneg (ξ - ξ₀)]
      have hmul := mul_le_mul_of_nonneg_left (hcs.trans hkl) (hw_nn ℓ)
      linarith
    linarith
  have habs_eq : (fun p ↦ max (g p) 0 - max (-g p) 0) = g := by
    ext p
    rcases le_total (g p) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  rw [← habs_eq]
  exact hpos_int.sub hneg_int

/-- Helper: `Integrable (fun ℓ ↦ w ℓ • lmAdjointGradA ν h S ℓ ζ) τ₀`. -/
private lemma integrable_w_smul_lmAdjointGradA
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} {w : (F →L[ℝ] E) → ℝ} {ζ : F}
    (hζ_ae : ∀ᵐ ℓ ∂τ₀, ℓ ζ ∈ interior (euclidNatDomain ν h S))
    (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_meas : AEStronglyMeasurable w τ₀)
    (hwGrad_int : Integrable (fun ℓ ↦ w ℓ * ‖lmAdjointGradA ν h S ℓ ζ‖) τ₀) :
    Integrable (fun ℓ ↦ w ℓ • lmAdjointGradA ν h S ℓ ζ) τ₀ := by
  have ⟨_, hh_meas, hh_pos, hS, _⟩ := (isNonDegenerateExpFamily_iff ν h S).mp hnd
  refine hwGrad_int.mono'
    (hw_meas.smul (aestronglyMeasurable_lmAdjointGradA hh_meas (fun y ↦ (hh_pos y).le) hS hζ_ae))
    (ae_of_all _ fun ℓ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nn ℓ)])

/-- Fundamental variational lower bound for the regularized ELM log-ratio objective:
`C(ξ') - C(ξ) ≥ (1 + b) * ⟪w* - lmWeightedGradA ξ', ξ' - ξ⟫` for all `ξ, ξ' ∈ O`. -/
theorem lmRegLogRatioObj_sub_ge_inner
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {φ : (F →L[ℝ] E) → Y → ℝ} {O : Set F} {ξ₀ : F} {b : ℝ}
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hξ₀ : ξ₀ ∈ O) (hb : 0 ≤ b)
    (hφ_nn : ∀ ℓ y, 0 ≤ φ ℓ y)
    (hφ_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1) (ν.prod τ₀))
    (hφS_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 * ‖p.2‖ * ‖S p.1‖) (ν.prod τ₀))
    (hwGrad_int : ∀ ξ ∈ O, Integrable
      (fun ℓ ↦ (∫ y, φ ℓ y ∂ν) * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    {ξ ξ' : F} (hξ : ξ ∈ O) (hξ' : ξ' ∈ O) :
    let w : (F →L[ℝ] E) → ℝ := fun ℓ ↦ ∫ y, φ ℓ y ∂ν
    let wStar : F :=
      (1 / (1 + b)) • (∫ p : Y × (F →L[ℝ] E),
        φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) +
      (b / (1 + b)) • lmWeightedGradA ν h S τ₀ w ξ₀
    (1 + b) * ⟪wStar - lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ ≤
      lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ (fun ℓ ↦ b * w ℓ) ξ₀ ξ' -
        lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ (fun ℓ ↦ b * w ℓ) ξ₀ ξ := by
  intro w wStar
  have ⟨_, hh_meas, hh_pos, hS, _⟩ := (isNonDegenerateExpFamily_iff ν h S).mp hnd
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  have hw_nn : ∀ ℓ, 0 ≤ w ℓ := fun ℓ ↦ integral_nonneg fun y ↦ hφ_nn ℓ y
  have hw_int : Integrable w τ₀ := hφ_int.integral_prod_right
  have hξ₀_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ₀ ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ₀)
  have hξ_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ)
  have hξ'_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ' ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ')
  have hφ_lξ' :=
    integrable_phi_mul_log_ratio_prod hnd hO_sub hφ_nn hφ_int hφS_int hwGrad_int hξ₀ hξ'
  have hφ_lξ := integrable_phi_mul_log_ratio_prod hnd hO_sub hφ_nn hφ_int hφS_int hwGrad_int hξ₀ hξ
  have hw_lξ' := integrable_w_pdf_log_ratio_prod hnd hO_sub hw_nn hw_int hwGrad_int hξ₀ hξ'
  have hw_lξ := integrable_w_pdf_log_ratio_prod hnd hO_sub hw_nn hw_int hwGrad_int hξ₀ hξ
  have hobj_split : ∀ ζ ∈ O,
      Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 *
        Real.log (euclidExpPDF ν h S (p.2 ζ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)) (ν.prod τ₀) →
      Integrable (fun p : Y × (F →L[ℝ] E) ↦ w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
        Real.log (euclidExpPDF ν h S (p.2 ζ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)) (ν.prod τ₀) →
      lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ (fun ℓ ↦ b * w ℓ) ξ₀ ζ =
        (∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ζ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
            ∂(ν.prod τ₀)) +
        b * (∫ p : Y × (F →L[ℝ] E), w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ζ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
            ∂(ν.prod τ₀)) := by
    intro ζ _ h1i h2i
    have hadd : Integrable (fun p : Y × (F →L[ℝ] E) ↦
        φ p.2 p.1 * Real.log (euclidExpPDF ν h S (p.2 ζ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1) +
        b * (w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ζ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)))
        (ν.prod τ₀) := h1i.add (h2i.const_mul b)
    rw [lmRegLogRatioObj_apply, ← integral_const_mul, ← integral_add h1i (h2i.const_mul b),
      integral_prod _ hadd]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun ℓ ↦ ?_))
    ring
  have hlog_sub : ∀ (ℓ : F →L[ℝ] E) (y : Y),
      Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ₀) y) -
        Real.log (euclidExpPDF ν h S (ℓ ξ) y / euclidExpPDF ν h S (ℓ ξ₀) y) =
      Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y) := fun ℓ y ↦ by
    have hp₀ := (euclidExpPDF_pos ν S (ℓ ξ₀) (hh_pos y)).ne'
    have hp := (euclidExpPDF_pos ν S (ℓ ξ) (hh_pos y)).ne'
    have hp' := (euclidExpPDF_pos ν S (ℓ ξ') (hh_pos y)).ne'
    rw [← Real.log_div (div_ne_zero hp' hp₀) (div_ne_zero hp hp₀), div_div_div_cancel_right₀ hp₀]
  have hdiff_eq :
      lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ (fun ℓ ↦ b * w ℓ) ξ₀ ξ' -
        lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ (fun ℓ ↦ b * w ℓ) ξ₀ ξ =
      (∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
        Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ) p.1) ∂(ν.prod τ₀)) +
      b * (∫ ℓ, w ℓ * (∫ y, euclidExpPDF ν h S (ℓ ξ₀) y *
        Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y) ∂ν) ∂τ₀) := by
    rw [hobj_split ξ' hξ' hφ_lξ' hw_lξ', hobj_split ξ hξ hφ_lξ hw_lξ]
    have hsub1 : (∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
            ∂(ν.prod τ₀)) -
        (∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
            ∂(ν.prod τ₀)) =
        ∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ) p.1)
            ∂(ν.prod τ₀) := by
      rw [← integral_sub hφ_lξ' hφ_lξ]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [← mul_sub, hlog_sub]
    have hsub2_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦
        w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1) -
        w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1))
        (ν.prod τ₀) := hw_lξ'.sub hw_lξ
    have hsub2 : (∫ p : Y × (F →L[ℝ] E), w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
            ∂(ν.prod τ₀)) -
        (∫ p : Y × (F →L[ℝ] E), w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
          Real.log (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
            ∂(ν.prod τ₀)) =
        ∫ ℓ, w ℓ * (∫ y, euclidExpPDF ν h S (ℓ ξ₀) y *
          Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y) ∂ν) ∂τ₀ := by
      rw [← integral_sub hw_lξ' hw_lξ, integral_prod_symm _ hsub2_int]
      refine integral_congr_ae (ae_of_all _ fun ℓ ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [← mul_sub, hlog_sub, mul_assoc]
    calc
      _ = ((∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
            Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
              ∂(ν.prod τ₀)) -
          (∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
            Real.log (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
              ∂(ν.prod τ₀))) +
          b * ((∫ p : Y × (F →L[ℝ] E), w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
            Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
              ∂(ν.prod τ₀)) -
          (∫ p : Y × (F →L[ℝ] E), w p.2 * euclidExpPDF ν h S (p.2 ξ₀) p.1 *
            Real.log (euclidExpPDF ν h S (p.2 ξ) p.1 / euclidExpPDF ν h S (p.2 ξ₀) p.1)
              ∂(ν.prod τ₀))) := by ring
      _ = _ := by rw [hsub1, hsub2]
  have hφ_adj_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦
      φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1)) (ν.prod τ₀) := by
    have hadj_meas : AEStronglyMeasurable
        (fun p : Y × (F →L[ℝ] E) ↦ ContinuousLinearMap.adjoint p.2 (S p.1)) (ν.prod τ₀) := by
      have hpair : AEStronglyMeasurable
          (fun p : Y × (F →L[ℝ] E) ↦ (ContinuousLinearMap.adjoint p.2, S p.1)) (ν.prod τ₀) :=
        (ContinuousLinearMap.adjoint.continuous.aestronglyMeasurable.comp_snd).prodMk
          (hS.comp measurable_fst).aestronglyMeasurable
      exact (Continuous.clm_apply continuous_fst continuous_snd :
        Continuous fun q : (E →L[ℝ] F) × E ↦ q.1 q.2).comp_aestronglyMeasurable hpair
    refine hφS_int.mono' (hφ_int.aestronglyMeasurable.smul hadj_meas) (ae_of_all _ fun p ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hφ_nn p.2 p.1)]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (hφ_nn p.2 p.1)).trans_eq
      (by rw [LinearIsometryEquiv.norm_map]; ring)
  have hw_grad_int_vec : ∀ ζ ∈ O, Integrable (fun ℓ ↦ w ℓ • lmAdjointGradA ν h S ℓ ζ) τ₀ :=
    fun ζ hζ ↦ integrable_w_smul_lmAdjointGradA hnd
      (hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hζ))
      hw_nn hw_int.aestronglyMeasurable (hwGrad_int ζ hζ)
  have hterm1 :
      ⟪(∫ p : Y × (F →L[ℝ] E),
          φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) -
        lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ ≤
      ∫ p : Y × (F →L[ℝ] E), φ p.2 p.1 *
        Real.log (euclidExpPDF ν h S (p.2 ξ') p.1 / euclidExpPDF ν h S (p.2 ξ) p.1)
          ∂(ν.prod τ₀) := by
    have hφ_grad_vec : Integrable (fun p : Y × (F →L[ℝ] E) ↦
        φ p.2 p.1 * ⟪lmAdjointGradA ν h S p.2 ξ', ξ' - ξ⟫) (ν.prod τ₀) := by
      have hm : AEStronglyMeasurable (fun p : Y × (F →L[ℝ] E) ↦
          φ p.2 p.1 * ⟪lmAdjointGradA ν h S p.2 ξ', ξ' - ξ⟫) (ν.prod τ₀) :=
        hφ_int.aestronglyMeasurable.mul
          (((aestronglyMeasurable_lmAdjointGradA hh_meas hh_nn hS hξ'_ae).inner
            aestronglyMeasurable_const).comp_snd)
      refine (integrable_prod_iff' hm).mpr ⟨hφ_int.prod_left_ae.mono fun _ hℓ ↦ ?_, ?_⟩
      · dsimp only
        exact hℓ.mul_const _
      refine ((hwGrad_int ξ' hξ').mul_const ‖ξ' - ξ‖).mono' hm.norm.prod_swap.integral_prod_right'
        (ae_of_all _ fun ℓ ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : (fun y ↦ ‖φ ℓ y * ⟪lmAdjointGradA ν h S ℓ ξ', ξ' - ξ⟫‖) =
          fun y ↦ φ ℓ y * |⟪lmAdjointGradA ν h S ℓ ξ', ξ' - ξ⟫| := by
        ext y; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn ℓ y)]
      rw [h1, integral_mul_const]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hw_nn ℓ)).trans_eq
        (mul_assoc _ _ _).symm
    have hfirst : Integrable (fun p : Y × (F →L[ℝ] E) ↦
        φ p.2 p.1 * ⟪ContinuousLinearMap.adjoint p.2 (S p.1), ξ' - ξ⟫) (ν.prod τ₀) :=
      (hφ_adj_int.inner_const (ξ' - ξ)).congr (ae_of_all _ fun p ↦ by
        dsimp only; rw [real_inner_smul_left])
    have hlhs_eq :
        ⟪(∫ p : Y × (F →L[ℝ] E),
            φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) -
          lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ =
        ∫ p : Y × (F →L[ℝ] E),
          (φ p.2 p.1 * ⟪ContinuousLinearMap.adjoint p.2 (S p.1), ξ' - ξ⟫ -
            φ p.2 p.1 * ⟪lmAdjointGradA ν h S p.2 ξ', ξ' - ξ⟫) ∂(ν.prod τ₀) := by
      rw [integral_sub hfirst hφ_grad_vec, inner_sub_left, real_inner_comm,
        ← integral_inner hφ_adj_int (ξ' - ξ), lmWeightedGradA_apply, real_inner_comm,
        ← integral_inner (hw_grad_int_vec ξ' hξ') (ξ' - ξ), integral_prod_symm _ hφ_grad_vec]
      congr 1
      · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only
        rw [real_inner_comm, real_inner_smul_left]
      · refine integral_congr_ae (ae_of_all _ fun ℓ ↦ ?_)
        dsimp only
        rw [real_inner_comm, real_inner_smul_left, integral_mul_const]
    rw [hlhs_eq]
    have hlog_int := integrable_phi_mul_log_ratio_prod hnd hO_sub hφ_nn hφ_int hφS_int hwGrad_int
      hξ hξ'
    refine integral_mono_ae (hfirst.sub hφ_grad_vec) hlog_int ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hξ_ae.and hξ'_ae)] with p ⟨hpξ, hpξ'⟩
    have hlow := euclidExpPDF_log_ratio_ge hnd hpξ hpξ' p.1
    rw [← map_sub p.2, ← ContinuousLinearMap.adjoint_inner_left, map_sub,
      ← lmAdjointGradA_apply, inner_sub_left] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow (hφ_nn p.2 p.1)
    linarith
  have hterm2 :
      ⟪lmWeightedGradA ν h S τ₀ w ξ₀ - lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ ≤
      ∫ ℓ, w ℓ * (∫ y, euclidExpPDF ν h S (ℓ ξ₀) y *
        Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y) ∂ν) ∂τ₀ := by
    have hsub_vec : Integrable (fun ℓ ↦
        w ℓ • lmAdjointGradA ν h S ℓ ξ₀ - w ℓ • lmAdjointGradA ν h S ℓ ξ') τ₀ :=
      (hw_grad_int_vec ξ₀ hξ₀).sub (hw_grad_int_vec ξ' hξ')
    have hlhs_int : Integrable (fun ℓ ↦
        w ℓ * ⟪lmAdjointGradA ν h S ℓ ξ₀ - lmAdjointGradA ν h S ℓ ξ', ξ' - ξ⟫) τ₀ :=
      (hsub_vec.inner_const (ξ' - ξ)).congr (ae_of_all _ fun ℓ ↦ by
        dsimp only; rw [← smul_sub, real_inner_smul_left])
    have hlhs_eq :
        ⟪lmWeightedGradA ν h S τ₀ w ξ₀ - lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ =
        ∫ ℓ, w ℓ * ⟪lmAdjointGradA ν h S ℓ ξ₀ - lmAdjointGradA ν h S ℓ ξ', ξ' - ξ⟫ ∂τ₀ := by
      rw [lmWeightedGradA_apply, lmWeightedGradA_apply,
        ← integral_sub (hw_grad_int_vec ξ₀ hξ₀) (hw_grad_int_vec ξ' hξ'), real_inner_comm,
        ← integral_inner hsub_vec (ξ' - ξ)]
      refine integral_congr_ae (ae_of_all _ fun ℓ ↦ ?_)
      dsimp only
      rw [real_inner_comm, ← smul_sub, real_inner_smul_left]
    have hrhs_int : Integrable (fun ℓ ↦ w ℓ * (∫ y, euclidExpPDF ν h S (ℓ ξ₀) y *
        Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y) ∂ν)) τ₀ := by
      refine (hw_lξ'.sub hw_lξ).integral_prod_right.congr (ae_of_all _ fun ℓ ↦ ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.sub_apply]; rw [← mul_sub, hlog_sub, mul_assoc]
    rw [hlhs_eq]
    refine integral_mono_ae hlhs_int hrhs_int ?_
    filter_upwards [hξ₀_ae, hξ_ae, hξ'_ae] with ℓ hℓ₀ hℓ hℓ'
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn ℓ)
    have h1 : ∫ y, euclidExpPDF ν h S (ℓ ξ₀) y *
        Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y) ∂ν =
        ⟪euclidExpMean ν h S (ℓ ξ₀), ℓ ξ' - ℓ ξ⟫ -
          (euclidLogPartition ν h S (ℓ ξ') - euclidLogPartition ν h S (ℓ ξ)) := by
      have hrew : (fun y ↦ euclidExpPDF ν h S (ℓ ξ₀) y *
          Real.log (euclidExpPDF ν h S (ℓ ξ') y / euclidExpPDF ν h S (ℓ ξ) y)) =
          fun y ↦ ⟪ℓ ξ' - ℓ ξ, euclidExpPDF ν h S (ℓ ξ₀) y • S y⟫ -
            euclidExpPDF ν h S (ℓ ξ₀) y *
              (euclidLogPartition ν h S (ℓ ξ') - euclidLogPartition ν h S (ℓ ξ)) := by
        ext y
        rw [euclidExpPDF_log_ratio_eq ν S (ℓ ξ) (ℓ ξ') (hh_pos y), real_inner_comm,
          real_inner_smul_right]; ring
      rw [hrew,
        integral_sub ((integrable_euclidExpPDF_smul_stat hh_meas hh_nn hS hℓ₀).const_inner _)
          ((integrable_euclidExpPDF (interior_subset hℓ₀)).mul_const _),
        integral_inner (integrable_euclidExpPDF_smul_stat hh_meas hh_nn hS hℓ₀),
        real_inner_comm, ← euclidExpMean_apply, integral_mul_const,
        integral_euclidExpPDF_eq_one (interior_subset hℓ₀), one_mul]
    rw [h1]
    have hconv := euclidLogPartition_sub_ge_inner hh_meas hh_nn hS hℓ hℓ'
    have hconv' : euclidLogPartition ν h S (ℓ ξ') - euclidLogPartition ν h S (ℓ ξ) ≤
        ⟪euclidExpMean ν h S (ℓ ξ'), ℓ ξ' - ℓ ξ⟫ := by
      have hneg : ⟪euclidExpMean ν h S (ℓ ξ'), ℓ ξ - ℓ ξ'⟫ =
          -⟪euclidExpMean ν h S (ℓ ξ'), ℓ ξ' - ℓ ξ⟫ := by
        rw [← neg_sub (ℓ ξ') (ℓ ξ), inner_neg_right]
      linarith
    have hadj : ⟪lmAdjointGradA ν h S ℓ ξ₀ - lmAdjointGradA ν h S ℓ ξ', ξ' - ξ⟫ =
        ⟪euclidExpMean ν h S (ℓ ξ₀), ℓ ξ' - ℓ ξ⟫ - ⟪euclidExpMean ν h S (ℓ ξ'), ℓ ξ' - ℓ ξ⟫ := by
      rw [inner_sub_left, lmAdjointGradA_apply, lmAdjointGradA_apply,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
    linarith
  have h1b : (1 : ℝ) + b ≠ 0 := by linarith
  have hwStar_mul : (1 + b) • (wStar - lmWeightedGradA ν h S τ₀ w ξ') =
      ((∫ p : Y × (F →L[ℝ] E),
          φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) -
        lmWeightedGradA ν h S τ₀ w ξ') +
      b • (lmWeightedGradA ν h S τ₀ w ξ₀ - lmWeightedGradA ν h S τ₀ w ξ') := by
    simp only [wStar, smul_sub, smul_add, smul_smul]
    rw [mul_one_div_cancel h1b, mul_div_cancel₀ _ h1b, one_smul, add_smul, one_smul]
    abel
  have hcomb : (1 + b) * ⟪wStar - lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ =
      ⟪(∫ p : Y × (F →L[ℝ] E),
          φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) -
        lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ +
      b * ⟪lmWeightedGradA ν h S τ₀ w ξ₀ - lmWeightedGradA ν h S τ₀ w ξ', ξ' - ξ⟫ := by
    rw [← real_inner_smul_left, hwStar_mul, inner_add_left, real_inner_smul_left]
  rw [hdiff_eq, hcomb]
  nlinarith

/-- Any solution `ξStar ∈ O` of the moment-matching equation `lmWeightedGradA ... ξStar = wStar`
maximizes the regularized ELM log-ratio objective over `O`. -/
theorem isMaxOn_lmRegLogRatioObj_of_eq
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {φ : (F →L[ℝ] E) → Y → ℝ} {O : Set F} {ξ₀ ξStar : F} {b : ℝ}
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hξ₀ : ξ₀ ∈ O) (hξStar : ξStar ∈ O) (hb : 0 ≤ b)
    (hφ_nn : ∀ ℓ y, 0 ≤ φ ℓ y)
    (hφ_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1) (ν.prod τ₀))
    (hφS_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 * ‖p.2‖ * ‖S p.1‖) (ν.prod τ₀))
    (hwGrad_int : ∀ ξ ∈ O, Integrable
      (fun ℓ ↦ (∫ y, φ ℓ y ∂ν) * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    (heq : lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν) ξStar =
      (1 / (1 + b)) • (∫ p : Y × (F →L[ℝ] E),
        φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) +
      (b / (1 + b)) • lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν) ξ₀) :
    IsMaxOn (lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ
      (fun ℓ ↦ b * ∫ y, φ ℓ y ∂ν) ξ₀) O ξStar := by
  intro ξ hξ
  have hge := lmRegLogRatioObj_sub_ge_inner hnd hO_sub hξ₀ hb hφ_nn hφ_int hφS_int hwGrad_int
    hξ hξStar
  dsimp only at hge
  rw [heq, sub_self, inner_zero_left, mul_zero] at hge
  exact sub_nonneg.mp hge

/-- Under directional continuity of `lmWeightedGradA` on the open set `O`, every maximizer
`ξStar ∈ O` of the regularized ELM log-ratio objective satisfies the moment-matching equation. -/
theorem eq_of_isMaxOn_lmRegLogRatioObj
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {φ : (F →L[ℝ] E) → Y → ℝ} {O : Set F} {ξ₀ ξStar : F} {b : ℝ}
    (hO : IsOpen O)
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hξ₀ : ξ₀ ∈ O) (hξStar : ξStar ∈ O) (hb : 0 ≤ b)
    (hφ_nn : ∀ ℓ y, 0 ≤ φ ℓ y)
    (hφ_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1) (ν.prod τ₀))
    (hφS_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 * ‖p.2‖ * ‖S p.1‖) (ν.prod τ₀))
    (hwGrad_int : ∀ ξ ∈ O, Integrable
      (fun ℓ ↦ (∫ y, φ ℓ y ∂ν) * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    (hdir : IsDirectionallyContinuousOn
      (lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν)) O)
    (hmax : IsMaxOn (lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ
      (fun ℓ ↦ b * ∫ y, φ ℓ y ∂ν) ξ₀) O ξStar) :
    lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν) ξStar =
      (1 / (1 + b)) • (∫ p : Y × (F →L[ℝ] E),
        φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) +
      (b / (1 + b)) • lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν) ξ₀ := by
  set w : (F →L[ℝ] E) → ℝ := fun ℓ ↦ ∫ y, φ ℓ y ∂ν
  set wStar : F :=
    (1 / (1 + b)) • (∫ p : Y × (F →L[ℝ] E),
      φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) +
    (b / (1 + b)) • lmWeightedGradA ν h S τ₀ w ξ₀
  set d : F := wStar - lmWeightedGradA ν h S τ₀ w ξStar
  by_contra hne
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  set x : F := ‖d‖⁻¹ • d
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_norm_pos.le),
      inv_mul_cancel₀ hd_norm_pos.ne']
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO ξStar hξStar
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪wStar - lmWeightedGradA ν h S τ₀ w (ξStar + t • x), x⟫ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ⟨ht_pos, ht_lt⟩
    have hmem : ξStar + t • x ∈ O := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le, hx_norm, mul_one]
      exact ht_lt
    have hge := lmRegLogRatioObj_sub_ge_inner hnd hO_sub hξ₀ hb hφ_nn hφ_int hφS_int hwGrad_int
      hξStar hmem
    dsimp only at hge
    have hprod_le : (1 + b) * ⟪wStar - lmWeightedGradA ν h S τ₀ w (ξStar + t • x), t • x⟫ ≤ 0 := by
      rw [show ξStar + t • x - ξStar = t • x from add_sub_cancel_left _ _] at hge
      exact hge.trans (sub_nonpos.mpr (hmax hmem))
    rw [real_inner_smul_right] at hprod_le
    have h1bt : 0 < (1 + b) * t := mul_pos (by linarith) ht_pos
    nlinarith
  have htend : Tendsto (fun t : ℝ ↦
      ⟪wStar - lmWeightedGradA ν h S τ₀ w (ξStar + t • x), x⟫) (𝓝[>] 0) (𝓝 ⟪d, x⟫) :=
    ((tendsto_const_nhds.sub (hdir ξStar hξStar x hx_norm)).inner tendsto_const_nhds)
  have hlim_le : ⟪d, x⟫ ≤ 0 := le_of_tendsto htend hle_ev
  have hdx_pos : 0 < ⟪d, x⟫ := by
    simp only [x, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [show ‖d‖⁻¹ * ‖d‖ ^ 2 = ‖d‖ from by field_simp [hd_norm_pos.ne']]
    exact hd_norm_pos
  linarith

/-- Characterization of maximizers of the regularized ELM log-ratio objective over an open set `O`
under directional continuity of `lmWeightedGradA`. -/
theorem isMaxOn_lmRegLogRatioObj_iff
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} [SFinite τ₀]
    {φ : (F →L[ℝ] E) → Y → ℝ} {O : Set F} {ξ₀ ξStar : F} {b : ℝ}
    (hO : IsOpen O)
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hξ₀ : ξ₀ ∈ O) (hξStar : ξStar ∈ O) (hb : 0 ≤ b)
    (hφ_nn : ∀ ℓ y, 0 ≤ φ ℓ y)
    (hφ_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1) (ν.prod τ₀))
    (hφS_int : Integrable (fun p : Y × (F →L[ℝ] E) ↦ φ p.2 p.1 * ‖p.2‖ * ‖S p.1‖) (ν.prod τ₀))
    (hwGrad_int : ∀ ξ ∈ O, Integrable
      (fun ℓ ↦ (∫ y, φ ℓ y ∂ν) * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    (hdir : IsDirectionallyContinuousOn
      (lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν)) O) :
    IsMaxOn (lmRegLogRatioObj ν (euclidExpPDF ν h S) τ₀ φ
        (fun ℓ ↦ b * ∫ y, φ ℓ y ∂ν) ξ₀) O ξStar ↔
      lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν) ξStar =
        (1 / (1 + b)) • (∫ p : Y × (F →L[ℝ] E),
          φ p.2 p.1 • ContinuousLinearMap.adjoint p.2 (S p.1) ∂(ν.prod τ₀)) +
        (b / (1 + b)) • lmWeightedGradA ν h S τ₀ (fun ℓ ↦ ∫ y, φ ℓ y ∂ν) ξ₀ :=
  ⟨eq_of_isMaxOn_lmRegLogRatioObj hnd hO hO_sub hξ₀ hξStar hb hφ_nn hφ_int hφS_int hwGrad_int hdir,
    isMaxOn_lmRegLogRatioObj_of_eq hnd hO_sub hξ₀ hξStar hb hφ_nn hφ_int hφS_int hwGrad_int⟩

/-- Strict monotonicity of `lmWeightedGradA` on `O` under the identifiability condition
`∫ ℓ in {ℓ | ℓ (ξ - ξ') ≠ 0}, w ℓ ∂τ₀ > 0`. -/
theorem inner_sub_lmWeightedGradA_pos
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} {w : (F →L[ℝ] E) → ℝ} {O : Set F}
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_meas : AEStronglyMeasurable w τ₀)
    (hwGrad_int : ∀ ξ ∈ O, Integrable (fun ℓ ↦ w ℓ * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    (hident : ∀ ξ ∈ O, ∀ ξ' ∈ O, ξ ≠ ξ' → 0 < ∫ ℓ in {ℓ : F →L[ℝ] E | ℓ (ξ - ξ') ≠ 0}, w ℓ ∂τ₀)
    {ξ ξ' : F} (hξ : ξ ∈ O) (hξ' : ξ' ∈ O) (hne : ξ ≠ ξ') :
    0 < ⟪lmWeightedGradA ν h S τ₀ w ξ - lmWeightedGradA ν h S τ₀ w ξ', ξ - ξ'⟫ := by
  have ⟨_, hh_meas, hh_pos, hS, _⟩ := (isNonDegenerateExpFamily_iff ν h S).mp hnd
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  have hξ_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ)
  have hξ'_ae : ∀ᵐ ℓ ∂τ₀, ℓ ξ' ∈ interior (euclidNatDomain ν h S) :=
    hO_sub.mono fun ℓ hℓ ↦ hℓ (mem_image_of_mem ℓ hξ')
  have hvec_ξ := integrable_w_smul_lmAdjointGradA hnd hξ_ae hw_nn hw_meas (hwGrad_int ξ hξ)
  have hvec_ξ' := integrable_w_smul_lmAdjointGradA hnd hξ'_ae hw_nn hw_meas (hwGrad_int ξ' hξ')
  have hsub_vec : Integrable (fun ℓ ↦
      w ℓ • lmAdjointGradA ν h S ℓ ξ - w ℓ • lmAdjointGradA ν h S ℓ ξ') τ₀ := hvec_ξ.sub hvec_ξ'
  have hdiff_int : Integrable (fun ℓ ↦
      w ℓ * ⟪lmAdjointGradA ν h S ℓ ξ - lmAdjointGradA ν h S ℓ ξ', ξ - ξ'⟫) τ₀ :=
    (hsub_vec.inner_const (ξ - ξ')).congr (ae_of_all _ fun ℓ ↦ by
      dsimp only; rw [← smul_sub, real_inner_smul_left])
  have heq : ⟪lmWeightedGradA ν h S τ₀ w ξ - lmWeightedGradA ν h S τ₀ w ξ', ξ - ξ'⟫ =
      ∫ ℓ, w ℓ * ⟪lmAdjointGradA ν h S ℓ ξ - lmAdjointGradA ν h S ℓ ξ', ξ - ξ'⟫ ∂τ₀ := by
    rw [lmWeightedGradA_apply, lmWeightedGradA_apply, ← integral_sub hvec_ξ hvec_ξ',
      real_inner_comm, ← integral_inner hsub_vec (ξ - ξ')]
    refine integral_congr_ae (ae_of_all _ fun ℓ ↦ ?_)
    dsimp only
    rw [real_inner_comm, ← smul_sub, real_inner_smul_left]
  rw [heq]
  have hnn : 0 ≤ᵐ[τ₀] fun ℓ ↦
      w ℓ * ⟪lmAdjointGradA ν h S ℓ ξ - lmAdjointGradA ν h S ℓ ξ', ξ - ξ'⟫ := by
    filter_upwards [hξ_ae, hξ'_ae] with ℓ hℓ hℓ'
    refine mul_nonneg (hw_nn ℓ) ?_
    rw [inner_sub_left, lmAdjointGradA_apply, lmAdjointGradA_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ← inner_sub_left, map_sub]
    exact inner_sub_euclidExpMean_nonneg hh_meas hh_nn hS hℓ hℓ'
  rw [integral_pos_iff_support_of_nonneg_ae hnn hdiff_int]
  set A : Set (F →L[ℝ] E) := {ℓ | ℓ (ξ - ξ') ≠ 0}
  have hA_pos : 0 < ∫ ℓ in A, w ℓ ∂τ₀ := hident ξ hξ ξ' hξ' hne
  have hA_supp_pos : 0 < τ₀ (Function.support w ∩ A) := by
    by_contra hle
    have hzero : τ₀ (Function.support w ∩ A) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hzero_ae : ∀ᵐ ℓ ∂τ₀.restrict A, w ℓ = 0 := by
      have hA_meas : MeasurableSet A :=
        (isClosed_singleton.preimage
          (ContinuousLinearMap.apply ℝ E (ξ - ξ')).continuous).isOpen_compl.measurableSet
      rw [ae_restrict_iff' hA_meas]
      refine measure_mono_null (fun ℓ hℓ ↦ ?_) hzero
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hℓ
      exact ⟨hℓ.2, hℓ.1⟩
    linarith [integral_eq_zero_of_ae hzero_ae]
  set G : Set (F →L[ℝ] E) :=
    {ℓ | ℓ ξ ∈ interior (euclidNatDomain ν h S) ∧ ℓ ξ' ∈ interior (euclidNatDomain ν h S)}
  have hG_null : τ₀ Gᶜ = 0 := ae_iff.mp (hξ_ae.and hξ'_ae)
  have hsub : (Function.support w ∩ A) ∩ G ⊆
      Function.support (fun ℓ ↦
        w ℓ * ⟪lmAdjointGradA ν h S ℓ ξ - lmAdjointGradA ν h S ℓ ξ', ξ - ξ'⟫) := by
    intro ℓ ⟨⟨hw_ne, hℓ_ne⟩, ⟨hℓ, hℓ'⟩⟩
    simp only [Function.mem_support, ne_eq] at hw_ne ⊢
    have hinner_pos :
        0 < ⟪lmAdjointGradA ν h S ℓ ξ - lmAdjointGradA ν h S ℓ ξ', ξ - ξ'⟫ := by
      rw [inner_sub_left, lmAdjointGradA_apply, lmAdjointGradA_apply,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        ← inner_sub_left, map_sub]
      exact inner_sub_euclidExpMean_pos hnd hℓ hℓ' (sub_ne_zero.mp (map_sub ℓ ξ ξ' ▸ hℓ_ne))
    exact mul_ne_zero hw_ne hinner_pos.ne'
  have heq_meas : τ₀ ((Function.support w ∩ A) ∩ G) = τ₀ (Function.support w ∩ A) := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc
      τ₀ (Function.support w ∩ A)
        ≤ τ₀ (((Function.support w ∩ A) ∩ G) ∪ Gᶜ) :=
          measure_mono fun ℓ hℓ ↦ by
            by_cases hG : ℓ ∈ G <;> [exact Or.inl ⟨hℓ, hG⟩; exact Or.inr hG]
      _ ≤ τ₀ ((Function.support w ∩ A) ∩ G) + τ₀ Gᶜ := measure_union_le _ _
      _ = τ₀ ((Function.support w ∩ A) ∩ G) := by rw [hG_null, add_zero]
  exact lt_of_lt_of_le (heq_meas ▸ hA_supp_pos) (measure_mono hsub)

/-- Injectivity of `lmWeightedGradA` on `O` under the identifiability condition. -/
theorem injOn_lmWeightedGradA
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    {τ₀ : Measure (F →L[ℝ] E)} {w : (F →L[ℝ] E) → ℝ} {O : Set F}
    (hO_sub : ∀ᵐ (ℓ : F →L[ℝ] E) ∂τ₀, ℓ '' O ⊆ interior (euclidNatDomain ν h S))
    (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_meas : AEStronglyMeasurable w τ₀)
    (hwGrad_int : ∀ ξ ∈ O, Integrable (fun ℓ ↦ w ℓ * ‖lmAdjointGradA ν h S ℓ ξ‖) τ₀)
    (hident : ∀ ξ ∈ O, ∀ ξ' ∈ O, ξ ≠ ξ' → 0 < ∫ ℓ in {ℓ : F →L[ℝ] E | ℓ (ξ - ξ') ≠ 0}, w ℓ ∂τ₀) :
    Set.InjOn (lmWeightedGradA ν h S τ₀ w) O := by
  intro ξ hξ ξ' hξ' heq
  by_contra hne
  have hpos := inner_sub_lmWeightedGradA_pos hnd hO_sub hw_nn hw_meas hwGrad_int hident hξ hξ' hne
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

end CoreELMArgmax

end ProbabilityTheory
