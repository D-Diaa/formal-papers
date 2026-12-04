module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Strong-Operator Measurable Operator Fields and Induced $L^p$ Quasi-Seminorms

Let `Ω` be a measurable space and let `X`, `Y`, `Z` be normed vector spaces over a normed field `𝕜`.
When `X` is infinite-dimensional, Bochner strong measurability of an operator-valued map
`F : Ω → X →L[𝕜] Y` with respect to the uniform operator norm topology on `X →L[𝕜] Y` is strictly
stronger than orbitwise Bochner measurability `∀ x : X, StronglyMeasurable (fun ω ↦ F ω x)` (and
likewise almost everywhere with respect to a measure `μ`).

This module develops the theory of **strong-operator measurable** (`StrongOpMeasurable`),
**almost-everywhere strong-operator measurable** (`AEStrongOpMeasurable`), and **strong-operator
$L^p$** (`MemStrongOpLp`) operator fields, together with their **orbitwise induced $L^p$
quasi-seminorms** (`eInducedLpNorm`) and **strong-operator $L^p$ supremum norms**
(`eStrongOpLpNorm`):

1. **Product measurability**: Applying an orbitwise (a.e.) strongly measurable operator field
   `F : Ω → X →L[𝕜] Y` pointwise to a Bochner (a.e.) strongly measurable vector function `f : Ω → X`
   produces a Bochner (a.e.) strongly measurable vector function `fun ω ↦ F ω (f ω)`, and pointwise
   composition of strong-operator measurable fields remains strong-operator measurable.
2. **Vector-space and indicator closure**: Strong-operator measurability and `MemStrongOpLp` are
   closed under addition, negation, subtraction, scalar multiplication, measurable indicators, and
   measure restriction, with norm-measurable `L^p` operator fields embedding contractively.
3. **Induced $L^p$ quasi-seminorms**: For each `p : ℝ≥0∞`, `eInducedLpNorm F p μ x` satisfies
   homogeneity, quasi-subadditivity (`eLpNorm_add_le'`), `p`-power subadditivity for `0 < p ≤ 1`,
   operator-norm bounds against `eStrongOpLpNorm`, and probability-space exponent monotonicity.
4. **Separable-range pointwise domination**: If `G : Ω → X →L[𝕜] Y` and `H : Ω → X →L[𝕜] Z` satisfy
   `∀ x : X, ∀ᵐ ω ∂μ, ρ (G ω x) ≤ C * ‖H ω x‖ₑ` for a continuous functional `ρ : Y → ℝ≥0∞` and
   `C : ℝ≥0`, then for every Bochner a.e. strongly measurable `f : Ω → X`,
   `∀ᵐ ω ∂μ, ρ (G ω (f ω)) ≤ C * ‖H ω (f ω)‖ₑ`.

## Main declarations

* `MeasureTheory.StrongOpMeasurable`, `MeasureTheory.AEStrongOpMeasurable`: orbitwise Bochner
  strong measurability and a.e. strong measurability of operator fields `Ω → X →L[𝕜] Y`.
* `MeasureTheory.StrongOpMeasurable.apply_func`, `MeasureTheory.AEStrongOpMeasurable.apply_func`,
  `MeasureTheory.StrongOpMeasurable.comp_func`, `MeasureTheory.AEStrongOpMeasurable.comp_func`:
  Bochner product measurability and pointwise operator composition.
* `MeasureTheory.MemStrongOpLp`, `MeasureTheory.eInducedLpNorm`, `MeasureTheory.eStrongOpLpNorm`:
  strong-operator `L^p` membership, orbitwise `L^p` quasi-seminorm, and unit-ball supremum norm.
* `MeasureTheory.ae_le_mul_enorm_of_forall_const`: separable-range measurable-function extension of
  a.e. orbitwise quasi-seminorm domination.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Measurability

variable {Ω 𝕜 X Y Z : Type*} [MeasurableSpace Ω]
  [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- An operator-valued map `F : Ω → X →L[𝕜] Y` is **strongly measurable in the strong-operator
sense** if every orbit `ω ↦ F ω x` is Bochner strongly measurable into `Y`. -/
def StrongOpMeasurable (F : Ω → X →L[𝕜] Y) : Prop :=
  ∀ x : X, StronglyMeasurable (fun ω ↦ F ω x)

theorem strongOpMeasurable_def (F : Ω → X →L[𝕜] Y) :
    StrongOpMeasurable F ↔ ∀ x : X, StronglyMeasurable (fun ω ↦ F ω x) := by
  rfl

theorem strongOpMeasurable_iff {F : Ω → X →L[𝕜] Y} :
    StrongOpMeasurable F ↔ ∀ x : X, StronglyMeasurable (fun ω ↦ F ω x) := by
  rfl

/-- An operator-valued map `F : Ω → X →L[𝕜] Y` is **almost-everywhere strongly measurable in the
strong-operator sense** with respect to `μ` if every orbit `ω ↦ F ω x` is `μ`-almost-everywhere
Bochner strongly measurable into `Y`. -/
def AEStrongOpMeasurable (F : Ω → X →L[𝕜] Y) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ x : X, AEStronglyMeasurable (fun ω ↦ F ω x) μ

theorem aeStrongOpMeasurable_def (F : Ω → X →L[𝕜] Y) (μ : Measure Ω) :
    AEStrongOpMeasurable F μ ↔ ∀ x : X, AEStronglyMeasurable (fun ω ↦ F ω x) μ := by
  rfl

theorem aeStrongOpMeasurable_iff {F : Ω → X →L[𝕜] Y} {μ : Measure Ω} :
    AEStrongOpMeasurable F μ ↔ ∀ x : X, AEStronglyMeasurable (fun ω ↦ F ω x) μ := by
  rfl

/-- Strong-operator measurability implies a.e. strong-operator measurability for any measure. -/
theorem StrongOpMeasurable.aeStrongOpMeasurable {F : Ω → X →L[𝕜] Y} (hF : StrongOpMeasurable F)
    (μ : Measure Ω) : AEStrongOpMeasurable F μ :=
  fun x ↦ (hF x).aestronglyMeasurable

/-- Bochner strong measurability in the operator norm implies strong-operator measurability. -/
theorem StronglyMeasurable.strongOpMeasurable {F : Ω → X →L[𝕜] Y} (hF : StronglyMeasurable F) :
    StrongOpMeasurable F :=
  fun x ↦ (ContinuousLinearMap.apply 𝕜 Y x).continuous.comp_stronglyMeasurable hF

/-- Bochner a.e. strong measurability in the operator norm implies a.e. strong-operator
measurability. -/
theorem AEStronglyMeasurable.aeStrongOpMeasurable {F : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStronglyMeasurable F μ) : AEStrongOpMeasurable F μ :=
  fun x ↦ (ContinuousLinearMap.apply 𝕜 Y x).continuous.comp_aestronglyMeasurable hF

/-- A constant continuous linear map defines a strong-operator measurable field. -/
@[simp]
theorem strongOpMeasurable_const (T : X →L[𝕜] Y) : StrongOpMeasurable (fun _ : Ω ↦ T) :=
  fun _ ↦ stronglyMeasurable_const

/-- The zero operator field is strong-operator measurable. -/
@[simp]
theorem strongOpMeasurable_zero : StrongOpMeasurable (0 : Ω → X →L[𝕜] Y) :=
  fun _ ↦ stronglyMeasurable_zero

/-- A constant continuous linear map defines an a.e. strong-operator measurable field. -/
@[simp]
theorem aeStrongOpMeasurable_const (T : X →L[𝕜] Y) (μ : Measure Ω) :
    AEStrongOpMeasurable (fun _ : Ω ↦ T) μ :=
  fun _ ↦ aestronglyMeasurable_const

/-- The zero operator field is a.e. strong-operator measurable. -/
@[simp]
theorem aeStrongOpMeasurable_zero (μ : Measure Ω) :
    AEStrongOpMeasurable (0 : Ω → X →L[𝕜] Y) μ :=
  fun _ ↦ aestronglyMeasurable_zero

/-- Congruence under orbitwise almost-everywhere equality. -/
theorem AEStrongOpMeasurable.congr_ae {F G : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) (hFG : ∀ x : X, (fun ω ↦ F ω x) =ᵐ[μ] (fun ω ↦ G ω x)) :
    AEStrongOpMeasurable G μ :=
  fun x ↦ (hF x).congr (hFG x)

/-- Pointwise sum of strong-operator measurable fields. -/
theorem StrongOpMeasurable.add {F G : Ω → X →L[𝕜] Y} (hF : StrongOpMeasurable F)
    (hG : StrongOpMeasurable G) : StrongOpMeasurable (F + G) :=
  fun x ↦ (hF x).add (hG x)

/-- Pointwise negation of a strong-operator measurable field. -/
theorem StrongOpMeasurable.neg {F : Ω → X →L[𝕜] Y} (hF : StrongOpMeasurable F) :
    StrongOpMeasurable (-F) :=
  fun x ↦ (hF x).neg

/-- Pointwise difference of strong-operator measurable fields. -/
theorem StrongOpMeasurable.sub {F G : Ω → X →L[𝕜] Y} (hF : StrongOpMeasurable F)
    (hG : StrongOpMeasurable G) : StrongOpMeasurable (F - G) :=
  fun x ↦ (hF x).sub (hG x)

/-- Pointwise scalar product of a strongly measurable scalar function and a strong-operator
measurable field. -/
theorem StrongOpMeasurable.smul_func {a : Ω → 𝕜} {F : Ω → X →L[𝕜] Y} (ha : StronglyMeasurable a)
    (hF : StrongOpMeasurable F) : StrongOpMeasurable (fun ω ↦ a ω • F ω) :=
  fun x ↦ ha.smul (hF x)

/-- Measurable-set indicator of a strong-operator measurable field. -/
theorem StrongOpMeasurable.indicator {F : Ω → X →L[𝕜] Y} (hF : StrongOpMeasurable F) {s : Set Ω}
    (hs : MeasurableSet s) : StrongOpMeasurable (s.indicator F) := by
  intro x
  have h_eq : (fun ω ↦ (s.indicator F ω) x) = s.indicator (fun ω ↦ F ω x) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [h_eq]
  exact (hF x).indicator hs

/-- Pointwise sum of a.e. strong-operator measurable fields. -/
theorem AEStrongOpMeasurable.add {F G : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) (hG : AEStrongOpMeasurable G μ) :
    AEStrongOpMeasurable (F + G) μ :=
  fun x ↦ (hF x).add (hG x)

/-- Pointwise negation of an a.e. strong-operator measurable field. -/
theorem AEStrongOpMeasurable.neg {F : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) : AEStrongOpMeasurable (-F) μ :=
  fun x ↦ (hF x).neg

/-- Pointwise difference of a.e. strong-operator measurable fields. -/
theorem AEStrongOpMeasurable.sub {F G : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) (hG : AEStrongOpMeasurable G μ) :
    AEStrongOpMeasurable (F - G) μ :=
  fun x ↦ (hF x).sub (hG x)

/-- Pointwise scalar product of an a.e. strongly measurable scalar function and an a.e.
strong-operator measurable field. -/
theorem AEStrongOpMeasurable.smul_func {a : Ω → 𝕜} {F : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (ha : AEStronglyMeasurable a μ) (hF : AEStrongOpMeasurable F μ) :
    AEStrongOpMeasurable (fun ω ↦ a ω • F ω) μ :=
  fun x ↦ ha.smul (hF x)

/-- Measurable-set indicator of an a.e. strong-operator measurable field. -/
theorem AEStrongOpMeasurable.indicator {F : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) {s : Set Ω} (hs : MeasurableSet s) :
    AEStrongOpMeasurable (s.indicator F) μ := by
  intro x
  have h_eq : (fun ω ↦ (s.indicator F ω) x) = s.indicator (fun ω ↦ F ω x) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [h_eq]
  exact (hF x).indicator hs

/-- Restriction of an a.e. strong-operator measurable field to a submeasure / restricted measure. -/
theorem AEStrongOpMeasurable.restrict {F : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) (s : Set Ω) : AEStrongOpMeasurable F (μ.restrict s) :=
  fun x ↦ (hF x).restrict

private lemma strongOpMeasurable_apply_simpleFunc {F : Ω → X →L[𝕜] Y} (hF : StrongOpMeasurable F)
    (s : SimpleFunc Ω X) : StronglyMeasurable (fun ω ↦ F ω (s ω)) := by
  classical
  have h_eq : (fun ω ↦ F ω (s ω)) =
      fun ω ↦ ∑ x ∈ s.range, (s ⁻¹' {x}).indicator (fun ω' ↦ F ω' x) ω := by
    ext ω
    have hmem : s ω ∈ s.range := SimpleFunc.mem_range_self s ω
    rw [Finset.sum_eq_single (s ω)]
    · simp
    · intro b _ hb
      have hnot : ω ∉ s ⁻¹' {b} := by simp [Ne.symm hb]
      simp [hnot]
    · intro habs
      exact False.elim (habs hmem)
  rw [h_eq]
  exact Finset.stronglyMeasurable_fun_sum s.range fun x _ ↦
    (hF x).indicator (s.measurableSet_fiber x)

private lemma aeStrongOpMeasurable_apply_simpleFunc {F : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) (s : SimpleFunc Ω X) :
    AEStronglyMeasurable (fun ω ↦ F ω (s ω)) μ := by
  classical
  have h_eq : (fun ω ↦ F ω (s ω)) =
      fun ω ↦ ∑ x ∈ s.range, (s ⁻¹' {x}).indicator (fun ω' ↦ F ω' x) ω := by
    ext ω
    have hmem : s ω ∈ s.range := SimpleFunc.mem_range_self s ω
    rw [Finset.sum_eq_single (s ω)]
    · simp
    · intro b _ hb
      have hnot : ω ∉ s ⁻¹' {b} := by simp [Ne.symm hb]
      simp [hnot]
    · intro habs
      exact False.elim (habs hmem)
  rw [h_eq]
  exact Finset.aestronglyMeasurable_fun_sum s.range fun x _ ↦
    (hF x).indicator (s.measurableSet_fiber x)

/-- **Bochner–Strong-Operator Product Measurability**: Applying a strong-operator measurable field
`F : Ω → X →L[𝕜] Y` pointwise to a Bochner strongly measurable function `f : Ω → X` yields a
Bochner strongly measurable function `fun ω ↦ F ω (f ω)`. -/
theorem StrongOpMeasurable.apply_func {F : Ω → X →L[𝕜] Y} {f : Ω → X}
    (hF : StrongOpMeasurable F) (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun ω ↦ F ω (f ω)) := by
  refine stronglyMeasurable_of_tendsto atTop
    (fun n ↦ strongOpMeasurable_apply_simpleFunc hF (hf.approx n)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact ((F ω).continuous.tendsto (f ω)).comp (hf.tendsto_approx ω)

/-- **Almost-Everywhere Bochner–Strong-Operator Product Measurability**: Applying an a.e.
strong-operator measurable field `F : Ω → X →L[𝕜] Y` pointwise to an a.e. strongly measurable
function `f : Ω → X` yields an a.e. strongly measurable function `fun ω ↦ F ω (f ω)`. -/
theorem AEStrongOpMeasurable.apply_func {F : Ω → X →L[𝕜] Y} {f : Ω → X} {μ : Measure Ω}
    (hF : AEStrongOpMeasurable F μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ω ↦ F ω (f ω)) μ := by
  have hmk : StronglyMeasurable (hf.mk f) := hf.stronglyMeasurable_mk
  have hlim : AEStronglyMeasurable (fun ω ↦ F ω (hf.mk f ω)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ aeStrongOpMeasurable_apply_simpleFunc hF (hmk.approx n)) ?_
    exact Eventually.of_forall fun ω ↦
      ((F ω).continuous.tendsto (hf.mk f ω)).comp (hmk.tendsto_approx ω)
  refine hlim.congr ?_
  filter_upwards [hf.ae_eq_mk] with ω hω
  rw [hω]

/-- Pointwise operator composition of strong-operator measurable fields is strong-operator
measurable. -/
theorem StrongOpMeasurable.comp_func {G : Ω → Y →L[𝕜] Z} {F : Ω → X →L[𝕜] Y}
    (hG : StrongOpMeasurable G) (hF : StrongOpMeasurable F) :
    StrongOpMeasurable (fun ω ↦ (G ω).comp (F ω)) :=
  fun x ↦ hG.apply_func (hF x)

/-- Pointwise operator composition of a.e. strong-operator measurable fields is a.e.
strong-operator measurable. -/
theorem AEStrongOpMeasurable.comp_func {G : Ω → Y →L[𝕜] Z} {F : Ω → X →L[𝕜] Y} {μ : Measure Ω}
    (hG : AEStrongOpMeasurable G μ) (hF : AEStrongOpMeasurable F μ) :
    AEStrongOpMeasurable (fun ω ↦ (G ω).comp (F ω)) μ :=
  fun x ↦ hG.apply_func (hF x)

/-- **Separable-Range Pointwise Domination**: Suppose `G : Ω → X →L[𝕜] Y` and `H : Ω → X →L[𝕜] Z`
are arbitrary pointwise continuous linear operator families, `ρ : Y → ℝ≥0∞` is continuous,
`C : ℝ≥0` is a finite constant, and for every fixed vector `x : X`,
`ρ (G ω x) ≤ (C : ℝ≥0∞) * ‖H ω x‖ₑ` holds `μ`-almost everywhere. Then for every `μ`-a.e. Bochner
strongly measurable function `f : Ω → X`, `ρ (G ω (f ω)) ≤ (C : ℝ≥0∞) * ‖H ω (f ω)‖ₑ` holds
`μ`-almost everywhere. -/
theorem ae_le_mul_enorm_of_forall_const
    (G : Ω → X →L[𝕜] Y) (H : Ω → X →L[𝕜] Z) {ρ : Y → ℝ≥0∞} (hρ : Continuous ρ)
    (C : ℝ≥0) {μ : Measure Ω}
    (hconst : ∀ x : X, ∀ᵐ ω ∂μ, ρ (G ω x) ≤ (C : ℝ≥0∞) * ‖H ω x‖ₑ)
    {f : Ω → X} (hf : AEStronglyMeasurable f μ) :
    ∀ᵐ ω ∂μ, ρ (G ω (f ω)) ≤ (C : ℝ≥0∞) * ‖H ω (f ω)‖ₑ := by
  let g : Ω → X := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  obtain ⟨D, hD_cnt, hD_sub⟩ : ∃ D : Set X, D.Countable ∧ range g ⊆ closure D := by
    rcases hg_sm.isSeparable_range with ⟨D, hD_cnt, hD_sub⟩
    exact ⟨D, hD_cnt, hD_sub⟩
  have hD_ae : ∀ᵐ ω ∂μ, ∀ d ∈ D, ρ (G ω d) ≤ (C : ℝ≥0∞) * ‖H ω d‖ₑ :=
    (ae_ball_iff hD_cnt).mpr fun d _ ↦ hconst d
  filter_upwards [hf.ae_eq_mk, hD_ae] with ω hω_eq hωD
  rw [hω_eq]
  have hmem_cl : g ω ∈ closure D := hD_sub (mem_range_self ω)
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  have h_lhs : Tendsto (fun n ↦ ρ (G ω (seq n))) atTop (𝓝 (ρ (G ω (g ω)))) :=
    ((hρ.comp (G ω).continuous).tendsto (g ω)).comp hseq_lim
  have h_rhs :
      Tendsto (fun n ↦ (C : ℝ≥0∞) * ‖H ω (seq n)‖ₑ) atTop (𝓝 ((C : ℝ≥0∞) * ‖H ω (g ω)‖ₑ)) := by
    have h_enorm : Continuous (fun z : Z ↦ ‖z‖ₑ) := continuous_eNorm
    have h_mul : Continuous (fun r : ℝ≥0∞ ↦ (C : ℝ≥0∞) * r) :=
      ENNReal.continuous_const_mul ENNReal.coe_ne_top
    exact ((h_mul.comp (h_enorm.comp (H ω).continuous)).tendsto (g ω)).comp hseq_lim
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun n ↦ hωD (seq n) (hseq_mem n))

end Measurability

/-! ### Strong-Operator $L^p$ Spaces and Induced Quasi-Seminorms -/

section LpSpaces

variable {Ω 𝕜 X Y : Type*} [MeasurableSpace Ω]
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- An operator field `F : Ω → X →L[𝕜] Y` belongs to the **strong-operator $L^p$ class**
`MemStrongOpLp F p μ` (`L^p_{so}(Ω; L(X, Y))`) if every orbit `ω ↦ F ω x` belongs to `MemLp · p μ`.
When `p = 0`, this coincides with `AEStrongOpMeasurable F μ`. -/
def MemStrongOpLp (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ x : X, MemLp (fun ω ↦ F ω x) p μ

theorem memStrongOpLp_def (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) :
    MemStrongOpLp F p μ ↔ ∀ x : X, MemLp (fun ω ↦ F ω x) p μ := by
  rfl

theorem memStrongOpLp_iff {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω} :
    MemStrongOpLp F p μ ↔ ∀ x : X, MemLp (fun ω ↦ F ω x) p μ := by
  rfl

/-- At exponent `p = 0`, `MemStrongOpLp F 0 μ` is equivalent to `AEStrongOpMeasurable F μ`. -/
@[simp]
theorem memStrongOpLp_zero_iff {F : Ω → X →L[𝕜] Y} {μ : Measure Ω} :
    MemStrongOpLp F 0 μ ↔ AEStrongOpMeasurable F μ := by
  simp [MemStrongOpLp, AEStrongOpMeasurable]

/-- Every `MemStrongOpLp F p μ` field is a.e. strong-operator measurable. -/
theorem MemStrongOpLp.aeStrongOpMeasurable {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : MemStrongOpLp F p μ) : AEStrongOpMeasurable F μ :=
  fun x ↦ (hF x).aestronglyMeasurable

/-- Every operator-norm `MemLp` field belongs to `MemStrongOpLp`. -/
theorem MemLp.memStrongOpLp {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω} (hF : MemLp F p μ) :
    MemStrongOpLp F p μ :=
  fun x ↦ ((ContinuousLinearMap.apply 𝕜 Y x).lipschitzWith).comp_memLp (by simp) hF

/-- The zero operator field belongs to `MemStrongOpLp` for every `p` and `μ`. -/
@[simp]
theorem memStrongOpLp_zero (p : ℝ≥0∞) (μ : Measure Ω) :
    MemStrongOpLp (0 : Ω → X →L[𝕜] Y) p μ :=
  fun _ ↦ MemLp.zero

/-- On a finite measure space, every constant operator belongs to `MemStrongOpLp`. -/
theorem memStrongOpLp_const (T : X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) [IsFiniteMeasure μ] :
    MemStrongOpLp (fun _ : Ω ↦ T) p μ :=
  fun x ↦ memLp_const (T x)

/-- Closure of `MemStrongOpLp` under addition. -/
theorem MemStrongOpLp.add {F G : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : MemStrongOpLp F p μ) (hG : MemStrongOpLp G p μ) : MemStrongOpLp (F + G) p μ :=
  fun x ↦ (hF x).add (hG x)

/-- Closure of `MemStrongOpLp` under negation. -/
theorem MemStrongOpLp.neg {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : MemStrongOpLp F p μ) : MemStrongOpLp (-F) p μ :=
  fun x ↦ (hF x).neg

/-- Closure of `MemStrongOpLp` under subtraction. -/
theorem MemStrongOpLp.sub {F G : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : MemStrongOpLp F p μ) (hG : MemStrongOpLp G p μ) : MemStrongOpLp (F - G) p μ :=
  fun x ↦ (hF x).sub (hG x)

/-- Closure of `MemStrongOpLp` under scalar multiplication by a constant. -/
theorem MemStrongOpLp.const_smul {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : MemStrongOpLp F p μ) (c : 𝕜) : MemStrongOpLp (c • F) p μ :=
  fun x ↦ (hF x).const_smul c

/-- Closure of `MemStrongOpLp` under measurable indicators. -/
theorem MemStrongOpLp.indicator {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω} {s : Set Ω}
    (hs : MeasurableSet s) (hF : MemStrongOpLp F p μ) : MemStrongOpLp (s.indicator F) p μ := by
  intro x
  have h_eq : (fun ω ↦ (s.indicator F ω) x) = s.indicator (fun ω ↦ F ω x) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [h_eq]
  exact MemLp.indicator hs.nullMeasurableSet (hF x)

/-- Closure of `MemStrongOpLp` under restriction to a subset. -/
theorem MemStrongOpLp.restrict {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : MemStrongOpLp F p μ) (s : Set Ω) : MemStrongOpLp F p (μ.restrict s) :=
  fun x ↦ (hF x).restrict s

/-- The **orbitwise induced $L^p$ extended quasi-seminorm** `ρ_{L^p(Ω, F)}(x) = ‖F(·) x‖_{L^p(μ)}`
of an operator field `F : Ω → X →L[𝕜] Y` evaluated at `x : X`. -/
def eInducedLpNorm (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) (x : X) : ℝ≥0∞ :=
  eLpNorm (fun ω ↦ F ω x) p μ

theorem eInducedLpNorm_def (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) (x : X) :
    eInducedLpNorm F p μ x = eLpNorm (fun ω ↦ F ω x) p μ := by
  rfl

@[simp]
theorem eInducedLpNorm_zero_right (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) :
    eInducedLpNorm F p μ 0 = 0 := by
  simp [eInducedLpNorm]

@[simp]
theorem eInducedLpNorm_zero_left (p : ℝ≥0∞) (μ : Measure Ω) (x : X) :
    eInducedLpNorm (0 : Ω → X →L[𝕜] Y) p μ x = 0 := by
  simp [eInducedLpNorm]

@[simp]
theorem eInducedLpNorm_neg_right (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) (x : X) :
    eInducedLpNorm F p μ (-x) = eInducedLpNorm F p μ x := by
  rw [eInducedLpNorm, eInducedLpNorm]
  have h_eq : (fun ω ↦ F ω (-x)) = -(fun ω ↦ F ω x) := by ext ω; simp
  rw [h_eq, eLpNorm_neg]

theorem eInducedLpNorm_smul_right (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) (c : 𝕜) (x : X) :
    eInducedLpNorm F p μ (c • x) = ‖c‖ₑ * eInducedLpNorm F p μ x := by
  rw [eInducedLpNorm, eInducedLpNorm]
  have h_eq : (fun ω ↦ F ω (c • x)) = c • (fun ω ↦ F ω x) := by ext ω; simp
  rw [h_eq, eLpNorm_const_smul]

theorem eInducedLpNorm_add_le {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure Ω)
    (x z : X) :
    eInducedLpNorm F p μ (x + z) ≤ eInducedLpNorm F p μ x + eInducedLpNorm F p μ z := by
  rw [eInducedLpNorm, eInducedLpNorm, eInducedLpNorm]
  have h_eq : (fun ω ↦ F ω (x + z)) = (fun ω ↦ F ω x) + (fun ω ↦ F ω z) := by ext ω; simp
  rw [h_eq]
  exact eLpNorm_add_le hp

theorem eInducedLpNorm_add_le_quasi (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) (x z : X) :
    eInducedLpNorm F p μ (x + z) ≤
      ENNReal.LpAddConst p * (eInducedLpNorm F p μ x + eInducedLpNorm F p μ z) := by
  rw [eInducedLpNorm, eInducedLpNorm, eInducedLpNorm]
  have h_eq : (fun ω ↦ F ω (x + z)) = (fun ω ↦ F ω x) + (fun ω ↦ F ω z) := by ext ω; simp
  rw [h_eq]
  exact eLpNorm_add_le' p

/-- **$p$-Subadditivity of Induced $L^p$ Quasi-Seminorms (`0 < p ≤ 1`)**: When `0 < p ≤ 1` and `F`
is a.e. strong-operator measurable, `(ρ_{L^p}(x + z))^{p} ≤ (ρ_{L^p}(x))^{p} + (ρ_{L^p}(z))^{p}`. -/
theorem eInducedLpNorm_rpow_add_le {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hp₀ : p ≠ 0) (hp₁ : p ≤ 1) (hF : AEStrongOpMeasurable F μ) (x z : X) :
    eInducedLpNorm F p μ (x + z) ^ p.toReal ≤
      eInducedLpNorm F p μ x ^ p.toReal + eInducedLpNorm F p μ z ^ p.toReal := by
  have hptop : p ≠ ∞ := (hp₁.trans_lt ENNReal.one_lt_top).ne
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hptop
  have hle1 : p.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp₁
  have hx : AEStronglyMeasurable (fun ω ↦ F ω x) μ := hF x
  have hz : AEStronglyMeasurable (fun ω ↦ F ω z) μ := hF z
  have hxz : AEStronglyMeasurable (fun ω ↦ F ω (x + z)) μ := hF (x + z)
  rw [eInducedLpNorm, eInducedLpNorm, eInducedLpNorm,
    eLpNorm_eq_eLpNorm' hp₀ hptop hxz, eLpNorm_eq_eLpNorm' hp₀ hptop hx,
    eLpNorm_eq_eLpNorm' hp₀ hptop hz]
  simp only [eLpNorm'_eq_lintegral_eNorm, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hpos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hpos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hpos.ne', ENNReal.rpow_one,
    ← lintegral_add_left' (hx.eNorm.pow_const p.toReal)]
  refine lintegral_mono fun ω ↦ ?_
  rw [map_add]
  calc
    ‖F ω x + F ω z‖ₑ ^ p.toReal ≤ (‖F ω x‖ₑ + ‖F ω z‖ₑ) ^ p.toReal :=
      ENNReal.rpow_le_rpow (eNorm_add_le _ _) hpos.le
    _ ≤ ‖F ω x‖ₑ ^ p.toReal + ‖F ω z‖ₑ ^ p.toReal :=
      ENNReal.rpow_add_le_add_rpow _ _ hpos.le hle1

/-- On a probability space, `eInducedLpNorm F u μ x` is monotone in the exponent `u : ℝ≥0∞`. -/
theorem eInducedLpNorm_mono_exponent (F : Ω → X →L[𝕜] Y) {u v : ℝ≥0∞} (huv : u ≤ v)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : X) :
    eInducedLpNorm F u μ x ≤ eInducedLpNorm F v μ x :=
  eLpNorm_le_eLpNorm_of_exponent_le huv

/-- If `F ∈ MemStrongOpLp F p μ`, then `eInducedLpNorm F p μ x < ∞` for every `x : X`. -/
theorem MemStrongOpLp.eInducedLpNorm_lt_top {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : MemStrongOpLp F p μ) (x : X) : eInducedLpNorm F p μ x < ∞ :=
  (hF x).eLpNorm_lt_top

/-- The **strong-operator $L^p$ supremum norm**
`‖F‖_{L^p_{so}(Ω)} = sup_{‖x‖ ≤ 1} ‖F(·) x‖_{L^p(μ)}`. -/
def eStrongOpLpNorm (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (x : X) (_ : ‖x‖ ≤ 1), eInducedLpNorm F p μ x

theorem eStrongOpLpNorm_def (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) :
    eStrongOpLpNorm F p μ = ⨆ (x : X) (_ : ‖x‖ ≤ 1), eInducedLpNorm F p μ x := by
  rfl

@[simp]
theorem eStrongOpLpNorm_zero (p : ℝ≥0∞) (μ : Measure Ω) :
    eStrongOpLpNorm (0 : Ω → X →L[𝕜] Y) p μ = 0 := by
  simp [eStrongOpLpNorm]

theorem le_eStrongOpLpNorm_of_norm_le_one {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    {x : X} (hx : ‖x‖ ≤ 1) :
    eInducedLpNorm F p μ x ≤ eStrongOpLpNorm F p μ :=
  le_iSup₂ (f := fun (y : X) (_ : ‖y‖ ≤ 1) ↦ eInducedLpNorm F p μ y) x hx

/-- The strong-operator `L^p` norm is bounded by the Bochner operator-norm `L^p` seminorm whenever
`F` is Bochner `μ`-a.e. strongly measurable. -/
theorem eStrongOpLpNorm_le_eLpNorm {F : Ω → X →L[𝕜] Y} {p : ℝ≥0∞} {μ : Measure Ω}
    (hF : AEStronglyMeasurable F μ) :
    eStrongOpLpNorm F p μ ≤ eLpNorm F p μ := by
  refine iSup₂_le fun x hx ↦ ?_
  refine eLpNorm_mono_eNorm (hF.aeStrongOpMeasurable x) fun ω ↦ ?_
  calc
    ‖F ω x‖ₑ ≤ ‖F ω‖ₑ * ‖x‖ₑ := ContinuousLinearMap.le_opENorm (F ω) x
    _ ≤ ‖F ω‖ₑ * 1 := by
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr hx
    _ = ‖F ω‖ₑ := mul_one _

end LpSpaces

section LpSpacesRCLike

variable {Ω 𝕜 X Y : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Over `ℝ` or `ℂ` (`[RCLike 𝕜]`), `eInducedLpNorm F p μ x ≤ ‖x‖ₑ * eStrongOpLpNorm F p μ` for
every `x : X`. -/
theorem eInducedLpNorm_le_mul_eStrongOpLpNorm
    (F : Ω → X →L[𝕜] Y) (p : ℝ≥0∞) (μ : Measure Ω) (x : X) :
    eInducedLpNorm F p μ x ≤ ‖x‖ₑ * eStrongOpLpNorm F p μ := by
  by_cases hx0 : ‖x‖ = 0
  · have h_zero : eInducedLpNorm F p μ x = 0 := by
      have h_ae : (fun ω ↦ F ω x) = 0 := by
        ext ω
        apply norm_eq_zero.mp
        exact le_antisymm ((F ω).le_opNorm x |>.trans (by simp [hx0])) (norm_nonneg _)
      simp [eInducedLpNorm, h_ae]
    simp [h_zero]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let c : 𝕜 := (‖x‖ : 𝕜)
    have hc_ne : c ≠ 0 := by
      rw [Ne, RCLike.ofReal_eq_zero]
      exact hx0
    have hy_norm : ‖c⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx0]
    have hx_eq : x = c • (c⁻¹ • x) := by simp [smul_smul, mul_inv_cancel₀ hc_ne]
    calc
      eInducedLpNorm F p μ x = eInducedLpNorm F p μ (c • (c⁻¹ • x)) := by rw [← hx_eq]
      _ = ‖c‖ₑ * eInducedLpNorm F p μ (c⁻¹ • x) := eInducedLpNorm_smul_right F p μ c (c⁻¹ • x)
      _ ≤ ‖x‖ₑ * eStrongOpLpNorm F p μ := by
        have hc_enorm : ‖c‖ₑ = ‖x‖ₑ := by
          rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
          congr 1
          ext
          simp [c]
        rw [hc_enorm]
        exact mul_le_mul_right (le_eStrongOpLpNorm_of_norm_le_one hy_norm) ‖x‖ₑ

end LpSpacesRCLike

end MeasureTheory
