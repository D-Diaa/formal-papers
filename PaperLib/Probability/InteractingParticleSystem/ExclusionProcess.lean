module

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Symmetric Exclusion Jump Rates, Occupation Fields, Carré du Champ, and Dirichlet Forms

Static, generator, variational, and càdlàg path-functional theory of symmetric exclusion processes
on general site spaces `S`.

## Main declarations

- `ProbabilityTheory.IsSymmetricExclusionRate`: symmetric exclusion jump rate predicate.
- `ProbabilityTheory.exclusionBondCenteredSq`: centered squared bond occupation difference.
- `ProbabilityTheory.exclusionField`: centered linear occupation field on `S → Bool`.
- `ProbabilityTheory.exclusionDriftWeight`: discrete Laplacian drift `∑' y, c x y * (w y - w x)`.
- `ProbabilityTheory.exclusionCarreDuChamp`: exclusion carré du champ operator.
- `ProbabilityTheory.exclusionBondIntegral`, `ProbabilityTheory.exclusionDirichletForm`:
  single-bond `L²` swap integral and symmetric exclusion Dirichlet form.
- `ProbabilityTheory.clampTimeIcc`, `ProbabilityTheory.exclusionDynkinMartingale`,
  `ProbabilityTheory.exclusionQuadVar`: interval clamping and càdlàg Dynkin martingale and
  predictable quadratic-variation path functionals.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Symmetric Exclusion Jump Rates -/

section ExclusionRate

variable {S : Type*}

/-- Symmetric exclusion jump rate kernel: zero diagonal, symmetry, nonnegativity, and uniformly
bounded row sums. -/
def IsSymmetricExclusionRate (c : S → S → ℝ) : Prop :=
  (∀ x, c x x = 0) ∧ (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M)

/-- Definitional expansion of `IsSymmetricExclusionRate`. -/
theorem isSymmetricExclusionRate_def (c : S → S → ℝ) :
    IsSymmetricExclusionRate c =
      ((∀ x, c x x = 0) ∧ (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M)) := rfl

@[simp, grind =]
theorem isSymmetricExclusionRate_iff {c : S → S → ℝ} :
    IsSymmetricExclusionRate c ↔
      (∀ x, c x x = 0) ∧ (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M) := Iff.rfl

namespace IsSymmetricExclusionRate

/-- Diagonal entries vanish. -/
theorem diag {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (x : S) : c x x = 0 := hc.1 x

/-- Symmetry `c x y = c y x`. -/
theorem symm {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (x y : S) : c x y = c y x :=
  hc.2.1 x y

/-- Pointwise nonnegativity `0 ≤ c x y`. -/
theorem nonneg {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (x y : S) : 0 ≤ c x y :=
  hc.2.2.1 x y

/-- Uniform row-sum bound witness. -/
theorem exists_rowSum_le {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M := hc.2.2.2

/-- Row summability `Summable (c x)`. -/
theorem summable_row {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (x : S) : Summable (c x) :=
  let ⟨_, _, hM⟩ := hc.exists_rowSum_le; (hM x).1

/-- Column summability `Summable (fun x ↦ c x y)`. -/
theorem summable_col {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (y : S) :
    Summable (fun x ↦ c x y) := by simpa only [hc.symm _ y] using hc.summable_row y

/-- The zero rate kernel satisfies `IsSymmetricExclusionRate`. -/
theorem zero : IsSymmetricExclusionRate (0 : S → S → ℝ) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, 0, le_rfl, fun _ ↦ ⟨summable_zero, by simp⟩⟩

/-- Pointwise sum closure of `IsSymmetricExclusionRate`. -/
theorem add {c₁ c₂ : S → S → ℝ} (h₁ : IsSymmetricExclusionRate c₁)
    (h₂ : IsSymmetricExclusionRate c₂) : IsSymmetricExclusionRate (c₁ + c₂) := by
  obtain ⟨M₁, hM₁, hb₁⟩ := h₁.exists_rowSum_le; obtain ⟨M₂, hM₂, hb₂⟩ := h₂.exists_rowSum_le
  refine ⟨fun x ↦ by simp [h₁.diag x, h₂.diag x], fun x y ↦ by simp [h₁.symm x y, h₂.symm x y],
    fun x y ↦ add_nonneg (h₁.nonneg x y) (h₂.nonneg x y),
    M₁ + M₂, add_nonneg hM₁ hM₂, fun x ↦ ⟨(hb₁ x).1.add (hb₂ x).1, ?_⟩⟩
  exact (((hb₁ x).1).tsum_add (hb₂ x).1).trans_le (add_le_add (hb₁ x).2 (hb₂ x).2)

/-- Nonnegative scalar closure of `IsSymmetricExclusionRate`. -/
theorem smul {a : ℝ} (ha : 0 ≤ a) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) :
    IsSymmetricExclusionRate (a • c) := by
  obtain ⟨M, hM, hb⟩ := hc.exists_rowSum_le
  refine ⟨fun x ↦ by simp [hc.diag x], fun x y ↦ by simp [hc.symm x y],
    fun x y ↦ mul_nonneg ha (hc.nonneg x y),
    a * M, mul_nonneg ha hM, fun x ↦ ⟨(hb x).1.mul_left a, ?_⟩⟩
  exact tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left (hb x).2 ha)

end IsSymmetricExclusionRate

/-- The zero jump-rate kernel satisfies `IsSymmetricExclusionRate`. -/
theorem isSymmetricExclusionRate_zero : IsSymmetricExclusionRate (0 : S → S → ℝ) := .zero

/-- `fun _ _ ↦ (0 : ℝ)` satisfies `IsSymmetricExclusionRate`. -/
theorem isSymmetricExclusionRate_fun_zero :
    IsSymmetricExclusionRate (fun _ _ : S ↦ (0 : ℝ)) := .zero

end ExclusionRate

/-! ### Part 2: Bernoulli Occupation Moments and Centered Bond-Variance Chaos -/

section BernoulliMoments

variable {S : Type*}

@[continuity, fun_prop]
private lemma continuous_occInd : Continuous occInd := continuous_bot

@[fun_prop]
private lemma measurable_occInd : Measurable occInd := measurable_of_countable occInd

@[continuity, fun_prop]
private lemma continuous_occInd_eval (x : S) : Continuous (fun η : S → Bool ↦ occInd (η x)) :=
  continuous_occInd.comp (continuous_apply x)

@[fun_prop]
private lemma measurable_occInd_eval (x : S) : Measurable (fun η : S → Bool ↦ occInd (η x)) :=
  measurable_occInd.comp (measurable_pi_apply x)

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using h ω)

private lemma abs_integral_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω ∂μ| ≤ C :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono (integrable_of_abs_le (continuous_abs.measurable.comp hf) C
      fun ω ↦ by dsimp only [Function.comp_apply]; rw [abs_abs]; exact h ω)
      (integrable_const C) h).trans_eq (by simp)

private lemma integral_tsum_of_abs_le {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : ι → Ω → ℝ) {B : ι → ℝ}
    (hf : ∀ i, Measurable (f i)) (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    (hle : ∀ i ω, |f i ω| ≤ B i) :
    ∫ ω, (∑' i, f i ω) ∂μ = ∑' i, ∫ ω, f i ω ∂μ := by
  refine integral_tsum (fun i ↦ (hf i).aestronglyMeasurable) ?_
  have hterm : (fun i ↦ ∫⁻ ω, ‖f i ω‖ₑ ∂μ) ≤ fun i ↦ ENNReal.ofReal (B i) := fun i ↦
    calc ∫⁻ ω, ‖f i ω‖ₑ ∂μ
        ≤ ∫⁻ _ : Ω, ENNReal.ofReal (B i) ∂μ := lintegral_mono fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hle i ω)
      _ = ENNReal.ofReal (B i) := by simp
  exact ne_top_of_le_ne_top
    ((ENNReal.ofReal_tsum_of_nonneg hB0 hB).symm ▸ ENNReal.ofReal_ne_top) (tsum_le_tsum hterm)

private lemma abs_occInd_sub_le (b : ℝ) (β : Bool) : |occInd β - b| ≤ 1 + |b| := by
  cases β <;> simp only [occInd_true, occInd_false, zero_sub, abs_neg]
  · linarith
  · exact (abs_sub 1 b).trans (by simp)

private lemma abs_occInd_sub_le_one (b : unitInterval) (β : Bool) :
    |occInd β - (b : ℝ)| ≤ 1 := by
  cases β <;> simp only [occInd_true, occInd_false, zero_sub, abs_neg]
  · rw [abs_of_nonneg b.2.1]; exact b.2.2
  · rw [abs_of_nonneg (sub_nonneg.mpr b.2.2)]; linarith [b.2.1]

private lemma occInd_sub_occInd_sq_le_one (β₁ β₂ : Bool) :
    (occInd β₁ - occInd β₂) ^ 2 ≤ 1 := by cases β₁ <;> cases β₂ <;> norm_num

private lemma abs_occInd_sub_occInd_le_one (β₁ β₂ : Bool) :
    |occInd β₁ - occInd β₂| ≤ 1 := by cases β₁ <;> cases β₂ <;> norm_num

@[simp]
theorem integral_occInd_bernoulliHomMeasure (b : unitInterval) (x : S) :
    ∫ η, occInd (η x) ∂bernoulliHomMeasure S b = (b : ℝ) := by
  have hs : MeasurableSet {ζ : S → Bool | ζ x = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply x)
  have heq : (fun η : S → Bool ↦ occInd (η x)) =
      {ζ : S → Bool | ζ x = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext η; cases h : η x <;> simp [h]
  rw [heq, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
    bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

@[simp]
theorem integral_occInd_sub_bernoulliHomMeasure (b : unitInterval) (x : S) :
    ∫ η, (occInd (η x) - (b : ℝ)) ∂bernoulliHomMeasure S b = 0 := by
  have h1 : Integrable (fun η : S → Bool ↦ occInd (η x)) (bernoulliHomMeasure S b) :=
    integrable_of_abs_le (by fun_prop) 1 fun η ↦ by cases η x <;> simp
  rw [integral_sub h1 (integrable_const _), integral_occInd_bernoulliHomMeasure, integral_const,
    probReal_univ, smul_eq_mul, one_mul, sub_self]

@[simp]
theorem integral_occInd_sub_sq_bernoulliHomMeasure (b : unitInterval) (x : S) :
    ∫ η, (occInd (η x) - (b : ℝ)) ^ 2 ∂bernoulliHomMeasure S b = (b : ℝ) * (1 - (b : ℝ)) := by
  have hsub := integrable_of_abs_le (μ := bernoulliHomMeasure S b)
    (f := fun η ↦ occInd (η x) - (b : ℝ)) (by fun_prop) 1 fun η ↦ abs_occInd_sub_le_one b (η x)
  simp_rw [show ∀ β : Bool, (occInd β - (b : ℝ)) ^ 2 =
    (1 - 2 * (b : ℝ)) * (occInd β - (b : ℝ)) + (b : ℝ) * (1 - (b : ℝ)) from
    fun β ↦ by cases β <;> simp <;> ring]
  rw [integral_add (hsub.const_mul _) (integrable_const _), integral_const_mul,
    integral_occInd_sub_bernoulliHomMeasure, mul_zero, zero_add, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- At distinct sites `x ≠ y`, centered occupations are uncorrelated under
`bernoulliHomMeasure S b`. -/
theorem integral_occInd_sub_mul_of_ne_bernoulliHomMeasure (b : unitInterval) {x y : S}
    (hxy : x ≠ y) :
    ∫ η, (occInd (η x) - (b : ℝ)) * (occInd (η y) - (b : ℝ)) ∂bernoulliHomMeasure S b = 0 := by
  have hind : IndepFun (fun η : S → Bool ↦ occInd (η x) - (b : ℝ))
      (fun η : S → Bool ↦ occInd (η y) - (b : ℝ)) (bernoulliHomMeasure S b) := by
    rw [bernoulliHomMeasure_def]
    exact ((iIndepFun_eval_bernoulliProdMeasure (fun _ : S ↦ b)).indepFun hxy).comp
      (measurable_of_countable fun β ↦ occInd β - (b : ℝ))
      (measurable_of_countable fun β ↦ occInd β - (b : ℝ))
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      ((measurable_occInd_eval x).sub measurable_const).aestronglyMeasurable
      ((measurable_occInd_eval y).sub measurable_const).aestronglyMeasurable,
    integral_occInd_sub_bernoulliHomMeasure, zero_mul]

/-- Centered squared bond occupation difference
`Z_{x, y}(η) = (occInd (η y) - occInd (η x)) ^ 2 - 2 * b * (1 - b)`. -/
def exclusionBondCenteredSq (b : ℝ) (x y : S) (η : S → Bool) : ℝ :=
  (occInd (η y) - occInd (η x)) ^ 2 - 2 * b * (1 - b)

/-- Definitional expansion of `exclusionBondCenteredSq`. -/
theorem exclusionBondCenteredSq_def (b : ℝ) (x y : S) (η : S → Bool) :
    exclusionBondCenteredSq b x y η = (occInd (η y) - occInd (η x)) ^ 2 - 2 * b * (1 - b) := rfl

/-- Symmetry of `exclusionBondCenteredSq` in the site pair `(x, y)`. -/
@[grind =]
theorem exclusionBondCenteredSq_comm (b : ℝ) (x y : S) (η : S → Bool) :
    exclusionBondCenteredSq b x y η = exclusionBondCenteredSq b y x η := by
  simp only [exclusionBondCenteredSq_def]; ring

/-- Two-site chaos decomposition of `exclusionBondCenteredSq`. -/
theorem exclusionBondCenteredSq_chaos_eq (b : ℝ) (x y : S) (η : S → Bool) :
    exclusionBondCenteredSq b x y η =
      (1 - 2 * b) * ((occInd (η x) - b) + (occInd (η y) - b)) -
        2 * ((occInd (η x) - b) * (occInd (η y) - b)) := by
  rw [exclusionBondCenteredSq_def]; cases η x <;> cases η y <;> simp <;> ring

@[fun_prop]
private lemma measurable_exclusionBondCenteredSq (b : ℝ) (x y : S) :
    Measurable (exclusionBondCenteredSq b x y) := by unfold exclusionBondCenteredSq; fun_prop

private lemma abs_exclusionBondCenteredSq_le_one (b : unitInterval) (x y : S) (η : S → Bool) :
    |exclusionBondCenteredSq (b : ℝ) x y η| ≤ 1 := by
  have h0 : 0 ≤ 2 * (b : ℝ) * (1 - (b : ℝ)) := by nlinarith [b.2.1, b.2.2]
  have h1 : 2 * (b : ℝ) * (1 - (b : ℝ)) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * (b : ℝ) - 1)]
  rcases (by cases η x <;> cases η y <;> simp :
      (occInd (η y) - occInd (η x)) ^ 2 = 0 ∨ (occInd (η y) - occInd (η x)) ^ 2 = 1) with h | h <;>
    rw [exclusionBondCenteredSq_def, h, abs_le] <;> constructor <;> linarith

/-- For distinct sites `x ≠ y`, `exclusionBondCenteredSq (b : ℝ) x y` has mean `0` under
`bernoulliHomMeasure S b`. -/
theorem integral_exclusionBondCenteredSq_of_ne (b : unitInterval) {x y : S} (hxy : x ≠ y) :
    ∫ η, exclusionBondCenteredSq (b : ℝ) x y η ∂bernoulliHomMeasure S b = 0 := by
  have hx := integrable_of_abs_le (μ := bernoulliHomMeasure S b)
    (f := fun η ↦ occInd (η x) - (b : ℝ)) (by fun_prop) 1 fun η ↦ abs_occInd_sub_le_one b (η x)
  have hy := integrable_of_abs_le (μ := bernoulliHomMeasure S b)
    (f := fun η ↦ occInd (η y) - (b : ℝ)) (by fun_prop) 1 fun η ↦ abs_occInd_sub_le_one b (η y)
  have hsum : Integrable (fun η ↦ (occInd (η x) - (b : ℝ)) + (occInd (η y) - (b : ℝ)))
      (bernoulliHomMeasure S b) := hx.add hy
  have hxy_int := integrable_of_abs_le (μ := bernoulliHomMeasure S b)
    (f := fun η ↦ (occInd (η x) - (b : ℝ)) * (occInd (η y) - (b : ℝ))) (by fun_prop) 1 fun η ↦ by
      rw [abs_mul]
      nlinarith [abs_occInd_sub_le_one b (η x), abs_occInd_sub_le_one b (η y),
        abs_nonneg (occInd (η x) - (b : ℝ)), abs_nonneg (occInd (η y) - (b : ℝ))]
  simp_rw [exclusionBondCenteredSq_chaos_eq]
  rw [integral_sub (hsum.const_mul _) (hxy_int.const_mul 2), integral_const_mul,
    integral_add hx hy, integral_occInd_sub_bernoulliHomMeasure,
    integral_occInd_sub_bernoulliHomMeasure, integral_const_mul,
    integral_occInd_sub_mul_of_ne_bernoulliHomMeasure b hxy]
  ring

/-- For distinct sites `x ≠ y`, `(occInd (η y) - occInd (η x)) ^ 2` has expectation
`2 * b * (1 - b)`. -/
theorem integral_occInd_sub_occInd_sq_of_ne (b : unitInterval) {x y : S} (hxy : x ≠ y) :
    ∫ η, (occInd (η y) - occInd (η x)) ^ 2 ∂bernoulliHomMeasure S b =
      2 * (b : ℝ) * (1 - (b : ℝ)) := by
  have hsq := integrable_of_abs_le (μ := bernoulliHomMeasure S b)
    (f := fun η : S → Bool ↦ (occInd (η y) - occInd (η x)) ^ 2) (by fun_prop) 1 fun η ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact occInd_sub_occInd_sq_le_one (η y) (η x)
  have h := integral_exclusionBondCenteredSq_of_ne b hxy
  simp_rw [exclusionBondCenteredSq_def] at h
  rw [integral_sub hsq (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at h
  linarith

/-- Across disjoint bonds `{x, y}` and `{u, v}` (`x ≠ y`, `u ≠ v`), `exclusionBondCenteredSq`
observables are orthogonal under `bernoulliHomMeasure S b`. -/
theorem integral_exclusionBondCenteredSq_mul_of_disjoint (b : unitInterval) {x y u v : S}
    (hxy : x ≠ y) (_huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    ∫ η, exclusionBondCenteredSq (b : ℝ) x y η * exclusionBondCenteredSq (b : ℝ) u v η
        ∂bernoulliHomMeasure S b = 0 := by
  let A : Set S := {x, y}; let B : Set S := {u, v}
  have hdisj : Disjoint A B := Set.disjoint_iff.mpr fun z ⟨hzA, hzB⟩ ↦ by
    rcases hzA with rfl | rfl <;> rcases hzB with rfl | rfl
    · exact hxu rfl
    · exact hxv rfl
    · exact hyu rfl
    · exact hyv rfl
  let fA : (A → Bool) → ℝ := fun ζ ↦
    (occInd (ζ ⟨y, Or.inr rfl⟩) - occInd (ζ ⟨x, Or.inl rfl⟩)) ^ 2 - 2 * (b : ℝ) * (1 - (b : ℝ))
  let fB : (B → Bool) → ℝ := fun ζ ↦
    (occInd (ζ ⟨v, Or.inr rfl⟩) - occInd (ζ ⟨u, Or.inl rfl⟩)) ^ 2 - 2 * (b : ℝ) * (1 - (b : ℝ))
  have hmA : Measurable fA :=
    have : Finite A := Set.Finite.insert x (Set.finite_singleton y); measurable_of_finite fA
  have hmB : Measurable fB :=
    have : Finite B := Set.Finite.insert u (Set.finite_singleton v); measurable_of_finite fB
  have hind : IndepFun (fA ∘ A.domRestrict) (fB ∘ B.domRestrict) (bernoulliHomMeasure S b) := by
    rw [bernoulliHomMeasure_def]
    exact (indepFun_domRestrict_bernoulliProdMeasure (fun _ : S ↦ b) hdisj).comp hmA hmB
  have heqA : exclusionBondCenteredSq (b : ℝ) x y = fA ∘ A.domRestrict := by ext η; rfl
  have heqB : exclusionBondCenteredSq (b : ℝ) u v = fB ∘ B.domRestrict := by ext η; rfl
  rw [heqA, heqB, IndepFun.integral_fun_mul_eq_mul_integral hind
    (hmA.comp (Measurable.of_eval fun i : A ↦ measurable_pi_apply i.1)).aestronglyMeasurable
    (hmB.comp (Measurable.of_eval fun i : B ↦ measurable_pi_apply i.1)).aestronglyMeasurable,
    ← heqA, integral_exclusionBondCenteredSq_of_ne b hxy, zero_mul]

private lemma integrable_and_integral_domRestrict_mul_eq_zero (b : unitInterval) {A : Set S}
    [Finite A] {z : S} (hz : z ∉ A) (f : (A → Bool) → ℝ) :
    Integrable (fun η ↦ f (A.domRestrict η) * (occInd (η z) - (b : ℝ)))
        (bernoulliHomMeasure S b) ∧
      ∫ η, f (A.domRestrict η) * (occInd (η z) - (b : ℝ)) ∂bernoulliHomMeasure S b = 0 := by
  let g : (({z} : Set S) → Bool) → ℝ := fun ζ ↦ occInd (ζ ⟨z, rfl⟩) - (b : ℝ)
  have hf : Measurable f := measurable_of_finite f
  have hg : Measurable g := measurable_of_finite g
  have hind : IndepFun (f ∘ A.domRestrict) (g ∘ ({z} : Set S).domRestrict)
      (bernoulliHomMeasure S b) := by
    rw [bernoulliHomMeasure_def]
    exact (indepFun_domRestrict_bernoulliProdMeasure (fun _ : S ↦ b)
      (Set.disjoint_singleton_right.mpr hz)).comp hf hg
  have hint : Integrable (fun η ↦ f (A.domRestrict η) * (occInd (η z) - (b : ℝ)))
      (bernoulliHomMeasure S b) := by
    let _ : Fintype (A → Bool) := Fintype.ofFinite (A → Bool)
    refine integrable_of_abs_le
      ((hf.comp (Measurable.of_eval fun i : A ↦ measurable_pi_apply i.1)).mul (by fun_prop))
      (∑ ζ : A → Bool, |f ζ|) fun η ↦ ?_
    rw [abs_mul]
    exact (mul_le_mul (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
      (abs_occInd_sub_le_one b (η z)) (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (mul_one _)
  refine ⟨hint, ?_⟩
  rw [show (fun η : S → Bool ↦ f (A.domRestrict η) * (occInd (η z) - (b : ℝ))) =
      fun η ↦ (f ∘ A.domRestrict) η * (g ∘ ({z} : Set S).domRestrict) η from rfl,
    IndepFun.integral_fun_mul_eq_mul_integral hind
      (hf.comp (Measurable.of_eval fun i : A ↦ measurable_pi_apply i.1)).aestronglyMeasurable
      (hg.comp (Measurable.of_eval fun i : ({z} : Set S) ↦
        measurable_pi_apply i.1)).aestronglyMeasurable,
    show (g ∘ ({z} : Set S).domRestrict) = fun η : S → Bool ↦ occInd (η z) - (b : ℝ) from rfl,
    integral_occInd_sub_bernoulliHomMeasure, mul_zero]

/-- On two bonds `{x, y}` and `{x, v}` sharing one site (`x, y, v` pairwise distinct),
`exclusionBondCenteredSq` has covariance `(1 - 2 * b) ^ 2 * b * (1 - b)`. -/
theorem integral_exclusionBondCenteredSq_mul_of_overlap (b : unitInterval) {x y v : S}
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v) :
    ∫ η, exclusionBondCenteredSq (b : ℝ) x y η * exclusionBondCenteredSq (b : ℝ) x v η
        ∂bernoulliHomMeasure S b =
      (1 - 2 * (b : ℝ)) ^ 2 * (b : ℝ) * (1 - (b : ℝ)) := by
  let p : ℝ := (b : ℝ)
  let Axy : Set S := {x, y}; let Ax : Set S := {x}
  have : Finite Axy := Set.Finite.insert x (Set.finite_singleton y)
  let f₁ : (Axy → Bool) → ℝ := fun ζ ↦
    ((occInd (ζ ⟨y, Or.inr rfl⟩) - occInd (ζ ⟨x, Or.inl rfl⟩)) ^ 2 - 2 * p * (1 - p)) *
      ((1 - 2 * p) - 2 * (occInd (ζ ⟨x, Or.inl rfl⟩) - p))
  let f₂ : (Ax → Bool) → ℝ := fun ζ ↦
    ((1 - 2 * p) - 2 * (occInd (ζ ⟨x, rfl⟩) - p)) * ((1 - 2 * p) * (occInd (ζ ⟨x, rfl⟩) - p))
  have hdecomp : (fun η : S → Bool ↦
      exclusionBondCenteredSq p x y η * exclusionBondCenteredSq p x v η) = fun η ↦
      ((1 - 2 * p) ^ 2 * (occInd (η x) - p) ^ 2 + f₂ (Ax.domRestrict η) * (occInd (η y) - p)) +
        f₁ (Axy.domRestrict η) * (occInd (η v) - p) := funext fun η ↦ by
    have hf1 : f₁ (Axy.domRestrict η) =
        exclusionBondCenteredSq p x y η * ((1 - 2 * p) - 2 * (occInd (η x) - p)) := rfl
    have hf2 : f₂ (Ax.domRestrict η) =
        ((1 - 2 * p) - 2 * (occInd (η x) - p)) * ((1 - 2 * p) * (occInd (η x) - p)) := rfl
    rw [hf1, hf2, exclusionBondCenteredSq_chaos_eq p x y η,
      exclusionBondCenteredSq_chaos_eq p x v η]
    ring
  have hint_sq := (integrable_of_abs_le (μ := bernoulliHomMeasure S b)
    (f := fun η ↦ (occInd (η x) - p) ^ 2) (by fun_prop) 1 fun η ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_occInd_sub_le_one b (η x), abs_nonneg (occInd (η x) - p)]).const_mul
    ((1 - 2 * p) ^ 2)
  obtain ⟨hint₁, hz₁⟩ := integrable_and_integral_domRestrict_mul_eq_zero b
    (by simp [Axy, hxv.symm, hyv.symm] : v ∉ Axy) f₁
  obtain ⟨hint₂, hz₂⟩ := integrable_and_integral_domRestrict_mul_eq_zero b
    (by simp [Ax, hxy.symm] : y ∉ Ax) f₂
  have h12 : Integrable (fun η ↦ (1 - 2 * p) ^ 2 * (occInd (η x) - p) ^ 2 +
      f₂ (Ax.domRestrict η) * (occInd (η y) - p)) (bernoulliHomMeasure S b) := hint_sq.add hint₂
  change ∫ η, exclusionBondCenteredSq p x y η * exclusionBondCenteredSq p x v η
      ∂bernoulliHomMeasure S b = _
  rw [hdecomp, integral_add h12 hint₁, integral_add hint_sq hint₂, hz₁, hz₂, add_zero, add_zero,
    integral_const_mul, integral_occInd_sub_sq_bernoulliHomMeasure]
  dsimp only [p]; ring

/-- For distinct sites `x ≠ y`, `exclusionBondCenteredSq (b : ℝ) x y` has variance
`2 * b * (1 - b) * (1 - 2 * b * (1 - b))`. -/
theorem integral_exclusionBondCenteredSq_sq_of_ne (b : unitInterval) {x y : S} (hxy : x ≠ y) :
    ∫ η, (exclusionBondCenteredSq (b : ℝ) x y η) ^ 2 ∂bernoulliHomMeasure S b =
      2 * (b : ℝ) * (1 - (b : ℝ)) * (1 - 2 * (b : ℝ) * (1 - (b : ℝ))) := by
  let p : ℝ := (b : ℝ)
  have hid : (fun η : S → Bool ↦ (exclusionBondCenteredSq p x y η) ^ 2) = fun η ↦
      (1 - 4 * p * (1 - p)) * (occInd (η y) - occInd (η x)) ^ 2 + 4 * p ^ 2 * (1 - p) ^ 2 :=
    funext fun η ↦ by rw [exclusionBondCenteredSq_def]; cases η x <;> cases η y <;> simp <;> ring
  have hsq := integrable_of_abs_le (μ := bernoulliHomMeasure S b)
    (f := fun η : S → Bool ↦ (occInd (η y) - occInd (η x)) ^ 2) (by fun_prop) 1 fun η ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact occInd_sub_occInd_sq_le_one (η y) (η x)
  change ∫ η, (exclusionBondCenteredSq p x y η) ^ 2 ∂bernoulliHomMeasure S b = _
  rw [hid, integral_add (hsq.const_mul _) (integrable_const _), integral_const_mul,
    integral_occInd_sub_occInd_sq_of_ne b hxy, integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  dsimp only [p]; ring

end BernoulliMoments

/-! ### Part 3: Centered Occupation Field, Covariance, and Characteristic-Function CLT -/

section ExclusionField

variable {S : Type*}

/-- Centered linear occupation field `∑' x, w x * (occInd (η x) - b)` on `S → Bool`. -/
noncomputable def exclusionField (b : ℝ) (w : S → ℝ) (η : S → Bool) : ℝ :=
  ∑' x, w x * (occInd (η x) - b)

/-- Definitional expansion of `exclusionField`. -/
theorem exclusionField_def (b : ℝ) (w : S → ℝ) (η : S → Bool) :
    exclusionField b w η = ∑' x, w x * (occInd (η x) - b) := rfl

/-- Summability of `x ↦ w x * (occInd (η x) - b)` for `Summable w`. -/
theorem summable_mul_occInd_sub {b : ℝ} {w : S → ℝ} (hw : Summable w) (η : S → Bool) :
    Summable (fun x ↦ w x * (occInd (η x) - b)) :=
  Summable.of_norm_bounded (hw.abs.mul_right (1 + |b|)) fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_occInd_sub_le b (η x)) (abs_nonneg (w x))

/-- Continuity of `exclusionField b w` on `S → Bool` in the product topology. -/
@[continuity, fun_prop]
theorem continuous_exclusionField {b : ℝ} {w : S → ℝ} (hw : Summable w) :
    Continuous (exclusionField b w) :=
  continuous_tsum (fun x ↦ continuous_const.mul ((continuous_occInd_eval x).sub continuous_const))
    (hw.abs.mul_right (1 + |b|)) fun x η ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_occInd_sub_le b (η x)) (abs_nonneg (w x))

/-- Product measurability of `exclusionField b w` on countable site spaces. -/
@[fun_prop]
theorem measurable_exclusionField [Countable S] {b : ℝ} {w : S → ℝ} (hw : Summable w) :
    Measurable (exclusionField b w) := (continuous_exclusionField hw).measurable

/-- General `ℓ¹` upper bound on `|exclusionField b w η|`. -/
theorem abs_exclusionField_le {b : ℝ} {w : S → ℝ} (hw : Summable w) (η : S → Bool) :
    |exclusionField b w η| ≤ (1 + |b|) * ∑' x, |w x| := by
  rw [exclusionField_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (summable_mul_occInd_sub hw η).norm).trans
    ((Summable.tsum_le_tsum (fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_occInd_sub_le b (η x)) (abs_nonneg (w x)))
      (summable_mul_occInd_sub hw η).norm (hw.abs.mul_left (1 + |b|))).trans_eq tsum_mul_left)

/-- Sharp `ℓ¹` upper bound `|exclusionField b w η| ≤ ∑' x, |w x|` when `b ∈ [0, 1]`. -/
theorem abs_exclusionField_le_tsum_abs (b : unitInterval) {w : S → ℝ} (hw : Summable w)
    (η : S → Bool) : |exclusionField (b : ℝ) w η| ≤ ∑' x, |w x| := by
  rw [exclusionField_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (summable_mul_occInd_sub hw η).norm).trans
    (Summable.tsum_le_tsum (fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_occInd_sub_le_one b (η x))
        (abs_nonneg (w x))).trans_eq (mul_one _))
      (summable_mul_occInd_sub hw η).norm hw.abs)

/-- Coordinate-swap difference identity for `exclusionField`. -/
theorem exclusionField_swapCoord (b : ℝ) {w : S → ℝ} (hw : Summable w) (x y : S)
    (η : S → Bool) :
    exclusionField b w (swapCoord x y η) - exclusionField b w η =
      -(w y - w x) * (occInd (η y) - occInd (η x)) := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [exclusionField_def, exclusionField_def,
      ← (summable_mul_occInd_sub hw (swapCoord x y η)).tsum_sub (summable_mul_occInd_sub hw η),
      tsum_eq_sum (s := ({x, y} : Finset S)) fun z hz ↦ by
        rw [swapCoord_of_ne η (fun h ↦ hz (by simp [h])) (fun h ↦ hz (by simp [h])), sub_self],
      Finset.sum_pair hxy, swapCoord_left, swapCoord_right]
    ring

/-- Bond swap difference of `exclusionField b w` across `(x, y)`. -/
@[grind =]
theorem bondSwapDiff_exclusionField (b : ℝ) {w : S → ℝ} (hw : Summable w) (x y : S)
    (η : S → Bool) :
    bondSwapDiff x y (exclusionField b w) η = -(w y - w x) * (occInd (η y) - occInd (η x)) :=
  exclusionField_swapCoord b hw x y η

/-- Every real `ℓ¹` summable function is `ℓ²` summable. -/
theorem summable_sq_of_summable {w : S → ℝ} (hw : Summable w) :
    Summable (fun x ↦ (w x) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun x ↦ sq_nonneg (w x)) (fun x ↦ ?_)
    (hw.abs.mul_left (∑' x, |w x|))
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hw.abs.le_tsum x fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

/-- Pointwise product of two `ℓ¹` summable real functions is summable. -/
theorem summable_mul_of_summable {w₁ w₂ : S → ℝ} (hw₁ : Summable w₁) (hw₂ : Summable w₂) :
    Summable (fun x ↦ w₁ x * w₂ x) := by
  refine Summable.of_norm_bounded (hw₂.abs.mul_left (∑' x, |w₁ x|)) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw₁.abs.le_tsum x fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

private lemma summable_abs_pow_of_summable {w : S → ℝ} (hw : Summable w) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun x ↦ |w x| ^ k) := by
  rcases k with _ | k
  · omega
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
      (hw.abs.mul_left ((∑' z, |w z|) ^ k))
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hw.abs.le_tsum x fun _ _ ↦ abs_nonneg _) k) (abs_nonneg _)

/-- Under `bernoulliHomMeasure S b`, `exclusionField (b : ℝ) w` has mean `0`. -/
theorem integral_exclusionField_bernoulliHomMeasure [Countable S] (b : unitInterval) {w : S → ℝ}
    (hw : Summable w) :
    ∫ η, exclusionField (b : ℝ) w η ∂bernoulliHomMeasure S b = 0 := by
  simp_rw [exclusionField_def]
  rw [integral_tsum_of_abs_le (μ := bernoulliHomMeasure S b)
    (fun x η ↦ w x * (occInd (η x) - (b : ℝ))) (fun x ↦ by fun_prop) hw.abs (fun _ ↦ abs_nonneg _)
    fun x η ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_occInd_sub_le_one b (η x))
        (abs_nonneg _)).trans_eq (mul_one _)]
  simp_rw [integral_const_mul, integral_occInd_sub_bernoulliHomMeasure, mul_zero, tsum_zero]

/-- Covariance identity for two centered occupation fields under `bernoulliHomMeasure S b`. -/
theorem integral_exclusionField_mul_bernoulliHomMeasure [Countable S] (b : unitInterval)
    {w₁ w₂ : S → ℝ} (hw₁ : Summable w₁) (hw₂ : Summable w₂) :
    ∫ η, exclusionField (b : ℝ) w₁ η * exclusionField (b : ℝ) w₂ η ∂bernoulliHomMeasure S b =
      (b : ℝ) * (1 - (b : ℝ)) * ∑' x, w₁ x * w₂ x := by
  have hsingle : ∀ x : S,
      ∫ η, (occInd (η x) - (b : ℝ)) * exclusionField (b : ℝ) w₂ η ∂bernoulliHomMeasure S b =
        (b : ℝ) * (1 - (b : ℝ)) * w₂ x := fun x ↦ by
    simp_rw [exclusionField_def, ← tsum_mul_left,
      show ∀ (y : S) (η : S → Bool),
        (occInd (η x) - (b : ℝ)) * (w₂ y * (occInd (η y) - (b : ℝ))) =
          w₂ y * ((occInd (η x) - (b : ℝ)) * (occInd (η y) - (b : ℝ))) from fun _ _ ↦ by ring]
    have hbd : ∀ (y : S) (η : S → Bool),
        |w₂ y * ((occInd (η x) - (b : ℝ)) * (occInd (η y) - (b : ℝ)))| ≤ |w₂ y| := fun y η ↦ by
      rw [abs_mul, abs_mul]
      have h12 : |occInd (η x) - (b : ℝ)| * |occInd (η y) - (b : ℝ)| ≤ 1 := by
        nlinarith [abs_occInd_sub_le_one b (η x), abs_occInd_sub_le_one b (η y),
          abs_nonneg (occInd (η x) - (b : ℝ)), abs_nonneg (occInd (η y) - (b : ℝ))]
      exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg _)).trans_eq (mul_one _)
    rw [integral_tsum_of_abs_le (μ := bernoulliHomMeasure S b)
      (fun y η ↦ w₂ y * ((occInd (η x) - (b : ℝ)) * (occInd (η y) - (b : ℝ))))
      (fun y ↦ by fun_prop) hw₂.abs (fun _ ↦ abs_nonneg _) hbd]
    rw [tsum_eq_single x fun y hy ↦ by
        rw [integral_const_mul, integral_occInd_sub_mul_of_ne_bernoulliHomMeasure b hy.symm,
          mul_zero],
      integral_const_mul]
    simp_rw [← sq]; rw [integral_occInd_sub_sq_bernoulliHomMeasure]; ring
  simp_rw [show ∀ η, exclusionField (b : ℝ) w₁ η * exclusionField (b : ℝ) w₂ η =
    ∑' x, w₁ x * ((occInd (η x) - (b : ℝ)) * exclusionField (b : ℝ) w₂ η) from fun η ↦ by
      rw [exclusionField_def, ← tsum_mul_right]; congr 1 with x; ring]
  let M₂ : ℝ := ∑' z, |w₂ z|
  rw [integral_tsum_of_abs_le (μ := bernoulliHomMeasure S b)
    (fun x η ↦ w₁ x * ((occInd (η x) - (b : ℝ)) * exclusionField (b : ℝ) w₂ η))
    (fun x ↦ by fun_prop) (hw₁.abs.mul_right M₂)
    (fun _ ↦ mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)) fun x η ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (abs_occInd_sub_le_one b (η x)) (abs_exclusionField_le_tsum_abs b hw₂ η)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul M₂)) (abs_nonneg _)]
  simp_rw [integral_const_mul, hsingle,
    show ∀ x : S, w₁ x * ((b : ℝ) * (1 - (b : ℝ)) * w₂ x) =
      (b : ℝ) * (1 - (b : ℝ)) * (w₁ x * w₂ x) from fun _ ↦ by ring, tsum_mul_left]

/-- Variance of `exclusionField (b : ℝ) w` under `bernoulliHomMeasure S b`. -/
theorem integral_exclusionField_sq_bernoulliHomMeasure [Countable S] (b : unitInterval)
    {w : S → ℝ} (hw : Summable w) :
    ∫ η, (exclusionField (b : ℝ) w η) ^ 2 ∂bernoulliHomMeasure S b =
      (b : ℝ) * (1 - (b : ℝ)) * ∑' x, (w x) ^ 2 := by
  simp_rw [sq]; exact integral_exclusionField_mul_bernoulliHomMeasure b hw hw

private lemma norm_charFun_occInd_sub_exp_le (b : unitInterval) (u : ℝ) (x : S) (ξ : ℝ) :
    ‖charFun ((bernoulliHomMeasure S b).map (fun η : S → Bool ↦ u * (occInd (η x) - (b : ℝ)))) ξ -
        Complex.exp (-(ξ ^ 2 * ((b : ℝ) * (1 - (b : ℝ)) * u ^ 2) / 2))‖ ≤
      |ξ| ^ 3 * ((b : ℝ) * (1 - (b : ℝ))) * |u| ^ 3 / 6 +
        ξ ^ 4 * ((b : ℝ) * (1 - (b : ℝ))) ^ 2 * |u| ^ 4 / 8 := by
  by_cases hu : u = 0
  · subst hu; simp
  · let Y : (S → Bool) → ℝ := fun η ↦ u * (occInd (η x) - (b : ℝ))
    have hmY : Measurable Y := by dsimp only [Y]; fun_prop
    have hY_lp : MemLp Y 2 (bernoulliHomMeasure S b) :=
      MemLp.of_bound hmY.aestronglyMeasurable |u| (.of_forall fun η ↦ by
        dsimp only [Y]; rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_occInd_sub_le_one b (η x))
          (abs_nonneg u)).trans_eq (mul_one _))
    have hmean : ∫ η, Y η ∂bernoulliHomMeasure S b = 0 := by
      dsimp only [Y]; rw [integral_const_mul, integral_occInd_sub_bernoulliHomMeasure, mul_zero]
    have hsq : ∫ η, Y η ^ 2 ∂bernoulliHomMeasure S b = (b : ℝ) * (1 - (b : ℝ)) * u ^ 2 := by
      dsimp only [Y]; simp_rw [mul_pow]
      rw [integral_const_mul, integral_occInd_sub_sq_bernoulliHomMeasure]; ring
    have hempty : {η : S → Bool | |u| < |Y η|} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun η (hη : |u| < |Y η|) ↦ not_le_of_gt hη <| by
        dsimp only [Y]; rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_occInd_sub_le_one b (η x))
          (abs_nonneg u)).trans_eq (mul_one _)
    have h := norm_charFun_map_sub_exp_le hY_lp hmean ξ (abs_pos.mpr hu)
    rw [hsq, hempty, setIntegral_empty, mul_zero, add_zero] at h
    exact (le_of_eq_of_le (by congr 2; push_cast; ring) h).trans_eq (by rw [(sq_abs u).symm]; ring)

/-- Non-asymptotic characteristic-function Gaussian comparison bound for `exclusionField`. -/
theorem norm_charFun_exclusionField_sub_exp_le [Countable S] (b : unitInterval) {w : S → ℝ}
    (hw : Summable w) (ξ : ℝ) :
    ‖charFun ((bernoulliHomMeasure S b).map (exclusionField (b : ℝ) w)) ξ -
        Complex.exp (-((ξ : ℂ) ^ 2 *
          (((b : ℝ) * (1 - (b : ℝ)) * ∑' x, (w x) ^ 2 : ℝ) : ℂ) / 2))‖ ≤
      |ξ| ^ 3 * ((b : ℝ) * (1 - (b : ℝ))) * (∑' x, |w x| ^ 3) / 6 +
        ξ ^ 4 * ((b : ℝ) * (1 - (b : ℝ))) ^ 2 * (∑' x, |w x| ^ 4) / 8 := by
  have hw2 := summable_sq_of_summable hw
  have hw3 := summable_abs_pow_of_summable hw (by norm_num : 1 ≤ 3)
  have hw4 := summable_abs_pow_of_summable hw (by norm_num : 1 ≤ 4)
  have herr_sum : HasSum (fun x ↦
        |ξ| ^ 3 * ((b : ℝ) * (1 - (b : ℝ))) * |w x| ^ 3 / 6 +
          ξ ^ 4 * ((b : ℝ) * (1 - (b : ℝ))) ^ 2 * |w x| ^ 4 / 8)
      (|ξ| ^ 3 * ((b : ℝ) * (1 - (b : ℝ))) * (∑' x, |w x| ^ 3) / 6 +
        ξ ^ 4 * ((b : ℝ) * (1 - (b : ℝ))) ^ 2 * (∑' x, |w x| ^ 4) / 8) :=
    ((by simpa only [mul_div_assoc] using
      (hw3.hasSum.mul_left (|ξ| ^ 3 * ((b : ℝ) * (1 - (b : ℝ))))).div_const 6) : HasSum _ _).add
      (by simpa only [mul_div_assoc] using
        (hw4.hasSum.mul_left (ξ ^ 4 * ((b : ℝ) * (1 - (b : ℝ))) ^ 2)).div_const 8)
  let S_fin : Finset S → (S → Bool) → ℝ := fun F η ↦ ∑ x ∈ F, w x * (occInd (η x) - (b : ℝ))
  have htend_char : Tendsto (fun F : Finset S ↦ charFun ((bernoulliHomMeasure S b).map (S_fin F)) ξ)
      atTop (𝓝 (charFun ((bernoulliHomMeasure S b).map (exclusionField (b : ℝ) w)) ξ)) := by
    have hrewrite : ∀ g : (S → Bool) → ℝ, Measurable g →
        charFun ((bernoulliHomMeasure S b).map g) ξ =
          ∫ η, Complex.exp ((ξ : ℂ) * (g η : ℂ) * Complex.I) ∂bernoulliHomMeasure S b :=
      fun g hg ↦ by rw [charFun_apply_real, integral_map hg.aemeasurable (by fun_prop)]
    simp_rw [fun F ↦ hrewrite (S_fin F) (Finset.measurable_sum F fun x _ ↦ by fun_prop),
      hrewrite _ (measurable_exclusionField hw)]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (.of_forall fun F ↦ (by fun_prop : Measurable fun η : S → Bool ↦
        Complex.exp ((ξ : ℂ) * ((S_fin F η : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable)
      (.of_forall fun F ↦ .of_forall fun η ↦ by
        have h := Complex.norm_exp_ofReal_mul_I (ξ * S_fin F η)
        simpa only [Complex.ofReal_mul] using h.le)
      (integrable_const 1)
      (.of_forall fun η ↦ ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp ((ξ : ℂ) * (u : ℂ) * Complex.I)).tendsto _).comp
        (summable_mul_occInd_sub hw η).hasSum)
  have htend_exp : Tendsto (fun F : Finset S ↦
      Complex.exp (-((ξ : ℂ) ^ 2 *
        (((b : ℝ) * (1 - (b : ℝ)) * ∑ x ∈ F, (w x) ^ 2 : ℝ) : ℂ) / 2))) atTop
      (𝓝 (Complex.exp (-((ξ : ℂ) ^ 2 *
        (((b : ℝ) * (1 - (b : ℝ)) * ∑' x, (w x) ^ 2 : ℝ) : ℂ) / 2)))) :=
    (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-((ξ : ℂ) ^ 2 * (((b : ℝ) * (1 - (b : ℝ)) * s : ℝ) : ℂ) / 2)))
      |>.continuousAt.tendsto.comp hw2.hasSum
  refine le_of_tendsto_of_tendsto (htend_char.sub htend_exp).norm herr_sum
    (Eventually.of_forall fun F ↦ ?_)
  dsimp only
  have hind : iIndepFun (F.restrict fun x η ↦ w x * (occInd (η x) - (b : ℝ)))
      (bernoulliHomMeasure S b) := by
    rw [bernoulliHomMeasure_def]
    exact ((iIndepFun_eval_bernoulliProdMeasure (fun _ : S ↦ b)).restrict F).comp
      (fun x β ↦ w x.1 * (occInd β - (b : ℝ))) (fun _ ↦ measurable_of_countable _)
  have hprod_char : charFun ((bernoulliHomMeasure S b).map (S_fin F)) ξ =
      ∏ x ∈ F, charFun ((bernoulliHomMeasure S b).map
        (fun η : S → Bool ↦ w x * (occInd (η x) - (b : ℝ)))) ξ := by
    simpa [S_fin, Finset.prod_apply] using
      congr_fun (hind.charFun_map_fun_finsetSum_eq_prod fun x _ ↦
        (by fun_prop : Measurable fun η : S → Bool ↦
          w x * (occInd (η x) - (b : ℝ))).aemeasurable) ξ
  have hprod_exp : Complex.exp (-((ξ : ℂ) ^ 2 *
        (((b : ℝ) * (1 - (b : ℝ)) * ∑ x ∈ F, (w x) ^ 2 : ℝ) : ℂ) / 2)) =
      ∏ x ∈ F, Complex.exp (-(ξ ^ 2 * ((b : ℝ) * (1 - (b : ℝ)) * (w x) ^ 2) / 2)) := by
    rw [← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hprod_char, hprod_exp]
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub F
    (fun _ _ ↦ norm_charFun_le_one _) (fun x _ ↦ ?_)).trans
    (Finset.sum_le_sum fun x _ ↦ norm_charFun_occInd_sub_exp_le b (w x) x ξ)
  have hcast : (-(ξ ^ 2 * ((b : ℝ) * (1 - (b : ℝ)) * (w x) ^ 2) / 2) : ℂ) =
      ((-(ξ ^ 2 * ((b : ℝ) * (1 - (b : ℝ)) * (w x) ^ 2) / 2) : ℝ) : ℂ) := by push_cast; ring
  have hb_nn : 0 ≤ (b : ℝ) * (1 - (b : ℝ)) := mul_nonneg b.2.1 (sub_nonneg.mpr b.2.2)
  rw [hcast, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- Pointwise characteristic-function convergence of `exclusionField (b : ℝ) (w n)` to
`gaussianReal 0 v`. -/
theorem tendsto_charFun_exclusionField [Countable S] (b : unitInterval) {w : ℕ → S → ℝ}
    (hw : ∀ n, Summable (w n)) {v : ℝ≥0}
    (hvar : Tendsto (fun n ↦ (b : ℝ) * (1 - (b : ℝ)) * ∑' x, (w n x) ^ 2) atTop (𝓝 (v : ℝ)))
    (hcube : Tendsto (fun n ↦ ∑' x, |w n x| ^ 3) atTop (𝓝 0)) (ξ : ℝ) :
    Tendsto (fun n ↦ charFun ((bernoulliHomMeasure S b).map (exclusionField (b : ℝ) (w n))) ξ)
      atTop (𝓝 (charFun (gaussianReal 0 v) ξ)) := by
  rw [show charFun (gaussianReal 0 v) ξ = Complex.exp (-((ξ : ℂ) ^ 2 * ((v : ℝ) : ℂ) / 2)) by
    rw [charFun_gaussianReal]; simp [mul_comm]]
  have h4 : Tendsto (fun n ↦ ∑' x, |w n x| ^ 4) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcube
      (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ by positivity) ?_
    filter_upwards [(tendsto_order.mp hcube).2 1 zero_lt_one] with n hn
    refine Summable.tsum_le_tsum (fun x ↦ ?_)
      (summable_abs_pow_of_summable (hw n) (by norm_num))
      (summable_abs_pow_of_summable (hw n) (by norm_num))
    have hx3 : |w n x| ^ 3 ≤ 1 :=
      ((summable_abs_pow_of_summable (hw n) (by norm_num : 1 ≤ 3)).le_tsum x
        fun _ _ ↦ by positivity).trans hn.le
    have hx1 : |w n x| ≤ 1 := by
      by_contra hgt; push Not at hgt
      linarith [one_lt_pow₀ hgt (by norm_num : 3 ≠ 0)]
    exact (show |w n x| ^ 4 = |w n x| * |w n x| ^ 3 by ring).trans_le
      ((mul_le_mul_of_nonneg_right hx1 (by positivity)).trans_eq (one_mul _))
  have hexp : Tendsto (fun n ↦ Complex.exp (-((ξ : ℂ) ^ 2 *
        (((b : ℝ) * (1 - (b : ℝ)) * ∑' x, (w n x) ^ 2 : ℝ) : ℂ) / 2)))
      atTop (𝓝 (Complex.exp (-((ξ : ℂ) ^ 2 * ((v : ℝ) : ℂ) / 2)))) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((ξ : ℂ) ^ 2 * (s : ℂ) / 2)))
      |>.continuousAt.tendsto.comp hvar
  have hdiff : Tendsto (fun n ↦
      charFun ((bernoulliHomMeasure S b).map (exclusionField (b : ℝ) (w n))) ξ -
        Complex.exp (-((ξ : ℂ) ^ 2 *
          (((b : ℝ) * (1 - (b : ℝ)) * ∑' x, (w n x) ^ 2 : ℝ) : ℂ) / 2))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) (fun n ↦ norm_charFun_exclusionField_sub_exp_le b (hw n) ξ)
    simpa using ((hcube.const_mul (|ξ| ^ 3 * ((b : ℝ) * (1 - (b : ℝ))))).div_const 6).add
      ((h4.const_mul (ξ ^ 4 * ((b : ℝ) * (1 - (b : ℝ))) ^ 2)).div_const 8)
  simpa using hdiff.add hexp

/-- **Gaussian central limit theorem for `exclusionField`** (`TendstoInDistribution` form). -/
theorem tendstoInDistribution_exclusionField [Countable S] (b : unitInterval) {w : ℕ → S → ℝ}
    (hw : ∀ n, Summable (w n)) {v : ℝ≥0}
    (hvar : Tendsto (fun n ↦ (b : ℝ) * (1 - (b : ℝ)) * ∑' x, (w n x) ^ 2) atTop (𝓝 (v : ℝ)))
    (hcube : Tendsto (fun n ↦ ∑' x, |w n x| ^ 3) atTop (𝓝 0))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n η ↦ exclusionField (b : ℝ) (w n) η) atTop Z
      (fun _ ↦ bernoulliHomMeasure S b) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (measurable_exclusionField (hw n)).aemeasurable) hZ.aemeasurable fun ξ ↦ ?_
  rw [hZ.map_eq]; exact tendsto_charFun_exclusionField b hw hvar hcube ξ

end ExclusionField

/-! ### Part 4: Exclusion Drift Weight and Symmetric Generator Identity -/

section ExclusionDrift

variable {S : Type*}

/-- Discrete Laplacian drift weight `exclusionDriftWeight c w x = ∑' y, c x y * (w y - w x)`. -/
noncomputable def exclusionDriftWeight (c : S → S → ℝ) (w : S → ℝ) (x : S) : ℝ :=
  ∑' y, c x y * (w y - w x)

/-- Definitional expansion of `exclusionDriftWeight`. -/
theorem exclusionDriftWeight_def (c : S → S → ℝ) (w : S → ℝ) (x : S) :
    exclusionDriftWeight c w x = ∑' y, c x y * (w y - w x) := rfl

/-- Joint summability of `p ↦ c p.1 p.2 * |w p.2 - w p.1|` on `S × S`. -/
theorem summable_prod_rate_mul_abs_sub {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable w) :
    Summable (fun p : S × S ↦ c p.1 p.2 * |w p.2 - w p.1|) := by
  obtain ⟨M, _, hb⟩ := hc.exists_rowSum_le
  have h1 : Summable (fun p : S × S ↦ c p.1 p.2 * |w p.1|) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg (w p.1))).mpr
      ⟨fun x ↦ ((hb x).1).mul_right |w x|, Summable.of_nonneg_of_le
        (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (hc.nonneg x y) (abs_nonneg _))
        (fun x ↦ by dsimp only; rw [tsum_mul_right]; exact
          mul_le_mul_of_nonneg_right (hb x).2 (abs_nonneg _)) (hw.abs.mul_left M)⟩
  have h2 : Summable (fun p : S × S ↦ c p.1 p.2 * |w p.2|) := by
    rw [show (fun p : S × S ↦ c p.1 p.2 * |w p.2|) =
      (fun p : S × S ↦ c p.1 p.2 * |w p.1|) ∘ Prod.swap by ext ⟨x, y⟩; simp [hc.symm x y]]
    exact (Equiv.prodComm S S).summable_iff.mpr h1
  exact Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg _))
    (fun p ↦ (mul_le_mul_of_nonneg_left (abs_sub _ _) (hc.nonneg p.1 p.2)).trans_eq
      (mul_add _ _ _)) (h2.add h1)

/-- Row summability of `y ↦ c x y * (w y - w x)`. -/
theorem summable_rate_mul_sub {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable w) (x : S) :
    Summable (fun y ↦ c x y * (w y - w x)) :=
  Summable.of_norm_bounded ((summable_prod_rate_mul_abs_sub hc hw).prod_factor x) fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.nonneg x y)]

/-- `ℓ¹` summability of `exclusionDriftWeight c w`. -/
theorem summable_exclusionDriftWeight {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable w) : Summable (exclusionDriftWeight c w) := by
  refine Summable.of_norm_bounded (summable_prod_rate_mul_abs_sub hc hw).prod fun x ↦ ?_
  rw [exclusionDriftWeight_def]
  exact (norm_tsum_le_tsum_norm (summable_rate_mul_sub hc hw x).norm).trans_eq <|
    tsum_congr fun y ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.nonneg x y)]

/-- Symmetric exclusion generator identity on `exclusionField`. -/
theorem generator_exclusionField {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (b : ℝ)
    {w : S → ℝ} (hw : Summable w) (η : S → Bool) :
    (1 / 2 : ℝ) * ∑' x, ∑' y, c x y * bondSwapDiff x y (exclusionField b w) η =
      exclusionField b (exclusionDriftWeight c w) η := by
  have hprod := summable_prod_rate_mul_abs_sub hc hw
  have hsum₁ : Summable (fun p : S × S ↦ c p.1 p.2 * (w p.2 - w p.1) * (occInd (η p.1) - b)) :=
    Summable.of_norm_bounded (hprod.mul_right (1 + |b|)) fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc.nonneg p.1 p.2)]
      exact mul_le_mul_of_nonneg_left (abs_occInd_sub_le b (η p.1))
        (mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg _))
  have hsum₂ : Summable (fun p : S × S ↦ c p.1 p.2 * (w p.2 - w p.1) * (occInd (η p.2) - b)) :=
    Summable.of_norm_bounded (hprod.mul_right (1 + |b|)) fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc.nonneg p.1 p.2)]
      exact mul_le_mul_of_nonneg_left (abs_occInd_sub_le b (η p.2))
        (mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg _))
  simp_rw [show ∀ x y : S, c x y * bondSwapDiff x y (exclusionField b w) η =
      c x y * (w y - w x) * (occInd (η x) - b) - c x y * (w y - w x) * (occInd (η y) - b) from
      fun x y ↦ by rw [bondSwapDiff_exclusionField b hw x y η]; ring,
    fun x ↦ (hsum₁.prod_factor x).tsum_sub (hsum₂.prod_factor x)]
  rw [hsum₁.prod.tsum_sub hsum₂.prod]
  have ht₁ : (∑' x, ∑' y, c x y * (w y - w x) * (occInd (η x) - b)) =
      exclusionField b (exclusionDriftWeight c w) η := by
    rw [exclusionField_def]
    exact tsum_congr fun x ↦ by rw [tsum_mul_right, exclusionDriftWeight_def]
  have hsum₂_swap : Summable (Function.uncurry fun y x ↦
      c x y * (w y - w x) * (occInd (η y) - b)) := (Equiv.prodComm S S).summable_iff.mpr hsum₂
  have ht₂ : (∑' x, ∑' y, c x y * (w y - w x) * (occInd (η y) - b)) =
      -exclusionField b (exclusionDriftWeight c w) η := by
    rw [hsum₂_swap.tsum_comm, exclusionField_def, ← tsum_neg]
    refine tsum_congr fun y ↦ ?_
    simp_rw [show ∀ x : S, c x y * (w y - w x) * (occInd (η y) - b) =
        -(c y x * (w x - w y) * (occInd (η y) - b)) from fun x ↦ by rw [hc.symm x y]; ring,
      tsum_neg, tsum_mul_right, exclusionDriftWeight_def]
  rw [ht₁, ht₂]; ring

end ExclusionDrift

/-! ### Part 5: Exclusion Carré du Champ and Sharp Bernoulli Variance Bound -/

section CarreDuChamp

variable {S : Type*}

/-- Exclusion carré du champ
`(1 / 2) * ∑' x, ∑' y, c x y * ((w y - w x) ^ 2 * (occInd (η y) - occInd (η x)) ^ 2)`. -/
noncomputable def exclusionCarreDuChamp (c : S → S → ℝ) (w : S → ℝ) (η : S → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑' x, ∑' y, c x y * ((w y - w x) ^ 2 * (occInd (η y) - occInd (η x)) ^ 2)

/-- Definitional expansion of `exclusionCarreDuChamp`. -/
theorem exclusionCarreDuChamp_def (c : S → S → ℝ) (w : S → ℝ) (η : S → Bool) :
    exclusionCarreDuChamp c w η =
      (1 / 2 : ℝ) * ∑' x, ∑' y, c x y * ((w y - w x) ^ 2 * (occInd (η y) - occInd (η x)) ^ 2) :=
  rfl

@[simp, grind =]
theorem exclusionCarreDuChamp_zero_left (w : S → ℝ) (η : S → Bool) :
    exclusionCarreDuChamp (0 : S → S → ℝ) w η = 0 := by simp [exclusionCarreDuChamp_def]

/-- Pointwise nonnegativity of `exclusionCarreDuChamp` for nonnegative rates. -/
theorem exclusionCarreDuChamp_nonneg {c : S → S → ℝ} (hc : ∀ x y, 0 ≤ c x y) (w : S → ℝ)
    (η : S → Bool) : 0 ≤ exclusionCarreDuChamp c w η :=
  mul_nonneg (by norm_num) <| tsum_nonneg fun x ↦ tsum_nonneg fun y ↦
    mul_nonneg (hc x y) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Joint summability of `p ↦ c p.1 p.2 * (w p.2 - w p.1) ^ 2` on `S × S`. -/
theorem summable_prod_rate_mul_sub_sq {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) :
    Summable (fun p : S × S ↦ c p.1 p.2 * (w p.2 - w p.1) ^ 2) := by
  obtain ⟨M, _, hb⟩ := hc.exists_rowSum_le
  have h1 : Summable (fun p : S × S ↦ c p.1 p.2 * (w p.1) ^ 2) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg (w p.1))).mpr
      ⟨fun x ↦ ((hb x).1).mul_right ((w x) ^ 2), Summable.of_nonneg_of_le
        (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (hc.nonneg x y) (sq_nonneg _))
        (fun x ↦ by dsimp only; rw [tsum_mul_right]; exact
          mul_le_mul_of_nonneg_right (hb x).2 (sq_nonneg _)) (hw.mul_left M)⟩
  have h2 : Summable (fun p : S × S ↦ c p.1 p.2 * (w p.2) ^ 2) := by
    rw [show (fun p : S × S ↦ c p.1 p.2 * (w p.2) ^ 2) =
      (fun p : S × S ↦ c p.1 p.2 * (w p.1) ^ 2) ∘ Prod.swap by ext ⟨x, y⟩; simp [hc.symm x y]]
    exact (Equiv.prodComm S S).summable_iff.mpr h1
  exact Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _))
    (fun p ↦ (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w p.2 + w p.1)] :
      (w p.2 - w p.1) ^ 2 ≤ 2 * (w p.2) ^ 2 + 2 * (w p.1) ^ 2)
      (hc.nonneg p.1 p.2)).trans_eq (by ring)) ((h2.mul_left 2).add (h1.mul_left 2))

private lemma summable_carre_term {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) (η : S → Bool) :
    Summable (fun p : S × S ↦
      c p.1 p.2 * ((w p.2 - w p.1) ^ 2 * (occInd (η p.2) - occInd (η p.1)) ^ 2)) :=
  Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun p ↦ by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (occInd_sub_occInd_sq_le_one (η p.2) (η p.1))
        (mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _))).trans_eq (mul_one _))
    (summable_prod_rate_mul_sub_sq hc hw)

private lemma exclusionCarreDuChamp_eq_tsum_prod {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) (η : S → Bool) :
    exclusionCarreDuChamp c w η = (1 / 2 : ℝ) * ∑' p : S × S,
      c p.1 p.2 * ((w p.2 - w p.1) ^ 2 * (occInd (η p.2) - occInd (η p.1)) ^ 2) := by
  have hsum := summable_carre_term hc hw η
  rw [exclusionCarreDuChamp_def, hsum.tsum_prod' fun x ↦ hsum.prod_factor x]

/-- Continuity of `exclusionCarreDuChamp c w` on `S → Bool`. -/
@[continuity, fun_prop]
theorem continuous_exclusionCarreDuChamp {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) :
    Continuous (exclusionCarreDuChamp c w) := by
  rw [funext (exclusionCarreDuChamp_eq_tsum_prod hc hw)]
  refine continuous_const.mul (continuous_tsum (fun p ↦ by fun_prop)
    (summable_prod_rate_mul_sub_sq hc hw) fun p η ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc.nonneg p.1 p.2)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (occInd_sub_occInd_sq_le_one (η p.2) (η p.1))
    (mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _))).trans_eq (mul_one _)

/-- Measurability of `exclusionCarreDuChamp c w` on countable site spaces. -/
@[fun_prop]
theorem measurable_exclusionCarreDuChamp [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) :
    Measurable (exclusionCarreDuChamp c w) := (continuous_exclusionCarreDuChamp hc hw).measurable

/-- Uniform upper bound on `exclusionCarreDuChamp c w η`. -/
theorem exclusionCarreDuChamp_le {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) (η : S → Bool) :
    exclusionCarreDuChamp c w η ≤ (1 / 2 : ℝ) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2 := by
  have ha := summable_prod_rate_mul_sub_sq hc hw
  rw [exclusionCarreDuChamp_eq_tsum_prod hc hw η, ← ha.tsum_prod' fun x ↦ ha.prod_factor x]
  refine mul_le_mul_of_nonneg_left
    (Summable.tsum_le_tsum (fun p ↦ ?_) (summable_carre_term hc hw η) ha) (by norm_num)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (occInd_sub_occInd_sq_le_one (η p.2) (η p.1))
    (mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _))).trans_eq (mul_one _)

/-- Expectation of `exclusionCarreDuChamp c w` under `bernoulliHomMeasure S b`. -/
theorem integral_exclusionCarreDuChamp_bernoulliHomMeasure [Countable S] (b : unitInterval)
    {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) :
    ∫ η, exclusionCarreDuChamp c w η ∂bernoulliHomMeasure S b =
      (b : ℝ) * (1 - (b : ℝ)) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2 := by
  let a : S × S → ℝ := fun p ↦ c p.1 p.2 * (w p.2 - w p.1) ^ 2
  have ha : Summable a := summable_prod_rate_mul_sub_sq hc hw
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _)
  simp_rw [exclusionCarreDuChamp_eq_tsum_prod hc hw, ← mul_assoc]
  rw [integral_const_mul, integral_tsum_of_abs_le (μ := bernoulliHomMeasure S b)
    (fun p η ↦ a p * (occInd (η p.2) - occInd (η p.1)) ^ 2) (fun _ ↦ by fun_prop) ha ha0
    fun p η ↦ by
      rw [abs_of_nonneg (mul_nonneg (ha0 p) (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (occInd_sub_occInd_sq_le_one (η p.2) (η p.1))
        (ha0 p)).trans_eq (mul_one _)]
  have hterm : ∀ p : S × S,
      ∫ η, a p * (occInd (η p.2) - occInd (η p.1)) ^ 2 ∂bernoulliHomMeasure S b =
        2 * (b : ℝ) * (1 - (b : ℝ)) * a p := fun ⟨x, y⟩ ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [a, hc.diag x]
    · rw [integral_const_mul, integral_occInd_sub_occInd_sq_of_ne b hxy]; ring
  simp_rw [hterm, tsum_mul_left, ha.tsum_prod' fun x ↦ ha.prod_factor x]; ring

private lemma integral_exclusionBondCenteredSq_mul_le_of_fst [DecidableEq S] (b : unitInterval)
    {x y v : S} (hxy : x ≠ y) (hxv : x ≠ v) :
    ∫ η, exclusionBondCenteredSq (b : ℝ) x y η * exclusionBondCenteredSq (b : ℝ) x v η
        ∂bernoulliHomMeasure S b ≤
      (b : ℝ) * (1 - (b : ℝ)) * ((1 : ℝ) + (if x = v then 1 else 0) +
        (if y = x then 1 else 0) + (if y = v then 1 else 0)) := by
  have hb_nn : 0 ≤ (b : ℝ) * (1 - (b : ℝ)) := mul_nonneg b.2.1 (sub_nonneg.mpr b.2.2)
  by_cases hyv : y = v
  · subst hyv; simp_rw [← sq, integral_exclusionBondCenteredSq_sq_of_ne b hxy]
    simp only [hxv, hxy.symm, ↓reduceIte]; nlinarith [b.2.1, b.2.2, hb_nn]
  · rw [integral_exclusionBondCenteredSq_mul_of_overlap b hxy hxv hyv]
    simp only [hxv, hxy.symm, hyv, ↓reduceIte]
    nlinarith [hb_nn, show (1 - 2 * (b : ℝ)) ^ 2 ≤ 1 by nlinarith [b.2.1, b.2.2]]

private lemma integral_exclusionBondCenteredSq_mul_le [DecidableEq S] (b : unitInterval)
    {x y u v : S} (hxy : x ≠ y) (huv : u ≠ v) :
    ∫ η, exclusionBondCenteredSq (b : ℝ) x y η * exclusionBondCenteredSq (b : ℝ) u v η
        ∂bernoulliHomMeasure S b ≤
      (b : ℝ) * (1 - (b : ℝ)) * ((if x = u then 1 else 0) + (if x = v then 1 else 0) +
        (if y = u then 1 else 0) + (if y = v then 1 else 0)) := by
  by_cases hxu : x = u
  · subst hxu; simp only [↓reduceIte]
    exact integral_exclusionBondCenteredSq_mul_le_of_fst b hxy huv
  · by_cases hxv : x = v
    · subst hxv; have h := integral_exclusionBondCenteredSq_mul_le_of_fst b hxy huv.symm
      simp_rw [exclusionBondCenteredSq_comm (b : ℝ) x u] at h
      have h3 : (if y = x then (1 : ℝ) else 0) = (if x = y then 1 else 0) := by
        simp [eq_comm]
      simp only [hxu, ↓reduceIte] at h ⊢; linarith
    · by_cases hyu : y = u
      · subst hyu; have h := integral_exclusionBondCenteredSq_mul_le_of_fst b hxy.symm huv
        simp_rw [exclusionBondCenteredSq_comm (b : ℝ) y x] at h
        simp only [↓reduceIte] at h ⊢; linarith
      · by_cases hyv : y = v
        · subst hyv; have h := integral_exclusionBondCenteredSq_mul_le_of_fst b hxy.symm huv.symm
          simp_rw [exclusionBondCenteredSq_comm (b : ℝ) y x,
            exclusionBondCenteredSq_comm (b : ℝ) y u] at h
          simp only [hyu, ↓reduceIte] at h ⊢; linarith
        · rw [integral_exclusionBondCenteredSq_mul_of_disjoint b hxy huv hxu hxv hyu hyv]
          simp only [hxu, hxv, hyu, hyv, ↓reduceIte]; ring_nf; exact le_rfl

/-- Sharp variance bound for `exclusionCarreDuChamp c w` under `bernoulliHomMeasure S b`. -/
theorem variance_exclusionCarreDuChamp_le [Countable S] (b : unitInterval) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) :
    ∫ η, (exclusionCarreDuChamp c w η -
        (b : ℝ) * (1 - (b : ℝ)) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2) ^ 2
      ∂bernoulliHomMeasure S b ≤
      (b : ℝ) * (1 - (b : ℝ)) * ∑' x, (∑' y, c x y * (w y - w x) ^ 2) ^ 2 := by
  classical
  let a : S × S → ℝ := fun p ↦ c p.1 p.2 * (w p.2 - w p.1) ^ 2
  have ha : Summable a := summable_prod_rate_mul_sub_sq hc hw
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _)
  have ha_diag : ∀ x, a (x, x) = 0 := fun x ↦ by simp [a, hc.diag x]
  have ha_symm : ∀ x y, a (x, y) = a (y, x) := fun x y ↦ by dsimp [a]; rw [hc.symm x y]; ring
  let Z : (S × S) → (S → Bool) → ℝ := fun p η ↦ exclusionBondCenteredSq (b : ℝ) p.1 p.2 η
  let S_Z : (S → Bool) → ℝ := fun η ↦ ∑' p : S × S, a p * Z p η
  have hz_sum : ∀ η, Summable (fun p ↦ a p * Z p η) := fun η ↦
    Summable.of_norm_bounded ha fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 p)]
      exact (mul_le_mul_of_nonneg_left (abs_exclusionBondCenteredSq_le_one b p.1 p.2 η)
        (ha0 p)).trans_eq (mul_one _)
  have hm_SZ : Measurable S_Z :=
    (continuous_tsum (fun p ↦ by dsimp [Z, exclusionBondCenteredSq]; fun_prop) ha fun p η ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 p)]
      exact (mul_le_mul_of_nonneg_left (abs_exclusionBondCenteredSq_le_one b p.1 p.2 η)
        (ha0 p)).trans_eq (mul_one _)).measurable
  let Ma : ℝ := ∑' p, a p
  have habs_SZ : ∀ η, |S_Z η| ≤ Ma := fun η ↦ by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hz_sum η).norm).trans
      (Summable.tsum_le_tsum (fun p ↦ ?_) (hz_sum η).norm ha)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 p)]
    exact (mul_le_mul_of_nonneg_left (abs_exclusionBondCenteredSq_le_one b p.1 p.2 η)
      (ha0 p)).trans_eq (mul_one _)
  have hG_eq : ∀ η : S → Bool, exclusionCarreDuChamp c w η -
      (b : ℝ) * (1 - (b : ℝ)) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2 = (1 / 2 : ℝ) * S_Z η :=
    fun η ↦ by
      rw [exclusionCarreDuChamp_eq_tsum_prod hc hw η, ← ha.tsum_prod' fun x ↦ ha.prod_factor x]
      dsimp only [S_Z, Z]
      simp_rw [show ∀ p : S × S, a p * exclusionBondCenteredSq (b : ℝ) p.1 p.2 η =
        c p.1 p.2 * ((w p.2 - w p.1) ^ 2 * (occInd (η p.2) - occInd (η p.1)) ^ 2) -
          2 * (b : ℝ) * (1 - (b : ℝ)) * a p from fun p ↦ by
        dsimp [a]; rw [exclusionBondCenteredSq_def]; ring]
      rw [(summable_carre_term hc hw η).tsum_sub (ha.mul_left _), tsum_mul_left]; dsimp [a]; ring
  simp_rw [hG_eq, mul_pow, integral_const_mul,
    show ∀ η, (S_Z η) ^ 2 = ∑' p : S × S, a p * (Z p η * S_Z η) from fun η ↦ by
      rw [sq, show S_Z η * S_Z η = (∑' p, a p * Z p η) * S_Z η from rfl, ← tsum_mul_right]
      congr 1 with p; ring]
  have hmZ : ∀ p, Measurable (Z p) := fun p ↦ measurable_exclusionBondCenteredSq _ _ _
  rw [integral_tsum_of_abs_le (μ := bernoulliHomMeasure S b) (fun p η ↦ a p * (Z p η * S_Z η))
    (fun p ↦ measurable_const.mul ((hmZ p).mul hm_SZ)) (ha.mul_right Ma)
    (fun p ↦ mul_nonneg (ha0 p) (tsum_nonneg ha0)) fun p η ↦ by
      rw [abs_mul, abs_of_nonneg (ha0 p), abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (abs_exclusionBondCenteredSq_le_one b p.1 p.2 η) (habs_SZ η)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul Ma)) (ha0 p)]
  let row : S → ℝ := fun x ↦ ∑' y, a (x, y)
  have hrow_bd : ∀ x, row x ≤ Ma := fun x ↦
    ((ha.prod).le_tsum x fun _ _ ↦ tsum_nonneg fun _ ↦ ha0 _).trans_eq
      (ha.tsum_prod' fun z ↦ ha.prod_factor z).symm
  have hs_ind : ∀ z : S, Summable (fun q : S × S ↦ a q * (if z = q.1 then 1 else 0)) ∧
      Summable (fun q : S × S ↦ a q * (if z = q.2 then 1 else 0)) ∧
      (∑' q : S × S, a q * (if z = q.1 then 1 else 0)) = row z ∧
      (∑' q : S × S, a q * (if z = q.2 then 1 else 0)) = row z := fun z ↦ by
    have hf1 : Summable (fun q : S × S ↦ a q * (if z = q.1 then 1 else 0)) :=
      Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (ha0 q) (by split_ifs <;> norm_num))
        (fun q ↦ (mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (ha0 q)).trans_eq
          (mul_one _)) ha
    have hf2 : Summable (fun q : S × S ↦ a q * (if z = q.2 then 1 else 0)) :=
      Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (ha0 q) (by split_ifs <;> norm_num))
        (fun q ↦ (mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (ha0 q)).trans_eq
          (mul_one _)) ha
    have hs1 : (∑' q : S × S, a q * (if z = q.1 then 1 else 0)) = row z := by
      rw [hf1.tsum_prod' fun x ↦ hf1.prod_factor x, tsum_eq_single z fun x hx ↦ by simp [hx.symm]]
      simp [row]
    have hswap : (∑' q : S × S, a q * (if z = q.2 then 1 else 0)) = row z :=
      ((Equiv.prodComm S S).tsum_eq (fun q ↦ a q * (if z = q.2 then 1 else 0))).symm.trans
        ((tsum_congr fun ⟨x, y⟩ ↦ by
          dsimp only [Equiv.prodComm_apply, Prod.swap]; rw [ha_symm y x]; rfl).trans hs1)
    exact ⟨hf1, hf2, hs1, hswap⟩
  have hzz_le : ∀ (p q : S × S) (η : S → Bool), |Z p η * Z q η| ≤ 1 := fun p q η ↦ by
    rw [abs_mul]
    nlinarith [abs_exclusionBondCenteredSq_le_one b p.1 p.2 η,
      abs_exclusionBondCenteredSq_le_one b q.1 q.2 η, abs_nonneg (Z p η), abs_nonneg (Z q η)]
  have hinner : ∀ p : S × S, ∫ η, a p * (Z p η * S_Z η) ∂bernoulliHomMeasure S b ≤
      (b : ℝ) * (1 - (b : ℝ)) * a p * (2 * row p.1 + 2 * row p.2) := fun p ↦ by
    by_cases hp : p.1 = p.2
    · rcases p with ⟨x, y⟩; dsimp only at hp; subst hp; simp [ha_diag x]
    · rw [integral_const_mul]
      simp_rw [show ∀ η, Z p η * S_Z η = ∑' q : S × S, a q * (Z p η * Z q η) from fun η ↦ by
        change Z p η * (∑' q, a q * Z q η) = _; rw [← tsum_mul_left]; congr 1 with q; ring]
      rw [integral_tsum_of_abs_le (μ := bernoulliHomMeasure S b)
        (fun q η ↦ a q * (Z p η * Z q η)) (fun q ↦ measurable_const.mul ((hmZ p).mul (hmZ q)))
        ha ha0 fun q η ↦ by
          rw [abs_mul, abs_of_nonneg (ha0 q)]
          exact (mul_le_mul_of_nonneg_left (hzz_le p q η) (ha0 q)).trans_eq (mul_one _)]
      suffices hle : (∑' q : S × S, ∫ η, a q * (Z p η * Z q η) ∂bernoulliHomMeasure S b) ≤
          (b : ℝ) * (1 - (b : ℝ)) * (2 * row p.1 + 2 * row p.2) from
        (mul_le_mul_of_nonneg_left hle (ha0 p)).trans_eq (by ring)
      let ind4 : (S × S) → ℝ := fun q ↦ (if p.1 = q.1 then 1 else 0) +
        (if p.1 = q.2 then 1 else 0) + (if p.2 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0)
      have hmaj_sum : Summable (fun q : S × S ↦ a q * ind4 q) := by
        rw [show (fun q : S × S ↦ a q * ind4 q) = fun q ↦
          a q * (if p.1 = q.1 then 1 else 0) + a q * (if p.1 = q.2 then 1 else 0) +
            a q * (if p.2 = q.1 then 1 else 0) + a q * (if p.2 = q.2 then 1 else 0) from
          funext fun q ↦ by dsimp [ind4]; ring]
        exact (((hs_ind p.1).1.add (hs_ind p.1).2.1).add (hs_ind p.2).1).add (hs_ind p.2).2.1
      refine (Summable.tsum_le_tsum (fun q ↦ ?_)
        (Summable.of_norm_bounded ha fun q ↦ by
          rw [Real.norm_eq_abs, integral_const_mul, abs_mul, abs_of_nonneg (ha0 q)]
          exact (mul_le_mul_of_nonneg_left (abs_integral_le_of_abs_le ((hmZ p).mul (hmZ q))
            (hzz_le p q)) (ha0 q)).trans_eq (mul_one _))
        (hmaj_sum.mul_left ((b : ℝ) * (1 - (b : ℝ))))).trans ?_
      · by_cases hq : q.1 = q.2
        · rcases q with ⟨u, v⟩; dsimp only at hq; subst hq; simp [ha_diag u]
        · rw [integral_const_mul]
          exact (mul_le_mul_of_nonneg_left (integral_exclusionBondCenteredSq_mul_le b hp hq)
            (ha0 q)).trans_eq (by dsimp [ind4]; ring)
      · rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (mul_nonneg b.2.1 (sub_nonneg.mpr b.2.2))
        simp_rw [show ∀ q : S × S, a q * ind4 q =
          a q * (if p.1 = q.1 then 1 else 0) + a q * (if p.1 = q.2 then 1 else 0) +
            a q * (if p.2 = q.1 then 1 else 0) + a q * (if p.2 = q.2 then 1 else 0) from
          fun q ↦ by dsimp [ind4]; ring]
        rw [(((hs_ind p.1).1.add (hs_ind p.1).2.1).add (hs_ind p.2).1).tsum_add (hs_ind p.2).2.1,
          ((hs_ind p.1).1.add (hs_ind p.1).2.1).tsum_add (hs_ind p.2).1,
          (hs_ind p.1).1.tsum_add (hs_ind p.1).2.1,
          (hs_ind p.1).2.2.1, (hs_ind p.1).2.2.2, (hs_ind p.2).2.2.1, (hs_ind p.2).2.2.2]
        ring
  have hp1 : Summable (fun p : S × S ↦ a p * row p.1) :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (ha0 p) (tsum_nonneg fun y ↦ ha0 (p.1, y)))
      (fun p ↦ mul_le_mul_of_nonneg_left (hrow_bd p.1) (ha0 p)) (ha.mul_right Ma)
  have hp2 : Summable (fun p : S × S ↦ a p * row p.2) :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (ha0 p) (tsum_nonneg fun y ↦ ha0 (p.2, y)))
      (fun p ↦ mul_le_mul_of_nonneg_left (hrow_bd p.2) (ha0 p)) (ha.mul_right Ma)
  have houter_rhs : Summable (fun p : S × S ↦
      (b : ℝ) * (1 - (b : ℝ)) * a p * (2 * row p.1 + 2 * row p.2)) := by
    rw [show (fun p : S × S ↦ (b : ℝ) * (1 - (b : ℝ)) * a p * (2 * row p.1 + 2 * row p.2)) =
      fun p ↦ 2 * (b : ℝ) * (1 - (b : ℝ)) * (a p * row p.1 + a p * row p.2) from
      funext fun _ ↦ by ring]
    exact (hp1.add hp2).mul_left _
  refine (mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hinner
    (Summable.of_norm_bounded (ha.mul_right Ma) fun p ↦ by
      rw [Real.norm_eq_abs]
      refine abs_integral_le_of_abs_le (measurable_const.mul ((hmZ p).mul hm_SZ)) fun η ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [abs_mul, abs_of_nonneg (ha0 p), abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (abs_exclusionBondCenteredSq_le_one b p.1 p.2 η) (habs_SZ η)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul Ma)) (ha0 p)) houter_rhs)
    (by norm_num)).trans_eq ?_
  simp_rw [show ∀ p : S × S, (b : ℝ) * (1 - (b : ℝ)) * a p * (2 * row p.1 + 2 * row p.2) =
    2 * (b : ℝ) * (1 - (b : ℝ)) * (a p * row p.1 + a p * row p.2) from fun _ ↦ by ring]
  rw [tsum_mul_left, hp1.tsum_add hp2]
  have hs1 : (∑' p : S × S, a p * row p.1) = ∑' x, (row x) ^ 2 := by
    rw [hp1.tsum_prod' fun x ↦ hp1.prod_factor x]
    exact tsum_congr fun x ↦ by dsimp only; rw [tsum_mul_right, sq]
  have hs2 : (∑' p : S × S, a p * row p.2) = ∑' x, (row x) ^ 2 :=
    ((Equiv.prodComm S S).tsum_eq (fun p ↦ a p * row p.2)).symm.trans
      ((tsum_congr fun ⟨x, y⟩ ↦ by
        dsimp only [Equiv.prodComm_apply, Prod.swap]; rw [ha_symm y x]).trans hs1)
  rw [hs1, hs2]; dsimp [row, a]; ring

end CarreDuChamp

/-! ### Part 6: Bond Integrals, Dirichlet Forms, and Young Swap Inequality -/

section DirichletForm

variable {S : Type*}

/-- Single-bond `L²` swap integral `∫ η, (g (swapCoord x y η) - g η) ^ 2 ∂bernoulliHomMeasure S b`.
-/
noncomputable def exclusionBondIntegral (b : unitInterval) (x y : S)
    (g : (S → Bool) → ℝ) : ℝ :=
  ∫ η, (g (swapCoord x y η) - g η) ^ 2 ∂bernoulliHomMeasure S b

/-- Definitional expansion of `exclusionBondIntegral`. -/
theorem exclusionBondIntegral_def (b : unitInterval) (x y : S) (g : (S → Bool) → ℝ) :
    exclusionBondIntegral b x y g =
      ∫ η, (g (swapCoord x y η) - g η) ^ 2 ∂bernoulliHomMeasure S b := rfl

/-- Nonnegativity of `exclusionBondIntegral`. -/
theorem exclusionBondIntegral_nonneg (b : unitInterval) (x y : S) (g : (S → Bool) → ℝ) :
    0 ≤ exclusionBondIntegral b x y g := integral_nonneg fun _ ↦ sq_nonneg _

/-- Symmetric exclusion Dirichlet form
`(1 / 4) * ∑' p : S × S, c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g`. -/
noncomputable def exclusionDirichletForm (c : S → S → ℝ) (b : unitInterval)
    (g : (S → Bool) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑' p : S × S, c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g

/-- Definitional expansion of `exclusionDirichletForm`. -/
theorem exclusionDirichletForm_def (c : S → S → ℝ) (b : unitInterval) (g : (S → Bool) → ℝ) :
    exclusionDirichletForm c b g =
      (1 / 4 : ℝ) * ∑' p : S × S, c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g := rfl

/-- Nonnegativity of `exclusionDirichletForm` for nonnegative jump rates. -/
theorem exclusionDirichletForm_nonneg {c : S → S → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (b : unitInterval) (g : (S → Bool) → ℝ) : 0 ≤ exclusionDirichletForm c b g :=
  mul_nonneg (by norm_num) <| tsum_nonneg fun p ↦
    mul_nonneg (hc p.1 p.2) (exclusionBondIntegral_nonneg b p.1 p.2 g)

/-- On constant observables, `exclusionDirichletForm` vanishes. -/
theorem exclusionDirichletForm_const (c : S → S → ℝ) (b : unitInterval) (r : ℝ) :
    exclusionDirichletForm c b (fun _ ↦ r) = 0 := by
  simp [exclusionDirichletForm_def, exclusionBondIntegral_def]

/-- **Young swap inequality** for `g ∈ L²(bernoulliHomMeasure S b)` and `0 < A`. -/
theorem abs_integral_occInd_sub_mul_le (b : unitInterval) (x y : S) {g : (S → Bool) → ℝ}
    (hg : MemLp g 2 (bernoulliHomMeasure S b)) {A : ℝ} (hA : 0 < A) :
    |∫ η, (occInd (η x) - occInd (η y)) * g η ∂bernoulliHomMeasure S b| ≤
      exclusionBondIntegral b x y g / (4 * A) + A := by
  let ν := bernoulliHomMeasure S b
  have hmp := measurePreserving_swapCoord_bernoulliHomMeasure x y b
  have hg1 : Integrable g ν := hg.integrable one_le_two
  have hg_swap : MemLp (g ∘ swapCoord x y) 2 ν := hg.comp_measurePreserving hmp
  have hgs1 : Integrable (fun η ↦ g (swapCoord x y η)) ν := hg_swap.integrable one_le_two
  have hdiff_sq : Integrable (fun η ↦ (g (swapCoord x y η) - g η) ^ 2) ν :=
    (hg_swap.sub hg).integrable_sq
  have hocc_meas : Measurable (fun η : S → Bool ↦ occInd (η x) - occInd (η y)) := by fun_prop
  have hint_left : Integrable (fun η ↦ (occInd (η x) - occInd (η y)) * g η) ν :=
    hg1.mono (hocc_meas.aestronglyMeasurable.mul hg1.aestronglyMeasurable) (.of_forall fun η ↦ by
      simp only [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_occInd_sub_occInd_le_one (η x) (η y))
        (abs_nonneg _)).trans_eq (one_mul _))
  have hint_right : Integrable (fun η ↦ (occInd (η x) - occInd (η y)) * g (swapCoord x y η)) ν :=
    hgs1.mono (hocc_meas.aestronglyMeasurable.mul hgs1.aestronglyMeasurable)
      (.of_forall fun η ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_occInd_sub_occInd_le_one (η x) (η y))
          (abs_nonneg _)).trans_eq (one_mul _))
  have hanti : ∫ η, (occInd (η x) - occInd (η y)) * g η ∂ν =
      -∫ η, (occInd (η x) - occInd (η y)) * g (swapCoord x y η) ∂ν := by
    have hcomp := hmp.integral_comp' (g := fun η ↦ (occInd (η x) - occInd (η y)) * g η)
      (f := swapCoordEquiv x y)
    have hpt : ∀ η : S → Bool,
        (occInd (swapCoord x y η x) - occInd (swapCoord x y η y)) * g (swapCoord x y η) =
          -((occInd (η x) - occInd (η y)) * g (swapCoord x y η)) := fun η ↦ by
      rw [swapCoord_left, swapCoord_right]; ring
    simpa only [swapCoordEquiv_apply, Function.comp_apply, hpt, integral_neg] using hcomp.symm
  have heq : ∀ η : S → Bool, (1 / 2 : ℝ) * (occInd (η x) - occInd (η y)) *
      (g η - g (swapCoord x y η)) = (1 / 2 : ℝ) * ((occInd (η x) - occInd (η y)) * g η -
        (occInd (η x) - occInd (η y)) * g (swapCoord x y η)) := fun _ ↦ by ring
  have hhalf : ∫ η, (occInd (η x) - occInd (η y)) * g η ∂ν =
      ∫ η, (1 / 2 : ℝ) * (occInd (η x) - occInd (η y)) * (g η - g (swapCoord x y η)) ∂ν := by
    simp_rw [heq]; rw [integral_const_mul, integral_sub hint_left hint_right]; linarith
  have hmaj : Integrable (fun η ↦ (g (swapCoord x y η) - g η) ^ 2 / (4 * A) + A) ν :=
    (hdiff_sq.div_const (4 * A)).add (integrable_const A)
  rw [hhalf]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (by simp_rw [heq]; exact ((hint_left.sub hint_right).const_mul _).abs) hmaj
      fun η ↦ ?_).trans_eq ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sub_comm (g η)]
    let d : ℝ := |g (swapCoord x y η) - g η|
    have hd : (1 / 2 : ℝ) * |occInd (η x) - occInd (η y)| * d ≤ (1 / 2 : ℝ) * d :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_occInd_sub_occInd_le_one (η x) (η y)) (by norm_num)) (abs_nonneg _)).trans_eq (by ring)
    have hyoung : (1 / 2 : ℝ) * d ≤ d ^ 2 / (4 * A) + A := by
      rw [← sub_nonneg]
      refine (div_nonneg (by positivity : 0 ≤ (d - A) ^ 2 + 3 * A ^ 2)
        (by positivity : (0 : ℝ) ≤ 4 * A)).trans_eq (by field_simp [hA.ne']; ring)
    simpa only [d, sq_abs] using hd.trans hyoung
  · rw [integral_add (hdiff_sq.div_const (4 * A)) (integrable_const A), integral_div,
      integral_const, probReal_univ, smul_eq_mul, one_mul, exclusionBondIntegral_def]

/-- Finite-subset lower bound on `exclusionDirichletForm`. -/
theorem sum_le_exclusionDirichletForm {c : S → S → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (b : unitInterval) {g : (S → Bool) → ℝ} (F : Finset (S × S))
    (hsum : Summable (fun p : S × S ↦ c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g)) :
    (1 / 4 : ℝ) * ∑ p ∈ F, c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g ≤
      exclusionDirichletForm c b g := by
  rw [exclusionDirichletForm_def]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum F fun p _ ↦
      mul_nonneg (hc p.1 p.2) (exclusionBondIntegral_nonneg b p.1 p.2 g)) (by norm_num)

end DirichletForm

/-! ### Part 7: Interval Clamping and Càdlàg Path Functionals -/

section PathFunctionals

/-- Projection clamping any real time `s : ℝ` onto `Set.Icc (0 : ℝ) T` (`0 ≤ T`). -/
def clampTimeIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩

/-- Definitional expansion of `clampTimeIcc`. -/
theorem clampTimeIcc_def {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    clampTimeIcc hT s = ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩ := rfl

@[simp, grind =]
theorem coe_clampTimeIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    (clampTimeIcc hT s : ℝ) = max 0 (min T s) := rfl

/-- Identity action of `clampTimeIcc` on `s ∈ Set.Icc (0 : ℝ) T`. -/
theorem clampTimeIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    clampTimeIcc hT s = ⟨s, hs⟩ :=
  Subtype.ext (by rw [coe_clampTimeIcc, min_eq_right hs.2, max_eq_right hs.1])

@[simp, grind =]
theorem clampTimeIcc_coe {T : ℝ} (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) : clampTimeIcc hT (t : ℝ) = t :=
  clampTimeIcc_of_mem hT t.2

/-- Continuity of `clampTimeIcc hT`. -/
@[continuity, fun_prop]
theorem continuous_clampTimeIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampTimeIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- Measurability of `clampTimeIcc hT`. -/
@[fun_prop]
theorem measurable_clampTimeIcc {T : ℝ} (hT : 0 ≤ T) : Measurable (clampTimeIcc hT) :=
  (continuous_clampTimeIcc hT).measurable

/-- Left-neighborhood filter `𝓝[<] t` in `Set.Icc (0 : ℝ) T` is `NeBot` whenever `0 < (t : ℝ)`. -/
theorem nhdsLT_icc_neBot_of_pos {T : ℝ} {t : Icc (0 : ℝ) T} (ht : 0 < (t : ℝ)) :
    (𝓝[<] t).NeBot := by
  let u : ℕ → Icc (0 : ℝ) T := fun n ↦
    ⟨(t : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)), mul_nonneg ht.le (by positivity),
      (mul_le_of_le_one_right ht.le ((div_le_one (by positivity)).mpr (by linarith))).trans t.2.2⟩
  have hu_tend : Tendsto u atTop (𝓝 t) := by
    rw [tendsto_subtype_rng]
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      rw [show (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) from
        funext fun n ↦ by field_simp; ring]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (tendsto_const_nhds (x := (t : ℝ))).mul hdiv
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
    (.of_forall fun n ↦ mul_lt_of_lt_one_right ht
      ((div_lt_one (by positivity)).mpr (by linarith)))).neBot

/-- Dynkin linear martingale functional of the centered occupation field on `SkorokhodIcc`. -/
noncomputable def exclusionDynkinMartingale {S : Type*} {T : ℝ} (hT : 0 ≤ T)
    (c : S → S → ℝ) (b : ℝ) (w : S → ℝ) (t : Icc (0 : ℝ) T)
    (X : SkorokhodIcc T (S → Bool)) : ℝ :=
  exclusionField b w (X t) - exclusionField b w (X ⟨0, le_rfl, hT⟩) -
    ∫ s in (0 : ℝ)..(t : ℝ), exclusionField b (exclusionDriftWeight c w) (X (clampTimeIcc hT s))

/-- Definitional expansion of `exclusionDynkinMartingale`. -/
theorem exclusionDynkinMartingale_def {S : Type*} {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (b : ℝ)
    (w : S → ℝ) (t : Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    exclusionDynkinMartingale hT c b w t X =
      exclusionField b w (X t) - exclusionField b w (X ⟨0, le_rfl, hT⟩) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          exclusionField b (exclusionDriftWeight c w) (X (clampTimeIcc hT s)) := rfl

@[simp, grind =]
theorem exclusionDynkinMartingale_zero_time {S : Type*} {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ)
    (b : ℝ) (w : S → ℝ) (X : SkorokhodIcc T (S → Bool)) :
    exclusionDynkinMartingale hT c b w ⟨0, le_rfl, hT⟩ X = 0 := by
  simp [exclusionDynkinMartingale_def]

@[simp]
theorem exclusionDynkinMartingale_const_zero {S : Type*} {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (w : S → ℝ) (t : Icc (0 : ℝ) T) (η : S → Bool) :
    exclusionDynkinMartingale hT (fun _ _ ↦ 0) b w t (SkorokhodIcc.const η) = 0 := by
  have hz : exclusionDriftWeight (fun _ _ : S ↦ (0 : ℝ)) w = 0 := by
    ext x; simp [exclusionDriftWeight_def]
  simp [exclusionDynkinMartingale_def, hz, exclusionField_def]

/-- Predictable quadratic-variation path functional on `SkorokhodIcc T (S → Bool)`. -/
noncomputable def exclusionQuadVar {S : Type*} {T : ℝ} (hT : 0 ≤ T)
    (c : S → S → ℝ) (w : S → ℝ) (t : Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), exclusionCarreDuChamp c w (X (clampTimeIcc hT s))

/-- Definitional expansion of `exclusionQuadVar`. -/
theorem exclusionQuadVar_def {S : Type*} {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (w : S → ℝ)
    (t : Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    exclusionQuadVar hT c w t X =
      ∫ s in (0 : ℝ)..(t : ℝ), exclusionCarreDuChamp c w (X (clampTimeIcc hT s)) := rfl

@[simp, grind =]
theorem exclusionQuadVar_zero_time {S : Type*} {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (w : S → ℝ)
    (X : SkorokhodIcc T (S → Bool)) :
    exclusionQuadVar hT c w ⟨0, le_rfl, hT⟩ X = 0 := by simp [exclusionQuadVar_def]

@[simp]
theorem exclusionQuadVar_zero_rate {S : Type*} {T : ℝ} (hT : 0 ≤ T) (w : S → ℝ)
    (t : Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    exclusionQuadVar hT (fun _ _ ↦ 0) w t X = 0 := by
  have hz : ∀ s, exclusionCarreDuChamp (fun _ _ : S ↦ (0 : ℝ)) w (X (clampTimeIcc hT s)) = 0 :=
    fun _ ↦ exclusionCarreDuChamp_zero_left w _
  simp [exclusionQuadVar_def, hz]

/-- Pointwise nonnegativity of `exclusionQuadVar` for nonnegative rates. -/
theorem exclusionQuadVar_nonneg {S : Type*} {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) (w : S → ℝ) (t : Icc (0 : ℝ) T)
    (X : SkorokhodIcc T (S → Bool)) :
    0 ≤ exclusionQuadVar hT c w t X :=
  intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ exclusionCarreDuChamp_nonneg hc w _

end PathFunctionals

end ProbabilityTheory
