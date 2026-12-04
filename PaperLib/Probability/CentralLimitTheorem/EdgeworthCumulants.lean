module

public import PaperLib.Probability.CentralLimitTheorem.EdgeworthGaussian
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Studentized Edgeworth Cumulants, Moments, and Step Characteristic Approximations

Two-term Hall Edgeworth coefficients, the explicit Hermite CDF identity, Studentized block sums,
the fourth-moment bound for independent centered sums, exact quadratic characteristic splitting,
and single-step polynomial characteristic remainder bounds for Studentized i.i.d. sums.

## Sign convention

`ProbabilityTheory.hallEdgeworthCoeff`, `ProbabilityTheory.edgeworthCdf_hallEdgeworthCoeff_eq`,
and `ProbabilityTheory.studentizedSummand` follow the negated Studentized statistic convention
`-T_n` (equivalently `P(T_n ≥ -x)`), so the `n⁻¹/²` Edgeworth term carries
`-γ (2 x² + 1) / (6 √n)` rather than `+γ (2 x² + 1) / (6 √n)`.

## Main declarations

- `ProbabilityTheory.hallEdgeworthCoeff`, `ProbabilityTheory.edgeworthCdf_hallEdgeworthCoeff_eq`.
- `ProbabilityTheory.studentizedSummand`, `ProbabilityTheory.studentizedLinearSum`,
  `ProbabilityTheory.studentizedQuadCenteredSum`.
- `ProbabilityTheory.aestronglyMeasurable_studentizedLinearSum`,
  `ProbabilityTheory.integral_cexp_studentizedLinear_eq_pow`.
- `ProbabilityTheory.integral_sum_pow_four_le_of_iIndepFun`,
  `ProbabilityTheory.integral_cexp_sum_mul_sum_sq_iid`.
- `ProbabilityTheory.edgeworthRemainderPoly`, `ProbabilityTheory.edgeworthLogQuad`,
  `ProbabilityTheory.norm_edgeworthRemainderPoly_le`,
  `ProbabilityTheory.norm_one_add_quad_sub_edgeworthCharFun_poly_le`,
  `ProbabilityTheory.norm_integral_cexp_studentizedSummand_sub_le`.
-/

public section
noncomputable section
open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Two-Term Studentized Edgeworth Coefficients and CDF Identity -/
section HallCoeff

/-- Two-term Hall Edgeworth coefficients `c_1, …, c_6` (and `0` outside `1 ≤ k ≤ 6`),
using the negated Studentized statistic convention `-T_n` (equivalently `P(T_n ≥ -x)`). -/
@[expose] def hallEdgeworthCoeff (n : ℕ) (γ κ x : ℝ) : ℕ → ℝ
  | 1 => (κ + 2) * x / (8 * (n : ℝ))
  | 2 => γ * x / (2 * Real.sqrt (n : ℝ)) + (κ + 6) * x ^ 2 / (8 * (n : ℝ))
  | 3 => -γ / (6 * Real.sqrt (n : ℝ)) + (γ ^ 2 - 2 * κ - 4) * x / (8 * (n : ℝ))
  | 4 => (κ + 3 * γ ^ 2 * x ^ 2) / (24 * (n : ℝ))
  | 5 => -γ ^ 2 * x / (12 * (n : ℝ))
  | 6 => γ ^ 2 / (72 * (n : ℝ))
  | _ => 0

variable (n : ℕ) (γ κ x : ℝ)

/-- Pattern-matching formula for `ProbabilityTheory.hallEdgeworthCoeff`. -/
theorem hallEdgeworthCoeff_apply (k : ℕ) : hallEdgeworthCoeff n γ κ x k = match k with
    | 1 => (κ + 2) * x / (8 * (n : ℝ))
    | 2 => γ * x / (2 * Real.sqrt (n : ℝ)) + (κ + 6) * x ^ 2 / (8 * (n : ℝ))
    | 3 => -γ / (6 * Real.sqrt (n : ℝ)) + (γ ^ 2 - 2 * κ - 4) * x / (8 * (n : ℝ))
    | 4 => (κ + 3 * γ ^ 2 * x ^ 2) / (24 * (n : ℝ))
    | 5 => -γ ^ 2 * x / (12 * (n : ℝ))
    | 6 => γ ^ 2 / (72 * (n : ℝ))
    | _ => 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> rfl

/-- Functional form of `ProbabilityTheory.hallEdgeworthCoeff`. -/
theorem hallEdgeworthCoeff_def :
    hallEdgeworthCoeff n γ κ x = fun k ↦ hallEdgeworthCoeff n γ κ x k := rfl

/-- Zeroth Hall Edgeworth coefficient vanishes (`c_0 = 0`). -/
@[simp, grind =] theorem hallEdgeworthCoeff_zero : hallEdgeworthCoeff n γ κ x 0 = 0 := rfl
/-- First Hall Edgeworth coefficient `c_1 = (κ + 2) x / (8 n)`. -/
@[simp, grind =] theorem hallEdgeworthCoeff_one :
    hallEdgeworthCoeff n γ κ x 1 = (κ + 2) * x / (8 * (n : ℝ)) := rfl
/-- Second Hall Edgeworth coefficient `c_2 = γ x / (2 √n) + (κ + 6) x² / (8 n)`. -/
@[simp, grind =] theorem hallEdgeworthCoeff_two : hallEdgeworthCoeff n γ κ x 2 =
    γ * x / (2 * Real.sqrt (n : ℝ)) + (κ + 6) * x ^ 2 / (8 * (n : ℝ)) := rfl
/-- Third Hall Edgeworth coefficient `c_3 = -γ / (6 √n) + (γ² - 2κ - 4) x / (8 n)`. -/
@[simp, grind =] theorem hallEdgeworthCoeff_three : hallEdgeworthCoeff n γ κ x 3 =
    -γ / (6 * Real.sqrt (n : ℝ)) + (γ ^ 2 - 2 * κ - 4) * x / (8 * (n : ℝ)) := rfl
/-- Fourth Hall Edgeworth coefficient `c_4 = (κ + 3 γ² x²) / (24 n)`. -/
@[simp, grind =] theorem hallEdgeworthCoeff_four :
    hallEdgeworthCoeff n γ κ x 4 = (κ + 3 * γ ^ 2 * x ^ 2) / (24 * (n : ℝ)) := rfl
/-- Fifth Hall Edgeworth coefficient `c_5 = -γ² x / (12 n)`. -/
@[simp, grind =] theorem hallEdgeworthCoeff_five :
    hallEdgeworthCoeff n γ κ x 5 = -γ ^ 2 * x / (12 * (n : ℝ)) := rfl
/-- Sixth Hall Edgeworth coefficient `c_6 = γ² / (72 n)`. -/
@[simp, grind =] theorem hallEdgeworthCoeff_six :
    hallEdgeworthCoeff n γ κ x 6 = γ ^ 2 / (72 * (n : ℝ)) := rfl
/-- All Hall Edgeworth coefficients of order `k ≥ 7` vanish. -/
@[simp] theorem hallEdgeworthCoeff_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    hallEdgeworthCoeff n γ κ x k = 0 := by
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => rfl

/-- **Explicit Hall two-term Edgeworth CDF identity** for the negated Studentized statistic
`-T_n` (equivalently `P(T_n ≥ -x)`), giving the `n⁻¹/²` correction
`-(6 √n)⁻¹ γ (2 x² + 1) φ(x)`. -/
theorem edgeworthCdf_hallEdgeworthCoeff_eq :
    edgeworthCdf 6 (hallEdgeworthCoeff n γ κ x) x = cdf (gaussianReal 0 1) x -
      (1 / (6 * Real.sqrt (n : ℝ))) * γ * (2 * x ^ 2 + 1) * gaussianPDFReal 0 1 x +
      (x / (n : ℝ)) * (κ * (x ^ 2 - 3) / 12 - γ ^ 2 * (x ^ 4 + 2 * x ^ 2 - 3) / 18 -
        (x ^ 2 + 3) / 4) * gaussianPDFReal 0 1 x := by
  rw [edgeworthCdf_apply, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
  simp [Finset.sum_insert, hermite_zero, hermite_succ]; ring
end HallCoeff

/-! ### 2. Linear and Centered-Quadratic Studentized Sums -/
section StudentizedSums

/-- Single-observation linearized summand for the negated Studentized statistic `-T_n`. -/
@[expose] def studentizedSummand (n : ℕ) (x y : ℝ) : ℝ :=
  -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * y - (x / (2 * Real.sqrt (n : ℝ))) * (y ^ 2 - 1)

/-- Functional form of `ProbabilityTheory.studentizedSummand`. -/
theorem studentizedSummand_def (n : ℕ) (x : ℝ) : studentizedSummand n x = fun y ↦
    -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * y - (x / (2 * Real.sqrt (n : ℝ))) * (y ^ 2 - 1) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.studentizedSummand`. -/
@[simp, grind =] theorem studentizedSummand_apply (n : ℕ) (x y : ℝ) : studentizedSummand n x y =
    -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * y - (x / (2 * Real.sqrt (n : ℝ))) * (y ^ 2 - 1) := rfl

/-- Normalized linear Studentized block sum `(√n)⁻¹ * ∑ i ∈ s, studentizedSummand n x (Y i ω)`. -/
@[expose] def studentizedLinearSum {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (s : Finset ℕ)
    (ω : Ω) : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ s, studentizedSummand n x (Y i ω)

/-- Functional form of `ProbabilityTheory.studentizedLinearSum`. -/
theorem studentizedLinearSum_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (s : Finset ℕ) :
    studentizedLinearSum Y n x s = fun ω ↦
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ s, studentizedSummand n x (Y i ω) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.studentizedLinearSum`. -/
@[simp, grind =] theorem studentizedLinearSum_apply {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ)
    (s : Finset ℕ) (ω : Ω) : studentizedLinearSum Y n x s ω =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ s, studentizedSummand n x (Y i ω) := rfl

/-- Normalized centered-quadratic block sum `(√n)⁻¹ * ∑ i ∈ s, (Y i ω ^ 2 - 1)`. -/
@[expose] def studentizedQuadCenteredSum {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (s : Finset ℕ)
    (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ s, (Y i ω ^ 2 - 1)

/-- Functional form of `ProbabilityTheory.studentizedQuadCenteredSum`. -/
theorem studentizedQuadCenteredSum_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (s : Finset ℕ) :
    studentizedQuadCenteredSum Y n s = fun ω ↦
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ s, (Y i ω ^ 2 - 1) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.studentizedQuadCenteredSum`. -/
@[simp, grind =] theorem studentizedQuadCenteredSum_apply {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ)
    (s : Finset ℕ) (ω : Ω) : studentizedQuadCenteredSum Y n s ω =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ s, (Y i ω ^ 2 - 1) := rfl
end StudentizedSums

/-! ### 3. Fourth-Moment Independent Bound and Characteristic Splitting -/
section MomentsAndSplitting

private lemma indepFun_sum_notMem {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} {t : Finset ι} {a : ι} (hind : iIndepFun Z P)
    (hZ : ∀ i ∈ t, AEMeasurable (Z i) P) (hZa : AEMeasurable (Z a) P) (hat : a ∉ t) :
    IndepFun (fun ω ↦ ∑ i ∈ t, Z i ω) (Z a) P := by
  classical
  let Z' : ι → Ω → ℝ := fun i ↦ if i ∈ insert a t then Z i else 0
  have hZm i : AEMeasurable (Z' i) P := by
    dsimp [Z']; split_ifs with hi
    · rcases Finset.mem_insert.mp hi with rfl | ht; exacts [hZa, hZ i ht]
    · exact aemeasurable_const
  have hind' : iIndepFun Z' P := (hind.comp (fun i ↦ if i ∈ insert a t then id else fun _ ↦ 0)
    fun i ↦ by split_ifs <;> fun_prop).congr fun i ↦ ae_of_all _ fun _ ↦ by
      dsimp [Z']; split_ifs <;> rfl
  refine ((hind'.indepFun_finset₀ t {a} (Finset.disjoint_singleton_right.mpr hat) hZm).comp
    (φ := fun f : t → ℝ ↦ ∑ i : t, f i)
    (ψ := fun f : ({a} : Finset ι) → ℝ ↦ f ⟨a, by simp⟩)
    (by fun_prop) (measurable_pi_apply _)).congr (ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun _ ↦ by simp [Z'])
  dsimp [Z']; rw [← Finset.sum_coe_sort t (fun i ↦ Z i ω)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.mem_insert_of_mem i.2]

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m k : ℕ} (hX : MemLp X m P) (hk : k ≤ m) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  exact ((hX.mono_exponent (by exact_mod_cast hk)).integrable_norm_pow hk0).mono'
    (hX.aestronglyMeasurable.pow k) (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])

private lemma integrable_one_add_abs_pow8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 8 P) :
    Integrable (fun ω ↦ 1 + |X ω| ^ 8) P ∧ ∫ ω, 1 + |X ω| ^ 8 ∂P = 1 + ∫ ω, |X ω| ^ 8 ∂P := by
  have h8 : Integrable (fun ω ↦ |X ω| ^ 8) P := (hX.integrable_norm_pow (by norm_num)).congr
    (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])
  exact ⟨(integrable_const 1).add h8,
    by rw [integral_add (integrable_const 1) h8, integral_const, probReal_univ, one_smul]⟩

private lemma memLp_sq_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 4 P) : MemLp (fun ω ↦ X ω ^ 2 - 1) 2 P :=
  (memLp_two_iff_integrable_sq ((hX.aestronglyMeasurable.pow 2).sub
    aestronglyMeasurable_const)).mpr ((((integrable_pow_of_memLp hX le_rfl).sub
    ((integrable_pow_of_memLp hX (k := 2) (by norm_num)).const_mul 2)).add
    (integrable_const 1)).congr (ae_of_all _ fun _ ↦ by dsimp; ring))

private lemma integrable_mul_pow4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 4 P) (hY : MemLp Y 4 P)
    {j k : ℕ} (hjk : j + k = 4) : Integrable (fun ω ↦ X ω ^ j * Y ω ^ k) P := by
  refine ((integrable_pow_of_memLp hX le_rfl).norm.add (integrable_pow_of_memLp hY le_rfl).norm
    ).mono' ((hX.aestronglyMeasurable.pow j).mul (hY.aestronglyMeasurable.pow k))
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow]
  rcases le_total |X ω| |Y ω| with h | h
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h j) (by positivity)).trans
      (by rw [← pow_add, hjk]; linarith only [pow_nonneg (abs_nonneg (X ω)) 4])
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h k) (by positivity)).trans
      (by rw [← pow_add, hjk]; linarith only [pow_nonneg (abs_nonneg (Y ω)) 4])

private lemma memLp_sum_fin {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
      _root_.funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_sq_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ι → Ω → ℝ} (s : Finset ι) (hind : iIndepFun Z P)
    (hZ : ∀ i ∈ s, MemLp (Z i) 4 P) (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, Z i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂P := by
  classical
  revert hZ hmean
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert a t hat ih =>
    intro hZ hmean
    have ha := hZ a (Finset.mem_insert_self a t); have hma := hmean a (Finset.mem_insert_self a t)
    have hZt i (hi : i ∈ t) := hZ i (Finset.mem_insert_of_mem hi)
    have hmt i (hi : i ∈ t) := hmean i (Finset.mem_insert_of_mem hi)
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ t, Z i ω; have hS4 := memLp_sum_fin t hZt
    have hcross : ∫ ω, S ω * Z a ω ∂P = 0 := by
      have hi := (indepFun_sum_notMem hind (fun i hi ↦ (hZt i hi).aemeasurable) ha.aemeasurable
        hat).integral_mul_eq_mul_integral hS4.aestronglyMeasurable ha.aestronglyMeasurable
      change ∫ ω, S ω * Z a ω ∂P = _ at hi; rw [hi, hma, mul_zero]
    have h1 := integrable_pow_of_memLp hS4 (k := 2) (by norm_num)
    have h3 := integrable_pow_of_memLp ha (k := 2) (by norm_num)
    have h2 := ((hS4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul (q := 2)
      (ha.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).const_mul 2
    have ha1 := integral_add h1 (h2.add h3)
    have ha2 := integral_add h2 h3
    dsimp only [Pi.add_apply, Pi.mul_apply, S] at ha1 ha2
    rw [show ∫ ω, (∑ i ∈ insert a t, Z i ω) ^ 2 ∂P = ∫ ω, (∑ i ∈ t, Z i ω) ^ 2 +
        (2 * ((∑ i ∈ t, Z i ω) * Z a ω) + Z a ω ^ 2) ∂P from integral_congr_ae (ae_of_all _ fun _ ↦
        by dsimp only; rw [Finset.sum_insert hat]; ring),
      ha1, ha2, integral_const_mul, hcross, ih hZt hmt, Finset.sum_insert hat]; ring

/-- **Fourth-moment bound for independent centered sums**. -/
theorem integral_sum_pow_four_le_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ} (s : Finset ι)
    (hind : iIndepFun Z P) (hZ : ∀ i ∈ s, MemLp (Z i) 4 P)
    (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂P ≤
      ∑ i ∈ s, (∫ ω, Z i ω ^ 4 ∂P) + 3 * (∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂P) ^ 2 := by
  classical
  revert hZ hmean
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert a t hat ih =>
    intro hZ hmean
    have ha := hZ a (Finset.mem_insert_self a t); have hma := hmean a (Finset.mem_insert_self a t)
    have hZt i (hi : i ∈ t) := hZ i (Finset.mem_insert_of_mem hi)
    have hmt i (hi : i ∈ t) := hmean i (Finset.mem_insert_of_mem hi)
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ t, Z i ω; have hS4 := memLp_sum_fin t hZt
    have hSm : ∫ ω, S ω ∂P = 0 := by
      rw [integral_finsetSum t fun i hi ↦ (integrable_pow_of_memLp (hZt i hi)
        (k := 1) (by norm_num)).congr (ae_of_all _ fun _ ↦ pow_one _)]
      exact Finset.sum_eq_zero fun i hi ↦ hmt i hi
    have hp {p q : ℕ} : ∫ ω, S ω ^ p * Z a ω ^ q ∂P = (∫ ω, S ω ^ p ∂P) * ∫ ω, Z a ω ^ q ∂P :=
      ((indepFun_sum_notMem hind (fun i hi ↦ (hZt i hi).aemeasurable) ha.aemeasurable hat).comp
        (φ := fun x : ℝ ↦ x ^ p) (ψ := fun x : ℝ ↦ x ^ q) (by fun_prop) (by fun_prop)
        ).integral_mul_eq_mul_integral (hS4.aestronglyMeasurable.pow p)
        (ha.aestronglyMeasurable.pow q)
    have hi0 := integrable_pow_of_memLp hS4 le_rfl; have hi4 := integrable_pow_of_memLp ha le_rfl
    have h1 := (integrable_mul_pow4 hS4 ha (by omega : 3 + 1 = 4)).const_mul 4
    have h2 := (integrable_mul_pow4 hS4 ha (by omega : 2 + 2 = 4)).const_mul 6
    have h3 := (integrable_mul_pow4 hS4 ha (by omega : 1 + 3 = 4)).const_mul 4
    have ha0 := integral_add hi0 (h1.add (h2.add (h3.add hi4)))
    have ha1 := integral_add h1 (h2.add (h3.add hi4))
    have ha2 := integral_add h2 (h3.add hi4)
    have ha3 := integral_add h3 hi4
    dsimp only [Pi.add_apply] at ha0 ha1 ha2 ha3
    rw [show ∫ ω, (∑ i ∈ insert a t, Z i ω) ^ 4 ∂P = ∫ ω, S ω ^ 4 + (4 * (S ω ^ 3 * Z a ω ^ 1) +
        (6 * (S ω ^ 2 * Z a ω ^ 2) + (4 * (S ω ^ 1 * Z a ω ^ 3) + Z a ω ^ 4))) ∂P from
        integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [S]; rw [Finset.sum_insert hat]; ring),
      ha0, ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
      (by simpa using (hp (p := 3) (q := 1)).trans (by simp [hma]) :
        ∫ ω, S ω ^ 3 * Z a ω ^ 1 ∂P = 0),
      (hp (p := 2) (q := 2)).trans (by rw [integral_sum_sq_indep t hind hZt hmt]),
      (by simpa using (hp (p := 1) (q := 3)).trans (by simp [hSm]) :
        ∫ ω, S ω ^ 1 * Z a ω ^ 3 ∂P = 0), Finset.sum_insert hat, Finset.sum_insert hat]
    linarith only [ih hZt hmt, sq_nonneg (∫ ω, Z a ω ^ 2 ∂P)]

private lemma integral_prod_sdiff_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (s t : Finset ℕ) (ht : t ⊆ s)
    (w g : ℝ → ℂ) (hw : Measurable w) (hg : Measurable g) :
    ∫ ω, (∏ k ∈ t, g (Y k ω)) * ∏ k ∈ s \ t, w (Y k ω) ∂P =
      (∫ ω, g (Y 0 ω) ∂P) ^ t.card * (∫ ω, w (Y 0 ω) ∂P) ^ (s.card - t.card) := by
  let f : ℕ → ℝ → ℂ := fun k y ↦ if k ∈ t then g y else w y
  have hfm k : Measurable (f k) := by dsimp [f]; split_ifs <;> assumption
  let f' : ℕ → ℝ → ℂ := fun k y ↦ if k ∈ s then f k y else 1
  have hf'm k : Measurable (f' k) := by dsimp [f']; split_ifs <;> [exact hfm k; fun_prop]
  have hp : ∫ ω, ∏ k ∈ s, f k (Y k ω) ∂P = ∏ k ∈ s, ∫ ω, f k (Y 0 ω) ∂P := by
    rw [show (fun ω ↦ ∏ k ∈ s, f k (Y k ω)) = fun ω ↦ ∏ k : s, f' k.1 (Y k.1 ω) from
        _root_.funext fun ω ↦ (Finset.prod_coe_sort s fun k ↦ f k (Y k ω)).symm.trans
          (Finset.prod_congr rfl fun k _ ↦ by simp [f', k.2]),
      (hind.precomp Subtype.val_injective).integral_fun_prod_comp
        (fun i : s ↦ (hident i.1).aemeasurable_fst) (fun i ↦ (hf'm i.1).aestronglyMeasurable),
      ← Finset.prod_coe_sort s (fun k ↦ ∫ ω, f k (Y 0 ω) ∂P)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hid := ((hident i.1).comp (hf'm i.1)).integral_eq
    change ∫ ω, f' i.1 (Y i.1 ω) ∂P = ∫ ω, f' i.1 (Y 0 ω) ∂P at hid; rw [hid]; simp [f', i.2]
  have hfun : (fun ω ↦ (∏ k ∈ t, g (Y k ω)) * ∏ k ∈ s \ t, w (Y k ω)) =
      fun ω ↦ ∏ k ∈ s, f k (Y k ω) := _root_.funext fun ω ↦ by
    rw [mul_comm, ← Finset.prod_sdiff ht]
    refine congr_arg₂ (· * ·)
      (Finset.prod_congr rfl fun k hk ↦ by simp [f, (Finset.mem_sdiff.mp hk).2])
      (Finset.prod_congr rfl fun k hk ↦ by simp [f, hk])
  rw [hfun, hp, ← Finset.prod_sdiff ht, mul_comm,
    show ∏ k ∈ t, ∫ ω, f k (Y 0 ω) ∂P = (∫ ω, g (Y 0 ω) ∂P) ^ t.card by
      rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun k hk ↦ by simp [f, hk],
    show ∏ k ∈ s \ t, ∫ ω, f k (Y 0 ω) ∂P = (∫ ω, w (Y 0 ω) ∂P) ^ (s.card - t.card) by
      rw [← Finset.card_sdiff_of_subset ht, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun k hk ↦ by simp [f, (Finset.mem_sdiff.mp hk).2]]

private lemma cexp_studentizedLinearSum_eq_prod {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ)
    (x t : ℝ) (s : Finset ℕ) (ω : Ω) :
    Complex.exp (Complex.I * (t : ℂ) * (studentizedLinearSum Y n x s ω : ℂ)) =
      ∏ k ∈ s, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (studentizedSummand n x (Y k ω) : ℂ)) := by
  rw [studentizedLinearSum_apply, Complex.ofReal_mul, Complex.ofReal_sum, ← mul_assoc,
    show Complex.I * (t : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * ∑ i ∈ s,
      (studentizedSummand n x (Y i ω) : ℂ) = ∑ i ∈ s, Complex.I *
      ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (studentizedSummand n x (Y i ω) : ℂ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [div_eq_mul_inv]; push_cast; ring, Complex.exp_sum]

private lemma cexp_norm_one (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Measurability of `ProbabilityTheory.studentizedLinearSum` on `Finset.range n`. -/
theorem aestronglyMeasurable_studentizedLinearSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P)
    (n : ℕ) (x : ℝ) : AEStronglyMeasurable (studentizedLinearSum Y n x (Finset.range n)) P := by
  have hm : Continuous (studentizedSummand n x) := by simp_rw [studentizedSummand_def]; fun_prop
  rw [studentizedLinearSum_def]; exact (Finset.aestronglyMeasurable_fun_sum (Finset.range n)
    fun i _ ↦ (hm.measurable.comp_aemeasurable
      (hident i).aemeasurable_fst).aestronglyMeasurable).const_mul _

/-- Factorization of the characteristic function of `ProbabilityTheory.studentizedLinearSum`
for i.i.d. observations. -/
theorem integral_cexp_studentizedLinear_eq_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (n : ℕ) (x t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        (studentizedLinearSum Y n x (Finset.range n) ω : ℂ)) ∂P =
      (∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (studentizedSummand n x (Y 0 ω) : ℂ)) ∂P) ^ n := by
  let w : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
    (studentizedSummand n x y : ℂ))
  have hm : Measurable w := by simp_rw [w, studentizedSummand_apply]; fun_prop
  have h := integral_prod_sdiff_iid hind hident (Finset.range n) ∅ (Finset.empty_subset _) w 1 hm
    measurable_const
  simp_rw [cexp_studentizedLinearSum_eq_prod]; simpa [w] using h

/-- **Exact quadratic characteristic splitting identity for i.i.d. Studentized sums**. -/
theorem integral_cexp_sum_mul_sum_sq_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hY4 : MemLp (Y 0) 4 P)
    {n : ℕ} (hn : 2 ≤ n) (x t : ℝ) :
    let u : ℝ := t / Real.sqrt (n : ℝ)
    let φ : ℂ := ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x (Y 0 ω) : ℂ)) ∂P
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
          (studentizedLinearSum Y n x (Finset.range n) ω : ℂ)) *
        ((studentizedQuadCenteredSum Y n (Finset.range n) ω : ℝ) : ℂ) ^ 2 ∂P =
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x (Y 0 ω) : ℂ)) *
        ((Y 0 ω ^ 2 - 1 : ℝ) : ℂ) ^ 2 ∂P) * φ ^ (n - 1) +
      (((n - 1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) *
        (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x (Y 0 ω) : ℂ)) *
          ((Y 0 ω ^ 2 - 1 : ℝ) : ℂ) ∂P) ^ 2 * φ ^ (n - 2) := by
  intro u φ; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let s := Finset.range n
  let w : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (u : ℂ) * (studentizedSummand n x y : ℂ))
  let z : ℝ → ℂ := fun y ↦ ((y ^ 2 - 1 : ℝ) : ℂ)
  have hw_m : Measurable w := by simp_rw [w, studentizedSummand_apply]; fun_prop
  have hz_m : Measurable z := by dsimp [z]; fun_prop
  have hm {f : ℝ → ℂ} (hf : Measurable f) k : AEStronglyMeasurable (fun ω ↦ f (Y k ω)) P :=
    (hf.comp_aemeasurable (hident k).aemeasurable_fst).aestronglyMeasurable
  have hit i j : Integrable (fun ω ↦ (∏ k ∈ s, w (Y k ω)) * (z (Y i ω) * z (Y j ω))) P :=
    ((memLp_sq_sub_one ((hident i).memLp_iff.mpr hY4)).integrable_mul
      (memLp_sq_sub_one ((hident j).memLp_iff.mpr hY4))).norm.mono'
      ((Finset.aestronglyMeasurable_fun_prod s fun k _ ↦ hm hw_m k).mul
        ((hm hz_m i).mul (hm hz_m j))) (ae_of_all _ fun ω ↦ by
      have hwn (y : ℝ) : ‖w y‖ = 1 := by
        dsimp [w]; rw [mul_assoc, ← Complex.ofReal_mul]; exact cexp_norm_one _
      dsimp [z]; rw [norm_mul, norm_prod, Finset.prod_eq_one (fun k _ ↦ hwn _), one_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
  have hpt : (fun ω ↦ Complex.exp (Complex.I * (t : ℂ) * (studentizedLinearSum Y n x s ω : ℂ)) *
      ((studentizedQuadCenteredSum Y n s ω : ℝ) : ℂ) ^ 2) = fun ω ↦ (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i ∈ s, ∑ j ∈ s, (∏ k ∈ s, w (Y k ω)) * (z (Y i ω) * z (Y j ω)) := by
    ext ω; rw [studentizedQuadCenteredSum_apply, Complex.ofReal_mul, mul_pow,
      show (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 = (((n : ℝ)⁻¹ : ℝ) : ℂ) by exact_mod_cast
        (by rw [inv_pow, Real.sq_sqrt hn_pos.le] : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹),
      cexp_studentizedLinearSum_eq_prod, Complex.ofReal_sum, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w, z, u]; rw [Complex.ofReal_div, div_eq_mul_inv]; push_cast; ring
  rw [hpt, integral_const_mul, integral_finsetSum s fun i _ ↦ integrable_finsetSum s fun j _ ↦
      hit i j, Finset.sum_congr rfl fun i _ ↦ integral_finsetSum s fun j _ ↦ hit i j]
  have hdiag i (hi : i ∈ s) : ∫ ω, (∏ k ∈ s, w (Y k ω)) * (z (Y i ω) * z (Y i ω)) ∂P =
      (∫ ω, w (Y 0 ω) * z (Y 0 ω) ^ 2 ∂P) * φ ^ (n - 1) := by
    rw [show (fun ω ↦ (∏ k ∈ s, w (Y k ω)) * (z (Y i ω) * z (Y i ω))) = fun ω ↦
      (w (Y i ω) * z (Y i ω) ^ 2) * ∏ k ∈ s \ {i}, w (Y k ω) from _root_.funext fun ω ↦ by
        rw [Finset.sdiff_singleton_eq_erase,
          ← Finset.mul_prod_erase s (fun k ↦ w (Y k ω)) hi]; ring]
    simpa [φ, w, z, s] using integral_prod_sdiff_iid hind hident s {i}
      (Finset.singleton_subset_iff.mpr hi) w (fun y ↦ w y * z y ^ 2) hw_m (by fun_prop)
  have hoff i (hi : i ∈ s) j (hj : j ∈ s.erase i) :
      ∫ ω, (∏ k ∈ s, w (Y k ω)) * (z (Y i ω) * z (Y j ω)) ∂P =
        (∫ ω, w (Y 0 ω) * z (Y 0 ω) ∂P) ^ 2 * φ ^ (n - 2) := by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [show (fun ω ↦ (∏ k ∈ s, w (Y k ω)) * (z (Y i ω) * z (Y j ω))) = fun ω ↦
      (w (Y i ω) * z (Y i ω)) * (w (Y j ω) * z (Y j ω)) * ∏ k ∈ s \ {i, j}, w (Y k ω) from
      _root_.funext fun ω ↦ by rw [show s \ {i, j} = (s.erase i).erase j by ext k; simp; tauto,
        ← Finset.mul_prod_erase s (fun k ↦ w (Y k ω)) hi,
        ← Finset.mul_prod_erase (s.erase i) (fun k ↦ w (Y k ω)) hj]; ring]
    have h := integral_prod_sdiff_iid hind hident s {i, j} (Finset.insert_subset hi
      (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hj)))
      w (fun y ↦ w y * z y) hw_m (by fun_prop)
    simp only [Finset.prod_pair hij, Finset.card_pair hij, Finset.card_range, s] at h
    simpa [φ, w, z] using h
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.add_sum_erase s _ hi, hdiag i hi,
      Finset.sum_congr rfl fun j hj ↦ hoff i hi j hj, Finset.sum_const,
      Finset.card_erase_of_mem hi, Finset.card_range, nsmul_eq_mul],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast [w, z]; field_simp [hn_c]

end MomentsAndSplitting

/-! ### 4. Single-Step Polynomial and Characteristic Approximations -/
section StepApprox

/-- Remainder polynomial `r_n(γ, κ, x, t)` in the Studentized log-characteristic expansion. -/
@[expose] def edgeworthRemainderPoly (n : ℕ) (γ κ x t : ℝ) : ℂ :=
  let s : ℂ := Complex.I * (t : ℂ)
  ((s ^ 2 / 2) * ((x * γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) +
      (s ^ 3 / 6) * ((-γ / Real.sqrt (n : ℝ) : ℝ) : ℂ)) +
    ((s ^ 2 / 2) * (((x ^ 2 + (κ + 2) * x ^ 2 / 4) / (n : ℝ) : ℝ) : ℂ) +
      (s ^ 3 / 6) * ((-(3 / 2 : ℝ) * (κ + 2) * x / (n : ℝ) : ℝ) : ℂ) +
      (s ^ 4 / 24) * ((κ / (n : ℝ) : ℝ) : ℂ))

/-- Functional form of `ProbabilityTheory.edgeworthRemainderPoly`. -/
theorem edgeworthRemainderPoly_def (n : ℕ) (γ κ x : ℝ) :
    edgeworthRemainderPoly n γ κ x = fun t : ℝ ↦
      let s : ℂ := Complex.I * (t : ℂ)
      ((s ^ 2 / 2) * ((x * γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) +
          (s ^ 3 / 6) * ((-γ / Real.sqrt (n : ℝ) : ℝ) : ℂ)) +
        ((s ^ 2 / 2) * (((x ^ 2 + (κ + 2) * x ^ 2 / 4) / (n : ℝ) : ℝ) : ℂ) +
          (s ^ 3 / 6) * ((-(3 / 2 : ℝ) * (κ + 2) * x / (n : ℝ) : ℝ) : ℂ) +
          (s ^ 4 / 24) * ((κ / (n : ℝ) : ℝ) : ℂ)) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.edgeworthRemainderPoly`. -/
@[simp, grind =] theorem edgeworthRemainderPoly_apply (n : ℕ) (γ κ x t : ℝ) :
    edgeworthRemainderPoly n γ κ x t =
      let s : ℂ := Complex.I * (t : ℂ)
      ((s ^ 2 / 2) * ((x * γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) +
          (s ^ 3 / 6) * ((-γ / Real.sqrt (n : ℝ) : ℝ) : ℂ)) +
        ((s ^ 2 / 2) * (((x ^ 2 + (κ + 2) * x ^ 2 / 4) / (n : ℝ) : ℝ) : ℂ) +
          (s ^ 3 / 6) * ((-(3 / 2 : ℝ) * (κ + 2) * x / (n : ℝ) : ℝ) : ℂ) +
          (s ^ 4 / 24) * ((κ / (n : ℝ) : ℝ) : ℂ)) := rfl

/-- Total log-characteristic polynomial `-t ^ 2 / 2 + edgeworthRemainderPoly n γ κ x t`. -/
@[expose] def edgeworthLogQuad (n : ℕ) (γ κ x t : ℝ) : ℂ :=
  -((t : ℂ) ^ 2 / 2) + edgeworthRemainderPoly n γ κ x t

/-- Functional form of `ProbabilityTheory.edgeworthLogQuad`. -/
theorem edgeworthLogQuad_def (n : ℕ) (γ κ x : ℝ) : edgeworthLogQuad n γ κ x = fun t : ℝ ↦
    -((t : ℂ) ^ 2 / 2) + edgeworthRemainderPoly n γ κ x t := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.edgeworthLogQuad`. -/
@[simp, grind =] theorem edgeworthLogQuad_apply (n : ℕ) (γ κ x t : ℝ) :
    edgeworthLogQuad n γ κ x t = -((t : ℂ) ^ 2 / 2) + edgeworthRemainderPoly n γ κ x t := rfl

private def edgeworthRemHalf (n : ℕ) (γ x t : ℝ) : ℂ :=
  let s : ℂ := Complex.I * (t : ℂ)
  (s ^ 2 / 2) * ((x * γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) +
    (s ^ 3 / 6) * ((-γ / Real.sqrt (n : ℝ) : ℝ) : ℂ)

private def edgeworthRemFull (n : ℕ) (κ x t : ℝ) : ℂ :=
  let s : ℂ := Complex.I * (t : ℂ)
  (s ^ 2 / 2) * (((x ^ 2 + (κ + 2) * x ^ 2 / 4) / (n : ℝ) : ℝ) : ℂ) +
    (s ^ 3 / 6) * ((-(3 / 2 : ℝ) * (κ + 2) * x / (n : ℝ) : ℝ) : ℂ) +
    (s ^ 4 / 24) * ((κ / (n : ℝ) : ℝ) : ℂ)

private lemma edgeworthRemainderPoly_eq_parts (n : ℕ) (γ κ x t : ℝ) :
    edgeworthRemainderPoly n γ κ x t =
      edgeworthRemHalf n γ x t + edgeworthRemFull n κ x t := rfl

private lemma sqrt_inv_facts {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) ∧ 0 < Real.sqrt (n : ℝ) ∧ Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) ∧
      0 ≤ (Real.sqrt (n : ℝ))⁻¹ ∧ (Real.sqrt (n : ℝ))⁻¹ ≤ 1 ∧
      (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ⟨hn_pos, Real.sqrt_pos.mpr hn_pos, Real.sq_sqrt hn_pos.le, by positivity,
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn)),
    by rw [inv_pow, Real.sq_sqrt hn_pos.le]⟩

private lemma rpow_neg_half_mul_eq (n : ℕ) (p : ℝ) (k : ℕ) (hk : 2 * (-p) = k) :
    (n : ℝ) ^ p = (Real.sqrt (n : ℝ))⁻¹ ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; linarith only [hk]

private lemma abs_pow_le_pair {x : ℝ} {k a b : ℕ} (ha : a ≤ k) (hb : k ≤ b) :
    |x| ^ k ≤ |x| ^ a + |x| ^ b := by
  rcases le_or_gt |x| 1 with h | h
  · linarith only [pow_le_pow_of_le_one (abs_nonneg x) h ha, pow_nonneg (abs_nonneg x) b]
  · linarith only [pow_le_pow_right₀ h.le hb, pow_nonneg (abs_nonneg x) a]

private lemma mul_M_eps_le {M ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p₁ p₂ k₁ k₂ : ℕ) (hp : p₁ ≤ p₂) (hk : k₂ ≤ k₁) : M ^ p₁ * ε ^ k₁ ≤ M ^ p₂ * ε ^ k₂ :=
  mul_le_mul (pow_le_pow_right₀ hM hp) (pow_le_pow_of_le_one hε0 hε1 hk)
    (by positivity) (by positivity)

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith only [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_s_pow_div_mul (t : ℝ) (k : ℕ) (d c : ℝ) :
    ‖(Complex.I * (t : ℂ)) ^ k / (d : ℂ) * (c : ℂ)‖ = |t| ^ k * |c / d| := by
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Complex.ofReal_div, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

private lemma norm_s_pow_mul_le (t : ℝ) (k a b : ℕ) (ha : a ≤ k) (hb : k ≤ b)
    {d c : ℝ} (hc : |d| ≤ c) :
    ‖(Complex.I * (t : ℂ)) ^ k * (d : ℂ)‖ ≤ c * (|t| ^ a + |t| ^ b) := by
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (abs_pow_le_pair ha hb) hc (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma norm_cexp_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 3 * ‖z‖ ^ 3 := by
  have hb := (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr hz).trans Real.exp_one_lt_three.le) (by positivity))
  have hs : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [hs, mul_comm] at hb

private lemma one_add_abs_pow8_le (y : ℝ) : (1 + |y|) ^ 8 ≤ 128 * (1 + |y| ^ 8) := by
  have hsq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h1 := pow_le_pow_left₀ (by positivity) (hsq 1 |y|) 4
  have h2 := pow_le_pow_left₀ (by positivity) (hsq 1 (|y| ^ 2)) 2; have h3 := hsq 1 (|y| ^ 4)
  linarith [show (1 + |y|) ^ 8 = ((1 + |y|) ^ 2) ^ 4 by ring,
    show (2 * (1 ^ 2 + |y| ^ 2)) ^ 4 = 16 * ((1 + |y| ^ 2) ^ 2) ^ 2 by ring,
    show (2 * (1 ^ 2 + (|y| ^ 2) ^ 2)) ^ 2 = 4 * (1 + |y| ^ 4) ^ 2 by ring,
    show (1 : ℝ) ^ 2 + (|y| ^ 4) ^ 2 = 1 + |y| ^ 8 by ring]

private lemma abs_M_bounds {R γ κ x : ℝ} (hR : 0 < R) (hx : x ∈ Set.Icc 0 R) :
    let M := |γ| + |κ| + R + 1
    1 ≤ M ∧ |x| ≤ M ∧ |γ| ≤ M ∧ |κ| ≤ M ∧ |κ + 2| ≤ 2 * M ∧ |κ + 3| ≤ 4 * M := by
  intro M; have hM : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg γ, abs_nonneg κ, hR]
  have hxM : |x| ≤ M := by
    rw [abs_of_nonneg hx.1]; dsimp [M]; linarith [hx.2, abs_nonneg γ, abs_nonneg κ]
  have hκ1 : |κ| + 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg γ, hR]
  refine ⟨hM, hxM, by dsimp [M]; linarith only [abs_nonneg κ, hR], by linarith only [hκ1],
    (abs_add_le κ 2).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hM, hκ1]),
    (abs_add_le κ 3).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hM, hκ1])⟩

private lemma norm_cexp_I_mul_add_sub_taylor_le (y z : ℝ) :
    ‖Complex.exp (Complex.I * ((y + z : ℝ) : ℂ)) -
      (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
        (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24) *
      (1 + Complex.I * (z : ℂ) + (Complex.I * (z : ℂ)) ^ 2 / 2)‖ ≤
      |y| ^ 5 / 120 + |z| ^ 3 / 6 +
        4 * (|y| + |y| ^ 2 / 2 + |y| ^ 3 / 6 + |y| ^ 4 / 24) * |z| ^ 2 := by
  let py : ℂ := 1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
    (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24
  let pz : ℂ := 1 + Complex.I * (z : ℂ) + (Complex.I * (z : ℂ)) ^ 2 / 2
  let ry := Complex.exp (Complex.I * (y : ℂ)) - py; let rz := Complex.exp (Complex.I * (z : ℂ)) - pz
  have hry : ‖ry‖ ≤ |y| ^ 5 / 120 := by simpa [Finset.sum_range_succ, Nat.factorial, py, ry] using
    (norm_exp_I_mul_sub_sum_range_le 4 y).trans_eq (by norm_num [Nat.factorial])
  have hrz3 : ‖rz‖ ≤ |z| ^ 3 / 6 := by simpa [Finset.sum_range_succ, Nat.factorial, pz, rz] using
    (norm_exp_I_mul_sub_sum_range_le 2 z).trans_eq (by norm_num [Nat.factorial])
  have hez : ‖Complex.exp (Complex.I * (z : ℂ))‖ = 1 := cexp_norm_one z
  have hrz2 : ‖rz‖ ≤ 4 * |z| ^ 2 := by
    rcases le_or_gt |z| 1 with hz1 | hz1
    · linarith only [hrz3, sq_nonneg |z|,
        show |z| ^ 3 ≤ |z| ^ 2 by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hz1]
    · have hpz : ‖pz‖ ≤ 1 + |z| + |z| ^ 2 / 2 := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (by simp [Real.norm_eq_abs])) (by simp [norm_pow]))
      linarith only [(norm_sub_le (Complex.exp (Complex.I * (z : ℂ))) pz).trans
        (add_le_add hez.le hpz),
        show (1 : ℝ) ≤ |z| ^ 2 by rw [sq]; exact one_le_mul_of_one_le_of_one_le hz1.le hz1.le,
        show |z| ≤ |z| ^ 2 by rw [sq]; exact le_mul_of_one_le_right (abs_nonneg z) hz1.le]
  have hpy1 : ‖py - 1‖ ≤ |y| + |y| ^ 2 / 2 + |y| ^ 3 / 6 + |y| ^ 4 / 24 := by
    rw [show py - 1 = Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24 by dsimp [py]; ring]
    exact (norm_add4_le _ _ _ _).trans (by simp [norm_pow, Real.norm_eq_abs])
  rw [show Complex.exp (Complex.I * ((y + z : ℝ) : ℂ)) - py * pz =
      ry * Complex.exp (Complex.I * (z : ℂ)) + rz + (py - 1) * rz by
    rw [show Complex.exp (Complex.I * ((y + z : ℝ) : ℂ)) = Complex.exp (Complex.I * (y : ℂ)) *
      Complex.exp (Complex.I * (z : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring]
    dsimp [ry, rz]; ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (by rw [norm_mul, hez, mul_one]; exact hry) hrz3))
    ((norm_mul_le _ _).trans ((mul_le_mul hpy1 hrz2 (norm_nonneg _) (by positivity)).trans_eq
      (by ring))))

private lemma norm_edgeworthRemParts_le {R : ℝ} (hR : 0 < R) (γ κ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) :
    let M := |γ| + |κ| + R + 1
    ‖edgeworthRemHalf n γ x t‖ ≤ M ^ 2 * (Real.sqrt (n : ℝ))⁻¹ * (|t| ^ 2 + |t| ^ 3) ∧
      ‖edgeworthRemFull n κ x t‖ ≤
        M ^ 3 * (n : ℝ)⁻¹ * (|t| ^ 2 + |t| ^ 3 + |t| ^ 4) := by
  intro M; obtain ⟨hn_pos, hrn_pos, _, _, _, _⟩ := sqrt_inv_facts hn
  obtain ⟨hM, hx_le, hγ_le, hκ_le, hk2, _⟩ := abs_M_bounds hR (γ := γ) (κ := κ) hx
  have hM12 : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
  have hM13 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have htri_h : ‖edgeworthRemHalf n γ x t‖ ≤
      |t| ^ 2 * |x * γ / Real.sqrt (n : ℝ) / 2| + |t| ^ 3 * |-γ / Real.sqrt (n : ℝ) / 6| := by
    dsimp [edgeworthRemHalf]
    have h1 := norm_s_pow_div_mul t 2 2 (x * γ / Real.sqrt (n : ℝ))
    have h2 := norm_s_pow_div_mul t 3 6 (-γ / Real.sqrt (n : ℝ))
    simp only [Complex.ofReal_ofNat] at h1 h2; rw [← h1, ← h2]; exact norm_add_le _ _
  have h1h : |x * γ / Real.sqrt (n : ℝ) / 2| ≤ M ^ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [abs_div, abs_div, abs_two, abs_of_pos hrn_pos, abs_mul, div_eq_mul_inv]
    exact (div_le_self (by positivity) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul hx_le hγ_le (abs_nonneg _) (by positivity))
        (by positivity)).trans_eq (by ring))
  have h2h : |-γ / Real.sqrt (n : ℝ) / 6| ≤ M ^ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
    have h6 : |(6 : ℝ)| = 6 := by norm_num
    rw [abs_div, abs_div, abs_neg, h6, abs_of_pos hrn_pos, div_eq_mul_inv]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (hγ_le.trans hM12) (by positivity))
  refine ⟨htri_h.trans ((add_le_add (mul_le_mul_of_nonneg_left h1h (by positivity))
    (mul_le_mul_of_nonneg_left h2h (by positivity))).trans_eq (by ring)), ?_⟩
  have htri_f : ‖edgeworthRemFull n κ x t‖ ≤
      |t| ^ 2 * |(x ^ 2 + (κ + 2) * x ^ 2 / 4) / (n : ℝ) / 2| +
      |t| ^ 3 * |-(3 / 2 : ℝ) * (κ + 2) * x / (n : ℝ) / 6| + |t| ^ 4 * |κ / (n : ℝ) / 24| := by
    dsimp [edgeworthRemFull]
    have h1 := norm_s_pow_div_mul t 2 2 ((x ^ 2 + (κ + 2) * x ^ 2 / 4) / (n : ℝ))
    have h2 := norm_s_pow_div_mul t 3 6 (-(3 / 2 : ℝ) * (κ + 2) * x / (n : ℝ))
    have h3 := norm_s_pow_div_mul t 4 24 (κ / (n : ℝ))
    simp only [Complex.ofReal_ofNat] at h1 h2 h3; rw [← h1, ← h2, ← h3]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
      (le_refl ‖(Complex.I * (t : ℂ)) ^ 4 / 24 * ((κ / (n : ℝ) : ℝ) : ℂ)‖))
  have h1f : |(x ^ 2 + (κ + 2) * x ^ 2 / 4) / (n : ℝ) / 2| ≤ M ^ 3 * (n : ℝ)⁻¹ := by
    rw [abs_div, abs_div, abs_two, abs_of_pos hn_pos, div_eq_mul_inv]
    have hnum : |x ^ 2 + (κ + 2) * x ^ 2 / 4| ≤ 2 * M ^ 3 := (abs_add_le _ _).trans (by
      have h4 : |(4 : ℝ)| = 4 := by norm_num
      rw [abs_pow, abs_div, abs_mul, abs_pow, h4]
      have hx2 : |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx_le 2
      have h := div_le_div_of_nonneg_right (mul_le_mul hk2 hx2 (by positivity) (by positivity))
        (by norm_num : (0 : ℝ) ≤ 4)
      linarith [hM23, pow_nonneg (zero_le_one.trans hM) 3])
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity))
      zero_le_two).trans_eq (by ring)
  have h2f : |-(3 / 2 : ℝ) * (κ + 2) * x / (n : ℝ) / 6| ≤ M ^ 3 * (n : ℝ)⁻¹ := by
    have h6 : |(6 : ℝ)| = 6 := by norm_num
    have h32 : |(3 / 2 : ℝ)| = 3 / 2 := by norm_num
    rw [abs_div, abs_div, h6, abs_of_pos hn_pos, abs_mul, abs_mul, abs_neg, h32]
    have hm2 := mul_le_mul_of_nonneg_right hM23 (inv_nonneg.mpr hn_pos.le)
    calc 3 / 2 * |κ + 2| * |x| / (n : ℝ) / 6
        ≤ (3 / 2 : ℝ) * (2 * M) * M / (n : ℝ) / 6 := by gcongr
      _ = M ^ 2 * (n : ℝ)⁻¹ / 2 := by ring
      _ ≤ M ^ 3 * (n : ℝ)⁻¹ := by linarith [hm2, show 0 ≤ M ^ 2 * (n : ℝ)⁻¹ by positivity]
  have h3f : |κ / (n : ℝ) / 24| ≤ M ^ 3 * (n : ℝ)⁻¹ := by
    have h24 : |(24 : ℝ)| = 24 := by norm_num
    rw [abs_div, abs_div, h24, abs_of_pos hn_pos, div_eq_mul_inv]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (hκ_le.trans hM13) (by positivity))
  exact htri_f.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1f (by positivity))
    (mul_le_mul_of_nonneg_left h2f (by positivity)))
    (mul_le_mul_of_nonneg_left h3f (by positivity))).trans_eq (by ring))

/-- Remainder polynomial norm bound
`‖edgeworthRemainderPoly n γ κ x t‖ = O(n⁻¹/² t² (1 + |t| + t²))` for `x ∈ [0, R]`. -/
theorem norm_edgeworthRemainderPoly_le {R : ℝ} (hR : 0 < R) (γ κ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) :
    ‖edgeworthRemainderPoly n γ κ x t‖ ≤
      8 * (|γ| + |κ| + R + 1) ^ 3 * (Real.sqrt (n : ℝ))⁻¹ * (t ^ 2 * (1 + |t| + |t| ^ 2)) := by
  let M := |γ| + |κ| + R + 1; let ε := (Real.sqrt (n : ℝ))⁻¹
  have hM : 1 ≤ M := (abs_M_bounds hR (γ := γ) (κ := κ) hx).1
  obtain ⟨_, _, _, hε0, hε1, hε2⟩ := sqrt_inv_facts hn
  obtain ⟨hh, hf⟩ := norm_edgeworthRemParts_le hR γ κ hn hx t
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have hε21 : ε ^ 2 ≤ ε := sq ε ▸ mul_le_of_le_one_right hε0 hε1
  have h1 : ‖edgeworthRemHalf n γ x t‖ ≤ M ^ 3 * ε * (|t| ^ 2 + |t| ^ 3 + |t| ^ 4) :=
    hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hM23 hε0)
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity))
  have h2 : ‖edgeworthRemFull n κ x t‖ ≤ M ^ 3 * ε * (|t| ^ 2 + |t| ^ 3 + |t| ^ 4) := by
    rw [hε2] at hf; exact hf.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hε21 (by positivity)) (by positivity))
  rw [edgeworthRemainderPoly_eq_parts]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by
    rw [← sq_abs t]
    calc M ^ 3 * ε * (|t| ^ 2 + |t| ^ 3 + |t| ^ 4) +
          M ^ 3 * ε * (|t| ^ 2 + |t| ^ 3 + |t| ^ 4)
        = 2 * M ^ 3 * ε * (|t| ^ 2 * (1 + |t| + |t| ^ 2)) := by ring
      _ ≤ 8 * M ^ 3 * ε * (|t| ^ 2 * (1 + |t| + |t| ^ 2)) := by gcongr; norm_num))

/-- Polynomial matching error between `1 + r + r² / 2 + s(x/(8n))((κ + 2) + s² γ²)` and
the six-term Edgeworth polynomial `1 + ∑ k ∈ Icc 1 6, c_k s^k` for `x ∈ [0, R]`. -/
theorem norm_one_add_quad_sub_edgeworthCharFun_poly_le {R : ℝ} (hR : 0 < R) (γ κ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) :
    let s : ℂ := Complex.I * (t : ℂ); let r := edgeworthRemainderPoly n γ κ x t
    let c := hallEdgeworthCoeff n γ κ x
    ‖(1 + r + r ^ 2 / 2 + s * (((x / (8 * (n : ℝ)) : ℝ) : ℂ)) *
        (((κ + 2 : ℝ) : ℂ) + s ^ 2 * ((γ : ℂ) ^ 2))) -
      (1 + ∑ k ∈ Finset.Icc 1 6, (c k : ℂ) * s ^ k)‖ ≤
      ((|γ| + |κ| + R + 1) ^ 6 * 192) * ((n : ℝ) ^ (-(3 / 2 : ℝ))) * (|t| ^ 4 + |t| ^ 8) := by
  intro s r c; obtain ⟨_, hrn_pos, hrn_sq, hε0, hε1, hε2⟩ := sqrt_inv_facts hn
  let M := |γ| + |κ| + R + 1; let ε := (Real.sqrt (n : ℝ))⁻¹
  have hM : 1 ≤ M := (abs_M_bounds hR (γ := γ) (κ := κ) hx).1
  obtain ⟨hh, hf⟩ := norm_edgeworthRemParts_le hR γ κ hn hx t
  have hdiff : (1 + r + r ^ 2 / 2 + s * (((x / (8 * (n : ℝ)) : ℝ) : ℂ)) *
        (((κ + 2 : ℝ) : ℂ) + s ^ 2 * ((γ : ℂ) ^ 2))) -
      (1 + ∑ k ∈ Finset.Icc 1 6, (c k : ℂ) * s ^ k) =
      edgeworthRemHalf n γ x t * edgeworthRemFull n κ x t +
        edgeworthRemFull n κ x t ^ 2 / 2 := by
    rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hsn_c : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
    have hrn_sq_c : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow, hrn_sq, Complex.ofReal_natCast]
    have hsub : 1 + edgeworthRemHalf n γ x t + edgeworthRemFull n κ x t +
        edgeworthRemHalf n γ x t ^ 2 / 2 + s * (((x / (8 * (n : ℝ)) : ℝ) : ℂ)) *
          (((κ + 2 : ℝ) : ℂ) + s ^ 2 * ((γ : ℂ) ^ 2)) =
        1 + ((c 1 : ℂ) * s ^ 1 + ((c 2 : ℂ) * s ^ 2 + ((c 3 : ℂ) * s ^ 3 +
          ((c 4 : ℂ) * s ^ 4 + ((c 5 : ℂ) * s ^ 5 + (c 6 : ℂ) * s ^ 6))))) := by
      dsimp [s, edgeworthRemHalf, edgeworthRemFull, c, hallEdgeworthCoeff]
      push_cast; rw [← hrn_sq_c]; field_simp [hsn_c]; ring
    rw [← hsub]; dsimp only [r]; rw [edgeworthRemainderPoly_eq_parts]; ring
  rw [hdiff]
  have ht234 : |t| ^ 2 + |t| ^ 3 + |t| ^ 4 ≤ 2 * (|t| ^ 2 + |t| ^ 4) := by
    linarith [abs_pow_le_pair (x := t) (k := 3) (a := 2) (b := 4) (by norm_num) (by norm_num)]
  have ht48 : (|t| ^ 2 + |t| ^ 3) * (|t| ^ 2 + |t| ^ 4) ≤ 4 * (|t| ^ 4 + |t| ^ 8) := by
    rw [show (|t| ^ 2 + |t| ^ 3) * (|t| ^ 2 + |t| ^ 4) =
      |t| ^ 4 + |t| ^ 5 + |t| ^ 6 + |t| ^ 7 by ring]
    linarith [abs_pow_le_pair (x := t) (k := 4) (a := 4) (b := 8) le_rfl (by norm_num),
      abs_pow_le_pair (x := t) (k := 5) (a := 4) (b := 8) (by norm_num) (by norm_num),
      abs_pow_le_pair (x := t) (k := 6) (a := 4) (b := 8) (by norm_num) (by norm_num),
      abs_pow_le_pair (x := t) (k := 7) (a := 4) (b := 8) (by norm_num) (by norm_num)]
  have ht24_sq : (|t| ^ 2 + |t| ^ 4) ^ 2 ≤ 4 * (|t| ^ 4 + |t| ^ 8) := by
    rw [show (|t| ^ 2 + |t| ^ 4) ^ 2 = |t| ^ 4 + 2 * |t| ^ 6 + |t| ^ 8 by ring]
    have h6 := abs_pow_le_pair (x := t) (k := 6) (a := 4) (b := 8) (by norm_num) (by norm_num)
    linarith [pow_nonneg (abs_nonneg t) 4, pow_nonneg (abs_nonneg t) 8]
  have hM56 : M ^ 5 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have hε43 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  have hf' : ‖edgeworthRemFull n κ x t‖ ≤ 2 * M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4) := by
    rw [hε2] at hf
    exact hf.trans ((mul_le_mul_of_nonneg_left ht234 (by positivity)).trans_eq (by ring))
  refine (norm_add_le _ _).trans ?_
  have hp1 : ‖edgeworthRemHalf n γ x t * edgeworthRemFull n κ x t‖ ≤
      8 * M ^ 6 * ε ^ 3 * (|t| ^ 4 + |t| ^ 8) :=
    (norm_mul_le _ _).trans ((mul_le_mul hh hf' (norm_nonneg _) (by positivity)).trans (by
      calc _ = 2 * M ^ 5 * ε ^ 3 * ((|t| ^ 2 + |t| ^ 3) * (|t| ^ 2 + |t| ^ 4)) := by ring
        _ ≤ 2 * M ^ 6 * ε ^ 3 * (4 * (|t| ^ 4 + |t| ^ 8)) := by gcongr
        _ = _ := by ring))
  have hp2 : ‖edgeworthRemFull n κ x t ^ 2 / 2‖ ≤ 8 * M ^ 6 * ε ^ 3 * (|t| ^ 4 + |t| ^ 8) := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    calc ‖edgeworthRemFull n κ x t‖ ^ 2 / 2
        ≤ (2 * M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4)) ^ 2 / 2 := by gcongr
      _ = 2 * M ^ 6 * ε ^ 4 * (|t| ^ 2 + |t| ^ 4) ^ 2 := by ring
      _ ≤ 2 * M ^ 6 * ε ^ 3 * (4 * (|t| ^ 4 + |t| ^ 8)) := by gcongr
      _ = _ := by ring
  refine (add_le_add hp1 hp2).trans ?_
  rw [rpow_neg_half_mul_eq n _ 3 (by norm_num)]; dsimp [ε]
  linarith [show 0 ≤ M ^ 6 * (Real.sqrt (n : ℝ))⁻¹ ^ 3 * (|t| ^ 4 + |t| ^ 8) by positivity]

private lemma abs_single_step_coeffs_le {R γ κ x : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n)
    (hx : x ∈ Set.Icc 0 R) :
    let M := |γ| + |κ| + R + 1; let ε := (Real.sqrt (n : ℝ))⁻¹
    let δ := Real.sqrt (1 + x ^ 2 / (n : ℝ)) - 1
    let α := -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * ε; let β := -x / (2 * (n : ℝ))
    |δ| ≤ M ^ 2 * ε ^ 2 ∧ |1 + δ| ≤ 2 * M ^ 2 ∧ |α| ≤ 2 * M * ε ∧ |β| ≤ M * ε ^ 2 := by
  intro M ε δ α β; obtain ⟨hn_pos, _, _, hε0, _, hε2⟩ := sqrt_inv_facts hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hM, hx_le, _, _, _, _⟩ := abs_M_bounds hR (γ := γ) (κ := κ) hx
  have hx2 : x ^ 2 ≤ M ^ 2 := by rw [← sq_abs x]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx_le
  have hδ0 : 0 ≤ δ :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
  have hδ : |δ| ≤ M ^ 2 * ε ^ 2 := by
    rw [abs_of_nonneg hδ0, ← hε2]
    have hsq : Real.sqrt (1 + x ^ 2 / (n : ℝ)) ≤ 1 + x ^ 2 / (n : ℝ) := Real.sqrt_le_iff.mpr
      ⟨by positivity, by linarith [sq_nonneg (x ^ 2 / (n : ℝ)), div_nonneg (sq_nonneg x) hn_pos.le]⟩
    exact (show δ ≤ x ^ 2 * (n : ℝ)⁻¹ by dsimp [δ]; linarith [div_eq_mul_inv (x ^ 2) (n : ℝ)]).trans
      (mul_le_mul_of_nonneg_right hx2 (inv_nonneg.mpr hn_pos.le))
  refine ⟨hδ, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith only [hδ0])]
    have hδM := (abs_of_nonneg hδ0 ▸ hδ).trans (mul_le_of_le_one_right (sq_nonneg M) (by nlinarith))
    linarith only [one_le_pow₀ (n := 2) hM, hδM]
  · rw [show α = -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * ε from rfl, abs_mul, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hε0]
    refine mul_le_mul_of_nonneg_right ?_ hε0
    have hsq : Real.sqrt (1 + x ^ 2 / (n : ℝ)) ≤ 1 + M := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hdiv := (div_le_self (sq_nonneg x) hn_ge1).trans hx2
      linarith only [hdiv, hM, sq_nonneg M]
    linarith only [hsq, hM]
  · rw [show β = -x / (2 * (n : ℝ)) from rfl, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * (n : ℝ)), div_eq_mul_inv, mul_inv, hε2]
    exact (mul_le_mul hx_le (by linarith [sq_nonneg ε] : (2 : ℝ)⁻¹ * ε ^ 2 ≤ 1 * ε ^ 2)
      (by positivity) (by positivity)).trans_eq (by ring)

private lemma norm_single_step_p1_le {R : ℝ} (hR : 0 < R) (γ κ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) :
    let rn := Real.sqrt (n : ℝ); let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ))
    let iy := Complex.I * ((t * a / rn : ℝ) : ℂ)
    let iz := Complex.I * ((-t * x / (2 * rn ^ 2) : ℝ) : ℂ)
    let core : ℂ := 1 + iy ^ 2 / 2 + (γ : ℂ) * (iy ^ 3 / 6 + iy * iz) +
      ((κ + 3 : ℝ) : ℂ) * iy ^ 4 / 24 + ((κ + 2 : ℝ) : ℂ) * (iy ^ 2 / 2 * iz + iz ^ 2 / 2)
    ‖((1 - iz + iz ^ 2 / 2) + (iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2) +
        (γ : ℂ) * (iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)) +
        ((κ + 3 : ℝ) : ℂ) * (iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) +
          (iy ^ 2 / 2) * (iz - iz ^ 2) + iz ^ 2 / 2)) - core‖ ≤
      17 * ((|γ| + |κ| + R + 1) ^ 7 * rn⁻¹ ^ 5 * (|t| ^ 2 + |t| ^ 8)) := by
  intro rn a iy iz core
  obtain ⟨hn_pos, hrn_pos, hrn_sq, hε0, hε1, _⟩ := sqrt_inv_facts hn
  let M := |γ| + |κ| + R + 1; let ε := rn⁻¹
  obtain ⟨hM, _, hγ_le, _, _, hk3⟩ := abs_M_bounds hR (γ := γ) (κ := κ) hx
  obtain ⟨_, _, hα, hβ⟩ := abs_single_step_coeffs_le hR hn hx (γ := γ) (κ := κ)
  set α := -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * ε; set β := -x / (2 * (n : ℝ))
  have hiy_eq : iy = Complex.I * (t : ℂ) * (α : ℂ) := by
    dsimp [iy, α, ε, rn, a]; push_cast; ring
  have hiz_eq : iz = Complex.I * (t : ℂ) * (β : ℂ) := by
    dsimp [iz, β, rn]; rw [hrn_sq]; push_cast; ring
  have hiy : ‖iy‖ ≤ 2 * M * ε * |t| := by
    rw [hiy_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hα (abs_nonneg t)).trans_eq (by ring)
  have hiz : ‖iz‖ ≤ M * ε ^ 2 * |t| := by
    rw [hiz_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hβ (abs_nonneg t)).trans_eq (by ring)
  let B := M ^ 7 * ε ^ 5 * (|t| ^ 2 + |t| ^ 8)
  have hm (q j k : ℕ) (c : ℂ) (C d : ℝ) (hc : ‖c‖ ≤ C * M ^ q) (hC : 0 ≤ C) (hd : 0 < d)
      (hp : q + j + k ≤ 7) (hk : 5 ≤ j + 2 * k) (hm2 : 2 ≤ j + k) (hm8 : j + k ≤ 8) :
      ‖c * iy ^ j * iz ^ k / (d : ℂ)‖ ≤ (C * 2 ^ j / d) * B := by
    have hme := mul_M_eps_le hM hε0 hε1 (q + j + k) 7 (j + 2 * k) 5 hp hk
    have ht := abs_pow_le_pair (x := t) hm2 hm8
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hd.le]
    calc ‖c‖ * ‖iy‖ ^ j * ‖iz‖ ^ k / d
        ≤ (C * M ^ q) * (2 * M * ε * |t|) ^ j * (M * ε ^ 2 * |t|) ^ k / d := by gcongr
      _ = (C * 2 ^ j / d) * (M ^ (q + j + k) * ε ^ (j + 2 * k)) * |t| ^ (j + k) := by
          simp only [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ (C * 2 ^ j / d) * (M ^ 7 * ε ^ 5) * (|t| ^ 2 + |t| ^ 8) := by gcongr
      _ = (C * 2 ^ j / d) * B := by dsimp [B]; ring
  have hk3c : ‖((κ + 3 : ℝ) : ℂ)‖ ≤ 4 * M ^ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, pow_one]; exact hk3
  have hγc : ‖(γ : ℂ)‖ ≤ 1 * M ^ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, one_mul, pow_one]; exact hγ_le
  have h1 : ‖(1 : ℂ) * iy ^ 2 * iz ^ 2 / (4 : ℂ)‖ ≤ B :=
    (hm 0 2 2 1 1 4 (by simp) zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h2 : ‖((κ + 3 : ℝ) : ℂ) * iy ^ 2 * iz ^ 2 / (2 : ℂ)‖ ≤ 8 * B :=
    (hm 1 2 2 ((κ + 3 : ℝ) : ℂ) 4 2 hk3c (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h3 : ‖(γ : ℂ) * iy ^ 3 * iz ^ 1 / (6 : ℂ)‖ ≤ (4 / 3 : ℝ) * B :=
    (hm 1 3 1 (γ : ℂ) 1 6 hγc zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h4 : ‖(γ : ℂ) * iy ^ 3 * iz ^ 2 / (12 : ℂ)‖ ≤ (2 / 3 : ℝ) * B :=
    (hm 1 3 2 (γ : ℂ) 1 12 hγc zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h5 : ‖(γ : ℂ) * iy ^ 1 * iz ^ 2 / (1 : ℂ)‖ ≤ 2 * B :=
    (hm 1 1 2 (γ : ℂ) 1 1 hγc zero_le_one one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h6 : ‖((κ + 3 : ℝ) : ℂ) * iy ^ 4 * iz ^ 1 / (24 : ℂ)‖ ≤ (8 / 3 : ℝ) * B :=
    (hm 1 4 1 ((κ + 3 : ℝ) : ℂ) 4 24 hk3c (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h7 : ‖((κ + 3 : ℝ) : ℂ) * iy ^ 4 * iz ^ 2 / (48 : ℂ)‖ ≤ (4 / 3 : ℝ) * B :=
    (hm 1 4 2 ((κ + 3 : ℝ) : ℂ) 4 48 hk3c (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  rw [show ((1 - iz + iz ^ 2 / 2) + (iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2) +
        (γ : ℂ) * (iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)) +
        ((κ + 3 : ℝ) : ℂ) * (iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) +
          (iy ^ 2 / 2) * (iz - iz ^ 2) + iz ^ 2 / 2)) - core =
      ((1 : ℂ) * iy ^ 2 * iz ^ 2 / (4 : ℂ) - ((κ + 3 : ℝ) : ℂ) * iy ^ 2 * iz ^ 2 / (2 : ℂ) -
        (γ : ℂ) * iy ^ 3 * iz ^ 1 / (6 : ℂ) + (γ : ℂ) * iy ^ 3 * iz ^ 2 / (12 : ℂ)) +
        (-(γ : ℂ) * iy ^ 1 * iz ^ 2 / (1 : ℂ) -
          ((κ + 3 : ℝ) : ℂ) * iy ^ 4 * iz ^ 1 / (24 : ℂ) +
          ((κ + 3 : ℝ) : ℂ) * iy ^ 4 * iz ^ 2 / (48 : ℂ)) by
    dsimp only [core]; push_cast; ring]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
    (((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by
      rw [show -(γ : ℂ) * iy ^ 1 * iz ^ 2 / (1 : ℂ) =
        -((γ : ℂ) * iy ^ 1 * iz ^ 2 / (1 : ℂ)) by ring, norm_neg])))).trans ?_
  dsimp only [B, M, ε] at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1, h2, h3, h4, h5, h6, h7]

private lemma single_step_core_sub_eq (γ κ x t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let rn := Real.sqrt (n : ℝ); let ε := rn⁻¹; let δ := Real.sqrt (1 + x ^ 2 / (n : ℝ)) - 1
    let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ))
    let iy := Complex.I * ((t * a / rn : ℝ) : ℂ)
    let iz := Complex.I * ((-t * x / (2 * rn ^ 2) : ℝ) : ℂ)
    let s : ℂ := Complex.I * (t : ℂ); let r := edgeworthRemainderPoly n γ κ x t
    let core : ℂ := 1 + iy ^ 2 / 2 + (γ : ℂ) * (iy ^ 3 / 6 + iy * iz) +
      ((κ + 3 : ℝ) : ℂ) * iy ^ 4 / 24 + ((κ + 2 : ℝ) : ℂ) * (iy ^ 2 / 2 * iz + iz ^ 2 / 2)
    core - (1 + s ^ 2 / (2 * (n : ℂ)) + r / (n : ℂ) + s ^ 4 / (8 * (n : ℂ) ^ 2)) =
      s ^ 2 * (((x * γ * δ * ε ^ 3 / 2 : ℝ) : ℂ)) +
      s ^ 3 * (((-γ * (δ + (1 + δ) * (x ^ 2 * ε ^ 2)) * ε ^ 3 / 6 -
        (κ + 2) * x ^ 3 * ε ^ 6 / 4 : ℝ) : ℂ)) +
      s ^ 4 * ((((κ + 3) * (2 * (x ^ 2 * ε ^ 2) + (x ^ 2 * ε ^ 2) ^ 2) * ε ^ 4 / 24 : ℝ) : ℂ)) := by
  intro rn ε δ a iy iz s r core
  obtain ⟨_, _, hrn_sq, _, _, hεn⟩ := sqrt_inv_facts hn
  let α := -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * ε; let β := -x / (2 * (n : ℝ))
  have h1s : Real.sqrt (1 + x ^ 2 / (n : ℝ)) ^ 2 = 1 + x ^ 2 * ε ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_eq_mul_inv, hεn]
  have hα_eq : α = -(1 + δ) * ε := by dsimp [α, δ]; ring
  have hα2 : α ^ 2 = (1 + x ^ 2 * ε ^ 2) * ε ^ 2 := by dsimp [α]; rw [mul_pow, neg_sq, h1s]
  have hα3 : α ^ 3 = -(1 + δ) * (1 + x ^ 2 * ε ^ 2) * ε ^ 3 := by
    rw [show α ^ 3 = α * α ^ 2 by ring, hα2, hα_eq]; ring
  have hα4 : α ^ 4 = (1 + x ^ 2 * ε ^ 2) ^ 2 * ε ^ 4 := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, hα2]; ring
  have hβ_eq : β = -(x / 2) * ε ^ 2 := by dsimp [β]; rw [div_eq_mul_inv, mul_inv, hεn]; ring
  have hiy_eq : iy = s * (α : ℂ) := by dsimp [iy, α, ε, s, a, rn]; push_cast; ring
  have hiz_eq : iz = s * (β : ℂ) := by dsimp [iz, β, s, rn]; rw [hrn_sq]; push_cast; ring
  have hsn_c : ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ = (ε : ℂ) := (Complex.ofReal_inv _).symm
  have hn_inv_c : (n : ℂ)⁻¹ = (ε : ℂ) ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, hεn, Complex.ofReal_pow]
  dsimp only [core, r]
  rw [edgeworthRemainderPoly_apply, hiy_eq, hiz_eq]
  dsimp only [s]
  rw [show (Complex.I * (t : ℂ) * (α : ℂ)) ^ 2 =
      (Complex.I * (t : ℂ)) ^ 2 * ((α ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (Complex.I * (t : ℂ) * (α : ℂ)) ^ 3 =
      (Complex.I * (t : ℂ)) ^ 3 * ((α ^ 3 : ℝ) : ℂ) by push_cast; ring,
    show (Complex.I * (t : ℂ) * (α : ℂ)) ^ 4 =
      (Complex.I * (t : ℂ)) ^ 4 * ((α ^ 4 : ℝ) : ℂ) by push_cast; ring,
    hα2, hα3, hα4, hα_eq, hβ_eq,
    show (Complex.I * (t : ℂ)) ^ 4 / (8 * (n : ℂ) ^ 2) =
      (Complex.I * (t : ℂ)) ^ 4 / 8 * (n : ℂ)⁻¹ ^ 2 by ring]
  push_cast; simp only [div_eq_mul_inv, mul_inv, hsn_c, hn_inv_c]; ring

private lemma norm_single_step_p2_le {R : ℝ} (hR : 0 < R) (γ κ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) :
    let rn := Real.sqrt (n : ℝ); let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ))
    let iy := Complex.I * ((t * a / rn : ℝ) : ℂ)
    let iz := Complex.I * ((-t * x / (2 * rn ^ 2) : ℝ) : ℂ)
    let s : ℂ := Complex.I * (t : ℂ); let r := edgeworthRemainderPoly n γ κ x t
    let core : ℂ := 1 + iy ^ 2 / 2 + (γ : ℂ) * (iy ^ 3 / 6 + iy * iz) +
      ((κ + 3 : ℝ) : ℂ) * iy ^ 4 / 24 + ((κ + 2 : ℝ) : ℂ) * (iy ^ 2 / 2 * iz + iz ^ 2 / 2)
    ‖core - (1 + s ^ 2 / (2 * (n : ℂ)) + r / (n : ℂ) + s ^ 4 / (8 * (n : ℂ) ^ 2))‖ ≤
      4 * ((|γ| + |κ| + R + 1) ^ 7 * rn⁻¹ ^ 5 * (|t| ^ 2 + |t| ^ 8)) := by
  intro rn a iy iz s r core
  obtain ⟨_, _, _, hε0, hε1, _⟩ := sqrt_inv_facts hn
  let M := |γ| + |κ| + R + 1; let ε := rn⁻¹; let δ := Real.sqrt (1 + x ^ 2 / (n : ℝ)) - 1
  obtain ⟨hM, hx_le, hγ_le, _, hk2, hk3⟩ := abs_M_bounds hR (γ := γ) (κ := κ) hx
  obtain ⟨hδ, h1d, _, _⟩ := abs_single_step_coeffs_le hR hn hx (γ := γ) (κ := κ)
  have hme {p k : ℕ} {C : ℝ} (hC : 0 ≤ C) (hp : p ≤ 7) (hk : 5 ≤ k) :
      C * M ^ p * ε ^ k ≤ C * (M ^ 7 * ε ^ 5) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_M_eps_le hM hε0 hε1 p 7 k 5 hp hk) hC
  have hd2 : |x * γ * δ * ε ^ 3 / 2| ≤ M ^ 7 * ε ^ 5 := by
    rw [abs_div, abs_two, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hε0]
    calc |x| * |γ| * |δ| * ε ^ 3 / 2 ≤ M * M * (M ^ 2 * ε ^ 2) * ε ^ 3 / 2 := by gcongr
      _ = (1 / 2 : ℝ) * M ^ 4 * ε ^ 5 := by ring
      _ ≤ 1 * M ^ 4 * ε ^ 5 := by gcongr; norm_num
      _ ≤ 1 * (M ^ 7 * ε ^ 5) := hme zero_le_one (by norm_num) le_rfl
      _ = _ := one_mul _
  have hd3 : |-γ * (δ + (1 + δ) * (x ^ 2 * ε ^ 2)) * ε ^ 3 / 6 - (κ + 2) * x ^ 3 * ε ^ 6 / 4| ≤
      2 * (M ^ 7 * ε ^ 5) := by
    have hbr : |δ + (1 + δ) * (x ^ 2 * ε ^ 2)| ≤ 3 * M ^ 4 * ε ^ 2 := (abs_add_le _ _).trans (by
      have h1 : |δ| ≤ M ^ 4 * ε ^ 2 :=
        hδ.trans (mul_M_eps_le hM hε0 hε1 2 4 2 2 (by norm_num) le_rfl)
      have h2 : |(1 + δ) * (x ^ 2 * ε ^ 2)| ≤ 2 * M ^ 4 * ε ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hε0]
        calc |1 + δ| * (|x| ^ 2 * ε ^ 2) ≤ (2 * M ^ 2) * (M ^ 2 * ε ^ 2) := by gcongr
          _ = _ := by ring
      linarith only [h1, h2])
    have ht1 : |-γ * (δ + (1 + δ) * (x ^ 2 * ε ^ 2)) * ε ^ 3 / 6| ≤ M ^ 7 * ε ^ 5 := by
      have h6 : |(6 : ℝ)| = 6 := by norm_num
      rw [abs_div, h6, abs_mul, abs_mul, abs_neg, abs_pow, abs_of_nonneg hε0]
      calc |γ| * |δ + (1 + δ) * (x ^ 2 * ε ^ 2)| * ε ^ 3 / 6
          ≤ M * (3 * M ^ 4 * ε ^ 2) * ε ^ 3 / 6 := by gcongr
        _ = (1 / 2 : ℝ) * M ^ 5 * ε ^ 5 := by ring
        _ ≤ 1 * M ^ 5 * ε ^ 5 := by gcongr; norm_num
        _ ≤ 1 * (M ^ 7 * ε ^ 5) := hme zero_le_one (by norm_num) le_rfl
        _ = _ := one_mul _
    have ht2 : |(κ + 2) * x ^ 3 * ε ^ 6 / 4| ≤ M ^ 7 * ε ^ 5 := by
      have h4 : |(4 : ℝ)| = 4 := by norm_num
      rw [abs_div, h4, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hε0]
      calc |κ + 2| * |x| ^ 3 * ε ^ 6 / 4 ≤ (2 * M) * M ^ 3 * ε ^ 6 / 4 := by gcongr
        _ = (1 / 2 : ℝ) * M ^ 4 * ε ^ 6 := by ring
        _ ≤ 1 * M ^ 4 * ε ^ 6 := by gcongr; norm_num
        _ ≤ 1 * (M ^ 7 * ε ^ 5) := hme zero_le_one (by norm_num) (by norm_num)
        _ = _ := one_mul _
    exact (abs_sub _ _).trans (by linarith only [ht1, ht2])
  have hd4 : |(κ + 3) * (2 * (x ^ 2 * ε ^ 2) + (x ^ 2 * ε ^ 2) ^ 2) * ε ^ 4 / 24| ≤
      M ^ 7 * ε ^ 5 := by
    have hbr : |2 * (x ^ 2 * ε ^ 2) + (x ^ 2 * ε ^ 2) ^ 2| ≤ 3 * M ^ 4 * ε ^ 2 :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_two, abs_pow, abs_mul, abs_pow, abs_pow, abs_of_nonneg hε0]
        have h1 : 2 * (|x| ^ 2 * ε ^ 2) ≤ 2 * M ^ 4 * ε ^ 2 := by
          have := mul_M_eps_le hM hε0 hε1 2 4 2 2 (by norm_num) le_rfl
          calc 2 * (|x| ^ 2 * ε ^ 2) ≤ 2 * (M ^ 2 * ε ^ 2) := by gcongr
            _ ≤ 2 * (M ^ 4 * ε ^ 2) := by gcongr
            _ = _ := by ring
        have h2 : (|x| ^ 2 * ε ^ 2) ^ 2 ≤ M ^ 4 * ε ^ 2 := by
          have := mul_M_eps_le hM hε0 hε1 4 4 4 2 le_rfl (by norm_num)
          calc (|x| ^ 2 * ε ^ 2) ^ 2 ≤ (M ^ 2 * ε ^ 2) ^ 2 := by gcongr
            _ = M ^ 4 * ε ^ 4 := by ring
            _ ≤ M ^ 4 * ε ^ 2 := this
        linarith only [h1, h2])
    have h24 : |(24 : ℝ)| = 24 := by norm_num
    rw [abs_div, h24, abs_mul, abs_mul, abs_pow, abs_of_nonneg hε0]
    calc |κ + 3| * |2 * (x ^ 2 * ε ^ 2) + (x ^ 2 * ε ^ 2) ^ 2| * ε ^ 4 / 24
        ≤ (4 * M) * (3 * M ^ 4 * ε ^ 2) * ε ^ 4 / 24 := by gcongr
      _ = (1 / 2 : ℝ) * M ^ 5 * ε ^ 6 := by ring
      _ ≤ 1 * M ^ 5 * ε ^ 6 := by gcongr; norm_num
      _ ≤ 1 * (M ^ 7 * ε ^ 5) := hme zero_le_one (by norm_num) (by norm_num)
      _ = _ := one_mul _
  rw [single_step_core_sub_eq γ κ x t hn]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have n2 := norm_s_pow_mul_le t 2 2 8 le_rfl (by norm_num) hd2
  have n3 := norm_s_pow_mul_le t 3 2 8 (by norm_num) (by norm_num) hd3
  have n4 := norm_s_pow_mul_le t 4 2 8 (by norm_num) (by norm_num) hd4
  dsimp only [M, ε] at n2 n3 n4; linarith only [n2, n3, n4]

private lemma norm_single_step_p3_le {R : ℝ} (hR : 0 < R) (γ κ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) :
    let s : ℂ := Complex.I * (t : ℂ); let r := edgeworthRemainderPoly n γ κ x t
    let q := edgeworthLogQuad n γ κ x t; let M := |γ| + |κ| + R + 1
    ‖(1 + s ^ 2 / (2 * (n : ℂ)) + r / (n : ℂ) + s ^ 4 / (8 * (n : ℂ) ^ 2)) -
        (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2)‖ ≤
      540 * (M ^ 7 * (Real.sqrt (n : ℝ))⁻¹ ^ 5 * (|t| ^ 2 + |t| ^ 8)) := by
  intro s r q M; obtain ⟨_, _, _, hε0, hε1, hεn⟩ := sqrt_inv_facts hn
  let ε := (Real.sqrt (n : ℝ))⁻¹; let B := M ^ 7 * ε ^ 5 * (|t| ^ 2 + |t| ^ 8)
  have hM : 1 ≤ M := (abs_M_bounds hR (γ := γ) (κ := κ) hx).1
  have hdiff : (1 + s ^ 2 / (2 * (n : ℂ)) + r / (n : ℂ) + s ^ 4 / (8 * (n : ℂ) ^ 2)) -
      (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2) =
      -(s ^ 2 / (2 * (n : ℂ)) * (r / (n : ℂ)) + (r / (n : ℂ)) ^ 2 / 2) := by
    have hq : q = s ^ 2 / 2 + r := by
      dsimp only [q, s, r]; rw [edgeworthLogQuad_apply, mul_pow, Complex.I_sq]; ring
    rw [hq]; ring
  have hr_b : ‖r‖ ≤ 16 * M ^ 3 * ε * (|t| ^ 2 + |t| ^ 4) :=
    (norm_edgeworthRemainderPoly_le hR γ κ hn hx t).trans (by
      have ht234 : t ^ 2 * (1 + |t| + |t| ^ 2) ≤ 2 * (|t| ^ 2 + |t| ^ 4) := by
        rw [← sq_abs t, show |t| ^ 2 * (1 + |t| + |t| ^ 2) = |t| ^ 2 + |t| ^ 3 + |t| ^ 4 by ring]
        linarith [abs_pow_le_pair (x := t) (k := 3) (a := 2) (b := 4) (by norm_num) (by norm_num)]
      calc 8 * M ^ 3 * ε * (t ^ 2 * (1 + |t| + |t| ^ 2))
          ≤ 8 * M ^ 3 * ε * (2 * (|t| ^ 2 + |t| ^ 4)) := by gcongr
        _ = 16 * M ^ 3 * ε * (|t| ^ 2 + |t| ^ 4) := by ring)
  have hrn_b : ‖r / (n : ℂ)‖ ≤ 16 * M ^ 3 * ε ^ 3 * (|t| ^ 2 + |t| ^ 4) := by
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, hεn]
    exact (mul_le_mul_of_nonneg_right hr_b (by positivity)).trans_eq (by ring)
  have hs2_b : ‖s ^ 2 / (2 * (n : ℂ))‖ ≤ |t| ^ 2 * ε ^ 2 / 2 := by
    rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_natCast, div_eq_mul_inv, mul_inv, hεn]
    exact le_of_eq (by ring)
  have hM3 : M ^ 3 ≤ M ^ 7 := pow_le_pow_right₀ hM (by norm_num)
  have hM6 : M ^ 6 ≤ M ^ 7 := pow_le_pow_right₀ hM (by norm_num)
  have hε65 : ε ^ 6 ≤ ε ^ 5 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  have ht46 : |t| ^ 2 * (|t| ^ 2 + |t| ^ 4) ≤ 2 * (|t| ^ 2 + |t| ^ 8) := by
    rw [show |t| ^ 2 * (|t| ^ 2 + |t| ^ 4) = |t| ^ 4 + |t| ^ 6 by ring]
    linarith [abs_pow_le_pair (x := t) (k := 4) (a := 2) (b := 8) (by norm_num) (by norm_num),
      abs_pow_le_pair (x := t) (k := 6) (a := 2) (b := 8) (by norm_num) (by norm_num)]
  have ht24_sq : (|t| ^ 2 + |t| ^ 4) ^ 2 ≤ 4 * (|t| ^ 2 + |t| ^ 8) := by
    rw [show (|t| ^ 2 + |t| ^ 4) ^ 2 = |t| ^ 4 + 2 * |t| ^ 6 + |t| ^ 8 by ring]
    linarith [abs_pow_le_pair (x := t) (k := 4) (a := 2) (b := 8) (by norm_num) (by norm_num),
      abs_pow_le_pair (x := t) (k := 6) (a := 2) (b := 8) (by norm_num) (by norm_num),
      pow_nonneg (abs_nonneg t) 2]
  rw [hdiff, norm_neg]; refine (norm_add_le _ _).trans ?_
  calc ‖s ^ 2 / (2 * (n : ℂ)) * (r / (n : ℂ))‖ + ‖(r / (n : ℂ)) ^ 2 / 2‖
      ≤ ‖s ^ 2 / (2 * (n : ℂ))‖ * ‖r / (n : ℂ)‖ + ‖r / (n : ℂ)‖ ^ 2 / 2 := by
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]; rfl
    _ ≤ (|t| ^ 2 * ε ^ 2 / 2) * (16 * M ^ 3 * ε ^ 3 * (|t| ^ 2 + |t| ^ 4)) +
          (16 * M ^ 3 * ε ^ 3 * (|t| ^ 2 + |t| ^ 4)) ^ 2 / 2 := by gcongr
    _ = 8 * M ^ 3 * ε ^ 5 * (|t| ^ 2 * (|t| ^ 2 + |t| ^ 4)) +
          128 * M ^ 6 * ε ^ 6 * (|t| ^ 2 + |t| ^ 4) ^ 2 := by ring
    _ ≤ 8 * M ^ 7 * ε ^ 5 * (2 * (|t| ^ 2 + |t| ^ 8)) +
          128 * M ^ 7 * ε ^ 5 * (4 * (|t| ^ 2 + |t| ^ 8)) := by gcongr
    _ = 528 * B := by dsimp [B]; ring
    _ ≤ 540 * B := by gcongr; norm_num

private lemma norm_single_step_poly_diff_le {R : ℝ} (hR : 0 < R) (γ κ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) :
    let rn := Real.sqrt (n : ℝ); let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ))
    let ya : ℝ := t * a / rn; let zb : ℝ := -t * x / (2 * rn ^ 2)
    let iy := Complex.I * (ya : ℂ); let iz := Complex.I * (zb : ℂ)
    let q := edgeworthLogQuad n γ κ x t
    ‖((1 - iz + iz ^ 2 / 2) + (iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2) +
        (γ : ℂ) * (iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)) +
        ((κ + 3 : ℝ) : ℂ) * (iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) +
          (iy ^ 2 / 2) * (iz - iz ^ 2) + iz ^ 2 / 2)) -
      (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2)‖ ≤
      600 * (|γ| + |κ| + R + 1) ^ 7 * ((n : ℝ) ^ (-(5 / 2 : ℝ))) * (|t| ^ 2 + |t| ^ 8) := by
  intro rn a ya zb iy iz q
  let s : ℂ := Complex.I * (t : ℂ); let r := edgeworthRemainderPoly n γ κ x t
  let M := |γ| + |κ| + R + 1; let ε := rn⁻¹; let B := M ^ 7 * ε ^ 5 * (|t| ^ 2 + |t| ^ 8)
  have h_p1 := norm_single_step_p1_le hR γ κ hn hx t
  have h_p2 := norm_single_step_p2_le hR γ κ hn hx t
  have h_p3 := norm_single_step_p3_le hR γ κ hn hx t
  dsimp only at h_p1 h_p2 h_p3
  let core : ℂ := 1 + iy ^ 2 / 2 + (γ : ℂ) * (iy ^ 3 / 6 + iy * iz) +
    ((κ + 3 : ℝ) : ℂ) * iy ^ 4 / 24 + ((κ + 2 : ℝ) : ℂ) * (iy ^ 2 / 2 * iz + iz ^ 2 / 2)
  rw [show ((1 - iz + iz ^ 2 / 2) + (iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2) +
        (γ : ℂ) * (iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)) +
        ((κ + 3 : ℝ) : ℂ) * (iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) +
          (iy ^ 2 / 2) * (iz - iz ^ 2) + iz ^ 2 / 2)) -
      (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2) =
      (((1 - iz + iz ^ 2 / 2) + (iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2) +
        (γ : ℂ) * (iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)) +
        ((κ + 3 : ℝ) : ℂ) * (iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) +
          (iy ^ 2 / 2) * (iz - iz ^ 2) + iz ^ 2 / 2)) - core) +
      (core - (1 + s ^ 2 / (2 * (n : ℂ)) + r / (n : ℂ) + s ^ 4 / (8 * (n : ℂ) ^ 2))) +
      ((1 + s ^ 2 / (2 * (n : ℂ)) + r / (n : ℂ) + s ^ 4 / (8 * (n : ℂ) ^ 2)) -
        (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2)) by ring]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have h561 : 17 * B + 4 * B + 540 * B = 561 * B := by ring
  have hB : 0 ≤ B := by positivity
  calc _ ≤ 17 * B + 4 * B + 540 * B := by exact add_le_add (add_le_add h_p1 h_p2) h_p3
    _ = 561 * B := h561
    _ ≤ 600 * B := by gcongr; norm_num
    _ = 600 * (|γ| + |κ| + R + 1) ^ 7 * ((n : ℝ) ^ (-(5 / 2 : ℝ))) * (|t| ^ 2 + |t| ^ 8) := by
        dsimp [B, M, ε, rn]; rw [rpow_neg_half_mul_eq n _ 5 (by norm_num)]; ring

private lemma norm_cexp_step_pointwise_le {M ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t y : ℝ) {ya zb : ℝ} (hya : |ya| ≤ 2 * M * ε * |t|) (hzb : |zb| ≤ M * ε ^ 2 * |t|) :
    let iy := Complex.I * (ya : ℂ); let iz := Complex.I * (zb : ℂ)
    let c0 := 1 - iz + iz ^ 2 / 2; let c1 := iy * (1 - iz + iz ^ 2 / 2)
    let c2 := iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2
    let c3 := iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)
    let c4 := iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) + iy ^ 2 / 2 * (iz - iz ^ 2) + iz ^ 2 / 2
    ‖Complex.exp (Complex.I * ((ya * y + zb * (y ^ 2 - 1) : ℝ) : ℂ)) -
      (c0 + (y : ℂ) ^ 1 * c1 + (y : ℂ) ^ 2 * c2 + (y : ℂ) ^ 3 * c3 + (y : ℂ) ^ 4 * c4)‖ ≤
      4030 * M ^ 6 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12) * (1 + |y| ^ 8) := by
  intro iy iz c0 c1 c2 c3 c4
  let BT := M ^ 6 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12); have hBT : 0 ≤ BT := by positivity
  let B := BT * (1 + |y| ^ 8); have hB : 0 ≤ B := by positivity
  have hp1 (j k : ℕ) (h5 : 5 ≤ j + 2 * k) (h2 : 2 ≤ j + k) (h6 : j + k ≤ 6) :
      |ya| ^ j * |zb| ^ k ≤ 2 ^ j * BT := by
    have hM' := mul_M_eps_le hM hε0 hε1 (j + k) 6 (j + 2 * k) 5 h6 h5
    have ht' := abs_pow_le_pair (x := t) h2 (h6.trans (by norm_num : 6 ≤ 12))
    calc |ya| ^ j * |zb| ^ k
        ≤ (2 * M * ε * |t|) ^ j * (M * ε ^ 2 * |t|) ^ k := by gcongr
      _ = 2 ^ j * ((M ^ (j + k) * ε ^ (j + 2 * k)) * |t| ^ (j + k)) := by
          simp only [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ 2 ^ j * ((M ^ 6 * ε ^ 5) * (|t| ^ 2 + |t| ^ 12)) := by gcongr
  have hterm (j k : ℕ) (h5 : 5 ≤ j + 2 * k) (h8 : j + 2 * k ≤ 8) (h2 : 2 ≤ j + k)
      (h6 : j + k ≤ 6) : |ya * y| ^ j * |zb * (y ^ 2 - 1)| ^ k ≤ (2 ^ j * 128) * B := by
    have hz1 : |y ^ 2 - 1| ≤ (1 + |y|) ^ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_one, ← sq_abs y]; linarith [abs_nonneg y])
    have hp2 : |y| ^ j * |y ^ 2 - 1| ^ k ≤ 128 * (1 + |y| ^ 8) := calc
      |y| ^ j * |y ^ 2 - 1| ^ k ≤ (1 + |y|) ^ j * ((1 + |y|) ^ 2) ^ k := mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) j)
        (pow_le_pow_left₀ (abs_nonneg _) hz1 k) (by positivity) (by positivity)
      _ = (1 + |y|) ^ (j + 2 * k) := by rw [← pow_mul, ← pow_add]
      _ ≤ (1 + |y|) ^ 8 := pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg y)) h8
      _ ≤ 128 * (1 + |y| ^ 8) := one_add_abs_pow8_le y
    rw [abs_mul, abs_mul, mul_pow, mul_pow, show |ya| ^ j * |y| ^ j *
        (|zb| ^ k * |y ^ 2 - 1| ^ k) = (|ya| ^ j * |zb| ^ k) * (|y| ^ j * |y ^ 2 - 1| ^ k) by ring]
    exact (mul_le_mul (hp1 j k h5 h2 h6) hp2 (by positivity) (by positivity)).trans_eq
      (by dsimp [B]; ring)
  have h_main : ‖Complex.exp (Complex.I * ((ya * y + zb * (y ^ 2 - 1) : ℝ) : ℂ)) -
      (1 + Complex.I * ((ya * y : ℝ) : ℂ) + (Complex.I * ((ya * y : ℝ) : ℂ)) ^ 2 / 2 +
        (Complex.I * ((ya * y : ℝ) : ℂ)) ^ 3 / 6 + (Complex.I * ((ya * y : ℝ) : ℂ)) ^ 4 / 24) *
      (1 + Complex.I * ((zb * (y ^ 2 - 1) : ℝ) : ℂ) +
        (Complex.I * ((zb * (y ^ 2 - 1) : ℝ) : ℂ)) ^ 2 / 2)‖ ≤ 4000 * B := by
    have c5 := hterm 5 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c0 := hterm 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c1 := hterm 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c2 := hterm 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c3 := hterm 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c4 := hterm 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at c5 c0 c1 c2 c3 c4
    refine (norm_cexp_I_mul_add_sub_taylor_le (ya * y) (zb * (y ^ 2 - 1))).trans ?_
    simp only [abs_mul] at *; linarith only [c5, c0, c1, c2, c3, c4, hB]
  have hm (m j k : ℕ) (d : ℝ) (hm8 : m ≤ 8) (hj : j ≤ 4) (h5 : 5 ≤ j + 2 * k)
      (h2 : 2 ≤ j + k) (h6 : j + k ≤ 6) (hd : 0 < d) :
      ‖(y : ℂ) ^ m * (iy ^ j * iz ^ k / (d : ℂ))‖ ≤ (16 / d) * B := by
    have h2j : (2 : ℝ) ^ j ≤ 16 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
    have hy : |y| ^ m ≤ 1 + |y| ^ 8 := by simpa using abs_pow_le_pair (x := y) (Nat.zero_le m) hm8
    have hb : ‖iy‖ ^ j * ‖iz‖ ^ k ≤ 16 * BT := by
      simpa [iy, iz, Real.norm_eq_abs] using (hp1 j k h5 h2 h6).trans (by gcongr)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hd.le]
    calc |y| ^ m * (‖iy‖ ^ j * ‖iz‖ ^ k / d)
        ≤ (1 + |y| ^ 8) * ((16 * BT) / d) := by gcongr
      _ = (16 / d) * B := by dsimp [B]; ring
  have h_tail : ‖(y : ℂ) ^ 5 * (iy ^ 3 * iz / 6 - iy ^ 3 * iz ^ 2 / 6 + iy * iz ^ 2 / 2) +
      (y : ℂ) ^ 6 * (iy ^ 4 * iz / 24 - iy ^ 4 * iz ^ 2 / 24 + iy ^ 2 * iz ^ 2 / 4) +
      (y : ℂ) ^ 7 * (iy ^ 3 * iz ^ 2 / 12) + (y : ℂ) ^ 8 * (iy ^ 4 * iz ^ 2 / 48)‖ ≤ 30 * B := by
    have t1 := hm 5 3 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have t2 := hm 5 3 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have t3 := hm 5 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have t4 := hm 6 4 1 24 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have t5 := hm 6 4 2 24 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have t6 := hm 6 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have t7 := hm 7 3 2 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have t8 := hm 8 4 2 48 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have ha1 : ‖(y : ℂ) ^ 5 * (iy ^ 3 * iz / 6) - (y : ℂ) ^ 5 * (iy ^ 3 * iz ^ 2 / 6) +
        (y : ℂ) ^ 5 * (iy * iz ^ 2 / 2)‖ ≤ ‖(y : ℂ) ^ 5 * (iy ^ 3 * iz / 6)‖ +
        ‖(y : ℂ) ^ 5 * (iy ^ 3 * iz ^ 2 / 6)‖ + ‖(y : ℂ) ^ 5 * (iy * iz ^ 2 / 2)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have ha2 : ‖(y : ℂ) ^ 6 * (iy ^ 4 * iz / 24) - (y : ℂ) ^ 6 * (iy ^ 4 * iz ^ 2 / 24) +
        (y : ℂ) ^ 6 * (iy ^ 2 * iz ^ 2 / 4)‖ ≤ ‖(y : ℂ) ^ 6 * (iy ^ 4 * iz / 24)‖ +
        ‖(y : ℂ) ^ 6 * (iy ^ 4 * iz ^ 2 / 24)‖ + ‖(y : ℂ) ^ 6 * (iy ^ 2 * iz ^ 2 / 4)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [show (y : ℂ) ^ 5 * (iy ^ 3 * iz / 6 - iy ^ 3 * iz ^ 2 / 6 + iy * iz ^ 2 / 2) +
        (y : ℂ) ^ 6 * (iy ^ 4 * iz / 24 - iy ^ 4 * iz ^ 2 / 24 + iy ^ 2 * iz ^ 2 / 4) +
        (y : ℂ) ^ 7 * (iy ^ 3 * iz ^ 2 / 12) + (y : ℂ) ^ 8 * (iy ^ 4 * iz ^ 2 / 48) =
        ((y : ℂ) ^ 5 * (iy ^ 3 * iz / 6) - (y : ℂ) ^ 5 * (iy ^ 3 * iz ^ 2 / 6) +
          (y : ℂ) ^ 5 * (iy * iz ^ 2 / 2)) +
        ((y : ℂ) ^ 6 * (iy ^ 4 * iz / 24) - (y : ℂ) ^ 6 * (iy ^ 4 * iz ^ 2 / 24) +
          (y : ℂ) ^ 6 * (iy ^ 2 * iz ^ 2 / 4)) +
        (y : ℂ) ^ 7 * (iy ^ 3 * iz ^ 2 / 12) + (y : ℂ) ^ 8 * (iy ^ 4 * iz ^ 2 / 48) by ring]
    simp only [pow_one, Complex.ofReal_ofNat] at t1 t2 t3 t4 t5 t6 t7 t8
    refine (norm_add4_le _ _ _ _).trans ?_
    linarith only [ha1, ha2, t1, t2, t3, t4, t5, t6, t7, t8, hB]
  rw [show Complex.exp (Complex.I * ((ya * y + zb * (y ^ 2 - 1) : ℝ) : ℂ)) -
      (c0 + (y : ℂ) ^ 1 * c1 + (y : ℂ) ^ 2 * c2 + (y : ℂ) ^ 3 * c3 + (y : ℂ) ^ 4 * c4) =
      (Complex.exp (Complex.I * ((ya * y + zb * (y ^ 2 - 1) : ℝ) : ℂ)) -
        (1 + Complex.I * ((ya * y : ℝ) : ℂ) + (Complex.I * ((ya * y : ℝ) : ℂ)) ^ 2 / 2 +
          (Complex.I * ((ya * y : ℝ) : ℂ)) ^ 3 / 6 + (Complex.I * ((ya * y : ℝ) : ℂ)) ^ 4 / 24) *
        (1 + Complex.I * ((zb * (y ^ 2 - 1) : ℝ) : ℂ) +
          (Complex.I * ((zb * (y ^ 2 - 1) : ℝ) : ℂ)) ^ 2 / 2)) +
      ((y : ℂ) ^ 5 * (iy ^ 3 * iz / 6 - iy ^ 3 * iz ^ 2 / 6 + iy * iz ^ 2 / 2) +
        (y : ℂ) ^ 6 * (iy ^ 4 * iz / 24 - iy ^ 4 * iz ^ 2 / 24 + iy ^ 2 * iz ^ 2 / 4) +
        (y : ℂ) ^ 7 * (iy ^ 3 * iz ^ 2 / 12) + (y : ℂ) ^ 8 * (iy ^ 4 * iz ^ 2 / 48)) by
    dsimp [c0, c1, c2, c3, c4, iy, iz]; push_cast; ring]
  exact (norm_add_le _ _).trans (by dsimp [B, BT] at h_main h_tail ⊢; linarith)

private lemma norm_biv_step_piece1_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY8 : MemLp Y 8 P)
    (hmean : ∫ ω, Y ω ∂P = 0) (hmean2 : ∫ ω, Y ω ^ 2 ∂P = 1) {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ)
    (γ κ M E8 : ℝ) (φ : ℂ)
    (hγ : γ = ∫ ω, Y ω ^ 3 ∂P) (hκ : κ = (∫ ω, Y ω ^ 4 ∂P) - 3)
    (hM_eq : M = |γ| + |κ| + R + 1) (hE8_eq : E8 = 1 + ∫ ω, |Y ω| ^ 8 ∂P)
    (hφ_eq : φ = ∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (studentizedSummand n x (Y ω) : ℂ)) ∂P) :
    let ε := (Real.sqrt (n : ℝ))⁻¹; let rn := Real.sqrt (n : ℝ)
    let iy := Complex.I * ((t * (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) / rn : ℝ) : ℂ)
    let iz := Complex.I * ((-t * x / (2 * rn ^ 2) : ℝ) : ℂ)
    let c0 := 1 - iz + iz ^ 2 / 2
    let c2 := iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2
    let c3 := iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)
    let c4 := iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) + iy ^ 2 / 2 * (iz - iz ^ 2) + iz ^ 2 / 2
    ‖φ - (c0 + c2 + (γ : ℂ) * c3 + ((κ + 3 : ℝ) : ℂ) * c4)‖ ≤
      4030 * M ^ 6 * E8 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12) := by
  intro ε rn iy iz c0 c2 c3 c4
  obtain ⟨_, hrn_pos, hrn_sq, hε0, hε1, _⟩ := sqrt_inv_facts hn
  have hM : 1 ≤ M := hM_eq ▸ (abs_M_bounds hR (γ := γ) (κ := κ) hx).1
  let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ))
  let ya : ℝ := t * a / rn; let zb : ℝ := -t * x / (2 * rn ^ 2)
  obtain ⟨_, _, hα, hβ⟩ := abs_single_step_coeffs_le hR hn hx (γ := γ) (κ := κ)
  rw [← hM_eq] at hα hβ
  have hya : |ya| ≤ 2 * M * ε * |t| := by
    rw [show ya = t * (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * ε) from by dsimp [ya, a, ε, rn]; ring,
      abs_mul]
    exact (mul_le_mul_of_nonneg_left hα (abs_nonneg t)).trans_eq (by ring)
  have hzb : |zb| ≤ M * ε ^ 2 * |t| := by
    rw [show zb = t * (-x / (2 * (n : ℝ))) from by dsimp [zb, rn]; rw [hrn_sq]; ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left hβ (abs_nonneg t)).trans_eq (by ring)
  have hYkc (k : ℕ) (hk : k ≤ 4) : Integrable (fun ω ↦ (Y ω : ℂ) ^ k) P :=
    (Complex.ofRealCLM.integrable_comp (integrable_pow_of_memLp hY8 (hk.trans (by norm_num)))
      ).congr (ae_of_all _ fun _ ↦ by simp)
  have hYci (k : ℕ) : ∫ ω, (Y ω : ℂ) ^ k ∂P = ((∫ ω, Y ω ^ k ∂P : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_pow]; exact integral_ofReal
  let c1 := iy * (1 - iz + iz ^ 2 / 2)
  let p4 (ω : Ω) := c0 + (Y ω : ℂ) ^ 1 * c1 + (Y ω : ℂ) ^ 2 * c2 + (Y ω : ℂ) ^ 3 * c3 +
    (Y ω : ℂ) ^ 4 * c4
  have i0 : Integrable (fun _ : Ω ↦ c0) P := integrable_const (μ := P) c0
  have i1 := (hYkc 1 (by norm_num)).mul_const c1; have i2 := (hYkc 2 (by norm_num)).mul_const c2
  have i3 := (hYkc 3 (by norm_num)).mul_const c3; have i4 := (hYkc 4 le_rfl).mul_const c4
  have hint_p4 : Integrable p4 P := (((i0.add i1).add i2).add i3).add i4
  have hint_phi : Integrable (fun ω ↦ Complex.exp (Complex.I *
      ((t / rn : ℝ) : ℂ) * (studentizedSummand n x (Y ω) : ℂ))) P := by
    have hcm : Continuous fun y : ℝ ↦ Complex.exp (Complex.I *
        ((t / rn : ℝ) : ℂ) * (studentizedSummand n x y : ℂ)) := by
      simp_rw [studentizedSummand_apply]; fun_prop
    exact (integrable_const 1).mono' (hcm.measurable.comp_aemeasurable
      hY8.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [mul_assoc, ← Complex.ofReal_mul]; exact (cexp_norm_one _).le)
  have hp4_val : ∫ ω, p4 ω ∂P = c0 + c2 + (γ : ℂ) * c3 + ((κ + 3 : ℝ) : ℂ) * c4 := by
    have ha1 := integral_add (((i0.add i1).add i2).add i3) i4
    have ha2 := integral_add ((i0.add i1).add i2) i3
    have ha3 := integral_add (i0.add i1) i2
    have ha4 := integral_add i0 i1
    dsimp only [Pi.add_apply] at ha1 ha2 ha3 ha4
    dsimp only [p4]
    rw [ha1, ha2, ha3, ha4, integral_const, probReal_univ, one_smul, integral_mul_const,
      integral_mul_const, integral_mul_const, integral_mul_const, hYci 1, hYci 2, hYci 3, hYci 4,
      show ∫ ω, Y ω ^ 1 ∂P = 0 by simpa using hmean, hmean2, ← hγ,
      show ∫ ω, Y ω ^ 4 ∂P = κ + 3 by linarith only [hκ]]
    push_cast; ring
  obtain ⟨hE8_int, hE8_val⟩ := integrable_one_add_abs_pow8 hY8
  rw [hφ_eq, ← hp4_val, show (∫ ω, Complex.exp (Complex.I *
      ((t / rn : ℝ) : ℂ) * (studentizedSummand n x (Y ω) : ℂ)) ∂P) - ∫ ω, p4 ω ∂P =
      ∫ ω, (Complex.exp (Complex.I *
        ((t / rn : ℝ) : ℂ) * (studentizedSummand n x (Y ω) : ℂ)) - p4 ω) ∂P
    from (integral_sub hint_phi hint_p4).symm]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_phi.sub hint_p4).norm
    (hE8_int.const_mul (4030 * M ^ 6 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12))) fun ω ↦ ?_).trans
    (le_of_eq (by rw [integral_const_mul, hE8_val, ← hE8_eq]; ring)))
  have har : (t / rn) * studentizedSummand n x (Y ω) = ya * Y ω + zb * (Y ω ^ 2 - 1) := by
    dsimp only [ya, zb, a, studentizedSummand, rn]; field_simp [hrn_pos.ne']; ring
  dsimp only [Pi.sub_apply]; rw [mul_assoc, ← Complex.ofReal_mul, har]
  exact norm_cexp_step_pointwise_le hM hε0 hε1 t (Y ω) hya hzb

private lemma norm_biv_step_piece4_aux {R : ℝ} (hR : 0 < R) (γ κ M : ℝ)
    (hM_eq : M = |γ| + |κ| + R + 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) (t : ℝ) (q : ℂ)
    (hq_eq : q = edgeworthLogQuad n γ κ x t) (hqn1 : ‖q / (n : ℂ)‖ ≤ 1) :
    let ε := (Real.sqrt (n : ℝ))⁻¹
    ‖(1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2) - Complex.exp (q / (n : ℂ))‖ ≤
      120000 * M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12) := by
  intro ε; obtain ⟨_, _, _, hε0, hε1, hε2⟩ := sqrt_inv_facts hn
  have hM : 1 ≤ M := hM_eq ▸ (abs_M_bounds hR (γ := γ) (κ := κ) hx).1
  have hrb : ‖edgeworthRemainderPoly n γ κ x t‖ ≤ 16 * M ^ 3 * ε * (|t| ^ 2 + |t| ^ 4) := by
    refine ((norm_edgeworthRemainderPoly_le hR γ κ hn hx t).trans_eq (by rw [← hM_eq])).trans ?_
    have ht234 : t ^ 2 * (1 + |t| + |t| ^ 2) ≤ 2 * (|t| ^ 2 + |t| ^ 4) := by
      have hp3 := abs_pow_le_pair (x := t) (k := 3) (a := 2) (b := 4) (by norm_num) (by norm_num)
      rw [← sq_abs t, show |t| ^ 2 * (1 + |t| + |t| ^ 2) = |t| ^ 2 + |t| ^ 3 + |t| ^ 4 by ring]
      linarith only [hp3]
    calc 8 * M ^ 3 * ε * (t ^ 2 * (1 + |t| + |t| ^ 2))
        ≤ 8 * M ^ 3 * ε * (2 * (|t| ^ 2 + |t| ^ 4)) :=
          mul_le_mul_of_nonneg_left ht234 (by positivity)
      _ = 16 * M ^ 3 * ε * (|t| ^ 2 + |t| ^ 4) := by ring
  have hqn_b : ‖q / (n : ℂ)‖ ≤ 17 * M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4) := by
    have h1 : ‖(-((t : ℂ) ^ 2 / 2)) / (n : ℂ)‖ ≤ M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4) := by
      rw [norm_div, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, Complex.norm_natCast, div_div, div_eq_mul_inv, mul_inv, hε2]
      have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
      have ht24 : |t| ^ 2 ≤ |t| ^ 2 + |t| ^ 4 := le_add_of_nonneg_right (by positivity)
      calc |t| ^ 2 * ((2 : ℝ)⁻¹ * ε ^ 2)
          ≤ (|t| ^ 2 + |t| ^ 4) * (1 * ε ^ 2) :=
            mul_le_mul ht24 (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
              (by positivity) (by positivity)
        _ = 1 * (ε ^ 2 * (|t| ^ 2 + |t| ^ 4)) := by ring
        _ ≤ M ^ 3 * (ε ^ 2 * (|t| ^ 2 + |t| ^ 4)) :=
            mul_le_mul_of_nonneg_right hM3 (by positivity)
        _ = M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4) := by ring
    have h2 : ‖edgeworthRemainderPoly n γ κ x t / (n : ℂ)‖ ≤
        16 * M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4) := by
      rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, hε2]
      have he32 : ε * ε ^ 2 ≤ ε ^ 2 := by
        rw [show ε * ε ^ 2 = ε ^ 2 * ε by ring]; exact mul_le_of_le_one_right (by positivity) hε1
      calc ‖edgeworthRemainderPoly n γ κ x t‖ * ε ^ 2
          ≤ (16 * M ^ 3 * ε * (|t| ^ 2 + |t| ^ 4)) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right hrb (by positivity)
        _ = 16 * M ^ 3 * (ε * ε ^ 2) * (|t| ^ 2 + |t| ^ 4) := by ring
        _ ≤ 16 * M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left he32 (by positivity)) (by positivity)
    have hsplit : q / (n : ℂ) = (-((t : ℂ) ^ 2 / 2)) / (n : ℂ) +
        edgeworthRemainderPoly n γ κ x t / (n : ℂ) := by
      rw [hq_eq, edgeworthLogQuad_apply, add_div]
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  have hcub : (|t| ^ 2 + |t| ^ 4) ^ 3 ≤ 8 * (|t| ^ 2 + |t| ^ 12) := by
    have hid : 4 * ((|t| ^ 2) ^ 3 + (|t| ^ 4) ^ 3) - (|t| ^ 2 + |t| ^ 4) ^ 3 =
        3 * (|t| ^ 2 + |t| ^ 4) * (|t| ^ 2 - |t| ^ 4) ^ 2 := by ring
    have hnn : 0 ≤ 3 * (|t| ^ 2 + |t| ^ 4) * (|t| ^ 2 - |t| ^ 4) ^ 2 := by positivity
    have h1 : (|t| ^ 2 + |t| ^ 4) ^ 3 ≤ 4 * ((|t| ^ 2) ^ 3 + (|t| ^ 4) ^ 3) := by
      linarith only [hid, hnn]
    have hp6 := abs_pow_le_pair (x := t) (k := 6) (a := 2) (b := 12) (by norm_num) (by norm_num)
    rw [show (|t| ^ 2) ^ 3 = |t| ^ 6 by ring, show (|t| ^ 4) ^ 3 = |t| ^ 12 by ring] at h1
    linarith only [h1, hp6, pow_nonneg (abs_nonneg t) 2]
  have hexp : ‖(1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2) - Complex.exp (q / (n : ℂ))‖ ≤
      3 * ‖q / (n : ℂ)‖ ^ 3 := by
    rw [norm_sub_rev]; exact norm_cexp_sub_quad_le hqn1
  have he65 : ε ^ 6 ≤ ε ^ 5 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  calc ‖(1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2) - Complex.exp (q / (n : ℂ))‖
      ≤ 3 * (17 * M ^ 3 * ε ^ 2 * (|t| ^ 2 + |t| ^ 4)) ^ 3 := hexp.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqn_b 3) zero_le_three)
    _ = 14739 * M ^ 9 * ε ^ 6 * (|t| ^ 2 + |t| ^ 4) ^ 3 := by ring
    _ ≤ 14739 * M ^ 9 * ε ^ 5 * (8 * (|t| ^ 2 + |t| ^ 12)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he65 (by positivity)) hcub
          (by positivity) (by positivity)
    _ = (14739 * 8) * (M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)) := by ring
    _ ≤ 120000 * (M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 120000 * M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12) := by ring

private lemma norm_integral_cexp_studentizedSummand_sub_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY8 : MemLp Y 8 P)
    (hmean : ∫ ω, Y ω ∂P = 0) (hmean2 : ∫ ω, Y ω ^ 2 ∂P = 1) {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) {t : ℝ}
    (γ κ M E8 : ℝ) (φ : ℂ) (q : ℂ)
    (hγ : γ = ∫ ω, Y ω ^ 3 ∂P) (hκ : κ = (∫ ω, Y ω ^ 4 ∂P) - 3)
    (hM_eq : M = |γ| + |κ| + R + 1) (hE8_eq : E8 = 1 + ∫ ω, |Y ω| ^ 8 ∂P)
    (hφ_eq : φ = ∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (studentizedSummand n x (Y ω) : ℂ)) ∂P)
    (hq_eq : q = edgeworthLogQuad n γ κ x t)
    (hqn1 : ‖q / (n : ℂ)‖ ≤ 1) :
    ‖φ - Complex.exp (q / (n : ℂ))‖ ≤
      130000 * M ^ 9 * E8 * ((n : ℝ) ^ (-(5 / 2 : ℝ))) * (|t| ^ 2 + |t| ^ 12) := by
  set ε := (Real.sqrt (n : ℝ))⁻¹
  have hM : 1 ≤ M := hM_eq ▸ (abs_M_bounds hR (γ := γ) (κ := κ) hx).1
  have hE8 : 1 ≤ E8 := by
    rw [hE8_eq]
    linarith [integral_nonneg (μ := P) fun ω ↦ pow_nonneg (abs_nonneg (Y ω)) 8]
  let rn := Real.sqrt (n : ℝ); let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ))
  let iy := Complex.I * ((t * a / rn : ℝ) : ℂ)
  let iz := Complex.I * ((-t * x / (2 * rn ^ 2) : ℝ) : ℂ)
  let c0 := 1 - iz + iz ^ 2 / 2
  let c2 := iy ^ 2 / 2 * (1 - iz + iz ^ 2 / 2) + iz - iz ^ 2
  let c3 := iy ^ 3 / 6 * (1 - iz + iz ^ 2 / 2) + iy * (iz - iz ^ 2)
  let c4 := iy ^ 4 / 24 * (1 - iz + iz ^ 2 / 2) + iy ^ 2 / 2 * (iz - iz ^ 2) + iz ^ 2 / 2
  have hpiece1 := norm_biv_step_piece1_aux hY8 hmean hmean2 hR hn hx t γ κ M E8 φ
    hγ hκ hM_eq hE8_eq hφ_eq
  have hpiece3 : ‖(c0 + c2 + (γ : ℂ) * c3 + ((κ + 3 : ℝ) : ℂ) * c4) -
      (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2)‖ ≤ 600 * M ^ 7 * ε ^ 5 * (|t| ^ 2 + |t| ^ 8) := by
    have hpoly := norm_single_step_poly_diff_le hR γ κ hn hx t
    rw [← hM_eq, ← hq_eq, rpow_neg_half_mul_eq n _ 5 (by norm_num)] at hpoly
    exact hpoly
  have hpiece4 := norm_biv_step_piece4_aux hR γ κ M hM_eq hn hx t q hq_eq hqn1
  let B := M ^ 9 * E8 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12); have hB : 0 ≤ B := by positivity
  have hM6 : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM (by norm_num)
  have hM7 : M ^ 7 ≤ M ^ 9 * E8 := (pow_le_pow_right₀ hM (by norm_num : 7 ≤ 9)).trans
    (le_mul_of_one_le_right (by positivity) hE8)
  have ht8 : |t| ^ 2 + |t| ^ 8 ≤ 2 * (|t| ^ 2 + |t| ^ 12) := by
    have hp8 := abs_pow_le_pair (x := t) (k := 8) (a := 2) (b := 12) (by norm_num) (by norm_num)
    linarith only [hp8, pow_nonneg (abs_nonneg t) 12]
  have hp1 : 4030 * M ^ 6 * E8 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12) ≤ 4030 * B := by
    calc 4030 * M ^ 6 * E8 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)
        = (4030 * E8 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)) * M ^ 6 := by ring
      _ ≤ (4030 * E8 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)) * M ^ 9 :=
          mul_le_mul_of_nonneg_left hM6 (by positivity)
      _ = 4030 * B := by dsimp only [B]; ring
  have hp3 : 600 * M ^ 7 * ε ^ 5 * (|t| ^ 2 + |t| ^ 8) ≤ 1200 * B := by
    calc 600 * M ^ 7 * ε ^ 5 * (|t| ^ 2 + |t| ^ 8)
        ≤ 600 * (M ^ 9 * E8) * ε ^ 5 * (2 * (|t| ^ 2 + |t| ^ 12)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM7 (by norm_num))
            (by positivity)) ht8 (by positivity) (by positivity)
      _ = 1200 * B := by dsimp only [B]; ring
  have hp4 : 120000 * M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12) ≤ 120000 * B := by
    calc 120000 * M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)
        = (120000 * M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)) * 1 := by ring
      _ ≤ (120000 * M ^ 9 * ε ^ 5 * (|t| ^ 2 + |t| ^ 12)) * E8 :=
          mul_le_mul_of_nonneg_left hE8 (by positivity)
      _ = 120000 * B := by dsimp only [B]; ring
  have htri : ‖φ - Complex.exp (q / (n : ℂ))‖ ≤
      ‖φ - (c0 + c2 + (γ : ℂ) * c3 + ((κ + 3 : ℝ) : ℂ) * c4)‖ +
      ‖(c0 + c2 + (γ : ℂ) * c3 + ((κ + 3 : ℝ) : ℂ) * c4) -
        (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2)‖ +
      ‖(1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2) - Complex.exp (q / (n : ℂ))‖ := by
    rw [show φ - Complex.exp (q / (n : ℂ)) =
        (φ - (c0 + c2 + (γ : ℂ) * c3 + ((κ + 3 : ℝ) : ℂ) * c4)) +
        ((c0 + c2 + (γ : ℂ) * c3 + ((κ + 3 : ℝ) : ℂ) * c4) -
          (1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2)) +
        ((1 + q / (n : ℂ) + (q / (n : ℂ)) ^ 2 / 2) - Complex.exp (q / (n : ℂ))) by ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ‖φ - Complex.exp (q / (n : ℂ))‖
      ≤ 4030 * B + 1200 * B + 120000 * B :=
        htri.trans (add_le_add (add_le_add (hpiece1.trans hp1) (hpiece3.trans hp3))
          (hpiece4.trans hp4))
    _ = 125230 * B := by ring
    _ ≤ 130000 * B := mul_le_mul_of_nonneg_right (by norm_num) hB
    _ = 130000 * M ^ 9 * E8 * ((n : ℝ) ^ (-(5 / 2 : ℝ))) * (|t| ^ 2 + |t| ^ 12) := by
        dsimp only [B, ε]; rw [← rpow_neg_half_mul_eq n (-(5 / 2 : ℝ)) 5 (by norm_num)]; ring

/-- Single-step characteristic function approximation against `exp(edgeworthLogQuad / n)`. -/
theorem norm_integral_cexp_studentizedSummand_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY8 : MemLp Y 8 P)
    (hmean : ∫ ω, Y ω ∂P = 0) (hmean2 : ∫ ω, Y ω ^ 2 ∂P = 1) {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 R) {t : ℝ}
    (hqn1 : ‖edgeworthLogQuad n (∫ ω, Y ω ^ 3 ∂P) ((∫ ω, Y ω ^ 4 ∂P) - 3) x t / (n : ℂ)‖ ≤ 1) :
    let γ := ∫ ω, Y ω ^ 3 ∂P; let κ := (∫ ω, Y ω ^ 4 ∂P) - 3
    let M := |γ| + |κ| + R + 1; let E8 := 1 + ∫ ω, |Y ω| ^ 8 ∂P
    let φ := ∫ ω, Complex.exp (Complex.I * ((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (studentizedSummand n x (Y ω) : ℂ)) ∂P
    ‖φ - Complex.exp (edgeworthLogQuad n γ κ x t / (n : ℂ))‖ ≤
      130000 * M ^ 9 * E8 * ((n : ℝ) ^ (-(5 / 2 : ℝ))) * (|t| ^ 2 + |t| ^ 12) :=
  norm_integral_cexp_studentizedSummand_sub_aux hY8 hmean hmean2 hR hn hx _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl hqn1

end StepApprox

end ProbabilityTheory
