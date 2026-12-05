module

public import PaperLib.Probability.RandomMatrixUniversality.CumulantExpansion
public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Resolvent–Cumulant Analytical Engine

Under standard Lean axioms, analytical and probabilistic primitives supporting cumulant-expansion
local semicircle laws
and multi-point edge Green function comparison:

1. **General `L`-order classical cumulants, cumulant expansion, and complex Gaussian Stein IBP**:
   `momentCumulant`, `momentCumulantBound`, `abs_momentCumulant_le`, `cumulantRemainderCoeff`,
   `abs_integral_mul_sub_cumulant_sum_le`, `norm_integral_mul_sub_cumulant_sum_le`,
   `norm_integral_prod_mul_sub_cumulant_sum_le`, `norm_integral_indep_mul_sub_cumulant_sum_le`,
   and Gaussian Stein IBP (`integral_mul_eq_var_mul_integral_deriv_gaussianReal` and product /
   independent-background variants).
2. **Deterministic Hermitian resolvent identities and stability bounds**: row, column, and global
   Ward identities (`sum_norm_sq_resolvent_apply_eq`, `sum_norm_sq_resolvent_apply_col_eq`,
   `sum_sum_norm_sq_resolvent_apply_eq`), Cauchy–Schwarz / Hilbert–Schmidt `G^2` and `Tr(G^3)`
   bounds, `η`-monotonicity, spectral-parameter Lipschitz stability, and rank-2 Woodbury stability.
3. **Coordinate resolvent derivatives and Wirtinger combinations**: explicit first derivatives along
   `Matrix.symmElementary` and `Matrix.skewHermitianElementary`, Wirtinger cancellations for `G` and
   `star G`, and `k`-th entry and trace derivative formulas (`iteratedDeriv_resolvent_apply_zero`,
   `iteratedDeriv_resolvent_trace`, `iteratedDeriv_resolvent_trace_zero`) and entry bounds.
4. **Semicircle Stieltjes transform edge and exterior bounds**: upper half-plane contraction,
   two-sided stability denominator lower bounds, and square-root edge / exterior `Im m_sc` bounds.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexEngine (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: General `L`-Order Classical Cumulants and Stein–Cumulant Expansion -/
section MomentCumulant

/-- Recursive centered moment-to-cumulant map `κ_m` from a moment sequence `μ : ℕ → ℝ`
(`κ_0 = κ_1 = 0`, `κ_{m+2} = μ_{m+2} - ∑_{j < m} C(m+1, j+1) κ_{j+2} μ_{m-j}`). -/
def momentCumulant (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 => μ (m + 2) - ∑ j ∈ (Finset.range m).attach,
      ((m + 1).choose (j.1 + 1) : ℝ) * momentCumulant μ (j.1 + 2) * μ (m - j.1)
termination_by k => k
decreasing_by have hj := Finset.mem_range.mp j.2; omega

@[simp, grind =] theorem momentCumulant_zero (μ : ℕ → ℝ) : momentCumulant μ 0 = 0 := by
  rw [momentCumulant]

@[simp, grind =] theorem momentCumulant_one (μ : ℕ → ℝ) : momentCumulant μ 1 = 0 := by
  rw [momentCumulant]

/-- Explicit recursion for `momentCumulant μ (m + 2)` over `Finset.range m`. -/
theorem momentCumulant_add_two (μ : ℕ → ℝ) (m : ℕ) :
    momentCumulant μ (m + 2) = μ (m + 2) - ∑ j ∈ Finset.range m,
      ((m + 1).choose (j + 1) : ℝ) * momentCumulant μ (j + 2) * μ (m - j) := by
  conv_lhs => rw [momentCumulant]
  exact congrArg (μ (m + 2) - ·) (Finset.sum_attach (Finset.range m)
    fun j ↦ ((m + 1).choose (j + 1) : ℝ) * momentCumulant μ (j + 2) * μ (m - j))

@[simp, grind =] theorem momentCumulant_two (μ : ℕ → ℝ) : momentCumulant μ 2 = μ 2 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, momentCumulant_add_two]; simp

/-- For a centered moment sequence (`μ 1 = 0`), `momentCumulant μ 3 = μ 3`. -/
theorem momentCumulant_three_of_one_eq_zero {μ : ℕ → ℝ} (h1 : μ 1 = 0) :
    momentCumulant μ 3 = μ 3 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, momentCumulant_add_two]; simp [h1]

/-- For a centered moment sequence (`μ 1 = 0`), `momentCumulant μ 4 = μ 4 - 3 * (μ 2) ^ 2`. -/
theorem momentCumulant_four_of_one_eq_zero {μ : ℕ → ℝ} (h1 : μ 1 = 0) :
    momentCumulant μ 4 = μ 4 - 3 * (μ 2) ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, momentCumulant_add_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 2 - 1 = 1 from rfl, h1, mul_zero, add_zero, momentCumulant_two]
  norm_num [Nat.choose]; ring

/-- For a centered random variable `X`, `momentCumulant` at order `2, 3, 4` agrees with
`secondCumulant`, `thirdCumulant`, and `fourthCumulant`. -/
theorem momentCumulant_eq_lowCumulants {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX0 : ∫ ω, X ω ∂P = 0) :
    let μ := fun r ↦ ∫ ω, X ω ^ r ∂P
    momentCumulant μ 2 = secondCumulant X P ∧
      momentCumulant μ 3 = thirdCumulant X P ∧
      momentCumulant μ 4 = fourthCumulant X P := by
  intro μ; have h1 : μ 1 = 0 := by simpa [μ] using hX0
  exact ⟨by rw [momentCumulant_two, secondCumulant_of_integral_eq_zero hX0],
    by rw [momentCumulant_three_of_one_eq_zero h1, thirdCumulant_of_integral_eq_zero hX0],
    by rw [momentCumulant_four_of_one_eq_zero h1, fourthCumulant_of_integral_eq_zero hX0]⟩

/-- Recursive upper-bound constant `K m` for `|momentCumulant μ m|` depending solely on `B`. -/
def momentCumulantBound (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 => B (m + 2) + ∑ j ∈ (Finset.range m).attach,
      ((m + 1).choose (j.1 + 1) : ℝ) * momentCumulantBound B (j.1 + 2) * B (m - j.1)
termination_by k => k
decreasing_by have hj := Finset.mem_range.mp j.2; omega

@[simp, grind =] theorem momentCumulantBound_zero (B : ℕ → ℝ) : momentCumulantBound B 0 = 0 := by
  rw [momentCumulantBound]

@[simp, grind =] theorem momentCumulantBound_one (B : ℕ → ℝ) : momentCumulantBound B 1 = 0 := by
  rw [momentCumulantBound]

/-- Explicit recursion for `momentCumulantBound B (m + 2)` over `Finset.range m`. -/
theorem momentCumulantBound_add_two (B : ℕ → ℝ) (m : ℕ) :
    momentCumulantBound B (m + 2) = B (m + 2) + ∑ j ∈ Finset.range m,
      ((m + 1).choose (j + 1) : ℝ) * momentCumulantBound B (j + 2) * B (m - j) := by
  conv_lhs => rw [momentCumulantBound]
  exact congrArg (B (m + 2) + ·) (Finset.sum_attach (Finset.range m)
    fun j ↦ ((m + 1).choose (j + 1) : ℝ) * momentCumulantBound B (j + 2) * B (m - j))

/-- Nonnegativity of `momentCumulantBound B m` when `B` is nonnegative up to `L`. -/
theorem momentCumulantBound_nonneg {B : ℕ → ℝ} {L m : ℕ} (hB : ∀ r ≤ L, 0 ≤ B r) (hm : m ≤ L) :
    0 ≤ momentCumulantBound B m := by
  induction m using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 | 1 => simp
    | m + 2 =>
      rw [momentCumulantBound_add_two]
      refine add_nonneg (hB _ hm) (Finset.sum_nonneg fun j hj ↦ ?_)
      have hjm := Finset.mem_range.mp hj
      have h1 := ih (j + 2) (by omega) (by omega); have h2 := hB (m - j) (by omega); positivity

/-- **Scaling bound for classical cumulants**: if `∀ r ≤ L, |μ r| ≤ B r * s ^ r` (`0 ≤ s`, `0 ≤ B`),
then `|momentCumulant μ m| ≤ momentCumulantBound B m * s ^ m` for all `m ≤ L`. -/
theorem abs_momentCumulant_le {μ B : ℕ → ℝ} {s : ℝ} {L m : ℕ}
    (hs : 0 ≤ s) (hB : ∀ r ≤ L, 0 ≤ B r) (hμ : ∀ r ≤ L, |μ r| ≤ B r * s ^ r) (hm : m ≤ L) :
    |momentCumulant μ m| ≤ momentCumulantBound B m * s ^ m := by
  induction m using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 | 1 => simp
    | m + 2 =>
      rw [momentCumulant_add_two, momentCumulantBound_add_two, add_mul, Finset.sum_mul]
      refine (abs_sub _ _).trans (add_le_add (hμ _ hm)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)))
      have hjm := Finset.mem_range.mp hj
      have hih := ih (j + 2) (by omega) (by omega); have hμ' := hμ (m - j) (by omega)
      have hK_nn := momentCumulantBound_nonneg hB (m := j + 2) (by omega)
      have hpow : s ^ (j + 2) * s ^ (m - j) = s ^ (m + 2) := by rw [← pow_add]; congr 1; omega
      rw [abs_mul, abs_mul, Nat.abs_cast]
      calc ((m + 1).choose (j + 1) : ℝ) * |momentCumulant μ (j + 2)| * |μ (m - j)|
          ≤ ((m + 1).choose (j + 1) : ℝ) * (momentCumulantBound B (j + 2) * s ^ (j + 2)) *
              (B (m - j) * s ^ (m - j)) := by gcongr
        _ = ((m + 1).choose (j + 1) : ℝ) * momentCumulantBound B (j + 2) * B (m - j) *
              s ^ (m + 2) := by rw [← hpow]; ring

/-- Moment-cumulant remainder coefficient for the `L`-order cumulant expansion. -/
def cumulantRemainderCoeff (L : ℕ) (μ m_abs : ℕ → ℝ) : ℝ :=
  m_abs (L + 1) / (L.factorial : ℝ) + ∑ ℓ ∈ Finset.Ico 1 L,
    |momentCumulant μ (ℓ + 1)| / (ℓ.factorial : ℝ) * (m_abs (L - ℓ) / ((L - ℓ).factorial : ℝ))

/-- Definitional expansion of `cumulantRemainderCoeff`. -/
theorem cumulantRemainderCoeff_def (L : ℕ) (μ m_abs : ℕ → ℝ) :
    cumulantRemainderCoeff L μ m_abs = m_abs (L + 1) / (L.factorial : ℝ) +
      ∑ ℓ ∈ Finset.Ico 1 L, |momentCumulant μ (ℓ + 1)| / (ℓ.factorial : ℝ) *
        (m_abs (L - ℓ) / ((L - ℓ).factorial : ℝ)) := by rw [cumulantRemainderCoeff]

@[simp, grind =] theorem cumulantRemainderCoeff_zero (μ m_abs : ℕ → ℝ) :
    cumulantRemainderCoeff 0 μ m_abs = m_abs 1 := by simp [cumulantRemainderCoeff_def]

@[simp, grind =] theorem cumulantRemainderCoeff_one (μ m_abs : ℕ → ℝ) :
    cumulantRemainderCoeff 1 μ m_abs = m_abs 2 := by simp [cumulantRemainderCoeff_def]

/-- Nonnegativity of `cumulantRemainderCoeff` when `m_abs` is nonnegative. -/
theorem cumulantRemainderCoeff_nonneg (L : ℕ) (μ : ℕ → ℝ) {m_abs : ℕ → ℝ}
    (hm : ∀ r, 0 ≤ m_abs r) : 0 ≤ cumulantRemainderCoeff L μ m_abs := by
  rw [cumulantRemainderCoeff_def]
  exact add_nonneg (div_nonneg (hm _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (hm _) (Nat.cast_nonneg _)))

private lemma moment_eq_sum_choose_momentCumulant {μ : ℕ → ℝ} (h0 : μ 0 = 1) (m : ℕ) :
    μ (m + 2) = ∑ ℓ ∈ Finset.Ico 1 (m + 2),
      ((m + 1).choose ℓ : ℝ) * momentCumulant μ (ℓ + 1) * μ (m + 1 - ℓ) := by
  have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hrest :
      ∑ ℓ ∈ Finset.Ico 1 (m + 1),
          ((m + 1).choose ℓ : ℝ) * momentCumulant μ (ℓ + 1) * μ (m + 1 - ℓ) =
        ∑ j ∈ Finset.range m,
          ((m + 1).choose (j + 1) : ℝ) * momentCumulant μ (j + 2) * μ (m - j) :=
    Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) (fun ℓ hℓ ↦ by rw [Finset.mem_Ico] at hℓ; simp; omega)
      (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun ℓ hℓ ↦ by
        rw [Finset.mem_Ico] at hℓ
        rw [show ℓ - 1 + 1 = ℓ by omega, show ℓ - 1 + 2 = ℓ + 1 by omega,
          show m - (ℓ - 1) = m + 1 - ℓ by omega])
  rw [show ((m + 1).choose (m + 1) : ℝ) * momentCumulant μ (m + 1 + 1) * μ (m + 1 - (m + 1)) =
      momentCumulant μ (m + 2) by simp [h0], hrest, momentCumulant_add_two μ m]; ring

private lemma cumulant_taylor_telescope {μ : ℕ → ℝ} (h0 : μ 0 = 1) (h1 : μ 1 = 0)
    (c : ℕ → ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range L, (k ! : ℝ)⁻¹ * c k * μ (k + 1) =
      ∑ ℓ ∈ Finset.Ico 1 L, (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) *
        ∑ r ∈ Finset.range (L - ℓ), (r ! : ℝ)⁻¹ * c (ℓ + r) * μ r := by
  induction L with
  | zero => simp
  | succ L ih =>
    cases L with
    | zero => simp [h1]
    | succ m =>
      rw [Finset.sum_range_succ, ih]
      have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have htop : (momentCumulant μ (m + 1 + 1) / ((m + 1)! : ℝ)) *
          ∑ r ∈ Finset.range (m + 2 - (m + 1)), (r ! : ℝ)⁻¹ * c (m + 1 + r) * μ r =
          ((m + 1)! : ℝ)⁻¹ * c (m + 1) * momentCumulant μ (m + 2) := by
        rw [show m + 2 - (m + 1) = 1 by omega, Finset.sum_range_one]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, add_zero, h0, mul_one]; ring
      have hstep :
          ∑ ℓ ∈ Finset.Ico 1 (m + 1), (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) *
            ∑ r ∈ Finset.range (m + 2 - ℓ), (r ! : ℝ)⁻¹ * c (ℓ + r) * μ r =
          (∑ ℓ ∈ Finset.Ico 1 (m + 1), (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) *
            ∑ r ∈ Finset.range (m + 1 - ℓ), (r ! : ℝ)⁻¹ * c (ℓ + r) * μ r) +
          ∑ ℓ ∈ Finset.Ico 1 (m + 1), ((m + 1)! : ℝ)⁻¹ * c (m + 1) *
            (((m + 1).choose ℓ : ℝ) * momentCumulant μ (ℓ + 1) * μ (m + 1 - ℓ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓb := Finset.mem_Ico.mp hℓ
        rw [show m + 2 - ℓ = (m + 1 - ℓ) + 1 by omega, Finset.sum_range_succ, mul_add]; congr 1
        rw [show ℓ + (m + 1 - ℓ) = m + 1 by omega]
        have hchoose : (((m + 1).choose ℓ : ℝ) * (ℓ ! : ℝ) * ((m + 1 - ℓ)! : ℝ)) =
            ((m + 1)! : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : ℓ ≤ m + 1)
        have hf1 : (ℓ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((m + 1 - ℓ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch : ((m + 1).choose ℓ : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        rw [← hchoose]; field_simp [hf1, hf2, hch]
      rw [htop, hstep]
      have hmom := moment_eq_sum_choose_momentCumulant h0 m
      rw [hIco, Finset.sum_insert (by simp),
        show ((m + 1).choose (m + 1) : ℝ) * momentCumulant μ (m + 1 + 1) *
          μ (m + 1 - (m + 1)) = momentCumulant μ (m + 2) by simp [h0]] at hmom
      rw [hmom, mul_add, ← Finset.mul_sum]; ring

private lemma contDiff_iteratedDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {m k : ℕ} (hf : ContDiff ℝ (m + k : ℕ) f) :
    ContDiff ℝ (m : ℕ) (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih (by simpa using (show ContDiff ℝ ((m + k : ℕ) + 1 : ℕ) f by
      simpa [Nat.add_assoc] using hf).deriv')

private lemma iteratedDeriv_comp_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℕ) (f : ℝ → E) : iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

private lemma integrable_of_ae_abs_le_continuous {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {R : ℝ}
    (hX : AEStronglyMeasurable X P) (hXR : ∀ᵐ ω ∂P, |X ω| ≤ R)
    {g : ℝ → E} (hg : Continuous g) : Integrable (fun ω ↦ g (X ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound (hg.comp_aestronglyMeasurable hX) C ?_
  filter_upwards [hXR] with ω hω; exact hC (X ω) (abs_le.mp hω)

private lemma abs_integral_pow_mul_sub_taylor_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {R : ℝ}
    (hX : AEStronglyMeasurable X P) (hXR : ∀ᵐ ω ∂P, |X ω| ≤ R)
    {g : ℝ → ℝ} {k p : ℕ} {M : ℝ} (hg : ContDiff ℝ (k + 1 : ℕ) g)
    (hM : ∀ t, |t| ≤ R → |iteratedDeriv (k + 1) g t| ≤ M) :
    |∫ ω, X ω ^ p * g (X ω) ∂P - ∑ j ∈ Finset.range (k + 1),
        (j ! : ℝ)⁻¹ * iteratedDeriv j g 0 * ∫ ω, X ω ^ (j + p) ∂P| ≤
      M * ((∫ ω, |X ω| ^ (k + 1 + p) ∂P) / ((k + 1)! : ℝ)) := by
  let poly : ℝ → ℝ := fun x ↦ taylorWithinEval g k univ 0 x
  have hpoly_cont : Continuous poly := by
    simp only [poly, taylor_within_apply, iteratedDerivWithin_univ]; fun_prop
  have hpoly_int := integrable_of_ae_abs_le_continuous hX hXR (g := fun x ↦ x ^ p * poly x)
    ((continuous_pow p).mul hpoly_cont)
  have hg_int := integrable_of_ae_abs_le_continuous hX hXR (g := fun x ↦ x ^ p * g x)
    ((continuous_pow p).mul hg.continuous)
  have hpoly_val : ∫ ω, X ω ^ p * poly (X ω) ∂P =
      ∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ * iteratedDeriv j g 0 * ∫ ω, X ω ^ (j + p) ∂P := by
    have hfun : (fun ω ↦ X ω ^ p * poly (X ω)) = fun ω ↦ ∑ j ∈ Finset.range (k + 1),
        ((j ! : ℝ)⁻¹ * iteratedDeriv j g 0) * X ω ^ (j + p) := funext fun ω ↦ by
      simp only [poly, taylor_within_apply, iteratedDerivWithin_univ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul, sub_zero, pow_add]; ring
    rw [hfun, integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    · intro j _
      exact integrable_of_ae_abs_le_continuous hX hXR
        (g := fun x : ℝ ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j g 0) * x ^ (j + p)) (by fun_prop)
  have habs_int := integrable_of_ae_abs_le_continuous hX hXR
    (g := fun x : ℝ ↦ |x| ^ (k + 1 + p)) (by fun_prop)
  have hbound : ∀ᵐ ω ∂P,
      ‖X ω ^ p * g (X ω) - X ω ^ p * poly (X ω)‖ ≤ M / ((k + 1)! : ℝ) * |X ω| ^ (k + 1 + p) := by
    filter_upwards [hXR] with ω hω
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_pow]
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := k) (M := M) (x₀ := 0)
      (x := X ω) (fun t _ ↦ by exact_mod_cast hg.contDiffAt) fun s hs ↦ by
        refine hM s ?_
        rcases mem_uIcc.mp (uIoo_subset_uIcc_self hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (abs_of_nonneg h1 ▸ h2).trans ((le_abs_self _).trans hω)
        · rw [abs_of_nonpos h2]; exact (neg_le_neg h1).trans ((neg_le_abs _).trans hω)
    simp only [sub_zero] at hrem
    exact (mul_le_mul_of_nonneg_left hrem (pow_nonneg (abs_nonneg _) p)).trans_eq
      (by rw [pow_add]; ring)
  rw [← hpoly_val, ← integral_sub hg_int hpoly_int]
  have hle := norm_integral_le_of_norm_le (habs_int.const_mul (M / ((k + 1)! : ℝ))) hbound
  rw [Real.norm_eq_abs, integral_const_mul] at hle; exact hle.trans_eq (by ring)

/-- **General `L`-order cumulant expansion (real-valued `f`)**: for a centered bounded real random
variable `X` (`∫ X ∂P = 0`, `|X| ≤ R` a.e.) and `f ∈ C^L(ℝ)` with `|f^(L)| ≤ M` on `[-R, R]`. -/
theorem abs_integral_mul_sub_cumulant_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {R M : ℝ} {L : ℕ} {f : ℝ → ℝ}
    (hX : AEStronglyMeasurable X P) (hX0 : ∫ ω, X ω ∂P = 0) (hXR : ∀ᵐ ω ∂P, |X ω| ≤ R)
    (hf : ContDiff ℝ (L : ℕ) f) (hM : ∀ t, |t| ≤ R → |iteratedDeriv L f t| ≤ M) :
    |∫ ω, X ω * f (X ω) ∂P - ∑ ℓ ∈ Finset.Ico 1 L,
        (momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ)) *
          ∫ ω, iteratedDeriv ℓ f (X ω) ∂P| ≤
      M * cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P) := by
  set μ : ℕ → ℝ := fun r ↦ ∫ ω, X ω ^ r ∂P; set m_abs : ℕ → ℝ := fun r ↦ ∫ ω, |X ω| ^ r ∂P
  cases L with
  | zero =>
    simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty, sub_zero,
      cumulantRemainderCoeff_zero]
    have hle := norm_integral_le_of_norm_le
      ((integrable_of_ae_abs_le_continuous hX hXR continuous_abs).const_mul M) (by
        filter_upwards [hXR] with ω hω
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (by simpa [iteratedDeriv_zero] using hM (X ω) hω)
          (abs_nonneg _))
    rw [Real.norm_eq_abs, integral_const_mul] at hle; simpa [m_abs] using hle
  | succ n =>
    have htele := cumulant_taylor_telescope (μ := μ) (by simp [μ]) (by simpa [μ] using hX0)
      (fun k ↦ iteratedDeriv k f 0) (n + 1)
    have hmain := by
      simpa only [pow_one] using
        abs_integral_pow_mul_sub_taylor_of_ae_le hX hXR (k := n) (p := 1) hf hM
    let T_ell : ℕ → ℝ := fun ℓ ↦
      ∑ r ∈ Finset.range (n + 1 - ℓ), (r ! : ℝ)⁻¹ * iteratedDeriv (ℓ + r) f 0 * μ r
    have hderiv_err : ∀ ℓ ∈ Finset.Ico 1 (n + 1),
        |∫ ω, iteratedDeriv ℓ f (X ω) ∂P - T_ell ℓ| ≤
          M * (m_abs (n + 1 - ℓ) / ((n + 1 - ℓ)! : ℝ)) := by
      intro ℓ hℓ; have hℓb := Finset.mem_Ico.mp hℓ; set q : ℕ := n - ℓ
      have hq_add : (q + 1) + ℓ = n + 1 := by omega
      have hq_sub : n + 1 - ℓ = q + 1 := by omega
      have herr := abs_integral_pow_mul_sub_taylor_of_ae_le hX hXR (k := q) (p := 0)
        (contDiff_iteratedDeriv_add (hq_add ▸ hf)) fun t ht ↦ by
          rw [iteratedDeriv_comp_iteratedDeriv, hq_add]; exact hM t ht
      simp only [pow_zero, one_mul, add_zero] at herr
      have hsum_eq :
          ∑ r ∈ Finset.range (q + 1), (r ! : ℝ)⁻¹ * iteratedDeriv r (iteratedDeriv ℓ f) 0 * μ r =
            T_ell ℓ := by
        simp only [T_ell, hq_sub]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [iteratedDeriv_comp_iteratedDeriv, add_comm r ℓ]
      rwa [hq_sub, ← hsum_eq]
    have hdecomp :
        ∫ ω, X ω * f (X ω) ∂P - ∑ ℓ ∈ Finset.Ico 1 (n + 1),
            (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) * ∫ ω, iteratedDeriv ℓ f (X ω) ∂P =
        (∫ ω, X ω * f (X ω) ∂P -
          ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ * iteratedDeriv k f 0 * μ (k + 1)) +
        ∑ ℓ ∈ Finset.Ico 1 (n + 1), (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) *
            (T_ell ℓ - ∫ ω, iteratedDeriv ℓ f (X ω) ∂P) := by
      rw [htele, show ∑ ℓ ∈ Finset.Ico 1 (n + 1),
          (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) * (T_ell ℓ - ∫ ω, iteratedDeriv ℓ f (X ω) ∂P) =
        (∑ ℓ ∈ Finset.Ico 1 (n + 1), (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) * T_ell ℓ) -
          ∑ ℓ ∈ Finset.Ico 1 (n + 1),
            (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) * ∫ ω, iteratedDeriv ℓ f (X ω) ∂P by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _]; ring
    rw [hdecomp, cumulantRemainderCoeff_def, mul_add, Finset.mul_sum]
    refine (abs_add_le _ _).trans (add_le_add hmain
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)))
    rw [abs_mul, abs_div, Nat.abs_cast, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (hderiv_err ℓ hℓ)
      (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by ring)

/-- **General `L`-order cumulant expansion (complex-valued `f`)**: sharp constant-`1` complex
version obtained via unit-vector real-part projection. -/
theorem norm_integral_mul_sub_cumulant_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {R M : ℝ} {L : ℕ} {f : ℝ → ℂ}
    (hX : AEStronglyMeasurable X P) (hX0 : ∫ ω, X ω ∂P = 0) (hXR : ∀ᵐ ω ∂P, |X ω| ≤ R)
    (hf : ContDiff ℝ (L : ℕ) f) (hM : ∀ t, |t| ≤ R → ‖iteratedDeriv L f t‖ ≤ M) :
    ‖∫ ω, (X ω : ℂ) * f (X ω) ∂P - ∑ ℓ ∈ Finset.Ico 1 L,
        ((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ f (X ω) ∂P‖ ≤
      M * cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P) := by
  set μ : ℕ → ℝ := fun r ↦ ∫ ω, X ω ^ r ∂P
  set Z : ℂ := ∫ ω, (X ω : ℂ) * f (X ω) ∂P - ∑ ℓ ∈ Finset.Ico 1 L,
    ((momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ) : ℝ) : ℂ) * ∫ ω, iteratedDeriv ℓ f (X ω) ∂P
  have hR_nn : 0 ≤ R := by obtain ⟨ω, hω⟩ := hXR.exists; exact (abs_nonneg _).trans hω
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR_nn))
  by_cases hZ : Z = 0
  · rw [hZ, norm_zero]
    exact mul_nonneg hM_nn (cumulantRemainderCoeff_nonneg L μ fun r ↦
      integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) r)
  let u : ℂ := star Z / (‖Z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z)]
    exact div_self (norm_ne_zero_iff.mpr hZ)
  let L_u : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ u)
  have hL_u_Z : L_u Z = ‖Z‖ := by
    have hn : (‖Z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZ)
    have hmul : u * Z = (‖Z‖ : ℂ) := by
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']; field_simp [hn]
    change (u * Z).re = ‖Z‖; rw [hmul, Complex.ofReal_re]
  let g : ℝ → ℝ := L_u ∘ f
  have hg_deriv (k : ℕ) (hk : k ≤ L) (t : ℝ) : iteratedDeriv k g t = L_u (iteratedDeriv k f t) :=
    L_u.iteratedDeriv_comp_left hf.contDiffAt (by exact_mod_cast hk)
  have hg_bound : ∀ t, |t| ≤ R → |iteratedDeriv L g t| ≤ M := fun t ht ↦ by
    rw [hg_deriv L le_rfl t]; change |(u * iteratedDeriv L f t).re| ≤ M
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu_norm, one_mul]; exact hM t ht)
  have hf_int := integrable_of_ae_abs_le_continuous hX hXR (g := fun t : ℝ ↦ (t : ℂ) * f t)
    (Complex.continuous_ofReal.mul hf.continuous)
  have hZ_eq : L_u Z = ∫ ω, X ω * g (X ω) ∂P - ∑ ℓ ∈ Finset.Ico 1 L,
      (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) * ∫ ω, iteratedDeriv ℓ g (X ω) ∂P := by
    simp only [Z, map_sub, map_sum]; congr 1
    · rw [← L_u.integral_comp_comm hf_int]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [show (X ω : ℂ) * f (X ω) = X ω • f (X ω) from (Complex.real_smul ..).symm,
        map_smul, smul_eq_mul]; rfl
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ_le : ℓ ≤ L := (Finset.mem_Ico.mp hℓ).2.le
      have hint_ℓ := integrable_of_ae_abs_le_continuous hX hXR
        (hf.continuous_iteratedDeriv ℓ (by exact_mod_cast hℓ_le))
      rw [show ((momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ f (X ω) ∂P =
          (momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ)) • ∫ ω, iteratedDeriv ℓ f (X ω) ∂P
        from (Complex.real_smul ..).symm, map_smul, smul_eq_mul, ← L_u.integral_comp_comm hint_ℓ]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ (hg_deriv ℓ hℓ_le (X ω)).symm)
  have hreal := abs_integral_mul_sub_cumulant_sum_le hX hX0 hXR (L_u.contDiff.comp hf) hg_bound
  rwa [← hZ_eq, hL_u_Z, abs_of_nonneg (norm_nonneg Z)] at hreal

/-- **Independent-background `L`-order cumulant expansion on a product space `P_X.prod P_bg`**:
supports a background-dependent integrable derivative bound `M : β → ℝ`. -/
theorem norm_integral_prod_mul_sub_cumulant_sum_le {β : Type*} [MeasurableSpace β]
    {P_X : Measure ℝ} {P_bg : Measure β} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_bg]
    {R : ℝ} {L : ℕ} {f : ℝ × β → ℂ} {M : β → ℝ}
    (hX0 : ∫ x, x ∂P_X = 0) (hXR : ∀ᵐ x ∂P_X, |x| ≤ R)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ) (fun s ↦ f (s, y)))
    (hf_int : Integrable (fun p : ℝ × β ↦ (p.1 : ℂ) * f p) (P_X.prod P_bg))
    (hderiv_int : ∀ ℓ ∈ Finset.Ico 1 L,
      Integrable (fun p : ℝ × β ↦ iteratedDeriv ℓ (fun s ↦ f (s, p.2)) p.1) (P_X.prod P_bg))
    (hM_int : Integrable M P_bg)
    (hM : ∀ y, ∀ t, |t| ≤ R → ‖iteratedDeriv L (fun s ↦ f (s, y)) t‖ ≤ M y) :
    ‖∫ p : ℝ × β, (p.1 : ℂ) * f p ∂(P_X.prod P_bg) - ∑ ℓ ∈ Finset.Ico 1 L,
        ((momentCumulant (fun r ↦ ∫ x, x ^ r ∂P_X) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ p : ℝ × β, iteratedDeriv ℓ (fun s ↦ f (s, p.2)) p.1 ∂(P_X.prod P_bg)‖ ≤
      (∫ y, M y ∂P_bg) *
        cumulantRemainderCoeff L (fun r ↦ ∫ x, x ^ r ∂P_X) (fun r ↦ ∫ x, |x| ^ r ∂P_X) := by
  set μ : ℕ → ℝ := fun r ↦ ∫ x, x ^ r ∂P_X
  set C_rem : ℝ := cumulantRemainderCoeff L μ (fun r ↦ ∫ x, |x| ^ r ∂P_X)
  have hterm_int (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 L) :
      Integrable (fun y ↦ ((momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ) : ℝ) : ℂ) *
        ∫ x, iteratedDeriv ℓ (fun s ↦ f (s, y)) x ∂P_X) P_bg :=
    ((hderiv_int ℓ hℓ).integral_prod_right).const_mul _
  have hsum_fub :
      ∑ ℓ ∈ Finset.Ico 1 L, ((momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ) : ℝ) : ℂ) *
          ∫ p : ℝ × β, iteratedDeriv ℓ (fun s ↦ f (s, p.2)) p.1 ∂(P_X.prod P_bg) =
      ∫ y, ∑ ℓ ∈ Finset.Ico 1 L, ((momentCumulant μ (ℓ + 1) / (ℓ ! : ℝ) : ℝ) : ℂ) *
          ∫ x, iteratedDeriv ℓ (fun s ↦ f (s, y)) x ∂P_X ∂P_bg := by
    rw [integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [integral_const_mul, integral_prod_symm _ (hderiv_int ℓ hℓ)]
  rw [integral_prod_symm _ hf_int, hsum_fub,
    ← integral_sub hf_int.integral_prod_right (integrable_finsetSum _ hterm_int)]
  have hle := norm_integral_le_of_norm_le (hM_int.mul_const C_rem) (Eventually.of_forall fun y ↦
    norm_integral_mul_sub_cumulant_sum_le (X := (id : ℝ → ℝ)) (P := P_X)
      aestronglyMeasurable_id hX0 hXR (hf_cd y) (hM y))
  rwa [integral_mul_const] at hle

/-- **Independent-background `L`-order cumulant expansion on `(Ω, P)`** for independent
`X : Ω → ℝ` and `Y : Ω → β`. -/
theorem norm_integral_indep_mul_sub_cumulant_sum_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → β} {R : ℝ} {L : ℕ} {f : ℝ × β → ℂ} {M : β → ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hXR : ∀ᵐ ω ∂P, |X ω| ≤ R)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ) (fun s ↦ f (s, y)))
    (hf_int : Integrable (fun p : ℝ × β ↦ (p.1 : ℂ) * f p) ((P.map X).prod (P.map Y)))
    (hderiv_int : ∀ ℓ ∈ Finset.Ico 1 L,
      Integrable (fun p : ℝ × β ↦ iteratedDeriv ℓ (fun s ↦ f (s, p.2)) p.1)
        ((P.map X).prod (P.map Y)))
    (hM_int : Integrable M (P.map Y))
    (hM : ∀ y, ∀ t, |t| ≤ R → ‖iteratedDeriv L (fun s ↦ f (s, y)) t‖ ≤ M y) :
    ‖∫ ω, (X ω : ℂ) * f (X ω, Y ω) ∂P - ∑ ℓ ∈ Finset.Ico 1 L,
        ((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun s ↦ f (s, Y ω)) (X ω) ∂P‖ ≤
      (∫ ω, M (Y ω) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P) := by
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).mp hXY
  have hXYm : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := (hXm.prodMk hYm).aemeasurable
  have hX0' : ∫ x, x ∂(P.map X) = 0 := by
    simpa only [id_eq] using (integral_map hXm.aemeasurable aestronglyMeasurable_id).trans hX0
  have hXR' : ∀ᵐ x ∂(P.map X), |x| ≤ R :=
    (ae_map_iff hXm.aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr hXR
  have hμ_eq : (fun r ↦ ∫ x, x ^ r ∂(P.map X)) = fun r ↦ ∫ ω, X ω ^ r ∂P := funext fun r ↦
    integral_map hXm.aemeasurable (continuous_pow r).aestronglyMeasurable
  have hmabs_eq : (fun r ↦ ∫ x, |x| ^ r ∂(P.map X)) = fun r ↦ ∫ ω, |X ω| ^ r ∂P := funext fun r ↦
    integral_map hXm.aemeasurable (continuous_abs.pow r).aestronglyMeasurable
  have hmain := norm_integral_prod_mul_sub_cumulant_sum_le hX0' hXR' hf_cd hf_int hderiv_int
    hM_int hM
  rw [← hprod, integral_map hXYm (hprod ▸ hf_int.aestronglyMeasurable), hμ_eq, hmabs_eq,
    integral_map hYm.aemeasurable hM_int.aestronglyMeasurable] at hmain
  have hsum_congr :
      ∑ ℓ ∈ Finset.Ico 1 L,
        ((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ ! : ℝ) : ℝ) : ℂ) *
          ∫ p : ℝ × β, iteratedDeriv ℓ (fun s ↦ f (s, p.2)) p.1 ∂(P.map fun ω ↦ (X ω, Y ω)) =
      ∑ ℓ ∈ Finset.Ico 1 L,
        ((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ ! : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun s ↦ f (s, Y ω)) (X ω) ∂P :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [integral_map hXYm (hprod ▸ (hderiv_int ℓ hℓ).aestronglyMeasurable)]
  rwa [hsum_congr] at hmain

private lemma integrable_abs_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) (gaussianReal 0 v) := by
  simpa only [id_eq, Real.norm_eq_abs] using
    (memLp_id_gaussianReal' (μ := 0) (v := v) k (by simp)).integrable_norm_pow'

/-- **Exact complex Gaussian Stein integration by parts**: for `f ∈ C^1(ℝ, ℂ)` of polynomial growth
with polynomial-growth derivative, `∫ t, t * f t ∂N(0, v) = v * ∫ t, f'(t) ∂N(0, v)`. -/
theorem integral_mul_eq_var_mul_integral_deriv_gaussianReal (v : ℝ≥0) {f : ℝ → ℂ} {C : ℝ} {m : ℕ}
    (hf : ContDiff ℝ 1 f) (hf_grow : ∀ t, ‖f t‖ ≤ C * (1 + |t| ^ m))
    (hdf_grow : ∀ t, ‖deriv f t‖ ≤ C * (1 + |t| ^ m)) :
    ∫ t, (t : ℂ) * f t ∂(gaussianReal 0 v) = (v : ℂ) * ∫ t, deriv f t ∂(gaussianReal 0 v) := by
  have h1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 v) := by
    simpa only [pow_one] using integrable_abs_pow_gaussianReal v 1
  have hxf : Integrable (fun t : ℝ ↦ (t - 0) • f t) (gaussianReal 0 v) := by
    refine ((h1.add (integrable_abs_pow_gaussianReal v (m + 1))).const_mul C).mono'
      (((continuous_id.sub continuous_const).smul hf.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [sub_zero, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf_grow t) (abs_nonneg t)).trans_eq
      (by dsimp only [Pi.add_apply]; rw [pow_succ']; ring)
  have hdf : Integrable (deriv f) (gaussianReal 0 v) :=
    (((integrable_const (1 : ℝ)).add (integrable_abs_pow_gaussianReal v m)).const_mul C).mono'
      (hf.continuous_deriv le_rfl).aestronglyMeasurable (Eventually.of_forall hdf_grow)
  simpa only [sub_zero, Complex.real_smul] using
    TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
      0 v f (hf.differentiable one_ne_zero) hxf hdf

/-- **Gaussian Stein integration by parts with independent background** on
`(gaussianReal 0 v).prod P_bg`. -/
theorem integral_prod_mul_eq_var_mul_integral_deriv_gaussian {β : Type*} [MeasurableSpace β]
    (v : ℝ≥0) {P_bg : Measure β} [IsProbabilityMeasure P_bg] {f : ℝ × β → ℂ}
    (hf_diff : ∀ y, Differentiable ℝ (fun s ↦ f (s, y)))
    (hf_int : Integrable (fun p : ℝ × β ↦ (p.1 : ℂ) * f p) ((gaussianReal 0 v).prod P_bg))
    (hdf_int : Integrable (fun p : ℝ × β ↦ deriv (fun s ↦ f (s, p.2)) p.1)
      ((gaussianReal 0 v).prod P_bg)) :
    ∫ p : ℝ × β, (p.1 : ℂ) * f p ∂((gaussianReal 0 v).prod P_bg) =
      (v : ℂ) * ∫ p : ℝ × β, deriv (fun s ↦ f (s, p.2)) p.1 ∂((gaussianReal 0 v).prod P_bg) := by
  rw [integral_prod_symm _ hf_int, integral_prod_symm _ hdf_int, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf_int.prod_left_ae, hdf_int.prod_left_ae] with y hyf hydf
  simpa only [sub_zero, Complex.real_smul] using
    TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
      0 v (fun s ↦ f (s, y)) (hf_diff y) (by simpa only [sub_zero, Complex.real_smul] using hyf)
      hydf

/-- **Gaussian Stein integration by parts on `(Ω, P)`** for a centered Gaussian `X` independent of
background `Y`. -/
theorem integral_indep_mul_eq_var_mul_integral_deriv_gaussian {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → β} (v : ℝ≥0) {f : ℝ × β → ℂ}
    (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hXlaw : P.map X = gaussianReal 0 v)
    (hf_diff : ∀ y, Differentiable ℝ (fun s ↦ f (s, y)))
    (hf_int : Integrable (fun p : ℝ × β ↦ (p.1 : ℂ) * f p) ((gaussianReal 0 v).prod (P.map Y)))
    (hdf_int : Integrable (fun p : ℝ × β ↦ deriv (fun s ↦ f (s, p.2)) p.1)
      ((gaussianReal 0 v).prod (P.map Y))) :
    ∫ ω, (X ω : ℂ) * f (X ω, Y ω) ∂P =
      (v : ℂ) * ∫ ω, deriv (fun s ↦ f (s, Y ω)) (X ω) ∂P := by
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (gaussianReal 0 v).prod (P.map Y) := by
    rw [← hXlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).mp hXY
  have hXYm : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := (hXm.prodMk hYm).aemeasurable
  rw [show ∫ ω, (X ω : ℂ) * f (X ω, Y ω) ∂P =
        ∫ p : ℝ × β, (p.1 : ℂ) * f p ∂((gaussianReal 0 v).prod (P.map Y)) by
      rw [← hprod, integral_map hXYm (hprod ▸ hf_int.aestronglyMeasurable)],
    show ∫ ω, deriv (fun s ↦ f (s, Y ω)) (X ω) ∂P =
        ∫ p : ℝ × β, deriv (fun s ↦ f (s, p.2)) p.1 ∂((gaussianReal 0 v).prod (P.map Y)) by
      rw [← hprod, integral_map hXYm (hprod ▸ hdf_int.aestronglyMeasurable)]]
  exact integral_prod_mul_eq_var_mul_integral_deriv_gaussian v hf_diff hf_int hdf_int

end MomentCumulant

/-! ### Section 2: Deterministic Hermitian Resolvent Identities, Ward Bounds, and Stability -/
section ResolventWardAndStability
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Row Ward identity** for `G = (A - z • 1)⁻¹`: `∑ k, ‖G a k‖ ^ 2 = (G a a).im / z.im`. -/
theorem sum_norm_sq_resolvent_apply_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (a : n) :
    ∑ k, ‖(A - z • 1)⁻¹ a k‖ ^ 2 = ((A - z • 1)⁻¹ a a).im / z.im := by
  simpa using hA.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hz.ne') a

/-- **Column Ward identity** for `G = (A - z • 1)⁻¹`: `∑ k, ‖G k a‖ ^ 2 = (G a a).im / z.im`. -/
theorem sum_norm_sq_resolvent_apply_col_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (a : n) :
    ∑ k, ‖(A - z • 1)⁻¹ k a‖ ^ 2 = ((A - z • 1)⁻¹ a a).im / z.im := by
  have hconj (k : n) : ‖(A - z • 1)⁻¹ k a‖ = ‖(A - conj z • 1)⁻¹ a k‖ := by
    rw [← hA.conjTranspose_inv_sub_smul_one z, Matrix.conjTranspose_apply, norm_star]
  have hrow := hA.sum_norm_inv_sub_smul_one_apply_sq (z := conj z) (by simpa using hz.ne') a
  simp only [RCLike.im_eq_complex_im, conj_im] at hrow
  have hdiag : ((A - conj z • 1)⁻¹ a a).im = -((A - z • 1)⁻¹ a a).im := by
    rw [← hA.conjTranspose_inv_sub_smul_one z, Matrix.conjTranspose_apply,
      Complex.star_def, conj_im]
  simp_rw [hconj]; rw [hrow, hdiag, neg_div_neg_eq]

private lemma im_resolvent_diag_pos {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (a : n) : 0 < ((A - z • 1)⁻¹ a a).im := by
  simpa using hA.im_inv_sub_smul_one_apply_self_pos (z := z) (by simpa using hz) a

/-- **Global Ward / Hilbert–Schmidt identity**: `∑ a, ∑ k, ‖G a k‖ ^ 2 = (G.trace).im / z.im`. -/
theorem sum_sum_norm_sq_resolvent_apply_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ a, ∑ k, ‖(A - z • 1)⁻¹ a k‖ ^ 2 = ((A - z • 1)⁻¹.trace).im / z.im := by
  simp_rw [sum_norm_sq_resolvent_apply_eq hA hz, ← Finset.sum_div]
  congr 1; simp [Matrix.trace, Matrix.diag]

/-- Normalized-trace form of the global Ward identity. -/
theorem sum_sum_norm_sq_resolvent_apply_eq_normalized {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    ∑ a, ∑ k, ‖(A - z • 1)⁻¹ a k‖ ^ 2 =
      (Fintype.card n : ℝ) * ((Fintype.card n : ℝ)⁻¹ * ((A - z • 1)⁻¹.trace).im) / z.im := by
  rw [sum_sum_norm_sq_resolvent_apply_eq hA hz]
  by_cases hcard : Fintype.card n = 0
  · have htr : (A - z • 1)⁻¹.trace = 0 := by
      rw [Matrix.trace]
      exact Finset.sum_eq_zero fun i _ ↦ absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)
    simp [htr]
  · have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard; field_simp [hne]

private lemma norm_resolvent_mul_resolvent_pair_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (a b : n) :
    ‖((A - z₁ • 1)⁻¹ * (A - z₂ • 1)⁻¹) a b‖ ≤
      Real.sqrt ((((A - z₁ • 1)⁻¹ a a).im / z₁.im) * (((A - z₂ • 1)⁻¹ b b).im / z₂.im)) := by
  calc ‖((A - z₁ • 1)⁻¹ * (A - z₂ • 1)⁻¹) a b‖
      = ‖∑ k, (A - z₁ • 1)⁻¹ a k * (A - z₂ • 1)⁻¹ k b‖ := by rw [Matrix.mul_apply]
    _ ≤ ∑ k, ‖(A - z₁ • 1)⁻¹ a k * (A - z₂ • 1)⁻¹ k b‖ := norm_sum_le _ _
    _ = ∑ k, ‖(A - z₁ • 1)⁻¹ a k‖ * ‖(A - z₂ • 1)⁻¹ k b‖ := by simp_rw [norm_mul]
    _ ≤ Real.sqrt (∑ k, ‖(A - z₁ • 1)⁻¹ a k‖ ^ 2) *
          Real.sqrt (∑ k, ‖(A - z₂ • 1)⁻¹ k b‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt ((((A - z₁ • 1)⁻¹ a a).im / z₁.im) * (((A - z₂ • 1)⁻¹ b b).im / z₂.im)) := by
        rw [sum_norm_sq_resolvent_apply_eq hA hz₁ a, sum_norm_sq_resolvent_apply_col_eq hA hz₂ b,
          ← Real.sqrt_mul (div_nonneg (im_resolvent_diag_pos hA hz₁ a).le hz₁.le)]

/-- **Cauchy–Schwarz + Ward entrywise bound on `G * G`**. -/
theorem norm_resolvent_mul_resolvent_apply_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (a b : n) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a b‖ ≤
      Real.sqrt (((A - z • 1)⁻¹ a a).im * ((A - z • 1)⁻¹ b b).im) / z.im := by
  have ha := im_resolvent_diag_pos hA hz a; have hb := im_resolvent_diag_pos hA hz b
  refine (norm_resolvent_mul_resolvent_pair_le hA hz hz a b).trans_eq ?_
  rw [show (((A - z • 1)⁻¹ a a).im / z.im) * (((A - z • 1)⁻¹ b b).im / z.im) =
      (((A - z • 1)⁻¹ a a).im * ((A - z • 1)⁻¹ b b).im) / z.im ^ 2 by ring,
    Real.sqrt_div (mul_nonneg ha.le hb.le), Real.sqrt_sq hz.le]

private lemma sum_norm_sq_inv_eig_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ j, ‖((hA.eigenvalues j : ℂ) - z)⁻¹‖ ^ 2 = ((A - z • 1)⁻¹.trace).im / z.im := by
  have htr := hA.trace_inv_sub_smul_one (z := z)
    (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne'))
  simp only [RCLike.ofReal_eq_complex_ofReal] at htr
  have him : ((A - z • 1)⁻¹.trace).im = z.im * ∑ j, ‖((hA.eigenvalues j : ℂ) - z)⁻¹‖ ^ 2 := by
    rw [htr, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
      Complex.normSq_eq_norm_sq, norm_inv, inv_pow, div_eq_mul_inv]
  rw [him, mul_div_cancel_left₀ _ hz.ne']

private lemma norm_inv_eig_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (j : n) : ‖((hA.eigenvalues j : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]
  have him := Complex.abs_im_le_norm ((hA.eigenvalues j : ℂ) - z)
  exact inv_anti₀ hz (by simpa [abs_of_pos hz] using him)

/-- **Hilbert–Schmidt bound for `G * G`**: `∑ a, ∑ b, ‖(G * G) a b‖ ^ 2 ≤ (G.trace).im / z.im^3`. -/
theorem sum_sum_norm_sq_resolvent_mul_resolvent_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ a, ∑ b, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a b‖ ^ 2 ≤
      ((A - z • 1)⁻¹.trace).im / z.im ^ 3 := by
  let d : n → ℂ := fun j ↦ ((hA.eigenvalues j : ℂ) - z)⁻¹; let G := (A - z • 1)⁻¹
  have hG_diag : G = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal d) :=
    hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne'))
  have hG2_diag : G * G =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal fun j ↦ d j ^ 2) := by
    rw [hG_diag, ← map_mul, Matrix.diagonal_mul_diagonal]; congr 1; ext j; simp [sq]
  have hHS_eq : ((∑ a, ∑ b, ‖(G * G) a b‖ ^ 2 : ℝ) : ℂ) = ((G * G) * (G * G)ᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have htr_eq : ((G * G) * (G * G)ᴴ).trace = ∑ j, ((‖d j‖ ^ 4 : ℝ) : ℂ) := by
    have hstar : (G * G)ᴴ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ star (d j ^ 2)) := by
      rw [hG2_diag, ← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose]; rfl
    rw [hstar, hG2_diag, ← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.star_def, Complex.mul_conj', norm_pow, ← Complex.ofReal_pow, ← pow_mul]
  have hsum_eq : ∑ a, ∑ b, ‖(G * G) a b‖ ^ 2 = ∑ j, ‖d j‖ ^ 4 :=
    Complex.ofReal_injective (by rw [hHS_eq, htr_eq, Complex.ofReal_sum])
  rw [show (A - z • 1)⁻¹ = G from rfl, hsum_eq]
  calc ∑ j, ‖d j‖ ^ 4
      ≤ ∑ j, (z.im⁻¹) ^ 2 * ‖d j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hdj2 : ‖d j‖ ^ 2 ≤ (z.im⁻¹) ^ 2 := by have := norm_inv_eig_le hA hz j; gcongr
        exact (show ‖d j‖ ^ 4 = ‖d j‖ ^ 2 * ‖d j‖ ^ 2 by ring) ▸
          mul_le_mul_of_nonneg_right hdj2 (sq_nonneg _)
    _ = (z.im⁻¹) ^ 2 * ((G.trace).im / z.im) := by
        rw [← Finset.mul_sum, sum_norm_sq_inv_eig_eq hA hz]
    _ = (G.trace).im / z.im ^ 3 := by field_simp [hz.ne']

/-- **Trace bound for `G^3`**: `‖(G * G * G).trace‖ ≤ (G.trace).im / z.im ^ 2`. -/
theorem norm_trace_resolvent_pow_three_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹ * (A - z • 1)⁻¹).trace‖ ≤
      ((A - z • 1)⁻¹.trace).im / z.im ^ 2 := by
  let d : n → ℂ := fun j ↦ ((hA.eigenvalues j : ℂ) - z)⁻¹; let G := (A - z • 1)⁻¹
  have hG_diag : G = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal d) :=
    hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne'))
  have htr3 : (G * G * G).trace = ∑ j, d j ^ 3 := by
    have hG3 : G * G * G =
        Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal fun j ↦ d j ^ 3) := by
      rw [hG_diag, ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; simp [pow_succ]
    rw [hG3, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal]
  rw [show (A - z • 1)⁻¹ = G from rfl, htr3]
  calc ‖∑ j, d j ^ 3‖
      ≤ ∑ j, ‖d j ^ 3‖ := norm_sum_le _ _
    _ = ∑ j, ‖d j‖ ^ 3 := by simp_rw [norm_pow]
    _ ≤ ∑ j, z.im⁻¹ * ‖d j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        (show ‖d j‖ ^ 3 = ‖d j‖ * ‖d j‖ ^ 2 by ring) ▸
          mul_le_mul_of_nonneg_right (norm_inv_eig_le hA hz j) (sq_nonneg _)
    _ = z.im⁻¹ * ((G.trace).im / z.im) := by rw [← Finset.mul_sum, sum_norm_sq_inv_eig_eq hA hz]
    _ = (G.trace).im / z.im ^ 2 := by field_simp [hz.ne']

/-- **Monotonicity of diagonal imaginary parts in `η`**: for `0 < η' ≤ η`,
`(G(E + i η') a a).im ≤ (η / η') * (G(E + i η) a a).im`. -/
theorem im_resolvent_diag_mono_im {A : Matrix n n ℂ} (hA : A.IsHermitian) {E η η' : ℝ}
    (hη' : 0 < η') (hle : η' ≤ η) (a : n) :
    ((A - ((E : ℂ) + Complex.I * (η' : ℂ)) • 1)⁻¹ a a).im ≤
      (η / η') * ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ a a).im := by
  have hη : 0 < η := hη'.trans_le hle
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ); let z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
  have hdiag_im (w : ℂ) (hw : 0 < w.im) : ((A - w • 1)⁻¹ a a).im =
      ∑ k, ‖(hA.eigenvectorUnitary : Matrix n n ℂ) a k‖ ^ 2 *
        (w.im / ((hA.eigenvalues k - w.re) ^ 2 + w.im ^ 2)) := by
    have hap := hA.inv_sub_smul_one_apply (z := w)
      (hA.notMem_spectrum_of_im_ne_zero (by simpa using hw.ne')) a a
    simp only [RCLike.ofReal_eq_complex_ofReal] at hap
    rw [hap, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set u : ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) a k
    rw [show u * ((hA.eigenvalues k : ℂ) - w)⁻¹ * star u =
        ((‖u‖ ^ 2 : ℝ) : ℂ) * ((hA.eigenvalues k : ℂ) - w)⁻¹ by
        rw [mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      Complex.im_ofReal_mul, Complex.inv_im, Complex.sub_im, Complex.ofReal_im,
      zero_sub, neg_neg, Complex.normSq_apply]; simp [sq]
  rw [hdiag_im z' (by simpa [z'] using hη'), hdiag_im z (by simpa [z] using hη), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [show z.im = η by simp [z], show z'.im = η' by simp [z'], show z.re = E by simp [z],
    show z'.re = E by simp [z'], mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (hA.eigenvalues k - E), mul_le_mul_of_nonneg_left hle hη'.le,
    mul_le_mul_of_nonneg_right hle hη.le]

/-- **Sharp `η`-increment continuity bound for resolvent entries** (`0 < η' ≤ η`). -/
theorem norm_resolvent_apply_sub_mono_im {A : Matrix n n ℂ} (hA : A.IsHermitian) {E η η' : ℝ}
    (hη' : 0 < η') (hle : η' ≤ η) (a b : n) :
    ‖(A - ((E : ℂ) + Complex.I * (η' : ℂ)) • 1)⁻¹ a b -
        (A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ a b‖ ≤
      ((η - η') / η') *
        Real.sqrt (((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ a a).im *
          ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ b b).im) := by
  have hη : 0 < η := hη'.trans_le hle
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ); let z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
  have hz : 0 < z.im := by simpa [z] using hη
  have hz' : 0 < z'.im := by simpa [z'] using hη'
  have hres := hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq (z := z') (w := z)
    (by simpa using hz'.ne') (by simpa using hz.ne')
  have hdiff_norm : ‖z' - z‖ = η - η' := by
    rw [show z' - z = Complex.I * ((η' - η : ℝ) : ℂ) by simp [z, z']; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hprod : ‖((A - z' • 1)⁻¹ * (A - z • 1)⁻¹) a b‖ ≤
      Real.sqrt (((A - z • 1)⁻¹ a a).im * ((A - z • 1)⁻¹ b b).im) / η' := by
    have ha := im_resolvent_diag_pos hA hz a; have hb := im_resolvent_diag_pos hA hz b
    have hmono := im_resolvent_diag_mono_im hA (E := E) hη' hle a
    refine (norm_resolvent_mul_resolvent_pair_le hA hz' hz a b).trans ?_
    rw [show z'.im = η' by simp [z'], show z.im = η by simp [z]]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmono hη'.le) (div_nonneg hb.le hη.le))).trans_eq ?_
    rw [show ((η / η') * ((A - z • 1)⁻¹ a a).im / η') * (((A - z • 1)⁻¹ b b).im / η) =
        ((A - z • 1)⁻¹ a a).im * ((A - z • 1)⁻¹ b b).im / η' ^ 2 by field_simp [hη.ne', hη'.ne'],
      Real.sqrt_div (mul_nonneg ha.le hb.le), Real.sqrt_sq hη'.le]
  have hentry : (A - z' • 1)⁻¹ a b - (A - z • 1)⁻¹ a b =
      (z' - z) * ((A - z' • 1)⁻¹ * (A - z • 1)⁻¹) a b := by
    simpa [Matrix.sub_apply, Matrix.smul_apply] using congrFun (congrFun hres a) b
  change ‖(A - z' • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤ _
  rw [hentry, norm_mul, hdiff_norm]
  exact (mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hle)).trans_eq (by ring)

/-- **Spectral-parameter Lipschitz bound** for Hermitian resolvent entries. -/
theorem norm_resolvent_apply_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (a b : n) :
    ‖(A - z₁ • 1)⁻¹ a b - (A - z₂ • 1)⁻¹ a b‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
  have h := hA.norm_inv_sub_smul_one_apply_sub_inv_sub_smul_one_apply_le hA
    (by simpa using hz₁.ne') (by simpa using hz₂.ne') a b
  simp only [sub_self, norm_zero, zero_add, RCLike.im_eq_complex_im, abs_of_pos hz₁,
    abs_of_pos hz₂] at h
  exact h.trans_eq (by field_simp [hz₁.ne', hz₂.ne'])

private lemma sum_rankTwo_mul {B : Matrix n n ℂ} {i j : n}
    (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0) (F : n → n → ℂ) :
    ∑ p, ∑ q, B p q * F p q = B i j * F i j + if i ≠ j then B j i * F j i else 0 := by
  let S : Finset (n × n) := {(i, j), (j, i)}
  rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ S)]
  · by_cases hij : i = j
    · subst hij; simp [S]
    · have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
      simp [S, Finset.sum_pair hne, hij]
  · intro ⟨p, q⟩ _ hmem
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or,
      not_and_or] at hmem
    rw [hsupp p q hmem.1 hmem.2, zero_mul]

omit [DecidableEq n] in
private lemma norm_mul_rankTwo_mul_apply_le {X B Y : Matrix n n ℂ} {i j a b : n} {r MX MY : ℝ}
    (hr : 0 ≤ r) (hMX : 0 ≤ MX) (hMY : 0 ≤ MY)
    (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ r) (hBji : ‖B j i‖ ≤ r)
    (hX : ‖X a i‖ ≤ MX ∧ ‖X a j‖ ≤ MX) (hY : ‖Y i b‖ ≤ MY ∧ ‖Y j b‖ ≤ MY) :
    ‖(X * B * Y) a b‖ ≤ 2 * r * MX * MY := by
  classical
  have hprod : (X * B * Y) a b = ∑ p, ∑ q, B p q * (X a p * Y q b) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hprod, sum_rankTwo_mul hsupp]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖B i j * (X a i * Y j b)‖ ≤ r * MX * MY := by
    rw [norm_mul, norm_mul]
    have hm := mul_le_mul hBij (mul_le_mul hX.1 hY.2 (norm_nonneg _) hMX) (by positivity) hr
    linarith
  have h2 : ‖if i ≠ j then B j i * (X a j * Y i b) else 0‖ ≤ r * MX * MY := by
    split_ifs
    · rw [norm_mul, norm_mul]
      have hm := mul_le_mul hBji (mul_le_mul hX.2 hY.1 (norm_nonneg _) hMX) (by positivity) hr
      linarith
    · rw [norm_zero]; positivity
  linarith

/-- **Deterministic rank-2 Woodbury resolvent stability** for any Hermitian perturbation `B`
supported on `{(i, j), (j, i)}` with entries bounded by `r`: when `∀ a b, ‖G a b‖ ≤ M` and
`4 * r * M ≤ 1`, the perturbed resolvent `G_B = (A + B - z • 1)⁻¹` satisfies
`‖G_B a b - G a b‖ ≤ 4 * r * M ^ 2`, `‖G_B a b‖ ≤ 2 * M`, and
`(G_B a a).im ≤ (G a a).im + 4 * r * M ^ 2`. -/
theorem resolvent_rankTwo_stability {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {i j : n} {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ r) (hBji : ‖B j i‖ ≤ r)
    (hG : ∀ a b, ‖(A - z • 1)⁻¹ a b‖ ≤ M) (hsmall : 4 * r * M ≤ 1) :
    (∀ a b, ‖(A + B - z • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤ 4 * r * M ^ 2) ∧
    (∀ a b, ‖(A + B - z • 1)⁻¹ a b‖ ≤ 2 * M) ∧
    (∀ a, ((A + B - z • 1)⁻¹ a a).im ≤ ((A - z • 1)⁻¹ a a).im + 4 * r * M ^ 2) := by
  let G := (A - z • 1)⁻¹; let Gt := (A + B - z • 1)⁻¹
  have hres : Gt - G = -(G * B * Gt) := by
    have h := hA.inv_sub_smul_one_sub_inv_sub_smul_one (hA.add hB) (z := z) (w := z)
      (by simpa using hz) (by simpa using hz)
    rw [show (A + B - A) + (z - z) • (1 : Matrix n n ℂ) = B by simp] at h
    calc Gt - G = -(G - Gt) := by abel
      _ = -(G * B * Gt) := by rw [h]
  have hstep (a b : n) : ‖Gt a b - G a b‖ ≤ 2 * r * M * max ‖Gt i b‖ ‖Gt j b‖ := by
    rw [show Gt a b - G a b = -((G * B * Gt) a b) by
      simpa [Matrix.sub_apply, Matrix.neg_apply] using congrFun (congrFun hres a) b, norm_neg]
    exact norm_mul_rankTwo_mul_apply_le hr hM (le_max_of_le_left (norm_nonneg _)) hsupp hBij hBji
      ⟨hG a i, hG a j⟩ ⟨le_max_left _ _, le_max_right _ _⟩
  have hcol (b : n) : max ‖Gt i b‖ ‖Gt j b‖ ≤ 2 * M := by
    set K := max ‖Gt i b‖ ‖Gt j b‖
    have hK0 : 0 ≤ K := le_max_of_le_left (norm_nonneg _)
    have htri (a : n) : ‖Gt a b‖ ≤ M + 2 * r * M * K := by
      rw [← add_sub_cancel (G a b) (Gt a b)]
      exact (norm_add_le _ _).trans (add_le_add (hG a b) (hstep a b))
    have hK : K ≤ M + 2 * r * M * K := max_le (htri i) (htri j)
    nlinarith
  have hdiff (a b : n) : ‖Gt a b - G a b‖ ≤ 4 * r * M ^ 2 :=
    (hstep a b).trans ((mul_le_mul_of_nonneg_left (hcol b) (by positivity)).trans_eq (by ring))
  refine ⟨hdiff, fun a b ↦ ?_, fun a ↦ ?_⟩
  · change ‖Gt a b‖ ≤ 2 * M
    rw [← add_sub_cancel (G a b) (Gt a b)]
    exact (norm_add_le _ _).trans ((add_le_add (hG a b) (hdiff a b)).trans (by nlinarith))
  · have him := (le_abs_self _).trans (Complex.abs_im_le_norm (Gt a a - G a a))
    rw [Complex.sub_im] at him; linarith [hdiff a a]

omit [Fintype n] in
private lemma symmElementary_supp (i j p q : n)
    (h1 : p ≠ i ∨ q ≠ j) (h2 : p ≠ j ∨ q ≠ i) : Matrix.symmElementary i j p q = 0 := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.symmElementary_self, Matrix.single_apply]
    simp [show ¬ (i = p ∧ i = q) by rintro ⟨rfl, rfl⟩; exact h1.elim (· rfl) (· rfl)]
  · rw [Matrix.symmElementary_of_ne hij, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    simp [show ¬ (i = p ∧ j = q) by rintro ⟨rfl, rfl⟩; exact h1.elim (· rfl) (· rfl),
      show ¬ (j = p ∧ i = q) by rintro ⟨rfl, rfl⟩; exact h2.elim (· rfl) (· rfl)]

omit [Fintype n] in
private lemma skewHermitianElementary_supp (i j p q : n)
    (h1 : p ≠ i ∨ q ≠ j) (h2 : p ≠ j ∨ q ≠ i) : Matrix.skewHermitianElementary i j p q = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.skewHermitianElementary_of_ne hij, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, Matrix.single_apply]
    simp [show ¬ (i = p ∧ j = q) by rintro ⟨rfl, rfl⟩; exact h1.elim (· rfl) (· rfl),
      show ¬ (j = p ∧ i = q) by rintro ⟨rfl, rfl⟩; exact h2.elim (· rfl) (· rfl)]

private lemma resolvent_unit_rankTwo_stability {A Δ : Matrix n n ℂ} (hA : A.IsHermitian)
    (hΔ : Δ.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} {t M : ℝ} (hM : 0 < M)
    (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → Δ p q = 0) (hnorm : ‖Δ‖ ≤ 1)
    (hG : ∀ a b, ‖(A - z • 1)⁻¹ a b‖ ≤ M) (hsmall : 4 * |t| * M ≤ 1 / 2) :
    (∀ a b, ‖(A + t • Δ - z • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤ 16 * |t| * M ^ 2) ∧
    (∀ a b, ‖(A + t • Δ - z • 1)⁻¹ a b‖ ≤ 2 * M) ∧
    (∀ a, ((A + t • Δ - z • 1)⁻¹ a a).im ≤ ((A - z • 1)⁻¹ a a).im + 16 * |t| * M ^ 2) := by
  have hentry (p q : n) : ‖(t • Δ) p q‖ ≤ |t| := by
    rw [Matrix.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg t) ((Matrix.norm_apply_le_l2_opNorm Δ p q).trans hnorm)
  obtain ⟨h1, h2, h3⟩ := resolvent_rankTwo_stability hA (hΔ.smul (by simp [IsSelfAdjoint])) hz
    (abs_nonneg t) hM.le (fun p q hp hq ↦ by simp [hsupp p q hp hq])
    (hentry i j) (hentry j i) hG (by linarith)
  exact ⟨fun a b ↦ (h1 a b).trans (by nlinarith [abs_nonneg t, sq_nonneg M]), h2,
    fun a ↦ (h3 a).trans (by nlinarith [abs_nonneg t, sq_nonneg M])⟩

/-- **Rank-2 stability for `t • symmElementary i j`** when `4 * |t| * M ≤ 1 / 2`. -/
theorem resolvent_symmElementary_stability {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (i j : n) {t M : ℝ} (hM : 0 < M)
    (hG : ∀ a b, ‖(A - z • 1)⁻¹ a b‖ ≤ M) (hsmall : 4 * |t| * M ≤ 1 / 2) :
    (∀ a b, ‖(A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤
        16 * |t| * M ^ 2) ∧
    (∀ a b, ‖(A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b‖ ≤ 2 * M) ∧
    (∀ a, ((A + t • Matrix.symmElementary i j - z • 1)⁻¹ a a).im ≤
        ((A - z • 1)⁻¹ a a).im + 16 * |t| * M ^ 2) :=
  resolvent_unit_rankTwo_stability hA (Matrix.isHermitian_symmElementary i j) hz hM
    (symmElementary_supp i j) (Matrix.l2_opNorm_symmElementary_le_one i j) hG hsmall

/-- **Rank-2 stability for `t • skewHermitianElementary i j`** when `4 * |t| * M ≤ 1 / 2`. -/
theorem resolvent_skewHermitianElementary_stability {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i j : n) {t M : ℝ} (hM : 0 < M)
    (hG : ∀ a b, ‖(A - z • 1)⁻¹ a b‖ ≤ M) (hsmall : 4 * |t| * M ≤ 1 / 2) :
    (∀ a b, ‖(A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤
        16 * |t| * M ^ 2) ∧
    (∀ a b, ‖(A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b‖ ≤ 2 * M) ∧
    (∀ a, ((A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a a).im ≤
        ((A - z • 1)⁻¹ a a).im + 16 * |t| * M ^ 2) :=
  resolvent_unit_rankTwo_stability hA (Matrix.isHermitian_skewHermitianElementary i j) hz hM
    (skewHermitianElementary_supp i j) (Matrix.l2_opNorm_skewHermitianElementary_le_one i j)
    hG hsmall

/-- **Combined real + imaginary rank-2 stability** for `t₁ • S_{ij} + t₂ • A_{ij}`. -/
theorem resolvent_symm_add_skew_stability {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (i j : n) {t₁ t₂ M : ℝ} (hM : 0 < M)
    (hG : ∀ a b, ‖(A - z • 1)⁻¹ a b‖ ≤ M) (hsmall : 4 * (|t₁| + |t₂|) * M ≤ 1) :
    let B := t₁ • Matrix.symmElementary i j + t₂ • Matrix.skewHermitianElementary i j
    (∀ a b, ‖(A + B - z • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤ 4 * (|t₁| + |t₂|) * M ^ 2) ∧
    (∀ a b, ‖(A + B - z • 1)⁻¹ a b‖ ≤ 2 * M) ∧
    (∀ a, ((A + B - z • 1)⁻¹ a a).im ≤ ((A - z • 1)⁻¹ a a).im + 4 * (|t₁| + |t₂|) * M ^ 2) := by
  intro B
  have hB : B.IsHermitian :=
    ((Matrix.isHermitian_symmElementary i j).smul (by simp [IsSelfAdjoint])).add
      ((Matrix.isHermitian_skewHermitianElementary i j).smul (by simp [IsSelfAdjoint]))
  have hentry (p q : n) : ‖B p q‖ ≤ |t₁| + |t₂| := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Matrix.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg t₁)
        ((Matrix.norm_apply_le_l2_opNorm _ p q).trans (Matrix.l2_opNorm_symmElementary_le_one i j))
    · rw [Matrix.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg t₂)
        ((Matrix.norm_apply_le_l2_opNorm _ p q).trans
          (Matrix.l2_opNorm_skewHermitianElementary_le_one i j))
  exact resolvent_rankTwo_stability hA hB hz (add_nonneg (abs_nonneg _) (abs_nonneg _)) hM.le
    (fun p q hp hq ↦ by
      simp [B, symmElementary_supp i j p q hp hq, skewHermitianElementary_supp i j p q hp hq])
    (hentry i j) (hentry j i) hG hsmall

end ResolventWardAndStability

/-! ### Section 3: Coordinate Resolvent Derivatives and Wirtinger Combinations -/
section CoordinateDerivatives
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_single_mul_apply (R : Matrix n n ℂ) (i j a b : n) :
    (R * Matrix.single i j (1 : ℂ) * R) a b = R a i * R j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · simp
  · intro k _ hkj
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hkj], zero_mul]
  · simp

/-- Explicit `k`-th entry derivative at `t = 0`: `(-1)^k k! (G (B G)^k)_{ab}`. -/
theorem iteratedDeriv_resolvent_apply_zero {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) (a b : n) :
    iteratedDeriv k (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) 0 =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) *
        ((A - z • 1)⁻¹ * (B * (A - z • 1)⁻¹) ^ k) a b := by
  have hd := Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz k 0 a b
  rw [Matrix.perturbedResolvent_zero] at hd; simpa only [Matrix.perturbedResolvent_def] using hd

/-- First derivative of a resolvent entry along `symmElementary i i`. -/
theorem deriv_perturbedResolvent_symmElementary_self {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i a b : n) :
    deriv (fun t : ℝ ↦ (A + t • Matrix.symmElementary i i - z • 1)⁻¹ a b) 0 =
      -((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i b) := by
  have hd := iteratedDeriv_resolvent_apply_zero hA (Matrix.isHermitian_symmElementary i i) hz 1 a b
  rw [iteratedDeriv_one] at hd
  rw [hd, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_one_mul,
    Matrix.symmElementary_self, ← Matrix.mul_assoc, mul_single_mul_apply]

/-- First derivative of a resolvent entry along `symmElementary i j` (`i ≠ j`). -/
theorem deriv_perturbedResolvent_symmElementary_of_ne {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ (A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b) 0 =
      -((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ j b + (A - z • 1)⁻¹ a j * (A - z • 1)⁻¹ i b) := by
  have hd := iteratedDeriv_resolvent_apply_zero hA (Matrix.isHermitian_symmElementary i j) hz 1 a b
  rw [iteratedDeriv_one] at hd
  rw [hd, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_one_mul,
    Matrix.symmElementary_of_ne hij, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.add_apply, mul_single_mul_apply, mul_single_mul_apply]

/-- First derivative of a resolvent entry along `skewHermitianElementary i j` (`i ≠ j`). -/
theorem deriv_perturbedResolvent_skewHermitianElementary_of_ne {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ (A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b) 0 =
      -(Complex.I *
        ((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ j b - (A - z • 1)⁻¹ a j * (A - z • 1)⁻¹ i b)) := by
  have hd := iteratedDeriv_resolvent_apply_zero hA
    (Matrix.isHermitian_skewHermitianElementary i j) hz 1 a b
  rw [iteratedDeriv_one] at hd
  rw [hd, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_one_mul,
    Matrix.skewHermitianElementary_of_ne hij, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, mul_single_mul_apply, mul_single_mul_apply]

/-- **Wirtinger cancellation (`∂_S + i ∂_A`)**: for `i ≠ j`, `= -2 * G a j * G i b`. -/
theorem deriv_symmElementary_add_I_mul_skewHermitianElementary {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ (A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b) 0 +
      Complex.I * deriv (fun t : ℝ ↦ (A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b) 0 =
      -(2 * (A - z • 1)⁻¹ a j * (A - z • 1)⁻¹ i b) := by
  rw [deriv_perturbedResolvent_symmElementary_of_ne hA hz hij a b,
    deriv_perturbedResolvent_skewHermitianElementary_of_ne hA hz hij a b]
  linear_combination
    -((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ j b - (A - z • 1)⁻¹ a j * (A - z • 1)⁻¹ i b) * Complex.I_sq

/-- **Wirtinger cancellation (`∂_S - i ∂_A`)**: for `i ≠ j`, `= -2 * G a i * G j b`. -/
theorem deriv_symmElementary_sub_I_mul_skewHermitianElementary {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ (A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b) 0 -
      Complex.I * deriv (fun t : ℝ ↦ (A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b) 0 =
      -(2 * (A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ j b) := by
  rw [deriv_perturbedResolvent_symmElementary_of_ne hA hz hij a b,
    deriv_perturbedResolvent_skewHermitianElementary_of_ne hA hz hij a b]
  linear_combination
    ((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ j b - (A - z • 1)⁻¹ a j * (A - z • 1)⁻¹ i b) * Complex.I_sq

private lemma star_perturbedResolvent_eq {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (z : ℂ) (a b : n) :
    (fun t : ℝ ↦ star ((A + t • B - z • 1)⁻¹ a b)) =
      fun t : ℝ ↦ (A + t • B - star z • 1)⁻¹ b a := funext fun t ↦ by
  have hAt : (A + t • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using
    congrFun (congrFun (hAt.conjTranspose_inv_sub_smul_one z) b) a

/-- First derivative of `star (G_t a b)` along `symmElementary i j` (`i ≠ j`). -/
theorem deriv_star_perturbedResolvent_symmElementary_of_ne {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ star ((A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b)) 0 =
      -((A - z • 1)⁻¹ᴴ b i * (A - z • 1)⁻¹ᴴ j a + (A - z • 1)⁻¹ᴴ b j * (A - z • 1)⁻¹ᴴ i a) := by
  rw [star_perturbedResolvent_eq hA (Matrix.isHermitian_symmElementary i j) z a b,
    deriv_perturbedResolvent_symmElementary_of_ne hA (by simpa using hz) hij b a,
    show (A - star z • 1)⁻¹ = (A - z • 1)⁻¹ᴴ from (hA.conjTranspose_inv_sub_smul_one z).symm]

/-- First derivative of `star (G_t a b)` along `skewHermitianElementary i j` (`i ≠ j`). -/
theorem deriv_star_perturbedResolvent_skewHermitianElementary_of_ne {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ star ((A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b)) 0 =
      -(Complex.I *
        ((A - z • 1)⁻¹ᴴ b i * (A - z • 1)⁻¹ᴴ j a - (A - z • 1)⁻¹ᴴ b j * (A - z • 1)⁻¹ᴴ i a)) := by
  rw [star_perturbedResolvent_eq hA (Matrix.isHermitian_skewHermitianElementary i j) z a b,
    deriv_perturbedResolvent_skewHermitianElementary_of_ne hA (by simpa using hz) hij b a,
    show (A - star z • 1)⁻¹ = (A - z • 1)⁻¹ᴴ from (hA.conjTranspose_inv_sub_smul_one z).symm]

/-- **Conjugate Wirtinger cancellation (`∂_S + i ∂_A`)**: `= -2 * Gᴴ b j * Gᴴ i a`. -/
theorem deriv_star_symmElementary_add_I_mul_skewHermitianElementary {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ star ((A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b)) 0 +
      Complex.I *
        deriv (fun t : ℝ ↦ star ((A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b)) 0 =
      -(2 * (A - z • 1)⁻¹ᴴ b j * (A - z • 1)⁻¹ᴴ i a) := by
  rw [star_perturbedResolvent_eq hA (Matrix.isHermitian_symmElementary i j) z a b,
    star_perturbedResolvent_eq hA (Matrix.isHermitian_skewHermitianElementary i j) z a b,
    deriv_symmElementary_add_I_mul_skewHermitianElementary hA (by simpa using hz) hij b a,
    show (A - star z • 1)⁻¹ = (A - z • 1)⁻¹ᴴ from (hA.conjTranspose_inv_sub_smul_one z).symm]

/-- **Conjugate Wirtinger cancellation (`∂_S - i ∂_A`)**: `= -2 * Gᴴ b i * Gᴴ j a`. -/
theorem deriv_star_symmElementary_sub_I_mul_skewHermitianElementary {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} (hij : i ≠ j) (a b : n) :
    deriv (fun t : ℝ ↦ star ((A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b)) 0 -
      Complex.I *
        deriv (fun t : ℝ ↦ star ((A + t • Matrix.skewHermitianElementary i j - z • 1)⁻¹ a b)) 0 =
      -(2 * (A - z • 1)⁻¹ᴴ b i * (A - z • 1)⁻¹ᴴ j a) := by
  rw [star_perturbedResolvent_eq hA (Matrix.isHermitian_symmElementary i j) z a b,
    star_perturbedResolvent_eq hA (Matrix.isHermitian_skewHermitianElementary i j) z a b,
    deriv_symmElementary_sub_I_mul_skewHermitianElementary hA (by simpa using hz) hij b a,
    show (A - star z • 1)⁻¹ = (A - z • 1)⁻¹ᴴ from (hA.conjTranspose_inv_sub_smul_one z).symm]

/-- Explicit `k`-th unnormalized trace derivative at any `t : ℝ`: `(-1)^k k! Tr(G_t (B G_t)^k)`. -/
theorem iteratedDeriv_resolvent_trace {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) t =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) *
        (Matrix.perturbedResolvent A B z t *
          (B * Matrix.perturbedResolvent A B z t) ^ k).trace := by
  let trCLM : Matrix n n ℂ →L[ℝ] ℂ := (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap
  have hc := trCLM.iteratedDeriv_comp_left
    ((Matrix.contDiff_perturbedResolvent hA hB hz).contDiffAt (x := t)) (i := k)
    (by exact_mod_cast le_top)
  have hcomp : (trCLM ∘ Matrix.perturbedResolvent A B z) =
      fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace := funext fun s ↦ by
    simp [trCLM, Matrix.perturbedResolvent_def]
  rw [hcomp, Matrix.iteratedDeriv_perturbedResolvent hA hB hz k t] at hc
  simpa [trCLM, map_smul, smul_eq_mul] using hc

/-- Explicit `k`-th unnormalized trace derivative at `t = 0`: `(-1)^k k! Tr(G (B G)^k)`. -/
theorem iteratedDeriv_resolvent_trace_zero {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) 0 =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) *
        ((A - z • 1)⁻¹ * (B * (A - z • 1)⁻¹) ^ k).trace := by
  simpa only [Matrix.perturbedResolvent_zero] using iteratedDeriv_resolvent_trace hA hB hz k 0

private lemma norm_resolvent_mul_pow_rankTwo_le {R B : Matrix n n ℂ} {i j : n} {M : ℝ}
    (hM : 0 ≤ M) (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ 1) (hBji : ‖B j i‖ ≤ 1) (hR : ∀ a b, ‖R a b‖ ≤ M) :
    ∀ k a b, ‖(R * (B * R) ^ k) a b‖ ≤ 2 ^ k * M ^ (k + 1)
  | 0, a, b => by simpa using hR a b
  | k + 1, a, b => by
    rw [show R * (B * R) ^ (k + 1) = R * B * (R * (B * R) ^ k) by
      rw [pow_succ']; simp [Matrix.mul_assoc]]
    have ih := norm_resolvent_mul_pow_rankTwo_le hM hsupp hBij hBji hR k
    exact (norm_mul_rankTwo_mul_apply_le zero_le_one hM (by positivity) hsupp hBij hBji
      ⟨hR a i, hR a j⟩ ⟨ih i b, ih j b⟩).trans_eq (by rw [pow_succ', pow_succ']; ring)

/-- **Entry-bound estimate on `k`-th resolvent entry derivatives** for a unit rank-2 `B`. -/
theorem norm_iteratedDeriv_resolvent_apply_le_of_entry_bound {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : n} {M : ℝ}
    (hM : 0 ≤ M) (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ 1) (hBji : ‖B j i‖ ≤ 1) (k : ℕ) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M) (a b : n) :
    ‖iteratedDeriv k (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹ a b) t‖ ≤
      (k.factorial : ℝ) * 2 ^ k * M ^ (k + 1) := by
  have hd := Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz k t a b
  simp only [Matrix.perturbedResolvent_def] at hd
  rw [hd, norm_mul, show ‖(-1 : ℂ) ^ k * (k.factorial : ℂ)‖ = (k.factorial : ℝ) by simp]
  exact (mul_le_mul_of_nonneg_left
    (norm_resolvent_mul_pow_rankTwo_le hM hsupp hBij hBji hGt k a b)
    (Nat.cast_nonneg _)).trans_eq (by ring)

/-- **Dimension-free trace derivative bound** for `k = m + 1 ≥ 1` and a unit rank-2 `B`. -/
theorem norm_iteratedDeriv_resolvent_trace_succ_le_of_entry_bound {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) {i j : n} {M : ℝ}
    (hM : 0 ≤ M) (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ 1) (hBji : ‖B j i‖ ≤ 1) (m : ℕ) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M) :
    ‖iteratedDeriv (m + 1) (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) t‖ ≤
      ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 1) / z.im := by
  let At := A + t • B
  have hAt : At.IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  let R := (At - z • 1)⁻¹
  have hR2 (p q : n) : ‖(R * R) p q‖ ≤ M / z.im := by
    have hp : (R p p).im ≤ M := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hGt p p)
    have hq : (R q q).im ≤ M := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hGt q q)
    refine (norm_resolvent_mul_resolvent_apply_le hAt hz p q).trans
      (div_le_div_of_nonneg_right ?_ hz.le)
    exact (Real.sqrt_le_sqrt (mul_le_mul hp hq (im_resolvent_diag_pos hAt hz q).le hM)).trans_eq
      (Real.sqrt_mul_self hM)
  have hBX_trace (X : Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C) (hX : ∀ p q, ‖X p q‖ ≤ C) :
      ‖(B * X).trace‖ ≤ 2 * C := by
    rw [show (B * X).trace = ∑ p, ∑ q, B p q * X q p by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply], sum_rankTwo_mul hsupp]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖B i j * X j i‖ ≤ C := by
      rw [norm_mul]
      exact (mul_le_mul hBij (hX j i) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
    have h2 : ‖if i ≠ j then B j i * X i j else 0‖ ≤ C := by
      split_ifs
      · rw [norm_mul]
        exact (mul_le_mul hBji (hX i j) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
      · rw [norm_zero]; exact hC
    linarith
  have hcyc : (R * (B * R) ^ (m + 1)).trace = (B * (R * (B * R) ^ m * R)).trace := by
    calc (R * (B * R) ^ (m + 1)).trace
        = (R * (B * (R * (B * R) ^ m))).trace := by rw [pow_succ']; simp [Matrix.mul_assoc]
      _ = (B * (R * (B * R) ^ m) * R).trace := Matrix.trace_mul_comm _ _
      _ = (B * (R * (B * R) ^ m * R)).trace := by simp [Matrix.mul_assoc]
  have hX_bound (p q : n) : ‖(R * (B * R) ^ m * R) p q‖ ≤ 2 ^ m * M ^ (m + 1) / z.im := by
    cases m with
    | zero => simpa using hR2 p q
    | succ k =>
      rw [show R * (B * R) ^ (k + 1) * R = (R * (B * R) ^ k) * B * (R * R) by
        rw [pow_succ]; simp [Matrix.mul_assoc]]
      have hU := norm_resolvent_mul_pow_rankTwo_le hM hsupp hBij hBji hGt k
      exact (norm_mul_rankTwo_mul_apply_le zero_le_one (by positivity) (div_nonneg hM hz.le)
        hsupp hBij hBji ⟨hU p i, hU p j⟩ ⟨hR2 i q, hR2 j q⟩).trans_eq
        (by rw [pow_succ', pow_succ]; ring)
  have htr_bound : ‖(R * (B * R) ^ (m + 1)).trace‖ ≤ 2 ^ (m + 1) * M ^ (m + 1) / z.im := by
    rw [hcyc]; exact (hBX_trace _ (by positivity) hX_bound).trans_eq (by rw [pow_succ']; ring)
  have hd := iteratedDeriv_resolvent_trace hA hB hz.ne' (m + 1) t
  simp only [Matrix.perturbedResolvent_def] at hd
  rw [hd, norm_mul, show ‖(-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ)‖ = ((m + 1).factorial : ℝ)
    by simp]
  exact (mul_le_mul_of_nonneg_left htr_bound (Nat.cast_nonneg _)).trans_eq (by ring)

end CoordinateDerivatives

/-! ### Section 4: Semicircle Stieltjes Transform Edge and Exterior Bounds -/
section SemicircleEdgeBounds

private lemma resolventTransform_semicircle_add_inv {z : ℂ} (hz : 0 < z.im) :
    let m := resolventTransform (semicircleReal 0 1) z
    m + m⁻¹ = -z ∧ m.im * (1 - ‖m‖ ^ 2) = z.im * ‖m‖ ^ 2 := by
  intro m; have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hquad := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hquad
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hquad
  have hsum : m + m⁻¹ = -z := mul_right_cancel₀ hm_ne (by
    rw [add_mul, inv_mul_cancel₀ hm_ne]; linear_combination hquad)
  have him := congrArg Complex.im hsum
  rw [add_im, Complex.inv_im, Complex.neg_im, Complex.normSq_eq_norm_sq] at him
  have hn_pos : (‖m‖ ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hm_ne)).ne'
  refine ⟨hsum, ?_⟩; field_simp [hn_pos] at him; linarith

/-- In the upper half-plane, the standard semicircle Stieltjes transform satisfies `‖m_sc‖ < 1`. -/
theorem norm_resolventTransform_semicircleReal_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ < 1 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hn_pos : 0 < ‖m‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz))
  have him_eq := (resolventTransform_semicircle_add_inv hz).2
  have hlt_sq : ‖m‖ ^ 2 < 1 := by nlinarith [mul_pos hz hn_pos]
  nlinarith [norm_nonneg m]

/-- In the upper half-plane, `‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1`. -/
theorem norm_resolventTransform_semicircleReal_le_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
  (norm_resolventTransform_semicircleReal_lt_one hz).le

/-- In the upper half-plane, `1 ≤ ‖z + resolventTransform (semicircleReal 0 1) z‖`. -/
theorem one_le_norm_add_resolventTransform_semicircleReal {z : ℂ} (hz : 0 < z.im) :
    1 ≤ ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hquad := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hquad
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hquad
  have hnorm : ‖z + m‖ * ‖m‖ = 1 := by
    simpa [norm_mul] using congrArg norm (show (z + m) * m = -1 by linear_combination hquad)
  nlinarith [norm_resolventTransform_semicircleReal_le_one hz, norm_nonneg (z + m), norm_nonneg m]

/-- **Two-sided edge stability lower bound**:
`√(|(|z.re| - 2)| + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem sqrt_abs_abs_re_sub_two_add_im_le_norm_semicircleStabilityDenom {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (|(|z.re| - 2)| + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  rw [norm_semicircleStabilityDenom hz]; refine Real.sqrt_le_sqrt ?_
  rw [show (z - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) = (z - 2) * (z + 2) by simp; ring, norm_mul]
  by_cases hre : 0 ≤ z.re
  · have ha : |z.re - 2| ≤ ‖z - 2‖ := by simpa using Complex.abs_re_le_norm (z - 2)
    have hb : z.im ≤ ‖z - 2‖ := by simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z - 2)
    have hc : |z.re + 2| ≤ ‖z + 2‖ := by simpa using Complex.abs_re_le_norm (z + 2)
    rw [abs_of_nonneg hre]; nlinarith [norm_nonneg (z - 2), le_abs_self (z.re + 2)]
  · have hre' : z.re < 0 := not_le.mp hre
    have ha : |z.re + 2| ≤ ‖z + 2‖ := by simpa using Complex.abs_re_le_norm (z + 2)
    have hb : z.im ≤ ‖z + 2‖ := by simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z + 2)
    have hc : |z.re - 2| ≤ ‖z - 2‖ := by simpa using Complex.abs_re_le_norm (z - 2)
    rw [abs_of_neg hre', show |-z.re - 2| = |z.re + 2| by rw [← abs_neg]; congr 1; ring]
    nlinarith [norm_nonneg (z + 2), neg_le_abs (z.re - 2)]

/-- **Right-edge stability lower bound**: for `E ≥ 0` and `η > 0`,
`√(|E - 2| + η) ≤ 2 * ‖semicircleStabilityDenom 0 1 (E + I * η)‖`. -/
theorem sqrt_abs_sub_two_add_im_le_norm_semicircleStabilityDenom {E η : ℝ} (hE : 0 ≤ E)
    (hη : 0 < η) :
    Real.sqrt (|E - 2| + η) ≤
      2 * ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ := by
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have h1 := sqrt_abs_abs_re_sub_two_add_im_le_norm_semicircleStabilityDenom (z := z)
    (by simpa [z] using hη)
  rw [show z.re = E by simp [z], show z.im = η by simp [z], abs_of_nonneg hE] at h1
  linarith [norm_nonneg (semicircleStabilityDenom 0 1 z)]

/-- **Square-root edge upper bound on `Im m_sc(z)` (both edges)**. -/
theorem im_resolventTransform_semicircleReal_le_two_mul_sqrt_abs {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ 2 * Real.sqrt (|(|z.re| - 2)| + z.im) := by
  set m := resolventTransform (semicircleReal 0 1) z
  by_cases hbig : 1 ≤ |(|z.re| - 2)| + z.im
  · have hsqrt : 1 ≤ Real.sqrt (|(|z.re| - 2)| + z.im) := by simpa using Real.sqrt_le_sqrt hbig
    have hm : m.im ≤ 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm m)).trans
      (norm_resolventTransform_semicircleReal_le_one hz)
    linarith
  · have hbig' : |(|z.re| - 2)| + z.im < 1 := not_le.mp hbig
    have hz1 : z.im < 1 := by linarith [abs_nonneg (|z.re| - 2)]
    have h2m : 2 * m.im ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
      have him : (semicircleStabilityDenom 0 1 z).im = 2 * m.im + z.im := by
        rw [semicircleStabilityDenom_def]; simp [m]
      linarith [(le_abs_self _).trans (Complex.abs_im_le_norm (semicircleStabilityDenom 0 1 z))]
    have hD_norm : ‖semicircleStabilityDenom 0 1 z‖ = Real.sqrt (‖z - 2‖ * ‖z + 2‖) := by
      rw [norm_semicircleStabilityDenom hz, ← norm_mul]; congr 2; simp; ring
    have hre_abs : |z.re| < 3 := by linarith [(abs_lt.mp (by linarith : |(|z.re| - 2)| < 1)).2]
    have hprod_le : ‖z - 2‖ * ‖z + 2‖ ≤ 16 * (|(|z.re| - 2)| + z.im) := by
      by_cases hre : 0 ≤ z.re
      · have h1 : ‖z - 2‖ ≤ |z.re - 2| + z.im := by
          simpa [abs_of_pos hz] using Complex.norm_le_abs_re_add_abs_im (z - 2)
        have h2 : ‖z + 2‖ ≤ 16 := by
          have htri := Complex.norm_le_abs_re_add_abs_im (z + 2)
          rw [show (z + 2).re = z.re + 2 by simp, show (z + 2).im = z.im by simp,
            abs_of_pos hz, abs_of_nonneg (by linarith)] at htri
          rw [abs_of_nonneg hre] at hre_abs; linarith
        rw [abs_of_nonneg hre]
        exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · have hre' : z.re < 0 := not_le.mp hre
        have h1 : ‖z + 2‖ ≤ |-z.re - 2| + z.im := by
          have heq : |z.re + 2| = |-z.re - 2| := by rw [← abs_neg]; congr 1; ring
          simpa [abs_of_pos hz, heq] using Complex.norm_le_abs_re_add_abs_im (z + 2)
        have h2 : ‖z - 2‖ ≤ 16 := by
          have htri := Complex.norm_le_abs_re_add_abs_im (z - 2)
          rw [show (z - 2).re = z.re - 2 by simp, show (z - 2).im = z.im by simp,
            abs_of_pos hz, abs_of_nonpos (by linarith)] at htri
          rw [abs_of_neg hre'] at hre_abs; linarith
        rw [abs_of_neg hre']; exact mul_le_mul h2 h1 (norm_nonneg _) (by norm_num)
    have hsqrt_le : Real.sqrt (‖z - 2‖ * ‖z + 2‖) ≤ 4 * Real.sqrt (|(|z.re| - 2)| + z.im) := by
      refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith

/-- **Square-root edge upper bound on `Im m_sc(z)` at the right edge**. -/
theorem im_resolventTransform_semicircleReal_le_two_mul_sqrt {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ 2 * Real.sqrt (|z.re - 2| + z.im) := by
  have hle : |(|z.re| - 2)| ≤ |z.re - 2| := by
    simpa [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using abs_abs_sub_abs_le_abs_sub z.re 2
  exact (im_resolventTransform_semicircleReal_le_two_mul_sqrt_abs hz).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two)

/-- **Sharp exterior bound on `Im m_sc(z)`**: for `2 < |z.re|` and `0 < z.im`,
`m_sc(z).im ≤ z.im / (2 * √(|z.re| - 2))`. -/
theorem im_resolventTransform_semicircleReal_le_div_two_sqrt {z : ℂ} (hE : 2 < |z.re|)
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / (2 * Real.sqrt (|z.re| - 2)) := by
  set m := resolventTransform (semicircleReal 0 1) z; set r := ‖m‖
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hr_pos : 0 < r := norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hr_lt : r < 1 := norm_resolventTransform_semicircleReal_lt_one hz
  obtain ⟨hsum, him_eq⟩ := resolventTransform_semicircle_add_inv hz
  have hre_eq : m.re * (r ^ 2 + 1) = -z.re * r ^ 2 := by
    have hre : (m + m⁻¹).re = (-z).re := congrArg Complex.re hsum
    rw [add_re, Complex.inv_re, Complex.neg_re, Complex.normSq_eq_norm_sq,
      show ‖m‖ = r from rfl] at hre
    field_simp [(sq_pos_of_pos hr_pos).ne'] at hre; linarith
  have hEr : |z.re| * r ≤ 1 + r ^ 2 := by
    have habs : |z.re| * r ^ 2 = |m.re| * (r ^ 2 + 1) := by
      have h1 := congrArg abs hre_eq
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hr_pos),
        abs_of_pos (by positivity : 0 < r ^ 2 + 1)] at h1
      exact h1.symm
    have hmul : |z.re| * r ^ 2 ≤ r * (r ^ 2 + 1) :=
      habs ▸ mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm m) (by positivity)
    nlinarith
  have hsq_prod : 4 * (|z.re| - 2) * r ^ 4 ≤ (1 - r ^ 2) ^ 2 := by
    have hsq1 : (|z.re| - 2) * r ≤ (1 - r) ^ 2 := by nlinarith
    have hsq2 : 4 * r ^ 3 ≤ (1 + r) ^ 2 := by
      have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
      nlinarith [sq_nonneg (1 - r)]
    calc 4 * (|z.re| - 2) * r ^ 4 = ((|z.re| - 2) * r) * (4 * r ^ 3) := by ring
      _ ≤ (1 - r) ^ 2 * (1 + r) ^ 2 := mul_le_mul hsq1 hsq2 (by positivity) (sq_nonneg _)
      _ = (1 - r ^ 2) ^ 2 := by ring
  have hlin : 2 * r ^ 2 * Real.sqrt (|z.re| - 2) ≤ 1 - r ^ 2 := by
    refine (sq_le_sq₀ (by positivity) (by nlinarith)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith
  rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))]
  have hmul : m.im * (2 * Real.sqrt (|z.re| - 2)) * r ^ 2 ≤ z.im * r ^ 2 :=
    calc m.im * (2 * Real.sqrt (|z.re| - 2)) * r ^ 2
        = m.im * (2 * r ^ 2 * Real.sqrt (|z.re| - 2)) := by ring
      _ ≤ m.im * (1 - r ^ 2) := mul_le_mul_of_nonneg_left hlin hm_im.le
      _ = z.im * r ^ 2 := him_eq
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hr_pos)

/-- **Exterior bound on `Im m_sc(E + i η)`**: for `E > 2`, `η > 0`, `Im m_sc ≤ η / √(E - 2)`. -/
theorem im_resolventTransform_semicircleReal_le_div_sqrt {E η : ℝ} (hE : 2 < E) (hη : 0 < η) :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ))).im ≤
      η / Real.sqrt (E - 2) := by
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hre : z.re = E := by simp [z]
  have him : z.im = η := by simp [z]
  have h1 := im_resolventTransform_semicircleReal_le_div_two_sqrt (z := z)
    (by rw [hre, abs_of_pos (by linarith)]; exact hE) (him ▸ hη)
  rw [hre, him, abs_of_pos (by linarith)] at h1
  exact h1.trans (div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr (by linarith))
    (by linarith [Real.sqrt_pos.mpr (show 0 < E - 2 by linarith)]))
end SemicircleEdgeBounds
end ProbabilityTheory
end
