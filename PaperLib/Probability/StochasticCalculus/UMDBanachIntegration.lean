module

public import PaperLib.Analysis.OperatorIdeal.GammaRadonifying
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticCalculus.HilbertBanachIto
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.QuadraticVariation

/-!
# UMD Banach Spaces, $\gamma$-Radonifying Stochastic Integration, and Itô Isomorphism

This module develops foundational definitions and Hilbert-space base theorems for stochastic
integration in UMD Banach spaces (following van Neerven, Veraar, and Weis):

1. **UMD Banach Spaces (`ProbabilityTheory.IsUMDWith`, `ProbabilityTheory.IsUMDSpace`)**:
   unconditional martingale difference inequalities in $L^p(P; X)$ under deterministic sign
   multipliers $\varepsilon_k \in \{1, -1\}$, monotonicity, sharp constant lower bound $C \ge 1$
   (with negative witness `¬ IsUMDWith ℝ 2 (1 / 2)`), the Hilbert-space UMD theorem
   `IsUMDWith H 2 1`, witnesses for `ℝ` and `EuclideanSpace ℝ (Fin d)`, and inheritance under
   continuous linear equivalences, submodules, and finite products.
2. **$\gamma$-Radonifying Elementary Adapted Processes & Itô Isomorphism
   (`ProbabilityTheory.elementaryTimeOp`, `ProbabilityTheory.elementaryGammaOp`,
   `ProbabilityTheory.SatisfiesItoIsomorphism`)**:
   lift of elementary step integrands into `TauCeti.GammaRadonifyingOp (L²(0, T)) X`, exact
   Hilbert-space norm identity over monotone partitions, two-sided $L^p$ Itô isomorphism predicate,
   and unconditional proof of `SatisfiesItoIsomorphism H 2 1 1` for every real Hilbert space `H`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

universe u v

/-! ### Section 1: UMD Banach Spaces and Unconditional Martingale Differences -/

section UMDBanachSpaces

/-- Sign-weighted partial sum `∑ k ∈ Finset.range n, ε k • d k ω` of a discrete process
`d : ℕ → Ω → X` with scalar weights `ε : ℕ → ℝ`. -/
@[expose]
def signWeightedMartingaleSum {Ω X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℕ → ℝ) (d : ℕ → Ω → X) (n : ℕ) (ω : Ω) : X :=
  ∑ k ∈ Finset.range n, ε k • d k ω

/-- Definitional expansion of `ProbabilityTheory.signWeightedMartingaleSum`. -/
theorem signWeightedMartingaleSum_def {Ω X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℕ → ℝ) (d : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    signWeightedMartingaleSum ε d n ω = ∑ k ∈ Finset.range n, ε k • d k ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.signWeightedMartingaleSum`. -/
@[simp, grind =]
theorem signWeightedMartingaleSum_apply {Ω X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℕ → ℝ) (d : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    signWeightedMartingaleSum ε d n ω = ∑ k ∈ Finset.range n, ε k • d k ω := rfl

/-- At `n = 0`, `ProbabilityTheory.signWeightedMartingaleSum` vanishes. -/
@[simp, grind =]
theorem signWeightedMartingaleSum_zero {Ω X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℕ → ℝ) (d : ℕ → Ω → X) (ω : Ω) :
    signWeightedMartingaleSum ε d 0 ω = 0 := by simp

/-- One-step recurrence for `ProbabilityTheory.signWeightedMartingaleSum`. -/
theorem signWeightedMartingaleSum_succ {Ω X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℕ → ℝ) (d : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    signWeightedMartingaleSum ε d (n + 1) ω =
      signWeightedMartingaleSum ε d n ω + ε n • d n ω := by
  rw [signWeightedMartingaleSum_def, Finset.sum_range_succ, ← signWeightedMartingaleSum_def]

/-- Identification of `ProbabilityTheory.signWeightedMartingaleSum` with
`MeasureTheory.weightedNoiseSum`. -/
theorem signWeightedMartingaleSum_eq_weightedNoiseSum {Ω X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℕ → ℝ) (d : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    signWeightedMartingaleSum ε d n ω =
      MeasureTheory.weightedNoiseSum (fun k _ ↦ ε k) d n ω := by
  rw [signWeightedMartingaleSum_def, MeasureTheory.weightedNoiseSum_def]

/-- With unit signs `fun _ ↦ 1`, `ProbabilityTheory.signWeightedMartingaleSum` reduces to
`MeasureTheory.martingaleSum`. -/
theorem signWeightedMartingaleSum_const_one {Ω X : Type*} [AddCommMonoid X] [Module ℝ X]
    (d : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    signWeightedMartingaleSum (fun _ ↦ (1 : ℝ)) d n ω = MeasureTheory.martingaleSum d n ω := by
  simp [MeasureTheory.martingaleSum_def]

/-- Closure of `MemLp` under `ProbabilityTheory.signWeightedMartingaleSum`. -/
theorem memLp_signWeightedMartingaleSum {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Measure Ω} {q : ℝ≥0∞}
    (ε : ℕ → ℝ) {d : ℕ → Ω → X} (hd : ∀ k, MemLp (d k) q P) (n : ℕ) :
    MemLp (signWeightedMartingaleSum ε d n) q P := by
  change MemLp (fun ω ↦ ∑ k ∈ Finset.range n, ε k • d k ω) q P
  exact memLp_finsetSum (Finset.range n) fun k _ ↦ (hd k).const_smul (ε k)

private lemma memLp_martingaleSum {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] {P : Measure Ω} {q : ℝ≥0∞}
    {d : ℕ → Ω → X} (hd : ∀ k, MemLp (d k) q P) (n : ℕ) :
    MemLp (MeasureTheory.martingaleSum d n) q P := by
  rw [show MeasureTheory.martingaleSum d n = fun ω ↦ ∑ k ∈ Finset.range n, d k ω from
    funext fun ω ↦ MeasureTheory.martingaleSum_def d n ω]
  exact memLp_finsetSum (Finset.range n) fun k _ ↦ hd k

/-- A real normed space `X` has the *UMD property with exponent `p` and constant `C`*
(`IsUMDWith X p C`) if for every probability space `(Ω, mΩ, P)` with `Ω : Type`, discrete
filtration `ℱ`, martingale-difference sequence `d` with `d k ∈ L^p(P; X)`, sign sequence
`ε : ℕ → ℝ` in `{1, -1}`, and `n : ℕ`,
`‖∑ k < n, ε k • d k‖_{L^p(P; X)} ≤ C * ‖∑ k < n, d k‖_{L^p(P; X)}`. -/
def IsUMDWith (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ ‹_›) (d : ℕ → Ω → X), MeasureTheory.IsMartingaleDifference d ℱ P →
    (∀ k, MemLp (d k) (ENNReal.ofReal p) P) →
    ∀ (ε : ℕ → ℝ), (∀ k, ε k = 1 ∨ ε k = -1) → ∀ n : ℕ,
      eLpNorm (signWeightedMartingaleSum ε d n) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal C * eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P

/-- Definitional expansion of `ProbabilityTheory.IsUMDWith`. -/
theorem isUMDWith_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p C : ℝ) :
    IsUMDWith X p C ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℕ ‹_›) (d : ℕ → Ω → X), MeasureTheory.IsMartingaleDifference d ℱ P →
        (∀ k, MemLp (d k) (ENNReal.ofReal p) P) →
        ∀ (ε : ℕ → ℝ), (∀ k, ε k = 1 ∨ ε k = -1) → ∀ n : ℕ,
          eLpNorm (signWeightedMartingaleSum ε d n) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal C * eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P :=
  Iff.rfl

/-- Unfolded sum characterization of `ProbabilityTheory.IsUMDWith`. -/
@[simp, grind =]
theorem isUMDWith_iff (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p C : ℝ) :
    IsUMDWith X p C ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℕ ‹_›) (d : ℕ → Ω → X), MeasureTheory.IsMartingaleDifference d ℱ P →
        (∀ k, MemLp (d k) (ENNReal.ofReal p) P) →
        ∀ (ε : ℕ → ℝ), (∀ k, ε k = 1 ∨ ε k = -1) → ∀ n : ℕ,
          eLpNorm (fun ω ↦ ∑ k ∈ Finset.range n, ε k • d k ω) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal C *
              eLpNorm (fun ω ↦ ∑ k ∈ Finset.range n, d k ω) (ENNReal.ofReal p) P := by
  have h1 : ∀ (Ω : Type) (ε : ℕ → ℝ) (d : ℕ → Ω → X) (n : ℕ),
      signWeightedMartingaleSum ε d n = fun ω ↦ ∑ k ∈ Finset.range n, ε k • d k ω :=
    fun _ _ _ _ ↦ rfl
  have h2 : ∀ (Ω : Type) (d : ℕ → Ω → X) (n : ℕ),
      MeasureTheory.martingaleSum d n = fun ω ↦ ∑ k ∈ Finset.range n, d k ω :=
    fun _ d n ↦ funext fun ω ↦ MeasureTheory.martingaleSum_def d n ω
  simp_rw [isUMDWith_def, h1, h2]

/-- A real normed space `X` is a *UMD space* (`IsUMDSpace X`) if `IsUMDWith X p C` holds for
some `p ∈ (1, ∞)` and `C > 0`. -/
def IsUMDSpace (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ p ∈ Set.Ioi (1 : ℝ), ∃ C > 0, IsUMDWith X p C

/-- Definitional expansion of `ProbabilityTheory.IsUMDSpace`. -/
theorem isUMDSpace_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsUMDSpace X ↔ ∃ p ∈ Set.Ioi (1 : ℝ), ∃ C > 0, IsUMDWith X p C := Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.IsUMDSpace`. -/
@[simp, grind =]
theorem isUMDSpace_iff (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsUMDSpace X ↔ ∃ p > (1 : ℝ), ∃ C > 0, IsUMDWith X p C := Iff.rfl

/-- Monotonicity of `ProbabilityTheory.IsUMDWith` in the constant `C`. -/
theorem isUMDWith_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p C C' : ℝ}
    (h : IsUMDWith X p C) (hCC' : C ≤ C') : IsUMDWith X p C' := by
  rw [isUMDWith_def] at h ⊢
  exact fun Ω _ P _ ℱ d hd hd_Lp ε hε n ↦ (h Ω P ℱ d hd hd_Lp ε hε n).trans (by gcongr)

private noncomputable def umdFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def umdFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma stronglyMeasurable_top_bool {X : Type*} [NormedAddCommGroup X]
    (f : Bool → X) : StronglyMeasurable[⊤] f := by
  have htrue : MeasurableSet[⊤] ({true} : Set Bool) := trivial
  have hfalse : MeasurableSet[⊤] ({false} : Set Bool) := trivial
  rw [show f = fun b ↦ ({true} : Set Bool).indicator (fun _ ↦ f true) b +
      ({false} : Set Bool).indicator (fun _ ↦ f false) b by ext b; cases b <;> simp]
  exact (stronglyMeasurable_const.indicator htrue).add (stronglyMeasurable_const.indicator hfalse)

private def rademacherVecDiff {X : Type*} [Neg X] [Zero X] (x : X) : ℕ → Bool → X
  | 0, false => -x
  | 0, true => x
  | _ + 1, _ => 0

/-- Sharpness lower bound: in any nontrivial real Banach space, every UMD constant `C` at any
exponent `p > 0` satisfies `1 ≤ C`. -/
theorem isUMDWith_one_le_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] {p C : ℝ} (hp : 0 < p) (h : IsUMDWith X p C) : 1 ≤ C := by
  let : IsProbabilityMeasure umdFairCoinMeasure := ⟨by
    simp only [umdFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hd_md : MeasureTheory.IsMartingaleDifference (rademacherVecDiff x)
      umdFairCoinFiltration umdFairCoinMeasure := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    refine ⟨fun k ↦ stronglyMeasurable_top_bool _, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
    cases n with
    | zero =>
      change umdFairCoinMeasure[rademacherVecDiff x 0 | ⊥] =ᵐ[umdFairCoinMeasure] 0
      rw [condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      rw [umdFairCoinMeasure, integral_add_measure
          (Integrable.smul_measure Integrable.of_finite (by simp))
          (Integrable.smul_measure Integrable.of_finite (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num [ENNReal.toReal_inv, rademacherVecDiff]
    | succ k => rw [show rademacherVecDiff x (k + 1) = 0 by ext; rfl, condExp_zero]
  have hd_Lp : ∀ k, MemLp (rademacherVecDiff x k) (ENNReal.ofReal p) umdFairCoinMeasure := fun k ↦
    MemLp.of_bound ((stronglyMeasurable_top_bool _).mono le_top).aestronglyMeasurable
      ‖x‖ (.of_forall fun b ↦ by
        cases k with
        | zero => cases b <;> simp [rademacherVecDiff]
        | succ _ => simp [rademacherVecDiff])
  have hineq := (isUMDWith_def X p C).mp h Bool umdFairCoinMeasure umdFairCoinFiltration
    (rademacherVecDiff x) hd_md hd_Lp (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) 1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hlhs_eq : eLpNorm (signWeightedMartingaleSum (fun _ ↦ (-1 : ℝ)) (rademacherVecDiff x) 1)
      (ENNReal.ofReal p) umdFairCoinMeasure = ‖x‖ₑ := by
    rw [← eLpNorm_norm _ (memLp_signWeightedMartingaleSum _ hd_Lp 1).aestronglyMeasurable,
      show (fun b : Bool ↦ ‖signWeightedMartingaleSum (fun _ ↦ (-1 : ℝ))
        (rademacherVecDiff x) 1 b‖) =
        fun _ ↦ ‖x‖ by ext b; cases b <;> simp [rademacherVecDiff],
      eLpNorm_const (‖x‖) hp_ne (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one]
    simp [Real.eNorm_eq_ofReal_abs]
  have hrhs_eq : eLpNorm (MeasureTheory.martingaleSum (rademacherVecDiff x) 1)
      (ENNReal.ofReal p) umdFairCoinMeasure = ‖x‖ₑ := by
    rw [← eLpNorm_norm _ (memLp_martingaleSum hd_Lp 1).aestronglyMeasurable,
      show (fun b : Bool ↦ ‖MeasureTheory.martingaleSum (rademacherVecDiff x) 1 b‖) =
        fun _ ↦ ‖x‖ by ext b; cases b <;> simp [MeasureTheory.martingaleSum_def, rademacherVecDiff],
      eLpNorm_const (‖x‖) hp_ne (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one]
    simp [Real.eNorm_eq_ofReal_abs]
  rw [hlhs_eq, hrhs_eq] at hineq
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    by_contra hlt; rw [not_le] at hlt
    have hmul : ENNReal.ofReal C * ‖x‖ₑ < 1 * ‖x‖ₑ := by
      rw [mul_comm (ENNReal.ofReal C), mul_comm 1]
      exact ENNReal.mul_lt_mul_right (eNorm_ne_zero.mpr hx) eNorm_ne_top hlt
    rw [one_mul] at hmul; exact (not_lt_of_ge hineq) hmul
  exact ENNReal.one_le_ofReal.mp h1

/-- Sharpness negative witness: for any nontrivial Banach space `X` and `p > 0`, `IsUMDWith X p C`
fails whenever `C < 1`. -/
theorem not_isUMDWith_of_lt_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] {p C : ℝ} (hp : 0 < p) (hC : C < 1) :
    ¬ IsUMDWith X p C :=
  fun h ↦ (not_le_of_gt hC) (isUMDWith_one_le_const hp h)

/-- Concrete negative sharpness witness: `¬ IsUMDWith ℝ 2 (1 / 2)`. -/
theorem not_isUMDWith_real_two_half : ¬ IsUMDWith ℝ 2 (1 / 2) :=
  not_isUMDWith_of_lt_one (by norm_num) (by norm_num)

/-- Pairwise orthogonality of `L²` martingale differences in a real Hilbert space: for `j ≠ k`,
`∫ ω, ⟪d j ω, d k ω⟫_ℝ ∂P = 0`. -/
theorem integral_inner_martingaleDifference_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → H}
    (hd : MeasureTheory.IsMartingaleDifference d ℱ P) (hd_L2 : ∀ k, MemLp (d k) 2 P)
    {j k : ℕ} (hjk : j ≠ k) :
    ∫ ω, ⟪d j ω, d k ω⟫_ℝ ∂P = 0 := by
  have : SigmaFiniteFiltration P ℱ := inferInstance
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact hd.integral_inner_left_eq_zero
      ((hd.stronglyMeasurable_succ j).mono (ℱ.mono (Nat.succ_le_of_lt hlt))) (hd_L2 j) (hd_L2 k)
  · exact (hjk rfl).elim
  · exact hd.integral_inner_right_eq_zero
      ((hd.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt hgt))) (hd_L2 j) (hd_L2 k)

/-- Hilbert-space Pythagorean identity for sign-weighted martingale differences:
`∫ ω, ‖∑ k < n, ε k • d k ω‖^2 ∂P = ∑ k < n, ∫ ω, ‖d k ω‖^2 ∂P` whenever `ε k ∈ {1, -1}`. -/
theorem integral_norm_signWeightedMartingaleSum_sq_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → H}
    (hd : MeasureTheory.IsMartingaleDifference d ℱ P) (hd_L2 : ∀ k, MemLp (d k) 2 P)
    {ε : ℕ → ℝ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) (n : ℕ) :
    ∫ ω, ‖signWeightedMartingaleSum ε d n ω‖ ^ 2 ∂P =
      ∑ k ∈ Finset.range n, ∫ ω, ‖d k ω‖ ^ 2 ∂P := by
  have : SigmaFiniteFiltration P ℱ := inferInstance
  rw [show signWeightedMartingaleSum ε d n = MeasureTheory.weightedNoiseSum (fun k _ ↦ ε k) d n from
      funext fun ω ↦ signWeightedMartingaleSum_eq_weightedNoiseSum ε d n ω,
    hd.integral_norm_weightedNoiseSum_sq_eq (fun _ ↦ stronglyMeasurable_const)
      (fun k ↦ (hd_L2 k).const_smul (ε k)) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ε k ^ 2 = 1 := by rcases hε k with h1 | h1 <;> norm_num [h1]
  simp [hsq]

/-- Exact `L²` norm invariance of martingale-difference partial sums under deterministic sign
flips `ε k ∈ {1, -1}` in any real Hilbert space. -/
theorem eLpNorm_signWeightedMartingaleSum_eq_of_innerProductSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → H}
    (hd : MeasureTheory.IsMartingaleDifference d ℱ P) (hd_L2 : ∀ k, MemLp (d k) 2 P)
    {ε : ℕ → ℝ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) (n : ℕ) :
    eLpNorm (signWeightedMartingaleSum ε d n) (ENNReal.ofReal 2) P =
      eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal 2) P := by
  have : SigmaFiniteFiltration P ℱ := inferInstance
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [h2, (memLp_signWeightedMartingaleSum ε hd_L2 n).eLpNorm_eq_integral_rpow_norm
      two_ne_zero ENNReal.ofNat_ne_top,
    (memLp_martingaleSum hd_L2 n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [integral_norm_signWeightedMartingaleSum_sq_eq hd hd_L2 hε n,
    hd.integral_norm_martingaleSum_sq_eq hd_L2 n]

/-- **Hilbert-Space UMD Theorem**: every complete real inner product space satisfies
`IsUMDWith H 2 1`. -/
theorem isUMDWith_two_one_of_innerProductSpace
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsUMDWith H 2 1 := by
  rw [isUMDWith_def]
  intro Ω _ P _ ℱ d hd hd_L2 ε hε n
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [ENNReal.ofReal_one, one_mul, eLpNorm_signWeightedMartingaleSum_eq_of_innerProductSpace
    hd (fun k ↦ by simpa [h2] using hd_L2 k) hε n]

/-- Every complete real inner product space is a UMD Banach space. -/
theorem isUMDSpace_of_innerProductSpace
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsUMDSpace H :=
  ⟨2, by norm_num, 1, by norm_num, isUMDWith_two_one_of_innerProductSpace H⟩

/-- Witness: `ℝ` satisfies `IsUMDWith ℝ 2 1`. -/
theorem isUMDWith_real : IsUMDWith ℝ 2 1 := isUMDWith_two_one_of_innerProductSpace ℝ

/-- Witness: `ℝ` is a UMD Banach space. -/
theorem isUMDSpace_real : IsUMDSpace ℝ := isUMDSpace_of_innerProductSpace ℝ

/-- Witness: `EuclideanSpace ℝ (Fin d)` satisfies `IsUMDWith (EuclideanSpace ℝ (Fin d)) 2 1`. -/
theorem isUMDWith_euclideanSpace (d : ℕ) : IsUMDWith (EuclideanSpace ℝ (Fin d)) 2 1 :=
  isUMDWith_two_one_of_innerProductSpace (EuclideanSpace ℝ (Fin d))

/-- Witness: `EuclideanSpace ℝ (Fin d)` is a UMD Banach space. -/
theorem isUMDSpace_euclideanSpace (d : ℕ) : IsUMDSpace (EuclideanSpace ℝ (Fin d)) :=
  isUMDSpace_of_innerProductSpace (EuclideanSpace ℝ (Fin d))

private lemma isMartingaleDifference_comp_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {d : ℕ → Ω → E} (hd : MeasureTheory.IsMartingaleDifference d ℱ P) (T : E →L[ℝ] F) :
    MeasureTheory.IsMartingaleDifference (fun k ω ↦ T (d k ω)) ℱ P := by
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun k ↦ T.continuous.comp_stronglyMeasurable (hd.stronglyMeasurable_succ k),
    fun k ↦ T.integrable_comp (hd.integrable k), fun k ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (T.integrable_comp (hd.integrable k))
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
  rw [integral_zero, T.integral_comp_comm (hd.integrable k).integrableOn,
    ← setIntegral_condExp (ℱ.le k) (hd.integrable k) hs,
    setIntegral_congr_ae (ℱ.le k s hs) ((hd.condExp_ae_eq_zero k).mono fun _ h _ ↦ h)]
  simp

private lemma eLpNorm_comp_clm_le {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ω → E} (hf : AEStronglyMeasurable f P) (T : E →L[ℝ] F) (q : ℝ≥0∞) :
    eLpNorm (fun ω ↦ T (f ω)) q P ≤ ENNReal.ofReal ‖T‖ * eLpNorm f q P := by
  have h_le : eLpNorm (fun ω ↦ T (f ω)) q P ≤ eLpNorm (fun ω ↦ ‖T‖ • f ω) q P := by
    refine eLpNorm_mono_ae (T.continuous.comp_aestronglyMeasurable hf) (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg T)]
    exact T.le_opNorm (f ω)
  refine h_le.trans_eq ?_
  rw [← Pi.smul_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg T)]

/-- Isomorphism invariance of `IsUMDWith`: if `e : X ≃L[ℝ] Y` and `IsUMDWith X p C`,
then `IsUMDWith Y p (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * C)`. -/
theorem IsUMDWith.of_continuousLinearEquiv {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) {p C : ℝ} (hX : IsUMDWith X p C) :
    IsUMDWith Y p (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * C) := by
  have : CompleteSpace Y :=
    (UniformEquiv.mk e.toEquiv (e : X →L[ℝ] Y).uniformContinuous
      (e.symm : Y →L[ℝ] X).uniformContinuous).completeSpace_iff.mp inferInstance
  rw [isUMDWith_def] at hX ⊢
  intro Ω _ P _ ℱ d hd hd_Lp ε hε n
  let T : X →L[ℝ] Y := e
  let S : Y →L[ℝ] X := e.symm
  let dX : ℕ → Ω → X := fun k ω ↦ S (d k ω)
  have hdX_Lp : ∀ k, MemLp (dX k) (ENNReal.ofReal p) P :=
    fun k ↦ (hd_Lp k).continuousLinearMap_comp S
  have h1 : eLpNorm (signWeightedMartingaleSum ε d n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ‖T‖ * eLpNorm (signWeightedMartingaleSum ε dX n) (ENNReal.ofReal p) P := by
    rw [show signWeightedMartingaleSum ε d n = fun ω ↦ T (signWeightedMartingaleSum ε dX n ω) by
      ext ω; simp [dX, T, S, map_sum, map_smul]]
    exact eLpNorm_comp_clm_le (memLp_signWeightedMartingaleSum ε hdX_Lp n).aestronglyMeasurable
      T (ENNReal.ofReal p)
  have h3 : eLpNorm (MeasureTheory.martingaleSum dX n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ‖S‖ * eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P := by
    rw [show MeasureTheory.martingaleSum dX n = fun ω ↦ S (MeasureTheory.martingaleSum d n ω) by
      ext ω; simp [MeasureTheory.martingaleSum_def, dX, map_sum]]
    exact eLpNorm_comp_clm_le (memLp_martingaleSum hd_Lp n).aestronglyMeasurable
      S (ENNReal.ofReal p)
  calc
    eLpNorm (signWeightedMartingaleSum ε d n) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal ‖T‖ *
            eLpNorm (signWeightedMartingaleSum ε dX n) (ENNReal.ofReal p) P := h1
    _ ≤ ENNReal.ofReal ‖T‖ *
          (ENNReal.ofReal C *
            eLpNorm (MeasureTheory.martingaleSum dX n) (ENNReal.ofReal p) P) := by
        gcongr
        exact hX Ω P ℱ dX (isMartingaleDifference_comp_clm hd S) hdX_Lp ε hε n
    _ ≤ ENNReal.ofReal ‖T‖ *
          (ENNReal.ofReal C *
            (ENNReal.ofReal ‖S‖ *
              eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P)) := by gcongr
    _ = ENNReal.ofReal (‖T‖ * ‖S‖ * C) *
          eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P := by
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg T) (norm_nonneg S)),
          ENNReal.ofReal_mul (norm_nonneg T)]
        ring

/-- Isomorphism invariance of `IsUMDSpace`. -/
theorem IsUMDSpace.of_continuousLinearEquiv {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (hX : IsUMDSpace X) : IsUMDSpace Y := by
  obtain ⟨p, hp, C, _, hUMD⟩ := hX
  let C' := max (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * C) 1
  exact ⟨p, hp, C', lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    isUMDWith_mono (hUMD.of_continuousLinearEquiv e) (le_max_left _ _)⟩

/-- Closed subspace inheritance of `IsUMDWith`: every complete (closed) submodule `S` of a UMD
Banach space inherits the same exponent `p` and constant `C`. -/
theorem IsUMDWith.submodule {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : Submodule ℝ X) [CompleteSpace S] {p C : ℝ} (hX : IsUMDWith X p C) :
    IsUMDWith S p C := by
  rw [isUMDWith_def] at hX ⊢
  intro Ω _ P _ ℱ d hd hd_Lp ε hε n
  let ι : S →L[ℝ] X := S.subtypeL
  let dX : ℕ → Ω → X := fun k ω ↦ ι (d k ω)
  have hdX_Lp : ∀ k, MemLp (dX k) (ENNReal.ofReal p) P :=
    fun k ↦ (hd_Lp k).continuousLinearMap_comp ι
  have hnorm_sign : (fun ω ↦ ‖signWeightedMartingaleSum ε dX n ω‖) =
      fun ω ↦ ‖signWeightedMartingaleSum ε d n ω‖ := by
    ext ω
    rw [show signWeightedMartingaleSum ε dX n ω = ι (signWeightedMartingaleSum ε d n ω) by
      simp [dX, map_sum, map_smul]]
    rfl
  have hnorm_plain : (fun ω ↦ ‖MeasureTheory.martingaleSum dX n ω‖) =
      fun ω ↦ ‖MeasureTheory.martingaleSum d n ω‖ := by
    ext ω
    rw [show MeasureTheory.martingaleSum dX n ω = ι (MeasureTheory.martingaleSum d n ω) by
      simp [MeasureTheory.martingaleSum_def, dX, map_sum]]
    rfl
  rw [← eLpNorm_norm _ (memLp_signWeightedMartingaleSum ε hd_Lp n).aestronglyMeasurable,
    ← hnorm_sign,
    eLpNorm_norm _ (memLp_signWeightedMartingaleSum ε hdX_Lp n).aestronglyMeasurable,
    ← eLpNorm_norm _ (memLp_martingaleSum hd_Lp n).aestronglyMeasurable,
    ← hnorm_plain,
    eLpNorm_norm _ (memLp_martingaleSum hdX_Lp n).aestronglyMeasurable]
  exact hX Ω P ℱ dX (isMartingaleDifference_comp_clm hd ι) hdX_Lp ε hε n

/-- Closed subspace inheritance of `IsUMDSpace`. -/
theorem IsUMDSpace.submodule {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : Submodule ℝ X) [CompleteSpace S] (hX : IsUMDSpace X) : IsUMDSpace S := by
  obtain ⟨p, hp, C, hC, hUMD⟩ := hX
  exact ⟨p, hp, C, hC, hUMD.submodule S⟩

/-- Finite product inheritance of `IsUMDWith` for `1 ≤ p` and `C₁, C₂ ≥ 0`:
`IsUMDWith (X × Y) p (C₁ + C₂)`. -/
theorem IsUMDWith.prod {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p C₁ C₂ : ℝ} (hp : 1 ≤ p) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hX : IsUMDWith X p C₁) (hY : IsUMDWith Y p C₂) :
    IsUMDWith (X × Y) p (C₁ + C₂) := by
  rw [isUMDWith_def] at hX hY ⊢
  intro Ω _ P _ ℱ d hd hd_Lp ε hε n
  let π₁ : X × Y →L[ℝ] X := ContinuousLinearMap.fst ℝ X Y
  let π₂ : X × Y →L[ℝ] Y := ContinuousLinearMap.snd ℝ X Y
  let d₁ : ℕ → Ω → X := fun k ω ↦ π₁ (d k ω)
  let d₂ : ℕ → Ω → Y := fun k ω ↦ π₂ (d k ω)
  have hd₁_Lp : ∀ k, MemLp (d₁ k) (ENNReal.ofReal p) P :=
    fun k ↦ (hd_Lp k).continuousLinearMap_comp π₁
  have hd₂_Lp : ∀ k, MemLp (d₂ k) (ENNReal.ofReal p) P :=
    fun k ↦ (hd_Lp k).continuousLinearMap_comp π₂
  have hdecomp : signWeightedMartingaleSum ε d n =
      (fun ω ↦ (signWeightedMartingaleSum ε d₁ n ω, (0 : Y))) +
      (fun ω ↦ ((0 : X), signWeightedMartingaleSum ε d₂ n ω)) := by
    ext ω <;> simp [d₁, d₂, π₁, π₂, Prod.fst_sum, Prod.snd_sum]
  have htri : eLpNorm (signWeightedMartingaleSum ε d n) (ENNReal.ofReal p) P ≤
      eLpNorm (fun ω ↦ (signWeightedMartingaleSum ε d₁ n ω, (0 : Y))) (ENNReal.ofReal p) P +
      eLpNorm (fun ω ↦ ((0 : X), signWeightedMartingaleSum ε d₂ n ω)) (ENNReal.ofReal p) P := by
    rw [hdecomp]; exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
  have hle_fst : eLpNorm (MeasureTheory.martingaleSum d₁ n) (ENNReal.ofReal p) P ≤
      eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P := by
    refine eLpNorm_mono_ae
      (memLp_martingaleSum hd₁_Lp n).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [show MeasureTheory.martingaleSum d₁ n ω = π₁ (MeasureTheory.martingaleSum d n ω) by
      simp [MeasureTheory.martingaleSum_def, d₁, map_sum]]
    exact norm_fst_le _
  have hle_snd : eLpNorm (MeasureTheory.martingaleSum d₂ n) (ENNReal.ofReal p) P ≤
      eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P := by
    refine eLpNorm_mono_ae
      (memLp_martingaleSum hd₂_Lp n).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [show MeasureTheory.martingaleSum d₂ n ω = π₂ (MeasureTheory.martingaleSum d n ω) by
      simp [MeasureTheory.martingaleSum_def, d₂, map_sum]]
    exact norm_snd_le _
  have hae₁ : AEStronglyMeasurable (fun ω ↦ (signWeightedMartingaleSum ε d₁ n ω, (0 : Y))) P :=
    (memLp_signWeightedMartingaleSum ε hd₁_Lp n).aestronglyMeasurable.prodMk
      aestronglyMeasurable_const
  have hae₂ : AEStronglyMeasurable (fun ω ↦ ((0 : X), signWeightedMartingaleSum ε d₂ n ω)) P :=
    aestronglyMeasurable_const.prodMk
      (memLp_signWeightedMartingaleSum ε hd₂_Lp n).aestronglyMeasurable
  rw [← eLpNorm_norm _ hae₁,
    show (fun ω ↦ ‖(signWeightedMartingaleSum ε d₁ n ω, (0 : Y))‖) =
      fun ω ↦ ‖signWeightedMartingaleSum ε d₁ n ω‖ by ext ω; simp [Prod.norm_def],
    eLpNorm_norm _ (memLp_signWeightedMartingaleSum ε hd₁_Lp n).aestronglyMeasurable,
    ← eLpNorm_norm _ hae₂,
    show (fun ω ↦ ‖((0 : X), signWeightedMartingaleSum ε d₂ n ω)‖) =
      fun ω ↦ ‖signWeightedMartingaleSum ε d₂ n ω‖ by ext ω; simp [Prod.norm_def],
    eLpNorm_norm _ (memLp_signWeightedMartingaleSum ε hd₂_Lp n).aestronglyMeasurable] at htri
  calc
    eLpNorm (signWeightedMartingaleSum ε d n) (ENNReal.ofReal p) P
        ≤ eLpNorm (signWeightedMartingaleSum ε d₁ n) (ENNReal.ofReal p) P +
            eLpNorm (signWeightedMartingaleSum ε d₂ n) (ENNReal.ofReal p) P := htri
    _ ≤ ENNReal.ofReal C₁ * eLpNorm (MeasureTheory.martingaleSum d₁ n) (ENNReal.ofReal p) P +
          ENNReal.ofReal C₂ * eLpNorm (MeasureTheory.martingaleSum d₂ n) (ENNReal.ofReal p) P :=
        add_le_add (hX Ω P ℱ d₁ (isMartingaleDifference_comp_clm hd π₁) hd₁_Lp ε hε n)
          (hY Ω P ℱ d₂ (isMartingaleDifference_comp_clm hd π₂) hd₂_Lp ε hε n)
    _ ≤ ENNReal.ofReal C₁ * eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P +
          ENNReal.ofReal C₂ * eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P := by
        gcongr
    _ = ENNReal.ofReal (C₁ + C₂) *
          eLpNorm (MeasureTheory.martingaleSum d n) (ENNReal.ofReal p) P := by
        rw [← add_mul, ENNReal.ofReal_add hC₁ hC₂]

end UMDBanachSpaces

/-! ### Section 2: $\gamma$-Radonifying Elementary Processes and Itô Isomorphism -/

section GammaElementaryAndItoIsomorphism

private lemma monotoneOn_step {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {j : ℕ} (hj : j < n) : τ j ≤ τ (j + 1) :=
  hτ (Nat.le_of_lt hj) (Nat.succ_le_of_lt hj) (Nat.le_succ j)

private lemma monotoneOn_step_le {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {j k : ℕ} (hlt : j < k) (hk : k < n) : τ (j + 1) ≤ τ k :=
  hτ ((Nat.succ_le_of_lt hlt).trans (Nat.le_of_lt hk)) (Nat.le_of_lt hk)
    (Nat.succ_le_of_lt hlt)

private noncomputable def stepIndicatorLp (τ : ℕ → ℝ≥0) (T : ℝ≥0) (j : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (τ j : ℝ)) (b := (τ (j + 1) : ℝ)))
    ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne (1 : ℝ)

private lemma inner_stepIndicatorLp_self {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (T : ℝ≥0) {j : ℕ} (hj : j < n) :
    ⟪stepIndicatorLp τ T j, stepIndicatorLp τ T j⟫_ℝ =
      ((min (τ (j + 1)) T : ℝ) - (min (τ j) T : ℝ)) := by
  rw [stepIndicatorLp, MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    Set.inter_self, Measure.real_def,
    Measure.restrict_apply (measurableSet_Ioc (a := (τ j : ℝ)) (b := (τ (j + 1) : ℝ))),
    Set.Ioc_inter_Ioc, max_eq_left (NNReal.coe_nonneg (τ j)), Real.volume_Ioc]
  have hle : τ j ≤ τ (j + 1) := monotoneOn_step hτ hj
  rcases le_total (τ j) T with hjT | hTj
  · have hmin1 : (min (τ j) T : ℝ) = (τ j : ℝ) := congrArg NNReal.toReal (min_eq_left hjT)
    have hmin2 : min (τ (j + 1) : ℝ) (T : ℝ) = (min (τ (j + 1)) T : ℝ) := by simp
    have hsub : 0 ≤ (min (τ (j + 1)) T : ℝ) - (τ j : ℝ) := by
      simp only [sub_nonneg, NNReal.coe_le_coe, le_min_iff]; exact ⟨hle, hjT⟩
    rw [hmin2, ENNReal.toReal_ofReal hsub, hmin1]
  · have hTj1 : T ≤ τ (j + 1) := hTj.trans hle
    rw [min_eq_right (NNReal.coe_le_coe.mpr hTj1),
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hTj)), ENNReal.toReal_zero,
      min_eq_right (NNReal.coe_le_coe.mpr hTj), sub_self]

private lemma norm_sq_stepIndicatorLp {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (T : ℝ≥0) {j : ℕ} (hj : j < n) :
    ‖stepIndicatorLp τ T j‖ ^ 2 = ((min (τ (j + 1)) T : ℝ) - (min (τ j) T : ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, inner_stepIndicatorLp_self hτ T hj]

private lemma inner_stepIndicatorLp_of_ne {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (T : ℝ≥0) {j k : ℕ} (hj : j < n) (hk : k < n)
    (hjk : j ≠ k) :
    ⟪stepIndicatorLp τ T j, stepIndicatorLp τ T k⟫_ℝ = 0 := by
  rw [stepIndicatorLp, stepIndicatorLp,
    MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  have hinter : Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ) ∩ Set.Ioc (τ k : ℝ) (τ (k + 1) : ℝ) = ∅ := by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact (Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
        (monotoneOn_step_le hτ hlt hk))).inter_eq
    · exact (hjk rfl).elim
    · rw [Set.inter_comm]
      exact (Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
        (monotoneOn_step_le hτ hgt hj))).inter_eq
  simp [hinter]

private lemma integral_mul_coord_stdGaussian_local {n : ℕ} (i j : Fin n) :
    ∫ g : EuclideanSpace ℝ (Fin n), g i * g j
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = if i = j then 1 else 0 := by
  have hcov := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    IsGaussian.memLp_two_id (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [covarianceBilin_stdGaussian,
    show ∫ x : EuclideanSpace ℝ (Fin n), id x ∂stdGaussian _ = 0 from integral_id_stdGaussian]
    at hcov
  simp only [sub_zero, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
    one_mul] at hcov
  rw [← hcov]
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j _⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]
  by_cases h : i = j <;> simp [h]

private lemma gaussianSecondMoment_innerProductSpace_sq {n : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (y : Fin n → K) :
    TauCeti.gaussianSecondMoment y ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 := by
  rw [TauCeti.gaussianSecondMoment_sq]
  simp_rw [show ∀ g : EuclideanSpace ℝ (Fin n),
      ‖∑ i : Fin n, g i • y i‖ ^ 2 = ∑ i, ∑ j, (g i * g j) * ⟪y i, y j⟫_ℝ by
    intro g; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [real_inner_smul_left,
      real_inner_smul_right]; ring]
  have hint (i j : Fin n) :
      Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ (g i * g j) * ⟪y i, y j⟫_ℝ)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id)).mul_const _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_mul_const, integral_mul_coord_stdGaussian_local]
  simp

/-- Elementary finite-rank operator `L²((0, T]) →L[ℝ] X` associated with a step partition
`τ : ℕ → ℝ≥0`, `n : ℕ` steps, and coefficients `a : ℕ → X`, mapping `f` to
`∑ j ∈ Finset.range n, (∫ t in Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ), f t) • a j`. -/
@[expose]
def elementaryTimeOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → X) (T : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) →L[ℝ] X :=
  ∑ j ∈ Finset.range n,
    (innerSL ℝ
      (indicatorConstLp 2 (measurableSet_Ioc (a := (τ j : ℝ)) (b := (τ (j + 1) : ℝ)))
        ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne (1 : ℝ))).smulRight
      (a j)

/-- Definitional expansion of `ProbabilityTheory.elementaryTimeOp` on `L²((0, T])` indicators. -/
theorem elementaryTimeOp_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → X) (T : ℝ≥0) :
    elementaryTimeOp τ n a T =
      ∑ j ∈ Finset.range n,
        (innerSL ℝ
          (indicatorConstLp 2 (measurableSet_Ioc (a := (τ j : ℝ)) (b := (τ (j + 1) : ℝ)))
            ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne
            (1 : ℝ))).smulRight (a j) := rfl

/-- Lift of `elementaryTimeOp τ n a T` to the Banach ideal `TauCeti.GammaRadonifyingOp`
of $\gamma$-radonifying operators from `L²((0, T])` into `X`. -/
@[expose]
def elementaryGammaOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → X) (T : ℝ≥0) :
    TauCeti.GammaRadonifyingOp
      (Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) X :=
  ∑ j ∈ Finset.range n,
    TauCeti.GammaRadonifyingOp.rankOne
      (indicatorConstLp 2 (measurableSet_Ioc (a := (τ j : ℝ)) (b := (τ (j + 1) : ℝ)))
        ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne (1 : ℝ))
      (a j)

/-- Definitional expansion of `ProbabilityTheory.elementaryGammaOp`. -/
theorem elementaryGammaOp_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → X) (T : ℝ≥0) :
    elementaryGammaOp τ n a T =
      ∑ j ∈ Finset.range n,
        TauCeti.GammaRadonifyingOp.rankOne
          (indicatorConstLp 2 (measurableSet_Ioc (a := (τ j : ℝ)) (b := (τ (j + 1) : ℝ)))
            ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne (1 : ℝ))
          (a j) := rfl

/-- The underlying bounded linear operator of `elementaryGammaOp τ n a T` is
`elementaryTimeOp τ n a T`. -/
@[simp]
theorem toContinuousLinearMap_elementaryGammaOp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → X) (T : ℝ≥0) :
    (elementaryGammaOp τ n a T).toContinuousLinearMap = elementaryTimeOp τ n a T := by
  rw [← TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply (elementaryGammaOp τ n a T),
    elementaryGammaOp, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply,
    TauCeti.GammaRadonifyingOp.toContinuousLinearMap_rankOne]

/-- Evaluation of `elementaryTimeOp τ n a T` on `f : L²((0, T])` as a sum of set integrals. -/
theorem elementaryTimeOp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → X) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    elementaryTimeOp τ n a T f =
      ∑ j ∈ Finset.range n,
        (∫ t in Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ),
          f t ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) • a j := by
  rw [elementaryTimeOp, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    MeasureTheory.L2.inner_indicatorConstLp_one]

/-- Zero coefficient sequence yields zero `elementaryGammaOp`. -/
@[simp]
theorem elementaryGammaOp_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (T : ℝ≥0) :
    elementaryGammaOp τ n (0 : ℕ → X) T = 0 := by simp [elementaryGammaOp]

/-- Additivity of `elementaryGammaOp` in the coefficient sequence. -/
theorem elementaryGammaOp_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (a b : ℕ → X) (T : ℝ≥0) :
    elementaryGammaOp τ n (a + b) T = elementaryGammaOp τ n a T + elementaryGammaOp τ n b T := by
  simp [elementaryGammaOp, Finset.sum_add_distrib]

/-- Scalar homogeneity of `elementaryGammaOp` in the coefficient sequence. -/
theorem elementaryGammaOp_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) (n : ℕ) (c : ℝ) (a : ℕ → X) (T : ℝ≥0) :
    elementaryGammaOp τ n (c • a) T = c • elementaryGammaOp τ n a T := by
  simp [elementaryGammaOp, Finset.smul_sum]

/-- Triangle-inequality upper bound on `‖elementaryGammaOp τ n a T‖` in any real Banach space. -/
theorem norm_elementaryGammaOp_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → X) (T : ℝ≥0) :
    ‖elementaryGammaOp τ n a T‖ ≤
      ∑ j ∈ Finset.range n,
        Real.sqrt ((min (τ (j + 1)) T : ℝ) - (min (τ j) T : ℝ)) * ‖a j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  change ‖TauCeti.GammaRadonifyingOp.rankOne (stepIndicatorLp τ T j) (a j)‖ ≤ _
  rw [TauCeti.GammaRadonifyingOp.norm_rankOne,
    ← Real.sqrt_sq (norm_nonneg (stepIndicatorLp τ T j)),
    norm_sq_stepIndicatorLp hτ T (Finset.mem_range.mp hj)]

/-- **Exact Hilbert-Space $\gamma$-Norm Identity**: for a monotone partition `τ` and Hilbert-space
coefficients `a : ℕ → H`,
`‖elementaryGammaOp τ n a T‖^2 = ∑ j < n, (min (τ (j + 1)) T - min (τ j) T) * ‖a j‖^2`. -/
theorem norm_sq_elementaryGammaOp_eq_of_innerProductSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → H) (T : ℝ≥0) :
    ‖elementaryGammaOp τ n a T‖ ^ 2 =
      ∑ j ∈ Finset.range n,
        ((min (τ (j + 1)) T : ℝ) - (min (τ j) T : ℝ)) * ‖a j‖ ^ 2 := by
  let H_T : Type := Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))
  let ℓ : ℕ → ℝ := fun j ↦ (min (τ (j + 1)) T : ℝ) - (min (τ j) T : ℝ)
  have hℓ_nonneg : ∀ j ∈ Finset.range n, 0 ≤ ℓ j := fun j hj ↦ by
    dsimp only [ℓ]; rw [← norm_sq_stepIndicatorLp hτ T (Finset.mem_range.mp hj)]; exact sq_nonneg _
  let S : Finset ℕ := (Finset.range n).filter (fun j ↦ 0 < ℓ j)
  let M : ℕ := S.card
  let eIdx : Fin M ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let b : Fin M → H_T := fun m ↦
    (‖stepIndicatorLp τ T (eIdx m).1‖)⁻¹ • stepIndicatorLp τ T (eIdx m).1
  have hm_mem : ∀ m : Fin M, (eIdx m).1 < n ∧ 0 < ℓ (eIdx m).1 := fun m ↦ by
    have hmem := (eIdx m).2
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    exact hmem
  have hb_norm_pos : ∀ m : Fin M, 0 < ‖stepIndicatorLp τ T (eIdx m).1‖ := fun m ↦
    norm_pos_iff.mpr fun h0 ↦ (hm_mem m).2.ne' (by
      dsimp only [ℓ]
      rw [← norm_sq_stepIndicatorLp hτ T (hm_mem m).1, h0, norm_zero, zero_pow two_ne_zero])
  have hb : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [↓reduceIte, b, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq]
      field_simp [(hb_norm_pos m₁).ne']
    · simp only [hm, ↓reduceIte, b, inner_smul_left, inner_smul_right, conj_trivial]
      rw [inner_stepIndicatorLp_of_ne hτ T (hm_mem m₁).1 (hm_mem m₂).1
        (fun h ↦ hm (eIdx.injective (Subtype.ext h))), mul_zero, mul_zero]
  have hker : ∀ x ∈ (Submodule.span ℝ (Set.range b))ᗮ, elementaryTimeOp τ n a T x = 0 := by
    intro x hx
    rw [elementaryTimeOp, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    change (innerSL ℝ (stepIndicatorLp τ T j)).smulRight (a j) x = 0
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    by_cases hpos : 0 < ℓ j
    · let m : Fin M := eIdx.symm ⟨j, Finset.mem_filter.mpr ⟨hj, hpos⟩⟩
      have hm_eq : (eIdx m).1 = j :=
        congrArg Subtype.val (eIdx.apply_symm_apply ⟨j, Finset.mem_filter.mpr ⟨hj, hpos⟩⟩)
      have hspan : stepIndicatorLp τ T j = ‖stepIndicatorLp τ T j‖ • b m := by
        dsimp only [b]
        rw [hm_eq, smul_smul, mul_inv_cancel₀ (by rw [← hm_eq]; exact (hb_norm_pos m).ne'),
          one_smul]
      rw [hspan, inner_smul_left, conj_trivial,
        hx (b m) (Submodule.subset_span ⟨m, rfl⟩), mul_zero, zero_smul]
    · have hnorm0 : ‖stepIndicatorLp τ T j‖ = 0 :=
        sq_eq_zero_iff.mp ((norm_sq_stepIndicatorLp hτ T (Finset.mem_range.mp hj)).trans
          (le_antisymm (not_lt.mp hpos) (hℓ_nonneg j hj)))
      rw [norm_eq_zero.mp hnorm0, inner_zero_left, zero_smul]
  have heval : ∀ m : Fin M,
      elementaryTimeOp τ n a T (b m) = ‖stepIndicatorLp τ T (eIdx m).1‖ • a (eIdx m).1 := by
    intro m
    let j := (eIdx m).1
    have hj_lt : j < n := (hm_mem m).1
    rw [elementaryTimeOp, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · change (innerSL ℝ (stepIndicatorLp τ T j)).smulRight (a j) (b m) = _
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      dsimp only [b, j]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
      congr 1; field_simp [(hb_norm_pos m).ne']
    · intro k hk hkj
      change (innerSL ℝ (stepIndicatorLp τ T k)).smulRight (a k) (b m) = 0
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      dsimp only [b]
      rw [inner_smul_right, inner_stepIndicatorLp_of_ne hτ T (Finset.mem_range.mp hk) hj_lt hkj,
        mul_zero, zero_smul]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hj_lt)).elim
  rw [TauCeti.GammaRadonifyingOp.norm_eq_toReal_gammaENorm,
    toContinuousLinearMap_elementaryGammaOp,
    (elementaryTimeOp τ n a T).gammaENorm_eq_of_orthonormal_span hb hker,
    ENNReal.toReal_ofReal (TauCeti.gaussianSecondMoment_nonneg _),
    gaussianSecondMoment_innerProductSpace_sq]
  have hsum_m :
      (∑ m : Fin M, ‖elementaryTimeOp τ n a T (b m)‖ ^ 2) = ∑ j ∈ S, ℓ j * ‖a j‖ ^ 2 := by
    rw [show (fun m : Fin M ↦ ‖elementaryTimeOp τ n a T (b m)‖ ^ 2) =
        fun m : Fin M ↦ ℓ (eIdx m).1 * ‖a (eIdx m).1‖ ^ 2 by
      ext m; rw [heval m, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow,
        norm_sq_stepIndicatorLp hτ T (hm_mem m).1]]
    exact (Fintype.sum_equiv eIdx _ (fun s : S ↦ ℓ s.1 * ‖a s.1‖ ^ 2) (fun _ ↦ rfl)).trans
      (Finset.sum_coe_sort S (fun j ↦ ℓ j * ‖a j‖ ^ 2))
  rw [hsum_m, ← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j ↦ 0 < ℓ j)]
  have hrest : (∑ j ∈ (Finset.range n).filter (fun j ↦ ¬ 0 < ℓ j), ℓ j * ‖a j‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      rw [le_antisymm (not_lt.mp hj.2) (hℓ_nonneg j hj.1), zero_mul]
  rw [hrest, add_zero]

/-- Exact Hilbert-space $\gamma$-norm formula (square-root form). -/
theorem norm_elementaryGammaOp_eq_of_innerProductSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → H) (T : ℝ≥0) :
    ‖elementaryGammaOp τ n a T‖ =
      Real.sqrt (∑ j ∈ Finset.range n,
        ((min (τ (j + 1)) T : ℝ) - (min (τ j) T : ℝ)) * ‖a j‖ ^ 2) := by
  rw [← norm_sq_elementaryGammaOp_eq_of_innerProductSpace hτ a T, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def rankOneRightCLM {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (h : H) :
    Y →L[ℝ] TauCeti.GammaRadonifyingOp H Y :=
  LinearMap.mkContinuous
    { toFun := TauCeti.GammaRadonifyingOp.rankOne h
      map_add' := TauCeti.GammaRadonifyingOp.rankOne_add_right h
      map_smul' := fun c y ↦ TauCeti.GammaRadonifyingOp.rankOne_smul_right c h y }
    ‖h‖
    (fun y ↦ by dsimp only [LinearMap.coe_mk,
      AddHom.coe_mk]; rw [TauCeti.GammaRadonifyingOp.norm_rankOne])

/-- Strong measurability of `ω ↦ elementaryGammaOp τ n (fun j ↦ a j ω) T` for measurable
coefficient processes `a j`. -/
theorem aestronglyMeasurable_elementaryGammaOp {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℕ → ℝ≥0) {n : ℕ} {a : ℕ → Ω → X} (ha : ∀ j < n, AEStronglyMeasurable (a j) P)
    (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ elementaryGammaOp τ n (fun j ↦ a j ω) T) P := by
  rw [show (fun ω ↦ elementaryGammaOp τ n (fun j ↦ a j ω) T) =
      ∑ j ∈ Finset.range n, fun ω ↦ rankOneRightCLM (stepIndicatorLp τ T j) (a j ω) by
    ext ω; simp [elementaryGammaOp, stepIndicatorLp, rankOneRightCLM]]
  exact Finset.aestronglyMeasurable_sum (Finset.range n) fun j hj ↦
    (rankOneRightCLM (stepIndicatorLp τ T j)).continuous.comp_aestronglyMeasurable
      (ha j (Finset.mem_range.mp hj))

private lemma memLp_elementaryGammaOp_norm {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (τ : ℕ → ℝ≥0) {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {a : ℕ → Ω → H} (ha : ∀ j < n, AEStronglyMeasurable (a j) P)
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (T : ℝ≥0) :
    MemLp (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖) 2 P := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_elementaryGammaOp τ ha T).norm]
  simp_rw [Real.norm_eq_abs, sq_abs, norm_sq_elementaryGammaOp_eq_of_innerProductSpace hτ _ T]
  exact integrable_finsetSum (Finset.range n) fun j hj ↦
    ((ha₂ j (Finset.mem_range.mp hj)).integrable_norm_pow (by norm_num)).const_mul _

/-- A real normed space `X` satisfies the *two-sided $L^p$ Itô isomorphism* with exponent `p > 0`
and constants `0 < c ≤ C` (`SatisfiesItoIsomorphism X p c C`) if for every filtered Brownian motion
`W` on a probability space `(Ω, mΩ, P)` (`Ω : Type`), finite horizon `T : ℝ≥0`, and adapted
elementary step process `(τ, n, a)` with `a j` strongly `ℱ (τ j)`-measurable and in `L^p(P; X)`,
the $L^p(P; X)$ norm of `simpleVectorGains τ n a W T` is bounded above and below by `c` and `C`
times the $L^p(P)$ norm of `ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖`. -/
def SatisfiesItoIsomorphism (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p c C : ℝ) : Prop :=
  0 < p ∧ 0 < c ∧ 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℝ≥0 ‹_›) (W : ℝ≥0 → Ω → ℝ), IsFilteredPreBrownianReal ℱ W P →
      ∀ (T : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → X), MonotoneOn τ (Set.Iic n) →
        (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) →
        (∀ j < n, MemLp (a j) (ENNReal.ofReal p) P) →
        ENNReal.ofReal c *
            eLpNorm (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖)
              (ENNReal.ofReal p) P ≤
          eLpNorm (simpleVectorGains τ n a W T) (ENNReal.ofReal p) P ∧
        eLpNorm (simpleVectorGains τ n a W T) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal C *
            eLpNorm (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖)
              (ENNReal.ofReal p) P

/-- Definitional expansion of `ProbabilityTheory.SatisfiesItoIsomorphism`. -/
theorem satisfiesItoIsomorphism_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p c C : ℝ) :
    SatisfiesItoIsomorphism X p c C ↔
      0 < p ∧ 0 < c ∧ 0 < C ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ≥0 ‹_›) (W : ℝ≥0 → Ω → ℝ), IsFilteredPreBrownianReal ℱ W P →
          ∀ (T : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → X), MonotoneOn τ (Set.Iic n) →
            (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) →
            (∀ j < n, MemLp (a j) (ENNReal.ofReal p) P) →
            ENNReal.ofReal c *
                eLpNorm (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖)
                  (ENNReal.ofReal p) P ≤
              eLpNorm (simpleVectorGains τ n a W T) (ENNReal.ofReal p) P ∧
            eLpNorm (simpleVectorGains τ n a W T) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal C *
                eLpNorm (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖)
                  (ENNReal.ofReal p) P := Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.SatisfiesItoIsomorphism`. -/
@[simp, grind =]
theorem satisfiesItoIsomorphism_iff (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p c C : ℝ) :
    SatisfiesItoIsomorphism X p c C ↔
      0 < p ∧ 0 < c ∧ 0 < C ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ≥0 ‹_›) (W : ℝ≥0 → Ω → ℝ), IsFilteredPreBrownianReal ℱ W P →
          ∀ (T : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → X), MonotoneOn τ (Set.Iic n) →
            (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) →
            (∀ j < n, MemLp (a j) (ENNReal.ofReal p) P) →
            ENNReal.ofReal c *
                eLpNorm (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖)
                  (ENNReal.ofReal p) P ≤
              eLpNorm (simpleVectorGains τ n a W T) (ENNReal.ofReal p) P ∧
            eLpNorm (simpleVectorGains τ n a W T) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal C *
                eLpNorm (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖)
                  (ENNReal.ofReal p) P := Iff.rfl

/-- Monotonicity of `ProbabilityTheory.SatisfiesItoIsomorphism` in the equivalence constants
`0 < c' ≤ c` and `C ≤ C'`. -/
theorem satisfiesItoIsomorphism_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p c c' C C' : ℝ}
    (h : SatisfiesItoIsomorphism X p c C) (hc' : 0 < c') (hcc' : c' ≤ c) (hCC' : C ≤ C') :
    SatisfiesItoIsomorphism X p c' C' := by
  rw [satisfiesItoIsomorphism_def] at h ⊢
  refine ⟨h.1, hc', lt_of_lt_of_le h.2.2.1 hCC', fun Ω _ P _ ℱ W hW T τ n a hτ ha ha_Lp ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h.2.2.2 Ω P ℱ W hW T τ n a hτ ha ha_Lp
  exact ⟨le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcc') _) hlo,
    hhi.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCC') _)⟩

/-- Negative witness: `ProbabilityTheory.SatisfiesItoIsomorphism` fails whenever `p ≤ 0`. -/
theorem not_satisfiesItoIsomorphism_of_nonpos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p c C : ℝ} (hp : p ≤ 0) : ¬ SatisfiesItoIsomorphism X p c C :=
  fun h ↦ (not_lt_of_ge hp) h.1

private lemma indepFun_brownianStep_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) :
    IndepFun (fun ω ↦ W t ω - W s ω) ξ P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (hW.indep_sub hst) hξ.measurable.comap_le

private lemma indepFun_brownianStep_norm {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X]
    (hW : IsFilteredPreBrownianReal ℱ W P) {u v t : ℝ≥0} (huv : u ≤ v)
    {ξ : Ω → X} (hξ : StronglyMeasurable[ℱ u] ξ) :
    IndepFun (fun ω ↦ W (min v t) ω - W (min u t) ω) (fun ω ↦ ‖ξ ω‖) P := by
  rcases le_total u t with hut | htu
  · rw [min_eq_left hut]
    exact indepFun_brownianStep_real hW (le_min huv hut) hξ.norm
  · rw [show (fun ω ↦ W (min v t) ω - W (min u t) ω) = fun _ ↦ (0 : ℝ) by
      ext ω; rw [min_eq_right htu, min_eq_right (htu.trans huv), sub_self]]
    exact indepFun_const_left (0 : ℝ) (fun ω ↦ ‖ξ ω‖)

private lemma memLp_brownianStep_smul {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hW : IsFilteredPreBrownianReal ℱ W P) {u v t : ℝ≥0} (huv : u ≤ v)
    {ξ : Ω → X} (hξ : StronglyMeasurable[ℱ u] ξ) (hξ₂ : MemLp ξ 2 P) :
    MemLp (fun ω ↦ (W (min v t) ω - W (min u t) ω) • ξ ω) 2 P := by
  have hΔ_mem : MemLp (fun ω ↦ W (min v t) ω - W (min u t) ω) 2 P :=
    (hW.hasLaw_sub_of_le (min_le_min huv le_rfl)).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hae : AEStronglyMeasurable (fun ω ↦ (W (min v t) ω - W (min u t) ω) • ξ ω) P :=
    hΔ_mem.aestronglyMeasurable.smul (hξ.mono (ℱ.le u)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm (f := fun ω ↦ (W (min v t) ω - W (min u t) ω) • ξ ω) hae]
  refine (((indepFun_brownianStep_norm hW huv hξ).comp
    (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    hΔ_mem.integrable_sq (hξ₂.integrable_norm_pow (by norm_num))).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rfl

private lemma integral_norm_sq_brownianStep_smul {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hW : IsFilteredPreBrownianReal ℱ W P) {u v t : ℝ≥0} (huv : u ≤ v)
    {ξ : Ω → H} (hξ : StronglyMeasurable[ℱ u] ξ) (hξ₂ : MemLp ξ 2 P) :
    ∫ ω, ‖(W (min v t) ω - W (min u t) ω) • ξ ω‖ ^ 2 ∂P =
      ((min v t : ℝ) - (min u t : ℝ)) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P := by
  have hsr : min u t ≤ min v t := min_le_min huv le_rfl
  have hind_sq :
      IndepFun (fun ω ↦ (W (min v t) ω - W (min u t) ω) ^ 2) (fun ω ↦ ‖ξ ω‖ ^ 2) P :=
    (indepFun_brownianStep_norm hW huv hξ).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hpt : (fun ω ↦ ‖(W (min v t) ω - W (min u t) ω) • ξ ω‖ ^ 2) =
      (fun ω ↦ (W (min v t) ω - W (min u t) ω) ^ 2) * (fun ω ↦ ‖ξ ω‖ ^ 2) := by
    ext ω; simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hpt, hind_sq.integral_mul_eq_mul_integral
    ((hW.hasLaw_sub_of_le hsr).memLp
      (memLp_id_gaussianReal' 2 (by norm_num))).integrable_sq.aestronglyMeasurable
    (hξ₂.integrable_norm_pow (by norm_num)).aestronglyMeasurable]
  congr 1; simpa [Real.norm_eq_abs, sq_abs] using hW.toIsPreBrownianReal.integral_sq_sub_of_le hsr

private lemma integral_inner_brownianStep_smul_eq_zero {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {u₁ v₁ u₂ v₂ t : ℝ≥0} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) (h12 : v₁ ≤ u₂)
    {ξ₁ ξ₂ : Ω → H} (hξ₁ : StronglyMeasurable[ℱ u₁] ξ₁) (hξ₁₂ : MemLp ξ₁ 2 P)
    (hξ₂ : StronglyMeasurable[ℱ u₂] ξ₂) (hξ₂₂ : MemLp ξ₂ 2 P) :
    ∫ ω, ⟪(W (min v₁ t) ω - W (min u₁ t) ω) • ξ₁ ω,
        (W (min v₂ t) ω - W (min u₂ t) ω) • ξ₂ ω⟫_ℝ ∂P = 0 := by
  rcases le_total u₂ t with hu₂t | htu₂
  · have hs₂ : min u₂ t = u₂ := min_eq_left hu₂t
    have hr₂ : u₂ ≤ min v₂ t := le_min h2 hu₂t
    let f : Ω → ℝ := fun ω ↦ ⟪(W (min v₁ t) ω - W (min u₁ t) ω) • ξ₁ ω, ξ₂ ω⟫_ℝ
    let g : Ω → ℝ := fun ω ↦ W (min v₂ t) ω - W u₂ ω
    have hpt : (fun ω ↦ ⟪(W (min v₁ t) ω - W (min u₁ t) ω) • ξ₁ ω,
        (W (min v₂ t) ω - W (min u₂ t) ω) • ξ₂ ω⟫_ℝ) = f * g := by
      ext ω; simp only [Pi.mul_apply, f, g, hs₂, inner_smul_right, mul_comm]
    have hf_sm : StronglyMeasurable[ℱ u₂] f :=
      (((hW.adapted (min v₁ t)).mono
          (ℱ.mono ((min_le_left v₁ t).trans h12)) le_rfl).stronglyMeasurable.sub
        ((hW.adapted (min u₁ t)).mono
          (ℱ.mono ((min_le_left u₁ t).trans (h1.trans h12))) le_rfl).stronglyMeasurable
        |>.smul (hξ₁.mono (ℱ.mono (h1.trans h12)))).inner hξ₂
    have hf_int : Integrable f P := memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (memLp_brownianStep_smul hW h1 hξ₁ hξ₁₂) hξ₂₂)
    have hg_int : Integrable g P :=
      ((hW.hasLaw_sub_of_le hr₂).memLp (memLp_id_gaussianReal' 1 (by norm_num))).integrable le_rfl
    have hg_mean : ∫ ω, g ω ∂P = 0 := by
      rw [← integral_id_gaussianReal (μ := (0 : ℝ)) (v := min v₂ t - u₂)]
      exact (hW.hasLaw_sub_of_le hr₂).integral_eq
    rw [hpt, ((indepFun_brownianStep_real hW hr₂ hf_sm).symm).integral_mul_eq_mul_integral
      hf_int.aestronglyMeasurable hg_int.aestronglyMeasurable, hg_mean, mul_zero]
  · simp [min_eq_right htu₂, min_eq_right (htu₂.trans h2)]

/-- `L²(P; X)` closure of `simpleVectorGains τ n a W t` for `L²(P; X)` adapted step heights
`a j` (`j < n`) in any real Banach space `X`. -/
theorem memLp_simpleVectorGains_of_memLp {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → X} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    MemLp (simpleVectorGains τ n a W t) 2 P := by
  rw [show simpleVectorGains τ n a W t = fun ω ↦ ∑ j ∈ Finset.range n,
      (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω from
    funext fun ω ↦ simpleVectorGains_apply τ n a W t ω]
  exact memLp_finsetSum (Finset.range n) fun j hj ↦
    memLp_brownianStep_smul hW (monotoneOn_step hτ (Finset.mem_range.mp hj))
      (ha j (Finset.mem_range.mp hj)) (ha₂ j (Finset.mem_range.mp hj))

/-- **Hilbert-Space Elementary Itô Isometry**: for any real Hilbert space `H` and adapted `L²`
step process `(τ, n, a)`,
`∫ ω, ‖simpleVectorGains τ n a W t ω‖^2 ∂P =`
`∑ j < n, (min (τ (j + 1)) t - min (τ j) t) * ∫ ω, ‖a j ω‖^2 ∂P`. -/
theorem integral_sq_simpleVectorGains_eq_sum {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → H} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    ∫ ω, ‖simpleVectorGains τ n a W t ω‖ ^ 2 ∂P =
      ∑ j ∈ Finset.range n,
        ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)) * ∫ ω, ‖a j ω‖ ^ 2 ∂P := by
  let Y : ℕ → Ω → H := fun j ω ↦ (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω
  have hY_mem : ∀ j < n, MemLp (Y j) 2 P := fun j hj ↦
    memLp_brownianStep_smul hW (monotoneOn_step hτ hj) (ha j hj) (ha₂ j hj)
  have hint_pair : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      Integrable (fun ω ↦ ⟪Y j ω, Y k ω⟫_ℝ) P := fun j hj k hk ↦
    memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (hY_mem j (Finset.mem_range.mp hj))
        (hY_mem k (Finset.mem_range.mp hk)))
  have hpt : (fun ω ↦ ‖simpleVectorGains τ n a W t ω‖ ^ 2) =
      fun ω ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ⟪Y j ω, Y k ω⟫_ℝ := by
    ext ω; rw [simpleVectorGains_apply, ← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  rw [hpt, integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint_pair j hj k hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  rw [integral_finsetSum _ fun k hk ↦ hint_pair j hj k hk, Finset.sum_eq_single j]
  · simp_rw [real_inner_self_eq_norm_sq]
    exact integral_norm_sq_brownianStep_smul hW (monotoneOn_step hτ hj_lt) (ha j hj_lt)
      (ha₂ j hj_lt)
  · intro k hk hkj
    have hk_lt : k < n := Finset.mem_range.mp hk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact integral_inner_brownianStep_smul_eq_zero hW (monotoneOn_step hτ hj_lt)
        (monotoneOn_step hτ hk_lt) (monotoneOn_step_le hτ hlt hk_lt)
        (ha j hj_lt) (ha₂ j hj_lt) (ha k hk_lt) (ha₂ k hk_lt)
    · exact (hkj rfl).elim
    · rw [show (fun ω ↦ ⟪Y j ω, Y k ω⟫_ℝ) = fun ω ↦ ⟪Y k ω, Y j ω⟫_ℝ from
        funext fun ω ↦ real_inner_comm (Y k ω) (Y j ω)]
      exact integral_inner_brownianStep_smul_eq_zero hW (monotoneOn_step hτ hk_lt)
        (monotoneOn_step hτ hj_lt) (monotoneOn_step_le hτ hgt hj_lt)
        (ha k hk_lt) (ha₂ k hk_lt) (ha j hj_lt) (ha₂ j hj_lt)
  · exact fun hnot ↦ (hnot hj).elim

private lemma integral_sq_elementaryGammaOp_eq_sum {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {a : ℕ → Ω → H} (ha₂ : ∀ j < n, MemLp (a j) 2 P) (T : ℝ≥0) :
    ∫ ω, ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖ ^ 2 ∂P =
      ∑ j ∈ Finset.range n,
        ((min (τ (j + 1)) T : ℝ) - (min (τ j) T : ℝ)) * ∫ ω, ‖a j ω‖ ^ 2 ∂P := by
  simp_rw [norm_sq_elementaryGammaOp_eq_of_innerProductSpace hτ _ T]
  rw [integral_finsetSum _ fun j hj ↦
    ((ha₂ j (Finset.mem_range.mp hj)).integrable_norm_pow (by norm_num)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Exact `L²` norm coincidence between the elementary vector Itô integral
`simpleVectorGains τ n a W T` and the $\gamma$-radonifying norm of `elementaryGammaOp`
in any real inner product space `H`. -/
theorem eLpNorm_simpleVectorGains_eq_elementaryGammaOp
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → H} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (T : ℝ≥0) :
    eLpNorm (simpleVectorGains τ n a W T) (ENNReal.ofReal 2) P =
      eLpNorm (fun ω ↦ ‖elementaryGammaOp τ n (fun j ↦ a j ω) T‖) (ENNReal.ofReal 2) P := by
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [h2, (memLp_simpleVectorGains_of_memLp hW hτ ha ha₂ T).eLpNorm_eq_integral_rpow_norm
      two_ne_zero ENNReal.ofNat_ne_top,
    (memLp_elementaryGammaOp_norm τ hτ
      (fun j hj ↦ ((ha j hj).mono (ℱ.le (τ j))).aestronglyMeasurable) ha₂
      T).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [integral_sq_simpleVectorGains_eq_sum hW hτ ha ha₂ T,
    integral_sq_elementaryGammaOp_eq_sum hτ ha₂ T]

/-- **Hilbert-Space Itô Isomorphism Theorem**: every real inner product space `H`
satisfies `SatisfiesItoIsomorphism H 2 1 1`. -/
theorem satisfiesItoIsomorphism_two_one_of_innerProductSpace
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    SatisfiesItoIsomorphism H 2 1 1 := by
  rw [satisfiesItoIsomorphism_def]
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, fun Ω _ P _ ℱ W hW T τ n a hτ ha ha_Lp ↦ ?_⟩
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have heq := eLpNorm_simpleVectorGains_eq_elementaryGammaOp
    hW hτ ha (fun j hj ↦ by simpa [h2] using ha_Lp j hj) T
  rw [ENNReal.ofReal_one, one_mul, heq]
  exact ⟨le_rfl, le_rfl⟩

/-- Witness: `ℝ` satisfies `SatisfiesItoIsomorphism ℝ 2 1 1`. -/
theorem satisfiesItoIsomorphism_real : SatisfiesItoIsomorphism ℝ 2 1 1 :=
  satisfiesItoIsomorphism_two_one_of_innerProductSpace

/-- Witness: `EuclideanSpace ℝ (Fin d)` satisfies
`SatisfiesItoIsomorphism (EuclideanSpace ℝ (Fin d)) 2 1 1`. -/
theorem satisfiesItoIsomorphism_euclideanSpace (d : ℕ) :
    SatisfiesItoIsomorphism (EuclideanSpace ℝ (Fin d)) 2 1 1 :=
  satisfiesItoIsomorphism_two_one_of_innerProductSpace

end GammaElementaryAndItoIsomorphism

end ProbabilityTheory

end

end
