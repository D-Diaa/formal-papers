module

public import PaperLib.Probability.Martingale.Exponential.JumpMeasure
public import PaperLib.Probability.Martingale.Semimartingale.MinimalMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.Predictable.Basic

/-!
# Local Martingale Characteristics, Jump Compensators, and Doléans–Dade Exponentials

This module defines the foundational predicates and extended functionals for continuous-time
exponential martingales on `ℝ≥0`. All declarations compile under standard Lean axioms.

1. **Chikvinidze and Kabanov–Liptser–Shiryaev weights**:
   `PaperLib.ProbabilityTheory.chikvinidzeIntegrand` (`x^2 / (1 + x)` on `(-1, ∞)` extended by
   `⊤` on `(-∞, -1]`), `PaperLib.ProbabilityTheory.invOneAddENN` (`1 / (1 + x)` extended by `⊤`),
   and `PaperLib.ProbabilityTheory.klsIntegrand` (`x^2 / (1 + |x|)`), guarding against Mathlib's
   totalized division `1 / 0 = 0`.
2. **Local martingales, quadratic variations, jump compensators, and characteristics**:
   `PaperLib.ProbabilityTheory.IsCadlagLocalMartingale`,
   `PaperLib.ProbabilityTheory.IsContinuousQuadVar`,
   `PaperLib.ProbabilityTheory.IsJumpCompensator` (dual predictable projection), and
   `PaperLib.ProbabilityTheory.IsLocalMartingaleCharacteristics`.
3. **Extended Doléans–Dade exponential and stopped evaluations**:
   `PaperLib.ProbabilityTheory.doleansJumpExponent`,
   `PaperLib.ProbabilityTheory.cadlagDoleansDadeExp`,
   `PaperLib.ProbabilityTheory.cadlagDoleansDadeExpAt`,
   `PaperLib.ProbabilityTheory.quadVarAt`, and `PaperLib.ProbabilityTheory.jumpAt`, including
   explicit `⊤`-guards before `ENNReal.toReal`.

## Main definitions

* `PaperLib.ProbabilityTheory.chikvinidzeIntegrand`,
  `PaperLib.ProbabilityTheory.invOneAddENN`, `PaperLib.ProbabilityTheory.klsIntegrand`:
  extended nonnegative jump weights.
* `PaperLib.ProbabilityTheory.IsCadlagLocalMartingale`,
  `PaperLib.ProbabilityTheory.IsContinuousQuadVar`,
  `PaperLib.ProbabilityTheory.IsJumpCompensator`,
  `PaperLib.ProbabilityTheory.IsLocalMartingaleCharacteristics`: càdlàg local martingale
  characteristics and jump compensators.
* `PaperLib.ProbabilityTheory.doleansJumpExponent`,
  `PaperLib.ProbabilityTheory.cadlagDoleansDadeExp`,
  `PaperLib.ProbabilityTheory.cadlagDoleansDadeExpAt`,
  `PaperLib.ProbabilityTheory.quadVarAt`, `PaperLib.ProbabilityTheory.jumpAt`:
  extended Doléans–Dade exponential and stopped evaluations.

## Main results

* `PaperLib.ProbabilityTheory.chikvinidzeIntegrand_le_invOneAddENN`,
  `PaperLib.ProbabilityTheory.klsIntegrand_eq_chikvinidzeIntegrand`,
  `PaperLib.ProbabilityTheory.chikvinidzeIntegrand_le_ofReal_of_one_le`,
  `PaperLib.ProbabilityTheory.ofReal_le_two_mul_chikvinidzeIntegrand`: pointwise integrand
  inequalities and measurability.
* `PaperLib.ProbabilityTheory.Martingale.isCadlagLocalMartingale`,
  `PaperLib.ProbabilityTheory.IsJumpCompensator.measurable_predictable_jumpIntegralENN`,
  `PaperLib.ProbabilityTheory.jumpMeasure_sub_continuous`: local martingale, predictability,
  and jump-measure invariance results.
* `PaperLib.ProbabilityTheory.cadlagDoleansDadeExp_continuous`,
  `PaperLib.ProbabilityTheory.cadlagDoleansDadeExp_eq_zero_of_jump_neg_one`,
  `PaperLib.ProbabilityTheory.cadlagDoleansDadeExpAt_eq_zero_of_jump_neg_one`,
  `PaperLib.ProbabilityTheory.jumpIntegralENN_chikvinidze_eq_top_of_jump_neg_one`,
  `PaperLib.ProbabilityTheory.cadlagDoleansDadeExp_eq_doleansDadeJumpExp_of_finset`:
  continuity, `-1`-jump vanishing and divergence, and finite-jump bridge to
  `PaperLib.ProbabilityTheory.doleansDadeJumpExp`.

## References

* C. Doléans-Dade, *Quelques applications de la formule de changement de variables pour les
  semimartingales*, Z. Wahrsch. Verw. Gebiete 16 (1970), 181–194, doi:10.1007/bf00534595.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Grundlehren
  Math. Wiss. 288, Springer (2003), doi:10.1007/978-3-662-05265-5.
* P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Stoch. Model. Appl.
  Probab. 21, Springer (2005), doi:10.1007/978-3-662-10061-5.
* A. Sokol and N. R. Hansen, *Exponential martingales and changes of measure for counting
  processes*, Stoch. Anal. Appl. 33 (2015), 823–843, doi:10.1080/07362994.2015.1040890.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Chikvinidze and Kabanov–Liptser–Shiryaev extended integrands -/

section Integrands

/-- The extended nonnegative Chikvinidze weight `x ↦ x^2 / (1 + x)` on `(-1, ∞)`, taking the
extended value `⊤` on `(-∞, -1]` so that jumps of size `-1` contribute `+∞` rather than `0`. -/
@[expose]
def chikvinidzeIntegrand (x : ℝ) : ℝ≥0∞ :=
  if -1 < x then ENNReal.ofReal (x ^ 2 / (1 + x)) else ⊤

/-- Definitional unfolding of `chikvinidzeIntegrand`. -/
theorem chikvinidzeIntegrand_def (x : ℝ) :
    chikvinidzeIntegrand x =
      if -1 < x then ENNReal.ofReal (x ^ 2 / (1 + x)) else ⊤ := rfl

/-- Evaluation of `chikvinidzeIntegrand x` on the region `-1 < x`. -/
@[simp]
theorem chikvinidzeIntegrand_of_gt {x : ℝ} (hx : -1 < x) :
    chikvinidzeIntegrand x = ENNReal.ofReal (x ^ 2 / (1 + x)) := ite_eq_left hx

/-- Divergence of `chikvinidzeIntegrand x` to `⊤` on the region `x ≤ -1`. -/
@[simp]
theorem chikvinidzeIntegrand_of_le {x : ℝ} (hx : x ≤ -1) :
    chikvinidzeIntegrand x = ⊤ := ite_eq_right (not_lt.mpr hx)

/-- The Chikvinidze integrand vanishes at `0`. -/
theorem chikvinidzeIntegrand_zero : chikvinidzeIntegrand 0 = 0 := by
  simp [chikvinidzeIntegrand_of_gt]

/-- Borel measurability of `chikvinidzeIntegrand`. -/
theorem measurable_chikvinidzeIntegrand : Measurable chikvinidzeIntegrand :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_id.pow_const 2).div (measurable_const.add measurable_id)).ennreal_ofReal)
    measurable_const

/-- The extended nonnegative reciprocal weight `x ↦ 1 / (1 + x)` on `(-1, ∞)`, taking the
extended value `⊤` on `(-∞, -1]`. -/
@[expose]
def invOneAddENN (x : ℝ) : ℝ≥0∞ :=
  if -1 < x then ENNReal.ofReal (1 / (1 + x)) else ⊤

/-- Definitional unfolding of `invOneAddENN`. -/
theorem invOneAddENN_def (x : ℝ) :
    invOneAddENN x = if -1 < x then ENNReal.ofReal (1 / (1 + x)) else ⊤ := rfl

/-- Evaluation of `invOneAddENN x` on the region `-1 < x`. -/
@[simp]
theorem invOneAddENN_of_gt {x : ℝ} (hx : -1 < x) :
    invOneAddENN x = ENNReal.ofReal (1 / (1 + x)) := ite_eq_left hx

/-- Divergence of `invOneAddENN x` to `⊤` on the region `x ≤ -1`. -/
@[simp]
theorem invOneAddENN_of_le {x : ℝ} (hx : x ≤ -1) :
    invOneAddENN x = ⊤ := ite_eq_right (not_lt.mpr hx)

/-- Borel measurability of `invOneAddENN`. -/
theorem measurable_invOneAddENN : Measurable invOneAddENN :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.div (measurable_const.add measurable_id)).ennreal_ofReal)
    measurable_const

/-- On `[-1, 1]`, `chikvinidzeIntegrand x ≤ invOneAddENN x`. -/
theorem chikvinidzeIntegrand_le_invOneAddENN {x : ℝ} (hx : |x| ≤ 1) :
    chikvinidzeIntegrand x ≤ invOneAddENN x := by
  by_cases hgt : -1 < x
  · rw [chikvinidzeIntegrand_of_gt hgt, invOneAddENN_of_gt hgt]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
    exact div_le_div_of_nonneg_right hx2 (by linarith)
  · rw [chikvinidzeIntegrand_of_le (not_lt.mp hgt), invOneAddENN_of_le (not_lt.mp hgt)]

/-- The Kabanov–Liptser–Shiryaev weight `x ↦ x^2 / (1 + |x|)` in `ℝ≥0∞`. -/
@[expose]
def klsIntegrand (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (x ^ 2 / (1 + |x|))

/-- Definitional unfolding of `klsIntegrand`. -/
theorem klsIntegrand_def (x : ℝ) :
    klsIntegrand x = ENNReal.ofReal (x ^ 2 / (1 + |x|)) := rfl

/-- Borel measurability of `klsIntegrand`. -/
theorem measurable_klsIntegrand : Measurable klsIntegrand :=
  ((measurable_id.pow_const 2).div (measurable_const.add continuous_abs.measurable)).ennreal_ofReal

/-- For `x ≥ 1`, `klsIntegrand x` coincides with `chikvinidzeIntegrand x`. -/
theorem klsIntegrand_eq_chikvinidzeIntegrand {x : ℝ} (hx : 1 ≤ x) :
    klsIntegrand x = chikvinidzeIntegrand x := by
  rw [klsIntegrand_def, chikvinidzeIntegrand_of_gt (by linarith),
    abs_of_nonneg (by linarith)]

/-- For `x ≥ 1`, `chikvinidzeIntegrand x ≤ ENNReal.ofReal x`. -/
theorem chikvinidzeIntegrand_le_ofReal_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    chikvinidzeIntegrand x ≤ ENNReal.ofReal x := by
  rw [chikvinidzeIntegrand_of_gt (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- For `x ≥ 1`, `ENNReal.ofReal x ≤ 2 * chikvinidzeIntegrand x`. -/
theorem ofReal_le_two_mul_chikvinidzeIntegrand {x : ℝ} (hx : 1 ≤ x) :
    ENNReal.ofReal x ≤ 2 * chikvinidzeIntegrand x := by
  rw [chikvinidzeIntegrand_of_gt (by linarith), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  nlinarith

end Integrands

/-! ### Càdlàg local martingales, quadratic variation, and jump compensators -/

section Characteristics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued process `M : ℝ≥0 → Ω → ℝ` is a **càdlàg local martingale** with respect to
`(ℱ, P)` if it is strongly `ℱ`-adapted with càdlàg paths and admits a nondecreasing sequence of
`ℱ`-stopping times `τ n ↑ ⊤` `P`-a.s. such that every stopped centered process
`t ↦ stoppedProcess M (τ n) t ω - M 0 ω` is an `(ℱ, P)`-martingale. -/
@[expose]
def IsCadlagLocalMartingale (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ M ∧ (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime ℱ (τ n)) ∧
      (∀ ω, Monotone (fun n ↦ τ n ω)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)) ∧
      ∀ n, Martingale (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) ℱ P

/-- Definitional unfolding of `IsCadlagLocalMartingale`. -/
theorem isCadlagLocalMartingale_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℝ} :
    IsCadlagLocalMartingale ℱ P M ↔
      StronglyAdapted ℱ M ∧ (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
        ∃ τ : ℕ → Ω → WithTop ℝ≥0,
          (∀ n, IsStoppingTime ℱ (τ n)) ∧
          (∀ ω, Monotone (fun n ↦ τ n ω)) ∧
          (∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)) ∧
          ∀ n, Martingale (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) ℱ P := Iff.rfl

/-- Strong adaptedness projection of `IsCadlagLocalMartingale`. -/
theorem IsCadlagLocalMartingale.stronglyAdapted {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℝ} (h : IsCadlagLocalMartingale ℱ P M) : StronglyAdapted ℱ M := h.1

/-- Sample-path càdlàg projection of `IsCadlagLocalMartingale`. -/
theorem IsCadlagLocalMartingale.isCadlag {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℝ} (h : IsCadlagLocalMartingale ℱ P M) (ω : Ω) :
    IsCadlag (fun t ↦ M t ω) := h.2.1 ω

/-- Every `(ℱ, P)`-martingale with càdlàg paths is a càdlàg local martingale. -/
theorem Martingale.isCadlagLocalMartingale {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hcad : ∀ ω, IsCadlag (fun t ↦ M t ω)) :
    IsCadlagLocalMartingale ℱ P M := by
  refine ⟨hM.stronglyAdapted, hcad, fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0),
    fun n ↦ isStoppingTime_const ℱ (n : ℝ≥0),
    fun _ _ _ hmn ↦ WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hmn),
    .of_forall fun _ ↦ WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop, fun n ↦ ?_⟩
  have h0 : Martingale (fun _ ω ↦ M 0 ω) ℱ P := by
    refine ⟨fun t ↦ (hM.stronglyAdapted 0).mono (ℱ.mono bot_le), fun s t _ ↦ ?_⟩
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyAdapted 0).mono (ℱ.mono bot_le)) (hM.integrable 0))
  have hstop : Martingale (stoppedProcess M (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) ℱ P := by
    have heq :
        stoppedProcess M (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) = fun t ω ↦ M (min t n) ω := by
      ext t ω
      simp only [stoppedProcess, ← WithTop.coe_min]
      rfl
    rw [heq]
    refine ⟨fun t ↦ (hM.stronglyAdapted (min t n)).mono (ℱ.mono (min_le_left t n)),
      fun s t hst ↦ ?_⟩
    dsimp only
    rcases le_total (n : ℝ≥0) s with hns | hsn
    · have hs : min s n = n := min_eq_right hns
      have ht : min t n = n := min_eq_right (hns.trans hst)
      rw [hs, ht]
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
        ((hM.stronglyAdapted n).mono (ℱ.mono hns)) (hM.integrable n))
    · have hs : min s n = s := min_eq_left hsn
      rw [hs]
      exact hM.condExp_ae_eq (le_min hst hsn)
  exact hstop.sub h0

/-- A continuous nondecreasing `ℱ`-adapted process `C` with `C 0 = 0` is a **continuous quadratic
variation bracket** `⟨N⟩` of a process `N` if `N^2 - C` is a càdlàg `(ℱ, P)`-local martingale. -/
@[expose]
def IsContinuousQuadVar (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (N C : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ C ∧
    (∀ ω, Continuous (fun t ↦ C t ω) ∧ Monotone (fun t ↦ C t ω) ∧ C 0 ω = 0) ∧
    IsCadlagLocalMartingale ℱ P (fun t ω ↦ N t ω ^ 2 - C t ω)

/-- Definitional unfolding of `IsContinuousQuadVar`. -/
theorem isContinuousQuadVar_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N C : ℝ≥0 → Ω → ℝ} :
    IsContinuousQuadVar ℱ P N C ↔
      StronglyAdapted ℱ C ∧
        (∀ ω, Continuous (fun t ↦ C t ω) ∧ Monotone (fun t ↦ C t ω) ∧ C 0 ω = 0) ∧
        IsCadlagLocalMartingale ℱ P (fun t ω ↦ N t ω ^ 2 - C t ω) := Iff.rfl

/-- Nonnegativity of a continuous quadratic variation bracket `C`. -/
theorem IsContinuousQuadVar.nonneg {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N C : ℝ≥0 → Ω → ℝ}
    (hC : IsContinuousQuadVar ℱ P N C) (t : ℝ≥0) (ω : Ω) : 0 ≤ C t ω := by
  have h := hC.2.1 ω
  rw [← h.2.2]
  exact h.2.1 bot_le

/-- A family of measures `ν : Ω → Measure (ℝ≥0 × ℝ)` is a **jump compensator** (dual predictable
projection) of `jumpMeasure M` with respect to `(ℱ, P)` if each `ν ω` is `s`-finite and puts
no mass on `{0} × ℝ` or `ℝ≥0 × {0}`, and for every nonnegative `(ℱ.predictable ⊗ Borel ℝ)`-
measurable test function `W`, the cumulative integral process `(t, ω) ↦ ∫_{(0, t] × ℝ} W dν` is
`ℱ.predictable`-measurable, the total integral is measurable, and the `P`-expectation of the
`μ_M`-integral equals that of the `ν`-integral. -/
@[expose]
def IsJumpCompensator (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M : ℝ≥0 → Ω → ℝ) (ν : Ω → Measure (ℝ≥0 × ℝ)) : Prop :=
  (∀ ω, SFinite (ν ω) ∧ ν ω ({0} ×ˢ Set.univ) = 0 ∧ ν ω (Set.univ ×ˢ {0}) = 0) ∧
    ∀ W : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞,
      Measurable[ℱ.predictable.prod inferInstance] W →
        Measurable (fun ω ↦ ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω)) ∧
        Measurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ ∫⁻ q in Set.Ioc 0 p.1 ×ˢ Set.univ, W ((q.1, p.2), q.2) ∂(ν p.2)) ∧
        (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω) ∂P =
          ∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω) ∂P)

/-- Definitional unfolding of `IsJumpCompensator`. -/
theorem isJumpCompensator_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℝ} {ν : Ω → Measure (ℝ≥0 × ℝ)} :
    IsJumpCompensator ℱ P M ν ↔
      (∀ ω, SFinite (ν ω) ∧ ν ω ({0} ×ˢ Set.univ) = 0 ∧ ν ω (Set.univ ×ˢ {0}) = 0) ∧
        ∀ W : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞,
          Measurable[ℱ.predictable.prod inferInstance] W →
            Measurable (fun ω ↦ ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω)) ∧
            Measurable[ℱ.predictable]
              (fun p : ℝ≥0 × Ω ↦
                ∫⁻ q in Set.Ioc 0 p.1 ×ˢ Set.univ, W ((q.1, p.2), q.2) ∂(ν p.2)) ∧
            (∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(jumpMeasure M ω) ∂P =
              ∫⁻ ω, ∫⁻ q, W ((q.1, ω), q.2) ∂(ν ω) ∂P) := Iff.rfl

/-- Predictability of the cumulative `ν`-integral `jumpIntegralENN ν (fun _ ↦ p.1) B f p.2`
for any jump compensator `ν`, Borel set `B`, and Borel measurable `f : ℝ → ℝ≥0∞`. -/
theorem IsJumpCompensator.measurable_predictable_jumpIntegralENN {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {M : ℝ≥0 → Ω → ℝ} {ν : Ω → Measure (ℝ≥0 × ℝ)}
    (hν : IsJumpCompensator ℱ P M ν) {B : Set ℝ} (hB : MeasurableSet B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ jumpIntegralENN ν (fun _ ↦ (p.1 : WithTop ℝ≥0)) B f p.2) := by
  classical
  let W : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞ := fun q ↦ if q.2 ∈ B then f q.2 else 0
  have hW : Measurable[ℱ.predictable.prod inferInstance] W :=
    Measurable.ite (measurable_snd hB) (hf.comp measurable_snd) measurable_const
  have hm := (hν.2 W hW).2.1
  have heq : (fun p : ℝ≥0 × Ω ↦ jumpIntegralENN ν (fun _ ↦ (p.1 : WithTop ℝ≥0)) B f p.2) =
      fun p : ℝ≥0 × Ω ↦ ∫⁻ q in Set.Ioc 0 p.1 ×ˢ Set.univ, W ((q.1, p.2), q.2) ∂(ν p.2) := by
    ext p
    have hS1 : MeasurableSet
        {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ (p.1 : WithTop ℝ≥0) ∧ q.2 ∈ B} := by
      have hs : {q : ℝ≥0 × ℝ | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ (p.1 : WithTop ℝ≥0) ∧ q.2 ∈ B} =
          Set.Ioc 0 p.1 ×ˢ B := by
        ext q
        simp only [mem_ofPred_eq, mem_prod, mem_Ioc, WithTop.coe_le_coe]
        tauto
      rw [hs]; exact measurableSet_Ioc.prod hB
    have hS2 : MeasurableSet (Set.Ioc 0 p.1 ×ˢ (Set.univ : Set ℝ)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    rw [jumpIntegralENN_def, ← lintegral_indicator hS1, ← lintegral_indicator hS2]
    congr 1
    ext q
    simp only [Set.indicator_apply, mem_ofPred_eq, mem_prod, mem_Ioc, mem_univ, and_true,
      WithTop.coe_le_coe, W]
    by_cases h1 : 0 < q.1
    · by_cases h2 : q.1 ≤ p.1
      · by_cases h3 : q.2 ∈ B <;> simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]
  rw [heq]
  exact hm

/-- A triple `(M_c, C, ν)` is a **local martingale characteristic decomposition** of a càdlàg
local martingale `M` if `M_c` is a continuous local martingale starting at `0` with continuous
quadratic variation `C = ⟨M_c⟩`, `ν` is a jump compensator of `jumpMeasure M`, and the purely
discontinuous part `M - M_0 - M_c` is orthogonal to every continuous local martingale starting at
`0`. -/
@[expose]
def IsLocalMartingaleCharacteristics (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M M_c C : ℝ≥0 → Ω → ℝ) (ν : Ω → Measure (ℝ≥0 × ℝ)) : Prop :=
  IsCadlagLocalMartingale ℱ P M ∧
    IsCadlagLocalMartingale ℱ P M_c ∧
    (∀ ω, Continuous (fun t ↦ M_c t ω) ∧ M_c 0 ω = 0) ∧
    IsContinuousQuadVar ℱ P M_c C ∧
    IsJumpCompensator ℱ P M ν ∧
    ∀ N : ℝ≥0 → Ω → ℝ, IsCadlagLocalMartingale ℱ P N →
      (∀ ω, Continuous (fun t ↦ N t ω) ∧ N 0 ω = 0) →
      IsCadlagLocalMartingale ℱ P (fun t ω ↦ (M t ω - M 0 ω - M_c t ω) * N t ω)

/-- Definitional unfolding of `IsLocalMartingaleCharacteristics`. -/
theorem isLocalMartingaleCharacteristics_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M M_c C : ℝ≥0 → Ω → ℝ} {ν : Ω → Measure (ℝ≥0 × ℝ)} :
    IsLocalMartingaleCharacteristics ℱ P M M_c C ν ↔
      IsCadlagLocalMartingale ℱ P M ∧
        IsCadlagLocalMartingale ℱ P M_c ∧
        (∀ ω, Continuous (fun t ↦ M_c t ω) ∧ M_c 0 ω = 0) ∧
        IsContinuousQuadVar ℱ P M_c C ∧
        IsJumpCompensator ℱ P M ν ∧
        ∀ N : ℝ≥0 → Ω → ℝ, IsCadlagLocalMartingale ℱ P N →
          (∀ ω, Continuous (fun t ↦ N t ω) ∧ N 0 ω = 0) →
          IsCadlagLocalMartingale ℱ P (fun t ω ↦ (M t ω - M 0 ω - M_c t ω) * N t ω) := Iff.rfl

/-- If two processes have identical pathwise jump sizes at `ω`, their jump measures coincide. -/
theorem jumpMeasure_congr_at {M₁ M₂ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ t : ℝ≥0, jumpProcess M₁ t ω = jumpProcess M₂ t ω) :
    jumpMeasure M₁ ω = jumpMeasure M₂ ω := by
  have hj : (fun t ↦ jumpProcess M₁ t ω) = (fun t ↦ jumpProcess M₂ t ω) := funext h
  change Measure.sum (fun t : {t : ℝ≥0 // 0 < t ∧ (fun s ↦ jumpProcess M₁ s ω) t ≠ 0} ↦
      Measure.dirac (t.1, (fun s ↦ jumpProcess M₁ s ω) t.1)) =
    Measure.sum (fun t : {t : ℝ≥0 // 0 < t ∧ (fun s ↦ jumpProcess M₂ s ω) t ≠ 0} ↦
      Measure.dirac (t.1, (fun s ↦ jumpProcess M₂ s ω) t.1))
  rw [hj]

/-- If `M` is càdlàg and `M_c` has continuous paths, then
`jumpProcess (M - M_c) = jumpProcess M`. -/
theorem jumpProcess_sub_continuous {M M_c : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hM : IsCadlag (fun t ↦ M t ω)) (hc : Continuous (fun t ↦ M_c t ω)) (t : ℝ≥0) :
    jumpProcess (fun s ω' ↦ M s ω' - M_c s ω') t ω = jumpProcess M t ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · exact (jumpProcess_bot (fun s ω' ↦ M s ω' - M_c s ω') ω).trans
      (jumpProcess_bot M ω).symm
  · rw [jumpProcess_apply, jumpProcess_apply, leftLimProcess_apply, leftLimProcess_apply]
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hl := IsCadlag.tendsto_nhdsLT_leftLim hM t
    have hsub : Tendsto (fun s ↦ M s ω - M_c s ω) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s ↦ M s ω) t - M_c t ω)) :=
      hl.sub (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [leftLim_eq_of_tendsto hsub]
    ring

/-- Subtracting a continuous process from a càdlàg path leaves `jumpMeasure` invariant. -/
theorem jumpMeasure_sub_continuous {M M_c : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hM : IsCadlag (fun t ↦ M t ω)) (hc : Continuous (fun t ↦ M_c t ω)) :
    jumpMeasure (fun s ω' ↦ M s ω' - M_c s ω') ω = jumpMeasure M ω :=
  jumpMeasure_congr_at (jumpProcess_sub_continuous hM hc)

/-- Scaling a process by `α` scales its jump sizes by `α`. -/
theorem jumpProcess_const_mul {M : ℝ≥0 → Ω → ℝ} (α : ℝ) (t : ℝ≥0) (ω : Ω) :
    jumpProcess (fun s ω' ↦ α * M s ω') t ω = α * jumpProcess M t ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · rw [← bot_eq_zero, jumpProcess_bot, jumpProcess_bot, mul_zero]
  · rw [jumpProcess_apply, jumpProcess_apply, leftLimProcess_apply, leftLimProcess_apply]
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    by_cases hα : α = 0
    · subst hα
      have hz : Function.leftLim (fun _ : ℝ≥0 ↦ (0 : ℝ)) t = 0 :=
        leftLim_eq_of_tendsto tendsto_const_nhds
      simp [hz]
    · by_cases hex : ∃ l, Tendsto (fun s ↦ M s ω) (𝓝[<] t) (𝓝 l)
      · obtain ⟨l, hl⟩ := hex
        rw [leftLim_eq_of_tendsto hl, leftLim_eq_of_tendsto (tendsto_const_nhds.mul hl)]
        ring
      · have hex2 : ¬ ∃ l, Tendsto (fun s ↦ α * M s ω) (𝓝[<] t) (𝓝 l) := by
          rintro ⟨l, hl⟩
          refine hex ⟨α⁻¹ * l, ?_⟩
          have := (tendsto_const_nhds (x := α⁻¹)).mul hl
          simpa only [← mul_assoc, inv_mul_cancel₀ hα, one_mul] using this
        rw [leftLim_eq_of_not_tendsto _ hex, leftLim_eq_of_not_tendsto _ hex2]
        ring

end Characteristics

/-! ### Extended Doléans–Dade stochastic exponential and stopped evaluations -/

section DoleansDade

variable {Ω : Type*}

/-- The jump-product attenuation exponent
`J_t(M)(ω) = ∫⁻_{(0, t] × (-1, ∞)} (x - log (1 + x)) μ_M(ω, ds, dx)` in `ℝ≥0∞`.
Note that `x - log (1 + x) ≥ 0` for all `x > -1`. -/
@[expose]
def doleansJumpExponent (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) (Set.Ioi (-1 : ℝ))
    (fun x ↦ ENNReal.ofReal (x - Real.log (1 + x))) ω

/-- Definitional unfolding of `doleansJumpExponent`. -/
theorem doleansJumpExponent_def (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    doleansJumpExponent M t ω =
      jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) (Set.Ioi (-1 : ℝ))
        (fun x ↦ ENNReal.ofReal (x - Real.log (1 + x))) ω := rfl

/-- At `t = 0`, the Doléans–Dade jump exponent vanishes. -/
@[simp]
theorem doleansJumpExponent_zero (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    doleansJumpExponent M 0 ω = 0 := by
  rw [doleansJumpExponent_def, jumpIntegralENN_jumpMeasure M _ measurableSet_Ioi,
    tsum_eq_sum (s := ∅), Finset.sum_empty]
  intro s _
  rw [ite_eq_right]
  rintro ⟨hle, _⟩
  exact (s.2.1.trans_le (WithTop.coe_le_coe.mp hle)).false

/-- For a continuous sample path `M · ω`, the Doléans–Dade jump exponent vanishes. -/
theorem doleansJumpExponent_eq_zero_of_continuous {M : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun s ↦ M s ω)) : doleansJumpExponent M t ω = 0 := by
  rw [doleansJumpExponent_def, jumpIntegralENN_def, jumpMeasure_eq_zero_of_continuous hc]
  simp

/-- The general **càdlàg Doléans–Dade stochastic exponential** `ℰ_t(M)(ω)` with continuous
quadratic variation `C` and jump attenuation `doleansJumpExponent M t ω`. Whenever a jump
`ΔM_s(ω) ≤ -1` occurs in `(0, t]` or the jump exponent diverges (`= ⊤`), it evaluates to `0`. -/
@[expose]
def cadlagDoleansDadeExp (M C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  @ite _ ((∀ s ∈ Set.Ioc 0 t, -1 < jumpProcess M s ω) ∧ doleansJumpExponent M t ω ≠ ⊤)
    (Classical.propDecidable _)
    (Real.exp (M t ω - M 0 ω - C t ω / 2 - (doleansJumpExponent M t ω).toReal))
    0

/-- Definitional unfolding of `cadlagDoleansDadeExp`. -/
theorem cadlagDoleansDadeExp_def (M C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cadlagDoleansDadeExp M C t ω =
      @ite _ ((∀ s ∈ Set.Ioc 0 t, -1 < jumpProcess M s ω) ∧ doleansJumpExponent M t ω ≠ ⊤)
        (Classical.propDecidable _)
        (Real.exp (M t ω - M 0 ω - C t ω / 2 - (doleansJumpExponent M t ω).toReal))
        0 := rfl

/-- At `t = 0`, `cadlagDoleansDadeExp M C 0 ω = 1` whenever `C 0 ω = 0`. -/
@[simp]
theorem cadlagDoleansDadeExp_zero (M C : ℝ≥0 → Ω → ℝ) {ω : Ω} (hC0 : C 0 ω = 0) :
    cadlagDoleansDadeExp M C 0 ω = 1 := by
  have hno : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 0, -1 < jumpProcess M s ω := fun s hs ↦
    False.elim (hs.1.not_ge hs.2)
  have hexp : doleansJumpExponent M 0 ω ≠ ⊤ := by simp
  rw [cadlagDoleansDadeExp_def, ite_eq_left ⟨hno, hexp⟩]
  simp [hC0]

/-- Nonnegativity of `cadlagDoleansDadeExp`. -/
theorem cadlagDoleansDadeExp_nonneg (M C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ cadlagDoleansDadeExp M C t ω := by
  rw [cadlagDoleansDadeExp_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- On a continuous sample path `M · ω`, `cadlagDoleansDadeExp` reduces to
`Real.exp (M t ω - M 0 ω - C t ω / 2)`. -/
theorem cadlagDoleansDadeExp_continuous {M C : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun s ↦ M s ω)) :
    cadlagDoleansDadeExp M C t ω = Real.exp (M t ω - M 0 ω - C t ω / 2) := by
  have hj : ∀ s ∈ Set.Ioc 0 t, -1 < jumpProcess M s ω := fun s _ ↦ by
    rw [jumpProcess_eq_zero_of_continuousAt hc.continuousAt]
    norm_num
  have hexp : doleansJumpExponent M t ω = 0 := doleansJumpExponent_eq_zero_of_continuous hc
  rw [cadlagDoleansDadeExp_def, ite_eq_left ⟨hj, by simp [hexp]⟩, hexp]
  simp

/-- If `M · ω` has a jump `ΔM_s(ω) ≤ -1` at some `s ∈ (0, t]`, then
`cadlagDoleansDadeExp M C t ω = 0`. -/
theorem cadlagDoleansDadeExp_eq_zero_of_jump_neg_one {M C : ℝ≥0 → Ω → ℝ} {t s : ℝ≥0} {ω : Ω}
    (hs0 : 0 < s) (hst : s ≤ t) (hj : jumpProcess M s ω ≤ -1) :
    cadlagDoleansDadeExp M C t ω = 0 := by
  rw [cadlagDoleansDadeExp_def, ite_eq_right]
  rintro ⟨hgt, _⟩
  exact (hgt s ⟨hs0, hst⟩).not_ge hj

/-- On finite-jump paths with `M 0 ω = 0` and all jumps strictly greater than `-1`,
`cadlagDoleansDadeExp` coincides with `doleansDadeJumpExp`. -/
theorem cadlagDoleansDadeExp_eq_doleansDadeJumpExp_of_finset {M C : ℝ≥0 → Ω → ℝ}
    {jumps : Ω → Finset ℝ≥0} {t : ℝ≥0} {ω : Ω} (hM0 : M 0 ω = 0)
    (hsupp : ∀ s : ℝ≥0, 0 < s → s ≤ t → jumpProcess M s ω ≠ 0 → s ∈ jumps ω)
    (h0 : (0 : ℝ≥0) ∉ jumps ω) (hgt : ∀ s ∈ jumps ω, s ≤ t → -1 < jumpProcess M s ω) :
    cadlagDoleansDadeExp M C t ω = doleansDadeJumpExp M C jumps t ω := by
  classical
  have hgt_all : ∀ s ∈ Set.Ioc 0 t, -1 < jumpProcess M s ω := by
    intro s ⟨hs0, hst⟩
    by_cases hz : jumpProcess M s ω = 0
    · rw [hz]; norm_num
    · exact hgt s (hsupp s hs0 hst hz) hst
  let Jf : Finset ℝ≥0 := (jumps ω).filter (· ≤ t)
  have h_att (x : ℝ) (hx : -1 < x) : 0 ≤ x - Real.log (1 + x) := by
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    linarith
  let Jsub : Finset {s : ℝ≥0 // 0 < s ∧ jumpProcess M s ω ≠ 0} :=
    Jf.biUnion fun s ↦
      if h : 0 < s ∧ jumpProcess M s ω ≠ 0 then {⟨s, h⟩} else ∅
  have hJsub_mem (s : {s : ℝ≥0 // 0 < s ∧ jumpProcess M s ω ≠ 0}) :
      s ∈ Jsub ↔ s.1 ≤ t := by
    simp only [Jsub, Finset.mem_biUnion, Finset.mem_filter, Jf]
    constructor
    · rintro ⟨u, ⟨_, hut⟩, hu⟩
      split_ifs at hu with h
      · rw [Finset.mem_singleton] at hu
        have hu' : s.1 = u := congrArg Subtype.val hu
        exact hu' ▸ hut
      · exact False.elim (Finset.notMem_empty s hu)
    · intro hst
      refine ⟨s.1, ⟨hsupp s.1 s.2.1 hst s.2.2, hst⟩, ?_⟩
      split_ifs with h
      · exact Finset.mem_singleton.mpr rfl
      · exact absurd s.2 h
  have hexp_eq :
      doleansJumpExponent M t ω =
        ∑ s ∈ Jf, ENNReal.ofReal (jumpProcess M s ω - Real.log (1 + jumpProcess M s ω)) := by
    rw [doleansJumpExponent_def, jumpIntegralENN_jumpMeasure M _ measurableSet_Ioi]
    rw [tsum_eq_sum (s := Jsub) fun s hs ↦ by
      rw [hJsub_mem] at hs
      have hnot : ¬ ((s.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
          jumpProcess M s.1 ω ∈ Set.Ioi (-1 : ℝ)) :=
        fun h ↦ hs (WithTop.coe_le_coe.mp h.1)
      exact ite_eq_right hnot]
    let Jf_nz : Finset ℝ≥0 := Jf.filter (fun s ↦ jumpProcess M s ω ≠ 0)
    have hJf_eq :
        ∑ s ∈ Jf, ENNReal.ofReal (jumpProcess M s ω - Real.log (1 + jumpProcess M s ω)) =
        ∑ s ∈ Jf_nz, ENNReal.ofReal (jumpProcess M s ω - Real.log (1 + jumpProcess M s ω)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_).symm
      have hz : jumpProcess M s ω = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hs, hne⟩)
      rw [hz]
      simp
    rw [hJf_eq]
    refine Finset.sum_bij (fun s _ ↦ s.1) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [hJsub_mem] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsupp s.1 s.2.1 hs s.2.2, hs⟩, s.2.2⟩
    · obtain ⟨hsJf, hnz⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsJ, hst⟩ := Finset.mem_filter.mp hsJf
      have hs0 : 0 < s := pos_iff_ne_zero.mpr fun hzeq ↦ h0 (hzeq ▸ hsJ)
      exact ⟨⟨s, hs0, hnz⟩, (hJsub_mem _).mpr hst, rfl⟩
    · rw [hJsub_mem] at hs
      have hgt_s : jumpProcess M s.1 ω ∈ Set.Ioi (-1 : ℝ) := hgt_all s.1 ⟨s.2.1, hs⟩
      exact ite_eq_left ⟨WithTop.coe_le_coe.mpr hs, hgt_s⟩
  have hfin : doleansJumpExponent M t ω ≠ ⊤ := by
    rw [hexp_eq]
    exact (ENNReal.sum_lt_top.mpr fun s _ ↦ by simp).ne
  have htoReal :
      (doleansJumpExponent M t ω).toReal =
        ∑ s ∈ Jf, (jumpProcess M s ω - Real.log (1 + jumpProcess M s ω)) := by
    rw [hexp_eq, ENNReal.toReal_sum (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hsJ, hst⟩ := Finset.mem_filter.mp hs
    exact ENNReal.toReal_ofReal (h_att _ (hgt s hsJ hst))
  rw [cadlagDoleansDadeExp_def, ite_eq_left ⟨hgt_all, hfin⟩, htoReal, hM0, sub_zero,
    doleansDadeJumpExp_apply]
  have hprod :
      ∏ s ∈ Jf, (1 + jumpProcess M s ω) * Real.exp (-jumpProcess M s ω) =
        Real.exp (-∑ s ∈ Jf, (jumpProcess M s ω - Real.log (1 + jumpProcess M s ω))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    obtain ⟨hsJ, hst⟩ := Finset.mem_filter.mp hs
    have hpos : 0 < 1 + jumpProcess M s ω := by linarith [hgt s hsJ hst]
    rw [show -(jumpProcess M s ω - Real.log (1 + jumpProcess M s ω)) =
      Real.log (1 + jumpProcess M s ω) + (-jumpProcess M s ω) by ring,
      Real.exp_add, Real.exp_log hpos]
  rw [show (jumps ω).filter (· ≤ t) = Jf from rfl, hprod, ← Real.exp_add]
  congr 1
  ring

/-- Stopped evaluation of `cadlagDoleansDadeExp` at an extended random time `T : Ω → WithTop ℝ≥0`,
using `limUnder atTop` at `T ω = ⊤`. -/
@[expose]
def cadlagDoleansDadeExpAt (M C : ℝ≥0 → Ω → ℝ) (T : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  match T ω with
  | (t : ℝ≥0) => cadlagDoleansDadeExp M C t ω
  | ⊤ => limUnder atTop fun t : ℝ≥0 ↦ cadlagDoleansDadeExp M C t ω

/-- Evaluation of `cadlagDoleansDadeExpAt` at a finite random time `T ω = t`. -/
theorem cadlagDoleansDadeExpAt_coe {M C : ℝ≥0 → Ω → ℝ} {T : Ω → WithTop ℝ≥0} {ω : Ω}
    {t : ℝ≥0} (hT : T ω = t) :
    cadlagDoleansDadeExpAt M C T ω = cadlagDoleansDadeExp M C t ω := by
  simp [cadlagDoleansDadeExpAt, hT]

/-- Evaluation of `cadlagDoleansDadeExpAt` at `T ω = ⊤` via `limUnder atTop`. -/
@[simp]
theorem cadlagDoleansDadeExpAt_top {M C : ℝ≥0 → Ω → ℝ} {T : Ω → WithTop ℝ≥0} {ω : Ω}
    (hT : T ω = ⊤) :
    cadlagDoleansDadeExpAt M C T ω =
      limUnder atTop fun t : ℝ≥0 ↦ cadlagDoleansDadeExp M C t ω := by
  simp [cadlagDoleansDadeExpAt, hT]

/-- If `M · ω` has a jump `ΔM_s(ω) ≤ -1` at some positive `s ≤ T ω`, then
`cadlagDoleansDadeExpAt M C T ω = 0` unconditionally (including when `T ω = ⊤`). -/
theorem cadlagDoleansDadeExpAt_eq_zero_of_jump_neg_one {M C : ℝ≥0 → Ω → ℝ}
    {T : Ω → WithTop ℝ≥0} {ω : Ω} {s : ℝ≥0} (hs0 : 0 < s) (hsT : (s : WithTop ℝ≥0) ≤ T ω)
    (hj : jumpProcess M s ω ≤ -1) :
    cadlagDoleansDadeExpAt M C T ω = 0 := by
  cases hT : T ω with
  | coe t =>
    rw [cadlagDoleansDadeExpAt_coe hT]
    have hst : s ≤ t := WithTop.coe_le_coe.mp (hT ▸ hsT)
    exact cadlagDoleansDadeExp_eq_zero_of_jump_neg_one hs0 hst hj
  | top =>
    rw [cadlagDoleansDadeExpAt_top hT]
    have hev : (fun t : ℝ≥0 ↦ cadlagDoleansDadeExp M C t ω) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
      eventually_atTop.mpr ⟨s, fun t hst ↦
        cadlagDoleansDadeExp_eq_zero_of_jump_neg_one hs0 hst hj⟩
    exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

/-- If `M` has a jump `ΔM_s(ω) = -1` at some positive time `s ≤ T ω`, then the stopped
extended jump integral of `chikvinidzeIntegrand` on `[-1, 1)` diverges to `⊤`. -/
theorem jumpIntegralENN_chikvinidze_eq_top_of_jump_neg_one {M : ℝ≥0 → Ω → ℝ}
    {T : Ω → WithTop ℝ≥0} {ω : Ω} {s : ℝ≥0} (hs0 : 0 < s)
    (hsT : (s : WithTop ℝ≥0) ≤ T ω) (hj : jumpProcess M s ω = -1) :
    jumpIntegralENN (jumpMeasure M) T (Set.Ico (-1 : ℝ) 1) chikvinidzeIntegrand ω = ⊤ := by
  have hne : jumpProcess M s ω ≠ 0 := by rw [hj]; norm_num
  have hmem : (s : WithTop ℝ≥0) ≤ T ω ∧ jumpProcess M s ω ∈ Set.Ico (-1 : ℝ) 1 :=
    ⟨hsT, by rw [hj]; exact ⟨le_rfl, by norm_num⟩⟩
  rw [jumpIntegralENN_jumpMeasure M T measurableSet_Ico, eq_top_iff]
  refine le_trans ?_ (le_tsum (f := fun t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0} ↦
    @ite _ ((t.1 : WithTop ℝ≥0) ≤ T ω ∧ jumpProcess M t.1 ω ∈ Set.Ico (-1 : ℝ) 1)
      (Classical.propDecidable _) (chikvinidzeIntegrand (jumpProcess M t.1 ω)) 0)
    ⟨s, hs0, hne⟩)
  rw [ite_eq_left hmem, hj, chikvinidzeIntegrand_of_le le_rfl]

/-- Stopped evaluation of a continuous nondecreasing quadratic variation `C` at an extended
random time `T : Ω → WithTop ℝ≥0` in `ℝ≥0∞`. -/
@[expose]
def quadVarAt (C : ℝ≥0 → Ω → ℝ) (T : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  match T ω with
  | (t : ℝ≥0) => ENNReal.ofReal (C t ω)
  | ⊤ => ⨆ t : ℝ≥0, ENNReal.ofReal (C t ω)

/-- Evaluation of `quadVarAt` at a finite random time `T ω = t`. -/
theorem quadVarAt_coe {C : ℝ≥0 → Ω → ℝ} {T : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (hT : T ω = t) :
    quadVarAt C T ω = ENNReal.ofReal (C t ω) := by
  simp [quadVarAt, hT]

/-- Evaluation of `quadVarAt` at `T ω = ⊤` as the supremum over `t : ℝ≥0`. -/
@[simp]
theorem quadVarAt_top {C : ℝ≥0 → Ω → ℝ} {T : Ω → WithTop ℝ≥0} {ω : Ω} (hT : T ω = ⊤) :
    quadVarAt C T ω = ⨆ t : ℝ≥0, ENNReal.ofReal (C t ω) := by
  simp [quadVarAt, hT]

/-- Evaluation of `jumpProcess M` at an extended stopping time `σ : Ω → WithTop ℝ≥0`, returning
`0` on `{σ = ⊤}` (and at `σ = 0`). -/
@[expose]
def jumpAt (M : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  match σ ω with
  | (t : ℝ≥0) => jumpProcess M t ω
  | ⊤ => 0

/-- Evaluation of `jumpAt` at a finite stopping time `σ ω = t`. -/
theorem jumpAt_coe {M : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (hσ : σ ω = t) : jumpAt M σ ω = jumpProcess M t ω := by
  simp [jumpAt, hσ]

/-- Evaluation of `jumpAt` on `{σ = ⊤}`. -/
@[simp]
theorem jumpAt_top {M : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω} (hσ : σ ω = ⊤) :
    jumpAt M σ ω = 0 := by
  simp [jumpAt, hσ]

end DoleansDade

end PaperLib.ProbabilityTheory
