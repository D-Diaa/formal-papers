module

public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.Basic
public import PaperLib.Dynamics.NonautonomousDichotomy.TwoSidedDiscrete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Cadlag
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Bi-Sided Green Kernels and Perron–Massera Admissibility

This module develops the continuous-time and discrete-time two-sided Green kernel theory and
Perron–Massera bounded-solution admissibility for nonautonomous exponential dichotomies on Banach
spaces using standard Lean axioms.

## Main declarations

- `Dynamics.PullbackDichotomySewing.HasUniformDiscreteExpDichotomyWith`,
  `Dynamics.PullbackDichotomySewing.HasUniformDiscreteExpDichotomy`,
  `Dynamics.PullbackDichotomySewing.hasUniformDiscreteExpDichotomyWith_iff_zMu`:
  uniform two-sided discrete exponential dichotomy on `ℤ` and its equivalence with
  `Dynamics.HasDiscreteZMuDichotomyWith` at the canonical rate `Dynamics.discreteExpZRate`.
- `Dynamics.PullbackDichotomySewing.contGreenKernel`,
  `Dynamics.PullbackDichotomySewing.discreteGreenKernel`,
  `Dynamics.PullbackDichotomySewing.hasExponentialDichotomy_greenKernel_decay`:
  continuous-time and discrete-time bi-sided Green kernels with symmetric exponential decay,
  diagonal jump identities, and half-line cocycle propagation.
- `Dynamics.PullbackDichotomySewing.discreteGreenConvolution`,
  `Dynamics.PullbackDichotomySewing.contGreenConvolution`,
  `Dynamics.PullbackDichotomySewing.exponentialDichotomy_boundedInhomog_uniqueSol`:
  Perron–Massera existence, `ℓ^∞` bounds, continuity/variation-of-constants formulas,
  and uniqueness of bounded inhomogeneous solutions on `ℤ` and `ℝ`.
- `Dynamics.PullbackDichotomySewing.discreteExpDichotomy_half_witness`,
  `Dynamics.PullbackDichotomySewing.not_discreteExpDichotomy_id`:
  compiled zero-axiom positive and negative witnesses for discrete exponential dichotomies.
-/

public section

namespace Dynamics.PullbackDichotomySewing

open Filter Function Set MeasureTheory
open scoped Topology

section GreenKernels

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform two-sided discrete exponential dichotomy on `ℤ` with projection family `P`,
constant `K ≥ 1`, and exponent `α > 0`. -/
def HasUniformDiscreteExpDichotomyWith (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (K α : ℝ) : Prop :=
  1 ≤ K ∧ 0 < α ∧ (∀ k : ℤ, IsIdempotentElem (P k)) ∧
  (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
  (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * Real.exp (-α * ((k : ℝ) - n))) ∧
  (∀ k n : ℤ, k ≤ n →
    ‖(Φ k n).comp (ContinuousLinearMap.id ℝ X - P n)‖ ≤ K * Real.exp (-α * ((n : ℝ) - k)))

/-- Definitional characterization of `HasUniformDiscreteExpDichotomyWith`. -/
theorem hasUniformDiscreteExpDichotomyWith_def (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (K α : ℝ) : HasUniformDiscreteExpDichotomyWith Φ P K α ↔
      1 ≤ K ∧ 0 < α ∧ (∀ k : ℤ, IsIdempotentElem (P k)) ∧
      (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
      (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * Real.exp (-α * ((k : ℝ) - n))) ∧
      (∀ k n : ℤ, k ≤ n →
        ‖(Φ k n).comp (ContinuousLinearMap.id ℝ X - P n)‖ ≤ K * Real.exp (-α * ((n : ℝ) - k))) :=
  Iff.rfl

@[simp, grind =]
theorem hasUniformDiscreteExpDichotomyWith_iff {Φ : ℤ → ℤ → X →L[ℝ] X}
    {P : ℤ → X →L[ℝ] X} {K α : ℝ} : HasUniformDiscreteExpDichotomyWith Φ P K α ↔
      1 ≤ K ∧ 0 < α ∧ (∀ k : ℤ, IsIdempotentElem (P k)) ∧
      (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
      (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * Real.exp (-α * ((k : ℝ) - n))) ∧
      (∀ k n : ℤ, k ≤ n →
        ‖(Φ k n).comp (ContinuousLinearMap.id ℝ X - P n)‖ ≤ K * Real.exp (-α * ((n : ℝ) - k))) :=
  Iff.rfl

/-- Existence of a uniform two-sided discrete exponential dichotomy on `ℤ`. -/
def HasUniformDiscreteExpDichotomy (Φ : ℤ → ℤ → X →L[ℝ] X) : Prop :=
  ∃ P K α, HasUniformDiscreteExpDichotomyWith Φ P K α

/-- Definitional characterization of `HasUniformDiscreteExpDichotomy`. -/
theorem hasUniformDiscreteExpDichotomy_def (Φ : ℤ → ℤ → X →L[ℝ] X) :
    HasUniformDiscreteExpDichotomy Φ ↔ ∃ P K α, HasUniformDiscreteExpDichotomyWith Φ P K α :=
  Iff.rfl

@[simp, grind =]
theorem hasUniformDiscreteExpDichotomy_iff {Φ : ℤ → ℤ → X →L[ℝ] X} :
    HasUniformDiscreteExpDichotomy Φ ↔ ∃ P K α, HasUniformDiscreteExpDichotomyWith Φ P K α :=
  Iff.rfl

private lemma expZRate_rpow (k n : ℤ) (c : ℝ) :
    (Dynamics.discreteExpZRate k / Dynamics.discreteExpZRate n) ^ c =
      Real.exp (c * ((k : ℝ) - n)) := by
  rw [Dynamics.discreteExpZRate_apply, Dynamics.discreteExpZRate_apply, ← Real.exp_sub,
    ← Real.exp_mul, mul_comm]

/-- Equivalence between `HasUniformDiscreteExpDichotomyWith Φ P K α` and
`Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α`. -/
theorem hasUniformDiscreteExpDichotomyWith_iff_zMu {Φ : ℤ → ℤ → X →L[ℝ] X}
    {P : ℤ → X →L[ℝ] X} {K α : ℝ} : HasUniformDiscreteExpDichotomyWith Φ P K α ↔
      Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α := by
  rw [hasUniformDiscreteExpDichotomyWith_iff, Dynamics.hasDiscreteZMuDichotomyWith_iff]
  simp only [expZRate_rpow, neg_lt_zero]; constructor
  · rintro ⟨hK, hα, hi, hc, hf, hb⟩; refine ⟨hK, hα, hα, hi, hc, hf, fun k n hkn ↦ ?_⟩
    simpa only [show α * ((k : ℝ) - n) = -α * ((n : ℝ) - k) by ring] using hb k n hkn
  · rintro ⟨hK, _, hα, hi, hc, hf, hb⟩; refine ⟨hK, hα, hi, hc, hf, fun k n hkn ↦ ?_⟩
    simpa only [show -α * ((n : ℝ) - k) = α * ((k : ℝ) - n) by ring] using hb k n hkn

/-- Continuous-time bi-sided Green kernel associated with evolution family `Φ` and
projections `P`. -/
@[expose] noncomputable def contGreenKernel (Φ : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (t s : ℝ) : X →L[ℝ] X :=
  if s ≤ t then (Φ t s).comp (P s) else -((Φ t s).comp (ContinuousLinearMap.id ℝ X - P s))

/-- Definitional characterization of `contGreenKernel`. -/
theorem contGreenKernel_def (Φ : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (t s : ℝ) :
    contGreenKernel Φ P t s =
      if s ≤ t then (Φ t s).comp (P s) else -((Φ t s).comp (ContinuousLinearMap.id ℝ X - P s)) :=
  rfl

@[simp, grind =]
theorem contGreenKernel_of_le (Φ : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) {t s : ℝ}
    (hst : s ≤ t) :
    contGreenKernel Φ P t s = (Φ t s).comp (P s) := by
  simp [contGreenKernel_def, hst]

@[simp, grind =]
theorem contGreenKernel_of_lt (Φ : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) {t s : ℝ}
    (hts : t < s) : contGreenKernel Φ P t s =
      -((Φ t s).comp (ContinuousLinearMap.id ℝ X - P s)) := by
  simp [contGreenKernel_def, not_le_of_gt hts]

/-- Discrete-time bi-sided Green kernel on `ℤ` associated with evolution family `Φ` and projections
`P`. -/
@[expose] def discreteGreenKernel (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X) (n m : ℤ) :
    X →L[ℝ] X :=
  if m ≤ n then (Φ n m).comp (P m) else -((Φ n m).comp (ContinuousLinearMap.id ℝ X - P m))

/-- Definitional characterization of `discreteGreenKernel`. -/
theorem discreteGreenKernel_def (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X) (n m : ℤ) :
    discreteGreenKernel Φ P n m =
      if m ≤ n then (Φ n m).comp (P m) else -((Φ n m).comp (ContinuousLinearMap.id ℝ X - P m)) :=
  rfl

@[simp, grind =]
theorem discreteGreenKernel_of_le (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X) {n m : ℤ}
    (hmn : m ≤ n) : discreteGreenKernel Φ P n m = (Φ n m).comp (P m) := by
  simp [discreteGreenKernel_def, hmn]

@[simp, grind =]
theorem discreteGreenKernel_of_lt (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X) {n m : ℤ}
    (hnm : n < m) : discreteGreenKernel Φ P n m =
      -((Φ n m).comp (ContinuousLinearMap.id ℝ X - P m)) := by
  simp [discreteGreenKernel_def, not_le_of_gt hnm]

/-- Symmetric exponential decay of the continuous-time bi-sided Green kernel. -/
theorem contGreenKernel_norm_le {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) (t s : ℝ) :
    ‖contGreenKernel Φ P t s‖ ≤ K * Real.exp (-α * |t - s|) := by
  rcases (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD with ⟨_, _, _, _, hstab, hunstab⟩
  rcases le_or_gt s t with hst | hts
  · rw [contGreenKernel_of_le Φ P hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hstab (Set.mem_univ t) (Set.mem_univ s) hst
  · rw [contGreenKernel_of_lt Φ P hts, norm_neg, abs_of_neg (sub_neg.mpr hts), neg_sub]
    exact hunstab (Set.mem_univ t) (Set.mem_univ s) hts.le

/-- Diagonal jump identity for `contGreenKernel`. -/
theorem contGreenKernel_jump {Φ : ℝ → ℝ → X →L[ℝ] X} (P : ℝ → X →L[ℝ] X)
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ) (t : ℝ) : contGreenKernel Φ P t t -
      (-((Φ t t).comp (ContinuousLinearMap.id ℝ X - P t))) = ContinuousLinearMap.id ℝ X := by
  rw [contGreenKernel_of_le Φ P le_rfl, sub_neg_eq_add, hΦ.id_of_mem (by simp),
    ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp, add_sub_cancel]

/-- Forward half-line cocycle propagation for `contGreenKernel` (`s ≤ r ≤ t`). -/
theorem contGreenKernel_comp_of_le {Φ : ℝ → ℝ → X →L[ℝ] X} (P : ℝ → X →L[ℝ] X)
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ) {t r s : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t) :
    (Φ t r).comp (contGreenKernel Φ P r s) = contGreenKernel Φ P t s := by
  rw [contGreenKernel_of_le Φ P hsr, contGreenKernel_of_le Φ P (hsr.trans hrt),
    ← ContinuousLinearMap.comp_assoc, ← hΦ.comp (by simp) (by simp) (by simp)]

/-- Backward half-line cocycle propagation for `contGreenKernel` (`t ≤ r < s`). -/
theorem contGreenKernel_comp_of_lt {Φ : ℝ → ℝ → X →L[ℝ] X} (P : ℝ → X →L[ℝ] X)
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ) {t r s : ℝ}
    (htr : t ≤ r) (hrs : r < s) :
    (Φ t r).comp (contGreenKernel Φ P r s) = contGreenKernel Φ P t s := by
  rw [contGreenKernel_of_lt Φ P hrs, contGreenKernel_of_lt Φ P (htr.trans_lt hrs),
    ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
    ← hΦ.comp (by simp) (by simp) (by simp)]

/-- Symmetric exponential decay of the discrete-time bi-sided Green kernel. -/
theorem discreteGreenKernel_norm_le {Φ : ℤ → ℤ → X →L[ℝ] X} {P : ℤ → X →L[ℝ] X} {K α : ℝ}
    (hD : Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α) (n m : ℤ) :
    ‖discreteGreenKernel Φ P n m‖ ≤ K * Real.exp (-α * |(n - m : ℝ)|) := by
  rcases hasUniformDiscreteExpDichotomyWith_iff_zMu.mpr hD with ⟨_, _, _, _, hfwd, hbwd⟩
  rcases le_or_gt m n with hmn | hnm
  · rw [discreteGreenKernel_of_le Φ P hmn, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hmn))]
    exact hfwd n m hmn
  · rw [discreteGreenKernel_of_lt Φ P hnm, norm_neg,
      abs_of_neg (sub_neg.mpr (Int.cast_lt.mpr hnm)), neg_sub]
    exact hbwd n m hnm.le

/-- Diagonal jump identity for `discreteGreenKernel`. -/
theorem discreteGreenKernel_jump {Φ : ℤ → ℤ → X →L[ℝ] X} (P : ℤ → X →L[ℝ] X)
    (hΦ : Dynamics.IsInvertibleDiscreteZEvol Φ) (n : ℤ) : discreteGreenKernel Φ P n n -
      (-((Φ n n).comp (ContinuousLinearMap.id ℝ X - P n))) = ContinuousLinearMap.id ℝ X := by
  rw [discreteGreenKernel_of_le Φ P le_rfl, sub_neg_eq_add, hΦ.diag n,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp, add_sub_cancel]

/-- Forward half-line cocycle propagation for `discreteGreenKernel` (`m ≤ k ≤ n`). -/
theorem discreteGreenKernel_comp_of_le {Φ : ℤ → ℤ → X →L[ℝ] X} (P : ℤ → X →L[ℝ] X)
    (hΦ : Dynamics.IsInvertibleDiscreteZEvol Φ) {n k m : ℤ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (Φ n k).comp (discreteGreenKernel Φ P k m) = discreteGreenKernel Φ P n m := by
  rw [discreteGreenKernel_of_le Φ P hmk, discreteGreenKernel_of_le Φ P (hmk.trans hkn),
    ← ContinuousLinearMap.comp_assoc, hΦ.comp n k m]

/-- Backward half-line cocycle propagation for `discreteGreenKernel` (`n ≤ k < m`). -/
theorem discreteGreenKernel_comp_of_lt {Φ : ℤ → ℤ → X →L[ℝ] X} (P : ℤ → X →L[ℝ] X)
    (hΦ : Dynamics.IsInvertibleDiscreteZEvol Φ) {n k m : ℤ} (hnk : n ≤ k) (hkm : k < m) :
    (Φ n k).comp (discreteGreenKernel Φ P k m) = discreteGreenKernel Φ P n m := by
  rw [discreteGreenKernel_of_lt Φ P hkm, discreteGreenKernel_of_lt Φ P (hnk.trans_lt hkm),
    ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc, hΦ.comp n k m]

/-- Unified bi-sided Green kernel decay, diagonal jump, and half-line cocycle propagation for
continuous-time and discrete-time exponential dichotomies. -/
theorem hasExponentialDichotomy_greenKernel_decay
    {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {Φ_d : ℤ → ℤ → X →L[ℝ] X} {P_d : ℤ → X →L[ℝ] X} {K_d α_d : ℝ}
    (hΦ_d : Dynamics.IsInvertibleDiscreteZEvol Φ_d)
    (hD_d : Dynamics.HasDiscreteZMuDichotomyWith Φ_d P_d Dynamics.discreteExpZRate K_d (-α_d) α_d) :
    (∀ t s : ℝ, ‖contGreenKernel Φ P t s‖ ≤ K * Real.exp (-α * |t - s|)) ∧
    (∀ t : ℝ, contGreenKernel Φ P t t -
      (-((Φ t t).comp (ContinuousLinearMap.id ℝ X - P t))) = ContinuousLinearMap.id ℝ X) ∧
    (∀ ⦃t r s : ℝ⦄, s ≤ r → r ≤ t →
      (Φ t r).comp (contGreenKernel Φ P r s) = contGreenKernel Φ P t s) ∧
    (∀ ⦃t r s : ℝ⦄, t ≤ r → r < s →
      (Φ t r).comp (contGreenKernel Φ P r s) = contGreenKernel Φ P t s) ∧
    (∀ n m : ℤ, ‖discreteGreenKernel Φ_d P_d n m‖ ≤ K_d * Real.exp (-α_d * |(n - m : ℝ)|)) ∧
    (∀ n : ℤ, discreteGreenKernel Φ_d P_d n n -
      (-((Φ_d n n).comp (ContinuousLinearMap.id ℝ X - P_d n))) = ContinuousLinearMap.id ℝ X) ∧
    (∀ ⦃n k m : ℤ⦄, m ≤ k → k ≤ n →
      (Φ_d n k).comp (discreteGreenKernel Φ_d P_d k m) = discreteGreenKernel Φ_d P_d n m) ∧
    (∀ ⦃n k m : ℤ⦄, n ≤ k → k < m →
      (Φ_d n k).comp (discreteGreenKernel Φ_d P_d k m) = discreteGreenKernel Φ_d P_d n m) :=
  ⟨contGreenKernel_norm_le hΦ hD, contGreenKernel_jump P hΦ,
   fun _ _ _ hsr hrt ↦ contGreenKernel_comp_of_le P hΦ hsr hrt,
   fun _ _ _ htr hrs ↦ contGreenKernel_comp_of_lt P hΦ htr hrs,
   discreteGreenKernel_norm_le hD_d, discreteGreenKernel_jump P_d hΦ_d,
   fun _ _ _ hmk hkn ↦ discreteGreenKernel_comp_of_le P_d hΦ_d hmk hkn,
   fun _ _ _ hnk hkm ↦ discreteGreenKernel_comp_of_lt P_d hΦ_d hnk hkm⟩

end GreenKernels

section PerronMassera

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Commutation of exponential dichotomy projections `P` with a full two-sided evolution family
`Φ` for arbitrary time ordering `t, s : ℝ`. -/
theorem isTwoSidedEvolutionFamily_comm_proj {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) (t s : ℝ) :
    (P t).comp (Φ t s) = (Φ t s).comp (P s) := by
  have hc := ((hΦ.hasExpDichotomyWith_iff (by simp)).mp hD).2.2.2.1
  rcases le_total s t with hst | hts
  · exact hc (Set.mem_univ t) (Set.mem_univ s) hst
  · calc (P t).comp (Φ t s) = ((Φ t s).comp (Φ s t)).comp ((P t).comp (Φ t s)) := by
          rw [hΦ.comp_inv (by simp) (by simp), ContinuousLinearMap.id_comp]
      _ = (Φ t s).comp (((Φ s t).comp (P t)).comp (Φ t s)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (Φ t s).comp (P s) := by
          rw [← hc (Set.mem_univ s) (Set.mem_univ t) hts, ContinuousLinearMap.comp_assoc,
            hΦ.comp_inv (by simp) (by simp), ContinuousLinearMap.comp_id]

/-- Commutation of the complementary dichotomy projections `id - P` with a full two-sided
evolution family `Φ` for arbitrary time ordering `t, s : ℝ`. -/
theorem isTwoSidedEvolutionFamily_comm_one_sub_proj {Φ : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) (t s : ℝ) :
    (ContinuousLinearMap.id ℝ X - P t).comp (Φ t s) =
      (Φ t s).comp (ContinuousLinearMap.id ℝ X - P s) := by
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, isTwoSidedEvolutionFamily_comm_proj hΦ hD t s]

private lemma comm_one_sub_discrete {Φ : ℤ → ℤ → X →L[ℝ] X} {P : ℤ → X →L[ℝ] X} {K α : ℝ}
    (hD : Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α) (k n : ℤ) :
    (ContinuousLinearMap.id ℝ X - P k).comp (Φ k n) =
      (Φ k n).comp (ContinuousLinearMap.id ℝ X - P n) := by
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, hD.2.2.2.2.1 k n]

private lemma tendsto_const_mul_exp_neg_mul {K α M : ℝ} (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦ K * Real.exp (-α * R) * M) atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-α * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| tendsto_atTop_atBot.mpr fun b ↦ ⟨-b / α, fun R hR ↦ by
      nlinarith [mul_le_mul_of_nonneg_left hR hα.le, mul_div_cancel₀ (-b) hα.ne']⟩
  simpa only [mul_zero, zero_mul] using (h0.const_mul K).mul_const M

/-- Discrete-time bi-sided Green convolution `∑' m : ℤ, discreteGreenKernel Φ P n m (f m)`. -/
@[expose] noncomputable def discreteGreenConvolution (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : ℤ → X) (n : ℤ) : X := ∑' m : ℤ, discreteGreenKernel Φ P n m (f m)

/-- Definitional characterization of `discreteGreenConvolution`. -/
theorem discreteGreenConvolution_def (Φ : ℤ → ℤ → X →L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : ℤ → X) (n : ℤ) :
    discreteGreenConvolution Φ P f n = ∑' m : ℤ, discreteGreenKernel Φ P n m (f m) :=
  rfl

private lemma summable_exp_sub_int {α : ℝ} (hα : 0 < α) (n : ℤ) :
    Summable fun m : ℤ ↦ Real.exp (-α * |(n - m : ℝ)|) :=
  ((Equiv.subLeft n).summable_iff.mpr (TauCeti.summable_exp_neg_mul_abs_int hα)).congr
    fun m ↦ by dsimp only [Function.comp_def]; rw [Equiv.subLeft_apply, Int.cast_sub, neg_mul]

private lemma tsum_exp_sub_int {α : ℝ} (hα : 0 < α) (n : ℤ) :
    (∑' m : ℤ, Real.exp (-α * |(n - m : ℝ)|)) = (1 + Real.exp (-α)) / (1 - Real.exp (-α)) := by
  calc (∑' m : ℤ, Real.exp (-α * |(n - m : ℝ)|))
      = ∑' m : ℤ, Real.exp (-(α * |((Equiv.subLeft n m : ℤ) : ℝ)|)) := by
        congr 1; ext m; simp only [Equiv.subLeft_apply, Int.cast_sub, neg_mul]
    _ = ∑' k : ℤ, Real.exp (-(α * |(k : ℝ)|)) :=
        (Equiv.subLeft n).tsum_eq (fun k : ℤ ↦ Real.exp (-(α * |(k : ℝ)|)))
    _ = (1 + Real.exp (-α)) / (1 - Real.exp (-α)) := TauCeti.tsum_int_exp_neg_mul_abs hα

private lemma discreteGreenKernel_pt_le {Φ : ℤ → ℤ → X →L[ℝ] X} {P : ℤ → X →L[ℝ] X} {K α : ℝ}
    (hD : Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α)
    {f : ℤ → X} {C : ℝ} (hf : ∀ m : ℤ, ‖f m‖ ≤ C) (n m : ℤ) :
    ‖discreteGreenKernel Φ P n m (f m)‖ ≤ K * Real.exp (-α * |(n - m : ℝ)|) * C :=
  ((discreteGreenKernel Φ P n m).le_opNorm _).trans <|
    mul_le_mul (discreteGreenKernel_norm_le hD n m) (hf m) (norm_nonneg _)
      (mul_nonneg (by linarith [hD.1]) (Real.exp_pos _).le)

private lemma summable_discreteGreenKernel_apply [CompleteSpace X]
    {Φ : ℤ → ℤ → X →L[ℝ] X} {P : ℤ → X →L[ℝ] X} {K α : ℝ}
    (hD : Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α)
    {f : ℤ → X} {C : ℝ} (hf : ∀ m : ℤ, ‖f m‖ ≤ C) (n : ℤ) :
    Summable fun m : ℤ ↦ discreteGreenKernel Φ P n m (f m) :=
  Summable.of_norm_bounded (((summable_exp_sub_int hD.2.2.1 n).mul_left K).mul_right C)
    (discreteGreenKernel_pt_le hD hf n)

private lemma discreteGreenKernel_step_diff {Φ : ℤ → ℤ → X →L[ℝ] X}
    (P : ℤ → X →L[ℝ] X) (hΦ : Dynamics.IsInvertibleDiscreteZEvol Φ) (n m : ℤ) :
    discreteGreenKernel Φ P (n + 1) m - (Φ (n + 1) n).comp (discreteGreenKernel Φ P n m) =
      if m = n + 1 then ContinuousLinearMap.id ℝ X else 0 := by
  rcases lt_trichotomy m (n + 1) with hlt | rfl | hgt
  · rw [discreteGreenKernel_of_le Φ P (by omega), discreteGreenKernel_of_le Φ P (by omega),
      ← ContinuousLinearMap.comp_assoc, hΦ.comp (n + 1) n m, sub_self]; simp [hlt.ne]
  · rw [discreteGreenKernel_of_le Φ P le_rfl, discreteGreenKernel_of_lt Φ P (by omega),
      ContinuousLinearMap.comp_neg, sub_neg_eq_add, ← ContinuousLinearMap.comp_assoc,
      hΦ.comp_symm (n + 1) n, ContinuousLinearMap.id_comp, hΦ.diag (n + 1),
      ContinuousLinearMap.id_comp, add_sub_cancel]; simp
  · rw [discreteGreenKernel_of_lt Φ P hgt, discreteGreenKernel_of_lt Φ P (by omega),
      ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc, hΦ.comp (n + 1) n m,
      sub_self]; simp [hgt.ne']

/-- Explicit `ℓ^∞` bound for `discreteGreenConvolution`. -/
theorem discreteGreenConvolution_norm_le
    {Φ : ℤ → ℤ → X →L[ℝ] X} {P : ℤ → X →L[ℝ] X} {K α : ℝ}
    (hD : Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α)
    {f : ℤ → X} {C : ℝ} (hf : ∀ m : ℤ, ‖f m‖ ≤ C) (n : ℤ) :
    ‖discreteGreenConvolution Φ P f n‖ ≤ K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) * C := by
  have hbound := ((summable_exp_sub_int hD.2.2.1 n).mul_left K).mul_right C
  have hsum_norm : Summable fun m : ℤ ↦ ‖discreteGreenKernel Φ P n m (f m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (discreteGreenKernel_pt_le hD hf n) hbound
  calc ‖discreteGreenConvolution Φ P f n‖ ≤ ∑' m : ℤ, ‖discreteGreenKernel Φ P n m (f m)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℤ, K * Real.exp (-α * |(n - m : ℝ)|) * C :=
        hsum_norm.tsum_le_tsum (discreteGreenKernel_pt_le hD hf n) hbound
    _ = K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) * C := by
        rw [tsum_mul_right, tsum_mul_left, tsum_exp_sub_int hD.2.2.1 n]

/-- `discreteGreenConvolution` solves the inhomogeneous difference equation
`x (n + 1) = Φ (n + 1) n (x n) + f (n + 1)`. -/
theorem discreteGreenConvolution_step [CompleteSpace X]
    {Φ : ℤ → ℤ → X →L[ℝ] X} {P : ℤ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : Dynamics.IsInvertibleDiscreteZEvol Φ)
    (hD : Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α)
    {f : ℤ → X} {C : ℝ} (hf : ∀ m : ℤ, ‖f m‖ ≤ C) (n : ℤ) :
    discreteGreenConvolution Φ P f (n + 1) =
      Φ (n + 1) n (discreteGreenConvolution Φ P f n) + f (n + 1) := by
  have hsum1 := summable_discreteGreenKernel_apply hD hf (n + 1)
  have hsum0 := summable_discreteGreenKernel_apply hD hf n
  have hsum0' : Summable fun m : ℤ ↦ Φ (n + 1) n (discreteGreenKernel Φ P n m (f m)) :=
    hsum0.map (Φ (n + 1) n) (Φ (n + 1) n).continuous
  have hmap : Φ (n + 1) n (discreteGreenConvolution Φ P f n) =
      ∑' m : ℤ, Φ (n + 1) n (discreteGreenKernel Φ P n m (f m)) :=
    (hsum0.hasSum.map (Φ (n + 1) n) (Φ (n + 1) n).continuous).tsum_eq.symm
  have hdiff : discreteGreenConvolution Φ P f (n + 1) -
      Φ (n + 1) n (discreteGreenConvolution Φ P f n) = f (n + 1) := by
    rw [discreteGreenConvolution_def, hmap, ← hsum1.tsum_sub hsum0']
    have hpt : (fun m : ℤ ↦ discreteGreenKernel Φ P (n + 1) m (f m) -
        Φ (n + 1) n (discreteGreenKernel Φ P n m (f m))) =
        fun m : ℤ ↦ if m = n + 1 then f (n + 1) else 0 := by
      ext m; rw [← ContinuousLinearMap.comp_apply]
      have hsd := DFunLike.congr_fun (discreteGreenKernel_step_diff P hΦ n m) (f m)
      simp only [sub_apply] at hsd; by_cases hm : m = n + 1 <;> simp_all
    rw [hpt, tsum_ite_eq]
  rw [← hdiff]; abel

/-- Uniqueness of bounded solutions to `y (n + 1) = Φ (n + 1) n (y n) + f (n + 1)` on `ℤ`. -/
theorem eq_discreteGreenConvolution_of_bounded [CompleteSpace X]
    {Φ : ℤ → ℤ → X →L[ℝ] X} {P : ℤ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : Dynamics.IsInvertibleDiscreteZEvol Φ)
    (hD : Dynamics.HasDiscreteZMuDichotomyWith Φ P Dynamics.discreteExpZRate K (-α) α)
    {f : ℤ → X} {C : ℝ} (hf : ∀ m : ℤ, ‖f m‖ ≤ C)
    {y : ℤ → X} (hy_bdd : ∃ B : ℝ, ∀ n : ℤ, ‖y n‖ ≤ B)
    (hy_sol : ∀ n : ℤ, y (n + 1) = Φ (n + 1) n (y n) + f (n + 1)) :
    y = discreteGreenConvolution Φ P f := by
  let z : ℤ → X := fun n ↦ y n - discreteGreenConvolution Φ P f n
  have hz_step : ∀ n : ℤ, z (n + 1) = Φ (n + 1) n (z n) := fun n ↦ by
    dsimp only [z]; rw [hy_sol n, discreteGreenConvolution_step hΦ hD hf n, map_sub]; abel
  have hz_fwd : ∀ (m : ℤ) (d : ℕ), z (m + d) = Φ (m + d) m (z m) := fun m d ↦ by
    induction d with
    | zero => simp [hΦ.diag m]
    | succ d ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hz_step (m + d), ih,
        hΦ.comp_apply (m + d + 1) (m + d) m]
  have hz_evol : ∀ n m : ℤ, z n = Φ n m (z m) := fun n m ↦ by
    rcases le_total m n with hmn | hnm
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩; exact hz_fwd m d
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
      simpa only [hΦ.comp_symm_apply] using (congrArg (Φ n (n + d)) (hz_fwd n d)).symm
  rcases hy_bdd with ⟨B, hB⟩
  let M : ℝ := B + K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) * C
  have hz_bdd : ∀ k : ℤ, ‖z k‖ ≤ M := fun k ↦
    (norm_sub_le _ _).trans (add_le_add (hB k) (discreteGreenConvolution_norm_le hD hf k))
  rcases hasUniformDiscreteExpDichotomyWith_iff_zMu.mpr hD with ⟨hK, hα, _, hcomm, hfwd, hbwd⟩
  have htend : Tendsto (fun d : ℕ ↦ K * Real.exp (-α * (d : ℝ)) * M) atTop (𝓝 0) :=
    (tendsto_const_mul_exp_neg_mul (K := K) (M := M) hα).comp tendsto_natCast_atTop_atTop
  ext n
  have hPn : P n (z n) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun d ↦ ?_)
    rw [hz_evol n (n - d)]; change ‖((P n).comp (Φ n (n - d))) (z (n - d))‖ ≤ _
    rw [hcomm n (n - d), ContinuousLinearMap.comp_apply]
    exact (((Φ n (n - d)).comp (P (n - d))).le_opNorm _).trans <| (mul_le_mul
      (hfwd n (n - d) (by omega)) (hz_bdd _) (norm_nonneg _)
      (mul_nonneg (by linarith) (Real.exp_pos _).le)).trans_eq (by push_cast; ring_nf)
  have hQn : (ContinuousLinearMap.id ℝ X - P n) (z n) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun d ↦ ?_)
    rw [hz_evol n (n + d)]
    change ‖((ContinuousLinearMap.id ℝ X - P n).comp (Φ n (n + d))) (z (n + d))‖ ≤ _
    rw [comm_one_sub_discrete hD n (n + d), ContinuousLinearMap.comp_apply]
    exact (((Φ n (n + d)).comp (ContinuousLinearMap.id ℝ X - P (n + d))).le_opNorm _).trans <|
      (mul_le_mul (hbwd n (n + d) (by omega)) (hz_bdd _) (norm_nonneg _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)).trans_eq (by push_cast; ring_nf)
  exact sub_eq_zero.mp <| by
    calc z n = P n (z n) + (ContinuousLinearMap.id ℝ X - P n) (z n) := by
          simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
      _ = 0 := by rw [hPn, hQn, add_zero]

/-- Continuous-time bi-sided Green convolution `∫ s : ℝ, contGreenKernel Φ P t s (f s)`. -/
@[expose] noncomputable def contGreenConvolution (Φ : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (f : ℝ → X) (t : ℝ) : X :=
  ∫ s : ℝ, contGreenKernel Φ P t s (f s)

/-- Definitional characterization of `contGreenConvolution`. -/
theorem contGreenConvolution_def (Φ : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (f : ℝ → X) (t : ℝ) :
    contGreenConvolution Φ P f t = ∫ s : ℝ, contGreenKernel Φ P t s (f s) :=
  rfl

private lemma continuousWithinAt_proj_apply {Φ : ℝ → ℝ → X →L[ℝ] X} {Q : ℝ → X →L[ℝ] X}
    {K : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hQ : ∀ a b : ℝ, (Q a).comp (Φ a b) = (Φ a b).comp (Q b))
    {t : ℝ} {S : Set ℝ} {s₀ : ℝ} (hnorm : ∀ s ∈ S, ‖(Φ t s).comp (Q s)‖ ≤ K) (hK : 0 < K)
    {g : ℝ → X} (hg : ContinuousWithinAt g S s₀)
    (hΦs : ContinuousWithinAt (fun s ↦ Φ s s₀ (g s₀)) S s₀) :
    ContinuousWithinAt (fun s ↦ Φ t s (Q s (g s))) S s₀ := by
  rw [Metric.continuousWithinAt_iff] at hg hΦs ⊢; intro ε hε
  obtain ⟨δ₁, hδ₁, hg₁⟩ := hg (ε / (2 * K)) (by positivity)
  obtain ⟨δ₂, hδ₂, hΦ₂⟩ := hΦs (ε / (2 * K)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have hcomp : Φ t s₀ (Q s₀ (g s₀)) = Φ t s (Q s (Φ s s₀ (g s₀))) := by
    have hq : Φ s s₀ (Q s₀ (g s₀)) = Q s (Φ s s₀ (g s₀)) := by
      rw [← ContinuousLinearMap.comp_apply, ← hQ s s₀, ContinuousLinearMap.comp_apply]
    rw [hΦ.comp_apply (t := t) (s := s) (r := s₀) (by simp) (by simp) (by simp), hq]
  have hd₁ : ‖g s - g s₀‖ < ε / (2 * K) := by
    simpa only [dist_eq_norm] using hg₁ hs (lt_of_lt_of_le hdist (min_le_left _ _))
  have hd₂ : ‖g s₀ - Φ s s₀ (g s₀)‖ < ε / (2 * K) := by
    simpa only [← dist_eq_norm, dist_comm, hΦ.id_of_mem (by simp),
      ContinuousLinearMap.id_apply] using hΦ₂ hs (lt_of_lt_of_le hdist (min_le_right _ _))
  have hbound : ∀ u : X, ‖u‖ < ε / (2 * K) → ‖Φ t s (Q s u)‖ < ε / 2 := fun u hu ↦
    calc ‖Φ t s (Q s u)‖ ≤ ‖(Φ t s).comp (Q s)‖ * ‖u‖ := ((Φ t s).comp (Q s)).le_opNorm _
      _ ≤ K * ‖u‖ := mul_le_mul_of_nonneg_right (hnorm s hs) (norm_nonneg _)
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hu hK
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm, show Φ t s (Q s (g s)) - Φ t s₀ (Q s₀ (g s₀)) =
      Φ t s (Q s (g s - g s₀)) + Φ t s (Q s (g s₀ - Φ s s₀ (g s₀))) by
    rw [hcomp, map_sub, map_sub, map_sub, map_sub]; abel]
  exact (norm_add_le _ _).trans_lt (by linarith [hbound _ hd₁, hbound _ hd₂])

private lemma aestronglyMeasurable_fwd_piece {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) {g : ℝ → X} (hg : Continuous g)
    (t : ℝ) : AEStronglyMeasurable (fun s ↦ Φ t s (P s (g s))) (volume.restrict (Set.Iic t)) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  let h : ℝ → X := fun s ↦ if s ≤ t then Φ t s (P s (g s)) else Φ t t (P t (g t))
  have hrc : IsRightContinuous h := fun s₀ ↦ by
    rcases lt_or_ge s₀ t with hlt | hge
    · have hΦs := (hΦ.isEvolutionFamily.continuousOn (by simp) (g s₀) s₀
        (Set.mem_Ici.mpr le_rfl)).mono (fun (_ : ℝ) (hx : _ ∈ Set.Ioo s₀ t) ↦ hx.1.le)
      have hnorm : ∀ s ∈ Set.Ioo s₀ t, ‖(Φ t s).comp (P s)‖ ≤ K := fun s hs ↦
        (hd.2.2.2.2.1 (Set.mem_univ t) (Set.mem_univ s) hs.2.le).trans <| mul_le_of_le_one_right
          hd.1.le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hd.2.1.le) (sub_nonneg.mpr hs.2.le)))
      have hmem : Set.Ioo s₀ t ∈ nhdsWithin s₀ (Set.Ioi s₀) :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))
      refine ((continuousWithinAt_proj_apply hΦ
        (isTwoSidedEvolutionFamily_comm_proj hΦ hD) hnorm hd.1 hg.continuousAt.continuousWithinAt
        hΦs).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (by filter_upwards [hmem] with s hs; simp [h, hs.2.le]) (by simp [hlt.le, h])
    · have hval : h s₀ = Φ t t (P t (g t)) := by
        rcases eq_or_lt_of_le hge with rfl | hgt <;> simp [h, *]
      rw [ContinuousWithinAt, hval]; exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [h, not_le_of_gt (hge.trans_lt (Set.mem_Ioi.mp hs))])
  refine hrc.stronglyMeasurable.aestronglyMeasurable.restrict.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs; simp [h, Set.mem_Iic.mp hs]

private lemma aestronglyMeasurable_bwd_piece {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) {g : ℝ → X} (hg : Continuous g)
    (t : ℝ) : AEStronglyMeasurable (fun s ↦ Φ t s ((ContinuousLinearMap.id ℝ X - P s) (g s)))
      (volume.restrict (Set.Ioi t)) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  let h : ℝ → X := fun u ↦
    if u < -t then Φ t (-u) ((ContinuousLinearMap.id ℝ X - P (-u)) (g (-u))) else 0
  have hrc : IsRightContinuous h := fun u₀ ↦ by
    rcases lt_or_ge u₀ (-t) with hlt | hge
    · have hΦ_full : Continuous (fun s ↦ Φ s (-u₀) (g (-u₀))) := by
        rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
        exact hΦ.continuousOn_apply (by simp) _
      have hnorm : ∀ s ∈ Set.Ioo t (-u₀), ‖(Φ t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤ K :=
        fun s hs ↦ (hd.2.2.2.2.2 (Set.mem_univ t) (Set.mem_univ s) hs.1.le).trans <|
          mul_le_of_le_one_right hd.1.le (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.2.1.le) (sub_nonneg.mpr hs.1.le)))
      have hcont := continuousWithinAt_proj_apply hΦ
        (isTwoSidedEvolutionFamily_comm_one_sub_proj hΦ hD)
        hnorm hd.1 hg.continuousAt.continuousWithinAt hΦ_full.continuousAt.continuousWithinAt
      have hneg_map : Tendsto Neg.neg (nhdsWithin u₀ (Set.Ioo u₀ (-t)))
          (nhdsWithin (-u₀) (Set.Ioo t (-u₀))) :=
        continuous_neg.continuousAt.tendsto.inf (Filter.tendsto_principal_principal.mpr
          fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      have hmem : Set.Ioo u₀ (-t) ∈ nhdsWithin u₀ (Set.Ioi u₀) :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))
      refine ((ContinuousWithinAt.mono_of_mem_nhdsWithin (hcont.tendsto.comp hneg_map :
          ContinuousWithinAt _ (Set.Ioo u₀ (-t)) u₀) hmem).congr_of_eventuallyEq
        (by filter_upwards [hmem] with u hu; simp [h, hu.2]) (by simp [h, hlt]))
    · rw [ContinuousWithinAt, show h u₀ = 0 by simp [h, not_lt_of_ge hge]]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [h, not_lt_of_ge (hge.trans (Set.mem_Ioi.mp hu).le)])
  refine (hrc.stronglyMeasurable.comp_measurable measurable_neg).aestronglyMeasurable.restrict.congr
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simp [h, neg_lt_neg (Set.mem_Ioi.mp hs)]

/-- Integrability and exponential-$L^1$ bound for the forward Green piece on `Set.Iic t`
under exponential growth bounds `‖g s‖ ≤ A * exp (μ * s)` with `-α < μ`. -/
theorem integrableOn_Iic_fwdGreenPiece {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {g : ℝ → X} (hg : Continuous g) (t : ℝ) {A μ : ℝ} (hμ : -α < μ)
    (hgA : ∀ s ≤ t, ‖g s‖ ≤ A * Real.exp (μ * s)) :
    IntegrableOn (fun s ↦ Φ t s (P s (g s))) (Set.Iic t) ∧
      (∫ s in Set.Iic t, ‖Φ t s (P s (g s))‖) ≤ K * A * Real.exp (μ * t) / (α + μ) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hsum : 0 < α + μ := by linarith
  have hexp_int : IntegrableOn
      (fun s : ℝ ↦ (K * A * Real.exp (-α * t)) * Real.exp ((α + μ) * s)) (Set.Iic t) :=
    (integrableOn_exp_mul_Iic hsum t).const_mul _
  have hnorm_le : ∀ᵐ s ∂(volume.restrict (Set.Iic t)),
      ‖Φ t s (P s (g s))‖ ≤ (K * A * Real.exp (-α * t)) * Real.exp ((α + μ) * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hst : s ≤ t := Set.mem_Iic.mp hs
    rw [show (K * A * Real.exp (-α * t)) * Real.exp ((α + μ) * s) =
        K * Real.exp (-α * (t - s)) * (A * Real.exp (μ * s)) by
      rw [mul_assoc (K * A), ← Real.exp_add,
        show -α * t + (α + μ) * s = -α * (t - s) + μ * s by ring, Real.exp_add]; ring]
    exact (((Φ t s).comp (P s)).le_opNorm _).trans <| mul_le_mul
      (hd.2.2.2.2.1 (Set.mem_univ t) (Set.mem_univ s) hst) (hgA s hst)
      (norm_nonneg _) (mul_nonneg hd.1.le (Real.exp_pos _).le)
  have hint := hexp_int.mono' (aestronglyMeasurable_fwd_piece hΦ hD hg t) hnorm_le
  refine ⟨hint, (setIntegral_mono_ae_restrict hint.norm hexp_int hnorm_le).trans_eq ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hsum t, mul_div_assoc', mul_assoc,
    ← Real.exp_add, show -α * t + (α + μ) * t = μ * t by ring]

/-- Integrability and norm bound on `Set.Ioc s t` for the forward Green piece under exponential
growth bounds `‖g r‖ ≤ A * exp (μ * r)` with `-α < μ`. -/
theorem norm_integral_Ioc_fwdGreenPiece_le {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {g : ℝ → X} (hg : Continuous g) (s t : ℝ) {A μ : ℝ} (hμ : -α < μ)
    (hgA : ∀ r ≤ t, ‖g r‖ ≤ A * Real.exp (μ * r)) :
    IntegrableOn (fun r ↦ Φ t r (P r (g r))) (Set.Ioc s t) ∧
      ‖∫ r in Set.Ioc s t, Φ t r (P r (g r))‖ ≤ K * A * Real.exp (μ * t) / (α + μ) := by
  obtain ⟨hint, hle⟩ := integrableOn_Iic_fwdGreenPiece hΦ hD hg t hμ hgA
  exact ⟨hint.mono_set (Set.Ioc_subset_Iic_self (a := s) (b := t)),
    (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_set hint.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr (Set.Ioc_subset_Iic_self (a := s) (b := t)),
          measure_empty]))).trans hle⟩

/-- Integrability and exponential-$L^1$ bound for the backward Green piece on `Set.Ioi t`
under exponential growth bounds `‖g s‖ ≤ A * exp (μ * s)` with `μ < α`. -/
theorem integrableOn_Ioi_bwdGreenPiece {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {g : ℝ → X} (hg : Continuous g) (t : ℝ) {A μ : ℝ} (hμ : μ < α)
    (hgA : ∀ s, t < s → ‖g s‖ ≤ A * Real.exp (μ * s)) :
    IntegrableOn (fun s ↦ Φ t s ((ContinuousLinearMap.id ℝ X - P s) (g s))) (Set.Ioi t) ∧
      (∫ s in Set.Ioi t, ‖Φ t s ((ContinuousLinearMap.id ℝ X - P s) (g s))‖) ≤
        K * A * Real.exp (μ * t) / (α - μ) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD; have hdiff : μ - α < 0 := by linarith
  have hexp_int : IntegrableOn
      (fun s : ℝ ↦ (K * A * Real.exp (α * t)) * Real.exp ((μ - α) * s)) (Set.Ioi t) :=
    (integrableOn_exp_mul_Ioi hdiff t).const_mul _
  have hnorm_le : ∀ᵐ s ∂(volume.restrict (Set.Ioi t)),
      ‖Φ t s ((ContinuousLinearMap.id ℝ X - P s) (g s))‖ ≤
        (K * A * Real.exp (α * t)) * Real.exp ((μ - α) * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hts : t < s := Set.mem_Ioi.mp hs
    rw [show (K * A * Real.exp (α * t)) * Real.exp ((μ - α) * s) =
        K * Real.exp (-α * (s - t)) * (A * Real.exp (μ * s)) by
      rw [mul_assoc (K * A), ← Real.exp_add,
        show α * t + (μ - α) * s = -α * (s - t) + μ * s by ring, Real.exp_add]; ring]
    exact (((Φ t s).comp (ContinuousLinearMap.id ℝ X - P s)).le_opNorm _).trans <| mul_le_mul
      (hd.2.2.2.2.2 (Set.mem_univ t) (Set.mem_univ s) hts.le) (hgA s hts)
      (norm_nonneg _) (mul_nonneg hd.1.le (Real.exp_pos _).le)
  have hint := hexp_int.mono' (aestronglyMeasurable_bwd_piece hΦ hD hg t) hnorm_le
  refine ⟨hint, (setIntegral_mono_ae_restrict hint.norm hexp_int hnorm_le).trans_eq ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hdiff t, neg_div, ← div_neg,
    show -(μ - α) = α - μ by ring, mul_div_assoc', mul_assoc, ← Real.exp_add,
    show α * t + (μ - α) * t = μ * t by ring]

private lemma intervalIntegrable_fwd_piece {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {g : ℝ → X} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun r ↦ Φ b r (P r (g r))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hg.norm.continuousOn (s := Set.Icc a b))
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((aestronglyMeasurable_fwd_piece hΦ hD hg b).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Iic_self le_rfl)) (K * max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hnorm : ‖(Φ b r).comp (P r)‖ ≤ K := (hd.2.2.2.2.1 (Set.mem_univ b) (Set.mem_univ r)
    hr.2).trans <| mul_le_of_le_one_right hd.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.2.1.le) (sub_nonneg.mpr hr.2)))
  exact (((Φ b r).comp (P r)).le_opNorm _).trans <| mul_le_mul hnorm
    ((hM ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _) hd.1.le

private lemma intervalIntegrable_bwd_piece {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {g : ℝ → X} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun r ↦ Φ a r ((ContinuousLinearMap.id ℝ X - P r) (g r))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hg.norm.continuousOn (s := Set.Icc a b))
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((aestronglyMeasurable_bwd_piece hΦ hD hg a).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) (K * max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hnorm : ‖(Φ a r).comp (ContinuousLinearMap.id ℝ X - P r)‖ ≤ K :=
    (hd.2.2.2.2.2 (Set.mem_univ a) (Set.mem_univ r) hr.1.le).trans <| mul_le_of_le_one_right
      hd.1.le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hd.2.1.le) (sub_nonneg.mpr hr.1.le)))
  exact (((Φ a r).comp (ContinuousLinearMap.id ℝ X - P r)).le_opNorm _).trans <|
    mul_le_mul hnorm ((hM ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩).trans (le_max_left M 0))
      (norm_nonneg _) hd.1.le

/-- Interval integrability of `r ↦ Φ t r (g r)` on `[a, b]` for any continuous `g` when `Φ`
admits a continuous-time exponential dichotomy. -/
theorem intervalIntegrable_twoSidedEvol_apply {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {g : ℝ → X} (hg : Continuous g) (t a b : ℝ) :
    IntervalIntegrable (fun r ↦ Φ t r (g r)) volume a b := by
  have hord : ∀ u v : ℝ, u ≤ v → IntervalIntegrable (fun r ↦ Φ t r (g r)) volume u v :=
    fun u v huv ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr <|
      IntegrableOn.congr_fun
        (((Φ t v).integrable_comp (intervalIntegrable_fwd_piece hΦ hD hg huv).1).add
          ((Φ t u).integrable_comp (intervalIntegrable_bwd_piece hΦ hD hg huv).1))
        (fun r _ ↦ by
          simp only [Pi.add_apply]; rw [← hΦ.comp_apply (by simp) (by simp) (by simp),
            ← hΦ.comp_apply (by simp) (by simp) (by simp), ← map_add]
          congr 1; simp only [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel])
        measurableSet_Ioc
  rcases le_total a b with h | h
  · exact hord a b h
  · exact (hord b a h).symm

/-- Decomposition of `contGreenConvolution` into forward and backward improper Bochner integrals. -/
theorem contGreenConvolution_eq_sub {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {f : ℝ → X} (hf : Continuous f) {C : ℝ} (hfC : ∀ s : ℝ, ‖f s‖ ≤ C) (t : ℝ) :
    contGreenConvolution Φ P f t = (∫ s in Set.Iic t, Φ t s (P s (f s))) -
      (∫ s in Set.Ioi t, Φ t s ((ContinuousLinearMap.id ℝ X - P s) (f s))) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hC : ∀ s : ℝ, ‖f s‖ ≤ C * Real.exp ((0 : ℝ) * s) := fun s ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hfC s
  have h1 : IntegrableOn (fun s ↦ contGreenKernel Φ P t s (f s)) (Set.Iic t) :=
    (integrableOn_Iic_fwdGreenPiece hΦ hD hf t (neg_lt_zero.mpr hd.2.1)
      (fun s _ ↦ hC s)).1.congr_fun
      (fun s hs ↦ by dsimp only; rw [contGreenKernel_of_le Φ P (Set.mem_Iic.mp hs),
        ContinuousLinearMap.comp_apply]) measurableSet_Iic
  have h2 : IntegrableOn (fun s ↦ contGreenKernel Φ P t s (f s)) (Set.Ioi t) :=
    (integrableOn_Ioi_bwdGreenPiece hΦ hD hf t hd.2.1 (fun s _ ↦ hC s)).1.neg.congr_fun
      (fun s hs ↦ by simp only [Pi.neg_apply, contGreenKernel_of_lt Φ P (Set.mem_Ioi.mp hs),
        neg_apply, ContinuousLinearMap.comp_apply]) measurableSet_Ioi
  rw [contGreenConvolution_def, ← intervalIntegral.integral_Iic_add_Ioi h1 h2]
  have hL : (∫ s in Set.Iic t, contGreenKernel Φ P t s (f s)) =
      ∫ s in Set.Iic t, Φ t s (P s (f s)) := setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
    rw [contGreenKernel_of_le Φ P (Set.mem_Iic.mp hs), ContinuousLinearMap.comp_apply]
  have hR : (∫ s in Set.Ioi t, contGreenKernel Φ P t s (f s)) =
      -∫ s in Set.Ioi t, Φ t s ((ContinuousLinearMap.id ℝ X - P s) (f s)) := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [contGreenKernel_of_lt Φ P (Set.mem_Ioi.mp hs), neg_apply, ContinuousLinearMap.comp_apply]
  rw [hL, hR, sub_eq_add_neg]

/-- Uniform bound `‖contGreenConvolution Φ P f t‖ ≤ (2 * K / α) * C`. -/
theorem contGreenConvolution_norm_le {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {f : ℝ → X} (hf : Continuous f) {C : ℝ} (hfC : ∀ s : ℝ, ‖f s‖ ≤ C) (t : ℝ) :
    ‖contGreenConvolution Φ P f t‖ ≤ (2 * K / α) * C := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hC : ∀ s : ℝ, ‖f s‖ ≤ C * Real.exp ((0 : ℝ) * s) := fun s ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hfC s
  rw [contGreenConvolution_eq_sub hΦ hD hf hfC t]
  have h1 := (norm_integral_le_integral_norm _).trans
    (integrableOn_Iic_fwdGreenPiece hΦ hD hf t (neg_lt_zero.mpr hd.2.1) (fun s _ ↦ hC s)).2
  have h2 := (norm_integral_le_integral_norm _).trans
    (integrableOn_Ioi_bwdGreenPiece hΦ hD hf t hd.2.1 (fun s _ ↦ hC s)).2
  simp only [zero_mul, Real.exp_zero, mul_one, add_zero, sub_zero] at h1 h2
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Variation-of-constants formula for `contGreenConvolution`: for all `s ≤ t`,
`x t = Φ t s (x s) + ∫ r in s..t, Φ t r (f r)`. -/
theorem contGreenConvolution_variationOfConstants [CompleteSpace X]
    {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {f : ℝ → X} (hf : Continuous f) {C : ℝ} (hfC : ∀ s : ℝ, ‖f s‖ ≤ C)
    {t s : ℝ} (hst : s ≤ t) : contGreenConvolution Φ P f t =
      Φ t s (contGreenConvolution Φ P f s) + ∫ r in s..t, Φ t r (f r) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hC : ∀ r : ℝ, ‖f r‖ ≤ C * Real.exp ((0 : ℝ) * r) := fun r ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hfC r
  rw [contGreenConvolution_eq_sub hΦ hD hf hfC t, contGreenConvolution_eq_sub hΦ hD hf hfC s]
  have hf_ic_s :=
    (integrableOn_Iic_fwdGreenPiece hΦ hD hf s (neg_lt_zero.mpr hd.2.1) (fun r _ ↦ hC r)).1
  have hf_oi_s := (integrableOn_Ioi_bwdGreenPiece hΦ hD hf s hd.2.1 (fun r _ ↦ hC r)).1
  have hf_ic_t :=
    (integrableOn_Iic_fwdGreenPiece hΦ hD hf t (neg_lt_zero.mpr hd.2.1) (fun r _ ↦ hC r)).1
  have hf_oi_t := (integrableOn_Ioi_bwdGreenPiece hΦ hD hf t hd.2.1 (fun r _ ↦ hC r)).1
  have hf_oc_fwd := hf_ic_t.mono_set (Set.Ioc_subset_Iic_self (a := s) (b := t))
  have hf_oi_s' : IntegrableOn (fun r ↦ Φ t r ((ContinuousLinearMap.id ℝ X - P r) (f r)))
      (Set.Ioi s) := IntegrableOn.congr_fun ((Φ t s).integrable_comp hf_oi_s)
    (fun r _ ↦ (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm) measurableSet_Ioi
  have hf_oc_bwd := hf_oi_s'.mono_set (Set.Ioc_subset_Ioi_self (a := t) (b := s))
  have hIic_split : (∫ r in Set.Iic t, Φ t r (P r (f r))) =
      (∫ r in Set.Iic s, Φ t r (P r (f r))) + (∫ r in Set.Ioc s t, Φ t r (P r (f r))) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hst]; exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (hf_ic_t.mono_set (Set.Iic_subset_Iic.mpr hst)) hf_oc_fwd
  have hIoi_split : (∫ r in Set.Ioi s, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (f r))) =
      (∫ r in Set.Ioc s t, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (f r))) +
        (∫ r in Set.Ioi t, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (f r))) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hst]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_oc_bwd hf_oi_t
  have hcomm_fwd : Φ t s (∫ r in Set.Iic s, Φ s r (P r (f r))) =
      ∫ r in Set.Iic s, Φ t r (P r (f r)) := by
    rw [← (Φ t s).integral_comp_comm hf_ic_s]; exact setIntegral_congr_fun measurableSet_Iic
      fun r _ ↦ (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm
  have hcomm_bwd : Φ t s (∫ r in Set.Ioi s, Φ s r ((ContinuousLinearMap.id ℝ X - P r) (f r))) =
      ∫ r in Set.Ioi s, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (f r)) := by
    rw [← (Φ t s).integral_comp_comm hf_oi_s]; exact setIntegral_congr_fun measurableSet_Ioi
      fun r _ ↦ (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm
  have hinterv : (∫ r in s..t, Φ t r (f r)) = (∫ r in Set.Ioc s t, Φ t r (P r (f r))) +
      (∫ r in Set.Ioc s t, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (f r))) := by
    rw [intervalIntegral.integral_of_le hst, ← integral_add hf_oc_fwd hf_oc_bwd]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
      rw [← map_add]; congr 1; simp only [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
  rw [map_sub, hcomm_fwd, hcomm_bwd, hIic_split, hIoi_split, hinterv]; abel

private lemma continuousOn_clm_apply_of_bounded {S : Set ℝ} {A : ℝ → X →L[ℝ] X} {δ : ℝ}
    (hAc : ∀ v : X, ContinuousOn (fun t ↦ A t v) S) (hAn : ∀ t ∈ S, ‖A t‖ ≤ δ)
    {y : ℝ → X} (hy : ContinuousOn y S) : ContinuousOn (fun t ↦ A t (y t)) S := by
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  let M : ℝ := max δ 0 + 1; have hM : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hy₁⟩ := Metric.continuousOn_iff.mp hy t₀ ht₀ (ε / (2 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, hA₂⟩ := Metric.continuousOn_iff.mp (hAc (y t₀)) t₀ ht₀ (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have h1 : ‖A t (y t - y t₀)‖ < ε / 2 := by
    have hd := hy₁ t ht (lt_of_lt_of_le hdist (min_le_left _ _)); rw [dist_eq_norm] at hd
    calc ‖A t (y t - y t₀)‖ ≤ ‖A t‖ * ‖y t - y t₀‖ := (A t).le_opNorm _
      _ ≤ M * ‖y t - y t₀‖ := mul_le_mul_of_nonneg_right
          ((hAn t ht).trans ((le_max_left δ 0).trans (by linarith))) (norm_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hd hM
      _ = ε / 2 := by field_simp
  have h2 : ‖A t (y t₀) - A t₀ (y t₀)‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hA₂ t ht (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [dist_eq_norm, show A t (y t) - A t₀ (y t₀) =
      A t (y t - y t₀) + (A t (y t₀) - A t₀ (y t₀)) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma bddAbove_evol_norm_Icc [CompleteSpace X] {Φ : ℝ → ℝ → X →L[ℝ] X}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ) (a b c : ℝ) :
    ∃ M_c : ℝ, 0 ≤ M_c ∧ ∀ t ∈ Set.Icc a b, ‖Φ t c‖ ≤ M_c := by
  have hb : ∃ M : ℝ, ∀ t : Set.Icc a b, ‖Φ t.1 c‖ ≤ M := banach_steinhaus fun v ↦ by
    have hcont : Continuous (fun t : ℝ ↦ Φ t c v) := by
      rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
      exact hΦ.continuousOn_apply (by simp) v
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hcont.norm.continuousOn (s := Set.Icc a b))
    exact ⟨M, fun t ↦ hM ⟨t.1, t.2, rfl⟩⟩
  obtain ⟨M, hM⟩ :=
    hb; exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht⟩).trans (le_max_left _ _)⟩

/-- Uniform operator-norm bound on `[a, b] × [a, b]` for a two-sided evolution family `Φ`
on a Banach space admitting a continuous-time exponential dichotomy. -/
theorem exists_bound_twoSidedEvol_Icc [CompleteSpace X] {Φ : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc a b, ∀ r ∈ Set.Icc a b, ‖Φ t r‖ ≤ M := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  obtain ⟨Mb, hMb0, hMb⟩ := bddAbove_evol_norm_Icc hΦ a b b
  obtain ⟨Ma, hMa0, hMa⟩ := bddAbove_evol_norm_Icc hΦ a b a
  refine ⟨(Mb + Ma) * K, mul_nonneg (add_nonneg hMb0 hMa0) hd.1.le, fun t ht r hr ↦ ?_⟩
  have hsplit : Φ t r = (Φ t b).comp ((Φ b r).comp (P r)) +
      (Φ t a).comp ((Φ a r).comp (ContinuousLinearMap.id ℝ X - P r)) := by
    rw [← ContinuousLinearMap.comp_assoc, ← hΦ.comp (by simp) (by simp) (by simp),
      ← ContinuousLinearMap.comp_assoc, ← hΦ.comp (by simp) (by simp) (by simp),
      ← ContinuousLinearMap.comp_add, add_sub_cancel, ContinuousLinearMap.comp_id]
  have h1 : ‖(Φ b r).comp (P r)‖ ≤ K := (hd.2.2.2.2.1 (Set.mem_univ b) (Set.mem_univ r) hr.2).trans
    (mul_le_of_le_one_right hd.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.2.1.le) (sub_nonneg.mpr hr.2))))
  have h2 : ‖(Φ a r).comp (ContinuousLinearMap.id ℝ X - P r)‖ ≤ K :=
    (hd.2.2.2.2.2 (Set.mem_univ a) (Set.mem_univ r) hr.1).trans
      (mul_le_of_le_one_right hd.1.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.2.1.le) (sub_nonneg.mpr hr.1))))
  calc ‖Φ t r‖ ≤ ‖(Φ t b).comp ((Φ b r).comp (P r))‖ +
          ‖(Φ t a).comp ((Φ a r).comp (ContinuousLinearMap.id ℝ X - P r))‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖Φ t b‖ * ‖(Φ b r).comp (P r)‖ +
        ‖Φ t a‖ * ‖(Φ a r).comp (ContinuousLinearMap.id ℝ X - P r)‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ Mb * K + Ma * K :=
        add_le_add (mul_le_mul (hMb t ht) h1 (norm_nonneg _) hMb0)
          (mul_le_mul (hMa t ht) h2 (norm_nonneg _) hMa0)
    _ = (Mb + Ma) * K := by ring

private lemma continuousOn_Icc_of_variationOfConstants [CompleteSpace X]
    {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {g : ℝ → X} (hg : Continuous g) {y : ℝ → X}
    (hy : ∀ ⦃t s : ℝ⦄, s ≤ t → y t = Φ t s (y s) + ∫ r in s..t, Φ t r (g r))
    (a b : ℝ) (hab : a ≤ b) : ContinuousOn y (Set.Icc a b) := by
  have hint_b := intervalIntegrable_fwd_piece hΦ hD hg hab
  have hint_a := intervalIntegrable_bwd_piece hΦ hD hg hab
  obtain ⟨Mb, _, hMb⟩ := bddAbove_evol_norm_Icc hΦ a b b
  obtain ⟨Ma, _, hMa⟩ := bddAbove_evol_norm_Icc hΦ a b a
  let I₁ : ℝ → X := fun t ↦ ∫ r in a..t, Φ b r (P r (g r))
  let I₂ : ℝ → X := fun t ↦ ∫ r in a..t, Φ a r ((ContinuousLinearMap.id ℝ X - P r) (g r))
  have hI₁ : ContinuousOn I₁ (Set.Icc a b) := by
    have h_icc : IntegrableOn (fun r ↦ Φ b r (P r (g r))) (uIcc a b) := by
      rw [uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_b
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval h_icc
  have hI₂ : ContinuousOn I₂ (Set.Icc a b) := by
    have h_icc : IntegrableOn (fun r ↦ Φ a r ((ContinuousLinearMap.id ℝ X -
        P r) (g r))) (uIcc a b) := by
      rw [uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_a
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval h_icc
  have hform : Set.EqOn y (fun t ↦ Φ t a (y a) + Φ t b (I₁ t) + Φ t a (I₂ t)) (Set.Icc a b) := by
    intro t ht; rw [hy ht.1]
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
    have h1 := hint_b.mono_set hsub; have h2 := hint_a.mono_set hsub
    have hcomp_ii : ∀ (c : ℝ) {f : ℝ → X}, IntervalIntegrable (fun r ↦ Φ c r (f r)) volume a t →
        IntervalIntegrable (fun r ↦ Φ t r (f r)) volume a t := fun c {f} hf ↦
      ⟨IntegrableOn.congr_fun ((Φ t c).integrable_comp hf.1)
          (fun r _ ↦ (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm) measurableSet_Ioc,
        IntegrableOn.congr_fun ((Φ t c).integrable_comp hf.2)
          (fun r _ ↦ (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm) measurableSet_Ioc⟩
    have h1' : Φ t b (I₁ t) = ∫ r in a..t, Φ t r (P r (g r)) := by
      dsimp only [I₁]; rw [← (Φ t b).intervalIntegral_comp_comm h1]
      exact intervalIntegral.integral_congr fun r _ ↦
        (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm
    have h2' : Φ t a (I₂ t) = ∫ r in a..t, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (g r)) := by
      dsimp only [I₂]; rw [← (Φ t a).intervalIntegral_comp_comm h2]
      exact intervalIntegral.integral_congr fun r _ ↦
        (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm
    dsimp only; rw [h1', h2', add_assoc,
      ← intervalIntegral.integral_add (hcomp_ii b h1) (hcomp_ii a h2)]
    congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [← map_add]; congr 1; simp only [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
  have hΦ_on : ∀ c v, ContinuousOn (fun t ↦ Φ t c v) (Set.Icc a b) := fun c v ↦
    (hΦ.continuousOn_apply (s := c) (by simp) v).mono (by simp)
  exact (((hΦ_on a (y a)).add (continuousOn_clm_apply_of_bounded (hΦ_on b) hMb hI₁)).add
    (continuousOn_clm_apply_of_bounded (hΦ_on a) hMa hI₂)).congr hform

/-- Continuity of `contGreenConvolution Φ P f`. -/
theorem contGreenConvolution_continuous [CompleteSpace X]
    {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {f : ℝ → X} (hf : Continuous f) {C : ℝ} (hfC : ∀ s : ℝ, ‖f s‖ ≤ C) :
    Continuous (contGreenConvolution Φ P f) := by
  rw [continuous_iff_continuousAt]; intro t₀
  exact (continuousOn_Icc_of_variationOfConstants hΦ hD hf
    (fun _ _ hst ↦ contGreenConvolution_variationOfConstants hΦ hD hf hfC hst)
    (t₀ - 1) (t₀ + 1) (by linarith)).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Uniqueness of bounded solutions to `y t = Φ t s (y s) + ∫ r in s..t, Φ t r (f r)` on `ℝ`. -/
theorem eq_contGreenConvolution_of_bounded [CompleteSpace X]
    {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {f : ℝ → X} (hf : Continuous f) {C : ℝ} (hfC : ∀ s : ℝ, ‖f s‖ ≤ C)
    {y : ℝ → X} (hy_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖y t‖ ≤ B)
    (hy_sol : ∀ ⦃t s : ℝ⦄, s ≤ t → y t = Φ t s (y s) + ∫ r in s..t, Φ t r (f r)) :
    y = contGreenConvolution Φ P f := by
  let z : ℝ → X := fun t ↦ y t - contGreenConvolution Φ P f t
  have hz_fwd : ∀ ⦃t s : ℝ⦄, s ≤ t → z t = Φ t s (z s) := fun t s hst ↦ by
    dsimp only [z]; rw [hy_sol hst, contGreenConvolution_variationOfConstants hΦ hD hf hfC hst,
      map_sub]; abel
  have hz_evol : ∀ t s : ℝ, z t = Φ t s (z s) := fun t s ↦ by
    rcases le_total s t with hst | hts
    · exact hz_fwd hst
    · simpa only [hΦ.comp_inv_apply (by simp) (by simp)] using (congrArg (Φ t s) (hz_fwd hts)).symm
  rcases hy_bdd with ⟨B, hB⟩; let M : ℝ := B + (2 * K / α) * C
  have hz_bdd : ∀ t : ℝ, ‖z t‖ ≤ M := fun t ↦
    (norm_sub_le _ _).trans (add_le_add (hB t) (contGreenConvolution_norm_le hΦ hD hf hfC t))
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have htend := tendsto_const_mul_exp_neg_mul (K := K) (M := M) hd.2.1; ext t
  have hPt : P t (z t) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [hz_evol t (t - R)]; change ‖((P t).comp (Φ t (t - R))) (z (t - R))‖ ≤ _
    rw [isTwoSidedEvolutionFamily_comm_proj hΦ hD t (t - R), ContinuousLinearMap.comp_apply]
    exact (((Φ t (t - R)).comp (P (t - R))).le_opNorm _).trans <|
      (mul_le_mul (hd.2.2.2.2.1 (Set.mem_univ t) (Set.mem_univ (t - R)) (by linarith))
        (hz_bdd _) (norm_nonneg _) (mul_nonneg hd.1.le (Real.exp_pos _).le)).trans_eq (by ring_nf)
  have hQt : (ContinuousLinearMap.id ℝ X - P t) (z t) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [hz_evol t (t + R)]
    change ‖((ContinuousLinearMap.id ℝ X - P t).comp (Φ t (t + R))) (z (t + R))‖ ≤ _
    rw [isTwoSidedEvolutionFamily_comm_one_sub_proj hΦ hD t (t + R), ContinuousLinearMap.comp_apply]
    exact (((Φ t (t + R)).comp (ContinuousLinearMap.id ℝ X - P (t + R))).le_opNorm _).trans <|
      (mul_le_mul (hd.2.2.2.2.2 (Set.mem_univ t) (Set.mem_univ (t + R)) (by linarith))
        (hz_bdd _) (norm_nonneg _) (mul_nonneg hd.1.le (Real.exp_pos _).le)).trans_eq (by ring_nf)
  exact sub_eq_zero.mp <| by
    calc z t = P t (z t) + (ContinuousLinearMap.id ℝ X - P t) (z t) := by
          simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
      _ = 0 := by rw [hPt, hQt, add_zero]

/-- **Perron–Massera Admissibility Theorem** on `ℝ` and `ℤ`: every bounded forcing term
admits a unique bounded solution given by the bi-sided Green convolution, together with explicit
`ℓ^∞` norms and mild variation-of-constants / recurrence formulas. -/
theorem exponentialDichotomy_boundedInhomog_uniqueSol [CompleteSpace X]
    {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    {f : ℝ → X} (hf_cont : Continuous f) {C : ℝ} (hf_bound : ∀ t : ℝ, ‖f t‖ ≤ C)
    {Φ_d : ℤ → ℤ → X →L[ℝ] X} {P_d : ℤ → X →L[ℝ] X} {K_d α_d : ℝ}
    (hΦ_d : Dynamics.IsInvertibleDiscreteZEvol Φ_d)
    (hD_d : Dynamics.HasDiscreteZMuDichotomyWith Φ_d P_d Dynamics.discreteExpZRate K_d (-α_d) α_d)
    {f_d : ℤ → X} {C_d : ℝ} (hf_d_bound : ∀ m : ℤ, ‖f_d m‖ ≤ C_d) :
    (Continuous (contGreenConvolution Φ P f) ∧
      (∀ t : ℝ, ‖contGreenConvolution Φ P f t‖ ≤ (2 * K / α) * C) ∧
      (∀ ⦃t s : ℝ⦄, s ≤ t →
        contGreenConvolution Φ P f t =
          Φ t s (contGreenConvolution Φ P f s) + ∫ r in s..t, Φ t r (f r)) ∧
      (∀ y : ℝ → X, (∃ B : ℝ, ∀ t : ℝ, ‖y t‖ ≤ B) →
        (∀ ⦃t s : ℝ⦄, s ≤ t → y t = Φ t s (y s) + ∫ r in s..t, Φ t r (f r)) →
        y = contGreenConvolution Φ P f)) ∧
    ((∀ n : ℤ, ‖discreteGreenConvolution Φ_d P_d f_d n‖ ≤
        K_d * ((1 + Real.exp (-α_d)) / (1 - Real.exp (-α_d))) * C_d) ∧
      (∀ n : ℤ, discreteGreenConvolution Φ_d P_d f_d (n + 1) =
        Φ_d (n + 1) n (discreteGreenConvolution Φ_d P_d f_d n) + f_d (n + 1)) ∧
      (∀ y_d : ℤ → X, (∃ B : ℝ, ∀ n : ℤ, ‖y_d n‖ ≤ B) →
        (∀ n : ℤ, y_d (n + 1) = Φ_d (n + 1) n (y_d n) + f_d (n + 1)) →
        y_d = discreteGreenConvolution Φ_d P_d f_d)) :=
  ⟨⟨contGreenConvolution_continuous hΦ hD hf_cont hf_bound,
    contGreenConvolution_norm_le hΦ hD hf_cont hf_bound,
    fun _ _ hst ↦ contGreenConvolution_variationOfConstants hΦ hD hf_cont hf_bound hst,
    fun _ hy_bdd hy_sol ↦ eq_contGreenConvolution_of_bounded hΦ hD hf_cont hf_bound hy_bdd hy_sol⟩,
   ⟨discreteGreenConvolution_norm_le hD_d hf_d_bound,
    discreteGreenConvolution_step hΦ_d hD_d hf_d_bound,
    fun _ hy_bdd hy_sol ↦
      eq_discreteGreenConvolution_of_bounded hΦ_d hD_d hf_d_bound hy_bdd hy_sol⟩⟩

/-- Positive witness for discrete-time exponential dichotomy and Perron–Massera admissibility on any
Banach space `X`: the scalar contraction family `Φ n m = exp (-(n - m)) • id` is invertible,
satisfies `HasUniformDiscreteExpDichotomyWith Φ (fun _ ↦ id) 1 1`, and for constant forcing
`fun _ ↦ v` its Green convolution solves the inhomogeneous recurrence with explicit `ℓ^∞` bound. -/
theorem discreteExpDichotomy_half_witness [CompleteSpace X] (v : X) :
    Dynamics.IsInvertibleDiscreteZEvol
      (fun n m : ℤ ↦ Real.exp (-((n - m : ℝ))) • ContinuousLinearMap.id ℝ X) ∧
    HasUniformDiscreteExpDichotomyWith
      (fun n m : ℤ ↦ Real.exp (-((n - m : ℝ))) • ContinuousLinearMap.id ℝ X)
      (fun _ ↦ ContinuousLinearMap.id ℝ X) 1 1 ∧
    HasUniformDiscreteExpDichotomy
      (fun n m : ℤ ↦ Real.exp (-((n - m : ℝ))) • ContinuousLinearMap.id ℝ X) ∧
    (∀ n : ℤ,
      ‖discreteGreenConvolution
          (fun k m : ℤ ↦ Real.exp (-((k - m : ℝ))) • ContinuousLinearMap.id ℝ X)
          (fun _ ↦ ContinuousLinearMap.id ℝ X) (fun _ ↦ v) n‖ ≤
        ((1 + Real.exp (-1)) / (1 - Real.exp (-1))) * ‖v‖) ∧
    (∀ n : ℤ,
      discreteGreenConvolution
          (fun k m : ℤ ↦ Real.exp (-((k - m : ℝ))) • ContinuousLinearMap.id ℝ X)
          (fun _ ↦ ContinuousLinearMap.id ℝ X) (fun _ ↦ v) (n + 1) =
        (Real.exp (-1) • ContinuousLinearMap.id ℝ X)
          (discreteGreenConvolution
            (fun k m : ℤ ↦ Real.exp (-((k - m : ℝ))) • ContinuousLinearMap.id ℝ X)
            (fun _ ↦ ContinuousLinearMap.id ℝ X) (fun _ ↦ v) n) + v) := by
  let Φ : ℤ → ℤ → X →L[ℝ] X :=
    fun n m ↦ Real.exp (-((n - m : ℝ))) • ContinuousLinearMap.id ℝ X
  have hΦ : Dynamics.IsInvertibleDiscreteZEvol Φ := by
    refine ⟨fun k ↦ ?_, fun k m n ↦ ?_⟩
    · simp [Φ]
    · ext x
      simp only [Φ, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]
      congr 2; ring
  have hD : HasUniformDiscreteExpDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ X) 1 1 := by
    refine ⟨le_rfl, zero_lt_one, fun _ ↦ ContinuousLinearMap.id_comp _,
      fun _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
      fun k n _ ↦ ?_, fun k n _ ↦ ?_⟩
    · simp only [Φ, ContinuousLinearMap.comp_id, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, neg_one_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le
    · rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
      positivity
  have hD_zMu := hasUniformDiscreteExpDichotomyWith_iff_zMu.mp hD
  refine ⟨hΦ, hD, ⟨fun _ ↦ ContinuousLinearMap.id ℝ X, 1, 1, hD⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa only [one_mul] using discreteGreenConvolution_norm_le hD_zMu (C := ‖v‖) (fun _ ↦ le_rfl) n
  · have hstep := discreteGreenConvolution_step hΦ hD_zMu (C := ‖v‖) (fun _ ↦ le_rfl) n
    simpa only [Φ, Int.cast_add, Int.cast_one, add_sub_cancel_left] using hstep

/-- Negative sharpness witness: on any nontrivial normed space `X`, the identity discrete evolution
family fails to admit a uniform two-sided discrete exponential dichotomy. -/
theorem not_discreteExpDichotomy_id [Nontrivial X] :
    ¬ HasUniformDiscreteExpDichotomy (fun _ _ : ℤ ↦ ContinuousLinearMap.id ℝ X) := by
  rintro ⟨P, K, α, hK, hα, _, hcomm, hfwd, hbwd⟩
  have hP_const : ∀ n : ℤ, P n = P 0 := fun n ↦ by
    simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using hcomm n 0
  have htend : Tendsto (fun d : ℕ ↦ K * Real.exp (-α * (d : ℝ)) * 1) atTop (𝓝 0) :=
    (tendsto_const_mul_exp_neg_mul (K := K) (M := 1) hα).comp tendsto_natCast_atTop_atTop
  have hP0_zero : P 0 = 0 := norm_le_zero_iff.mp <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun d ↦ by
      simpa only [ContinuousLinearMap.id_comp, Int.cast_natCast, Int.cast_zero, sub_zero,
        mul_one] using hfwd (d : ℤ) 0 (Int.natCast_nonneg d)
  have hid_zero : ContinuousLinearMap.id ℝ X = 0 := norm_le_zero_iff.mp <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun d ↦ by
      have h := hbwd 0 (d : ℤ) (Int.natCast_nonneg d)
      rwa [ContinuousLinearMap.id_comp, hP_const d, hP0_zero, sub_zero, Int.cast_natCast,
        Int.cast_zero, sub_zero, ← mul_one (K * Real.exp (-α * (d : ℝ)))] at h
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact hv (by simpa only [ContinuousLinearMap.id_apply, zero_apply] using
    DFunLike.congr_fun hid_zero v)

end PerronMassera

end Dynamics.PullbackDichotomySewing
