/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Exchangeability.Family
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Exchangeability.IID

/-!
# Jackknife+ and Covariate-Shifted Weighted Conformal Coverage

Finite-sample distribution-free predictive inference built on `Mathlib` and
`TauCeti.Probability.ExchangeableFamily` under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.leaveOneOutPredictor`,
  `PaperLib.ProbabilityTheory.leaveOneOutResidual`,
  `PaperLib.ProbabilityTheory.jackknifePlusSet`: leave-one-out predictors, residuals, and
  Jackknife+ prediction sets.
- `PaperLib.ProbabilityTheory.leaveTwoOutPredictor`,
  `PaperLib.ProbabilityTheory.leaveTwoOutResidual`,
  `PaperLib.ProbabilityTheory.jackknifePlusComparison`,
  `PaperLib.ProbabilityTheory.jackknifePlusStrangePoints`: leave-two-out tournament graph and
  strange-point set.
- `PaperLib.ProbabilityTheory.weightedConformalUpperPValue`,
  `PaperLib.ProbabilityTheory.weightedConformalPredictionSet`: upper-tail weighted conformal
  p-value (with `0`-denominator `= 1` guard) and covariate-shifted prediction set.

## Main results

- `PaperLib.ProbabilityTheory.card_jackknifePlusStrangePoints_le_two_mul_sub_one`,
  `PaperLib.ProbabilityTheory.card_jackknifePlusStrangePoints_le`,
  `PaperLib.ProbabilityTheory.barberCandes_jackknifePlus_oneSubTwoAlpha`,
  `PaperLib.ProbabilityTheory.barberCandes_jackknifePlus_oneSubTwoAlpha_of_measurable_train`:
  Barber--Candès--Ramdas--Tibshirani (2021) leave-two-out tournament bound and finite-sample
  `1 - 2α` coverage theorem under `TauCeti.Probability.ExchangeableFamily`.
- `PaperLib.ProbabilityTheory.weighted_upperRank_superUniform_sum_le`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_covariateShift`,
  `PaperLib.ProbabilityTheory.mem_weightedConformalPredictionSet_one_iff`,
  `PaperLib.ProbabilityTheory.tibshirani_weightedConformal_covariateShift`,
  `PaperLib.ProbabilityTheory.tibshirani_weightedConformal_productCovariateShift`:
  Tibshirani--Foygel Barber--Candès--Ramdas (2019) finite-sample coverage under likelihood-ratio
  covariate shift and unweighted split-conformal rank equivalence when `w ≡ 1`.

## References

- R. F. Barber, E. J. Candès, A. Ramdas, and R. J. Tibshirani, "Predictive inference with the
  jackknife+", *The Annals of Statistics*, 2021, `doi:10.1214/20-AOS1965`.
- R. J. Tibshirani, R. F. Barber, E. J. Candès, and A. Ramdas, "Conformal prediction under
  covariate shift", *NeurIPS*, 2019, `arXiv:1904.06019`.
- A. N. Angelopoulos and S. Bates, "Conformal prediction: A gentle introduction",
  *Foundations and Trends in Machine Learning*, 2023, `doi:10.1561/2200000101`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Finset

namespace PaperLib.ProbabilityTheory

section Helpers

private lemma card_filter_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Fin m → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun i : Fin m ↦ p (σ i)).card = (Finset.univ.filter p).card :=
  Finset.card_equiv σ fun _ ↦ by simp

private lemma multiset_map_erase_perm {m : ℕ} {β : Type*} (z : Fin m → β) (σ : Equiv.Perm (Fin m))
    (i : Fin m) :
    (Finset.univ.erase i).val.map (z ∘ σ) = (Finset.univ.erase (σ i)).val.map z := by
  have h : (Finset.univ.erase i).map σ.toEmbedding = Finset.univ.erase (σ i) := by ext k; simp
  rw [← Multiset.map_map]
  change Multiset.map z ((Finset.univ.erase i).val.map σ.toEmbedding) = _
  rw [← Finset.map_val, h]

private lemma probReal_le_of_mul_succ_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {E : Set Ω} {f : Ω → ℝ}
    (hid : ((n : ℝ) + 1) * P.real E = ∫ ω, f ω ∂P) (hint : Integrable f P) {c : ℝ}
    (hbound : ∀ᵐ ω ∂P, f ω ≤ c * ((n : ℝ) + 1)) : P.real E ≤ c := by
  have h := (integral_mono_ae hint (integrable_const _) hbound).trans_eq
    (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  rw [← hid, mul_comm ((n : ℝ) + 1)] at h
  exact le_of_mul_le_mul_right h (by positivity)

private lemma mul_succ_swap_eq_integral_card {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {V : Ω → Fin (n + 1) → β}
    (hV : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ V ω i))
    (hV_meas : AEMeasurable V P) {E : Set (Fin (n + 1) → β)} (hE : MeasurableSet E)
    {p : (Fin (n + 1) → β) → Fin (n + 1) → Prop} [∀ v, DecidablePred (p v)]
    (hp_iff : ∀ v j, (fun m ↦ v (Equiv.swap j (Fin.last n) m)) ∈ E ↔ p v j) :
    ((n : ℝ) + 1) * P.real {ω | V ω ∈ E} =
      ∫ ω, ((Finset.univ.filter fun j : Fin (n + 1) ↦ p (hV_meas.mk V ω) j).card : ℝ) ∂P ∧
    Integrable (fun ω ↦ ((Finset.univ.filter fun j : Fin (n + 1) ↦
      p (hV_meas.mk V ω) j).card : ℝ)) P := by
  let A (j : Fin (n + 1)) := {ω' | (fun m ↦ hV_meas.mk V ω' (Equiv.swap j (Fin.last n) m)) ∈ E}
  have hA (j : Fin (n + 1)) : MeasurableSet (A j) :=
    hE.preimage ((Measurable.of_eval fun m ↦
      measurable_pi_apply (Equiv.swap j (Fin.last n) m)).comp hV_meas.measurable_mk)
  have hfun : (fun ω ↦ ((Finset.univ.filter fun j : Fin (n + 1) ↦
      p (hV_meas.mk V ω) j).card : ℝ)) =
      fun ω ↦ ∑ j : Fin (n + 1), (A j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : p (hV_meas.mk V ω) j <;> simp [A, hj, hp_iff]
  have hint (j : Fin (n + 1)) := (integrable_const (1 : ℝ) (μ := P)).indicator (hA j)
  refine ⟨?_, by rw [hfun]; exact integrable_finsetSum _ fun j _ ↦ hint j⟩
  have hcoord (i : Fin (n + 1)) : AEMeasurable (fun ω ↦ V ω i) P :=
    (measurable_pi_apply i).comp_aemeasurable hV_meas
  have hterm (j : Fin (n + 1)) :
      P.real {ω | V ω ∈ E} = ∫ ω, (A j).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have hmap : P.map (fun ω m ↦ V ω (Equiv.swap j (Fin.last n) m)) = P.map V :=
      hV.map_eq_of_injective hcoord (Equiv.swap j (Fin.last n)).injective Function.injective_id
    have hperm_meas : AEMeasurable (fun ω m ↦ V ω (Equiv.swap j (Fin.last n) m)) P :=
      AEMeasurable.of_eval fun m ↦ hcoord (Equiv.swap j (Fin.last n) m)
    have hpre : P.real {ω | (fun m ↦ V ω (Equiv.swap j (Fin.last n) m)) ∈ E} =
        P.real {ω | V ω ∈ E} :=
      congrArg ENNReal.toReal ((Measure.map_apply_of_aemeasurable hperm_meas hE).symm.trans
        ((congrArg (fun m : Measure (Fin (n + 1) → β) ↦ m E) hmap).trans
          (Measure.map_apply_of_aemeasurable hV_meas hE)))
    have hae : ({ω' | (fun m ↦ V ω' (Equiv.swap j (Fin.last n) m)) ∈ E} : Set Ω) =ᵐ[P] A j := by
      filter_upwards [hV_meas.ae_eq_mk] with ω hω
      simp [A, hω]
    rw [← hpre, measureReal_congr hae, ← integral_indicator_one (hA j)]
    rfl
  rw [hfun, integral_finsetSum _ fun j _ ↦ hint j, ← Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma exchangeableFamily_comp_eval_pi {ι α β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    TauCeti.Probability.ExchangeableFamily (Measure.pi fun _ : ι ↦ μ) (fun i ω ↦ f (ω i)) := by
  let P := Measure.pi fun _ : ι ↦ μ
  have hind : iIndepFun (fun i (ω : ι → α) ↦ f (ω i)) P :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ f) (fun _ ↦ hf)
  let p : ProbabilityMeasure β := ⟨μ.map f, inferInstance⟩
  have hlaw (i : ι) : P.map (fun ω ↦ f (ω i)) = (p : Measure β) := by
    change P.map (f ∘ fun ω : ι → α ↦ ω i) = μ.map f
    rw [← Measure.map_map hf (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : ι ↦ μ) i).map_eq]
  exact (TauCeti.Probability.MixedIIDWith.of_iIndepFun_map_eq hind
    (fun i ↦ hf.comp_aemeasurable (measurable_pi_apply i).aemeasurable) hlaw).exchangeableFamily

end Helpers

/-! ### Section 1: Jackknife+ Prediction Sets and the `1 - 2α` Tournament Theorem -/

section JackknifePlus

section Basic

variable {𝒳 : Type*} {n : ℕ} (μHat : Multiset (𝒳 × ℝ) → 𝒳 → ℝ)

/-- Leave-one-out predictor trained on `cal : Fin n → 𝒳 × ℝ` with observation `i` removed. -/
def leaveOneOutPredictor (cal : Fin n → 𝒳 × ℝ) (i : Fin n) (x : 𝒳) : ℝ :=
  μHat ((Finset.univ.erase i).val.map cal) x

/-- Evaluation formula for `PaperLib.ProbabilityTheory.leaveOneOutPredictor`. -/
theorem leaveOneOutPredictor_apply (cal : Fin n → 𝒳 × ℝ) (i : Fin n) (x : 𝒳) :
    leaveOneOutPredictor μHat cal i x = μHat ((Finset.univ.erase i).val.map cal) x := by
  rfl

/-- Permuting the calibration sample equivariantly re-indexes `leaveOneOutPredictor`. -/
theorem leaveOneOutPredictor_comp_perm (cal : Fin n → 𝒳 × ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (x : 𝒳) :
    leaveOneOutPredictor μHat (cal ∘ σ) i x = leaveOneOutPredictor μHat cal (σ i) x := by
  simp only [leaveOneOutPredictor_apply, multiset_map_erase_perm]

/-- Leave-one-out residual `|(cal i).2 - leaveOneOutPredictor μHat cal i (cal i).1|`. -/
noncomputable def leaveOneOutResidual (cal : Fin n → 𝒳 × ℝ) (i : Fin n) : ℝ :=
  |(cal i).2 - leaveOneOutPredictor μHat cal i (cal i).1|

/-- Evaluation formula for `PaperLib.ProbabilityTheory.leaveOneOutResidual`. -/
theorem leaveOneOutResidual_apply (cal : Fin n → 𝒳 × ℝ) (i : Fin n) :
    leaveOneOutResidual μHat cal i = |(cal i).2 - leaveOneOutPredictor μHat cal i (cal i).1| := by
  rfl

/-- Permuting the calibration sample equivariantly re-indexes `leaveOneOutResidual`. -/
theorem leaveOneOutResidual_comp_perm (cal : Fin n → 𝒳 × ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    leaveOneOutResidual μHat (cal ∘ σ) i = leaveOneOutResidual μHat cal (σ i) := by
  simp only [leaveOneOutResidual_apply, Function.comp_apply, leaveOneOutPredictor_comp_perm]

/-- The **Jackknife+ prediction set** at test feature `x : 𝒳` and miscoverage level `α : ℝ`. -/
noncomputable def jackknifePlusSet (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (α : ℝ) : Set ℝ :=
  {y : ℝ |
    ((Finset.univ.filter fun i : Fin n ↦
      leaveOneOutPredictor μHat cal i x + leaveOneOutResidual μHat cal i < y).card : ℝ) <
      (1 - α) * ((n : ℝ) + 1) ∧
    ((Finset.univ.filter fun i : Fin n ↦
      y < leaveOneOutPredictor μHat cal i x - leaveOneOutResidual μHat cal i).card : ℝ) <
      (1 - α) * ((n : ℝ) + 1)}

/-- Membership characterization for `PaperLib.ProbabilityTheory.jackknifePlusSet`. -/
theorem mem_jackknifePlusSet_iff (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (α y : ℝ) :
    y ∈ jackknifePlusSet μHat cal x α ↔
      ((Finset.univ.filter fun i : Fin n ↦ leaveOneOutPredictor μHat cal i x +
        leaveOneOutResidual μHat cal i < y).card : ℝ) < (1 - α) * ((n : ℝ) + 1) ∧
      ((Finset.univ.filter fun i : Fin n ↦ y < leaveOneOutPredictor μHat cal i x -
        leaveOneOutResidual μHat cal i).card : ℝ) < (1 - α) * ((n : ℝ) + 1) := by
  exact Iff.rfl

/-- `jackknifePlusSet` is antitone in the miscoverage level `α`. -/
theorem jackknifePlusSet_antitone (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    jackknifePlusSet μHat cal x α₂ ⊆ jackknifePlusSet μHat cal x α₁ := fun _ hy ↦ by
  rw [mem_jackknifePlusSet_iff] at hy ⊢
  have hle : (1 - α₂) * ((n : ℝ) + 1) ≤ (1 - α₁) * ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hα 1) (by positivity)
  exact ⟨hy.1.trans_le hle, hy.2.trans_le hle⟩

/-- When `1 ≤ α`, `jackknifePlusSet` is empty. -/
@[simp]
theorem jackknifePlusSet_of_one_le (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ} (hα : 1 ≤ α) :
    jackknifePlusSet μHat cal x α = ∅ := by
  ext y
  rw [mem_jackknifePlusSet_iff]
  have hle : (1 - α) * ((n : ℝ) + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) (by positivity)
  simp only [mem_empty_iff_false, iff_false, not_and]
  intro hlt
  exact absurd (lt_of_le_of_lt (Nat.cast_nonneg _) (hlt.trans_le hle)) (lt_irrefl 0)

/-- When `α < 1 / (n + 1)`, `jackknifePlusSet` equals `Set.univ`. -/
theorem jackknifePlusSet_of_lt_inv_succ (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hα : α < 1 / ((n : ℝ) + 1)) :
    jackknifePlusSet μHat cal x α = Set.univ := by
  ext y
  rw [mem_jackknifePlusSet_iff]
  have h' : α * ((n : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hα
  have hr : (n : ℝ) < (1 - α) * ((n : ℝ) + 1) := by linarith
  have hcard (p : Fin n → Prop) [DecidablePred p] :
      ((Finset.univ.filter p).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(hcard _).trans_lt hr, (hcard _).trans_lt hr⟩⟩

/-- Every `jackknifePlusSet` is order-connected (an interval of `ℝ`). -/
theorem ordConnected_jackknifePlusSet (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (α : ℝ) :
    (jackknifePlusSet μHat cal x α).OrdConnected := by
  rw [Set.ordConnected_iff]
  intro y₁ hy₁ y₂ hy₂ _ y hy
  rw [mem_jackknifePlusSet_iff] at hy₁ hy₂ ⊢
  refine ⟨(Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)).trans_lt hy₂.1,
    (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)).trans_lt hy₁.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans_le hy.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hy.1.trans_lt hi

/-- Permuting the calibration sample leaves `jackknifePlusSet` invariant. -/
@[simp]
theorem jackknifePlusSet_comp_perm (cal : Fin n → 𝒳 × ℝ) (σ : Equiv.Perm (Fin n)) (x : 𝒳)
    (α : ℝ) :
    jackknifePlusSet μHat (cal ∘ σ) x α = jackknifePlusSet μHat cal x α := by
  ext y
  simp only [mem_jackknifePlusSet_iff, leaveOneOutPredictor_comp_perm,
    leaveOneOutResidual_comp_perm]
  rw [card_filter_perm σ fun i : Fin n ↦
      leaveOneOutPredictor μHat cal i x + leaveOneOutResidual μHat cal i < y,
    card_filter_perm σ fun i : Fin n ↦
      y < leaveOneOutPredictor μHat cal i x - leaveOneOutResidual μHat cal i]

/-- Leave-two-out predictor trained on `z : Fin (n + 1) → 𝒳 × ℝ` with `i` and `j` removed. -/
def leaveTwoOutPredictor (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) (x : 𝒳) : ℝ :=
  μHat (((Finset.univ.erase i).erase j).val.map z) x

/-- Evaluation formula for `PaperLib.ProbabilityTheory.leaveTwoOutPredictor`. -/
theorem leaveTwoOutPredictor_apply (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) (x : 𝒳) :
    leaveTwoOutPredictor μHat z i j x = μHat (((Finset.univ.erase i).erase j).val.map z) x := by
  rfl

/-- Symmetry of `leaveTwoOutPredictor` in its two deleted indices. -/
theorem leaveTwoOutPredictor_symm (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) (x : 𝒳) :
    leaveTwoOutPredictor μHat z i j x = leaveTwoOutPredictor μHat z j i x := by
  simp only [leaveTwoOutPredictor_apply, Finset.erase_right_comm]

/-- Permutation equivariance of `leaveTwoOutPredictor`. -/
theorem leaveTwoOutPredictor_comp_perm (z : Fin (n + 1) → 𝒳 × ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) (x : 𝒳) :
    leaveTwoOutPredictor μHat (z ∘ σ) i j x = leaveTwoOutPredictor μHat z (σ i) (σ j) x := by
  simp only [leaveTwoOutPredictor_apply]
  rw [← Multiset.map_map]
  change μHat ((((Finset.univ.erase i).erase j).val.map σ.toEmbedding).map z) x = _
  rw [← Finset.map_val, show ((Finset.univ.erase i).erase j).map σ.toEmbedding =
    (Finset.univ.erase (σ i)).erase (σ j) by ext k; simp [and_comm]]

private lemma leaveOneOutPredictor_succAbove_eq_leaveTwoOutPredictor (z : Fin (n + 1) → 𝒳 × ℝ)
    (j : Fin (n + 1)) (i : Fin n) (x : 𝒳) :
    leaveOneOutPredictor μHat (z ∘ j.succAbove) i x =
      leaveTwoOutPredictor μHat z (j.succAbove i) j x := by
  simp only [leaveOneOutPredictor_apply, leaveTwoOutPredictor_apply]
  rw [← Multiset.map_map]
  change μHat (((Finset.univ.erase i).val.map j.succAboveEmb).map z) x = _
  rw [← Finset.map_val, show (Finset.univ.erase i).map j.succAboveEmb =
      (Finset.univ.erase (j.succAbove i)).erase j by
    ext m
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Fin.coe_succAboveEmb]
    exact ⟨fun ⟨k, hki, hkm⟩ ↦ hkm ▸ ⟨Fin.succAbove_ne j k,
        fun h ↦ hki (Fin.succAbove_right_injective h)⟩,
      fun ⟨hmj, hmi⟩ ↦ by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmj
        exact ⟨k, fun h ↦ hmi (congrArg j.succAbove h), rfl⟩⟩]

/-- Leave-two-out residual of observation `i` when `{i, j}` are held out from `z`. -/
noncomputable def leaveTwoOutResidual (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) : ℝ :=
  |(z i).2 - leaveTwoOutPredictor μHat z i j (z i).1|

/-- Evaluation formula for `PaperLib.ProbabilityTheory.leaveTwoOutResidual`. -/
theorem leaveTwoOutResidual_apply (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) :
    leaveTwoOutResidual μHat z i j = |(z i).2 - leaveTwoOutPredictor μHat z i j (z i).1| := by
  rfl

/-- Permutation equivariance of `leaveTwoOutResidual`. -/
theorem leaveTwoOutResidual_comp_perm (z : Fin (n + 1) → 𝒳 × ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    leaveTwoOutResidual μHat (z ∘ σ) i j = leaveTwoOutResidual μHat z (σ i) (σ j) := by
  simp only [leaveTwoOutResidual_apply, Function.comp_apply, leaveTwoOutPredictor_comp_perm]

/-- The leave-two-out tournament comparison predicate: `i` beats `j` iff `R_{j,i} < R_{i,j}`. -/
def jackknifePlusComparison (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) : Prop :=
  leaveTwoOutResidual μHat z j i < leaveTwoOutResidual μHat z i j

/-- Characterization of `PaperLib.ProbabilityTheory.jackknifePlusComparison`. -/
theorem jackknifePlusComparison_iff (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) :
    jackknifePlusComparison μHat z i j ↔
      leaveTwoOutResidual μHat z j i < leaveTwoOutResidual μHat z i j := by
  exact Iff.rfl

/-- `jackknifePlusComparison` is irreflexive and asymmetric. -/
theorem jackknifePlusComparison_asymm (z : Fin (n + 1) → 𝒳 × ℝ) (i j : Fin (n + 1)) :
    ¬ (jackknifePlusComparison μHat z i j ∧ jackknifePlusComparison μHat z j i) :=
  fun ⟨h1, h2⟩ ↦ lt_asymm h1 h2

/-- Permutation equivariance of `jackknifePlusComparison`. -/
theorem jackknifePlusComparison_comp_perm (z : Fin (n + 1) → 𝒳 × ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    jackknifePlusComparison μHat (z ∘ σ) i j ↔ jackknifePlusComparison μHat z (σ i) (σ j) := by
  simp only [jackknifePlusComparison_iff, leaveTwoOutResidual_comp_perm]

/-- Strange points of `z` at level `α`: indices `j` with `(z j).2 ∉ jackknifePlusSet ...`. -/
noncomputable def jackknifePlusStrangePoints (z : Fin (n + 1) → 𝒳 × ℝ) (α : ℝ) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun j : Fin (n + 1) ↦
    (z j).2 ∉ jackknifePlusSet μHat (z ∘ j.succAbove) (z j).1 α

/-- Membership characterization for `PaperLib.ProbabilityTheory.jackknifePlusStrangePoints`. -/
@[simp, grind =]
theorem mem_jackknifePlusStrangePoints_iff (z : Fin (n + 1) → 𝒳 × ℝ) (α : ℝ)
    (j : Fin (n + 1)) :
    j ∈ jackknifePlusStrangePoints μHat z α ↔
      (z j).2 ∉ jackknifePlusSet μHat (z ∘ j.succAbove) (z j).1 α := by
  classical
  simp [jackknifePlusStrangePoints]

/-- Permutation equivariance of membership in `jackknifePlusStrangePoints`. -/
theorem mem_jackknifePlusStrangePoints_comp_perm (z : Fin (n + 1) → 𝒳 × ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (α : ℝ) (j : Fin (n + 1)) :
    j ∈ jackknifePlusStrangePoints μHat (z ∘ σ) α ↔
      σ j ∈ jackknifePlusStrangePoints μHat z α := by
  have hmem (k : Fin n) : σ (j.succAbove k) ≠ σ j := fun h ↦ Fin.succAbove_ne j k (σ.injective h)
  let f : Fin n → Fin n := fun k ↦ (Fin.exists_succAbove_eq (hmem k)).choose
  have hf (k : Fin n) : (σ j).succAbove (f k) = σ (j.succAbove k) :=
    (Fin.exists_succAbove_eq (hmem k)).choose_spec
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp
    fun _ _ heq ↦ Fin.succAbove_right_injective (σ.injective (by rw [← hf, ← hf, heq])))
  have hcal : (z ∘ σ) ∘ j.succAbove = (z ∘ (σ j).succAbove) ∘ τ :=
    funext fun k ↦ congrArg z (hf k).symm
  simp only [mem_jackknifePlusStrangePoints_iff, Function.comp_apply, hcal,
    jackknifePlusSet_comp_perm]

/-- **Out-degree lower bound for strange points in the tournament graph.** -/
theorem card_jackknifePlusComparison_ge_of_mem_strangePoints (z : Fin (n + 1) → 𝒳 × ℝ) {α : ℝ}
    {j : Fin (n + 1)} [DecidablePred (jackknifePlusComparison μHat z j)]
    (hj : j ∈ jackknifePlusStrangePoints μHat z α) :
    (1 - α) * ((n : ℝ) + 1) ≤
      ((Finset.univ.filter fun m : Fin (n + 1) ↦ jackknifePlusComparison μHat z j m).card : ℝ) := by
  rw [mem_jackknifePlusStrangePoints_iff, mem_jackknifePlusSet_iff, not_and_or, not_lt,
    not_lt] at hj
  have hstep {p : Fin n → Prop} [DecidablePred p]
      (hp : ∀ i, p i → jackknifePlusComparison μHat z j (j.succAbove i)) :
      ((Finset.univ.filter p).card : ℝ) ≤ ((Finset.univ.filter fun m : Fin (n + 1) ↦
        jackknifePlusComparison μHat z j m).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn j.succAbove
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i (Finset.mem_filter.mp hi).2⟩)
      fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
  rcases hj with h | h <;> refine h.trans (hstep fun i hi ↦ ?_)
  all_goals
    simp only [leaveOneOutPredictor_succAbove_eq_leaveTwoOutPredictor, leaveOneOutResidual_apply,
      Function.comp_apply] at hi
    rw [leaveTwoOutPredictor_symm] at hi
    rw [jackknifePlusComparison_iff, leaveTwoOutResidual_apply, leaveTwoOutResidual_apply]
    exact lt_abs.mpr (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith))

/-- **Sharp tournament double-counting bound for nonempty strange points.** -/
theorem card_jackknifePlusStrangePoints_le_two_mul_sub_one (z : Fin (n + 1) → 𝒳 × ℝ) (α : ℝ)
    (hne : (jackknifePlusStrangePoints μHat z α).Nonempty) :
    ((jackknifePlusStrangePoints μHat z α).card : ℝ) ≤ 2 * α * ((n : ℝ) + 1) - 1 := by
  classical
  let S := jackknifePlusStrangePoints μHat z α
  let A := jackknifePlusComparison μHat z
  have hsum_ge : (S.card : ℝ) * ((1 - α) * ((n : ℝ) + 1)) ≤
      ∑ j ∈ S, ((Finset.univ.filter fun m : Fin (n + 1) ↦ A j m).card : ℝ) :=
    (by simp [nsmul_eq_mul] : _ = ∑ _ ∈ S, (1 - α) * ((n : ℝ) + 1)).trans_le
      (Finset.sum_le_sum fun j hj ↦ card_jackknifePlusComparison_ge_of_mem_strangePoints μHat z hj)
  have hsplit (j : Fin (n + 1)) : (Finset.univ.filter fun m : Fin (n + 1) ↦ A j m).card =
      (S.filter fun m ↦ A j m).card + (Sᶜ.filter fun m ↦ A j m).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext m; simp [Finset.mem_union, Finset.mem_filter]; tauto
  have htwo_inner : 2 * ∑ j ∈ S, (S.filter fun m ↦ A j m).card ≤ S.card * (S.card - 1) := by
    calc 2 * ∑ j ∈ S, (S.filter fun m ↦ A j m).card
        = ∑ j ∈ S, ∑ m ∈ S, ((if A j m then 1 else 0) + (if A m j then 1 else 0)) := by
          simp_rw [Finset.card_filter]; rw [two_mul]; conv_lhs => rhs; rw [Finset.sum_comm]
          simp_rw [← Finset.sum_add_distrib]
      _ ≤ ∑ j ∈ S, ∑ m ∈ S, (if j = m then 0 else 1) := Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun m _ ↦ by
            by_cases hjm : j = m
            · subst hjm; simp [A, jackknifePlusComparison_iff]
            · simp only [hjm, ↓reduceIte]; by_cases h1 : A j m
              · have h2 : ¬ A m j := fun h2 ↦ jackknifePlusComparison_asymm μHat z j m ⟨h1, h2⟩
                simp [h1, h2]
              · by_cases h2 : A m j <;> simp [h1, h2]
      _ = S.card * (S.card - 1) := by
          rw [← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.add_sum_erase S _ hj, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add,
            Finset.sum_congr rfl fun m hm ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hm).1,
            Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj]
  have hout : ∑ j ∈ S, (Sᶜ.filter fun m ↦ A j m).card ≤ S.card * (n + 1 - S.card) :=
    (Finset.sum_le_sum fun j _ ↦ Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin])
  have hS_pos : 1 ≤ S.card := hne.card_pos
  have hS_le : S.card ≤ n + 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  have hnat : 2 * ∑ j ∈ S, (Finset.univ.filter fun m : Fin (n + 1) ↦ A j m).card ≤
      S.card * (S.card - 1) + 2 * (S.card * (n + 1 - S.card)) := by
    simp_rw [hsplit, Finset.sum_add_distrib]; omega
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast [hS_pos, hS_le] at hreal
  linarith [le_of_mul_le_mul_left (by linarith : (S.card : ℝ) * (2 * ((1 - α) * ((n : ℝ) + 1))) ≤
    (S.card : ℝ) * (2 * ((n : ℝ) + 1) - ((S.card : ℝ) + 1))) (Nat.cast_pos.mpr hne.card_pos)]

/-- **Deterministic Jackknife+ tournament bound.** For any `α ≥ 0`, `|S| ≤ 2α(n + 1)`. -/
theorem card_jackknifePlusStrangePoints_le (z : Fin (n + 1) → 𝒳 × ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((jackknifePlusStrangePoints μHat z α).card : ℝ) ≤ 2 * α * ((n : ℝ) + 1) := by
  rcases (jackknifePlusStrangePoints μHat z α).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  linarith [card_jackknifePlusStrangePoints_le_two_mul_sub_one μHat z α hne]

end Basic

/-- **Barber--Candès--Ramdas--Tibshirani (2021) Jackknife+ Theorem.** -/
theorem barberCandes_jackknifePlus_oneSubTwoAlpha {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
    (hZ : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ Z ω i))
    (hZ_meas : AEMeasurable Z P) (μHat : Multiset (𝒳 × ℝ) → 𝒳 → ℝ)
    (hμ_meas : ∀ i j : Fin (n + 1), i ≠ j →
      Measurable (fun z : Fin (n + 1) → 𝒳 × ℝ ↦ leaveTwoOutPredictor μHat z i j (z j).1))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - 2 * α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈
      jackknifePlusSet μHat (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} := by
  classical
  let E : Set (Fin (n + 1) → 𝒳 × ℝ) := {z | Fin.last n ∈ jackknifePlusStrangePoints μHat z α}
  have hE : MeasurableSet E := by
    let pL (i : Fin n) (z : Fin (n + 1) → 𝒳 × ℝ) :=
      leaveTwoOutPredictor μHat z i.castSucc (Fin.last n) (z (Fin.last n)).1
    let rL (i : Fin n) (z : Fin (n + 1) → 𝒳 × ℝ) :=
      |(z i.castSucc).2 - leaveTwoOutPredictor μHat z i.castSucc (Fin.last n) (z i.castSucc).1|
    have hp (i : Fin n) : Measurable (pL i) :=
      hμ_meas i.castSucc (Fin.last n) (Fin.castSucc_ne_last i)
    have hr (i : Fin n) : Measurable (rL i) := continuous_abs.measurable.comp
      ((measurable_snd.comp (measurable_pi_apply i.castSucc)).sub (by
        simpa only [leaveTwoOutPredictor_symm] using
          hμ_meas (Fin.last n) i.castSucc (Fin.castSucc_ne_last i).symm))
    have hcm {A B : Fin n → (Fin (n + 1) → 𝒳 × ℝ) → ℝ} (hA : ∀ i, Measurable (A i))
        (hB : ∀ i, Measurable (B i)) : Measurable (fun z : Fin (n + 1) → 𝒳 × ℝ ↦
          ((Finset.univ.filter fun i : Fin n ↦ A i z < B i z).card : ℝ)) :=
      measurable_from_top.comp (by
        rw [show (fun z ↦ (Finset.univ.filter fun i : Fin n ↦ A i z < B i z).card) = fun z ↦
          ∑ i : Fin n, if A i z < B i z then (1 : ℕ) else 0 from funext fun _ ↦
            Finset.card_filter ..]
        exact Finset.measurable_sum _ fun i _ ↦
          Measurable.ite (measurableSet_lt (hA i) (hB i)) measurable_const measurable_const)
    rw [show E = ({z | ((Finset.univ.filter fun i : Fin n ↦
          pL i z + rL i z < (z (Fin.last n)).2).card : ℝ) < (1 - α) * ((n : ℝ) + 1)} ∩
        {z | ((Finset.univ.filter fun i : Fin n ↦
          (z (Fin.last n)).2 < pL i z - rL i z).card : ℝ) < (1 - α) * ((n : ℝ) + 1)})ᶜ from
      Set.ext fun z ↦ by
        simp only [E, mem_ofPred_eq, mem_jackknifePlusStrangePoints_iff, mem_jackknifePlusSet_iff,
          mem_compl_iff, mem_inter_iff, leaveOneOutPredictor_succAbove_eq_leaveTwoOutPredictor,
          leaveOneOutResidual_apply, Function.comp_apply, Fin.succAbove_last_apply]
        rfl]
    exact (MeasurableSet.inter
      (measurableSet_lt (hcm (fun i ↦ (hp i).add (hr i))
        (fun _ ↦ measurable_snd.comp (measurable_pi_apply (Fin.last n)))) measurable_const)
      (measurableSet_lt (hcm (fun _ ↦ measurable_snd.comp (measurable_pi_apply (Fin.last n)))
        (fun i ↦ (hp i).sub (hr i))) measurable_const)).compl
  obtain ⟨hid, hint⟩ := mul_succ_swap_eq_integral_card hZ hZ_meas hE
    (p := fun z j ↦ j ∈ jackknifePlusStrangePoints μHat z α) fun z j ↦ by
      simp only [mem_ofPred_eq, E]
      change Fin.last n ∈ jackknifePlusStrangePoints μHat (z ∘ Equiv.swap j (Fin.last n)) α ↔ _
      rw [mem_jackknifePlusStrangePoints_comp_perm, Equiv.swap_apply_right]
  have hbad : P.real {ω | Z ω ∈ E} ≤ 2 * α := probReal_le_of_mul_succ_eq_integral hid hint
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact card_jackknifePlusStrangePoints_le μHat (hZ_meas.mk Z ω) hα.1)
  have hcov : {ω | (Z ω (Fin.last n)).2 ∈ jackknifePlusSet μHat
      (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} = {ω | Z ω ∈ E}ᶜ :=
    Set.ext fun ω ↦ by
      simp only [E, mem_ofPred_eq, mem_compl_iff, mem_jackknifePlusStrangePoints_iff, not_not]
      rw [show Z ω ∘ (Fin.last n).succAbove = fun i : Fin n ↦ Z ω i.castSucc from
        funext fun i ↦ congrArg (Z ω) (Fin.succAbove_last_apply i)]
  have hae : ({ω | Z ω ∈ E} : Set Ω) =ᵐ[P] {ω | hZ_meas.mk Z ω ∈ E} := by
    filter_upwards [hZ_meas.ae_eq_mk] with ω hω
    simp [hω]
  rw [hcov, measureReal_congr hae.compl]
  change 1 - 2 * α ≤ P.real (hZ_meas.mk Z ⁻¹' E)ᶜ
  rw [probReal_compl_eq_one_sub (hE.preimage hZ_meas.measurable_mk)]
  have : P.real (hZ_meas.mk Z ⁻¹' E) = P.real {ω | Z ω ∈ E} := (measureReal_congr hae).symm
  linarith

/-- Jackknife+ `1 - 2α` coverage assuming training-set measurability on
`(Fin (n - 1) → 𝒳 × ℝ) × 𝒳`. -/
theorem barberCandes_jackknifePlus_oneSubTwoAlpha_of_measurable_train {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
    (hZ : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ Z ω i))
    (hZ_meas : AEMeasurable Z P) (μHat : Multiset (𝒳 × ℝ) → 𝒳 → ℝ)
    (hμ_train : Measurable (fun p : (Fin (n - 1) → 𝒳 × ℝ) × 𝒳 ↦ μHat (Finset.univ.val.map p.1) p.2))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - 2 * α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈
      jackknifePlusSet μHat (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} := by
  refine barberCandes_jackknifePlus_oneSubTwoAlpha hZ hZ_meas μHat ?_ hα
  intro i j hij
  rcases n with _ | m
  · exact absurd (Fin.ext (by omega)) hij
  · let S := (Finset.univ.erase i).erase j
    have hcard : S.card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      omega
    let e := S.equivFinOfCardEq hcard
    let emb : Fin m ↪ Fin (m + 2) :=
      ⟨fun k ↦ (e.symm k).1, Subtype.val_injective.comp e.symm.injective⟩
    have hmap : S.val = Finset.univ.val.map emb := by
      rw [← Finset.map_val]; congr 1; ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩, fun ⟨k, hk⟩ ↦ hk ▸ (e.symm k).2⟩
    rw [show (fun z : Fin (m + 2) → 𝒳 × ℝ ↦ leaveTwoOutPredictor μHat z i j (z j).1) =
        (fun p : (Fin m → 𝒳 × ℝ) × 𝒳 ↦ μHat (Finset.univ.val.map p.1) p.2) ∘
          (fun z ↦ (fun k : Fin m ↦ z (emb k), (z j).1)) from funext fun z ↦ by
      simp only [leaveTwoOutPredictor_apply, Function.comp_apply,
        show (Finset.univ.erase i).erase j = S from rfl, hmap, Multiset.map_map]]
    exact hμ_train.comp ((Measurable.of_eval fun k ↦ measurable_pi_apply _).prodMk
      (measurable_fst.comp (measurable_pi_apply j)))

end JackknifePlus

/-! ### Section 2: Weighted Conformal Prediction under Covariate Shift -/

section WeightedConformalCovariateShift

section WeightedBasic

variable {n : ℕ} {α : Type*} [Preorder α]

/-- Upper-tail weighted conformal p-value comparing a test score `sTest` against calibration scores
`sCal : Fin n → α` by summing weights of calibration points with `sTest ≤ sCal i` plus `wTest`,
with a `0`-denominator guard returning `1` when `wTest + ∑ i, wCal i = 0`. Unlike the lower-tail
weighted conformal p-value in `PaperLib.Statistics.Conformal.WeightedPValue` (summing
`sCal i ≤ sTest` without a zero-denominator guard), this upper-tail convention directly governs
covariate-shifted conformal prediction sets `{y | α < weightedConformalUpperPValue ...}` even when
the covariate-shift weight `w` is only nonnegative (`0 ≤ w x`) rather than strictly positive. -/
noncomputable def weightedConformalUpperPValue (wCal : Fin n → ℝ) (wTest : ℝ) (sCal : Fin n → α)
    (sTest : α) : ℝ := by
  classical
  exact if wTest + ∑ i : Fin n, wCal i = 0 then 1 else
    (wTest + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ sTest ≤ sCal i), wCal i) /
      (wTest + ∑ i : Fin n, wCal i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weightedConformalUpperPValue`. -/
theorem weightedConformalUpperPValue_def [DecidableLE α] (wCal : Fin n → ℝ) (wTest : ℝ)
    (sCal : Fin n → α) (sTest : α) :
    weightedConformalUpperPValue wCal wTest sCal sTest =
      if wTest + ∑ i : Fin n, wCal i = 0 then 1 else
        (wTest + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ sTest ≤ sCal i), wCal i) /
          (wTest + ∑ i : Fin n, wCal i) := by
  simp only [weightedConformalUpperPValue]
  refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_)
  congr 2
  rw [Finset.filter_congr_decidable]

/-- Nonnegativity and unit upper bound of `weightedConformalUpperPValue`. -/
theorem weightedConformalUpperPValue_nonneg_le_one {wCal : Fin n → ℝ} {wTest : ℝ}
    (hwCal : ∀ i, 0 ≤ wCal i) (hwTest : 0 ≤ wTest) (sCal : Fin n → α) (sTest : α) :
    0 ≤ weightedConformalUpperPValue wCal wTest sCal sTest ∧
      weightedConformalUpperPValue wCal wTest sCal sTest ≤ 1 := by
  classical
  rw [weightedConformalUpperPValue_def]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · have hden : 0 ≤ wTest + ∑ i : Fin n, wCal i :=
      add_nonneg hwTest (Finset.sum_nonneg fun i _ ↦ hwCal i)
    exact ⟨div_nonneg (add_nonneg hwTest (Finset.sum_nonneg fun i _ ↦ hwCal i)) hden,
      div_le_one_of_le₀ (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun i _ _ ↦ hwCal i) _) hden⟩

/-- Positive homogeneity in weights for `weightedConformalUpperPValue`. -/
theorem weightedConformalUpperPValue_smul (wCal : Fin n → ℝ) (wTest : ℝ) (sCal : Fin n → α)
    (sTest : α) {c : ℝ} (hc : 0 < c) :
    weightedConformalUpperPValue (fun i ↦ c * wCal i) (c * wTest) sCal sTest =
      weightedConformalUpperPValue wCal wTest sCal sTest := by
  classical
  rw [weightedConformalUpperPValue_def, weightedConformalUpperPValue_def]
  have hden : c * wTest + ∑ i : Fin n, c * wCal i = c * (wTest + ∑ i : Fin n, wCal i) := by
    rw [mul_add, Finset.mul_sum]
  have hnum : c * wTest + ∑ i ∈ Finset.univ.filter (sTest ≤ sCal ·), c * wCal i =
      c * (wTest + ∑ i ∈ Finset.univ.filter (sTest ≤ sCal ·), wCal i) := by
    rw [mul_add, Finset.mul_sum]
  simp only [hden, hnum, mul_eq_zero, hc.ne', false_or]
  split_ifs <;> [rfl; exact mul_div_mul_left _ _ hc.ne']

/-- Permuting calibration weights and scores leaves `weightedConformalUpperPValue` unchanged. -/
@[simp]
theorem weightedConformalUpperPValue_comp_perm (wCal : Fin n → ℝ) (wTest : ℝ)
    (sCal : Fin n → α) (sTest : α) (σ : Equiv.Perm (Fin n)) :
    weightedConformalUpperPValue (wCal ∘ σ) wTest (sCal ∘ σ) sTest =
      weightedConformalUpperPValue wCal wTest sCal sTest := by
  classical
  simp only [weightedConformalUpperPValue_def, Function.comp_apply, Equiv.sum_comp σ wCal,
    Finset.sum_filter, Equiv.sum_comp σ fun i ↦ if sTest ≤ sCal i then wCal i else 0]

end WeightedBasic

section WeightedSet

variable {𝒳 𝒴 : Type*} {n : ℕ}

/-- Weighted conformal prediction set `weightedConformalPredictionSet s w cal x α`. -/
noncomputable def weightedConformalPredictionSet (s : 𝒳 → 𝒴 → ℝ) (w : 𝒳 → ℝ)
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | α < weightedConformalUpperPValue (fun i : Fin n ↦ w (cal i).1) (w x)
    (fun i : Fin n ↦ s (cal i).1 (cal i).2) (s x y)}

/-- Membership characterization for `PaperLib.ProbabilityTheory.weightedConformalPredictionSet`. -/
@[simp, grind =]
theorem mem_weightedConformalPredictionSet_iff (s : 𝒳 → 𝒴 → ℝ) (w : 𝒳 → ℝ)
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) (y : 𝒴) :
    y ∈ weightedConformalPredictionSet s w cal x α ↔ α < weightedConformalUpperPValue
      (fun i : Fin n ↦ w (cal i).1) (w x) (fun i : Fin n ↦ s (cal i).1 (cal i).2) (s x y) := by
  exact Iff.rfl

/-- `weightedConformalPredictionSet` is antitone in `α`. -/
theorem weightedConformalPredictionSet_antitone (s : 𝒳 → 𝒴 → ℝ) (w : 𝒳 → ℝ)
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    weightedConformalPredictionSet s w cal x α₂ ⊆ weightedConformalPredictionSet s w cal x α₁ :=
  fun _ hy ↦ lt_of_le_of_lt hα hy

/-- Scaling `w` by `c > 0` leaves `weightedConformalPredictionSet` invariant. -/
theorem weightedConformalPredictionSet_smul (s : 𝒳 → 𝒴 → ℝ) (w : 𝒳 → ℝ) (cal : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (α : ℝ) {c : ℝ} (hc : 0 < c) :
    weightedConformalPredictionSet s (fun t ↦ c * w t) cal x α =
      weightedConformalPredictionSet s w cal x α := by
  ext y
  simp [weightedConformalUpperPValue_smul _ _ _ _ hc]

/-- Permuting the calibration sample leaves `weightedConformalPredictionSet` invariant. -/
@[simp]
theorem weightedConformalPredictionSet_comp_perm (s : 𝒳 → 𝒴 → ℝ) (w : 𝒳 → ℝ)
    (cal : Fin n → 𝒳 × 𝒴) (σ : Equiv.Perm (Fin n)) (x : 𝒳) (α : ℝ) :
    weightedConformalPredictionSet s w (cal ∘ σ) x α =
      weightedConformalPredictionSet s w cal x α := by
  ext y
  simp only [mem_weightedConformalPredictionSet_iff]
  exact iff_of_eq (congrArg (α < ·) (weightedConformalUpperPValue_comp_perm
    (fun i : Fin n ↦ w (cal i).1) (w x) (fun i : Fin n ↦ s (cal i).1 (cal i).2) (s x y) σ))

/-- Unweighted rank characterization: when `w ≡ 1`, `weightedConformalPredictionSet` reduces to
the split conformal rank condition `#{i : s (cal i) < s x y} < (1 - α)(n + 1)`. -/
theorem mem_weightedConformalPredictionSet_one_iff (s : 𝒳 → 𝒴 → ℝ)
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) (y : 𝒴) :
    y ∈ weightedConformalPredictionSet s (fun _ ↦ 1) cal x α ↔
      ((Finset.univ.filter fun i : Fin n ↦ s (cal i).1 (cal i).2 < s x y).card : ℝ) <
        (1 - α) * ((n : ℝ) + 1) := by
  classical
  rw [mem_weightedConformalPredictionSet_iff, weightedConformalUpperPValue_def]
  have hden : (1 : ℝ) + ∑ _ : Fin n, (1 : ℝ) = (n : ℝ) + 1 := by simp [add_comm]
  have hlt_eq : (Finset.univ.filter fun i : Fin n ↦ s (cal i).1 (cal i).2 < s x y) =
      Finset.univ.filter fun i : Fin n ↦ ¬ s x y ≤ s (cal i).1 (cal i).2 := by
    ext i; simp [not_le]
  have hpart : ((Finset.univ.filter fun i : Fin n ↦ s x y ≤ s (cal i).1 (cal i).2).card : ℝ) +
      ((Finset.univ.filter fun i : Fin n ↦ s (cal i).1 (cal i).2 < s x y).card : ℝ) = n := by
    rw [hlt_eq]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n ↦ s x y ≤ s (cal i).1 (cal i).2)).trans (by simp)
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith, hden,
    show (1 : ℝ) + ∑ _ ∈ Finset.univ.filter (fun i : Fin n ↦ s x y ≤ s (cal i).1 (cal i).2),
      (1 : ℝ) = 1 + ((Finset.univ.filter fun i ↦ s x y ≤ s (cal i).1 (cal i).2).card : ℝ) by simp,
    lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  constructor <;> intro h <;> linarith

end WeightedSet

/-- **Deterministic weighted upper-rank super-uniformity.** -/
theorem weighted_upperRank_superUniform_sum_le {m : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin (m + 1) → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Fin (m + 1) → α) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    (∑ j : Fin (m + 1), if (if ∑ i : Fin (m + 1), w i = 0 then (1 : ℝ) else
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ s j ≤ s i), w i) /
          (∑ i : Fin (m + 1), w i)) ≤ α₀ then w j else 0) ≤ α₀ * ∑ i : Fin (m + 1), w i := by
  set W : ℝ := ∑ i : Fin (m + 1), w i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw i
  rcases eq_or_lt_of_le hW with hW0 | hW_pos
  · have hw0 (i) : w i = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)).trans hW0.symm.le) (hw i)
    simp [W, hw0]
  · let A := Finset.univ.filter fun j : Fin (m + 1) ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ s j ≤ s i), w i) / W ≤ α₀
    rw [show (∑ j : Fin (m + 1), if (if W = 0 then (1 : ℝ) else (∑ i ∈ Finset.univ.filter
        (fun i : Fin (m + 1) ↦ s j ≤ s i), w i) / W) ≤ α₀ then w j else 0) = ∑ j ∈ A, w j by
      simp only [hW_pos.ne', ↓reduceIte, ← Finset.sum_filter]; rfl]
    rcases A.eq_empty_or_nonempty with hA | hA
    · simp [hA, mul_nonneg hα₀ hW]
    · obtain ⟨j₀, hj₀A, hj₀min⟩ := Finset.exists_min_image A s hA
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, hj₀min j hj⟩) fun i _ _ ↦ hw i).trans
        ((div_le_iff₀ hW_pos).mp (Finset.mem_filter.mp hj₀A).2)

/-- A covariate-shifted measure with nonnegative density integrating to `1` is a probability
measure. -/
theorem isProbabilityMeasure_covariateShift {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} (P₀ : Measure (Fin (n + 1) → 𝒳 × 𝒴))
    {w : 𝒳 → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_int : ∫ z : Fin (n + 1) → 𝒳 × 𝒴, w (z (Fin.last n)).1 ∂P₀ = 1) :
    IsProbabilityMeasure (P₀.withDensity (fun z ↦ ENNReal.ofReal (w (z (Fin.last n)).1))) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hw_int)
      (Filter.Eventually.of_forall fun z ↦ hw_nonneg _), hw_int, ENNReal.ofReal_one]⟩

private lemma measurableSet_weightedConformalMiscov {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n : ℕ} {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    {w : 𝒳 → ℝ} (hw_meas : Measurable w) (α : ℝ) :
    MeasurableSet {z : Fin (n + 1) → 𝒳 × 𝒴 | (z (Fin.last n)).2 ∉
      weightedConformalPredictionSet s w (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1 α} := by
  classical
  have hS (i : Fin (n + 1)) : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ s (z i).1 (z i).2 :=
    hs.comp (measurable_pi_apply i)
  have hW (i : Fin (n + 1)) : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ w (z i).1 :=
    hw_meas.comp (measurable_fst.comp (measurable_pi_apply i))
  have hden : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      w (z (Fin.last n)).1 + ∑ i : Fin n, w (z i.castSucc).1 :=
    (hW _).add (Finset.measurable_sum _ fun i _ ↦ hW i.castSucc)
  have hnum : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ w (z (Fin.last n)).1 +
      ∑ i : Fin n, if s (z (Fin.last n)).1 (z (Fin.last n)).2 ≤ s (z i.castSucc).1 (z i.castSucc).2
        then w (z i.castSucc).1 else 0 :=
    (hW _).add (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_le (hS _) (hS _)) (hW _) measurable_const)
  rw [show {z : Fin (n + 1) → 𝒳 × 𝒴 | (z (Fin.last n)).2 ∉
      weightedConformalPredictionSet s w (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1 α} =
    {z | (if w (z (Fin.last n)).1 + ∑ i : Fin n, w (z i.castSucc).1 = 0 then (1 : ℝ)
      else (w (z (Fin.last n)).1 + ∑ i : Fin n, if s (z (Fin.last n)).1 (z (Fin.last n)).2 ≤
        s (z i.castSucc).1 (z i.castSucc).2 then w (z i.castSucc).1 else 0) /
        (w (z (Fin.last n)).1 + ∑ i : Fin n, w (z i.castSucc).1)) ≤ α} from
    Set.ext fun z ↦ by simp only [mem_ofPred_eq, mem_weightedConformalPredictionSet_iff, not_lt,
      weightedConformalUpperPValue_def, Finset.sum_filter]]
  exact measurableSet_le
    (Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const (hnum.div hden))
    measurable_const

/-- **Tibshirani--Foygel Barber--Candès--Ramdas (2019) Weighted Conformal Covariate Shift
Theorem.** -/
theorem tibshirani_weightedConformal_covariateShift {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ}
    {P₀ : Measure (Fin (n + 1) → 𝒳 × 𝒴)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.Probability.ExchangeableFamily P₀ (fun i z ↦ z i))
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    {w : 𝒳 → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_int : ∫ z : Fin (n + 1) → 𝒳 × 𝒴, w (z (Fin.last n)).1 ∂P₀ = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let Q : Measure (Fin (n + 1) → 𝒳 × 𝒴) :=
      P₀.withDensity (fun z ↦ ENNReal.ofReal (w (z (Fin.last n)).1))
    1 - α ≤ Q.real {z | (z (Fin.last n)).2 ∈
      weightedConformalPredictionSet s w (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1 α} := by
  classical
  intro Q
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_covariateShift P₀ hw_nonneg hw_int
  let S (z : Fin (n + 1) → 𝒳 × 𝒴) (i : Fin (n + 1)) := s (z i).1 (z i).2
  let W (z : Fin (n + 1) → 𝒳 × 𝒴) (i : Fin (n + 1)) := w (z i).1
  let A : Set (Fin (n + 1) → 𝒳 × 𝒴) := {z | (z (Fin.last n)).2 ∉
    weightedConformalPredictionSet s w (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1 α}
  have hA : MeasurableSet A := measurableSet_weightedConformalMiscov hs hw_meas α
  have hWe (i : Fin (n + 1)) : Measurable (fun z ↦ ENNReal.ofReal (W z i)) :=
    ENNReal.measurable_ofReal.comp (hw_meas.comp (measurable_fst.comp (measurable_pi_apply i)))
  let sw (j : Fin (n + 1)) (z : Fin (n + 1) → 𝒳 × 𝒴) := fun k ↦ z (Equiv.swap j (Fin.last n) k)
  have hmp (j : Fin (n + 1)) : MeasurePreserving (sw j) P₀ P₀ := by
    refine ⟨Measurable.of_eval fun k ↦ measurable_pi_apply _, ?_⟩
    have h := hP₀.map_eq_of_injective (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (Equiv.swap j (Fin.last n)).injective Function.injective_id
    exact h.trans Measure.map_id
  have hQ_term (j : Fin (n + 1)) :
      Q A = ∫⁻ z, (sw j ⁻¹' A).indicator (fun z' ↦ ENNReal.ofReal (W z' j)) z ∂P₀ := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA,
      ← (hmp j).lintegral_comp ((hWe (Fin.last n)).indicator hA)]
    congr 1; ext z; by_cases hz : sw j z ∈ A <;> simp [hz, sw, W, Equiv.swap_apply_right]
  have hsum_Q : ((n : ℝ≥0∞) + 1) * Q A = ∫⁻ z, ∑ j : Fin (n + 1),
      (sw j ⁻¹' A).indicator (fun z' ↦ ENNReal.ofReal (W z' j)) z ∂P₀ := by
    rw [lintegral_finsetSum Finset.univ fun j _ ↦
        (hWe j).indicator (hA.preimage (hmp j).measurable),
      ← Finset.sum_congr rfl fun j _ ↦ hQ_term j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpt (z : Fin (n + 1) → 𝒳 × 𝒴) :
      ∑ j : Fin (n + 1), (sw j ⁻¹' A).indicator (fun z' ↦ ENNReal.ofReal (W z' j)) z ≤
        ENNReal.ofReal α * ∑ i : Fin (n + 1), ENNReal.ofReal (W z i) := by
    have hiff (j : Fin (n + 1)) : sw j z ∈ A ↔
        (if ∑ i, W z i = 0 then (1 : ℝ) else
          (∑ i ∈ Finset.univ.filter (S z j ≤ S z ·), W z i) / ∑ i, W z i) ≤ α := by
      simp only [A, sw, mem_ofPred_eq, mem_weightedConformalPredictionSet_iff, not_lt,
        weightedConformalUpperPValue_def, Equiv.swap_apply_right]
      have hden : W z j + ∑ i : Fin n, W z (Equiv.swap j (Fin.last n) i.castSucc) = ∑ i, W z i := by
        simpa [Fin.sum_univ_castSucc, add_comm] using
          Equiv.sum_comp (Equiv.swap j (Fin.last n)) (W z)
      have hnum : W z j + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          S z j ≤ S z (Equiv.swap j (Fin.last n) i.castSucc)),
          W z (Equiv.swap j (Fin.last n) i.castSucc) =
          ∑ i ∈ Finset.univ.filter (S z j ≤ S z ·), W z i := by
        have h1 := Equiv.sum_comp (Equiv.swap j (Fin.last n)) fun i ↦
          if S z j ≤ S z i then W z i else 0
        rw [Fin.sum_univ_castSucc, Equiv.swap_apply_right,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, add_comm] at h1
        rw [Finset.sum_filter, Finset.sum_filter]
        simpa [Function.comp_def] using h1
      change (if W z j + ∑ i : Fin n, W z (Equiv.swap j (Fin.last n) i.castSucc) = 0 then 1 else
        (W z j + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          S z j ≤ S z (Equiv.swap j (Fin.last n) i.castSucc)),
          W z (Equiv.swap j (Fin.last n) i.castSucc)) /
        (W z j + ∑ i : Fin n, W z (Equiv.swap j (Fin.last n) i.castSucc))) ≤ α ↔ _
      rw [hden, hnum]
    let g (j : Fin (n + 1)) : ℝ := if (if ∑ i, W z i = 0 then (1 : ℝ) else
      (∑ i ∈ Finset.univ.filter (S z j ≤ S z ·), W z i) / ∑ i, W z i) ≤ α then W z j else 0
    have hterm (j : Fin (n + 1)) :
        (sw j ⁻¹' A).indicator (fun z' ↦ ENNReal.ofReal (W z' j)) z = ENNReal.ofReal (g j) := by
      by_cases hc : sw j z ∈ A
      · simp [g, hc, (hiff j).mp hc]
      · simp [g, hc, mt (hiff j).mpr hc]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
        dsimp [g]; split_ifs <;> first | exact hw_nonneg _ | exact le_rfl),
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nonneg _, ← ENNReal.ofReal_mul hα.1]
    exact ENNReal.ofReal_le_ofReal
      (weighted_upperRank_superUniform_sum_le (fun i ↦ hw_nonneg _) (S z) hα.1)
  have hW_int (i : Fin (n + 1)) : ∫⁻ z, ENNReal.ofReal (W z i) ∂P₀ = 1 := by
    rw [← show (fun z ↦ ENNReal.ofReal (W (sw i z) (Fin.last n))) = fun z ↦ ENNReal.ofReal (W z i)
        from funext fun z ↦ by simp [sw, W, Equiv.swap_apply_right],
      (hmp i).lintegral_comp (hWe (Fin.last n)),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hw_int)
        (Filter.Eventually.of_forall fun z ↦ hw_nonneg _), hw_int, ENNReal.ofReal_one]
  have hbound : ((n : ℝ≥0∞) + 1) * Q A ≤ ((n : ℝ≥0∞) + 1) * ENNReal.ofReal α := by
    rw [hsum_Q, mul_comm ((n : ℝ≥0∞) + 1)]
    exact (lintegral_mono hpt).trans_eq (by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hWe i),
        lintegral_finsetSum _ fun i _ ↦ hWe i]; simp [hW_int])
  have hQA : Q.real A ≤ α := ENNReal.toReal_le_of_le_ofReal hα.1
    ((ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).mp hbound)
  rw [show {z : Fin (n + 1) → 𝒳 × 𝒴 | (z (Fin.last n)).2 ∈
      weightedConformalPredictionSet s w (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1 α} =
    Aᶜ from Set.ext fun z ↦ by simp [A], probReal_compl_eq_one_sub hA]
  linarith

/-- **Explicit i.i.d.-calibration product-measure covariate shift corollary.** -/
theorem tibshirani_weightedConformal_productCovariateShift {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ}
    (P_X : Measure 𝒳) [IsProbabilityMeasure P_X] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    {w : 𝒳 → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_int : ∫ x : 𝒳, w x ∂P_X = 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let P_cal : Measure (Fin n → 𝒳 × 𝒴) := Measure.pi (fun _ : Fin n ↦ P_X ⊗ₘ κ)
    let Q_test : Measure (𝒳 × 𝒴) := (P_X.withDensity (fun x ↦ ENNReal.ofReal (w x))) ⊗ₘ κ
    1 - α ≤ (P_cal.prod Q_test).real
      {p | p.2.2 ∈ weightedConformalPredictionSet s w p.1 p.2.1 α} := by
  intro P_cal Q_test
  let P_XY := P_X ⊗ₘ κ
  let P₀ : Measure (Fin (n + 1) → 𝒳 × 𝒴) := Measure.pi fun _ ↦ P_XY
  let Q₀ := P₀.withDensity (fun z ↦ ENNReal.ofReal (w (z (Fin.last n)).1))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴) (Fin.last n)).trans
    MeasurableEquiv.prodComm
  have he_ap (z) : e z = (fun i : Fin n ↦ z i.castSucc, z (Fin.last n)) := by
    simp [e, MeasurableEquiv.trans_apply]; rfl
  have he_mp : MeasurePreserving e P₀ (P_cal.prod P_XY) := Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P_XY) (Fin.last n))
  have hlast_mp : MeasurePreserving (fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ (z (Fin.last n)).1) P₀ P_X := by
    rw [show (fun z ↦ (z (Fin.last n)).1) = Prod.fst ∘ Prod.snd ∘ e from
      funext fun z ↦ by simp [he_ap z]]
    exact (⟨measurable_fst, by rw [← Measure.fst, Measure.fst_compProd]⟩ :
      MeasurePreserving Prod.fst P_XY P_X).comp (measurePreserving_snd.comp he_mp)
  have hw₀ : ∫ z, w (z (Fin.last n)).1 ∂P₀ = 1 := by
    rw [← hw_int, ← hlast_mp.map_eq,
      integral_map hlast_mp.measurable.aemeasurable hw_meas.aestronglyMeasurable]
  have hcov := tibshirani_weightedConformal_covariateShift
    (exchangeableFamily_comp_eval_pi P_XY measurable_id) hs hw_meas hw_nonneg hw₀ hα
  have hmap_Q₀ : Q₀.map e = P_cal.prod Q_test := by
    have hQt : Q_test = P_XY.withDensity (fun xy ↦ ENNReal.ofReal (w xy.1)) :=
      Measure.withDensity_compProd (ENNReal.measurable_ofReal.comp hw_meas)
    have hf : Measurable (fun xy : 𝒳 × 𝒴 ↦ ENNReal.ofReal (w xy.1)) :=
      ENNReal.measurable_ofReal.comp (hw_meas.comp measurable_fst)
    rw [hQt, prod_withDensity_right hf]
    ext E hE
    rw [Measure.map_apply e.measurable hE, withDensity_apply _ (hE.preimage e.measurable),
      withDensity_apply _ hE, ← lintegral_indicator (hE.preimage e.measurable),
      ← lintegral_indicator hE, show (e ⁻¹' E).indicator (fun z ↦ ENNReal.ofReal
        (w (z (Fin.last n)).1)) = fun z ↦ (E.indicator fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
          ENNReal.ofReal (w p.2.1)) (e z) from funext fun z ↦ by
        by_cases hz : e z ∈ E
        · rw [Set.indicator_of_mem (show z ∈ e ⁻¹' E from hz), Set.indicator_of_mem hz, he_ap z]
        · simp [hz]]
    exact he_mp.lintegral_comp_emb e.measurableEmbedding _
  let B : Set ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :=
    {p | p.2.2 ∈ weightedConformalPredictionSet s w p.1 p.2.1 α}
  have hB_m : MeasurableSet B := by
    rw [← e.image_preimage B, show e ⁻¹' B = {z : Fin (n + 1) → 𝒳 × 𝒴 | (z (Fin.last n)).2 ∉
        weightedConformalPredictionSet s w (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1 α}ᶜ
      from Set.ext fun z ↦ by simp [B, he_ap z]]
    exact e.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_weightedConformalMiscov hs hw_meas α).compl
  rw [← hmap_Q₀, map_measureReal_apply e.measurable hB_m]
  convert hcov using 2
  ext z; simp [B, he_ap z]

end WeightedConformalCovariateShift

/-! ### Section 3: Non-Degenerate Witnesses -/

section Witnesses

private noncomputable def unitIccMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitIccMeasure : IsProbabilityMeasure unitIccMeasure :=
  ⟨by simp [unitIccMeasure]⟩

private noncomputable def unitCube3 : Measure (Fin 3 → ℝ) := Measure.pi fun _ ↦ unitIccMeasure

private lemma isProbabilityMeasure_unitCube3 : IsProbabilityMeasure unitCube3 :=
  have _ := isProbabilityMeasure_unitIccMeasure; Measure.pi.instIsProbabilityMeasure _

/-- **Non-constant Jackknife+ witness on `[0, 1]^3` (`n = 2`, `α = 2 / 5`).** -/
private theorem exists_jackknifePlus_unitCube_witness :
    ∃ (P : Measure (Fin 3 → ℝ)) (_ : IsProbabilityMeasure P)
      (μHat : Multiset (ℝ × ℝ) → ℝ → ℝ) (Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ),
      Measurable Z ∧ TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ Z ω i) ∧
      (∃ S₁ S₂ x₁ x₂, μHat S₁ x₁ ≠ μHat S₂ x₂) ∧
      ((1 / 2 : ℝ) ∈ jackknifePlusSet μHat ![(0, 0), (1, 2)] (1 / 2) (2 / 5) ∧
       (10 : ℝ) ∉ jackknifePlusSet μHat ![(0, 0), (1, 2)] (1 / 2) (2 / 5)) ∧
      (1 / 5 : ℝ) ≤ P.real {ω | (Z ω (Fin.last 2)).2 ∈
        jackknifePlusSet μHat (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (2 / 5)} := by
  have _ := isProbabilityMeasure_unitIccMeasure
  have _ := isProbabilityMeasure_unitCube3
  let μHat : Multiset (ℝ × ℝ) → ℝ → ℝ := fun S x ↦ (S.map Prod.snd).sum + x / 2
  let Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ := fun ω i ↦ (ω i, 2 * ω i)
  have hZm : Measurable Z := Measurable.of_eval fun i ↦ by fun_prop
  have hZe : TauCeti.Probability.ExchangeableFamily unitCube3 (fun i ω ↦ Z ω i) :=
    exchangeableFamily_comp_eval_pi unitIccMeasure
      (measurable_id.prodMk (measurable_const.mul measurable_id))
  have hμt : Measurable (fun p : (Fin (2 - 1) → ℝ × ℝ) × ℝ ↦ μHat (Finset.univ.val.map p.1) p.2) :=
    (show (fun p : (Fin 1 → ℝ × ℝ) × ℝ ↦ μHat (Finset.univ.val.map p.1) p.2) = fun p ↦
      (p.1 0).2 + p.2 / 2 from funext fun p ↦ by simp [μHat]) ▸ by fun_prop
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨unitCube3, inferInstance, μHat, Z, hZm, hZe,
    ⟨0, 0, 0, 2, by norm_num [μHat]⟩, ⟨?_, ?_⟩,
    (by norm_num : (1 / 5 : ℝ) ≤ 1 - 2 * (2 / 5)).trans
      (barberCandes_jackknifePlus_oneSubTwoAlpha_of_measurable_train hZe hZm.aemeasurable μHat hμt
        (α := 2 / 5) ⟨by norm_num, by norm_num⟩)⟩
  · rw [mem_jackknifePlusSet_iff, Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
      fin_cases i <;> (simp [leaveOneOutPredictor_apply, leaveOneOutResidual_apply,
        μHat, he0, he1]; norm_num),
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
      fin_cases i
      · simp [leaveOneOutPredictor_apply, leaveOneOutResidual_apply, μHat, he0]
      · simp [leaveOneOutPredictor_apply, leaveOneOutResidual_apply, μHat, he1]; norm_num]
    norm_num
  · rw [mem_jackknifePlusSet_iff, not_and_or]; left
    rw [Finset.filter_eq_self.mpr fun i _ ↦ by
      fin_cases i <;> (simp [leaveOneOutPredictor_apply, leaveOneOutResidual_apply,
        μHat, he0, he1]; norm_num)]
    norm_num

/-- **Non-uniform covariate-shifted weighted conformal witness (`n = 2`, `α = 1 / 2`).** -/
private theorem exists_weightedConformal_covariateShift_witness :
    ∃ (P₀ : Measure (Fin 3 → ℝ × ℝ)) (_ : IsProbabilityMeasure P₀) (s : ℝ → ℝ → ℝ) (w : ℝ → ℝ),
      TauCeti.Probability.ExchangeableFamily P₀ (fun i z ↦ z i) ∧
      Measurable (Function.uncurry s) ∧ Measurable w ∧
      (∀ x, 0 ≤ w x) ∧ (∫ z : Fin 3 → ℝ × ℝ, w (z (Fin.last 2)).1 ∂P₀ = 1) ∧ w 0 ≠ w 1 ∧
      IsProbabilityMeasure (P₀.withDensity (fun z ↦ ENNReal.ofReal (w (z (Fin.last 2)).1))) ∧
      ((2 : ℝ) ∈ weightedConformalPredictionSet s w ![(0, 1 / 2), (0, 1 / 2)] 1 (1 / 2) ∧
       (2 : ℝ) ∉
         weightedConformalPredictionSet s (fun _ ↦ 1) ![(0, 1 / 2), (0, 1 / 2)] 1 (1 / 2)) ∧
      (1 / 2 : ℝ) ≤ (P₀.withDensity (fun z ↦ ENNReal.ofReal (w (z (Fin.last 2)).1))).real
        {z | (z (Fin.last 2)).2 ∈ weightedConformalPredictionSet s w (fun i : Fin 2 ↦ z i.castSucc)
          (z (Fin.last 2)).1 (1 / 2)} := by
  have _ := isProbabilityMeasure_unitIccMeasure
  let ν₀ := unitIccMeasure.map (fun t : ℝ ↦ (t, 2 * t))
  have _ : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let P₀ : Measure (Fin 3 → ℝ × ℝ) := Measure.pi fun _ ↦ ν₀
  let s : ℝ → ℝ → ℝ := fun x y ↦ |y - x|
  let w : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 1 / 2 else 3 / 2
  have hs : Measurable (Function.uncurry s) := continuous_abs.measurable.comp (by fun_prop)
  have hw_m : Measurable w := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_μ₀ : ∫ x : ℝ, w x ∂unitIccMeasure = 1 := by
    rw [show w = fun x : ℝ ↦ (1 / 2 : ℝ) + (Set.Ici (1 / 2 : ℝ)).indicator (fun _ ↦ 1) x from
      funext fun x ↦ by simp only [w, Set.indicator_apply, Set.mem_Ici]; split_ifs <;> linarith]
    dsimp only
    rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ici),
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_indicator_const (1 : ℝ) measurableSet_Ici, smul_eq_mul, mul_one, unitIccMeasure,
      measureReal_restrict_apply measurableSet_Ici,
      show Set.Ici (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 2 : ℝ) 1 from
        Set.ext fun x ↦ ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩,
      measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hmap_c : P₀.map (fun z : Fin 3 → ℝ × ℝ ↦ (z (Fin.last 2)).1) = unitIccMeasure := by
    change P₀.map (Prod.fst ∘ Function.eval (Fin.last 2)) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply (Fin.last 2)),
      (measurePreserving_eval (fun _ : Fin 3 ↦ ν₀) (Fin.last 2)).map_eq,
      Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  have hw_int : ∫ z : Fin 3 → ℝ × ℝ, w (z (Fin.last 2)).1 ∂P₀ = 1 :=
    (integral_map (φ := fun z : Fin 3 → ℝ × ℝ ↦ (z (Fin.last 2)).1) (measurable_fst.comp
      (measurable_pi_apply _)).aemeasurable hw_m.aestronglyMeasurable).symm.trans
      (by rw [hmap_c, hw_μ₀])
  have hP₀ : TauCeti.Probability.ExchangeableFamily P₀ (fun i z ↦ z i) :=
    exchangeableFamily_comp_eval_pi ν₀ measurable_id
  exact ⟨P₀, inferInstance, s, w, hP₀, hs, hw_m, hw_nn, hw_int,
    by norm_num [w], isProbabilityMeasure_covariateShift P₀ hw_nn hw_int,
    ⟨by rw [mem_weightedConformalPredictionSet_iff, weightedConformalUpperPValue_def,
        Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [s, w],
     by rw [mem_weightedConformalPredictionSet_one_iff,
        Finset.card_filter, Fin.sum_univ_two]; norm_num [s]⟩,
    (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2).trans (tibshirani_weightedConformal_covariateShift
      hP₀ hs hw_m hw_nn hw_int (α := 1 / 2) ⟨by norm_num, by norm_num⟩)⟩

end Witnesses

end PaperLib.ProbabilityTheory
