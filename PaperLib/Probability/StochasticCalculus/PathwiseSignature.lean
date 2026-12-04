module

public import PaperLib.Combinatorics.Words.BinaryWeightedLength
public import PaperLib.MeasureTheory.Integral.OrderedSimplexIterated
public import PaperLib.Probability.StochasticCalculus.PathwiseStratonovich

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise Signatures of Càdlàg Paths in Dupire Functional Calculus

This module defines the pathwise signature functionals `pathwiseSignatureFrom x₀ α` (with fixed
initial point `x₀ : ℝ`) and `pathwiseSignature α` (anchored at `x 0`) indexed by binary words
`α : List Bool` (`false` for time `dt`, `true` for path `∘ dx`), via a polynomial coefficient-pair
representation in the current value `(x t - x₀)^k / k!`:

1. **Polynomial representation and unfolding**:
   `evalSigPoly`, `sigStepHoriz`, `sigStepCoeffs`, `sigPolyList`, `pathwiseSignatureFrom`,
   `pathwiseSignature`, `pathwiseSignatureFromDeriv`, `pathwiseSignatureDeriv`, empty-word and
   concatenation recurrences, singletons, zero-time vanishing, stopping, non-anticipativity,
   translation invariance, and homogeneity under scalar path multiplication.
2. **Stopped continuity and Dupire functional derivatives**:
   `isStoppedContinuous_pathwiseSignatureFrom`, `isStoppedContinuous_pathwiseSignature`,
   horizontal and vertical derivatives on `[0, T]` and `(0, T]`,
   `hasDupireDerivs_pathwiseSignatureFrom`, `iterDupireDeriv_pathwiseSignatureFrom`,
   `isDupireCSmooth_pathwiseSignatureFrom`, and `hasDupireDerivsPos_pathwiseSignature`.
3. **Pathwise Stratonovich identification, closed forms, and boundary witnesses**:
   `hasPathwiseStratonovichIntegral_pathwiseSignature_concat_true`,
   `pathwiseSignature_stratonovich_concat_true`, iterated powers `pathwiseSignature_replicate_true`
   and `pathwiseSignature_replicate_false`, the Cauchy simplex formula
   `pathwiseSignature_true_replicate_false`, a nonzero signature witness, and the boundary vertical
   derivative witness at `t = 0`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ContDiff Interval

namespace ProbabilityTheory

/-! ### 1. Polynomial Coefficient Representation and Algebraic Properties -/

section PolynomialRepresentation

/-- Evaluate a list of coefficient pairs `(cᵢ, dcᵢ)` as a Taylor polynomial in `x t - x₀`:
`∑ i, cᵢ(t, x) * (x(t) - x₀)^i / i!`. -/
def evalSigPoly (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ)))
    (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  ∑ i : Fin cs.length, cs[i].1 t x * ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ))

theorem evalSigPoly_def (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) :
    evalSigPoly x₀ cs = fun t x ↦
      ∑ i : Fin cs.length, cs[i].1 t x * ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ)) := by rfl

theorem evalSigPoly_apply (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) (t : ℝ) (x : ℝ → ℝ) :
    evalSigPoly x₀ cs t x =
      ∑ i : Fin cs.length, cs[i].1 t x * ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ)) := by rfl

@[simp]
theorem evalSigPoly_nil (x₀ : ℝ) (t : ℝ) (x : ℝ → ℝ) :
    evalSigPoly x₀ [] t x = 0 := by simp [evalSigPoly_apply]

@[simp]
theorem evalSigPoly_singleton (x₀ : ℝ) (c dc : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (x : ℝ → ℝ) :
    evalSigPoly x₀ [(c, dc)] t x = c t x := by
  simp [evalSigPoly_apply]

theorem evalSigPoly_cons (x₀ : ℝ) (c dc : ℝ → (ℝ → ℝ) → ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) (t : ℝ) (x : ℝ → ℝ) :
    evalSigPoly x₀ ((c, dc) :: cs) t x =
      c t x + ∑ i : Fin cs.length,
        cs[i].1 t x * ((x t - x₀) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ)) := by
  simp [evalSigPoly_apply, Fin.sum_univ_succ]

/-- Horizontal correction integrand `∑ i, dcᵢ(t, x) * (x(t) - x₀)^(i+1) / (i+1)!` used in a
vertical signature extension step. -/
def sigStepHoriz (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ)))
    (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  ∑ i : Fin cs.length, cs[i].2 t x * ((x t - x₀) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ))

theorem sigStepHoriz_def (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) :
    sigStepHoriz x₀ cs = fun t x ↦
      ∑ i : Fin cs.length, cs[i].2 t x * ((x t - x₀) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ)) := by
  rfl

@[simp]
theorem sigStepHoriz_apply (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) (t : ℝ) (x : ℝ → ℝ) :
    sigStepHoriz x₀ cs t x =
      ∑ i : Fin cs.length, cs[i].2 t x * ((x t - x₀) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ)) := by
  rfl

/-- Single right-concatenation update on polynomial coefficient pairs for `b = false` (`dt`) and
`b = true` (`∘ dx`). -/
def sigStepCoeffs (x₀ : ℝ) (b : Bool)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) :
    List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ)) :=
  if b then
    let dψ := sigStepHoriz x₀ cs
    (-timeIntegralFunctional dψ, -dψ) :: cs
  else
    let F := evalSigPoly x₀ cs
    [(timeIntegralFunctional F, F)]

theorem sigStepCoeffs_def (x₀ : ℝ) (b : Bool)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) :
    sigStepCoeffs x₀ b cs = if b then
        (-timeIntegralFunctional (sigStepHoriz x₀ cs), -sigStepHoriz x₀ cs) :: cs
      else [(timeIntegralFunctional (evalSigPoly x₀ cs), evalSigPoly x₀ cs)] := by rfl

@[simp]
theorem sigStepCoeffs_false (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) :
    sigStepCoeffs x₀ false cs =
      [(timeIntegralFunctional (evalSigPoly x₀ cs), evalSigPoly x₀ cs)] := by rfl

@[simp]
theorem sigStepCoeffs_true (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))) :
    sigStepCoeffs x₀ true cs =
      (-timeIntegralFunctional (sigStepHoriz x₀ cs), -sigStepHoriz x₀ cs) :: cs := by rfl

/-- Polynomial coefficient list associated to a binary word `α : List Bool` and basepoint `x₀`. -/
def sigPolyList (x₀ : ℝ) (α : List Bool) :
    List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ)) :=
  α.foldl (fun acc b ↦ sigStepCoeffs x₀ b acc) [(fun _ _ ↦ 1, fun _ _ ↦ 0)]

theorem sigPolyList_def (x₀ : ℝ) (α : List Bool) :
    sigPolyList x₀ α =
      α.foldl (fun acc b ↦ sigStepCoeffs x₀ b acc) [(fun _ _ ↦ 1, fun _ _ ↦ 0)] := by rfl

@[simp]
theorem sigPolyList_nil (x₀ : ℝ) :
    sigPolyList x₀ [] = [(fun _ _ ↦ 1, fun _ _ ↦ 0)] := by rfl

@[simp]
theorem sigPolyList_append_singleton (x₀ : ℝ) (α : List Bool) (b : Bool) :
    sigPolyList x₀ (α ++ [b]) = sigStepCoeffs x₀ b (sigPolyList x₀ α) := by
  simp [sigPolyList]

/-- Pathwise signature functional anchored at an explicit basepoint `x₀ : ℝ`. -/
def pathwiseSignatureFrom (x₀ : ℝ) (α : List Bool) (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  evalSigPoly x₀ (sigPolyList x₀ α) t x

theorem pathwiseSignatureFrom_def (x₀ : ℝ) (α : List Bool) :
    pathwiseSignatureFrom x₀ α = evalSigPoly x₀ (sigPolyList x₀ α) := by rfl

theorem pathwiseSignatureFrom_apply (x₀ : ℝ) (α : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ α t x = evalSigPoly x₀ (sigPolyList x₀ α) t x := by rfl

/-- Pathwise signature functional anchored at the path's starting value `x 0`. -/
def pathwiseSignature (α : List Bool) (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  pathwiseSignatureFrom (x 0) α t x

theorem pathwiseSignature_def (α : List Bool) :
    pathwiseSignature α = fun t x ↦ pathwiseSignatureFrom (x 0) α t x := by rfl

theorem pathwiseSignature_eq_pathwiseSignatureFrom (α : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature α t x = pathwiseSignatureFrom (x 0) α t x := by rfl

/-- Candidate iterated Dupire derivative family `D_α γ` for `pathwiseSignatureFrom x₀ α`: equals
`pathwiseSignatureFrom x₀ β` when `α = β ++ γ`, and `0` otherwise. -/
def pathwiseSignatureFromDeriv (x₀ : ℝ) (α γ : List Bool) (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  if γ <:+ α then pathwiseSignatureFrom x₀ (α.take (α.length - γ.length)) t x else 0

theorem pathwiseSignatureFromDeriv_def (x₀ : ℝ) (α γ : List Bool) :
    pathwiseSignatureFromDeriv x₀ α γ = fun t x ↦
      if γ <:+ α then pathwiseSignatureFrom x₀ (α.take (α.length - γ.length)) t x else 0 := by
  rfl

theorem pathwiseSignatureFromDeriv_apply (x₀ : ℝ) (α γ : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFromDeriv x₀ α γ t x =
      if γ <:+ α then pathwiseSignatureFrom x₀ (α.take (α.length - γ.length)) t x else 0 := by
  rfl

/-- Candidate iterated Dupire derivative family `D_α γ` for `pathwiseSignature α`. -/
def pathwiseSignatureDeriv (α γ : List Bool) (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  if γ <:+ α then pathwiseSignature (α.take (α.length - γ.length)) t x else 0

theorem pathwiseSignatureDeriv_def (α γ : List Bool) :
    pathwiseSignatureDeriv α γ = fun t x ↦
      if γ <:+ α then pathwiseSignature (α.take (α.length - γ.length)) t x else 0 := by rfl

theorem pathwiseSignatureDeriv_apply (α γ : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureDeriv α γ t x =
      if γ <:+ α then pathwiseSignature (α.take (α.length - γ.length)) t x else 0 := by rfl

theorem pathwiseSignatureDeriv_eq_pathwiseSignatureFromDeriv (α γ : List Bool)
    (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureDeriv α γ t x = pathwiseSignatureFromDeriv (x 0) α γ t x := by
  simp only [pathwiseSignatureDeriv_apply, pathwiseSignatureFromDeriv_apply,
    pathwiseSignature_eq_pathwiseSignatureFrom]

@[simp]
theorem pathwiseSignatureFromDeriv_nil (x₀ : ℝ) (α : List Bool) :
    pathwiseSignatureFromDeriv x₀ α [] = pathwiseSignatureFrom x₀ α := by
  ext t x; simp [pathwiseSignatureFromDeriv_apply]

@[simp]
theorem pathwiseSignatureDeriv_nil (α : List Bool) :
    pathwiseSignatureDeriv α [] = pathwiseSignature α := by
  ext t x; simp [pathwiseSignatureDeriv_apply]

@[simp]
theorem pathwiseSignatureFromDeriv_append (x₀ : ℝ) (β γ : List Bool) :
    pathwiseSignatureFromDeriv x₀ (β ++ γ) γ = pathwiseSignatureFrom x₀ β := by
  ext t x
  simp [pathwiseSignatureFromDeriv_apply, List.suffix_append]

@[simp]
theorem pathwiseSignatureDeriv_append (β γ : List Bool) :
    pathwiseSignatureDeriv (β ++ γ) γ = pathwiseSignature β := by
  ext t x
  simp [pathwiseSignatureDeriv_apply, List.suffix_append]

@[simp]
theorem pathwiseSignatureFromDeriv_of_not_suffix (x₀ : ℝ) {α γ : List Bool}
    (h : ¬ γ <:+ α) :
    pathwiseSignatureFromDeriv x₀ α γ = 0 := by
  ext t x; simp [pathwiseSignatureFromDeriv_apply, h]

@[simp]
theorem pathwiseSignatureDeriv_of_not_suffix {α γ : List Bool} (h : ¬ γ <:+ α) :
    pathwiseSignatureDeriv α γ = 0 := by
  ext t x; simp [pathwiseSignatureDeriv_apply, h]

@[simp]
theorem pathwiseSignatureFrom_nil (x₀ : ℝ) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ [] t x = 1 := by
  simp [pathwiseSignatureFrom_apply]

@[simp]
theorem pathwiseSignature_nil (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature [] t x = 1 := by
  simp [pathwiseSignature_eq_pathwiseSignatureFrom]

theorem pathwiseSignatureFrom_concat_false (x₀ : ℝ) (β : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ (β ++ [false]) t x =
      timeIntegralFunctional (pathwiseSignatureFrom x₀ β) t x := by
  simp [pathwiseSignatureFrom_apply]

theorem pathwiseSignature_concat_false (β : List Bool) {t : ℝ} (ht : 0 ≤ t) (x : ℝ → ℝ) :
    pathwiseSignature (β ++ [false]) t x =
      timeIntegralFunctional (pathwiseSignature β) t x := by
  rw [pathwiseSignature_eq_pathwiseSignatureFrom, pathwiseSignatureFrom_concat_false]
  simp only [timeIntegralFunctional_apply, pathwiseSignature_eq_pathwiseSignatureFrom]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [stopPath_apply, min_eq_left hs.1]

theorem pathwiseSignatureFrom_concat_true (x₀ : ℝ) (β : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ (β ++ [true]) t x =
      -timeIntegralFunctional (sigStepHoriz x₀ (sigPolyList x₀ β)) t x +
        ∑ i : Fin (sigPolyList x₀ β).length,
          (sigPolyList x₀ β)[i].1 t x *
            ((x t - x₀) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ)) := by
  simp [pathwiseSignatureFrom_apply, evalSigPoly_cons]

@[simp]
theorem pathwiseSignatureFrom_singleton_false (x₀ : ℝ) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ [false] t x = t := by
  rw [← List.nil_append [false], pathwiseSignatureFrom_concat_false]
  simp

@[simp]
theorem pathwiseSignature_singleton_false (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature [false] t x = t := by
  simp [pathwiseSignature_eq_pathwiseSignatureFrom]

@[simp]
theorem pathwiseSignatureFrom_singleton_true (x₀ : ℝ) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ [true] t x = x t - x₀ := by
  have h : sigPolyList x₀ [true] =
      (-timeIntegralFunctional (sigStepHoriz x₀ [(fun _ _ ↦ 1, fun _ _ ↦ 0)]),
        -sigStepHoriz x₀ [(fun _ _ ↦ 1, fun _ _ ↦ 0)]) ::
        [(fun _ _ ↦ 1, fun _ _ ↦ 0)] := rfl
  have h0 : sigStepHoriz x₀ [(fun _ _ ↦ 1, fun _ _ ↦ 0)] = 0 := by
    ext s y
    simp [sigStepHoriz_apply]
  rw [pathwiseSignatureFrom_apply, h, evalSigPoly_cons, h0]
  simp

@[simp]
theorem pathwiseSignature_singleton_true (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature [true] t x = x t - x 0 := by
  simp [pathwiseSignature_eq_pathwiseSignatureFrom]

theorem pathwiseSignatureFrom_zero_time_of_eq {x₀ : ℝ} {α : List Bool} (hα : α ≠ [])
    {x : ℝ → ℝ} (hx0 : x 0 = x₀) :
    pathwiseSignatureFrom x₀ α 0 x = 0 := by
  induction α using List.reverseRecOn with
  | nil => exact absurd rfl hα
  | append_singleton β b _ =>
    cases b
    · simp [pathwiseSignatureFrom_concat_false]
    · rw [pathwiseSignatureFrom_concat_true, hx0]
      simp [sub_self]

theorem pathwiseSignature_zero_time {α : List Bool} (hα : α ≠ []) (x : ℝ → ℝ) :
    pathwiseSignature α 0 x = 0 :=
  pathwiseSignatureFrom_zero_time_of_eq hα rfl

private def SigCausalInv (c dc : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ x y : ℝ → ℝ, EqOn x y (Icc 0 s) →
    c s x = c s y ∧ dc s x = dc s y

private lemma sigCausalInv_sigPolyList (x₀ : ℝ) (α : List Bool) :
    ∀ p ∈ sigPolyList x₀ α, SigCausalInv p.1 p.2 := by
  induction α using List.reverseRecOn with
  | nil =>
    intro p hp
    simp only [sigPolyList_nil, List.mem_singleton] at hp
    subst hp
    intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  | append_singleton β b ih =>
    have hF : ∀ s : ℝ, 0 ≤ s → ∀ x y : ℝ → ℝ, EqOn x y (Icc 0 s) →
        evalSigPoly x₀ (sigPolyList x₀ β) s x =
          evalSigPoly x₀ (sigPolyList x₀ β) s y := fun s hs x y hxy ↦ by
      simp only [evalSigPoly_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.getElem_fin]
      rw [(ih _ (List.getElem_mem i.2) s hs x y hxy).1, hxy ⟨hs, le_rfl⟩]
    have hdψ : ∀ s : ℝ, 0 ≤ s → ∀ x y : ℝ → ℝ, EqOn x y (Icc 0 s) →
        sigStepHoriz x₀ (sigPolyList x₀ β) s x =
          sigStepHoriz x₀ (sigPolyList x₀ β) s y := fun s hs x y hxy ↦ by
      simp only [sigStepHoriz_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.getElem_fin]
      rw [(ih _ (List.getElem_mem i.2) s hs x y hxy).2, hxy ⟨hs, le_rfl⟩]
    have hti : ∀ (G : ℝ → (ℝ → ℝ) → ℝ),
        (∀ s : ℝ, 0 ≤ s → ∀ x y : ℝ → ℝ, EqOn x y (Icc 0 s) → G s x = G s y) →
        ∀ s : ℝ, 0 ≤ s → ∀ x y : ℝ → ℝ, EqOn x y (Icc 0 s) →
          timeIntegralFunctional G s x = timeIntegralFunctional G s y :=
      fun G hG s hs x y hxy ↦ by
        simp only [timeIntegralFunctional_apply]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hs] at hu
        exact hG u hu.1 (stopPath u x) (stopPath u y) fun r hr ↦ by
          rw [stopPath_apply, stopPath_apply, min_eq_left hr.2]
          exact hxy ⟨hr.1, hr.2.trans hu.2⟩
    cases b
    · intro p hp
      simp only [sigPolyList_append_singleton, sigStepCoeffs_false, List.mem_singleton] at hp
      subst hp
      intro s hs x y hxy
      exact ⟨hti _ hF s hs x y hxy, hF s hs x y hxy⟩
    · intro p hp
      simp only [sigPolyList_append_singleton, sigStepCoeffs_true, List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro s hs x y hxy
        exact ⟨congrArg Neg.neg (hti _ hdψ s hs x y hxy),
          congrArg Neg.neg (hdψ s hs x y hxy)⟩
      · exact ih p hp

theorem pathwiseSignatureFrom_eq_of_eqOn (x₀ : ℝ) (α : List Bool) {s : ℝ} (hs : 0 ≤ s)
    {x y : ℝ → ℝ} (hxy : EqOn x y (Icc 0 s)) :
    pathwiseSignatureFrom x₀ α s x = pathwiseSignatureFrom x₀ α s y := by
  simp only [pathwiseSignatureFrom_apply, evalSigPoly_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.getElem_fin]
  rw [(sigCausalInv_sigPolyList x₀ α _ (List.getElem_mem i.2) s hs x y hxy).1, hxy ⟨hs, le_rfl⟩]

theorem pathwiseSignature_eq_of_eqOn (α : List Bool) {s : ℝ} (hs : 0 ≤ s)
    {x y : ℝ → ℝ} (hxy : EqOn x y (Icc 0 s)) :
    pathwiseSignature α s x = pathwiseSignature α s y := by
  rw [pathwiseSignature_eq_pathwiseSignatureFrom, pathwiseSignature_eq_pathwiseSignatureFrom,
    hxy ⟨le_rfl, hs⟩]
  exact pathwiseSignatureFrom_eq_of_eqOn (y 0) α hs hxy

theorem pathwiseSignatureFrom_stopPath (x₀ : ℝ) (α : List Bool) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ α s (stopPath t x) = pathwiseSignatureFrom x₀ α s x :=
  pathwiseSignatureFrom_eq_of_eqOn x₀ α hs fun _ hr ↦ stopPath_eq_of_ge (hr.2.trans hst) x

theorem pathwiseSignature_stopPath (α : List Bool) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : ℝ → ℝ) :
    pathwiseSignature α s (stopPath t x) = pathwiseSignature α s x :=
  pathwiseSignature_eq_of_eqOn α hs fun _ hr ↦ stopPath_eq_of_ge (hr.2.trans hst) x

theorem isNonAnticipative_pathwiseSignatureFrom (T : ℝ) (x₀ : ℝ) (α : List Bool) :
    IsNonAnticipative T (pathwiseSignatureFrom x₀ α) :=
  fun _ ht _ _ _ _ heq ↦ pathwiseSignatureFrom_eq_of_eqOn x₀ α ht.1 heq

theorem isNonAnticipative_pathwiseSignature (T : ℝ) (α : List Bool) :
    IsNonAnticipative T (pathwiseSignature α) :=
  fun _ ht _ _ _ _ heq ↦ pathwiseSignature_eq_of_eqOn α ht.1 heq

private lemma sigPolyList_shift_eq (x₀ : ℝ) (α : List Bool) :
    (sigPolyList x₀ α).length = (sigPolyList 0 α).length ∧
      ∀ (i : ℕ) (h1 : i < (sigPolyList x₀ α).length) (h2 : i < (sigPolyList 0 α).length)
        (t : ℝ) (x : ℝ → ℝ),
        (sigPolyList x₀ α)[i].1 t x = (sigPolyList 0 α)[i].1 t (fun s ↦ x s - x₀) ∧
          (sigPolyList x₀ α)[i].2 t x = (sigPolyList 0 α)[i].2 t (fun s ↦ x s - x₀) := by
  induction α using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun i h1 _ t x ↦ ?_⟩
    simp only [sigPolyList_nil, List.length_singleton, Nat.lt_one_iff] at h1
    subst h1; exact ⟨rfl, rfl⟩
  | append_singleton β b ih =>
    obtain ⟨hlen, hget⟩ := ih
    have hF : ∀ t x, evalSigPoly x₀ (sigPolyList x₀ β) t x =
        evalSigPoly 0 (sigPolyList 0 β) t (fun s ↦ x s - x₀) := fun t x ↦ by
      simp only [evalSigPoly_apply]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, sub_zero]
      rw [(hget i.1 i.2 (hlen ▸ i.2) t x).1]
    have hdψ : ∀ t x, sigStepHoriz x₀ (sigPolyList x₀ β) t x =
        sigStepHoriz 0 (sigPolyList 0 β) t (fun s ↦ x s - x₀) := fun t x ↦ by
      simp only [sigStepHoriz_apply]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, sub_zero]
      rw [(hget i.1 i.2 (hlen ▸ i.2) t x).2]
    have hti : ∀ (G₁ G₂ : ℝ → (ℝ → ℝ) → ℝ),
        (∀ t x, G₁ t x = G₂ t (fun s ↦ x s - x₀)) →
        ∀ t x, timeIntegralFunctional G₁ t x =
          timeIntegralFunctional G₂ t (fun s ↦ x s - x₀) := fun G₁ G₂ hG t x ↦ by
      simp only [timeIntegralFunctional_apply]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact (hG s (stopPath s x)).trans (by congr 1)
    cases b
    · refine ⟨by simp, fun i h1 _ t x ↦ ?_⟩
      simp only [sigPolyList_append_singleton, sigStepCoeffs_false, List.length_singleton,
        Nat.lt_one_iff] at h1
      subst h1
      simp only [sigPolyList_append_singleton, sigStepCoeffs_false, List.getElem_cons_zero]
      exact ⟨hti _ _ hF t x, hF t x⟩
    · refine ⟨by simp [hlen], fun i h1 h2 t x ↦ ?_⟩
      simp only [sigPolyList_append_singleton, sigStepCoeffs_true] at h1 h2 ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Pi.neg_apply]
        exact ⟨congrArg Neg.neg (hti _ _ hdψ t x), congrArg Neg.neg (hdψ t x)⟩
      | succ j =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at h1 h2
        simp only [List.getElem_cons_succ]
        exact hget j h1 h2 t x

theorem pathwiseSignatureFrom_eq_zero_sub (x₀ : ℝ) (α : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ α t x = pathwiseSignatureFrom 0 α t (fun s ↦ x s - x₀) := by
  have ⟨hlen, hget⟩ := sigPolyList_shift_eq x₀ α
  simp only [pathwiseSignatureFrom_apply, evalSigPoly_apply]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
  simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, sub_zero]
  rw [(hget i.1 i.2 (hlen ▸ i.2) t x).1]

theorem pathwiseSignature_eq_zero_sub (α : List Bool) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature α t x = pathwiseSignatureFrom 0 α t (fun s ↦ x s - x 0) :=
  pathwiseSignatureFrom_eq_zero_sub (x 0) α t x

theorem pathwiseSignature_add_const (α : List Bool) (t c : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature α t (fun s ↦ x s + c) = pathwiseSignature α t x := by
  rw [pathwiseSignature_eq_zero_sub, pathwiseSignature_eq_zero_sub]
  congr 1; ext s; ring

private lemma sigPolyList_smul_eq (c x₀ : ℝ) (α : List Bool) :
    (sigPolyList (c * x₀) α).length = (sigPolyList x₀ α).length ∧
      ∀ (i : ℕ) (h1 : i < (sigPolyList (c * x₀) α).length)
        (h2 : i < (sigPolyList x₀ α).length),
        i ≤ α.binaryOneCount ∧
          ∀ (t : ℝ) (x : ℝ → ℝ),
            (sigPolyList (c * x₀) α)[i].1 t (fun s ↦ c * x s) =
              c ^ (α.binaryOneCount - i) * (sigPolyList x₀ α)[i].1 t x ∧
            (sigPolyList (c * x₀) α)[i].2 t (fun s ↦ c * x s) =
              c ^ (α.binaryOneCount - i) * (sigPolyList x₀ α)[i].2 t x := by
  induction α using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun i h1 _ ↦ ?_⟩
    simp only [sigPolyList_nil, List.length_singleton, Nat.lt_one_iff] at h1
    subst h1
    exact ⟨Nat.zero_le _, fun _ _ ↦ by simp⟩
  | append_singleton β b ih =>
    obtain ⟨hlen, hget⟩ := ih
    have hF : ∀ t x, evalSigPoly (c * x₀) (sigPolyList (c * x₀) β) t (fun s ↦ c * x s) =
        c ^ β.binaryOneCount * evalSigPoly x₀ (sigPolyList x₀ β) t x := fun t x ↦ by
      simp only [evalSigPoly_apply, Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
      obtain ⟨hi, hval⟩ := hget i.1 i.2 (hlen ▸ i.2)
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, (hval t x).1]
      rw [← mul_sub, mul_pow, mul_div_assoc', ← mul_assoc, mul_right_comm _ _ (c ^ i.1),
        ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
      ring
    have hdψ : ∀ t x, sigStepHoriz (c * x₀) (sigPolyList (c * x₀) β) t (fun s ↦ c * x s) =
        c ^ (β.binaryOneCount + 1) * sigStepHoriz x₀ (sigPolyList x₀ β) t x := fun t x ↦ by
      simp only [sigStepHoriz_apply, Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
      obtain ⟨hi, hval⟩ := hget i.1 i.2 (hlen ▸ i.2)
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, (hval t x).2]
      rw [← mul_sub, mul_pow, mul_div_assoc', ← mul_assoc, mul_right_comm _ _ (c ^ (i.1 + 1)),
        ← mul_assoc, ← pow_add, show β.binaryOneCount - i.1 + (i.1 + 1) =
          β.binaryOneCount + 1 by omega]
      ring
    have hti : ∀ (k : ℕ) (G₁ G₂ : ℝ → (ℝ → ℝ) → ℝ),
        (∀ t x, G₁ t (fun s ↦ c * x s) = c ^ k * G₂ t x) →
        ∀ t x, timeIntegralFunctional G₁ t (fun s ↦ c * x s) =
          c ^ k * timeIntegralFunctional G₂ t x := fun k G₁ G₂ hG t x ↦ by
      simp only [timeIntegralFunctional_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hsp : stopPath s (fun r ↦ c * x r) = fun r ↦ c * stopPath s x r := rfl
      rw [hsp, hG]
    cases b
    · refine ⟨by simp, fun i h1 _ ↦ ?_⟩
      simp only [sigPolyList_append_singleton, sigStepCoeffs_false, List.length_singleton,
        Nat.lt_one_iff] at h1
      subst h1
      simp only [sigPolyList_append_singleton, sigStepCoeffs_false, List.getElem_cons_zero,
        List.binaryOneCount_append, List.binaryOneCount_cons_false, List.binaryOneCount_nil,
        add_zero, Nat.sub_zero, Nat.zero_le, true_and]
      intro t x
      exact ⟨hti _ _ _ hF t x, hF t x⟩
    · refine ⟨by simp [hlen], fun i h1 h2 ↦ ?_⟩
      simp only [sigPolyList_append_singleton, sigStepCoeffs_true] at h1 h2 ⊢
      simp only [List.binaryOneCount_append, List.binaryOneCount_cons_true,
        List.binaryOneCount_nil, zero_add]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Pi.neg_apply, Nat.sub_zero, Nat.zero_le, true_and]
        intro t x
        exact ⟨by rw [hti _ _ _ hdψ t x]; ring, by rw [hdψ t x]; ring⟩
      | succ j =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at h1 h2
        obtain ⟨hj, hval⟩ := hget j h1 h2
        simp only [List.getElem_cons_succ, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
        exact ⟨hj, hval⟩

theorem pathwiseSignatureFrom_smul (x₀ : ℝ) (α : List Bool) (t c : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom (c * x₀) α t (fun s ↦ c * x s) =
      c ^ α.binaryOneCount * pathwiseSignatureFrom x₀ α t x := by
  obtain ⟨hlen, hget⟩ := sigPolyList_smul_eq c x₀ α
  simp only [pathwiseSignatureFrom_apply, evalSigPoly_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
  obtain ⟨hi, hval⟩ := hget i.1 i.2 (hlen ▸ i.2)
  simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, (hval t x).1]
  rw [← mul_sub, mul_pow, mul_div_assoc', ← mul_assoc, mul_right_comm _ _ (c ^ i.1),
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  ring

theorem pathwiseSignature_smul (α : List Bool) (t c : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature α t (fun s ↦ c * x s) =
      c ^ α.binaryOneCount * pathwiseSignature α t x := by
  simpa only [pathwiseSignature_eq_pathwiseSignatureFrom] using
    pathwiseSignatureFrom_smul (x 0) α t c x

end PolynomialRepresentation

/-! ### 2. Stopped Continuity and Dupire Functional Derivatives -/

section StoppedContinuityAndDupireDerivatives

private def SigAnalyticInv (c dc : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ T : ℝ, IsStoppedContinuous T c ∧ IsStoppedContinuous T dc ∧
    HasVertDerivOn T c 0 ∧ HasHorizDerivOn T c dc

private lemma isStoppedContinuous_mul {T : ℝ} {F G : ℝ → (ℝ → ℝ) → ℝ}
    (hF : IsStoppedContinuous T F) (hG : IsStoppedContinuous T G) :
    IsStoppedContinuous T (fun t x ↦ F t x * G t x) := by
  have hna : IsNonAnticipative T (fun t x ↦ F t x * G t x) := fun t ht x y hx hy heq ↦ by
    dsimp only
    rw [hF.isNonAnticipative t ht x y hx hy heq, hG.isNonAnticipative t ht x y hx hy heq]
  refine isStoppedContinuous_of_continuous_toStoppedPath hna ?_
  have heq : hna.toStoppedPath = fun p ↦ hF.isNonAnticipative.toStoppedPath p *
      hG.isNonAnticipative.toStoppedPath p := by
    ext p
    induction p using StoppedPath.ind with | h t x hx =>
    simp only [IsNonAnticipative.toStoppedPath_mk]
  rw [heq]
  exact hF.continuous_toStoppedPath.mul hG.continuous_toStoppedPath

private lemma isStoppedContinuous_finset_sum {ι : Type*} (s : Finset ι) {T : ℝ}
    {f : ι → ℝ → (ℝ → ℝ) → ℝ} (hf : ∀ i ∈ s, IsStoppedContinuous T (f i)) :
    IsStoppedContinuous T (fun t x ↦ ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (isStoppedContinuous_const T (0 : ℝ))
  | insert a s ha ih =>
    have hf' : (fun t x ↦ ∑ i ∈ insert a s, f i t x) =
        (f a + fun t x ↦ ∑ i ∈ s, f i t x) := by
      ext t x; exact Finset.sum_insert ha
    rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isStoppedContinuous_polyTerm (T x₀ : ℝ) (k : ℕ) :
    IsStoppedContinuous T (fun t x ↦ (x t - x₀) ^ k / (k.factorial : ℝ)) :=
  isStoppedContinuous_comp_eval (h := fun u : ℝ ↦ (u - x₀) ^ k / (k.factorial : ℝ))
    (by fun_prop)

private lemma isStoppedContinuous_evalSigPoly (T x₀ : ℝ)
    {cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))}
    (hcs : ∀ p ∈ cs, SigAnalyticInv p.1 p.2) :
    IsStoppedContinuous T (evalSigPoly x₀ cs) := by
  rw [evalSigPoly_def]
  exact isStoppedContinuous_finset_sum Finset.univ fun i _ ↦
    isStoppedContinuous_mul (hcs _ (List.getElem_mem i.2) T).1
      (isStoppedContinuous_polyTerm T x₀ i.1)

private lemma isStoppedContinuous_sigStepHoriz (T x₀ : ℝ)
    {cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))}
    (hcs : ∀ p ∈ cs, SigAnalyticInv p.1 p.2) :
    IsStoppedContinuous T (sigStepHoriz x₀ cs) := by
  rw [sigStepHoriz_def]
  exact isStoppedContinuous_finset_sum Finset.univ fun i _ ↦
    isStoppedContinuous_mul (hcs _ (List.getElem_mem i.2) T).2.1
      (isStoppedContinuous_polyTerm T x₀ (i.1 + 1))

private lemma eq_of_hasVertDerivOn_zero {T : ℝ} {c : ℝ → (ℝ → ℝ) → ℝ}
    (hcna : IsNonAnticipative T c) (hc : HasVertDerivOn T c 0) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ → ℝ} (hx : IsCadlagIcc T x) (e : ℝ) :
    c t (vertPerturb t e x) = c t x := by
  have hfd : ∀ e₀ : ℝ, fderiv ℝ (fun u : ℝ ↦ c t (vertPerturb t u x)) e₀ = 0 := fun e₀ ↦
    (hc.hasFDerivAt_vertPerturb ht hx e₀).fderiv
  have hdiff : Differentiable ℝ (fun u : ℝ ↦ c t (vertPerturb t u x)) := fun e₀ ↦
    (hc.hasFDerivAt_vertPerturb ht hx e₀).differentiableAt
  have hconst := is_const_of_fderiv_eq_zero hdiff hfd e 0
  rwa [vertPerturb_zero, ← hcna.eq_stopPath ht hx] at hconst

private lemma hasDerivAt_polyTerm (a : ℝ) (n : ℕ) :
    HasDerivAt (fun e : ℝ ↦ (a + e) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (a ^ n / (n.factorial : ℝ)) 0 := by
  have hbase : HasDerivAt (fun e : ℝ ↦ a + e) 1 0 := (hasDerivAt_id 0).const_add a
  have hpow : HasDerivAt (fun e : ℝ ↦ (a + e) ^ (n + 1))
      ((↑(n + 1) : ℝ) * (a + 0) ^ n * 1) 0 :=
    hbase.pow (n + 1)
  have hdiv := hpow.div_const ((n + 1).factorial : ℝ)
  convert hdiv using 1
  rw [add_zero, mul_one, Nat.factorial_succ, Nat.cast_mul]
  have hpos : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma hasVertDerivOn_evalSigPoly_cons {T x₀ : ℝ}
    {p : (ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ)}
    {cs' : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))}
    (hcs : ∀ q ∈ p :: cs', SigAnalyticInv q.1 q.2) :
    HasVertDerivOn T (evalSigPoly x₀ (p :: cs'))
      (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (evalSigPoly x₀ cs' t x)) := by
  refine ⟨fun t ht x y hx hy heq ↦ ?_, fun t ht x hx ↦ ?_⟩
  · dsimp only
    congr 1
    exact (isStoppedContinuous_evalSigPoly T x₀
      (fun q hq ↦ hcs q (List.mem_cons_of_mem p hq))).isNonAnticipative t ht x y hx hy heq
  · rw [hasVertDerivAt_smulRight_iff]
    have hp0 := hcs p (List.mem_cons_self ..) T
    have hcongr : (fun e : ℝ ↦ evalSigPoly x₀ (p :: cs') t (vertPerturb t e x)) =
        fun e : ℝ ↦ p.1 t x + ∑ i : Fin cs'.length, cs'[i.1].1 t x *
          (((x t - x₀) + e) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ)) := by
      ext e
      rw [evalSigPoly_cons, eq_of_hasVertDerivOn_zero hp0.1.isNonAnticipative hp0.2.2.1 ht hx e]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi0 := hcs _ (List.mem_cons_of_mem p (List.getElem_mem i.2)) T
      simp only [Fin.getElem_fin, vertPerturb_self]
      rw [eq_of_hasVertDerivOn_zero hi0.1.isNonAnticipative hi0.2.2.1 ht hx e, add_sub_right_comm]
    rw [hcongr]
    have hsum : HasDerivAt (fun e : ℝ ↦ p.1 t x + ∑ i : Fin cs'.length, cs'[i.1].1 t x *
        (((x t - x₀) + e) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ)))
        (0 + ∑ i : Fin cs'.length, cs'[i.1].1 t x * ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ))) 0 :=
      (hasDerivAt_const 0 (p.1 t x)).add <| HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_polyTerm (x t - x₀) i.1).const_mul (cs'[i.1].1 t x)
    simpa only [zero_add, evalSigPoly_apply, Fin.getElem_fin] using hsum

private lemma hasHorizDerivOn_evalSigPoly {T x₀ : ℝ}
    {cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ))}
    (hcs : ∀ p ∈ cs, SigAnalyticInv p.1 p.2) :
    HasHorizDerivOn T (evalSigPoly x₀ cs)
      (fun t x ↦ ∑ i : Fin cs.length,
        cs[i.1].2 t x * ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ))) := by
  refine ⟨fun t ht x y hx hy heq ↦ ?_, fun t ht x hx ↦ ?_⟩
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hcs _ (List.getElem_mem i.2) T).2.1.isNonAnticipative t ht x y hx hy heq,
      heq ⟨ht.1, le_rfl⟩]
  · have hcongr : ∀ u ∈ Ici t, evalSigPoly x₀ cs u (stopPath t x) =
        ∑ i : Fin cs.length, cs[i.1].1 u (stopPath t x) *
          ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ)) :=
      fun u hu ↦ by
        simp only [evalSigPoly_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.getElem_fin, stopPath_eq_of_le hu]
    have hsum : HasDerivWithinAt (fun u ↦ ∑ i : Fin cs.length,
        cs[i.1].1 u (stopPath t x) * ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ)))
        (∑ i : Fin cs.length, cs[i.1].2 t x * ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ)))
        (Ioi t) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦
        ((hcs _ (List.getElem_mem i.2) T).2.2.2.2 t ht x hx).mul_const _
    exact hsum.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun u hu ↦
      hcongr u (le_of_lt hu)) (hcongr t le_rfl)

private lemma sigAnalyticInv_sigPolyList (x₀ : ℝ) (α : List Bool) :
    ∀ p ∈ sigPolyList x₀ α, SigAnalyticInv p.1 p.2 := by
  induction α using List.reverseRecOn with
  | nil =>
    intro p hp
    simp only [sigPolyList_nil, List.mem_singleton] at hp
    subst hp
    intro T
    exact ⟨isStoppedContinuous_const T 1, isStoppedContinuous_const T 0,
      hasVertDerivOn_const T 1, hasHorizDerivOn_const T 1⟩
  | append_singleton β b ih =>
    cases b
    · intro p hp
      simp only [sigPolyList_append_singleton, sigStepCoeffs_false, List.mem_singleton] at hp
      subst hp
      intro T
      have hFc := isStoppedContinuous_evalSigPoly T x₀ ih
      exact ⟨isStoppedContinuous_timeIntegralFunctional hFc, hFc,
        hasVertDerivOn_timeIntegralFunctional T _,
        hasHorizDerivOn_timeIntegralFunctional hFc⟩
    · intro p hp
      simp only [sigPolyList_append_singleton, sigStepCoeffs_true, List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro T
        have hdψ := isStoppedContinuous_sigStepHoriz T x₀ ih
        exact ⟨(isStoppedContinuous_timeIntegralFunctional hdψ).neg, hdψ.neg,
          by simpa only [neg_zero] using
            (hasVertDerivOn_timeIntegralFunctional (G := ℝ) T
              (sigStepHoriz x₀ (sigPolyList x₀ β))).neg,
          (hasHorizDerivOn_timeIntegralFunctional hdψ).neg⟩
      · exact ih p hp

theorem isStoppedContinuous_pathwiseSignatureFrom (T x₀ : ℝ) (α : List Bool) :
    IsStoppedContinuous T (pathwiseSignatureFrom x₀ α) := by
  rw [pathwiseSignatureFrom_def]
  exact isStoppedContinuous_evalSigPoly T x₀ (sigAnalyticInv_sigPolyList x₀ α)

theorem isStoppedContinuous_pathwiseSignature (T : ℝ) (α : List Bool) :
    IsStoppedContinuous T (pathwiseSignature α) := by
  refine ⟨isNonAnticipative_pathwiseSignature T α, fun t ht x hx ε hε ↦ ?_⟩
  have hsc := isStoppedContinuous_pathwiseSignatureFrom T 0 α
  obtain ⟨δ, hδ, hb⟩ := hsc.2 t ht (fun s ↦ x s - x 0) (hx.sub (IsCadlagIcc.const T (x 0))) ε hε
  refine ⟨δ / 2, half_pos hδ, fun t' ht' x' hx' hdist ↦ ?_⟩
  rw [pathwiseSignature_eq_zero_sub, pathwiseSignature_eq_zero_sub]
  refine hb t' ht' (fun s ↦ x' s - x' 0) (hx'.sub (IsCadlagIcc.const T (x' 0))) ?_
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsup : supDistIcc T (stopPath t (fun s ↦ x s - x 0))
      (stopPath t' (fun s ↦ x' s - x' 0)) ≤
      2 * supDistIcc T (stopPath t x) (stopPath t' x') := by
    refine (supDistIcc_le_iff hT ((hx.sub (IsCadlagIcc.const T (x 0))).stopPath t)
      ((hx'.sub (IsCadlagIcc.const T (x' 0))).stopPath t')).mpr fun u hu ↦ ?_
    simp only [stopPath_apply, Real.norm_eq_abs]
    have h1 := norm_sub_le_supDistIcc (hx.stopPath t) (hx'.stopPath t') hu
    have h2 := norm_sub_le_supDistIcc (hx.stopPath t) (hx'.stopPath t') (left_mem_Icc.mpr hT)
    simp only [stopPath_apply, min_eq_left ht.1, min_eq_left ht'.1, Real.norm_eq_abs] at h1 h2
    calc |(x (min u t) - x 0) - (x' (min u t') - x' 0)|
        = |(x (min u t) - x' (min u t')) - (x 0 - x' 0)| := by ring_nf
      _ ≤ |x (min u t) - x' (min u t')| + |x 0 - x' 0| := abs_sub _ _
      _ ≤ supDistIcc T (stopPath t x) (stopPath t' x') +
            supDistIcc T (stopPath t x) (stopPath t' x') := add_le_add h1 h2
      _ = 2 * supDistIcc T (stopPath t x) (stopPath t' x') := by ring
  rw [stoppedPathDist_def]
  calc supDistIcc T (stopPath t (fun s ↦ x s - x 0)) (stopPath t' (fun s ↦ x' s - x' 0)) + |t - t'|
      ≤ 2 * supDistIcc T (stopPath t x) (stopPath t' x') + 2 * |t - t'| :=
        add_le_add hsup (le_mul_of_one_le_left (abs_nonneg _) one_le_two)
    _ = 2 * stoppedPathDist T t x t' x' := by rw [stoppedPathDist_def]; ring
    _ < 2 * (δ / 2) := mul_lt_mul_of_pos_left hdist zero_lt_two
    _ = δ := mul_div_cancel₀ δ two_ne_zero

theorem hasHorizDerivOn_pathwiseSignatureFrom_nil (T x₀ : ℝ) :
    HasHorizDerivOn T (pathwiseSignatureFrom x₀ []) 0 := by
  have heq : pathwiseSignatureFrom x₀ [] = fun _ _ ↦ 1 := by ext t x; simp
  rw [heq]; exact hasHorizDerivOn_const T 1

theorem hasHorizDerivOn_pathwiseSignatureFrom_concat_false (T x₀ : ℝ) (β : List Bool) :
    HasHorizDerivOn T (pathwiseSignatureFrom x₀ (β ++ [false]))
      (pathwiseSignatureFrom x₀ β) := by
  have heq : pathwiseSignatureFrom x₀ (β ++ [false]) =
      timeIntegralFunctional (pathwiseSignatureFrom x₀ β) := by
    ext t x; exact pathwiseSignatureFrom_concat_false x₀ β t x
  rw [heq]
  exact hasHorizDerivOn_timeIntegralFunctional (isStoppedContinuous_pathwiseSignatureFrom T x₀ β)

private lemma sum_evalSigPoly_horiz_cons_cancel (x₀ : ℝ)
    (cs : List ((ℝ → (ℝ → ℝ) → ℝ) × (ℝ → (ℝ → ℝ) → ℝ)))
    (c : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (x : ℝ → ℝ) :
    (∑ i : Fin ((c, -sigStepHoriz x₀ cs) :: cs).length,
      ((c, -sigStepHoriz x₀ cs) :: cs)[i.1].2 t x *
        ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ))) = 0 := by
  simp only [Fin.sum_univ_succ, List.length_cons, List.getElem_cons_zero, Pi.neg_apply,
    Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    List.getElem_cons_succ, Fin.val_succ, sigStepHoriz_apply, Fin.getElem_fin]
  ring

theorem hasHorizDerivOn_pathwiseSignatureFrom_concat_true (T x₀ : ℝ) (β : List Bool) :
    HasHorizDerivOn T (pathwiseSignatureFrom x₀ (β ++ [true])) 0 := by
  have hinv := sigAnalyticInv_sigPolyList x₀ (β ++ [true])
  rw [sigPolyList_append_singleton, sigStepCoeffs_true] at hinv
  have h := hasHorizDerivOn_evalSigPoly (T := T) (x₀ := x₀) hinv
  have heq : (fun t x ↦ ∑ i : Fin (((-timeIntegralFunctional
        (sigStepHoriz x₀ (sigPolyList x₀ β)),
        -sigStepHoriz x₀ (sigPolyList x₀ β)) :: sigPolyList x₀ β)).length,
      ((-timeIntegralFunctional (sigStepHoriz x₀ (sigPolyList x₀ β)),
        -sigStepHoriz x₀ (sigPolyList x₀ β)) :: sigPolyList x₀ β)[i.1].2 t x *
        ((x t - x₀) ^ i.1 / (i.1.factorial : ℝ))) = 0 := by
    ext t x
    exact sum_evalSigPoly_horiz_cons_cancel x₀ (sigPolyList x₀ β) _ t x
  rw [heq] at h
  simpa only [pathwiseSignatureFrom_def, sigPolyList_append_singleton, sigStepCoeffs_true] using h

theorem hasVertDerivOn_pathwiseSignatureFrom_nil (T x₀ : ℝ) :
    HasVertDerivOn T (pathwiseSignatureFrom x₀ []) 0 := by
  have heq : pathwiseSignatureFrom x₀ [] = fun _ _ ↦ 1 := by ext t x; simp
  rw [heq]; exact hasVertDerivOn_const T 1

theorem hasVertDerivOn_pathwiseSignatureFrom_concat_false (T x₀ : ℝ) (β : List Bool) :
    HasVertDerivOn T (pathwiseSignatureFrom x₀ (β ++ [false])) 0 := by
  have heq : pathwiseSignatureFrom x₀ (β ++ [false]) =
      timeIntegralFunctional (pathwiseSignatureFrom x₀ β) := by
    ext t x; exact pathwiseSignatureFrom_concat_false x₀ β t x
  rw [heq]
  exact hasVertDerivOn_timeIntegralFunctional T _

theorem hasVertDerivOn_pathwiseSignatureFrom_concat_true (T x₀ : ℝ) (β : List Bool) :
    HasVertDerivOn T (pathwiseSignatureFrom x₀ (β ++ [true]))
      (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (pathwiseSignatureFrom x₀ β t x)) := by
  have hinv := sigAnalyticInv_sigPolyList x₀ (β ++ [true])
  rw [sigPolyList_append_singleton, sigStepCoeffs_true] at hinv
  have h := hasVertDerivOn_evalSigPoly_cons (T := T) (x₀ := x₀) hinv
  simpa only [pathwiseSignatureFrom_def, sigPolyList_append_singleton, sigStepCoeffs_true] using h

private lemma not_cons_suffix_append_cons {a b : Bool} (hab : a ≠ b) (δ γ : List Bool) :
    ¬ (a :: γ) <:+ (δ ++ b :: γ) := by
  intro ⟨p, hp⟩
  have hp' : (p ++ [a]) ++ γ = (δ ++ [b]) ++ γ := by simpa [List.append_assoc] using hp
  have hpa := List.append_cancel_right hp'
  have hrev := congrArg List.reverse hpa
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hrev
  exact hab hrev.1

private lemma smulRight_zero_eq :
    (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ → (ℝ → ℝ) → ℝ) t x)) = 0 := by
  ext t x; simp

private lemma pathwiseSignatureFromDeriv_hasHorizDerivOn (T x₀ : ℝ) (α γ : List Bool) :
    HasHorizDerivOn T (pathwiseSignatureFromDeriv x₀ α γ)
      (pathwiseSignatureFromDeriv x₀ α (false :: γ)) := by
  by_cases hγ : γ <:+ α
  · have hγ' := hγ
    obtain ⟨β, hβ⟩ := hγ'
    have htake : α.take (α.length - γ.length) = β := by
      have hlen : α.length - γ.length = β.length := by
        rw [← hβ, List.length_append, Nat.add_sub_cancel]
      rw [hlen, ← hβ, List.take_left]
    have hDγ : pathwiseSignatureFromDeriv x₀ α γ = pathwiseSignatureFrom x₀ β := by
      ext t x
      simp [pathwiseSignatureFromDeriv_apply, hγ, htake]
    rw [hDγ]
    induction β using List.reverseRecOn with
    | nil =>
      have hlen : ¬ (false :: γ) <:+ α := by
        intro hs
        have hl := hs.length_le
        rw [← hβ, List.nil_append, List.length_cons] at hl
        omega
      rw [pathwiseSignatureFromDeriv_of_not_suffix x₀ hlen]
      exact hasHorizDerivOn_pathwiseSignatureFrom_nil T x₀
    | append_singleton δ b _ =>
      cases b
      · have hα : α = δ ++ (false :: γ) := by rw [← hβ, List.append_assoc]; rfl
        rw [hα, pathwiseSignatureFromDeriv_append]
        exact hasHorizDerivOn_pathwiseSignatureFrom_concat_false T x₀ δ
      · have hα : α = δ ++ (true :: γ) := by rw [← hβ, List.append_assoc]; rfl
        have hns : ¬ (false :: γ) <:+ α := by
          rw [hα]; exact not_cons_suffix_append_cons Bool.false_ne_true δ γ
        rw [pathwiseSignatureFromDeriv_of_not_suffix x₀ hns]
        exact hasHorizDerivOn_pathwiseSignatureFrom_concat_true T x₀ δ
  · have hns : ¬ (false :: γ) <:+ α := fun h ↦ hγ ((List.suffix_cons false γ).trans h)
    rw [pathwiseSignatureFromDeriv_of_not_suffix x₀ hγ,
      pathwiseSignatureFromDeriv_of_not_suffix x₀ hns]
    exact HasHorizDerivOn.zero T

private lemma pathwiseSignatureFromDeriv_hasVertDerivOn (T x₀ : ℝ) (α γ : List Bool) :
    HasVertDerivOn T (pathwiseSignatureFromDeriv x₀ α γ)
      (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (pathwiseSignatureFromDeriv x₀ α (true :: γ) t x)) := by
  by_cases hγ : γ <:+ α
  · have hγ' := hγ
    obtain ⟨β, hβ⟩ := hγ'
    have htake : α.take (α.length - γ.length) = β := by
      have hlen : α.length - γ.length = β.length := by
        rw [← hβ, List.length_append, Nat.add_sub_cancel]
      rw [hlen, ← hβ, List.take_left]
    have hDγ : pathwiseSignatureFromDeriv x₀ α γ = pathwiseSignatureFrom x₀ β := by
      ext t x
      simp [pathwiseSignatureFromDeriv_apply, hγ, htake]
    rw [hDγ]
    induction β using List.reverseRecOn with
    | nil =>
      have hlen : ¬ (true :: γ) <:+ α := by
        intro hs
        have hl := hs.length_le
        rw [← hβ, List.nil_append, List.length_cons] at hl
        omega
      rw [pathwiseSignatureFromDeriv_of_not_suffix x₀ hlen, smulRight_zero_eq]
      exact hasVertDerivOn_pathwiseSignatureFrom_nil T x₀
    | append_singleton δ b _ =>
      cases b
      · have hα : α = δ ++ (false :: γ) := by rw [← hβ, List.append_assoc]; rfl
        have hns : ¬ (true :: γ) <:+ α := by
          rw [hα]; exact not_cons_suffix_append_cons Bool.false_ne_true.symm δ γ
        rw [pathwiseSignatureFromDeriv_of_not_suffix x₀ hns, smulRight_zero_eq]
        exact hasVertDerivOn_pathwiseSignatureFrom_concat_false T x₀ δ
      · have hα : α = δ ++ (true :: γ) := by rw [← hβ, List.append_assoc]; rfl
        rw [hα, pathwiseSignatureFromDeriv_append]
        exact hasVertDerivOn_pathwiseSignatureFrom_concat_true T x₀ δ
  · have hns : ¬ (true :: γ) <:+ α := fun h ↦ hγ ((List.suffix_cons true γ).trans h)
    rw [pathwiseSignatureFromDeriv_of_not_suffix x₀ hγ,
      pathwiseSignatureFromDeriv_of_not_suffix x₀ hns, smulRight_zero_eq]
    exact HasVertDerivOn.zero T

theorem hasDupireDerivs_pathwiseSignatureFrom (T : ℝ) (K L : ℕ) (x₀ : ℝ) (α : List Bool) :
    HasDupireDerivs T K L (pathwiseSignatureFrom x₀ α) (pathwiseSignatureFromDeriv x₀ α) := by
  rw [hasDupireDerivs_iff]
  refine ⟨pathwiseSignatureFromDeriv_nil x₀ α, fun γ _ _ ↦ ?_, fun γ _ _ ↦ ?_, fun γ _ _ ↦ ?_⟩
  · by_cases hγ : γ <:+ α
    · have hDγ : pathwiseSignatureFromDeriv x₀ α γ =
          pathwiseSignatureFrom x₀ (α.take (α.length - γ.length)) := by
        ext t x; simp [pathwiseSignatureFromDeriv_apply, hγ]
      rw [hDγ]
      exact isStoppedContinuous_pathwiseSignatureFrom T x₀ _
    · rw [pathwiseSignatureFromDeriv_of_not_suffix x₀ hγ]
      exact IsStoppedContinuous.zero T
  · exact pathwiseSignatureFromDeriv_hasHorizDerivOn T x₀ α γ
  · exact pathwiseSignatureFromDeriv_hasVertDerivOn T x₀ α γ

private lemma iterDupireDeriv_pathwiseSignatureFrom_of_le (T : ℝ) (x₀ : ℝ) (α γ : List Bool) :
    ∀ {t : ℝ} {x : ℝ → ℝ}, 0 ≤ t → IsCadlagIcc t x →
      iterDupireDeriv T γ (pathwiseSignatureFrom x₀ α) t x =
        pathwiseSignatureFromDeriv x₀ α γ t x := by
  induction γ with
  | nil => intro t x _ _; simp
  | cons b δ ih =>
    intro t x ht hx
    rw [iterDupireDeriv_cons]
    cases b
    · rw [singleDupireDeriv_false, horizDeriv_def]
      have hcongr : EqOn
          (fun u ↦ iterDupireDeriv T δ (pathwiseSignatureFrom x₀ α) u (stopPath t x))
          (fun u ↦ pathwiseSignatureFromDeriv x₀ α δ u (stopPath t x)) (Ioi t) :=
        fun u hu ↦ ih (ht.trans (le_of_lt hu)) (hx.stopPath_extend (T := u) ht)
      have heq_t : iterDupireDeriv T δ (pathwiseSignatureFrom x₀ α) t (stopPath t x) =
          pathwiseSignatureFromDeriv x₀ α δ t (stopPath t x) :=
        ih ht (hx.stopPath t)
      have hderiv_eq : derivWithin
          (fun u ↦ iterDupireDeriv T δ (pathwiseSignatureFrom x₀ α) u (stopPath t x)) (Ioi t) t =
          derivWithin
          (fun u ↦ pathwiseSignatureFromDeriv x₀ α δ u (stopPath t x)) (Ioi t) t :=
        derivWithin_congr hcongr heq_t
      have hstop_hd : derivWithin
          (fun u ↦ pathwiseSignatureFromDeriv x₀ α δ u (stopPath t x)) (Ioi t) t =
          horizDeriv (t + 1) (pathwiseSignatureFromDeriv x₀ α δ) t (stopPath t x) := by
        simp only [horizDeriv_def, stopPath_stopPath, min_self]
      rw [hderiv_eq, hstop_hd]
      have hhd := (hasDupireDerivs_pathwiseSignatureFrom (t + 1) (false :: δ).binaryZeroCount
        (false :: δ).binaryOneCount x₀ α).hasHorizDerivOn (α := δ) (by simp) (by simp)
      have ht_mem : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
      rw [hhd.horizDeriv_eq ht_mem (hx.stopPath_extend (T := t + 1) ht)]
      by_cases hfg : (false :: δ) <:+ α
      · simp only [pathwiseSignatureFromDeriv_apply, hfg, ↓reduceIte]
        exact pathwiseSignatureFrom_stopPath x₀ _ ht le_rfl x
      · simp [pathwiseSignatureFromDeriv_of_not_suffix x₀ hfg]
    · rw [singleDupireDeriv_true, unitVertDeriv_eq_deriv]
      have hcongr : (fun e : ℝ ↦ iterDupireDeriv T δ (pathwiseSignatureFrom x₀ α) t
            (vertPerturb t e x)) =
          fun e : ℝ ↦ pathwiseSignatureFromDeriv x₀ α δ t (vertPerturb t e x) :=
        funext fun e ↦ ih ht (hx.vertPerturb t e)
      rw [hcongr, ← unitVertDeriv_eq_deriv]
      have hvd := (hasDupireDerivs_pathwiseSignatureFrom t (true :: δ).binaryZeroCount
        (true :: δ).binaryOneCount x₀ α).hasVertDerivOn (α := δ) (by simp) (by simp)
      exact (hvd.2 t ⟨ht, le_rfl⟩ x hx).unitVertDeriv_eq_of_smulRight

theorem iterDupireDeriv_pathwiseSignatureFrom {T : ℝ} (x₀ : ℝ) (α γ : List Bool) {t : ℝ}
    (ht : t ∈ Icc 0 T) {x : ℝ → ℝ} (hx : IsCadlagIcc T x) :
    iterDupireDeriv T γ (pathwiseSignatureFrom x₀ α) t x =
      pathwiseSignatureFromDeriv x₀ α γ t x :=
  iterDupireDeriv_pathwiseSignatureFrom_of_le T x₀ α γ ht.1 (hx.mono ht.2)

theorem isDupireCClass_pathwiseSignatureFrom (T : ℝ) (K L : ℕ) (x₀ : ℝ) (α : List Bool) :
    IsDupireCClass T K L (pathwiseSignatureFrom x₀ α) := by
  rw [isDupireCClass_iff, hasDupireDerivs_iff]
  have hD := hasDupireDerivs_pathwiseSignatureFrom T K L x₀ α
  refine ⟨iterDupireDeriv_nil T _, fun γ h0 h1 ↦ ?_, fun γ h0 h1 ↦ ?_, fun γ h0 h1 ↦ ?_⟩
  · have hsc := hD.isStoppedContinuous h0 h1
    refine ⟨fun t ht x y hx hy heq ↦ ?_, fun t ht x hx ε hε ↦ ?_⟩
    · rw [iterDupireDeriv_pathwiseSignatureFrom x₀ α γ ht hx,
        iterDupireDeriv_pathwiseSignatureFrom x₀ α γ ht hy]
      exact hsc.1 t ht x y hx hy heq
    · obtain ⟨δ, hδ, hb⟩ := hsc.2 t ht x hx ε hε
      refine ⟨δ, hδ, fun t' ht' x' hx' hd ↦ ?_⟩
      rw [iterDupireDeriv_pathwiseSignatureFrom x₀ α γ ht hx,
        iterDupireDeriv_pathwiseSignatureFrom x₀ α γ ht' hx']
      exact hb t' ht' x' hx' hd
  · have hhd := hD.hasHorizDerivOn h0 h1
    refine ⟨fun t ht x y hx hy heq ↦ ?_, fun t ht x hx ↦ ?_⟩
    · rw [iterDupireDeriv_pathwiseSignatureFrom x₀ α (false :: γ) ht hx,
        iterDupireDeriv_pathwiseSignatureFrom x₀ α (false :: γ) ht hy]
      exact hhd.1 t ht x y hx hy heq
    · have hcongr : EqOn (fun u ↦ iterDupireDeriv T γ (pathwiseSignatureFrom x₀ α) u (stopPath t x))
          (fun u ↦ pathwiseSignatureFromDeriv x₀ α γ u (stopPath t x)) (Ioi t) := fun u hu ↦
        iterDupireDeriv_pathwiseSignatureFrom_of_le T x₀ α γ (ht.1.trans (le_of_lt hu))
          ((hx.mono ht.2.le).stopPath_extend (T := u) ht.1)
      rw [iterDupireDeriv_pathwiseSignatureFrom x₀ α (false :: γ) ⟨ht.1, ht.2.le⟩ hx]
      refine (hhd.2 t ht x hx).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hcongr) ?_
      rw [iterDupireDeriv_pathwiseSignatureFrom x₀ α γ ⟨ht.1, ht.2.le⟩ (hx.stopPath t)]
  · have hvd := hD.hasVertDerivOn h0 h1
    refine ⟨fun t ht x y hx hy heq ↦ ?_, fun t ht x hx ↦ ?_⟩
    · simp only [iterDupireDeriv_pathwiseSignatureFrom x₀ α (true :: γ) ht hx,
        iterDupireDeriv_pathwiseSignatureFrom x₀ α (true :: γ) ht hy]
      have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hvd.1 t ht x y hx hy heq)
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at h
      exact congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) h
    · rw [hasVertDerivAt_smulRight_iff,
        iterDupireDeriv_pathwiseSignatureFrom x₀ α (true :: γ) ht hx]
      have hcongr : (fun e : ℝ ↦ iterDupireDeriv T γ (pathwiseSignatureFrom x₀ α) t
            (vertPerturb t e x)) =
          fun e : ℝ ↦ pathwiseSignatureFromDeriv x₀ α γ t (vertPerturb t e x) :=
        funext fun e ↦ iterDupireDeriv_pathwiseSignatureFrom x₀ α γ ht (hx.vertPerturb t e)
      rw [hcongr]
      exact hasVertDerivAt_smulRight_iff.mp (hvd.2 t ht x hx)

theorem isDupireCSmooth_pathwiseSignatureFrom (T : ℝ) (x₀ : ℝ) (α : List Bool) :
    IsDupireCSmooth T (pathwiseSignatureFrom x₀ α) := by
  rw [isDupireCSmooth_iff]
  exact fun K L ↦ isDupireCClass_pathwiseSignatureFrom T K L x₀ α

theorem hasDupireDerivsPos_pathwiseSignature (T : ℝ) (K L : ℕ) (α : List Bool) :
    HasDupireDerivsPos T K L (pathwiseSignature α) (pathwiseSignatureDeriv α) := by
  rw [hasDupireDerivsPos_iff]
  refine ⟨pathwiseSignatureDeriv_nil α, fun γ _ _ ↦ ?_, fun γ _ _ ↦ ?_, fun γ _ _ ↦ ?_⟩
  · by_cases hγ : γ <:+ α
    · have hDγ : pathwiseSignatureDeriv α γ =
          pathwiseSignature (α.take (α.length - γ.length)) := by
        ext t x; simp [pathwiseSignatureDeriv_apply, hγ]
      rw [hDγ]
      exact isStoppedContinuous_pathwiseSignature T _
    · rw [pathwiseSignatureDeriv_of_not_suffix hγ]
      exact IsStoppedContinuous.zero T
  · have hna : IsNonAnticipative T (pathwiseSignatureDeriv α (false :: γ)) := by
      by_cases hfg : (false :: γ) <:+ α
      · have hDfg : pathwiseSignatureDeriv α (false :: γ) =
            pathwiseSignature (α.take (α.length - (false :: γ).length)) := by
          ext t x; simp [pathwiseSignatureDeriv_apply, hfg]
        rw [hDfg]
        exact isNonAnticipative_pathwiseSignature T _
      · rw [pathwiseSignatureDeriv_of_not_suffix hfg]
        exact IsNonAnticipative.zero T
    refine ⟨hna, fun t ht x hx ↦ ?_⟩
    have hhd := (hasDupireDerivs_pathwiseSignatureFrom T (false :: γ).binaryZeroCount
      (false :: γ).binaryOneCount (x 0) α).hasHorizDerivOn (α := γ) (by simp) (by simp)
    have h1 : (fun u ↦ pathwiseSignatureDeriv α γ u (stopPath t x)) =
        fun u ↦ pathwiseSignatureFromDeriv (x 0) α γ u (stopPath t x) := funext fun u ↦ by
      rw [pathwiseSignatureDeriv_eq_pathwiseSignatureFromDeriv, stopPath_eq_of_ge ht.1]
    rw [h1, pathwiseSignatureDeriv_eq_pathwiseSignatureFromDeriv]
    exact hhd.2 t ht x hx
  · have hna : IsNonAnticipative T
        (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (pathwiseSignatureDeriv α (true :: γ) t x)) := by
      intro t ht x y hx hy heq
      refine congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) ?_
      by_cases htg : (true :: γ) <:+ α
      · have hDtg : pathwiseSignatureDeriv α (true :: γ) =
            pathwiseSignature (α.take (α.length - (true :: γ).length)) := by
          ext s z; simp [pathwiseSignatureDeriv_apply, htg]
        rw [hDtg]
        exact isNonAnticipative_pathwiseSignature T _ t ht x y hx hy heq
      · simp [pathwiseSignatureDeriv_of_not_suffix htg]
    rw [hasVertDerivOnPos_iff]
    refine ⟨hna, fun t ht x hx ↦ ?_⟩
    have hvd := (hasDupireDerivs_pathwiseSignatureFrom T (true :: γ).binaryZeroCount
      (true :: γ).binaryOneCount (x 0) α).hasVertDerivOn (α := γ) (by simp) (by simp)
    rw [hasVertDerivAt_smulRight_iff, pathwiseSignatureDeriv_eq_pathwiseSignatureFromDeriv]
    have h1 : (fun e : ℝ ↦ pathwiseSignatureDeriv α γ t (vertPerturb t e x)) =
        fun e : ℝ ↦ pathwiseSignatureFromDeriv (x 0) α γ t (vertPerturb t e x) := funext fun e ↦ by
      rw [pathwiseSignatureDeriv_eq_pathwiseSignatureFromDeriv, vertPerturb_eq_left ht.1]
    rw [h1]
    exact hasVertDerivAt_smulRight_iff.mp (hvd.2 t (Ioc_subset_Icc_self ht) x hx)

end StoppedContinuityAndDupireDerivatives

/-! ### 3. Stratonovich Identification, Closed Forms, and Boundary Witnesses -/

section StratonovichAndClosedForms

/-- For any Föllmer quadratic-variation integrator `HasFollmerQuadVar x V T t l τ`, the
right-extension `pathwiseSignature (β ++ [true]) t x` is the pathwise Stratonovich integral of
`pathwiseSignature β` against `x` over `[0, t]`. -/
theorem hasPathwiseStratonovichIntegral_pathwiseSignature_concat_true
    {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*} {l : Filter κ} [l.NeBot]
    {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) (β : List Bool) :
    HasPathwiseStratonovichIntegral (pathwiseSignature β) x t l τ
      (pathwiseSignature (β ++ [true]) t x) := by
  have hD := hasDupireDerivsPos_pathwiseSignature T 1 2 (β ++ [true])
  have hint := hasPathwiseStratonovichIntegral_of_hasFollmerQuadVar hX
    (hD.nil_eq ▸ hD.isStoppedContinuous (α := []) (by simp) (by simp))
    (hD.isStoppedContinuous (α := [false]) (by simp) (by simp))
    (hD.isStoppedContinuous (α := [true]) (by simp) (by simp))
    (hD.isStoppedContinuous (α := [true, true]) (by simp) (by simp))
    (hD.nil_eq ▸ hD.hasHorizDerivOn (α := []) (by simp) (by simp))
    (hD.nil_eq ▸ hD.hasVertDerivOnPos (α := []) (by simp) (by simp))
    (hD.hasVertDerivOnPos (α := [true]) (by simp) (by simp))
  have hns : ¬ [false] <:+ (β ++ [true]) :=
    not_cons_suffix_append_cons Bool.false_ne_true β []
  have hval : pathwiseSignature (β ++ [true]) t (stopPath t x) -
      pathwiseSignature (β ++ [true]) 0 (stopPath 0 x) -
      ∫ s in (0 : ℝ)..t, pathwiseSignatureDeriv (β ++ [true]) [false] s (stopPath s x) =
      pathwiseSignature (β ++ [true]) t x := by
    rw [pathwiseSignature_stopPath _ hX.nonneg le_rfl x,
      pathwiseSignature_zero_time (List.append_ne_nil_of_right_ne_nil β (List.cons_ne_nil true [])),
      pathwiseSignatureDeriv_of_not_suffix hns]
    simp
  rw [pathwiseSignatureDeriv_append, hval] at hint
  exact hint

/-- Functional Stratonovich identity `S_{β 1}(t, x) = ∫₀ᵗ S_β(s, x) ∘ dx(s)` along a Föllmer
quadratic-variation partition family. -/
theorem pathwiseSignature_stratonovich_concat_true
    {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*} {l : Filter κ} [l.NeBot]
    {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) (β : List Bool) :
    pathwiseSignature (β ++ [true]) t x =
      pathwiseStratonovichIntegral (pathwiseSignature β) x t l τ :=
  (hasPathwiseStratonovichIntegral_pathwiseSignature_concat_true hX β).eq.symm

private lemma sigPolyList_replicate_true (x₀ : ℝ) (k : ℕ) :
    sigPolyList x₀ (List.replicate k true) =
      List.replicate k (0, 0) ++ [(fun _ _ ↦ 1, fun _ _ ↦ 0)] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', sigPolyList_append_singleton, sigStepCoeffs_true, ih]
    have hdψ : sigStepHoriz x₀
        (List.replicate k (0, 0) ++ [(fun _ _ ↦ 1, fun _ _ ↦ 0)]) = 0 := by
      ext t x
      rw [sigStepHoriz_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmem : (List.replicate k (0, 0) ++
          [(fun _ _ ↦ (1 : ℝ), fun _ _ ↦ (0 : ℝ))])[i.1] ∈
          List.replicate k (0, 0) ++ [(fun _ _ ↦ (1 : ℝ), fun _ _ ↦ (0 : ℝ))] :=
        List.getElem_mem i.2
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hmem
      have hz : (List.replicate k ((0 : ℝ → (ℝ → ℝ) → ℝ), (0 : ℝ → (ℝ → ℝ) → ℝ)) ++
          [(fun _ _ ↦ (1 : ℝ), fun _ _ ↦ (0 : ℝ))])[i.1].2 = 0 := by
        rcases hmem with ⟨_, h⟩ | h
        · rw [h]
        · rw [h]; rfl
      simp [hz]
    have hti : -timeIntegralFunctional
        (sigStepHoriz x₀ (List.replicate k (0, 0) ++ [(fun _ _ ↦ 1, fun _ _ ↦ 0)])) = 0 := by
      rw [hdψ]
      ext t x
      simp
    rw [hti, hdψ, neg_zero, List.replicate_succ, List.cons_append]

private lemma sum_replicate_zero_append_singleton (x₀ : ℝ) (k m : ℕ) (t : ℝ) (x : ℝ → ℝ) :
    (∑ i : Fin (List.replicate k ((0 : ℝ → (ℝ → ℝ) → ℝ), (0 : ℝ → (ℝ → ℝ) → ℝ)) ++
        [(fun _ _ ↦ 1, fun _ _ ↦ 0)]).length,
      (List.replicate k ((0 : ℝ → (ℝ → ℝ) → ℝ), (0 : ℝ → (ℝ → ℝ) → ℝ)) ++
        [(fun _ _ ↦ 1, fun _ _ ↦ 0)])[i.1].1 t x *
        ((x t - x₀) ^ (i.1 + m) / ((i.1 + m).factorial : ℝ))) =
      (x t - x₀) ^ (k + m) / ((k + m).factorial : ℝ) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, Fin.sum_univ_succ, List.length_cons,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, Pi.zero_apply, zero_mul, zero_add,
      List.getElem_cons_succ]
    simp only [show ∀ a : ℕ, a + 1 + m = a + (m + 1) from fun a ↦ by omega]
    exact ih (m + 1)

/-- Closed form for pure path words `true^k` with explicit basepoint `x₀`:
`pathwiseSignatureFrom x₀ (List.replicate k true) t x = (x t - x₀)^k / k!`. -/
theorem pathwiseSignatureFrom_replicate_true (x₀ : ℝ) (k : ℕ) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ (List.replicate k true) t x =
      (x t - x₀) ^ k / (k.factorial : ℝ) := by
  rw [pathwiseSignatureFrom_apply, sigPolyList_replicate_true, evalSigPoly_apply]
  simpa only [add_zero, Fin.getElem_fin] using sum_replicate_zero_append_singleton x₀ k 0 t x

/-- Closed form for pure path words `true^k`:
`pathwiseSignature (List.replicate k true) t x = (x t - x 0)^k / k!`. -/
theorem pathwiseSignature_replicate_true (k : ℕ) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature (List.replicate k true) t x = (x t - x 0) ^ k / (k.factorial : ℝ) :=
  pathwiseSignatureFrom_replicate_true (x 0) k t x

/-- Closed form for pure time words `false^k` with explicit basepoint `x₀`:
`pathwiseSignatureFrom x₀ (List.replicate k false) t x = t^k / k!`. -/
theorem pathwiseSignatureFrom_replicate_false (x₀ : ℝ) (k : ℕ) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ (List.replicate k false) t x = t ^ k / (k.factorial : ℝ) := by
  induction k generalizing t x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', pathwiseSignatureFrom_concat_false, timeIntegralFunctional_apply]
    simp_rw [ih]
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]

/-- Closed form for pure time words `false^k`:
`pathwiseSignature (List.replicate k false) t x = t^k / k!`. -/
theorem pathwiseSignature_replicate_false (k : ℕ) (t : ℝ) (x : ℝ → ℝ) :
    pathwiseSignature (List.replicate k false) t x = t ^ k / (k.factorial : ℝ) :=
  pathwiseSignatureFrom_replicate_false (x 0) k t x

private lemma pathwiseSignatureFrom_true_replicate_false_eq_iterIntervalIntegral
    (x₀ : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ → ℝ) :
    pathwiseSignatureFrom x₀ (true :: List.replicate (k + 1) false) t x =
      iterIntervalIntegral (k + 1) t (fun y ↦ x (y 0) - x₀) := by
  induction k generalizing t x with
  | zero =>
    rw [List.replicate_one, show ([true, false] : List Bool) = [true] ++ [false] from rfl,
      pathwiseSignatureFrom_concat_false, timeIntegralFunctional_apply, iterIntervalIntegral_one]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [pathwiseSignatureFrom_singleton_true, stopPath_eq_of_ge le_rfl]
  | succ k ih =>
    rw [List.replicate_succ', ← List.cons_append, pathwiseSignatureFrom_concat_false,
      timeIntegralFunctional_apply, iterIntervalIntegral_succ]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht] at hu
    rw [ih hu.1 (stopPath u x)]
    refine iterIntervalIntegral_congr hu.1 fun y hy ↦ ?_
    have hy0 : y 0 ≤ u := ((mem_orderedSimplex_iff.mp hy).2 0).2.le
    simp [Fin.snoc, min_eq_left hy0]

/-- Cauchy simplex formula for `true :: List.replicate (k + 1) false` with basepoint `x₀`:
`pathwiseSignatureFrom x₀ (true :: false^(k+1)) t x = ∫₀ᵗ (x(s) - x₀) (t - s)^k / k! ds`. -/
theorem pathwiseSignatureFrom_true_replicate_false (x₀ : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 t)) :
    pathwiseSignatureFrom x₀ (true :: List.replicate (k + 1) false) t x =
      ∫ s in (0 : ℝ)..t, (x s - x₀) * ((t - s) ^ k / (k.factorial : ℝ)) := by
  rw [pathwiseSignatureFrom_true_replicate_false_eq_iterIntervalIntegral x₀ k ht x]
  exact iterIntervalIntegral_first_coord_real ht (hx.sub continuousOn_const)

/-- Cauchy simplex formula for `true :: List.replicate (k + 1) false`:
`pathwiseSignature (true :: false^(k+1)) t x = ∫₀ᵗ (x(s) - x(0)) (t - s)^k / k! ds`. -/
theorem pathwiseSignature_true_replicate_false (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 t)) :
    pathwiseSignature (true :: List.replicate (k + 1) false) t x =
      ∫ s in (0 : ℝ)..t, (x s - x 0) * ((t - s) ^ k / (k.factorial : ℝ)) :=
  pathwiseSignatureFrom_true_replicate_false (x 0) k ht hx

/-- Non-triviality witness: on the linear path `x s = s` over `[0, 1]`, the signature component
`S_{10}` equals `1 / 2 ≠ 0`. -/
theorem exists_pathwiseSignature_ne_zero :
    ∃ (T : ℝ) (α : List Bool) (t : ℝ) (x : ℝ → ℝ),
      t ∈ Icc 0 T ∧ IsCadlagIcc T x ∧ pathwiseSignature α t x ≠ 0 := by
  refine ⟨1, [true, false], 1, id, ⟨zero_le_one, le_rfl⟩,
    ContinuousOn.isCadlagIcc (continuous_id.continuousOn (s := Icc 0 1)), ?_⟩
  have h := pathwiseSignature_true_replicate_false 0 zero_le_one
    (continuous_id.continuousOn (s := Icc 0 1))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, id_eq, sub_zero] at h
  change pathwiseSignature (true :: List.replicate (0 + 1) false) 1 id ≠ 0
  rw [h, integral_id, zero_pow two_ne_zero, one_pow, sub_zero]
  norm_num

/-- At `t = 0`, the vertical perturbation `vertPerturb 0 e x` moves `x 0` to `x 0 + e`, so the
anchored signature `pathwiseSignature [true] 0 (vertPerturb 0 e x)` vanishes identically and has
zero scalar vertical derivative at `t = 0`. -/
theorem unitVertDeriv_pathwiseSignature_singleton_true_zero (x : ℝ → ℝ) :
    unitVertDeriv (pathwiseSignature [true]) 0 x = 0 := by
  rw [unitVertDeriv_eq_deriv]
  have h : (fun e : ℝ ↦ pathwiseSignature [true] 0 (vertPerturb 0 e x)) = fun _ ↦ 0 := by
    ext e; simp
  rw [h, deriv_const']

/-- Boundary non-differentiability witness at `t = 0`: `pathwiseSignature [true]` fails to have
vertical derivative `(1).smulRight (pathwiseSignatureDeriv [true] [true] 0 x)` at `t = 0`,
showing that the `t ∈ (0, T]` restriction in `hasDupireDerivsPos_pathwiseSignature` is sharp. -/
theorem not_hasVertDerivAt_pathwiseSignature_singleton_true_zero (x : ℝ → ℝ) :
    ¬ HasVertDerivAt (pathwiseSignature [true])
      ((1 : ℝ →L[ℝ] ℝ).smulRight (pathwiseSignatureDeriv [true] [true] 0 x)) 0 x := by
  intro h
  have h1 := h.unitVertDeriv_eq_of_smulRight
  rw [unitVertDeriv_pathwiseSignature_singleton_true_zero] at h1
  have h2 : pathwiseSignatureDeriv [true] [true] 0 x = 1 := by
    have h' := congrFun (congrFun (pathwiseSignatureDeriv_append [] [true]) 0) x
    simpa only [List.nil_append, pathwiseSignature_nil] using h'
  linarith

end StratonovichAndClosedForms

end ProbabilityTheory
