/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# Multi-index `L^q` and supremum seminorms on Euclidean Schwartz space

This file equips the complex Schwartz space `𝓢(Fin m → ℝ, ℂ)` with multi-index monomial
multiplication operators, coordinate partial derivatives, multi-index supremum seminorms, and
multi-index `L^q` seminorms for `1 ≤ q < ∞`, and proves that both families generate the canonical
Schwartz Fréchet topology.

The main estimate bounds pointwise values of a Schwartz function by the `L^1` norm of its mixed
first-order partial derivative via an `m`-fold fundamental theorem of calculus, and then bounds
`L^1` norms by finite sums of weighted `L^q` seminorms via Hölder's inequality with the product
weight `∏ i, (1 + (y i)²)⁻¹`. Combining this with the Leibniz rule for monomials yields explicit
bounds of every multi-index supremum seminorm by a finite positive linear combination of
multi-index `L^q` seminorms.

## Main declarations

* `SchwartzBruhat.realMonomial`, `SchwartzBruhat.realMonomialNorm`: multi-index monomials and their
  pointwise norms on `Fin m → ℝ`.
* `SchwartzBruhat.euclidPartialDeriv`: multi-index partial derivative operator on
  `𝓢(Fin m → ℝ, ℂ)`.
* `SchwartzBruhat.euclidMonomialOp`: combined monomial-multiplication and partial-derivative
  operator `f ↦ x^γ ∂^β f` on `𝓢(Fin m → ℝ, ℂ)`.
* `SchwartzBruhat.euclidSupSeminorm`, `SchwartzBruhat.euclidLpSeminorm`: multi-index supremum and
  `L^q` seminorms (`1 ≤ q`) on `𝓢(Fin m → ℝ, ℂ)`.
* `SchwartzBruhat.norm_le_integral_euclidPartialDeriv_ones`: `m`-fold fundamental theorem of
  calculus bound `‖f x‖ ≤ ∫ ‖∂^(1,...,1) f‖`.
* `SchwartzBruhat.integral_norm_le_sum_euclidLpSeminorm`: weighted Hölder bound of `L^1` norms by
  multi-index `L^q` seminorms.
* `SchwartzBruhat.exists_euclidSupSeminorm_le_sum_euclidLpSeminorm` and
  `SchwartzBruhat.exists_norm_monomial_euclidPartialDeriv_le_sum_integral_rpow`: control of
  multi-index supremum seminorms and pointwise monomial-derivative products by multi-index `L^q`
  seminorms.
* `SchwartzBruhat.withSeminorms_euclidSupSeminorm` and
  `SchwartzBruhat.withSeminorms_euclidLpSeminorm`: both multi-index families generate the Schwartz
  topology on `𝓢(Fin m → ℝ, ℂ)`.
* `SchwartzBruhat.exists_nonzero_euclidSchwartz`, `SchwartzBruhat.euclidLpSeminorm_pos_of_ne_zero`:
  non-vacuity witnesses showing `𝓢(Fin m → ℝ, ℂ)` is nontrivial and `L^q` seminorms separate
  nonzero Schwartz functions.

## Source correspondence

* Euclidean Schwartz space $\mathcal{S}(\mathbb{R}^m)$: equivalence of multi-index supremum
  seminorms and multi-index $L^q$ seminorms ($1 \le q < \infty$) via multivariate fundamental
  theorem of calculus and Hölder estimates.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv NNReal ENNReal Topology

namespace SchwartzBruhat

section Monomials

variable {m : ℕ}

/-- The complex-valued multi-index monomial `x ↦ ∏ i, (x i) ^ γ i` on `Fin m → ℝ`. -/
def realMonomial (γ : Fin m → ℕ) (x : Fin m → ℝ) : ℂ :=
  ∏ i : Fin m, (x i : ℂ) ^ γ i

/-- The nonnegative real-valued multi-index monomial norm `x ↦ ∏ i, |x i| ^ γ i` on `Fin m → ℝ`. -/
def realMonomialNorm (γ : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, |x i| ^ γ i

/-- Definitional unfolding of `realMonomial`. -/
theorem realMonomial_def (γ : Fin m → ℕ) (x : Fin m → ℝ) :
    realMonomial γ x = ∏ i : Fin m, (x i : ℂ) ^ γ i := by
  rw [realMonomial]

/-- Definitional unfolding of `realMonomialNorm`. -/
theorem realMonomialNorm_def (γ : Fin m → ℕ) (x : Fin m → ℝ) :
    realMonomialNorm γ x = ∏ i : Fin m, |x i| ^ γ i := by
  rw [realMonomialNorm]

@[simp, grind =]
theorem realMonomial_zero (x : Fin m → ℝ) : realMonomial 0 x = 1 := by
  simp [realMonomial]

@[simp, grind =]
theorem realMonomial_add (γ₁ γ₂ : Fin m → ℕ) (x : Fin m → ℝ) :
    realMonomial (γ₁ + γ₂) x = realMonomial γ₁ x * realMonomial γ₂ x := by
  simp [realMonomial, pow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem realMonomial_single (i : Fin m) (k : ℕ) (x : Fin m → ℝ) :
    realMonomial (Pi.single i k) x = (x i : ℂ) ^ k := by
  classical
  simp [realMonomial, Pi.single_apply]

@[simp, grind =]
theorem norm_realMonomial (γ : Fin m → ℕ) (x : Fin m → ℝ) :
    ‖realMonomial γ x‖ = realMonomialNorm γ x := by
  simp [realMonomial, realMonomialNorm]

/-- Every multi-index monomial norm `realMonomialNorm γ x` is nonnegative. -/
theorem realMonomialNorm_nonneg (γ : Fin m → ℕ) (x : Fin m → ℝ) :
    0 ≤ realMonomialNorm γ x :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

@[simp, grind =]
theorem realMonomialNorm_zero (x : Fin m → ℝ) : realMonomialNorm 0 x = 1 := by
  simp [realMonomialNorm]

@[simp, grind =]
theorem realMonomialNorm_add (γ₁ γ₂ : Fin m → ℕ) (x : Fin m → ℝ) :
    realMonomialNorm (γ₁ + γ₂) x = realMonomialNorm γ₁ x * realMonomialNorm γ₂ x := by
  simp [realMonomialNorm, pow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem realMonomialNorm_single (i : Fin m) (k : ℕ) (x : Fin m → ℝ) :
    realMonomialNorm (Pi.single i k) x = |x i| ^ k := by
  classical
  simp [realMonomialNorm, Pi.single_apply]

/-- Every multi-index monomial on `Fin m → ℝ` has temperate growth. -/
theorem hasTemperateGrowth_realMonomial (γ : Fin m → ℕ) :
    (realMonomial γ).HasTemperateGrowth := by
  have hcoord (i : Fin m) :
      (fun x : Fin m → ℝ ↦ (x i : ℂ) ^ γ i).HasTemperateGrowth := by
    let L : (Fin m → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)
    have hlin : (fun x : Fin m → ℝ ↦ (x i : ℂ)).HasTemperateGrowth := by
      have heq : (fun x : Fin m → ℝ ↦ (x i : ℂ)) = ⇑L := rfl
      rw [heq]
      exact L.hasTemperateGrowth
    exact hlin.pow (γ i)
  have hprod :
      ∀ s : Finset (Fin m),
        (fun x : Fin m → ℝ ↦ ∏ i ∈ s, (x i : ℂ) ^ γ i).HasTemperateGrowth := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      simp [Function.HasTemperateGrowth.const]
    | insert a s ha ih =>
      have heq :
          (fun x : Fin m → ℝ ↦ ∏ i ∈ insert a s, (x i : ℂ) ^ γ i) =
            (fun x : Fin m → ℝ ↦ (x a : ℂ) ^ γ a * ∏ i ∈ s, (x i : ℂ) ^ γ i) := by
        ext x
        exact Finset.prod_insert ha
      rw [heq]
      exact (hcoord a).mul ih
  have heq : realMonomial γ = fun x : Fin m → ℝ ↦ ∏ i ∈ Finset.univ, (x i : ℂ) ^ γ i := by
    ext x
    rw [realMonomial]
  rw [heq]
  exact hprod Finset.univ

end Monomials

section PartialDerivatives

variable {m : ℕ}

private lemma foldl_commute_right {M : Type*} [Monoid M] (n : ℕ) (x : M) (b : Fin n → M)
    (hxb : ∀ j, Commute x (b j)) :
    Commute x (Fin.foldl n (fun acc i ↦ acc * b i) 1) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact (ih (fun i ↦ b i.castSucc) (fun i ↦ hxb i.castSucc)).mul_right (hxb (Fin.last n))

private lemma foldl_commute_mul {M : Type*} [Monoid M] (n : ℕ) (a b : Fin n → M)
    (haa : ∀ i j, Commute (a i) (a j)) (hab : ∀ i j, Commute (a i) (b j))
    (hbb : ∀ i j, Commute (b i) (b j)) :
    Fin.foldl n (fun acc i ↦ acc * a i) 1 * Fin.foldl n (fun acc i ↦ acc * b i) 1 =
      Fin.foldl n (fun acc i ↦ acc * (a i * b i)) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
    have hcomm : Commute (a (Fin.last n)) (Fin.foldl n (fun acc i ↦ acc * b i.castSucc) 1) :=
      foldl_commute_right n (a (Fin.last n)) (fun i ↦ b i.castSucc) (fun i ↦ hab _ _)
    calc
      (Fin.foldl n (fun acc i ↦ acc * a i.castSucc) 1 * a (Fin.last n)) *
          (Fin.foldl n (fun acc i ↦ acc * b i.castSucc) 1 * b (Fin.last n))
          = (Fin.foldl n (fun acc i ↦ acc * a i.castSucc) 1 *
              Fin.foldl n (fun acc i ↦ acc * b i.castSucc) 1) *
              (a (Fin.last n) * b (Fin.last n)) := by
            rw [mul_assoc, ← mul_assoc (a (Fin.last n)), hcomm.eq, mul_assoc, mul_assoc]
      _ = Fin.foldl n (fun acc i ↦ acc * (a i.castSucc * b i.castSucc)) 1 *
            (a (Fin.last n) * b (Fin.last n)) := by
            rw [ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
              (fun i j ↦ haa _ _) (fun i j ↦ hab _ _) (fun i j ↦ hbb _ _)]

private lemma foldl_one {M : Type*} [Monoid M] (n : ℕ) :
    Fin.foldl n (fun acc (_ : Fin n) ↦ acc * (1 : M)) (1 : M) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ_last, mul_one]
    exact ih

private lemma foldl_single {M : Type*} [Monoid M] {n : ℕ} (i₀ : Fin n) (x : M) :
    Fin.foldl n (fun acc (i : Fin n) ↦ acc * (if i = i₀ then x else 1)) 1 = x := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    refine Fin.lastCases ?_ ?_ i₀
    · simp only [↓reduceIte]
      have hcast :
          Fin.foldl n (fun acc (i : Fin n) ↦ acc * (if i.castSucc = Fin.last n then x else 1)) 1 =
            1 := by
        have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i ↦ (Fin.castSucc_lt_last i).ne
        have hfun :
            (fun acc (i : Fin n) ↦ acc * (if i.castSucc = Fin.last n then x else 1)) =
              fun acc (_ : Fin n) ↦ acc * (1 : M) := by
          funext acc i
          simp [hne i]
        rw [hfun]
        exact foldl_one n
      rw [hcast, one_mul]
    · intro j
      have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp only [hne, ↓reduceIte, mul_one]
      simpa [Fin.castSucc_inj] using ih j

private lemma clm_pow_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (T : E →L[ℂ] E) (k : ℕ) (x : E) :
    (T ^ k) x = T^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih, Function.iterate_succ_apply']

private lemma commute_lineDerivOpCLM (i j : Fin m) :
    Commute (LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ))
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single j 1 : Fin m → ℝ)) := by
  rw [Commute, SemiconjBy]
  ext f x
  change (∂_{(Pi.single i 1 : Fin m → ℝ)} (∂_{(Pi.single j 1 : Fin m → ℝ)} f)) x =
    (∂_{(Pi.single j 1 : Fin m → ℝ)} (∂_{(Pi.single i 1 : Fin m → ℝ)} f)) x
  rw [SchwartzMap.lineDerivOp_comm]

/-- The multi-index partial derivative operator `∂^β = ∏ᵢ ∂_{eᵢ}^{βᵢ}` on `𝓢(Fin m → ℝ, ℂ)`. -/
def euclidPartialDeriv (β : Fin m → ℕ) : 𝓢(Fin m → ℝ, ℂ) →L[ℂ] 𝓢(Fin m → ℝ, ℂ) :=
  Fin.foldl m
    (fun acc i ↦
      acc.comp ((LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ)) ^ β i))
    (ContinuousLinearMap.id ℂ _)

@[simp]
theorem euclidPartialDeriv_zero :
    euclidPartialDeriv (m := m) 0 = ContinuousLinearMap.id ℂ _ := by
  unfold euclidPartialDeriv
  simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
    foldl_one (M := 𝓢(Fin m → ℝ, ℂ) →L[ℂ] 𝓢(Fin m → ℝ, ℂ)) m

/-- Composition of multi-index partial derivative operators adds their multi-indices. -/
theorem euclidPartialDeriv_comp (β₁ β₂ : Fin m → ℕ) :
    (euclidPartialDeriv β₁).comp (euclidPartialDeriv β₂) = euclidPartialDeriv (β₁ + β₂) := by
  unfold euclidPartialDeriv
  change Fin.foldl m (fun acc i ↦ acc *
      ((LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ)) ^ β₁ i)) 1 *
    Fin.foldl m (fun acc i ↦ acc *
      ((LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ)) ^ β₂ i)) 1 =
    Fin.foldl m (fun acc i ↦ acc *
      ((LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ)) ^
        (β₁ i + β₂ i))) 1
  rw [foldl_commute_mul]
  · simp_rw [pow_add]
  · intro i j; exact (commute_lineDerivOpCLM i j).pow_pow _ _
  · intro i j; exact (commute_lineDerivOpCLM i j).pow_pow _ _
  · intro i j; exact (commute_lineDerivOpCLM i j).pow_pow _ _

/-- A single-coordinate multi-index partial derivative iterates the corresponding coordinate
directional derivative. -/
theorem euclidPartialDeriv_single (i : Fin m) (k : ℕ) (f : 𝓢(Fin m → ℝ, ℂ)) :
    euclidPartialDeriv (Pi.single i k) f =
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ))^[k] f := by
  classical
  have hclm :
      euclidPartialDeriv (Pi.single i k) =
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ)) ^ k := by
    unfold euclidPartialDeriv
    change Fin.foldl m
      (fun acc j ↦ acc *
        ((LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single j 1 : Fin m → ℝ)) ^
          (Pi.single i k j))) 1 = _
    have hfun :
        (fun acc (j : Fin m) ↦ acc *
          ((LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single j 1 : Fin m → ℝ)) ^
            (Pi.single i k j))) =
        (fun acc (j : Fin m) ↦ acc *
          (if j = i then
            (LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single i 1 : Fin m → ℝ)) ^ k
          else 1)) := by
      funext acc j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hfun]
    exact foldl_single i _
  rw [hclm]
  exact clm_pow_apply _ k f

private lemma euclidPartialDeriv_single_one (i : Fin m) (f : 𝓢(Fin m → ℝ, ℂ)) :
    euclidPartialDeriv (Pi.single i 1) f = ∂_{(Pi.single i 1 : Fin m → ℝ)} f := by
  simpa using euclidPartialDeriv_single i 1 f

private lemma exists_iteratedLineDerivOp_eq_euclidPartialDeriv (β : Fin m → ℕ) :
    ∃ v : Fin (∑ i, β i) → (Fin m → ℝ),
      (∀ j, ‖v j‖ ≤ 1) ∧ ∀ f : 𝓢(Fin m → ℝ, ℂ), euclidPartialDeriv β f = ∂^{v} f := by
  classical
  generalize hn : (∑ i, β i) = n
  induction n generalizing β with
  | zero =>
    have hβ : β = 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.mp hn i (Finset.mem_univ i)
    subst hβ
    refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun f ↦ ?_⟩
    simp
  | succ n ih =>
    have hne : ∃ i : Fin m, β i ≠ 0 := by
      by_contra h
      push Not at h
      have : ∑ i, β i = 0 := Finset.sum_eq_zero fun i _ ↦ h i
      omega
    obtain ⟨i₀, hi₀⟩ := hne
    let β' : Fin m → ℕ := Function.update β i₀ (β i₀ - 1)
    have hadd : (Pi.single i₀ 1 : Fin m → ℕ) + β' = β := by
      ext j
      by_cases hji : j = i₀
      · subst hji; simp [β']; omega
      · simp [β', hji]
    have hsum' : ∑ i, β' i = n := by
      have hsum_add : ∑ i, ((Pi.single i₀ 1 : Fin m → ℕ) + β') i = 1 + ∑ i, β' i := by
        rw [show (fun i ↦ ((Pi.single i₀ 1 : Fin m → ℕ) + β') i) =
            fun i ↦ (Pi.single i₀ 1 : Fin m → ℕ) i + β' i from rfl,
          Finset.sum_add_distrib]
        simp [Pi.single_apply]
      rw [hadd] at hsum_add
      omega
    obtain ⟨v', hv', hderiv'⟩ := ih β' hsum'
    refine ⟨Fin.cons (Pi.single i₀ 1 : Fin m → ℝ) v', ?_, fun f ↦ ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [Pi.norm_single]
      · intro k; exact hv' k
    · rw [← hadd, ← euclidPartialDeriv_comp, ContinuousLinearMap.comp_apply,
        euclidPartialDeriv_single_one, hderiv', LineDeriv.iteratedLineDerivOp_succ_left]
      simp

/-- Every multi-index partial derivative of order `∑ i, β i` is pointwise bounded by the operator
norm of the corresponding iterated Fréchet derivative. -/
theorem norm_euclidPartialDeriv_le_iteratedFDeriv (β : Fin m → ℕ) (f : 𝓢(Fin m → ℝ, ℂ))
    (x : Fin m → ℝ) :
    ‖euclidPartialDeriv β f x‖ ≤ ‖iteratedFDeriv ℝ (∑ i, β i) f x‖ := by
  obtain ⟨v, hv, hderiv⟩ := exists_iteratedLineDerivOp_eq_euclidPartialDeriv β
  rw [hderiv f, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  calc
    ‖iteratedFDeriv ℝ (∑ i, β i) f x v‖
        ≤ ‖iteratedFDeriv ℝ (∑ i, β i) f x‖ * ∏ j, ‖v j‖ :=
      ContinuousMultilinearMap.le_opNorm _ v
    _ ≤ ‖iteratedFDeriv ℝ (∑ i, β i) f x‖ * 1 := by
      gcongr
      exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg (v j)) (fun j _ ↦ hv j)
    _ = ‖iteratedFDeriv ℝ (∑ i, β i) f x‖ := mul_one _

private lemma iteratedLineDerivOp_single_eq_euclidPartialDeriv (k : ℕ) (σ : Fin k → Fin m)
    (f : 𝓢(Fin m → ℝ, ℂ)) :
    ∂^{fun j : Fin k ↦ (Pi.single (σ j) 1 : Fin m → ℝ)} f =
      euclidPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f := by
  classical
  induction k with
  | zero =>
    have hzero : (fun i : Fin m ↦ (Finset.univ.filter (fun j : Fin 0 ↦ σ j = i)).card) = 0 := by
      ext i; simp
    rw [hzero, euclidPartialDeriv_zero]
    simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    have htail :
        (Fin.tail fun j : Fin (k + 1) ↦ (Pi.single (σ j) 1 : Fin m → ℝ)) =
          fun j : Fin k ↦ (Pi.single (σ j.succ) 1 : Fin m → ℝ) := rfl
    rw [htail, ih (fun j ↦ σ j.succ), ← euclidPartialDeriv_single_one,
      ← ContinuousLinearMap.comp_apply, euclidPartialDeriv_comp]
    congr 2
    ext i
    rw [Pi.add_apply, Fin.card_filter_univ_succ]
    by_cases h : σ 0 = i
    · subst h; simp [add_comm]
    · simp [Ne.symm h, h]

/-- The operator norm of the `k`-th Fréchet derivative on `Fin m → ℝ` is bounded by the sum of the
norms of all `k`-th order coordinate partial derivatives. -/
theorem norm_iteratedFDeriv_le_sum_euclidPartialDeriv (k : ℕ) (f : 𝓢(Fin m → ℝ, ℂ))
    (x : Fin m → ℝ) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      ∑ σ : Fin k → Fin m,
        ‖euclidPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f x‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv_eq : v = fun j ↦ ∑ i : Fin m, (v j i) • (Pi.single i 1 : Fin m → ℝ) := by
    ext j l
    simp [Finset.sum_apply, Pi.single_apply]
  have hexpand :
      iteratedFDeriv ℝ k f x v =
        ∑ σ : Fin k → Fin m,
          (∏ j : Fin k, v j (σ j)) •
            iteratedFDeriv ℝ k f x (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ)) := by
    conv_lhs => rw [hv_eq]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact (iteratedFDeriv ℝ k f x).map_smul_univ (fun j ↦ v j (σ j))
      (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ))
  rw [hexpand]
  calc
    ‖∑ σ : Fin k → Fin m,
        (∏ j : Fin k, v j (σ j)) •
          iteratedFDeriv ℝ k f x (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ))‖
        ≤ ∑ σ : Fin k → Fin m,
            ‖(∏ j : Fin k, v j (σ j)) •
              iteratedFDeriv ℝ k f x (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ))‖ :=
      norm_sum_le _ _
    _ = ∑ σ : Fin k → Fin m,
          (∏ j : Fin k, |v j (σ j)|) *
            ‖euclidPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f x‖ := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod,
        ← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
        iteratedLineDerivOp_single_eq_euclidPartialDeriv]
    _ ≤ ∑ σ : Fin k → Fin m,
          (∏ j : Fin k, ‖v j‖) *
            ‖euclidPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f x‖ := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      gcongr
      exact norm_le_pi_norm (v _) (σ _)
    _ = (∑ σ : Fin k → Fin m,
          ‖euclidPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f x‖) *
          ∏ j : Fin k, ‖v j‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _

/-- The combined monomial-multiplication and partial-derivative operator
`f ↦ realMonomial γ * euclidPartialDeriv β f` on `𝓢(Fin m → ℝ, ℂ)`. -/
def euclidMonomialOp (γ β : Fin m → ℕ) : 𝓢(Fin m → ℝ, ℂ) →L[ℂ] 𝓢(Fin m → ℝ, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (realMonomial γ)).comp (euclidPartialDeriv β)

@[simp]
theorem euclidMonomialOp_apply (γ β : Fin m → ℕ) (f : 𝓢(Fin m → ℝ, ℂ)) (x : Fin m → ℝ) :
    euclidMonomialOp γ β f x = realMonomial γ x * euclidPartialDeriv β f x := by
  simp [euclidMonomialOp, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_realMonomial γ)]

end PartialDerivatives

section Seminorms

/-- Multi-index supremum seminorm `f ↦ sup_x |x^γ ∂^β f(x)|` on `𝓢(Fin m → ℝ, ℂ)`. -/
def euclidSupSeminorm (m : ℕ) (γ β : Fin m → ℕ) : Seminorm ℂ 𝓢(Fin m → ℝ, ℂ) :=
  (SchwartzMap.seminorm ℂ 0 0).comp (euclidMonomialOp γ β).toLinearMap

/-- Pointwise bound by a multi-index supremum seminorm. -/
theorem le_euclidSupSeminorm (m : ℕ) (γ β : Fin m → ℕ) (f : 𝓢(Fin m → ℝ, ℂ)) (x : Fin m → ℝ) :
    realMonomialNorm γ x * ‖euclidPartialDeriv β f x‖ ≤ euclidSupSeminorm m γ β f := by
  have h := SchwartzMap.norm_le_seminorm ℂ (euclidMonomialOp γ β f) x
  simpa [euclidSupSeminorm, norm_mul] using h

/-- Upper bound criterion for a multi-index supremum seminorm. -/
theorem euclidSupSeminorm_le_bound (m : ℕ) (γ β : Fin m → ℕ) (f : 𝓢(Fin m → ℝ, ℂ)) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ x : Fin m → ℝ, realMonomialNorm γ x * ‖euclidPartialDeriv β f x‖ ≤ C) :
    euclidSupSeminorm m γ β f ≤ C := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 0 (euclidMonomialOp γ β f) hC fun x ↦ ?_
  simpa [norm_mul] using h x

/-- Multi-index `L^q` seminorm `f ↦ ‖x^γ ∂^β f‖_{L^q(ℝ^m)}` on `𝓢(Fin m → ℝ, ℂ)` for `1 ≤ q`. -/
def euclidLpSeminorm (m : ℕ) {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) :
    Seminorm ℂ 𝓢(Fin m → ℝ, ℂ) :=
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  (normSeminorm ℂ (Lp ℂ (ENNReal.ofReal q) (volume : Measure (Fin m → ℝ)))).comp
    ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) volume).comp (euclidMonomialOp γ β)).toLinearMap

theorem euclidLpSeminorm_apply (m : ℕ) {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ)
    (f : 𝓢(Fin m → ℝ, ℂ)) :
    euclidLpSeminorm m hq γ β f =
      ENNReal.toReal (eLpNorm (euclidMonomialOp γ β f) (ENNReal.ofReal q) volume) := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  change ‖(euclidMonomialOp γ β f).toLp (ENNReal.ofReal q) volume‖ = _
  exact SchwartzMap.norm_toLp

/-- Integral formula for the multi-index `L^q` seminorm on `𝓢(Fin m → ℝ, ℂ)` for `1 ≤ q`. -/
theorem euclidLpSeminorm_eq_integral_rpow (m : ℕ) {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ)
    (f : 𝓢(Fin m → ℝ, ℂ)) :
    euclidLpSeminorm m hq γ β f =
      (∫ x : Fin m → ℝ, (realMonomialNorm γ x * ‖euclidPartialDeriv β f x‖) ^ q) ^ q⁻¹ := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp₁ : ENNReal.ofReal q ≠ 0 := by simp [hqpos]
  have hp₂ : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  change ‖(euclidMonomialOp γ β f).toLp (ENNReal.ofReal q) volume‖ = _
  rw [SchwartzMap.norm_toLp' hp₁ hp₂, ENNReal.toReal_ofReal hqpos.le]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp

end Seminorms

section FTCAndHolder

private lemma norm_le_integral_deriv_oneDim (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ‖g t‖ ≤ ∫ s : ℝ, ‖deriv g s‖ := by
  have htend : Tendsto g atBot (𝓝 0) :=
    g.tendsto_cocompact.mono_left _root_.atBot_le_cocompact
  have hint : Integrable (deriv g) volume :=
    (SchwartzMap.derivCLM ℂ ℂ g).integrable
  have hftc : ∫ s in Set.Iic t, deriv g s = g t := by
    simpa using integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ ↦ g.hasDerivAt s)
      hint.integrableOn htend
  calc
    ‖g t‖ = ‖∫ s in Set.Iic t, deriv g s‖ := by rw [hftc]
    _ ≤ ∫ s in Set.Iic t, ‖deriv g s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, ‖deriv g s‖ :=
      setIntegral_le_integral hint.norm (.of_forall fun _ ↦ norm_nonneg _)

private def finConsCLE (m : ℕ) : (ℝ × (Fin m → ℝ)) ≃L[ℝ] (Fin (m + 1) → ℝ) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  left_inv p := by
    ext
    · simp
    · simp
  right_inv z := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · simpa using continuous_fst
    · intro j
      exact (continuous_apply j).comp continuous_snd
  continuous_invFun := by
    refine (continuous_apply 0).prodMk ?_
    exact continuous_pi fun j ↦ continuous_apply j.succ

private lemma finConsCLE_apply (m : ℕ) (s : ℝ) (y : Fin m → ℝ) :
    finConsCLE m (s, y) = Fin.cons s y :=
  rfl

private lemma deriv_slice_first {m : ℕ} (f : 𝓢(Fin (m + 1) → ℝ, ℂ)) (y : Fin m → ℝ) (s : ℝ) :
    deriv (fun t : ℝ ↦ f (Fin.cons t y)) s =
      ∂_{(Pi.single 0 1 : Fin (m + 1) → ℝ)} f (Fin.cons s y) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : Fin m → ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have h2 := (finConsCLE m).hasFDerivAt.comp_hasDerivAt s h1
  have hcomp := (f.hasFDerivAt (Fin.cons s y)).comp_hasDerivAt s h2
  have heq :
      (finConsCLE m).toContinuousLinearMap ((1 : ℝ), (0 : Fin m → ℝ)) =
        (Pi.single 0 1 : Fin (m + 1) → ℝ) := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [finConsCLE_apply]
  have hfun : (⇑f ∘ (⇑(finConsCLE m) ∘ fun t : ℝ ↦ (t, y))) = fun t : ℝ ↦ f (Fin.cons t y) := by
    ext t; rfl
  rw [hfun, heq] at hcomp
  rw [hcomp.deriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma lineDerivOp_sliceRight_finCons {m : ℕ} (f : 𝓢(Fin (m + 1) → ℝ, ℂ))
    (s : ℝ) (j : Fin m) (y : Fin m → ℝ) :
    ∂_{(Pi.single j 1 : Fin m → ℝ)}
      (SchwartzMap.sliceRightCLM ℂ s
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finConsCLE m) f)) y =
    ∂_{(Pi.single j.succ 1 : Fin (m + 1) → ℝ)} f (Fin.cons s y) := by
  let F : 𝓢(ℝ × (Fin m → ℝ), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finConsCLE m) f
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hslice :
      fderiv ℝ (SchwartzMap.sliceRightCLM ℂ s F) y =
        (fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)) := by
    have h := SchwartzMap.iteratedFDeriv_sliceRightCLM (𝕜 := ℂ) F s 1 y
    ext v
    have hv := congrArg (fun L ↦ L (fun _ : Fin 1 ↦ v)) h
    simpa [iteratedFDeriv_one_apply] using hv
  have hF :
      fderiv ℝ F (s, y) =
        (fderiv ℝ f (finConsCLE m (s, y))).comp (finConsCLE m).toContinuousLinearMap :=
    ((f.hasFDerivAt (finConsCLE m (s, y))).comp (s, y) (finConsCLE m).hasFDerivAt).fderiv
  rw [hslice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hF,
    ContinuousLinearMap.comp_apply, finConsCLE_apply]
  congr 1
  change finConsCLE m (0, (Pi.single j 1 : Fin m → ℝ)) = (Pi.single j.succ 1 : Fin (m + 1) → ℝ)
  rw [finConsCLE_apply]
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro k; simp [Pi.single_apply]

private lemma euclidPartialDeriv_sliceRight_finCons {m : ℕ} (β : Fin m → ℕ)
    (f : 𝓢(Fin (m + 1) → ℝ, ℂ)) (s : ℝ) (y : Fin m → ℝ) :
    euclidPartialDeriv β
      (SchwartzMap.sliceRightCLM ℂ s
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finConsCLE m) f)) y =
    euclidPartialDeriv (Fin.cons 0 β) f (Fin.cons s y) := by
  classical
  generalize hn : (∑ j, β j) = n
  induction n generalizing β f with
  | zero =>
    have hβ : β = 0 := by
      ext j
      exact Finset.sum_eq_zero_iff.mp hn j (Finset.mem_univ j)
    subst hβ
    have hcons : (Fin.cons 0 (0 : Fin m → ℕ)) = (0 : Fin (m + 1) → ℕ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hcons, euclidPartialDeriv_zero, euclidPartialDeriv_zero]
    simp [finConsCLE_apply]
  | succ n ih =>
    have hne : ∃ j : Fin m, β j ≠ 0 := by
      by_contra h
      push Not at h
      have : ∑ j, β j = 0 := Finset.sum_eq_zero fun j _ ↦ h j
      omega
    obtain ⟨j₀, hj₀⟩ := hne
    let β' : Fin m → ℕ := Function.update β j₀ (β j₀ - 1)
    have hadd : β' + (Pi.single j₀ 1 : Fin m → ℕ) = β := by
      ext j
      by_cases hjj : j = j₀
      · subst hjj; simp [β']; omega
      · simp [β', hjj]
    have hsum' : ∑ j, β' j = n := by
      have hsum_add : ∑ j, (β' + (Pi.single j₀ 1 : Fin m → ℕ)) j = ∑ j, β' j + 1 := by
        rw [show (fun j ↦ (β' + (Pi.single j₀ 1 : Fin m → ℕ)) j) =
            fun j ↦ β' j + (Pi.single j₀ 1 : Fin m → ℕ) j from rfl,
          Finset.sum_add_distrib]
        simp [Pi.single_apply]
      rw [hadd] at hsum_add
      omega
    have hslice_eq :
        ∂_{(Pi.single j₀ 1 : Fin m → ℝ)}
          (SchwartzMap.sliceRightCLM ℂ s
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finConsCLE m) f)) =
        SchwartzMap.sliceRightCLM ℂ s
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finConsCLE m)
            (∂_{(Pi.single j₀.succ 1 : Fin (m + 1) → ℝ)} f)) := by
      ext z
      rw [lineDerivOp_sliceRight_finCons]
      simp [finConsCLE_apply]
    have hcons_add :
        Fin.cons 0 β' + (Pi.single j₀.succ 1 : Fin (m + 1) → ℕ) = Fin.cons 0 β := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro k
        have hk := congrFun hadd k
        simpa [Pi.single_apply] using hk
    conv_lhs => rw [← hadd]
    rw [← euclidPartialDeriv_comp, ContinuousLinearMap.comp_apply,
      euclidPartialDeriv_single_one, hslice_eq,
      ih β' (∂_{(Pi.single j₀.succ 1 : Fin (m + 1) → ℝ)} f) hsum',
      ← euclidPartialDeriv_single_one, ← ContinuousLinearMap.comp_apply,
      euclidPartialDeriv_comp, hcons_add]

/-- The `m`-fold fundamental theorem of calculus bound on Euclidean Schwartz space:
`‖f x‖ ≤ ∫ y, ‖∂^(1,...,1) f y‖`. -/
theorem norm_le_integral_euclidPartialDeriv_ones (m : ℕ) (f : 𝓢(Fin m → ℝ, ℂ))
    (x : Fin m → ℝ) :
    ‖f x‖ ≤ ∫ y : Fin m → ℝ, ‖euclidPartialDeriv (fun _ ↦ 1) f y‖ := by
  induction m with
  | zero =>
    have hones : (fun _ : Fin 0 ↦ (1 : ℕ)) = 0 := Subsingleton.elim _ _
    rw [hones, euclidPartialDeriv_zero, ContinuousLinearMap.id_apply, integral_unique]
    have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
      rw [MeasureTheory.volume_pi]
      simp
    rw [measureReal_def, hvol, ENNReal.toReal_one, one_smul,
      Subsingleton.elim x (@default (Fin 0 → ℝ) Unique.instInhabited)]
  | succ m ih =>
    let eSwap : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      (ContinuousLinearEquiv.prodComm ℝ (Fin m → ℝ) ℝ).trans (finConsCLE m)
    let g : 𝓢(ℝ, ℂ) :=
      SchwartzMap.sliceRightCLM ℂ (Fin.tail x)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eSwap f)
    have hg_apply (s : ℝ) : g s = f (Fin.cons s (Fin.tail x)) := by
      simp [g, eSwap, finConsCLE_apply]
    have hg_deriv (s : ℝ) :
        deriv g s = ∂_{(Pi.single 0 1 : Fin (m + 1) → ℝ)} f (Fin.cons s (Fin.tail x)) := by
      have hfun : (g : ℝ → ℂ) = fun t ↦ f (Fin.cons t (Fin.tail x)) := funext hg_apply
      rw [hfun]
      exact deriv_slice_first f (Fin.tail x) s
    let f₀ : 𝓢(Fin (m + 1) → ℝ, ℂ) := ∂_{(Pi.single 0 1 : Fin (m + 1) → ℝ)} f
    have hstep1 : ‖f x‖ ≤ ∫ s : ℝ, ‖f₀ (Fin.cons s (Fin.tail x))‖ := by
      have hgx : g (x 0) = f x := by
        rw [hg_apply, Fin.cons_self_tail]
      rw [← hgx]
      simpa [hg_deriv, f₀] using norm_le_integral_deriv_oneDim g (x 0)
    have hstep2 (s : ℝ) :
        ‖f₀ (Fin.cons s (Fin.tail x))‖ ≤
          ∫ y : Fin m → ℝ, ‖euclidPartialDeriv (fun _ ↦ 1) f (Fin.cons s y)‖ := by
      let slice : 𝓢(Fin m → ℝ, ℂ) :=
        SchwartzMap.sliceRightCLM ℂ s
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finConsCLE m) f₀)
      have hslice_apply (y : Fin m → ℝ) : slice y = f₀ (Fin.cons s y) := by
        simp [slice, finConsCLE_apply]
      have hslice_deriv (y : Fin m → ℝ) :
          euclidPartialDeriv (fun _ ↦ 1) slice y =
            euclidPartialDeriv (fun _ ↦ 1) f (Fin.cons s y) := by
        rw [euclidPartialDeriv_sliceRight_finCons (fun _ ↦ 1) f₀ s y]
        have hf₀_eq : f₀ = euclidPartialDeriv (Pi.single 0 1) f :=
          (euclidPartialDeriv_single_one 0 f).symm
        rw [hf₀_eq, ← ContinuousLinearMap.comp_apply, euclidPartialDeriv_comp]
        have hones :
            Fin.cons 0 (fun _ : Fin m ↦ (1 : ℕ)) + (Pi.single 0 1 : Fin (m + 1) → ℕ) =
              fun _ : Fin (m + 1) ↦ 1 := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [hones]
      simpa [hslice_apply, hslice_deriv] using ih slice (Fin.tail x)
    have hint_lhs : Integrable (fun s : ℝ ↦ ‖f₀ (Fin.cons s (Fin.tail x))‖) volume := by
      have h := ((SchwartzMap.derivCLM ℂ ℂ g).integrable (μ := volume)).norm
      simpa [hg_deriv, f₀] using h
    have hint_prod :
        Integrable (fun p : ℝ × (Fin m → ℝ) ↦
          ‖euclidPartialDeriv (fun _ ↦ 1) f (Fin.cons p.1 p.2)‖)
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
      have h := ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finConsCLE m)
        (euclidPartialDeriv (fun _ ↦ 1) f)).integrable
          (μ := (volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))).norm
      exact h.congr (.of_forall fun p ↦ rfl)
    have hstep3 :
        ∫ s : ℝ, ‖f₀ (Fin.cons s (Fin.tail x))‖ ≤
          ∫ s : ℝ, ∫ y : Fin m → ℝ, ‖euclidPartialDeriv (fun _ ↦ 1) f (Fin.cons s y)‖ :=
      integral_mono hint_lhs hint_prod.integral_prod_left hstep2
    have hstep4 :
        ∫ s : ℝ, ∫ y : Fin m → ℝ, ‖euclidPartialDeriv (fun _ ↦ 1) f (Fin.cons s y)‖ =
          ∫ z : Fin (m + 1) → ℝ, ‖euclidPartialDeriv (fun _ ↦ 1) f z‖ := by
      rw [← integral_prod _ hint_prod]
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact hstep1.trans (hstep3.trans_eq hstep4)

private lemma invOneAddSqWeight_memLp_and_bound (m : ℕ) {q' : ℝ} (hq' : 1 < q') :
    MemLp (fun y : Fin m → ℝ ↦ ∏ i : Fin m, (1 + y i ^ 2)⁻¹) (ENNReal.ofReal q') volume ∧
      (∫ y : Fin m → ℝ, (∏ i : Fin m, (1 + y i ^ 2)⁻¹) ^ q') ^ (1 / q') ≤
        (Real.pi ^ m) ^ (1 / q') := by
  have hq'pos : 0 < q' := lt_trans zero_lt_one hq'
  let w : (Fin m → ℝ) → ℝ := fun y ↦ ∏ i : Fin m, (1 + y i ^ 2)⁻¹
  have hw_pos (y : Fin m → ℝ) : 0 < w y := Finset.prod_pos fun i _ ↦ by positivity
  have hw_le_one (y : Fin m → ℝ) : w y ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i _ ↦
      inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y i)])
  have hw_cont : Continuous w := by
    unfold w
    fun_prop (disch := intro y; positivity)
  have hw_int : Integrable w volume := by
    rw [MeasureTheory.volume_pi]
    simpa [w] using Integrable.fintype_prod
      (f := fun (_ : Fin m) (t : ℝ) ↦ (1 + t ^ 2)⁻¹)
      (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_inv_one_add_sq)
  have hw_integral : ∫ y : Fin m → ℝ, w y = Real.pi ^ m := by
    have h := integral_fintype_prod_volume_eq_pow (ι := Fin m) (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
    simpa [w, integral_univ_inv_one_add_sq] using h
  have hw_rpow_le (y : Fin m → ℝ) : w y ^ q' ≤ w y := by
    calc
      w y ^ q' ≤ w y ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (hw_pos y) (hw_le_one y) hq'.le
      _ = w y := Real.rpow_one _
  have hw_rpow_int : Integrable (fun y : Fin m → ℝ ↦ ‖w y‖ ^ q') volume := by
    refine hw_int.mono' ?_ (.of_forall fun y ↦ ?_)
    · exact (hw_cont.norm.rpow_const fun _ ↦ Or.inr hq'pos.le).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hw_pos y).le]
      exact hw_rpow_le y
  have hw_memLp : MemLp w (ENNReal.ofReal q') volume := by
    have hiff := integrable_norm_rpow_iff (μ := (volume : Measure (Fin m → ℝ)))
      (p := ENNReal.ofReal q') hw_cont.aestronglyMeasurable (by simp [hq'pos])
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq'pos.le] at hiff
    exact hiff.mp hw_rpow_int
  have hw_int_bound : (∫ y : Fin m → ℝ, w y ^ q') ^ (1 / q') ≤ (Real.pi ^ m) ^ (1 / q') := by
    refine Real.rpow_le_rpow (integral_nonneg fun y ↦ by positivity) ?_ (by positivity)
    rw [← hw_integral]
    refine integral_mono ?_ hw_int hw_rpow_le
    refine hw_rpow_int.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hw_pos y).le]
  exact ⟨hw_memLp, hw_int_bound⟩

private lemma prod_one_add_sq_mul_norm_eLpNorm_le (m : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (h : 𝓢(Fin m → ℝ, ℂ)) :
    MemLp (fun y : Fin m → ℝ ↦ (∏ i : Fin m, (1 + y i ^ 2)) * ‖h y‖) (ENNReal.ofReal q) volume ∧
      (∫ y : Fin m → ℝ, ((∏ i : Fin m, (1 + y i ^ 2)) * ‖h y‖) ^ q) ^ (1 / q) ≤
        ∑ S : Finset (Fin m), euclidLpSeminorm m hq (fun i ↦ if i ∈ S then 2 else 0) 0 h := by
  classical
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let W : (Fin m → ℝ) → ℝ := fun y ↦ ∏ i : Fin m, (1 + y i ^ 2)
  let γS : Finset (Fin m) → Fin m → ℕ := fun S i ↦ if i ∈ S then 2 else 0
  have hW_expand (y : Fin m → ℝ) :
      W y * ‖h y‖ = ∑ S : Finset (Fin m), ‖euclidMonomialOp (γS S) 0 h y‖ := by
    have hprod : W y = ∑ S : Finset (Fin m), realMonomialNorm (γS S) y := by
      simp only [W, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [realMonomialNorm, γS]
      have hsplit : (∏ i : Fin m, |y i| ^ (if i ∈ S then 2 else 0)) = ∏ i ∈ S, |y i| ^ 2 := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S)]
        have h1 : Finset.univ.filter (fun i : Fin m ↦ i ∈ S) = S := by ext i; simp
        have h2 :
            ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ S),
              |y i| ^ (if i ∈ S then 2 else 0) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        rw [h1, h2, mul_one]
        refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      rw [hsplit]
      refine Finset.prod_congr rfl fun i _ ↦ by simp [sq_abs]
    rw [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ by simp
  have hg_memLp : MemLp (fun y : Fin m → ℝ ↦ W y * ‖h y‖) (ENNReal.ofReal q) volume := by
    have hsum :
        MemLp (fun y : Fin m → ℝ ↦ ∑ S : Finset (Fin m), ‖euclidMonomialOp (γS S) 0 h y‖)
          (ENNReal.ofReal q) volume :=
      memLp_finsetSum Finset.univ fun S _ ↦
        ((euclidMonomialOp (γS S) 0 h).memLp (ENNReal.ofReal q) volume).norm
    have heq :
        (fun y : Fin m → ℝ ↦ ∑ S : Finset (Fin m), ‖euclidMonomialOp (γS S) 0 h y‖) =
          fun y : Fin m → ℝ ↦ W y * ‖h y‖ := funext fun y ↦ (hW_expand y).symm
    rw [← heq]
    exact hsum
  refine ⟨hg_memLp, ?_⟩
  have h_eq :
      (∫ y : Fin m → ℝ, (W y * ‖h y‖) ^ q) ^ (1 / q) =
        ENNReal.toReal
          (eLpNorm (fun y : Fin m → ℝ ↦ W y * ‖h y‖) (ENNReal.ofReal q) volume) := by
    rw [hg_memLp.eLpNorm_eq_integral_rpow_norm (by simp [hqpos]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hqpos.le, ENNReal.toReal_ofReal (by positivity), one_div]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hWnn : 0 ≤ W y := Finset.prod_nonneg fun i _ ↦ by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hWnn (norm_nonneg _))]
  rw [h_eq]
  have htri :
      eLpNorm (fun y : Fin m → ℝ ↦ W y * ‖h y‖) (ENNReal.ofReal q) volume ≤
        ∑ S : Finset (Fin m),
          eLpNorm (fun y : Fin m → ℝ ↦ ‖euclidMonomialOp (γS S) 0 h y‖)
            (ENNReal.ofReal q) volume := by
    have hfun :
        (fun y : Fin m → ℝ ↦ W y * ‖h y‖) =
          ∑ S : Finset (Fin m), fun y ↦ ‖euclidMonomialOp (γS S) 0 h y‖ := by
      ext y; simp [hW_expand]
    rw [hfun]
    exact eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hq)
  have hfin : ∀ S ∈ (Finset.univ : Finset (Finset (Fin m))),
      eLpNorm (fun y : Fin m → ℝ ↦ ‖euclidMonomialOp (γS S) 0 h y‖)
        (ENNReal.ofReal q) volume ≠ ⊤ := by
    intro S _
    rw [eLpNorm_norm _ (euclidMonomialOp (γS S) 0 h).continuous.aestronglyMeasurable]
    exact ((euclidMonomialOp (γS S) 0 h).memLp (ENNReal.ofReal q) volume).eLpNorm_ne_top
  calc
    ENNReal.toReal (eLpNorm (fun y : Fin m → ℝ ↦ W y * ‖h y‖) (ENNReal.ofReal q) volume)
        ≤ ENNReal.toReal
            (∑ S : Finset (Fin m),
              eLpNorm (fun y : Fin m → ℝ ↦ ‖euclidMonomialOp (γS S) 0 h y‖)
                (ENNReal.ofReal q) volume) :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) htri
    _ = ∑ S : Finset (Fin m),
          ENNReal.toReal
            (eLpNorm (fun y : Fin m → ℝ ↦ ‖euclidMonomialOp (γS S) 0 h y‖)
              (ENNReal.ofReal q) volume) := ENNReal.toReal_sum hfin
    _ = ∑ S : Finset (Fin m), euclidLpSeminorm m hq (γS S) 0 h := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [eLpNorm_norm _ (euclidMonomialOp (γS S) 0 h).continuous.aestronglyMeasurable,
        euclidLpSeminorm_apply]

/-- The `L^1` norm of a Euclidean Schwartz function is bounded by a uniform constant times the sum
of weighted `L^q` seminorms with degree `0` or `2` in each coordinate. -/
theorem integral_norm_le_sum_euclidLpSeminorm (m : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : 𝓢(Fin m → ℝ, ℂ),
      ∫ y : Fin m → ℝ, ‖h y‖ ≤
        C * ∑ S : Finset (Fin m),
          euclidLpSeminorm m hq (fun i ↦ if i ∈ S then 2 else 0) 0 h := by
  classical
  rcases hq.eq_or_lt with rfl | hq_lt
  · refine ⟨1, zero_lt_one, fun h ↦ ?_⟩
    rw [one_mul]
    have h0 :
        ∫ y : Fin m → ℝ, ‖h y‖ =
          euclidLpSeminorm m (le_refl 1)
            (fun i ↦ if i ∈ (∅ : Finset (Fin m)) then 2 else 0) 0 h := by
      rw [euclidLpSeminorm_eq_integral_rpow]
      have hγ : (fun i : Fin m ↦ if i ∈ (∅ : Finset (Fin m)) then 2 else 0) = 0 := by
        ext i; simp
      rw [hγ, euclidPartialDeriv_zero]
      simp
    rw [h0]
    exact Finset.single_le_sum
      (f := fun S : Finset (Fin m) ↦
        euclidLpSeminorm m (le_refl 1) (fun i ↦ if i ∈ S then 2 else 0) 0 h)
      (fun S _ ↦ apply_nonneg _ _) (Finset.mem_univ (∅ : Finset (Fin m)))
  · let q' : ℝ := Real.conjExponent q
    have hconj : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq_lt
    have hq'_gt : 1 < q' := by
      simp only [q', Real.conjExponent]
      rw [one_lt_div (by linarith)]
      linarith
    obtain ⟨hw_memLp, hw_int_bound⟩ := invOneAddSqWeight_memLp_and_bound m hq'_gt
    refine ⟨(Real.pi ^ m) ^ (1 / q'), by positivity, fun h ↦ ?_⟩
    obtain ⟨hg_memLp, hg_eLpNorm_le⟩ := prod_one_add_sq_mul_norm_eLpNorm_le m hq h
    have hw_mul_W (y : Fin m → ℝ) :
        (∏ i : Fin m, (1 + y i ^ 2)⁻¹) * (∏ i : Fin m, (1 + y i ^ 2)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (by positivity)
    calc
      ∫ y : Fin m → ℝ, ‖h y‖
          = ∫ y : Fin m → ℝ,
              (∏ i : Fin m, (1 + y i ^ 2)⁻¹) * ((∏ i : Fin m, (1 + y i ^ 2)) * ‖h y‖) := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [← mul_assoc, hw_mul_W y, one_mul]
      _ ≤ (∫ y : Fin m → ℝ, (∏ i : Fin m, (1 + y i ^ 2)⁻¹) ^ q') ^ (1 / q') *
            (∫ y : Fin m → ℝ, ((∏ i : Fin m, (1 + y i ^ 2)) * ‖h y‖) ^ q) ^ (1 / q) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
          (.of_forall fun y ↦ Finset.prod_nonneg fun i _ ↦ by positivity)
          (.of_forall fun y ↦
            mul_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) (norm_nonneg _))
          hw_memLp hg_memLp
      _ ≤ (Real.pi ^ m) ^ (1 / q') *
            ∑ S : Finset (Fin m),
              euclidLpSeminorm m hq (fun i ↦ if i ∈ S then 2 else 0) 0 h := by
        gcongr

private lemma fderiv_realMonomial_single {m : ℕ} (γ : Fin m → ℕ) (i : Fin m) (x : Fin m → ℝ) :
    fderiv ℝ (realMonomial γ) x (Pi.single i 1 : Fin m → ℝ) =
      (γ i : ℂ) * realMonomial (Function.update γ i (γ i - 1)) x := by
  classical
  let f₁ : (Fin m → ℝ) → ℂ := fun y ↦ (y i : ℂ) ^ γ i
  let f₂ : (Fin m → ℝ) → ℂ := fun y ↦ ∏ j ∈ Finset.univ.erase i, (y j : ℂ) ^ γ j
  have hsplit : realMonomial γ = f₁ * f₂ := by
    ext y
    change ∏ j : Fin m, (y j : ℂ) ^ γ j =
      (y i : ℂ) ^ γ i * ∏ j ∈ Finset.univ.erase i, (y j : ℂ) ^ γ j
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (y j : ℂ) ^ γ j) (Finset.mem_univ i)).symm
  let L : (Fin m → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)
  have hcoord_deriv :
      HasFDerivAt f₁ (((γ i : ℂ) * (x i : ℂ) ^ (γ i - 1)) • L) x := by
    have hbase : HasFDerivAt (fun y : Fin m → ℝ ↦ (y i : ℂ)) L x := L.hasFDerivAt
    have hpow : HasFDerivAt (fun y : Fin m → ℝ ↦ (y i : ℂ) ^ γ i)
        ((γ i : ℂ) • ((x i : ℂ) ^ (γ i - 1) • L)) x := by
      simpa [smul_smul] using hbase.pow (γ i)
    simpa [f₁, smul_smul] using hpow
  have hrest_diff : DifferentiableAt ℝ f₂ x := by
    have hprod :
        ∀ s : Finset (Fin m),
          DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ ∏ j ∈ s, (y j : ℂ) ^ γ j) x := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have heq :
            (fun y : Fin m → ℝ ↦ ∏ j ∈ insert a s, (y j : ℂ) ^ γ j) =
              (fun y : Fin m → ℝ ↦ (y a : ℂ) ^ γ a * ∏ j ∈ s, (y j : ℂ) ^ γ j) := by
          ext y
          exact Finset.prod_insert ha
        rw [heq]
        let La : (Fin m → ℝ) →L[ℝ] ℂ :=
          Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) a)
        exact (La.differentiableAt.pow (γ a)).mul ih
    exact hprod (Finset.univ.erase i)
  have hrest_zero : fderiv ℝ f₂ x (Pi.single i 1 : Fin m → ℝ) = 0 := by
    let e : Fin m → ℝ := Pi.single i 1
    have hconst : (fun t : ℝ ↦ f₂ (x + t • e)) = fun _ : ℝ ↦ f₂ x := by
      ext t
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [e, hji]
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hline : HasDerivAt (fun t : ℝ ↦ f₂ (x + t • e)) (fderiv ℝ f₂ x e) 0 := by
      have hf₂ : HasFDerivAt f₂ (fderiv ℝ f₂ x) (x + (0 : ℝ) • e) := by
        simpa using hrest_diff.hasFDerivAt
      exact hf₂.comp_hasDerivAt 0 hpath
    rw [hconst] at hline
    exact hline.unique (hasDerivAt_const 0 (f₂ x))
  rw [hsplit]
  have hmul := (hcoord_deriv.mul hrest_diff.hasFDerivAt).fderiv
  rw [hmul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, Complex.ofRealCLM_apply,
    Complex.ofReal_one, smul_eq_mul, mul_one, hrest_zero, mul_zero, zero_add, L, f₁, f₂]
  rw [realMonomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hprod_eq :
      ∏ j ∈ Finset.univ.erase i, (x j : ℂ) ^ Function.update γ i (γ i - 1) j =
        ∏ j ∈ Finset.univ.erase i, (x j : ℂ) ^ γ j :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hprod_eq]
  ring

private lemma lineDerivOp_euclidMonomialOp {m : ℕ} (i : Fin m) (γ β : Fin m → ℕ)
    (f : 𝓢(Fin m → ℝ, ℂ)) :
    ∂_{(Pi.single i 1 : Fin m → ℝ)} (euclidMonomialOp γ β f) =
      (γ i : ℂ) • euclidMonomialOp (Function.update γ i (γ i - 1)) β f +
        euclidMonomialOp γ (β + Pi.single i 1) f := by
  change ∂_{(Pi.single i 1 : Fin m → ℝ)}
      (SchwartzMap.smulLeftCLM ℂ (realMonomial γ) (euclidPartialDeriv β f)) = _
  rw [SchwartzMap.lineDerivOp_smulLeftCLM (hasTemperateGrowth_realMonomial γ)]
  ext x
  have hderiv_fun :
      (fun y : Fin m → ℝ ↦ fderiv ℝ (realMonomial γ) y (Pi.single i 1 : Fin m → ℝ)) =
        fun y : Fin m → ℝ ↦ (γ i : ℂ) * realMonomial (Function.update γ i (γ i - 1)) y :=
    funext (fderiv_realMonomial_single γ i)
  have htg_deriv :
      (fun y : Fin m → ℝ ↦
        (γ i : ℂ) * realMonomial (Function.update γ i (γ i - 1)) y).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_realMonomial _)
  have hpart :
      ∂_{(Pi.single i 1 : Fin m → ℝ)} (euclidPartialDeriv β f) =
        euclidPartialDeriv (β + Pi.single i 1) f := by
    rw [← euclidPartialDeriv_single_one, ← ContinuousLinearMap.comp_apply, euclidPartialDeriv_comp,
      add_comm]
  rw [add_apply, hderiv_fun, SchwartzMap.smulLeftCLM_apply_apply htg_deriv,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_realMonomial γ), hpart,
    add_apply, smul_apply, euclidMonomialOp_apply, euclidMonomialOp_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma euclidPartialDeriv_ones_euclidMonomialOp {m : ℕ} (γ β : Fin m → ℕ)
    (f : 𝓢(Fin m → ℝ, ℂ)) :
    euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f) =
      ∑ U : Finset (Fin m),
        (∏ i ∈ U, (γ i : ℂ)) •
          euclidMonomialOp
            (fun i ↦ if i ∈ U then γ i - 1 else γ i)
            (fun i ↦ if i ∈ U then β i else β i + 1) f := by
  classical
  have hgen :
      ∀ (s : Finset (Fin m)),
        euclidPartialDeriv (fun i ↦ if i ∈ s then 1 else 0) (euclidMonomialOp γ β f) =
          ∑ U ∈ s.powerset,
            (∏ i ∈ U, (γ i : ℂ)) •
              euclidMonomialOp
                (fun i ↦ if i ∈ U then γ i - 1 else γ i)
                (fun i ↦ if i ∈ s \ U then β i + 1 else β i) f := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun i : Fin m ↦ if i ∈ (∅ : Finset (Fin m)) then 1 else 0) = 0 := by
        ext i; simp
      rw [h0, euclidPartialDeriv_zero]
      simp
    | insert a s ha ih =>
      have hidx :
          (fun i : Fin m ↦ if i ∈ insert a s then 1 else 0) =
            (Pi.single a 1 : Fin m → ℕ) + (fun i : Fin m ↦ if i ∈ s then 1 else 0) := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
      rw [hidx, ← euclidPartialDeriv_comp, ContinuousLinearMap.comp_apply,
        euclidPartialDeriv_single_one, ih]
      change (LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin m → ℝ, ℂ) (Pi.single a 1 : Fin m → ℝ)) _ = _
      rw [map_sum]
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro U₁ hU₁ U₂ hU₂ heq
          have ha₁ : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
          have ha₂ : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun T ↦ T.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
        change ∂_{(Pi.single a 1 : Fin m → ℝ)}
            ((∏ i ∈ U, (γ i : ℂ)) •
              euclidMonomialOp
                (fun i ↦ if i ∈ U then γ i - 1 else γ i)
                (fun i ↦ if i ∈ s \ U then β i + 1 else β i) f) = _
        rw [LineDeriv.lineDerivOp_smul, lineDerivOp_euclidMonomialOp, smul_add, add_comm]
        congr 1
        · congr 1
          have hβeq :
              (fun i ↦ if i ∈ s \ U then β i + 1 else β i) + (Pi.single a 1 : Fin m → ℕ) =
                fun i ↦ if i ∈ insert a s \ U then β i + 1 else β i := by
            ext i
            by_cases hia : i = a
            · subst hia; simp [ha, haU]
            · simp [hia]
          rw [hβeq]
        · rw [smul_smul, Finset.prod_insert haU, mul_comm]
          have hγa : (if a ∈ U then γ a - 1 else γ a) = γ a := by simp [haU]
          rw [hγa]
          congr 1
          have hγeq :
              Function.update (fun i ↦ if i ∈ U then γ i - 1 else γ i) a (γ a - 1) =
                fun i ↦ if i ∈ insert a U then γ i - 1 else γ i := by
            ext i
            by_cases hia : i = a
            · subst hia; simp
            · simp [hia]
          have hβeq :
              (fun i ↦ if i ∈ s \ U then β i + 1 else β i) =
                fun i ↦ if i ∈ insert a s \ insert a U then β i + 1 else β i := by
            ext i
            by_cases hia : i = a
            · subst hia; simp [ha]
            · simp [hia]
          rw [hγeq, hβeq]
      · rw [Finset.disjoint_left]
        intro T hT₁ hT₂
        rcases Finset.mem_image.mp hT₂ with ⟨U, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a U))
  have huniv := hgen Finset.univ
  have h1 : (fun i : Fin m ↦ if i ∈ (Finset.univ : Finset (Fin m)) then 1 else 0) =
      fun _ ↦ 1 := by ext i; simp
  rw [h1] at huniv
  rw [huniv, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  congr 1
  have hβ :
      (fun i : Fin m ↦ if i ∈ (Finset.univ : Finset (Fin m)) \ U then β i + 1 else β i) =
        fun i : Fin m ↦ if i ∈ U then β i else β i + 1 := by
    ext i
    by_cases hi : i ∈ U <;> simp [hi]
  rw [hβ]

private lemma euclidMonomialOp_comp_zero {m : ℕ} (γ₁ γ₂ β : Fin m → ℕ) (f : 𝓢(Fin m → ℝ, ℂ)) :
    euclidMonomialOp γ₁ 0 (euclidMonomialOp γ₂ β f) = euclidMonomialOp (γ₁ + γ₂) β f := by
  ext x
  simp [euclidMonomialOp_apply, mul_assoc]

private lemma seminorm_map_sum_le {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (p : Seminorm ℂ E) (s : Finset ι) (g : ι → E) :
    p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, p (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

/-- Every multi-index supremum seminorm on `𝓢(Fin m → ℝ, ℂ)` is bounded by a finite positive linear
combination of multi-index `L^q` seminorms for any `1 ≤ q`. -/
theorem exists_euclidSupSeminorm_le_sum_euclidLpSeminorm (m : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (γ β : Fin m → ℕ) :
    ∃ (S : Finset ((Fin m → ℕ) × (Fin m → ℕ)))
      (C : ((Fin m → ℕ) × (Fin m → ℕ)) → ℝ),
      (∀ p ∈ S, 0 < C p) ∧
      ∀ f : 𝓢(Fin m → ℝ, ℂ),
        euclidSupSeminorm m γ β f ≤
          ∑ p ∈ S, C p * euclidLpSeminorm m hq p.1 p.2 f := by
  classical
  obtain ⟨C₀, hC₀_pos, hholder⟩ := integral_norm_le_sum_euclidLpSeminorm m hq
  let γT : Finset (Fin m) → Fin m → ℕ := fun T i ↦ if i ∈ T then 2 else 0
  let γU : Finset (Fin m) → Fin m → ℕ := fun U i ↦ if i ∈ U then γ i - 1 else γ i
  let βU : Finset (Fin m) → Fin m → ℕ := fun U i ↦ if i ∈ U then β i else β i + 1
  let pairFn : Finset (Fin m) × Finset (Fin m) → (Fin m → ℕ) × (Fin m → ℕ) :=
    fun TU ↦ (γT TU.1 + γU TU.2, βU TU.2)
  let rawCoeff : Finset (Fin m) × Finset (Fin m) → ℝ :=
    fun TU ↦ C₀ * ‖∏ i ∈ TU.2, (γ i : ℂ)‖
  let C : ((Fin m → ℕ) × (Fin m → ℕ)) → ℝ :=
    fun p ↦ ∑ TU ∈ Finset.univ.filter (fun TU ↦ pairFn TU = p), rawCoeff TU
  let S : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
    (Finset.univ.image pairFn).filter (fun p ↦ 0 < C p)
  refine ⟨S, C, fun p hp ↦ (Finset.mem_filter.mp hp).2, fun f ↦ ?_⟩
  have hC_nonneg (p : (Fin m → ℕ) × (Fin m → ℕ)) : 0 ≤ C p :=
    Finset.sum_nonneg fun TU _ ↦ mul_nonneg hC₀_pos.le (norm_nonneg _)
  have hsum_nonneg : 0 ≤ ∑ p ∈ S, C p * euclidLpSeminorm m hq p.1 p.2 f :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hC_nonneg p) (apply_nonneg _ _)
  refine euclidSupSeminorm_le_bound m γ β f hsum_nonneg fun x ↦ ?_
  have h1 :
      realMonomialNorm γ x * ‖euclidPartialDeriv β f x‖ ≤
        ∫ y : Fin m → ℝ, ‖euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f) y‖ := by
    simpa [euclidMonomialOp_apply, norm_mul] using
      norm_le_integral_euclidPartialDeriv_ones m (euclidMonomialOp γ β f) x
  have h2 :
      ∫ y : Fin m → ℝ, ‖euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f) y‖ ≤
        C₀ * ∑ T : Finset (Fin m),
          euclidLpSeminorm m hq (γT T) 0
            (euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f)) :=
    hholder (euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f))
  have h3 (T : Finset (Fin m)) :
      euclidLpSeminorm m hq (γT T) 0
        (euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f)) ≤
      ∑ U : Finset (Fin m),
        ‖∏ i ∈ U, (γ i : ℂ)‖ * euclidLpSeminorm m hq (γT T + γU U) (βU U) f := by
    rw [euclidPartialDeriv_ones_euclidMonomialOp]
    calc
      euclidLpSeminorm m hq (γT T) 0
          (∑ U : Finset (Fin m),
            (∏ i ∈ U, (γ i : ℂ)) • euclidMonomialOp (γU U) (βU U) f)
          ≤ ∑ U : Finset (Fin m),
              euclidLpSeminorm m hq (γT T) 0
                ((∏ i ∈ U, (γ i : ℂ)) • euclidMonomialOp (γU U) (βU U) f) :=
        seminorm_map_sum_le (euclidLpSeminorm m hq (γT T) 0) _ _
      _ = ∑ U : Finset (Fin m),
            ‖∏ i ∈ U, (γ i : ℂ)‖ * euclidLpSeminorm m hq (γT T + γU U) (βU U) f := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [map_smul_eq_mul, euclidLpSeminorm_apply, euclidLpSeminorm_apply,
          euclidMonomialOp_comp_zero]
  have h4 :
      C₀ * ∑ T : Finset (Fin m),
        euclidLpSeminorm m hq (γT T) 0
          (euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f)) ≤
      ∑ TU : Finset (Fin m) × Finset (Fin m),
        rawCoeff TU * euclidLpSeminorm m hq (pairFn TU).1 (pairFn TU).2 f := by
    calc
      C₀ * ∑ T : Finset (Fin m),
          euclidLpSeminorm m hq (γT T) 0
            (euclidPartialDeriv (fun _ ↦ 1) (euclidMonomialOp γ β f))
          ≤ C₀ * ∑ T : Finset (Fin m),
              ∑ U : Finset (Fin m),
                ‖∏ i ∈ U, (γ i : ℂ)‖ *
                  euclidLpSeminorm m hq (γT T + γU U) (βU U) f := by
            gcongr with T _
            exact h3 T
      _ = ∑ T : Finset (Fin m), ∑ U : Finset (Fin m),
            (C₀ * ‖∏ i ∈ U, (γ i : ℂ)‖) *
              euclidLpSeminorm m hq (γT T + γU U) (βU U) f := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun U _ ↦ by ring
      _ = ∑ TU : Finset (Fin m) × Finset (Fin m),
            rawCoeff TU * euclidLpSeminorm m hq (pairFn TU).1 (pairFn TU).2 f := by
            rw [← Fintype.sum_prod_type']
  have h5 :
      ∑ TU : Finset (Fin m) × Finset (Fin m),
        rawCoeff TU * euclidLpSeminorm m hq (pairFn TU).1 (pairFn TU).2 f =
      ∑ p ∈ S, C p * euclidLpSeminorm m hq p.1 p.2 f := by
    have hfiber :
        ∑ TU : Finset (Fin m) × Finset (Fin m),
          rawCoeff TU * euclidLpSeminorm m hq (pairFn TU).1 (pairFn TU).2 f =
        ∑ p ∈ Finset.univ.image pairFn, C p * euclidLpSeminorm m hq p.1 p.2 f := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pairFn) (t := Finset.univ.image pairFn)
        (fun TU _ ↦ Finset.mem_image_of_mem pairFn (Finset.mem_univ TU))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun TU hTU ↦ ?_
      rw [(Finset.mem_filter.mp hTU).2]
    rw [hfiber]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_
    have hCp0 : C p = 0 := by
      have hle : C p ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hpnot (Finset.mem_filter.mpr ⟨hp, hpos⟩)
      exact le_antisymm hle (hC_nonneg p)
    simp [hCp0]
  exact h1.trans (h2.trans (h4.trans_eq h5))

/-- Pointwise bound of `|x^γ ∂^β f(x)|` by a finite positive linear combination of multi-index
`L^q` integral norms for every `f ∈ 𝓢(Fin m → ℝ, ℂ)` and `1 ≤ q`. -/
theorem exists_norm_monomial_euclidPartialDeriv_le_sum_integral_rpow (m : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (γ β : Fin m → ℕ) :
    ∃ (S : Finset ((Fin m → ℕ) × (Fin m → ℕ)))
      (C : ((Fin m → ℕ) × (Fin m → ℕ)) → ℝ),
      (∀ p ∈ S, 0 < C p) ∧
      ∀ (f : 𝓢(Fin m → ℝ, ℂ)) (x : Fin m → ℝ),
        realMonomialNorm γ x * ‖euclidPartialDeriv β f x‖ ≤
          ∑ p ∈ S,
            C p * (∫ y : Fin m → ℝ, (realMonomialNorm p.1 y * ‖euclidPartialDeriv p.2 f y‖) ^ q) ^
              q⁻¹ := by
  obtain ⟨S, C, hC, hbound⟩ := exists_euclidSupSeminorm_le_sum_euclidLpSeminorm m hq γ β
  refine ⟨S, C, hC, fun f x ↦ ?_⟩
  calc
    realMonomialNorm γ x * ‖euclidPartialDeriv β f x‖
        ≤ euclidSupSeminorm m γ β f := le_euclidSupSeminorm m γ β f x
    _ ≤ ∑ p ∈ S, C p * euclidLpSeminorm m hq p.1 p.2 f := hbound f
    _ = ∑ p ∈ S,
          C p * (∫ y : Fin m → ℝ, (realMonomialNorm p.1 y * ‖euclidPartialDeriv p.2 f y‖) ^ q) ^
            q⁻¹ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [euclidLpSeminorm_eq_integral_rpow]

end FTCAndHolder

section TopologyEquivalence

private lemma norm_pow_le_one_add_sum_abs_pow {m : ℕ} (k : ℕ) (x : Fin m → ℝ) :
    ‖x‖ ^ k ≤ realMonomialNorm 0 x + ∑ i : Fin m, realMonomialNorm (Pi.single i k) x := by
  simp only [realMonomialNorm_zero, realMonomialNorm_single]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hx : x = 0 := Subsingleton.elim _ _
      rw [hx, norm_zero, zero_pow hk.ne']
      simp
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin m ↦ ‖x i‖₊)
      have hnorm : ‖x‖ = |x i₀| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hi₀]
        simp
      rw [hnorm]
      have hsingle : |x i₀| ^ k ≤ ∑ i : Fin m, |x i| ^ k :=
        Finset.single_le_sum (f := fun i : Fin m ↦ |x i| ^ k)
          (fun i _ ↦ by positivity) (Finset.mem_univ i₀)
      linarith

private lemma le_finset_sup_apply_aux {m : ℕ} {ι : Type*} (p : ι → Seminorm ℂ 𝓢(Fin m → ℝ, ℂ))
    {s : Finset ι} {i : ι} (hi : i ∈ s) (f : 𝓢(Fin m → ℝ, ℂ)) :
    p i f ≤ (s.sup p) f := by
  rw [Seminorm.finset_sup_apply]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j ↦ (⟨p j f, apply_nonneg (p j) f⟩ : ℝ≥0)) hi)

/-- The family of multi-index supremum seminorms generates the canonical Schwartz topology on
`𝓢(Fin m → ℝ, ℂ)`. -/
theorem withSeminorms_euclidSupSeminorm (m : ℕ) :
    WithSeminorms (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦ euclidSupSeminorm m p.1 p.2) := by
  classical
  let qFam : SeminormFamily ℂ 𝓢(Fin m → ℝ, ℂ) ((Fin m → ℕ) × (Fin m → ℕ)) :=
    fun p ↦ euclidSupSeminorm m p.1 p.2
  change WithSeminorms qFam
  refine (schwartz_withSeminorms ℂ (Fin m → ℝ) ℂ).congr ?_ ?_
  · rintro ⟨γ, β⟩
    have hcont : Continuous (euclidSupSeminorm m γ β) :=
      ((schwartz_withSeminorms ℂ (Fin m → ℝ) ℂ).continuous_seminorm (0, 0)).comp
        (euclidMonomialOp γ β).continuous
    obtain ⟨s, C, _, hC⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → ℝ) ℂ) _ hcont
    exact ⟨s, C, hC⟩
  · rintro ⟨k, n⟩
    let count : (Fin n → Fin m) → Fin m → ℕ :=
      fun σ i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card
    let s₀ : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
      Finset.univ.image (fun σ : Fin n → Fin m ↦ ((0 : Fin m → ℕ), count σ))
    let s₁ : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
      (Finset.univ ×ˢ Finset.univ).image
        (fun p : Fin m × (Fin n → Fin m) ↦ (Pi.single p.1 k, count p.2))
    let s : Finset ((Fin m → ℕ) × (Fin m → ℕ)) := s₀ ∪ s₁
    let C : ℝ≥0 := ((Fintype.card (Fin n → Fin m) * (1 + m) : ℕ) : ℝ≥0)
    refine ⟨s, C, fun f ↦ ?_⟩
    simp only [Seminorm.comp_id, SchwartzMap.schwartzSeminormFamily_apply, smul_apply,
      NNReal.smul_def, smul_eq_mul]
    set M : ℝ := (s.sup qFam) f
    have hM_nonneg : 0 ≤ M := apply_nonneg _ _
    refine SchwartzMap.seminorm_le_bound ℂ k n f (mul_nonneg C.coe_nonneg hM_nonneg) fun x ↦ ?_
    have hsup₀ (σ : Fin n → Fin m) :
        euclidSupSeminorm m 0 (count σ) f ≤ M := by
      have hmem : ((0 : Fin m → ℕ), count σ) ∈ s :=
        Finset.mem_union_left s₁ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
      exact le_finset_sup_apply_aux qFam hmem f
    have hsup₁ (i : Fin m) (σ : Fin n → Fin m) :
        euclidSupSeminorm m (Pi.single i k) (count σ) f ≤ M := by
      have hmem₁ : ((Pi.single i k : Fin m → ℕ), count σ) ∈ s₁ :=
        Finset.mem_image.mpr ⟨(i, σ), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ σ⟩,
          rfl⟩
      have hmem : ((Pi.single i k : Fin m → ℕ), count σ) ∈ s :=
        Finset.mem_union_right s₀ hmem₁
      exact le_finset_sup_apply_aux qFam hmem f
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
          ≤ (realMonomialNorm 0 x + ∑ i : Fin m, realMonomialNorm (Pi.single i k) x) *
              ∑ σ : Fin n → Fin m, ‖euclidPartialDeriv (count σ) f x‖ := by
            exact mul_le_mul (norm_pow_le_one_add_sum_abs_pow k x)
              (norm_iteratedFDeriv_le_sum_euclidPartialDeriv n f x)
              (norm_nonneg _)
              (add_nonneg (realMonomialNorm_nonneg _ _)
                (Finset.sum_nonneg fun _ _ ↦ realMonomialNorm_nonneg _ _))
      _ = ∑ σ : Fin n → Fin m, realMonomialNorm 0 x * ‖euclidPartialDeriv (count σ) f x‖ +
            ∑ i : Fin m, ∑ σ : Fin n → Fin m,
              realMonomialNorm (Pi.single i k) x * ‖euclidPartialDeriv (count σ) f x‖ := by
            rw [add_mul, Finset.mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ _σ : Fin n → Fin m, M + ∑ _i : Fin m, ∑ _σ : Fin n → Fin m, M := by
            gcongr with σ _ i _ σ _
            · exact (le_euclidSupSeminorm m 0 (count σ) f x).trans (hsup₀ σ)
            · exact (le_euclidSupSeminorm m (Pi.single i k) (count σ) f x).trans (hsup₁ i σ)
      _ = (C : ℝ) * M := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, C]
            push_cast
            ring

/-- Every multi-index `L^q` seminorm (`1 ≤ q`) is bounded by a finite supremum of multi-index
supremum seminorms. -/
theorem exists_euclidLpSeminorm_le_finset_sup (m : ℕ) {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) :
    ∃ (s : Finset ((Fin m → ℕ) × (Fin m → ℕ))) (C : ℝ≥0),
      euclidLpSeminorm m hq γ β ≤ C • s.sup (fun p ↦ euclidSupSeminorm m p.1 p.2) := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hcont : Continuous (euclidLpSeminorm m hq γ β) :=
    continuous_norm.comp
      ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) volume).comp (euclidMonomialOp γ β)).continuous
  obtain ⟨s, C, _, hC⟩ :=
    Seminorm.bound_of_continuous (withSeminorms_euclidSupSeminorm m) _ hcont
  exact ⟨s, C, hC⟩

/-- The family of multi-index `L^q` seminorms (`1 ≤ q`) generates the canonical Schwartz topology
on `𝓢(Fin m → ℝ, ℂ)`. -/
theorem withSeminorms_euclidLpSeminorm (m : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    WithSeminorms (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦ euclidLpSeminorm m hq p.1 p.2) := by
  let lpFam : SeminormFamily ℂ 𝓢(Fin m → ℝ, ℂ) ((Fin m → ℕ) × (Fin m → ℕ)) :=
    fun p ↦ euclidLpSeminorm m hq p.1 p.2
  change WithSeminorms lpFam
  refine (withSeminorms_euclidSupSeminorm m).congr ?_ ?_
  · rintro ⟨γ, β⟩
    obtain ⟨s, C, hC⟩ := exists_euclidLpSeminorm_le_finset_sup m hq γ β
    exact ⟨s, C, hC⟩
  · rintro ⟨γ, β⟩
    obtain ⟨S, C, hC, hbound⟩ := exists_euclidSupSeminorm_le_sum_euclidLpSeminorm m hq γ β
    let K : ℝ≥0 := ⟨∑ p ∈ S, C p, Finset.sum_nonneg fun p hp ↦ (hC p hp).le⟩
    refine ⟨S, K, fun f ↦ ?_⟩
    simp only [Seminorm.comp_id, smul_apply, NNReal.smul_def, smul_eq_mul]
    calc
      euclidSupSeminorm m γ β f
          ≤ ∑ p ∈ S, C p * lpFam p f := hbound f
      _ ≤ ∑ p ∈ S, C p * (S.sup lpFam) f := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        exact mul_le_mul_of_nonneg_left (le_finset_sup_apply_aux lpFam hp f) (hC p hp).le
      _ = (K : ℝ) * (S.sup lpFam) f := by
        rw [← Finset.sum_mul]
        rfl

/-- Every Euclidean Schwartz space `𝓢(Fin m → ℝ, ℂ)` contains a nonzero function (for instance, a
Gaussian). -/
theorem exists_nonzero_euclidSchwartz (m : ℕ) :
    ∃ f : 𝓢(Fin m → ℝ, ℂ), f ≠ 0 := by
  let e : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm
  let g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin m)) (b := 1) (by norm_num)
  let f : 𝓢(Fin m → ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g
  refine ⟨f, fun hf ↦ ?_⟩
  have h0 := congrArg (fun φ : 𝓢(Fin m → ℝ, ℂ) ↦ φ 0) hf
  simp [f, g, e] at h0

/-- Every nonzero Euclidean Schwartz function has strictly positive `L^q` seminorm (`1 ≤ q`). -/
theorem euclidLpSeminorm_pos_of_ne_zero (m : ℕ) {q : ℝ} (hq : 1 ≤ q)
    {f : 𝓢(Fin m → ℝ, ℂ)} (hf : f ≠ 0) :
    0 < euclidLpSeminorm m hq 0 0 f := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (fun h0 ↦ hf ?_)
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hnorm : ‖(euclidMonomialOp (0 : Fin m → ℕ) 0 f).toLp (ENNReal.ofReal q) volume‖ = 0 :=
    h0.symm
  have htoLp :
      (euclidMonomialOp (0 : Fin m → ℕ) 0 f).toLp (ENNReal.ofReal q) volume =
        (0 : 𝓢(Fin m → ℝ, ℂ)).toLp (ENNReal.ofReal q) volume := by
    rw [norm_eq_zero.mp hnorm]
    rfl
  have heq : euclidMonomialOp (0 : Fin m → ℕ) 0 f = 0 :=
    SchwartzMap.injective_toLp (ENNReal.ofReal q) volume htoLp
  ext x
  have hx := congrArg (fun φ : 𝓢(Fin m → ℝ, ℂ) ↦ φ x) heq
  simpa using hx

end TopologyEquivalence

end SchwartzBruhat
