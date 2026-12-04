/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Superalgebra.Supermatrix.HolomorphicSuperfunction
public import PaperLib.Probability.RandomMatrix.GrassmannSplitting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Odd Differential-Contraction Localization Operators on Flat Superspaces

General algebraic and analytic infrastructure for odd graded derivations on flat complex Grassmann
superspaces $E \times \Lambda_{2K}$, proved unconditionally under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.grassmannLineDeriv`, `ProbabilityTheory.GrassmannDiffAt`:
  coordinatewise real directional derivatives and differentiability for Grassmann-valued maps.
* `ProbabilityTheory.OddLocalizationOp`, `ProbabilityTheory.OddLocalizationOp.apply`,
  `ProbabilityTheory.OddLocalizationOp.apply_mul`,
  `ProbabilityTheory.OddLocalizationOp.apply_involute`,
  `ProbabilityTheory.OddLocalizationOp.apply_holomorphicSuperfunction_eval_eq_zero`,
  `ProbabilityTheory.OddLocalizationOp.integral_berezinIntegral_apply_eq_zero`:
  odd graded derivations combining bosonic directional derivatives with Grassmann left
  contractions, their holomorphic chain rule, and vanishing of Berezin--Lebesgue integrals of exact
  forms.

## References

* F. A. Berezin, *Introduction to Superanalysis*, Mathematical Physics and Applied Mathematics,
  Vol. 9, D. Reidel, Dordrecht, 1987, ISBN 978-90-277-1668-2.
* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Superalgebra PaperLib.Superalgebra
open scoped BigOperators ContDiff ExteriorAlgebra Topology

namespace PaperLib.ProbabilityTheory

section OddLocalizationOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [Finset.sum_cons, Finsupp.add_apply, ih]

/-- Coordinatewise real directional derivative of a Grassmann-valued map along `v : E`. -/
def grassmannLineDeriv {K : ℕ} (v : E) (f : E → ComplexGrassmannAlgebra K) (x : E) :
    ComplexGrassmannAlgebra K :=
  ∑ S : Finset (Fin (2 * K)),
    (fderiv ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S) x v) •
      (grassmannBasis K).ExteriorAlgebra S

/-- Coordinatewise real differentiability of a Grassmann-valued map at `x : E`. -/
def GrassmannDiffAt {K : ℕ} (f : E → ComplexGrassmannAlgebra K) (x : E) : Prop :=
  ∀ S : Finset (Fin (2 * K)),
    DifferentiableAt ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S) x

@[simp]
theorem grassmannDiffAt_const {K : ℕ} (c : ComplexGrassmannAlgebra K) (x : E) :
    GrassmannDiffAt (fun _ : E ↦ c) x := fun _ ↦ differentiableAt_const _

theorem grassmannDiffAt_add {K : ℕ} {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    GrassmannDiffAt (fun y ↦ f y + g y) x := fun S ↦ by
  simpa [map_add] using (hf S).fun_add (hg S)

theorem grassmannDiffAt_sub {K : ℕ} {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    GrassmannDiffAt (fun y ↦ f y - g y) x := fun S ↦ by
  simpa [map_sub] using (hf S).fun_sub (hg S)

theorem grassmannDiffAt_neg {K : ℕ} {f : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) :
    GrassmannDiffAt (fun y ↦ -f y) x := fun S ↦ by
  simpa [map_neg] using (hf S).fun_neg

theorem grassmannDiffAt_smul {K : ℕ} {c : E → ℂ} {f : E → ComplexGrassmannAlgebra K} {x : E}
    (hc : DifferentiableAt ℝ c x) (hf : GrassmannDiffAt f x) :
    GrassmannDiffAt (fun y ↦ c y • f y) x := fun S ↦ by
  simpa [map_smul, smul_eq_mul] using hc.fun_mul (hf S)

theorem grassmannDiffAt_mul {K : ℕ} {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    GrassmannDiffAt (fun y ↦ f y * g y) x := fun S ↦ by
  have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y * g y) S) =
      fun y ↦ ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        ((grassmannBasis K).ExteriorAlgebra.repr
          ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) S) *
        (((grassmannBasis K).ExteriorAlgebra.repr (f y) S₁) *
          ((grassmannBasis K).ExteriorAlgebra.repr (g y) S₂)) := by
    funext y
    have hmul : f y * g y = ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        ((grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ *
          (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) •
        ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) := by
      calc f y * g y
          = (∑ S₁, (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ •
              (grassmannBasis K).ExteriorAlgebra S₁) *
            (∑ S₂, (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂ •
              (grassmannBasis K).ExteriorAlgebra S₂) := by
            rw [(grassmannBasis K).ExteriorAlgebra.sum_repr,
              (grassmannBasis K).ExteriorAlgebra.sum_repr]
        _ = ∑ S₁, ∑ S₂,
              ((grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ *
                (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) •
              ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ ↦ smul_mul_smul_comm _ _ _ _
    rw [hmul, map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [heq]
  exact DifferentiableAt.fun_sum fun S₁ _ ↦ DifferentiableAt.fun_sum fun S₂ _ ↦
    (differentiableAt_const _).fun_mul ((hf S₁).fun_mul (hg S₂))

theorem grassmannDiffAt_sum {K : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → E → ComplexGrassmannAlgebra K} {x : E}
    (hf : ∀ i ∈ s, GrassmannDiffAt (f i) x) :
    GrassmannDiffAt (fun y ↦ ∑ i ∈ s, f i y) x := fun S ↦ by
  have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (∑ i ∈ s, f i y) S) =
      fun y ↦ ∑ i ∈ s, (grassmannBasis K).ExteriorAlgebra.repr (f i y) S := by
    funext y; rw [map_sum, finsupp_sum_apply]
  rw [heq]; exact DifferentiableAt.fun_sum fun i hi ↦ hf i hi S

theorem grassmannDiffAt_algebraMap {K : ℕ} {c : E → ℂ} {x : E}
    (hc : DifferentiableAt ℝ c x) :
    GrassmannDiffAt (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (c y)) x := by
  simpa [Algebra.algebraMap_eq_smul_one] using grassmannDiffAt_smul hc (grassmannDiffAt_const 1 x)

theorem grassmannDiffAt_linearMap {K K' : ℕ}
    (L : ComplexGrassmannAlgebra K →ₗ[ℂ] ComplexGrassmannAlgebra K')
    {f : E → ComplexGrassmannAlgebra K} {x : E} (hf : GrassmannDiffAt f x) :
    GrassmannDiffAt (fun y ↦ L (f y)) x := fun S ↦ by
  have heq : (fun y ↦ (grassmannBasis K').ExteriorAlgebra.repr (L (f y)) S) =
      fun y ↦ ∑ S₁ : Finset (Fin (2 * K)),
        ((grassmannBasis K').ExteriorAlgebra.repr (L ((grassmannBasis K).ExteriorAlgebra S₁)) S) *
        ((grassmannBasis K).ExteriorAlgebra.repr (f y) S₁) := by
    funext y
    have hL : L (f y) = ∑ S₁ : Finset (Fin (2 * K)),
        (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ •
          L ((grassmannBasis K).ExteriorAlgebra S₁) := by
      calc L (f y)
          = L (∑ S₁, (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ •
              (grassmannBasis K).ExteriorAlgebra S₁) := by
            rw [(grassmannBasis K).ExteriorAlgebra.sum_repr]
        _ = _ := by rw [map_sum]; refine Finset.sum_congr rfl fun S₁ _ ↦ map_smul _ _ _
    rw [hL, map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [heq]; exact DifferentiableAt.fun_sum fun S₁ _ ↦ (differentiableAt_const _).fun_mul (hf S₁)

theorem grassmannDiffAt_schwartz {K : ℕ} (F : SchwartzSuperfunction E K) (x : E) :
    GrassmannDiffAt F.eval x := fun S ↦ by
  have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (F.eval y) S) = F.coeff S := by
    funext y; exact SchwartzSuperfunction.repr_eval F y S
  rw [heq]
  exact ((F.coeff S).smooth 1).differentiable (by simp) x

private lemma grassmannLineDeriv_const {K : ℕ} (v : E) (c : ComplexGrassmannAlgebra K) (x : E) :
    grassmannLineDeriv v (fun _ ↦ c) x = 0 := by
  simp [grassmannLineDeriv]

private lemma grassmannLineDeriv_add {K : ℕ} (v : E) {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    grassmannLineDeriv v (fun y ↦ f y + g y) x =
      grassmannLineDeriv v f x + grassmannLineDeriv v g x := by
  simp only [grassmannLineDeriv, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (· • _) ?_
  have hd := ((hf S).hasFDerivAt.add (hg S).hasFDerivAt).fderiv
  have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y + g y) S) =
      (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S) +
        (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (g y) S) := funext fun y ↦ by simp
  rw [heq, hd]; rfl

private lemma grassmannLineDeriv_smul_const {K : ℕ} (v : E) (c : ℂ)
    {f : E → ComplexGrassmannAlgebra K} {x : E} (hf : GrassmannDiffAt f x) :
    grassmannLineDeriv v (fun y ↦ c • f y) x = c • grassmannLineDeriv v f x := by
  simp only [grassmannLineDeriv, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (· • _) ?_
  have hd := ((hf S).hasFDerivAt.const_smul c).fderiv
  have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (c • f y) S) =
      c • (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S) := funext fun y ↦ by simp
  rw [heq, hd]; rfl

private lemma grassmannLineDeriv_algebraMap {K : ℕ} (v : E) {c : E → ℂ} {x : E}
    (hc : DifferentiableAt ℝ c x) :
    grassmannLineDeriv v (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (c y)) x =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (fderiv ℝ c x v) := by
  simp only [grassmannLineDeriv, Algebra.algebraMap_eq_smul_one]
  have hterm : ∀ S : Finset (Fin (2 * K)),
      fderiv ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (c y • (1 : _)) S) x v =
      fderiv ℝ c x v * (grassmannBasis K).ExteriorAlgebra.repr (1 : _) S := fun S ↦ by
    have hd :=
      (hc.hasFDerivAt.const_smul ((grassmannBasis K).ExteriorAlgebra.repr (1 : _) S)).fderiv
    have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (c y • (1 : _)) S) =
        ((grassmannBasis K).ExteriorAlgebra.repr (1 : _) S) • c :=
      funext fun y ↦ by simp [mul_comm]
    rw [heq, hd]; simp [mul_comm]
  simp_rw [hterm, mul_smul, ← Finset.smul_sum, (grassmannBasis K).ExteriorAlgebra.sum_repr]

private lemma grassmannLineDeriv_smul {K : ℕ} (v : E) {c : E → ℂ}
    {f : E → ComplexGrassmannAlgebra K} {x : E}
    (hc : DifferentiableAt ℝ c x) (hf : GrassmannDiffAt f x) :
    grassmannLineDeriv v (fun y ↦ c y • f y) x =
      (fderiv ℝ c x v) • f x + c x • grassmannLineDeriv v f x := by
  simp only [grassmannLineDeriv]
  conv_rhs =>
    rw [← (grassmannBasis K).ExteriorAlgebra.sum_repr (f x), Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_smul, smul_smul, ← add_smul]
  refine congrArg (· • _) ?_
  have hd := (hc.hasFDerivAt.mul (hf S).hasFDerivAt).fderiv
  have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (c y • f y) S) =
      c * (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S) := funext fun y ↦ by simp
  rw [heq, hd]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma grassmannLineDeriv_sum {K : ℕ} (v : E) {ι : Type*} (s : Finset ι)
    {u : ι → E → ComplexGrassmannAlgebra K} {x : E}
    (hu : ∀ i ∈ s, GrassmannDiffAt (u i) x) :
    grassmannLineDeriv v (fun y ↦ ∑ i ∈ s, u i y) x =
      ∑ i ∈ s, grassmannLineDeriv v (u i) x := by
  induction s using Finset.cons_induction with
  | empty => simp [grassmannLineDeriv_const]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [grassmannLineDeriv_add v (hu a (Finset.mem_cons_self a s))
      (grassmannDiffAt_sum s fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)]

private lemma grassmannLineDeriv_mul {K : ℕ} (v : E) {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    grassmannLineDeriv v (fun y ↦ f y * g y) x =
      grassmannLineDeriv v f x * g x + f x * grassmannLineDeriv v g x := by
  have hexp : ∀ y, f y * g y = ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
      ((grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ *
        (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) •
      ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) := fun y ↦ by
    calc f y * g y
        = (∑ S₁, (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ •
            (grassmannBasis K).ExteriorAlgebra S₁) *
          (∑ S₂, (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂ •
            (grassmannBasis K).ExteriorAlgebra S₂) := by
          rw [(grassmannBasis K).ExteriorAlgebra.sum_repr,
            (grassmannBasis K).ExteriorAlgebra.sum_repr]
      _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ ↦ smul_mul_smul_comm _ _ _ _
  have hL : grassmannLineDeriv v (fun y ↦ f y * g y) x =
      ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        (fderiv ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ *
            (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) x v) •
          ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) := by
    rw [show (fun y ↦ f y * g y) = _ from funext hexp]
    rw [grassmannLineDeriv_sum v _ fun S₁ _ ↦ grassmannDiffAt_sum _ fun S₂ _ ↦
      grassmannDiffAt_smul ((hf S₁).fun_mul (hg S₂)) (grassmannDiffAt_const _ x)]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [grassmannLineDeriv_sum v _ fun S₂ _ ↦
      grassmannDiffAt_smul ((hf S₁).fun_mul (hg S₂)) (grassmannDiffAt_const _ x)]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    rw [grassmannLineDeriv_smul v ((hf S₁).fun_mul (hg S₂)) (grassmannDiffAt_const _ x),
      grassmannLineDeriv_const, smul_zero, add_zero]
  rw [hL]
  have hR1 : grassmannLineDeriv v f x * g x =
      ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        ((fderiv ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁) x v) *
          (grassmannBasis K).ExteriorAlgebra.repr (g x) S₂) •
          ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) := by
    calc grassmannLineDeriv v f x * g x
        = (∑ S₁, (fderiv ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁) x v) •
            (grassmannBasis K).ExteriorAlgebra S₁) *
          (∑ S₂, (grassmannBasis K).ExteriorAlgebra.repr (g x) S₂ •
            (grassmannBasis K).ExteriorAlgebra S₂) := by
          rw [grassmannLineDeriv, (grassmannBasis K).ExteriorAlgebra.sum_repr]
      _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ ↦ smul_mul_smul_comm _ _ _ _
  have hR2 : f x * grassmannLineDeriv v g x =
      ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        ((grassmannBasis K).ExteriorAlgebra.repr (f x) S₁ *
          (fderiv ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) x v)) •
          ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) := by
    calc f x * grassmannLineDeriv v g x
        = (∑ S₁, (grassmannBasis K).ExteriorAlgebra.repr (f x) S₁ •
            (grassmannBasis K).ExteriorAlgebra S₁) *
          (∑ S₂, (fderiv ℝ (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) x v) •
            (grassmannBasis K).ExteriorAlgebra S₂) := by
          rw [grassmannLineDeriv, (grassmannBasis K).ExteriorAlgebra.sum_repr]
      _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ ↦ smul_mul_smul_comm _ _ _ _
  rw [hR1, hR2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
  have hd := ((hf S₁).hasFDerivAt.mul (hg S₂).hasFDerivAt).fderiv
  have hmul_eq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁ *
      (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) =
      (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (f y) S₁) *
      (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (g y) S₂) := rfl
  rw [hmul_eq, hd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_smul, add_comm]
  congr 1; congr 1; ring

private lemma grassmannLineDeriv_linearMap {K K' : ℕ} (v : E)
    (L : ComplexGrassmannAlgebra K →ₗ[ℂ] ComplexGrassmannAlgebra K')
    {f : E → ComplexGrassmannAlgebra K} {x : E} (hf : GrassmannDiffAt f x) :
    grassmannLineDeriv v (fun y ↦ L (f y)) x = L (grassmannLineDeriv v f x) := by
  have hexp : (fun y ↦ L (f y)) = fun y ↦ ∑ S : Finset (Fin (2 * K)),
      ((grassmannBasis K).ExteriorAlgebra.repr (f y) S) •
        L ((grassmannBasis K).ExteriorAlgebra S) := by
    funext y
    calc L (f y)
        = L (∑ S, (grassmannBasis K).ExteriorAlgebra.repr (f y) S •
            (grassmannBasis K).ExteriorAlgebra S) := by
          rw [(grassmannBasis K).ExteriorAlgebra.sum_repr]
      _ = _ := by rw [map_sum]; refine Finset.sum_congr rfl fun S _ ↦ map_smul _ _ _
  rw [hexp, grassmannLineDeriv_sum v _ fun S _ ↦
      grassmannDiffAt_smul (hf S) (grassmannDiffAt_const _ x),
    grassmannLineDeriv, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [grassmannLineDeriv_smul v (hf S) (grassmannDiffAt_const _ x), grassmannLineDeriv_const,
    smul_zero, add_zero, map_smul]

private lemma grassmannLineDeriv_schwartz {K : ℕ} (v : E) (F : SchwartzSuperfunction E K) (x : E) :
    grassmannLineDeriv v F.eval x = (F.lineDerivOp v).eval x := by
  rw [grassmannLineDeriv, SchwartzSuperfunction.eval_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have heq : (fun y ↦ (grassmannBasis K).ExteriorAlgebra.repr (F.eval y) S) = F.coeff S := by
    funext y; exact SchwartzSuperfunction.repr_eval F y S
  rw [heq, SchwartzSuperfunction.lineDerivOp_coeff, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Odd graded differential-contraction localization operator on `E × Λ_{2K}`:
`D = ∑_p ω_p ∂_{v_p} + ∑_q c_q(x) ι_{φ_q}`. -/
structure OddLocalizationOp (E : Type*) (K : ℕ) where
  /-- Bosonic directional-derivative terms `(ω_p, v_p)` with degree-1 odd coefficient `ω_p`. -/
  bTerm : List (↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) × E)
  /-- Fermionic contraction terms `(c_q, φ_q)` with scalar coefficient `c_q` and dual `φ_q`. -/
  fTerm : List ((E → ℂ) × Module.Dual ℂ (Fin K ⊕ Fin K → ℂ))

/-- Pointwise evaluation of an `OddLocalizationOp` on a Grassmann-valued map. -/
def OddLocalizationOp.apply {K : ℕ} (D : OddLocalizationOp E K)
    (f : E → ComplexGrassmannAlgebra K) (x : E) : ComplexGrassmannAlgebra K :=
  (D.bTerm.map fun p ↦ (p.1 : ComplexGrassmannAlgebra K) * grassmannLineDeriv p.2 f x).sum +
    (D.fTerm.map fun q ↦ q.1 x • CliffordAlgebra.contractLeft (Q := 0) q.2 (f x)).sum

private lemma exteriorPower_one_le_grading_one {K : ℕ} {a : ComplexGrassmannAlgebra K}
    (ha : a ∈ ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) : a ∈ grassmannGrading K 1 := by
  change a ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 1 at ha
  rw [pow_one] at ha; obtain ⟨v, rfl⟩ := ha
  rw [grassmannGrading_def]; exact CliffordAlgebra.ι_mem_evenOdd_one _ v

private lemma odd_mul_eq_involute_mul {K : ℕ} {w : ComplexGrassmannAlgebra K}
    (hw : w ∈ grassmannGrading K 1) (a : ComplexGrassmannAlgebra K) :
    w * a = CliffordAlgebra.involute (Q := 0) a * w := by
  obtain ⟨a0, a1, ha⟩ := grassmann_even_odd_exists a
  rw [ha, mul_add, map_add, add_mul,
    CliffordAlgebra.involute_eq_of_mem_even (mem_evenOdd_of_mem_grading a0.2),
    CliffordAlgebra.involute_eq_of_mem_odd (mem_evenOdd_of_mem_grading a1.2),
    neg_mul, (commute_of_mem_zero a0.2 w).eq, odd_mul_odd_comm hw a1.2]

private lemma list_sum_add {M : Type*} [AddCommMonoid M] {α : Type*} (L : List α)
    (f g : α → M) : (L.map fun a ↦ f a + g a).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, add_assoc, add_left_comm]

private lemma list_sum_smul {M : Type*} [AddCommMonoid M] [Module ℂ M] {α : Type*} (L : List α)
    (c : ℂ) (f : α → M) : (L.map fun a ↦ c • f a).sum = c • (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, smul_add]

private lemma list_sum_mul_right {R : Type*} [NonUnitalNonAssocSemiring R] {α : Type*}
    (L : List α) (f : α → R) (b : R) : (L.map fun a ↦ f a * b).sum = (L.map f).sum * b := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, add_mul]

private lemma list_sum_mul_left {R : Type*} [NonUnitalNonAssocSemiring R] {α : Type*}
    (L : List α) (b : R) (f : α → R) : (L.map fun a ↦ b * f a).sum = b * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, mul_add]

theorem OddLocalizationOp.apply_add {K : ℕ} (D : OddLocalizationOp E K)
    {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    D.apply (fun y ↦ f y + g y) x = D.apply f x + D.apply g x := by
  simp only [OddLocalizationOp.apply]
  have hb : (D.bTerm.map fun p ↦ (p.1 : _) * grassmannLineDeriv p.2 (fun y ↦ f y + g y) x).sum =
      (D.bTerm.map fun p ↦ (p.1 : _) * grassmannLineDeriv p.2 f x).sum +
      (D.bTerm.map fun p ↦ (p.1 : _) * grassmannLineDeriv p.2 g x).sum := by
    rw [← list_sum_add]; congr 1; refine List.map_congr_left fun p _ ↦ ?_
    rw [grassmannLineDeriv_add p.2 hf hg, mul_add]
  have hf' : (D.fTerm.map fun q ↦ q.1 x •
        CliffordAlgebra.contractLeft (Q := 0) q.2 (f x + g x)).sum =
      (D.fTerm.map fun q ↦ q.1 x • CliffordAlgebra.contractLeft (Q := 0) q.2 (f x)).sum +
      (D.fTerm.map fun q ↦ q.1 x • CliffordAlgebra.contractLeft (Q := 0) q.2 (g x)).sum := by
    rw [← list_sum_add]; congr 1; refine List.map_congr_left fun q _ ↦ ?_
    rw [map_add, smul_add]
  rw [hb, hf']; abel

theorem OddLocalizationOp.apply_smul_const {K : ℕ} (D : OddLocalizationOp E K) (c : ℂ)
    {f : E → ComplexGrassmannAlgebra K} {x : E} (hf : GrassmannDiffAt f x) :
    D.apply (fun y ↦ c • f y) x = c • D.apply f x := by
  simp only [OddLocalizationOp.apply, smul_add]
  congr 1
  · rw [← list_sum_smul]; congr 1; refine List.map_congr_left fun p _ ↦ ?_
    rw [grassmannLineDeriv_smul_const p.2 c hf, mul_smul_comm]
  · rw [← list_sum_smul]; congr 1; refine List.map_congr_left fun q _ ↦ ?_
    rw [map_smul, smul_comm]

theorem OddLocalizationOp.apply_neg {K : ℕ} (D : OddLocalizationOp E K)
    {f : E → ComplexGrassmannAlgebra K} {x : E} (hf : GrassmannDiffAt f x) :
    D.apply (fun y ↦ -f y) x = -D.apply f x := by
  have heq : (fun y ↦ -f y) = fun y ↦ (-1 : ℂ) • f y := funext fun y ↦ by simp
  rw [heq, D.apply_smul_const (-1) hf, neg_one_smul]

theorem OddLocalizationOp.apply_sub {K : ℕ} (D : OddLocalizationOp E K)
    {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    D.apply (fun y ↦ f y - g y) x = D.apply f x - D.apply g x := by
  have heq : (fun y ↦ f y - g y) = fun y ↦ f y + (-g y) := funext fun y ↦ sub_eq_add_neg _ _
  rw [heq, D.apply_add hf (grassmannDiffAt_neg hg), D.apply_neg hg, sub_eq_add_neg]

theorem OddLocalizationOp.apply_sum {K : ℕ} (D : OddLocalizationOp E K) {ι : Type*}
    (s : Finset ι) {f : ι → E → ComplexGrassmannAlgebra K} {x : E}
    (hf : ∀ i ∈ s, GrassmannDiffAt (f i) x) :
    D.apply (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, D.apply (f i) x := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [OddLocalizationOp.apply, grassmannLineDeriv_const, List.map_const']
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [D.apply_add (hf a (Finset.mem_cons_self a s))
      (grassmannDiffAt_sum s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

theorem OddLocalizationOp.apply_algebraMap {K : ℕ} (D : OddLocalizationOp E K)
    {c : E → ℂ} {x : E} (hc : DifferentiableAt ℝ c x) :
    D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (c y)) x =
      (D.bTerm.map fun p ↦ (fderiv ℝ c x p.2) • (p.1 : ComplexGrassmannAlgebra K)).sum := by
  simp only [OddLocalizationOp.apply]
  have hf0 : (D.fTerm.map fun q ↦ q.1 x •
      CliffordAlgebra.contractLeft (Q := 0) q.2
        (algebraMap ℂ (ComplexGrassmannAlgebra K) (c x))).sum = 0 := by
    have h0 : ∀ q ∈ D.fTerm, q.1 x • CliffordAlgebra.contractLeft (Q := 0) q.2
        (algebraMap ℂ (ComplexGrassmannAlgebra K) (c x)) = 0 := fun q _ ↦ by
      rw [CliffordAlgebra.contractLeft_algebraMap, smul_zero]
    rw [List.sum_eq_zero]
    intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact h0 q hq
  rw [hf0, add_zero]
  congr 1; refine List.map_congr_left fun p _ ↦ ?_
  rw [grassmannLineDeriv_algebraMap p.2 hc, ← Algebra.commutes, ← Algebra.smul_def]

theorem OddLocalizationOp.apply_const_gen {K : ℕ} (D : OddLocalizationOp E K)
    (v : Fin K ⊕ Fin K → ℂ) (x : E) :
    D.apply (fun _ : E ↦ ExteriorAlgebra.ι ℂ v) x =
      algebraMap ℂ (ComplexGrassmannAlgebra K) ((D.fTerm.map fun q ↦ q.1 x * q.2 v).sum) := by
  simp only [OddLocalizationOp.apply, grassmannLineDeriv_const, mul_zero, List.map_const',
    List.sum_replicate, smul_zero, zero_add]
  have hterm : ∀ L : List ((E → ℂ) × Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)),
      (L.map fun q ↦ q.1 x •
        CliffordAlgebra.contractLeft (Q := 0) q.2 (ExteriorAlgebra.ι ℂ v)).sum =
      algebraMap ℂ (ComplexGrassmannAlgebra K) ((L.map fun q ↦ q.1 x * q.2 v).sum) := by
    intro L; induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.map_cons, List.sum_cons, ih, map_add]
      congr 1
      change q.1 x • CliffordAlgebra.contractLeft (Q := 0) q.2 (CliffordAlgebra.ι 0 v) = _
      rw [CliffordAlgebra.contractLeft_ι, Algebra.smul_def, ← map_mul]
  exact hterm D.fTerm

theorem OddLocalizationOp.apply_algebraMap_mem_exteriorPower_one {K : ℕ}
    (D : OddLocalizationOp E K) {c : E → ℂ} {x : E} (hc : DifferentiableAt ℝ c x) :
    D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (c y)) x ∈
      ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ) := by
  rw [D.apply_algebraMap hc]
  have hsum : ∀ L : List (ComplexGrassmannAlgebra K),
      (∀ y ∈ L, y ∈ ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) → L.sum ∈ ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ) := by
    intro L; induction L with
    | nil => intro _; exact Submodule.zero_mem _
    | cons a L ih =>
      intro hL; exact Submodule.add_mem _ (hL a List.mem_cons_self)
        (ih fun y hy ↦ hL y (List.mem_cons_of_mem a hy))
  refine hsum _ fun y hy ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
  exact Submodule.smul_mem _ _ p.1.2

theorem OddLocalizationOp.apply_mul {K : ℕ} (D : OddLocalizationOp E K)
    {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x) :
    D.apply (fun y ↦ f y * g y) x =
      D.apply f x * g x + CliffordAlgebra.involute (Q := 0) (f x) * D.apply g x := by
  simp only [OddLocalizationOp.apply, add_mul, mul_add]
  have hb : (D.bTerm.map fun p ↦ (p.1 : _) * grassmannLineDeriv p.2 (fun y ↦ f y * g y) x).sum =
      (D.bTerm.map fun p ↦ (p.1 : _) * grassmannLineDeriv p.2 f x).sum * g x +
      CliffordAlgebra.involute (Q := 0) (f x) *
        (D.bTerm.map fun p ↦ (p.1 : _) * grassmannLineDeriv p.2 g x).sum := by
    rw [← list_sum_mul_right, ← list_sum_mul_left, ← list_sum_add]
    congr 1; refine List.map_congr_left fun p _ ↦ ?_
    rw [grassmannLineDeriv_mul p.2 hf hg, mul_add, ← mul_assoc (p.1 : ComplexGrassmannAlgebra K),
      ← mul_assoc (p.1 : ComplexGrassmannAlgebra K),
      odd_mul_eq_involute_mul (exteriorPower_one_le_grading_one p.1.2) (f x), mul_assoc, mul_assoc]
  have hf' : (D.fTerm.map fun q ↦ q.1 x •
        CliffordAlgebra.contractLeft (Q := 0) q.2 (f x * g x)).sum =
      (D.fTerm.map fun q ↦ q.1 x • CliffordAlgebra.contractLeft (Q := 0) q.2 (f x)).sum * g x +
      CliffordAlgebra.involute (Q := 0) (f x) *
        (D.fTerm.map fun q ↦ q.1 x • CliffordAlgebra.contractLeft (Q := 0) q.2 (g x)).sum := by
    rw [← list_sum_mul_right, ← list_sum_mul_left, ← list_sum_add]
    congr 1; refine List.map_congr_left fun q _ ↦ ?_
    rw [CliffordAlgebra.contractLeft_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  rw [hb, hf']; abel

theorem OddLocalizationOp.apply_involute {K : ℕ} (D : OddLocalizationOp E K)
    {f : E → ComplexGrassmannAlgebra K} {x : E} (hf : GrassmannDiffAt f x) :
    D.apply (fun y ↦ CliffordAlgebra.involute (Q := 0) (f y)) x =
      -CliffordAlgebra.involute (Q := 0) (D.apply f x) := by
  simp only [OddLocalizationOp.apply, map_add, neg_add]
  have hinv_sum : ∀ L : List (ComplexGrassmannAlgebra K),
      CliffordAlgebra.involute (Q := 0) L.sum =
        (L.map fun y ↦ CliffordAlgebra.involute (Q := 0) y).sum := by
    intro L; induction L with
    | nil => simp
    | cons a L ih => simp [map_add, ih]
  have hneg_sum : ∀ L : List (ComplexGrassmannAlgebra K),
      -(L.sum) = (L.map fun y ↦ -y).sum := by
    intro L; induction L with
    | nil => simp
    | cons a L ih => simp [ih, add_comm]
  congr 1
  · rw [hinv_sum, hneg_sum, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun p _ ↦ ?_
    dsimp [Function.comp]
    change (p.1 : ComplexGrassmannAlgebra K) *
        grassmannLineDeriv p.2 (fun y ↦ (CliffordAlgebra.involute (Q := 0)).toLinearMap (f y)) x = _
    rw [grassmannLineDeriv_linearMap p.2 (CliffordAlgebra.involute (Q := 0)).toLinearMap hf,
      map_mul, CliffordAlgebra.involute_eq_of_mem_odd
        (mem_evenOdd_of_mem_grading (exteriorPower_one_le_grading_one p.1.2)), neg_mul, neg_neg]
    rfl
  · rw [hinv_sum, hneg_sum, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun q _ ↦ ?_
    dsimp [Function.comp]
    have hcl : ∀ w : ComplexGrassmannAlgebra K,
        CliffordAlgebra.contractLeft (Q := 0) q.2 (CliffordAlgebra.involute (Q := 0) w) =
        -CliffordAlgebra.involute (Q := 0) (CliffordAlgebra.contractLeft (Q := 0) q.2 w) := by
      intro w; induction w using ExteriorAlgebra.induction with
      | algebraMap c => simp [CliffordAlgebra.contractLeft_algebraMap]
      | ι v =>
        change CliffordAlgebra.contractLeft (Q := 0) q.2
            (CliffordAlgebra.involute (Q := 0) (CliffordAlgebra.ι 0 v)) =
          -CliffordAlgebra.involute (Q := 0)
            (CliffordAlgebra.contractLeft (Q := 0) q.2 (CliffordAlgebra.ι 0 v))
        rw [CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.contractLeft_ι, AlgHom.commutes]
      | add a b iha ihb =>
        rw [map_add, map_add, map_add, map_add, iha, ihb, neg_add]
      | mul a b iha ihb =>
        rw [map_mul, CliffordAlgebra.contractLeft_mul, CliffordAlgebra.contractLeft_mul,
          map_add, map_mul, map_mul, iha, ihb, neg_add, neg_mul, mul_neg]
    rw [hcl, map_smul, smul_neg]

private lemma iteratedFDeriv_complex_swap01 {N₀ : ℕ} {g : (Fin N₀ → ℂ) → ℂ}
    (hg : ContDiff ℂ ∞ g) (n : ℕ) (w : Fin N₀ → ℂ) (v₁ v₂ : Fin N₀ → ℂ)
    (m : Fin n → Fin N₀ → ℂ) :
    iteratedFDeriv ℂ (n + 2) g w (Fin.cons v₁ (Fin.cons v₂ m)) =
      iteratedFDeriv ℂ (n + 2) g w (Fin.cons v₂ (Fin.cons v₁ m)) := by
  let h : (Fin N₀ → ℂ) → ℂ := fun y ↦ iteratedFDeriv ℂ n g y m
  have hh_cd : ContDiff ℂ ∞ h :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ m).contDiff.comp
      (hg.iteratedFDeriv_right (m := ∞) (by simp))
  have hh_deriv : ∀ y u, fderiv ℂ h y u = iteratedFDeriv ℂ (n + 1) g y (Fin.cons u m) := by
    intro y u
    have hd : HasFDerivAt (iteratedFDeriv ℂ n g) (fderiv ℂ (iteratedFDeriv ℂ n g) y) y :=
      (hg.differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) y).hasFDerivAt
    have h1 := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ m).hasFDerivAt.comp
      y hd).fderiv
    change (fderiv ℂ ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ m) ∘
      iteratedFDeriv ℂ n g) y) u = _
    rw [h1, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_apply_left]; rfl
  have hh2 : ∀ u₁ u₂, iteratedFDeriv ℂ (n + 2) g w (Fin.cons u₁ (Fin.cons u₂ m)) =
      iteratedFDeriv ℝ 2 h w ![u₁, u₂] := fun u₁ u₂ ↦ by
    have hd1 : HasFDerivAt (fun y ↦ fderiv ℂ h y u₂)
        ((ContinuousLinearMap.apply ℂ ℂ u₂).comp (fderiv ℂ (fderiv ℂ h) w)) w :=
      (ContinuousLinearMap.apply ℂ ℂ u₂).hasFDerivAt.comp w
        ((hh_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w).hasFDerivAt
    have hEq1 : (fun y ↦ iteratedFDeriv ℂ (n + 1) g y (Fin.cons u₂ m)) =
        fun y ↦ fderiv ℂ h y u₂ := funext fun y ↦ (hh_deriv y u₂).symm
    have hL : iteratedFDeriv ℂ (n + 2) g w (Fin.cons u₁ (Fin.cons u₂ m)) =
        fderiv ℂ (fun y ↦ fderiv ℂ h y u₂) w u₁ := by
      have hd' : HasFDerivAt (iteratedFDeriv ℂ (n + 1) g)
          (fderiv ℂ (iteratedFDeriv ℂ (n + 1) g) w) w :=
        (hg.differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (n + 1))) w).hasFDerivAt
      have hcomp := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (n + 1) ↦ Fin N₀ → ℂ) ℂ
        (Fin.cons u₂ m)).hasFDerivAt.comp w hd').fderiv
      rw [iteratedFDeriv_succ_apply_left]
      change (ContinuousMultilinearMap.apply ℂ (fun _ : Fin (n + 1) ↦ Fin N₀ → ℂ) ℂ
        (Fin.cons u₂ m)) (fderiv ℂ (iteratedFDeriv ℂ (n + 1) g) w u₁) = _
      rw [← ContinuousLinearMap.comp_apply, ← hcomp]
      change fderiv ℂ (fun y ↦ iteratedFDeriv ℂ (n + 1) g y (Fin.cons u₂ m)) w u₁ = _
      rw [hEq1]
    have hR1 : ∀ y, fderiv ℝ h y u₂ = fderiv ℂ h y u₂ := fun y ↦ by
      have := ((hh_cd.differentiable (by simp) y).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [this]; rfl
    have hR2 : fderiv ℝ (fun y ↦ fderiv ℝ h y u₂) w u₁ =
        fderiv ℂ (fun y ↦ fderiv ℂ h y u₂) w u₁ := by
      simp_rw [hR1]
      have := (hd1.restrictScalars ℝ).fderiv
      rw [this, hd1.fderiv]; rfl
    have hR3 : iteratedFDeriv ℝ 2 h w ![u₁, u₂] = fderiv ℝ (fun y ↦ fderiv ℝ h y u₂) w u₁ := by
      rw [iteratedFDeriv_two_apply]
      have hdR : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) w) w :=
        (((hh_cd.restrict_scalars ℝ).fderiv_right (m := ∞) (by simp)).differentiable
          (by simp) w).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.apply ℝ ℂ u₂).hasFDerivAt.comp w hdR).fderiv
      change (ContinuousLinearMap.apply ℝ ℂ u₂) (fderiv ℝ (fderiv ℝ h) w u₁) = _
      rw [← ContinuousLinearMap.comp_apply, ← hcomp]; rfl
    rw [hL, ← hR2, hR3]
  rw [hh2 v₁ v₂, hh2 v₂ v₁]
  exact ((hh_cd.restrict_scalars ℝ).contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; simp)).iteratedFDeriv_cons

private lemma iteratedFDeriv_complex_move_to_front {N₀ : ℕ} {g : (Fin N₀ → ℂ) → ℂ}
    (hg : ContDiff ℂ ∞ g) : ∀ (n : ℕ) (w : Fin N₀ → ℂ) (p : Fin (n + 1))
      (m : Fin (n + 1) → Fin N₀ → ℂ),
    iteratedFDeriv ℂ (n + 1) g w m =
      iteratedFDeriv ℂ (n + 1) g w (Fin.cons (m p) (m ∘ p.succAbove))
  | 0, w, p, m => by
    fin_cases p; congr 1; ext i; fin_cases i; rfl
  | n + 1, w, p, m => by
    refine Fin.cases ?_ ?_ p
    · congr 1; ext i; refine Fin.cases rfl (fun j ↦ rfl) i
    · intro q
      have hstep : ∀ y, iteratedFDeriv ℂ (n + 1) g y (Fin.tail m) =
          iteratedFDeriv ℂ (n + 1) g y (Fin.cons (m q.succ) (Fin.tail m ∘ q.succAbove)) :=
        fun y ↦ iteratedFDeriv_complex_move_to_front hg n y q (Fin.tail m)
      have h1 : iteratedFDeriv ℂ (n + 2) g w m =
          iteratedFDeriv ℂ (n + 2) g w
            (Fin.cons (m 0) (Fin.cons (m q.succ) (Fin.tail m ∘ q.succAbove))) := by
        have happly : ∀ u : Fin (n + 1) → Fin N₀ → ℂ,
            iteratedFDeriv ℂ (n + 2) g w (Fin.cons (m 0) u) =
              fderiv ℂ (fun y ↦ iteratedFDeriv ℂ (n + 1) g y u) w (m 0) := fun u ↦ by
          have hd := (hg.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (n + 1))) w).hasFDerivAt
          have hc := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (n + 1) ↦ Fin N₀ → ℂ) ℂ
            u).hasFDerivAt.comp w hd).fderiv
          rw [iteratedFDeriv_succ_apply_left]
          change (ContinuousMultilinearMap.apply ℂ (fun _ : Fin (n + 1) ↦ Fin N₀ → ℂ) ℂ u)
            (fderiv ℂ (iteratedFDeriv ℂ (n + 1) g) w (m 0)) = _
          rw [← ContinuousLinearMap.comp_apply, ← hc]; rfl
        have hm : m = Fin.cons (m 0) (Fin.tail m) := (Fin.cons_self_tail m).symm
        conv_lhs => rw [hm]
        rw [happly (Fin.tail m), happly (Fin.cons (m q.succ) (Fin.tail m ∘ q.succAbove)),
          funext hstep]
      rw [h1, iteratedFDeriv_complex_swap01 hg n w (m 0) (m q.succ)]
      congr 1; ext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Fin.cons_succ, Function.comp_apply]
      refine Fin.cases ?_ ?_ j
      · simp [Fin.succAbove]
      · intro k
        have hidx : q.succ.succAbove k.succ = (q.succAbove k).succ := by
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> simp <;> omega
        rw [hidx]; rfl

private lemma involute_grassmannBasis (K : ℕ) (S : Finset (Fin (2 * K))) :
    CliffordAlgebra.involute (Q := 0) ((grassmannBasis K).ExteriorAlgebra S) =
      ((-1 : ℂ) ^ S.card) • (grassmannBasis K).ExteriorAlgebra S := by
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  rw [← hlen]
  induction (S.sort (· ≤ ·)) with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, ih]
    have hι : CliffordAlgebra.involute (Q := 0) (ExteriorAlgebra.ι ℂ (grassmannBasis K a)) =
        -ExteriorAlgebra.ι ℂ (grassmannBasis K a) := CliffordAlgebra.involute_ι _
    rw [hι, neg_mul, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

private lemma odd_mul_prod_soul_eq_zero {K : ℕ} {w : ComplexGrassmannAlgebra K}
    (hw : w ∈ ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) (s : Fin K → ComplexGrassmannAlgebra K)
    (heven : ∀ r, s r ∈ grassmannGrading K 0) (hbody : ∀ r, grassmannBody K (s r) = 0) :
    w * (List.ofFn s).prod = 0 := by
  have hge2 : ∀ x : ComplexGrassmannAlgebra K,
      x ∈ grassmannGrading K 0 → grassmannBody K x = 0 →
      x ∈ ⨆ (d : ℕ) (_ : 2 ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) := by
    intro x hxe hxb
    rw [← (grassmannBasis K).ExteriorAlgebra.sum_repr x]
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    by_cases h2 : 2 ≤ S.card
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem S.card
        (Submodule.mem_iSup_of_mem h2 (grassmannBasis_mem_exteriorPower K S)))
    · suffices hc : (grassmannBasis K).ExteriorAlgebra.repr x S = 0 by
        rw [hc, zero_smul]; exact Submodule.zero_mem _
      have hcard : S.card = 0 ∨ S.card = 1 := by omega
      rcases hcard with h0 | h1
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        subst hSe
        have hbd : grassmannBody K x = (grassmannBasis K).ExteriorAlgebra.repr x ∅ := by
          conv_lhs => rw [← (grassmannBasis K).ExteriorAlgebra.sum_repr x]
          rw [map_sum, Finset.sum_eq_single ∅]
          · rw [map_smul, Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp
          · intro T _ hT
            have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
            rw [map_smul, Module.Basis.exteriorAlgebra_eq_prod_map_sort, map_list_prod]
            obtain ⟨t₀, ht₀⟩ := hTne
            have hhead : (T.sort (· ≤ ·)).head (List.ne_nil_of_mem
                ((Finset.mem_sort (· ≤ ·)).mpr ht₀)) ∈ T.sort (· ≤ ·) := List.head_mem _
            have h0' : ((T.sort (· ≤ ·)).map fun i ↦
                grassmannBody K (ExteriorAlgebra.ι ℂ (grassmannBasis K i))).prod = 0 := by
              refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hhead, ?_⟩)
              simp [grassmannBody_def, exteriorAugmentation_ι]
            rw [List.map_map, List.map_map]
            change ((grassmannBasis K).ExteriorAlgebra.repr x T) •
              ((T.sort (· ≤ ·)).map fun i ↦
                grassmannBody K (ExteriorAlgebra.ι ℂ (grassmannBasis K i))).prod = 0
            rw [h0', smul_zero]
          · intro h; exact absurd (Finset.mem_univ ∅) h
        rw [← hbd, hxb]
      · have hinv : CliffordAlgebra.involute (Q := 0) x = x :=
          CliffordAlgebra.involute_eq_of_mem_even (mem_evenOdd_of_mem_grading hxe)
        have hrep : (grassmannBasis K).ExteriorAlgebra.repr
            (CliffordAlgebra.involute (Q := 0) x) S =
            ((-1 : ℂ) ^ S.card) * (grassmannBasis K).ExteriorAlgebra.repr x S := by
          have h1' : CliffordAlgebra.involute (Q := 0) x =
              ∑ T : Finset (Fin (2 * K)),
                (((grassmannBasis K).ExteriorAlgebra.repr x T) * (-1 : ℂ) ^ T.card) •
                  (grassmannBasis K).ExteriorAlgebra T := by
            conv_lhs => rw [← (grassmannBasis K).ExteriorAlgebra.sum_repr x]
            rw [map_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [map_smul, involute_grassmannBasis, smul_smul]
          rw [h1', map_sum, finsupp_sum_apply, Finset.sum_eq_single S]
          · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, mul_one, mul_comm]
          · intro T _ hTS
            rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (Ne.symm hTS), smul_zero]
          · intro h; exact absurd (Finset.mem_univ S) h
        rw [hinv, h1, pow_one, neg_one_mul] at hrep
        have h2c : (2 : ℂ) * (grassmannBasis K).ExteriorAlgebra.repr x S = 0 := by
          linear_combination hrep
        exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
  have hdeg : ∀ (n : ℕ) (u : Fin n → ComplexGrassmannAlgebra K),
      (∀ r, u r ∈ grassmannGrading K 0) → (∀ r, grassmannBody K (u r) = 0) →
      (List.ofFn u).prod ∈ ⨆ (d : ℕ) (_ : 2 * n ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) := by
    intro n; induction n with
    | zero =>
      intro _ _ _; rw [List.ofFn_zero, List.prod_nil, mul_zero]
      exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem le_rfl (by simp))
    | succ n ih =>
      intro u hev hb
      rw [List.ofFn_succ', List.prod_concat]
      have h1 := ih (fun r ↦ u r.castSucc) (fun r ↦ hev r.castSucc) (fun r ↦ hb r.castSucc)
      have h2 := hge2 (u (Fin.last n)) (hev (Fin.last n)) (hb (Fin.last n))
      have hmul : (⨆ (d : ℕ) (_ : 2 * n ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) *
          (⨆ (d : ℕ) (_ : 2 ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) ≤
          ⨆ (d : ℕ) (_ : 2 * (n + 1) ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) := by
        simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
        exact iSup₂_le fun d₁ hd₁ ↦ iSup₂_le fun d₂ hd₂ ↦ Submodule.mul_le.mpr fun a ha b hb ↦
          Submodule.mem_iSup_of_mem (d₁ + d₂)
            (Submodule.mem_iSup_of_mem (by omega) (SetLike.mul_mem_graded ha hb))
      exact hmul (Submodule.mul_mem_mul h1 h2)
  have hprod := hdeg K s heven hbody
  have hle : (⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) *
      (⨆ (d : ℕ) (_ : 2 * K ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) ≤ ⊥ := by
    rw [Submodule.mul_iSup]
    refine iSup_le fun d ↦ ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun hd ↦ Submodule.mul_le.mpr fun a ha b hb ↦ ?_
    have hmem : a * b ∈ ⋀[ℂ]^(1 + d) (Fin K ⊕ Fin K → ℂ) := SetLike.mul_mem_graded ha hb
    have hrank : Module.finrank ℂ (Fin K ⊕ Fin K → ℂ) < 1 + d := by simp; omega
    exact (Submodule.mem_bot ℂ).mpr
      (congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt (1 + d) hrank ⟨a * b, hmem⟩))
  exact (Submodule.mem_bot ℂ).mp (hle (Submodule.mul_mem_mul hw hprod))

private lemma OddLocalizationOp.apply_holomorphicEvenEval_eq_zero {N₀ K : ℕ}
    (D : OddLocalizationOp E K) {g : (Fin N₀ → ℂ) → ℂ} (hg : ContDiff ℂ ∞ g)
    {z : E → Fin N₀ → ↥(grassmannGrading K 0)} {x : E}
    (hdiff : ∀ i, GrassmannDiffAt (fun y ↦ (z y i : ComplexGrassmannAlgebra K)) x)
    (hDz : ∀ i, D.apply (fun y ↦ (z y i : ComplexGrassmannAlgebra K)) x = 0) :
    D.apply (fun y ↦ holomorphicEvenEval K g (z y)) x = 0 := by
  let b : E → Fin N₀ → ℂ := fun y i ↦ grassmannBody K (z y i : ComplexGrassmannAlgebra K)
  let s : E → Fin N₀ → ComplexGrassmannAlgebra K :=
    fun y i ↦ grassmannSoul K (z y i : ComplexGrassmannAlgebra K)
  have hb_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ b y i) x := fun i ↦ by
    have heq : (fun y ↦ b y i) = fun y ↦ ∑ S : Finset (Fin (2 * K)),
        (grassmannBody K ((grassmannBasis K).ExteriorAlgebra S)) *
          ((grassmannBasis K).ExteriorAlgebra.repr (z y i : ComplexGrassmannAlgebra K) S) := by
      funext y
      calc b y i
          = grassmannBody K (∑ S, (grassmannBasis K).ExteriorAlgebra.repr
              (z y i : ComplexGrassmannAlgebra K) S • (grassmannBasis K).ExteriorAlgebra S) := by
            dsimp only [b]; rw [(grassmannBasis K).ExteriorAlgebra.sum_repr]
        _ = _ := by
            rw [map_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [map_smul, smul_eq_mul, mul_comm]
    rw [heq]
    exact DifferentiableAt.fun_sum fun S _ ↦ (differentiableAt_const _).fun_mul (hdiff i S)
  have hs_diff : ∀ i, GrassmannDiffAt (fun y ↦ s y i) x := fun i ↦ by
    have heq : (fun y ↦ s y i) =
        fun y ↦ (z y i : ComplexGrassmannAlgebra K) +
          (-1 : ℂ) • algebraMap ℂ (ComplexGrassmannAlgebra K) (b y i) := by
      funext y; simp [s, b, grassmannSoul_def, sub_eq_add_neg]
    rw [heq]
    exact grassmannDiffAt_add (hdiff i)
      (grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_algebraMap (hb_diff i)))
  let db : Fin N₀ → ComplexGrassmannAlgebra K :=
    fun i ↦ D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (b y i)) x
  have hDs : ∀ i, D.apply (fun y ↦ s y i) x = -db i := fun i ↦ by
    have hsplit : (fun y ↦ (z y i : ComplexGrassmannAlgebra K)) =
        fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (b y i) + s y i := by
      funext y; exact (grassmannBody_add_soul K (z y i)).symm
    have h0 := hDz i
    rw [hsplit, D.apply_add (grassmannDiffAt_algebraMap (hb_diff i)) (hs_diff i)] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hprod_diff : ∀ (n : ℕ) (α : Fin n → Fin N₀),
      GrassmannDiffAt (fun y ↦ (List.ofFn fun r : Fin n ↦ s y (α r)).prod) x := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro α
      simp_rw [List.ofFn_succ', List.prod_concat]
      exact grassmannDiffAt_mul (ih fun r ↦ α r.castSucc) (hs_diff (α (Fin.last n)))
  have hprod_D_zero : ∀ α : Fin 0 → Fin N₀,
      D.apply (fun y ↦ (List.ofFn fun r : Fin 0 ↦ s y (α r)).prod) x = 0 := fun α ↦ by
    have h1 : (fun y : E ↦ (List.ofFn fun r : Fin 0 ↦ s y (α r)).prod) =
        fun _ ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) 1 := by funext _; simp
    rw [h1, D.apply_algebraMap (differentiableAt_const _)]
    simp [List.map_const']
  have hprod_D_succ : ∀ (n : ℕ) (α : Fin (n + 1) → Fin N₀),
      D.apply (fun y ↦ (List.ofFn fun r : Fin (n + 1) ↦ s y (α r)).prod) x =
        -∑ p : Fin (n + 1), db (α p) *
          (List.ofFn fun r : Fin n ↦ s x (α (p.succAbove r))).prod := by
    intro n; induction n with
    | zero =>
      intro α
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rw [Fin.sum_univ_one]
      exact hDs (α 0)
    | succ n ih =>
      intro α
      have hsplit : (fun y ↦ (List.ofFn fun r : Fin (n + 2) ↦ s y (α r)).prod) =
          fun y ↦ (List.ofFn fun r : Fin (n + 1) ↦ s y (α r.castSucc)).prod *
            s y (α (Fin.last (n + 1))) := by
        funext y; rw [List.ofFn_succ', List.prod_concat]
      have hev_prod : (List.ofFn fun r : Fin (n + 1) ↦ s x (α r.castSucc)).prod ∈
          grassmannGrading K 0 := by
        have hlist : ∀ (m : ℕ) (u : Fin m → ComplexGrassmannAlgebra K),
            (∀ r, u r ∈ grassmannGrading K 0) → (List.ofFn u).prod ∈ grassmannGrading K 0 := by
          intro m; induction m with
          | zero => intro _ _; simpa using SetLike.one_mem_graded (grassmannGrading K)
          | succ m ihm =>
            intro u hu; rw [List.ofFn_succ', List.prod_concat]
            simpa using SetLike.mul_mem_graded (ihm _ fun r ↦ hu r.castSucc) (hu (Fin.last m))
        exact hlist (n + 1) _ fun r ↦ grassmannSoul_mem_zero (z x (α r.castSucc)).2
      rw [hsplit, D.apply_mul (hprod_diff (n + 1) (fun r ↦ α r.castSucc))
        (hs_diff (α (Fin.last (n + 1)))), ih (fun r ↦ α r.castSucc),
        CliffordAlgebra.involute_eq_of_mem_even (mem_evenOdd_of_mem_grading hev_prod),
        hDs (α (Fin.last (n + 1))), neg_mul, mul_neg, ← neg_add, Finset.sum_mul]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_assoc]; congr 1
        rw [List.ofFn_succ', List.prod_concat]
        congr 1
        · exact congrArg List.prod (List.ofFn_inj.mpr (funext fun r ↦ by
            have h1 : p.castSucc.succAbove r.castSucc = (p.succAbove r).castSucc := by
              ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              split_ifs <;> simp
            rw [h1]))
        · have hlast : p.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
            ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
            split_ifs with h
            · exact absurd h (by omega)
            · rfl
          rw [hlast]
      · rw [(commute_of_mem_zero hev_prod (db (α (Fin.last (n + 1))))).eq]
        congr 1
        exact congrArg List.prod (List.ofFn_inj.mpr (funext fun r ↦ by simp [Fin.succAbove_last]))
  have hcoeff_diff : ∀ (n : ℕ) (α : Fin n → Fin N₀),
      DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) x := by
    intro n α
    have hcd : ContDiff ℂ ∞ (fun w : Fin N₀ → ℂ ↦
        iteratedFDeriv ℂ n g w (fun r ↦ Pi.single (α r) 1)) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ
        (fun r ↦ Pi.single (α r) 1)).contDiff.comp (hg.iteratedFDeriv_right (m := ∞) (by simp))
    have hb_all : DifferentiableAt ℝ b x := differentiableAt_pi.mpr hb_diff
    exact ((hcd.differentiable (by simp) (b x)).restrictScalars ℝ).comp x hb_all
  have hcoeff_D : ∀ (n : ℕ) (α : Fin n → Fin N₀),
      D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1))) x =
        ∑ j : Fin N₀, (iteratedFDeriv ℂ (n + 1) g (b x)
          (Fin.cons (Pi.single j 1) (fun r ↦ Pi.single (α r) 1))) • db j := by
    intro n α
    rw [D.apply_algebraMap (hcoeff_diff n α)]
    have hfd : ∀ v : E,
        fderiv ℝ (fun y ↦ iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) x v =
        ∑ j : Fin N₀, (fderiv ℝ (fun y ↦ b y j) x v) *
          iteratedFDeriv ℂ (n + 1) g (b x)
            (Fin.cons (Pi.single j 1) (fun r ↦ Pi.single (α r) 1)) := fun v ↦ by
      let h : (Fin N₀ → ℂ) → ℂ := fun w ↦ iteratedFDeriv ℂ n g w (fun r ↦ Pi.single (α r) 1)
      have hh_fderiv : HasFDerivAt h
          ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ
            (fun r ↦ Pi.single (α r) 1)).comp (fderiv ℂ (iteratedFDeriv ℂ n g) (b x))) (b x) :=
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ
          (fun r ↦ Pi.single (α r) 1)).hasFDerivAt.comp (b x)
          (hg.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) (b x)).hasFDerivAt
      have hb_all : HasFDerivAt b (fderiv ℝ b x) x := (differentiableAt_pi.mpr hb_diff).hasFDerivAt
      have hcomp := ((hh_fderiv.restrictScalars ℝ).comp x hb_all).fderiv
      change fderiv ℝ (h ∘ b) x v = _
      rw [hcomp, ContinuousLinearMap.comp_apply]
      change ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ
        (fun r ↦ Pi.single (α r) 1)).comp (fderiv ℂ (iteratedFDeriv ℂ n g) (b x)))
        (fderiv ℝ b x v) = _
      rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
      have hvec : fderiv ℝ b x v =
          ∑ j : Fin N₀, (fderiv ℝ (fun y ↦ b y j) x v) • Pi.single j 1 := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          have hproj := ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp x hb_all).fderiv
          change _ = fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) j) ∘ b) x v
          rw [hproj]; rfl
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hsucc : ∀ u : Fin N₀ → ℂ,
          fderiv ℂ (iteratedFDeriv ℂ n g) (b x) u (fun r ↦ Pi.single (α r) 1) =
          iteratedFDeriv ℂ (n + 1) g (b x) (Fin.cons u (fun r ↦ Pi.single (α r) 1)) := fun u ↦ by
        rw [iteratedFDeriv_succ_apply_left]; rfl
      rw [hsucc, hvec]
      let m0 : Fin (n + 1) → Fin N₀ → ℂ := Fin.cons (0 : Fin N₀ → ℂ) (fun r ↦ Pi.single (α r) 1)
      have hlin := (iteratedFDeriv ℂ (n + 1) g (b x)).toMultilinearMap.map_update_sum Finset.univ 0
        (fun j ↦ (fderiv ℝ (fun y ↦ b y j) x v) • (Pi.single j 1 : Fin N₀ → ℂ)) m0
      have hupd : Function.update m0 0
          (∑ j : Fin N₀, (fderiv ℝ (fun y ↦ b y j) x v) • (Pi.single j 1 : Fin N₀ → ℂ)) =
          Fin.cons (∑ j : Fin N₀, (fderiv ℝ (fun y ↦ b y j) x v) • (Pi.single j 1 : Fin N₀ → ℂ))
            (fun r ↦ Pi.single (α r) 1) := by
        ext r; refine Fin.cases (by simp [m0]) (fun k ↦ by simp [m0]) r
      rw [← hupd]
      change (iteratedFDeriv ℂ (n + 1) g (b x)).toMultilinearMap _ = _
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsm := (iteratedFDeriv ℂ (n + 1) g (b x)).toMultilinearMap.map_update_smul
        m0 0 (fderiv ℝ (fun y ↦ b y j) x v) (Pi.single j 1)
      rw [hsm, smul_eq_mul]
      refine congrArg (fderiv ℝ (fun y ↦ b y j) x v * ·) (congrArg _ ?_)
      ext r; refine Fin.cases (by simp [m0]) (fun k ↦ by simp [m0]) r
    have hdb : ∀ j, db j =
        (D.bTerm.map fun p ↦
          (fderiv ℝ (fun y ↦ b y j) x p.2) • (p.1 : ComplexGrassmannAlgebra K)).sum := fun j ↦
      D.apply_algebraMap (hb_diff j)
    simp_rw [hfd, hdb, ← list_sum_smul, Finset.sum_smul]
    have hcomm_sum : ∀ (L : List (↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) × E))
        (u : Fin N₀ → (↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) × E) → ComplexGrassmannAlgebra K),
        (L.map fun p ↦ ∑ j : Fin N₀, u j p).sum = ∑ j : Fin N₀, (L.map fun p ↦ u j p).sum := by
      intro L u; induction L with
      | nil => simp
      | cons a L ih => simp [ih, Finset.sum_add_distrib]
    rw [hcomm_sum]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    rw [smul_smul, mul_comm]
  let A : ℕ → ComplexGrassmannAlgebra K := fun n ↦
    (n.factorial : ℂ)⁻¹ • ∑ α : Fin n → Fin N₀, ∑ j : Fin N₀,
      (iteratedFDeriv ℂ (n + 1) g (b x) (Fin.cons (Pi.single j 1) (fun r ↦ Pi.single (α r) 1))) •
        (db j * (List.ofFn fun r : Fin n ↦ s x (α r)).prod)
  have hAK : A K = 0 := by
    dsimp only [A]
    suffices h0 : ∑ α : Fin K → Fin N₀, ∑ j : Fin N₀,
        (iteratedFDeriv ℂ (K + 1) g (b x)
          (Fin.cons (Pi.single j 1) (fun r ↦ Pi.single (α r) 1))) •
          (db j * (List.ofFn fun r : Fin K ↦ s x (α r)).prod) = 0 by
      rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [odd_mul_prod_soul_eq_zero (D.apply_algebraMap_mem_exteriorPower_one (hb_diff j))
      (fun r ↦ s x (α r)) (fun r ↦ grassmannSoul_mem_zero (z x (α r)).2)
      (fun r ↦ grassmannBody_soul K _), smul_zero]
  have hterm_D : ∀ n : ℕ,
      D.apply (fun y ↦ (n.factorial : ℂ)⁻¹ • ∑ α : Fin n → Fin N₀,
          (iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) •
            (List.ofFn fun r : Fin n ↦ s y (α r)).prod) x =
        A n - (match n with | 0 => 0 | m + 1 => A m) := fun n ↦ by
    have hsm_diff : ∀ α : Fin n → Fin N₀,
        GrassmannDiffAt (fun y ↦ (iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) •
          (List.ofFn fun r : Fin n ↦ s y (α r)).prod) x := fun α ↦
      grassmannDiffAt_smul (hcoeff_diff n α) (hprod_diff n α)
    rw [D.apply_smul_const _ (grassmannDiffAt_sum _ fun α _ ↦ hsm_diff α),
      D.apply_sum _ fun α _ ↦ hsm_diff α]
    have hinner : ∀ α : Fin n → Fin N₀,
        D.apply (fun y ↦ (iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) •
            (List.ofFn fun r : Fin n ↦ s y (α r)).prod) x =
        (∑ j : Fin N₀, (iteratedFDeriv ℂ (n + 1) g (b x)
            (Fin.cons (Pi.single j 1) (fun r ↦ Pi.single (α r) 1))) •
            (db j * (List.ofFn fun r : Fin n ↦ s x (α r)).prod)) +
          (iteratedFDeriv ℂ n g (b x) (fun r ↦ Pi.single (α r) 1)) •
            D.apply (fun y ↦ (List.ofFn fun r : Fin n ↦ s y (α r)).prod) x := fun α ↦ by
      have hmul_eq : (fun y ↦ (iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) •
            (List.ofFn fun r : Fin n ↦ s y (α r)).prod) =
          fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            (iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) *
            (List.ofFn fun r : Fin n ↦ s y (α r)).prod := by
        funext y; rw [Algebra.smul_def]
      rw [hmul_eq, D.apply_mul (grassmannDiffAt_algebraMap (hcoeff_diff n α)) (hprod_diff n α),
        hcoeff_D n α, Finset.sum_mul, AlgHom.commutes, ← Algebra.smul_def]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc _ _ _
    simp_rw [hinner, Finset.sum_add_distrib, smul_add]
    rw [sub_eq_add_neg]; congr 1
    cases n with
    | zero =>
      simp only [hprod_D_zero, smul_zero, Finset.sum_const_zero, neg_zero]
    | succ m =>
      simp_rw [hprod_D_succ, smul_neg, Finset.sum_neg_distrib, smul_neg]
      rw [neg_eq_iff_eq_neg, neg_neg]
      have hinner_smul : (∑ α : Fin (m + 1) → Fin N₀,
          (iteratedFDeriv ℂ (m + 1) g (b x) (fun r ↦ Pi.single (α r) 1)) •
            ∑ p : Fin (m + 1), db (α p) *
              (List.ofFn fun r : Fin m ↦ s x (α (p.succAbove r))).prod) =
          ∑ p : Fin (m + 1), ∑ α : Fin (m + 1) → Fin N₀,
            (iteratedFDeriv ℂ (m + 1) g (b x) (fun r ↦ Pi.single (α r) 1)) •
              (db (α p) * (List.ofFn fun r : Fin m ↦ s x (α (p.succAbove r))).prod) := by
        calc _ = ∑ α : Fin (m + 1) → Fin N₀, ∑ p : Fin (m + 1),
              (iteratedFDeriv ℂ (m + 1) g (b x) (fun r ↦ Pi.single (α r) 1)) •
                (db (α p) * (List.ofFn fun r : Fin m ↦ s x (α (p.succAbove r))).prod) :=
            Finset.sum_congr rfl fun α _ ↦ Finset.smul_sum
          _ = _ := Finset.sum_comm
      rw [hinner_smul]
      have hshift : ∀ p : Fin (m + 1),
          ∑ α : Fin (m + 1) → Fin N₀,
            (iteratedFDeriv ℂ (m + 1) g (b x) (fun r ↦ Pi.single (α r) 1)) •
              (db (α p) * (List.ofFn fun r : Fin m ↦ s x (α (p.succAbove r))).prod) =
          ∑ β : Fin m → Fin N₀, ∑ j : Fin N₀,
            (iteratedFDeriv ℂ (m + 1) g (b x)
              (Fin.cons (Pi.single j 1) (fun r ↦ Pi.single (β r) 1))) •
              (db j * (List.ofFn fun r : Fin m ↦ s x (β r)).prod) := fun p ↦ by
        let e : (Fin (m + 1) → Fin N₀) ≃ (Fin m → Fin N₀) × Fin N₀ :=
          { toFun := fun α ↦ (fun r ↦ α (p.succAbove r), α p)
            invFun := fun q ↦ p.insertNth q.2 q.1
            left_inv := fun α ↦ by
              ext i; refine Fin.succAboveCases p ?_ ?_ i
              · simp
              · intro r; simp
            right_inv := fun ⟨β, j⟩ ↦ by ext <;> simp }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun ⟨β, j⟩ _ ↦ ?_
        dsimp only [e, Equiv.coe_fn_symm_mk]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        congr 1
        rw [iteratedFDeriv_complex_move_to_front hg m (b x) p]
        congr 1; funext i
        refine Fin.cases ?_ ?_ i
        · simp [Fin.insertNth_apply_same]
        · intro r; simp [Fin.insertNth_apply_succAbove]
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hsc : ((m + 1 : ℕ) : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) =
          (m.factorial : ℂ)⁻¹ := by
        field_simp [hm1]
      rw [hsc]
  have heval_eq : (fun y ↦ holomorphicEvenEval K g (z y)) =
      fun y ↦ ∑ n ∈ Finset.range (K + 1), (n.factorial : ℂ)⁻¹ • ∑ α : Fin n → Fin N₀,
        (iteratedFDeriv ℂ n g (b y) (fun r ↦ Pi.single (α r) 1)) •
          (List.ofFn fun r : Fin n ↦ s y (α r)).prod :=
    funext fun y ↦ holomorphicEvenEval_def K g (z y)
  rw [heval_eq, D.apply_sum _ fun n _ ↦ grassmannDiffAt_smul (differentiableAt_const _)
    (grassmannDiffAt_sum _ fun α _ ↦ grassmannDiffAt_smul (hcoeff_diff n α) (hprod_diff n α))]
  simp_rw [hterm_D]
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1),
      (A n - match n with | 0 => 0 | m + 1 => A m) = A N := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; abel
  rw [htel K, hAK]

private lemma OddLocalizationOp.apply_oddMonomial_eq_zero {M₁ K : ℕ}
    (D : OddLocalizationOp E K) {θ : E → Fin M₁ → ↥(grassmannGrading K 1)} {x : E}
    (hdiff : ∀ j, GrassmannDiffAt (fun y ↦ (θ y j : ComplexGrassmannAlgebra K)) x)
    (hDθ : ∀ j, D.apply (fun y ↦ (θ y j : ComplexGrassmannAlgebra K)) x = 0)
    (S : Finset (Fin M₁)) :
    D.apply (fun y ↦ oddMonomial (θ y) S) x = 0 := by
  have hlist : ∀ L : List (Fin M₁),
      GrassmannDiffAt (fun y ↦ (L.map fun j ↦ (θ y j : ComplexGrassmannAlgebra K)).prod) x ∧
      D.apply (fun y ↦ (L.map fun j ↦ (θ y j : ComplexGrassmannAlgebra K)).prod) x = 0 := by
    intro L; induction L with
    | nil =>
      refine ⟨by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil]
      have h1 : (fun _ : E ↦ (1 : ComplexGrassmannAlgebra K)) =
          fun _ ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) 1 := funext fun _ ↦ (map_one _).symm
      rw [h1, D.apply_algebraMap (differentiableAt_const _)]
      simp [List.map_const']
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons]
      refine ⟨grassmannDiffAt_mul (hdiff a) ih.1, ?_⟩
      rw [D.apply_mul (hdiff a) ih.1, hDθ a, ih.2, zero_mul, mul_zero, add_zero]
  simpa only [oddMonomial_def] using (hlist (S.sort (· ≤ ·))).2

theorem OddLocalizationOp.apply_holomorphicSuperfunction_eval_eq_zero {N₀ M₁ K : ℕ}
    (D : OddLocalizationOp E K) (F : HolomorphicSuperfunction N₀ M₁)
    {z : E → Fin N₀ → ↥(grassmannGrading K 0)} {θ : E → Fin M₁ → ↥(grassmannGrading K 1)} {x : E}
    (hz_diff : ∀ i, GrassmannDiffAt (fun y ↦ (z y i : ComplexGrassmannAlgebra K)) x)
    (hθ_diff : ∀ j, GrassmannDiffAt (fun y ↦ (θ y j : ComplexGrassmannAlgebra K)) x)
    (hDz : ∀ i, D.apply (fun y ↦ (z y i : ComplexGrassmannAlgebra K)) x = 0)
    (hDθ : ∀ j, D.apply (fun y ↦ (θ y j : ComplexGrassmannAlgebra K)) x = 0) :
    D.apply (fun y ↦ F.eval K (z y) (θ y)) x = 0 := by
  have hev_diff : ∀ S : Finset (Fin M₁),
      GrassmannDiffAt (fun y ↦ holomorphicEvenEval K (F.coeff S) (z y)) x := fun S ↦ by
    have hb_diff : ∀ i, DifferentiableAt ℝ
        (fun y ↦ grassmannBody K (z y i : ComplexGrassmannAlgebra K)) x := fun i ↦ by
      have heq : (fun y ↦ grassmannBody K (z y i : ComplexGrassmannAlgebra K)) =
          fun y ↦ ∑ T : Finset (Fin (2 * K)),
            (grassmannBody K ((grassmannBasis K).ExteriorAlgebra T)) *
              ((grassmannBasis K).ExteriorAlgebra.repr (z y i : ComplexGrassmannAlgebra K) T) := by
        funext y
        calc grassmannBody K (z y i : ComplexGrassmannAlgebra K)
            = grassmannBody K (∑ T, (grassmannBasis K).ExteriorAlgebra.repr
                (z y i : ComplexGrassmannAlgebra K) T • (grassmannBasis K).ExteriorAlgebra T) := by
              rw [(grassmannBasis K).ExteriorAlgebra.sum_repr]
          _ = _ := by
              rw [map_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
              rw [map_smul, smul_eq_mul, mul_comm]
      rw [heq]; exact DifferentiableAt.fun_sum fun T _ ↦
        (differentiableAt_const _).fun_mul (hz_diff i T)
    have hs_diff : ∀ i, GrassmannDiffAt
        (fun y ↦ grassmannSoul K (z y i : ComplexGrassmannAlgebra K)) x := fun i ↦ by
      have heq : (fun y ↦ grassmannSoul K (z y i : ComplexGrassmannAlgebra K)) =
          fun y ↦ (z y i : ComplexGrassmannAlgebra K) +
            (-1 : ℂ) • algebraMap ℂ (ComplexGrassmannAlgebra K)
              (grassmannBody K (z y i : ComplexGrassmannAlgebra K)) := by
        funext y; simp [grassmannSoul_def, sub_eq_add_neg]
      rw [heq]; exact grassmannDiffAt_add (hz_diff i)
        (grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_algebraMap (hb_diff i)))
    have hprod_diff : ∀ (n : ℕ) (α : Fin n → Fin N₀),
        GrassmannDiffAt (fun y ↦ (List.ofFn fun r : Fin n ↦
          grassmannSoul K (z y (α r) : ComplexGrassmannAlgebra K)).prod) x := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro α; simp_rw [List.ofFn_succ', List.prod_concat]
        exact grassmannDiffAt_mul (ih fun r ↦ α r.castSucc) (hs_diff (α (Fin.last n)))
    simp_rw [holomorphicEvenEval_def]
    refine grassmannDiffAt_sum _ fun n _ ↦ grassmannDiffAt_smul (differentiableAt_const _)
      (grassmannDiffAt_sum _ fun α _ ↦ grassmannDiffAt_smul ?_ (hprod_diff n α))
    have hcd : ContDiff ℂ ∞ (fun w : Fin N₀ → ℂ ↦
        iteratedFDeriv ℂ n (F.coeff S) w (fun r ↦ Pi.single (α r) 1)) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ Fin N₀ → ℂ) ℂ
        (fun r ↦ Pi.single (α r) 1)).contDiff.comp
        ((F.contDiff_coeff S).iteratedFDeriv_right (m := ∞) (by simp))
    exact ((hcd.differentiable (by simp) _).restrictScalars ℝ).comp x
      (differentiableAt_pi.mpr hb_diff)
  have hodd_diff : ∀ S : Finset (Fin M₁), GrassmannDiffAt (fun y ↦ oddMonomial (θ y) S) x := by
    intro S; rw [show (fun y ↦ oddMonomial (θ y) S) =
      fun y ↦ ((S.sort (· ≤ ·)).map fun j ↦ (θ y j : ComplexGrassmannAlgebra K)).prod from
      funext fun y ↦ oddMonomial_def (θ y) S]
    induction (S.sort (· ≤ ·)) with
    | nil => simp
    | cons a L ih => exact grassmannDiffAt_mul (hθ_diff a) ih
  simp_rw [HolomorphicSuperfunction.eval_def]
  rw [D.apply_sum _ fun S _ ↦ grassmannDiffAt_mul (hev_diff S) (hodd_diff S)]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [D.apply_mul (hev_diff S) (hodd_diff S),
    D.apply_holomorphicEvenEval_eq_zero (F.contDiff_coeff S) hz_diff hDz,
    D.apply_oddMonomial_eq_zero hθ_diff hDθ S, zero_mul, mul_zero, add_zero]

theorem OddLocalizationOp.integral_berezinIntegral_apply_eq_zero
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : ℕ}
    (D : OddLocalizationOp E K) (G : SchwartzSuperfunction E K) :
    ∫ x : E, berezinIntegral K (D.apply G.eval x) ∂μ = 0 := by
  have hpt : ∀ x : E, berezinIntegral K (D.apply G.eval x) =
      (D.bTerm.map fun p ↦ berezinIntegral K
        (((G.involute.mulGrassmannRight (p.1 : ComplexGrassmannAlgebra K)).lineDerivOp p.2).eval
          x)).sum := by
    intro x
    rw [OddLocalizationOp.apply, map_add]
    have hmap_sum : ∀ L : List (ComplexGrassmannAlgebra K),
        berezinIntegral K L.sum = (L.map (berezinIntegral K)).sum := by
      intro L; induction L with
      | nil => simp
      | cons a L ih => simp [map_add, ih]
    have hf0 : berezinIntegral K (D.fTerm.map fun q ↦ q.1 x •
        CliffordAlgebra.contractLeft (Q := 0) q.2 (G.eval x)).sum = 0 := by
      rw [hmap_sum, List.map_map, List.sum_eq_zero]
      intro c hc; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
      simp [berezinIntegral_contractLeft_eq_zero]
    rw [hf0, add_zero, hmap_sum, List.map_map]
    congr 1; refine List.map_congr_left fun p _ ↦ ?_
    dsimp [Function.comp]
    rw [grassmannLineDeriv_schwartz,
      odd_mul_eq_involute_mul (exteriorPower_one_le_grading_one p.1.2),
      ← SchwartzSuperfunction.eval_involute, ← SchwartzSuperfunction.eval_mulGrassmannRight]
    have hinv_comm : (G.lineDerivOp p.2).involute = G.involute.lineDerivOp p.2 := by
      ext S x'
      simp only [SchwartzSuperfunction.involute_coeff, SchwartzSuperfunction.lineDerivOp_coeff,
        LineDeriv.lineDerivOp_smul]
    rw [hinv_comm, ← SchwartzSuperfunction.lineDerivOp_mulGrassmannRight]
  simp_rw [hpt]
  have hlist_int : ∀ L : List (↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) × E),
      ∫ x : E, (L.map fun p ↦ berezinIntegral K
        (((G.involute.mulGrassmannRight (p.1 : ComplexGrassmannAlgebra K)).lineDerivOp p.2).eval
          x)).sum ∂μ = 0 := by
    intro L; induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : Integrable (fun x : E ↦ berezinIntegral K
          (((G.involute.mulGrassmannRight (p.1 : ComplexGrassmannAlgebra K)).lineDerivOp p.2).eval
            x)) μ :=
        integrable_berezinIntegral_eval μ _
      have h2 : Integrable (fun x : E ↦ (L.map fun q ↦ berezinIntegral K
          (((G.involute.mulGrassmannRight (q.1 : ComplexGrassmannAlgebra K)).lineDerivOp q.2).eval
            x)).sum) μ := by
        clear ih h1 p
        induction L with
        | nil => simp
        | cons q L' ih' =>
          simp only [List.map_cons, List.sum_cons]
          exact (integrable_berezinIntegral_eval μ _).add ih'
      rw [integral_add h1 h2, ih, add_zero]
      simpa [berezinLebesgueIntegral_def] using
        berezinLebesgueIntegral_lineDerivOp_eq_zero μ p.2 _
  exact hlist_int D.bTerm

end OddLocalizationOp

end PaperLib.ProbabilityTheory
