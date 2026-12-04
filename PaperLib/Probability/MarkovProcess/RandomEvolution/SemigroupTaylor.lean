module

public import TauCeti.Analysis.Semigroups.Generator.IteratedDomain

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Identity

/-!
# Iterated Generator Calculus and Semigroup Taylor Expansions

This module develops the iterated generator evaluation calculus, exact $n$-th order Taylor
expansions with Bochner integral remainders, exponential-growth and contraction remainder norm
estimates, and a sharpness counterexample for one-parameter strongly continuous semigroups
(`TauCeti.Semigroups.StronglyContinuousSemigroup` and `TauCeti.Semigroups.ContractionSemigroup`)
on real normed and Banach spaces:

1. **Iterated generator evaluation and commutation**: `generatorPowApply` and its bundled linear
   map `generatorPowLinearMap` evaluate $A^n x$ on `S.generator.domainPow n`, satisfy inner and
   outer recursion (`generatorPowApply_succ`, `generatorPowApply_succ'`), commute with
   `S.realOperator t` (`realOperator_generatorPowApply`), and differentiate orbit iterates on
   `Set.Ici 0` (`hasDerivWithinAt_Ici_realOperator_generatorPow`).
2. **Exact $n$-th order semigroup Taylor formula with Bochner integral remainder**: `taylorSum`
   packages $\sum_{k < n} (t^k / k!) A^k x$, and
   `realOperator_eq_sum_add_integral_generatorPow_succ` and
   `realOperator_eq_sum_add_integral_generatorPow` (plus specializations at $n = 1, 2, 3, 4$) give
   $$S(t) x = \sum_{k=0}^{n-1} \frac{t^k}{k!} A^k x
     + \frac{1}{(n-1)!} \int_0^t (t - s)^{n-1} S(s) A^n x \, ds$$
   for $1 \le n$, $x \in D(A^n)$, and $t \ge 0$.
3. **Quantitative Taylor remainder norm bounds**: under `S.HasGrowthBound omega M`,
   `norm_realOperator_sub_taylorSum_le_of_hasGrowthBound` and
   `norm_realOperator_sub_sum_le_of_hasGrowthBound` bound the $n$-th remainder by
   $M e^{\max(\omega, 0) t} (t^n / n!) \|A^n x\|$, specializing for contractions
   (`ContractionSemigroup.norm_realOperator_sub_taylorSum_le`) to $(t^n / n!) \|A^n x\|$.
4. **Remainder-exponent sharpness witness**: `expDecayContractionSemigroup`
   ($S(t) = e^{-t} \mathrm{id}_{\mathbb{R}}$, generator $-\mathrm{id}_{\mathbb{R}}$) and
   `exists_contractionSemigroup_wrong_taylor_remainder_ne` show that at $n = 2, t = 1, x = 1$ the
   true Taylor formula gives $e^{-1}$, whereas replacing $(1 - s)^{n - 1}$ by $(1 - s)^n$ yields
   $1 - 2 e^{-1} \ne e^{-1}$.

## Main declarations

* `PaperLib.Semigroups.StronglyContinuousSemigroup.generatorPowApply`, `generatorPowLinearMap`,
  `realOperator_generatorPowApply`, `hasDerivWithinAt_Ici_realOperator_generatorPow`,
  `continuousOn_Ici_realOperator_generatorPow`.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.taylorSum`,
  `realOperator_eq_sum_add_integral_generatorPow_succ`,
  `realOperator_eq_sum_add_integral_generatorPow`,
  `realOperator_eq_add_integral_generatorPow_one`, `realOperator_eq_add_integral_generatorPow_two`,
  `realOperator_eq_add_integral_generatorPow_three`,
  `realOperator_eq_add_integral_generatorPow_four`.
* `PaperLib.Semigroups.StronglyContinuousSemigroup`:
  `norm_realOperator_sub_taylorSum_le_of_hasGrowthBound`,
  `norm_realOperator_sub_sum_le_of_hasGrowthBound`.
* `PaperLib.Semigroups.ContractionSemigroup`:
  `norm_realOperator_sub_taylorSum_le`, `norm_realOperator_sub_sum_le`.
* `PaperLib.Semigroups.expDecayContractionSemigroup`,
  `PaperLib.Semigroups.exists_contractionSemigroup_wrong_taylor_remainder_ne`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Graduate Texts in Mathematics 194, Springer-Verlag, New York, 2000,
  `doi:10.1007/b97696`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4612-5561-1`.
* T. G. Kurtz, *A limit theorem for perturbed operator semigroups with applications to random
  evolutions*, J. Funct. Anal. 12 (1973), 55–67,
  `doi:10.1016/0022-1236(73)90089-x`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Interval NNReal Topology

namespace PaperLib.Semigroups

/-! ### 1. Iterated Generator Evaluation, Linearity, and Semigroup Commutation -/

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- Evaluate the $n$-th iterate $A^n$ of the infinitesimal generator of `S` on a bundled vector
`x : S.generator.domainPow n`. -/
def generatorPowApply (S : StronglyContinuousSemigroup X) :
    (n : ℕ) → S.generator.domainPow n → X
  | 0, x => x.1
  | n + 1, x =>
    generatorPowApply S n
      ⟨S.generator ⟨x.1, LinearPMap.domainPow_succ_le_domain S.generator n x.2⟩,
        LinearPMap.apply_mem_domainPow x.2⟩

/-- Structural unfolding of `StronglyContinuousSemigroup.generatorPowApply` by cases on `n`. -/
theorem generatorPowApply_def (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow n) :
    generatorPowApply S n x =
      match n, x with
      | 0, x => x.1
      | n + 1, x =>
        generatorPowApply S n
          ⟨S.generator ⟨x.1, LinearPMap.domainPow_succ_le_domain S.generator n x.2⟩,
            LinearPMap.apply_mem_domainPow x.2⟩ := by
  cases n <;> rfl

@[simp, grind =]
theorem generatorPowApply_zero (S : StronglyContinuousSemigroup X)
    (x : S.generator.domainPow 0) : generatorPowApply S 0 x = x.1 := by rfl

@[simp, grind =]
theorem generatorPowApply_one (S : StronglyContinuousSemigroup X)
    (x : S.generator.domainPow 1) :
    generatorPowApply S 1 x =
      S.generator ⟨x.1, LinearPMap.domainPow_succ_le_domain S.generator 0 x.2⟩ := by rfl

/-- Inner recursive identity $A^{n+1} x = A^n (A x)$ on `S.generator.domainPow (n + 1)`. -/
theorem generatorPowApply_succ (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow (n + 1)) :
    generatorPowApply S (n + 1) x =
      generatorPowApply S n
        ⟨S.generator ⟨x.1, LinearPMap.domainPow_succ_le_domain S.generator n x.2⟩,
          LinearPMap.apply_mem_domainPow x.2⟩ := by rfl

/-- Congruence of `generatorPowApply` when the underlying vectors in `X` are equal. -/
theorem generatorPowApply_congr_arg (S : StronglyContinuousSemigroup X) (n : ℕ)
    {x y : S.generator.domainPow n} (h : x.1 = y.1) :
    generatorPowApply S n x = generatorPowApply S n y :=
  congrArg (generatorPowApply S n) (Subtype.ext h)

/-- For `x : S.generator.domainPow (n + 1)`, the $n$-th iterate $A^n x$ lies in the generator
domain `S.generator.domain`. -/
theorem generatorPowApply_mem_domain (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow (n + 1)) :
    generatorPowApply S n ⟨x.1, S.generator.domainPow_succ_le n x.2⟩ ∈ S.generator.domain := by
  rcases x with ⟨x, hx⟩
  induction n generalizing x with
  | zero =>
    simpa only [generatorPowApply_zero] using LinearPMap.domainPow_succ_le_domain S.generator 0 hx
  | succ n ih =>
    rw [generatorPowApply_succ]
    exact ih (S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator (n + 1) hx⟩)
      (LinearPMap.apply_mem_domainPow hx)

/-- Outer recursive identity $A^{n+1} x = A (A^n x)$ on `S.generator.domainPow (n + 1)`. -/
theorem generatorPowApply_succ' (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow (n + 1)) :
    generatorPowApply S (n + 1) x =
      S.generator ⟨generatorPowApply S n ⟨x.1, S.generator.domainPow_succ_le n x.2⟩,
        generatorPowApply_mem_domain S n x⟩ := by
  rcases x with ⟨x, hx⟩
  induction n generalizing x with
  | zero =>
    rw [generatorPowApply_one]
    exact congrArg S.generator (Subtype.ext rfl)
  | succ n ih =>
    rw [generatorPowApply_succ]
    have hstep := ih (S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator (n + 1) hx⟩)
      (LinearPMap.apply_mem_domainPow hx)
    exact hstep.trans (congrArg S.generator (Subtype.ext rfl))

/-- Additivity of `generatorPowApply` on `S.generator.domainPow n`. -/
theorem generatorPowApply_add (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x y : S.generator.domainPow n) :
    generatorPowApply S n (x + y) = generatorPowApply S n x + generatorPowApply S n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [generatorPowApply_succ, generatorPowApply_succ, generatorPowApply_succ, ← ih]
    refine generatorPowApply_congr_arg S n ?_
    change S.generator (⟨x.1, LinearPMap.domainPow_succ_le_domain S.generator n x.2⟩ +
      ⟨y.1, LinearPMap.domainPow_succ_le_domain S.generator n y.2⟩) = _
    exact S.generator.map_add _ _

/-- Scalar homogeneity of `generatorPowApply` on `S.generator.domainPow n`. -/
theorem generatorPowApply_smul (S : StronglyContinuousSemigroup X) (n : ℕ) (c : ℝ)
    (x : S.generator.domainPow n) :
    generatorPowApply S n (c • x) = c • generatorPowApply S n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [generatorPowApply_succ, generatorPowApply_succ, ← ih]
    refine generatorPowApply_congr_arg S n ?_
    change S.generator (c • ⟨x.1, LinearPMap.domainPow_succ_le_domain S.generator n x.2⟩) = _
    exact S.generator.map_smul c _

/-- The $n$-th iterate of the infinitesimal generator bundled as an `ℝ`-linear map
`S.generator.domainPow n →ₗ[ℝ] X`. -/
def generatorPowLinearMap (S : StronglyContinuousSemigroup X) (n : ℕ) :
    S.generator.domainPow n →ₗ[ℝ] X where
  toFun := generatorPowApply S n
  map_add' := generatorPowApply_add S n
  map_smul' := generatorPowApply_smul S n

/-- Structural unfolding of `StronglyContinuousSemigroup.generatorPowLinearMap`. -/
theorem generatorPowLinearMap_def (S : StronglyContinuousSemigroup X) (n : ℕ) :
    generatorPowLinearMap S n =
      { toFun := generatorPowApply S n
        map_add' := generatorPowApply_add S n
        map_smul' := generatorPowApply_smul S n } := by rfl

@[simp, grind =]
theorem generatorPowLinearMap_apply (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow n) :
    generatorPowLinearMap S n x = generatorPowApply S n x := by rfl

/-- `generatorPowApply n` maps the zero vector of `S.generator.domainPow n` to `0`. -/
@[simp, grind =]
theorem generatorPowApply_zero_vec (S : StronglyContinuousSemigroup X) (n : ℕ) :
    generatorPowApply S n 0 = 0 := by exact (generatorPowLinearMap S n).map_zero

/-- `generatorPowApply n` commutes with negation on `S.generator.domainPow n`. -/
theorem generatorPowApply_neg (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow n) :
    generatorPowApply S n (-x) = -generatorPowApply S n x := by
  exact (generatorPowLinearMap S n).map_neg x

/-- `generatorPowApply n` preserves subtraction on `S.generator.domainPow n`. -/
theorem generatorPowApply_sub (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x y : S.generator.domainPow n) :
    generatorPowApply S n (x - y) = generatorPowApply S n x - generatorPowApply S n y := by
  exact (generatorPowLinearMap S n).map_sub x y

/-- Every real-time semigroup operator `S.realOperator t` commutes with `generatorPowApply n`:
$S(t) (A^n x) = A^n (S(t) x)$. -/
theorem realOperator_generatorPowApply (S : StronglyContinuousSemigroup X) (t : ℝ) (n : ℕ)
    (x : S.generator.domainPow n) :
    S.realOperator t (generatorPowApply S n x) =
      generatorPowApply S n ⟨S.realOperator t x.1, S.realOperator_mem_domainPow x.2⟩ := by
  rcases x with ⟨x, hx⟩
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hxd : x ∈ S.domain := by
      rw [← S.generator_domain]
      exact LinearPMap.domainPow_succ_le_domain S.generator n hx
    have hcomm :
        S.realOperator t (S.generator ⟨x, by rwa [S.generator_domain]⟩) =
          S.generator ⟨S.realOperator t x, by
            rw [S.generator_domain]
            exact S.realOperator_mem_domain hxd⟩ :=
      (S.realOperator_generator_map ⟨x, hxd⟩).symm
    rw [generatorPowApply_succ, generatorPowApply_succ, ih]
    exact generatorPowApply_congr_arg S n hcomm

/-! ### Taylor Polynomial Partial Sums -/

/-- The $n$-term semigroup Taylor polynomial $\sum_{k=0}^{n-1} (t^k / k!) A^k x$ for
`x : S.generator.domainPow n` and `t : ℝ`. -/
def taylorSum (S : StronglyContinuousSemigroup X) (n : ℕ) (t : ℝ)
    (x : S.generator.domainPow n) : X :=
  ∑ k ∈ (Finset.range n).attach,
    (t ^ k.1 / (k.1.factorial : ℝ)) •
      generatorPowApply S k.1
        ⟨x.1, S.generator.domainPow_antitone (Nat.le_of_lt (Finset.mem_range.mp k.2)) x.2⟩

/-- Explicit `(Finset.range n).attach` unfolding of `StronglyContinuousSemigroup.taylorSum`. -/
theorem taylorSum_def (S : StronglyContinuousSemigroup X) (n : ℕ) (t : ℝ)
    (x : S.generator.domainPow n) :
    taylorSum S n t x =
      ∑ k ∈ (Finset.range n).attach,
        (t ^ k.1 / (k.1.factorial : ℝ)) •
          generatorPowApply S k.1
            ⟨x.1, S.generator.domainPow_antitone (Nat.le_of_lt (Finset.mem_range.mp k.2)) x.2⟩ := by
  rfl

/-- Representation of `StronglyContinuousSemigroup.taylorSum` as a sum indexed by `Fin n`. -/
theorem taylorSum_eq_sum_fin (S : StronglyContinuousSemigroup X) (n : ℕ) (t : ℝ)
    (x : S.generator.domainPow n) :
    taylorSum S n t x =
      ∑ k : Fin n,
        (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
          generatorPowApply S k
            ⟨x.1, S.generator.domainPow_antitone (Nat.le_of_lt k.2) x.2⟩ := by
  rw [taylorSum_def]
  refine Finset.sum_bij (fun a _ ↦ (⟨a.1, Finset.mem_range.mp a.2⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _ b _ hab
    exact Subtype.ext (congrArg Fin.val hab)
  · intro b _
    exact ⟨⟨b.1, Finset.mem_range.mpr b.2⟩, Finset.mem_attach _ _, rfl⟩

@[simp, grind =]
theorem taylorSum_zero (S : StronglyContinuousSemigroup X) (t : ℝ)
    (x : S.generator.domainPow 0) : taylorSum S 0 t x = 0 := by simp [taylorSum_def]

/-- Step recursion splitting off the degree-$n$ term of `taylorSum (n + 1)`. -/
theorem taylorSum_succ (S : StronglyContinuousSemigroup X) (n : ℕ) (t : ℝ)
    (x : S.generator.domainPow (n + 1)) :
    taylorSum S (n + 1) t x = taylorSum S n t ⟨x.1, S.generator.domainPow_succ_le n x.2⟩ +
      (t ^ n / (n.factorial : ℝ)) •
        generatorPowApply S n ⟨x.1, S.generator.domainPow_succ_le n x.2⟩ := by
  rw [taylorSum_eq_sum_fin, taylorSum_eq_sum_fin, Fin.sum_univ_castSucc]; rfl

@[simp, grind =]
theorem taylorSum_one (S : StronglyContinuousSemigroup X) (t : ℝ)
    (x : S.generator.domainPow 1) : taylorSum S 1 t x = x.1 := by
  rw [taylorSum_succ, taylorSum_zero, zero_add]; simp

/-- Explicit expansion of `taylorSum 2`. -/
theorem taylorSum_two (S : StronglyContinuousSemigroup X) (t : ℝ)
    (x : S.generator.domainPow 2) :
    taylorSum S 2 t x =
      x.1 + t • generatorPowApply S 1 ⟨x.1, S.generator.domainPow_succ_le 1 x.2⟩ := by
  rw [taylorSum_succ, taylorSum_one]; simp

/-- Explicit expansion of `taylorSum 3`. -/
theorem taylorSum_three (S : StronglyContinuousSemigroup X) (t : ℝ)
    (x : S.generator.domainPow 3) :
    taylorSum S 3 t x =
      x.1 + t • generatorPowApply S 1
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_add_left 1 2) x.2⟩ +
        (t ^ 2 / 2) • generatorPowApply S 2 ⟨x.1, S.generator.domainPow_succ_le 2 x.2⟩ := by
  rw [taylorSum_succ, taylorSum_two]
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfac]

/-- Explicit expansion of `taylorSum 4`. -/
theorem taylorSum_four (S : StronglyContinuousSemigroup X) (t : ℝ)
    (x : S.generator.domainPow 4) :
    taylorSum S 4 t x =
      x.1 + t • generatorPowApply S 1
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_add_left 1 3) x.2⟩ +
        (t ^ 2 / 2) • generatorPowApply S 2
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_add_left 2 2) x.2⟩ +
        (t ^ 3 / 6) • generatorPowApply S 3 ⟨x.1, S.generator.domainPow_succ_le 3 x.2⟩ := by
  rw [taylorSum_succ, taylorSum_three]
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac]

/-- Additivity of `taylorSum n t` in the vector argument. -/
theorem taylorSum_add (S : StronglyContinuousSemigroup X) (n : ℕ) (t : ℝ)
    (x y : S.generator.domainPow n) :
    taylorSum S n t (x + y) = taylorSum S n t x + taylorSum S n t y := by
  rw [taylorSum_def, taylorSum_def, taylorSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_add, ← generatorPowApply_add S]; rfl

/-- Scalar homogeneity of `taylorSum n t` in the vector argument. -/
theorem taylorSum_smul (S : StronglyContinuousSemigroup X) (n : ℕ) (t c : ℝ)
    (x : S.generator.domainPow n) :
    taylorSum S n t (c • x) = c • taylorSum S n t x := by
  rw [taylorSum_def, taylorSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul :
      (⟨(c • x).1, S.generator.domainPow_antitone (Nat.le_of_lt (Finset.mem_range.mp k.2))
          (c • x).2⟩ : S.generator.domainPow k.1) =
        c • ⟨x.1, S.generator.domainPow_antitone (Nat.le_of_lt (Finset.mem_range.mp k.2)) x.2⟩ :=
    rfl
  rw [hsmul, generatorPowApply_smul S, smul_comm]

@[simp, grind =]
theorem taylorSum_zero_vec (S : StronglyContinuousSemigroup X) (n : ℕ) (t : ℝ) :
    taylorSum S n t 0 = 0 := by
  rw [taylorSum_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hzero :
      (⟨(0 : S.generator.domainPow n).1, S.generator.domainPow_antitone
        (Nat.le_of_lt (Finset.mem_range.mp k.2)) (0 : S.generator.domainPow n).2⟩ :
        S.generator.domainPow k.1) = 0 := rfl
  rw [hzero, generatorPowApply_zero_vec S, smul_zero]

/-- Subtraction linearity of `taylorSum n t` in the vector argument. -/
theorem taylorSum_sub (S : StronglyContinuousSemigroup X) (n : ℕ) (t : ℝ)
    (x y : S.generator.domainPow n) :
    taylorSum S n t (x - y) = taylorSum S n t x - taylorSum S n t y := by
  have hneg : taylorSum S n t (-y) = -taylorSum S n t y := by
    simpa only [neg_one_smul] using taylorSum_smul S n t (-1) y
  rw [sub_eq_add_neg, taylorSum_add S, hneg, ← sub_eq_add_neg]

/-- Every real-time semigroup operator commutes with `taylorSum n t`. -/
theorem realOperator_taylorSum (S : StronglyContinuousSemigroup X) (s : ℝ) (n : ℕ) (t : ℝ)
    (x : S.generator.domainPow n) :
    S.realOperator s (taylorSum S n t x) =
      taylorSum S n t ⟨S.realOperator s x.1, S.realOperator_mem_domainPow x.2⟩ := by
  rw [taylorSum_def, taylorSum_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, realOperator_generatorPowApply S]

end StronglyContinuousSemigroup

end NormedSpace

/-! ### 2. Orbit Derivatives, Exact Semigroup Taylor Formula, and Remainder Norm Estimates -/

section BanachSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

/-- For `k : ℕ` and `x : S.generator.domainPow k`, the orbit `s ↦ S(s) (A^k x)` is continuous on
the nonnegative half-line `Set.Ici 0`. -/
theorem continuousOn_Ici_realOperator_generatorPow (S : StronglyContinuousSemigroup X) (k : ℕ)
    (x : S.generator.domainPow k) :
    ContinuousOn (fun s : ℝ ↦ S.realOperator s (generatorPowApply S k x)) (Set.Ici 0) :=
  S.realOperator_continuousOn_Ici (generatorPowApply S k x)

/-- For `k : ℕ`, `x : S.generator.domainPow (k + 1)`, and `t ≥ 0`, the derivative within
`Set.Ici 0` at `t` of `s ↦ S(s) (A^k x)` is `S(t) (A^{k+1} x)`. -/
theorem hasDerivWithinAt_Ici_realOperator_generatorPow (S : StronglyContinuousSemigroup X) (k : ℕ)
    (x : S.generator.domainPow (k + 1)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦
        S.realOperator s (generatorPowApply S k ⟨x.1, S.generator.domainPow_succ_le k x.2⟩))
      (S.realOperator t (generatorPowApply S (k + 1) x)) (Set.Ici 0) t := by
  let y : X := generatorPowApply S k ⟨x.1, S.generator.domainPow_succ_le k x.2⟩
  have hy_dom : y ∈ S.domain := by
    rw [← S.generator_domain]
    exact generatorPowApply_mem_domain S k x
  have hder := S.realOperator_hasDerivWithinAt_Ici ⟨y, hy_dom⟩ ht
  rw [S.realOperator_generator_map ⟨y, hy_dom⟩] at hder
  simpa only [y, generatorPowApply_succ' S k x] using hder

private lemma hasDerivAt_const_sub_id (t s : ℝ) : HasDerivAt (fun w : ℝ ↦ t - w) (-1) s := by
  have h : HasDerivAt (fun w : ℝ ↦ t - w) (0 - 1) s :=
    HasDerivAt.sub (hasDerivAt_const s t) (hasDerivAt_id s)
  simpa only [zero_sub] using h

private lemma hasDerivAt_neg_sub_pow_div (n : ℕ) (t s : ℝ) :
    HasDerivAt (fun w : ℝ ↦ -((t - w) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) ((t - s) ^ n) s := by
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpow : HasDerivAt (fun w : ℝ ↦ (t - w) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (t - s) ^ n * (-1)) s :=
    (hasDerivAt_pow (n + 1) (t - s)).comp s (hasDerivAt_const_sub_id t s)
  have hneg := (hpow.div_const ((n + 1 : ℕ) : ℝ)).neg
  have hval :
      -(((n + 1 : ℕ) : ℝ) * (t - s) ^ n * (-1) / ((n + 1 : ℕ) : ℝ)) = (t - s) ^ n := by
    field_simp [hne]
  rwa [hval] at hneg

private lemma intervalIntegral_sub_pow_eq (n : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ n) = t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ n) volume 0 t :=
    ((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_neg_sub_pow_div n t s) hint]
  simp

private lemma taylor_remainder_step (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow (n + 2)) {t : ℝ} (ht : 0 ≤ t) :
    (1 / (n.factorial : ℝ)) •
        (∫ s in (0 : ℝ)..t,
          (t - s) ^ n • S.realOperator s
            (generatorPowApply S (n + 1) ⟨x.1, S.generator.domainPow_succ_le (n + 1) x.2⟩)) =
      (t ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          generatorPowApply S (n + 1) ⟨x.1, S.generator.domainPow_succ_le (n + 1) x.2⟩ +
        (1 / ((n + 1).factorial : ℝ)) •
          ∫ s in (0 : ℝ)..t,
            (t - s) ^ (n + 1) • S.realOperator s (generatorPowApply S (n + 2) x) := by
  let y : X := generatorPowApply S (n + 1) ⟨x.1, S.generator.domainPow_succ_le (n + 1) x.2⟩
  let z : X := generatorPowApply S (n + 2) x
  let u : ℝ → ℝ := fun s ↦ -((t - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
  let u' : ℝ → ℝ := fun s ↦ (t - s) ^ n
  let v : ℝ → X := fun s ↦ S.realOperator s y
  let v' : ℝ → X := fun s ↦ S.realOperator s z
  have hu : ContinuousOn u [[0, t]] :=
    (((continuous_const.sub continuous_id).pow (n + 1)).div_const _).neg.continuousOn
  have hv : ContinuousOn v [[0, t]] := (S.continuous_realOperator_apply y).continuousOn
  have huu' : ∀ s ∈ Ioo (min 0 t) (max 0 t), HasDerivWithinAt u (u' s) (Ioi s) s :=
    fun s _ ↦ (hasDerivAt_neg_sub_pow_div n t s).hasDerivWithinAt
  have hvv' : ∀ s ∈ Ioo (min 0 t) (max 0 t), HasDerivWithinAt v (v' s) (Ioi s) s := by
    intro s hs
    rw [min_eq_left ht] at hs
    exact ((hasDerivWithinAt_Ici_realOperator_generatorPow S (n + 1) x hs.1.le).hasDerivAt
      (Ici_mem_nhds hs.1)).hasDerivWithinAt
  have hu'int : IntervalIntegrable u' volume 0 t :=
    ((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 t
  have hv'int : IntervalIntegrable v' volume 0 t :=
    (S.continuous_realOperator_apply z).intervalIntegrable 0 t
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDeriv_right
    hu hv huu' hvv' hu'int hv'int
  have hEq : ∫ s in (0 : ℝ)..t, u' s • v s =
      u t • v t - u 0 • v 0 - ∫ s in (0 : ℝ)..t, u s • v' s := by
    have hibp' : (∫ s in (0 : ℝ)..t, u s • v' s) + (∫ s in (0 : ℝ)..t, u' s • v s) =
        u t • v t - u 0 • v 0 := by rw [hibp]; abel
    exact eq_sub_of_add_eq' hibp'
  have hut : u t = 0 := by simp [u]
  have hu0 : u 0 = -(t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by simp [u]
  have hv0 : v 0 = y := S.realOperator_zero_apply y
  have hsub_u : -∫ s in (0 : ℝ)..t, u s • v' s =
      (1 / ((n + 1 : ℕ) : ℝ)) • ∫ s in (0 : ℝ)..t, (t - s) ^ (n + 1) • v' s := by
    have hu_eq : ∀ s : ℝ,
        u s • v' s = -((1 / ((n + 1 : ℕ) : ℝ)) • ((t - s) ^ (n + 1) • v' s)) := fun s ↦ by
      dsimp [u]; rw [neg_smul, smul_smul]; congr 2; ring
    simp_rw [hu_eq, intervalIntegral.integral_neg, neg_neg]
    rw [intervalIntegral.integral_smul]
  have hmain : ∫ s in (0 : ℝ)..t, (t - s) ^ n • v s =
      (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y +
        (1 / ((n + 1 : ℕ) : ℝ)) • ∫ s in (0 : ℝ)..t, (t - s) ^ (n + 1) • v' s := by
    calc ∫ s in (0 : ℝ)..t, (t - s) ^ n • v s
        = u t • v t - u 0 • v 0 - ∫ s in (0 : ℝ)..t, u s • v' s := hEq
      _ = (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y + (-∫ s in (0 : ℝ)..t, u s • v' s) := by
          rw [hut, zero_smul, zero_sub, hu0, hv0, neg_smul, neg_neg, sub_eq_add_neg]
      _ = (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y +
            (1 / ((n + 1 : ℕ) : ℝ)) • ∫ s in (0 : ℝ)..t, (t - s) ^ (n + 1) • v' s := by
          rw [hsub_u]
  calc (1 / (n.factorial : ℝ)) • ∫ s in (0 : ℝ)..t, (t - s) ^ n • v s
      = (1 / (n.factorial : ℝ)) •
          ((t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y +
            (1 / ((n + 1 : ℕ) : ℝ)) • ∫ s in (0 : ℝ)..t, (t - s) ^ (n + 1) • v' s) := by
        rw [hmain]
    _ = ((1 / (n.factorial : ℝ)) * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) • y +
          ((1 / (n.factorial : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ))) •
            ∫ s in (0 : ℝ)..t, (t - s) ^ (n + 1) • v' s := by
        rw [smul_add, smul_smul, smul_smul]
    _ = (t ^ (n + 1) / ((n + 1).factorial : ℝ)) • y +
          (1 / ((n + 1).factorial : ℝ)) • ∫ s in (0 : ℝ)..t, (t - s) ^ (n + 1) • v' s := by
        congr 1
        · congr 1; rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
        · congr 1; rw [Nat.factorial_succ, Nat.cast_mul]; field_simp

/-- Exact $(n + 1)$-st order Taylor expansion of a `C₀`-semigroup orbit in terms of `taylorSum`
and the Bochner integral remainder. -/
theorem realOperator_eq_taylorSum_add_integral_generatorPow_succ
    (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow (n + 1)) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 =
      taylorSum S (n + 1) t x +
        (1 / (n.factorial : ℝ)) •
          ∫ s in (0 : ℝ)..t,
            (t - s) ^ n • S.realOperator s (generatorPowApply S (n + 1) x) := by
  induction n with
  | zero =>
    rw [taylorSum_one]
    simp only [Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, one_smul, pow_zero]
    have hzint :
        IntervalIntegrable (fun s : ℝ ↦ S.realOperator s (generatorPowApply S 1 x))
          volume 0 t :=
      (S.continuous_realOperator_apply _).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      ((S.realOperator_continuousOn_Ici x.1).mono Icc_subset_Ici_self)
      (fun s hs ↦ (hasDerivWithinAt_Ici_realOperator_generatorPow S 0 x hs.1.le).mono
        (fun u (hu : s < u) ↦ hs.1.le.trans hu.le))
      hzint
    rw [hftc, S.realOperator_zero_apply]
    abel
  | succ n ih =>
    have hprev := ih ⟨x.1, S.generator.domainPow_succ_le (n + 1) x.2⟩
    rw [hprev, taylor_remainder_step S n x ht, ← add_assoc, ← taylorSum_succ S (n + 1) t x]

/-- **Exact $(n + 1)$-st order semigroup Taylor formula with Bochner integral remainder.**
For `n : ℕ`, `x : S.generator.domainPow (n + 1)`, and `0 ≤ t`,
$$S(t) x = \sum_{k=0}^n \frac{t^k}{k!} A^k x
  + \frac{1}{n!} \int_0^t (t - s)^n S(s) A^{n+1} x \, ds.$$ -/
theorem realOperator_eq_sum_add_integral_generatorPow_succ
    (S : StronglyContinuousSemigroup X) (n : ℕ)
    (x : S.generator.domainPow (n + 1)) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 =
      (∑ k ∈ (Finset.range (n + 1)).attach, (t ^ k.1 / (k.1.factorial : ℝ)) •
        generatorPowApply S k.1
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_of_lt (Finset.mem_range.mp k.2)) x.2⟩) +
        (1 / (n.factorial : ℝ)) •
          ∫ s in (0 : ℝ)..t, (t - s) ^ n • S.realOperator s (generatorPowApply S (n + 1) x) := by
  rw [← taylorSum_def S]
  exact realOperator_eq_taylorSum_add_integral_generatorPow_succ S n x ht

/-- Exact $n$-th order semigroup Taylor formula (`1 ≤ n`) in terms of `taylorSum`. -/
theorem realOperator_eq_taylorSum_add_integral_generatorPow
    (S : StronglyContinuousSemigroup X) {n : ℕ} (hn : 1 ≤ n)
    (x : S.generator.domainPow n) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 = taylorSum S n t x + (1 / ((n - 1).factorial : ℝ)) •
      ∫ s in (0 : ℝ)..t, (t - s) ^ (n - 1) • S.realOperator s (generatorPowApply S n x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    realOperator_eq_taylorSum_add_integral_generatorPow_succ S m x ht

/-- **Exact $n$-th order semigroup Taylor formula (`1 ≤ n`) with Bochner integral remainder.**
For `1 ≤ n`, `x : S.generator.domainPow n`, and `0 ≤ t`,
$$S(t) x = \sum_{k=0}^{n-1} \frac{t^k}{k!} A^k x
  + \frac{1}{(n-1)!} \int_0^t (t - s)^{n-1} S(s) A^n x \, ds.$$ -/
theorem realOperator_eq_sum_add_integral_generatorPow
    (S : StronglyContinuousSemigroup X) {n : ℕ} (hn : 1 ≤ n)
    (x : S.generator.domainPow n) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 =
      (∑ k ∈ (Finset.range n).attach, (t ^ k.1 / (k.1.factorial : ℝ)) •
        generatorPowApply S k.1
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_of_lt (Finset.mem_range.mp k.2)) x.2⟩) +
        (1 / ((n - 1).factorial : ℝ)) •
          ∫ s in (0 : ℝ)..t, (t - s) ^ (n - 1) • S.realOperator s (generatorPowApply S n x) := by
  rw [← taylorSum_def S]
  exact realOperator_eq_taylorSum_add_integral_generatorPow S hn x ht

/-- Order-$1$ semigroup Taylor formula (fundamental theorem of calculus on `D(A)`):
$S(t) x = x + \int_0^t S(s) A x \, ds$ for `x : S.generator.domainPow 1` and `0 ≤ t`. -/
theorem realOperator_eq_add_integral_generatorPow_one
    (S : StronglyContinuousSemigroup X) (x : S.generator.domainPow 1) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 = x.1 + ∫ s in (0 : ℝ)..t, S.realOperator s (generatorPowApply S 1 x) := by
  simpa using realOperator_eq_taylorSum_add_integral_generatorPow_succ S 0 x ht

/-- Order-$2$ semigroup Taylor formula on `D(A^2)`:
$S(t) x = x + t A x + \int_0^t (t - s) S(s) A^2 x \, ds$ for `0 ≤ t`. -/
theorem realOperator_eq_add_integral_generatorPow_two
    (S : StronglyContinuousSemigroup X) (x : S.generator.domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 =
      x.1 + t • generatorPowApply S 1 ⟨x.1, S.generator.domainPow_succ_le 1 x.2⟩ +
        ∫ s in (0 : ℝ)..t, (t - s) • S.realOperator s (generatorPowApply S 2 x) := by
  have h := realOperator_eq_taylorSum_add_integral_generatorPow_succ S 1 x ht
  rw [taylorSum_two S] at h; simpa using h

/-- Order-$3$ semigroup Taylor formula on `D(A^3)`:
$S(t) x = x + t A x + \frac{t^2}{2} A^2 x + \frac{1}{2} \int_0^t (t - s)^2 S(s) A^3 x \, ds$
for `0 ≤ t`. -/
theorem realOperator_eq_add_integral_generatorPow_three
    (S : StronglyContinuousSemigroup X) (x : S.generator.domainPow 3) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 =
      x.1 + t • generatorPowApply S 1
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_add_left 1 2) x.2⟩ +
        (t ^ 2 / 2) • generatorPowApply S 2 ⟨x.1, S.generator.domainPow_succ_le 2 x.2⟩ +
        (1 / 2 : ℝ) •
          ∫ s in (0 : ℝ)..t, (t - s) ^ 2 • S.realOperator s (generatorPowApply S 3 x) := by
  have h := realOperator_eq_taylorSum_add_integral_generatorPow_succ S 2 x ht
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rwa [taylorSum_three S, hfac] at h

/-- Order-$4$ semigroup Taylor formula on `D(A^4)`:
$S(t) x = x + t A x + \frac{t^2}{2} A^2 x + \frac{t^3}{6} A^3 x
  + \frac{1}{6} \int_0^t (t - s)^3 S(s) A^4 x \, ds$ for `0 ≤ t`. -/
theorem realOperator_eq_add_integral_generatorPow_four
    (S : StronglyContinuousSemigroup X) (x : S.generator.domainPow 4) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x.1 =
      x.1 + t • generatorPowApply S 1
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_add_left 1 3) x.2⟩ +
        (t ^ 2 / 2) • generatorPowApply S 2
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_add_left 2 2) x.2⟩ +
        (t ^ 3 / 6) • generatorPowApply S 3 ⟨x.1, S.generator.domainPow_succ_le 3 x.2⟩ +
        (1 / 6 : ℝ) •
          ∫ s in (0 : ℝ)..t, (t - s) ^ 3 • S.realOperator s (generatorPowApply S 4 x) := by
  have h := realOperator_eq_taylorSum_add_integral_generatorPow_succ S 3 x ht
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rwa [taylorSum_four S, hfac] at h

/-! ### 3. Quantitative Taylor Remainder Norm Bounds -/

private lemma norm_taylor_integral_le_of_hasGrowthBound
    (S : StronglyContinuousSemigroup X) {omega M : ℝ} (hb : S.HasGrowthBound omega M)
    (m : ℕ) (y : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 / (m.factorial : ℝ)) •
        ∫ s in (0 : ℝ)..t, (t - s) ^ m • S.realOperator s y‖ ≤
      M * Real.exp (max omega 0 * t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) * ‖y‖ := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hinv_nn : (0 : ℝ) ≤ 1 / (m.factorial : ℝ) := div_nonneg zero_le_one hfac_pos.le
  let C : ℝ := M * Real.exp (max omega 0 * t) * ‖y‖
  have hf_int : IntervalIntegrable
      (fun s : ℝ ↦ ‖(t - s) ^ m • S.realOperator s y‖) volume 0 t :=
    (((continuous_const.sub continuous_id).pow m).smul
      (S.continuous_realOperator_apply y)).norm.intervalIntegrable 0 t
  have hg_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ m * C) volume 0 t :=
    (((continuous_const.sub continuous_id).pow m).mul continuous_const).intervalIntegrable 0 t
  have hpt : ∀ s ∈ Icc 0 t, ‖(t - s) ^ m • S.realOperator s y‖ ≤ (t - s) ^ m * C := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hts m)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hts m)
    calc ‖S.realOperator s y‖
        ≤ ‖S.realOperator s‖ * ‖y‖ := (S.realOperator s).le_opNorm y
      _ ≤ (M * Real.exp (max omega 0 * t)) * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (hb.norm_le_mul_exp_max_zero_mul_of_le hs.1 hs.2) (norm_nonneg y)
  have hint_le :
      (∫ s in (0 : ℝ)..t, ‖(t - s) ^ m • S.realOperator s y‖) ≤
        (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * C := by
    calc (∫ s in (0 : ℝ)..t, ‖(t - s) ^ m • S.realOperator s y‖)
        ≤ ∫ s in (0 : ℝ)..t, (t - s) ^ m * C :=
          intervalIntegral.integral_mono_on ht hf_int hg_int hpt
      _ = (∫ s in (0 : ℝ)..t, (t - s) ^ m) * C :=
          intervalIntegral.integral_mul_const C _
      _ = (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * C := by
          rw [intervalIntegral_sub_pow_eq]
  calc ‖(1 / (m.factorial : ℝ)) • ∫ s in (0 : ℝ)..t, (t - s) ^ m • S.realOperator s y‖
      = (1 / (m.factorial : ℝ)) * ‖∫ s in (0 : ℝ)..t, (t - s) ^ m • S.realOperator s y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hinv_nn]
    _ ≤ (1 / (m.factorial : ℝ)) *
          ∫ s in (0 : ℝ)..t, ‖(t - s) ^ m • S.realOperator s y‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht) hinv_nn
    _ ≤ (1 / (m.factorial : ℝ)) * ((t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * C) :=
        mul_le_mul_of_nonneg_left hint_le hinv_nn
    _ = M * Real.exp (max omega 0 * t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) * ‖y‖ := by
        dsimp [C]
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hmf : (m.factorial : ℝ) ≠ 0 := hfac_pos.ne'
        field_simp [hm1, hmf]

/-- **Taylor remainder norm estimate under an exponential growth bound (`taylorSum` form).**
If `S.HasGrowthBound omega M`, then for every `n : ℕ`, `x : S.generator.domainPow n`, and `0 ≤ t`,
$$\|S(t) x - \mathrm{taylorSum}_n(t, x)\|
  \le M e^{\max(\omega, 0) t} \frac{t^n}{n!} \|A^n x\|.$$ -/
theorem norm_realOperator_sub_taylorSum_le_of_hasGrowthBound
    (S : StronglyContinuousSemigroup X) {omega M : ℝ} (hb : S.HasGrowthBound omega M)
    (n : ℕ) (x : S.generator.domainPow n) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 - taylorSum S n t x‖ ≤
      M * Real.exp (max omega 0 * t) * (t ^ n / (n.factorial : ℝ)) *
        ‖generatorPowApply S n x‖ := by
  rcases n with _ | m
  · simp only [taylorSum_zero, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, generatorPowApply_zero]
    calc ‖S.realOperator t x.1‖
        ≤ ‖S.realOperator t‖ * ‖x.1‖ := (S.realOperator t).le_opNorm x.1
      _ ≤ M * Real.exp (max omega 0 * t) * ‖x.1‖ :=
          mul_le_mul_of_nonneg_right
            (hb.norm_le_mul_exp_max_zero_mul_of_le ht le_rfl) (norm_nonneg x.1)
  · have hrem :
        S.realOperator t x.1 - taylorSum S (m + 1) t x =
          (1 / (m.factorial : ℝ)) •
            ∫ s in (0 : ℝ)..t,
              (t - s) ^ m • S.realOperator s (generatorPowApply S (m + 1) x) := by
      rw [realOperator_eq_taylorSum_add_integral_generatorPow_succ S m x ht, add_sub_cancel_left]
    rw [hrem]
    exact norm_taylor_integral_le_of_hasGrowthBound S hb m (generatorPowApply S (m + 1) x) ht

/-- **Taylor remainder norm estimate under an exponential growth bound (`Finset.range` form).** -/
theorem norm_realOperator_sub_sum_le_of_hasGrowthBound
    (S : StronglyContinuousSemigroup X) {omega M : ℝ} (hb : S.HasGrowthBound omega M)
    (n : ℕ) (x : S.generator.domainPow n) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 - ∑ k ∈ (Finset.range n).attach, (t ^ k.1 / (k.1.factorial : ℝ)) •
        generatorPowApply S k.1
          ⟨x.1, S.generator.domainPow_antitone (Nat.le_of_lt (Finset.mem_range.mp k.2)) x.2⟩‖ ≤
      M * Real.exp (max omega 0 * t) * (t ^ n / (n.factorial : ℝ)) *
        ‖generatorPowApply S n x‖ := by
  rw [← taylorSum_def S]
  exact norm_realOperator_sub_taylorSum_le_of_hasGrowthBound S hb n x ht

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- **Contraction semigroup Taylor remainder norm estimate (`taylorSum` form).**
For any contraction semigroup `S`, `n : ℕ`,
`x : S.toStronglyContinuousSemigroup.generator.domainPow n`, and `0 ≤ t`,
$$\|S(t) x - \mathrm{taylorSum}_n(t, x)\| \le \frac{t^n}{n!} \|A^n x\|.$$ -/
theorem norm_realOperator_sub_taylorSum_le (S : ContractionSemigroup X) (n : ℕ)
    (x : S.toStronglyContinuousSemigroup.generator.domainPow n) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 -
        StronglyContinuousSemigroup.taylorSum S.toStronglyContinuousSemigroup n t x‖ ≤
      (t ^ n / (n.factorial : ℝ)) *
        ‖StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup n x‖ := by
  have h :=
    StronglyContinuousSemigroup.norm_realOperator_sub_taylorSum_le_of_hasGrowthBound
      S.toStronglyContinuousSemigroup S.hasGrowthBound n x ht
  simpa only [max_self, zero_mul, Real.exp_zero, one_mul] using h

/-- **Contraction semigroup Taylor remainder norm estimate (`Finset.range` form).** -/
theorem norm_realOperator_sub_sum_le (S : ContractionSemigroup X) (n : ℕ)
    (x : S.toStronglyContinuousSemigroup.generator.domainPow n) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 - ∑ k ∈ (Finset.range n).attach, (t ^ k.1 / (k.1.factorial : ℝ)) •
        StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup k.1
          ⟨x.1, S.toStronglyContinuousSemigroup.generator.domainPow_antitone
            (Nat.le_of_lt (Finset.mem_range.mp k.2)) x.2⟩‖ ≤
      (t ^ n / (n.factorial : ℝ)) *
        ‖StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup n x‖ := by
  rw [← StronglyContinuousSemigroup.taylorSum_def S.toStronglyContinuousSemigroup]
  exact norm_realOperator_sub_taylorSum_le S n x ht

/-- Order-$1$ contraction semigroup remainder estimate: $\|S(t) x - x\| \le t \|A x\|$ for
`0 ≤ t`. -/
theorem norm_realOperator_sub_taylor_one_le (S : ContractionSemigroup X)
    (x : S.toStronglyContinuousSemigroup.generator.domainPow 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 - x.1‖ ≤
      t * ‖StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 1 x‖ := by
  simpa using norm_realOperator_sub_taylorSum_le S 1 x ht

/-- Order-$2$ contraction semigroup remainder estimate:
$\|S(t) x - (x + t A x)\| \le \frac{t^2}{2} \|A^2 x\|$ for `0 ≤ t`. -/
theorem norm_realOperator_sub_taylor_two_le (S : ContractionSemigroup X)
    (x : S.toStronglyContinuousSemigroup.generator.domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 - (x.1 + t •
        StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 1
          ⟨x.1, S.toStronglyContinuousSemigroup.generator.domainPow_succ_le 1 x.2⟩)‖ ≤
      (t ^ 2 / 2) *
        ‖StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 2 x‖ := by
  have h := norm_realOperator_sub_taylorSum_le S 2 x ht
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rwa [StronglyContinuousSemigroup.taylorSum_two S.toStronglyContinuousSemigroup, hfac] at h

/-- Order-$3$ contraction semigroup remainder estimate:
$\|S(t) x - (x + t A x + \frac{t^2}{2} A^2 x)\| \le \frac{t^3}{6} \|A^3 x\|$ for `0 ≤ t`. -/
theorem norm_realOperator_sub_taylor_three_le (S : ContractionSemigroup X)
    (x : S.toStronglyContinuousSemigroup.generator.domainPow 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 - (x.1 + t •
          StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 1
            ⟨x.1, S.toStronglyContinuousSemigroup.generator.domainPow_antitone
              (Nat.le_add_left 1 2) x.2⟩ +
        (t ^ 2 / 2) •
          StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 2
            ⟨x.1, S.toStronglyContinuousSemigroup.generator.domainPow_succ_le 2 x.2⟩)‖ ≤
      (t ^ 3 / 6) *
        ‖StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 3 x‖ := by
  have h := norm_realOperator_sub_taylorSum_le S 3 x ht
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rwa [StronglyContinuousSemigroup.taylorSum_three S.toStronglyContinuousSemigroup, hfac] at h

/-- Order-$4$ contraction semigroup remainder estimate:
$\|S(t) x - (x + t A x + \frac{t^2}{2} A^2 x + \frac{t^3}{6} A^3 x)\| \le \frac{t^4}{24} \|A^4 x\|$
for `0 ≤ t`. -/
theorem norm_realOperator_sub_taylor_four_le (S : ContractionSemigroup X)
    (x : S.toStronglyContinuousSemigroup.generator.domainPow 4) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x.1 - (x.1 + t •
          StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 1
            ⟨x.1, S.toStronglyContinuousSemigroup.generator.domainPow_antitone
              (Nat.le_add_left 1 3) x.2⟩ +
        (t ^ 2 / 2) •
          StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 2
            ⟨x.1, S.toStronglyContinuousSemigroup.generator.domainPow_antitone
              (Nat.le_add_left 2 2) x.2⟩ +
        (t ^ 3 / 6) •
          StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 3
            ⟨x.1, S.toStronglyContinuousSemigroup.generator.domainPow_succ_le 3 x.2⟩)‖ ≤
      (t ^ 4 / 24) *
        ‖StronglyContinuousSemigroup.generatorPowApply S.toStronglyContinuousSemigroup 4 x‖ := by
  have h := norm_realOperator_sub_taylorSum_le S 4 x ht
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  rwa [StronglyContinuousSemigroup.taylorSum_four S.toStronglyContinuousSemigroup, hfac] at h

end ContractionSemigroup

end BanachSpace

/-! ### 4. Remainder-Exponent Sharpness and Malformed-Remainder Counterexample -/

section Sharpness

/-- Explicit exponential-decay contraction semigroup on `ℝ` defined by
$S(t) = e^{-t} \mathrm{id}_{\mathbb{R}}$ for $t \in \mathbb{R}_{\ge 0}$, whose infinitesimal
generator is $-\mathrm{id}_{\mathbb{R}}$. -/
def expDecayContractionSemigroup : ContractionSemigroup ℝ where
  toFun t := Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  map_zero' := by
    rw [NNReal.coe_zero, neg_zero, Real.exp_zero, one_smul]
  map_add' s t := by
    ext
    simp only [NNReal.coe_add, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [neg_add, Real.exp_add, mul_one, mul_one]
  continuousAt_zero' x := by
    have hcont : Continuous fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * x :=
      (Real.continuous_exp.comp continuous_subtype_val.neg).mul continuous_const
    exact hcont.continuousAt
  contracting t := by
    have hexp_le : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)
    calc ‖Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ ℝ‖
        ≤ ‖Real.exp (-(t : ℝ))‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ = Real.exp (-(t : ℝ)) * ‖ContinuousLinearMap.id ℝ ℝ‖ := by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ ≤ 1 * 1 := mul_le_mul hexp_le ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Explicit structural unfolding of `expDecayContractionSemigroup`. -/
theorem expDecayContractionSemigroup_def (t : ℝ≥0) :
    expDecayContractionSemigroup t = Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by rfl

@[grind =]
theorem expDecayContractionSemigroup_apply (t : ℝ≥0) (x : ℝ) :
    expDecayContractionSemigroup t x = Real.exp (-(t : ℝ)) * x := by rfl

/-- Real-time evaluation of `expDecayContractionSemigroup` at `t ≥ 0`. -/
theorem expDecayContractionSemigroup_realOperator_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    expDecayContractionSemigroup.realOperator t =
      Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ := by
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  rw [← ht_coe, StronglyContinuousSemigroup.realOperator_coe,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, expDecayContractionSemigroup_def]

private theorem expDecayContractionSemigroup_toStronglyContinuousSemigroup :
    expDecayContractionSemigroup.toStronglyContinuousSemigroup =
      (StronglyContinuousSemigroup.id ℝ).expShift 1 := by
  ext t; simp [expDecayContractionSemigroup_apply]

/-- The generator of `expDecayContractionSemigroup` is `-LinearMap.id` on all of `ℝ`. -/
@[simp]
theorem expDecayContractionSemigroup_generator :
    expDecayContractionSemigroup.toStronglyContinuousSemigroup.generator =
      (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤ := by
  rw [expDecayContractionSemigroup_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.generator_expShift,
    StronglyContinuousSemigroup.id_generator_eq_zero]
  refine LinearPMap.ext (by simp) fun _ _ _ ↦ ?_
  rw [LinearPMap.subScalar_apply]; simp

/-- The generator domain of `expDecayContractionSemigroup` is the whole space `⊤`. -/
@[simp]
theorem expDecayContractionSemigroup_domain :
    expDecayContractionSemigroup.toStronglyContinuousSemigroup.domain = ⊤ := by
  rw [← StronglyContinuousSemigroup.generator_domain, expDecayContractionSemigroup_generator,
    LinearMap.toPMap_domain]

/-- Every scalar `x : ℝ` belongs to every iterated generator domain of
`expDecayContractionSemigroup`. -/
theorem expDecayContractionSemigroup_mem_domainPow (n : ℕ) (x : ℝ) :
    x ∈ expDecayContractionSemigroup.toStronglyContinuousSemigroup.generator.domainPow n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    refine LinearPMap.mem_domainPow_succ.mpr ⟨?_, ih _⟩
    rw [expDecayContractionSemigroup_generator, LinearMap.toPMap_domain]; trivial

/-- Evaluating the $n$-th generator power of `expDecayContractionSemigroup` at `x : ℝ` yields
$(-1)^n x$. -/
theorem expDecayContractionSemigroup_generatorPowApply (n : ℕ) (x : ℝ) :
    StronglyContinuousSemigroup.generatorPowApply
        expDecayContractionSemigroup.toStronglyContinuousSemigroup n
        ⟨x, expDecayContractionSemigroup_mem_domainPow n x⟩ = (-1 : ℝ) ^ n * x := by
  let S₀ := expDecayContractionSemigroup.toStronglyContinuousSemigroup
  have hgen : ∀ (y : ℝ) (hy : y ∈ S₀.generator.domain), S₀.generator ⟨y, hy⟩ = -y := fun y hy ↦ by
    have heq : S₀.generator = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤ :=
      expDecayContractionSemigroup_generator
    have hy' : y ∈ ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤).domain := trivial
    calc S₀.generator ⟨y, hy⟩ = ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤) ⟨y, hy'⟩ := by
          revert hy; rw [heq]; intro _; rfl
      _ = -y := rfl
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [StronglyContinuousSemigroup.generatorPowApply_succ]
    have hstep :
        StronglyContinuousSemigroup.generatorPowApply S₀ n
            ⟨S₀.generator ⟨x, LinearPMap.domainPow_succ_le_domain _ n
              (expDecayContractionSemigroup_mem_domainPow (n + 1) x)⟩,
              LinearPMap.apply_mem_domainPow
                (expDecayContractionSemigroup_mem_domainPow (n + 1) x)⟩ =
          StronglyContinuousSemigroup.generatorPowApply S₀ n
            ⟨-x, expDecayContractionSemigroup_mem_domainPow n (-x)⟩ :=
      StronglyContinuousSemigroup.generatorPowApply_congr_arg _ n (hgen x _)
    rw [hstep, ih (-x), pow_succ]; ring

private lemma integral_one_sub_sq_mul_exp_neg :
    (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * Real.exp (-s)) = 1 - 2 * Real.exp (-1) := by
  let G : ℝ → ℝ := fun s ↦ -(s ^ 2 + 1) * Real.exp (-s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt G ((1 - s) ^ 2 * Real.exp (-s)) s := by
    intro s _
    have hpoly : HasDerivAt (fun w : ℝ ↦ -(w ^ 2 + 1)) (-(2 * s)) s := by
      have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 + 1) ((2 : ℝ) * s ^ (2 - 1) + 0) s :=
        (hasDerivAt_pow 2 s).add (hasDerivAt_const s 1)
      have h2 := h1.neg
      have hval : -((2 : ℝ) * s ^ (2 - 1) + 0) = -(2 * s) := by ring
      rwa [hval] at h2
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (Real.exp (-s) * (-1)) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
    have hprod := hpoly.mul hexp
    have hval : -(2 * s) * Real.exp (-s) + -(s ^ 2 + 1) * (Real.exp (-s) * (-1)) =
        (1 - s) ^ 2 * Real.exp (-s) := by ring
    rwa [hval] at hprod
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ 2 * Real.exp (-s)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).mul
      (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hG1 : G 1 = -2 * Real.exp (-1) := by dsimp [G]; ring
  have hG0 : G 0 = -1 := by dsimp [G]; rw [neg_zero, Real.exp_zero]; ring
  rw [hG1, hG0]; ring

private lemma one_sub_two_mul_exp_neg_one_ne_exp_neg_one :
    1 - 2 * Real.exp (-1) ≠ Real.exp (-1) := by
  have hbase : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6)]
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) :=
    calc (5 / 6 : ℝ) ^ 6
        ≤ Real.exp (-1 / 6) ^ 6 := pow_le_pow_left₀ (by norm_num) hbase 6
      _ = Real.exp ((6 : ℕ) * (-1 / 6 : ℝ)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  have hgt : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6 := by norm_num
  linarith [hgt.trans_le hpow]

/-- **Sharpness counterexample for the semigroup Taylor remainder exponent.**
For the explicit contraction semigroup $S(t) = e^{-t} \mathrm{id}_{\mathbb{R}}$ on `ℝ`, its
infinitesimal generator is $-\mathrm{id}_{\mathbb{R}}$, and at $n = 2, t = 1, x = 1$ the genuine
Taylor expansion evaluates to $S(1)(1) = e^{-1}$, whereas replacing the kernel exponent $n - 1$ by
$n$ in `(1 : ℝ) + (-1) + ((2 - 1 : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * Real.exp (-s)` yields
$1 - 2 e^{-1} \ne e^{-1}$. -/
theorem exists_contractionSemigroup_wrong_taylor_remainder_ne :
    ∃ (S : ContractionSemigroup ℝ)
      (hx : (1 : ℝ) ∈ S.toStronglyContinuousSemigroup.generator.domainPow 2),
      (∀ t : ℝ≥0, S t = Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ ℝ) ∧
      S.toStronglyContinuousSemigroup.generator = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤ ∧
      S.realOperator 1 (1 : ℝ) = Real.exp (-1) ∧
      StronglyContinuousSemigroup.taylorSum S.toStronglyContinuousSemigroup 2 1 ⟨1, hx⟩ +
          (1 / ((2 - 1).factorial : ℝ)) •
            ∫ s in (0 : ℝ)..1, (1 - s) ^ (2 - 1) • S.realOperator s
              (StronglyContinuousSemigroup.generatorPowApply
                S.toStronglyContinuousSemigroup 2 ⟨1, hx⟩) =
        Real.exp (-1) ∧
      (1 : ℝ) + (-1) + ((2 - 1 : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * Real.exp (-s) =
        1 - 2 * Real.exp (-1) ∧
      (1 : ℝ) + (-1) + ((2 - 1 : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * Real.exp (-s) ≠
        Real.exp (-1) := by
  let S := expDecayContractionSemigroup
  have hx : (1 : ℝ) ∈ S.toStronglyContinuousSemigroup.generator.domainPow 2 :=
    expDecayContractionSemigroup_mem_domainPow 2 1
  have hS1 : S.realOperator 1 (1 : ℝ) = Real.exp (-1) := by
    rw [expDecayContractionSemigroup_realOperator_of_nonneg zero_le_one]; simp
  have htrue :
      StronglyContinuousSemigroup.taylorSum S.toStronglyContinuousSemigroup 2 1 ⟨1, hx⟩ +
          (1 / ((2 - 1).factorial : ℝ)) •
            ∫ s in (0 : ℝ)..1, (1 - s) ^ (2 - 1) • S.realOperator s
              (StronglyContinuousSemigroup.generatorPowApply
                S.toStronglyContinuousSemigroup 2 ⟨1, hx⟩) =
        Real.exp (-1) := by
    rw [← StronglyContinuousSemigroup.realOperator_eq_taylorSum_add_integral_generatorPow
      S.toStronglyContinuousSemigroup (by omega : 1 ≤ 2) ⟨1, hx⟩ zero_le_one]
    exact hS1
  have hmal : (1 : ℝ) + (-1) + ((2 - 1 : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * Real.exp (-s) =
      1 - 2 * Real.exp (-1) := by rw [integral_one_sub_sq_mul_exp_neg]; ring
  refine ⟨S, hx, fun _ ↦ rfl, expDecayContractionSemigroup_generator, hS1, htrue, hmal, ?_⟩
  rw [hmal]; exact one_sub_two_mul_exp_neg_one_ne_exp_neg_one

end Sharpness

end PaperLib.Semigroups

end
