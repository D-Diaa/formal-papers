/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Analysis.NonlinearPotentialPDE.ChoquetCapacity
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Gaussian Principal Frequency and Brunn–Minkowski Equality Conjecture

Defines the Gaussian principal frequency (first Dirichlet eigenvalue of the Ornstein–Uhlenbeck
operator `L u = Δ u - ⟨x, ∇ u⟩`) on open subsets `Ω ⊆ ℝⁿ` and states the open Brunn–Minkowski
equality characterization conjecture (`GaussianEigenvalueBrunnMinkowskiEqualityConjecture`) as a
canonical `Prop` predicate in `PaperLib.GaussianEigenvalue`.

## Main declarations

* `PaperLib.GaussianEigenvalue.gaussianPrincipalFrequency`: variational infimum of the Gaussian
  Rayleigh quotient over functions `v ∈ W^{1,2}_0(Ω)` with strictly positive Gaussian `L²` norm.
* `PaperLib.GaussianEigenvalue.gaussianPrincipalFrequency_def`: definitional unfolding of
  `gaussianPrincipalFrequency`.
* `PaperLib.GaussianEigenvalue.gaussianPrincipalFrequency_nonneg`: nonnegativity of
  `gaussianPrincipalFrequency Ω` for all open sets `Ω`.
* `PaperLib.GaussianEigenvalue.isOpen_minkowskiCombination`,
  `PaperLib.GaussianEigenvalue.isOpen_minkowskiCombination_zero`,
  `PaperLib.GaussianEigenvalue.isOpen_minkowskiCombination_one`: openness of
  `(1 - t) • Ω₀ + t • Ω₁` for `t ∈ (0, 1)` and at the endpoints `t = 0`, `t = 1`.
* `PaperLib.GaussianEigenvalue.gaussianPrincipalFrequency_minkowski_zero`,
  `PaperLib.GaussianEigenvalue.gaussianPrincipalFrequency_minkowski_one`: endpoint equality at
  `t = 0` and `t = 1` for arbitrary nonempty open sets.
* `PaperLib.GaussianEigenvalue.GaussianEigenvalueBrunnMinkowskiEqualityConjecture`: the open
  conjecture (under standard Lean axioms) that for `n ≥ 1`, nonempty bounded preconnected open
  `Ω₀, Ω₁ ⊆ ℝⁿ`, and `t ∈ (0, 1)`, equality
  `λ_γ((1 - t) Ω₀ + t Ω₁) = (1 - t) λ_γ(Ω₀) + t λ_γ(Ω₁)` holds iff `Ω₀` and `Ω₁` are contained
  in a common bounded convex open superset `C` with
  `relSobolevOuterCapacity volume 2 (C \ Ωᵢ) C = 0`.
* `PaperLib.GaussianEigenvalue.gaussianEigenvalueBrunnMinkowskiEqualityConjecture_iff`:
  equivalence characterization of the equality conjecture.

## References

* H. J. Brascamp and E. H. Lieb, *On extensions of the Brunn-Minkowski and Prékopa-Leindler
  theorems, including inequalities for log concave functions, and with an application to the
  diffusion equation*, J. Funct. Anal. 22 (1976), 366–389.
* A. Colesanti, *Brunn-Minkowski inequalities for variational functionals and related problems*,
  Adv. Math. 194 (2005), 105–140.
-/

public section

noncomputable section

namespace PaperLib.GaussianEigenvalue

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace

/-- First Dirichlet eigenvalue (Gaussian principal frequency) `λ_γ(Ω)` of the Ornstein–Uhlenbeck
operator `L u = Δ u - ⟨x, ∇ u⟩` on an open domain `Omega ⊆ ℝⁿ`, defined variationally as the
infimum of the Gaussian Rayleigh quotient over functions `v ∈ W^{1,2}_0(Omega)` with strictly
positive Gaussian `L²` integral:
`λ_γ(Ω) = inf { (∫_Ω ‖∇ v‖² dγ) / (∫_Ω v² dγ) | v ∈ W^{1,2}_0(Omega), 0 < ∫_Ω v² dγ }`.

Here `W1p0 volume Omega 2` is the closure of `C_c^∞(Omega)` in `W^{1,2}(Omega, dx)`. On bounded open
sets `Omega`, the Gaussian density `(2π)^(-n/2) exp(-‖x‖² / 2)` is bounded above and away from zero
on `Omega`, so `W^{1,2}_0(Omega, dx) = W^{1,2}_0(Omega, γ)` with equivalent norms. On general
(possibly unbounded) open sets, the Gaussian density is globally bounded by `(2π)^(-n/2)`, so
`C_c^∞(Omega) ⊆ W1p0 volume Omega 2 ⊆ W^{1,2}_0(Omega, γ)` continuously and densely, and the
Rayleigh infimum over `W1p0 volume Omega 2` agrees with that over `W^{1,2}_0(Omega, γ)`. -/
def gaussianPrincipalFrequency {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v : W1p0 volume Omega 2,
    0 < (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      (∫ x in Omega, inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
          (W1p.gradient (v : W1p volume Omega 2) x)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) /
      (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) = r}

/-- Definitional unfolding of `PaperLib.GaussianEigenvalue.gaussianPrincipalFrequency`. -/
theorem gaussianPrincipalFrequency_def {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) :
    gaussianPrincipalFrequency Omega =
      sInf {r : ℝ | ∃ v : W1p0 volume Omega 2,
        0 < (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
          (∫ x in Omega, inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
              (W1p.gradient (v : W1p volume Omega 2) x)
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) /
          (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) = r} := by
  rw [gaussianPrincipalFrequency]

/-- The Gaussian principal frequency `gaussianPrincipalFrequency Omega` is always nonnegative. -/
theorem gaussianPrincipalFrequency_nonneg {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) :
    0 ≤ gaussianPrincipalFrequency Omega := by
  rw [gaussianPrincipalFrequency_def]
  exact Real.sInf_nonneg (by
    rintro r ⟨v, -, rfl⟩
    exact div_nonneg (integral_nonneg fun _ ↦ real_inner_self_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _))

/-- For an open subset `Omega0 ⊆ E`, an arbitrary subset `Omega1 ⊆ E`, and `t ∈ (0, 1)`, the
Minkowski convex combination `(1 - t) • Omega0 + t • Omega1` is open. -/
theorem isOpen_minkowskiCombination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Omega0 Omega1 : Set E} (h0 : IsOpen Omega0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsOpen ((1 - t) • Omega0 + t • Omega1) :=
  (h0.smul₀ (sub_ne_zero.mpr ht.2.ne')).add_right

/-- At `t = 0`, `(1 - 0) • Omega0 + 0 • Omega1` is open whenever `Omega0` is open and `Omega1` is
nonempty. -/
theorem isOpen_minkowskiCombination_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Omega0 Omega1 : Set E} (h0 : IsOpen Omega0) (h1_ne : Omega1.Nonempty) :
    IsOpen ((1 - (0 : ℝ)) • Omega0 + (0 : ℝ) • Omega1) := by
  rw [sub_zero, one_smul, zero_smul_set h1_ne]
  simpa using h0

/-- At `t = 1`, `(1 - 1) • Omega0 + 1 • Omega1` is open whenever `Omega0` is nonempty and `Omega1`
is open. -/
theorem isOpen_minkowskiCombination_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Omega0 Omega1 : Set E} (h0_ne : Omega0.Nonempty) (h1 : IsOpen Omega1) :
    IsOpen ((1 - (1 : ℝ)) • Omega0 + (1 : ℝ) • Omega1) := by
  rw [sub_self, zero_smul_set h0_ne, one_smul]
  simpa using h1

/-- At `t = 0`, the Minkowski combination `(1 - 0) • Omega0 + 0 • Omega1` equals `Omega0` when
`Omega1` is nonempty, so the Gaussian principal frequency agrees with `Omega0`. -/
theorem gaussianPrincipalFrequency_minkowski_zero {n : ℕ}
    (Omega0 Omega1 : Opens (EuclideanSpace ℝ (Fin n)))
    (h1_ne : (Omega1 : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    gaussianPrincipalFrequency
        ⟨(1 - (0 : ℝ)) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
          (0 : ℝ) • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
          isOpen_minkowskiCombination_zero Omega0.isOpen h1_ne⟩ =
      (1 - (0 : ℝ)) * gaussianPrincipalFrequency Omega0 +
        (0 : ℝ) * gaussianPrincipalFrequency Omega1 := by
  have heq : (1 - (0 : ℝ)) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
      (0 : ℝ) • (Omega1 : Set (EuclideanSpace ℝ (Fin n))) =
      (Omega0 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [sub_zero, one_smul, zero_smul_set h1_ne]
    ext x
    simp
  have hO : (⟨(1 - (0 : ℝ)) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
      (0 : ℝ) • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
      isOpen_minkowskiCombination_zero Omega0.isOpen h1_ne⟩ :
      Opens (EuclideanSpace ℝ (Fin n))) = Omega0 :=
    Opens.ext heq
  rw [hO, sub_zero, one_mul, zero_mul, add_zero]

/-- At `t = 1`, the Minkowski combination `(1 - 1) • Omega0 + 1 • Omega1` equals `Omega1` when
`Omega0` is nonempty, so the Gaussian principal frequency agrees with `Omega1`. -/
theorem gaussianPrincipalFrequency_minkowski_one {n : ℕ}
    (Omega0 Omega1 : Opens (EuclideanSpace ℝ (Fin n)))
    (h0_ne : (Omega0 : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    gaussianPrincipalFrequency
        ⟨(1 - (1 : ℝ)) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
          (1 : ℝ) • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
          isOpen_minkowskiCombination_one h0_ne Omega1.isOpen⟩ =
      (1 - (1 : ℝ)) * gaussianPrincipalFrequency Omega0 +
        (1 : ℝ) * gaussianPrincipalFrequency Omega1 := by
  have heq : (1 - (1 : ℝ)) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
      (1 : ℝ) • (Omega1 : Set (EuclideanSpace ℝ (Fin n))) =
      (Omega1 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [sub_self, zero_smul_set h0_ne, one_smul]
    ext x
    simp
  have hO : (⟨(1 - (1 : ℝ)) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
      (1 : ℝ) • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
      isOpen_minkowskiCombination_one h0_ne Omega1.isOpen⟩ :
      Opens (EuclideanSpace ℝ (Fin n))) = Omega1 :=
    Opens.ext heq
  rw [hO, sub_self, zero_mul, one_mul, zero_add]

/-- **Gaussian Eigenvalue Brunn–Minkowski Equality Conjecture** (standard Lean axioms `Prop`):
for `n ≥ 1`, nonempty bounded preconnected open domains `Omega0, Omega1 ⊆ ℝⁿ`, and `t ∈ (0, 1)`,
equality in the Brunn–Minkowski inequality
`λ_γ((1 - t) Omega0 + t Omega1) = (1 - t) λ_γ(Omega0) + t λ_γ(Omega1)` holds if and only if
there exists a bounded convex open superset `C ⊇ Omega0 ∪ Omega1` whose relative complements
`C \ Omega0` and `C \ Omega1` have zero relative Sobolev outer `2`-capacity in `C`. -/
def GaussianEigenvalueBrunnMinkowskiEqualityConjecture : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (Omega0 Omega1 : Opens (EuclideanSpace ℝ (Fin n))),
      (Omega0 : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
      (Omega1 : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
      Bornology.IsBounded (Omega0 : Set (EuclideanSpace ℝ (Fin n))) →
      Bornology.IsBounded (Omega1 : Set (EuclideanSpace ℝ (Fin n))) →
      IsPreconnected (Omega0 : Set (EuclideanSpace ℝ (Fin n))) →
      IsPreconnected (Omega1 : Set (EuclideanSpace ℝ (Fin n))) →
      ∀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1),
        (gaussianPrincipalFrequency
            ⟨(1 - t) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
              t • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
              isOpen_minkowskiCombination Omega0.isOpen ht⟩ =
          (1 - t) * gaussianPrincipalFrequency Omega0 +
            t * gaussianPrincipalFrequency Omega1) ↔
        ∃ C : Opens (EuclideanSpace ℝ (Fin n)),
          Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))) ∧
          Convex ℝ (C : Set (EuclideanSpace ℝ (Fin n))) ∧
          Omega0 ≤ C ∧
          Omega1 ≤ C ∧
          MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
            ((C : Set (EuclideanSpace ℝ (Fin n))) \
              (Omega0 : Set (EuclideanSpace ℝ (Fin n)))) C = 0 ∧
          MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
            ((C : Set (EuclideanSpace ℝ (Fin n))) \
              (Omega1 : Set (EuclideanSpace ℝ (Fin n)))) C = 0

/-- Equivalence characterization for
`PaperLib.GaussianEigenvalue.GaussianEigenvalueBrunnMinkowskiEqualityConjecture`. -/
theorem gaussianEigenvalueBrunnMinkowskiEqualityConjecture_iff :
    GaussianEigenvalueBrunnMinkowskiEqualityConjecture ↔
      ∀ (n : ℕ), 0 < n →
        ∀ (Omega0 Omega1 : Opens (EuclideanSpace ℝ (Fin n))),
          (Omega0 : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
          (Omega1 : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
          Bornology.IsBounded (Omega0 : Set (EuclideanSpace ℝ (Fin n))) →
          Bornology.IsBounded (Omega1 : Set (EuclideanSpace ℝ (Fin n))) →
          IsPreconnected (Omega0 : Set (EuclideanSpace ℝ (Fin n))) →
          IsPreconnected (Omega1 : Set (EuclideanSpace ℝ (Fin n))) →
          ∀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1),
            (gaussianPrincipalFrequency
                ⟨(1 - t) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
                  t • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
                  isOpen_minkowskiCombination Omega0.isOpen ht⟩ =
              (1 - t) * gaussianPrincipalFrequency Omega0 +
                t * gaussianPrincipalFrequency Omega1) ↔
            ∃ C : Opens (EuclideanSpace ℝ (Fin n)),
              Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))) ∧
              Convex ℝ (C : Set (EuclideanSpace ℝ (Fin n))) ∧
              Omega0 ≤ C ∧
              Omega1 ≤ C ∧
              MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
                ((C : Set (EuclideanSpace ℝ (Fin n))) \
                  (Omega0 : Set (EuclideanSpace ℝ (Fin n)))) C = 0 ∧
              MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
                ((C : Set (EuclideanSpace ℝ (Fin n))) \
                  (Omega1 : Set (EuclideanSpace ℝ (Fin n)))) C = 0 := by
  rw [GaussianEigenvalueBrunnMinkowskiEqualityConjecture]

end PaperLib.GaussianEigenvalue

end
