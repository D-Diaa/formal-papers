module

public import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm
public import PaperLib.Dynamics.NilfactorGowers.VariationOscillation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.Dynamics.NilfactorGowers.HostKraCube

/-!
# Canonical Single-Polynomial and Prime-Polynomial Ergodic Averages

This module defines the canonical single-polynomial ergodic average `polyErgodicAverage` and
prime-polynomial ergodic average `primePolyErgodicAverage`, together with their definitional
equations, measurability lemmas, and base-index `eLpNorm` / `MemLp` preservation laws.
It is publicly re-exported by `PaperLib.Dynamics.NilfactorGowers.PolynomialErgodic`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PolyAverages

variable {X : Type*} [MeasurableSpace X]

/-- Single-polynomial ergodic average
$A_N^P f(x) = \frac{1}{N} \sum_{n=1}^N f(T^{P(n)} x)$. -/
noncomputable def polyErgodicAverage (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ) (f : X → ℂ)
    (x : X) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((T.toEquiv ^ P.eval (n : ℤ)) x)

theorem polyErgodicAverage_def (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ) (f : X → ℂ) :
    polyErgodicAverage T P N f = fun x ↦
      ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((T.toEquiv ^ P.eval (n : ℤ)) x) := rfl

@[simp, grind =]
theorem polyErgodicAverage_apply (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    (f : X → ℂ) (x : X) :
    polyErgodicAverage T P N f x =
      ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((T.toEquiv ^ P.eval (n : ℤ)) x) := rfl

/-- Prime-polynomial ergodic average
$A_N^{P, \mathbb{P}} f(x) = \frac{1}{\pi(N)} \sum_{2 \le q \le N,\, q \text{ prime}}
f(T^{P(q)} x)$. -/
noncomputable def primePolyErgodicAverage (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    (f : X → ℂ) (x : X) : ℂ :=
  ((Nat.primeCounting N : ℂ))⁻¹ *
    ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, f ((T.toEquiv ^ P.eval (q : ℤ)) x)

theorem primePolyErgodicAverage_def (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    (f : X → ℂ) :
    primePolyErgodicAverage T P N f =
      fun x ↦ ((Nat.primeCounting N : ℂ))⁻¹ *
        ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, f ((T.toEquiv ^ P.eval (q : ℤ)) x) := rfl

@[simp, grind =]
theorem primePolyErgodicAverage_apply (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    (f : X → ℂ) (x : X) :
    primePolyErgodicAverage T P N f x =
      ((Nat.primeCounting N : ℂ))⁻¹ *
        ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, f ((T.toEquiv ^ P.eval (q : ℤ)) x) := rfl

/-- Measurability of `polyErgodicAverage T P N f` for measurable `f : X → ℂ`. -/
theorem measurable_polyErgodicAverage (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    {f : X → ℂ} (hf : Measurable f) : Measurable (polyErgodicAverage T P N f) :=
  measurable_const.mul <| Finset.measurable_sum _ fun n _ ↦
    hf.comp (measurable_zpow_measurableEquiv T (P.eval (n : ℤ)))

/-- Measurability of `primePolyErgodicAverage T P N f` for measurable `f : X → ℂ`. -/
theorem measurable_primePolyErgodicAverage (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    {f : X → ℂ} (hf : Measurable f) : Measurable (primePolyErgodicAverage T P N f) :=
  measurable_const.mul <| Finset.measurable_sum _ fun q _ ↦
    hf.comp (measurable_zpow_measurableEquiv T (P.eval (q : ℤ)))

private lemma polyErgodicAverage_one_eq (T : X ≃ᵐ X) (P : Polynomial ℤ) (f : X → ℂ) :
    polyErgodicAverage T P 1 f = f ∘ ⇑(T.toEquiv ^ P.eval 1) := by
  ext x; simp [polyErgodicAverage_apply]

private lemma primePolyErgodicAverage_two_eq (T : X ≃ᵐ X) (P : Polynomial ℤ) (f : X → ℂ) :
    primePolyErgodicAverage T P 2 f = f ∘ ⇑(T.toEquiv ^ P.eval 2) := by
  have hfilt : (Finset.Icc 2 2).filter Nat.Prime = {2} := by decide
  have hpc : Nat.primeCounting 2 = 1 := by decide
  ext x; rw [primePolyErgodicAverage_apply, hfilt, hpc]; simp

/-- At `N = 1`, `polyErgodicAverage T P 1 f` preserves `eLpNorm`. -/
theorem eLpNorm_polyErgodicAverage_one {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {p : ℝ≥0∞} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (polyErgodicAverage T P 1 f) p μ = eLpNorm f p μ :=
  (polyErgodicAverage_one_eq T P f).symm ▸
    eLpNorm_comp_measurePreserving hf (measurePreserving_zpow_of_measurableEquiv hT (P.eval 1))

/-- At `N = 1`, `polyErgodicAverage T P 1 f` belongs to `MemLp · p μ` whenever `MemLp f p μ`. -/
theorem memLp_polyErgodicAverage_one {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {p : ℝ≥0∞} {f : X → ℂ}
    (hf : MemLp f p μ) : MemLp (polyErgodicAverage T P 1 f) p μ :=
  (polyErgodicAverage_one_eq T P f).symm ▸
    hf.comp_measurePreserving (measurePreserving_zpow_of_measurableEquiv hT (P.eval 1))

/-- At `N = 2`, `primePolyErgodicAverage T P 2 f` preserves `eLpNorm`. -/
theorem eLpNorm_primePolyErgodicAverage_two {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {p : ℝ≥0∞} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (primePolyErgodicAverage T P 2 f) p μ = eLpNorm f p μ :=
  (primePolyErgodicAverage_two_eq T P f).symm ▸
    eLpNorm_comp_measurePreserving hf (measurePreserving_zpow_of_measurableEquiv hT (P.eval 2))

/-- At `N = 2`, `primePolyErgodicAverage T P 2 f` belongs to `MemLp · p μ` for `MemLp f p μ`. -/
theorem memLp_primePolyErgodicAverage_two {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {p : ℝ≥0∞} {f : X → ℂ}
    (hf : MemLp f p μ) : MemLp (primePolyErgodicAverage T P 2 f) p μ :=
  (primePolyErgodicAverage_two_eq T P f).symm ▸
    hf.comp_measurePreserving (measurePreserving_zpow_of_measurableEquiv hT (P.eval 2))

end PolyAverages

end MeasureTheory
