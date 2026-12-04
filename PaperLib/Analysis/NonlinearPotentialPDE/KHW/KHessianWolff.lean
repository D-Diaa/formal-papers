/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KhessWolffApprox
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianExcess

/-!
# Labutin–Phuc–Verbitsky $k$-Hessian Wolff Potential Upper Bound

Assembles the complete proof of `TauCeti.PDE.labutin_phucVerbitsky_kHessianWolffBound` across all
dimensions $1 \le k \le N$ by dispatching between:
* the supercritical regime ($2k > N$), proved via `labutin_phucVerbitsky_supercritical`, and
* the subcritical and critical regime ($2k \le N$), proved by combining the Universal Reduction
  Theorem (`wolffBound_of_fixedScale_smooth_wolffBound`) with
  `subcritical_fixedScale_smooth_wolffBound`.

## Main declarations

* `TauCeti.PDE.labutin_phucVerbitsky_kHessianWolffBound_proof`
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.PDE

/-- Complete proof under standard Lean axioms of the Labutin–Phuc–Verbitsky $k$-Hessian Wolff
potential upper bound
for all integers $1 \le k \le N$. -/
theorem labutin_phucVerbitsky_kHessianWolffBound_proof
    (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))),
        IsUniformlyKMinusOneConvexDomain k Ω →
        ∀ (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))),
          IsTrudingerWangMeasureOp k Ω μOp →
          ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))), μ Ω < ⊤ →
            ∀ (u : EuclideanSpace ℝ (Fin N) → EReal),
              IsKHessianDirichletSol k Ω μOp μ u →
              ∀ x ∈ Ω,
                u x ≤ ((ENNReal.ofReal K *
                  TauCeti.truncatedWolffPotential (μ.restrict Ω)
                    (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
                    (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) := by
  by_cases h2k : N < 2 * k
  · exact labutin_phucVerbitsky_supercritical N k hk1 hkN h2k
  · obtain ⟨K, hK_pos, hsmooth⟩ := subcritical_fixedScale_smooth_wolffBound N k hk1 (by omega)
    exact ⟨K, hK_pos,
      wolffBound_of_fixedScale_smooth_wolffBound hk1 hkN hK_pos (by positivity : (0 : ℝ) < 1 / 2)
        hsmooth⟩

end TauCeti.PDE

end
