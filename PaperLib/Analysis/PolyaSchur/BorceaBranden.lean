module

public import PaperLib.Analysis.PolyaSchur.Symbol

import PaperLib.Analysis.PolyaSchur.SymbolConvergence

/-!
# The Borcea–Brändén Univariate Hyperbolicity-Preserver Characterization

Complete characterization from standard Lean axioms of linear hyperbolicity preservers on `ℝ[X]`
(Borcea–Brändén 2009, *Ann. of Math.* (2) 170, 465–492, Theorem 5), together with automatic
entire-symbol convergence for hyperbolicity preservers outside the rank-at-most-two interlacing
family and transcendental-symbol sufficiency criteria.

## Main declarations

* `Polynomial.borceaBranden_isHyperbolicityPreserver_iff`: an `ℝ`-linear operator
  `T : ℝ[X] →ₗ[ℝ] ℝ[X]` preserves real hyperbolicity if and only if `BorceaBrandenCondition T`
  holds (either `T` is a rank-at-most-two interlacing operator, or `T` has an everywhere convergent
  symbol on `ℂ²` with `G_T(z, w) ∈ realStableBivariateClosure` or
  `G_T(z, -w) ∈ realStableBivariateClosure`).
* `Polynomial.IsHyperbolicityPreserver.borceaBrandenCondition`,
  `Polynomial.BorceaBrandenCondition.isHyperbolicityPreserver`: directional projections of the
  Borcea–Brändén equivalence.
* `Polynomial.IsHyperbolicityPreserver.hasConvergentSymbol_of_not_isRankAtMostTwoInterlacingOp`,
  `Polynomial.IsHyperbolicityPreserver.hasConvergentSymbol_of_three_le_rank_range`: automatic
  convergence and bivariate-closure membership of `symbolFun T` for every hyperbolicity preserver
  outside the rank-at-most-two interlacing family (in particular whenever
  `3 ≤ Module.rank ℝ (LinearMap.range T)`).
* `Polynomial.isHyperbolicityPreserver_of_mem_realStableBivariateClosure`,
  `Polynomial.isHyperbolicityPreserver_of_neg_mem_realStableBivariateClosure`:
  transcendental-symbol sufficiency criteria.
-/

@[expose] public section

namespace Polynomial

/-- **Borcea–Brändén univariate hyperbolicity-preserver characterization** (Borcea–Brändén 2009,
*Ann. of Math.* (2) 170, no. 1, 465–492, Theorem 5): an `ℝ`-linear operator
`T : ℝ[X] →ₗ[ℝ] ℝ[X]` is a hyperbolicity preserver if and only if `BorceaBrandenCondition T` holds,
i.e., either:
1. `T` is a rank-at-most-two interlacing operator (`IsRankAtMostTwoInterlacingOp T`), or
2. `T` has an everywhere convergent symbol on `ℂ²` and
   `symbolFun T ∈ realStableBivariateClosure`, or
3. `T` has an everywhere convergent symbol on `ℂ²` and
   `(fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure`. -/
theorem borceaBranden_isHyperbolicityPreserver_iff (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    IsHyperbolicityPreserver T ↔ BorceaBrandenCondition T := by
  refine ⟨fun hT ↦ ?_, isHyperbolicityPreserver_of_borceaBrandenCondition⟩
  by_cases h2 : IsRankAtMostTwoInterlacingOp T
  · exact Or.inl h2
  · obtain ⟨hT0, ⟨idx, hidx, hst⟩ | ⟨idx, hidx, hst⟩⟩ :=
      hT.exists_strictMono_approxSymbolPoly_isRealStableBivariate h2
    · exact Or.inr (Or.inl
        (hasConvergentSymbol_and_mem_closure_of_approxSymbolPoly hT0 hidx hst))
    · have hS0 : T.comp compNegX ≠ 0 := fun h0 ↦
        hT0 <| LinearMap.ext fun p ↦ by
          have h := congrArg (fun L : ℝ[X] →ₗ[ℝ] ℝ[X] ↦ L (compNegX p)) h0
          rw [LinearMap.comp_apply, compNegX_compNegX, LinearMap.zero_apply] at h
          exact h.trans (LinearMap.zero_apply p).symm
      obtain ⟨hconvS, hmemS⟩ :=
        hasConvergentSymbol_and_mem_closure_of_approxSymbolPoly hS0 hidx hst
      refine Or.inr (Or.inr ⟨hasConvergentSymbol_comp_compNegX_iff.mp hconvS, ?_⟩)
      have hfun : (fun z w ↦ symbolFun T z (-w)) = symbolFun (T.comp compNegX) := by
        ext z w
        exact (symbolFun_comp_compNegX T z w).symm
      rwa [hfun]

/-- Forward direction of Borcea–Brändén's Theorem 5: every hyperbolicity preserver on `ℝ[X]`
satisfies `BorceaBrandenCondition`. -/
theorem IsHyperbolicityPreserver.borceaBrandenCondition {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsHyperbolicityPreserver T) : BorceaBrandenCondition T :=
  (borceaBranden_isHyperbolicityPreserver_iff T).mp hT

/-- Converse direction of Borcea–Brändén's Theorem 5: every operator on `ℝ[X]` satisfying
`BorceaBrandenCondition` is a hyperbolicity preserver. -/
theorem BorceaBrandenCondition.isHyperbolicityPreserver {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : BorceaBrandenCondition T) : IsHyperbolicityPreserver T :=
  (borceaBranden_isHyperbolicityPreserver_iff T).mpr hT

/-- **Automatic symbol convergence outside rank-at-most-two interlacing operators**: if
`T : ℝ[X] →ₗ[ℝ] ℝ[X]` preserves hyperbolicity and is not a rank-at-most-two interlacing operator,
then `T` automatically has an everywhere convergent entire symbol on `ℂ²` satisfying either
`symbolFun T ∈ realStableBivariateClosure` or
`(fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure`. -/
theorem IsHyperbolicityPreserver.hasConvergentSymbol_of_not_isRankAtMostTwoInterlacingOp
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : IsHyperbolicityPreserver T)
    (hnot : ¬ IsRankAtMostTwoInterlacingOp T) :
    HasConvergentSymbol T ∧
      (symbolFun T ∈ realStableBivariateClosure ∨
        (fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure) := by
  rcases hT.borceaBrandenCondition with h2 | ⟨hconv, hpos⟩ | ⟨hconv, hneg⟩
  · exact (hnot h2).elim
  · exact ⟨hconv, Or.inl hpos⟩
  · exact ⟨hconv, Or.inr hneg⟩

/-- **Automatic symbol convergence above rank two**: every hyperbolicity preserver `T` on `ℝ[X]`
whose range has cardinal `ℝ`-dimension at least `3` has an everywhere convergent symbol on `ℂ²`,
and either `symbolFun T` or `(z, w) ↦ symbolFun T z (-w)` lies in `realStableBivariateClosure`. -/
theorem IsHyperbolicityPreserver.hasConvergentSymbol_of_three_le_rank_range
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : IsHyperbolicityPreserver T)
    (hrank : 3 ≤ Module.rank ℝ (LinearMap.range T)) :
    HasConvergentSymbol T ∧
      (symbolFun T ∈ realStableBivariateClosure ∨
        (fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure) := by
  refine hT.hasConvergentSymbol_of_not_isRankAtMostTwoInterlacingOp fun h2 ↦ ?_
  have hle := rank_range_le_two_of_isRankAtMostTwoInterlacingOp h2
  exact not_le_of_gt (lt_of_lt_of_le (by norm_num : (2 : Cardinal) < 3) hrank) hle

/-- Sufficiency of case (b) of Borcea–Brändén's theorem: if `T` has a convergent symbol belonging
to `realStableBivariateClosure`, then `T` preserves hyperbolicity. -/
theorem isHyperbolicityPreserver_of_mem_realStableBivariateClosure
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hconv : HasConvergentSymbol T)
    (hmem : symbolFun T ∈ realStableBivariateClosure) :
    IsHyperbolicityPreserver T :=
  BorceaBrandenCondition.isHyperbolicityPreserver (Or.inr (Or.inl ⟨hconv, hmem⟩))

/-- Sufficiency of case (c) of Borcea–Brändén's theorem: if `T` has a convergent symbol with
`(z, w) ↦ symbolFun T z (-w)` belonging to `realStableBivariateClosure`, then `T` preserves
hyperbolicity. -/
theorem isHyperbolicityPreserver_of_neg_mem_realStableBivariateClosure
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hconv : HasConvergentSymbol T)
    (hmem : (fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure) :
    IsHyperbolicityPreserver T :=
  BorceaBrandenCondition.isHyperbolicityPreserver (Or.inr (Or.inr ⟨hconv, hmem⟩))

end Polynomial
