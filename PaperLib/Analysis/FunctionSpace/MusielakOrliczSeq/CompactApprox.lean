/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-Dimensional Approximation Criterion for Relative Compactness

This module establishes the classical Banach-space characterization of relatively compact bounded
sets via uniform approximation by finite-dimensional subspaces (Bisgard / Vuillermot): over a
proper nontrivially normed field `𝕜` (such as `ℝ` or `ℂ`), a bounded subset `K` of a Banach space
`X` has compact closure if and only if for every `ε > 0` there exists a finite-dimensional
subspace `S` of `X` within distance `< ε` of every point of `closure K` (equivalently, of `K`).

We also derive the resulting compactness criterion for bounded linear operators `T : E →L[𝕜] X`
and show that the closed unit ball of the infinite-dimensional complex Hilbert sequence space
`lp (fun _ : ℕ ↦ ℂ) 2` fails uniform finite-dimensional approximation.

## Main results

* `PaperLib.MusielakOrliczSeq.isCompact_closure_iff_forall_exists_finiteDimensional_infDist_lt`:
  characterization of `IsCompact (closure K)` for a bounded subset `K` of a Banach space `X` via
  uniform finite-dimensional approximation on `closure K`.
* Equivalent characterization quantifying over points `p ∈ K`:
`PaperLib.MusielakOrliczSeq.isCompact_closure_iff_forall_exists_finiteDimensional_infDist_lt_of_mem`
* `PaperLib.MusielakOrliczSeq.isCompactOperator_iff_forall_exists_finiteDimensional_infDist_lt`:
  characterization of `IsCompactOperator T` for `T : E →L[𝕜] X` via uniform finite-dimensional
  approximation of the image of the closed unit ball.
* `PaperLib.MusielakOrliczSeq.isCompactOperator_of_forall_exists_finiteDimensional_infDist_lt`:
  sufficient condition for `IsCompactOperator T` via uniform finite-dimensional approximation of
  the image of the closed unit ball.
* `PaperLib.MusielakOrliczSeq.isCompactOperator_of_forall_isBounded_finiteDimensional_infDist_lt`:
  sufficient condition for `IsCompactOperator T` quantifying over all bounded subsets of `E`.
* `PaperLib.MusielakOrliczSeq.not_forall_finiteDimensional_infDist_lt_closedBall_l2_complex`:
  the closed unit ball of `lp (fun _ : ℕ ↦ ℂ) 2` is bounded yet fails uniform finite-dimensional
  approximation.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI: `10.1007/978-1-4612-0603-3`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  DOI: `10.1007/978-3-642-66557-8`.
* J. Y. T. Woo, *On modular sequence spaces*, Studia Mathematica 48(3) (1973), 271–289,
  DOI: `10.4064/sm-48-3-271-289`.
* Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bulletin of the American Mathematical Society (1967),
  DOI: `10.1090/s0002-9904-1967-11761-0`.
-/

public section

namespace PaperLib.MusielakOrliczSeq

open Metric Set Bornology

section BanachSpace

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Auxiliary forward implication: any totally bounded subset of a normed space can be uniformly
approximated by finite-dimensional subspaces. -/
private lemma forall_exists_finiteDimensional_infDist_lt_of_totallyBounded
    {K : Set X} (hK : TotallyBounded K) :
    ∀ ε > 0, ∃ S : Submodule 𝕜 X, FiniteDimensional 𝕜 S ∧
      ∀ p ∈ K, Metric.infDist p (S : Set X) < ε := by
  intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK ε hε
  refine ⟨Submodule.span 𝕜 t, FiniteDimensional.span_of_finite 𝕜 ht_fin, fun p hp ↦ ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (ht_cov hp)
  obtain ⟨hyt, hpy⟩ := mem_iUnion.mp hy
  exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (Submodule.subset_span hyt)) hpy

variable [ProperSpace 𝕜]

/-- Auxiliary total-boundedness implication: any bounded subset of a normed space over a proper
nontrivially normed field that can be uniformly approximated by finite-dimensional subspaces is
totally bounded. -/
private lemma totallyBounded_of_forall_exists_finiteDimensional_infDist_lt
    {K : Set X} (hK : IsBounded K)
    (happrox : ∀ ε > 0, ∃ S : Submodule 𝕜 X, FiniteDimensional 𝕜 S ∧
      ∀ p ∈ K, Metric.infDist p (S : Set X) < ε) :
    TotallyBounded K := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨∅, finite_empty, by simp⟩
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨S, hS_fd, hS_dist⟩ := happrox (ε / 3) hε3
  have : ProperSpace S := FiniteDimensional.proper 𝕜 S
  let L : Set S := {q : S | ∃ p ∈ K, dist (q : X) p < ε / 3}
  have hL_bdd : IsBounded L := by
    obtain ⟨R, hKR⟩ := hK.subset_closedBall (0 : X)
    rw [isBounded_iff_subset_closedBall (0 : S)]
    refine ⟨R + ε / 3, fun q hq ↦ ?_⟩
    rcases hq with ⟨p, hpK, hqp⟩
    have hpR : dist p (0 : X) ≤ R := hKR hpK
    rw [mem_closedBall, Subtype.dist_eq, ZeroMemClass.coe_zero]
    linarith [dist_triangle (q : X) p 0]
  have hL_tb : TotallyBounded L :=
    hL_bdd.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hL_tb (ε / 3) hε3
  refine ⟨Subtype.val '' t, ht_fin.image Subtype.val, fun p hpK ↦ ?_⟩
  have hSne : (S : Set X).Nonempty := ⟨0, S.zero_mem⟩
  obtain ⟨q, hqS, hpq⟩ := (Metric.infDist_lt_iff hSne).mp (hS_dist p hpK)
  have hqL : (⟨q, hqS⟩ : S) ∈ L := ⟨p, hpK, by simpa [dist_comm] using hpq⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (ht_cov hqL)
  obtain ⟨hyt, hqy⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨(y : X), mem_iUnion.mpr ⟨⟨y, hyt, rfl⟩, ?_⟩⟩
  rw [mem_ball] at hqy ⊢
  rw [Subtype.dist_eq] at hqy
  linarith [dist_triangle p q (y : X)]

variable [CompleteSpace X]

/-- A bounded subset `K` of a Banach space `X` over a proper nontrivially normed field `𝕜` has
compact closure if and only if for every `ε > 0` there exists a finite-dimensional subspace `S`
of `X` such that every point of `closure K` lies at distance strictly less than `ε` from `S`. -/
theorem isCompact_closure_iff_forall_exists_finiteDimensional_infDist_lt
    {K : Set X} (hK : IsBounded K) :
    IsCompact (closure K) ↔
      ∀ ε > 0, ∃ S : Submodule 𝕜 X, FiniteDimensional 𝕜 S ∧
        ∀ p ∈ closure K, Metric.infDist p (S : Set X) < ε := by
  constructor
  · intro hcomp
    exact forall_exists_finiteDimensional_infDist_lt_of_totallyBounded hcomp.totallyBounded
  · intro happrox
    have htb : TotallyBounded (closure K) :=
      totallyBounded_of_forall_exists_finiteDimensional_infDist_lt hK.closure happrox
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isClosed_closure.isComplete⟩

/-- A bounded subset `K` of a Banach space `X` over a proper nontrivially normed field `𝕜` has
compact closure if and only if for every `ε > 0` there exists a finite-dimensional subspace `S`
of `X` such that every point of `K` lies at distance strictly less than `ε` from `S`. -/
theorem isCompact_closure_iff_forall_exists_finiteDimensional_infDist_lt_of_mem
    {K : Set X} (hK : IsBounded K) :
    IsCompact (closure K) ↔
      ∀ ε > 0, ∃ S : Submodule 𝕜 X, FiniteDimensional 𝕜 S ∧
        ∀ p ∈ K, Metric.infDist p (S : Set X) < ε := by
  constructor
  · intro hcomp
    exact forall_exists_finiteDimensional_infDist_lt_of_totallyBounded
      (hcomp.totallyBounded.subset subset_closure)
  · intro happrox
    have htb : TotallyBounded K :=
      totallyBounded_of_forall_exists_finiteDimensional_infDist_lt hK happrox
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨totallyBounded_closure.mpr htb, isClosed_closure.isComplete⟩

end BanachSpace

section CompactOperator

variable {𝕜 E X : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- A bounded linear operator `T : E →L[𝕜] X` into a Banach space `X` over a proper nontrivially
normed field `𝕜` is compact if and only if for every `ε > 0` there exists a finite-dimensional
subspace `S` of `X` uniformly within distance `< ε` of `T '' Metric.closedBall 0 1`. -/
theorem isCompactOperator_iff_forall_exists_finiteDimensional_infDist_lt (T : E →L[𝕜] X) :
    IsCompactOperator T ↔
      ∀ ε > 0, ∃ S : Submodule 𝕜 X, FiniteDimensional 𝕜 S ∧
        ∀ p ∈ Metric.closedBall (0 : E) 1, Metric.infDist (T p) (S : Set X) < ε := by
  have hbdd : IsBounded (T '' Metric.closedBall (0 : E) 1) :=
    T.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have hcomp := isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : E →ₗ[𝕜] X) zero_lt_one
  have hcoe : (⇑(T : E →ₗ[𝕜] X) : E → X) = ⇑T := rfl
  rw [hcoe] at hcomp
  rw [hcomp,
    isCompact_closure_iff_forall_exists_finiteDimensional_infDist_lt_of_mem (𝕜 := 𝕜) hbdd]
  simp only [Set.forall_mem_image]

/-- A bounded linear operator `T : E →L[𝕜] X` into a Banach space `X` over a proper nontrivially
normed field `𝕜` is compact whenever the image of the closed unit ball can be uniformly
approximated by finite-dimensional subspaces of `X`. -/
theorem isCompactOperator_of_forall_exists_finiteDimensional_infDist_lt (T : E →L[𝕜] X)
    (happrox : ∀ ε > 0, ∃ S : Submodule 𝕜 X, FiniteDimensional 𝕜 S ∧
      ∀ p ∈ Metric.closedBall (0 : E) 1, Metric.infDist (T p) (S : Set X) < ε) :
    IsCompactOperator T :=
  (isCompactOperator_iff_forall_exists_finiteDimensional_infDist_lt T).mpr happrox

/-- A bounded linear operator `T : E →L[𝕜] X` into a Banach space `X` over a proper nontrivially
normed field `𝕜` is compact whenever the image of every bounded subset `K ⊆ E` can be uniformly
approximated by finite-dimensional subspaces of `X`. -/
theorem isCompactOperator_of_forall_isBounded_finiteDimensional_infDist_lt (T : E →L[𝕜] X)
    (happrox : ∀ K : Set E, IsBounded K → ∀ ε > 0, ∃ S : Submodule 𝕜 X, FiniteDimensional 𝕜 S ∧
      ∀ p ∈ K, Metric.infDist (T p) (S : Set X) < ε) :
    IsCompactOperator T :=
  isCompactOperator_of_forall_exists_finiteDimensional_infDist_lt T
    (happrox (Metric.closedBall (0 : E) 1) Metric.isBounded_closedBall)

end CompactOperator

section Witnesses

/-- Positive witness on `ℝ`: the bounded interval `[0, 1]` has compact closure and satisfies the
uniform finite-dimensional approximation condition. -/
private theorem exists_finiteDimensional_infDist_lt_Icc_real_witness :
    ∀ ε > 0, ∃ S : Submodule ℝ ℝ, FiniteDimensional ℝ S ∧
      ∀ p ∈ closure (Set.Icc (0 : ℝ) 1), Metric.infDist p (S : Set ℝ) < ε :=
  (isCompact_closure_iff_forall_exists_finiteDimensional_infDist_lt
    (isCompact_Icc.isBounded)).mp (by simpa [isClosed_Icc.closure_eq] using isCompact_Icc)

/-- The canonical unit vectors `lp.single 2 n (1 : ℂ)` in `ℓ²(ℕ, ℂ)` are linearly independent over
`ℂ`, so `ℓ²(ℕ, ℂ)` is infinite-dimensional. -/
private lemma not_finiteDimensional_l2_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfd
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hEval : (∑ j ∈ s, g j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = 0 := by
      rw [hg, lp.coeFn_zero, Pi.zero_apply]
    have hsum :
        (∑ j ∈ s, g j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = g i := by
      classical
      have hcoe : (↑(∑ j ∈ s, g j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) : ℕ → ℂ) =
          ∑ j ∈ s, (↑(g j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) : ℕ → ℂ) := by
        exact map_sum (AddSubgroup.subtype (lp (fun _ : ℕ ↦ ℂ) 2)) _ s
      rw [hcoe, Finset.sum_apply]
      simp [lp.single_apply, Pi.single_apply, hi]
    exact hsum.symm.trans hEval
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- Negative witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the closed unit ball is bounded, yet fails the
uniform finite-dimensional approximation condition because `ℓ²(ℕ, ℂ)` is infinite-dimensional. -/
theorem not_forall_finiteDimensional_infDist_lt_closedBall_l2_complex :
    IsBounded (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) ∧
      ¬ ∀ ε > 0, ∃ S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2), FiniteDimensional ℂ S ∧
        ∀ p ∈ closure (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1),
          Metric.infDist p (S : Set (lp (fun _ : ℕ ↦ ℂ) 2)) < ε := by
  refine ⟨Metric.isBounded_closedBall, fun happrox ↦ ?_⟩
  have hcomp : IsCompact (closure (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1)) :=
    (isCompact_closure_iff_forall_exists_finiteDimensional_infDist_lt
      Metric.isBounded_closedBall).mpr happrox
  rw [Metric.isClosed_closedBall.closure_eq] at hcomp
  exact not_finiteDimensional_l2_complex
    (FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one hcomp)

end Witnesses

end PaperLib.MusielakOrliczSeq
