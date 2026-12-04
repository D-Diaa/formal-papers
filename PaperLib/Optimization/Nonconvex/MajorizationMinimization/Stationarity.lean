/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import PaperLib.Optimization.NonlinearProgramming.AKKT
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsequential Surrogate Minimality and Constrained MM Stationarity

Subsequential convergence and first-order stationarity for majorization–minimization (MM)
algorithms (Beck & Teboulle 2010; Razaviyayn, Hong & Luo 2013):

1. **Subsequential surrogate minimality (`IsMajorizerOn.isMinOn_surrogate_of_subseq_tendsto`)**:
   if `g` is a jointly continuous majorizer of `f` on `S`, every limit point `xStar ∈ S` of a
   subsequence `(x ∘ φ)` of an exact MM iterate sequence minimizes `z ↦ g z xStar` over `S`.
2. **Varying-constraint SCA minimality
   (`IsMajorizerOn.isMinOn_varying_surrogate_of_subseq_tendsto`)**: if surrogate feasible sets
   `S_surr z ⊆ S` satisfy `z ∈ S_surr z` and a dense subset `D ⊆ S_surr xStar` is eventually
   contained in `S_surr (x (φ k))`, then `xStar` minimizes `z ↦ g z xStar` over `S_surr xStar`.
3. **Compact cluster-point existence
   (`IsMajorizerOn.exists_clusterPt_isMinOn_surrogate_of_isCompact`)**: on a compact set `S`,
   every exact MM sequence admits a cluster point `xStar ∈ S` minimizing `z ↦ g z xStar` over `S`.
4. **Variational inequality at subsequential limits
   (`IsMajorizerOn.fderiv_sub_nonneg_of_subseq_tendsto`)**: on a convex subset `C ⊆ S` with
   `S ∈ nhds xStar`, any subsequential limit `xStar ∈ C` satisfies `0 ≤ f' (y - xStar)` for all
   `y ∈ C` (and `f' = 0` at interior points).
5. **Constrained KKT transfer via majorization
   (`NonlinearProgram.isKKTPoint_of_majorizer_hasFDerivAt_eq` and
   `NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_majorizer`)**: if a surrogate nonlinear
   program `P_surr` matches `P_orig` in constraint values and Fréchet derivatives at `xStar`, any
   KKT point (or $C^1$ local minimizer satisfying AKKT-regularity) of `P_surr` at `xStar` is a KKT
   point of `P_orig` at `xStar`.
6. **Non-convex constrained example**: explicit verification on `f(x) = 3 x^2 - x^4` constrained
   to `[1, 2]` with positive active multiplier.

## Main declarations

* `PaperLib.Optimization.IsMajorizerOn.isMinOn_surrogate_of_subseq_tendsto`
* `PaperLib.Optimization.IsMajorizerOn.isMinOn_varying_surrogate_of_subseq_tendsto`
* `PaperLib.Optimization.IsMajorizerOn.exists_clusterPt_isMinOn_surrogate_of_isCompact`
* `PaperLib.Optimization.IsMajorizerOn.fderiv_sub_nonneg_of_subseq_tendsto`
* `PaperLib.Optimization.IsMajorizerOn.fderiv_sub_nonneg_of_subseq_tendsto_of_univ`
* `PaperLib.Optimization.IsMajorizerOn.fderiv_eq_zero_of_subseq_tendsto_of_mem_interior`
* `PaperLib.Optimization.NonlinearProgram.isKKTPoint_of_majorizer_hasFDerivAt_eq`
* `PaperLib.Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_majorizer`
-/

public section

open Filter Set
open Optimization
open scoped Topology ContDiff

namespace PaperLib.Optimization

/-! ### 1. Subsequential Surrogate Minimality and Compact Cluster Points -/

section SubsequentialMinimality

/-- **Subsequential surrogate minimality**: if `g` is a jointly continuous majorizer of `f` on `S`,
`x` is an exact surrogate-minimizing sequence in `S`, and `x ∘ φ` converges to `xStar ∈ S` along
a strictly increasing subsequence `φ`, then `xStar` minimizes `z ↦ g z xStar` over `S`. -/
theorem IsMajorizerOn.isMinOn_surrogate_of_subseq_tendsto {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → X → ℝ} {S : Set X} {x : ℕ → X} {φ : ℕ → ℕ} {xStar : X}
    (hg : IsMajorizerOn f g S)
    (hg_cont : ContinuousOn (fun p : X × X ↦ g p.1 p.2) (S ×ˢ S))
    (hx : ∀ n, x n ∈ S) (hmin : ∀ n, IsMinOn (fun z ↦ g z (x n)) S (x (n + 1)))
    (hφ : StrictMono φ) (hxStar : xStar ∈ S)
    (hlim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    IsMinOn (fun z ↦ g z xStar) S xStar := by
  intro y hy
  have hant : Antitone (fun n ↦ f (x n)) := hg.antitone_of_isMinOn hx hmin
  have hle : ∀ k : ℕ, g (x (φ (k + 1))) (x (φ (k + 1))) ≤ g y (x (φ k)) := by
    intro k
    have h1 : f (x (φ (k + 1))) ≤ f (x (φ k + 1)) :=
      hant (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self k)))
    have h2 : f (x (φ k + 1)) ≤ g (x (φ k + 1)) (x (φ k)) :=
      hg.le_surrogate (hx (φ k)) (hx (φ k + 1))
    have h3 : g (x (φ k + 1)) (x (φ k)) ≤ g y (x (φ k)) := hmin (φ k) hy
    rw [hg.diag_eq (hx (φ (k + 1)))]
    exact h1.trans (h2.trans h3)
  have hlim1 : Tendsto (fun k ↦ x (φ (k + 1))) atTop (𝓝 xStar) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hlhs_pair : Tendsto (fun k ↦ (x (φ (k + 1)), x (φ (k + 1)))) atTop
      (𝓝[S ×ˢ S] (xStar, xStar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim1.prodMk_nhds hlim1)
      (Eventually.of_forall fun k ↦ ⟨hx (φ (k + 1)), hx (φ (k + 1))⟩)
  have hlhs : Tendsto (fun k ↦ g (x (φ (k + 1))) (x (φ (k + 1)))) atTop (𝓝 (g xStar xStar)) :=
    (hg_cont.continuousWithinAt ⟨hxStar, hxStar⟩).tendsto.comp hlhs_pair
  have hrhs_pair : Tendsto (fun k ↦ (y, x (φ k))) atTop (𝓝[S ×ˢ S] (y, xStar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.prodMk_nhds hlim)
      (Eventually.of_forall fun k ↦ ⟨hy, hx (φ k)⟩)
  have hrhs : Tendsto (fun k ↦ g y (x (φ k))) atTop (𝓝 (g y xStar)) :=
    (hg_cont.continuousWithinAt ⟨hy, hxStar⟩).tendsto.comp hrhs_pair
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)

/-- **Varying-constraint SCA subsequential surrogate minimality**: if `g` is a jointly continuous
majorizer of `f` on `S`, surrogate feasible sets `S_surr z ⊆ S` satisfy `z ∈ S_surr z` on `S`,
`x (n + 1)` minimizes `z ↦ g z (x n)` over `S_surr (x n)`, `x ∘ φ` converges to `xStar ∈ S`, and a
dense subset `D ⊆ S_surr xStar` (`S_surr xStar ⊆ closure D`) is eventually contained in
`S_surr (x (φ k))`, then `xStar` minimizes `z ↦ g z xStar` over `S_surr xStar`. -/
theorem IsMajorizerOn.isMinOn_varying_surrogate_of_subseq_tendsto {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → X → ℝ} {S : Set X} {S_surr : X → Set X} {x : ℕ → X} {φ : ℕ → ℕ}
    {xStar : X} {D : Set X} (hg : IsMajorizerOn f g S)
    (hg_cont : ContinuousOn (fun p : X × X ↦ g p.1 p.2) (S ×ˢ S))
    (hsub : ∀ z ∈ S, S_surr z ⊆ S) (hself : ∀ z ∈ S, z ∈ S_surr z)
    (hx : ∀ n, x n ∈ S)
    (hmin : ∀ n, IsMinOn (fun z ↦ g z (x n)) (S_surr (x n)) (x (n + 1)))
    (hφ : StrictMono φ) (hxStar : xStar ∈ S)
    (hlim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hD_sub : D ⊆ S_surr xStar)
    (hD_ev : ∀ y ∈ D, ∀ᶠ k in atTop, y ∈ S_surr (x (φ k)))
    (hS_sub_cl : S_surr xStar ⊆ closure D) :
    IsMinOn (fun z ↦ g z xStar) (S_surr xStar) xStar := by
  have hant : Antitone (fun n ↦ f (x n)) :=
    hg.antitone_of_step hx (fun n ↦ hmin n (hself (x n) (hx n)))
  have hlim1 : Tendsto (fun k ↦ x (φ (k + 1))) atTop (𝓝 xStar) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hlhs_pair : Tendsto (fun k ↦ (x (φ (k + 1)), x (φ (k + 1)))) atTop
      (𝓝[S ×ˢ S] (xStar, xStar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim1.prodMk_nhds hlim1)
      (Eventually.of_forall fun k ↦ ⟨hx (φ (k + 1)), hx (φ (k + 1))⟩)
  have hlhs : Tendsto (fun k ↦ g (x (φ (k + 1))) (x (φ (k + 1)))) atTop (𝓝 (g xStar xStar)) :=
    (hg_cont.continuousWithinAt ⟨hxStar, hxStar⟩).tendsto.comp hlhs_pair
  have hD_le : ∀ y ∈ D, g xStar xStar ≤ g y xStar := by
    intro y hyD
    have hyS : y ∈ S := hsub xStar hxStar (hD_sub hyD)
    have hle_ev : ∀ᶠ k in atTop, g (x (φ (k + 1))) (x (φ (k + 1))) ≤ g y (x (φ k)) :=
      (hD_ev y hyD).mono fun k hyk ↦ by
        have h1 : f (x (φ (k + 1))) ≤ f (x (φ k + 1)) :=
          hant (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self k)))
        have h2 : f (x (φ k + 1)) ≤ g (x (φ k + 1)) (x (φ k)) :=
          hg.le_surrogate (hx (φ k)) (hx (φ k + 1))
        have h3 : g (x (φ k + 1)) (x (φ k)) ≤ g y (x (φ k)) := hmin (φ k) hyk
        rw [hg.diag_eq (hx (φ (k + 1)))]
        exact h1.trans (h2.trans h3)
    have hrhs_pair : Tendsto (fun k ↦ (y, x (φ k))) atTop (𝓝[S ×ˢ S] (y, xStar)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hlim)
        (Eventually.of_forall fun k ↦ ⟨hyS, hx (φ k)⟩)
    have hrhs : Tendsto (fun k ↦ g y (x (φ k))) atTop (𝓝 (g y xStar)) :=
      (hg_cont.continuousWithinAt ⟨hyS, hxStar⟩).tendsto.comp hrhs_pair
    exact le_of_tendsto_of_tendsto hlhs hrhs hle_ev
  intro y hy
  have hyS : y ∈ S := hsub xStar hxStar hy
  have hcl : y ∈ closure D := hS_sub_cl hy
  have _ : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hcont_left : ContinuousWithinAt (fun z ↦ g z xStar) S y := by
    have hpair : ContinuousWithinAt (fun z ↦ (z, xStar)) S y :=
      continuousWithinAt_id.prodMk continuousWithinAt_const
    have hmaps : MapsTo (fun z ↦ (z, xStar)) S (S ×ˢ S) := fun z hz ↦ ⟨hz, hxStar⟩
    exact (hg_cont.continuousWithinAt ⟨hyS, hxStar⟩).comp hpair hmaps
  have hD_S : D ⊆ S := hD_sub.trans (hsub xStar hxStar)
  have htend : Tendsto (fun z ↦ g z xStar) (𝓝[D] y) (𝓝 (g y xStar)) :=
    (hcont_left.mono hD_S).tendsto
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun z hz ↦ hD_le z hz)

/-- **Compact cluster-point stationarity**: on any compact set `S` in a first-countable space, an
exact MM sequence for a jointly continuous majorizer `g` admits a subsequential limit `xStar ∈ S`
that is a cluster point of `x` and minimizes `z ↦ g z xStar` over `S`. -/
theorem IsMajorizerOn.exists_clusterPt_isMinOn_surrogate_of_isCompact {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] {f : X → ℝ} {g : X → X → ℝ} {S : Set X}
    {x : ℕ → X} (hg : IsMajorizerOn f g S)
    (hg_cont : ContinuousOn (fun p : X × X ↦ g p.1 p.2) (S ×ˢ S))
    (hS : IsCompact S) (hx : ∀ n, x n ∈ S)
    (hmin : ∀ n, IsMinOn (fun z ↦ g z (x n)) S (x (n + 1))) :
    ∃ xStar ∈ S, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧
      ClusterPt xStar (map x atTop) ∧
      IsMinOn (fun z ↦ g z xStar) S xStar := by
  obtain ⟨xStar, hxStar, φ, hφ, hlim⟩ := hS.tendsto_subseq hx
  refine ⟨xStar, hxStar, φ, hφ, hlim, ?_,
    hg.isMinOn_surrogate_of_subseq_tendsto hg_cont hx hmin hφ hxStar hlim⟩
  rw [clusterPt_iff_frequently]
  intro U hU
  rw [frequently_map, frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually hU)
  exact ⟨φ (max N K), (le_max_left N K).trans (hφ.id_le _), hK (max N K) (le_max_right N K)⟩

end SubsequentialMinimality

/-! ### 2. Normed-Space Variational Inequality at Subsequential Limits -/

section SubsequentialVariational

/-- **First-order variational inequality at subsequential MM limits**: if `S ∈ 𝓝 xStar`, `C ⊆ S`
is convex with `xStar ∈ C`, and `xStar` is the subsequential limit of an exact MM sequence on `S`
for a jointly continuous majorizer `g`, then `0 ≤ f' (y - xStar)` for every `y ∈ C`. -/
theorem IsMajorizerOn.fderiv_sub_nonneg_of_subseq_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {g : E → E → ℝ} {S C : Set E} {x : ℕ → E} {φ : ℕ → ℕ}
    {xStar : E} {f' g' : E →L[ℝ] ℝ} (hg : IsMajorizerOn f g S)
    (hg_cont : ContinuousOn (fun p : E × E ↦ g p.1 p.2) (S ×ˢ S))
    (hx : ∀ n, x n ∈ S) (hmin : ∀ n, IsMinOn (fun z ↦ g z (x n)) S (x (n + 1)))
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hS_nhds : S ∈ 𝓝 xStar) (hC : Convex ℝ C) (hCS : C ⊆ S) (hxStarC : xStar ∈ C)
    (hf : HasFDerivAt f f' xStar) (hg' : HasFDerivAt (fun z ↦ g z xStar) g' xStar) :
    ∀ y ∈ C, 0 ≤ f' (y - xStar) := by
  have hxStarS : xStar ∈ S := mem_of_mem_nhds hS_nhds
  have hminS : IsMinOn (fun z ↦ g z xStar) S xStar :=
    hg.isMinOn_surrogate_of_subseq_tendsto hg_cont hx hmin hφ hxStarS hlim
  have hle : ∀ᶠ z in 𝓝 xStar, f z ≤ g z xStar :=
    eventually_of_mem hS_nhds fun z hz ↦ hg.le_surrogate hxStarS hz
  exact fderiv_sub_nonneg_of_isMinOn_surrogate hC hxStarC (hg.diag_eq hxStarS) hle hf
    hg' (fun z hz ↦ hminS (hCS hz))

/-- **Global-majorizer variational inequality at subsequential MM limits**: specialization of
`IsMajorizerOn.fderiv_sub_nonneg_of_subseq_tendsto` to a global majorizer on `Set.univ`. -/
theorem IsMajorizerOn.fderiv_sub_nonneg_of_subseq_tendsto_of_univ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {g : E → E → ℝ} {C : Set E}
    {x : ℕ → E} {φ : ℕ → ℕ} {xStar : E} {f' g' : E →L[ℝ] ℝ}
    (hg : IsMajorizerOn f g Set.univ) (hg_cont : Continuous (fun p : E × E ↦ g p.1 p.2))
    (hmin : ∀ n, IsMinOn (fun z ↦ g z (x n)) Set.univ (x (n + 1)))
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hC : Convex ℝ C) (hxStarC : xStar ∈ C)
    (hf : HasFDerivAt f f' xStar) (hg' : HasFDerivAt (fun z ↦ g z xStar) g' xStar) :
    ∀ y ∈ C, 0 ≤ f' (y - xStar) :=
  hg.fderiv_sub_nonneg_of_subseq_tendsto hg_cont.continuousOn (fun _ ↦ mem_univ _) hmin hφ hlim
    univ_mem hC (subset_univ C) hxStarC hf hg'

/-- **Unconstrained Fréchet stationarity at interior subsequential MM limits**: if `xStar` lies in
`interior C` for `C ⊆ S` and is the subsequential limit of an exact MM sequence on `S`, then
`f' = 0`. -/
theorem IsMajorizerOn.fderiv_eq_zero_of_subseq_tendsto_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {g : E → E → ℝ} {S C : Set E}
    {x : ℕ → E} {φ : ℕ → ℕ} {xStar : E} {f' g' : E →L[ℝ] ℝ} (hg : IsMajorizerOn f g S)
    (hg_cont : ContinuousOn (fun p : E × E ↦ g p.1 p.2) (S ×ˢ S))
    (hx : ∀ n, x n ∈ S) (hmin : ∀ n, IsMinOn (fun z ↦ g z (x n)) S (x (n + 1)))
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hCS : C ⊆ S) (hxStar_int : xStar ∈ interior C)
    (hf : HasFDerivAt f f' xStar) (hg' : HasFDerivAt (fun z ↦ g z xStar) g' xStar) :
    f' = 0 := by
  have hxStarS : xStar ∈ S := hCS (interior_subset hxStar_int)
  have hminS : IsMinOn (fun z ↦ g z xStar) S xStar :=
    hg.isMinOn_surrogate_of_subseq_tendsto hg_cont hx hmin hφ hxStarS hlim
  have hS_nhds : S ∈ 𝓝 xStar := Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hxStar_int) hCS
  have hle : ∀ᶠ z in 𝓝 xStar, f z ≤ g z xStar :=
    eventually_of_mem hS_nhds fun z hz ↦ hg.le_surrogate hxStarS hz
  exact PaperLib.Optimization.fderiv_eq_zero_of_mem_interior_of_isMinOn hxStar_int
    (hg.diag_eq hxStarS) hle hf hg' (fun z hz ↦ hminS (hCS hz))

end SubsequentialVariational

/-! ### 3. KKT Transfer for Constrained Majorization–Minimization -/

namespace NonlinearProgram

section KKTTransfer

/-- **KKT transfer from a tangent surrogate nonlinear program**: if `P_surr` and `P_orig` have
matching inequality constraint values and objective/constraint Fréchet derivatives at a feasible
point `xStar` of `P_orig`, then any KKT multipliers `(μ, lam)` for `P_surr` at `xStar` are KKT
multipliers for `P_orig` at `xStar`. -/
theorem isKKTPoint_of_majorizer_hasFDerivAt_eq {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P_orig P_surr : NonlinearProgram E ιEq ιIneq) {xStar : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hfeas : P_orig.IsFeasible xStar)
    (hineq_val : ∀ j, P_surr.ineqCon j xStar = P_orig.ineqCon j xStar)
    (hobj_fderiv : fderiv ℝ P_surr.obj xStar = fderiv ℝ P_orig.obj xStar)
    (heq_fderiv : ∀ i, fderiv ℝ (P_surr.eqCon i) xStar = fderiv ℝ (P_orig.eqCon i) xStar)
    (hineq_fderiv : ∀ j, fderiv ℝ (P_surr.ineqCon j) xStar = fderiv ℝ (P_orig.ineqCon j) xStar)
    (hkkt : P_surr.IsKKTPoint xStar μ lam) :
    P_orig.IsKKTPoint xStar μ lam := by
  refine (P_orig.isKKTPoint_iff xStar μ lam).2 ⟨hfeas, hkkt.2.1, fun j ↦ ?_, ?_⟩
  · rw [← hineq_val j]
    exact hkkt.compl_slackness j
  · have hstat := hkkt.stationarity
    rw [hobj_fderiv] at hstat
    have heq_sum : ∑ i, μ i • fderiv ℝ (P_surr.eqCon i) xStar =
        ∑ i, μ i • fderiv ℝ (P_orig.eqCon i) xStar :=
      Finset.sum_congr rfl fun i _ ↦ by rw [heq_fderiv i]
    have hineq_sum : ∑ j, lam j • fderiv ℝ (P_surr.ineqCon j) xStar =
        ∑ j, lam j • fderiv ℝ (P_orig.ineqCon j) xStar :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hineq_fderiv j]
    rwa [heq_sum, hineq_sum] at hstat

/-- **KKT existence at a surrogate minimizer under AKKT-regularity**: on a finite-dimensional real
inner product space `E`, if `xStar` is a feasible minimizer of a $C^1$ surrogate program `P_surr`
satisfying AKKT-regularity at `xStar`, and `P_surr` matches `P_orig` in constraint values and
objective/constraint Fréchet derivatives at `xStar`, then `xStar` admits KKT multipliers for
`P_orig`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_majorizer {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P_orig P_surr : NonlinearProgram E ιEq ιIneq) {xStar : E}
    (hfeas_surr : P_surr.IsFeasible xStar)
    (hmin : IsMinOn P_surr.obj P_surr.feasibleSet xStar)
    (hreg : P_surr.HasAKKTRegularity xStar)
    (hf_surr : ContDiffAt ℝ 1 P_surr.obj xStar)
    (heq_surr : ∀ i, ContDiffAt ℝ 1 (P_surr.eqCon i) xStar)
    (hineq_surr : ∀ j, ContDiffAt ℝ 1 (P_surr.ineqCon j) xStar)
    (heq_val : ∀ i, P_surr.eqCon i xStar = P_orig.eqCon i xStar)
    (hineq_val : ∀ j, P_surr.ineqCon j xStar = P_orig.ineqCon j xStar)
    (hobj_fderiv : fderiv ℝ P_surr.obj xStar = fderiv ℝ P_orig.obj xStar)
    (heq_fderiv : ∀ i, fderiv ℝ (P_surr.eqCon i) xStar = fderiv ℝ (P_orig.eqCon i) xStar)
    (hineq_fderiv : ∀ j, fderiv ℝ (P_surr.ineqCon j) xStar = fderiv ℝ (P_orig.ineqCon j) xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P_orig.IsKKTPoint xStar μ lam := by
  have hakkt : P_surr.IsAKKTPoint xStar :=
    P_surr.isAKKTPoint_of_isLocalMinOn hfeas_surr hmin.isLocalMinOn hf_surr heq_surr hineq_surr
  obtain ⟨μ, lam, hkkt_surr⟩ := P_surr.exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity
    hakkt hreg (hf_surr.continuousAt_fderiv one_ne_zero)
    (fun j ↦ (hineq_surr j).continuousAt)
    (fun j ↦ (hineq_surr j).continuousAt_fderiv one_ne_zero)
  have hfeas_orig : P_orig.IsFeasible xStar :=
    (P_orig.isFeasible_iff xStar).2 ⟨fun i ↦ (heq_val i).symm.trans (hfeas_surr.1 i),
      fun j ↦ (hineq_val j) ▸ (hfeas_surr.2 j)⟩
  exact ⟨μ, lam, isKKTPoint_of_majorizer_hasFDerivAt_eq P_orig P_surr hfeas_orig
    hineq_val hobj_fderiv heq_fderiv hineq_fderiv hkkt_surr⟩

end KKTTransfer

end NonlinearProgram

/-! ### 4. Concrete Non-Convex Constrained Witness -/

section Witness

private lemma quartic_surrogate_sub_ge (x y : ℝ) :
    0 ≤ (3 * x ^ 2 - y ^ 4 - 4 * y ^ 3 * (x - y)) - (3 * x ^ 2 - x ^ 4) := by
  have hid : (3 * x ^ 2 - y ^ 4 - 4 * y ^ 3 * (x - y)) - (3 * x ^ 2 - x ^ 4) =
      (x - y) ^ 2 * ((x + y) ^ 2 + 2 * y ^ 2) := by ring
  rw [hid]
  positivity

private lemma hasDerivAt_quartic_obj (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - t ^ 4) (6 * x - 4 * x ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    convert hp.const_mul (3 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  exact h1.sub h2

private lemma hasDerivAt_quartic_surr1 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - (1 : ℝ) ^ 4 - 4 * (1 : ℝ) ^ 3 * (t - 1)) (6 * x - 4) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - (1 : ℝ) ^ 4) (6 * x) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    convert (hp.const_mul (3 : ℝ)).sub_const ((1 : ℝ) ^ 4) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 4 * (1 : ℝ) ^ 3 * (t - 1)) 4 x := by
    convert ((hasDerivAt_id' x).sub_const (1 : ℝ)).const_mul (4 * (1 : ℝ) ^ 3) using 1
    ring
  exact h1.sub h2

private lemma hasDerivAt_sub_one (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - (1 : ℝ)) 1 x :=
  (hasDerivAt_id' x).sub_const (1 : ℝ)

/-- **Non-convex constrained MM witness**: for the non-convex smooth objective
`f(x) = 3 x^2 - x^4` on `ℝ` with convex quadratic majorizer
`g(x, y) = 3 x^2 - y^4 - 4 y^3 (x - y)` and constraint `x ≥ 1`, `xStar = 1` is a subsequential
limit and cluster point on `[1, 2]` satisfying the variational inequality and KKT stationarity
with strictly positive active multiplier `lam 0 = 2`. -/
private theorem nonconvex_quartic_mm_stationarity_witness :
    let f : ℝ → ℝ := fun x ↦ 3 * x ^ 2 - x ^ 4
    let g : ℝ → ℝ → ℝ := fun x y ↦ 3 * x ^ 2 - y ^ 4 - 4 * y ^ 3 * (x - y)
    let S : Set ℝ := Set.Icc (1 : ℝ) 2
    let P_orig : NonlinearProgram ℝ Empty (Fin 1) :=
      { obj := f, eqCon := Empty.elim, ineqCon := fun _ x ↦ x - 1 }
    ¬ ConvexOn ℝ Set.univ f ∧
      IsMajorizerOn f g S ∧
      IsMinOn (fun z ↦ g z 1) S 1 ∧
      (∀ y ∈ S, 0 ≤ fderiv ℝ f 1 (y - 1)) ∧
      ∃ (μ : Empty → ℝ) (lam : Fin 1 → ℝ), P_orig.IsKKTPoint 1 μ lam ∧ 0 < lam 0 := by
  intro f g S P_orig
  let P_surr : NonlinearProgram ℝ Empty (Fin 1) :=
    { obj := fun x ↦ g x 1, eqCon := Empty.elim, ineqCon := fun _ x ↦ x - 1 }
  have hg_univ : IsMajorizerOn f g Set.univ := isMajorizerOn_iff.2 fun y _ ↦
    ⟨by dsimp only [f, g]; ring, fun x _ ↦ sub_nonneg.1 (quartic_surrogate_sub_ge x y)⟩
  have hg_S : IsMajorizerOn f g S := isMajorizerOn_iff.2 fun y _ ↦
    ⟨hg_univ.diag_eq (mem_univ y), fun x _ ↦ hg_univ.le_surrogate (mem_univ y) (mem_univ x)⟩
  have hmin1 : IsMinOn (fun z ↦ g z 1) S 1 := by
    intro y hy
    have hy1 : (1 : ℝ) ≤ y := hy.1
    change g 1 1 ≤ g y 1
    dsimp only [g]
    nlinarith [sq_nonneg (y - 1)]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ f := by
    intro hconv
    have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only [f, smul_eq_mul] at hmid
    norm_num at hmid
  have hfd_f1 : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (6 * 1 - 4 * 1 ^ 3)) 1 :=
    (hasDerivAt_quartic_obj 1).hasFDerivAt
  have hfd_g1 : HasFDerivAt (fun z ↦ g z 1)
      (ContinuousLinearMap.toSpanSingleton ℝ (6 * 1 - 4)) 1 :=
    (hasDerivAt_quartic_surr1 1).hasFDerivAt
  have hvi : ∀ y ∈ S, 0 ≤ fderiv ℝ f 1 (y - 1) := by
    have hvi_S := fderiv_sub_nonneg_of_isMinOn_surrogate
      (convex_Icc (1 : ℝ) 2) (by norm_num [S]) (hg_univ.diag_eq (mem_univ 1))
      (Eventually.of_forall fun z ↦ hg_univ.le_surrogate (mem_univ 1) (mem_univ z))
      hfd_f1 hfd_g1 hmin1
    rw [hfd_f1.fderiv]
    exact fun y hy ↦ hvi_S y hy
  have hfeas_surr : P_surr.IsFeasible 1 :=
    (P_surr.isFeasible_iff 1).2 ⟨fun i ↦ i.elim, fun _ ↦ by simp [P_surr]⟩
  have hmin_feas : IsMinOn P_surr.obj P_surr.feasibleSet 1 := by
    intro y hy
    have hy1 : (1 : ℝ) ≤ y := by
      have h := ((P_surr.isFeasible_iff y).1 hy).2 0
      dsimp only [P_surr] at h
      linarith
    change g 1 1 ≤ g y 1
    dsimp only [g]
    nlinarith [sq_nonneg (y - 1)]
  have hreg : P_surr.HasAKKTRegularity 1 := by
    intro ySeq wSeq w _ hw_mem hw_tend
    choose μSeq lamSeq hlam_nn _ hw_eq using fun k ↦ (P_surr.mem_akktCone_iff).1 (hw_mem k)
    refine (P_surr.mem_akktCone_iff).2 ⟨Empty.elim, fun _ ↦ w 1, fun j ↦ ?_,
      fun j hj ↦ False.elim (hj (by simp [P_surr])), ?_⟩
    · have hw1_tend : Tendsto (fun k ↦ wSeq k 1) atTop (𝓝 (w 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.tendsto.comp hw_tend
      refine ge_of_tendsto hw1_tend (Eventually.of_forall fun k ↦ ?_)
      have hwk := congr_arg (fun L : StrongDual ℝ ℝ ↦ L 1) (hw_eq k)
      have hfd1 : fderiv ℝ (fun t : ℝ ↦ t - 1) (ySeq k) 1 = 1 := by
        rw [(hasDerivAt_sub_one (ySeq k)).hasFDerivAt.fderiv]
        simp
      simp only [P_surr, Fintype.sum_empty, zero_add, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hfd1, mul_one] at hwk
      rw [hwk]
      exact hlam_nn k 0
    · ext
      have hfd1 : fderiv ℝ (fun t : ℝ ↦ t - 1) 1 1 = 1 := by
        rw [(hasDerivAt_sub_one 1).hasFDerivAt.fderiv]
        simp
      simp only [P_surr, Fintype.sum_empty, zero_add, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hfd1, mul_one]
  have hf_cd : ContDiffAt ℝ 1 P_surr.obj 1 := by
    change ContDiffAt ℝ 1 (fun t : ℝ ↦ 3 * t ^ 2 - (1 : ℝ) ^ 4 - 4 * (1 : ℝ) ^ 3 * (t - 1)) 1
    fun_prop
  have hineq_cd : ∀ j : Fin 1, ContDiffAt ℝ 1 (P_surr.ineqCon j) 1 := fun _ ↦ by
    change ContDiffAt ℝ 1 (fun t : ℝ ↦ t - 1) 1
    fun_prop
  have hobj_fd_eq : fderiv ℝ P_surr.obj 1 = fderiv ℝ P_orig.obj 1 := by
    change fderiv ℝ (fun z ↦ g z 1) 1 = fderiv ℝ f 1
    rw [hfd_g1.fderiv, hfd_f1.fderiv]
    ext
    norm_num
  obtain ⟨μ, lam, hkkt⟩ := NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_majorizer
    P_orig P_surr hfeas_surr hmin_feas hreg hf_cd (fun i ↦ i.elim) hineq_cd
    (fun i ↦ i.elim) (fun _ ↦ rfl) hobj_fd_eq (fun i ↦ i.elim) (fun _ ↦ rfl)
  refine ⟨hnot_conv, hg_S, hmin1, hvi, μ, lam, hkkt, ?_⟩
  have hstat := congr_arg (fun L : StrongDual ℝ ℝ ↦ L 1) hkkt.stationarity
  have hobj1 : fderiv ℝ P_orig.obj 1 1 = 2 := by
    change fderiv ℝ f 1 1 = 2
    rw [hfd_f1.fderiv]
    simp
    norm_num
  have hineq1 : fderiv ℝ (P_orig.ineqCon 0) 1 1 = 1 := by
    change fderiv ℝ (fun t : ℝ ↦ t - 1) 1 1 = 1
    rw [(hasDerivAt_sub_one 1).hasFDerivAt.fderiv]
    simp
  simp only [Fintype.sum_empty, sub_zero, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    hobj1, hineq1, mul_one, zero_apply] at hstat
  linarith

end Witness

end PaperLib.Optimization
