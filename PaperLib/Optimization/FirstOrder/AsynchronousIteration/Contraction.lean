/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Asynchronous Block-Iterative Contractions under Total and Partial Asynchrony

Theory of causal asynchronous block iterations on finite dependent products `∀ i : ι, X i`
equipped with Mathlib's block-maximum pseudometric (`dist_pi_le_iff`, `dist_le_pi_dist`),
following Bertsekas & Tsitsiklis (1989/2015) and Feyzmahdavian & Johansson (2021):

1. **Asynchronous block step and iteration**: `PaperLib.Optimization.asyncBlockStep` and
   `PaperLib.Optimization.asyncBlockIter` (defined via a finite-history prefix recursion clamping
   read times to `min (t i j k) k`, so `asyncBlockIter_zero` is `rfl` and causal schedules read
   exact delayed iterates `asyncBlockIter T K t x₀ (t i j k) j`).
2. **Schedule regimes and synchronous reduction**: `PaperLib.Optimization.IsCausalDelay`,
   `PaperLib.Optimization.IsTotallyAsynchronous`, and
   `PaperLib.Optimization.IsPartiallyAsynchronous`, together with `(0, 0)`-partial asynchrony
   equivalence to synchronous schedules, reduction of `asyncBlockIter` to `T^[k] x₀`, and the
   implications from `(B, D)`-partial asynchrony to causal delays and total asynchrony.
3. **Block pseudo-contractivity and uniform block contractivity**:
   `PaperLib.Optimization.IsBlockPseudoContractiveAt` and
   `PaperLib.Optimization.IsBlockContractive`, fixed-point uniqueness for `ρ < 1`, and Banach
   fixed-point existence and uniqueness on nonempty complete dependent metric products.
4. **Total-asynchrony convergence and partial-asynchrony geometric rates**: ball invariance
   `dist_asyncBlockIter_le_init`, asymptotic convergence
   `tendsto_asyncBlockIter_of_isTotallyAsynchronous` (without `0 ∈ K i`), epoch geometric rate
   `dist_asyncBlockIter_le_of_isPartiallyAsynchronous` (`ρ ^ (k / (B + D + 1))`), and smooth
   fractional rate `dist_asyncBlockIter_le_rpow_of_zero_mem` (`ρ ^ ((k : ℝ) / (B + D + 1))` under
   `∀ i, 0 ∈ K i` and `0 < ρ < 1`).
5. **Growing-delay witness and sharpness counterexamples on `Fin 2 → ℝ`**: convergence under
   unboundedly growing delays `k / 2`, non-convergence when a coordinate never activates
   (`K 1 = ∅`), and non-convergence at the boundary `ρ = 1` (`T = -id`).

## Main declarations

- `PaperLib.Optimization.asyncBlockStep`, `PaperLib.Optimization.asyncBlockStep_of_mem`,
  `PaperLib.Optimization.asyncBlockStep_of_notMem`, `PaperLib.Optimization.asyncBlockIter`,
  `PaperLib.Optimization.asyncBlockIter_zero`,
  `PaperLib.Optimization.asyncBlockIter_succ_of_notMem`,
  `PaperLib.Optimization.asyncBlockIter_succ_of_mem`,
  `PaperLib.Optimization.asyncBlockIter_succ_eq_asyncBlockStep`,
  `PaperLib.Optimization.eq_asyncBlockIter_of_forall_succ_eq`,
  `PaperLib.Optimization.asyncBlockIter_eq_iterate`.
- `PaperLib.Optimization.IsCausalDelay`, `PaperLib.Optimization.IsTotallyAsynchronous`,
  `PaperLib.Optimization.IsTotallyAsynchronous.of_tendsto_atTop`,
  `PaperLib.Optimization.IsPartiallyAsynchronous`,
  `PaperLib.Optimization.IsPartiallyAsynchronous.isCausalDelay`,
  `PaperLib.Optimization.IsPartiallyAsynchronous.isTotallyAsynchronous`,
  `PaperLib.Optimization.isPartiallyAsynchronous_zero_zero_iff`.
- `PaperLib.Optimization.IsBlockPseudoContractiveAt`, `PaperLib.Optimization.IsBlockContractive`,
  `PaperLib.Optimization.IsBlockContractive.isBlockPseudoContractiveAt`,
  `PaperLib.Optimization.eq_of_isBlockPseudoContractiveAt_of_isFixedPt`,
  `PaperLib.Optimization.IsBlockContractive.existsUnique_fixedPoint`.
- `PaperLib.Optimization.dist_asyncBlockIter_le_init`,
  `PaperLib.Optimization.tendsto_asyncBlockIter_of_isTotallyAsynchronous`,
  `PaperLib.Optimization.dist_asyncBlockIter_le_of_isPartiallyAsynchronous`,
  `PaperLib.Optimization.dist_asyncBlockIter_le_rpow_of_zero_mem`.
- `PaperLib.Optimization.exists_totallyAsynchronous_growing_delay_witness_fin_two`,
  `PaperLib.Optimization.not_tendsto_asyncBlockIter_frozen_coord_fin_two`,
  `PaperLib.Optimization.not_tendsto_asyncBlockIter_neg_id_fin_two`.

## References

- D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and Distributed Computation: Numerical Methods*,
  Prentice-Hall, 1989 (reprinted by Athena Scientific, 2015).
- H. R. Feyzmahdavian and M. Johansson, "Asynchronous iterations in optimization: New sequence
  results and sharper algorithmic guarantees", 2021 (published in *J. Mach. Learn. Res.*
  24(158):1–75, 2023).
- D. P. Bertsekas, *Constrained Optimization and Lagrange Multiplier Methods*, Academic Press,
  1982 (DOI `10.1016/c2013-0-10366-2`).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, Cham, 2017 (DOI `10.1007/978-3-319-48311-5`).
- J. N. Tsitsiklis, D. P. Bertsekas, and M. Athans, "Distributed asynchronous deterministic and
  stochastic gradient optimization algorithms", *IEEE Trans. Autom. Control*, 1986
  (DOI `10.1109/tac.1986.1104412`).
- D. Chazan and W. Miranker, "Chaotic relaxation", *Linear Algebra Appl.* 2(2):199–222, 1969
  (DOI `10.1016/0024-3795(69)90028-7`).
- L. Elsner, I. Koltracht, and M. Neumann, "Convergence of sequential and asynchronous nonlinear
  paracontractions", *Numer. Math.* 62(1):305–319, 1992 (DOI `10.1007/bf01396232`).
-/

public section

open Filter Set
open scoped Topology NNReal

namespace PaperLib.Optimization

/-! ### Asynchronous block step and causal prefix iteration -/

section AsyncBlockIter

variable {ι : Type*} {X : ι → Type*}

/-- One step of an asynchronous block operator `T` at iteration `k` reading from trajectory
history `hist`: active coordinates `i` (`k ∈ K i`) evaluate `T` at the delayed vector
`fun j ↦ hist (t i j k) j`, whereas inactive coordinates retain `hist k i`. -/
@[expose] noncomputable def asyncBlockStep (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (k : ℕ) (hist : ℕ → ∀ i, X i) : ∀ i, X i := fun i ↦ by
  classical
  exact if k ∈ K i then T (fun j ↦ hist (t i j k) j) i else hist k i

/-- Definitional equality unfolding `PaperLib.Optimization.asyncBlockStep`. -/
lemma asyncBlockStep_def (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (k : ℕ) (hist : ℕ → ∀ i, X i) :
    asyncBlockStep T K t k hist = fun i ↦ by
      classical
      exact if k ∈ K i then T (fun j ↦ hist (t i j k) j) i else hist k i :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.asyncBlockStep` via `ite`. -/
lemma asyncBlockStep_eq_ite (T : (∀ i, X i) → (∀ i, X i))
    (K : ι → Set ℕ) (t : ι → ι → ℕ → ℕ) (k : ℕ) (hist : ℕ → ∀ i, X i) (i : ι)
    [Decidable (k ∈ K i)] :
    asyncBlockStep T K t k hist i =
      if k ∈ K i then T (fun j ↦ hist (t i j k) j) i else hist k i := by
  unfold asyncBlockStep
  classical
  convert rfl

/-- At an active iteration `k ∈ K i`, `PaperLib.Optimization.asyncBlockStep` applies `T` to the
delayed components `fun j ↦ hist (t i j k) j`. -/
@[simp, grind =]
theorem asyncBlockStep_of_mem {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ}
    {t : ι → ι → ℕ → ℕ} {k : ℕ} {hist : ℕ → ∀ i, X i} {i : ι} (hk : k ∈ K i) :
    asyncBlockStep T K t k hist i = T (fun j ↦ hist (t i j k) j) i := by
  unfold asyncBlockStep
  classical
  simp [hk]

/-- At an inactive iteration `k ∉ K i`, `PaperLib.Optimization.asyncBlockStep` preserves
`hist k i`. -/
@[simp, grind =]
theorem asyncBlockStep_of_notMem {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ}
    {t : ι → ι → ℕ → ℕ} {k : ℕ} {hist : ℕ → ∀ i, X i} {i : ι} (hk : k ∉ K i) :
    asyncBlockStep T K t k hist i = hist k i := by
  unfold asyncBlockStep
  classical
  simp [hk]

/-- Asynchronous block iterate sequence `(x^k)_{k ∈ ℕ}` generated from initial point `x₀` by
operator `T`, activation sets `K`, and read-time schedule `t` (clamping read times to
`min (t i j k) k` so that the sequence is unconditionally well-defined and reads exact delayed
iterates whenever `t i j k ≤ k`). -/
@[expose] noncomputable def asyncBlockIter (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (x₀ : ∀ i, X i) (k : ℕ) : ∀ i, X i :=
  (Nat.rec (motive := fun n ↦ Fin (n + 1) → ∀ i, X i)
    (fun _ ↦ x₀)
    (fun n prev ↦ Fin.snoc prev fun i ↦ by
      classical
      exact if n ∈ K i then
        T (fun j ↦ prev ⟨min (t i j n) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ j) i
      else
        prev ⟨n, Nat.lt_succ_self n⟩ i)
    k) (Fin.last k)

/-- Definitional unfolding of `PaperLib.Optimization.asyncBlockIter` at `0` to the initial state
`x₀`. -/
@[simp, grind =]
theorem asyncBlockIter_zero (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (x₀ : ∀ i, X i) :
    asyncBlockIter T K t x₀ 0 = x₀ :=
  rfl

private noncomputable def asyncBlockHist (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (x₀ : ∀ i, X i) (k : ℕ) : Fin (k + 1) → ∀ i, X i :=
  Nat.rec (motive := fun n ↦ Fin (n + 1) → ∀ i, X i)
    (fun _ ↦ x₀)
    (fun n prev ↦ Fin.snoc prev fun i ↦ by
      classical
      exact if n ∈ K i then
        T (fun j ↦ prev ⟨min (t i j n) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ j) i
      else
        prev ⟨n, Nat.lt_succ_self n⟩ i)
    k

private lemma asyncBlockIter_eq_hist_last (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (x₀ : ∀ i, X i) (k : ℕ) :
    asyncBlockIter T K t x₀ k = asyncBlockHist T K t x₀ k (Fin.last k) :=
  rfl

private lemma asyncBlockHist_succ (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (x₀ : ∀ i, X i) (k : ℕ) :
    asyncBlockHist T K t x₀ (k + 1) =
      Fin.snoc (α := fun _ ↦ ∀ i, X i) (asyncBlockHist T K t x₀ k) (fun i ↦ by
        classical
        exact if k ∈ K i then
          T (fun j ↦ asyncBlockHist T K t x₀ k
            ⟨min (t i j k) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ j) i
        else
          asyncBlockHist T K t x₀ k ⟨k, Nat.lt_succ_self k⟩ i) :=
  rfl

private lemma asyncBlockHist_eq_asyncBlockIter (T : (∀ i, X i) → (∀ i, X i)) (K : ι → Set ℕ)
    (t : ι → ι → ℕ → ℕ) (x₀ : ∀ i, X i) :
    ∀ {k m : ℕ} (hmk : m ≤ k),
      asyncBlockHist T K t x₀ k ⟨m, Nat.lt_succ_of_le hmk⟩ = asyncBlockIter T K t x₀ m
  | 0, m, hmk => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk
    rfl
  | k + 1, m, hmk => by
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rfl
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hidx : (⟨m, Nat.lt_succ_of_le hmk⟩ : Fin (k + 2)) =
          (⟨m, Nat.lt_succ_of_le hle⟩ : Fin (k + 1)).castSucc := rfl
      rw [hidx, asyncBlockHist_succ, Fin.snoc_castSucc]
      exact asyncBlockHist_eq_asyncBlockIter T K t x₀ hle

/-- Clamped active-step recurrence for `PaperLib.Optimization.asyncBlockIter` when `k ∈ K i`. -/
theorem asyncBlockIter_succ_of_mem_clamped {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ}
    {t : ι → ι → ℕ → ℕ} {x₀ : ∀ i, X i} {k : ℕ} {i : ι} (hk : k ∈ K i) :
    asyncBlockIter T K t x₀ (k + 1) i =
      T (fun j ↦ asyncBlockIter T K t x₀ (min (t i j k) k) j) i := by
  rw [asyncBlockIter_eq_hist_last, asyncBlockHist_succ, Fin.snoc_last]
  classical
  simp only [hk, ↓reduceIte]
  have hfn :
      (fun j ↦ asyncBlockHist T K t x₀ k
        ⟨min (t i j k) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ j) =
      (fun j ↦ asyncBlockIter T K t x₀ (min (t i j k) k) j) := by
    funext j
    rw [asyncBlockHist_eq_asyncBlockIter T K t x₀ (Nat.min_le_right _ _)]
  rw [hfn]

/-- When `k ∉ K i`, coordinate `i` of `PaperLib.Optimization.asyncBlockIter` remains unchanged from
step `k` to step `k + 1`. -/
@[simp, grind =]
theorem asyncBlockIter_succ_of_notMem {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ}
    {t : ι → ι → ℕ → ℕ} {x₀ : ∀ i, X i} {k : ℕ} {i : ι} (hk : k ∉ K i) :
    asyncBlockIter T K t x₀ (k + 1) i = asyncBlockIter T K t x₀ k i := by
  rw [asyncBlockIter_eq_hist_last, asyncBlockHist_succ, Fin.snoc_last]
  classical
  simp only [hk, ↓reduceIte]
  rw [asyncBlockHist_eq_asyncBlockIter T K t x₀ le_rfl]

/-- When `k ∈ K i` and all read times `t i j k` are causal (`t i j k ≤ k`), coordinate `i` of
`PaperLib.Optimization.asyncBlockIter` updates via `T` evaluated at the delayed coordinates
`fun j ↦ asyncBlockIter T K t x₀ (t i j k) j`. -/
theorem asyncBlockIter_succ_of_mem {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ}
    {t : ι → ι → ℕ → ℕ} {x₀ : ∀ i, X i} {k : ℕ} {i : ι} (hk : k ∈ K i)
    (ht : ∀ j, t i j k ≤ k) :
    asyncBlockIter T K t x₀ (k + 1) i =
      T (fun j ↦ asyncBlockIter T K t x₀ (t i j k) j) i := by
  rw [asyncBlockIter_succ_of_mem_clamped hk]
  have hfn : (fun j ↦ asyncBlockIter T K t x₀ (min (t i j k) k) j) =
      (fun j ↦ asyncBlockIter T K t x₀ (t i j k) j) := by
    funext j
    rw [Nat.min_eq_left (ht j)]
  rw [hfn]

/-- When every block updates at every iteration (`∀ i k, k ∈ K i`) with zero delay
(`∀ i j k, t i j k = k`), `PaperLib.Optimization.asyncBlockIter` reduces to synchronous Picard
iteration `T^[k] x₀`. -/
theorem asyncBlockIter_eq_iterate {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ}
    {t : ι → ι → ℕ → ℕ} (hK : ∀ i k, k ∈ K i) (ht : ∀ i j k, t i j k = k)
    (x₀ : ∀ i, X i) (k : ℕ) :
    asyncBlockIter T K t x₀ k = T^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext i
    rw [asyncBlockIter_succ_of_mem (hK i k) (fun j ↦ (ht i j k).le), Function.iterate_succ_apply']
    have harg : (fun j ↦ asyncBlockIter T K t x₀ (t i j k) j) = T^[k] x₀ := by
      ext j
      rw [ht i j k, ih]
    rw [harg]

/-- Simplification form of synchronous reduction when `K = fun _ ↦ Set.univ` and
`t = fun _ _ k ↦ k`. -/
@[simp, grind =]
theorem asyncBlockIter_univ_same (T : (∀ i, X i) → (∀ i, X i)) (x₀ : ∀ i, X i) (k : ℕ) :
    asyncBlockIter T (fun _ ↦ Set.univ) (fun _ _ n ↦ n) x₀ k = T^[k] x₀ :=
  asyncBlockIter_eq_iterate (fun _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ rfl) x₀ k

end AsyncBlockIter

/-! ### Asynchrony schedule regimes and hierarchy bridges -/

section Schedule

variable {ι : Type*}

/-- Causal delay condition on an asynchronous schedule `(K, t)`: at every active iteration
`k ∈ K i`, every read time `t i j k` satisfies `t i j k ≤ k`. -/
@[expose] def IsCausalDelay (K : ι → Set ℕ) (t : ι → ι → ℕ → ℕ) : Prop :=
  ∀ i, ∀ k ∈ K i, ∀ j, t i j k ≤ k

/-- Definitional equality unfolding `PaperLib.Optimization.IsCausalDelay`. -/
lemma isCausalDelay_def (K : ι → Set ℕ) (t : ι → ι → ℕ → ℕ) :
    IsCausalDelay K t = (∀ i, ∀ k ∈ K i, ∀ j, t i j k ≤ k) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsCausalDelay`. -/
lemma isCausalDelay_iff {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} :
    IsCausalDelay K t ↔ ∀ i, ∀ k ∈ K i, ∀ j, t i j k ≤ k :=
  Iff.rfl

/-- Under causal delays, `PaperLib.Optimization.asyncBlockIter` satisfies the exact one-step
recurrence `asyncBlockIter T K t x₀ (k + 1) = asyncBlockStep T K t k (asyncBlockIter T K t x₀)`. -/
theorem asyncBlockIter_succ_eq_asyncBlockStep {X : ι → Type*} {T : (∀ i, X i) → (∀ i, X i)}
    {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} (hcausal : IsCausalDelay K t) (x₀ : ∀ i, X i) (k : ℕ) :
    asyncBlockIter T K t x₀ (k + 1) = asyncBlockStep T K t k (asyncBlockIter T K t x₀) := by
  ext i
  classical
  by_cases hk : k ∈ K i
  · rw [asyncBlockIter_succ_of_mem hk (hcausal i k hk), asyncBlockStep_of_mem hk]
  · rw [asyncBlockIter_succ_of_notMem hk, asyncBlockStep_of_notMem hk]

/-- Under causal delays, `PaperLib.Optimization.asyncBlockIter` is the unique sequence starting at
`x₀` and evolving via `PaperLib.Optimization.asyncBlockStep`. -/
theorem eq_asyncBlockIter_of_forall_succ_eq {X : ι → Type*} {T : (∀ i, X i) → (∀ i, X i)}
    {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} {x₀ : ∀ i, X i} {x : ℕ → ∀ i, X i}
    (hcausal : IsCausalDelay K t) (hx₀ : x 0 = x₀)
    (hstep : ∀ k, x (k + 1) = asyncBlockStep T K t k x) :
    x = asyncBlockIter T K t x₀ := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · exact hx₀
    · rw [hstep k, asyncBlockIter_succ_eq_asyncBlockStep hcausal x₀ k]
      ext i
      classical
      by_cases hk : k ∈ K i
      · rw [asyncBlockStep_of_mem hk, asyncBlockStep_of_mem hk]
        congr 2
        ext j
        rw [ih (t i j k) (Nat.lt_succ_of_le (hcausal i k hk j))]
      · rw [asyncBlockStep_of_notMem hk, asyncBlockStep_of_notMem hk, ih k (Nat.lt_succ_self k)]

/-- Total asynchrony (Bertsekas & Tsitsiklis): every coordinate activates infinitely often
(`(K i).Infinite`), and along active iterations `k ∈ K i` the read times `t i j k` diverge to
`+∞` (`Tendsto (t i j) (atTop ⊓ 𝓟 (K i)) atTop`). -/
@[expose] def IsTotallyAsynchronous (K : ι → Set ℕ) (t : ι → ι → ℕ → ℕ) : Prop :=
  (∀ i, (K i).Infinite) ∧ ∀ i j, Tendsto (t i j) (atTop ⊓ 𝓟 (K i)) atTop

/-- Definitional equality unfolding `PaperLib.Optimization.IsTotallyAsynchronous`. -/
lemma isTotallyAsynchronous_def (K : ι → Set ℕ) (t : ι → ι → ℕ → ℕ) :
    IsTotallyAsynchronous K t =
      ((∀ i, (K i).Infinite) ∧ ∀ i j, Tendsto (t i j) (atTop ⊓ 𝓟 (K i)) atTop) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsTotallyAsynchronous`. -/
lemma isTotallyAsynchronous_iff {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} :
    IsTotallyAsynchronous K t ↔
      (∀ i, (K i).Infinite) ∧ ∀ i j, Tendsto (t i j) (atTop ⊓ 𝓟 (K i)) atTop :=
  Iff.rfl

/-- Infinite-activation projection of `PaperLib.Optimization.IsTotallyAsynchronous`. -/
theorem IsTotallyAsynchronous.infinite {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ}
    (h : IsTotallyAsynchronous K t) (i : ι) : (K i).Infinite :=
  h.1 i

/-- Read-time divergence projection of `PaperLib.Optimization.IsTotallyAsynchronous`. -/
theorem IsTotallyAsynchronous.tendsto {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ}
    (h : IsTotallyAsynchronous K t) (i j : ι) : Tendsto (t i j) (atTop ⊓ 𝓟 (K i)) atTop :=
  h.2 i j

/-- Sufficient condition for `PaperLib.Optimization.IsTotallyAsynchronous` when `t i j` diverges
along all `k : ℕ` (`Tendsto (t i j) atTop atTop`) and every `K i` is infinite. -/
theorem IsTotallyAsynchronous.of_tendsto_atTop {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ}
    (hK : ∀ i, (K i).Infinite) (ht : ∀ i j, Tendsto (t i j) atTop atTop) :
    IsTotallyAsynchronous K t :=
  ⟨hK, fun i j ↦ (ht i j).mono_left inf_le_left⟩

/-- `(B, D)`-partial asynchrony (Bertsekas & Tsitsiklis): every discrete window
`Set.Icc k (k + B)` meets `K i`, and at every active iteration `k ∈ K i` all communication delays
are bounded by `D` and causal (`(k : ℤ) - D ≤ t i j k` and `t i j k ≤ k`). -/
@[expose] def IsPartiallyAsynchronous (K : ι → Set ℕ) (t : ι → ι → ℕ → ℕ) (B D : ℕ) : Prop :=
  (∀ i k, ∃ m ∈ Set.Icc k (k + B), m ∈ K i) ∧
    ∀ i, ∀ k ∈ K i, ∀ j, (k : ℤ) - (D : ℤ) ≤ (t i j k : ℤ) ∧ t i j k ≤ k

/-- Definitional equality unfolding `PaperLib.Optimization.IsPartiallyAsynchronous`. -/
lemma isPartiallyAsynchronous_def (K : ι → Set ℕ) (t : ι → ι → ℕ → ℕ) (B D : ℕ) :
    IsPartiallyAsynchronous K t B D =
      ((∀ i k, ∃ m ∈ Set.Icc k (k + B), m ∈ K i) ∧
        ∀ i, ∀ k ∈ K i, ∀ j, (k : ℤ) - (D : ℤ) ≤ (t i j k : ℤ) ∧ t i j k ≤ k) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsPartiallyAsynchronous`. -/
lemma isPartiallyAsynchronous_iff {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} {B D : ℕ} :
    IsPartiallyAsynchronous K t B D ↔
      (∀ i k, ∃ m ∈ Set.Icc k (k + B), m ∈ K i) ∧
        ∀ i, ∀ k ∈ K i, ∀ j, (k : ℤ) - (D : ℤ) ≤ (t i j k : ℤ) ∧ t i j k ≤ k :=
  Iff.rfl

/-- Every `(B, D)`-partially asynchronous schedule has causal delays. -/
theorem IsPartiallyAsynchronous.isCausalDelay {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} {B D : ℕ}
    (h : IsPartiallyAsynchronous K t B D) : IsCausalDelay K t :=
  fun i k hk j ↦ (h.2 i k hk j).2

/-- Every `(B, D)`-partially asynchronous schedule is totally asynchronous. -/
theorem IsPartiallyAsynchronous.isTotallyAsynchronous {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ}
    {B D : ℕ} (h : IsPartiallyAsynchronous K t B D) : IsTotallyAsynchronous K t := by
  refine ⟨fun i ↦ Set.infinite_of_forall_exists_gt fun a ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨m, hmIcc, hmK⟩ := h.1 i (a + 1)
    exact ⟨m, hmK, Nat.lt_of_succ_le hmIcc.1⟩
  · rw [tendsto_atTop]
    intro M
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (M + D)] with k hk hkK
    have hlow := (h.2 i k hkK j).1
    omega

/-- `(0, 0)`-partial asynchrony is equivalent to synchronous execution (`∀ i k, k ∈ K i` and
`∀ i j k, t i j k = k`). -/
theorem isPartiallyAsynchronous_zero_zero_iff {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} :
    IsPartiallyAsynchronous K t 0 0 ↔ (∀ i k, k ∈ K i) ∧ ∀ i j k, t i j k = k := by
  constructor
  · rintro ⟨hwin, hdel⟩
    have hK : ∀ i k, k ∈ K i := by
      intro i k
      obtain ⟨m, ⟨hm_lo, hm_hi⟩, hmK⟩ := hwin i k
      obtain rfl : m = k := by omega
      exact hmK
    refine ⟨hK, fun i j k ↦ ?_⟩
    have hd := hdel i k (hK i k) j
    omega
  · rintro ⟨hK, ht⟩
    refine ⟨fun i k ↦ ⟨k, ⟨le_rfl, by omega⟩, hK i k⟩, fun i k _ j ↦ ?_⟩
    rw [ht i j k]
    omega

end Schedule

/-! ### Block pseudo-contractivity, uniform block contractivity, and fixed points -/

section BlockContractivePseudo

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, PseudoMetricSpace (X i)]

/-- An operator `T : (∀ i, X i) → (∀ i, X i)` is `ρ`-block pseudo-contractive at `xStar` with
respect to the block-maximum pseudometric if `T xStar = xStar` and
`dist (T x) xStar ≤ ρ * dist x xStar` for all `x`. -/
@[expose] def IsBlockPseudoContractiveAt (ρ : ℝ) (T : (∀ i, X i) → (∀ i, X i))
    (xStar : ∀ i, X i) : Prop :=
  T xStar = xStar ∧ ∀ x, dist (T x) xStar ≤ ρ * dist x xStar

/-- Definitional equality unfolding `PaperLib.Optimization.IsBlockPseudoContractiveAt`. -/
lemma isBlockPseudoContractiveAt_def (ρ : ℝ) (T : (∀ i, X i) → (∀ i, X i)) (xStar : ∀ i, X i) :
    IsBlockPseudoContractiveAt ρ T xStar =
      (T xStar = xStar ∧ ∀ x, dist (T x) xStar ≤ ρ * dist x xStar) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsBlockPseudoContractiveAt`. -/
lemma isBlockPseudoContractiveAt_iff {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)} {xStar : ∀ i, X i} :
    IsBlockPseudoContractiveAt ρ T xStar ↔
      T xStar = xStar ∧ ∀ x, dist (T x) xStar ≤ ρ * dist x xStar :=
  Iff.rfl

/-- Fixed-point projection `Function.IsFixedPt T xStar` of
`PaperLib.Optimization.IsBlockPseudoContractiveAt`. -/
theorem IsBlockPseudoContractiveAt.isFixedPt {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    {xStar : ∀ i, X i} (h : IsBlockPseudoContractiveAt ρ T xStar) :
    Function.IsFixedPt T xStar :=
  h.1

/-- Distance contraction projection of `PaperLib.Optimization.IsBlockPseudoContractiveAt`. -/
theorem IsBlockPseudoContractiveAt.dist_le {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    {xStar : ∀ i, X i} (h : IsBlockPseudoContractiveAt ρ T xStar) (x : ∀ i, X i) :
    dist (T x) xStar ≤ ρ * dist x xStar :=
  h.2 x

/-- An operator `T : (∀ i, X i) → (∀ i, X i)` is uniformly `ρ`-block contractive with respect to
the block-maximum pseudometric if `dist (T x) (T y) ≤ ρ * dist x y` for all `x, y`. -/
@[expose] def IsBlockContractive (ρ : ℝ) (T : (∀ i, X i) → (∀ i, X i)) : Prop :=
  ∀ x y, dist (T x) (T y) ≤ ρ * dist x y

/-- Definitional equality unfolding `PaperLib.Optimization.IsBlockContractive`. -/
lemma isBlockContractive_def (ρ : ℝ) (T : (∀ i, X i) → (∀ i, X i)) :
    IsBlockContractive ρ T = ∀ x y, dist (T x) (T y) ≤ ρ * dist x y :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsBlockContractive`. -/
lemma isBlockContractive_iff {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)} :
    IsBlockContractive ρ T ↔ ∀ x y, dist (T x) (T y) ≤ ρ * dist x y :=
  Iff.rfl

/-- Every uniformly `ρ`-block contractive operator is `ρ`-block pseudo-contractive at any of its
fixed points `xStar`. -/
theorem IsBlockContractive.isBlockPseudoContractiveAt {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    {xStar : ∀ i, X i} (hT : IsBlockContractive ρ T) (hfix : Function.IsFixedPt T xStar) :
    IsBlockPseudoContractiveAt ρ T xStar :=
  ⟨hfix.eq, fun x ↦ by simpa only [hfix.eq] using hT x xStar⟩

end BlockContractivePseudo

section BlockContractiveMetric

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, MetricSpace (X i)]

/-- On a finite product of metric spaces, if `T` is `ρ`-block pseudo-contractive at `xStar` with
`ρ < 1`, then `xStar` is the unique fixed point of `T`. -/
theorem eq_of_isBlockPseudoContractiveAt_of_isFixedPt {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    {xStar y : ∀ i, X i} (hT : IsBlockPseudoContractiveAt ρ T xStar) (hρ : ρ < 1)
    (hy : Function.IsFixedPt T y) : y = xStar := by
  have hle : dist y xStar ≤ ρ * dist y xStar := by
    simpa only [hy.eq] using hT.2 y
  have h0 : dist y xStar ≤ 0 := by nlinarith [dist_nonneg (x := y) (y := xStar)]
  exact dist_le_zero.mp h0

/-- On a finite product of nonempty complete metric spaces, every uniformly `ρ`-block contractive
operator with `0 ≤ ρ < 1` admits a unique fixed point `xStar`; `ρ`-block pseudo-contractivity at
`xStar` then follows via `IsBlockContractive.isBlockPseudoContractiveAt`. -/
theorem IsBlockContractive.existsUnique_fixedPoint [∀ i, CompleteSpace (X i)]
    [∀ i, Nonempty (X i)] {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    (hT : IsBlockContractive ρ T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃! xStar, Function.IsFixedPt T xStar := by
  have : Nonempty (∀ i, X i) := ⟨fun i ↦ Classical.arbitrary (X i)⟩
  let K : ℝ≥0 := ⟨ρ, hρ₀⟩
  have hcontr : ContractingWith K T :=
    ⟨by exact_mod_cast hρ₁, LipschitzWith.of_dist_le_mul fun x y ↦ hT x y⟩
  exact ⟨hcontr.fixedPoint T, hcontr.fixedPoint_isFixedPt, fun y hy ↦ hcontr.fixedPoint_unique hy⟩

end BlockContractiveMetric

/-! ### Convergence under total asynchrony and geometric rates under partial asynchrony -/

section Convergence

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, PseudoMetricSpace (X i)]

/-- Nonexpansive ball invariance: under causal delays and `ρ`-block pseudo-contractivity at `xStar`
with `0 ≤ ρ ≤ 1`, every asynchronous iterate stays at `d_∞`-distance at most `dist x₀ xStar` from
`xStar`. -/
theorem dist_asyncBlockIter_le_init {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ}
    {t : ι → ι → ℕ → ℕ} {xStar : ∀ i, X i} (hcausal : IsCausalDelay K t)
    (hT : IsBlockPseudoContractiveAt ρ T xStar) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (x₀ : ∀ i, X i) (k : ℕ) :
    dist (asyncBlockIter T K t x₀ k) xStar ≤ dist x₀ xStar := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · exact le_rfl
    · refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
      classical
      by_cases hk : k ∈ K i
      · rw [asyncBlockIter_succ_of_mem hk (hcausal i k hk)]
        have hdel : dist (fun j ↦ asyncBlockIter T K t x₀ (t i j k) j) xStar ≤ dist x₀ xStar :=
          (dist_pi_le_iff dist_nonneg).mpr fun j ↦
            (dist_le_pi_dist _ _ j).trans (ih (t i j k) (Nat.lt_succ_of_le (hcausal i k hk j)))
        calc
          dist (T (fun j ↦ asyncBlockIter T K t x₀ (t i j k) j) i) (xStar i)
              ≤ dist (T (fun j ↦ asyncBlockIter T K t x₀ (t i j k) j)) xStar :=
            dist_le_pi_dist _ _ i
          _ ≤ ρ * dist (fun j ↦ asyncBlockIter T K t x₀ (t i j k) j) xStar := hT.dist_le _
          _ ≤ ρ * dist x₀ xStar := mul_le_mul_of_nonneg_left hdel hρ₀
          _ ≤ dist x₀ xStar := mul_le_of_le_one_left dist_nonneg hρ₁
      · rw [asyncBlockIter_succ_of_notMem hk]
        exact (dist_le_pi_dist _ _ i).trans (ih k (Nat.lt_succ_self k))

/-- Single-coordinate persistence lemma: if `dist (x n) xStar ≤ R` holds for all `n ≥ s`, and
every active step `n ≥ M` of coordinate `i` reads causal times in `[s, n]`, then once coordinate
`i` updates at `k_i ∈ K i` with `k_i ≥ M`, `dist (x m i) (xStar i) ≤ ρ * R` persists for all
`m ≥ k_i + 1`. -/
private lemma dist_coord_asyncBlockIter_le_of_ge {ρ R : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} {xStar x₀ : ∀ i, X i} {s M k_i : ℕ} {i : ι}
    (hcausal : IsCausalDelay K t) (hT : IsBlockPseudoContractiveAt ρ T xStar)
    (hρ₀ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hs : ∀ n ≥ s, dist (asyncBlockIter T K t x₀ n) xStar ≤ R)
    (hM : ∀ n ≥ M, n ∈ K i → ∀ j, s ≤ t i j n)
    (hki_ge : M ≤ k_i) (hki_mem : k_i ∈ K i) :
    ∀ m ≥ k_i + 1, dist (asyncBlockIter T K t x₀ m i) (xStar i) ≤ ρ * R := by
  have hstep_active : ∀ n ≥ M, n ∈ K i →
      dist (asyncBlockIter T K t x₀ (n + 1) i) (xStar i) ≤ ρ * R := by
    intro n hnM hnK
    rw [asyncBlockIter_succ_of_mem hnK (hcausal i n hnK)]
    have hdel : dist (fun j ↦ asyncBlockIter T K t x₀ (t i j n) j) xStar ≤ R :=
      (dist_pi_le_iff hR).mpr fun j ↦
        (dist_le_pi_dist _ _ j).trans (hs (t i j n) (hM n hnM hnK j))
    calc
      dist (T (fun j ↦ asyncBlockIter T K t x₀ (t i j n) j) i) (xStar i)
          ≤ dist (T (fun j ↦ asyncBlockIter T K t x₀ (t i j n) j)) xStar := dist_le_pi_dist _ _ i
      _ ≤ ρ * dist (fun j ↦ asyncBlockIter T K t x₀ (t i j n) j) xStar := hT.dist_le _
      _ ≤ ρ * R := mul_le_mul_of_nonneg_left hdel hρ₀
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    simpa only [Nat.add_zero] using hstep_active k_i hki_ge hki_mem
  | succ d ih =>
    have hsub : k_i + 1 + (d + 1) = (k_i + 1 + d) + 1 := by omega
    rw [hsub]
    classical
    by_cases hmem : k_i + 1 + d ∈ K i
    · exact hstep_active (k_i + 1 + d) (by omega) hmem
    · rw [asyncBlockIter_succ_of_notMem hmem]
      exact ih (by omega)

/-- **Bertsekas–Tsitsiklis Total-Asynchrony Convergence Theorem**: on a finite dependent product of
pseudometric spaces, if `(K, t)` has causal delays and is totally asynchronous, and `T` is
`ρ`-block pseudo-contractive at `xStar` with `0 ≤ ρ < 1`, then `asyncBlockIter T K t x₀` converges
to `xStar` from every initial state `x₀` (without requiring `0 ∈ K i`). -/
theorem tendsto_asyncBlockIter_of_isTotallyAsynchronous {ρ : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} {xStar : ∀ i, X i}
    (hcausal : IsCausalDelay K t) (htotal : IsTotallyAsynchronous K t)
    (hT : IsBlockPseudoContractiveAt ρ T xStar) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (x₀ : ∀ i, X i) :
    Tendsto (asyncBlockIter T K t x₀) atTop (𝓝 xStar) := by
  have hepoch : ∀ p : ℕ, ∃ s_p : ℕ, ∀ m ≥ s_p,
      dist (asyncBlockIter T K t x₀ m) xStar ≤ ρ ^ p * dist x₀ xStar := by
    intro p
    induction p with
    | zero =>
      refine ⟨0, fun m _ ↦ ?_⟩
      simpa only [pow_zero, one_mul] using
        dist_asyncBlockIter_le_init hcausal hT hρ₀ hρ₁.le x₀ m
    | succ p ih =>
      obtain ⟨s_p, hs_p⟩ := ih
      let R : ℝ := ρ ^ p * dist x₀ xStar
      have hR : 0 ≤ R := mul_nonneg (pow_nonneg hρ₀ p) dist_nonneg
      have hN : ∀ i j, ∃ N : ℕ, ∀ k ≥ N, k ∈ K i → s_p ≤ t i j k := by
        intro i j
        have hlim := (tendsto_atTop.mp (htotal.tendsto i j)) s_p
        rw [eventually_inf_principal, eventually_atTop] at hlim
        exact hlim
      choose N hN_spec using hN
      let M : ι → ℕ := fun i ↦ Finset.univ.sup fun j ↦ N i j
      have hM_spec : ∀ i, ∀ n ≥ M i, n ∈ K i → ∀ j, s_p ≤ t i j n := by
        intro i n hn hnK j
        exact hN_spec i j n ((Finset.le_sup (Finset.mem_univ j)).trans hn) hnK
      have hex_ki : ∀ i, ∃ k_i ∈ K i, M i ≤ k_i := by
        intro i
        obtain ⟨k_i, hki_mem, hki_gt⟩ := (htotal.infinite i).exists_gt (M i)
        exact ⟨k_i, hki_mem, hki_gt.le⟩
      choose k_i hk_i_mem hk_i_ge using hex_ki
      let s_next : ℕ := Finset.univ.sup fun i ↦ k_i i + 1
      refine ⟨s_next, fun m hm ↦ ?_⟩
      rw [pow_succ', mul_assoc]
      refine (dist_pi_le_iff (mul_nonneg hρ₀ hR)).mpr fun i ↦ ?_
      have hm_i : k_i i + 1 ≤ m :=
        (Finset.le_sup (f := fun i ↦ k_i i + 1) (Finset.mem_univ i)).trans hm
      exact dist_coord_asyncBlockIter_le_of_ge hcausal hT hρ₀ hR hs_p
        (hM_spec i) (hk_i_ge i) (hk_i_mem i) m hm_i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun p : ℕ ↦ ρ ^ p * dist x₀ xStar) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const (dist x₀ xStar)
  obtain ⟨p, hp⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  obtain ⟨s_p, hs_p⟩ := hepoch p
  refine ⟨s_p, fun n hn ↦ (hs_p n hn).trans_lt ?_⟩
  have hnonneg : 0 ≤ ρ ^ p * dist x₀ xStar := mul_nonneg (pow_nonneg hρ₀ p) dist_nonneg
  have hp0 := hp p le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hp0

/-- One `(B + D + 1)`-epoch contraction step under `(B, D)`-partial asynchrony. -/
private lemma dist_asyncBlockIter_epoch_step {ρ R : ℝ} {T : (∀ i, X i) → (∀ i, X i)}
    {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ} {B D s : ℕ} {xStar x₀ : ∀ i, X i}
    (hpart : IsPartiallyAsynchronous K t B D) (hT : IsBlockPseudoContractiveAt ρ T xStar)
    (hρ₀ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hs : ∀ m ≥ s, dist (asyncBlockIter T K t x₀ m) xStar ≤ R) :
    ∀ m ≥ s + (B + D + 1), dist (asyncBlockIter T K t x₀ m) xStar ≤ ρ * R := by
  intro m hm
  refine (dist_pi_le_iff (mul_nonneg hρ₀ hR)).mpr fun i ↦ ?_
  obtain ⟨k_i, ⟨hki_lo, hki_hi⟩, hki_mem⟩ := hpart.1 i (s + D)
  have hM : ∀ n ≥ s + D, n ∈ K i → ∀ j, s ≤ t i j n := by
    intro n hn hnK j
    have hlow := (hpart.2 i n hnK j).1
    omega
  exact dist_coord_asyncBlockIter_le_of_ge hpart.isCausalDelay hT hρ₀ hR hs hM hki_lo hki_mem m
    (by omega)

/-- **Partial-Asynchrony Geometric Convergence Rate Theorem**: on a finite dependent product of
pseudometric spaces, if `(K, t)` is `(B, D)`-partially asynchronous and `T` is `ρ`-block
pseudo-contractive at `xStar` with `0 ≤ ρ < 1`, then every iterate satisfies
`dist (asyncBlockIter T K t x₀ k) xStar ≤ ρ ^ (k / (B + D + 1)) * dist x₀ xStar` (without
requiring `0 ∈ K i`). -/
theorem dist_asyncBlockIter_le_of_isPartiallyAsynchronous {ρ : ℝ}
    {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ}
    {B D : ℕ} {xStar : ∀ i, X i}
    (hpart : IsPartiallyAsynchronous K t B D)
    (hT : IsBlockPseudoContractiveAt ρ T xStar) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (x₀ : ∀ i, X i) (k : ℕ) :
    dist (asyncBlockIter T K t x₀ k) xStar ≤ ρ ^ (k / (B + D + 1)) * dist x₀ xStar := by
  have hepoch : ∀ p : ℕ, ∀ m ≥ p * (B + D + 1),
      dist (asyncBlockIter T K t x₀ m) xStar ≤ ρ ^ p * dist x₀ xStar := by
    intro p
    induction p with
    | zero =>
      intro m _
      simpa only [pow_zero, one_mul] using
        dist_asyncBlockIter_le_init hpart.isCausalDelay hT hρ₀ hρ₁.le x₀ m
    | succ p ih =>
      intro m hm
      rw [pow_succ', mul_assoc]
      have hm' : p * (B + D + 1) + (B + D + 1) ≤ m := by
        simpa only [Nat.succ_mul] using hm
      exact dist_asyncBlockIter_epoch_step hpart hT hρ₀
        (mul_nonneg (pow_nonneg hρ₀ p) dist_nonneg) ih m hm'
  exact hepoch (k / (B + D + 1)) k (Nat.div_mul_le_self k (B + D + 1))

/-- **Fractional-Exponent Partial-Asynchrony Rate** (Feyzmahdavian & Johansson 2021): when every
block is active at the initial step (`∀ i, 0 ∈ K i`) and `0 < ρ < 1`, `(B, D)`-partial asynchrony
yields the smooth real-exponent bound
`dist (asyncBlockIter T K t x₀ k) xStar ≤ ρ ^ ((k : ℝ) / (B + D + 1)) * dist x₀ xStar` for all
`k : ℕ`. -/
theorem dist_asyncBlockIter_le_rpow_of_zero_mem {ρ : ℝ}
    {T : (∀ i, X i) → (∀ i, X i)} {K : ι → Set ℕ} {t : ι → ι → ℕ → ℕ}
    {B D : ℕ} {xStar : ∀ i, X i}
    (hpart : IsPartiallyAsynchronous K t B D) (hzero : ∀ i, 0 ∈ K i)
    (hT : IsBlockPseudoContractiveAt ρ T xStar) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (x₀ : ∀ i, X i) (k : ℕ) :
    dist (asyncBlockIter T K t x₀ k) xStar ≤
      ρ ^ ((k : ℝ) / (B + D + 1)) * dist x₀ xStar := by
  rcases k with _ | k
  · simp
  · have hinit_all : ∀ n : ℕ, dist (asyncBlockIter T K t x₀ n) xStar ≤ dist x₀ xStar :=
      dist_asyncBlockIter_le_init hpart.isCausalDelay hT hρ₀.le hρ₁.le x₀
    have hstep1 : ∀ m ≥ 1, dist (asyncBlockIter T K t x₀ m) xStar ≤ ρ * dist x₀ xStar := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero =>
        refine (dist_pi_le_iff (mul_nonneg hρ₀.le dist_nonneg)).mpr fun i ↦ ?_
        have ht0 : ∀ j, t i j 0 ≤ 0 := hpart.isCausalDelay i 0 (hzero i)
        rw [Nat.add_zero, asyncBlockIter_succ_of_mem (hzero i) ht0]
        have hz0 : (fun j ↦ asyncBlockIter T K t x₀ (t i j 0) j) = x₀ := by
          ext j
          rw [Nat.eq_zero_of_le_zero (ht0 j), asyncBlockIter_zero]
        rw [hz0]
        exact (dist_le_pi_dist _ _ i).trans (hT.dist_le x₀)
      | succ d ih =>
        have hsub : 1 + (d + 1) = (1 + d) + 1 := by omega
        rw [hsub]
        refine (dist_pi_le_iff (mul_nonneg hρ₀.le dist_nonneg)).mpr fun i ↦ ?_
        classical
        by_cases hmem : 1 + d ∈ K i
        · rw [asyncBlockIter_succ_of_mem hmem (hpart.isCausalDelay i (1 + d) hmem)]
          have hdel : dist (fun j ↦ asyncBlockIter T K t x₀ (t i j (1 + d)) j) xStar ≤
              dist x₀ xStar :=
            (dist_pi_le_iff dist_nonneg).mpr fun j ↦
              (dist_le_pi_dist _ _ j).trans (hinit_all _)
          calc
            dist (T (fun j ↦ asyncBlockIter T K t x₀ (t i j (1 + d)) j) i) (xStar i)
                ≤ dist (T (fun j ↦ asyncBlockIter T K t x₀ (t i j (1 + d)) j)) xStar :=
              dist_le_pi_dist _ _ i
            _ ≤ ρ * dist (fun j ↦ asyncBlockIter T K t x₀ (t i j (1 + d)) j) xStar := hT.dist_le _
            _ ≤ ρ * dist x₀ xStar := mul_le_mul_of_nonneg_left hdel hρ₀.le
        · rw [asyncBlockIter_succ_of_notMem hmem]
          exact (dist_le_pi_dist _ _ i).trans (ih (by omega))
    have hepoch1 : ∀ q : ℕ, ∀ m ≥ 1 + q * (B + D + 1),
        dist (asyncBlockIter T K t x₀ m) xStar ≤ ρ ^ (q + 1) * dist x₀ xStar := by
      intro q
      induction q with
      | zero =>
        intro m hm
        have hm1 : 1 ≤ m := by omega
        simpa only [Nat.zero_add, pow_one] using hstep1 m hm1
      | succ q ih =>
        intro m hm
        have hpow_succ : ρ ^ (q + 1 + 1) * dist x₀ xStar = ρ * (ρ ^ (q + 1) * dist x₀ xStar) := by
          rw [pow_succ', mul_assoc]
        rw [hpow_succ]
        have hm' : (1 + q * (B + D + 1)) + (B + D + 1) ≤ m := by
          rw [Nat.succ_mul] at hm
          omega
        exact dist_asyncBlockIter_epoch_step hpart hT hρ₀.le
          (mul_nonneg (pow_nonneg hρ₀.le (q + 1)) dist_nonneg) ih m hm'
    let L : ℕ := B + D + 1
    let q : ℕ := k / L
    have hk_ge : 1 + q * (B + D + 1) ≤ k + 1 := by
      have hmul : q * L ≤ k := Nat.div_mul_le_self k L
      dsimp only [L] at hmul
      omega
    have hdist_q : dist (asyncBlockIter T K t x₀ (k + 1)) xStar ≤ ρ ^ (q + 1) * dist x₀ xStar :=
      hepoch1 q (k + 1) hk_ge
    have hk_lt : k < (q + 1) * L := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ k (by positivity : 0 < L)
    have hk_le : k + 1 ≤ (q + 1) * L := hk_lt
    have hL_pos : (0 : ℝ) < (B : ℝ) + (D : ℝ) + 1 := by positivity
    have hexp_le : ((k + 1 : ℕ) : ℝ) / ((B : ℝ) + (D : ℝ) + 1) ≤ ((q + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hL_pos]
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ (((q + 1) * L : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
      simpa only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
    have hrpow : ρ ^ (q + 1) ≤ ρ ^ (((k + 1 : ℕ) : ℝ) / ((B : ℝ) + (D : ℝ) + 1)) := by
      rw [← Real.rpow_natCast ρ (q + 1)]
      exact Real.rpow_le_rpow_of_exponent_ge hρ₀ hρ₁.le hexp_le
    exact hdist_q.trans (mul_le_mul_of_nonneg_right hrpow dist_nonneg)

end Convergence

/-! ### Growing-delay witness and hypothesis-sharpness counterexamples on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive growing-delay witness on `Fin 2 → ℝ`: the swapped contraction
`T x i = (1 / 2) * x (Fin.rev i)` under schedule `K _ = Set.univ` and `t _ _ k = k / 2` has causal
delays, is totally asynchronous, fails `(B, D)`-partial asynchrony for every `B, D : ℕ` due to
unboundedly growing delays `k - k / 2`, is uniformly `(1 / 2)`-block contractive with unique fixed
point `0`, and converges asynchronously to `0` from every initial point `x₀ : Fin 2 → ℝ`. -/
theorem exists_totallyAsynchronous_growing_delay_witness_fin_two :
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ (1 / 2 : ℝ) * x (Fin.rev i)
    let K : Fin 2 → Set ℕ := fun _ ↦ Set.univ
    let t : Fin 2 → Fin 2 → ℕ → ℕ := fun _ _ k ↦ k / 2
    IsCausalDelay K t ∧
      IsTotallyAsynchronous K t ∧
      (∀ B D : ℕ, ¬ IsPartiallyAsynchronous K t B D) ∧
      IsBlockContractive (1 / 2) T ∧
      IsBlockPseudoContractiveAt (1 / 2) T 0 ∧
      ∀ x₀ : Fin 2 → ℝ, Tendsto (asyncBlockIter T K t x₀) atTop (𝓝 0) := by
  intro T K t
  have hcausal : IsCausalDelay K t := fun _ k _ _ ↦ Nat.div_le_self k 2
  have htotal : IsTotallyAsynchronous K t := by
    refine IsTotallyAsynchronous.of_tendsto_atTop (fun _ ↦ Set.infinite_univ) fun _ _ ↦ ?_
    rw [tendsto_atTop]
    intro M
    filter_upwards [eventually_ge_atTop (2 * M)] with k hk
    dsimp only [t]
    omega
  have hnot_part : ∀ B D : ℕ, ¬ IsPartiallyAsynchronous K t B D := by
    intro B D hpart
    have hd := (hpart.2 0 (2 * D + 2) (Set.mem_univ _) 0).1
    dsimp only [t] at hd
    omega
  have hcontr : IsBlockContractive (1 / 2) T := by
    intro x y
    refine (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr fun i ↦ ?_
    dsimp only [T]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y (Fin.rev i)) (by norm_num)
  have hfix : Function.IsFixedPt T 0 := by
    ext i
    simp [T]
  have hpseudo : IsBlockPseudoContractiveAt (1 / 2) T 0 :=
    hcontr.isBlockPseudoContractiveAt hfix
  refine ⟨hcausal, htotal, hnot_part, hcontr, hpseudo, fun x₀ ↦ ?_⟩
  exact tendsto_asyncBlockIter_of_isTotallyAsynchronous hcausal htotal hpseudo
    (by norm_num) (by norm_num) x₀

/-- Sharpness of infinite coordinate activations (`∀ i, (K i).Infinite`): on `Fin 2 → ℝ`, for the
`(1 / 2)`-block contraction `T x i = (1 / 2) * x i` with zero delays `t i j k = k` (`t i j → +∞`),
if coordinate `1` never activates (`K 1 = ∅`), then starting from `x₀ = (1, 1)` coordinate `1`
remains fixed at `1` and the asynchronous iterates fail to converge to `0`. -/
theorem not_tendsto_asyncBlockIter_frozen_coord_fin_two :
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ (1 / 2 : ℝ) * x i
    let K : Fin 2 → Set ℕ := fun i ↦ if i = 0 then Set.univ else ∅
    let t : Fin 2 → Fin 2 → ℕ → ℕ := fun _ _ k ↦ k
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    IsCausalDelay K t ∧
      (∀ i j, Tendsto (t i j) atTop atTop) ∧
      IsBlockContractive (1 / 2) T ∧
      IsBlockPseudoContractiveAt (1 / 2) T 0 ∧
      ¬ (K 1).Infinite ∧
      (∀ k : ℕ, asyncBlockIter T K t x₀ k 1 = 1) ∧
      ¬ Tendsto (asyncBlockIter T K t x₀) atTop (𝓝 0) := by
  intro T K t x₀
  have hcausal : IsCausalDelay K t := fun _ _ _ _ ↦ le_rfl
  have htend : ∀ i j, Tendsto (t i j) atTop atTop := fun _ _ ↦ tendsto_id
  have hcontr : IsBlockContractive (1 / 2) T := by
    intro x y
    refine (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr fun i ↦ ?_
    dsimp only [T]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (by norm_num)
  have hpseudo : IsBlockPseudoContractiveAt (1 / 2) T 0 :=
    hcontr.isBlockPseudoContractiveAt (by ext i; simp [T])
  have hK1 : K 1 = ∅ := by simp [K]
  have hnot_inf : ¬ (K 1).Infinite := by simp [hK1]
  have hcoord1 : ∀ k : ℕ, asyncBlockIter T K t x₀ k 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_not : k ∉ K 1 := by simp [hK1]
      rw [asyncBlockIter_succ_of_notMem hk_not, ih]
  refine ⟨hcausal, htend, hcontr, hpseudo, hnot_inf, hcoord1, fun hconv ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  have hge : (1 : ℝ) ≤ dist (asyncBlockIter T K t x₀ N) 0 := by
    have h1 := dist_le_pi_dist (asyncBlockIter T K t x₀ N) 0 1
    simpa [hcoord1 N, Real.dist_eq] using h1
  linarith

/-- Sharpness of the strict contraction bound `ρ < 1`: on `Fin 2 → ℝ`, `T x = -x` is uniformly
`1`-block contractive with unique fixed point `0`, and `(K, t) = (univ, id)` is `(0, 0)`-partially
asynchronous, yet starting from `x₀ = (1, 1)` every iterate stays at `d_∞`-distance `1` from `0`
and fails to converge to `0`. -/
theorem not_tendsto_asyncBlockIter_neg_id_fin_two :
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ -x
    let K : Fin 2 → Set ℕ := fun _ ↦ Set.univ
    let t : Fin 2 → Fin 2 → ℕ → ℕ := fun _ _ k ↦ k
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    IsPartiallyAsynchronous K t 0 0 ∧
      IsBlockContractive 1 T ∧
      IsBlockPseudoContractiveAt 1 T 0 ∧
      (∀ y : Fin 2 → ℝ, Function.IsFixedPt T y → y = 0) ∧
      (∀ k : ℕ, dist (asyncBlockIter T K t x₀ k) 0 = 1) ∧
      ¬ Tendsto (asyncBlockIter T K t x₀) atTop (𝓝 0) := by
  intro T K t x₀
  have hpart : IsPartiallyAsynchronous K t 0 0 :=
    isPartiallyAsynchronous_zero_zero_iff.mpr ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ rfl⟩
  have hcontr : IsBlockContractive 1 T := by
    intro x y
    rw [one_mul]
    refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
    simpa only [T, Pi.neg_apply, dist_neg_neg] using dist_le_pi_dist x y i
  have hpseudo : IsBlockPseudoContractiveAt 1 T 0 :=
    hcontr.isBlockPseudoContractiveAt (by simp [Function.IsFixedPt, T])
  have huniq : ∀ y : Fin 2 → ℝ, Function.IsFixedPt T y → y = 0 := by
    intro y hy
    ext i
    have hi : -y i = y i := congr_fun hy.eq i
    simp only [Pi.zero_apply]
    linarith
  have hdist : ∀ k : ℕ, dist (asyncBlockIter T K t x₀ k) 0 = 1 := by
    intro k
    rw [asyncBlockIter_univ_same]
    induction k with
    | zero =>
      simp [x₀, Pi.zero_def]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hneg : dist (T (T^[k] x₀)) 0 = dist (T^[k] x₀) 0 := by
        simpa only [T, neg_zero] using dist_neg_neg (T^[k] x₀) (0 : Fin 2 → ℝ)
      rw [hneg, ih]
  refine ⟨hpart, hcontr, hpseudo, huniq, hdist, fun hconv ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [hdist N] at hlt
  linarith

end Witnesses

end PaperLib.Optimization
