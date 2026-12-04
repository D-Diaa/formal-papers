module

public import PaperLib.Analysis.DyadicTurbulence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Unforced Galerkin Trajectories and Subsequential Leray–Hopf Limits

This module constructs global-in-time finite-dimensional Galerkin approximations on $[0, \infty)$
for the unforced viscous Desnyansky–Novikov dyadic shell system and extracts a single global
nonnegative Leray–Hopf trajectory across all finite horizons $[0, T]$ ($T \ge 0$):

1. **Unforced $N$-mode Galerkin vector field and shell extension**: coordinate vector field
   `DyadicModel.unforcedGalerkinField`, shell zero-extension `DyadicModel.unforcedGalerkinShell`,
   and global differentiable trajectories `DyadicModel.IsUnforcedGalerkinTrajectory` on
   $[0, \infty)$.
2. **A priori conservation, positivity, and $H^1$ time-slice selection**: exact kinetic-energy and
   enstrophy-dissipation balance `DyadicModel.IsUnforcedGalerkinTrajectory.energy_identity`,
   integrating-factor nonnegativity `DyadicModel.IsUnforcedGalerkinTrajectory.nonneg`, good
   low-$H^1$ time selection `DyadicModel.IsUnforcedGalerkinTrajectory.exists_good_h1_time`, and
   global ODE existence `DyadicModel.exists_unforcedGalerkinTrajectory` via radial energy cutoff.
3. **Global subsequential Leray–Hopf extraction**: countable-horizon Arzelà–Ascoli compactness
   `DyadicModel.exists_global_unforced_lerayHopf_subseq` yielding a single trajectory $u$ that is a
   Leray–Hopf solution on $[0, T]$ for every $T \ge 0$ and is the pointwise limit of a subsequence
   of Galerkin approximations at every $(k, t) \in \mathbb{N} \times [0, \infty)$.

## Main declarations

* `DyadicModel.unforcedGalerkinField`, `DyadicModel.unforcedGalerkinShell`
* `DyadicModel.IsUnforcedGalerkinTrajectory`
* `DyadicModel.IsUnforcedGalerkinTrajectory.energy_identity`
* `DyadicModel.IsUnforcedGalerkinTrajectory.nonneg`
* `DyadicModel.IsUnforcedGalerkinTrajectory.exists_good_h1_time`
* `DyadicModel.exists_unforcedGalerkinTrajectory`
* `DyadicModel.exists_global_unforced_lerayHopf_subseq`
-/

public section

namespace DyadicModel

open MeasureTheory Set Filter Topology
open scoped NNReal

/-! ### Unforced $N$-mode Galerkin vector field and shell extension -/

/-- Coordinate $i \in \mathrm{Fin}\,N$ (representing shell $i + 1 \in \{1, \dots, N\}$) of the
unforced $N$-mode Galerkin vector field for the viscous dyadic system with boundary conditions
$v_0 = v_{N+1} = 0$. -/
@[expose]
noncomputable def unforcedGalerkinField (lam beta : ℝ) (N : ℕ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦
    let vPrev : ℝ := if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0;
    let vNext : ℝ := if h : i.1 + 1 < N then v ⟨i.1 + 1, h⟩ else 0;
    -(lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v i) +
      lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) * vPrev ^ 2 -
      lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * v i * vNext

/-- Unfolding formula for `unforcedGalerkinField`. -/
theorem unforcedGalerkinField_def {lam beta : ℝ} {N : ℕ} {v : Fin N → ℝ} {i : Fin N} :
    unforcedGalerkinField lam beta N v i =
      -(lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v i) +
        lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
          (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
        lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * v i *
          (if h : i.1 + 1 < N then v ⟨i.1 + 1, h⟩ else 0) :=
  rfl

/-- Zero-extension of an $N$-mode trajectory $v : \mathbb{R} \to (\mathrm{Fin}\,N \to \mathbb{R})$
to all shells $k \in \mathbb{N}$ by setting shell $0$ and shells $> N$ to $0$. -/
@[expose]
def unforcedGalerkinShell (N : ℕ) (v : ℝ → Fin N → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | n + 1 => if h : n < N then v t ⟨n, h⟩ else 0

/-- Shell $0$ of `unforcedGalerkinShell` vanishes identically. -/
@[simp]
theorem unforcedGalerkinShell_zero (N : ℕ) (v : ℝ → Fin N → ℝ) (t : ℝ) :
    unforcedGalerkinShell N v 0 t = 0 :=
  rfl

/-- Shell $n + 1$ with $n < N$ of `unforcedGalerkinShell` agrees with coordinate $n$. -/
theorem unforcedGalerkinShell_succ_of_lt {N : ℕ} {v : ℝ → Fin N → ℝ} {n : ℕ}
    (hn : n < N) (t : ℝ) :
    unforcedGalerkinShell N v (n + 1) t = v t ⟨n, hn⟩ := by
  simp [unforcedGalerkinShell, hn]

/-- Shell $n + 1$ with $N \le n$ of `unforcedGalerkinShell` vanishes identically. -/
theorem unforcedGalerkinShell_succ_of_ge {N : ℕ} {v : ℝ → Fin N → ℝ} {n : ℕ}
    (hn : N ≤ n) (t : ℝ) :
    unforcedGalerkinShell N v (n + 1) t = 0 := by
  simp [unforcedGalerkinShell, not_lt.2 hn]

private lemma unforcedGalerkinField_eq_dyadicRhs (lam beta : ℝ) (N : ℕ) (v : ℝ → Fin N → ℝ)
    (i : Fin N) (t : ℝ) :
    unforcedGalerkinField lam beta N (v t) i =
      dyadicRhs lam beta (fun _ _ ↦ 0) (unforcedGalerkinShell N v) i.1 t := by
  rcases i with ⟨m, hm⟩
  rw [unforcedGalerkinField_def, dyadicRhs_def]
  have h1 : unforcedGalerkinShell N v (m + 1) t = v t ⟨m, hm⟩ :=
    unforcedGalerkinShell_succ_of_lt hm t
  have h0 : unforcedGalerkinShell N v m t = if h : 0 < m then v t ⟨m - 1, by omega⟩ else 0 := by
    cases m with
    | zero => simp [unforcedGalerkinShell_zero]
    | succ r => simp [unforcedGalerkinShell_succ_of_lt (show r < N by omega)]
  have h2 : unforcedGalerkinShell N v (m + 2) t =
      if h : m + 1 < N then v t ⟨m + 1, h⟩ else 0 := by
    by_cases h : m + 1 < N
    · simp [unforcedGalerkinShell_succ_of_lt h, h]
    · simp [unforcedGalerkinShell_succ_of_ge (not_lt.1 h), h]
  rw [h0, h1, h2]
  ring

/-- A global classical trajectory $v : \mathbb{R} \to (\mathrm{Fin}\,N \to \mathbb{R})$ of the
unforced $N$-mode Galerkin ODE on $[0, \infty)$ with initial condition $v_i(0) = a_{i+1}$. -/
@[expose]
def IsUnforcedGalerkinTrajectory (lam beta : ℝ) (N : ℕ) (a : ℕ → ℝ)
    (v : ℝ → Fin N → ℝ) : Prop :=
  Continuous v ∧
    (∀ i : Fin N, v 0 i = a (i.1 + 1)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
      HasDerivAt (fun s ↦ v s i) (unforcedGalerkinField lam beta N (v t) i) t)

/-- Unfolding characterization of `IsUnforcedGalerkinTrajectory`. -/
theorem isUnforcedGalerkinTrajectory_def {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} :
    IsUnforcedGalerkinTrajectory lam beta N a v ↔
      Continuous v ∧
        (∀ i : Fin N, v 0 i = a (i.1 + 1)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
          HasDerivAt (fun s ↦ v s i) (unforcedGalerkinField lam beta N (v t) i) t) :=
  Iff.rfl

/-- Equivalence characterization of `IsUnforcedGalerkinTrajectory`. -/
@[simp]
theorem isUnforcedGalerkinTrajectory_iff {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} :
    IsUnforcedGalerkinTrajectory lam beta N a v ↔
      Continuous v ∧
        (∀ i : Fin N, v 0 i = a (i.1 + 1)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
          HasDerivAt (fun s ↦ v s i) (unforcedGalerkinField lam beta N (v t) i) t) :=
  Iff.rfl

/-- Every coordinate of an `IsUnforcedGalerkinTrajectory` is continuous on $\mathbb{R}$. -/
theorem IsUnforcedGalerkinTrajectory.continuous_coord {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} (hv : IsUnforcedGalerkinTrajectory lam beta N a v) (i : Fin N) :
    Continuous (fun t ↦ v t i) :=
  (continuous_apply (A := fun _ : Fin N ↦ ℝ) i).comp hv.1

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun t ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    have h1 : Continuous (g j) := hg j (Finset.mem_insert_self j s)
    have h2 : Continuous (fun t ↦ ∑ i ∈ s, g i t) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun t ↦ by simp [Finset.sum_insert hj]

private lemma continuous_const_mul_sq {f : ℝ → ℝ} (c : ℝ) (hf : Continuous f) :
    Continuous (fun s ↦ c * f s ^ 2) :=
  continuous_const.mul (hf.pow 2)

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {g : ι → α → ℝ} {a : ι → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have h1 := hg j (Finset.mem_insert_self j s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x ↦ (Finset.sum_insert hj).symm

private lemma hasDerivAt_sq {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * d) t := by
  have hmul : HasDerivAt (fun s ↦ f s * f s) (d * f t + f t * d) t :=
    (hf.mul hf).congr_of_eventuallyEq (.of_forall fun s ↦ rfl)
  have heq : d * f t + f t * d = 2 * f t * d := by ring
  rw [heq] at hmul
  exact hmul.congr_of_eventuallyEq (.of_forall fun s ↦ sq (f s))

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {d : ι → ℝ}
    {t : ℝ} (hg : ∀ i ∈ s, HasDerivAt (g i) (d i) t) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, g i r) (∑ i ∈ s, d i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert j s hj ih =>
    have h1 : HasDerivAt (g j) (d j) t := hg j (Finset.mem_insert_self j s)
    have h2 : HasDerivAt (fun r ↦ ∑ i ∈ s, g i r) (∑ i ∈ s, d i) t :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj]
    exact (h1.add h2).congr_of_eventuallyEq (.of_forall fun r ↦ by simp [Finset.sum_insert hj])

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ τ in a..b, ∑ i ∈ s, g i τ) = ∑ i ∈ s, ∫ τ in a..b, g i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h1 : IntervalIntegrable (g j) volume a b := hg j (Finset.mem_insert_self j s)
    have h2_each : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have h2 : IntervalIntegrable (fun τ ↦ ∑ i ∈ s, g i τ) volume a b := by
      clear hg j hj ih h1
      induction s using Finset.induction_on with
      | empty => simp
      | insert l u hl ihu =>
        have hl1 := h2_each l (Finset.mem_insert_self l u)
        have hu1 := ihu fun i hi ↦ h2_each i (Finset.mem_insert_of_mem hi)
        exact (hl1.add hu1).congr fun τ _ ↦ by simp [Finset.sum_insert hl]
    have hcongr : (∫ τ in a..b, ∑ i ∈ insert j s, g i τ) =
        ∫ τ in a..b, (g j τ + ∑ i ∈ s, g i τ) :=
      intervalIntegral.integral_congr fun τ _ ↦ Finset.sum_insert hj
    rw [hcongr, intervalIntegral.integral_add h1 h2, ih h2_each, Finset.sum_insert hj]

private lemma continuous_unforcedGalerkinField (lam beta : ℝ) (N : ℕ) :
    Continuous (unforcedGalerkinField lam beta N) := by
  refine continuous_pi fun i ↦ ?_
  have hprev : Continuous (fun v : Fin N → ℝ ↦
      if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) := by
    by_cases h : 0 < i.1
    · simpa [h] using continuous_apply (A := fun _ : Fin N ↦ ℝ) ⟨i.1 - 1, by omega⟩
    · simpa [h] using continuous_const
  have hnext : Continuous (fun v : Fin N → ℝ ↦
      if h : i.1 + 1 < N then v ⟨i.1 + 1, h⟩ else 0) := by
    by_cases h : i.1 + 1 < N
    · simpa [h] using continuous_apply (A := fun _ : Fin N ↦ ℝ) ⟨i.1 + 1, h⟩
    · simpa [h] using continuous_const
  have hc : Continuous (fun v : Fin N → ℝ ↦
      -(lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v i) +
        lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
          (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
        lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * v i *
          (if h : i.1 + 1 < N then v ⟨i.1 + 1, h⟩ else 0)) :=
    (((continuous_const.mul (continuous_apply (A := fun _ : Fin N ↦ ℝ) i)).neg).add
      (continuous_const.mul (hprev.pow 2))).sub
      ((continuous_const.mul (continuous_apply (A := fun _ : Fin N ↦ ℝ) i)).mul hnext)
  exact hc.congr fun v ↦ (unforcedGalerkinField_def).symm

/-- Integral formulation of an `IsUnforcedGalerkinTrajectory` on $[0, \infty)$. -/
theorem IsUnforcedGalerkinTrajectory.integral_eq {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} (hv : IsUnforcedGalerkinTrajectory lam beta N a v)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    v t i = a (i.1 + 1) + ∫ τ in (0 : ℝ)..t, unforcedGalerkinField lam beta N (v τ) i := by
  have hcont_rhs : Continuous (fun τ ↦ unforcedGalerkinField lam beta N (v τ) i) :=
    ((continuous_apply (A := fun _ : Fin N ↦ ℝ) i).comp
      (continuous_unforcedGalerkinField lam beta N)).comp hv.1
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hv.continuous_coord i).continuousOn
    (fun s hs ↦ hv.2.2 s (le_of_lt hs.1) i)
    (hcont_rhs.intervalIntegrable 0 t)
  rw [hv.2.1 i] at hsub
  linarith

/-! ### Telescoping cubic cancellation, energy identity, and positivity -/

private lemma sum_range_telescope_neg (g : ℕ → ℝ) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, ((if 0 < k then g (k - 1) else 0) - g k) =
      if m = 0 then 0 else -g (m - 1)
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
      rw [Finset.sum_range_succ, sum_range_telescope_neg g (r + 1)]
      have hr : r + 2 - 1 = r + 1 := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr, Nat.zero_lt_succ]
      ring

private lemma galerkin_cubic_sum_eq_zero (lam beta : ℝ) (N : ℕ) (w : Fin N → ℝ) :
    ∑ i : Fin N, w i *
      (lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
        (if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
      lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * w i *
        (if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0)) = 0 := by
  let g : ℕ → ℝ := fun k ↦
    if hk : k < N then
      if hk1 : k + 1 < N then
        lam ^ (beta * ((k + 2 : ℕ) : ℝ)) * w ⟨k, hk⟩ ^ 2 * w ⟨k + 1, hk1⟩
      else 0
    else 0
  have hterm : ∀ i : Fin N,
      w i * (lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
          (if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
        lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * w i *
          (if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0)) =
      (if 0 < i.1 then g (i.1 - 1) else 0) - g i.1 := fun ⟨k, hk⟩ ↦ by
    have hg2 : g k = lam ^ (beta * ((k + 2 : ℕ) : ℝ)) * w ⟨k, hk⟩ ^ 2 *
        (if h : k + 1 < N then w ⟨k + 1, h⟩ else 0) := by
      dsimp only [g]
      simp only [hk, ↓reduceDIte]
      by_cases h1 : k + 1 < N <;> simp [h1]
    cases k with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_sub, hg2]
      ring
    | succ m =>
      have hm : m < N := by omega
      have hg1 : g m = lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * w ⟨m, hm⟩ ^ 2 * w ⟨m + 1, hk⟩ := by
        dsimp only [g]
        simp only [hm, hk, ↓reduceDIte]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel, hg1, hg2]
      ring
  calc ∑ i : Fin N, _
      = ∑ i : Fin N, ((if 0 < i.1 then g (i.1 - 1) else 0) - g i.1) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ k ∈ Finset.range N, ((if 0 < k then g (k - 1) else 0) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (if 0 < k then g (k - 1) else 0) - g k) N
    _ = 0 := by
        rw [sum_range_telescope_neg g N]
        cases N with
        | zero => simp
        | succ r => simp [g]

private lemma galerkin_inner_field_eq (lam beta : ℝ) (N : ℕ) (w : Fin N → ℝ) :
    ∑ i : Fin N, 2 * w i * unforcedGalerkinField lam beta N w i =
      -(2 * ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * w i ^ 2) := by
  have hsplit : ∀ i : Fin N,
      2 * w i * unforcedGalerkinField lam beta N w i =
        -(2 * (lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * w i ^ 2)) +
        2 * (w i * (lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
          (if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
          lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * w i *
            (if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0))) := fun i ↦ by
    rw [unforcedGalerkinField_def]
    ring
  calc ∑ i : Fin N, 2 * w i * unforcedGalerkinField lam beta N w i
      = (∑ i : Fin N, -(2 * (lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * w i ^ 2))) +
          2 * ∑ i : Fin N, w i * (lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
            (if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
            lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * w i *
              (if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0)) := by
        rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = -(2 * ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * w i ^ 2) := by
        rw [galerkin_cubic_sum_eq_zero, mul_zero, add_zero, Finset.sum_neg_distrib,
          ← Finset.mul_sum]

/-- Exact kinetic-energy and enstrophy-dissipation balance for an unforced $N$-mode Galerkin
trajectory on $[0, \infty)$. -/
theorem IsUnforcedGalerkinTrajectory.energy_identity {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} (hv : IsUnforcedGalerkinTrajectory lam beta N a v) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : Fin N, v t i ^ 2) +
      2 * ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, v τ i ^ 2) =
      ∑ i : Fin N, a (i.1 + 1) ^ 2 := by
  let E : ℝ → ℝ := fun s ↦ ∑ i : Fin N, v s i ^ 2
  let D : ℝ → ℝ := fun s ↦ -(2 * ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v s i ^ 2)
  have hE_cont : Continuous E :=
    continuous_sum_finset Finset.univ fun i _ ↦ continuous_const_mul_sq 1 (hv.continuous_coord i)
      |>.congr fun s ↦ one_mul _
  have hD_cont : Continuous D :=
    (continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦
      continuous_const_mul_sq _ (hv.continuous_coord i))).neg
  have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E (D s) s := fun s hs ↦ by
    have hsum : HasDerivAt E
        (∑ i ∈ (Finset.univ : Finset (Fin N)),
          2 * v s i * unforcedGalerkinField lam beta N (v s) i) s :=
      hasDerivAt_sum_finset Finset.univ fun i _ ↦
        hasDerivAt_sq (hv.2.2 s (le_of_lt hs.1) i)
    simpa [D, galerkin_inner_field_eq lam beta N (v s)] using hsum
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    hE_cont.continuousOn hE_deriv (hD_cont.intervalIntegrable 0 t)
  have hE0 : E 0 = ∑ i : Fin N, a (i.1 + 1) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hv.2.1 i]
  have hint_D : ∫ τ in (0 : ℝ)..t, D τ =
      -(2 * ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, v τ i ^ 2)) := by
    dsimp only [D]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      integral_sum_finset Finset.univ
        (fun i τ ↦ lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v τ i ^ 2)
        (fun i _ ↦ (continuous_const_mul_sq _ (hv.continuous_coord i)).intervalIntegrable 0 t)]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  rw [hE0, hint_D] at hint
  dsimp only [E] at hint
  linarith

/-- Uniform $\ell^2$ kinetic-energy bound for an unforced $N$-mode Galerkin trajectory. -/
theorem IsUnforcedGalerkinTrajectory.sum_sq_le {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} (hv : IsUnforcedGalerkinTrajectory lam beta N a v)
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin N, v t i ^ 2 ≤ ∑ i : Fin N, a (i.1 + 1) ^ 2 := by
  have hid := hv.energy_identity ht
  have hdiss : 0 ≤ ∑ i : Fin N,
      lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, v τ i ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hlam _)
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
  linarith

/-- Forward nonnegativity of all coordinates of an unforced $N$-mode Galerkin trajectory on
$[0, \infty)$ whenever $\lambda \ge 0$ and $a_{n+1} \ge 0$. -/
theorem IsUnforcedGalerkinTrajectory.nonneg {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} (hv : IsUnforcedGalerkinTrajectory lam beta N a v)
    (hlam : 0 ≤ lam) (ha : ∀ n : ℕ, 0 ≤ a (n + 1)) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    0 ≤ v t i := by
  let q : ℝ → ℝ := fun s ↦
    lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) +
      lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * (if h : i.1 + 1 < N then v s ⟨i.1 + 1, h⟩ else 0)
  have hq_cont : Continuous q := by
    have hnext : Continuous (fun s : ℝ ↦
        if h : i.1 + 1 < N then v s ⟨i.1 + 1, h⟩ else 0) := by
      by_cases h : i.1 + 1 < N
      · simpa [h] using hv.continuous_coord ⟨i.1 + 1, h⟩
      · simpa [h] using continuous_const
    exact continuous_const.add (continuous_const.mul hnext)
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
    (hv.continuous_coord i).continuousOn hq_cont.continuousOn (hq_cont.intervalIntegrable 0 t)
    (fun s hs ↦ hv.2.2 s (le_of_lt hs.1) i) (fun s _ ↦ by
      have heq : unforcedGalerkinField lam beta N (v s) i + q s * v s i =
          lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
            (if h : 0 < i.1 then v s ⟨i.1 - 1, by omega⟩ else 0) ^ 2 := by
        dsimp only [q]
        rw [unforcedGalerkinField_def]
        ring
      rw [heq]
      exact mul_nonneg (Real.rpow_nonneg hlam _) (sq_nonneg _))
  rw [hv.2.1 i] at hcomp
  exact le_trans (mul_nonneg (ha i.1) (le_of_lt (Real.exp_pos _))) hcomp

/-- Low-enstrophy time-slice selection: on every positive window $(0, \tau / 2)$ ($\tau > 0$),
there exists $t_0 \in (0, \tau / 2)$ at which the $N$-mode Galerkin enstrophy is bounded by
$2 (\sum_{n=0}^\infty a_{n+1}^2) / \tau$, uniformly in $N$. -/
theorem IsUnforcedGalerkinTrajectory.exists_good_h1_time {lam beta : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} (hv : IsUnforcedGalerkinTrajectory lam beta N a v)
    (hlam : 0 ≤ lam) (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ t₀ ∈ Set.Ioo 0 (τ / 2),
      ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v t₀ i ^ 2 ≤
        2 * (∑' n : ℕ, a (n + 1) ^ 2) / τ := by
  set H : ℝ → ℝ := fun s ↦ ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v s i ^ 2
  have hH_cont : Continuous H :=
    continuous_sum_finset Finset.univ fun i _ ↦
      continuous_const_mul_sq _ (hv.continuous_coord i)
  have hH_nn : ∀ s : ℝ, 0 ≤ H s := fun s ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hlam _) (sq_nonneg _)
  set a₁ : ℝ := τ / 8
  set b₁ : ℝ := 3 * τ / 8
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith
  have hab₁ : a₁ ≤ b₁ := by dsimp only [a₁, b₁]; linarith
  have hb₁_lt : b₁ < τ / 2 := by dsimp only [b₁]; linarith
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab₁) hH_cont.continuousOn
  refine ⟨t₀, ⟨lt_of_lt_of_le ha₁_pos ht₀_mem.1, lt_of_le_of_lt ht₀_mem.2 hb₁_lt⟩, ?_⟩
  have hid := hv.energy_identity (le_trans (le_of_lt ha₁_pos) hab₁)
  have hsum_int : ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * (∫ s in (0 : ℝ)..b₁, v s i ^ 2) =
      ∫ s in (0 : ℝ)..b₁, H s := by
    dsimp only [H]
    rw [integral_sum_finset Finset.univ
      (fun i s ↦ lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v s i ^ 2)
      (fun i _ ↦ (continuous_const_mul_sq _ (hv.continuous_coord i)).intervalIntegrable 0 b₁)]
    exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  have ha_le : ∑ i : Fin N, a (i.1 + 1) ^ 2 ≤ ∑' n : ℕ, a (n + 1) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ a (n + 1) ^ 2) N]
    exact ha_l2.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hv_nn : 0 ≤ ∑ i : Fin N, v b₁ i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hint_0_b1 : 2 * (∫ s in (0 : ℝ)..b₁, H s) ≤ ∑' n : ℕ, a (n + 1) ^ 2 := by
    rw [← hsum_int]; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hH_cont.intervalIntegrable (μ := volume) 0 a₁)
    (hH_cont.intervalIntegrable (μ := volume) a₁ b₁)
  have hint_0_a1 : 0 ≤ ∫ s in (0 : ℝ)..a₁, H s :=
    intervalIntegral.integral_nonneg (le_of_lt ha₁_pos) fun s _ ↦ hH_nn s
  have hmin_int : (b₁ - a₁) * H t₀ ≤ ∫ s in a₁..b₁, H s := by
    have hconst : (∫ _ in a₁..b₁, H t₀ ∂volume) = (b₁ - a₁) * H t₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab₁ intervalIntegrable_const
      (hH_cont.intervalIntegrable a₁ b₁) fun s hs ↦ ht₀_min hs
  have hlen : b₁ - a₁ = τ / 4 := by dsimp only [a₁, b₁]; ring
  rw [hlen] at hmin_int
  have hmul : H t₀ * τ ≤ 2 * (∑' n : ℕ, a (n + 1) ^ 2) := by linarith
  change H t₀ ≤ _
  exact (le_div_iff₀ hτ).2 hmul

/-! ### Global ODE existence via radial energy cutoff -/

private noncomputable def clampSymm (R x : ℝ) : ℝ :=
  max (-R) (min R x)

private lemma abs_clampSymm_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |clampSymm R x| ≤ R := by
  dsimp only [clampSymm]
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampSymm_eq_of_abs_le {R x : ℝ} (hx : |x| ≤ R) :
    clampSymm R x = x := by
  rcases abs_le.1 hx with ⟨h1, h2⟩
  simp [clampSymm, min_eq_right h2, max_eq_right h1]

private lemma abs_clampSymm_eq_of_lt {R x : ℝ} (hR : 0 ≤ R) (hx : R < |x|) :
    |clampSymm R x| = R := by
  dsimp only [clampSymm]
  rcases lt_abs.1 hx with hpos | hneg
  · rw [min_eq_left (le_of_lt hpos), max_eq_right (by linarith), abs_of_nonneg hR]
  · have hxle : x ≤ -R := by linarith
    rw [min_eq_right (by linarith), max_eq_left hxle, abs_neg, abs_of_nonneg hR]

private lemma lipschitzWith_clampSymm (R : ℝ) : LipschitzWith 1 (clampSymm R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [clampSymm, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases min_cases R x with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases min_cases R y with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases max_cases (-R) (min R x) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases max_cases (-R) (min R y) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact abs_le.2 ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
      by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩

private lemma lipschitzWith_proj {N : ℕ} (j : Fin N) :
    LipschitzWith 1 (fun w : Fin N → ℝ ↦ w j) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [NNReal.coe_one, one_mul] using dist_le_pi_dist x y j

private lemma lipschitzWith_const_mul_real {X : Type*} [PseudoMetricSpace X] (c : ℝ≥0)
    {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith (c * K) (fun x ↦ (c : ℝ) * f x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_mul]
  have hc : |(c : ℝ)| = (c : ℝ) := abs_of_nonneg (NNReal.coe_nonneg c)
  rw [← mul_sub, abs_mul, hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x y) c.2

private lemma lipschitzWith_sum_finset {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {K : ι → ℝ≥0} (hf : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
    simpa [Pi.add_apply, Finset.sum_insert hj] using hadd.dist_le_mul x y

private lemma lipschitzWith_mul_of_bdd {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ}
    {Kf Kg Bf Bg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg) :
    LipschitzWith (Bf * Kg + Bg * Kf) (fun x ↦ f x * g x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul] at *
  have hfxy : |f x - f y| ≤ Kf * dist x y := by
    simpa [Real.dist_eq] using hf.dist_le_mul x y
  have hgxy : |g x - g y| ≤ Kg * dist x y := by
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  calc |f x * g x - f y * g y|
      = |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [abs_mul, abs_mul]
    _ ≤ Bf * (Kg * dist x y) + Bg * (Kf * dist x y) :=
        add_le_add (mul_le_mul (hBf x) hgxy (abs_nonneg _) Bf.2)
          (mul_le_mul (hBg y) hfxy (abs_nonneg _) Bg.2)
    _ = (Bf * Kg + Bg * Kf) * dist x y := by ring

private noncomputable def radialCutoff (S₀ s : ℝ) : ℝ :=
  max 0 (min 1 (S₀ + 1 - s))

private lemma radialCutoff_eq_one {S₀ s : ℝ} (hs : s ≤ S₀) : radialCutoff S₀ s = 1 := by
  dsimp only [radialCutoff]
  have h1 : 1 ≤ S₀ + 1 - s := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma radialCutoff_eq_zero {S₀ s : ℝ} (hs : S₀ + 1 ≤ s) : radialCutoff S₀ s = 0 := by
  dsimp only [radialCutoff]
  have h1 : S₀ + 1 - s ≤ 0 := by linarith
  rw [min_eq_right (by linarith), max_eq_left h1]

private lemma abs_radialCutoff_le (S₀ s : ℝ) : |radialCutoff S₀ s| ≤ 1 := by
  dsimp only [radialCutoff]
  rw [abs_le]
  refine ⟨le_trans (by norm_num) (le_max_left _ _), max_le zero_le_one (min_le_left _ _)⟩

private lemma lipschitzWith_radialCutoff (S₀ : ℝ) : LipschitzWith 1 (radialCutoff S₀) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [radialCutoff, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases min_cases 1 (S₀ + 1 - x) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases min_cases 1 (S₀ + 1 - y) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases max_cases 0 (min 1 (S₀ + 1 - x)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases max_cases 0 (min 1 (S₀ + 1 - y)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact abs_le.2 ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
      by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩

/-- Global existence of a classical unforced $N$-mode Galerkin trajectory on $[0, \infty)$ for
every $\lambda \ge 0$, $\beta \in \mathbb{R}$, $N \in \mathbb{N}$, and $a : \mathbb{N} \to
\mathbb{R}$. -/
theorem exists_unforcedGalerkinTrajectory {lam beta : ℝ} (hlam : 0 ≤ lam) (N : ℕ) (a : ℕ → ℝ) :
    ∃ v : ℝ → Fin N → ℝ, IsUnforcedGalerkinTrajectory lam beta N a v := by
  set S₀ : ℝ := (∑ i : Fin N, a (i.1 + 1) ^ 2) + 1
  have hS₀_pos : 0 < S₀ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_lt_one
  set R₁ : ℝ≥0 := ⟨Real.sqrt (S₀ + 1), Real.sqrt_nonneg _⟩
  set R₂ : ℝ≥0 := R₁ + 1
  let projClamp : ℝ≥0 → Fin N → (Fin N → ℝ) → ℝ := fun R j w ↦ clampSymm R (w j)
  have hproj_lip : ∀ R j, LipschitzWith 1 (projClamp R j) := fun R j ↦ by
    have hcomp := (lipschitzWith_clampSymm R).comp (lipschitzWith_proj j)
    refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
    simpa [projClamp, one_mul] using hcomp.dist_le_mul x y
  have hproj_bdd : ∀ R j w, |projClamp R j w| ≤ R := fun R j w ↦ abs_clampSymm_le R.2 (w j)
  let chiVec : (Fin N → ℝ) → ℝ := fun w ↦
    radialCutoff S₀ (∑ j : Fin N, (projClamp R₂ j w) ^ 2)
  have hR₁_sq : (R₁ : ℝ) ^ 2 = S₀ + 1 := Real.sq_sqrt (by linarith)
  have hR₂_sq : S₀ + 1 < (R₂ : ℝ) ^ 2 := by
    have hR₁_nn : (0 : ℝ) ≤ R₁ := R₁.2
    have hcoe : (R₂ : ℝ) = (R₁ : ℝ) + 1 := rfl
    nlinarith
  have hchi_eq : ∀ w : Fin N → ℝ, chiVec w = radialCutoff S₀ (∑ j : Fin N, w j ^ 2) := fun w ↦ by
    by_cases hall : ∀ j : Fin N, |w j| ≤ R₂
    · dsimp only [chiVec, projClamp]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [clampSymm_eq_of_abs_le (hall j)]
    · push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      have h1 : S₀ + 1 ≤ ∑ j : Fin N, (projClamp R₂ j w) ^ 2 := by
        have habs : |projClamp R₂ j₀ w| = R₂ := abs_clampSymm_eq_of_lt R₂.2 hj₀
        have hj₀_eq : (projClamp R₂ j₀ w) ^ 2 = (R₂ : ℝ) ^ 2 := by
          calc (projClamp R₂ j₀ w) ^ 2 = |projClamp R₂ j₀ w| ^ 2 := (sq_abs _).symm
            _ = (R₂ : ℝ) ^ 2 := by rw [habs]
        have hle := Finset.single_le_sum (fun j : Fin N ↦ fun _ ↦ sq_nonneg (projClamp R₂ j w))
          (Finset.mem_univ j₀)
        linarith
      have h2 : S₀ + 1 ≤ ∑ j : Fin N, w j ^ 2 := by
        have hj₀_gt : (R₂ : ℝ) ^ 2 < w j₀ ^ 2 := by
          rw [← sq_abs (w j₀)]
          exact pow_lt_pow_left₀ hj₀ R₂.2 (by norm_num)
        have hle := Finset.single_le_sum (fun j : Fin N ↦ fun _ ↦ sq_nonneg (w j))
          (Finset.mem_univ j₀)
        linarith
      rw [show chiVec w = 0 from radialCutoff_eq_zero h1, radialCutoff_eq_zero h2]
  have hchi_lip_ex : ∃ Kχ : ℝ≥0, LipschitzWith Kχ chiVec := by
    have hsq_lip : ∀ j : Fin N, ∃ Kj : ℝ≥0, LipschitzWith Kj (fun w ↦ (projClamp R₂ j w) ^ 2) :=
      fun j ↦ ⟨_, by
        simpa [sq] using lipschitzWith_mul_of_bdd (hproj_lip R₂ j) (hproj_lip R₂ j)
          (hproj_bdd R₂ j) (hproj_bdd R₂ j)⟩
    choose Kj hKj using hsq_lip
    have hsum_lip := lipschitzWith_sum_finset (Finset.univ : Finset (Fin N))
      (fun j _ ↦ hKj j)
    exact ⟨_, (lipschitzWith_radialCutoff S₀).comp hsum_lip⟩
  rcases hchi_lip_ex with ⟨Kχ, hchi_lip⟩
  have hchi_bdd : ∀ w : Fin N → ℝ, |chiVec w| ≤ (1 : ℝ≥0) := fun w ↦ abs_radialCutoff_le _ _
  let quadClamped : Fin N → (Fin N → ℝ) → ℝ := fun i w ↦
    let pPrev : ℝ := if h : 0 < i.1 then projClamp R₁ ⟨i.1 - 1, by omega⟩ w else 0;
    let pNext : ℝ := if h : i.1 + 1 < N then projClamp R₁ ⟨i.1 + 1, h⟩ w else 0;
    lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) * pPrev ^ 2 -
      lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * projClamp R₁ i w * pNext
  have hquad_lip_bdd : ∀ i : Fin N, ∃ (Kq Bq : ℝ≥0),
      LipschitzWith Kq (quadClamped i) ∧ ∀ w, |quadClamped i w| ≤ Bq := fun i ↦ by
    have hp_lip : ∃ Kp : ℝ≥0,
        LipschitzWith Kp (fun w : Fin N → ℝ ↦
          if h : 0 < i.1 then projClamp R₁ ⟨i.1 - 1, by omega⟩ w else 0) := by
      by_cases h : 0 < i.1
      · exact ⟨1, by simpa [h] using hproj_lip R₁ ⟨i.1 - 1, by omega⟩⟩
      · exact ⟨0, by simp [h]⟩
    have hn_lip : ∃ Kn : ℝ≥0,
        LipschitzWith Kn (fun w : Fin N → ℝ ↦
          if h : i.1 + 1 < N then projClamp R₁ ⟨i.1 + 1, h⟩ w else 0) := by
      by_cases h : i.1 + 1 < N
      · exact ⟨1, by simpa [h] using hproj_lip R₁ ⟨i.1 + 1, h⟩⟩
      · exact ⟨0, by simp [h]⟩
    rcases hp_lip with ⟨Kp, hKp⟩
    rcases hn_lip with ⟨Kn, hKn⟩
    have hp_bdd : ∀ w, |(if h : 0 < i.1 then projClamp R₁ ⟨i.1 - 1, by omega⟩ w else 0)| ≤ R₁ :=
      fun w ↦ by by_cases h : 0 < i.1 <;> simp [h, hproj_bdd]
    have hn_bdd : ∀ w, |(if h : i.1 + 1 < N then projClamp R₁ ⟨i.1 + 1, h⟩ w else 0)| ≤ R₁ :=
      fun w ↦ by by_cases h : i.1 + 1 < N <;> simp [h, hproj_bdd]
    set c₁ : ℝ≥0 := ⟨lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)), Real.rpow_nonneg hlam _⟩
    set c₂ : ℝ≥0 := ⟨lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)), Real.rpow_nonneg hlam _⟩
    have ht1_lip := lipschitzWith_const_mul_real c₁
      (lipschitzWith_mul_of_bdd hKp hKp hp_bdd hp_bdd)
    have ht2_lip := lipschitzWith_const_mul_real c₂
      (lipschitzWith_mul_of_bdd (hproj_lip R₁ i) hKn (hproj_bdd R₁ i) hn_bdd)
    have hsub := ht1_lip.sub ht2_lip
    have hc₁_coe : (c₁ : ℝ) = lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) := rfl
    have hc₂_coe : (c₂ : ℝ) = lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) := rfl
    have hq_eq : quadClamped i = fun w ↦
        (c₁ : ℝ) * ((if h : 0 < i.1 then projClamp R₁ ⟨i.1 - 1, by omega⟩ w else 0) *
          (if h : 0 < i.1 then projClamp R₁ ⟨i.1 - 1, by omega⟩ w else 0)) -
        (c₂ : ℝ) * (projClamp R₁ i w *
          (if h : i.1 + 1 < N then projClamp R₁ ⟨i.1 + 1, h⟩ w else 0)) := by
      ext w
      dsimp only [quadClamped]
      rw [hc₁_coe, hc₂_coe]
      ring
    refine ⟨c₁ * (R₁ * Kp + R₁ * Kp) + c₂ * (R₁ * Kn + R₁ * 1),
      c₁ * (R₁ * R₁) + c₂ * (R₁ * R₁), ?_, fun w ↦ ?_⟩
    · rw [hq_eq]
      exact hsub
    · dsimp only [quadClamped]
      have hb1 : |lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
          (if h : 0 < i.1 then projClamp R₁ ⟨i.1 - 1, by omega⟩ w else 0) ^ 2| ≤
          (c₁ : ℝ) * ((R₁ : ℝ) * R₁) := by
        rw [abs_mul, abs_of_nonneg c₁.2, sq, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hp_bdd w) (hp_bdd w) (abs_nonneg _) R₁.2) c₁.2
      have hb2 : |lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * projClamp R₁ i w *
          (if h : i.1 + 1 < N then projClamp R₁ ⟨i.1 + 1, h⟩ w else 0)| ≤
          (c₂ : ℝ) * ((R₁ : ℝ) * R₁) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg c₂.2, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hproj_bdd R₁ i w) (hn_bdd w) (abs_nonneg _) R₁.2) c₂.2
      simp only [NNReal.coe_add, NNReal.coe_mul]
      exact le_trans (abs_sub _ _) (add_le_add hb1 hb2)
  choose Kq Bq hKq hBq using hquad_lip_bdd
  let cutoffField : (Fin N → ℝ) → (Fin N → ℝ) := fun w i ↦
    -(lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * w i) + chiVec w * quadClamped i w
  have hcut_eq_unclamped : ∀ (w : Fin N → ℝ) (i : Fin N),
      cutoffField w i = -(lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * w i) +
        radialCutoff S₀ (∑ j : Fin N, w j ^ 2) *
          (lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
            (if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
            lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * w i *
              (if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0)) := fun w i ↦ by
    dsimp only [cutoffField]
    rw [hchi_eq w]
    by_cases hsum : ∑ j : Fin N, w j ^ 2 ≤ S₀ + 1
    · have hw_le : ∀ j : Fin N, |w j| ≤ R₁ := fun j ↦ by
        have hsq : w j ^ 2 ≤ (R₁ : ℝ) ^ 2 := by
          rw [hR₁_sq]
          exact le_trans (Finset.single_le_sum (fun l : Fin N ↦ fun _ ↦ sq_nonneg (w l))
            (Finset.mem_univ j)) hsum
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      have hq : quadClamped i w =
          lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
            (if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
          lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * w i *
            (if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0) := by
        dsimp only [quadClamped, projClamp]
        rw [clampSymm_eq_of_abs_le (hw_le i)]
        congr 2
        · by_cases h : 0 < i.1
          · simp [h, clampSymm_eq_of_abs_le (hw_le ⟨i.1 - 1, by omega⟩)]
          · simp [h]
        · by_cases h : i.1 + 1 < N
          · simp [h, clampSymm_eq_of_abs_le (hw_le ⟨i.1 + 1, h⟩)]
          · simp [h]
      rw [hq]
    · rw [radialCutoff_eq_zero (le_of_not_ge hsum), zero_mul, zero_mul]
  have hcut_lip_ex : ∃ K : ℝ≥0, LipschitzWith K cutoffField := by
    have hcoord : ∀ i : Fin N, ∃ Ki : ℝ≥0, LipschitzWith Ki (fun w ↦ cutoffField w i) := fun i ↦ by
      set c₀ : ℝ≥0 := ⟨lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)), Real.rpow_nonneg hlam _⟩
      have hlin := (lipschitzWith_const_mul_real c₀ (lipschitzWith_proj i)).neg
      have hnl := lipschitzWith_mul_of_bdd hchi_lip (hKq i) hchi_bdd (hBq i)
      have hcut_i_eq : (fun w ↦ cutoffField w i) =
          (-(fun w : Fin N → ℝ ↦ (c₀ : ℝ) * w i)) + (fun w ↦ chiVec w * quadClamped i w) := by
        ext w; rfl
      refine ⟨c₀ * 1 + (1 * Kq i + Bq i * Kχ), ?_⟩
      rw [hcut_i_eq]
      exact hlin.add hnl
    choose Ki hKi using hcoord
    refine ⟨∑ i : Fin N, Ki i, lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_⟩
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro i
    have hi := (hKi i).dist_le_mul x y
    have hle : (Ki i : ℝ) ≤ ↑(∑ j : Fin N, Ki j) := by
      push_cast
      exact Finset.single_le_sum (fun j _ ↦ (Ki j).2) (Finset.mem_univ i)
    exact le_trans hi (mul_le_mul_of_nonneg_right hle dist_nonneg)
  rcases hcut_lip_ex with ⟨K, hcut_lip⟩
  let v₀ : Fin N → ℝ := fun i ↦ a (i.1 + 1)
  let v : ℝ → Fin N → ℝ := ODE.globalSolution cutoffField hcut_lip v₀
  have hv_cont : Continuous v := ODE.continuous_globalSolution_apply cutoffField hcut_lip v₀
  have hv_zero : v 0 = v₀ := ODE.globalSolution_zero cutoffField hcut_lip v₀
  have hv_deriv_cut : ∀ s : ℝ, ∀ i : Fin N,
      HasDerivAt (fun r ↦ v r i) (cutoffField (v s) i) s := fun s i ↦ by
    have hd := ODE.hasDerivAt_globalSolution cutoffField hcut_lip v₀ s
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt s hd)
  have hv_sq_le : ∀ t : ℝ, 0 ≤ t → ∑ i : Fin N, v t i ^ 2 ≤ ∑ i : Fin N, a (i.1 + 1) ^ 2 := by
    intro t ht
    let E : ℝ → ℝ := fun s ↦ ∑ i : Fin N, v s i ^ 2
    let D : ℝ → ℝ := fun s ↦ -(2 * ∑ i : Fin N, lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v s i ^ 2)
    have hcoord_cont : ∀ i : Fin N, Continuous (fun s ↦ v s i) :=
      fun i ↦ (continuous_apply (A := fun _ : Fin N ↦ ℝ) i).comp hv_cont
    have hE_cont : Continuous E :=
      continuous_sum_finset Finset.univ fun i _ ↦
        (continuous_const_mul_sq 1 (hcoord_cont i)).congr fun s ↦ one_mul _
    have hD_cont : Continuous D :=
      (continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦
        continuous_const_mul_sq _ (hcoord_cont i))).neg
    have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E (D s) s := fun s _ ↦ by
      have hsum : HasDerivAt E
          (∑ i ∈ (Finset.univ : Finset (Fin N)), 2 * v s i * cutoffField (v s) i) s :=
        hasDerivAt_sum_finset Finset.univ fun i _ ↦ hasDerivAt_sq (hv_deriv_cut s i)
      have hinner : ∑ i : Fin N, 2 * v s i * cutoffField (v s) i = D s := by
        have hterm : ∀ i : Fin N, 2 * v s i * cutoffField (v s) i =
            -(2 * (lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v s i ^ 2)) +
              2 * radialCutoff S₀ (∑ j : Fin N, v s j ^ 2) *
                (v s i * (lam ^ (beta * ((i.1 + 1 : ℕ) : ℝ)) *
                  (if h : 0 < i.1 then v s ⟨i.1 - 1, by omega⟩ else 0) ^ 2 -
                  lam ^ (beta * ((i.1 + 2 : ℕ) : ℝ)) * v s i *
                    (if h : i.1 + 1 < N then v s ⟨i.1 + 1, h⟩ else 0))) := fun i ↦ by
          rw [hcut_eq_unclamped (v s) i]
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
          galerkin_cubic_sum_eq_zero, mul_zero, add_zero, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
      rwa [hinner] at hsum
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      hE_cont.continuousOn hE_deriv (hD_cont.intervalIntegrable 0 t)
    have hD_le : ∫ s in (0 : ℝ)..t, D s ≤ 0 := by
      rw [intervalIntegral.integral_neg, neg_nonpos]
      refine intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg zero_le_two ?_
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hlam _) (sq_nonneg _)
    have hE0 : E 0 = ∑ i : Fin N, a (i.1 + 1) ^ 2 := by simp [E, hv_zero, v₀]
    dsimp only [E] at hint
    linarith
  refine ⟨v, hv_cont, fun i ↦ by simp [hv_zero, v₀], fun t ht i ↦ ?_⟩
  have hcut_eq_field : cutoffField (v t) i = unforcedGalerkinField lam beta N (v t) i := by
    rw [hcut_eq_unclamped (v t) i, radialCutoff_eq_one (le_trans (hv_sq_le t ht)
      (by dsimp only [S₀]; linarith)), one_mul, unforcedGalerkinField_def]
    ring
  rw [← hcut_eq_field]
  exact hv_deriv_cut t i

/-! ### Global subsequential Leray–Hopf extraction via countable Arzelà–Ascoli -/

private lemma abs_dyadic_quad_diff_le {c0 c1 c2 x0 x1 x2 y0 y1 y2 B d : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hx0 : |x0| ≤ B) (hx2 : |x2| ≤ B) (hy0 : |y0| ≤ B) (hy1 : |y1| ≤ B)
    (hd0 : |x0 - y0| ≤ d) (hd1 : |x1 - y1| ≤ d) (hd2 : |x2 - y2| ≤ d) :
    |(-c0 * x1 + c1 * x0 ^ 2 - c2 * x1 * x2) - (-c0 * y1 + c1 * y0 ^ 2 - c2 * y1 * y2)| ≤
      (c0 + (c1 + c2) * (2 * B)) * d := by
  have halg : (-c0 * x1 + c1 * x0 ^ 2 - c2 * x1 * x2) - (-c0 * y1 + c1 * y0 ^ 2 - c2 * y1 * y2) =
      -(c0 * (x1 - y1)) + c1 * ((x0 - y0) * (x0 + y0)) -
        c2 * ((x1 - y1) * x2 + y1 * (x2 - y2)) := by ring
  rw [halg]
  have h1 := abs_sub (-(c0 * (x1 - y1)) + c1 * ((x0 - y0) * (x0 + y0)))
    (c2 * ((x1 - y1) * x2 + y1 * (x2 - y2)))
  have h2 := abs_add_le (-(c0 * (x1 - y1))) (c1 * ((x0 - y0) * (x0 + y0)))
  have h4 := abs_add_le ((x1 - y1) * x2) (y1 * (x2 - y2))
  simp only [abs_neg, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hc1, abs_of_nonneg hc2]
    at h1 h2 h4
  have hp1 : |x0 - y0| * |x0 + y0| ≤ (2 * B) * d := by
    have hsum : |x0 + y0| ≤ 2 * B := by linarith [abs_add_le x0 y0]
    nlinarith [abs_nonneg (x0 - y0), abs_nonneg (x0 + y0)]
  have hp2 : |x1 - y1| * |x2| + |y1| * |x2 - y2| ≤ (2 * B) * d := by
    nlinarith [abs_nonneg (x1 - y1), abs_nonneg x2, abs_nonneg y1, abs_nonneg (x2 - y2)]
  have hb0 := mul_le_mul_of_nonneg_left hd1 hc0
  have hb1 := mul_le_mul_of_nonneg_left hp1 hc1
  have hb2 := mul_le_mul_of_nonneg_left (le_trans h4 hp2) hc2
  linarith

private def lipschitzBall (T B L : ℝ) : Set C(Icc 0 T, ℝ) :=
  {g | (∀ t, |g t| ≤ B) ∧ ∀ t s, |g t - g s| ≤ L * |t.1 - s.1|}

private lemma isCompact_lipschitzBall {T B L : ℝ} (hL : 0 ≤ L) :
    IsCompact (lipschitzBall T B L) := by
  have hlip_lt : ∀ {f : Icc 0 T → ℝ}, (∀ t s, |f t - f s| ≤ L * |t.1 - s.1|) →
      ∀ {ε : ℝ}, 0 < ε → ∀ {x y : Icc 0 T}, dist y x < ε / (L + 1) → dist (f y) (f x) < ε :=
    fun {f} hf {ε} hε {x y} hy ↦ by
      rw [Real.dist_eq]
      have hd : |y.1 - x.1| < ε / (L + 1) := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
      calc |f y - f x| ≤ L * |y.1 - x.1| := hf y x
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hd) hL
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hImg : ContinuousMap.toFun '' lipschitzBall T B L =
      {f : Icc 0 T → ℝ | (∀ t, |f t| ≤ B) ∧ ∀ t s, |f t - f s| ≤ L * |t.1 - s.1|} := by
    ext f
    exact ⟨fun ⟨_, hg, hfg⟩ ↦ hfg ▸ hg, fun ⟨hbd, hlip⟩ ↦
      ⟨⟨f, Metric.continuous_iff.2 fun _ _ hε ↦
        ⟨_ / (L + 1), by positivity, fun _ hy ↦ hlip_lt hlip hε hy⟩⟩, ⟨hbd, hlip⟩, rfl⟩⟩
  have hS1 : IsCompact (ContinuousMap.toFun '' lipschitzBall T B L) := by
    rw [hImg]
    have h1 : IsClosed {f : Icc 0 T → ℝ | ∀ t, |f t| ≤ B} := by
      rw [show {f : Icc 0 T → ℝ | ∀ t, |f t| ≤ B} =
        ⋂ t : Icc 0 T, {f : Icc 0 T → ℝ | |f t| ≤ B} by ext; simp only [mem_iInter, mem_ofPred_eq]]
      exact isClosed_iInter fun t ↦
        isClosed_le (continuous_abs.comp (continuous_apply (A := fun _ : Icc 0 T ↦ ℝ) t))
          continuous_const
    have h2 : IsClosed {f : Icc 0 T → ℝ | ∀ t s, |f t - f s| ≤ L * |t.1 - s.1|} := by
      rw [show {f : Icc 0 T → ℝ | ∀ t s, |f t - f s| ≤ L * |t.1 - s.1|} =
        ⋂ t : Icc 0 T, ⋂ s : Icc 0 T,
          {f : Icc 0 T → ℝ | |f t - f s| ≤ L * |t.1 - s.1|} by
            ext; simp only [mem_iInter, mem_ofPred_eq]]
      exact isClosed_iInter fun t ↦ isClosed_iInter fun s ↦
        isClosed_le (continuous_abs.comp ((continuous_apply (A := fun _ : Icc 0 T ↦ ℝ) t).sub
          (continuous_apply (A := fun _ : Icc 0 T ↦ ℝ) s))) continuous_const
    exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) (h1.inter h2)
      fun f hf t _ ↦ abs_le.1 (hf.1 t)
  have hS2 : Equicontinuous ((↑) : lipschitzBall T B L → Icc 0 T → ℝ) := fun x ↦
    Metric.equicontinuousAt_iff.2 fun ε hε ↦ ⟨ε / (L + 1), by positivity, fun y hy g ↦ by
      rw [dist_comm]; exact hlip_lt g.2.2 hε hy⟩
  exact ArzelaAscoli.isCompact_of_equicontinuous (lipschitzBall T B L) hS1 hS2

private lemma unforcedGalerkinShell_lipschitz_on_nonneg {lam beta B : ℝ} (hlam : 0 < lam)
    (hB_nn : 0 ≤ B) {N : ℕ} {a : ℕ → ℝ} {v : ℝ → Fin N → ℝ}
    (hv : IsUnforcedGalerkinTrajectory lam beta N a v)
    (hbd : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → |unforcedGalerkinShell N v k t| ≤ B)
    (n : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |unforcedGalerkinShell N v (n + 1) t - unforcedGalerkinShell N v (n + 1) s| ≤
      (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * B +
        (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ))) * (2 * B ^ 2)) *
      |t - s| := by
  set Ln : ℝ := lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * B +
    (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ))) * (2 * B ^ 2)
  have hLn_nn : 0 ≤ Ln := by
    have h1 := Real.rpow_nonneg (le_of_lt hlam) (2 * ((n + 1 : ℕ) : ℝ))
    have h2 := Real.rpow_nonneg (le_of_lt hlam) (beta * ((n + 1 : ℕ) : ℝ))
    have h3 := Real.rpow_nonneg (le_of_lt hlam) (beta * ((n + 2 : ℕ) : ℝ))
    dsimp only [Ln]; positivity
  have haux : ∀ p q : ℝ, 0 ≤ p → p ≤ q →
      |unforcedGalerkinShell N v (n + 1) q - unforcedGalerkinShell N v (n + 1) p| ≤
        Ln * (q - p) := fun p q hp hpq ↦ by
    by_cases hn : n < N
    · have hq : 0 ≤ q := le_trans hp hpq
      have hcont_rhs : Continuous (fun τ ↦ unforcedGalerkinField lam beta N (v τ) ⟨n, hn⟩) :=
        ((continuous_apply (A := fun _ : Fin N ↦ ℝ) ⟨n, hn⟩).comp
          (continuous_unforcedGalerkinField lam beta N)).comp hv.1
      have hdiff : unforcedGalerkinShell N v (n + 1) q - unforcedGalerkinShell N v (n + 1) p =
          ∫ τ in p..q, unforcedGalerkinField lam beta N (v τ) ⟨n, hn⟩ := by
        rw [unforcedGalerkinShell_succ_of_lt hn q, unforcedGalerkinShell_succ_of_lt hn p,
          hv.integral_eq ⟨n, hn⟩ hq, hv.integral_eq ⟨n, hn⟩ hp, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hcont_rhs.intervalIntegrable 0 p) (hcont_rhs.intervalIntegrable p q)]
        ring
      rw [hdiff]
      have hpt : ∀ τ ∈ Icc p q,
          |unforcedGalerkinField lam beta N (v τ) ⟨n, hn⟩| ≤ Ln := fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := le_trans hp hτ.1
        rw [unforcedGalerkinField_eq_dyadicRhs, dyadicRhs_def]
        have hq0 := abs_dyadic_quad_diff_le
          (x0 := unforcedGalerkinShell N v n τ) (x1 := unforcedGalerkinShell N v (n + 1) τ)
          (x2 := unforcedGalerkinShell N v (n + 2) τ) (y0 := 0) (y1 := 0) (y2 := 0)
          (Real.rpow_nonneg (le_of_lt hlam) (2 * ((n + 1 : ℕ) : ℝ)))
          (Real.rpow_nonneg (le_of_lt hlam) (beta * ((n + 1 : ℕ) : ℝ)))
          (Real.rpow_nonneg (le_of_lt hlam) (beta * ((n + 2 : ℕ) : ℝ)))
          hB_nn hB_nn (hbd n τ hτ0) (hbd (n + 2) τ hτ0) (by simp [hB_nn]) (by simp [hB_nn])
          (by simpa using hbd n τ hτ0) (by simpa using hbd (n + 1) τ hτ0)
          (by simpa using hbd (n + 2) τ hτ0)
        have hzero : 0 - lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * unforcedGalerkinShell N v (n + 1) τ +
            lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * unforcedGalerkinShell N v n τ ^ 2 -
            lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * unforcedGalerkinShell N v (n + 1) τ *
              unforcedGalerkinShell N v (n + 2) τ =
          (-lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * unforcedGalerkinShell N v (n + 1) τ +
            lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * unforcedGalerkinShell N v n τ ^ 2 -
            lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * unforcedGalerkinShell N v (n + 1) τ *
              unforcedGalerkinShell N v (n + 2) τ) -
          (-lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * 0 +
            lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * 0 ^ 2 -
            lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * 0 * 0) := by ring
        rw [hzero]
        refine le_trans hq0 (le_of_eq ?_)
        dsimp only [Ln]; ring
      calc |∫ τ in p..q, unforcedGalerkinField lam beta N (v τ) ⟨n, hn⟩|
          ≤ ∫ τ in p..q, |unforcedGalerkinField lam beta N (v τ) ⟨n, hn⟩| :=
            intervalIntegral.abs_integral_le_integral_abs hpq
        _ ≤ ∫ _ in p..q, Ln :=
            intervalIntegral.integral_mono_on hpq (hcont_rhs.intervalIntegrable p q).abs
              intervalIntegrable_const hpt
        _ = Ln * (q - p) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    · simp [unforcedGalerkinShell_succ_of_ge (not_lt.1 hn),
        mul_nonneg hLn_nn (sub_nonneg.2 hpq)]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]; exact haux s t hs hst
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.2 hts)]
    exact haux t s ht hts

private lemma exists_countable_horizon_subseq {B : ℝ} {L : ℕ → ℝ} (hL : ∀ n, 0 ≤ L n)
    {uN : ℕ → ℕ → ℝ → ℝ} (huN_cont : ∀ N k, Continuous (uN N k))
    (huN_zero : ∀ N t, uN N 0 t = 0)
    (huN_bd : ∀ N n, ∀ t ≥ 0, |uN N (n + 1) t| ≤ B)
    (huN_lip : ∀ N n, ∀ t ≥ 0, ∀ s ≥ 0, |uN N (n + 1) t - uN N (n + 1) s| ≤ L n * |t - s|)
    (a : ℕ → ℝ) :
    ∃ (u : ℕ → ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ t : ℝ, u 0 t = 0) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ k : ℕ, ContinuousOn (u k) (Icc 0 T)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ k : ℕ, ∀ ε > 0, ∀ᶠ j in atTop,
        ∀ t ∈ Icc 0 T, |uN (φ j) k t - u k t| < ε) ∧
      (∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → Tendsto (fun j ↦ uN (φ j) k t) atTop (𝓝 (u k t))) := by
  have : ∀ p : ℕ × ℕ, CompactSpace (lipschitzBall ((p.2 : ℝ) + 1) B (L p.1)) := fun p ↦
    isCompact_iff_compactSpace.1 (isCompact_lipschitzBall (hL p.1))
  let seq : ℕ → ∀ p : ℕ × ℕ, lipschitzBall ((p.2 : ℝ) + 1) B (L p.1) := fun N p ↦
    ⟨⟨fun t ↦ uN N (p.1 + 1) t.1, (huN_cont N (p.1 + 1)).comp continuous_subtype_val⟩,
      ⟨fun t ↦ huN_bd N p.1 t.1 t.2.1, fun t s ↦ huN_lip N p.1 t.1 t.2.1 s.1 s.2.1⟩⟩
  rcases (isCompact_univ : IsCompact (Set.univ :
      Set (∀ p : ℕ × ℕ, lipschitzBall ((p.2 : ℝ) + 1) B (L p.1)))).tendsto_subseq
      (x := seq) (fun _ ↦ mem_univ _) with ⟨uStar, _, φ, hφ_mono, hφ_lim⟩
  have hconv_unif_K : ∀ (n K : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ j in atTop,
      ∀ (t : ℝ) (ht : t ∈ Icc 0 ((K : ℝ) + 1)),
        |uN (φ j) (n + 1) t - (uStar (n, K)).1 ⟨t, ht⟩| < ε := fun n K {ε} hε ↦ by
    have htn : Tendsto (fun j ↦ (seq (φ j) (n, K)).1) atTop (𝓝 (uStar (n, K)).1) :=
      continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.1 hφ_lim (n, K))
    filter_upwards [Metric.tendsto_nhds.1 htn ε hε] with j hj t ht
    have hle := ContinuousMap.dist_apply_le_dist
      (f := (seq (φ j) (n, K)).1) (g := (uStar (n, K)).1) ⟨t, ht⟩
    exact lt_of_le_of_lt (by simpa [Real.dist_eq, seq] using hle) hj
  have hconv_pt_K : ∀ (n K : ℕ) (t : ℝ) (ht : t ∈ Icc 0 ((K : ℝ) + 1)),
      Tendsto (fun j ↦ uN (φ j) (n + 1) t) atTop (𝓝 ((uStar (n, K)).1 ⟨t, ht⟩)) :=
    fun n K t ht ↦ Metric.tendsto_nhds.2 fun ε hε ↦ by
      filter_upwards [hconv_unif_K n K hε] with j hj
      simpa [Real.dist_eq] using hj t ht
  have huStar_coherent : ∀ (n K₁ K₂ : ℕ) (t : ℝ)
      (ht₁ : t ∈ Icc 0 ((K₁ : ℝ) + 1)) (ht₂ : t ∈ Icc 0 ((K₂ : ℝ) + 1)),
      (uStar (n, K₁)).1 ⟨t, ht₁⟩ = (uStar (n, K₂)).1 ⟨t, ht₂⟩ :=
    fun n K₁ K₂ t ht₁ ht₂ ↦
      tendsto_nhds_unique (hconv_pt_K n K₁ t ht₁) (hconv_pt_K n K₂ t ht₂)
  let u : ℕ → ℝ → ℝ := fun k t ↦
    match k with
    | 0 => 0
    | n + 1 =>
      if ht : 0 ≤ t then
        (uStar (n, ⌊t⌋₊)).1 ⟨t, ⟨ht, le_of_lt (Nat.lt_floor_add_one t)⟩⟩
      else a (n + 1)
  have hu_eq_K : ∀ (n K : ℕ) (t : ℝ) (ht : t ∈ Icc 0 ((K : ℝ) + 1)),
      u (n + 1) t = (uStar (n, K)).1 ⟨t, ht⟩ := fun n K t ht ↦ by
    dsimp only [u]
    simp only [ht.1, ↓reduceDIte]
    exact huStar_coherent n ⌊t⌋₊ K t ⟨ht.1, le_of_lt (Nat.lt_floor_add_one t)⟩ ht
  refine ⟨u, φ, hφ_mono, fun _ ↦ rfl, fun T hT k ↦ ?_, fun T hT k ε hε ↦ ?_, fun k t ht ↦ ?_⟩
  · cases k with
    | zero => exact continuousOn_const
    | succ n =>
      set KT : ℕ := ⌊T⌋₊
      have hsub : Icc 0 T ⊆ Icc 0 ((KT : ℝ) + 1) :=
        Icc_subset_Icc_right (le_of_lt (Nat.lt_floor_add_one T))
      have hcont_KT : ContinuousOn (fun t : ℝ ↦
          if ht : t ∈ Icc 0 ((KT : ℝ) + 1) then (uStar (n, KT)).1 ⟨t, ht⟩ else 0)
          (Icc 0 ((KT : ℝ) + 1)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((uStar (n, KT)).1.continuous).congr fun x ↦ by
          have hx : (x : ℝ) ∈ Icc 0 ((KT : ℝ) + 1) := x.2
          simp only [domRestrict_apply, hx, ↓reduceDIte]
      exact (hcont_KT.mono hsub).congr fun t ht ↦ by
        have htK := hsub ht
        simp only [htK, ↓reduceDIte, hu_eq_K n KT t htK]
  · cases k with
    | zero =>
      exact Eventually.of_forall fun j t _ ↦ by simpa [huN_zero (φ j) t, u] using hε
    | succ n =>
      set KT : ℕ := ⌊T⌋₊
      have hsub : Icc 0 T ⊆ Icc 0 ((KT : ℝ) + 1) :=
        Icc_subset_Icc_right (le_of_lt (Nat.lt_floor_add_one T))
      filter_upwards [hconv_unif_K n KT hε] with j hj t ht
      rw [hu_eq_K n KT t (hsub ht)]
      exact hj t (hsub ht)
  · cases k with
    | zero =>
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ (huN_zero (φ j) t).symm)
    | succ n =>
      have htK : t ∈ Icc 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, le_of_lt (Nat.lt_floor_add_one t)⟩
      rw [hu_eq_K n ⌊t⌋₊ t htK]
      exact hconv_pt_K n ⌊t⌋₊ t htK

/-- Global subsequential Leray–Hopf extraction: given a sequence of unforced $N$-mode Galerkin
trajectories $v_N$ ($N \in \mathbb{N}$) for $\lambda > 0$, $\beta \in \mathbb{R}$, and nonnegative
$\ell^2$ initial data $a$, there exist a strictly increasing index sequence $\varphi : \mathbb{N}
\to \mathbb{N}$ and a single global trajectory $u : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$
which is a nonnegative Leray–Hopf solution on $[0, T]$ for every $T \ge 0$ and is the pointwise
limit of `unforcedGalerkinShell (φ j) (v (φ j))` at every $(k, t) \in \mathbb{N} \times
[0, \infty)$. -/
theorem exists_global_unforced_lerayHopf_subseq {lam beta : ℝ} {a : ℕ → ℝ}
    (hlam : 0 < lam) (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1))
    (v : ∀ N : ℕ, ℝ → Fin N → ℝ)
    (hv : ∀ N : ℕ, IsUnforcedGalerkinTrajectory lam beta N a (v N)) :
    ∃ (u : ℕ → ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ T : ℝ, 0 ≤ T → IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u) ∧
      (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ u (n + 1) t) ∧
      (∀ k : ℕ, ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun j : ℕ ↦ unforcedGalerkinShell (φ j) (v (φ j)) k t) atTop (𝓝 (u k t))) := by
  set E₀ : ℝ := ∑' n : ℕ, a (n + 1) ^ 2
  set B : ℝ := Real.sqrt E₀
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg E₀
  let uN : ℕ → ℕ → ℝ → ℝ := fun N ↦ unforcedGalerkinShell N (v N)
  have huN_cont : ∀ N k : ℕ, Continuous (uN N k) := fun N k ↦ by
    cases k with
    | zero => exact continuous_const
    | succ n =>
      by_cases hn : n < N
      · exact ((hv N).continuous_coord ⟨n, hn⟩).congr
          fun t ↦ (unforcedGalerkinShell_succ_of_lt hn t).symm
      · exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).congr
          fun t ↦ (unforcedGalerkinShell_succ_of_ge (not_lt.1 hn) t).symm
  have huN_nn : ∀ N k : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ uN N k t := fun N k t ht ↦ by
    cases k with
    | zero => simp [uN]
    | succ n =>
      by_cases hn : n < N
      · rw [show uN N (n + 1) t = v N t ⟨n, hn⟩ from unforcedGalerkinShell_succ_of_lt hn t]
        exact (hv N).nonneg (le_of_lt hlam) ha_nonneg ht ⟨n, hn⟩
      · simp [uN, unforcedGalerkinShell_succ_of_ge (not_lt.1 hn)]
  have huN_bd : ∀ N k : ℕ, ∀ t : ℝ, 0 ≤ t → |uN N k t| ≤ B := fun N k t ht ↦ by
    cases k with
    | zero => simp [uN, hB_nn]
    | succ n =>
      by_cases hn : n < N
      · rw [show uN N (n + 1) t = v N t ⟨n, hn⟩ from unforcedGalerkinShell_succ_of_lt hn t]
        have ha_le : ∑ i : Fin N, a (i.1 + 1) ^ 2 ≤ E₀ := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ a (m + 1) ^ 2) N]
          exact ha_l2.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
        have hsq : v N t ⟨n, hn⟩ ^ 2 ≤ E₀ := le_trans
          (Finset.single_le_sum (fun i : Fin N ↦ fun _ ↦ sq_nonneg (v N t i))
            (Finset.mem_univ (⟨n, hn⟩ : Fin N)))
          (le_trans ((hv N).sum_sq_le (le_of_lt hlam) ht) ha_le)
        simpa [B, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      · simp [uN, unforcedGalerkinShell_succ_of_ge (not_lt.1 hn), hB_nn]
  let L : ℕ → ℝ := fun n ↦
    lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * B +
      (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ))) * (2 * B ^ 2)
  have hL_nn : ∀ n : ℕ, 0 ≤ L n := fun n ↦ by
    have h1 := Real.rpow_nonneg (le_of_lt hlam) (2 * ((n + 1 : ℕ) : ℝ))
    have h2 := Real.rpow_nonneg (le_of_lt hlam) (beta * ((n + 1 : ℕ) : ℝ))
    have h3 := Real.rpow_nonneg (le_of_lt hlam) (beta * ((n + 2 : ℕ) : ℝ))
    dsimp only [L]; positivity
  obtain ⟨u, φ, hφ_mono, hu_zero, hu_cont_T, hu_unif_T, hu_pt⟩ :=
    exists_countable_horizon_subseq hL_nn huN_cont (fun _ _ ↦ rfl)
      (fun N n t ht ↦ huN_bd N (n + 1) t ht)
      (fun N n t ht s hs ↦ unforcedGalerkinShell_lipschitz_on_nonneg hlam hB_nn (hv N)
        (huN_bd N) n ht hs) a
  have hu_nn : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ u (n + 1) t := fun n t ht ↦
    ge_of_tendsto (hu_pt (n + 1) t ht) (Eventually.of_forall fun j ↦ huN_nn (φ j) (n + 1) t ht)
  have hu_bd : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → |u k t| ≤ B := fun k t ht ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hu_pt k t ht))
      (Eventually.of_forall fun j ↦ huN_bd (φ j) k t ht)
  refine ⟨u, φ, hφ_mono, fun T hT ↦ ?_, hu_nn, hu_pt⟩
  have hu_init : ∀ n : ℕ, u (n + 1) 0 = a (n + 1) := fun n ↦ by
    refine tendsto_nhds_unique (hu_pt (n + 1) 0 le_rfl) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop n] with j hj
    have hnφ : n < φ j := lt_of_lt_of_le hj (hφ_mono.id_le j)
    rw [show uN (φ j) (n + 1) 0 = v (φ j) 0 ⟨n, hnφ⟩ from unforcedGalerkinShell_succ_of_lt hnφ 0,
      (hv (φ j)).2.1 ⟨n, hnφ⟩]
  have hu_int_eq : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      u (n + 1) t = a (n + 1) + ∫ τ in (0 : ℝ)..t, dyadicRhs lam beta (fun _ _ ↦ 0) u n τ := by
    intro n t ht
    have hrhs_lim : Tendsto
        (fun j ↦ ∫ τ in (0 : ℝ)..t, dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n τ)
        atTop (𝓝 (∫ τ in (0 : ℝ)..t, dyadicRhs lam beta (fun _ _ ↦ 0) u n τ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set c₀ : ℝ := lam ^ (2 * ((n + 1 : ℕ) : ℝ))
      set c₁ : ℝ := lam ^ (beta * ((n + 1 : ℕ) : ℝ))
      set c₂ : ℝ := lam ^ (beta * ((n + 2 : ℕ) : ℝ))
      have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg (le_of_lt hlam) _
      have hc₁ : 0 ≤ c₁ := Real.rpow_nonneg (le_of_lt hlam) _
      have hc₂ : 0 ≤ c₂ := Real.rpow_nonneg (le_of_lt hlam) _
      set M_lip : ℝ := (c₀ + (c₁ + c₂) * (2 * B) + 1) * (T + 1)
      have hM_pos : 0 < M_lip := by positivity
      set δ : ℝ := ε / M_lip
      have hδ_pos : 0 < δ := div_pos hε hM_pos
      filter_upwards [hu_unif_T T hT n δ hδ_pos, hu_unif_T T hT (n + 1) δ hδ_pos,
        hu_unif_T T hT (n + 2) δ hδ_pos] with j hj0 hj1 hj2
      rw [Real.dist_eq]
      have hint_j : IntervalIntegrable
          (dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n) volume 0 t := by
        have hc : Continuous (dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n) := by
          change Continuous (fun s ↦ dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n s)
          simp_rw [dyadicRhs_def]
          exact (((continuous_const.sub (continuous_const.mul (huN_cont (φ j) (n + 1)))).add
            (continuous_const.mul ((huN_cont (φ j) n).pow 2))).sub
            ((continuous_const.mul (huN_cont (φ j) (n + 1))).mul
              (huN_cont (φ j) (n + 2))))
        exact hc.intervalIntegrable 0 t
      have hint_u : IntervalIntegrable (dyadicRhs lam beta (fun _ _ ↦ 0) u n) volume 0 t := by
        have hc0 := (hu_cont_T T hT n).mono (Icc_subset_Icc_right ht.2)
        have hc1 := (hu_cont_T T hT (n + 1)).mono (Icc_subset_Icc_right ht.2)
        have hc2 := (hu_cont_T T hT (n + 2)).mono (Icc_subset_Icc_right ht.2)
        have hc : ContinuousOn (dyadicRhs lam beta (fun _ _ ↦ 0) u n) (Icc 0 t) := by
          change ContinuousOn (fun s ↦ dyadicRhs lam beta (fun _ _ ↦ 0) u n s) (Icc 0 t)
          simp_rw [dyadicRhs_def]
          exact (((continuousOn_const.sub (continuousOn_const.mul hc1)).add
            (continuousOn_const.mul (hc0.pow 2))).sub
            ((continuousOn_const.mul hc1).mul hc2))
        exact hc.intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_sub hint_j hint_u]
      have hpt : ∀ τ ∈ Icc 0 t,
          |dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n τ -
            dyadicRhs lam beta (fun _ _ ↦ 0) u n τ| ≤
            (c₀ + (c₁ + c₂) * (2 * B) + 1) * δ := fun τ hτ ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, le_trans hτ.2 ht.2⟩
        have hrew : dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n τ -
            dyadicRhs lam beta (fun _ _ ↦ 0) u n τ =
            (-c₀ * uN (φ j) (n + 1) τ + c₁ * uN (φ j) n τ ^ 2 -
              c₂ * uN (φ j) (n + 1) τ * uN (φ j) (n + 2) τ) -
            (-c₀ * u (n + 1) τ + c₁ * u n τ ^ 2 -
              c₂ * u (n + 1) τ * u (n + 2) τ) := by
          simp only [dyadicRhs_def, c₀, c₁, c₂]; ring
        rw [hrew]
        have hq := abs_dyadic_quad_diff_le hc₀ hc₁ hc₂ hB_nn (le_of_lt hδ_pos)
          (huN_bd (φ j) n τ hτ.1) (huN_bd (φ j) (n + 2) τ hτ.1)
          (hu_bd n τ hτ.1) (hu_bd (n + 1) τ hτ.1)
          (le_of_lt (hj0 τ hτT)) (le_of_lt (hj1 τ hτT)) (le_of_lt (hj2 τ hτT))
        linarith
      calc |∫ τ in (0 : ℝ)..t, (dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n τ -
              dyadicRhs lam beta (fun _ _ ↦ 0) u n τ)|
          ≤ ∫ τ in (0 : ℝ)..t,
              |dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n τ -
                dyadicRhs lam beta (fun _ _ ↦ 0) u n τ| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ _ in (0 : ℝ)..t, ((c₀ + (c₁ + c₂) * (2 * B) + 1) * δ) :=
            intervalIntegral.integral_mono_on ht.1 (hint_j.sub hint_u).abs
              intervalIntegrable_const hpt
        _ = t * ((c₀ + (c₁ + c₂) * (2 * B) + 1) * δ) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ < (T + 1) * ((c₀ + (c₁ + c₂) * (2 * B) + 1) * δ) :=
            mul_lt_mul_of_pos_right (by linarith [ht.2]) (by positivity)
        _ = ε := by dsimp only [δ, M_lip]; field_simp [ne_of_gt hM_pos]
    have hrhs_tend : Tendsto
        (fun j ↦ a (n + 1) + ∫ τ in (0 : ℝ)..t, dyadicRhs lam beta (fun _ _ ↦ 0) (uN (φ j)) n τ)
        atTop (𝓝 (a (n + 1) + ∫ τ in (0 : ℝ)..t, dyadicRhs lam beta (fun _ _ ↦ 0) u n τ)) :=
      tendsto_const_nhds.add hrhs_lim
    refine tendsto_nhds_unique (hu_pt (n + 1) t ht.1) (hrhs_tend.congr' ?_)
    filter_upwards [eventually_gt_atTop n] with j hj
    have hnφ : n < φ j := lt_of_lt_of_le hj (hφ_mono.id_le j)
    rw [show uN (φ j) (n + 1) t = v (φ j) t ⟨n, hnφ⟩ from unforcedGalerkinShell_succ_of_lt hnφ t,
      (hv (φ j)).integral_eq ⟨n, hnφ⟩ ht.1]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦
      (unforcedGalerkinField_eq_dyadicRhs lam beta (φ j) (v (φ j)) ⟨n, hnφ⟩ τ).symm
  have hu_sol : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u := by
    refine ⟨fun t _ ↦ hu_zero t, fun n ↦ ?_, hu_init, hu_int_eq⟩
    have hrhs_cont : ContinuousOn (dyadicRhs lam beta (fun _ _ ↦ 0) u n) (Icc 0 T) := by
      change ContinuousOn (fun s ↦ dyadicRhs lam beta (fun _ _ ↦ 0) u n s) (Icc 0 T)
      simp_rw [dyadicRhs_def]
      exact (((continuousOn_const.sub (continuousOn_const.mul (hu_cont_T T hT (n + 1)))).add
        (continuousOn_const.mul ((hu_cont_T T hT n).pow 2))).sub
        ((continuousOn_const.mul (hu_cont_T T hT (n + 1))).mul (hu_cont_T T hT (n + 2))))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hrhs_cont
    have hlp : MemLp (dyadicRhs lam beta (fun _ _ ↦ 0) u n) 2 (volume.restrict (Ioc 0 T)) := by
      refine MemLp.of_bound
        ((hrhs_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x (Ioc_subset_Icc_self hx)
    refine ⟨dyadicRhs lam beta (fun _ _ ↦ 0) u n, hlp, fun t ht ↦ ?_⟩
    rw [hu_init n]
    exact hu_int_eq n t ht
  have hpartial_energy : ∀ (M : ℕ) {t : ℝ}, t ∈ Icc 0 T →
      ∑ m ∈ Finset.range M,
        (u (m + 1) t ^ 2 +
          2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2) ≤ E₀ := by
    intro M t ht
    have hsq_int_lim : ∀ m : ℕ,
        Tendsto (fun j ↦ ∫ τ in (0 : ℝ)..t, uN (φ j) (m + 1) τ ^ 2)
          atTop (𝓝 (∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2)) := fun m ↦ by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hden_pos : 0 < 2 * (B + 1) * (T + 1) := by positivity
      set δ : ℝ := ε / (2 * (B + 1) * (T + 1))
      filter_upwards [hu_unif_T T hT (m + 1) δ (div_pos hε hden_pos)] with j hj
      rw [Real.dist_eq]
      have h1 : IntervalIntegrable (fun τ ↦ uN (φ j) (m + 1) τ ^ 2) volume 0 t :=
        ((continuous_const_mul_sq 1 (huN_cont (φ j) (m + 1))).congr
          fun τ ↦ one_mul _).intervalIntegrable 0 t
      have h2 : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2) volume 0 t :=
        ((((hu_cont_T T hT (m + 1)).mono (Icc_subset_Icc_right ht.2)).pow 2).congr
          fun τ _ ↦ rfl).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_sub h1 h2]
      have hpt : ∀ τ ∈ Icc 0 t, |uN (φ j) (m + 1) τ ^ 2 - u (m + 1) τ ^ 2| ≤
          2 * (B + 1) * δ := fun τ hτ ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, le_trans hτ.2 ht.2⟩
        rw [show uN (φ j) (m + 1) τ ^ 2 - u (m + 1) τ ^ 2 =
          (uN (φ j) (m + 1) τ - u (m + 1) τ) * (uN (φ j) (m + 1) τ + u (m + 1) τ) by ring,
          abs_mul]
        have hsum : |uN (φ j) (m + 1) τ + u (m + 1) τ| ≤ 2 * (B + 1) := by
          linarith [abs_add_le (uN (φ j) (m + 1) τ) (u (m + 1) τ),
            huN_bd (φ j) (m + 1) τ hτ.1, hu_bd (m + 1) τ hτ.1]
        nlinarith [le_of_lt (hj τ hτT), abs_nonneg (uN (φ j) (m + 1) τ - u (m + 1) τ),
          abs_nonneg (uN (φ j) (m + 1) τ + u (m + 1) τ)]
      calc |∫ τ in (0 : ℝ)..t, (uN (φ j) (m + 1) τ ^ 2 - u (m + 1) τ ^ 2)|
          ≤ ∫ _ in (0 : ℝ)..t, (2 * (B + 1) * δ) :=
            le_trans (intervalIntegral.abs_integral_le_integral_abs ht.1)
              (intervalIntegral.integral_mono_on ht.1 (h1.sub h2).abs intervalIntegrable_const hpt)
        _ = t * (2 * (B + 1) * δ) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ < (T + 1) * (2 * (B + 1) * δ) :=
            mul_lt_mul_of_pos_right (by linarith [ht.2]) (by positivity)
        _ = ε := by dsimp only [δ]; field_simp [ne_of_gt hden_pos]
    have hsum_lim : Tendsto (fun j ↦ ∑ m ∈ Finset.range M,
        (uN (φ j) (m + 1) t ^ 2 +
          2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, uN (φ j) (m + 1) τ ^ 2))
        atTop (𝓝 (∑ m ∈ Finset.range M,
          (u (m + 1) t ^ 2 +
            2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2))) :=
      tendsto_sum_finset (Finset.range M) fun m _ ↦
        ((hu_pt (m + 1) t ht.1).pow 2).add ((hsq_int_lim m).const_mul _)
    refine le_of_tendsto hsum_lim ?_
    filter_upwards [eventually_ge_atTop M] with j hj
    have hMφ : M ≤ φ j := le_trans hj (hφ_mono.id_le j)
    let g_mode : ℕ → ℝ := fun m ↦
      if hm : m < φ j then
        v (φ j) t ⟨m, hm⟩ ^ 2 +
          2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, v (φ j) τ ⟨m, hm⟩ ^ 2
      else 0
    have h1 : ∑ m ∈ Finset.range M,
        (uN (φ j) (m + 1) t ^ 2 +
          2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, uN (φ j) (m + 1) τ ^ 2) =
        ∑ m ∈ Finset.range M, g_mode m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmφ : m < φ j := lt_of_lt_of_le (Finset.mem_range.1 hm) hMφ
      dsimp only [g_mode]
      simp only [hmφ, ↓reduceDIte]
      rw [show uN (φ j) (m + 1) t = v (φ j) t ⟨m, hmφ⟩ from unforcedGalerkinShell_succ_of_lt hmφ t]
      congr 2
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [show uN (φ j) (m + 1) τ = v (φ j) τ ⟨m, hmφ⟩ from
          unforcedGalerkinShell_succ_of_lt hmφ τ]
    have h2 : ∑ m ∈ Finset.range (φ j), g_mode m =
        (∑ i : Fin (φ j), v (φ j) t i ^ 2) +
          2 * ∑ i : Fin (φ j),
            lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, v (φ j) τ i ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range g_mode (φ j)]
      have hfin : ∑ i : Fin (φ j), g_mode i.1 =
          ∑ i : Fin (φ j), (v (φ j) t i ^ 2 +
            2 * (lam ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) *
              ∫ τ in (0 : ℝ)..t, v (φ j) τ i ^ 2)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [g_mode]; simp only [i.2, ↓reduceDIte]; ring
      rw [hfin, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hle_full : ∑ m ∈ Finset.range M, g_mode m ≤ ∑ m ∈ Finset.range (φ j), g_mode m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMφ) fun m _ _ ↦ ?_
      dsimp only [g_mode]
      by_cases hm : m < φ j
      · simp only [hm, ↓reduceDIte]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two
          (Real.rpow_nonneg (le_of_lt hlam) _))
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _))
      · simp [hm]
    have ha_le : ∑ i : Fin (φ j), a (i.1 + 1) ^ 2 ≤ E₀ := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ a (m + 1) ^ 2) (φ j)]
      exact ha_l2.sum_le_tsum (Finset.range (φ j)) fun _ _ ↦ sq_nonneg _
    linarith [(hv (φ j)).energy_identity ht.1]
  refine ⟨hu_sol, ⟨E₀, fun t ht ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
  · have hsum_range : ∀ M : ℕ, ∑ m ∈ Finset.range M, u (m + 1) t ^ 2 ≤ E₀ := fun M ↦
      le_trans (Finset.sum_le_sum fun m _ ↦ le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (le_of_lt hlam) _))
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)))
        (hpartial_energy M ht)
    have hsum : Summable (fun m : ℕ ↦ u (m + 1) t ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_range
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hsum_range⟩
  · have hsum_range : ∀ M : ℕ,
        ∑ m ∈ Finset.range M,
          lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2) ≤ E₀ / 2 :=
      fun M ↦ by
        have h2 := hpartial_energy M ⟨hT, le_rfl⟩
        have hle : 2 * ∑ m ∈ Finset.range M,
            lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2) ≤ E₀ := by
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum fun m _ ↦ ?_) h2
          linarith [sq_nonneg (u (m + 1) T)]
        linarith
    exact summable_of_sum_range_le
      (fun m ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _)
        (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))
      hsum_range
  · have hterm_nn : ∀ m : ℕ, 0 ≤ u (m + 1) t ^ 2 +
        2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2 := fun m ↦
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg (le_of_lt hlam) _))
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _))
    have hsum_lhs : Summable (fun m : ℕ ↦ u (m + 1) t ^ 2 +
        2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2) :=
      summable_of_sum_range_le hterm_nn fun M ↦ hpartial_energy M ht
    calc ∑' m : ℕ, (u (m + 1) t ^ 2 +
            2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (m + 1) τ ^ 2)
        ≤ E₀ := hsum_lhs.tsum_le_of_sum_range_le fun M ↦ hpartial_energy M ht
      _ = ∑' m : ℕ, (a (m + 1) ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, 0 * u (m + 1) τ) := by simp [E₀]

end DyadicModel

end
