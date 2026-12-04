module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Autonomous Backward Compositions and the Backward Contraction Principle

This module develops non-autonomous forward and backward compositions of sequences of self-maps on
sets and metric spaces, together with the backward contraction mapping principle and deterministic
constant-contraction separation witnesses:

1. **Forward and backward sequence iterates** (`PaperLib.Dynamics.forwardSeqIter`,
   `PaperLib.Dynamics.backwardSeqIter`): recursive definitions `T_{n-1} ∘ ⋯ ∘ T_0` and
   `T_0 ∘ ⋯ ∘ T_{n-1}`, left-peeling and index-splitting identities, and inductive Lipschitz bounds
   along compositions of uniform contractions.
2. **Backward contraction principle**
   (`PaperLib.Dynamics.exists_tendsto_backwardSeqIter_of_contractingWith`,
   `PaperLib.Dynamics.backwardSeqIterLimit`): for any sequence `{T_i}` of uniform contractions on a
   complete metric space with common contraction constant `0 ≤ k < 1` and bounded displacement
   `∃ θ₀ D, ∀ i, dist θ₀ (T i θ₀) < D`, the backward iterates `T_0 ∘ ⋯ ∘ T_{n-1} (θ)` converge
   for every initial point `θ` to a common limit `θ*` at exponential rate
   `dist θ* (backwardSeqIter T n θ) ≤ C * k ^ n`.
3. **Deterministic constant-contraction separation**: backward iterates of arbitrary sequences of
   constant maps stabilize after one step at the first map's value, whereas forward iterates track
   the latest map's value and diverge whenever two distinct values occur infinitely often.

## Main definitions

- `PaperLib.Dynamics.forwardSeqIter`, `PaperLib.Dynamics.backwardSeqIter`: forward and backward
  non-autonomous sequence iterates.
- `PaperLib.Dynamics.backwardSeqIterLimit`: canonical limit of backward iterates of a sequence of
  uniform contractions.

## Main results

- `PaperLib.Dynamics.forwardSeqIter_def`, `PaperLib.Dynamics.backwardSeqIter_def`,
  `PaperLib.Dynamics.forwardSeqIter_zero`, `PaperLib.Dynamics.forwardSeqIter_succ`,
  `PaperLib.Dynamics.backwardSeqIter_zero`, `PaperLib.Dynamics.backwardSeqIter_succ`,
  `PaperLib.Dynamics.backwardSeqIter_succ_left`, `PaperLib.Dynamics.backwardSeqIter_add`,
  `PaperLib.Dynamics.forwardSeqIter_add`: recursion, left-peeling, and splitting identities.
- `PaperLib.Dynamics.dist_backwardSeqIter_le`,
  `PaperLib.Dynamics.dist_self_apply_le_of_exists_bound`,
  `PaperLib.Dynamics.dist_self_backwardSeqIter_le`,
  `PaperLib.Dynamics.dist_backwardSeqIter_add_le`: inductive Lipschitz and Cauchy estimates.
- `PaperLib.Dynamics.exists_tendsto_backwardSeqIter_of_contractingWith`,
  `PaperLib.Dynamics.tendsto_backwardSeqIterLimit`,
  `PaperLib.Dynamics.dist_backwardSeqIterLimit_le`,
  `PaperLib.Dynamics.eq_backwardSeqIterLimit_of_tendsto`: the backward contraction mapping
  principle and quantitative exponential convergence.
- `PaperLib.Dynamics.lipschitzWith_const_zero`, `PaperLib.Dynamics.backwardSeqIter_const_seq`,
  `PaperLib.Dynamics.forwardSeqIter_const_seq`,
  `PaperLib.Dynamics.not_tendsto_forwardSeqIter_const_of_frequently`: constant-contraction
  separation witnesses.

## References

* P. Diaconis and D. Freedman, *Iterated random functions*, SIAM Review **41** (1999), no. 1,
  45–76, doi:10.1137/S0036144598338446.
* G. Letac, *A contraction principle for certain Markov chains and its applications*, in
  *Random Matrices and Their Applications*, Contemp. Math. **50**, Amer. Math. Soc., 1986,
  263–273, doi:10.1090/conm/050/841098.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, doi:10.1017/CBO9780511809187.
-/

public section

open Filter Topology
open scoped BigOperators

namespace PaperLib.Dynamics

section SequenceIterates

variable {α : Type*}

/-- Forward non-autonomous iterate `T (n - 1) (... (T 0 x))` of a sequence of self-maps
`T : ℕ → α → α`. -/
def forwardSeqIter (T : ℕ → α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => T n (forwardSeqIter T n x)

/-- Backward non-autonomous iterate `T 0 (T 1 (... (T (n - 1) x)))` of a sequence of self-maps
`T : ℕ → α → α`. -/
def backwardSeqIter (T : ℕ → α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => backwardSeqIter T n (T n x)

/-- Definitional recursion identity for `PaperLib.Dynamics.forwardSeqIter`. -/
theorem forwardSeqIter_def (T : ℕ → α → α) (n : ℕ) (x : α) :
    forwardSeqIter T n x = Nat.rec x (fun k y ↦ T k y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [forwardSeqIter, ih]

/-- Definitional recursion identity for `PaperLib.Dynamics.backwardSeqIter`. -/
theorem backwardSeqIter_def (T : ℕ → α → α) (n : ℕ) (x : α) :
    backwardSeqIter T n x = Nat.rec (fun y : α ↦ y) (fun k f y ↦ f (T k y)) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [backwardSeqIter, ih]

@[simp, grind =]
lemma forwardSeqIter_zero (T : ℕ → α → α) (x : α) : forwardSeqIter T 0 x = x := by rfl

@[simp, grind =]
lemma forwardSeqIter_succ (T : ℕ → α → α) (n : ℕ) (x : α) :
    forwardSeqIter T (n + 1) x = T n (forwardSeqIter T n x) := by rfl

@[simp, grind =]
lemma backwardSeqIter_zero (T : ℕ → α → α) (x : α) : backwardSeqIter T 0 x = x := by rfl

@[simp, grind =]
lemma backwardSeqIter_succ (T : ℕ → α → α) (n : ℕ) (x : α) :
    backwardSeqIter T (n + 1) x = backwardSeqIter T n (T n x) := by rfl

/-- Left-peeling identity for backward iterates: `T_0 ∘ ⋯ ∘ T_n (x) = T_0 (T_1 ∘ ⋯ ∘ T_n (x))`. -/
theorem backwardSeqIter_succ_left (T : ℕ → α → α) (n : ℕ) (x : α) :
    backwardSeqIter T (n + 1) x = T 0 (backwardSeqIter (fun k ↦ T (k + 1)) n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [backwardSeqIter_succ, ih (T (n + 1) x)]
    rfl

/-- Splitting a forward iterate across `m + n` steps into an `m`-step prefix followed by an
`n`-step shifted suffix. -/
theorem forwardSeqIter_add (T : ℕ → α → α) (m n : ℕ) (x : α) :
    forwardSeqIter T (m + n) x = forwardSeqIter (fun k ↦ T (m + k)) n (forwardSeqIter T m x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, forwardSeqIter_succ, forwardSeqIter_succ, ih]

/-- Splitting a backward iterate across `m + n` steps into an `m`-step outer prefix applied to an
`n`-step shifted inner suffix. -/
theorem backwardSeqIter_add (T : ℕ → α → α) (m n : ℕ) (x : α) :
    backwardSeqIter T (m + n) x =
      backwardSeqIter T m (backwardSeqIter (fun k ↦ T (m + k)) n x) := by
  induction m generalizing T x with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, backwardSeqIter_succ_left, backwardSeqIter_succ_left,
      ih (fun k ↦ T (k + 1)) x]
    simp only [Nat.add_assoc, Nat.add_comm 1]

end SequenceIterates

section ContractionPrinciple

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- An `n`-fold backward composition of `k`-Lipschitz self-maps is `k ^ n`-Lipschitz. -/
theorem dist_backwardSeqIter_le (T : ℕ → Ω → Ω) {k : ℝ} (hk : 0 ≤ k)
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y) (n : ℕ) (x y : Ω) :
    dist (backwardSeqIter T n x) (backwardSeqIter T n y) ≤ k ^ n * dist x y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [backwardSeqIter_succ, backwardSeqIter_succ, pow_succ, mul_assoc]
    exact (ih (T n x) (T n y)).trans
      (mul_le_mul_of_nonneg_left (hcontract n x y) (pow_nonneg hk n))

/-- Uniform orbit displacement at a single basepoint `θ₀` implies uniform orbit displacement at
every point `x` with bound `D + (1 + k) * dist θ₀ x`. -/
theorem dist_self_apply_le_of_exists_bound (T : ℕ → Ω → Ω) {k : ℝ}
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y) {θ₀ : Ω} {D : ℝ}
    (hbound : ∀ i, dist θ₀ (T i θ₀) ≤ D) (x : Ω) (i : ℕ) :
    dist x (T i x) ≤ D + (1 + k) * dist θ₀ x := by
  calc
    dist x (T i x)
        ≤ dist x θ₀ + dist θ₀ (T i θ₀) + dist (T i θ₀) (T i x) :=
      dist_triangle4 x θ₀ (T i θ₀) (T i x)
    _ ≤ dist θ₀ x + D + k * dist θ₀ x := by
      rw [dist_comm x θ₀]
      gcongr
      · exact hbound i
      · exact hcontract i θ₀ x
    _ = D + (1 + k) * dist θ₀ x := by ring

/-- Telescoping geometric bound on `dist x (backwardSeqIter T n x)` when `dist x (T i x) ≤ M` for
all `i`. -/
theorem dist_self_backwardSeqIter_le (T : ℕ → Ω → Ω) {k : ℝ} (hk : 0 ≤ k)
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y) {x : Ω} {M : ℝ}
    (hx : ∀ i, dist x (T i x) ≤ M) (n : ℕ) :
    dist x (backwardSeqIter T n x) ≤ M * ∑ j ∈ Finset.range n, k ^ j := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    rw [backwardSeqIter_succ_left]
    have hshift_contract : ∀ i a b, dist (T (i + 1) a) (T (i + 1) b) ≤ k * dist a b :=
      fun i a b ↦ hcontract (i + 1) a b
    have hshift_x : ∀ i, dist x (T (i + 1) x) ≤ M := fun i ↦ hx (i + 1)
    have htail := ih (fun i ↦ T (i + 1)) hshift_contract hshift_x
    have hsum :
        k * (M * ∑ j ∈ Finset.range n, k ^ j) = M * ∑ j ∈ Finset.range n, k ^ (j + 1) := by
      rw [mul_left_comm k M]
      congr 1
      rw [Finset.mul_sum]
      simp_rw [pow_succ']
    calc
      dist x (T 0 (backwardSeqIter (fun i ↦ T (i + 1)) n x))
          ≤ dist x (T 0 x) + dist (T 0 x) (T 0 (backwardSeqIter (fun i ↦ T (i + 1)) n x)) :=
        dist_triangle _ _ _
      _ ≤ M + k * dist x (backwardSeqIter (fun i ↦ T (i + 1)) n x) := by
        gcongr
        · exact hx 0
        · exact hcontract 0 x _
      _ ≤ M + k * (M * ∑ j ∈ Finset.range n, k ^ j) := by
        gcongr
      _ = M * ((1 : ℝ) + ∑ j ∈ Finset.range n, k ^ (j + 1)) := by
        rw [hsum, mul_add, mul_one]
      _ = M * ∑ j ∈ Finset.range (n + 1), k ^ j := by
        rw [Finset.sum_range_succ', pow_zero, add_comm (1 : ℝ)]

/-- Cauchy-pair distance estimate between `backwardSeqIter T n x` and `backwardSeqIter T (n + r) x`
for `0 ≤ k < 1`. -/
theorem dist_backwardSeqIter_add_le (T : ℕ → Ω → Ω) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y) {x : Ω} {M : ℝ}
    (hM : 0 ≤ M) (hx : ∀ i, dist x (T i x) ≤ M) (n r : ℕ) :
    dist (backwardSeqIter T n x) (backwardSeqIter T (n + r) x) ≤ (M / (1 - k)) * k ^ n := by
  rw [backwardSeqIter_add]
  have h1 : dist (backwardSeqIter T n x)
      (backwardSeqIter T n (backwardSeqIter (fun j ↦ T (n + j)) r x)) ≤
      k ^ n * dist x (backwardSeqIter (fun j ↦ T (n + j)) r x) :=
    dist_backwardSeqIter_le T hk0 hcontract n x _
  have h2 : dist x (backwardSeqIter (fun j ↦ T (n + j)) r x) ≤
      M * ∑ j ∈ Finset.range r, k ^ j :=
    dist_self_backwardSeqIter_le (fun j ↦ T (n + j)) hk0 (fun j ↦ hcontract (n + j))
      (fun j ↦ hx (n + j)) r
  have h3 : ∑ j ∈ Finset.range r, k ^ j ≤ (1 - k)⁻¹ := by
    have hgeom : ∑ j ∈ Finset.range r, k ^ j = (1 - k ^ r) / (1 - k) := by
      rw [geom_sum_eq hk1.ne r, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hgeom, div_eq_mul_inv]
    have hpow_le : 1 - k ^ r ≤ 1 := sub_le_self 1 (pow_nonneg hk0 r)
    exact mul_le_of_le_one_left (inv_nonneg.2 (sub_nonneg.2 hk1.le)) hpow_le
  calc
    dist (backwardSeqIter T n x)
        (backwardSeqIter T n (backwardSeqIter (fun j ↦ T (n + j)) r x))
        ≤ k ^ n * (M * (1 - k)⁻¹) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 hM)) (pow_nonneg hk0 n))
    _ = (M / (1 - k)) * k ^ n := by ring

end ContractionPrinciple

section CompleteContractionPrinciple

/-- **Backward Contraction Mapping Principle.**
Let `T : ℕ → Ω → Ω` be a sequence of uniform contractions on a complete metric space `Ω` with
common Lipschitz constant `0 ≤ k < 1`. Suppose there exist `θ₀ : Ω` and `D : ℝ` such that
`dist θ₀ (T i θ₀) < D` for all `i : ℕ`. Then there exists a unique point `θ* : Ω` such that for
every `θ : Ω`, the backward iterates `T_0 ∘ ⋯ ∘ T_{n-1} (θ)` converge to `θ*` as `n → ∞`, and
there exists `C : ℝ` (depending on `θ`) such that `dist θ* (backwardSeqIter T n θ) ≤ C * k ^ n` for
all `n : ℕ`. -/
theorem exists_tendsto_backwardSeqIter_of_contractingWith {Ω : Type*} [MetricSpace Ω]
    [CompleteSpace Ω] (T : ℕ → Ω → Ω) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y)
    (hbound : ∃ θ₀ : Ω, ∃ D : ℝ, ∀ i, dist θ₀ (T i θ₀) < D) :
    ∃ θ_star : Ω, ∀ θ : Ω,
      Tendsto (fun n ↦ backwardSeqIter T n θ) atTop (𝓝 θ_star) ∧
      ∃ C : ℝ, ∀ n : ℕ, dist θ_star (backwardSeqIter T n θ) ≤ C * k ^ n := by
  obtain ⟨θ₀, D, hD⟩ := hbound
  have hD_le : ∀ i, dist θ₀ (T i θ₀) ≤ D := fun i ↦ (hD i).le
  have hD_nonneg : 0 ≤ D := dist_nonneg.trans (hD 0).le
  have hlim_each : ∀ θ : Ω, ∃ l : Ω,
      Tendsto (fun n ↦ backwardSeqIter T n θ) atTop (𝓝 l) ∧
      dist l (backwardSeqIter T 0 θ) ≤ (D + (1 + k) * dist θ₀ θ) / (1 - k) ∧
      ∀ n : ℕ, dist l (backwardSeqIter T n θ) ≤
        ((D + (1 + k) * dist θ₀ θ) / (1 - k)) * k ^ n := by
    intro θ
    set M := D + (1 + k) * dist θ₀ θ
    have hM_nonneg : 0 ≤ M := add_nonneg hD_nonneg (mul_nonneg (by linarith) dist_nonneg)
    have hM : ∀ i, dist θ (T i θ) ≤ M :=
      dist_self_apply_le_of_exists_bound T hcontract hD_le θ
    have hcauchy : CauchySeq (fun n ↦ backwardSeqIter T n θ) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htend0 : Tendsto (fun n ↦ (M / (1 - k)) * k ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).const_mul (M / (1 - k))
      obtain ⟨N, hN⟩ := (htend0.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]
        exact this n hn m hm (le_of_not_ge hmn)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h1 := dist_backwardSeqIter_add_le T hk0 hk1 hcontract hM_nonneg hM m r
      have h2 : (M / (1 - k)) * k ^ m ≤ (M / (1 - k)) * k ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hk0 hk1.le hm)
          (div_nonneg hM_nonneg (sub_nonneg.2 hk1.le))
      exact (h1.trans h2).trans_lt (hN N le_rfl)
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨l, hl, ?_, fun n ↦ ?_⟩
    · have hle : ∀ r : ℕ, dist (backwardSeqIter T 0 θ) (backwardSeqIter T (r + 0) θ) ≤
          (M / (1 - k)) * k ^ 0 := by
        intro r
        rw [Nat.add_comm r 0]
        exact dist_backwardSeqIter_add_le T hk0 hk1 hcontract hM_nonneg hM 0 r
      have htend : Tendsto (fun r ↦ dist (backwardSeqIter T 0 θ) (backwardSeqIter T (r + 0) θ))
          atTop (𝓝 (dist (backwardSeqIter T 0 θ) l)) :=
        tendsto_const_nhds.dist (hl.comp (tendsto_add_atTop_nat 0))
      have hle' := le_of_tendsto htend (Eventually.of_forall hle)
      simpa [dist_comm] using hle'
    · have hle : ∀ r : ℕ, dist (backwardSeqIter T n θ) (backwardSeqIter T (r + n) θ) ≤
          (M / (1 - k)) * k ^ n := by
        intro r
        rw [Nat.add_comm r n]
        exact dist_backwardSeqIter_add_le T hk0 hk1 hcontract hM_nonneg hM n r
      have htend : Tendsto (fun r ↦ dist (backwardSeqIter T n θ) (backwardSeqIter T (r + n) θ))
          atTop (𝓝 (dist (backwardSeqIter T n θ) l)) :=
        tendsto_const_nhds.dist (hl.comp (tendsto_add_atTop_nat n))
      have hle' := le_of_tendsto htend (Eventually.of_forall hle)
      rwa [dist_comm] at hle'
  choose L hL_tendsto _ hL_rate using hlim_each
  refine ⟨L θ₀, fun θ ↦ ⟨?_, ⟨(D + (1 + k) * dist θ₀ θ) / (1 - k), fun n ↦ ?_⟩⟩⟩
  · have hdiff : Tendsto (fun n ↦ dist (backwardSeqIter T n θ) (backwardSeqIter T n θ₀))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_backwardSeqIter_le T hk0 hcontract n θ θ₀) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const (dist θ θ₀)
    have hdiff_lim : Tendsto (fun n ↦ dist (backwardSeqIter T n θ) (backwardSeqIter T n θ₀))
        atTop (𝓝 (dist (L θ) (L θ₀))) :=
      (hL_tendsto θ).dist (hL_tendsto θ₀)
    have heq : L θ = L θ₀ := dist_eq_zero.1 (tendsto_nhds_unique hdiff_lim hdiff)
    rw [← heq]
    exact hL_tendsto θ
  · have hdiff : Tendsto (fun n ↦ dist (backwardSeqIter T n θ) (backwardSeqIter T n θ₀))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_backwardSeqIter_le T hk0 hcontract n θ θ₀) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const (dist θ θ₀)
    have hdiff_lim : Tendsto (fun n ↦ dist (backwardSeqIter T n θ) (backwardSeqIter T n θ₀))
        atTop (𝓝 (dist (L θ) (L θ₀))) :=
      (hL_tendsto θ).dist (hL_tendsto θ₀)
    have heq : L θ = L θ₀ := dist_eq_zero.1 (tendsto_nhds_unique hdiff_lim hdiff)
    rw [← heq]
    exact hL_rate θ n

private theorem exists_backwardSeqIterLimit_witness {Ω : Type*} [MetricSpace Ω] [Nonempty Ω]
    (T : ℕ → Ω → Ω) :
    ∃ θ_star : Ω, (∀ θ : Ω, Tendsto (fun n ↦ backwardSeqIter T n θ) atTop (𝓝 θ_star)) ∨
      ¬ ∃ l : Ω, ∀ θ : Ω, Tendsto (fun n ↦ backwardSeqIter T n θ) atTop (𝓝 l) := by
  by_cases h : ∃ l : Ω, ∀ θ : Ω, Tendsto (fun n ↦ backwardSeqIter T n θ) atTop (𝓝 l)
  · exact ⟨Classical.choose h, Or.inl (Classical.choose_spec h)⟩
  · exact ⟨Classical.arbitrary Ω, Or.inr h⟩

/-- Canonical limit of backward iterates of a sequence of contractions `T : ℕ → Ω → Ω`. -/
noncomputable def backwardSeqIterLimit {Ω : Type*} [MetricSpace Ω] [Nonempty Ω]
    (T : ℕ → Ω → Ω) : Ω :=
  Classical.choose (exists_backwardSeqIterLimit_witness T)

/-- Every backward orbit converges to `PaperLib.Dynamics.backwardSeqIterLimit T` under the
hypotheses of the backward contraction principle. -/
theorem tendsto_backwardSeqIterLimit {Ω : Type*} [MetricSpace Ω] [CompleteSpace Ω] [Nonempty Ω]
    (T : ℕ → Ω → Ω) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y)
    (hbound : ∃ θ₀ : Ω, ∃ D : ℝ, ∀ i, dist θ₀ (T i θ₀) < D) (θ : Ω) :
    Tendsto (fun n ↦ backwardSeqIter T n θ) atTop (𝓝 (backwardSeqIterLimit T)) := by
  have hex : ∃ θ_star : Ω, ∀ θ' : Ω,
      Tendsto (fun n ↦ backwardSeqIter T n θ') atTop (𝓝 θ_star) := by
    obtain ⟨θ_star, h⟩ :=
      exists_tendsto_backwardSeqIter_of_contractingWith T hk0 hk1 hcontract hbound
    exact ⟨θ_star, fun θ' ↦ (h θ').1⟩
  rw [backwardSeqIterLimit]
  exact (Classical.choose_spec (exists_backwardSeqIterLimit_witness T)).resolve_right
    (not_not.2 hex) θ

/-- Uniqueness of the backward iterate limit: any limit of `backwardSeqIter T n θ` equals
`PaperLib.Dynamics.backwardSeqIterLimit T`. -/
theorem eq_backwardSeqIterLimit_of_tendsto {Ω : Type*} [MetricSpace Ω] [CompleteSpace Ω]
    [Nonempty Ω] (T : ℕ → Ω → Ω) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y)
    (hbound : ∃ θ₀ : Ω, ∃ D : ℝ, ∀ i, dist θ₀ (T i θ₀) < D) {θ l : Ω}
    (hl : Tendsto (fun n ↦ backwardSeqIter T n θ) atTop (𝓝 l)) :
    l = backwardSeqIterLimit T :=
  tendsto_nhds_unique hl (tendsto_backwardSeqIterLimit T hk0 hk1 hcontract hbound θ)

/-- Quantitative exponential rate bound to `PaperLib.Dynamics.backwardSeqIterLimit T`. -/
theorem dist_backwardSeqIterLimit_le {Ω : Type*} [MetricSpace Ω] [CompleteSpace Ω] [Nonempty Ω]
    (T : ℕ → Ω → Ω) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontract : ∀ i x y, dist (T i x) (T i y) ≤ k * dist x y)
    {θ₀ : Ω} {D : ℝ} (hbound : ∀ i, dist θ₀ (T i θ₀) < D) (θ : Ω) (n : ℕ) :
    dist (backwardSeqIterLimit T) (backwardSeqIter T n θ) ≤
      ((D + (1 + k) * dist θ₀ θ) / (1 - k)) * k ^ n := by
  have hD_le : ∀ i, dist θ₀ (T i θ₀) ≤ D := fun i ↦ (hbound i).le
  have hD_nonneg : 0 ≤ D := dist_nonneg.trans (hbound 0).le
  set M := D + (1 + k) * dist θ₀ θ
  have hM_nonneg : 0 ≤ M := add_nonneg hD_nonneg (mul_nonneg (by linarith) dist_nonneg)
  have hM : ∀ i, dist θ (T i θ) ≤ M :=
    dist_self_apply_le_of_exists_bound T hcontract hD_le θ
  have hle : ∀ r : ℕ, dist (backwardSeqIter T n θ) (backwardSeqIter T (r + n) θ) ≤
      (M / (1 - k)) * k ^ n := by
    intro r
    rw [Nat.add_comm r n]
    exact dist_backwardSeqIter_add_le T hk0 hk1 hcontract hM_nonneg hM n r
  have hl := tendsto_backwardSeqIterLimit T hk0 hk1 hcontract ⟨θ₀, D, hbound⟩ θ
  have htend : Tendsto (fun r ↦ dist (backwardSeqIter T n θ) (backwardSeqIter T (r + n) θ))
      atTop (𝓝 (dist (backwardSeqIter T n θ) (backwardSeqIterLimit T))) :=
    tendsto_const_nhds.dist (hl.comp (tendsto_add_atTop_nat n))
  have hle' := le_of_tendsto htend (Eventually.of_forall hle)
  rwa [dist_comm] at hle'

end CompleteContractionPrinciple

section ConstantContractionSeparation

/-- Every constant self-map on a pseudometric space is a `0`-Lipschitz uniform contraction. -/
theorem lipschitzWith_const_zero {Ω : Type*} [PseudoMetricSpace Ω] (c : Ω) :
    LipschitzWith 0 (fun _ : Ω ↦ c) :=
  LipschitzWith.const c

/-- For a sequence of constant maps `T_i(x) = c_i`, every positive-step backward iterate equals
`c 0`. -/
theorem backwardSeqIter_const_seq {α : Type*} (c : ℕ → α) (n : ℕ) (x : α) :
    backwardSeqIter (fun i _ ↦ c i) (n + 1) x = c 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [backwardSeqIter_succ]
    exact ih (c (n + 1))

/-- For a sequence of constant maps `T_i(x) = c_i`, the `(n + 1)`-th forward iterate equals
`c n`. -/
theorem forwardSeqIter_const_seq {α : Type*} (c : ℕ → α) (n : ℕ) (x : α) :
    forwardSeqIter (fun i _ ↦ c i) (n + 1) x = c n := by rfl

/-- If a sequence of constant maps visits two distinct points `x₀ ≠ y₀` infinitely often, then the
forward trajectory diverges for every initial point `θ` (whereas the backward trajectory stabilizes
at `c 0` after one step). -/
theorem not_tendsto_forwardSeqIter_const_of_frequently {Ω : Type*} [MetricSpace Ω]
    (c : ℕ → Ω) {x₀ y₀ : Ω} (hne : x₀ ≠ y₀)
    (hx : ∃ᶠ n in atTop, c n = x₀) (hy : ∃ᶠ n in atTop, c n = y₀) (θ : Ω) :
    ¬ ∃ l : Ω, Tendsto (fun n ↦ forwardSeqIter (fun i _ ↦ c i) n θ) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hl_shift : Tendsto (fun n ↦ c n) atTop (𝓝 l) := by
    have hcomp : Tendsto (fun n ↦ forwardSeqIter (fun i _ ↦ c i) (n + 1) θ) atTop (𝓝 l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    simpa [forwardSeqIter_const_seq] using hcomp
  have hl_x : l = x₀ := tendsto_nhds_unique_of_frequently_eq hl_shift tendsto_const_nhds hx
  have hl_y : l = y₀ := tendsto_nhds_unique_of_frequently_eq hl_shift tendsto_const_nhds hy
  exact hne (hl_x.symm.trans hl_y)

end ConstantContractionSeparation

end PaperLib.Dynamics
