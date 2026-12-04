module

public import PaperLib.Combinatorics.SimpleGraph.MetricDistance.IntLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique Walks and Reflections in Integer-Lattice Distance Graphs

This module establishes metric walk-length bounds, unique-walk characterizations along integer
lattice rays, Euclidean specializations, and planar hyperoctahedral graph automorphisms under
standard Lean axioms:

1. **Metric walk distance bound**: `PaperLib.SimpleGraph.dist_le_length_mul_of_walk`, bounding the
   ambient pseudometric distance `dist u.1 v.1` along any walk `w` in
   `PaperLib.SimpleGraph.metricDistGraph S d` (`0 ≤ d`) by `(w.length : ℝ) * d`.
2. **Unique walks in integer squared-distance graphs**:
   `PaperLib.SimpleGraph.intSqDistGraph_walkCount_eq_one_iff`,
   `PaperLib.SimpleGraph.intSqDistGraph_step_unique_of_walkCount_eq_one`, and the planar
   specialization `PaperLib.SimpleGraph.intSqDistGraphTwo.walkCount_eq_one_iff`, proving that for
   `0 < n`, `0 < r`, and `0 < k`, there is a unique walk of length `k` from `x` to `y` iff
   `y - x = k • p` for a (necessarily unique) lattice vector `p` of squared norm `r`.
3. **Euclidean integer-lattice specializations**:
   `PaperLib.SimpleGraph.metricDistGraphIntLattice_walkCount_eq_one_iff`,
   `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo_walkCount_eq_one_iff`,
   `PaperLib.SimpleGraph.metricDistGraphIntLattice_dist_eq_of_walkCount_eq_one`, and
   `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo_dist_eq_of_walkCount_eq_one`.
4. **Planar hyperoctahedral symmetries**: coordinate reflections
   `PaperLib.SimpleGraph.intSqDistGraphTwo.negFstIso`,
   `PaperLib.SimpleGraph.intSqDistGraphTwo.negSndIso` and coordinate swap
   `PaperLib.SimpleGraph.intSqDistGraphTwo.swapIso` on `PaperLib.SimpleGraph.intSqDistGraphTwo r`,
   with `@[simp]` evaluation lemmas.

## Main definitions

- `PaperLib.SimpleGraph.intSqDistGraphTwo.negFstIso`: reflection across the second coordinate
  axis on `PaperLib.SimpleGraph.intSqDistGraphTwo r`.
- `PaperLib.SimpleGraph.intSqDistGraphTwo.negSndIso`: reflection across the first coordinate axis
  on `PaperLib.SimpleGraph.intSqDistGraphTwo r`.
- `PaperLib.SimpleGraph.intSqDistGraphTwo.swapIso`: coordinate swap automorphism on
  `PaperLib.SimpleGraph.intSqDistGraphTwo r`.

## Main results

- `PaperLib.SimpleGraph.dist_le_length_mul_of_walk`
- `PaperLib.SimpleGraph.intSqDistGraph_walkCount_eq_one_iff`
- `PaperLib.SimpleGraph.intSqDistGraph_step_unique_of_walkCount_eq_one`
- `PaperLib.SimpleGraph.intSqDistGraphTwo.walkCount_eq_one_iff`
- `PaperLib.SimpleGraph.metricDistGraphIntLattice_walkCount_eq_one_iff`
- `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo_walkCount_eq_one_iff`
- `PaperLib.SimpleGraph.metricDistGraphIntLattice_dist_eq_of_walkCount_eq_one`
- `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo_dist_eq_of_walkCount_eq_one`
- `PaperLib.SimpleGraph.intSqDistGraphTwo.negFstIso_apply`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.negFstIso_symm_apply`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.negSndIso_apply`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.negSndIso_symm_apply`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.swapIso_apply`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.swapIso_symm_apply`

## References

- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  DOI: `10.1007/978-1-4613-0039-7`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  DOI: `10.1007/978-1-84628-970-5`.
- P. Erdős, F. Harary, and W. T. Tutte, *On the dimension of a graph*, Mathematika **12** (1965),
  118–122, DOI: `10.1112/s0025579300005222`.
- P. M. Winkler, *Isometric embedding in products of complete graphs*, Discrete Appl. Math.
  **7**(2) (1984), 221–225, DOI: `10.1016/0166-218x(84)90069-6`.
- S. Klavžar and G. Rus, *The general position number of integer lattices*, Appl. Math. Comput.
  **390** (2021), 125664, DOI: `10.1016/j.amc.2020.125664`.
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Metric walk distance bound -/

section WalkDistance

/-- Along any walk `w` from `u` to `v` in `PaperLib.SimpleGraph.metricDistGraph S d` with `0 ≤ d`,
the ambient pseudometric distance `dist u.1 v.1` is at most `w.length * d`. -/
theorem dist_le_length_mul_of_walk {E : Type*} [PseudoMetricSpace E] {S : _root_.Set E} {d : ℝ}
    (hd : 0 ≤ d) {u v : S} (w : (metricDistGraph S d).Walk u v) :
    dist u.1 v.1 ≤ (w.length : ℝ) * d := by
  induction w with
  | nil =>
    rw [Walk.length_nil, dist_self]
    exact mul_nonneg (Nat.cast_nonneg _) hd
  | @cons x y z h w' ih =>
    have hxy : dist x.1 y.1 = d := (metricDistGraph_adj.mp h).2
    calc
      dist x.1 z.1 ≤ dist x.1 y.1 + dist y.1 z.1 := dist_triangle x.1 y.1 z.1
      _ = d + dist y.1 z.1 := by rw [hxy]
      _ ≤ d + (w'.length : ℝ) * d := add_le_add_right ih d
      _ = ((Walk.cons h w').length : ℝ) * d := by
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        ring

end WalkDistance

/-! ### Unique walks in integer squared-distance graphs -/

section IntSqDistWalkUniqueness

private def walkSteps {n r : ℕ} :
    ∀ {x y : Fin n → ℤ} (w : (intSqDistGraph n r).Walk x y), Fin w.length → Fin n → ℤ
  | _, _, Walk.nil, j => Fin.elim0 j
  | x, _, Walk.cons (v := z) _ _, ⟨0, _⟩ => fun i ↦ z i - x i
  | _, _, Walk.cons _ w', ⟨m + 1, hm⟩ => walkSteps w' ⟨m, Nat.lt_of_succ_lt_succ hm⟩

private lemma walkSteps_sq_sum {n r : ℕ} {x y : Fin n → ℤ}
    (w : (intSqDistGraph n r).Walk x y) (j : Fin w.length) :
    ∑ i : Fin n, walkSteps w j i ^ 2 = (r : ℤ) := by
  induction w with
  | nil =>
    exact Fin.elim0 j
  | @cons x z y h w' ih =>
    rcases j with ⟨_ | m, hm⟩
    · simp only [walkSteps]
      simpa only [sub_sq_comm] using (intSqDistGraph_adj.mp h).2
    · exact ih ⟨m, Nat.lt_of_succ_lt_succ hm⟩

private lemma walkSteps_sum {n r : ℕ} {x y : Fin n → ℤ}
    (w : (intSqDistGraph n r).Walk x y) (i : Fin n) :
    y i - x i = ∑ j : Fin w.length, walkSteps w j i := by
  induction w with
  | nil =>
    rw [sub_self]
    exact (Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j).symm
  | @cons x z y h w' ih =>
    let f : Fin (w'.length + 1) → ℤ := fun j ↦ walkSteps (Walk.cons h w') ⟨j.1, j.2⟩ i
    change y i - x i = ∑ j : Fin (w'.length + 1), f j
    rw [Fin.sum_univ_succ]
    have h0 : f 0 = z i - x i := rfl
    have hs : (∑ j : Fin w'.length, f j.succ) = ∑ j : Fin w'.length, walkSteps w' j i := rfl
    rw [h0, hs, ← ih]
    ring

private def stepsWalk {n r : ℕ} (hr : 0 < r) :
    ∀ (k : ℕ) (x : Fin n → ℤ) (u : Fin k → Fin n → ℤ),
      (∀ j : Fin k, ∑ i : Fin n, u j i ^ 2 = (r : ℤ)) →
      Σ y : Fin n → ℤ, {w : (intSqDistGraph n r).Walk x y // w.length = k}
  | 0, x, _, _ => ⟨x, Walk.nil, rfl⟩
  | k + 1, x, u, hu =>
    let z : Fin n → ℤ := fun i ↦ x i + u 0 i
    have hadj : (intSqDistGraph n r).Adj x z := by
      rw [intSqDistGraph_adj_of_pos hr]
      simpa only [z, sub_add_cancel_left, neg_sq] using hu 0
    let rest := stepsWalk hr k z (fun j ↦ u j.succ) (fun j ↦ hu j.succ)
    ⟨rest.1, Walk.cons hadj rest.2.1, congrArg Nat.succ rest.2.2⟩

private lemma stepsWalk_fst {n r : ℕ} (hr : 0 < r) (k : ℕ) (x : Fin n → ℤ)
    (u : Fin k → Fin n → ℤ) (hu : ∀ j : Fin k, ∑ i : Fin n, u j i ^ 2 = (r : ℤ)) (i : Fin n) :
    (stepsWalk hr k x u hu).1 i = x i + ∑ j : Fin k, u j i := by
  induction k generalizing x with
  | zero =>
    simp [stepsWalk]
  | succ k ih =>
    simp only [stepsWalk]
    rw [ih _ (fun j ↦ u j.succ) (fun j ↦ hu j.succ), Fin.sum_univ_succ, add_assoc]

private lemma stepsWalk_congr {n r : ℕ} (hr : 0 < r) {k : ℕ} {x₁ x₂ : Fin n → ℤ}
    (hx : x₁ = x₂) {u₁ u₂ : Fin k → Fin n → ℤ} (hu : ∀ j, u₁ j = u₂ j)
    (h₁ : ∀ j : Fin k, ∑ i : Fin n, u₁ j i ^ 2 = (r : ℤ))
    (h₂ : ∀ j : Fin k, ∑ i : Fin n, u₂ j i ^ 2 = (r : ℤ))
    (hy : (stepsWalk hr k x₁ u₁ h₁).1 = (stepsWalk hr k x₂ u₂ h₂).1) :
    (stepsWalk hr k x₁ u₁ h₁).2.1.copy hx hy = (stepsWalk hr k x₂ u₂ h₂).2.1 := by
  subst hx
  have hu_eq : u₁ = u₂ := funext hu
  subst hu_eq
  rfl

private lemma walkSteps_stepsWalk {n r : ℕ} (hr : 0 < r) (k : ℕ) (x : Fin n → ℤ)
    (u : Fin k → Fin n → ℤ) (hu : ∀ j : Fin k, ∑ i : Fin n, u j i ^ 2 = (r : ℤ))
    (j : Fin k) :
    walkSteps (stepsWalk hr k x u hu).2.1 (Fin.cast (stepsWalk hr k x u hu).2.2.symm j) =
      u j := by
  induction k generalizing x with
  | zero =>
    exact Fin.elim0 j
  | succ k ih =>
    rcases j with ⟨_ | m, hm⟩
    · ext i
      change (x i + u ⟨0, hm⟩ i) - x i = u ⟨0, hm⟩ i
      ring
    · exact ih _ (fun s ↦ u s.succ) (fun s ↦ hu s.succ) ⟨m, Nat.lt_of_succ_lt_succ hm⟩

private lemma walk_cons_copy_congr {V : Type*} {G : _root_.SimpleGraph V} {x z z' y y' : V}
    (h' : G.Adj x z') (p' : G.Walk z' y') (hy' : y' = y)
    (hz : z' = z) (h : G.Adj x z) (p : G.Walk z y) (hp : p'.copy hz hy' = p) :
    (Walk.cons h' p').copy rfl hy' = Walk.cons h p := by
  subst hz
  subst hy'
  cases hp
  rfl

private lemma walk_copy_trans {V : Type*} {G : _root_.SimpleGraph V} {u u' v v' v'' : V}
    {w₁ : G.Walk u v} {w₂ : G.Walk u' v'} {w₃ : G.Walk u' v''}
    (hu : u = u') (hv : v = v') (hv' : v' = v'')
    (h₁ : w₁.copy hu hv = w₂) (h₂ : w₂.copy rfl hv' = w₃) :
    w₁.copy hu (hv.trans hv') = w₃ := by
  subst hu
  subst hv
  subst hv'
  cases h₁
  cases h₂
  rfl

private lemma stepsWalk_walkSteps {n r : ℕ} (hr : 0 < r) {x y : Fin n → ℤ}
    (w : (intSqDistGraph n r).Walk x y) :
    ∃ hy : (stepsWalk hr w.length x (walkSteps w) (walkSteps_sq_sum w)).1 = y,
      (stepsWalk hr w.length x (walkSteps w) (walkSteps_sq_sum w)).2.1.copy rfl hy = w := by
  induction w with
  | nil =>
    exact ⟨rfl, rfl⟩
  | @cons x z y h w' ih =>
    obtain ⟨hy', hw'⟩ := ih
    let z' : Fin n → ℤ := fun i ↦ x i + (z i - x i)
    have hzx : z' = z := by
      ext i
      ring
    have hy : (stepsWalk hr (Walk.cons h w').length x (walkSteps (Walk.cons h w'))
        (walkSteps_sq_sum (Walk.cons h w'))).1 = y := by
      ext i
      rw [stepsWalk_fst, ← walkSteps_sum (Walk.cons h w') i]
      ring
    refine ⟨hy, ?_⟩
    dsimp only [Walk.length, stepsWalk]
    have hv : (stepsWalk hr w'.length z' (fun j ↦ walkSteps (Walk.cons h w') j.succ)
        (fun j ↦ walkSteps_sq_sum (Walk.cons h w') j.succ)).1 =
        (stepsWalk hr w'.length z (walkSteps w') (walkSteps_sq_sum w')).1 :=
      congrArg (fun a ↦ (stepsWalk hr w'.length a (walkSteps w') (walkSteps_sq_sum w')).1) hzx
    refine walk_cons_copy_congr _ _ hy hzx h w' ?_
    exact walk_copy_trans hzx hv hy'
      (stepsWalk_congr hr hzx (fun _ ↦ rfl) _ (walkSteps_sq_sum w') hv) hw'

private def walkStepEquiv {n r : ℕ} (hr : 0 < r) (k : ℕ) (x y : Fin n → ℤ) :
    {w : (intSqDistGraph n r).Walk x y // w.length = k} ≃
      {u : Fin k → Fin n → ℤ //
        (∀ j : Fin k, ∑ i : Fin n, u j i ^ 2 = (r : ℤ)) ∧
        (∀ i : Fin n, y i - x i = ∑ j : Fin k, u j i)} where
  toFun w :=
    ⟨fun j ↦ walkSteps w.1 (Fin.cast w.2.symm j),
      ⟨fun j ↦ walkSteps_sq_sum w.1 (Fin.cast w.2.symm j),
       fun i ↦ by
         rw [walkSteps_sum w.1 i]
         exact (Equiv.sum_comp (finCongr w.2.symm) (fun j ↦ walkSteps w.1 j i)).symm⟩⟩
  invFun u :=
    have hy : (stepsWalk hr k x u.1 u.2.1).1 = y := by
      ext i
      rw [stepsWalk_fst, ← u.2.2 i]
      ring
    ⟨(stepsWalk hr k x u.1 u.2.1).2.1.copy rfl hy,
      by simp [(stepsWalk hr k x u.1 u.2.1).2.2]⟩
  left_inv w := by
    ext1
    cases w with
    | mk w hw =>
      subst hw
      exact (stepsWalk_walkSteps hr w).2
  right_inv u := by
    ext1
    funext j
    dsimp only
    have hy : (stepsWalk hr k x u.1 u.2.1).1 = y := by
      ext i
      rw [stepsWalk_fst, ← u.2.2 i]
      ring
    have hcopy : ((stepsWalk hr k x u.1 u.2.1).2.1.copy rfl hy).length = k := by
      simp [(stepsWalk hr k x u.1 u.2.1).2.2]
    have hwalk : ∀ {a b : Fin n → ℤ} (w' : (intSqDistGraph n r).Walk a b) (hb : b = y)
        (hlen : (w'.copy rfl hb).length = k) (hw' : w'.length = k),
        walkSteps (w'.copy rfl hb) (Fin.cast hlen.symm j) =
          walkSteps w' (Fin.cast hw'.symm j) := by
      intro a b w' hb hlen hw'
      subst hb
      rfl
    rw [hwalk _ hy hcopy (stepsWalk hr k x u.1 u.2.1).2.2]
    exact walkSteps_stepsWalk hr k x u.1 u.2.1 j

/-- In `PaperLib.SimpleGraph.intSqDistGraph n r` with `0 < n`, `0 < r`, and `0 < k`, there is a
unique walk of length `k` from `x` to `y` iff `y - x` is `k` times an integer vector `p` of squared
norm `r`. -/
theorem intSqDistGraph_walkCount_eq_one_iff {n r k : ℕ} (hn : 0 < n) (hr : 0 < r) (hk : 0 < k)
    (x y : Fin n → ℤ) :
    walkCount (intSqDistGraph n r) k x y = 1 ↔
      ∃ p : Fin n → ℤ, (∑ i, p i ^ 2 = (r : ℤ)) ∧ (∀ i, y i - x i = (k : ℤ) * p i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [walkCount_def, Nat.card_congr (walkStepEquiv hr k x y), Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, ⟨⟨u₀, hu₀_sq, hu₀_sum⟩⟩⟩
    let j₀ : Fin k := ⟨0, hk⟩
    refine ⟨u₀ j₀, hu₀_sq j₀, fun i ↦ ?_⟩
    have hconst : ∀ j : Fin k, u₀ j = u₀ j₀ := by
      intro j
      let σ := Equiv.swap j j₀
      let u' : Fin k → Fin (m + 1) → ℤ := fun s ↦ u₀ (σ s)
      have hu'_sq : ∀ s : Fin k, ∑ i', u' s i' ^ 2 = (r : ℤ) := fun s ↦ hu₀_sq (σ s)
      have hu'_sum : ∀ i', y i' - x i' = ∑ s : Fin k, u' s i' := by
        intro i'
        rw [hu₀_sum i']
        exact (Equiv.sum_comp σ (fun s ↦ u₀ s i')).symm
      have heq : (⟨u', hu'_sq, hu'_sum⟩ :
          {u : Fin k → Fin (m + 1) → ℤ //
            (∀ s : Fin k, ∑ i' : Fin (m + 1), u s i' ^ 2 = (r : ℤ)) ∧
            (∀ i' : Fin (m + 1), y i' - x i' = ∑ s : Fin k, u s i')}) =
          ⟨u₀, hu₀_sq, hu₀_sum⟩ :=
        hsub.elim _ _
      have hj₀ : u' j₀ = u₀ j₀ := congrFun (congrArg Subtype.val heq) j₀
      simpa [u', σ] using hj₀
    rw [hu₀_sum i]
    simp [hconst]
  · rintro ⟨p, hp_sq, hp_step⟩
    have hu₀_sq : ∀ j : Fin k, ∑ i : Fin (m + 1), p i ^ 2 = (r : ℤ) := fun _ ↦ hp_sq
    have hu₀_sum : ∀ i : Fin (m + 1), y i - x i = ∑ _j : Fin k, p i := by
      intro i
      simp [hp_step i]
    have huniq : ∀ u : {u : Fin k → Fin (m + 1) → ℤ //
        (∀ j : Fin k, ∑ i : Fin (m + 1), u j i ^ 2 = (r : ℤ)) ∧
        (∀ i : Fin (m + 1), y i - x i = ∑ j : Fin k, u j i)},
        u = ⟨fun _ ↦ p, hu₀_sq, hu₀_sum⟩ := by
      rintro ⟨u, hu_sq, hu_sum⟩
      ext j i
      have hzero : ∑ s : Fin k, ∑ i' : Fin (m + 1), (u s i' - p i') ^ 2 = 0 := by
        have hexp :
            ∑ s : Fin k, ∑ i' : Fin (m + 1), (u s i' - p i') ^ 2 =
              (∑ s : Fin k, ∑ i' : Fin (m + 1), u s i' ^ 2) -
                2 * (∑ i' : Fin (m + 1), (∑ s : Fin k, u s i') * p i') +
                (∑ _s : Fin k, ∑ i' : Fin (m + 1), p i' ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          have hassoc : ∀ s : Fin k, 2 * u s i' * p i' = 2 * (u s i' * p i') :=
            fun s ↦ mul_assoc 2 (u s i') (p i')
          simp_rw [hassoc, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hexp]
        have h1 : (∑ s : Fin k, ∑ i' : Fin (m + 1), u s i' ^ 2) = (k : ℤ) * (r : ℤ) := by
          simp [hu_sq]
        have h2 : (∑ i' : Fin (m + 1), (∑ s : Fin k, u s i') * p i') = (k : ℤ) * (r : ℤ) := by
          have hstep :
              ∑ i' : Fin (m + 1), (∑ s : Fin k, u s i') * p i' =
                ∑ i' : Fin (m + 1), (k : ℤ) * p i' ^ 2 := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [← hu_sum i', hp_step i']
            ring
          rw [hstep, ← Finset.mul_sum, hp_sq]
        have h3 : (∑ _s : Fin k, ∑ i' : Fin (m + 1), p i' ^ 2) = (k : ℤ) * (r : ℤ) := by
          simp [hp_sq]
        rw [h1, h2, h3]
        ring
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun s _ ↦ Finset.sum_nonneg fun i' _ ↦ sq_nonneg (u s i' - p i'))] at hzero
      have hzero_j := hzero j (Finset.mem_univ j)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ sq_nonneg (u j i' - p i'))] at hzero_j
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero_j i (Finset.mem_univ i)))
    exact ⟨⟨fun a b ↦ (huniq a).trans (huniq b).symm⟩,
      ⟨⟨fun _ ↦ p, hu₀_sq, hu₀_sum⟩⟩⟩

/-- When `PaperLib.SimpleGraph.walkCount (intSqDistGraph n r) k x y = 1` with `0 < k`, any step
vector `p : Fin n → ℤ` satisfying `∑ i, p i ^ 2 = r` and `∀ i, y i - x i = k * p i` is unique. -/
theorem intSqDistGraph_step_unique_of_walkCount_eq_one {n r k : ℕ} (hk : 0 < k)
    {x y : Fin n → ℤ} (hw : walkCount (intSqDistGraph n r) k x y = 1)
    {p q : Fin n → ℤ} (hp : ∑ i, p i ^ 2 = (r : ℤ)) (hpx : ∀ i, y i - x i = (k : ℤ) * p i)
    (hq : ∑ i, q i ^ 2 = (r : ℤ)) (hqx : ∀ i, y i - x i = (k : ℤ) * q i) : p = q := by
  have hr : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr_eq
    rw [intSqDistGraph_zero, walkCount_def, Nat.card_eq_one_iff_unique] at hw
    obtain ⟨_, ⟨⟨w, hwlen⟩⟩⟩ := hw
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    cases w with
    | nil => simp at hwlen
    | cons hadj _ => exact hadj
  rw [walkCount_def, Nat.card_congr (walkStepEquiv hr k x y), Nat.card_eq_one_iff_unique] at hw
  obtain ⟨hsub, _⟩ := hw
  let u_p : {u : Fin k → Fin n → ℤ //
      (∀ j : Fin k, ∑ i : Fin n, u j i ^ 2 = (r : ℤ)) ∧
      (∀ i : Fin n, y i - x i = ∑ j : Fin k, u j i)} :=
    ⟨fun _ ↦ p, fun _ ↦ hp, fun i ↦ by simp [hpx i]⟩
  let u_q : {u : Fin k → Fin n → ℤ //
      (∀ j : Fin k, ∑ i : Fin n, u j i ^ 2 = (r : ℤ)) ∧
      (∀ i : Fin n, y i - x i = ∑ j : Fin k, u j i)} :=
    ⟨fun _ ↦ q, fun _ ↦ hq, fun i ↦ by simp [hqx i]⟩
  exact congrFun (congrArg Subtype.val (hsub.elim u_p u_q)) ⟨0, hk⟩

namespace intSqDistGraphTwo

/-- In `PaperLib.SimpleGraph.intSqDistGraphTwo r` with `0 < r` and `0 < k`, there is a unique walk
of length `k` from `x` to `y` iff `y - x = (k * p.1, k * p.2)` for some `p : ℤ × ℤ` with
`p.1 ^ 2 + p.2 ^ 2 = r`. -/
theorem walkCount_eq_one_iff {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (x y : ℤ × ℤ) :
    walkCount (intSqDistGraphTwo r) k x y = 1 ↔
      ∃ p : ℤ × ℤ, p.1 ^ 2 + p.2 ^ 2 = (r : ℤ) ∧
        y.1 - x.1 = (k : ℤ) * p.1 ∧ y.2 - x.2 = (k : ℤ) * p.2 := by
  rw [← Iso.walkCount_eq (intSqDistGraphTwoIso (r := r)).symm k x y,
    intSqDistGraphTwoIso_symm_apply, intSqDistGraphTwoIso_symm_apply,
    intSqDistGraph_walkCount_eq_one_iff Nat.zero_lt_two hr hk ![x.1, x.2] ![y.1, y.2]]
  constructor
  · rintro ⟨p, hp_sq, hp_step⟩
    refine ⟨(p 0, p 1), ?_, ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using hp_sq
    · simpa using hp_step 0
    · simpa using hp_step 1
  · rintro ⟨p, hp_sq, hp_fst, hp_snd⟩
    refine ⟨![p.1, p.2], ?_, fun i ↦ ?_⟩
    · simpa [Fin.sum_univ_two] using hp_sq
    · fin_cases i
      · simpa using hp_fst
      · simpa using hp_snd

end intSqDistGraphTwo

end IntSqDistWalkUniqueness

/-! ### Euclidean integer-lattice specializations -/

section EuclideanLatticeWalkUniqueness

/-- In `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice n) (Real.sqrt r)`
with `0 < n`, `0 < r`, and `0 < k`, there is a unique walk of length `k` from `u` to `v` iff
`v.1 - u.1 = k • p.1` for some `p : PaperLib.EuclideanSpace.intLattice n` at distance
`Real.sqrt r` from `0`. -/
theorem metricDistGraphIntLattice_walkCount_eq_one_iff {n r k : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hk : 0 < k) (u v : PaperLib.EuclideanSpace.intLattice n) :
    walkCount (metricDistGraph (PaperLib.EuclideanSpace.intLattice n) (Real.sqrt r)) k u v = 1 ↔
      ∃ p : PaperLib.EuclideanSpace.intLattice n,
        dist p.1 0 = Real.sqrt r ∧ v.1 - u.1 = (k : ℝ) • p.1 := by
  rw [← Iso.walkCount_eq (metricDistGraphIntLatticeIso n r) k u v,
    metricDistGraphIntLatticeIso_apply, metricDistGraphIntLatticeIso_apply,
    intSqDistGraph_walkCount_eq_one_iff hn hr hk]
  constructor
  · rintro ⟨q, hq_sq, hq_step⟩
    refine ⟨PaperLib.EuclideanSpace.intLatticeEquiv n q, ?_, ?_⟩
    · rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg r)]
      have h0 :
          (0 : _root_.EuclideanSpace ℝ (Fin n)) =
            (PaperLib.EuclideanSpace.intLatticeEquiv n 0).1 := by
        ext i
        simp
      rw [h0, PaperLib.EuclideanSpace.dist_intLatticeEquiv_sq]
      have hcast : ((∑ i : Fin n, (q i - (0 : Fin n → ℤ) i) ^ 2 : ℤ) : ℝ) = ((r : ℤ) : ℝ) := by
        simp only [Pi.zero_apply, sub_zero]
        exact congrArg Int.cast hq_sq
      push_cast at hcast ⊢
      exact hcast
    · ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PaperLib.EuclideanSpace.intLatticeEquiv_apply_apply]
      rw [← PaperLib.EuclideanSpace.intCast_intLatticeEquiv_symm v i,
        ← PaperLib.EuclideanSpace.intCast_intLatticeEquiv_symm u i]
      exact_mod_cast hq_step i
  · rintro ⟨p, hp_dist, hp_sub⟩
    refine ⟨(PaperLib.EuclideanSpace.intLatticeEquiv n).symm p, ?_, fun i ↦ ?_⟩
    · have hsq : dist (PaperLib.EuclideanSpace.intLatticeEquiv n
          ((PaperLib.EuclideanSpace.intLatticeEquiv n).symm p)).1
          (PaperLib.EuclideanSpace.intLatticeEquiv n 0).1 ^ 2 = (r : ℝ) := by
        have hp_eq : (PaperLib.EuclideanSpace.intLatticeEquiv n
            ((PaperLib.EuclideanSpace.intLatticeEquiv n).symm p)).1 = p.1 :=
          congrArg Subtype.val ((PaperLib.EuclideanSpace.intLatticeEquiv n).apply_symm_apply p)
        have h0 :
            (PaperLib.EuclideanSpace.intLatticeEquiv n 0).1 =
              (0 : _root_.EuclideanSpace ℝ (Fin n)) := by
          ext i
          simp
        rw [hp_eq, h0, hp_dist, Real.sq_sqrt (Nat.cast_nonneg r)]
      rw [PaperLib.EuclideanSpace.dist_intLatticeEquiv_sq] at hsq
      have hcast :
          ((∑ i : Fin n, ((PaperLib.EuclideanSpace.intLatticeEquiv n).symm p i) ^ 2 : ℤ) : ℝ) =
            ((r : ℤ) : ℝ) := by
        push_cast
        simpa only [Pi.zero_apply, sub_zero] using hsq
      exact Int.cast_injective hcast
    · have hi := congrArg (fun z : _root_.EuclideanSpace ℝ (Fin n) ↦ z i) hp_sub
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
      rw [← PaperLib.EuclideanSpace.intCast_intLatticeEquiv_symm v i,
        ← PaperLib.EuclideanSpace.intCast_intLatticeEquiv_symm u i,
        ← PaperLib.EuclideanSpace.intCast_intLatticeEquiv_symm p i] at hi
      exact_mod_cast hi

/-- In `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)`
with `0 < r` and `0 < k`, there is a unique walk of length `k` from `u` to `v` iff
`v.1 - u.1 = k • p.1` for some `p : PaperLib.EuclideanSpace.intLattice 2` at distance
`Real.sqrt r` from `0`. -/
theorem metricDistGraphIntLatticeTwo_walkCount_eq_one_iff {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (u v : PaperLib.EuclideanSpace.intLattice 2) :
    walkCount (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)) k u v = 1 ↔
      ∃ p : PaperLib.EuclideanSpace.intLattice 2,
        dist p.1 0 = Real.sqrt r ∧ v.1 - u.1 = (k : ℝ) • p.1 :=
  metricDistGraphIntLattice_walkCount_eq_one_iff Nat.zero_lt_two hr hk u v

/-- If `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice n) (Real.sqrt r)`
has a unique walk of length `k` from `u` to `v`, then `dist u.1 v.1 = k * Real.sqrt r`. -/
theorem metricDistGraphIntLattice_dist_eq_of_walkCount_eq_one {n r k : ℕ}
    {u v : PaperLib.EuclideanSpace.intLattice n}
    (hw :
      walkCount (metricDistGraph (PaperLib.EuclideanSpace.intLattice n) (Real.sqrt r)) k u v =
        1) :
    dist u.1 v.1 = (k : ℝ) * Real.sqrt r := by
  by_cases hk : 0 < k
  · by_cases hr : 0 < r
    · by_cases hn : 0 < n
      · obtain ⟨p, hp_dist, hp_sub⟩ :=
          (metricDistGraphIntLattice_walkCount_eq_one_iff hn hr hk u v).mp hw
        rw [dist_comm, dist_eq_norm, hp_sub, norm_smul, Real.norm_natCast, ← dist_zero_right,
          hp_dist]
      · exfalso
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst hn0
        rw [walkCount_def, Nat.card_eq_one_iff_unique] at hw
        obtain ⟨_, ⟨⟨w, hwlen⟩⟩⟩ := hw
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        cases w with
        | nil => simp at hwlen
        | cons hadj _ =>
          have hsub : Subsingleton (PaperLib.EuclideanSpace.intLattice 0) :=
            ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
          exact (metricDistGraph_adj.mp hadj).1 (Subsingleton.elim _ _)
    · exfalso
      have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
      subst hr0
      rw [Nat.cast_zero, Real.sqrt_zero,
        metricDistGraph_eq_bot_of_nonpos (le_refl (0 : ℝ))] at hw
      rw [walkCount_def, Nat.card_eq_one_iff_unique] at hw
      obtain ⟨_, ⟨⟨w, hwlen⟩⟩⟩ := hw
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      cases w with
      | nil => simp at hwlen
      | cons hadj _ =>
        exact hadj
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    rw [walkCount_def, Nat.card_eq_one_iff_unique] at hw
    obtain ⟨_, ⟨⟨w, hwlen⟩⟩⟩ := hw
    have huv : u = v := Walk.eq_of_length_eq_zero hwlen
    subst huv
    simp

/-- If `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)`
has a unique walk of length `k` from `u` to `v`, then `dist u.1 v.1 = k * Real.sqrt r`. -/
theorem metricDistGraphIntLatticeTwo_dist_eq_of_walkCount_eq_one {r k : ℕ}
    {u v : PaperLib.EuclideanSpace.intLattice 2}
    (hw :
      walkCount (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)) k u v =
        1) :
    dist u.1 v.1 = (k : ℝ) * Real.sqrt r :=
  metricDistGraphIntLattice_dist_eq_of_walkCount_eq_one hw

end EuclideanLatticeWalkUniqueness

/-! ### Hyperoctahedral symmetries of planar integer lattice graphs -/

namespace intSqDistGraphTwo

/-- Reflection across the second coordinate axis `(x₁, x₂) ↦ (-x₁, x₂)` is a graph automorphism
of `PaperLib.SimpleGraph.intSqDistGraphTwo r`. -/
def negFstIso {r : ℕ} : intSqDistGraphTwo r ≃g intSqDistGraphTwo r where
  toFun x := (-x.1, x.2)
  invFun y := (-y.1, y.2)
  left_inv x := by
    ext <;> simp
  right_inv y := by
    ext <;> simp
  map_rel_iff' {x y} := by
    simp only [intSqDistGraphTwo_adj, ne_eq, Prod.ext_iff]
    change ¬(-x.1 = -y.1 ∧ x.2 = y.2) ∧
        (-x.1 - -y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ) ↔
      ¬(x.1 = y.1 ∧ x.2 = y.2) ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ)
    have h1 : (-x.1 - -y.1) ^ 2 = (x.1 - y.1) ^ 2 := by ring
    simp only [neg_inj, h1]

@[simp]
theorem negFstIso_apply {r : ℕ} (x : ℤ × ℤ) :
    negFstIso (r := r) x = (-x.1, x.2) := by
  rfl

@[simp]
theorem negFstIso_symm_apply {r : ℕ} (y : ℤ × ℤ) :
    (negFstIso (r := r)).symm y = (-y.1, y.2) := by
  rfl

/-- Reflection across the first coordinate axis `(x₁, x₂) ↦ (x₁, -x₂)` is a graph automorphism
of `PaperLib.SimpleGraph.intSqDistGraphTwo r`. -/
def negSndIso {r : ℕ} : intSqDistGraphTwo r ≃g intSqDistGraphTwo r where
  toFun x := (x.1, -x.2)
  invFun y := (y.1, -y.2)
  left_inv x := by
    ext <;> simp
  right_inv y := by
    ext <;> simp
  map_rel_iff' {x y} := by
    simp only [intSqDistGraphTwo_adj, ne_eq, Prod.ext_iff]
    change ¬(x.1 = y.1 ∧ -x.2 = -y.2) ∧
        (x.1 - y.1) ^ 2 + (-x.2 - -y.2) ^ 2 = (r : ℤ) ↔
      ¬(x.1 = y.1 ∧ x.2 = y.2) ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ)
    have h2 : (-x.2 - -y.2) ^ 2 = (x.2 - y.2) ^ 2 := by ring
    simp only [neg_inj, h2]

@[simp]
theorem negSndIso_apply {r : ℕ} (x : ℤ × ℤ) :
    negSndIso (r := r) x = (x.1, -x.2) := by
  rfl

@[simp]
theorem negSndIso_symm_apply {r : ℕ} (y : ℤ × ℤ) :
    (negSndIso (r := r)).symm y = (y.1, -y.2) := by
  rfl

/-- Coordinate swap `(x₁, x₂) ↦ (x₂, x₁)` is a graph automorphism of
`PaperLib.SimpleGraph.intSqDistGraphTwo r`. -/
def swapIso {r : ℕ} : intSqDistGraphTwo r ≃g intSqDistGraphTwo r where
  toFun x := (x.2, x.1)
  invFun y := (y.2, y.1)
  left_inv x := by
    ext <;> rfl
  right_inv y := by
    ext <;> rfl
  map_rel_iff' {x y} := by
    simp only [intSqDistGraphTwo_adj, ne_eq, Prod.ext_iff]
    change ¬(x.2 = y.2 ∧ x.1 = y.1) ∧
        (x.2 - y.2) ^ 2 + (x.1 - y.1) ^ 2 = (r : ℤ) ↔
      ¬(x.1 = y.1 ∧ x.2 = y.2) ∧ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (r : ℤ)
    rw [and_comm (a := x.2 = y.2), add_comm ((x.2 - y.2) ^ 2)]

@[simp]
theorem swapIso_apply {r : ℕ} (x : ℤ × ℤ) :
    swapIso (r := r) x = (x.2, x.1) := by
  rfl

@[simp]
theorem swapIso_symm_apply {r : ℕ} (y : ℤ × ℤ) :
    (swapIso (r := r)).symm y = (y.2, y.1) := by
  rfl

end intSqDistGraphTwo

end SimpleGraph

end PaperLib
