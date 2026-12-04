/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Expand-Contract Plasticity for Distance Functions in Metric Spaces

This module formalizes expand-contract plasticity for general binary distance functions
(`Metric.IsExpandContractPlasticOn`), together with the Naimpally–Piotrowski–Wingler (2006)
theorem that every totally bounded pseudometric space enjoys the expand-contract property
(`Metric.exists_dist_lt_of_totallyBounded_of_exists_dist_gt`,
`Metric.isometry_of_totallyBounded_of_forall_dist_le`,
`Metric.isExpandContractPlasticOn_dist_of_totallyBounded`). All results in this module are proved
under standard Lean axioms.

## Main definitions

* `Metric.IsExpandContractPlasticOn`: predicate asserting that every bijective non-expansive
  self-map with respect to a binary distance function $d : X \to X \to \mathbb{R}$ is a
  $d$-isometry.

## Main results

* `Metric.isExpandContractPlasticOn_iff_noncontractive`: equivalence between bijective
  non-expansive and bijective non-contractive self-maps preserving $d$.
* `Metric.exists_dist_lt_of_totallyBounded_of_exists_dist_gt`: Naimpally–Piotrowski–Wingler
  Theorem 1.1: if $(X, d)$ is a totally bounded pseudometric space and $f : X \to X$ strictly
  increases the distance between some pair of points, then $f$ strictly decreases the distance
  between some pair of points.
* `Metric.isometry_of_totallyBounded_of_forall_dist_le`: Naimpally–Piotrowski–Wingler
  Corollary 1.2: every non-contractive self-map of a totally bounded pseudometric space is an
  isometry.
* `Metric.isExpandContractPlasticOn_dist_of_totallyBounded`,
  `Metric.isExpandContractPlasticOn_dist_of_compactSpace`: every totally bounded (in particular,
  compact) pseudometric space has expand-contract plastic distance `dist`.
* `Metric.isExpandContractPlasticOn_dist_Icc_real`,
  `Metric.not_isExpandContractPlasticOn_dist_real`: non-vacuity on $[0, 1]$ and sharpness
  counterexample on $\mathbb{R}$.

## References

* S. A. Naimpally, Z. Piotrowski, and E. J. Wingler, *Plasticity in metric spaces*,
  J. Math. Anal. Appl. **313** (2006), no. 1, 38–48, `doi:10.1016/j.jmaa.2005.04.070`.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Grad. Stud. Math. **33**,
  Amer. Math. Soc., Providence, RI, 2001, `doi:10.1090/gsm/033`.
-/

public section

open Filter Function Set

namespace Metric

section Definitions

variable {X : Type*}

/-- A binary distance function $d : X \to X \to \mathbb{R}$ is *expand-contract plastic* if every
bijective $d$-non-expansive self-map $f : X \to X$ preserves $d$ identically. -/
@[expose]
def IsExpandContractPlasticOn (d : X → X → ℝ) : Prop :=
  ∀ f : X → X, Function.Bijective f → (∀ x y : X, d (f x) (f y) ≤ d x y) →
    ∀ x y : X, d (f x) (f y) = d x y

/-- Definitional unfolding of `Metric.IsExpandContractPlasticOn`. -/
lemma isExpandContractPlasticOn_def (d : X → X → ℝ) :
    IsExpandContractPlasticOn d =
      (∀ f : X → X, Function.Bijective f → (∀ x y : X, d (f x) (f y) ≤ d x y) →
        ∀ x y : X, d (f x) (f y) = d x y) := rfl

/-- Equational characterization of `Metric.IsExpandContractPlasticOn`. -/
@[simp, grind =]
lemma isExpandContractPlasticOn_iff {d : X → X → ℝ} :
    IsExpandContractPlasticOn d ↔
      ∀ f : X → X, Function.Bijective f → (∀ x y : X, d (f x) (f y) ≤ d x y) →
        ∀ x y : X, d (f x) (f y) = d x y := Iff.rfl

private lemma eq_of_bijective_inv {d : X → X → ℝ} {R : ℝ → ℝ → Prop}
    (h : ∀ g : X → X, Function.Bijective g → (∀ a b : X, R (d (g a) (g b)) (d a b)) →
      ∀ a b : X, d (g a) (g b) = d a b)
    {f : X → X} (hbij : Function.Bijective f)
    (hf : ∀ x y : X, R (d x y) (d (f x) (f y))) (x y : X) :
    d (f x) (f y) = d x y := by
  let e := Equiv.ofBijective f hbij
  have hinv : ∀ a b : X, R (d (e.symm a) (e.symm b)) (d a b) := fun a b ↦ by
    have h1 := hf (e.symm a) (e.symm b)
    rwa [Equiv.ofBijective_apply_symm_apply f hbij a,
      Equiv.ofBijective_apply_symm_apply f hbij b] at h1
  have hiso := h e.symm e.symm.bijective hinv (f x) (f y)
  rw [Equiv.ofBijective_symm_apply_apply f hbij x,
    Equiv.ofBijective_symm_apply_apply f hbij y] at hiso
  exact hiso.symm

/-- A binary distance function is expand-contract plastic if and only if every bijective
$d$-non-contractive self-map preserves $d$ identically. -/
theorem isExpandContractPlasticOn_iff_noncontractive {d : X → X → ℝ} :
    IsExpandContractPlasticOn d ↔
      ∀ f : X → X, Function.Bijective f → (∀ x y : X, d x y ≤ d (f x) (f y)) →
        ∀ x y : X, d (f x) (f y) = d x y :=
  ⟨fun h _ hbij hnc ↦ eq_of_bijective_inv (R := (· ≤ ·)) h hbij hnc,
    fun h _ hbij hne ↦ eq_of_bijective_inv (R := fun u v ↦ v ≤ u) h hbij hne⟩

end Definitions

section TotallyBoundedPlasticity

variable {X : Type*}

private lemma dist_le_dist_iterate [PseudoMetricSpace X] {f : X → X}
    (hnc : ∀ x y : X, dist x y ≤ dist (f x) (f y)) :
    ∀ (m : ℕ) (x y : X), dist x y ≤ dist (f^[m] x) (f^[m] y)
  | 0, _, _ => le_rfl
  | m + 1, x, y =>
    (dist_le_dist_iterate hnc m x y).trans (by
      simpa only [Function.iterate_succ_apply'] using hnc (f^[m] x) (f^[m] y))

private lemma dist_apply_le_dist_iterate_of_pos [PseudoMetricSpace X] {f : X → X}
    (hnc : ∀ x y : X, dist x y ≤ dist (f x) (f y)) {k : ℕ} (hk : 1 ≤ k) (x y : X) :
    dist (f x) (f y) ≤ dist (f^[k] x) (f^[k] y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m]
  simpa only [Function.iterate_add_apply, Function.iterate_one] using
    dist_le_dist_iterate hnc m (f x) (f y)

private lemma exists_iterate_close_of_totallyBounded [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) (f : X → X) (p q : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ m k : ℕ, 1 ≤ k ∧ dist (f^[m] p) (f^[m + k] p) < ε ∧
      dist (f^[m] q) (f^[m + k] q) < ε := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (ε / 4) (by linarith)
  have : Finite t := ht_fin.to_subtype
  have hcov (x : X) : ∃ c ∈ t, x ∈ ball c (ε / 4) := by
    simpa only [Set.mem_iUnion, exists_prop] using ht_cov (Set.mem_univ x)
  let chooseCenter (x : X) : t := ⟨(hcov x).choose, (hcov x).choose_spec.1⟩
  have hcenter (x : X) : dist (chooseCenter x : X) x < ε / 4 := by
    rw [dist_comm]
    exact Metric.mem_ball.mp (hcov x).choose_spec.2
  let idx : ℕ → t × t := fun n ↦ (chooseCenter (f^[n] p), chooseCenter (f^[n] q))
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite idx
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hclose (x : X) (hc : (chooseCenter (f^[a] x) : X) = chooseCenter (f^[b] x)) :
      dist (f^[a] x) (f^[b] x) < ε := by
    calc
      dist (f^[a] x) (f^[b] x)
          ≤ dist (f^[a] x) (chooseCenter (f^[a] x) : X) +
              dist (chooseCenter (f^[b] x) : X) (f^[b] x) := by
            rw [← hc]; exact dist_triangle _ _ _
      _ = dist (chooseCenter (f^[a] x) : X) (f^[a] x) +
            dist (chooseCenter (f^[b] x) : X) (f^[b] x) := by
          rw [dist_comm (f^[a] x)]
      _ < ε / 4 + ε / 4 := add_lt_add (hcenter _) (hcenter _)
      _ < ε := by linarith
  refine ⟨a, b - a, Nat.sub_pos_of_lt hlt, ?_, ?_⟩ <;> rw [Nat.add_sub_of_le hlt.le]
  · exact hclose p (congrArg Subtype.val (Prod.mk.inj heq).1)
  · exact hclose q (congrArg Subtype.val (Prod.mk.inj heq).2)

/-- **Naimpally–Piotrowski–Wingler Theorem 1.1**: If $(X, d)$ is a totally bounded pseudometric
space and $f : X \to X$ strictly increases the distance between some pair of points $p, q \in X$,
then there exist points $r, s \in X$ such that $d(f(r), f(s)) < d(r, s)$. -/
theorem exists_dist_lt_of_totallyBounded_of_exists_dist_gt [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {f : X → X}
    (hex : ∃ p q : X, dist p q < dist (f p) (f q)) :
    ∃ r s : X, dist (f r) (f s) < dist r s := by
  by_contra! hnc
  obtain ⟨p, q, hpq⟩ := hex
  have hle : dist (f p) (f q) ≤ dist p q := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, k, hk, hkp, hkq⟩ := exists_iterate_close_of_totallyBounded htb f p q (half_pos hε)
    have hp_back : dist (f^[k] p) p < ε / 2 := by
      rw [dist_comm]
      calc
        dist p (f^[k] p) ≤ dist (f^[m] p) (f^[m] (f^[k] p)) := dist_le_dist_iterate hnc m p _
        _ = dist (f^[m] p) (f^[m + k] p) := by rw [← Function.iterate_add_apply]
        _ < ε / 2 := hkp
    have hq_back : dist q (f^[k] q) < ε / 2 := by
      calc
        dist q (f^[k] q) ≤ dist (f^[m] q) (f^[m] (f^[k] q)) := dist_le_dist_iterate hnc m q _
        _ = dist (f^[m] q) (f^[m + k] q) := by rw [← Function.iterate_add_apply]
        _ < ε / 2 := hkq
    calc
      dist (f p) (f q) ≤ dist (f^[k] p) (f^[k] q) :=
        dist_apply_le_dist_iterate_of_pos hnc hk p q
      _ ≤ dist (f^[k] p) p + dist p (f^[k] q) := dist_triangle _ _ _
      _ ≤ dist (f^[k] p) p + (dist p q + dist q (f^[k] q)) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ ≤ ε / 2 + (dist p q + ε / 2) := add_le_add hp_back.le (add_le_add_right hq_back.le _)
      _ = dist p q + ε := by ring
  linarith

/-- **Naimpally–Piotrowski–Wingler Corollary 1.2**: Every non-contractive self-map $f : X \to X$
of a totally bounded pseudometric space $(X, d)$ is an isometry. -/
theorem isometry_of_totallyBounded_of_forall_dist_le [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {f : X → X}
    (hnc : ∀ x y : X, dist x y ≤ dist (f x) (f y)) : Isometry f := by
  rw [isometry_iff_dist_eq]
  intro p q
  refine le_antisymm ?_ (hnc p q)
  by_contra! hgt
  obtain ⟨r, s, hrs⟩ := exists_dist_lt_of_totallyBounded_of_exists_dist_gt htb ⟨p, q, hgt⟩
  exact not_lt_of_ge (hnc r s) hrs

/-- Every totally bounded pseudometric space has expand-contract plastic distance `dist`. -/
theorem isExpandContractPlasticOn_dist_of_totallyBounded [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) :
    IsExpandContractPlasticOn (dist : X → X → ℝ) := by
  rw [isExpandContractPlasticOn_iff_noncontractive]
  intro f _ hnc x y
  exact (isometry_of_totallyBounded_of_forall_dist_le htb hnc).dist_eq x y

/-- Every compact pseudometric space has expand-contract plastic distance `dist`. -/
theorem isExpandContractPlasticOn_dist_of_compactSpace [PseudoMetricSpace X] [CompactSpace X] :
    IsExpandContractPlasticOn (dist : X → X → ℝ) :=
  isExpandContractPlasticOn_dist_of_totallyBounded isCompact_univ.totallyBounded

end TotallyBoundedPlasticity

section Witnesses

/-- The compact unit interval $[0, 1] \subset \mathbb{R}$ has expand-contract plastic distance
`dist`. -/
theorem isExpandContractPlasticOn_dist_Icc_real :
    IsExpandContractPlasticOn (dist : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ) :=
  isExpandContractPlasticOn_dist_of_compactSpace

/-- The unbounded real line $\mathbb{R}$ does not have expand-contract plastic distance `dist`:
$x \mapsto x / 2$ is a bijective non-expansive self-map that fails to preserve distances. -/
theorem not_isExpandContractPlasticOn_dist_real :
    ¬ IsExpandContractPlasticOn (dist : ℝ → ℝ → ℝ) := by
  intro h
  have hbij : Function.Bijective (fun x : ℝ ↦ x / 2) :=
    (Equiv.divRight₀ (2 : ℝ) two_ne_zero).bijective
  have hne : ∀ x y : ℝ, dist (x / 2) (y / 2) ≤ dist x y := by
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_ofNat]
    linarith [abs_nonneg (x - y)]
  have hiso := h (fun x : ℝ ↦ x / 2) hbij hne 0 2
  norm_num [Real.dist_eq] at hiso

end Witnesses

end Metric
