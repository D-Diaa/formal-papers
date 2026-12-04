/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Tactic.Positivity

/-!
# Bowen Closing, Periodic Specification, and Periodic-Orbit Entropy Growth

This module develops Bowen's periodic closing lemma, the specification and periodic specification
properties from topological mixing and two-sided shadowing, and equality of topological entropy with
lower and upper exponential periodic-orbit growth rates for expansive homeomorphisms with periodic
specification, all proved under standard Lean axioms inside
`PaperLib.Dynamics.Anosov.PeriodicSpecification`.

## Main definitions

* `HasPeriodicSpecification`: Bowen's periodic specification property on pseudometric spaces.

## Main results

* `twoSidedShadows_unique_of_isTwoSidedExpansiveWith`: uniqueness of two-sided `ε`-shadowing
  under two-sided expansivity with constant `c ≥ 2 * ε`.
* `expansiveShadowing_implies_periodicClosing` and
  `periodicClosing_finiteReturn_of_expansiveShadowing`: Bowen's bi-infinite periodic closing lemma
  and the Katok–Hasselblatt finite-return closing lemma.
* `HasPeriodicSpecification.hasSpecification`, `HasPeriodicSpecification.isTopologicallyMixing`,
  and `dense_periodicPts_of_hasPeriodicSpecification`: consequences of periodic specification
  (specification, topological mixing, and dense periodic points).
* `isTopologicallyMixing_and_shadowing_implies_hasSpecification` and
  `hasPeriodicSpecification_of_isTopologicalAnosov_isTopologicallyMixing`: Bowen's specification and
  periodic specification theorems from topological mixing and shadowing.
* `coverEntropy_lt_top_of_isTwoSidedExpansive`,
  `expGrowthSup_encard_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive`,
  `coverEntropy_le_expGrowthInf_encard_fixedPoints_of_hasPeriodicSpecification`,
  `bowenSpecification_periodicGrowth_eq_topEnt`, and
  `bowenPeriodicGrowth_eq_topEnt_of_isTopologicalAnosov_isTopologicallyMixing`: entropy finiteness
  and coincidence of lower and upper exponential periodic-point growth rates with topological
  entropy.
* `not_hasPeriodicSpecification_id`: negative sharpness showing the identity map on a nontrivial
  metric space fails periodic specification.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  **154** (1971), 377–397, `doi:10.1090/s0002-9947-1971-0282372-0`.
* R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, Lecture Notes
  in Mathematics **470**, Springer-Verlag, Berlin, 1975, `doi:10.1007/bfb0081279`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511809187`.

## Tags

periodic specification, closing lemma, topological Anosov, topological entropy, periodic points
-/

public section

namespace PaperLib.Dynamics.Anosov.PeriodicSpecification

open Filter Function Metric Set Topology
open scoped ENNReal Topology

/-! ### Part 1: Bowen's Periodic Closing Lemma -/

section PeriodicClosing

private lemma homeomorph_zpow_periodic_step {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (z : X) (n : ℕ) (k : ℤ) :
    (f ^ k) ((f ^ (n : ℤ)) z) = (f ^ (k + (n : ℤ))) z := by
  rw [← Dynamics.homeomorph_zpow_add_apply]

/-- Uniqueness of two-sided `ε`-shadowing under two-sided expansivity with constant `c ≥ 2 * ε`. -/
theorem twoSidedShadows_unique_of_isTwoSidedExpansiveWith
    {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {c ε : ℝ}
    (hexp : Dynamics.IsTwoSidedExpansiveWith c f)
    {ξ : ℤ → X} {z₁ z₂ : X}
    (hz₁ : Dynamics.TwoSidedShadows f ε z₁ ξ)
    (hz₂ : Dynamics.TwoSidedShadows f ε z₂ ξ)
    (hεc : ε ≤ c / 2) : z₁ = z₂ := by
  refine hexp.2 fun k ↦ ?_
  have h1 := hz₁.2 k
  have h2 := hz₂.2 k
  have htri := dist_triangle_right ((f ^ k) z₁) ((f ^ k) z₂) (ξ k)
  linarith

/-- **Bowen's Periodic Closing Lemma**: if `f : X ≃ₜ X` is two-sided expansive with constant `c`
and has two-sided shadowing, then for every `0 < ε ≤ c / 2`, there exists `δ > 0` such that every
`n`-periodic two-sided `δ`-pseudo-orbit (`n > 0`) is uniquely two-sided `ε`-shadowed by an
`n`-periodic point `z` of `f`. -/
theorem expansiveShadowing_implies_periodicClosing
    {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {c : ℝ}
    (hexp : Dynamics.IsTwoSidedExpansiveWith c f)
    (hshad : Dynamics.HasTwoSidedShadowing f)
    {ε : ℝ} (hε : 0 < ε) (hεc : ε ≤ c / 2) :
    ∃ δ > 0, ∀ (n : ℕ), 0 < n → ∀ (ξ : ℤ → X),
      (∀ k : ℤ, ξ (k + n) = ξ k) →
      Dynamics.IsTwoSidedPseudoOrbit f δ ξ →
      ∃! z : X, Function.IsPeriodicPt (⇑f) n z ∧
        Dynamics.TwoSidedShadows f ε z ξ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hshad ε hε
  refine ⟨δ, hδ_pos, fun n _ ξ hper hξ ↦ ?_⟩
  obtain ⟨z, hz⟩ := hδ ξ hξ
  have hz_shift : Dynamics.TwoSidedShadows f ε ((f ^ (n : ℤ)) z) ξ := by
    refine ⟨hε, fun k ↦ ?_⟩
    rw [homeomorph_zpow_periodic_step, ← hper k]
    exact hz.2 (k + (n : ℤ))
  have hfix : (f ^ (n : ℤ)) z = z :=
    twoSidedShadows_unique_of_isTwoSidedExpansiveWith hexp hz_shift hz hεc
  have hper_z : Function.IsPeriodicPt (⇑f) n z := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt,
      ← Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact hfix
  exact ⟨z, ⟨hper_z, hz⟩, fun w ⟨_, hw⟩ ↦
    twoSidedShadows_unique_of_isTwoSidedExpansiveWith hexp hw hz hεc⟩

private lemma mod_toNat_lt {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (k % (n : ℤ)).toNat < n := by
  have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn_pos.ne'
  have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn_pos
  omega

private lemma mod_toNat_succ {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ((k + 1) % (n : ℤ)).toNat =
      if (k % (n : ℤ)).toNat + 1 < n then (k % (n : ℤ)).toNat + 1 else 0 := by
  have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn_pos.ne'
  have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn_pos
  have hmod : (k + 1) % (n : ℤ) = (k % (n : ℤ) + 1) % (n : ℤ) := by
    rw [Int.add_emod]; simp
  split_ifs with hlt_succ
  · have heq : (k % (n : ℤ) + 1) % (n : ℤ) = k % (n : ℤ) + 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, heq]; omega
  · have htop : k % (n : ℤ) + 1 = n := by omega
    rw [hmod, htop, Int.emod_self]; rfl

/-- **Katok--Hasselblatt Finite-Return Closing Lemma**: if `f : X ≃ₜ X` is two-sided expansive
with constant `c` and has two-sided shadowing, then for every `ε > 0`, there exists `δ > 0` such
that any point `x` returning within `δ` of itself at time `n ≥ 1` is `ε`-shadowed on `[0, n)` by
an `n`-periodic point `z` of `f`. -/
theorem periodicClosing_finiteReturn_of_expansiveShadowing
    {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {c : ℝ}
    (hexp : Dynamics.IsTwoSidedExpansiveWith c f)
    (hshad : Dynamics.HasTwoSidedShadowing f) :
    ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      dist ((⇑f)^[n] x) x < δ →
      ∃ z : X, Function.IsPeriodicPt (⇑f) n z ∧
        ∀ k < n, dist ((⇑f)^[k] z) ((⇑f)^[k] x) < ε := by
  intro ε hε
  let ε₀ : ℝ := min ε (c / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (half_pos hexp.1)
  obtain ⟨δ, hδ_pos, hclose⟩ :=
    expansiveShadowing_implies_periodicClosing hexp hshad hε₀_pos (min_le_right _ _)
  refine ⟨δ, hδ_pos, fun n hn x hx ↦ ?_⟩
  let ξ : ℤ → X := fun k ↦ (⇑f)^[(k % (n : ℤ)).toNat] x
  have hper : ∀ k : ℤ, ξ (k + n) = ξ k := fun k ↦ by
    simp only [ξ, Int.add_emod_right]
  have hξ : Dynamics.IsTwoSidedPseudoOrbit f δ ξ := by
    refine ⟨hδ_pos, fun k ↦ ?_⟩
    dsimp only [ξ]
    rw [mod_toNat_succ hn k]
    split_ifs with hlt
    · rw [← Function.iterate_succ_apply' (⇑f), dist_self]
      exact hδ_pos
    · have htop : (k % (n : ℤ)).toNat + 1 = n := by
        have := mod_toNat_lt hn k
        omega
      rw [← Function.iterate_succ_apply' (⇑f), Nat.succ_eq_add_one, htop,
        Function.iterate_zero_apply]
      exact hx
  obtain ⟨z, ⟨hz_per, hz_shad⟩, _⟩ := hclose n hn ξ hper hξ
  refine ⟨z, hz_per, fun k hk ↦ ?_⟩
  have hzk := hz_shad.2 (k : ℤ)
  rw [Dynamics.homeomorph_zpow_natCast_eq_iterate] at hzk
  have hξk : ξ (k : ℤ) = (⇑f)^[k] x := by
    dsimp only [ξ]
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg k) (Nat.cast_lt.mpr hk), Int.toNat_natCast]
  rw [hξk] at hzk
  exact hzk.trans_le (min_le_left _ _)

end PeriodicClosing

/-! ### Part 2: Periodic Specification and Bowen's Specification Theorems -/

section PeriodicSpecification

/-- Bowen's periodic specification property for `f : X → X` on a pseudometric space: for every
`ε > 0`, there exists a positive transition time `M > 0` such that any finite collection of orbit
segments `(x j)` on intervals `[a j, b j]` separated by at least `M`, with wrap-around gap
`b (k - 1) + M ≤ a 0 + T`, is `ε`-shadowed by a `T`-periodic point `y` of `f`. -/
@[expose] def HasPeriodicSpecification {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, 0 < M ∧
    ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ) (T : ℕ),
      (∀ j : Fin k, a j ≤ b j) →
      (∀ (j : ℕ) (hj : j + 1 < k),
        b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
      b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + M ≤ a ⟨0, hk⟩ + T →
      ∃ y : X, Function.IsPeriodicPt f T y ∧
        ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε

/-- Definitional unfolding of `HasPeriodicSpecification`. -/
lemma hasPeriodicSpecification_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    HasPeriodicSpecification f =
      (∀ ε > 0, ∃ M : ℕ, 0 < M ∧
        ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ) (T : ℕ),
          (∀ j : Fin k, a j ≤ b j) →
          (∀ (j : ℕ) (hj : j + 1 < k),
            b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
          b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + M ≤ a ⟨0, hk⟩ + T →
          ∃ y : X, Function.IsPeriodicPt f T y ∧
            ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
              dist (f^[i] y) (f^[i - a j] (x j)) < ε) := rfl

/-- Characterization of `HasPeriodicSpecification`. -/
@[grind =]
lemma hasPeriodicSpecification_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    HasPeriodicSpecification f ↔
      ∀ ε > 0, ∃ M : ℕ, 0 < M ∧
        ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ) (T : ℕ),
          (∀ j : Fin k, a j ≤ b j) →
          (∀ (j : ℕ) (hj : j + 1 < k),
            b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
          b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + M ≤ a ⟨0, hk⟩ + T →
          ∃ y : X, Function.IsPeriodicPt f T y ∧
            ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
              dist (f^[i] y) (f^[i - a j] (x j)) < ε := Iff.rfl

/-- Periodic specification implies the specification property. -/
theorem HasPeriodicSpecification.hasSpecification
    {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (h : HasPeriodicSpecification f) : Dynamics.HasSpecification f := by
  rw [Dynamics.hasSpecification_iff_exists_gap]
  intro ε hε
  obtain ⟨M, _, hM⟩ := (hasPeriodicSpecification_iff.mp h) ε hε
  refine ⟨M, fun k hk x a b hab hgap ↦ ?_⟩
  obtain ⟨y, _, hy⟩ := hM k hk x a b (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + M)
    hab hgap (Nat.le_add_left _ _)
  exact ⟨y, hy⟩

/-- Periodic specification implies topological mixing on any pseudometric space. -/
theorem HasPeriodicSpecification.isTopologicallyMixing
    {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (h : HasPeriodicSpecification f) : Dynamics.IsTopologicallyMixing f := by
  rw [Dynamics.isTopologicallyMixing_iff]
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨ε₁, hε₁, hballU⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hV v hv
  obtain ⟨M, _, hM⟩ := (hasPeriodicSpecification_iff.mp h) (min ε₁ ε₂) (lt_min hε₁ hε₂)
  refine ⟨M, fun n hn ↦ ?_⟩
  let x : Fin 2 → X := ![u, v]
  let a : Fin 2 → ℕ := ![0, n]
  let b : Fin 2 → ℕ := ![0, n]
  have hab : ∀ j : Fin 2, a j ≤ b j := fun j ↦ by fin_cases j <;> simp [a, b]
  have hgap : ∀ (j : ℕ) (hj : j + 1 < 2),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩ := fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [a, b] using hn
  obtain ⟨y, _, hy⟩ := hM 2 (by decide) x a b (n + M) hab hgap (by simp [a, b])
  have hyU : y ∈ U := hballU <| by
    have h0 := hy 0 0 le_rfl le_rfl
    simp only [a, x, Matrix.cons_val_zero, Nat.sub_zero, Function.iterate_zero_apply] at h0
    exact h0.trans_le (min_le_left _ _)
  have hnyV : f^[n] y ∈ V := hballV <| by
    have h1 := hy 1 n (by simp [a]) (by simp [b])
    simp only [a, x, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.sub_self,
      Function.iterate_zero_apply] at h1
    exact h1.trans_le (min_le_right _ _)
  exact ⟨f^[n] y, ⟨y, hyU, rfl⟩, hnyV⟩

/-- Any map with periodic specification has a dense set of periodic points. -/
theorem dense_periodicPts_of_hasPeriodicSpecification
    {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (h : HasPeriodicSpecification f) : Dense (Function.periodicPts f) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨M, hM_pos, hM⟩ := (hasPeriodicSpecification_iff.mp h) ε hε
  obtain ⟨y, hy_per, hy_shad⟩ := hM 1 Nat.zero_lt_one (fun _ ↦ x) (fun _ ↦ 0) (fun _ ↦ 0) M
    (fun _ ↦ le_rfl) (fun j hj ↦ by omega) (by simp)
  have hy_dist : dist y x < ε := by
    simpa only [Nat.sub_zero, Function.iterate_zero_apply] using hy_shad 0 0 le_rfl le_rfl
  exact ⟨y, by simpa only [Metric.mem_ball] using hy_dist, ⟨M, hM_pos, hy_per⟩⟩

private lemma exists_mixing_bridge {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hmix : Dynamics.IsTopologicallyMixing f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (u v : X) (m : ℕ), M - 1 ≤ m →
      ∃ z : X, dist u z < δ ∧ dist (f^[m] z) v < δ := by
  classical
  let δ₁ : ℝ := δ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : X ↦ Metric.ball y δ₁) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ₁⟩)
  have hcover : ∀ x : X, ∃ p ∈ S, dist x p < δ₁ := fun x ↦ by
    have hx := hS_cov (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact ⟨p, hp, Metric.mem_ball.mp hxp⟩
  have hmix_pair : ∀ pq : X × X, ∃ N : ℕ, ∀ m ≥ N,
      (f^[m] '' Metric.ball pq.1 δ₁ ∩ Metric.ball pq.2 δ₁).Nonempty := fun pq ↦
    (Dynamics.isTopologicallyMixing_iff.mp hmix) (Metric.ball pq.1 δ₁) (Metric.ball pq.2 δ₁)
      Metric.isOpen_ball ⟨pq.1, Metric.mem_ball_self hδ₁⟩
      Metric.isOpen_ball ⟨pq.2, Metric.mem_ball_self hδ₁⟩
  choose N hN using hmix_pair
  let M₀ : ℕ := (S ×ˢ S).sup N
  refine ⟨M₀ + 2, by omega, fun u v m hm ↦ ?_⟩
  obtain ⟨p, hpS, hup⟩ := hcover u
  obtain ⟨q, hqS, hvq⟩ := hcover v
  have hm_ge : N (p, q) ≤ m :=
    (Finset.le_sup (f := N) (Finset.mem_product.mpr ⟨hpS, hqS⟩)).trans (by omega)
  obtain ⟨w, ⟨z, hz_ball, rfl⟩, hw_ball⟩ := hN (p, q) m hm_ge
  refine ⟨z, ?_, ?_⟩
  · have hzp : dist p z < δ₁ := (dist_comm p z).trans_lt (Metric.mem_ball.mp hz_ball)
    dsimp only [δ₁] at hup hzp
    linarith [dist_triangle u p z]
  · have hwq : dist (f^[m] z) q < δ₁ := Metric.mem_ball.mp hw_ball
    dsimp only [δ₁] at hvq hwq
    linarith [dist_triangle_right (f^[m] z) v q]

private lemma block_strictMono_of_gap {k : ℕ} {a b : Fin k → ℕ} {M : ℕ} (hM : 2 ≤ M)
    (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) :
    ∀ {j₁ j₂ : Fin k}, j₁.1 < j₂.1 → b j₁ + 2 ≤ a j₂ := by
  intro j₁ j₂ hlt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have step : ∀ s : ℕ, ∀ (j : ℕ) (hj : j + (s + 1) < k),
      b ⟨j, by omega⟩ + 2 ≤ a ⟨j + (s + 1), hj⟩ := by
    intro s
    induction s with
    | zero =>
      intro j hj
      have hg := hgap j hj
      have heq : (⟨j + (0 + 1), hj⟩ : Fin k) = ⟨j + 1, hj⟩ := by ext; simp
      rw [heq]
      omega
    | succ s ih =>
      intro j hj
      have h1 := ih j (by omega)
      have h2 := hab ⟨j + (s + 1), by omega⟩
      have h3 := hgap (j + (s + 1)) (by omega)
      have heq : (⟨j + (s + 1) + 1, by omega⟩ : Fin k) = ⟨j + (s + 1 + 1), hj⟩ := by
        ext; simp; omega
      rw [heq] at h3
      omega
  have := step d j₁.1 (by omega)
  have hfin : (⟨j₁.1 + (d + 1), by omega⟩ : Fin k) = j₂ := by
    ext; simp; omega
  rw [hfin] at this
  exact this

private lemma block_start_mono {k : ℕ} {a b : Fin k → ℕ} {M : ℕ} (hM : 2 ≤ M)
    (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) :
    ∀ {j₁ j₂ : Fin k}, j₁.1 ≤ j₂.1 → a j₁ ≤ a j₂ := fun {j₁ j₂} hle ↦ by
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [Fin.ext heq]
  · have := block_strictMono_of_gap hM hab hgap hlt; have := hab j₁; omega

private noncomputable def piecewiseOrbitSeq {X : Type*} {k : ℕ} (hk : 0 < k)
    (a b : Fin k → ℕ) (blk gap : Fin k → ℕ → X) (tail : ℕ → X) (i : ℕ) : X :=
  if hi : a ⟨0, hk⟩ ≤ i then
    let j := (Finset.univ.filter fun j : Fin k ↦ a j ≤ i).max'
      ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    if i ≤ b j then blk j (i - a j)
    else if j.1 + 1 < k then gap j (i - (b j + 1))
    else tail (i - (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1))
  else blk ⟨0, hk⟩ 0

private lemma pseudoOrbit_piecewise_step {X : Type*} [MetricSpace X] (f : X → X)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) {a b : Fin k → ℕ} {M : ℕ} (hM : 2 ≤ M)
    (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩)
    (blk : Fin k → ℕ → X) (gap : Fin k → ℕ → X)
    (hblk : ∀ j i, f (blk j i) = blk j (i + 1))
    (hgap_step : ∀ j i, f (gap j i) = gap j (i + 1))
    (hleft : ∀ (j : ℕ) (hj : j + 1 < k),
      dist (f (blk ⟨j, by omega⟩ (b ⟨j, by omega⟩ - a ⟨j, by omega⟩)))
        (gap ⟨j, by omega⟩ 0) < δ)
    (hright : ∀ (j : ℕ) (hj : j + 1 < k),
      dist (f (gap ⟨j, by omega⟩ (a ⟨j + 1, hj⟩ - b ⟨j, by omega⟩ - 2)))
        (blk ⟨j + 1, hj⟩ 0) < δ)
    (tail : ℕ → X)
    (htail_step : ∀ i, f (tail i) = tail (i + 1))
    (htail_left : dist (f (blk ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ -
        a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩))) (tail 0) < δ) :
    (∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
      piecewiseOrbitSeq hk a b blk gap tail i = blk j (i - a j)) ∧
    (∀ i : ℕ, b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < i →
      piecewiseOrbitSeq hk a b blk gap tail i =
        tail (i - (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1))) ∧
    (∀ i : ℕ, a ⟨0, hk⟩ ≤ i →
      dist (f (piecewiseOrbitSeq hk a b blk gap tail i))
        (piecewiseOrbitSeq hk a b blk gap tail (i + 1)) < δ) := by
  let ξN : ℕ → X := piecewiseOrbitSeq hk a b blk gap tail
  have hmono := fun {j₁ j₂ : Fin k} ↦ block_start_mono hM hab hgap (j₁ := j₁) (j₂ := j₂)
  have hmax_eq : ∀ {i : ℕ} (ha0 : a ⟨0, hk⟩ ≤ i) (j : Fin k), a j ≤ i →
      (∀ hj : j.1 + 1 < k, i < a ⟨j.1 + 1, hj⟩) →
      (Finset.univ.filter fun j' : Fin k ↦ a j' ≤ i).max'
        ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩ = j := by
    intro i ha0 j haj htop
    set S := Finset.univ.filter fun j' : Fin k ↦ a j' ≤ i
    set jmax := S.max' ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
    have hj_le : j.1 ≤ jmax.1 := S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩)
    have hmax_mem : a jmax ≤ i := (Finset.mem_filter.mp (S.max'_mem _)).2
    rcases eq_or_lt_of_le hj_le with heq | hlt
    · exact Fin.ext heq.symm
    · have hj1 : j.1 + 1 < k := Nat.lt_of_le_of_lt hlt jmax.isLt
      have hle_a : a ⟨j.1 + 1, hj1⟩ ≤ a jmax :=
        hmono (j₁ := ⟨j.1 + 1, hj1⟩) (j₂ := jmax) hlt
      exact absurd (htop hj1) (not_lt.mpr (hle_a.trans hmax_mem))
  have hξ_blk : ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j → ξN i = blk j (i - a j) := by
    intro j i haj hbj
    have ha0 : a ⟨0, hk⟩ ≤ i := (hmono (j₁ := ⟨0, hk⟩) (j₂ := j) (Nat.zero_le _)).trans haj
    have htop : ∀ hj : j.1 + 1 < k, i < a ⟨j.1 + 1, hj⟩ := fun hj ↦ by
      have hg := hgap j.1 hj
      have hj' : (⟨j.1, Nat.lt_of_succ_lt hj⟩ : Fin k) = j := Fin.eta j j.isLt
      rw [hj'] at hg; omega
    dsimp only [ξN, piecewiseOrbitSeq]
    simp only [ha0, ↓reduceDIte]
    rw [hmax_eq ha0 j haj htop]
    simp only [hbj, ↓reduceIte]
  have hξ_gap : ∀ (j : Fin k) (hj : j.1 + 1 < k) (i : ℕ),
      b j < i → i < a ⟨j.1 + 1, hj⟩ → ξN i = gap j (i - (b j + 1)) := by
    intro j hj i hlo hhi
    have ha0 : a ⟨0, hk⟩ ≤ i :=
      (hmono (j₁ := ⟨0, hk⟩) (j₂ := j) (Nat.zero_le _)).trans ((hab j).trans hlo.le)
    have htop : ∀ hj' : j.1 + 1 < k, i < a ⟨j.1 + 1, hj'⟩ := fun _ ↦ hhi
    dsimp only [ξN, piecewiseOrbitSeq]
    simp only [ha0, ↓reduceDIte]
    rw [hmax_eq ha0 j ((hab j).trans hlo.le) htop]
    simp only [not_le.mpr hlo, ↓reduceIte, hj]
  have hξ_tail : ∀ i : ℕ, b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < i →
      ξN i = tail (i - (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1)) := by
    intro i hi
    have hlast_a : a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≤ i :=
      (hab ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).trans hi.le
    have ha0 : a ⟨0, hk⟩ ≤ i :=
      (hmono (j₁ := ⟨0, hk⟩) (j₂ := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
        (Nat.zero_le _)).trans hlast_a
    have htop : ∀ hj : (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).1 + 1 < k,
        i < a ⟨_, hj⟩ := fun hj ↦ by dsimp at hj; omega
    have hnotk : ¬ (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).1 + 1 < k := by
      dsimp; omega
    dsimp only [ξN, piecewiseOrbitSeq]
    simp only [ha0, ↓reduceDIte]
    rw [hmax_eq ha0 ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ hlast_a htop]
    simp only [not_le.mpr hi, ↓reduceIte, hnotk]
  refine ⟨hξ_blk, hξ_tail, fun i hi0 ↦ ?_⟩
  change dist (f (ξN i)) (ξN (i + 1)) < δ
  let S := Finset.univ.filter fun j' : Fin k ↦ a j' ≤ i
  have hj_mem := S.max'_mem ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  generalize hj_def : S.max' ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩ = j at hj_mem
  have haj : a j ≤ i := (Finset.mem_filter.mp hj_mem).2
  by_cases hbj : i ≤ b j
  · rcases lt_or_eq_of_le hbj with hlt | heq
    · rw [hξ_blk j i haj hbj, hξ_blk j (i + 1) (by omega) hlt,
        show i + 1 - a j = i - a j + 1 by omega, hblk, dist_self]; exact hδ
    · by_cases hjk : j.1 + 1 < k
      · have hg := hgap j.1 hjk
        have hj' : (⟨j.1, Nat.lt_of_succ_lt hjk⟩ : Fin k) = j := Fin.eta j j.isLt
        rw [hj'] at hg
        rw [hξ_blk j i haj hbj, heq,
          hξ_gap j hjk (b j + 1) (by omega) (by omega), Nat.sub_self]
        simpa only [Fin.eta] using hleft j.1 hjk
      · have hjl : j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
          ext; have := j.isLt; dsimp; omega
        subst hjl
        rw [hξ_blk _ i haj hbj, heq,
          hξ_tail (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1) (by omega), Nat.sub_self]
        exact htail_left
  · by_cases hjk : j.1 + 1 < k
    · have hnot : ⟨j.1 + 1, hjk⟩ ∉ S := fun hm ↦ by
        have hle := S.le_max' ⟨j.1 + 1, hjk⟩ hm
        rw [hj_def] at hle; change j.1 + 1 ≤ j.1 at hle; omega
      have hlt_a : i < a ⟨j.1 + 1, hjk⟩ := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      by_cases hi1 : i + 1 < a ⟨j.1 + 1, hjk⟩
      · rw [hξ_gap j hjk i (by omega) hlt_a,
          hξ_gap j hjk (i + 1) (by omega) hi1,
          show i + 1 - (b j + 1) = i - (b j + 1) + 1 by omega, hgap_step, dist_self]
        exact hδ
      · have hi_eq : i + 1 = a ⟨j.1 + 1, hjk⟩ := by omega
        rw [hξ_gap j hjk i (by omega) hlt_a,
          hξ_blk ⟨j.1 + 1, hjk⟩ (i + 1) (by omega) (hi_eq ▸ hab _),
          hi_eq, Nat.sub_self, show i - (b j + 1) = a ⟨j.1 + 1, hjk⟩ - b j - 2 by omega]
        simpa only [Fin.eta] using hright j.1 hjk
    · have hjl : j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
        ext; have := j.isLt; dsimp; omega
      subst hjl
      rw [hξ_tail i (by omega), hξ_tail (i + 1) (by omega),
        show i + 1 - (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1) =
          i - (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1) + 1 by omega,
        htail_step, dist_self]
      exact hδ

private lemma exists_mixing_piecewiseSeq {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hmix : Dynamics.IsTopologicallyMixing f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ {k : ℕ} (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ)
      (tail : ℕ → X),
      (∀ j : Fin k, a j ≤ b j) →
      (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
      (∀ i, f (tail i) = tail (i + 1)) →
      dist (f (f^[b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ -
        a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩]
        (x ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩))) (tail 0) < δ →
      ∃ ξN : ℕ → X,
        (∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j → ξN i = f^[i - a j] (x j)) ∧
        (∀ i : ℕ, b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < i →
          ξN i = tail (i - (b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1))) ∧
        (∀ i : ℕ, a ⟨0, hk⟩ ≤ i → dist (f (ξN i)) (ξN (i + 1)) < δ) := by
  classical
  obtain ⟨M, hM2, hbridge⟩ := exists_mixing_bridge hmix hδ
  refine ⟨M, hM2, fun {k} hk x a b tail hab hgap htail_step htail_left ↦ ?_⟩
  let blk : Fin k → ℕ → X := fun j r ↦ f^[r] (x j)
  have hblk_step : ∀ j r, f (blk j r) = blk j (r + 1) := fun j r ↦
    (Function.iterate_succ_apply' f r (x j)).symm
  have hbridge_gap : ∀ (j : ℕ) (hj : j + 1 < k), ∃ z : X,
      dist (f (blk ⟨j, by omega⟩ (b ⟨j, by omega⟩ - a ⟨j, by omega⟩))) z < δ ∧
      dist (f^[a ⟨j + 1, hj⟩ - b ⟨j, by omega⟩ - 1] z) (x ⟨j + 1, hj⟩) < δ := fun j hj ↦
    hbridge (f (blk ⟨j, by omega⟩ (b ⟨j, by omega⟩ - a ⟨j, by omega⟩)))
      (x ⟨j + 1, hj⟩) (a ⟨j + 1, hj⟩ - b ⟨j, by omega⟩ - 1) (by have := hgap j hj; omega)
  let gapZ : Fin k → X := fun j ↦
    if hj : j.1 + 1 < k then (hbridge_gap j.1 hj).choose else x j
  let gap : Fin k → ℕ → X := fun j r ↦ f^[r] (gapZ j)
  have hgap_step : ∀ j r, f (gap j r) = gap j (r + 1) := fun j r ↦
    (Function.iterate_succ_apply' f r (gapZ j)).symm
  have hleft : ∀ (j : ℕ) (hj : j + 1 < k),
      dist (f (blk ⟨j, by omega⟩ (b ⟨j, by omega⟩ - a ⟨j, by omega⟩)))
        (gap ⟨j, by omega⟩ 0) < δ := fun j hj ↦ by
    have hz : gapZ ⟨j, by omega⟩ = (hbridge_gap j hj).choose := by
      dsimp only [gapZ]; split_ifs; rfl
    simpa only [gap, Function.iterate_zero_apply, hz] using (hbridge_gap j hj).choose_spec.1
  have hright : ∀ (j : ℕ) (hj : j + 1 < k),
      dist (f (gap ⟨j, by omega⟩ (a ⟨j + 1, hj⟩ - b ⟨j, by omega⟩ - 2)))
        (blk ⟨j + 1, hj⟩ 0) < δ := fun j hj ↦ by
    have hz : gapZ ⟨j, by omega⟩ = (hbridge_gap j hj).choose := by
      dsimp only [gapZ]; split_ifs; rfl
    have hpow : (a ⟨j + 1, hj⟩ - b ⟨j, by omega⟩ - 2) + 1 =
        a ⟨j + 1, hj⟩ - b ⟨j, by omega⟩ - 1 := by have := hgap j hj; omega
    dsimp only [gap, blk]
    rw [hz, ← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, hpow,
      Function.iterate_zero_apply]
    exact (hbridge_gap j hj).choose_spec.2
  exact ⟨piecewiseOrbitSeq hk a b blk gap tail,
    pseudoOrbit_piecewise_step f hδ hk hM2 hab hgap blk gap hblk_step hgap_step
      hleft hright tail htail_step htail_left⟩

/-- **Bowen's Specification Theorem**: on a compact metric space, any homeomorphism with
two-sided shadowing and topological mixing has the specification property. -/
theorem isTopologicallyMixing_and_shadowing_implies_hasSpecification
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (hshad : Dynamics.HasTwoSidedShadowing f)
    (hmix : Dynamics.IsTopologicallyMixing (⇑f)) :
    Dynamics.HasSpecification (⇑f) := by
  classical
  rw [Dynamics.hasSpecification_iff_exists_gap]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hshad ε hε
  obtain ⟨M, hM2, hseq⟩ := exists_mixing_piecewiseSeq hmix hδ_pos
  refine ⟨M, fun k hk x a b hab hgap ↦ ?_⟩
  let tailStart := f ((⇑f)^[b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ -
    a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩] (x ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩))
  let tail : ℕ → X := fun r ↦ (⇑f)^[r] tailStart
  obtain ⟨ξN, hξ_blk, _, hξ_stepN⟩ := hseq hk x a b tail hab hgap
    (fun r ↦ (Function.iterate_succ_apply' (⇑f) r tailStart).symm)
    (by change dist tailStart ((⇑f)^[0] tailStart) < δ; simp [tailStart, hδ_pos])
  let ξ : ℤ → X := fun i ↦
    if (a ⟨0, hk⟩ : ℤ) ≤ i then ξN i.toNat else (f ^ (i - (a ⟨0, hk⟩ : ℤ))) (x ⟨0, hk⟩)
  have hξ : Dynamics.IsTwoSidedPseudoOrbit f δ ξ := by
    refine ⟨hδ_pos, fun i ↦ ?_⟩
    dsimp only [ξ]
    split_ifs
    · rw [show (i + 1).toNat = i.toNat + 1 by omega]; exact hξ_stepN i.toNat (by omega)
    · exfalso; omega
    · have hi1 : (i + 1).toNat = a ⟨0, hk⟩ := by omega
      have hneg1 : f ((f ^ (i - (a ⟨0, hk⟩ : ℤ))) (x ⟨0, hk⟩)) = x ⟨0, hk⟩ := by
        rw [show i - (a ⟨0, hk⟩ : ℤ) = -1 by omega, zpow_neg_one]; exact f.apply_symm_apply _
      rw [hneg1, hi1, hξ_blk ⟨0, hk⟩ (a ⟨0, hk⟩) le_rfl (hab _), Nat.sub_self,
        Function.iterate_zero_apply, dist_self]; exact hδ_pos
    · rw [show i + 1 - (a ⟨0, hk⟩ : ℤ) = 1 + (i - (a ⟨0, hk⟩ : ℤ)) by omega,
        Dynamics.homeomorph_zpow_add_apply, zpow_one, dist_self]; exact hδ_pos
  obtain ⟨y, _, hy⟩ := hδ ξ hξ
  refine ⟨y, fun j i hi1 hi2 ↦ ?_⟩
  have hge0 : (a ⟨0, hk⟩ : ℤ) ≤ (i : ℤ) := by
    have := block_start_mono hM2 hab hgap (j₁ := ⟨0, hk⟩) (j₂ := j) (Nat.zero_le _)
    change a ⟨0, hk⟩ ≤ a j at this; omega
  have hyi := hy (i : ℤ)
  rw [Dynamics.homeomorph_zpow_natCast_eq_iterate] at hyi
  have hξi : ξ (i : ℤ) = (⇑f)^[i - a j] (x j) := by
    dsimp only [ξ]
    rw [ite_eq_left_iff.mpr (fun hneg ↦ absurd hge0 hneg), Int.toNat_natCast, hξ_blk j i hi1 hi2]
  exact hξi ▸ hyi

/-- **Bowen's Periodic Specification Theorem**: on a compact metric space, every
topologically mixing topological Anosov homeomorphism satisfies `HasPeriodicSpecification`. -/
theorem hasPeriodicSpecification_of_isTopologicalAnosov_isTopologicallyMixing
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (han : Dynamics.IsTopologicalAnosov f)
    (hmix : Dynamics.IsTopologicallyMixing (⇑f)) :
    HasPeriodicSpecification (⇑f) := by
  classical
  rw [hasPeriodicSpecification_iff]
  obtain ⟨c, hexp⟩ := han.1
  intro ε hε
  obtain ⟨δ, hδ_pos, hclose⟩ := expansiveShadowing_implies_periodicClosing hexp han.2
    (lt_min hε (half_pos hexp.1)) (min_le_right _ _)
  obtain ⟨M, _, hbridge⟩ := exists_mixing_bridge hmix hδ_pos
  obtain ⟨M', hM'2, hseq⟩ := exists_mixing_piecewiseSeq hmix hδ_pos
  let M_fin : ℕ := max M M'
  refine ⟨M_fin, by omega, fun k hk x a b T hab hgap hwrap ↦ ?_⟩
  let a0 := a ⟨0, hk⟩
  let a' : Fin k → ℕ := fun j ↦ a j - a0
  let b' : Fin k → ℕ := fun j ↦ b j - a0
  have ha0_le : ∀ j : Fin k, a0 ≤ a j := fun j ↦
    block_start_mono (by omega : 2 ≤ M_fin) hab hgap (j₁ := ⟨0, hk⟩) (j₂ := j) (Nat.zero_le _)
  have hab' : ∀ j : Fin k, a' j ≤ b' j := fun j ↦ Nat.sub_le_sub_right (hab j) a0
  have hgap' : ∀ (j : ℕ) (hj : j + 1 < k),
      b' ⟨j, Nat.lt_of_succ_lt hj⟩ + M' ≤ a' ⟨j + 1, hj⟩ := fun j hj ↦ by
    have := hgap j hj; have := ha0_le ⟨j, Nat.lt_of_succ_lt hj⟩
    have := hab ⟨j, Nat.lt_of_succ_lt hj⟩; dsimp only [a', b', M_fin] at *; omega
  have hwrap' : b' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + M ≤ T := by
    have := ha0_le ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    have := hab ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩; dsimp only [b', M_fin] at *; omega
  have hT_pos : 0 < T := by have := hab' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩; omega
  obtain ⟨z_last, hz_left, hz_right⟩ :=
    hbridge (f ((⇑f)^[b' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ -
      a' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩] (x ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)))
      (x ⟨0, hk⟩) (T - b' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - 1) (by omega)
  let tail : ℕ → X := fun r ↦ (⇑f)^[r] z_last
  obtain ⟨ξN, hξ_blk, hξ_tail, hξ_stepN⟩ := hseq hk x a' b' tail hab' hgap'
    (fun r ↦ (Function.iterate_succ_apply' (⇑f) r z_last).symm)
    (by simpa only [tail, Function.iterate_zero_apply] using hz_left)
  let ξ : ℤ → X := fun i ↦ ξN (i % (T : ℤ)).toNat
  have hξ : Dynamics.IsTwoSidedPseudoOrbit f δ ξ := by
    refine ⟨hδ_pos, fun i ↦ ?_⟩
    dsimp only [ξ]; rw [mod_toNat_succ hT_pos i]; split_ifs with hlt
    · exact hξ_stepN (i % (T : ℤ)).toNat (by simp [a', a0])
    · have htop : (i % (T : ℤ)).toNat + 1 = T := by have := mod_toNat_lt hT_pos i; omega
      have ha0_zero : a' ⟨0, hk⟩ = 0 := Nat.sub_self a0
      rw [hξ_tail _ (by omega), hξ_blk ⟨0, hk⟩ 0 (by omega) (by omega), ha0_zero,
        Nat.sub_zero, Function.iterate_zero_apply]
      have hsub_eq : (i % (T : ℤ)).toNat -
          (b' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1) + 1 =
          T - b' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - 1 := by omega
      dsimp only [tail]
      rw [← Function.iterate_succ_apply' (⇑f), Nat.succ_eq_add_one, hsub_eq]
      exact hz_right
  obtain ⟨w, ⟨hw_per, hw_shad⟩, _⟩ :=
    hclose T hT_pos ξ (fun i ↦ by simp only [ξ, Int.add_emod_right]) hξ
  let y : X := (f ^ (-(a0 : ℤ))) w
  refine ⟨y, ?_, fun j i hi1 hi2 ↦ ?_⟩
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Dynamics.homeomorph_zpow_natCast_eq_iterate]
    dsimp only [y]
    rw [← Dynamics.homeomorph_zpow_add_apply, add_comm (T : ℤ),
      Dynamics.homeomorph_zpow_add_apply, Dynamics.homeomorph_zpow_natCast_eq_iterate, hw_per.eq]
  · have hiter : (⇑f)^[i] y = (f ^ ((i : ℤ) - (a0 : ℤ))) w := by
      dsimp only [y]
      rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate, ← Dynamics.homeomorph_zpow_add_apply,
        sub_eq_add_neg]
    have hlt_T : i - a0 < T := by
      have hlast : b' j ≤ b' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
        rcases eq_or_lt_of_le (show j.1 ≤ k - 1 by have := j.isLt; omega) with hl | hlt
        · rw [show j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ from Fin.ext hl]
        · have := block_strictMono_of_gap hM'2 hab' hgap'
            (j₁ := j) (j₂ := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) hlt
          have := hab' ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩; omega
      have := ha0_le j; have := hab j; have := hwrap'; dsimp only [b'] at hlast; omega
    have hmod : (((i : ℤ) - (a0 : ℤ)) % (T : ℤ)).toNat = i - a0 := by
      have h0 : 0 ≤ (i : ℤ) - (a0 : ℤ) := by have := ha0_le j; omega
      rw [Int.emod_eq_of_lt h0 (by omega)]; omega
    have hξ_eval : ξ ((i : ℤ) - (a0 : ℤ)) = (⇑f)^[i - a j] (x j) := by
      dsimp only [ξ]
      rw [hmod, hξ_blk j (i - a0) (by have := ha0_le j; dsimp only [a']; omega)
        (by have := ha0_le j; dsimp only [b']; omega),
        show i - a0 - a' j = i - a j by have := ha0_le j; dsimp only [a']; omega]
    have hw_dist := hw_shad.2 ((i : ℤ) - (a0 : ℤ))
    rw [← hiter, hξ_eval] at hw_dist
    exact hw_dist.trans_le (min_le_left _ _)

end PeriodicSpecification

/-! ### Part 3: Periodic-Orbit Growth Rate Equals Topological Entropy -/

section PeriodicGrowthEntropy

private lemma isTwoSidedExpansiveWith_compact_window
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} {c ε : ℝ}
    (hexp : Dynamics.IsTwoSidedExpansiveWith c f) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x y : X,
      (∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) x) ((f ^ k) y) ≤ c) → dist x y < ε := by
  let K : Set (X × X) := {p | ε ≤ dist p.1 p.2}
  have hK_compact : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  let U : ℤ → Set (X × X) := fun k ↦ {p | c < dist ((f ^ k) p.1) ((f ^ k) p.2)}
  have hU_open : ∀ k : ℤ, IsOpen (U k) := fun k ↦
    isOpen_lt continuous_const
      (((f ^ k).continuous.comp continuous_fst).dist ((f ^ k).continuous.comp continuous_snd))
  have hK_cov : K ⊆ ⋃ k : ℤ, U k := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := fun heq ↦ by
      have h0 : ε ≤ dist p.1 p.2 := hp
      rw [heq, dist_self] at h0
      linarith
    by_contra hnot
    simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hne (hexp.2 hnot)
  obtain ⟨S, hS⟩ := hK_compact.elim_finite_subcover U hU_open hK_cov
  let N : ℕ := S.sup Int.natAbs
  refine ⟨N, fun x y hwin ↦ ?_⟩
  by_contra! hle
  have hxy_cov := hS (show (x, y) ∈ K from hle)
  simp only [Set.mem_iUnion, exists_prop, U, Set.mem_ofPred_eq] at hxy_cov
  obtain ⟨k, hkS, hk_dist⟩ := hxy_cov
  have hk_le : |k| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs) hkS)
  exact hk_dist.not_ge (hwin k hk_le)

private lemma exists_coverMincard_uniform_le_pow
    {X : Type*} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ r : ℕ,
      Dynamics.coverMincard (⇑f) Set.univ {p : X × X | dist p.1 p.2 < c / 2} r ≤
        (M₀ : ℕ∞) ^ r := by
  let U₁ : SetRel X X := {p | dist p.1 p.2 < c / 4}
  let Uc : SetRel X X := {p | dist p.1 p.2 < c / 2}
  have hU₁_uni : U₁ ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨c / 4, by positivity, fun {_ _} h ↦ h⟩
  have : U₁.IsSymm := ⟨fun {a b} h ↦ by
    change dist b a < c / 4
    rw [dist_comm]
    exact h⟩
  have hcomp : U₁.comp U₁ ⊆ Uc := fun p hab ↦ by
    obtain ⟨z, haz, hzb⟩ := SetRel.mem_comp.mp hab
    have h1 : dist p.1 z < c / 4 := haz
    have h2 : dist z p.2 < c / 4 := hzb
    change dist p.1 p.2 < c / 2
    linarith [dist_triangle p.1 z p.2]
  obtain ⟨s₀, hs₀⟩ := Dynamics.exists_isDynCoverOf_of_isCompact_invariant
    isCompact_univ (Set.mapsTo_univ (f := ⇑f) Set.univ) hU₁_uni 1
  refine ⟨s₀.card, fun r ↦ ?_⟩
  obtain ⟨t, ht_cov, ht_card⟩ := hs₀.iterate_le_pow (Set.mapsTo_univ (f := ⇑f) Set.univ) r
  rw [one_mul] at ht_cov
  exact ((ht_cov.of_entourage_subset hcomp).coverMincard_le_card).trans (mod_cast ht_card)

private lemma homeomorph_zpow_iterate_iterate_eq {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (k : ℤ) (j N : ℕ) (hidx : 0 ≤ k + (j : ℤ) + (N : ℤ)) (y : X) :
    (f ^ k) ((⇑f)^[j] ((⇑f)^[N] y)) = (⇑f)^[(k + (j : ℤ) + (N : ℤ)).toNat] y := by
  rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate,
    ← Dynamics.homeomorph_zpow_natCast_eq_iterate, ← Dynamics.homeomorph_zpow_add_apply,
    ← Dynamics.homeomorph_zpow_add_apply, ← Dynamics.homeomorph_zpow_natCast_eq_iterate,
    Int.toNat_of_nonneg hidx]

/-- Any two-sided expansive homeomorphism of a compact metric space has finite topological
entropy. -/
theorem coverEntropy_lt_top_of_isTwoSidedExpansive
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : Dynamics.IsTwoSidedExpansive f) :
    Dynamics.coverEntropy (⇑f) Set.univ < ⊤ := by
  obtain ⟨c, hc⟩ := hexp
  have hc_pos : 0 < c := hc.1
  obtain ⟨M₀, hM₀⟩ := exists_coverMincard_uniform_le_pow f hc_pos
  let Uc : SetRel X X := {p | dist p.1 p.2 < c / 2}
  have hUc_uni : Uc ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨c / 2, by positivity, fun {_ _} h ↦ h⟩
  have hle : Dynamics.coverEntropy (⇑f) Set.univ ≤ (M₀ : ℝ≥0∞).log := by
    rw [Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist (⇑f) Set.univ]
    refine iSup₂_le fun ε hε ↦ ?_
    let Uε : SetRel X X := {p | dist p.1 p.2 < ε}
    obtain ⟨N, hN⟩ := isTwoSidedExpansiveWith_compact_window hc hε
    have hbound : ∀ n : ℕ, 1 ≤ n →
        ((Dynamics.coverMincard (⇑f) Set.univ Uε n : ℕ∞) : ℝ≥0∞) ≤
          (M₀ : ℝ≥0∞) ^ (2 * N) * (M₀ : ℝ≥0∞) ^ n := fun n _ ↦ by
      have hfin := Dynamics.coverMincard_finite_of_isCompact_invariant
        isCompact_univ (Set.mapsTo_univ (f := ⇑f) Set.univ) hUc_uni (n + 2 * N)
      obtain ⟨t, ht_cov, ht_card⟩ := (Dynamics.coverMincard_finite_iff _ _ _ _).mp hfin
      classical
      let t' := t.image ((⇑f)^[N])
      have ht'_cov : Dynamics.IsDynCoverOf (⇑f) Set.univ Uε n ↑t' := fun z _ ↦ by
        let x : X := (f.symm)^[N] z
        obtain ⟨y, hy_t, hx_ball⟩ := ht_cov (Set.mem_univ x)
        have hxy_dyn := (Dynamics.mem_dynEntourage (T := ⇑f)).mp (SetRel.mem_ball.mp hx_ball)
        have hzx : (⇑f)^[N] x = z := f.right_inv.iterate N z
        refine ⟨(⇑f)^[N] y, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy_t), ?_⟩
        rw [Dynamics.mem_dynEntourage]
        intro j _
        refine hN ((⇑f)^[j] z) ((⇑f)^[j] ((⇑f)^[N] y)) fun k hk ↦ ?_
        have hidx_nn : 0 ≤ k + (j : ℤ) + (N : ℤ) := by
          have := (abs_le.mp hk).1; omega
        have hidx_lt : (k + (j : ℤ) + (N : ℤ)).toNat < n + 2 * N := by
          have := (abs_le.mp hk).2; omega
        rw [← hzx, homeomorph_zpow_iterate_iterate_eq f k j N hidx_nn x,
          homeomorph_zpow_iterate_iterate_eq f k j N hidx_nn y]
        exact le_trans (hxy_dyn _ hidx_lt).le (half_le_self hc_pos.le)
      have hcard_le : Dynamics.coverMincard (⇑f) Set.univ Uε n ≤ (M₀ : ℕ∞) ^ (n + 2 * N) :=
        (ht'_cov.coverMincard_le_card).trans
          ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans
            (ht_card.trans_le (hM₀ (n + 2 * N))))
      have hcast := ENat.toENNReal_mono hcard_le
      rw [ENat.toENNReal_pow, ENat.toENNReal_coe, pow_add, mul_comm ((M₀ : ℝ≥0∞) ^ n)] at hcast
      exact hcast
    have hsup := ExpGrowth.expGrowthSup_le_of_eventually_le
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top M₀)) (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
    exact hsup.trans_eq ExpGrowth.expGrowthSup_pow
  exact hle.trans_lt (ENNReal.log_lt_top_iff.mpr (ENNReal.natCast_lt_top M₀))

/-- For a two-sided expansive homeomorphism of a compact metric space, the upper exponential
growth rate of periodic-point cardinalities is bounded above by topological entropy. -/
theorem expGrowthSup_encard_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : Dynamics.IsTwoSidedExpansive f) :
    ExpGrowth.expGrowthSup (fun n ↦ (Function.fixedPoints ((⇑f)^[n])).encard) ≤
      Dynamics.coverEntropy (⇑f) Set.univ := by
  obtain ⟨c, hc⟩ := hexp
  have hc_pos : 0 < c := hc.1
  let U : SetRel X X := {p | dist p.1 p.2 < c / 2}
  have hU_uni : U ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨c / 2, by positivity, fun {_ _} h ↦ h⟩
  have hle_net : ∀ n : ℕ, 1 ≤ n →
      ((Function.fixedPoints ((⇑f)^[n])).encard : ℝ≥0∞) ≤
        ((Dynamics.netMaxcard (⇑f) Set.univ U n : ℕ∞) : ℝ≥0∞) := fun n hn ↦ by
    have hfin : (Function.fixedPoints ((⇑f)^[n])).Finite :=
      Dynamics.IsTwoSidedExpansive.finite_isPeriodicPt ⟨c, hc⟩ hn
    let s : Finset X := hfin.toFinset
    have hs_net : Dynamics.IsDynNetIn (⇑f) Set.univ U n ↑s := by
      refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
      have hzx' := (Dynamics.mem_dynEntourage (T := ⇑f)).mp (SetRel.mem_ball.mp hzx)
      have hzy' := (Dynamics.mem_dynEntourage (T := ⇑f)).mp (SetRel.mem_ball.mp hzy)
      have hx_per : Function.IsPeriodicPt (⇑f) n x := hfin.mem_toFinset.mp hx
      have hy_per : Function.IsPeriodicPt (⇑f) n y := hfin.mem_toFinset.mp hy
      apply hxy
      refine hc.2 fun m ↦ ?_
      have hm_lt : (m % (n : ℤ)).toNat < n := by
        have := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hn); omega
      rw [Dynamics.homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hn hx_per m,
        Dynamics.homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hn hy_per m]
      have d1 : dist ((⇑f)^[(m % (n : ℤ)).toNat] x) ((⇑f)^[(m % (n : ℤ)).toNat] z) < c / 2 :=
        hzx' _ hm_lt
      have d2 : dist ((⇑f)^[(m % (n : ℤ)).toNat] y) ((⇑f)^[(m % (n : ℤ)).toNat] z) < c / 2 :=
        hzy' _ hm_lt
      linarith [dist_triangle_right ((⇑f)^[(m % (n : ℤ)).toNat] x)
        ((⇑f)^[(m % (n : ℤ)).toNat] y) ((⇑f)^[(m % (n : ℤ)).toNat] z)]
    have hcard := ENat.toENNReal_mono hs_net.card_le_netMaxcard
    rw [ENat.toENNReal_coe] at hcard
    have hs_enc : ((Function.fixedPoints ((⇑f)^[n])).encard : ℝ≥0∞) = (s.card : ℝ≥0∞) := by
      rw [hfin.encard_eq_coe, ENat.toENNReal_coe, ← Set.ncard_def,
        Set.ncard_eq_toFinset_card _ hfin]
    simpa only [hs_enc] using hcard
  have hbound := ExpGrowth.expGrowthSup_le_of_eventually_le ENNReal.one_ne_top
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by simpa only [one_mul] using hle_net n hn⟩)
  exact hbound.trans (Dynamics.netEntropyEntourage_le_coverEntropy (⇑f) Set.univ hU_uni)

private lemma fixedPoints_ncard_eventuallyEq_encard {X : Type*} (f : X → X)
    (hfin : ∀ n : ℕ, 1 ≤ n → (Function.fixedPoints (f^[n])).Finite) :
    (fun n ↦ ((Function.fixedPoints (f^[n])).ncard : ℝ≥0∞)) =ᶠ[Filter.atTop]
      (fun n ↦ (Function.fixedPoints (f^[n])).encard) :=
  Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have hfin' := hfin n hn
    dsimp only
    rw [Set.ncard_def]
    conv_rhs => rw [hfin'.encard_eq_coe, ENat.toENNReal_coe]⟩

/-- Finite-cardinality (`Set.ncard`) version of
`expGrowthSup_encard_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive`. -/
theorem expGrowthSup_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : Dynamics.IsTwoSidedExpansive f) :
    ExpGrowth.expGrowthSup (fun n ↦ ((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ≥0∞)) ≤
      Dynamics.coverEntropy (⇑f) Set.univ := by
  rw [ExpGrowth.expGrowthSup_congr
    (fixedPoints_ncard_eventuallyEq_encard (⇑f) fun _ hn ↦ hexp.finite_isPeriodicPt hn)]
  exact expGrowthSup_encard_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive hexp

private lemma linearGrowthInf_div_const_atTop (K : ℕ) (hK : 0 < K) :
    LinearGrowth.linearGrowthInf (fun m : ℕ ↦ ((m / K : ℕ) : EReal)) = ((K : ℝ)⁻¹ : EReal) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have htend_real :
      Filter.Tendsto (fun m : ℕ ↦ ((m / K : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (𝓝 (K : ℝ)⁻¹) := by
    have hlow : Filter.Tendsto (fun m : ℕ ↦ (K : ℝ)⁻¹ - 1 / (m : ℝ))
        Filter.atTop (𝓝 ((K : ℝ)⁻¹ - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hlt : (m : ℝ) - K < ((m / K : ℕ) : ℝ) * K := by
        have hnat := Nat.lt_mul_div_succ m hK
        have hcast : (m : ℝ) < ((K * (m / K + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
        push_cast at hcast
        linarith
      rw [le_div_iff₀ hm_pos, sub_mul, inv_mul_eq_div, one_div_mul_cancel hm_pos.ne']
      have hlt2 : (m : ℝ) / K - 1 < ((m / K : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos, add_mul, one_mul]
        linarith
      exact hlt2.le
    · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [div_le_iff₀ hm_pos, inv_mul_eq_div, le_div_iff₀ hK_pos]
      exact mod_cast Nat.div_mul_le_self m K
  have hcongr :
      (fun m : ℕ ↦ (((m / K : ℕ) : EReal) / (m : EReal))) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ ((((m / K : ℕ) : ℝ) / (m : ℝ) : ℝ) : EReal)) :=
    Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ by dsimp only; rw [EReal.coe_div]; rfl⟩
  rw [LinearGrowth.linearGrowthInf, Filter.liminf_congr hcongr]
  exact (EReal.tendsto_coe.mpr htend_real).liminf_eq

private lemma limsup_mul_add_div_le {u : ℕ → EReal} {L : EReal} (M : ℕ)
    (hL0 : 0 ≤ L) (hL_top : L < ⊤)
    (hstep : ∀ n : ℕ, 1 ≤ n → u n / ((n + M : ℕ) : EReal) ≤ L) :
    Filter.limsup (fun n : ℕ ↦ u n / (n : EReal)) Filter.atTop ≤ L := by
  have hL_real : L = (L.toReal : EReal) :=
    (EReal.coe_toReal hL_top.ne (lt_of_lt_of_le EReal.bot_lt_zero hL0).ne').symm
  have hle_lim : ∀ n : ℕ, 1 ≤ n →
      u n / (n : EReal) ≤ ((((n + M : ℕ) : ℝ) / (n : ℝ) : ℝ) : EReal) * L := fun n hn ↦ by
    have hpos_nm : (0 : EReal) < (((n + M : ℕ) : ℝ) : EReal) := by
      exact_mod_cast show (0 : ℝ) < (n + M : ℕ) by positivity
    have h1 := hstep n hn
    rw [show ((n + M : ℕ) : EReal) = (((n + M : ℕ) : ℝ) : EReal) from rfl,
      EReal.div_le_iff_le_mul hpos_nm (EReal.coe_ne_top _)] at h1
    have hpos_n : (0 : EReal) < ((n : ℝ) : EReal) := by
      exact_mod_cast show (0 : ℝ) < n by positivity
    rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl,
      EReal.div_le_iff_le_mul hpos_n (EReal.coe_ne_top _)]
    refine h1.trans_eq ?_
    rw [hL_real, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have htend_rhs :
      Filter.Tendsto
        (fun n : ℕ ↦ ((((n + M : ℕ) : ℝ) / (n : ℝ) : ℝ) : EReal) * L)
        Filter.atTop (𝓝 L) := by
    have htend_frac :
        Filter.Tendsto (fun n : ℕ ↦ ((n + M : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
      have hcongr :
          (fun n : ℕ ↦ ((n + M : ℕ) : ℝ) / (n : ℝ)) =ᶠ[Filter.atTop]
            (fun n : ℕ ↦ 1 + (M : ℝ) / (n : ℝ)) :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; rw [add_div, div_self hn0]⟩
      rw [Filter.tendsto_congr' hcongr]
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
    have htend_prod := htend_frac.mul_const L.toReal
    rw [one_mul] at htend_prod
    conv_rhs => rw [hL_real]
    have hfun :
        (fun n : ℕ ↦ ((((n + M : ℕ) : ℝ) / (n : ℝ) : ℝ) : EReal) * L) =
          fun n : ℕ ↦ (((((n + M : ℕ) : ℝ) / (n : ℝ)) * L.toReal : ℝ) : EReal) := by
      ext n; conv_lhs => rw [hL_real]; rw [← EReal.coe_mul]
    rw [hfun]
    exact EReal.tendsto_coe.mpr htend_prod
  exact (Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hle_lim⟩)).trans_eq
    htend_rhs.limsup_eq

/-- If `f : X → X` on a compact nonempty pseudometric space has periodic specification, then
topological entropy is bounded above by the lower exponential growth rate of fixed-point
cardinalities (`Set.encard`). -/
theorem coverEntropy_le_expGrowthInf_encard_fixedPoints_of_hasPeriodicSpecification
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] {f : X → X}
    (hspec : HasPeriodicSpecification f) :
    Dynamics.coverEntropy f Set.univ ≤
      ExpGrowth.expGrowthInf (fun n ↦ (Function.fixedPoints (f^[n])).encard) := by
  let u : ℕ → ℝ≥0∞ := fun m ↦ (Function.fixedPoints (f^[m])).encard
  rw [Dynamics.coverEntropy_eq_iSup_basis_netEntropyEntourage
    Metric.uniformity_basis_dist f Set.univ]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨M, hM_pos, hM⟩ := (hasPeriodicSpecification_iff.mp hspec) (ε / 2) (half_pos hε)
  have hu_ge_one : ∀ᶠ m in Filter.atTop, (1 : ℝ≥0∞) ≤ u m :=
    Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ by
      obtain ⟨y, hy_per, _⟩ := hM 1 Nat.zero_lt_one (fun _ ↦ Classical.arbitrary X)
        (fun _ ↦ 0) (fun _ ↦ 0) m (fun _ ↦ le_rfl) (fun j hj ↦ by omega)
        (by simpa only [Nat.zero_add] using hm)
      have hne : (Function.fixedPoints (f^[m])).encard ≠ 0 :=
        Set.encard_ne_zero.mpr ⟨y, hy_per⟩
      simpa only [u,
        ← ENat.toENNReal_one] using ENat.toENNReal_mono (Order.one_le_iff_ne_zero.mpr hne)⟩
  have hu_nonneg : 0 ≤ ExpGrowth.expGrowthInf u :=
    (ExpGrowth.expGrowthInf_eventually_monotone hu_ge_one).trans_eq'
      (ExpGrowth.expGrowthInf_const one_ne_zero ENNReal.one_ne_top)
  rcases eq_top_or_lt_top (ExpGrowth.expGrowthInf u) with htop | hlt_top
  · rw [htop]; exact le_top
  let U : SetRel X X := {p | dist p.1 p.2 < ε}
  have hU_uni : U ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} h ↦ h⟩
  refine limsup_mul_add_div_le M hu_nonneg hlt_top fun n hn ↦ ?_
  have hnet_lt : Dynamics.netMaxcard f Set.univ U n < ⊤ :=
    (Dynamics.netMaxcard_le_coverMincard f Set.univ n).trans_lt
      (Dynamics.coverMincard_finite_of_isCompact_invariant
        isCompact_univ (fun _ _ ↦ Set.mem_univ _) hU_uni n)
  obtain ⟨E, hE_net, hE_card⟩ := (Dynamics.netMaxcard_finite_iff f Set.univ U n).mp hnet_lt
  have hE_pos : 1 ≤ E.card := by
    have h1 := (Dynamics.one_le_netMaxcard_iff f Set.univ U n).mpr Set.univ_nonempty
    rw [← hE_card] at h1
    exact Nat.cast_le.mp h1
  have hinj : ∀ m : ℕ, n + M ≤ m → (E.card : ℝ≥0∞) ^ (m / (n + M)) ≤ u m := fun m hm ↦ by
    let q : ℕ := m / (n + M)
    have hq_pos : 0 < q := Nat.div_pos hm (by omega)
    let a : Fin q → ℕ := fun j ↦ j.1 * (n + M)
    let b : Fin q → ℕ := fun j ↦ j.1 * (n + M) + (n - 1)
    have hab : ∀ j : Fin q, a j ≤ b j := fun j ↦ Nat.le_add_right _ _
    have hgap : ∀ (j : ℕ) (hj : j + 1 < q),
        b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩ := fun j hj ↦ by
      dsimp only [a, b]; rw [add_mul, one_mul]; omega
    have hwrap : b ⟨q - 1, Nat.sub_lt hq_pos Nat.zero_lt_one⟩ + M ≤ a ⟨0, hq_pos⟩ + m := by
      dsimp only [a, b]
      have hqm : q * (n + M) ≤ m := Nat.div_mul_le_self m (n + M)
      have hq_eq : (q - 1) * (n + M) + (n + M) = q * (n + M) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
      omega
    have hchoice : ∀ v : Fin q → E, ∃ y : X,
        Function.IsPeriodicPt f m y ∧
          ∀ (j : Fin q) (i : ℕ), a j ≤ i → i ≤ b j →
            dist (f^[i] y) (f^[i - a j] (v j).1) < ε / 2 := fun v ↦
      hM q hq_pos (fun j ↦ (v j).1) a b m hab hgap hwrap
    choose Φ hΦ_per hΦ_dist using hchoice
    have hΦ_inj : Function.Injective Φ := fun v₁ v₂ hEq ↦ by
      by_contra hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hj_val : (v₁ j).1 ≠ (v₂ j).1 := fun hval ↦ hj (Subtype.ext hval)
      have hnot_ball : (v₂ j).1 ∉ (Dynamics.dynEntourage f U n).inv.ball (v₁ j).1 := by
        have hself : (v₂ j).1 ∈ (Dynamics.dynEntourage f U n).inv.ball (v₂ j).1 := by
          rw [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage]
          intro k _
          change dist (f^[k] (v₂ j).1) (f^[k] (v₂ j).1) < ε
          simpa only [dist_self] using hε
        exact fun hmem ↦ (Set.disjoint_left.mp
          (hE_net.2 (Finset.mem_coe.mpr (v₁ j).2) (Finset.mem_coe.mpr (v₂ j).2) hj_val)
          hmem hself).elim
      rw [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage] at hnot_ball
      push Not at hnot_ball
      obtain ⟨k, hk, hdist_ge⟩ := hnot_ball
      have hdist_ge' : ε ≤ dist (f^[k] (v₁ j).1) (f^[k] (v₂ j).1) := not_lt.mp hdist_ge
      let i : ℕ := a j + k
      have hi1 : a j ≤ i := Nat.le_add_right _ _
      have hi2 : i ≤ b j := by dsimp only [i, a, b]; omega
      have d1 := hΦ_dist v₁ j i hi1 hi2
      have d2 := hΦ_dist v₂ j i hi1 hi2
      rw [hEq, show i - a j = k by omega] at d1
      rw [show i - a j = k by omega] at d2
      linarith [dist_triangle_left (f^[k] (v₁ j).1) (f^[k] (v₂ j).1) (f^[i] (Φ v₂))]
    have hsub : (Set.range Φ) ⊆ Function.fixedPoints (f^[m]) := by
      rintro _ ⟨v, rfl⟩; exact hΦ_per v
    have hfin_range : (Set.range Φ).Finite := Set.finite_range Φ
    have hle_enc := ENat.toENNReal_mono (Set.encard_le_encard hsub)
    rw [Set.Finite.encard_eq_coe hfin_range, ENat.toENNReal_coe, ← Set.ncard_def,
      Set.ncard_range_of_injective hΦ_inj, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin] at hle_enc
    simpa only [Nat.cast_pow] using hle_enc
  have hcomp := ExpGrowth.le_expGrowthInf_comp (u := fun r ↦ (E.card : ℝ≥0∞) ^ r)
    (v := fun m ↦ m / (n + M))
    (Filter.Eventually.of_forall fun r ↦ one_le_pow₀ (by exact_mod_cast hE_pos))
    (Nat.tendsto_div_const_atTop (by omega))
  rw [linearGrowthInf_div_const_atTop (n + M) (by omega), ExpGrowth.expGrowthInf_pow] at hcomp
  have hcomp_le := hcomp.trans (ExpGrowth.expGrowthInf_eventually_monotone
    (Filter.eventually_atTop.mpr ⟨n + M, hinj⟩))
  have hlog_eq : (E.card : ℝ≥0∞).log =
      ((Dynamics.netMaxcard f Set.univ U n : ℕ∞) : ℝ≥0∞).log := by
    rw [← hE_card, ENat.toENNReal_coe]
  rw [hlog_eq] at hcomp_le
  rwa [show (((n + M : ℕ) : ℝ)⁻¹ : EReal) = (((n + M : ℕ) : EReal))⁻¹ by
    rw [← EReal.coe_inv]; rfl, ← EReal.div_eq_inv_mul] at hcomp_le

/-- Finite-cardinality (`Set.ncard`) version of
`coverEntropy_le_expGrowthInf_encard_fixedPoints_of_hasPeriodicSpecification` when fixed-point sets
are finite for all `n ≥ 1`. -/
theorem coverEntropy_le_expGrowthInf_fixedPoints_of_hasPeriodicSpecification
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] {f : X → X}
    (hspec : HasPeriodicSpecification f)
    (hfin : ∀ n : ℕ, 1 ≤ n → (Function.fixedPoints (f^[n])).Finite) :
    Dynamics.coverEntropy f Set.univ ≤
      ExpGrowth.expGrowthInf (fun n ↦ ((Function.fixedPoints (f^[n])).ncard : ℝ≥0∞)) := by
  rw [ExpGrowth.expGrowthInf_congr (fixedPoints_ncard_eventuallyEq_encard f hfin)]
  exact coverEntropy_le_expGrowthInf_encard_fixedPoints_of_hasPeriodicSpecification hspec

/-- **Bowen's Periodic-Orbit Growth Theorem**: for a two-sided expansive homeomorphism with
periodic specification on a nonempty compact metric space, both the lower and upper exponential
growth rates of periodic-point counts equal the finite topological entropy, and the limit
`log (#Fix(f^n)) / n` converges to the topological entropy. -/
theorem bowenSpecification_periodicGrowth_eq_topEnt
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (hexp : Dynamics.IsTwoSidedExpansive f)
    (hspec : HasPeriodicSpecification (⇑f)) :
    ExpGrowth.expGrowthInf (fun n ↦ ((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ≥0∞)) =
        Dynamics.coverEntropy (⇑f) Set.univ ∧
      ExpGrowth.expGrowthSup (fun n ↦ ((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ≥0∞)) =
        Dynamics.coverEntropy (⇑f) Set.univ ∧
      Dynamics.coverEntropy (⇑f) Set.univ < ⊤ ∧
      Filter.Tendsto
        (fun n : ℕ ↦ Real.log (((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ)) / n)
        Filter.atTop (𝓝 (Dynamics.coverEntropy (⇑f) Set.univ).toReal) := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ ((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ≥0∞)
  have hfin : ∀ n : ℕ, 1 ≤ n → (Function.fixedPoints ((⇑f)^[n])).Finite :=
    fun _ hn ↦ hexp.finite_isPeriodicPt hn
  have hlow := coverEntropy_le_expGrowthInf_fixedPoints_of_hasPeriodicSpecification hspec hfin
  have hup := expGrowthSup_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive hexp
  have hinf_eq : ExpGrowth.expGrowthInf u = Dynamics.coverEntropy (⇑f) Set.univ :=
    le_antisymm (ExpGrowth.expGrowthInf_le_expGrowthSup.trans hup) hlow
  have hsup_eq : ExpGrowth.expGrowthSup u = Dynamics.coverEntropy (⇑f) Set.univ :=
    le_antisymm hup (hlow.trans ExpGrowth.expGrowthInf_le_expGrowthSup)
  have hlt_top := coverEntropy_lt_top_of_isTwoSidedExpansive hexp
  have hnonneg : 0 ≤ Dynamics.coverEntropy (⇑f) Set.univ :=
    Dynamics.coverEntropy_nonneg (⇑f) Set.univ_nonempty
  have hcoe : Dynamics.coverEntropy (⇑f) Set.univ =
      ((Dynamics.coverEntropy (⇑f) Set.univ).toReal : EReal) :=
    (EReal.coe_toReal hlt_top.ne (lt_of_lt_of_le EReal.bot_lt_zero hnonneg).ne').symm
  have htend_ereal :
      Filter.Tendsto (fun n : ℕ ↦ (u n).log / (n : EReal)) Filter.atTop
        (𝓝 ((Dynamics.coverEntropy (⇑f) Set.univ).toReal : EReal)) :=
    tendsto_of_le_liminf_of_limsup_le (hcoe ▸ hinf_eq.symm.le) (hcoe ▸ hsup_eq.le)
  obtain ⟨M, _, hM⟩ := (hasPeriodicSpecification_iff.mp hspec) 1 one_pos
  have hcongr_real :
      (fun n : ℕ ↦ (u n).log / (n : EReal)) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦
          ((Real.log (((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ)) / n : ℝ) : EReal)) :=
    Filter.eventually_atTop.mpr ⟨max M 1, fun n hn ↦ by
      have hnM : M ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨y, hy_per, _⟩ := hM 1 Nat.zero_lt_one (fun _ ↦ Classical.arbitrary X)
        (fun _ ↦ 0) (fun _ ↦ 0) n (fun _ ↦ le_rfl) (fun j hj ↦ by omega)
        (by simpa only [Nat.zero_add] using hnM)
      have hcard_pos : 0 < (Function.fixedPoints ((⇑f)^[n])).ncard :=
        (Set.ncard_pos (hfin n hn1)).mpr ⟨y, hy_per⟩
      have hreal_pos : (0 : ℝ) < ((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ) :=
        Nat.cast_pos.mpr hcard_pos
      dsimp only [u]
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos hreal_pos, EReal.coe_div]
      rfl⟩
  have htend_real := EReal.tendsto_coe.mp (htend_ereal.congr' hcongr_real)
  exact ⟨hinf_eq, hsup_eq, hlt_top, htend_real⟩

/-- Periodic-orbit growth rate equals topological entropy for every topologically mixing
topological Anosov homeomorphism on a nonempty compact metric space. -/
theorem bowenPeriodicGrowth_eq_topEnt_of_isTopologicalAnosov_isTopologicallyMixing
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (hanosov : Dynamics.IsTopologicalAnosov f)
    (hmix : Dynamics.IsTopologicallyMixing (⇑f)) :
    ExpGrowth.expGrowthInf (fun n ↦ ((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ≥0∞)) =
        Dynamics.coverEntropy (⇑f) Set.univ ∧
      ExpGrowth.expGrowthSup (fun n ↦ ((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ≥0∞)) =
        Dynamics.coverEntropy (⇑f) Set.univ ∧
      Dynamics.coverEntropy (⇑f) Set.univ < ⊤ ∧
      Filter.Tendsto
        (fun n : ℕ ↦ Real.log (((Function.fixedPoints ((⇑f)^[n])).ncard : ℝ)) / n)
        Filter.atTop (𝓝 (Dynamics.coverEntropy (⇑f) Set.univ).toReal) :=
  bowenSpecification_periodicGrowth_eq_topEnt hanosov.1
    (hasPeriodicSpecification_of_isTopologicalAnosov_isTopologicallyMixing hanosov hmix)

/-- Negative sharpness witness: the identity map on a nontrivial metric space does not satisfy
periodic specification. -/
theorem not_hasPeriodicSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasPeriodicSpecification (id : X → X) := fun h ↦
  Dynamics.not_hasSpecification_id (X := X) h.hasSpecification

end PeriodicGrowthEntropy

end PaperLib.Dynamics.Anosov.PeriodicSpecification
