/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.InfiniteVolume

import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.AbelianAcceptableToppling
import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.SupercriticalActivity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# One-Dimensional Activated Random Walk Fixation Phase Transition

This module proves the Rolla–Sidoravicius (2012) one-dimensional fixation phase transition for
activated random walk (ARW) on `ℤ` unconditionally under standard Lean axioms: for every sleep rate
`lam > 0`, i.i.d. `{0, 1}`-valued Bernoulli initial configurations of density
`0 ≤ ζ < lam / (1 + lam)` fixate locally almost surely, and consequently the critical density
satisfies `0 < lam / (1 + lam) ≤ arwCriticalDensity 1 lam ≤ 1`.

## References

* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative
  stochastic dynamics on `ℤ`*, Invent. Math. 188 (2012), 127–150.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. One-dimensional lattice geometry -/
section OneDimGeometry
/-- Canonical embedding `ℤ → (Fin 1 → ℤ)` mapping `z` to the constant `1`-tuple `fun _ ↦ z`. -/
def site1 (z : ℤ) : Fin 1 → ℤ := fun _ ↦ z
/-- Pointwise evaluation of `site1`. -/
@[simp] theorem site1_apply (z : ℤ) (i : Fin 1) : site1 z i = z := by unfold site1; rfl
private theorem site1_injective : Function.Injective site1 := fun _ _ h ↦ congrFun h 0
private theorem site1_eq_iff {z₁ z₂ : ℤ} : site1 z₁ = site1 z₂ ↔ z₁ = z₂ := site1_injective.eq_iff
private theorem eq_site1 (x : Fin 1 → ℤ) : x = site1 (x 0) :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl
private theorem mem_latticeNeighbors_one_iff (x y : ℤ) :
    site1 y ∈ latticeNeighbors 1 (site1 x) ↔ y = x + 1 ∨ y = x - 1 := by
  rw [mem_latticeNeighbors_iff]
  refine ⟨fun ⟨⟨i, b⟩, h⟩ ↦ ?_, fun h ↦ h.elim
    (fun hy ↦ ⟨(0, true), funext fun i ↦ by rw [Fin.eq_zero i, hy]; simp⟩)
    (fun hy ↦ ⟨(0, false), funext fun i ↦ by rw [Fin.eq_zero i, hy]; simp [sub_eq_add_neg]⟩)⟩
  have hi := congrFun h 0; have hi0 : i = 0 := Fin.eq_zero i; subst hi0
  simp only [Pi.add_apply, site1_apply, latticeSignedBasis_apply,
    ↓reduceIte] at hi
  cases b <;> simp at hi <;> omega
private theorem latticeNeighbors_one_neg_iff (x y : Fin 1 → ℤ) :
    -y ∈ latticeNeighbors 1 (-x) ↔ y ∈ latticeNeighbors 1 x := by
  rw [eq_site1 x, eq_site1 y, show -site1 (x 0) = site1 (-x 0) from rfl,
    show -site1 (y 0) = site1 (-y 0) from rfl,
    mem_latticeNeighbors_one_iff, mem_latticeNeighbors_one_iff]; omega
/-- The positive one-dimensional lattice interval `[1, N]` embedded in `Fin 1 → ℤ`. -/
def posInterval (N : ℕ) : Finset (Fin 1 → ℤ) := (Finset.Icc (1 : ℤ) N).image site1
/-- Definitional expansion of `posInterval`. -/
theorem posInterval_def (N : ℕ) :
    posInterval N = (Finset.Icc (1 : ℤ) N).image site1 := by unfold posInterval; rfl
/-- Membership characterization for `posInterval N`. -/
@[simp] theorem mem_posInterval_iff {N : ℕ} {x : Fin 1 → ℤ} :
    x ∈ posInterval N ↔ 1 ≤ x 0 ∧ x 0 ≤ (N : ℤ) := by
  rw [posInterval_def, Finset.mem_image]
  exact ⟨fun ⟨_, hz, hx⟩ ↦ hx ▸ Finset.mem_Icc.mp hz,
    fun hx ↦ ⟨x 0, Finset.mem_Icc.mpr hx, (eq_site1 x).symm⟩⟩
/-- The negative one-dimensional lattice interval `[-N, -1]` embedded in `Fin 1 → ℤ`. -/
def negInterval (N : ℕ) : Finset (Fin 1 → ℤ) := (Finset.Icc (-(N : ℤ)) (-1)).image site1
/-- Definitional expansion of `negInterval`. -/
theorem negInterval_def (N : ℕ) :
    negInterval N = (Finset.Icc (-(N : ℤ)) (-1)).image site1 := by unfold negInterval; rfl
/-- Membership characterization for `negInterval N`. -/
@[simp] theorem mem_negInterval_iff {N : ℕ} {x : Fin 1 → ℤ} :
    x ∈ negInterval N ↔ -(N : ℤ) ≤ x 0 ∧ x 0 ≤ -1 := by
  rw [negInterval_def, Finset.mem_image]
  exact ⟨fun ⟨_, hz, hx⟩ ↦ hx ▸ Finset.mem_Icc.mp hz,
    fun hx ↦ ⟨x 0, Finset.mem_Icc.mpr hx, (eq_site1 x).symm⟩⟩
private theorem posInterval_image_neg (N : ℕ) : (posInterval N).image (-·) = negInterval N := by
  ext x; simp only [Finset.mem_image, mem_posInterval_iff, mem_negInterval_iff]
  exact ⟨fun ⟨_, hy, hx⟩ ↦ by subst hx; simp only [Pi.neg_apply]; omega,
    fun hx ↦ ⟨-x, ⟨by simp; omega, by simp; omega⟩, neg_neg x⟩⟩
private theorem disjoint_posInterval_negInterval (N : ℕ) :
    Disjoint (posInterval N) (negInterval N) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_posInterval_iff] at h1; rw [mem_negInterval_iff] at h2; omega
end OneDimGeometry

/-! ### 2. Deterministic 1D single-particle settling and acceptable toppling -/
section DeterministicSettling
private def walkStep (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ) (r : ℤ)
    (st : ℤ × ((Fin 1 → ℤ) → ℕ)) : ℤ × ((Fin 1 → ℤ) → ℕ) :=
  if r < st.1 ∧ st.1 ≤ (N : ℤ) then
    ((ξ (site1 st.1) (st.2 (site1 st.1))) 0,
      Function.update st.2 (site1 st.1) (st.2 (site1 st.1) + 1))
  else st
private def walkIter (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ) (r y : ℤ)
    (k₀ : (Fin 1 → ℤ) → ℕ) (t : ℕ) : ℤ × ((Fin 1 → ℤ) → ℕ) := (walkStep ξ N r)^[t] (y, k₀)
private theorem walkIter_succ (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ) (r y : ℤ)
    (k₀ : (Fin 1 → ℤ) → ℕ) (t : ℕ) :
    walkIter ξ N r y k₀ (t + 1) = walkStep ξ N r (walkIter ξ N r y k₀ t) :=
  Function.iterate_succ_apply' (walkStep ξ N r) t (y, k₀)
private theorem walkIter_bounds {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (hadj : ∀ x k, ξ x k ∈ latticeNeighbors 1 x) {N : ℕ} {r y : ℤ}
    (hy1 : r ≤ y) (hy2 : y ≤ N) (k₀ : (Fin 1 → ℤ) → ℕ) (t : ℕ) :
    r ≤ (walkIter ξ N r y k₀ t).1 ∧ (walkIter ξ N r y k₀ t).1 ≤ (N : ℤ) + 1 := by
  induction t with
  | zero => exact ⟨hy1, by simp [walkIter]; omega⟩
  | succ t ih =>
    rw [walkIter_succ, walkStep]; split_ifs with h
    · have hnbr := hadj (site1 (walkIter ξ N r y k₀ t).1)
        ((walkIter ξ N r y k₀ t).2 (site1 (walkIter ξ N r y k₀ t).1))
      rw [eq_site1 (ξ _ _), mem_latticeNeighbors_one_iff] at hnbr; omega
    · exact ih
private theorem walkIter_odom_le_step {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)} {N : ℕ} {r y : ℤ}
    (k₀ : (Fin 1 → ℤ) → ℕ) (t : ℕ) (x : Fin 1 → ℤ) :
    (walkIter ξ N r y k₀ t).2 x ≤ (walkIter ξ N r y k₀ (t + 1)).2 x := by
  rw [walkIter_succ, walkStep]; split_ifs
  · by_cases hx : x = site1 (walkIter ξ N r y k₀ t).1 <;> simp [hx]
  · exact le_rfl
private theorem walkIter_odom_ge_init {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)} {N : ℕ} {r y : ℤ}
    (k₀ : (Fin 1 → ℤ) → ℕ) (t : ℕ) (x : Fin 1 → ℤ) : k₀ x ≤ (walkIter ξ N r y k₀ t).2 x :=
  Nat.rec le_rfl (fun t ih ↦ ih.trans (walkIter_odom_le_step k₀ t x)) t
private theorem walkIter_odom_eq_of_not_mem {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)} {N : ℕ} {r y : ℤ}
    (k₀ : (Fin 1 → ℤ) → ℕ) (t : ℕ) {x : Fin 1 → ℤ} (hx : ¬ (r < x 0 ∧ x 0 ≤ (N : ℤ))) :
    (walkIter ξ N r y k₀ t).2 x = k₀ x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walkIter_succ, walkStep]; split_ifs with h
    · simp [show x ≠ site1 (walkIter ξ N r y k₀ t).1 from fun heq ↦ hx (heq ▸ h), ih]
    · exact ih
private theorem walkIter_sum_odom {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)} {N : ℕ} {r y : ℤ}
    (k₀ : (Fin 1 → ℤ) → ℕ) (hstay : ∀ t, r < (walkIter ξ N r y k₀ t).1 ∧
      (walkIter ξ N r y k₀ t).1 ≤ (N : ℤ)) (t : ℕ) :
    ∑ z ∈ Finset.Ioc r (N : ℤ), ((walkIter ξ N r y k₀ t).2 (site1 z) - k₀ (site1 z)) = t := by
  induction t with
  | zero => simp [walkIter]
  | succ t ih =>
    have ht := hstay t; set st := walkIter ξ N r y k₀ t with hst_def
    have hge := walkIter_odom_ge_init (ξ := ξ) (N := N) (r := r) (y := y) k₀ t (site1 st.1)
    rw [← hst_def] at hge
    have hstep : ∑ z ∈ Finset.Ioc r (N : ℤ),
        ((walkIter ξ N r y k₀ (t + 1)).2 (site1 z) - k₀ (site1 z)) =
        ∑ z ∈ Finset.Ioc r (N : ℤ), ((st.2 (site1 z) - k₀ (site1 z)) + if z = st.1 then 1 else 0) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [walkIter_succ, ← hst_def, walkStep, ite_eq_left ht]
        by_cases hz : z = st.1
        · subst hz; simp; omega
        · simp [hz, Function.update_of_ne (mt site1_eq_iff.mp hz)]
    rw [hstep, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_Ioc.mpr ht)]
private theorem walkIter_stepCount_le_next_odom {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)} {N : ℕ}
    {r y : ℤ} (k₀ : (Fin 1 → ℤ) → ℕ)
    (hstay : ∀ t, r < (walkIter ξ N r y k₀ t).1 ∧ (walkIter ξ N r y k₀ t).1 ≤ (N : ℤ))
    {z : ℤ} (t : ℕ) :
    stepCount ξ (site1 z) (site1 (z + 1)) ((walkIter ξ N r y k₀ t).2 (site1 z)) -
      stepCount ξ (site1 z) (site1 (z + 1)) (k₀ (site1 z)) ≤
      (walkIter ξ N r y k₀ (t + 1)).2 (site1 (z + 1)) - k₀ (site1 (z + 1)) := by
  induction t with
  | zero => simp [walkIter]
  | succ t ih =>
    have ht := hstay t; have ht1 := hstay (t + 1); set st := walkIter ξ N r y k₀ t with hst_def
    have h1 := stepCount_mono ξ (site1 z) (site1 (z + 1))
      (walkIter_odom_ge_init (ξ := ξ) (N := N) (r := r) (y := y) k₀ t (site1 z))
    have h2 := walkIter_odom_ge_init (ξ := ξ) (N := N) (r := r) (y := y) k₀ (t + 1) (site1 (z + 1))
    have h3 := walkIter_odom_le_step (ξ := ξ) (N := N) (r := r) (y := y) k₀ (t + 1) (site1 (z + 1))
    by_cases hst : st.1 = z
    · rw [show (walkIter ξ N r y k₀ (t + 1)).2 (site1 z) = st.2 (site1 z) + 1 by
        rw [walkIter_succ, ← hst_def, walkStep, ite_eq_left ht, hst]; simp, stepCount_succ]
      by_cases hhit : ξ (site1 z) (st.2 (site1 z)) = site1 (z + 1)
      · have hpos1 : (walkIter ξ N r y k₀ (t + 1)).1 = z + 1 := by
          rw [walkIter_succ, ← hst_def, walkStep, ite_eq_left ht, hst, hhit]; rfl
        have hk : (walkIter ξ N r y k₀ (t + 2)).2 (site1 (z + 1)) =
            (walkIter ξ N r y k₀ (t + 1)).2 (site1 (z + 1)) + 1 := by
          rw [walkIter_succ, walkStep, ite_eq_left ht1, hpos1]; simp
        rw [ite_eq_left hhit, hk]; omega
      · rw [ite_eq_right hhit]; omega
    · rw [show (walkIter ξ N r y k₀ (t + 1)).2 (site1 z) = st.2 (site1 z) by
        rw [walkIter_succ, ← hst_def, walkStep, ite_eq_left ht]
        simp [Function.update_of_ne (fun h ↦ hst (site1_eq_iff.mp h).symm)]]; omega
private theorem walkIter_terminates {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (htend : ∀ x, ∀ y ∈ latticeNeighbors 1 x, Tendsto (stepCount ξ x y) atTop atTop)
    {N : ℕ} {r y : ℤ} (k₀ : (Fin 1 → ℤ) → ℕ) :
    ∃ t : ℕ, ¬ (r < (walkIter ξ N r y k₀ t).1 ∧ (walkIter ξ N r y k₀ t).1 ≤ (N : ℤ)) := by
  by_contra hstay; push Not at hstay
  have hstep : ∀ {z : ℤ} {B : ℕ}, (∀ t, (walkIter ξ N r y k₀ t).2 (site1 (z + 1)) ≤ B) →
      ∃ M : ℕ, ∀ t, (walkIter ξ N r y k₀ t).2 (site1 z) ≤ M := fun {z B} hB ↦ by
    rcases (tendsto_stepCount_iff_forall_exists ⟨ξ, fun _ _ ↦ 0⟩ _ _).mp
        (htend (site1 z) (site1 (z + 1)) ((mem_latticeNeighbors_one_iff _ _).mpr (Or.inl rfl)))
        (stepCount ξ (site1 z) (site1 (z + 1)) (k₀ (site1 z)) + B) with ⟨M, hM⟩
    refine ⟨M, fun t ↦ ?_⟩; by_contra hlt; push Not at hlt
    have h1 := stepCount_mono ξ (site1 z) (site1 (z + 1)) hlt.le
    have h2 := walkIter_stepCount_le_next_odom k₀ hstay (z := z) t
    have h3 := hB (t + 1); dsimp only at hM; omega
  have hbdd : ∀ j : ℕ, ∃ B : ℕ, ∀ t, (walkIter ξ N r y k₀ t).2 (site1 ((N : ℤ) - j)) ≤ B := by
    intro j; induction j with
    | zero =>
      exact hstep (B := k₀ (site1 ((N : ℤ) + 1))) fun t ↦ by
        simpa using (walkIter_odom_eq_of_not_mem k₀ t (x := site1 ((N : ℤ) + 1)) (by simp)).le
    | succ j ih =>
      rcases ih with ⟨B, hB⟩; exact hstep (B := B) fun t ↦ by
        rw [show (N : ℤ) - ((j + 1 : ℕ) : ℤ) + 1 = (N : ℤ) - j by omega]; exact hB t
  have hbdd_z : ∀ z ∈ Finset.Ioc r (N : ℤ),
      ∃ B : ℕ, ∀ t, (walkIter ξ N r y k₀ t).2 (site1 z) ≤ B := fun z hz ↦ by
    have := Finset.mem_Ioc.mp hz
    rw [← show (N : ℤ) - (((N : ℤ) - z).toNat : ℤ) = z by omega]; exact hbdd ((N : ℤ) - z).toNat
  choose B hB using hbdd_z
  set S := ∑ z ∈ Finset.Ioc r (N : ℤ), if hz : z ∈ Finset.Ioc r (N : ℤ) then B z hz else 0
  have hsum := walkIter_sum_odom k₀ hstay (S + 1)
  have hle : ∑ z ∈ Finset.Ioc r (N : ℤ),
      ((walkIter ξ N r y k₀ (S + 1)).2 (site1 z) - k₀ (site1 z)) ≤ S :=
    Finset.sum_le_sum fun z hz ↦ by
      simp only [hz, ↓reduceDIte]; exact (Nat.sub_le _ _).trans (hB z hz _)
  omega
private noncomputable def walkStopTime (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ) (r y : ℤ)
    (k₀ : (Fin 1 → ℤ) → ℕ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, ¬ (r < (walkIter ξ N r y k₀ t).1 ∧ (walkIter ξ N r y k₀ t).1 ≤ (N : ℤ))
    then Nat.find h else 0
private noncomputable def walkFinalPos (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ) (r y : ℤ)
    (k₀ : (Fin 1 → ℤ) → ℕ) : ℤ := (walkIter ξ N r y k₀ (walkStopTime ξ N r y k₀)).1
private noncomputable def walkFinalOdom (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ) (r y : ℤ)
    (k₀ : (Fin 1 → ℤ) → ℕ) : (Fin 1 → ℤ) → ℕ := (walkIter ξ N r y k₀ (walkStopTime ξ N r y k₀)).2
private theorem walkFinalPos_eq_or {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (hadj : ∀ x k, ξ x k ∈ latticeNeighbors 1 x)
    (htend : ∀ x, ∀ y ∈ latticeNeighbors 1 x, Tendsto (stepCount ξ x y) atTop atTop)
    {N : ℕ} {r y : ℤ} (hy1 : r ≤ y) (hy2 : y ≤ N) (k₀ : (Fin 1 → ℤ) → ℕ) :
    walkFinalPos ξ N r y k₀ = r ∨ walkFinalPos ξ N r y k₀ = (N : ℤ) + 1 := by
  have hterm := walkIter_terminates htend (N := N) (r := r) (y := y) k₀
  have hspec : ¬ (r < walkFinalPos ξ N r y k₀ ∧ walkFinalPos ξ N r y k₀ ≤ (N : ℤ)) := by
    classical
    simp only [walkFinalPos, walkStopTime, hterm, ↓reduceDIte]; exact Nat.find_spec hterm
  have hbd := walkIter_bounds hadj hy1 hy2 k₀ (walkStopTime ξ N r y k₀)
  change r ≤ walkFinalPos ξ N r y k₀ ∧ walkFinalPos ξ N r y k₀ ≤ (N : ℤ) + 1 at hbd; omega
private theorem walkFinalOdom_eq_of_le {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)} {N : ℕ} {r y : ℤ}
    (k₀ : (Fin 1 → ℤ) → ℕ) {z : ℤ} (hz : z ≤ r) :
    walkFinalOdom ξ N r y k₀ (site1 z) = k₀ (site1 z) :=
  walkIter_odom_eq_of_not_mem k₀ (walkStopTime ξ N r y k₀) (by simp; omega)
private theorem applyAcceptableInstr_sleep_of_particleCount_eq_one {V : Type*} [DecidableEq V]
    {x : V} {η : V → ARWState} (h1 : (η x).particleCount = 1) :
    applyAcceptableInstr x .sleep η = Function.update η x .sleepy := by
  ext z; rw [applyAcceptableInstr_def, applyInstr_sleep, sleepTrans_apply]
  by_cases hzx : z = x
  · subst z; cases hs : η x with
    | zero => simp [hs] at h1
    | sleepy => simp [hs]
    | active n => have hn : n = 0 := by simpa [hs] using h1
                  subst hn; simp [hs]
  · simp [hzx]
private theorem walkIter_acceptable_seq {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (hadj : ∀ x k, ξ x k ∈ latticeNeighbors 1 x)
    (g : (Fin 1 → ℤ) → ℕ → ℕ) {N : ℕ} {r y : ℤ} (hr : 1 ≤ r)
    {k₀ u₀ : (Fin 1 → ℤ) → ℕ} {η : (Fin 1 → ℤ) → ARWState} {rest : List ℤ}
    (hcnt : ∀ z : ℤ, r ≤ z → z ≤ N →
      (η (site1 z)).particleCount = rest.count z + if y = z then 1 else 0)
    (hu₀ : ∀ z : ℤ, r ≤ z → z ≤ N → u₀ (site1 z) = blockStart (g (site1 z)) (k₀ (site1 z)))
    (t : ℕ) :
    ∃ β : List (Fin 1 → ℤ), IsAcceptableSeqFrom (posInterval N) ⟨ξ, g⟩ u₀ η β ∧
      (∀ x ∈ β, r < x 0 ∧ x 0 ≤ (N : ℤ)) ∧
      (∀ z : ℤ, z < r →
        toppleAcceptableOnFrom (posInterval N) ⟨ξ, g⟩ u₀ η β (site1 z) =
          restrictConfig (posInterval N) η (site1 z)) ∧
      (∀ z : ℤ, r ≤ z → z ≤ N →
        (toppleAcceptableOnFrom (posInterval N) ⟨ξ, g⟩ u₀ η β (site1 z)).particleCount =
          rest.count z + if (walkIter ξ N r y k₀ t).1 = z then 1 else 0) ∧
      (∀ z : ℤ, r ≤ z → z ≤ N → u₀ (site1 z) + wordOdom β (site1 z) =
          blockStart (g (site1 z)) ((walkIter ξ N r y k₀ t).2 (site1 z))) := by
  have hΛ : ∀ z : ℤ, 1 ≤ z → z ≤ N → site1 z ∈ posInterval N := fun z h1 h2 ↦
    mem_posInterval_iff.mpr ⟨by simp; omega, by simp; omega⟩
  induction t with
  | zero => exact ⟨[], isAcceptableSeqFrom_nil _ _ _ _, (fun _ h ↦ nomatch h),
      fun _ _ ↦ by rw [toppleAcceptableOnFrom_nil], fun z hrz hzN ↦ by
        rw [toppleAcceptableOnFrom_nil, restrictConfig_apply, ite_eq_left (hΛ z (by omega) hzN)]
        exact hcnt z hrz hzN,
      fun z hrz hzN ↦ by simpa [walkIter] using hu₀ z hrz hzN⟩
  | succ t ih =>
    rcases ih with ⟨β, hβacc, hβmem, hβlt, hβcnt, hβu⟩
    set st := walkIter ξ N r y k₀ t with hst_def
    rw [walkIter_succ, ← hst_def, walkStep]; split_ifs with hst
    · set ω : ARWStack (Fin 1 → ℤ) := ⟨ξ, g⟩; set w : Fin 1 → ℤ := site1 st.1
      set blk : List (Fin 1 → ℤ) := List.replicate (g w (st.2 w) + 1) w
      have hwΛ : w ∈ posInterval N := hΛ st.1 (by omega) hst.2
      have hwpos : 0 < (toppleAcceptableOnFrom (posInterval N) ω u₀ η β w).particleCount := by
        rw [hβcnt st.1 (by omega) hst.2, ite_eq_left rfl]; exact Nat.succ_pos _
      have hwu : u₀ w + wordOdom β w = blockStart (g w) (st.2 w) := hβu st.1 (by omega) hst.2
      have hne_tgt : w ≠ ξ w (st.2 w) := fun heq ↦ by
        have h := hadj w (st.2 w); rw [← heq] at h; exact self_not_mem_latticeNeighbors w h
      have hnbr := hadj w (st.2 w)
      rw [eq_site1 (ξ w (st.2 w)), mem_latticeNeighbors_one_iff] at hnbr
      refine ⟨blk ++ β, (isAcceptableSeqFrom_append _ _ _ _ blk β).mpr
          ⟨hβacc, isAcceptableSeqFrom_replicate_block (ω := ω) hwΛ hwpos hwu⟩,
        fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.eq_of_mem_replicate h ▸ hst)
          (hβmem x), fun z hzr ↦ ?_, fun z hrz hzN ↦ ?_, fun z hrz hzN ↦ ?_⟩
      · rw [toppleAcceptableOnFrom_append, toppleAcceptableOnFrom_replicate_block hwΛ hwpos hwu,
          restrictConfig_apply]
        by_cases hzΛ : site1 z ∈ posInterval N
        · rw [ite_eq_left hzΛ, applyAcceptableInstr_def, applyInstr_move,
            moveTrans_apply_of_ne (fun h ↦ by have := site1_eq_iff.mp h; omega)
              (fun h ↦ by have := congrFun h 0; simp [ω] at this; omega),
            wakeAt_apply_of_ne (fun h ↦ by have := site1_eq_iff.mp h; omega)]
          exact hβlt z hzr
        · simp [restrictConfig_apply, hzΛ]
      · rw [toppleAcceptableOnFrom_append]
        by_cases hzw : z = st.1
        · subst hzw
          rw [particleCount_toppleAcceptableOnFrom_replicate_block_self hwΛ hwpos hwu hne_tgt,
            hβcnt st.1 (by omega) hst.2, ite_eq_left rfl,
            ite_eq_right fun h ↦ hne_tgt (by
              rw [eq_site1 (ξ w (st.2 w)), show (ξ w (st.2 w)) 0 = st.1 from h])]; omega
        · by_cases hztgt : z = (ξ w (st.2 w)) 0
          · have htgt_eq : ω.move w (st.2 w) = site1 z := by
              change ξ w (st.2 w) = site1 z; rw [eq_site1 (ξ w (st.2 w)), ← hztgt]
            have hstep := particleCount_toppleAcceptableOnFrom_replicate_block_target
              (ω := ω) (u₀ := fun x ↦ u₀ x + wordOdom β x) hwΛ (htgt_eq ▸ hΛ z (by omega) hzN)
              hwpos hwu hne_tgt
            rw [htgt_eq] at hstep
            rw [hstep, hβcnt z hrz hzN, ite_eq_right (Ne.symm hzw), ite_eq_left hztgt.symm]
          · rw [particleCount_toppleAcceptableOnFrom_replicate_block_of_ne hwΛ hwpos hwu
                (mt site1_eq_iff.mp hzw) (fun h ↦ hztgt (by simpa using congrFun h 0)),
              restrictConfig_apply, ite_eq_left (hΛ z (by omega) hzN), hβcnt z hrz hzN,
              ite_eq_right (Ne.symm hzw), ite_eq_right (Ne.symm hztgt)]
      · dsimp only; rw [wordOdom_append, Nat.add_comm (wordOdom blk _), ← Nat.add_assoc]
        by_cases hzw : z = st.1
        · subst hzw; rw [Function.update_self, hβu st.1 (by omega) hst.2]
          exact add_wordOdom_replicate_block_self ω w (st.2 w)
        · have hne : site1 z ≠ w := mt site1_eq_iff.mp hzw
          rw [Function.update_of_ne hne, wordOdom_replicate_block_of_ne ω (st.2 w) hne, add_zero]
          exact hβu z hrz hzN
    · exact ⟨β, hβacc, hβmem, hβlt, hβcnt, hβu⟩

private def posParticles (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) : List ℤ :=
  ((List.range N).map (fun i : ℕ ↦ (i : ℤ) + 1)).flatMap (fun z ↦ List.replicate (η₀ (site1 z)) z)
private theorem posParticles_succ (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) :
    posParticles (N + 1) η₀ =
      posParticles N η₀ ++ List.replicate (η₀ (site1 ((N : ℤ) + 1))) ((N : ℤ) + 1) := by
  simp [posParticles, List.range_succ]
private theorem mem_posParticles_bounds {N : ℕ} {η₀ : (Fin 1 → ℤ) → ℕ} {y : ℤ}
    (hy : y ∈ posParticles N η₀) : 1 ≤ y ∧ y ≤ (N : ℤ) := by
  simp only [posParticles, List.mem_flatMap, List.mem_map, List.mem_range] at hy
  rcases hy with ⟨z, ⟨i, hi, rfl⟩, hyz⟩; have := List.eq_of_mem_replicate hyz; omega
private theorem count_posParticles {N : ℕ} {η₀ : (Fin 1 → ℤ) → ℕ} {z : ℤ}
    (hz1 : 1 ≤ z) (hz2 : z ≤ (N : ℤ)) : (posParticles N η₀).count z = η₀ (site1 z) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [posParticles_succ, List.count_append, List.count_replicate]
    rcases eq_or_lt_of_le (show z ≤ (N : ℤ) + 1 by omega) with rfl | hlt
    · rw [List.count_eq_zero.mpr (fun h ↦ by have := (mem_posParticles_bounds h).2; omega)]; simp
    · rw [ih (by omega), beq_false_of_ne (by omega)]; simp
private noncomputable def trapCylRec (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ) :
    ℤ → List ℤ → List ℤ → ((Fin 1 → ℤ) → ℕ) → Set ((Fin 1 → ℤ) → ℕ → ℕ)
  | _, [], [], _ => Set.univ
  | prev, y :: ys, r :: rs, k =>
      {g | (∀ z ∈ Finset.Ioo prev r, g (site1 z) (k (site1 z)) = 0) ∧
           0 < g (site1 r) (k (site1 r))} ∩
        trapCylRec ξ N r ys rs (walkFinalOdom ξ N r y k)
  | _, _, _, _ => ∅
private theorem forall_gt_of_forall₂_le {r : ℤ} :
    ∀ {rs ys : List ℤ}, List.Forall₂ (· ≤ ·) rs ys → (∀ r' ∈ rs, r < r') → ∀ y' ∈ ys, r < y'
  | [], [], _, _, _, hy => nomatch hy
  | r' :: rs, y' :: ys, hfa, hgt, y, hy => by
    rcases List.forall₂_cons.mp hfa with ⟨hle, hfa'⟩
    exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ lt_of_lt_of_le (hgt r' List.mem_cons_self) hle)
      (forall_gt_of_forall₂_le hfa' (fun x hx ↦ hgt x (List.mem_cons_of_mem r' hx)) y)
private theorem not_isActive_of_particleCount_eq_zero {s : ARWState} (h : s.particleCount = 0) :
    ¬ s.IsActive := by cases s <;> simp_all
private theorem seq_settling_aux {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (hadj : ∀ x k, ξ x k ∈ latticeNeighbors 1 x)
    (htend : ∀ x, ∀ y ∈ latticeNeighbors 1 x, Tendsto (stepCount ξ x y) atTop atTop)
    {g : (Fin 1 → ℤ) → ℕ → ℕ} {N : ℕ} :
    ∀ (ys rs : List ℤ) (prev : ℤ) (k u : (Fin 1 → ℤ) → ℕ) (η : (Fin 1 → ℤ) → ARWState),
      0 ≤ prev → List.Forall₂ (· ≤ ·) rs ys → rs.Pairwise (· < ·) →
      (∀ r ∈ rs, prev < r ∧ r ≤ (N : ℤ)) → (∀ y ∈ ys, y ≤ (N : ℤ)) →
      (∀ z : ℤ, 1 ≤ z → z ≤ prev → ¬ (η (site1 z)).IsActive) →
      (∀ z : ℤ, prev < z → z ≤ N → (η (site1 z)).particleCount = ys.count z) →
      (∀ z : ℤ, prev < z → z ≤ N → u (site1 z) = blockStart (g (site1 z)) (k (site1 z))) →
      g ∈ trapCylRec ξ N prev ys rs k →
      ∃ α : List (Fin 1 → ℤ), IsAcceptableSeqFrom (posInterval N) ⟨ξ, g⟩ u η α ∧
        IsStableOn (posInterval N) (toppleAcceptableOnFrom (posInterval N) ⟨ξ, g⟩ u η α) ∧
        (∀ x ∈ α, prev < x 0 ∧ x 0 ≤ (N : ℤ)) ∧
        (prev = 0 → 1 ≤ (N : ℤ) →
          blockIndex (g (site1 1)) (u (site1 1) + wordOdom α (site1 1)) = k (site1 1))
  | [], [], prev, k, u, η, _, _, _, _, _, hstab_le, hcnt, hu, _ => by
    refine ⟨[], isAcceptableSeqFrom_nil _ _ _ _, fun x hxΛ ↦ ?_, (fun _ h ↦ nomatch h),
      fun hp0 hN ↦ by rw [wordOdom_nil, add_zero, hu 1 (by omega) hN, blockIndex_blockStart]⟩
    rw [toppleAcceptableOnFrom_nil, restrictConfig_apply, ite_eq_left hxΛ, eq_site1 x]
    rw [mem_posInterval_iff] at hxΛ
    by_cases hle : x 0 ≤ prev
    · exact hstab_le (x 0) hxΛ.1 hle
    · exact not_isActive_of_particleCount_eq_zero (by simpa using hcnt (x 0) (by omega) hxΛ.2)
  | [], _ :: _, _, _, _, _, _, hfa, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, _, hfa, _, _, _, _, _, _, _ => nomatch hfa
  | y :: ys, r :: rs, prev, k, u, η, hprev, hfa, hpw, hrs_bd, hys_bd, hstab_le, hcnt, hu, hcyl => by
    have hΛ : ∀ z : ℤ, 1 ≤ z → z ≤ N → site1 z ∈ posInterval N := fun z h1 h2 ↦
      mem_posInterval_iff.mpr ⟨by simp; omega, by simp; omega⟩
    rcases List.forall₂_cons.mp hfa with ⟨hry, hfa'⟩
    rcases List.pairwise_cons.mp hpw with ⟨hr_lt_rs, hpw'⟩
    have hr_bd := hrs_bd r List.mem_cons_self; have hyN := hys_bd y List.mem_cons_self
    have hys0 : ∀ z : ℤ, z ≤ r → ys.count z = 0 := fun z hz ↦
      List.count_eq_zero.mpr fun hmem ↦ by linarith [forall_gt_of_forall₂_le hfa' hr_lt_rs z hmem]
    rcases hcyl with ⟨⟨_, hg_pos⟩, hcyl'⟩
    rcases walkIter_acceptable_seq hadj g (r := r) (y := y) (rest := ys) (by omega)
        (fun z hrz hzN ↦ by
          rw [hcnt z (by omega) hzN, List.count_cons]; by_cases hyz : y = z <;> simp [hyz])
        (fun z hrz hzN ↦ hu z (by omega) hzN) (walkStopTime ξ N r y k) with
      ⟨β, hβacc, hβmem, hβlt, hβcnt, hβu⟩
    set ω : ARWStack (Fin 1 → ℤ) := ⟨ξ, g⟩; set k' := walkFinalOdom ξ N r y k
    have hstab_lt_r : ∀ z : ℤ, 1 ≤ z → z < r →
        ¬ (toppleAcceptableOnFrom (posInterval N) ω u η β (site1 z)).IsActive := fun z hz1 hzr ↦ by
      rw [hβlt z hzr, restrictConfig_apply, ite_eq_left (hΛ z hz1 (by omega))]
      by_cases hzle : z ≤ prev
      · exact hstab_le z hz1 hzle
      · refine not_isActive_of_particleCount_eq_zero ?_
        rw [hcnt z (by omega) (by omega), List.count_cons, hys0 z (by omega)]
        simp [beq_false_of_ne (by omega : y ≠ z)]
    have hβ1 : wordOdom β (site1 1) = 0 := (wordOdom_eq_zero_iff β (site1 1)).mpr fun h ↦ by
      have := hβmem (site1 1) h; simp at this; omega
    have hfin_or := walkFinalPos_eq_or hadj htend hry hyN k
    have hcnt_gt : ∀ z : ℤ, r < z → z ≤ N →
        (toppleAcceptableOnFrom (posInterval N) ω u η β (site1 z)).particleCount = ys.count z :=
      fun z hrz hzN ↦ by
        rw [hβcnt z (by omega) hzN]
        change ys.count z + (if walkFinalPos ξ N r y k = z then 1 else 0) = ys.count z
        rw [ite_eq_right (by rcases hfin_or with h | h <;> omega), add_zero]
    have hstep : ∃ γ : List (Fin 1 → ℤ), IsAcceptableSeqFrom (posInterval N) ω u η γ ∧
        (∀ x ∈ γ, prev < x 0 ∧ x 0 ≤ (N : ℤ)) ∧
        (∀ z : ℤ, 1 ≤ z → z ≤ r →
          ¬ (toppleAcceptableOnFrom (posInterval N) ω u η γ (site1 z)).IsActive) ∧
        (∀ z : ℤ, r < z → z ≤ N →
          (toppleAcceptableOnFrom (posInterval N) ω u η γ (site1 z)).particleCount = ys.count z) ∧
        (∀ z : ℤ, r < z → z ≤ N →
          u (site1 z) + wordOdom γ (site1 z) = blockStart (g (site1 z)) (k' (site1 z))) ∧
        (prev = 0 → 1 ≤ (N : ℤ) →
          blockIndex (g (site1 1)) (u (site1 1) + wordOdom γ (site1 1)) = k (site1 1)) := by
      rcases hfin_or with hfin | hfin
      · have hr1 : (toppleAcceptableOnFrom (posInterval N) ω u η β (site1 r)).particleCount =
            1 := by
          rw [hβcnt r le_rfl hr_bd.2, hys0 r le_rfl]
          change 0 + (if walkFinalPos ξ N r y k = r then 1 else 0) = 1; rw [hfin]; simp
        have hfi : flatInstr (ω.move (site1 r)) (ω.sleep (site1 r))
            (u (site1 r) + wordOdom β (site1 r)) = .sleep := by
          rw [hβu r le_rfl hr_bd.2, show (walkIter ξ N r y k (walkStopTime ξ N r y k)).2
              (site1 r) = k (site1 r) from walkFinalOdom_eq_of_le k le_rfl]
          simpa using flatInstr_blockStart_add_eq_sleep (ξ (site1 r)) (g (site1 r)) hg_pos
        refine ⟨site1 r :: β,
          (isAcceptableSeqFrom_cons _ _ _ _ _ _).mpr ⟨hβacc, hΛ r (by omega) hr_bd.2, by omega⟩,
          fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hr_bd)
            (fun h ↦ ⟨by have := hβmem x h; omega, (hβmem x h).2⟩), fun z hz1 hzr ↦ by
            rw [toppleAcceptableOnFrom_cons, hfi,
              applyAcceptableInstr_sleep_of_particleCount_eq_one hr1,
              restrictConfig_apply, ite_eq_left (hΛ z hz1 (by omega))]
            by_cases he : z = r
            · subst z; simp [ARWState.not_isActive_sleepy]
            · rw [Function.update_of_ne (mt site1_eq_iff.mp he)]; exact hstab_lt_r z hz1 (by omega),
          fun z hrz hzN ↦ by
            rw [toppleAcceptableOnFrom_cons, hfi,
              applyAcceptableInstr_sleep_of_particleCount_eq_one hr1, restrictConfig_apply,
              ite_eq_left (hΛ z (by omega) hzN),
              Function.update_of_ne (fun h ↦ by have := site1_eq_iff.mp h; omega)]
            exact hcnt_gt z hrz hzN,
          fun z hrz hzN ↦ by
            rw [wordOdom_cons_of_ne (fun h ↦ by have := site1_eq_iff.mp h; omega)]
            exact hβu z (by omega) hzN, fun hp0 hN ↦ by
            by_cases hreq : r = 1
            · subst hreq; rw [wordOdom_cons_self, hβ1, zero_add, hu 1 (by omega) hN,
                blockIndex_succ_eq_of_lt (by rw [blockIndex_blockStart]; omega),
                blockIndex_blockStart]
            · rw [wordOdom_cons_of_ne (mt site1_eq_iff.mp hreq), hβ1, add_zero,
                hu 1 (by omega) hN, blockIndex_blockStart]⟩
      · refine ⟨β, hβacc, fun x hx ↦ ⟨by have := hβmem x hx; omega, (hβmem x hx).2⟩,
          fun z hz1 hzr ↦ by
            by_cases hzeq : z = r
            · subst z; refine not_isActive_of_particleCount_eq_zero ?_
              rw [hβcnt r le_rfl hr_bd.2, hys0 r le_rfl]
              change 0 + (if walkFinalPos ξ N r y k = r then 1 else 0) = 0
              rw [hfin, ite_eq_right (by omega)]
            · exact hstab_lt_r z hz1 (by omega),
          hcnt_gt, fun z hrz hzN ↦ hβu z (by omega) hzN,
          fun hp0 hN ↦ by rw [hβ1, add_zero, hu 1 (by omega) hN, blockIndex_blockStart]⟩
    rcases hstep with ⟨γ, hγacc, hγmem, hγstab, hγcnt, hγu, hγ1⟩
    rcases seq_settling_aux hadj htend ys rs r k' (fun x ↦ u x + wordOdom γ x)
        (toppleAcceptableOnFrom (posInterval N) ω u η γ) (by omega) hfa' hpw'
        (fun r' hr' ↦ ⟨hr_lt_rs r' hr', (hrs_bd r' (List.mem_cons_of_mem r hr')).2⟩)
        (fun y' hy' ↦ hys_bd y' (List.mem_cons_of_mem y hy'))
        hγstab hγcnt hγu hcyl' with ⟨α', hα'acc, hα'stab, hα'mem, _⟩
    refine ⟨α' ++ γ, (isAcceptableSeqFrom_append _ _ _ _ α' γ).mpr ⟨hγacc, hα'acc⟩,
      by rwa [toppleAcceptableOnFrom_append], fun x hx ↦ (List.mem_append.mp hx).elim
        (fun h ↦ ⟨by have := hα'mem x h; omega, (hα'mem x h).2⟩) (hγmem x), fun hp0 hN ↦ ?_⟩
    rw [wordOdom_append, (wordOdom_eq_zero_iff α' (site1 1)).mpr fun h ↦ by
      have := hα'mem (site1 1) h; simp at this; omega, zero_add]
    exact hγ1 hp0 hN
private theorem goodRight_acceptable_stabilizing {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (hadj : ∀ x k, ξ x k ∈ latticeNeighbors 1 x)
    (htend : ∀ x, ∀ y ∈ latticeNeighbors 1 x, Tendsto (stepCount ξ x y) atTop atTop)
    {g : (Fin 1 → ℤ) → ℕ → ℕ} {N : ℕ} {η₀ : (Fin 1 → ℤ) → ℕ} {rs : List ℤ}
    (hfa : List.Forall₂ (· ≤ ·) rs (posParticles N η₀)) (hpw : rs.Pairwise (· < ·))
    (hrs_bd : ∀ r ∈ rs, 1 ≤ r ∧ r ≤ (N : ℤ))
    (hcyl : g ∈ trapCylRec ξ N 0 (posParticles N η₀) rs 0) :
    ∃ α : List (Fin 1 → ℤ),
      IsAcceptableStabilizingSeq (posInterval N) ⟨ξ, g⟩ (initConfig η₀) α ∧
      (∀ x ∈ posInterval N, ∀ k < blockIndex (g x) (wordOdom α x),
        ξ x k ∈ latticeBox 1 N → ξ x k ∈ posInterval N) := by
  rcases seq_settling_aux hadj htend (posParticles N η₀) rs 0 0 0 (initConfig η₀) le_rfl hfa hpw
      (fun r hr ↦ ⟨by have := (hrs_bd r hr).1; omega, (hrs_bd r hr).2⟩)
      (fun y hy ↦ (mem_posParticles_bounds hy).2) (fun _ h1 h2 ↦ by omega)
      (fun z hz1 hz2 ↦ by rw [count_posParticles (by omega) hz2, initConfig_apply]; simp)
      (fun _ _ _ ↦ by simp [blockStart_zero]) hcyl with ⟨α, hαacc, hαstab, _, hα1⟩
  refine ⟨α, (isAcceptableStabilizingSeq_iff _ _ _ _).mpr
      ⟨(isAcceptableSeqFrom_zero _ _ _ _).mp hαacc, by rwa [← toppleAcceptableOnFrom_zero]⟩,
    fun x hxΛ k hk hbox ↦ ?_⟩
  rw [mem_posInterval_iff] at hxΛ
  by_cases hx1 : x 0 = 1
  · obtain rfl : x = site1 1 := by rw [eq_site1 x, hx1]
    have hbi := hα1 rfl (by omega); simp only [Pi.zero_apply, zero_add] at hbi; omega
  · have hnbr := hadj x k
    rw [eq_site1 x, eq_site1 (ξ (site1 (x 0)) k), mem_latticeNeighbors_one_iff] at hnbr
    rw [← eq_site1 x] at hnbr
    have hbox0 := abs_le.mp (mem_latticeBox_iff_forall_abs.mp hbox 0)
    rw [mem_posInterval_iff]; omega
private def negMove (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ) :=
  fun x k ↦ -(ξ (-x) k)
private def negSleep (g : (Fin 1 → ℤ) → ℕ → ℕ) : (Fin 1 → ℤ) → ℕ → ℕ := fun x k ↦ g (-x) k
private def negStack (ω : ARWStack (Fin 1 → ℤ)) : ARWStack (Fin 1 → ℤ) :=
  ⟨negMove ω.move, negSleep ω.sleep⟩
private def negConfig (η₀ : (Fin 1 → ℤ) → ℕ) : (Fin 1 → ℤ) → ℕ := fun x ↦ η₀ (-x)
private theorem wordOdom_map_neg (α : List (Fin 1 → ℤ)) (x : Fin 1 → ℤ) :
    wordOdom (α.map (-·)) (-x) = wordOdom α x := by
  induction α with
  | nil => simp
  | cons y α ih =>
    simp only [List.map_cons, wordOdom_cons, ih]
    by_cases h : y = x <;> simp [h, neg_inj]
private theorem flatInstr_neg (ω : ARWStack (Fin 1 → ℤ)) (x : Fin 1 → ℤ) (t : ℕ) :
    flatInstr (ω.move (-x)) (ω.sleep (-x)) t =
      match flatInstr ((negStack ω).move x) ((negStack ω).sleep x) t with
      | .sleep => .sleep
      | .move y => .move (-y) := by
  cases h : flatInstr ((negStack ω).move x) ((negStack ω).sleep x) t with
  | sleep => exact (flatInstr_eq_sleep_iff _ _ _).mpr ((flatInstr_eq_sleep_iff _ _ _).mp h)
  | move y =>
    rcases (flatInstr_eq_move_iff _ _ _ _).mp h with ⟨ht, hm⟩
    exact (flatInstr_eq_move_iff _ _ _ _).mpr ⟨ht, by rw [← hm]; simp [negStack, negMove]; rfl⟩
private theorem applyAcceptableInstr_neg {x z : Fin 1 → ℤ} {ι : ARWInstr (Fin 1 → ℤ)}
    {η₁ η₂ : (Fin 1 → ℤ) → ARWState} (hη : ∀ u, η₁ (-u) = η₂ u) :
    applyAcceptableInstr (-x) (match ι with | .sleep => .sleep | .move y => .move (-y)) η₁ (-z) =
      applyAcceptableInstr x ι η₂ z := by
  cases ι <;> simp only [applyAcceptableInstr_def, applyInstr_sleep, applyInstr_move,
    sleepTrans_apply, moveTrans_apply, wakeAt_apply, neg_inj, hη]
private theorem toppleAcceptableOn_map_neg (Λ : Finset (Fin 1 → ℤ)) (ω : ARWStack (Fin 1 → ℤ))
    (η : (Fin 1 → ℤ) → ARWState) : ∀ α : List (Fin 1 → ℤ),
    (∀ z, toppleAcceptableOn (Λ.image (-·)) ω η (α.map (-·)) (-z) =
      toppleAcceptableOn Λ (negStack ω) (fun x ↦ η (-x)) α z) ∧
    (IsAcceptableSeq (Λ.image (-·)) ω η (α.map (-·)) ↔
      IsAcceptableSeq Λ (negStack ω) (fun x ↦ η (-x)) α)
  | [] => ⟨fun z ↦ by
      simp only [List.map_nil, toppleAcceptableOn_nil, restrictConfig_apply, Finset.mem_image]
      by_cases hz : z ∈ Λ <;> simp [hz], by simp⟩
  | x :: α => by
    rcases toppleAcceptableOn_map_neg Λ ω η α with ⟨htop, hacc⟩
    have hmem (u : Fin 1 → ℤ) : -u ∈ Λ.image (-·) ↔ u ∈ Λ := by
      simp [Finset.mem_image, neg_inj]
    refine ⟨fun z ↦ ?_, by simp only [List.map_cons, isAcceptableSeq_cons, hacc, hmem, htop x]⟩
    simp only [List.map_cons, toppleAcceptableOn_cons, wordOdom_map_neg, flatInstr_neg,
      restrictConfig_apply]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left ((hmem z).mpr hz), ite_eq_left hz]; exact applyAcceptableInstr_neg htop
    · rw [ite_eq_right (mt (hmem z).mp hz), ite_eq_right hz]
private theorem stepCount_negMove (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (x y : Fin 1 → ℤ) (m : ℕ) :
    stepCount (negMove ξ) x y m = stepCount ξ (-x) (-y) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stepCount_succ, stepCount_succ, ih]; congr 1
    by_cases h : ξ (-x) m = -y <;> simp [negMove, h, neg_eq_iff_eq_neg]
private theorem leastActionFlatOdometer_zero_of_traps {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (hadj : ∀ x k, ξ x k ∈ latticeNeighbors 1 x)
    (htend : ∀ x, ∀ y ∈ latticeNeighbors 1 x, Tendsto (stepCount ξ x y) atTop atTop)
    {g : (Fin 1 → ℤ) → ℕ → ℕ} {N : ℕ} {η₀ : (Fin 1 → ℤ) → ℕ} (hη0 : η₀ 0 = 0) {rsR rsL : List ℤ}
    (hfaR : List.Forall₂ (· ≤ ·) rsR (posParticles N η₀)) (hpwR : rsR.Pairwise (· < ·))
    (hbdR : ∀ r ∈ rsR, 1 ≤ r ∧ r ≤ (N : ℤ))
    (hcylR : g ∈ trapCylRec ξ N 0 (posParticles N η₀) rsR 0)
    (hfaL : List.Forall₂ (· ≤ ·) rsL (posParticles N (negConfig η₀))) (hpwL : rsL.Pairwise (· < ·))
    (hbdL : ∀ r ∈ rsL, 1 ≤ r ∧ r ≤ (N : ℤ))
    (hcylL : negSleep g ∈ trapCylRec (negMove ξ) N 0 (posParticles N (negConfig η₀)) rsL 0) :
    leastActionFlatOdometer (latticeBox 1 N) (initConfig η₀) ⟨ξ, g⟩ 0 = 0 := by
  rcases goodRight_acceptable_stabilizing hadj htend hfaR hpwR hbdR hcylR with ⟨α₁, hα₁, hno₁⟩
  rcases goodRight_acceptable_stabilizing (fun x k ↦ by
        have h := hadj (-x) k; rwa [← latticeNeighbors_one_neg_iff, neg_neg] at h)
      (fun x y hy ↦ by
        rw [show stepCount (negMove ξ) x y = stepCount ξ (-x) (-y) from
          funext (stepCount_negMove ξ x y)]
        exact htend (-x) (-y) ((latticeNeighbors_one_neg_iff x y).mpr hy))
      hfaL hpwL hbdL hcylL with ⟨α₂', hα₂', hno₂'⟩
  rcases (isAcceptableStabilizingSeq_iff _ _ _ _).mp hα₂' with ⟨hα₂'acc, hα₂'stab⟩
  set ω : ARWStack (Fin 1 → ℤ) := ⟨ξ, g⟩; set α₂ := α₂'.map (-·)
  have htr := toppleAcceptableOn_map_neg (posInterval N) ω (initConfig η₀) α₂'
  have hα₂ : IsAcceptableStabilizingSeq (negInterval N) ω (initConfig η₀) α₂ := by
    rw [← posInterval_image_neg N, isAcceptableStabilizingSeq_iff]
    refine ⟨htr.2.mpr hα₂'acc, fun x hx ↦ ?_⟩
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; rw [htr.1 y]; exact hα₂'stab y hy
  have hno₂ : ∀ x ∈ negInterval N, ∀ k < blockIndex (ω.sleep x) (wordOdom α₂ x),
      ω.move x k ∈ latticeBox 1 N → ω.move x k ∈ negInterval N := fun x hx k hk hbox ↦ by
    rw [← posInterval_image_neg N] at hx ⊢; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hk' : k < blockIndex (negSleep g y) (wordOdom α₂' y) := by
      rwa [show wordOdom α₂ (-y) = wordOdom α₂' y from wordOdom_map_neg α₂' y] at hk
    have hbox' : negMove ξ y k ∈ latticeBox 1 N := by
      rw [mem_latticeBox_iff, negMove, siteInfNorm_neg]; exact mem_latticeBox_iff.mp hbox
    exact Finset.mem_image.mpr ⟨negMove ξ y k, hno₂' y hy k hk' hbox', by simp [negMove, ω]⟩
  rcases isAcceptableStabilizingSeq_disjoint_union
      (fun x hx ↦ mem_latticeBox_iff_forall_abs.mpr fun i ↦ by
        rw [Fin.eq_zero i, abs_le]; have := mem_posInterval_iff.mp hx; omega)
      (fun x hx ↦ mem_latticeBox_iff_forall_abs.mpr fun i ↦ by
        rw [Fin.eq_zero i, abs_le]; have := mem_negInterval_iff.mp hx; omega)
      (disjoint_posInterval_negInterval N)
      hα₁ hα₂ hno₁ hno₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun z hz h1 h2 ↦ by
        have h0 := abs_le.mp (mem_latticeBox_iff_forall_abs.mp hz 0)
        rw [mem_posInterval_iff] at h1; rw [mem_negInterval_iff] at h2
        have hz0 : z = 0 := by
          rw [eq_site1 z, show (0 : Fin 1 → ℤ) = site1 0 from rfl, site1_eq_iff]; omega
        rw [hz0, initConfig_apply, hη0]; rfl) with ⟨hα, h0⟩
  have hle := leastActionFlatOdometer_le_wordOdom_of_isAcceptableStabilizingSeq hα 0
  rw [h0 0 (by simp [mem_posInterval_iff]) (by simp [mem_negInterval_iff]), Nat.cast_zero] at hle
  exact le_antisymm hle bot_le
end DeterministicSettling

/-! ### 3. Probabilistic fixation phase transition on `ℤ` -/
section BernoulliInitialLaw
/-- The i.i.d. `{0, 1}`-valued Bernoulli initial configuration law on `ℤ^d` with density `p`. -/
noncomputable def bernoulliLatticeLaw (d : ℕ) (p : unitInterval) : Measure ((Fin d → ℤ) → ℕ) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ bernoulliMeasure (1 : ℕ) 0 p
/-- Definitional expansion of `bernoulliLatticeLaw`. -/
theorem bernoulliLatticeLaw_def (d : ℕ) (p : unitInterval) :
    bernoulliLatticeLaw d p =
      Measure.infinitePi fun _ : Fin d → ℤ ↦ bernoulliMeasure (1 : ℕ) 0 p := by
  unfold bernoulliLatticeLaw; rfl
/-- `bernoulliLatticeLaw d p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliLatticeLaw (d : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliLatticeLaw d p) := by
  rw [bernoulliLatticeLaw_def]; infer_instance
/-- The i.i.d. Bernoulli initial law of parameter `p` on `ℤ^d` (`d ≥ 1`) is an ergodic initial
law of density `(p : ℝ)`. -/
theorem isErgodicInitialLawOfDensity_bernoulliLatticeLaw (d : ℕ) [NeZero d] (p : unitInterval) :
    IsErgodicInitialLawOfDensity d (bernoulliLatticeLaw d p) (p : ℝ) := by
  rw [bernoulliLatticeLaw_def, isErgodicInitialLawOfDensity_iff]
  let ρ : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 p
  have hmap : Measure.map (fun η : (Fin d → ℤ) → ℕ ↦ η 0)
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) = ρ :=
    Measure.infinitePi_map_eval (μ := fun _ : Fin d → ℤ ↦ ρ) 0
  have hint_ρ := integrable_bernoulliMeasure (1 : ℕ) 0 p (fun n : ℕ ↦ (n : ℝ))
  refine ⟨⟨inferInstance, measurePreserving_latticeShift_infinitePi ρ, fun s hs hinv ↦ by
      rw [← show ((Measure.dirac fun _ : Fin d → ℤ ↦ ()).prod
            (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) (Set.univ ×ˢ s) =
          (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) s by
        rw [Measure.prod_prod, measure_univ, one_mul]]
      exact prod_infinitePi_ergodic_zero_one (isErgodicLatticeShift_dirac_const d ()) ρ
        (MeasurableSet.univ.prod hs) fun h ↦ by
          ext ⟨_, g⟩; simpa [prodLatticeShift_apply] using congrArg (fun S ↦ g ∈ S) (hinv h)⟩,
    (integrable_map_measure (by rw [hmap]; exact hint_ρ.aestronglyMeasurable)
      (measurable_pi_apply 0).aemeasurable).mp (by rw [hmap]; exact hint_ρ), ?_⟩
  have h1 := integral_map_of_stronglyMeasurable (μ := Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)
    (measurable_pi_apply (0 : Fin d → ℤ))
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).stronglyMeasurable
  rw [hmap] at h1; rw [← h1, integral_bernoulliMeasure]; simp [smul_eq_mul]
private theorem measurePreserving_neg_infinitePi {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun f : (Fin 1 → ℤ) → α ↦ fun x ↦ f (-x))
      (Measure.infinitePi fun _ : Fin 1 → ℤ ↦ ρ)
      (Measure.infinitePi fun _ : Fin 1 → ℤ ↦ ρ) := by
  rw [show (fun f : (Fin 1 → ℤ) → α ↦ fun x ↦ f (-x)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 1 → ℤ ↦ α) (Equiv.neg (Fin 1 → ℤ))) from
    funext fun _ ↦ funext fun _ ↦ by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]]
  exact ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : Fin 1 → ℤ ↦ ρ) (Equiv.neg (Fin 1 → ℤ))⟩
end BernoulliInitialLaw

section TrapCylinderMeasure
private theorem siteSleepStackMeasure_zero {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    siteSleepStackMeasure lam {s : ℕ → ℕ | s k = 0} = ENNReal.ofReal (1 / (1 + lam)) := by
  rw [show {s : ℕ → ℕ | s k = 0} = (fun s : ℕ → ℕ ↦ s k) ⁻¹' {0} from rfl,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 0),
    show (siteSleepStackMeasure lam).map (fun s : ℕ → ℕ ↦ s k) =
        geometricMeasure (sleepSuccessProb lam) from
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ geometricMeasure (sleepSuccessProb lam)) k,
    geometricMeasure_singleton (sleepSuccessProb_ne_zero lam) 0, sleepSuccessProb_coe hlam]; simp
private theorem siteSleepStackMeasure_pos {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    siteSleepStackMeasure lam {s : ℕ → ℕ | 0 < s k} = ENNReal.ofReal (lam / (1 + lam)) := by
  have hm0 : MeasurableSet {s : ℕ → ℕ | s k = 0} :=
    measurable_pi_apply k (measurableSet_singleton 0)
  rw [show {s : ℕ → ℕ | 0 < s k} = {s : ℕ → ℕ | s k = 0}ᶜ by ext s; simp; omega,
    measure_compl hm0 (measure_ne_top _ _), measure_univ, siteSleepStackMeasure_zero hlam k,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
  congr 1; have : (1 : ℝ) + lam ≠ 0 := by linarith
  field_simp; ring
private noncomputable def trapProb (lam : ℝ) : ℤ → List ℤ → ℝ≥0∞
  | _, [] => 1
  | prev, r :: rs =>
      (ENNReal.ofReal (1 / (1 + lam))) ^ (r - prev - 1).toNat *
        ENNReal.ofReal (lam / (1 + lam)) * trapProb lam r rs

private theorem genTrapCyl_pi_measure {α β γ : Type*} [MeasurableSpace β]
    {lam : ℝ} (ρ : Measure β) [IsProbabilityMeasure ρ] {ι : ℤ → α} {ord : α → ℤ}
    (hord : ∀ z : ℤ, 0 < z → ord (ι z) = z)
    {A₀ A₁ : γ → α → Set β} {step : ℤ → ℤ → γ → γ}
    {C : ℤ → List ℤ → List ℤ → γ → Set (α → β)}
    (hC0 : ∀ prev st, C prev [] [] st = Set.univ)
    (hCs : ∀ prev y ys r rs st, C prev (y :: ys) (r :: rs) st =
      {g | (∀ z ∈ Finset.Ioo prev r, g (ι z) ∈ A₀ st (ι z)) ∧ g (ι r) ∈ A₁ st (ι r)} ∩
        C r ys rs (step r y st))
    (hA₀m : ∀ st z, 0 < z → MeasurableSet (A₀ st (ι z)))
    (hA₁m : ∀ st z, 0 < z → MeasurableSet (A₁ st (ι z)))
    (hq₀ : ∀ st z, 0 < z → ρ (A₀ st (ι z)) = ENNReal.ofReal (1 / (1 + lam)))
    (hq₁ : ∀ st z, 0 < z → ρ (A₁ st (ι z)) = ENNReal.ofReal (lam / (1 + lam)))
    {N : ℕ} :
    ∀ (ys rs : List ℤ) (prev : ℤ) (st : γ),
      0 ≤ prev → ys.length = rs.length → rs.Pairwise (· < ·) →
      (∀ r ∈ rs, prev < r ∧ r ≤ (N : ℤ)) →
      ∃ (S : Finset α) (F : α → Set β),
        (∀ x ∈ S, prev < ord x ∧ ord x ≤ (N : ℤ)) ∧ (∀ x ∈ S, MeasurableSet (F x)) ∧
        C prev ys rs st = (S : Set α).pi F ∧
        Measure.infinitePi (fun _ : α ↦ ρ) (C prev ys rs st) = trapProb lam prev rs
  | [], [], _, _, _, _, _, _ =>
      ⟨∅, fun _ ↦ Set.univ, by simp, by simp, by simp [hC0], by simp [hC0, trapProb]⟩
  | [], _ :: _, _, _, _, hlen, _, _ | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | y :: ys, r :: rs, prev, st, hprev, hlen, hpw, hbd => by
      classical
      rcases List.pairwise_cons.mp hpw with ⟨hr_lt, hpw'⟩; have hr := hbd r List.mem_cons_self
      rcases genTrapCyl_pi_measure ρ hord hC0 hCs hA₀m hA₁m hq₀ hq₁ ys rs r (step r y st)
          (by omega) (by simpa using hlen) hpw'
          (fun r' hr' ↦ ⟨hr_lt r' hr', (hbd r' (List.mem_cons_of_mem r hr')).2⟩) with
        ⟨S₂, F₂, hS₂_bd, hF₂_m, hcyl₂, hmeas₂⟩
      let I₀ := (Finset.Ioo prev r).image ι; let I₁ := insert (ι r) I₀
      let F : α → Set β := fun x ↦ if x = ι r then A₁ st x else if x ∈ I₀ then A₀ st x else F₂ x
      have hne_r : ι r ∉ I₀ := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨z, hz, heq⟩
        have hz' := Finset.mem_Ioo.mp hz; have := congrArg ord heq
        rw [hord z (by omega), hord r (by omega)] at this; omega
      have hdisj : Disjoint I₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have h2 := (hS₂_bd x hx2).1
        rcases Finset.mem_insert.mp hx1 with rfl | hx0
        · rw [hord r (by omega)] at h2; omega
        · rcases Finset.mem_image.mp hx0 with ⟨z, hz, rfl⟩
          have hz' := Finset.mem_Ioo.mp hz; rw [hord z (by omega)] at h2; omega
      have hF_I₀ : ∀ x ∈ I₀, F x = A₀ st x := fun x hx ↦ by
        have hne : x ≠ ι r := fun heq ↦ hne_r (heq ▸ hx); simp [F, hne, hx]
      have hF_S₂ : ∀ x ∈ S₂, F x = F₂ x := fun x hx ↦ by
        have hni : x ∉ I₁ := Finset.disjoint_right.mp hdisj hx
        simp only [I₁, Finset.mem_insert, not_or] at hni; simp [F, hni.1, hni.2]
      have hFm : ∀ x ∈ I₁ ∪ S₂, MeasurableSet (F x) := fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_insert.mp hx1 with rfl | hx0
          · simpa [F] using hA₁m st r (by omega)
          · rw [hF_I₀ x hx0]; rcases Finset.mem_image.mp hx0 with ⟨z, hz, rfl⟩
            exact hA₀m st z (by have := (Finset.mem_Ioo.mp hz).1; omega)
        · rw [hF_S₂ x hx2]; exact hF₂_m x hx2
      have hpi : C prev (y :: ys) (r :: rs) st = ((I₁ ∪ S₂ : Finset α) : Set α).pi F := by
        rw [hCs, hcyl₂]; ext g; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi,
          Finset.mem_coe, Finset.mem_union, I₁, Finset.mem_insert]
        refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ x hx ↦ ?_, fun h ↦ ⟨⟨fun z hz ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩⟩
        · rcases hx with (rfl | hx0) | hx2
          · simpa [F] using h1
          · rw [hF_I₀ x hx0]; rcases Finset.mem_image.mp hx0 with ⟨z, hz, rfl⟩; exact h0 z hz
          · rw [hF_S₂ x hx2]; exact h2 x hx2
        · have hm : ι z ∈ I₀ := Finset.mem_image.mpr ⟨z, hz, rfl⟩
          have := h (ι z) (Or.inl (Or.inr hm)); rwa [hF_I₀ _ hm] at this
        · simpa [F] using h (ι r) (Or.inl (Or.inl rfl))
        · have := h x (Or.inr hx); rwa [hF_S₂ x hx] at this
      refine ⟨I₁ ∪ S₂, F, fun x hx ↦ ?_, hFm, hpi, ?_⟩
      · rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_insert.mp hx1 with rfl | hx0
          · rw [hord r (by omega)]; exact hr
          · rcases Finset.mem_image.mp hx0 with ⟨z, hz, rfl⟩
            have hz' := Finset.mem_Ioo.mp hz; rw [hord z (by omega)]; omega
        · have := hS₂_bd x hx2; omega
      · rw [hpi, Measure.infinitePi_pi _ hFm, Finset.prod_union hdisj, Finset.prod_insert hne_r]
        have hc0 : ∏ x ∈ I₀, ρ (F x) = ∏ _ ∈ I₀, ENNReal.ofReal (1 / (1 + lam)) :=
          Finset.prod_congr rfl fun x hx ↦ by
            rw [hF_I₀ x hx]; rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
            exact hq₀ st z (by have := (Finset.mem_Ioo.mp hz).1; omega)
        have hinj : Set.InjOn ι (Finset.Ioo prev r : Set ℤ) := fun z₁ h1 z₂ h2 heq ↦ by
          have := congrArg ord heq; have hz1 := (Finset.mem_Ioo.mp (Finset.mem_coe.mp h1)).1
          have hz2 := (Finset.mem_Ioo.mp (Finset.mem_coe.mp h2)).1
          rwa [hord z₁ (by omega), hord z₂ (by omega)] at this
        rw [show F (ι r) = A₁ st (ι r) by simp [F], hq₁ st r (by omega), hc0,
          show ∏ x ∈ S₂, ρ (F x) = ∏ x ∈ S₂, ρ (F₂ x) from
            Finset.prod_congr rfl fun x hx ↦ congrArg ρ (hF_S₂ x hx),
          Finset.prod_const, Finset.card_image_of_injOn hinj, Int.card_Ioo,
          mul_comm (ENNReal.ofReal (lam / (1 + lam))), ← Measure.infinitePi_pi _ hF₂_m, ← hcyl₂,
          hmeas₂, trapProb]
private theorem trapCylRec_pi_measure {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    {lam : ℝ} (hlam : 0 ≤ lam) {N : ℕ} (ys rs : List ℤ) (hlen : ys.length = rs.length)
    (hpw : rs.Pairwise (· < ·)) (hbd : ∀ r ∈ rs, 0 < r ∧ r ≤ (N : ℤ)) :
    ∃ (S : Finset (Fin 1 → ℤ)) (F : (Fin 1 → ℤ) → Set (ℕ → ℕ)),
      (∀ x ∈ S, 0 < x 0 ∧ x 0 ≤ (N : ℤ)) ∧ (∀ x ∈ S, MeasurableSet (F x)) ∧
      trapCylRec ξ N 0 ys rs 0 = (S : Set (Fin 1 → ℤ)).pi F ∧
      sleepStackMeasure (Fin 1 → ℤ) lam (trapCylRec ξ N 0 ys rs 0) = trapProb lam 0 rs :=
  genTrapCyl_pi_measure (siteSleepStackMeasure lam) (ι := site1) (ord := fun x ↦ x 0)
    (fun _ _ ↦ rfl) (A₀ := fun k x ↦ {s : ℕ → ℕ | s (k x) = 0})
    (A₁ := fun k x ↦ {s : ℕ → ℕ | 0 < s (k x)}) (step := walkFinalOdom ξ N)
    (C := trapCylRec ξ N) (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    (fun k z _ ↦ measurable_pi_apply (k (site1 z)) (measurableSet_singleton 0))
    (fun k z _ ↦ measurableSet_lt measurable_const (measurable_pi_apply (k (site1 z))))
    (fun _ _ _ ↦ siteSleepStackMeasure_zero hlam _) (fun _ _ _ ↦ siteSleepStackMeasure_pos hlam _)
    ys rs 0 0 le_rfl hlen hpw hbd
private theorem trapCylRec_disjoint {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)} {N : ℕ} :
    ∀ (ys rs₁ rs₂ : List ℤ) (prev : ℤ) (k : (Fin 1 → ℤ) → ℕ),
      rs₁.Pairwise (· < ·) → rs₂.Pairwise (· < ·) →
      (∀ r ∈ rs₁, prev < r) → (∀ r ∈ rs₂, prev < r) → rs₁ ≠ rs₂ →
      Disjoint (trapCylRec ξ N prev ys rs₁ k) (trapCylRec ξ N prev ys rs₂ k)
  | [], [], [], _, _, _, _, _, _, hne => (hne rfl).elim
  | [], _ :: _, _, _, _, _, _, _, _, _ | [], _, _ :: _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, _, _, _, _ | _ :: _, _, [], _, _, _, _, _, _, _ => by simp [trapCylRec]
  | y :: ys, r₁ :: rs₁, r₂ :: rs₂, prev, k, hpw1, hpw2, h1, h2, hne => by
      rcases List.pairwise_cons.mp hpw1 with ⟨hr1_lt, hpw1'⟩
      rcases List.pairwise_cons.mp hpw2 with ⟨hr2_lt, hpw2'⟩
      rw [Set.disjoint_left]; intro g ⟨⟨h1z, h1p⟩, hg1'⟩ ⟨⟨h2z, h2p⟩, hg2'⟩
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · have := h2z r₁ (Finset.mem_Ioo.mpr ⟨h1 r₁ List.mem_cons_self, hlt⟩); omega
      · exact Set.disjoint_left.mp (trapCylRec_disjoint ys rs₁ rs₂ r₁ (walkFinalOdom ξ N r₁ y k)
          hpw1' hpw2' hr1_lt hr2_lt (fun heq ↦ hne (heq ▸ rfl))) hg1' hg2'
      · have := h1z r₂ (Finset.mem_Ioo.mpr ⟨h2 r₂ List.mem_cons_self, hgt⟩); omega
private noncomputable def boolTrapMeasure (lam : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    bernoulliMeasure true false (unitInterval.symm (sleepSuccessProb lam))
private theorem bernoulliBool_true {lam : ℝ} (hlam : 0 ≤ lam) :
    bernoulliMeasure true false (unitInterval.symm (sleepSuccessProb lam)) {true} =
      ENNReal.ofReal (lam / (1 + lam)) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    one_sub_sleepSuccessProb_coe hlam]
private def trapBoolCyl : ℤ → List ℤ → Set (ℕ → Bool)
  | _, [] => Set.univ
  | prev, r :: rs =>
      {b | (∀ z ∈ Finset.Ioo prev r, b (z - 1).toNat = false) ∧ b (r - 1).toNat = true} ∩
        trapBoolCyl r rs
private theorem trapBoolCyl_measure {lam : ℝ} (hlam : 0 ≤ lam) {N : ℕ} (rs : List ℤ)
    (hpw : rs.Pairwise (· < ·)) (hbd : ∀ r ∈ rs, 0 < r ∧ r ≤ (N : ℤ)) :
    boolTrapMeasure lam (trapBoolCyl 0 rs) = trapProb lam 0 rs :=
  (genTrapCyl_pi_measure (bernoulliMeasure true false (unitInterval.symm (sleepSuccessProb lam)))
    (ι := fun z ↦ (z - 1).toNat) (ord := fun i : ℕ ↦ (i : ℤ) + 1) (fun z hz ↦ by omega)
    (A₀ := fun (_ : Unit) _ ↦ {false}) (A₁ := fun (_ : Unit) _ ↦ {true})
    (step := fun _ _ _ ↦ ()) (C := fun prev _ rs _ ↦ trapBoolCyl prev rs)
    (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ MeasurableSet.of_discrete)
    (fun _ _ _ ↦ MeasurableSet.of_discrete)
    (fun _ _ _ ↦ by
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
        unitInterval.symm_symm, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
        sleepSuccessProb_coe hlam])
    (fun _ _ _ ↦ bernoulliBool_true hlam) rs rs 0 () le_rfl rfl hpw
    hbd).choose_spec.choose_spec.2.2.2
private def GoodBool (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) (b : ℕ → Bool) : Prop :=
  ∀ m : ℕ, m ≤ N →
    ∑ i ∈ Finset.range m, η₀ (site1 ((i : ℤ) + 1)) ≤ ∑ i ∈ Finset.range m, if b i then 1 else 0
private def truePos (N : ℕ) (b : ℕ → Bool) : List ℤ :=
  ((List.range N).filter (fun i ↦ b i)).map (fun i : ℕ ↦ (i : ℤ) + 1)
private def greedyTraps (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) (b : ℕ → Bool) : List ℤ :=
  (truePos N b).take (posParticles N η₀).length
private theorem posParticles_pairwise (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) :
    (posParticles N η₀).Pairwise (· ≤ ·) := by
  induction N with
  | zero => simp [posParticles]
  | succ N ih =>
    rw [posParticles_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
    have := (mem_posParticles_bounds hx).2; rw [List.eq_of_mem_replicate hy]; omega
private theorem truePos_pairwise (N : ℕ) (b : ℕ → Bool) : (truePos N b).Pairwise (· < ·) :=
  List.pairwise_map.mpr (((List.pairwise_lt_range (n := N)).filter _).imp fun h ↦ by omega)
private theorem mem_truePos_iff {N : ℕ} {b : ℕ → Bool} {z : ℤ} :
    z ∈ truePos N b ↔ 1 ≤ z ∧ z ≤ (N : ℤ) ∧ b (z - 1).toNat = true := by
  simp only [truePos, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨i, ⟨hi, hbi⟩, hz⟩ ↦ ⟨by omega, by omega, by rwa [show (z - 1).toNat = i by omega]⟩,
    fun ⟨h1, h2, hb⟩ ↦ ⟨(z - 1).toNat, ⟨by omega, hb⟩, by omega⟩⟩
private theorem length_filter_le_step {L : ℕ → List ℤ} {c : ℕ → ℕ}
    (h0 : L 0 = []) (hsucc : ∀ N, L (N + 1) = L N ++ List.replicate (c N) ((N : ℤ) + 1))
    (hbd : ∀ N, ∀ z ∈ L N, z ≤ (N : ℤ)) :
    ∀ N m, m ≤ N → ((L N).filter (fun z ↦ decide (z ≤ (m : ℤ)))).length = ∑ i ∈ Finset.range m, c i
  | 0, m, hm => by cases Nat.eq_zero_of_le_zero hm; simp [h0]
  | N + 1, m, hm => by
    rw [hsucc, List.filter_append, List.length_append]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hrep : (List.replicate (c N) ((N : ℤ) + 1)).filter
          (fun z ↦ decide (z ≤ ((N + 1 : ℕ) : ℤ))) = List.replicate (c N) ((N : ℤ) + 1) :=
        List.filter_eq_self.mpr fun z hz ↦ by
          rw [List.eq_of_mem_replicate hz]; exact decide_eq_true (by omega)
      rw [List.filter_congr (l := L N) (q := fun z ↦ decide (z ≤ (N : ℤ))) fun z hz ↦ by
            have := hbd N z hz; simp; omega,
          hrep, List.length_replicate, length_filter_le_step h0 hsucc hbd N N le_rfl,
          Finset.sum_range_succ]
    · have hrep : (List.replicate (c N) ((N : ℤ) + 1)).filter
          (fun z ↦ decide (z ≤ (m : ℤ))) = [] :=
        List.filter_eq_nil_iff.mpr fun z hz ↦ by
          rw [List.eq_of_mem_replicate hz]; simp; omega
      rw [hrep, List.length_nil, add_zero]
      exact length_filter_le_step h0 hsucc hbd N m (Nat.lt_succ_iff.mp hlt)
private theorem length_filter_posParticles_le (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) {m : ℕ} (hm : m ≤ N) :
    ((posParticles N η₀).filter (fun z ↦ decide (z ≤ (m : ℤ)))).length =
      ∑ i ∈ Finset.range m, η₀ (site1 ((i : ℤ) + 1)) :=
  length_filter_le_step (by simp [posParticles]) (fun n ↦ posParticles_succ n η₀)
    (fun _ _ hz ↦ (mem_posParticles_bounds hz).2) N m hm
private theorem length_filter_truePos_le (N : ℕ) (b : ℕ → Bool) {m : ℕ} (hm : m ≤ N) :
    ((truePos N b).filter (fun z ↦ decide (z ≤ (m : ℤ)))).length =
      ∑ i ∈ Finset.range m, if b i then 1 else 0 :=
  length_filter_le_step (by simp [truePos])
    (fun n ↦ by unfold truePos; rw [List.range_succ, List.filter_append, List.map_append]
                cases hb : b n <;> simp [hb])
    (fun _ _ hz ↦ (mem_truePos_iff.mp hz).2.1) N m hm
private theorem forall₂_le_of_sorted_filter {u v : List ℤ}
    (hu : u.Pairwise (· ≤ ·)) (hv : v.Pairwise (· ≤ ·)) (hlen : v.length ≤ u.length)
    (hfilt : ∀ y ∈ v, (v.filter (fun z ↦ decide (z ≤ y))).length ≤
      (u.filter (fun z ↦ decide (z ≤ y))).length) :
    List.Forall₂ (· ≤ ·) (u.take v.length) v := by
  refine List.forall₂_iff_get.mpr ⟨by simp [Nat.min_eq_left hlen], fun j hj1 hj2 ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_take]; set y := v[j]
  have hj_u : j < u.length := hj2.trans_le hlen
  have hv_ge : j + 1 ≤ (v.filter (fun z ↦ decide (z ≤ y))).length := by
    conv_rhs => rw [← List.take_append_drop (j + 1) v, List.filter_append, List.length_append]
    rw [List.filter_eq_self.mpr fun z hz ↦ decide_eq_true <| by
      rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
      rw [List.getElem_take]; rw [List.length_take] at hk
      exact (eq_or_lt_of_le (show k ≤ j by omega)).elim (fun h ↦ by simp [y, h])
        (List.pairwise_iff_getElem.mp hv k j (by omega) hj2),
      List.length_take, Nat.min_eq_left (by omega)]
    exact Nat.le_add_right _ _
  by_contra hlt; push Not at hlt
  have hdrop : (u.drop j).filter (fun z ↦ decide (z ≤ y)) = [] :=
    List.filter_eq_nil_iff.mpr fun z hz ↦ by
      rw [decide_eq_true_eq]; rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
      rw [List.getElem_drop]; rw [List.length_drop] at hk
      have hge : u[j] ≤ u[j + k]'(by omega) := by
        cases k with
        | zero => exact le_rfl
        | succ k' =>
          exact List.pairwise_iff_getElem.mp hu j (j + (k' + 1)) hj_u (by omega) (by omega)
      linarith
  have hu_le : (u.filter (fun z ↦ decide (z ≤ y))).length ≤ j := by
    rw [← List.take_append_drop j u, List.filter_append, List.length_append, hdrop,
      List.length_nil, add_zero]
    exact (List.length_filter_le _ _).trans (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have := hfilt y (List.getElem_mem hj2); omega
private theorem mem_trapBoolCyl_of_prefix {N : ℕ} {b : ℕ → Bool} :
    ∀ (rs : List ℤ) (prev : ℤ), 0 ≤ prev →
      rs <+: (truePos N b).filter (fun z ↦ decide (prev < z)) → b ∈ trapBoolCyl prev rs
  | [], _, _, _ => trivial
  | r :: rs, prev, hprev, ⟨t, ht⟩ => by
      rw [List.cons_append] at ht
      have hpw_f := ((truePos_pairwise N b).filter (fun z ↦ decide (prev < z)))
      rw [← ht] at hpw_f; rcases List.pairwise_cons.mp hpw_f with ⟨hr_lt, _⟩
      have hr_m : r ∈ (truePos N b).filter (fun z ↦ decide (prev < z)) := ht ▸ List.mem_cons_self
      rw [List.mem_filter, mem_truePos_iff, decide_eq_true_eq] at hr_m
      refine ⟨⟨fun z hz ↦ ?_, hr_m.1.2.2⟩,
        mem_trapBoolCyl_of_prefix (N := N) rs r (by omega) ⟨t, ?_⟩⟩
      · rw [Finset.mem_Ioo] at hz; by_contra hb
        have hbt : b (z - 1).toNat = true := by cases h : b (z - 1).toNat <;> simp_all
        have hz_in : z ∈ r :: (rs ++ t) := by
          rw [ht, List.mem_filter, mem_truePos_iff, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega, hbt⟩, hz.1⟩
        exact (List.mem_cons.mp hz_in).elim (fun h ↦ by omega) fun h ↦ by have := hr_lt z h; omega
      · have hf2 : (truePos N b).filter (fun z ↦ decide (r < z)) =
            ((truePos N b).filter (fun z ↦ decide (prev < z))).filter (fun z ↦ decide (r < z)) := by
          rw [List.filter_filter]
          exact List.filter_congr fun z _ ↦ by by_cases hzr : r < z <;> simp [hzr]; omega
        rw [hf2, ← ht, List.filter_cons, show decide (r < r) = false by simp]
        exact (List.filter_eq_self.mpr fun z hz ↦ decide_eq_true (hr_lt z hz)).symm
private def truncBool (N : ℕ) (f : Fin N → Bool) : ℕ → Bool :=
  fun i ↦ if h : i < N then f ⟨i, h⟩ else false
private noncomputable def validTraps (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) : Finset (List ℤ) := by
  classical
  exact (Finset.univ.filter fun f : Fin N → Bool ↦ GoodBool N η₀ (truncBool N f)).image
    fun f ↦ greedyTraps N η₀ (truncBool N f)
private noncomputable def goodTrapUnion (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)) (N : ℕ)
    (η₀ : (Fin 1 → ℤ) → ℕ) : Set ((Fin 1 → ℤ) → ℕ → ℕ) :=
  ⋃ rs ∈ validTraps N η₀, trapCylRec ξ N 0 (posParticles N η₀) rs 0
private theorem validTraps_props {N : ℕ} {η₀ : (Fin 1 → ℤ) → ℕ} {rs : List ℤ}
    (hrs : rs ∈ validTraps N η₀) :
    List.Forall₂ (· ≤ ·) rs (posParticles N η₀) ∧ rs.Pairwise (· < ·) ∧
      (∀ r ∈ rs, 1 ≤ r ∧ r ≤ (N : ℤ)) := by
  classical
  simp only [validTraps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
  rcases hrs with ⟨f, hf, rfl⟩
  have hlen : (posParticles N η₀).length ≤ (truePos N (truncBool N f)).length := by
    have h1 := length_filter_posParticles_le N η₀ (le_rfl : N ≤ N)
    have h2 := length_filter_truePos_le N (truncBool N f) (le_rfl : N ≤ N)
    rw [List.filter_eq_self.mpr fun z hz ↦ decide_eq_true (mem_posParticles_bounds hz).2] at h1
    rw [List.filter_eq_self.mpr fun z hz ↦ decide_eq_true (mem_truePos_iff.mp hz).2.1] at h2
    have := hf N le_rfl; omega
  refine ⟨forall₂_le_of_sorted_filter ((truePos_pairwise N _).imp fun h ↦ h.le)
      (posParticles_pairwise N η₀) hlen fun y hy ↦ by
        have hyb := mem_posParticles_bounds hy
        rw [show y = (y.toNat : ℤ) by omega, length_filter_posParticles_le N η₀ (by omega),
          length_filter_truePos_le N _ (by omega)]
        exact hf y.toNat (by omega),
    (truePos_pairwise N _).take, fun r hr ↦
      let h := mem_truePos_iff.mp (List.mem_of_mem_take hr); ⟨h.1, h.2.1⟩⟩
private theorem goodBoolProb_le_goodTrapUnion (ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ))
    {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) :
    (∃ E : Set (↥(posInterval N : Set (Fin 1 → ℤ)) → ℕ → ℕ), MeasurableSet E ∧
        goodTrapUnion ξ N η₀ = (posInterval N : Set (Fin 1 → ℤ)).domRestrict ⁻¹' E) ∧
    boolTrapMeasure lam {b | GoodBool N η₀ b} ≤
      sleepStackMeasure (Fin 1 → ℤ) lam (goodTrapUnion ξ N η₀) := by
  classical
  have hinfo : ∀ rs ∈ validTraps N η₀,
      ∃ (S : Finset (Fin 1 → ℤ)) (F : (Fin 1 → ℤ) → Set (ℕ → ℕ)),
        (∀ x ∈ S, x ∈ posInterval N) ∧ (∀ x ∈ S, MeasurableSet (F x)) ∧
        trapCylRec ξ N 0 (posParticles N η₀) rs 0 = (S : Set (Fin 1 → ℤ)).pi F ∧
        sleepStackMeasure (Fin 1 → ℤ) lam (trapCylRec ξ N 0 (posParticles N η₀) rs 0) =
          trapProb lam 0 rs := fun rs hrs ↦ by
    rcases validTraps_props hrs with ⟨hfa, hpw, hbd⟩
    rcases trapCylRec_pi_measure (ξ := ξ) (N := N) hlam (posParticles N η₀) rs
        hfa.length_eq.symm hpw (fun r hr ↦ ⟨by have := (hbd r hr).1; omega, (hbd r hr).2⟩) with
      ⟨S, F, hSbd, hFm, hpi, hmeas⟩
    exact ⟨S, F, fun x hx ↦ mem_posInterval_iff.mpr
        ⟨by have := (hSbd x hx).1; omega, (hSbd x hx).2⟩, hFm, hpi, hmeas⟩
  choose S F hSsub hFm hpi hprob using hinfo
  let ER : Set (↥(posInterval N : Set (Fin 1 → ℤ)) → ℕ → ℕ) :=
    ⋃ (rs) (hrs : rs ∈ validTraps N η₀), ⋂ (x) (hx : x ∈ S rs hrs),
      (fun u : ↥(posInterval N : Set (Fin 1 → ℤ)) → ℕ → ℕ ↦
        u ⟨x, Finset.mem_coe.mpr (hSsub rs hrs x hx)⟩) ⁻¹' F rs hrs x
  refine ⟨⟨ER, MeasurableSet.iUnion fun rs ↦ MeasurableSet.iUnion fun hrs ↦
      MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun hx ↦
        measurable_pi_apply _ (hFm rs hrs x hx), by
      ext g; simp only [goodTrapUnion, ER, Set.mem_iUnion, Set.mem_preimage, Set.mem_iInter]
      exact exists_congr fun rs ↦ exists_congr fun hrs ↦ by rw [hpi rs hrs]; simp [Set.mem_pi]⟩, ?_⟩
  have hsub : {b : ℕ → Bool | GoodBool N η₀ b} ⊆ ⋃ rs ∈ validTraps N η₀, trapBoolCyl 0 rs := by
    intro b hb; let f : Fin N → Bool := fun i ↦ b i.1
    have htr : ∀ i < N, truncBool N f i = b i := fun i hi ↦ by simp [truncBool, hi, f]
    have hgf : GoodBool N η₀ (truncBool N f) := fun m hm ↦ by
      convert hb m hm using 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [htr i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)]
    have htp : truePos N (truncBool N f) = truePos N b := by
      unfold truePos; congr 1
      exact List.filter_congr fun i hi ↦ by rw [htr i (List.mem_range.mp hi)]
    have hfilt0 : (truePos N b).filter (fun z ↦ decide ((0 : ℤ) < z)) = truePos N b :=
      List.filter_eq_self.mpr fun z hz ↦
        decide_eq_true (by have := (mem_truePos_iff.mp hz).1; omega)
    exact Set.mem_biUnion (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgf⟩,
      rfl⟩) (mem_trapBoolCyl_of_prefix _ 0 le_rfl (by
        rw [hfilt0, greedyTraps, htp]; exact List.take_prefix _ _))
  have hdisj : Set.PairwiseDisjoint (validTraps N η₀ : Set (List ℤ))
      (fun rs ↦ trapCylRec ξ N 0 (posParticles N η₀) rs 0) := fun rs₁ h1 rs₂ h2 hne ↦ by
    rcases validTraps_props h1 with ⟨_, hpw1, hbd1⟩; rcases validTraps_props h2 with ⟨_, hpw2, hbd2⟩
    exact trapCylRec_disjoint _ rs₁ rs₂ 0 0 hpw1 hpw2
      (fun r hr ↦ by have := (hbd1 r hr).1; omega) (fun r hr ↦ by have := (hbd2 r hr).1; omega) hne
  calc boolTrapMeasure lam {b | GoodBool N η₀ b}
      ≤ boolTrapMeasure lam (⋃ rs ∈ validTraps N η₀, trapBoolCyl 0 rs) := measure_mono hsub
    _ ≤ ∑ rs ∈ validTraps N η₀, boolTrapMeasure lam (trapBoolCyl 0 rs) :=
        measure_biUnion_finset_le _ _
    _ = ∑ rs ∈ validTraps N η₀, trapProb lam 0 rs := Finset.sum_congr rfl fun rs hrs ↦ by
          rcases validTraps_props hrs with ⟨_, hpw, hbd⟩
          exact trapBoolCyl_measure hlam rs hpw
            (fun r hr ↦ ⟨by have := (hbd r hr).1; omega, (hbd r hr).2⟩)
    _ = ∑ rs ∈ validTraps N η₀,
          sleepStackMeasure (Fin 1 → ℤ) lam (trapCylRec ξ N 0 (posParticles N η₀) rs 0) :=
        Finset.sum_congr rfl fun rs hrs ↦ (hprob rs hrs).symm
    _ = sleepStackMeasure (Fin 1 → ℤ) lam (goodTrapUnion ξ N η₀) :=
        (measure_biUnion_finset hdisj fun rs hrs ↦
          hpi rs hrs ▸ MeasurableSet.pi (S rs hrs).countable_toSet (hFm rs hrs)).symm
private noncomputable def gProb (lam : ℝ) (N : ℕ) (η₀ : (Fin 1 → ℤ) → ℕ) : ℝ≥0∞ :=
  boolTrapMeasure lam {b | GoodBool N η₀ b}
private theorem gProb_congr {lam : ℝ} {N : ℕ} {η₁ η₂ : (Fin 1 → ℤ) → ℕ}
    (h : ∀ i < N, η₁ (site1 ((i : ℤ) + 1)) = η₂ (site1 ((i : ℤ) + 1))) :
    gProb lam N η₁ = gProb lam N η₂ := by
  dsimp only [gProb]; congr 1; ext b; simp only [Set.mem_ofPred_eq, GoodBool]
  exact forall_congr' fun m ↦ forall_congr' fun hm ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ h i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)]
private theorem sleepStackMeasure_two_sided_ge {ξ : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℤ)}
    (hadj : ∀ x k, ξ x k ∈ latticeNeighbors 1 x)
    (htend : ∀ x, ∀ y ∈ latticeNeighbors 1 x, Tendsto (stepCount ξ x y) atTop atTop)
    {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) {η₀ : (Fin 1 → ℤ) → ℕ} (hη0 : η₀ 0 = 0) :
    gProb lam N η₀ * gProb lam N (negConfig η₀) ≤
      sleepStackMeasure (Fin 1 → ℤ) lam
        {g | leastActionFlatOdometer (latticeBox 1 N) (initConfig η₀) ⟨ξ, g⟩ 0 = 0} := by
  rcases goodBoolProb_le_goodTrapUnion ξ hlam N η₀ with ⟨⟨ER, hERm, hEReq⟩, hR⟩
  rcases goodBoolProb_le_goodTrapUnion (negMove ξ) hlam N (negConfig η₀) with
    ⟨⟨EL, hELm, hELeq⟩, hL⟩
  let φ : (↥(negInterval N : Set (Fin 1 → ℤ)) → ℕ → ℕ) →
      (↥(posInterval N : Set (Fin 1 → ℤ)) → ℕ → ℕ) := fun f y ↦
    f ⟨-y.1, Finset.mem_coe.mpr (mem_negInterval_iff.mpr <| by
      have := mem_posInterval_iff.mp (Finset.mem_coe.mp y.2); simp; omega)⟩
  have hLpre : negSleep ⁻¹' goodTrapUnion (negMove ξ) N (negConfig η₀) =
      (negInterval N : Set (Fin 1 → ℤ)).domRestrict ⁻¹' (φ ⁻¹' EL) := by rw [hELeq]; rfl
  have hmul : sleepStackMeasure (Fin 1 → ℤ) lam
        (goodTrapUnion ξ N η₀ ∩ negSleep ⁻¹' goodTrapUnion (negMove ξ) N (negConfig η₀)) =
      sleepStackMeasure (Fin 1 → ℤ) lam (goodTrapUnion ξ N η₀) *
        sleepStackMeasure (Fin 1 → ℤ) lam (goodTrapUnion (negMove ξ) N (negConfig η₀)) := by
    have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : Fin 1 → ℤ ↦ siteSleepStackMeasure lam)
      (Finset.disjoint_coe.mpr (disjoint_posInterval_negInterval N))).measure_inter_preimage_eq_mul
      ER (φ ⁻¹' EL) hERm ((Measurable.of_eval fun _ ↦ measurable_pi_apply _) hELm)
    change Measure.infinitePi (fun _ : Fin 1 → ℤ ↦ siteSleepStackMeasure lam) _ =
      Measure.infinitePi (fun _ : Fin 1 → ℤ ↦ siteSleepStackMeasure lam) _ *
      Measure.infinitePi (fun _ : Fin 1 → ℤ ↦ siteSleepStackMeasure lam) _
    rw [hEReq, hLpre, hind, ← hEReq, ← hLpre,
      show negSleep = fun f : (Fin 1 → ℤ) → ℕ → ℕ ↦ fun x ↦ f (-x) from rfl,
      (measurePreserving_neg_infinitePi (siteSleepStackMeasure lam)).measure_preimage
        (hELeq ▸ (Measurable.of_eval fun x : ↥(posInterval N : Set (Fin 1 → ℤ)) ↦
          measurable_pi_apply x.1) hELm).nullMeasurableSet]
  refine (mul_le_mul' hR hL).trans (hmul.symm.trans_le (measure_mono ?_))
  rintro g ⟨hgR, hgL⟩; simp only [goodTrapUnion, Set.mem_iUnion, Set.mem_preimage] at hgR hgL
  rcases hgR with ⟨rsR, hrsR, hcylR⟩; rcases hgL with ⟨rsL, hrsL, hcylL⟩
  rcases validTraps_props hrsR with ⟨hfaR, hpwR, hbdR⟩
  rcases validTraps_props hrsL with ⟨hfaL, hpwL, hbdL⟩
  exact leastActionFlatOdometer_zero_of_traps hadj htend hη0 hfaR hpwR hbdR hcylR
    hfaL hpwL hbdL hcylL
private theorem arwStackMeasure_odom_zero_ge {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ)
    {η₀ : (Fin 1 → ℤ) → ℕ} (hη0 : η₀ 0 = 0) :
    gProb lam N η₀ * gProb lam N (negConfig η₀) ≤
      arwStackMeasure (latticeNeighbors 1) lam
        {ω | leastActionFlatOdometer (latticeBox 1 N) (initConfig η₀) ω 0 = 0} := by
  let S : Set (ARWStack (Fin 1 → ℤ)) :=
    {ω | leastActionFlatOdometer (latticeBox 1 N) (initConfig η₀) ω 0 = 0}
  let e := arwStackMeasurableEquiv (Fin 1 → ℤ); let S' := e.symm ⁻¹' S
  have hS'm : MeasurableSet S' := e.symm.measurable <|
    ((measurable_leastActionFlatOdometer_prod (latticeBox 1 N) (0 : Fin 1 → ℤ)).comp
      (measurable_const.prodMk measurable_id)) (measurableSet_singleton 0)
  have _ := isProbabilityMeasure_moveStackMeasure (latticeNeighbors_nonempty 1)
  have hmp : MeasurePreserving e (arwStackMeasure (latticeNeighbors 1) lam)
      ((moveStackMeasure (latticeNeighbors 1)).prod (sleepStackMeasure (Fin 1 → ℤ) lam)) :=
    ⟨e.measurable, map_arwStackEquiv_arwStackMeasure _ _⟩
  rw [show arwStackMeasure (latticeNeighbors 1) lam S =
      ((moveStackMeasure (latticeNeighbors 1)).prod (sleepStackMeasure (Fin 1 → ℤ) lam)) S' by
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable hS'm,
        show e ⁻¹' S' = S by ext ω; simp [S']], Measure.prod_apply hS'm,
    show gProb lam N η₀ * gProb lam N (negConfig η₀) =
      ∫⁻ _, gProb lam N η₀ * gProb lam N (negConfig η₀) ∂moveStackMeasure (latticeNeighbors 1) by
      rw [lintegral_const, measure_univ, mul_one]]
  exact lintegral_mono_ae <| (Measure.ae_ae_of_ae_prod <| hmp.symm.quasiMeasurePreserving.ae <|
    (ae_forall_move_mem_adj (latticeNeighbors_nonempty 1) lam).and
      (ae_forall_tendsto_stepCount_latticeNeighbors 1 lam)).mono fun ξ h ↦
        let ⟨hadj, htend⟩ := h.exists.choose_spec
        sleepStackMeasure_two_sided_ge hadj htend hlam N hη0
private theorem lintegral_mul_domRestrict_infinitePi {ι α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {S T : Set ι} (hST : Disjoint S T)
    {f : (↥S → α) → ℝ≥0∞} {g : (↥T → α) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f (S.domRestrict x) * g (T.domRestrict x) ∂(Measure.infinitePi fun _ : ι ↦ ρ) =
      (∫⁻ x, f (S.domRestrict x) ∂(Measure.infinitePi fun _ : ι ↦ ρ)) *
        (∫⁻ x, g (T.domRestrict x) ∂(Measure.infinitePi fun _ : ι ↦ ρ)) := by
  have hmS : Measurable (S.domRestrict (π := fun _ : ι ↦ α)) :=
    Measurable.of_eval fun x : ↥S ↦ measurable_pi_apply x.1
  have hmT : Measurable (T.domRestrict (π := fun _ : ι ↦ α)) :=
    Measurable.of_eval fun x : ↥T ↦ measurable_pi_apply x.1
  have h1 := lintegral_map (μ := Measure.infinitePi fun _ : ι ↦ ρ)
    (f := fun p : (↥S → α) × (↥T → α) ↦ f p.1 * g p.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) (hmS.prodMk hmT)
  have h2 := lintegral_map (μ := Measure.infinitePi fun _ : ι ↦ ρ) hf hmS
  have h3 := lintegral_map (μ := Measure.infinitePi fun _ : ι ↦ ρ) hg hmT
  rw [TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ ↦ ρ) hST,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable] at h1
  rw [Measure.infinitePi_map_restrict'] at h2 h3; rw [← h1, ← h2, ← h3]
private theorem prod_odom_zero_ge {lam : ℝ} (hlam : 0 ≤ lam) (p : unitInterval) (N : ℕ) :
    ENNReal.ofReal (1 - (p : ℝ)) * (∫⁻ η₀, gProb lam N η₀ ∂bernoulliLatticeLaw 1 p) ^ 2 ≤
      ((bernoulliLatticeLaw 1 p).prod (arwStackMeasure (latticeNeighbors 1) lam))
        {q | leastActionFlatOdometer (latticeBox 1 N) (initConfig q.1) q.2 0 = 0} := by
  let ν := bernoulliLatticeLaw 1 p; let μ := arwStackMeasure (latticeNeighbors 1) lam
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty 1) lam
  let E : Set (((Fin 1 → ℤ) → ℕ) × ARWStack (Fin 1 → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox 1 N) (initConfig q.1) q.2 0 = 0}
  change ENNReal.ofReal (1 - (p : ℝ)) * (∫⁻ η₀, gProb lam N η₀ ∂ν) ^ 2 ≤ (ν.prod μ) E
  rw [Measure.prod_apply (show MeasurableSet E from
    measurable_leastActionFlatOdometer_prod (latticeBox 1 N) (0 : Fin 1 → ℤ)
      (measurableSet_singleton 0))]
  let S0 : Set (Fin 1 → ℤ) := {0}; let SP : Set (Fin 1 → ℤ) := (posInterval N : Set (Fin 1 → ℤ))
  let SN : Set (Fin 1 → ℤ) := (negInterval N : Set (Fin 1 → ℤ))
  let f0 : (↥S0 → ℕ) → ℝ≥0∞ := fun u ↦ if u ⟨0, rfl⟩ = 0 then 1 else 0
  let fR : (↥SP → ℕ) → ℝ≥0∞ := fun u ↦ gProb lam N fun x ↦ if hx : x ∈ SP then u ⟨x, hx⟩ else 0
  let fL : (↥SN → ℕ) → ℝ≥0∞ := fun u ↦
    gProb lam N (negConfig fun x ↦ if hx : x ∈ SN then u ⟨x, hx⟩ else 0)
  have hfR : ∀ η₀, fR (SP.domRestrict η₀) = gProb lam N η₀ := fun η₀ ↦ gProb_congr fun i hi ↦ by
    simp [show site1 ((i : ℤ) + 1) ∈ SP from
      Finset.mem_coe.mpr (mem_posInterval_iff.mpr ⟨by simp, by simp; omega⟩)]
  have hfL : ∀ η₀, fL (SN.domRestrict η₀) = gProb lam N (negConfig η₀) := fun η₀ ↦
    gProb_congr fun i hi ↦ by
      simp [negConfig, show -site1 ((i : ℤ) + 1) ∈ SN from
        Finset.mem_coe.mpr (mem_negInterval_iff.mpr ⟨by simp; omega, by simp⟩)]
  have _ : Finite ↥S0 := Set.finite_singleton 0; have _ : Finite ↥SP := (posInterval N).finite_toSet
  have _ : Finite ↥SN := (negInterval N).finite_toSet
  have _ : Finite ↥(SP ∪ SN) := (posInterval N).finite_toSet.union (negInterval N).finite_toSet
  have hmul1 : ∫⁻ η₀, f0 (S0.domRestrict η₀) * (gProb lam N η₀ * gProb lam N (negConfig η₀)) ∂ν =
      (∫⁻ η₀, f0 (S0.domRestrict η₀) ∂ν) *
        ∫⁻ η₀, gProb lam N η₀ * gProb lam N (negConfig η₀) ∂ν := by
    let fPN : (↥(SP ∪ SN) → ℕ) → ℝ≥0∞ := fun u ↦
      fR (fun x ↦ u ⟨x.1, Or.inl x.2⟩) * fL (fun x ↦ u ⟨x.1, Or.inr x.2⟩)
    simp_rw [show ∀ η₀, gProb lam N η₀ * gProb lam N (negConfig η₀) =
        fPN ((SP ∪ SN).domRestrict η₀) from fun η₀ ↦ by rw [← hfR η₀, ← hfL η₀]; rfl]
    rw [show ν = _ from bernoulliLatticeLaw_def 1 p]
    exact lintegral_mul_domRestrict_infinitePi _ (Set.disjoint_left.mpr fun _ hx0 hxu ↦ by
      rcases hx0 with rfl; rcases hxu with h1 | h2
      · have := mem_posInterval_iff.mp (Finset.mem_coe.mp h1); simp at this
      · have := mem_negInterval_iff.mp (Finset.mem_coe.mp h2); simp at this)
      Measurable.of_discrete Measurable.of_discrete
  have hmul2 : ∫⁻ η₀, gProb lam N η₀ * gProb lam N (negConfig η₀) ∂ν =
      (∫⁻ η₀, gProb lam N η₀ ∂ν) * ∫⁻ η₀, gProb lam N (negConfig η₀) ∂ν := by
    have h := lintegral_mul_domRestrict_infinitePi (bernoulliMeasure (1 : ℕ) 0 p)
      (S := SP) (T := SN) (Finset.disjoint_coe.mpr (disjoint_posInterval_negInterval N))
      (f := fR) (g := fL) Measurable.of_discrete Measurable.of_discrete
    simp_rw [hfR, hfL] at h; rw [show ν = _ from bernoulliLatticeLaw_def 1 p]; exact h
  have hneg : ∫⁻ η₀, gProb lam N (negConfig η₀) ∂ν = ∫⁻ η₀, gProb lam N η₀ ∂ν :=
    (show MeasurePreserving negConfig ν ν by
      rw [show ν = _ from bernoulliLatticeLaw_def 1 p]
      exact measurePreserving_neg_infinitePi _).lintegral_comp (by
        rw [show gProb lam N = fun η₀ ↦ fR (SP.domRestrict η₀) from funext fun η₀ ↦ (hfR η₀).symm]
        exact (Measurable.of_discrete (f := fR)).comp
          (measurable_pi_iff.mpr fun x : ↥SP ↦ measurable_pi_apply x.1))
  have hf0 : ∫⁻ η₀, f0 (S0.domRestrict η₀) ∂ν = ENNReal.ofReal (1 - (p : ℝ)) := by
    simp_rw [show ∀ η₀, f0 (S0.domRestrict η₀) =
        ((fun η : (Fin 1 → ℤ) → ℕ ↦ η 0) ⁻¹' {0}).indicator
          (1 : ((Fin 1 → ℤ) → ℕ) → ℝ≥0∞) η₀ from
      fun η₀ ↦ by by_cases h : η₀ 0 = 0 <;> simp [f0, h]]
    rw [lintegral_indicator_one (measurable_pi_apply (0 : Fin 1 → ℤ) (measurableSet_singleton 0)),
      ← Measure.map_apply (measurable_pi_apply (0 : Fin 1 → ℤ)) (measurableSet_singleton 0),
      show ν = _ from bernoulliLatticeLaw_def 1 p, Measure.infinitePi_map_eval,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by simp) rfl,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [sq, ← hf0]; nth_rw 2 [← hneg]; rw [← hmul2, ← hmul1]
  exact lintegral_mono fun η₀ ↦ by
    by_cases h0 : η₀ 0 = 0
    · simp only [f0, Set.domRestrict_apply, h0, ↓reduceIte, one_mul]
      exact arwStackMeasure_odom_zero_ge hlam N h0
    · simp [f0, h0]
private theorem infinitePi_head_tail_pos {ι α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {idx : ℕ → ι} (hidx : Function.Injective idx)
    {f : α → ℝ} (hf : Measurable f) (hfIcc : ∀ᵐ a ∂ρ, f a ∈ Set.Icc (0 : ℝ) 1)
    {m ε : ℝ} (hmean : ∫ a, f a ∂ρ = m) (hε : 0 < ε) {M₀ : ℕ}
    (hM₀ : Real.exp (-((M₀ : ℝ) * ε)) * (1 - Real.exp (-(ε ^ 2)))⁻¹ ≤ 1 / 2)
    {A₀ : Set α} (hA₀m : MeasurableSet A₀) (hA₀p : 0 < ρ A₀) :
    let E : Set (ι → α) := {ω | (∀ i < M₀, ω (idx i) ∈ A₀) ∧
      ∀ k : ℕ, ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), f (ω (idx i)) ≤
        (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * (m + ε)}
    MeasurableSet E ∧ 0 < Measure.infinitePi (fun _ : ι ↦ ρ) E := by
  classical
  intro E; let P := Measure.infinitePi fun _ : ι ↦ ρ
  let Z : ℕ → (ι → α) → ℝ := fun i ω ↦ f (ω (idx i))
  have hZm : ∀ i, Measurable (Z i) := fun i ↦ hf.comp (measurable_pi_apply (idx i))
  have hZind : iIndepFun Z P :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ι ↦ ρ)).precomp hidx).comp
      (fun _ ↦ f) fun _ ↦ hf
  have hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ Z i ω - m) (1 / 4 : ℝ≥0) P := fun i ↦ by
    have hmap : P.map (fun ω : ι → α ↦ ω (idx i)) = ρ :=
      Measure.infinitePi_map_eval (fun _ : ι ↦ ρ) (idx i)
    have h1 := hasSubgaussianMGF_of_mem_Icc (hZm i).aemeasurable
      ((ae_map_iff (measurable_pi_apply (idx i)).aemeasurable (hf measurableSet_Icc)).mp
        (hmap.symm ▸ hfIcc))
    rwa [show ∫ ω, Z i ω ∂P = m by rw [← hmean, ← hmap,
        integral_map (measurable_pi_apply (idx i)).aemeasurable hf.aestronglyMeasurable],
      show (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) by ext; push_cast; norm_num] at h1
  let r : ℝ := Real.exp (-(ε ^ 2))
  have hr0 : 0 < r := Real.exp_pos _; have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let Bad (k : ℕ) : Set (ι → α) :=
    {ω | (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * (m + ε) < ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), Z i ω}
  have hBad_bd : ∀ k : ℕ, P (Bad k) ≤ ENNReal.ofReal (Real.exp (-((M₀ : ℝ) * ε)) * r ^ k) := by
    intro k
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hZind.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub measurable_const)
      (s := Finset.Ico M₀ (M₀ + (k + 1))) (fun i _ ↦ hsubG i)
      (ε := (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * ε) (by positivity)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (Bad k)), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω ↦ ?_).trans (htail.trans ?_))
    · change (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * ε ≤
        ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), (Z i ω - m)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
        show M₀ + (k + 1) - M₀ = k + 1 by omega, nsmul_eq_mul]
      linarith [show (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * (m + ε) <
        ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), Z i ω from hω]
    · rw [show (∑ _ ∈ Finset.Ico M₀ (M₀ + (k + 1)), (1 / 4 : ℝ≥0) : ℝ≥0) =
          ((k + 1 : ℕ) : ℝ≥0) * (1 / 4 : ℝ≥0) by simp [Nat.card_Ico],
        ← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_le_iff₀ (by push_cast; linarith)]; push_cast
      nlinarith [sq_nonneg (M₀ : ℝ), sq_nonneg ε]
  let SH : Set ι := idx '' {i | i < M₀}; let ST : Set ι := idx '' {i | M₀ ≤ i}
  let EH : Set (↥SH → α) := ⋂ i : Fin M₀, (fun u : ↥SH → α ↦ u ⟨idx i.1, ⟨i.1, i.2, rfl⟩⟩) ⁻¹' A₀
  let ET : Set (↥ST → α) := (⋃ k : ℕ, {u : ↥ST → α |
    (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * (m + ε) < ∑ i ∈ (Finset.Ico M₀ (M₀ + (k + 1))).attach,
      f (u ⟨idx i.1, ⟨i.1, (Finset.mem_Ico.mp i.2).1, rfl⟩⟩)})ᶜ
  have hEHm : MeasurableSet EH := MeasurableSet.iInter fun _ ↦ measurable_pi_apply _ hA₀m
  have hETm : MeasurableSet ET := (MeasurableSet.iUnion fun _ ↦ measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun _ _ ↦ hf.comp (measurable_pi_apply _))).compl
  have hTail_eq : ST.domRestrict ⁻¹' ET = (⋃ k : ℕ, Bad k)ᶜ := by
    ext ω; simp only [ET, Bad, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, Set.domRestrict_apply]
    exact not_congr (exists_congr fun k ↦ by
      rw [Finset.sum_attach (Finset.Ico M₀ (M₀ + (k + 1))) fun i ↦ f (ω (idx i))])
  have hE : E = SH.domRestrict ⁻¹' EH ∩ ST.domRestrict ⁻¹' ET := by
    rw [hTail_eq]; ext ω; simp only [E, EH, Bad, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, Set.domRestrict_apply, Set.mem_compl_iff, Set.mem_iUnion,
      not_exists, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 i.2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hi⟩, h2⟩⟩
  refine ⟨hE ▸ ((Measurable.of_eval fun x : ↥SH ↦ measurable_pi_apply x.1) hEHm).inter
    ((Measurable.of_eval fun x : ↥ST ↦ measurable_pi_apply x.1) hETm), ?_⟩
  have hdisj : Disjoint SH ST := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    rcases hx1 with ⟨i, hi, rfl⟩; rcases hx2 with ⟨j, hj, heq⟩
    have : i = j := hidx heq.symm; simp at hi hj; omega
  have hHead_pos : 0 < P (SH.domRestrict ⁻¹' EH) := by
    have hpi : SH.domRestrict ⁻¹' EH =
        (((Finset.range M₀).image idx : Finset ι) : Set ι).pi fun _ ↦ A₀ := by
      ext ω; simp only [EH, Set.mem_preimage, Set.mem_iInter, Set.domRestrict_apply, Set.mem_pi,
        Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h _ ⟨i, hi, hx⟩ ↦ hx ▸ h ⟨i, hi⟩, fun h i ↦ h (idx i.1) ⟨i.1, i.2, rfl⟩⟩
    rw [hpi, Measure.infinitePi_pi _ (fun _ _ ↦ hA₀m), Finset.prod_const,
      Finset.card_image_of_injective _ hidx, Finset.card_range]
    exact pos_iff_ne_zero.mpr (pow_ne_zero M₀ hA₀p.ne')
  have hTail_ge : ENNReal.ofReal (1 / 2) ≤ P (ST.domRestrict ⁻¹' ET) := by
    have hBadU : P (⋃ k, Bad k) ≤ ENNReal.ofReal (1 / 2) :=
      (measure_iUnion_le Bad).trans <| (tsum_le_tsum hBad_bd).trans <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
        exact ENNReal.ofReal_le_ofReal hM₀
    rw [hTail_eq, measure_compl (MeasurableSet.iUnion fun _ ↦ measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun i _ ↦ hZm i)) (measure_ne_top _ _), measure_univ,
      show ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num]
    exact tsub_le_tsub_left hBadU 1
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ι ↦ ρ) hdisj
  rw [hE, hind.measure_inter_preimage_eq_mul EH ET hEHm hETm]
  exact lt_of_lt_of_le (ENNReal.mul_pos hHead_pos.ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    (mul_le_mul' le_rfl hTail_ge)
private theorem lintegral_gProb_pos_uniform {lam : ℝ} (hlam : 0 < lam) {p : unitInterval}
    (hp : (p : ℝ) < lam / (1 + lam)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ N : ℕ, c ≤ ∫⁻ η₀, gProb lam N η₀ ∂bernoulliLatticeLaw 1 p := by
  let ε : ℝ := (lam / (1 + lam) - (p : ℝ)) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
  have htend : Tendsto (fun M : ℕ ↦ Real.exp (-((M : ℝ) * ε)) * (1 - Real.exp (-(ε ^ 2)))⁻¹)
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
      Tendsto.atTop_mul_const hε tendsto_natCast_atTop_atTop).mul_const (1 - Real.exp (-(ε ^ 2)))⁻¹
  rcases (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists with ⟨M₀, hM₀⟩
  let ρY : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 p
  let ρB : Measure Bool := bernoulliMeasure true false (unitInterval.symm (sleepSuccessProb lam))
  have hρY_Icc : ∀ᵐ (n : ℕ) ∂ρY, (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.mono (by
      rw [ae_iff, show {n : ℕ | ¬ (n = 0 ∨ n = 1)} = ({0, 1} : Set ℕ)ᶜ by ext; simp,
        measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
        bernoulliMeasure_apply_of_mem_of_mem _ MeasurableSet.of_discrete (by simp) (by simp),
        tsub_self]) fun n hn ↦ by rcases hn with rfl | rfl <;> norm_num
  have hρY_0 : 0 < ρY {0} := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by simp) rfl,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    exact ENNReal.ofReal_pos.mpr (by
      have : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith)
  rcases infinitePi_head_tail_pos ρY (idx := fun i : ℕ ↦ site1 ((i : ℤ) + 1))
      (fun i j h ↦ by have := site1_eq_iff.mp h; omega) Measurable.of_discrete hρY_Icc
      (m := (p : ℝ)) (by rw [integral_bernoulliMeasure]; simp [smul_eq_mul]) hε hM₀.le
      (measurableSet_singleton 0) hρY_0 with ⟨hEYm, hEYp⟩
  rcases infinitePi_head_tail_pos ρB (idx := id) Function.injective_id
      (f := fun b : Bool ↦ if b then (0 : ℝ) else 1) Measurable.of_discrete
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num) (m := 1 - lam / (1 + lam))
      (by rw [integral_bernoulliMeasure]; simp [smul_eq_mul, unitInterval.coe_symm_eq,
        one_sub_sleepSuccessProb_coe hlam.le]) hε hM₀.le (measurableSet_singleton true)
      (by rw [bernoulliBool_true hlam.le]
          exact ENNReal.ofReal_pos.mpr (div_pos hlam (by linarith))) with ⟨_, hEBp⟩
  set EY := {η₀ : (Fin 1 → ℤ) → ℕ | (∀ i < M₀, η₀ (site1 ((i : ℤ) + 1)) ∈ ({0} : Set ℕ)) ∧
    ∀ k : ℕ, ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), (η₀ (site1 ((i : ℤ) + 1)) : ℝ) ≤
      (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * ((p : ℝ) + ε)}
  set EB := {b : ℕ → Bool | (∀ i < M₀, b i ∈ ({true} : Set Bool)) ∧
    ∀ k : ℕ, ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), (if b i then (0 : ℝ) else 1) ≤
      (M₀ : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) * (1 - lam / (1 + lam) + ε)}
  refine ⟨bernoulliLatticeLaw 1 p EY * boolTrapMeasure lam EB,
    ENNReal.mul_pos (by rw [bernoulliLatticeLaw_def]; exact hEYp.ne') hEBp.ne', fun N ↦ ?_⟩
  rw [show bernoulliLatticeLaw 1 p EY * boolTrapMeasure lam EB =
      ∫⁻ η₀, EY.indicator (fun _ ↦ boolTrapMeasure lam EB) η₀ ∂bernoulliLatticeLaw 1 p by
    rw [lintegral_indicator_const hEYm, mul_comm]]
  refine lintegral_mono fun η₀ ↦ ?_
  by_cases hη : η₀ ∈ EY
  · rw [Set.indicator_of_mem hη]; refine measure_mono fun b hb m _ ↦ ?_
    by_cases hm : m ≤ M₀
    · exact Finset.sum_le_sum fun i hi ↦ by
        have : η₀ (site1 ((i : ℤ) + 1)) = 0 := hη.1 i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
        simp [this]
    · push Not at hm; set k := m - M₀ - 1; have hm_eq : m = M₀ + (k + 1) := by omega
      have h0 : ∑ i ∈ Finset.range M₀, (η₀ (site1 ((i : ℤ) + 1)) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have : η₀ (site1 ((i : ℤ) + 1)) = 0 := hη.1 i (Finset.mem_range.mp hi); simp [this]
      have h1 : ∑ i ∈ Finset.range M₀, (if b i then (1 : ℝ) else 0) = (M₀ : ℝ) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
          have : b i = true := hb.1 i (Finset.mem_range.mp hi); simp [this]]; simp
      have h2 : ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), (if b i then (0 : ℝ) else 1) +
          ∑ i ∈ Finset.Ico M₀ (M₀ + (k + 1)), (if b i then (1 : ℝ) else 0) = ((k + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))
          fun i _ ↦ by cases b i <;> simp, Finset.sum_const, Nat.card_Ico,
          show M₀ + (k + 1) - M₀ = k + 1 by omega]; simp
      have hcmp : ((∑ i ∈ Finset.range m, η₀ (site1 ((i : ℤ) + 1)) : ℕ) : ℝ) ≤
          ((∑ i ∈ Finset.range m, if b i then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        push_cast
        rw [hm_eq, ← Finset.sum_range_add_sum_Ico _ (by omega : M₀ ≤ M₀ + (k + 1)),
          ← Finset.sum_range_add_sum_Ico _ (by omega : M₀ ≤ M₀ + (k + 1)), h0, zero_add, h1]
        have hε_eq : (p : ℝ) + ε + (1 - lam / (1 + lam) + ε) = 1 := by dsimp [ε]; ring
        nlinarith [hη.2 k, hb.2 k]
      exact_mod_cast hcmp
  · rw [Set.indicator_of_notMem hη]; exact bot_le
end TrapCylinderMeasure

section PhaseTransitionTheorems
/-- **Rolla–Sidoravicius (2012) one-dimensional ARW fixation**: for `lam > 0` and Bernoulli
density `p : unitInterval` with `p < lam / (1 + lam)`, `bernoulliLatticeLaw 1 p` fixates locally
almost surely. -/
theorem fixatesLocally_ae_bernoulli_dim_one {lam : ℝ} (hlam : 0 < lam) {p : unitInterval}
    (hp : (p : ℝ) < lam / (1 + lam)) :
    ∀ᵐ q ∂(bernoulliLatticeLaw 1 p).prod (arwStackMeasure (latticeNeighbors 1) lam),
      FixatesLocally 1 q.1 q.2 := by
  let P := (bernoulliLatticeLaw 1 p).prod (arwStackMeasure (latticeNeighbors 1) lam)
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty 1) lam
  let s : ℕ → Set (((Fin 1 → ℤ) → ℕ) × ARWStack (Fin 1 → ℤ)) :=
    fun N ↦ {q | leastActionFlatOdometer (latticeBox 1 N) (initConfig q.1) q.2 0 = 0}
  have hs_anti : Antitone s := fun M N hMN q hq ↦ le_antisymm
    (hq ▸ leastActionFlatOdometer_mono (latticeBox_mono hMN) (fun x ↦ by
      rw [restrictConfig_apply, restrictConfig_apply]; split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (latticeBox_mono hMN h1)).elim
      · cases initConfig q.1 x <;> simp
      · exact le_rfl) q.2 0) bot_le
  have htend := tendsto_measure_iInter_atTop
    (fun N ↦ (measurable_leastActionFlatOdometer_prod (latticeBox 1 N) (0 : Fin 1 → ℤ)
      (measurableSet_singleton 0)).nullMeasurableSet) hs_anti ⟨0, measure_ne_top P (s 0)⟩
  rcases lintegral_gProb_pos_uniform hlam hp with ⟨c₀, hc₀_pos, hc₀_le⟩
  have hinter_pos : 0 < P (⋂ N, s N) := lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr <| by
      have : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith).ne'
      (pow_ne_zero 2 hc₀_pos.ne'))
    (ge_of_tendsto' htend fun N ↦
      (mul_le_mul' le_rfl (pow_le_pow_left' (hc₀_le N) 2)).trans (prod_odom_zero_ge hlam.le p N))
  refine (staysActive_ae_or_fixatesLocally_ae
    (isErgodicInitialLawOfDensity_bernoulliLatticeLaw 1 p).1 lam).resolve_left fun hact ↦ ?_
  have hsub : ⋂ N, s N ⊆ {q | StaysActive 1 q.1 q.2}ᶜ := fun q hq hst ↦ by
    have htop := (staysActive_iff_infiniteFlatOdometer q.1 q.2).mp hst 0
    rw [show infiniteFlatOdometer 1 q.1 q.2 0 = 0 by
      rw [infiniteFlatOdometer_def]
      exact le_antisymm (iSup_le fun N ↦ (Set.mem_iInter.mp hq N).le) bot_le] at htop
    exact ENat.zero_ne_top htop
  exact hinter_pos.ne' (le_antisymm
    ((measure_mono hsub).trans (by rw [ae_iff] at hact; exact hact.le)) bot_le)
/-- **Rolla–Sidoravicius (2012) 1D critical density lower bound**: `lam / (1 + lam) ≤ ζ_c(1, lam)`
for `lam > 0`. -/
theorem le_arwCriticalDensity_one {lam : ℝ} (hlam : 0 < lam) :
    lam / (1 + lam) ≤ arwCriticalDensity 1 lam := by
  rw [arwCriticalDensity_def]
  refine le_csInf ⟨1, zero_le_one, fun _ _ hν hζ ↦ arw_staysActive_ae_of_gt_one_all_dim lam hν hζ⟩
    fun ρ ⟨hρ0, hρact⟩ ↦ ?_; by_contra hlt; push Not at hlt
  have hdiv_lt : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let ζ : ℝ := (ρ + lam / (1 + lam)) / 2
  let p : unitInterval := ⟨ζ, by dsimp [ζ]; linarith [div_pos hlam (show (0 : ℝ) < 1 + lam by
    linarith)], by dsimp [ζ]; linarith⟩
  exact ((staysActive_ae_iff_not_fixatesLocally_ae
      (isErgodicInitialLawOfDensity_bernoulliLatticeLaw 1 p).1 lam).mp
    (hρact (bernoulliLatticeLaw 1 p) ζ (isErgodicInitialLawOfDensity_bernoulliLatticeLaw 1 p)
      (by dsimp [ζ]; linarith)))
    (fixatesLocally_ae_bernoulli_dim_one hlam (p := p) (by dsimp [p, ζ]; linarith))
/-- For `lam > 0`, the one-dimensional ARW critical density is strictly positive. -/
theorem arwCriticalDensity_one_pos {lam : ℝ} (hlam : 0 < lam) : 0 < arwCriticalDensity 1 lam :=
  lt_of_lt_of_le (div_pos hlam (by linarith)) (le_arwCriticalDensity_one hlam)
/-- For `lam > 0`, the one-dimensional ARW critical density lies in `(0, 1]`. -/
theorem arwCriticalDensity_one_bounds {lam : ℝ} (hlam : 0 < lam) :
    0 < arwCriticalDensity 1 lam ∧ arwCriticalDensity 1 lam ≤ 1 :=
  ⟨arwCriticalDensity_one_pos hlam, arw_criticalDensity_le_one_all_dim 1 lam⟩
/-- Non-degenerate positive witness in dimension `1` at `lam = 1`: `1 / 2 ≤ ζ_c(1, 1) ≤ 1`, and the
i.i.d. Bernoulli(`1 / 4`) law is ergodic of density `1 / 4` and fixates locally a.s. -/
private theorem exists_nontrivial_arw_oneDimFixation_witness :
    (1 / 2 : ℝ) ≤ arwCriticalDensity 1 1 ∧ arwCriticalDensity 1 1 ≤ 1 ∧
    let p : unitInterval := ⟨1 / 4, by norm_num⟩
    IsErgodicInitialLawOfDensity 1 (bernoulliLatticeLaw 1 p) (1 / 4) ∧
    (∀ᵐ q ∂(bernoulliLatticeLaw 1 p).prod (arwStackMeasure (latticeNeighbors 1) 1),
      FixatesLocally 1 q.1 q.2) ∧
    ¬ (∀ᵐ q ∂(bernoulliLatticeLaw 1 p).prod (arwStackMeasure (latticeNeighbors 1) 1),
      StaysActive 1 q.1 q.2) := by
  let p : unitInterval := ⟨1 / 4, by norm_num⟩
  have hν := isErgodicInitialLawOfDensity_bernoulliLatticeLaw 1 p
  have hfix := fixatesLocally_ae_bernoulli_dim_one (lam := 1) zero_lt_one (p := p) (by norm_num [p])
  exact ⟨by have := le_arwCriticalDensity_one (lam := 1) zero_lt_one; norm_num at this; exact this,
    arw_criticalDensity_le_one_all_dim 1 1, hν, hfix,
    (staysActive_ae_iff_not_fixatesLocally_ae hν.1 1).not.mpr (not_not.mpr hfix)⟩
/-- Negative / supercritical witness in dimension `1` at `lam = 1`: constant density `2` stays
active a.s. and does not fixate locally a.s. -/
private theorem arw_oneDim_supercritical_witness :
    (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 1 → ℤ ↦ (2 : ℕ))).prod
        (arwStackMeasure (latticeNeighbors 1) 1), StaysActive 1 q.1 q.2) ∧
    ¬ (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 1 → ℤ ↦ (2 : ℕ))).prod
        (arwStackMeasure (latticeNeighbors 1) 1), FixatesLocally 1 q.1 q.2) := by
  have hact := arw_supercritical_staysActive_all_dim 1 1
    (isErgodicInitialLawOfDensity_dirac_const 1 2)
    (lt_of_le_of_lt (arw_criticalDensity_le_one_all_dim 1 1) (by norm_num))
  exact ⟨hact, (staysActive_ae_iff_not_fixatesLocally_ae
    (isErgodicLatticeShift_dirac_const 1 (2 : ℕ)) 1).mp hact⟩
end PhaseTransitionTheorems
end PaperLib.ProbabilityTheory
