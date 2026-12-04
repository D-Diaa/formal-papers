/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.LozengeRonkinDuality
public import PaperLib.Combinatorics.Tiling.Lozenge.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Toroidal Dimer Coverings, Homology Signs, and Kasteleyn 4-Determinant Formula

Develops periodic lozenge tilings on `ZMod N × ZMod N`, non-crossing cycle homology and permutation
signs, the twisted toroidal Kasteleyn matrix, and exact Fourier block diagonalization
`det_torusKasteleynMatrix_eq_prod`, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Filter MeasureTheory Real Set Topology

/-! ### 2. Toroidal Dimer Coverings, Non-Crossing Homology, and Kasteleyn 4-Determinant Formula -/

/-- A **toroidal dimer covering** (periodic lozenge tiling) on the `N × N` torus
`ZMod N × ZMod N`: a permutation `perm` pairing each white triangle `w` with one of its three
dual neighbors `w` (type III), `(w.1, w.2 - 1)` (type I), or `(w.1 - 1, w.2 - 1)` (type II). -/
@[ext]
structure TorusDimerCovering (N : ℕ) where
  /-- The underlying bijection from white triangles to blue triangles on `ZMod N × ZMod N`. -/
  perm : Equiv.Perm (ZMod N × ZMod N)
  /-- Every white triangle `w` is matched to one of its three dual neighbors mod `N`. -/
  isValid : ∀ w : ZMod N × ZMod N,
    perm w = w ∨ perm w = (w.1, w.2 - 1) ∨ perm w = (w.1 - 1, w.2 - 1)

instance instDecidableEqTorusDimerCovering (N : ℕ) [NeZero N] :
    DecidableEq (TorusDimerCovering N) := fun M₁ M₂ ↦
  decidable_of_iff (M₁.perm = M₂.perm) ⟨fun h ↦ TorusDimerCovering.ext h, congrArg _⟩

instance instFintypeTorusDimerCovering (N : ℕ) [NeZero N] :
    Fintype (TorusDimerCovering N) :=
  Fintype.ofEquiv
    {σ : Equiv.Perm (ZMod N × ZMod N) //
      ∀ w, σ w = w ∨ σ w = (w.1, w.2 - 1) ∨ σ w = (w.1 - 1, w.2 - 1)}
    ⟨fun ⟨σ, h⟩ ↦ ⟨σ, h⟩, fun ⟨σ, h⟩ ↦ ⟨σ, h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Number of type-I lozenges `w ↦ (w.1, w.2 - 1)` in a toroidal dimer covering `M`. -/
def typeICount {N : ℕ} [NeZero N] (M : TorusDimerCovering N) : ℕ :=
  (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1)).card

theorem typeICount_def {N : ℕ} [NeZero N] (M : TorusDimerCovering N) :
    typeICount M = (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1)).card :=
  by rfl

/-- Number of type-II lozenges `w ↦ (w.1 - 1, w.2 - 1)` in a toroidal dimer covering `M`. -/
def typeIICount {N : ℕ} [NeZero N] (M : TorusDimerCovering N) : ℕ :=
  (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)).card

theorem typeIICount_def {N : ℕ} [NeZero N] (M : TorusDimerCovering N) :
    typeIICount M =
      (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)).card :=
  by rfl

/-- Number of type-III lozenges `w ↦ w` in a toroidal dimer covering `M`. -/
def typeIIICount {N : ℕ} [NeZero N] (M : TorusDimerCovering N) : ℕ :=
  (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = w).card

theorem typeIIICount_def {N : ℕ} [NeZero N] (M : TorusDimerCovering N) :
    typeIIICount M = (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = w).card :=
  by rfl

/-- Average continuum slope `(1 - c₁ / N², -c₂ / N²)` of a toroidal dimer covering `M`. -/
noncomputable def torusSlope {N : ℕ} [NeZero N] (M : TorusDimerCovering N) : ℝ × ℝ :=
  (1 - (typeICount M : ℝ) / (N : ℝ) ^ 2, -((typeIICount M : ℝ) / (N : ℝ) ^ 2))

theorem torusSlope_def {N : ℕ} [NeZero N] (M : TorusDimerCovering N) :
    torusSlope M = (1 - (typeICount M : ℝ) / (N : ℝ) ^ 2, -((typeIICount M : ℝ) / (N : ℝ) ^ 2)) :=
  by rfl

/-- Weighted toroidal dimer partition function
`Z_N(u, v) = ∑_M exp(u * c₁(M) + v * c₂(M))` (totalized to `0` for `N = 0`). -/
noncomputable def torusPartitionFn (N : ℕ) (u v : ℝ) : ℝ :=
  if h : N = 0 then 0
  else
    let _ : NeZero N := ⟨h⟩
    ∑ M : TorusDimerCovering N,
      Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ))

/-- Number of toroidal dimer coverings on `ZMod N × ZMod N` with exact type-I count `c₁` and
type-II count `c₂` (totalized to `0` for `N = 0`). -/
noncomputable def torusFixedCount (N c₁ c₂ : ℕ) : ℕ :=
  if h : N = 0 then 0
  else
    let _ : NeZero N := ⟨h⟩
    Fintype.card {M : TorusDimerCovering N // typeICount M = c₁ ∧ typeIICount M = c₂}

theorem torusPartitionFn_of_neZero (N : ℕ) [NeZero N] (u v : ℝ) :
    torusPartitionFn N u v =
      ∑ M : TorusDimerCovering N,
        Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) := by
  unfold torusPartitionFn
  rw [dite_eq_right (NeZero.ne N)]

theorem torusFixedCount_of_neZero (N : ℕ) [NeZero N] (c₁ c₂ : ℕ) :
    torusFixedCount N c₁ c₂ =
      Fintype.card {M : TorusDimerCovering N // typeICount M = c₁ ∧ typeIICount M = c₂} := by
  unfold torusFixedCount
  rw [dite_eq_right (NeZero.ne N)]

private lemma zmod_sub_one_ne_self {N : ℕ} (hN : 2 ≤ N) (x : ZMod N) : x - 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod N) = 0 := by linear_combination -h
  have h0 : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
  exact absurd (Nat.le_of_dvd one_pos h0) (by omega)

/-- For `N ≥ 2`, the three lozenge counts of any toroidal dimer covering sum to `N²`. -/
theorem typeICount_add_typeIICount_add_typeIIICount {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (M : TorusDimerCovering N) :
    typeICount M + typeIICount M + typeIIICount M = N ^ 2 := by
  unfold typeICount typeIICount typeIIICount
  have hne : ∀ x : ZMod N, x - 1 ≠ x := zmod_sub_one_ne_self hN
  have hd12 : Disjoint (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1))
      (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne w.1 (congrArg Prod.fst (h2.symm.trans h1))
  have hd123 : Disjoint
      ((Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1)) ∪
        (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)))
      (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = w) := by
    rw [Finset.disjoint_left]; intro w h12 h3
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    rcases h12 with h | h <;> exact hne w.2 (congrArg Prod.snd (h.symm.trans h3))
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
  have huniv : ((Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1)) ∪
      (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1))) ∪
      (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = w) = Finset.univ := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases M.isValid w with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

/-- The average slope of any toroidal dimer covering (`N ≥ 2`) lies in `closedSlopeTriangle`. -/
theorem torusSlope_mem_closedSlopeTriangle {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (M : TorusDimerCovering N) : torusSlope M ∈ closedSlopeTriangle := by
  have hsum := typeICount_add_typeIICount_add_typeIIICount hN M
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hsumR : (typeICount M : ℝ) + (typeIICount M : ℝ) + (typeIIICount M : ℝ) = (N : ℝ) ^ 2 := by
    exact_mod_cast hsum
  have h1 : (0 : ℝ) ≤ typeICount M := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ typeIICount M := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ typeIIICount M := Nat.cast_nonneg _
  rw [mem_closedSlopeTriangle, torusSlope_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one hN2]; linarith
  · linarith [div_nonneg h1 hN2.le]
  · rw [neg_le_neg_iff, div_le_one hN2]; linarith
  · linarith [div_nonneg h2 hN2.le]
  · dsimp only
    have : 1 - (typeICount M : ℝ) / (N : ℝ) ^ 2 + -((typeIICount M : ℝ) / (N : ℝ) ^ 2) =
        (typeIIICount M : ℝ) / (N : ℝ) ^ 2 := by field_simp [hN2.ne']; linarith
    linarith [div_nonneg h3 hN2.le]

/-- Conservation of winding on the `N × N` torus (`N ≥ 2`): `N` divides `typeIICount M` and
`N` divides `typeICount M + typeIICount M`. -/
theorem dvd_typeIICount_and_add {N : ℕ} [NeZero N] (hN : 2 ≤ N) (M : TorusDimerCovering N) :
    N ∣ typeIICount M ∧ N ∣ typeICount M + typeIICount M := by
  have hne := zmod_sub_one_ne_self hN
  have hsum1 : ∑ w : ZMod N × ZMod N, ((M.perm w).1 - w.1) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp M.perm Prod.fst, sub_self]
  have hsum2 : ∑ w : ZMod N × ZMod N, ((M.perm w).2 - w.2) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp M.perm Prod.snd, sub_self]
  have h1 : ∑ w : ZMod N × ZMod N, ((M.perm w).1 - w.1) = -(typeIICount M : ZMod N) := by
    have hpt : ∀ w : ZMod N × ZMod N,
        ((M.perm w).1 - w.1 : ZMod N) = if M.perm w = (w.1 - 1, w.2 - 1) then -1 else 0 := by
      intro w; rcases M.isValid w with h | h | h
      · rw [h, sub_self, ite_eq_right (fun h' ↦ hne w.2 (congrArg Prod.snd h').symm)]
      · rw [h, sub_self, ite_eq_right (fun h' ↦ hne w.1 (congrArg Prod.fst h').symm)]
      · rw [h, ite_eq_left rfl]; ring
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_neg_one]; rfl
  have h2 : ∑ w : ZMod N × ZMod N, ((M.perm w).2 - w.2) =
      -((typeICount M + typeIICount M : ℕ) : ZMod N) := by
    have hpt : ∀ w : ZMod N × ZMod N,
        ((M.perm w).2 - w.2 : ZMod N) =
          (if M.perm w = (w.1, w.2 - 1) then -1 else 0) +
          (if M.perm w = (w.1 - 1, w.2 - 1) then -1 else 0) := by
      intro w; rcases M.isValid w with h | h | h
      · rw [h, sub_self, ite_eq_right (fun h' ↦ hne w.2 (congrArg Prod.snd h').symm),
          ite_eq_right (fun h' ↦ hne w.2 (congrArg Prod.snd h').symm), add_zero]
      · rw [h, ite_eq_left rfl, ite_eq_right (fun h' ↦ hne w.1 (congrArg Prod.fst h').symm)]; ring
      · rw [h, ite_eq_right (fun h' ↦ hne w.1 (congrArg Prod.fst h')), ite_eq_left rfl]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    push_cast; unfold typeICount typeIICount; ring
  constructor
  · rw [← ZMod.natCast_eq_zero_iff]; linear_combination -h1.symm.trans hsum1
  · rw [← ZMod.natCast_eq_zero_iff]; linear_combination -h2.symm.trans hsum2

/-! #### Non-Crossing Torus Homology and Exact Permutation Sign -/

private lemma discrete_ivt {f g : ℤ → ℤ}
    (hf : ∀ y, f (y + 1) - f y = 0 ∨ f (y + 1) - f y = 1)
    (hg : ∀ y, g (y + 1) - g y = 0 ∨ g (y + 1) - g y = 1)
    {y₁ y₂ : ℤ} (h1 : f y₁ ≤ g y₁) (h2 : g y₂ ≤ f y₂) : ∃ y, f y = g y := by
  have hstep : ∀ y, |(f (y + 1) - g (y + 1)) - (f y - g y)| ≤ 1 := by
    intro y; rw [abs_le]; rcases hf y with h | h <;> rcases hg y with h' | h' <;> omega
  have hfwd : ∀ (d : ℕ) (a : ℤ), f a ≤ g a → g (a + d) ≤ f (a + d) → ∃ y, f y = g y := by
    intro d; induction d with
    | zero => intro a ha1 ha2; rw [Nat.cast_zero, add_zero] at ha2; exact ⟨a, by omega⟩
    | succ k ih =>
      intro a ha1 ha2
      by_cases hk : g (a + k) ≤ f (a + k)
      · exact ih a ha1 hk
      · have hs := abs_le.mp (hstep (a + k))
        have heq : a + (k + 1 : ℕ) = (a + k) + 1 := by omega
        rw [heq] at ha2
        exact ⟨(a + k) + 1, by omega⟩
  have hbwd : ∀ (d : ℕ) (a : ℤ), g a ≤ f a → f (a + d) ≤ g (a + d) → ∃ y, f y = g y := by
    intro d; induction d with
    | zero => intro a ha1 ha2; rw [Nat.cast_zero, add_zero] at ha2; exact ⟨a, by omega⟩
    | succ k ih =>
      intro a ha1 ha2
      by_cases hk : f (a + k) ≤ g (a + k)
      · exact ih a ha1 hk
      · have hs := abs_le.mp (hstep (a + k))
        have heq : a + (k + 1 : ℕ) = (a + k) + 1 := by omega
        rw [heq] at ha2
        exact ⟨(a + k) + 1, by omega⟩
  rcases le_total y₁ y₂ with hle | hle
  · refine hfwd (y₂ - y₁).toNat y₁ h1 ?_
    rwa [show y₁ + ((y₂ - y₁).toNat : ℤ) = y₂ by omega]
  · refine hbwd (y₁ - y₂).toNat y₂ h2 ?_
    rwa [show y₂ + ((y₁ - y₂).toNat : ℤ) = y₁ by omega]

private lemma covering_of_cycleFactor {N : ℕ} [NeZero N] (M : TorusDimerCovering N)
    {c : Equiv.Perm (ZMod N × ZMod N)} (hc : c ∈ M.perm.cycleFactorsFinset) :
    ∀ w, c w = w ∨ c w = (w.1, w.2 - 1) ∨ c w = (w.1 - 1, w.2 - 1) := by
  intro w
  by_cases hw : w ∈ c.support
  · rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 w hw]; exact M.isValid w
  · left; exact Equiv.Perm.notMem_support.mp hw

private def cycleLift {N : ℕ} (c : Equiv.Perm (ZMod N × ZMod N))
    (w₀ : ZMod N × ZMod N) (y : ℤ) : ℤ :=
  let step : ℤ → ℤ := fun j ↦
    if c ((c ^ (-(j + 1))) w₀) = (((c ^ (-(j + 1))) w₀).1 - 1, ((c ^ (-(j + 1))) w₀).2 - 1)
    then 1 else 0
  if 0 ≤ y then (w₀.1.val : ℤ) + ∑ i ∈ Finset.range y.toNat, step i
  else (w₀.1.val : ℤ) - ∑ i ∈ Finset.range (-y).toNat, step (y + i)

private lemma cycleLift_step {N : ℕ} [NeZero N] (c : Equiv.Perm (ZMod N × ZMod N))
    (w₀ : ZMod N × ZMod N) (y : ℤ) :
    cycleLift c w₀ (y + 1) - cycleLift c w₀ y =
      if c ((c ^ (-(y + 1))) w₀) = (((c ^ (-(y + 1))) w₀).1 - 1, ((c ^ (-(y + 1))) w₀).2 - 1)
      then 1 else 0 := by
  unfold cycleLift
  set step : ℤ → ℤ := fun j ↦
    if c ((c ^ (-(j + 1))) w₀) = (((c ^ (-(j + 1))) w₀).1 - 1, ((c ^ (-(j + 1))) w₀).2 - 1)
    then 1 else 0
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left (by omega), ite_eq_left hy,
      show (y + 1).toNat = y.toNat + 1 by omega, Finset.sum_range_succ,
      show (y.toNat : ℤ) = y by omega]
    ring
  · by_cases hy1 : 0 ≤ y + 1
    · have hy_eq : y = -1 := by omega
      subst hy_eq
      rw [ite_eq_left (by omega), ite_eq_right (by omega),
        show ((-1 : ℤ) + 1).toNat = 0 by rfl, show (-(-1 : ℤ)).toNat = 1 by rfl,
        Finset.sum_range_zero, Finset.sum_range_one]
      simp [step]
    · rw [ite_eq_right hy1, ite_eq_right hy, show (-y).toNat = (-(y + 1)).toNat + 1 by omega,
        Finset.sum_range_succ']
      have hcongr : ∑ i ∈ Finset.range (-(y + 1)).toNat, step (y + ↑(i + 1)) =
          ∑ i ∈ Finset.range (-(y + 1)).toNat, step (y + 1 + ↑i) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
      rw [hcongr, Nat.cast_zero, add_zero]
      ring

private lemma cycle_count_eq_gcd {N : ℕ} [NeZero N] (hN : 2 ≤ N) (M : TorusDimerCovering N) :
    M.perm.cycleFactorsFinset.card =
      Nat.gcd (typeIICount M / N) ((typeICount M + typeIICount M) / N) := by
  have hne := zmod_sub_one_ne_self hN
  let cCov : ∀ c ∈ M.perm.cycleFactorsFinset, TorusDimerCovering N :=
    fun c hc ↦ ⟨c, covering_of_cycleFactor M hc⟩
  let qa : Equiv.Perm (ZMod N × ZMod N) → ℕ × ℕ := fun c ↦
    ((Finset.univ.filter fun w : ZMod N × ZMod N ↦ c w = (w.1 - 1, w.2 - 1)).card / N,
     c.support.card / N)
  have hNpos : 0 < N := by omega
  -- Helper: each cycle factor has `q > 0`, `N * a = typeIICount`, `N * q = support.card`
  have hc_div : ∀ c (hc : c ∈ M.perm.cycleFactorsFinset),
      N * (qa c).1 = (Finset.univ.filter fun w : ZMod N × ZMod N ↦
        c w = (w.1 - 1, w.2 - 1)).card ∧
      N * (qa c).2 = c.support.card ∧ 0 < (qa c).2 := by
    intro c hc
    have hcov := dvd_typeIICount_and_add hN (cCov c hc)
    have hsupp : typeICount (cCov c hc) + typeIICount (cCov c hc) = c.support.card := by
      unfold typeICount typeIICount cCov
      have hd : Disjoint
          (Finset.univ.filter fun w : ZMod N × ZMod N ↦ c w = (w.1, w.2 - 1))
          (Finset.univ.filter fun w : ZMod N × ZMod N ↦ c w = (w.1 - 1, w.2 - 1)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne w.1 (congrArg Prod.fst (h2.symm.trans h1))
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mem_support]
      constructor
      · rintro (h | h) <;> intro h0 <;> exact hne w.2 (congrArg Prod.snd (h.symm.trans h0))
      · intro h; rcases covering_of_cycleFactor M hc w with h0 | h1 | h2
        · exact absurd h0 h
        · exact Or.inl h1
        · exact Or.inr h2
    have h1 := Nat.mul_div_cancel' hcov.1
    have h2 : N * (c.support.card / N) = c.support.card := by
      rw [← hsupp]; exact Nat.mul_div_cancel' hcov.2
    obtain ⟨w₁, hw₁, _⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hpos : 0 < c.support.card :=
      Finset.card_pos.mpr ⟨w₁, Equiv.Perm.mem_support.mpr hw₁⟩
    have hq_pos : 0 < (qa c).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      change c.support.card / N = 0 at h0; rw [h0, mul_zero] at h2; omega
    exact ⟨h1, h2, hq_pos⟩
  -- Lift properties for a cycle `c`
  have hlift_props : ∀ c (hc : c ∈ M.perm.cycleFactorsFinset),
      ∃ w₀ ∈ c.support, w₀.2 = 0 ∧
        (∀ y : ℤ, ((cycleLift c w₀ y : ZMod N), (y : ZMod N)) = (c ^ (-y)) w₀) ∧
        (∀ y : ℤ, cycleLift c w₀ (y + (c.support.card : ℤ)) =
          cycleLift c w₀ y + (N * (qa c).1 : ℤ)) ∧
        (∀ y : ℤ, cycleLift c w₀ (y + 1) - cycleLift c w₀ y = 0 ∨
          cycleLift c w₀ (y + 1) - cycleLift c w₀ y = 1) := by
    intro c hc
    obtain ⟨w₁, hw₁_ne, _⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hw₁ : w₁ ∈ c.support := Equiv.Perm.mem_support.mpr hw₁_ne
    have hstep_c : ∀ w ∈ c.support, (c w).2 = w.2 - 1 ∧
        (c w).1 = w.1 - if c w = (w.1 - 1, w.2 - 1) then 1 else 0 := by
      intro w hw
      rcases covering_of_cycleFactor M hc w with h0 | h1 | h2
      · exact absurd h0 (Equiv.Perm.mem_support.mp hw)
      · rw [h1, ite_eq_right (fun h' ↦ hne w.1 (congrArg Prod.fst h').symm)]; exact ⟨rfl, by ring⟩
      · rw [h2, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
    have hpow_mem : ∀ (k : ℤ) (w : ZMod N × ZMod N), w ∈ c.support → (c ^ k) w ∈ c.support := by
      intro k w hw
      rw [Equiv.Perm.mem_support] at hw ⊢
      intro h0; apply hw
      have h1 := congrArg (c ^ (-k)) h0
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        show c ^ (-k) * c = c * c ^ (-k) from (Commute.zpow_self c (-k)).eq,
        ← Equiv.Perm.mul_apply, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one,
        Equiv.Perm.coe_one, id_eq] at h1
      exact h1
    have hpow_snd : ∀ (k : ℤ) (w : ZMod N × ZMod N), w ∈ c.support →
        ((c ^ k) w).2 = w.2 - (k : ZMod N) := by
      intro k w hw
      refine Int.induction_on k (by simp) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
      · rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply,
          (hstep_c _ (hpow_mem n w hw)).1, ih]
        push_cast; ring
      · have hprev := (hstep_c _ (hpow_mem (-(n : ℤ) - 1) w hw)).1
        have hmul : c ((c ^ (-(n : ℤ) - 1)) w) = (c ^ (-(n : ℤ))) w := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
        rw [hmul, ih] at hprev
        push_cast at hprev ⊢; linear_combination -hprev
    -- Pick `w₀` in `c.support` with `w₀.2 = 0` as an opaque variable
    obtain ⟨w₀, hw₀, hw₀_snd⟩ : ∃ w₀ ∈ c.support, w₀.2 = 0 :=
      ⟨(c ^ (w₁.2.val : ℤ)) w₁, hpow_mem _ w₁ hw₁, by rw [hpow_snd _ w₁ hw₁]; simp⟩
    refine ⟨w₀, hw₀, hw₀_snd, ?_, ?_, ?_⟩
    · intro y
      apply Prod.ext
      · dsimp only
        refine Int.induction_on y (by simp [cycleLift]) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
        · have hst := cycleLift_step c w₀ (n : ℤ)
          have hcast := congrArg (Int.cast (R := ZMod N)) hst
          push_cast at hcast
          have hc1 := (hstep_c _ (hpow_mem (-((n : ℤ) + 1)) w₀ hw₀)).2
          have hmul : c ((c ^ (-((n : ℤ) + 1))) w₀) = (c ^ (-(n : ℤ))) w₀ := by
            rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
          rw [hmul] at hcast hc1
          split_ifs at hcast hc1 with hcond
          · rw [← ih] at hc1; linear_combination hcast + hc1
          · rw [← ih] at hc1; linear_combination hcast + hc1
        · have hst := cycleLift_step c w₀ (-(n : ℤ) - 1)
          rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hst
          have hcast := congrArg (Int.cast (R := ZMod N)) hst
          push_cast at hcast
          rw [neg_neg] at hcast ih
          have hc1 := (hstep_c _ (hpow_mem (n : ℤ) w₀ hw₀)).2
          have hmul : c ((c ^ (n : ℤ)) w₀) = (c ^ ((n : ℤ) + 1)) w₀ := by
            rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
          rw [show -(-(n : ℤ) - 1) = (n : ℤ) + 1 by omega]
          rw [hmul] at hcast hc1
          split_ifs at hcast hc1 with hcond
          · rw [← ih] at hc1; linear_combination -hcast - hc1
          · rw [← ih] at hc1; linear_combination -hcast - hc1
      · rw [hpow_snd _ w₀ hw₀, hw₀_snd]; push_cast; ring
    · -- Periodicity `cycleLift c w₀ (y + L) = cycleLift c w₀ y + N * a`
      intro y
      have htel : ∀ k : ℕ, cycleLift c w₀ (y + k) - cycleLift c w₀ y =
          ∑ i ∈ Finset.range k,
            if c ((c ^ (-(y + i + 1))) w₀) =
              (((c ^ (-(y + i + 1))) w₀).1 - 1, ((c ^ (-(y + i + 1))) w₀).2 - 1)
            then (1 : ℤ) else 0 := by
        intro k; induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, ← ih]
          have := cycleLift_step c w₀ (y + m)
          linarith
      have hL := htel c.support.card
      -- `i ↦ (c ^ (-(y + i + 1))) w₀` is a bijection `Finset.range c.support.card ≃ c.support`
      have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have hord : orderOf c = c.support.card := hcyc.orderOf
      have hmul_zpow : ∀ (a b : ℤ) (u : ZMod N × ZMod N),
          (c ^ a) ((c ^ b) u) = (c ^ (a + b)) u := fun a b u ↦ by
        rw [← Equiv.Perm.mul_apply, ← zpow_add]
      have hpow_dvd : ∀ m : ℕ, (c ^ m) w₀ = w₀ → c.support.card ∣ m := fun m hm ↦ by
        have hpow1 : c ^ m = 1 := Equiv.ext fun u ↦ by
          by_cases hu : u ∈ c.support
          · obtain ⟨k, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hw₀)
              (Equiv.Perm.mem_support.mp hu)
            rw [Equiv.Perm.coe_one, id_eq, ← Equiv.Perm.mul_apply,
              show c ^ m * c ^ k = c ^ k * c ^ m by
                rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm],
              Equiv.Perm.mul_apply, hm]
          · have hfix : c u = u := Equiv.Perm.notMem_support.mp hu
            have hiter : ∀ t : ℕ, (c ^ t) u = u := fun t ↦ by
              induction t with
              | zero => rfl
              | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
            exact hiter m
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow1
      have hinj :
          Set.InjOn (fun i : ℕ ↦ (c ^ (-(y + i + 1))) w₀) (Finset.range c.support.card) := by
        intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        have hsame : (c ^ ((j : ℤ) - (i : ℤ))) w₀ = w₀ := by
          have h1 : (c ^ (y + j + 1)) ((c ^ (-(y + i + 1))) w₀) =
              (c ^ (y + j + 1)) ((c ^ (-(y + j + 1))) w₀) := congrArg (c ^ (y + j + 1)) hij
          rw [hmul_zpow, hmul_zpow, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq,
            show y + (j : ℤ) + 1 + -(y + (i : ℤ) + 1) = (j : ℤ) - (i : ℤ) by ring] at h1
          exact h1
        by_cases hji : i ≤ j
        · have hnat : (c ^ (j - i)) w₀ = w₀ := by
            rw [← zpow_natCast, Nat.cast_sub hji]; exact hsame
          have hd := hpow_dvd (j - i) hnat
          by_contra hne_ij
          have hlt := Nat.le_of_dvd (by omega) hd; omega
        · have hnat : (c ^ (i - j)) w₀ = w₀ := by
            rw [← zpow_natCast, Nat.cast_sub (by omega : j ≤ i)]
            have h1 : (c ^ ((i : ℤ) - (j : ℤ))) w₀ =
                (c ^ ((i : ℤ) - (j : ℤ))) ((c ^ ((j : ℤ) - (i : ℤ))) w₀) :=
              congrArg (c ^ ((i : ℤ) - (j : ℤ))) hsame.symm
            rw [hmul_zpow, show (i : ℤ) - (j : ℤ) + ((j : ℤ) - (i : ℤ)) = 0 by ring,
              zpow_zero, Equiv.Perm.coe_one, id_eq] at h1
            exact h1
          have hd := hpow_dvd (i - j) hnat
          have hlt := Nat.le_of_dvd (by omega) hd; omega
      have himg : (Finset.range c.support.card).image (fun i : ℕ ↦ (c ^ (-(y + i + 1))) w₀) =
          c.support := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact hpow_mem _ w₀ hw₀
        · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hsum_eq : (∑ i ∈ Finset.range c.support.card,
          if c ((c ^ (-(y + i + 1))) w₀) =
            (((c ^ (-(y + i + 1))) w₀).1 - 1, ((c ^ (-(y + i + 1))) w₀).2 - 1)
          then (1 : ℤ) else 0) =
          ((Finset.univ.filter fun w : ZMod N × ZMod N ↦
            c w = (w.1 - 1, w.2 - 1)).card : ℤ) := by
        have hsum_img := Finset.sum_image
          (f := fun w : ZMod N × ZMod N ↦ if c w = (w.1 - 1, w.2 - 1) then (1 : ℤ) else 0)
          (g := fun i : ℕ ↦ (c ^ (-(y + i + 1))) w₀)
          (s := Finset.range c.support.card)
          (fun i hi j hj hij ↦ hinj hi hj hij)
        rw [← hsum_img, himg, Finset.sum_boole]
        congr 2; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support,
          and_iff_right_iff_imp]
        intro h h0; exact hne w.2 (congrArg Prod.snd (h.symm.trans h0))
      rw [hsum_eq, ← (hc_div c hc).1] at hL
      push_cast at hL; linarith
    · intro y; rw [cycleLift_step]; split_ifs <;> simp
  -- Step 1: Every cycle `c` has `Nat.gcd (qa c).1 (qa c).2 = 1`
  have hc_coprime : ∀ c (hc : c ∈ M.perm.cycleFactorsFinset), Nat.gcd (qa c).1 (qa c).2 = 1 := by
    intro c hc
    obtain ⟨ha_eq, hq_eq, hq_pos⟩ := hc_div c hc
    obtain ⟨w₀, hw₀, _, hmod, hper, hst⟩ := hlift_props c hc
    set d := Nat.gcd (qa c).1 (qa c).2
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hq_pos
    by_contra hd1
    have hd_gt : 1 < d := by omega
    set a₀ := (qa c).1 / d
    set q₀ := (qa c).2 / d
    have ha0 : d * a₀ = (qa c).1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hq0 : d * q₀ = (qa c).2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hq0_pos : 0 < q₀ := by nlinarith
    let f : ℤ → ℤ := cycleLift c w₀
    let g : ℤ → ℤ := fun y ↦ f (y + (N * q₀ : ℤ)) - (N * a₀ : ℤ)
    have hne_fg : ∀ y : ℤ, f y ≠ g y := by
      intro y heq
      have hcast : (f y : ZMod N) = (f (y + (N * q₀ : ℤ)) : ZMod N) := by
        have := congrArg (Int.cast (R := ZMod N)) heq
        simpa [g] using this
      have hsame : (c ^ (-y)) w₀ = (c ^ (-(y + (N * q₀ : ℤ)))) w₀ := by
        rw [← hmod y, ← hmod (y + (N * q₀ : ℤ))]
        ext
        · exact hcast
        · simp
      have hper0 : (c ^ (N * q₀)) w₀ = w₀ := by
        have h1 : (c ^ ((N * q₀ : ℕ) : ℤ)) w₀ = w₀ := by
          have := congrArg (c ^ (y + (N * q₀ : ℤ))) hsame.symm
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
            add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq,
            show y + (N * q₀ : ℤ) + -y = ((N * q₀ : ℕ) : ℤ) by push_cast; ring] at this
          exact this.symm
        rwa [zpow_natCast] at h1
      have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have hpow_one : c ^ (N * q₀) = 1 := Equiv.ext fun u ↦ by
        by_cases hu : u ∈ c.support
        · obtain ⟨k, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hw₀)
            (Equiv.Perm.mem_support.mp hu)
          rw [Equiv.Perm.coe_one, id_eq, ← Equiv.Perm.mul_apply,
            show c ^ (N * q₀) * c ^ k = c ^ k * c ^ (N * q₀) by
              rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm],
            Equiv.Perm.mul_apply, hper0]
        · have hfix : c u = u := Equiv.Perm.notMem_support.mp hu
          have hiter : ∀ m : ℕ, (c ^ m) u = u := fun m ↦ by
            induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
          exact hiter (N * q₀)
      have hdvd : c.support.card ∣ N * q₀ := by
        rw [← hcyc.orderOf]; exact orderOf_dvd_of_pow_eq_one hpow_one
      rw [← hq_eq, ← hq0] at hdvd
      have hle := Nat.le_of_dvd (by positivity) hdvd
      have hgt : N * q₀ < N * (d * q₀) := by
        rw [show N * (d * q₀) = d * (N * q₀) by ring]
        exact lt_mul_of_one_lt_left (mul_pos hNpos hq0_pos) hd_gt
      omega
    have hst_g : ∀ y, g (y + 1) - g y = 0 ∨ g (y + 1) - g y = 1 := by
      intro y; dsimp [g]; rw [show y + 1 + (N * q₀ : ℤ) = (y + (N * q₀ : ℤ)) + 1 by omega]
      simpa [sub_sub_sub_cancel_right] using hst (y + (N * q₀ : ℤ))
    have hconst_sign : (∀ y, f y < g y) ∨ (∀ y, g y < f y) := by
      rcases lt_or_gt_of_ne (hne_fg 0) with h0 | h0
      · left; intro y; by_contra hge; push Not at hge
        obtain ⟨y₀, hy₀⟩ := discrete_ivt hst hst_g h0.le hge
        exact hne_fg y₀ hy₀
      · right; intro y; by_contra hge; push Not at hge
        obtain ⟨y₀, hy₀⟩ := discrete_ivt hst hst_g hge h0.le
        exact hne_fg y₀ hy₀
    have htel_sum : ∑ i ∈ Finset.range d, (g (i * (N * q₀ : ℤ)) - f (i * (N * q₀ : ℤ))) = 0 := by
      have hstep_t : ∀ i : ℕ, g (i * (N * q₀ : ℤ)) - f (i * (N * q₀ : ℤ)) =
          (f ((i + 1 : ℕ) * (N * q₀ : ℤ)) - f (i * (N * q₀ : ℤ))) - (N * a₀ : ℤ) := by
        intro i; dsimp [g]; ring_nf
      rw [Finset.sum_congr rfl (fun i _ ↦ hstep_t i), Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun i : ℕ ↦ f ((i : ℤ) * (N * q₀ : ℤ))),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_zero, zero_mul]
      have hper0 := hper 0
      rw [zero_add, ← hq_eq, ← hq0, ← ha0] at hper0
      have heq1 : (d : ℤ) * ((N : ℤ) * (q₀ : ℤ)) = ((N * (d * q₀) : ℕ) : ℤ) := by push_cast; ring
      have heq2 : (d : ℤ) * ((N : ℤ) * (a₀ : ℤ)) = ((N * (d * a₀) : ℕ) : ℤ) := by push_cast; ring
      dsimp only [f]
      rw [heq1, heq2, hper0]; push_cast; ring
    rcases hconst_sign with hlt | hgt
    · have hpos : 0 < ∑ i ∈ Finset.range d, (g (i * (N * q₀ : ℤ)) - f (i * (N * q₀ : ℤ))) :=
        Finset.sum_pos (fun i _ ↦ by linarith [hlt (i * (N * q₀ : ℤ))])
          (Finset.nonempty_range_iff.mpr hd_pos.ne')
      omega
    · have hneg : ∑ i ∈ Finset.range d, (g (i * (N * q₀ : ℤ)) - f (i * (N * q₀ : ℤ))) < 0 :=
        Finset.sum_neg (fun i _ ↦ by linarith [hgt (i * (N * q₀ : ℤ))])
          (Finset.nonempty_range_iff.mpr hd_pos.ne')
      omega
  -- Step 2: Any two cycles `c₁, c₂` have the exact same `(a, q)`
  have hc_same : ∀ c₁ (hc₁ : c₁ ∈ M.perm.cycleFactorsFinset),
      ∀ c₂ (hc₂ : c₂ ∈ M.perm.cycleFactorsFinset), qa c₁ = qa c₂ := by
    intro c₁ hc₁ c₂ hc₂
    by_cases h12 : c₁ = c₂
    · rw [h12]
    · obtain ⟨_, hq₁_eq, hq₁_pos⟩ := hc_div c₁ hc₁
      obtain ⟨_, hq₂_eq, hq₂_pos⟩ := hc_div c₂ hc₂
      obtain ⟨w₁, hw₁, _, hmod₁, hper₁, hst₁⟩ := hlift_props c₁ hc₁
      obtain ⟨w₂, hw₂, _, hmod₂, hper₂, hst₂⟩ := hlift_props c₂ hc₂
      have hdisj : Disjoint c₁.support c₂.support :=
        Equiv.Perm.disjoint_iff_disjoint_support.mp
          (M.perm.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ h12)
      have hne12 : ∀ y : ℤ, cycleLift c₁ w₁ y ≠ cycleLift c₂ w₂ y := by
        intro y heq
        have hsame : (c₁ ^ (-y)) w₁ = (c₂ ^ (-y)) w₂ := by
          rw [← hmod₁ y, ← hmod₂ y, heq]
        have hm1 : (c₁ ^ (-y)) w₁ ∈ c₁.support := by
          rw [Equiv.Perm.mem_support] at hw₁ ⊢
          intro h0; apply hw₁
          have h1 := congrArg (c₁ ^ y) h0
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
            show c₁ ^ y * c₁ = c₁ * c₁ ^ y from (Commute.zpow_self c₁ y).eq,
            ← Equiv.Perm.mul_apply, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
            Equiv.Perm.coe_one, id_eq] at h1
          exact h1
        have hm2 : (c₂ ^ (-y)) w₂ ∈ c₂.support := by
          rw [Equiv.Perm.mem_support] at hw₂ ⊢
          intro h0; apply hw₂
          have h1 := congrArg (c₂ ^ y) h0
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
            show c₂ ^ y * c₂ = c₂ * c₂ ^ y from (Commute.zpow_self c₂ y).eq,
            ← Equiv.Perm.mul_apply, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
            Equiv.Perm.coe_one, id_eq] at h1
          exact h1
        rw [← hsame] at hm2
        exact Finset.disjoint_left.mp hdisj hm1 hm2
      -- Period iterate helper
      have hper_mul : ∀ (f : ℤ → ℤ) (L A : ℤ), (∀ y, f (y + L) = f y + A) →
          ∀ k : ℤ, f (k * L) = f 0 + k * A := by
        intro f L A hp k
        refine Int.induction_on k (by simp) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
        · rw [show ((n : ℤ) + 1) * L = (n : ℤ) * L + L by ring, hp, ih]; ring
        · have := hp ((-(n : ℤ) - 1) * L)
          rw [show (-(n : ℤ) - 1) * L + L = -(n : ℤ) * L by ring, ih] at this; linarith
      have hslope : ((qa c₁).1 : ℤ) * ((qa c₂).2 : ℤ) = ((qa c₂).1 : ℤ) * ((qa c₁).2 : ℤ) := by
        by_contra hdiff
        set D : ℤ :=
          (N : ℤ) * (((qa c₁).1 : ℤ) * ((qa c₂).2 : ℤ) - ((qa c₂).1 : ℤ) * ((qa c₁).2 : ℤ))
        have hDne : D ≠ 0 := mul_ne_zero (by omega) (sub_ne_zero.mpr hdiff)
        have hval : ∀ k : ℤ,
            cycleLift c₁ w₁ (k * (N * (qa c₁).2 * (qa c₂).2 : ℤ)) -
            cycleLift c₂ w₂ (k * (N * (qa c₁).2 * (qa c₂).2 : ℤ)) =
            (cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0) + k * D := by
          intro k
          have h1 := hper_mul (cycleLift c₁ w₁) (c₁.support.card : ℤ) (N * (qa c₁).1 : ℤ) hper₁
            (k * ((qa c₂).2 : ℤ))
          have h2 := hper_mul (cycleLift c₂ w₂) (c₂.support.card : ℤ) (N * (qa c₂).1 : ℤ) hper₂
            (k * ((qa c₁).2 : ℤ))
          rw [← hq₁_eq] at h1; rw [← hq₂_eq] at h2
          push_cast at h1 h2
          have e1 : k * ((qa c₂).2 : ℤ) * ((N : ℤ) * ((qa c₁).2 : ℤ)) =
              k * ((N : ℤ) * ((qa c₁).2 : ℤ) * ((qa c₂).2 : ℤ)) := by ring
          have e2 : k * ((qa c₁).2 : ℤ) * ((N : ℤ) * ((qa c₂).2 : ℤ)) =
              k * ((N : ℤ) * ((qa c₁).2 : ℤ) * ((qa c₂).2 : ℤ)) := by ring
          rw [e1] at h1; rw [e2] at h2
          dsimp [D]; linarith
        set B := |cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0| + 1
        have hsignD : D.sign * D = |D| := by
          rw [Int.sign_mul_self, Int.natCast_natAbs]
        have h1abs : 1 ≤ |D| := Int.one_le_abs hDne
        have hpos_val : 0 ≤ (cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0) + (B * D.sign) * D := by
          have : (B * D.sign) * D = B * |D| := by rw [mul_assoc, hsignD]
          rw [this]
          nlinarith [le_abs_self (cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0),
            neg_abs_le (cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0)]
        have hneg_val : (cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0) + (-(B * D.sign)) * D ≤ 0 := by
          have : (-(B * D.sign)) * D = -(B * |D|) := by rw [neg_mul, mul_assoc, hsignD]
          rw [this]
          nlinarith [le_abs_self (cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0),
            neg_abs_le (cycleLift c₁ w₁ 0 - cycleLift c₂ w₂ 0)]
        have hy1 := hval (-(B * D.sign))
        have hy2 := hval (B * D.sign)
        obtain ⟨y₀, hy₀⟩ := discrete_ivt hst₁ hst₂
          (y₁ := -(B * D.sign) * (N * (qa c₁).2 * (qa c₂).2 : ℤ))
          (y₂ := (B * D.sign) * (N * (qa c₁).2 * (qa c₂).2 : ℤ))
          (by linarith) (by linarith)
        exact hne12 y₀ hy₀
      have hslopeN : (qa c₁).1 * (qa c₂).2 = (qa c₂).1 * (qa c₁).2 := by exact_mod_cast hslope
      have hg1 := hc_coprime c₁ hc₁
      have hg2 := hc_coprime c₂ hc₂
      have hq1_dvd : (qa c₁).2 ∣ (qa c₂).2 :=
        (Nat.Coprime.symm hg1).dvd_of_dvd_mul_left ⟨(qa c₂).1, by linarith⟩
      have hq2_dvd : (qa c₂).2 ∣ (qa c₁).2 :=
        (Nat.Coprime.symm hg2).dvd_of_dvd_mul_left ⟨(qa c₁).1, by linarith⟩
      have hq_eq' : (qa c₁).2 = (qa c₂).2 := Nat.dvd_antisymm hq1_dvd hq2_dvd
      have ha_eq' : (qa c₁).1 = (qa c₂).1 :=
        Nat.eq_of_mul_eq_mul_right hq₂_pos (by rw [hq_eq'] at hslopeN; exact hslopeN)
      exact Prod.ext ha_eq' hq_eq'
  -- Step 3: Sum over all cycle factors
  have hsum_q : ∑ c ∈ M.perm.cycleFactorsFinset, (qa c).2 =
      (typeICount M + typeIICount M) / N := by
    apply Nat.eq_of_mul_eq_mul_left hNpos
    rw [Finset.mul_sum]
    have h1 : ∑ c ∈ M.perm.cycleFactorsFinset, N * (qa c).2 =
        ∑ c ∈ M.perm.cycleFactorsFinset, c.support.card :=
      Finset.sum_congr rfl fun c hc ↦ (hc_div c hc).2.1
    have hsum_supp : ∑ c ∈ M.perm.cycleFactorsFinset, c.support.card = M.perm.support.card := by
      rw [← Equiv.Perm.sum_cycleType M.perm, Equiv.Perm.cycleType_def]; rfl
    rw [h1, hsum_supp]
    have hsupp : typeICount M + typeIICount M = M.perm.support.card := by
      unfold typeICount typeIICount
      have hd : Disjoint
          (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1))
          (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne w.1 (congrArg Prod.fst (h2.symm.trans h1))
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mem_support]
      constructor
      · rintro (h | h) <;> intro h0 <;> exact hne w.2 (congrArg Prod.snd (h.symm.trans h0))
      · intro h; rcases M.isValid w with h0 | h1 | h2
        · exact absurd h0 h
        · exact Or.inl h1
        · exact Or.inr h2
    rw [← hsupp, Nat.mul_div_cancel' (dvd_typeIICount_and_add hN M).2]
  have hsum_a : ∑ c ∈ M.perm.cycleFactorsFinset, (qa c).1 = typeIICount M / N := by
    apply Nat.eq_of_mul_eq_mul_left hNpos
    rw [Finset.mul_sum]
    have h1 : ∑ c ∈ M.perm.cycleFactorsFinset, N * (qa c).1 =
        ∑ c ∈ M.perm.cycleFactorsFinset,
          (c.support.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)).card := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [(hc_div c hc).1]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support]
      constructor
      · intro h
        have hw : c w ≠ w := fun h0 ↦ hne w.2 (congrArg Prod.snd (h.symm.trans h0))
        exact ⟨hw, by rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 w
          (Equiv.Perm.mem_support.mpr hw)]; exact h⟩
      · rintro ⟨hw, h⟩
        rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 w (Equiv.Perm.mem_support.mpr hw)]
        exact h
    rw [h1, ← Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ h12 ↦
      Finset.disjoint_filter_filter
        (Equiv.Perm.disjoint_iff_disjoint_support.mp
          (M.perm.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ h12)))]
    rw [Nat.mul_div_cancel' (dvd_typeIICount_and_add hN M).1]
    unfold typeIICount; congr 1; ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, h⟩; exact h
    · intro h
      have hw : w ∈ M.perm.support := Equiv.Perm.mem_support.mpr fun h0 ↦
        hne w.2 (congrArg Prod.snd (h.symm.trans h0))
      have hex : ∃ c ∈ M.perm.cycleFactorsFinset, w ∈ c.support := by
        by_contra hnone; push Not at hnone
        have hfix : M.perm w = w := by
          rw [← Equiv.Perm.cycleFactorsFinset_noncommProd M.perm
            (fun c₁ hc₁ c₂ hc₂ h12 ↦
              (M.perm.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ h12).commute)]
          refine Finset.noncommProd_induction
            (p := fun σ : Equiv.Perm (ZMod N × ZMod N) ↦ σ w = w)
            _ _ _ (fun σ₁ σ₂ h₁ h₂ ↦ by rw [Equiv.Perm.mul_apply, h₂, h₁]) rfl fun c hc ↦
              Equiv.Perm.notMem_support.mp (hnone c hc)
        exact Equiv.Perm.mem_support.mp hw hfix
      obtain ⟨c, hc, hwc⟩ := hex
      exact ⟨c, hc, hwc, h⟩
  by_cases hempty : M.perm.cycleFactorsFinset = ∅
  · rw [hempty] at hsum_a hsum_q ⊢
    simp only [Finset.sum_empty] at hsum_a hsum_q
    rw [← hsum_a, ← hsum_q]; simp
  · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have ha_eq : typeIICount M / N = M.perm.cycleFactorsFinset.card * (qa c₀).1 := by
      rw [← hsum_a, Finset.sum_congr rfl fun c hc ↦ congrArg Prod.fst (hc_same c hc c₀ hc₀),
        Finset.sum_const, smul_eq_mul]
    have hq_eq :
        (typeICount M + typeIICount M) / N = M.perm.cycleFactorsFinset.card * (qa c₀).2 := by
      rw [← hsum_q, Finset.sum_congr rfl fun c hc ↦ congrArg Prod.snd (hc_same c hc c₀ hc₀),
        Finset.sum_const, smul_eq_mul]
    rw [ha_eq, hq_eq, Nat.gcd_mul_left, hc_coprime c₀ hc₀, mul_one]

/-- Exact topological sign formula for every toroidal dimer covering (`N ≥ 2`):
`sign(M) = (-1)^{c₁ + c₂ + gcd(c₂ / N, (c₁ + c₂) / N)}`. -/
theorem torusDimerCovering_sign_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) (M : TorusDimerCovering N) :
    Equiv.Perm.sign M.perm =
      (-1 : ℤˣ) ^ (typeICount M + typeIICount M +
        Nat.gcd (typeIICount M / N) ((typeICount M + typeIICount M) / N)) := by
  have hne := zmod_sub_one_ne_self hN
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def,
    Multiset.card_map, ← Finset.card_def, cycle_count_eq_gcd hN M]
  congr 2
  unfold typeICount typeIICount
  have hd : Disjoint
      (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1))
      (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne w.1 (congrArg Prod.fst (h2.symm.trans h1))
  rw [← Finset.card_union_of_disjoint hd]
  congr 1; ext w
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.mem_support]
  constructor
  · intro h; rcases M.isValid w with h0 | h1 | h2
    · exact absurd h0 h
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h | h) <;> intro h0 <;> exact hne w.2 (congrArg Prod.snd (h.symm.trans h0))

/-! #### Twisted Kasteleyn Matrix, 2D DFT Diagonalization, and Exact 4-Determinant Identity -/

/-- Uniformly twisted block-circulant Kasteleyn matrix on `ZMod N × ZMod N` with spectral
parameters `(ζ₁, ζ₂)` and magnetic field weights `(u, v)`. -/
noncomputable def torusKasteleynMatrix (N : ℕ) (ζ₁ ζ₂ : ℂ) (u v : ℝ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
  fun w b ↦
    if b = w then 1
    else if b = (w.1, w.2 - 1) then (Real.exp u : ℂ) * ζ₂
    else if b = (w.1 - 1, w.2 - 1) then (Real.exp v : ℂ) * ζ₁ * ζ₂
    else 0

@[simp]
theorem torusKasteleynMatrix_apply (N : ℕ) (ζ₁ ζ₂ : ℂ) (u v : ℝ)
    (w b : ZMod N × ZMod N) :
    torusKasteleynMatrix N ζ₁ ζ₂ u v w b =
      if b = w then 1
      else if b = (w.1, w.2 - 1) then (Real.exp u : ℂ) * ζ₂
      else if b = (w.1 - 1, w.2 - 1) then (Real.exp v : ℂ) * ζ₁ * ζ₂
      else 0 :=
  by rfl

/-- Spin-structure twist factor `1` (`false`, periodic) or `exp(iπ / N)` (`true`, antiperiodic). -/
noncomputable def torusTwist (N : ℕ) (b : Bool) : ℂ :=
  if b then Complex.exp (Real.pi * Complex.I / (N : ℂ)) else 1

theorem torusTwist_def (N : ℕ) (b : Bool) :
    torusTwist N b = if b then Complex.exp (Real.pi * Complex.I / (N : ℂ)) else 1 :=
  by rfl

/-- Twisted Kasteleyn determinant `D_N(b₁, b₂, u, v)` for spin structure
`(b₁, b₂) ∈ Bool × Bool`. -/
noncomputable def torusKasteleynDet (N : ℕ) [NeZero N] (b₁ b₂ : Bool) (u v : ℝ) : ℂ :=
  (torusKasteleynMatrix N (torusTwist N b₁) (torusTwist N b₂) u v).det

theorem torusKasteleynDet_def (N : ℕ) [NeZero N] (b₁ b₂ : Bool) (u v : ℝ) :
    torusKasteleynDet N b₁ b₂ u v =
      (torusKasteleynMatrix N (torusTwist N b₁) (torusTwist N b₂) u v).det :=
  by rfl

theorem torusTwist_pow {N : ℕ} [NeZero N] (b : Bool) :
    (torusTwist N b) ^ N = if b then -1 else 1 := by
  cases b
  · simp [torusTwist]
  · simp only [torusTwist, ite_true, ← Complex.exp_nat_mul]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [mul_div_cancel₀ _ hN, Complex.exp_pi_mul_I]

/-- **2D Discrete Fourier Transform diagonalization** of `torusKasteleynMatrix` (`N ≥ 2`):
`det K_N(ζ₁, ζ₂, u, v) = ∏_{j, k ∈ ZMod N} (1 + e^u ζ₂ ω^k + e^v ζ₁ ζ₂ ω^j)`. -/
theorem det_torusKasteleynMatrix_eq_prod {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (ζ₁ ζ₂ : ℂ) (u v : ℝ) :
    (torusKasteleynMatrix N ζ₁ ζ₂ u v).det =
      ∏ p : ZMod N × ZMod N,
        (1 + (Real.exp u : ℂ) * ζ₂ * Complex.exp (2 * Real.pi * Complex.I * (p.2.val : ℂ) / N) +
          (Real.exp v : ℂ) * ζ₁ * ζ₂ *
            Complex.exp (2 * Real.pi * Complex.I * (p.1.val : ℂ) / N)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hne := zmod_sub_one_ne_self hN
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hω_prim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hω_pow_N : ω ^ N = 1 := hω_prim.pow_eq_one
  have hω_zmod : ∀ x : ZMod N,
      ω ^ x.val = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / N) := by
    intro x; dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hω_add : ∀ x y : ZMod N, ω ^ (x + y).val = ω ^ x.val * ω ^ y.val := by
    intro x y
    rw [← pow_add, ZMod.val_add]
    have hmod := Nat.div_add_mod (x.val + y.val) N
    calc ω ^ ((x.val + y.val) % N)
        = (ω ^ N) ^ ((x.val + y.val) / N) * ω ^ ((x.val + y.val) % N) := by
          rw [hω_pow_N, one_pow, one_mul]
      _ = ω ^ (N * ((x.val + y.val) / N) + (x.val + y.val) % N) := by rw [← pow_mul, ← pow_add]
      _ = ω ^ (x.val + y.val) := by rw [hmod]
  have hω_mul : ∀ x y : ZMod N, ω ^ (x * y).val = (ω ^ x.val) ^ y.val := by
    intro x y
    rw [← pow_mul, ZMod.val_mul]
    have hmod := Nat.div_add_mod (x.val * y.val) N
    calc ω ^ ((x.val * y.val) % N)
        = (ω ^ N) ^ ((x.val * y.val) / N) * ω ^ ((x.val * y.val) % N) := by
          rw [hω_pow_N, one_pow, one_mul]
      _ = ω ^ (N * ((x.val * y.val) / N) + (x.val * y.val) % N) := by rw [← pow_mul, ← pow_add]
      _ = ω ^ (x.val * y.val) := by rw [hmod]
  let U : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
    fun w p ↦ ω ^ (w.1 * p.1 + w.2 * p.2).val
  let V : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
    fun p w ↦ ω ^ (-(w.1 * p.1 + w.2 * p.2)).val
  let lam : ZMod N × ZMod N → ℂ := fun p ↦
    1 + (Real.exp u : ℂ) * ζ₂ * ω ^ (-p.2).val +
      (Real.exp v : ℂ) * ζ₁ * ζ₂ * ω ^ (-p.1 - p.2).val
  -- Step 1: `K * U = U * diagonal lam`
  have hKU : torusKasteleynMatrix N ζ₁ ζ₂ u v * U = U * Matrix.diagonal lam := by
    ext w p
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hsum : ∑ b : ZMod N × ZMod N, torusKasteleynMatrix N ζ₁ ζ₂ u v w b * U b p =
        1 * U w p + (Real.exp u : ℂ) * ζ₂ * U (w.1, w.2 - 1) p +
          (Real.exp v : ℂ) * ζ₁ * ζ₂ * U (w.1 - 1, w.2 - 1) p := by
      have hsub : ∀ b : ZMod N × ZMod N,
          b ∉ ({w, (w.1, w.2 - 1), (w.1 - 1, w.2 - 1)} : Finset _) →
          torusKasteleynMatrix N ζ₁ ζ₂ u v w b * U b p = 0 := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [torusKasteleynMatrix, hb.1, hb.2.1, hb.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun b _ hb ↦ hsub b hb)]
      have h12 : w ≠ (w.1, w.2 - 1) := fun h ↦ hne w.2 (congrArg Prod.snd h).symm
      have h13 : w ≠ (w.1 - 1, w.2 - 1) := fun h ↦ hne w.2 (congrArg Prod.snd h).symm
      have h23 : (w.1, w.2 - 1) ≠ (w.1 - 1, w.2 - 1) :=
        fun h ↦ hne w.1 (congrArg Prod.fst h).symm
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp [torusKasteleynMatrix, h12.symm, h13.symm, h23.symm]; ring
    rw [hsum]
    have hU1 : U (w.1, w.2 - 1) p = U w p * ω ^ (-p.2).val := by
      dsimp [U]; rw [← hω_add]; congr 2; ring
    have hU2 : U (w.1 - 1, w.2 - 1) p = U w p * ω ^ (-p.1 - p.2).val := by
      dsimp [U]; rw [← hω_add]; congr 2; ring
    rw [hU1, hU2]; dsimp [lam]; ring
  -- Step 2: `V * U = (N^2 : ℂ) • 1`, so `U.det ≠ 0`
  have h1d : ∀ a : ZMod N, ∑ x : ZMod N, ω ^ (x * a).val = if a = 0 then (N : ℂ) else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp [ZMod.card]
    · rw [ite_eq_right ha]
      have hne1 : ω ^ a.val ≠ 1 := by
        intro h1
        have hdvd := hω_prim.dvd_of_pow_eq_one a.val h1
        have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦
          ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
        exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt (ZMod.val_lt a))
      let eN : ZMod N ≃ Fin N :=
        { toFun := fun x ↦ ⟨x.val, x.val_lt⟩
          invFun := fun k ↦ (k.val : ZMod N)
          left_inv := fun x ↦ ZMod.natCast_zmod_val x
          right_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
      have hsum_eq : ∑ x : ZMod N, ω ^ (x * a).val = ∑ k ∈ Finset.range N, (ω ^ a.val) ^ k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (ω ^ a.val) ^ k)]
        refine Fintype.sum_equiv eN _ _ fun x ↦ ?_
        rw [mul_comm, hω_mul]; rfl
      rw [hsum_eq, geom_sum_eq hne1, ← pow_mul, mul_comm a.val N, pow_mul, hω_pow_N, one_pow,
        sub_self, zero_div]
  have hVU : V * U = ((N : ℂ) ^ 2) • (1 : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ) := by
    ext p q
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hfact : ∑ w : ZMod N × ZMod N, V p w * U w q =
        (∑ x : ZMod N, ω ^ (x * (q.1 - p.1)).val) *
        (∑ y : ZMod N, ω ^ (y * (q.2 - p.2)).val) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [V, U]; rw [← hω_add, ← hω_add]; congr 2; ring
    rw [hfact, h1d, h1d]
    by_cases hpq : p = q
    · subst hpq; simp [sq]
    · rw [ite_eq_right hpq, mul_zero]
      by_cases h1 : q.1 - p.1 = 0
      · have h2 : q.2 - p.2 ≠ 0 := fun h2 ↦ hpq (Prod.ext (sub_eq_zero.mp h1).symm
          (sub_eq_zero.mp h2).symm)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hUdet : U.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hVU
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    exact pow_ne_zero _ (pow_ne_zero 2 hNc) hdet.symm
  have hdet_eq : (torusKasteleynMatrix N ζ₁ ζ₂ u v).det = ∏ p : ZMod N × ZMod N, lam p := by
    have h := congrArg Matrix.det hKU
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
    exact mul_right_cancel₀ hUdet (by linear_combination h)
  rw [hdet_eq]
  -- Reindex `p ↦ (-p.1 + p.2, -p.2)`
  let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    { toFun := fun p ↦ (-p.1 + p.2, -p.2)
      invFun := fun q ↦ (-q.1 - q.2, -q.2)
      left_inv := fun p ↦ by ext <;> ring
      right_inv := fun q ↦ by ext <;> ring }
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp [lam, e]
  rw [neg_neg, show -(-p.1 + p.2) - -p.2 = p.1 by ring, hω_zmod, hω_zmod]

end PaperLib.Combinatorics.LozengeTiling
