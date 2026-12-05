/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.DiscreteHeightGluing
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.ToroidalEntropyAsymptotics
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalMaximizer

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Local Patch Entropy Upper Bounds for Planar Lozenge Tilings

Develops the toroidal-to-planar local patch entropy upper bound strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Slope involution and boundary-slope counting**: `swapSlope` symmetry of
   `lozengeSurfaceTension`, elementary binomial counting bound `card_finset_card_le_div_pow`, and
   exponential upper bound for discrete heights on a lattice box near any boundary slope
   `p ∈ closedSlopeTriangle \ liquidSlopeTriangle`.
2. **Toroidal height unwrapping and box-to-torus wrapping**: exact global discrete height
   unwrapping `torusUnwrapHeight` of `TorusDimerCovering N`, converse quasi-periodic covering
   construction `torusCoveringOfQuasiPeriodic`, and quasi-periodic McShane extension
   `exists_quasiPeriodic_extension`.
3. **Unified local box upper bound**: `eventually_card_boxHeights_near_affine_le`, bounding the
   number of discrete height functions on `latticeBox a b L` staying within `δ L` of any affine
   plane of slope `p ∈ closedSlopeTriangle` uniformly in `(a, b : ℤ)` and `c : ℝ`.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set Topology

/-! ### 1. Slope Involution and Boundary-Slope Binomial Bound -/

/-- Involutive slope symmetry `(s, t) ↦ (1 - (s + t), t)` swapping type-I and type-III
lozenge fractions while preserving `lozengeSurfaceTension`. -/
def swapSlope (p : ℝ × ℝ) : ℝ × ℝ := (1 - (p.1 + p.2), p.2)

@[simp, grind =] theorem swapSlope_fst (p : ℝ × ℝ) : (swapSlope p).1 = 1 - (p.1 + p.2) := by rfl

@[simp, grind =] theorem swapSlope_snd (p : ℝ × ℝ) : (swapSlope p).2 = p.2 := by rfl

@[simp, grind =] theorem swapSlope_involutive (p : ℝ × ℝ) : swapSlope (swapSlope p) = p := by
  ext <;> simp [swapSlope]; ring

theorem swapSlope_mem_closedSlopeTriangle {p : ℝ × ℝ} :
    swapSlope p ∈ closedSlopeTriangle ↔ p ∈ closedSlopeTriangle := by
  simp only [mem_closedSlopeTriangle, swapSlope_fst, swapSlope_snd]
  constructor <;> intro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem swapSlope_mem_liquidSlopeTriangle {p : ℝ × ℝ} :
    swapSlope p ∈ liquidSlopeTriangle ↔ p ∈ liquidSlopeTriangle := by
  simp only [mem_liquidSlopeTriangle, swapSlope_fst, swapSlope_snd]
  constructor <;> intro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `lozengeSurfaceTension` is invariant under `swapSlope`. -/
@[simp, grind =] theorem lozengeSurfaceTension_swapSlope (p : ℝ × ℝ) :
    lozengeSurfaceTension (swapSlope p) = lozengeSurfaceTension p := by
  by_cases hp : p ∈ closedSlopeTriangle
  · rw [lozengeSurfaceTension_of_mem (swapSlope_mem_closedSlopeTriangle.mpr hp),
      lozengeSurfaceTension_of_mem hp]; simp only [swapSlope_fst, swapSlope_snd]; congr 1
    rw [show Real.pi * (1 - (1 - (p.1 + p.2))) = Real.pi * (p.1 + p.2) by ring,
      show Real.pi * (1 - (p.1 + p.2) + p.2) = Real.pi * (1 - p.1) by ring]; ring
  · rw [lozengeSurfaceTension_of_notMem (mt swapSlope_mem_closedSlopeTriangle.mp hp),
      lozengeSurfaceTension_of_notMem hp]

/-- Lattice coordinate box `Icc a (a + L) ×ˢ Icc b (b + L)` as a `Finset (ℤ × ℤ)`. -/
def latticeBox (a b : ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc a (a + (L : ℤ)) ×ˢ Finset.Icc b (b + (L : ℤ))

@[simp, grind =] theorem mem_latticeBox {a b : ℤ} {L : ℕ} {u : ℤ × ℤ} :
    u ∈ latticeBox a b L ↔ a ≤ u.1 ∧ u.1 ≤ a + (L : ℤ) ∧ b ≤ u.2 ∧ u.2 ≤ b + (L : ℤ) := by
  simp [latticeBox, Finset.mem_product, Finset.mem_Icc, and_assoc]

theorem coe_latticeBox (a b : ℤ) (L : ℕ) :
    (latticeBox a b L : Set (ℤ × ℤ)) = Icc a (a + (L : ℤ)) ×ˢ Icc b (b + (L : ℤ)) := by
  ext u; simp only [Finset.mem_coe, mem_latticeBox, Set.mem_prod, Set.mem_Icc, and_assoc]

/-- Elementary Chernoff/binomial upper bound on the number of subsets of `Fin L` of size `≤ m`:
for any `0 < x ≤ 1`, `|{A : Finset (Fin L) | A.card ≤ m}| ≤ (1 + x) ^ L / x ^ m`. -/
theorem card_finset_card_le_div_pow (L m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (((Finset.univ.filter fun A : Finset (Fin L) ↦ A.card ≤ m).card : ℝ)) ≤
      (1 + x) ^ L / x ^ m := by
  rw [le_div_iff₀ (pow_pos hx0 m)]
  have hpow : ∑ A : Finset (Fin L), x ^ A.card = (1 + x) ^ L := by
    have hprod := Fintype.prod_add (fun _ : Fin L ↦ x) (fun _ : Fin L ↦ (1 : ℝ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    rw [add_comm (1 : ℝ) x, hprod]; exact Finset.sum_congr rfl fun A _ ↦ by simp [one_pow]
  calc (((Finset.univ.filter fun A : Finset (Fin L) ↦ A.card ≤ m).card : ℝ)) * x ^ m
      = ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin L) ↦ A.card ≤ m), x ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin L) ↦ A.card ≤ m), x ^ A.card :=
        Finset.sum_le_sum fun A hA ↦ pow_le_pow_of_le_one hx0.le hx1 (Finset.mem_filter.mp hA).2
    _ ≤ ∑ A : Finset (Fin L), x ^ A.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
    _ = (1 + x) ^ L := hpow

private lemma card_monotone_steps_le (L m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Nat.card {f : Fin (L + 1) → ℤ // f 0 = 0 ∧
      (∀ i : Fin L, f i.succ - f i.castSucc = 0 ∨ f i.succ - f i.castSucc = 1) ∧
      f (Fin.last L) ≤ (m : ℤ)} ≤
    Nat.ceil ((1 + x) ^ L / x ^ m) := by
  classical
  let S := Finset.univ.filter fun A : Finset (Fin L) ↦ A.card ≤ m
  let Φ : {f : Fin (L + 1) → ℤ // f 0 = 0 ∧
      (∀ i : Fin L, f i.succ - f i.castSucc = 0 ∨ f i.succ - f i.castSucc = 1) ∧
      f (Fin.last L) ≤ (m : ℤ)} → {A : Finset (Fin L) // A ∈ S} := fun ⟨f, hf0, hst, hlast⟩ ↦
    ⟨Finset.univ.filter fun i : Fin L ↦ f i.succ - f i.castSucc = 1, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have htel : ∀ k : ℕ, (hk : k ≤ L) →
          f ⟨k, Nat.lt_succ_of_le hk⟩ =
            ∑ i ∈ (Finset.univ.filter fun i : Fin L ↦ i.1 < k),
              (f i.succ - f i.castSucc) := fun k ↦ by
        induction k with
        | zero => intro _; simpa using hf0
        | succ k ih =>
          intro hk; let j : Fin L := ⟨k, hk⟩
          have hsplit : (Finset.univ.filter fun i : Fin L ↦ i.1 < k + 1) =
              insert j (Finset.univ.filter fun i : Fin L ↦ i.1 < k) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, j]; omega
          rw [hsplit, Finset.sum_insert (by simp [j]), ← ih (Nat.le_of_succ_le hk)]
          change f j.succ = (f j.succ - f j.castSucc) + f j.castSucc; ring
      have hL := htel L le_rfl
      rw [show (Finset.univ.filter fun i : Fin L ↦ i.1 < L) = Finset.univ by ext i; simp] at hL
      have hsum : ∑ i : Fin L, (f i.succ - f i.castSucc) =
          ((Finset.univ.filter fun i : Fin L ↦ f i.succ - f i.castSucc = 1).card : ℤ) := by
        rw [Finset.sum_congr rfl fun i _ ↦ (show f i.succ - f i.castSucc =
          if f i.succ - f i.castSucc = 1 then 1 else 0 by
            rcases hst i with h | h <;> rw [h] <;> decide), Finset.sum_boole]
      exact_mod_cast (show ((Finset.univ.filter fun i : Fin L ↦
        f i.succ - f i.castSucc = 1).card : ℤ) ≤ (m : ℤ) by rw [← hsum, ← hL]; exact hlast)⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨f₁, hf₁0, hst₁, _⟩ ⟨f₂, hf₂0, hst₂, _⟩ hEq
    have hset := congrArg Subtype.val hEq
    refine Subtype.ext (funext fun ⟨k, hk⟩ ↦ ?_)
    induction k with
    | zero => exact hf₁0.trans hf₂0.symm
    | succ k ih =>
      have hkL : k < L := Nat.lt_of_succ_lt_succ hk; let j : Fin L := ⟨k, hkL⟩
      have hmem : (f₁ j.succ - f₁ j.castSucc = 1) ↔ (f₂ j.succ - f₂ j.castSucc = 1) := by
        simpa [Φ] using Finset.ext_iff.mp hset j
      have hprev : f₁ j.castSucc = f₂ j.castSucc := ih (Nat.lt_succ_of_lt hkL)
      change f₁ j.succ = f₂ j.succ
      rcases hst₁ j with h1 | h1 <;> rcases hst₂ j with h2 | h2 <;> omega
  have hS_le : S.card ≤ Nat.ceil ((1 + x) ^ L / x ^ m) := by
    exact_mod_cast (card_finset_card_le_div_pow L m hx0 hx1).trans (Nat.le_ceil _)
  exact ((Nat.card_le_card_of_injective Φ hΦ_inj).trans_eq
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])).trans hS_le

/-! ### 2. Toroidal Height Unwrapping and Quasi-Periodic Covering Construction -/
private lemma zmod_sub_one_ne_self_of_two_le' {N : ℕ} (hN : 2 ≤ N) (x : ZMod N) :
    x - 1 ≠ x := by
  intro h; have h1 : (1 : ZMod N) = 0 := by linear_combination -h
  exact absurd (Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)))
    (by omega)

private def torusHStep {N : ℕ} (M : TorusDimerCovering N) (u : ℤ × ℤ) : ℤ :=
  let w : ZMod N × ZMod N := ((u.1 : ZMod N), (u.2 : ZMod N))
  if M.perm w = w then 0 else 1

private def torusVStep {N : ℕ} (M : TorusDimerCovering N) (u : ℤ × ℤ) : ℤ :=
  let w : ZMod N × ZMod N := ((u.1 : ZMod N), ((u.2 + 1 : ℤ) : ZMod N))
  if M.perm w = (w.1 - 1, w.2 - 1) then -1 else 0

private lemma torusStep_zero_curl {N : ℕ} (hN : 2 ≤ N) (M : TorusDimerCovering N)
    (u : ℤ × ℤ) :
    torusHStep M u + torusVStep M (u.1 + 1, u.2) =
      torusVStep M u + torusHStep M (u.1, u.2 + 1) ∧
    (torusHStep M u + torusVStep M (u.1 + 1, u.2) = 0 ∨
      torusHStep M u + torusVStep M (u.1 + 1, u.2) = 1) := by
  have hne := zmod_sub_one_ne_self_of_two_le' hN
  set b : ZMod N × ZMod N := ((u.1 : ZMod N), (u.2 : ZMod N))
  set w0 : ZMod N × ZMod N := (b.1, b.2 + 1); set w1 : ZMod N × ZMod N := (b.1 + 1, b.2 + 1)
  rw [show torusHStep M u = if M.perm b = b then 0 else 1 from rfl,
    show torusHStep M (u.1, u.2 + 1) = if M.perm w0 = w0 then 0 else 1 by simp [torusHStep, w0, b],
    show torusVStep M u = if M.perm w0 = (b.1 - 1, b.2) then -1 else 0 by simp [torusVStep, w0, b],
    show torusVStep M (u.1 + 1, u.2) = if M.perm w1 = b then -1 else 0 by simp [torusVStep, w1, b]]
  have hpre : M.perm.symm b = b ∨ M.perm.symm b = w0 ∨ M.perm.symm b = w1 := by
    have hv := M.isValid (M.perm.symm b); rw [Equiv.apply_symm_apply] at hv
    rcases hv with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.fst h).symm
        (by have := congrArg Prod.snd h; dsimp [w0] at this ⊢; linear_combination -this)))
    · exact Or.inr (Or.inr (Prod.ext
        (by have := congrArg Prod.fst h; dsimp [w1] at this ⊢; linear_combination -this)
        (by have := congrArg Prod.snd h; dsimp [w1] at this ⊢; linear_combination -this)))
  have hbw0 : b ≠ w0 := fun h ↦ hne (b.2 + 1) (by simpa [w0] using congrArg Prod.snd h.symm)
  have hbw1 : b ≠ w1 := fun h ↦ hne (b.1 + 1) (by simpa [w1] using congrArg Prod.fst h.symm)
  have hw01 : w0 ≠ w1 := fun h ↦ hne (b.1 + 1) (by simpa [w0, w1] using congrArg Prod.fst h.symm)
  have hne2 : (b.1 - 1, b.2) ≠ w0 := fun h ↦ hne b.1 (by simpa [w0] using congrArg Prod.fst h)
  rcases hpre with hp | hp | hp
  · have hb : M.perm b = b := ((Equiv.symm_apply_eq M.perm).mp hp).symm
    have hw1_ne : M.perm w1 ≠ b := fun h ↦ hbw1 (M.perm.injective (hb.trans h.symm))
    have hw0_ne : M.perm w0 ≠ b := fun h ↦ hbw0 (M.perm.injective (hb.trans h.symm))
    rcases M.isValid w0 with h | h | h
    · simp [hb, hw1_ne, h, hne2.symm]
    · exact absurd (by simpa [w0] using h) hw0_ne
    · simp [hb, hw1_ne, (by simpa [w0] using h : M.perm w0 = (b.1 - 1, b.2)), hne2]
  · have hw0_eq : M.perm w0 = b := ((Equiv.symm_apply_eq M.perm).mp hp).symm
    have hb_ne : M.perm b ≠ b := fun h ↦ hbw0 (M.perm.injective (h.trans hw0_eq.symm))
    have hw1_ne : M.perm w1 ≠ b := fun h ↦ hw01 (M.perm.injective (hw0_eq.trans h.symm))
    have hneb : b ≠ (b.1 - 1, b.2) := fun h ↦ hne b.1 (congrArg Prod.fst h).symm
    simp [hb_ne, hw1_ne, hw0_eq, hbw0, hneb]
  · have hw1_eq : M.perm w1 = b := ((Equiv.symm_apply_eq M.perm).mp hp).symm
    have hb_ne : M.perm b ≠ b := fun h ↦ hbw1 (M.perm.injective (h.trans hw1_eq.symm))
    have hw0_ne : M.perm w0 ≠ b := fun h ↦ hw01 (M.perm.injective (h.trans hw1_eq.symm))
    rcases M.isValid w0 with h | h | h
    · simp [hb_ne, hw1_eq, h, hne2.symm]
    · exact absurd (by simpa [w0] using h) hw0_ne
    · simp [hb_ne, hw1_eq, (by simpa [w0] using h : M.perm w0 = (b.1 - 1, b.2)), hne2]

private def intLineSum (f : ℤ → ℤ) (k : ℤ) : ℤ :=
  if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, f (i : ℤ)
  else -∑ i ∈ Finset.range (-k).toNat, f (k + (i : ℤ))

private lemma intLineSum_zero (f : ℤ → ℤ) : intLineSum f 0 = 0 := by simp [intLineSum]

private lemma intLineSum_add_one (f : ℤ → ℤ) (k : ℤ) :
    intLineSum f (k + 1) - intLineSum f k = f k := by
  unfold intLineSum
  by_cases hk : 0 ≤ k
  · simp only [hk, (by omega : 0 ≤ k + 1), ↓reduceIte, show (k + 1).toNat = k.toNat + 1 by omega,
      Finset.sum_range_succ, show (k.toNat : ℤ) = k by omega]; ring
  · by_cases hk1 : 0 ≤ k + 1
    · obtain rfl : k = -1 := by omega
      simp only [show (0 : ℤ) ≤ -1 + 1 by omega, show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte,
        show ((-1 : ℤ) + 1).toNat = 0 by rfl, show (-(-1 : ℤ)).toNat = 1 by rfl,
        Finset.sum_range_zero, Finset.sum_range_one]; simp
    · simp only [hk, hk1, ↓reduceIte, show (-k).toNat = (-(k + 1)).toNat + 1 by omega,
        Finset.sum_range_succ']
      have hc : ∑ i ∈ Finset.range (-(k + 1)).toNat, f (k + ((i + 1 : ℕ) : ℤ)) =
          ∑ i ∈ Finset.range (-(k + 1)).toNat, f (k + 1 + (i : ℤ)) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
      rw [hc, Nat.cast_zero, add_zero]; ring

/-- Canonical global discrete height unwrapping `ℤ × ℤ → ℤ` of a toroidal dimer covering
`M : TorusDimerCovering N`, normalized by `torusUnwrapHeight M (0, 0) = 0`. -/
def torusUnwrapHeight {N : ℕ} (M : TorusDimerCovering N) (u : ℤ × ℤ) : ℤ :=
  intLineSum (fun x ↦ torusHStep M (x, 0)) u.1 +
    intLineSum (fun y ↦ torusVStep M (u.1, y)) u.2

@[simp, grind =] theorem torusUnwrapHeight_zero {N : ℕ} (M : TorusDimerCovering N) :
    torusUnwrapHeight M (0, 0) = 0 := by
  simp [torusUnwrapHeight, intLineSum_zero]

private lemma torusUnwrapHeight_step_fst {N : ℕ} (hN : 2 ≤ N)
    (M : TorusDimerCovering N) (u : ℤ × ℤ) :
    torusUnwrapHeight M (u.1 + 1, u.2) - torusUnwrapHeight M u = torusHStep M u := by
  rcases u with ⟨x, y⟩
  have hstep : ∀ y' : ℤ,
      (intLineSum (fun j ↦ torusVStep M (x + 1, j)) (y' + 1) -
        intLineSum (fun j ↦ torusVStep M (x, j)) (y' + 1)) -
      (intLineSum (fun j ↦ torusVStep M (x + 1, j)) y' -
        intLineSum (fun j ↦ torusVStep M (x, j)) y') =
      torusHStep M (x, y' + 1) - torusHStep M (x, y') := fun y' ↦ by
    have h1 := intLineSum_add_one (fun j ↦ torusVStep M (x + 1, j)) y'
    have h2 := intLineSum_add_one (fun j ↦ torusVStep M (x, j)) y'
    have hc := (torusStep_zero_curl hN M (x, y')).1; linarith
  have hdiff : intLineSum (fun j ↦ torusVStep M (x + 1, j)) y -
      intLineSum (fun j ↦ torusVStep M (x, j)) y =
      torusHStep M (x, y) - torusHStep M (x, 0) := by
    refine Int.induction_on y (by simp [intLineSum_zero]) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
    · linarith [hstep (n : ℤ)]
    · have := hstep (-(n : ℤ) - 1); rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at this; linarith
  have hfst := intLineSum_add_one (fun i ↦ torusHStep M (i, 0)) x
  dsimp only [torusUnwrapHeight]; linarith

private lemma torusUnwrapHeight_step_snd {N : ℕ}
    (M : TorusDimerCovering N) (u : ℤ × ℤ) :
    torusUnwrapHeight M (u.1, u.2 + 1) - torusUnwrapHeight M u = torusVStep M u := by
  dsimp only [torusUnwrapHeight]
  linarith [intLineSum_add_one (fun j ↦ torusVStep M (u.1, j)) u.2]

/-- `torusUnwrapHeight M` is a global discrete height function on `ℤ × ℤ` (`N ≥ 2`). -/
theorem isDiscreteHeightOn_torusUnwrapHeight {N : ℕ} (hN : 2 ≤ N)
    (M : TorusDimerCovering N) : IsDiscreteHeightOn Set.univ (torusUnwrapHeight M) := by
  rw [isDiscreteHeightOn_iff]; intro v _
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [show v + (1, 0) = (v.1 + 1, v.2) by ext <;> simp, torusUnwrapHeight_step_fst hN M v]
    dsimp [torusHStep]; split_ifs <;> simp
  · have h := torusUnwrapHeight_step_snd M (v.1, v.2 - 1)
    rw [show (v.1, v.2 - 1 + 1) = v by ext <;> simp] at h
    rw [show v + (0, -1) = (v.1, v.2 - 1) by ext <;> simp [sub_eq_add_neg],
      show torusUnwrapHeight M (v.1, v.2 - 1) - torusUnwrapHeight M v =
        -torusVStep M (v.1, v.2 - 1) by linarith]
    dsimp [torusVStep]; split_ifs <;> simp
  · have h1 := torusUnwrapHeight_step_fst hN M v
    have h2 := torusUnwrapHeight_step_snd M (v.1 + 1, v.2)
    rw [show v + (1, 1) = (v.1 + 1, v.2 + 1) by ext <;> simp,
      show torusUnwrapHeight M (v.1 + 1, v.2 + 1) - torusUnwrapHeight M v =
        torusHStep M v + torusVStep M (v.1 + 1, v.2) by linarith]
    exact (torusStep_zero_curl hN M v).2

private lemma sum_zmod_eq_range {N : ℕ} [NeZero N] (f : ZMod N → ℤ) :
    ∑ x : ZMod N, f x = ∑ i ∈ Finset.range N, f (i : ZMod N) := by
  let eN : ZMod N ≃ Fin N := ⟨fun x ↦ ⟨x.val, x.val_lt⟩, fun k ↦ (k.val : ZMod N),
    fun x ↦ ZMod.natCast_zmod_val x, fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩
  exact (Fintype.sum_equiv eN f (fun k : Fin N ↦ f (k.val : ZMod N)) fun x ↦ by simp [eN]).trans
    (Fin.sum_univ_eq_sum_range (fun i ↦ f (i : ZMod N)) N)

private lemma sum_torusHStep_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) (M : TorusDimerCovering N) :
    ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, torusHStep M ((i : ℤ), (j : ℤ)) =
      ((typeICount M + typeIICount M : ℕ) : ℤ) := by
  have hsum : ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, torusHStep M ((i : ℤ), (j : ℤ)) =
      ∑ w : ZMod N × ZMod N, if M.perm w ≠ w then (1 : ℤ) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, sum_zmod_eq_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_zmod_eq_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [torusHStep]; simp only [Int.cast_natCast]; split_ifs <;> simp_all
  rw [hsum, Finset.sum_boole]
  have htot := typeICount_add_typeIICount_add_typeIIICount hN M
  have hcomp : (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w ≠ w).card +
      typeIIICount M = N ^ 2 := by
    have hdisj : Disjoint (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w ≠ w)
        (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = w) :=
      Finset.disjoint_left.mpr fun w h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [typeIIICount_def, ← Finset.card_union_of_disjoint hdisj,
      show (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w ≠ w) ∪
          (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = w) = Finset.univ by
        ext w; simp [em'], Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  exact_mod_cast (show (Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w ≠ w).card =
    typeICount M + typeIICount M by omega)

private lemma sum_torusVStep_eq {N : ℕ} [NeZero N] (M : TorusDimerCovering N) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, torusVStep M ((i : ℤ), (j : ℤ)) =
      -((typeIICount M : ℕ) : ℤ) := by
  have hsum : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, torusVStep M ((i : ℤ), (j : ℤ)) =
      ∑ w : ZMod N × ZMod N, if M.perm (w.1, w.2 + 1) = (w.1 - 1, w.2) then (-1 : ℤ) else 0 := by
    rw [Fintype.sum_prod_type, sum_zmod_eq_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_zmod_eq_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [torusVStep]
  rw [hsum, Fintype.sum_equiv (⟨fun w : ZMod N × ZMod N ↦ (w.1, w.2 + 1),
    fun w ↦ (w.1, w.2 - 1), fun w ↦ by ext <;> simp, fun w ↦ by ext <;> simp⟩) _
    (fun w ↦ if M.perm w = (w.1 - 1, w.2 - 1) then (-1 : ℤ) else 0) (fun w ↦ by simp),
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_neg_one, typeIICount_def]

private lemma int_shift_const {f : ℤ → ℤ} {c : ℤ} (h : ∀ k, f (k + 1) = f k + c) (k : ℤ) :
    f k = f 0 + k * c :=
  Int.induction_on k (by simp)
    (fun n ih ↦ by rw [h (n : ℤ), ih]; ring)
    (fun n ih ↦ by
      have h1 := h (-(n : ℤ) - 1); rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at h1
      linarith)

/-- Exact horizontal and vertical quasi-periodicity of `torusUnwrapHeight M` (`N ≥ 2`):
`H(u.1 + N, u.2) = H u + (c₁ + c₂) / N` and `H(u.1, u.2 + N) = H u - c₂ / N`. -/
theorem torusUnwrapHeight_periodic {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (M : TorusDimerCovering N) (u : ℤ × ℤ) :
    torusUnwrapHeight M (u.1 + (N : ℤ), u.2) =
      torusUnwrapHeight M u + (((typeICount M + typeIICount M) / N : ℕ) : ℤ) ∧
    torusUnwrapHeight M (u.1, u.2 + (N : ℤ)) =
      torusUnwrapHeight M u - ((typeIICount M / N : ℕ) : ℤ) := by
  have hconst_of_inv : ∀ (f : ℤ × ℤ → ℤ),
      (∀ a b, f (a + 1, b) = f (a, b)) → (∀ a b, f (a, b + 1) = f (a, b)) →
      ∀ v, f v = f (0, 0) := fun f hx hy ⟨x, y⟩ ↦ by
    have h1 := int_shift_const (f := fun j ↦ f (x, j)) (c := 0) (fun k ↦ by simp [hy]) y
    have h2 := int_shift_const (f := fun i ↦ f (i, 0)) (c := 0) (fun k ↦ by simp [hx]) x
    linarith
  have hconst_fst : ∀ v : ℤ × ℤ,
      torusUnwrapHeight M (v.1 + (N : ℤ), v.2) - torusUnwrapHeight M v =
      torusUnwrapHeight M ((N : ℤ), 0) - torusUnwrapHeight M (0, 0) := fun v ↦ by
    simpa using hconst_of_inv
      (fun p ↦ torusUnwrapHeight M (p.1 + (N : ℤ), p.2) - torusUnwrapHeight M p)
      (fun a b ↦ by
        have h1 := torusUnwrapHeight_step_fst hN M (a + N, b)
        rw [show a + N + 1 = a + 1 + N by ring] at h1
        have hp : torusHStep M (a + N, b) = torusHStep M (a, b) := by simp [torusHStep]
        linarith [torusUnwrapHeight_step_fst hN M (a, b)])
      (fun a b ↦ by
        have hp : torusVStep M (a + N, b) = torusVStep M (a, b) := by simp [torusVStep]
        linarith [torusUnwrapHeight_step_snd M (a + N, b), torusUnwrapHeight_step_snd M (a, b)]) v
  have hconst_snd : ∀ v : ℤ × ℤ,
      torusUnwrapHeight M (v.1, v.2 + (N : ℤ)) - torusUnwrapHeight M v =
      torusUnwrapHeight M (0, (N : ℤ)) - torusUnwrapHeight M (0, 0) := fun v ↦ by
    simpa using hconst_of_inv
      (fun p ↦ torusUnwrapHeight M (p.1, p.2 + (N : ℤ)) - torusUnwrapHeight M p)
      (fun a b ↦ by
        have hp : torusHStep M (a, b + N) = torusHStep M (a, b) := by simp [torusHStep]
        have h1 := torusUnwrapHeight_step_fst hN M (a, b + N)
        linarith [torusUnwrapHeight_step_fst hN M (a, b)])
      (fun a b ↦ by
        have h1 := torusUnwrapHeight_step_snd M (a, b + N)
        rw [show b + N + 1 = b + 1 + N by ring] at h1
        have hp : torusVStep M (a, b + N) = torusVStep M (a, b) := by simp [torusVStep]
        linarith [torusUnwrapHeight_step_snd M (a, b)]) v
  have htel_x : ∀ y : ℤ, ∑ i ∈ Finset.range N, torusHStep M ((i : ℤ), y) =
      torusUnwrapHeight M ((N : ℤ), 0) - torusUnwrapHeight M (0, 0) := fun y ↦ by
    have h := Finset.sum_range_sub (fun i : ℕ ↦ torusUnwrapHeight M ((i : ℤ), y)) N
    rw [Nat.cast_zero] at h
    have heq : ∑ i ∈ Finset.range N, torusHStep M ((i : ℤ), y) =
        ∑ i ∈ Finset.range N, (torusUnwrapHeight M (((i + 1 : ℕ) : ℤ), y) -
          torusUnwrapHeight M ((i : ℤ), y)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        push_cast; exact (torusUnwrapHeight_step_fst hN M ((i : ℤ), y)).symm
    rw [heq, h]; simpa using hconst_fst (0, y)
  have htel_y : ∀ x : ℤ, ∑ j ∈ Finset.range N, torusVStep M (x, (j : ℤ)) =
      torusUnwrapHeight M (0, (N : ℤ)) - torusUnwrapHeight M (0, 0) := fun x ↦ by
    have h := Finset.sum_range_sub (fun j : ℕ ↦ torusUnwrapHeight M (x, (j : ℤ))) N
    rw [Nat.cast_zero] at h
    have heq : ∑ j ∈ Finset.range N, torusVStep M (x, (j : ℤ)) =
        ∑ j ∈ Finset.range N, (torusUnwrapHeight M (x, ((j + 1 : ℕ) : ℤ)) -
          torusUnwrapHeight M (x, (j : ℤ))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        push_cast; exact (torusUnwrapHeight_step_snd M (x, (j : ℤ))).symm
    rw [heq, h]; simpa using hconst_snd (x, 0)
  have hΔ1 : (N : ℤ) * (torusUnwrapHeight M ((N : ℤ), 0) - torusUnwrapHeight M (0, 0)) =
      ((typeICount M + typeIICount M : ℕ) : ℤ) := by
    rw [← sum_torusHStep_eq hN M]
    simp_rw [htel_x, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hΔ2 : (N : ℤ) * (torusUnwrapHeight M (0, (N : ℤ)) - torusUnwrapHeight M (0, 0)) =
      -((typeIICount M : ℕ) : ℤ) := by
    rw [← sum_torusVStep_eq M]; simp_rw [htel_y, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨hd2, hd12⟩ := dvd_typeIICount_and_add hN M; have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have hval1 : torusUnwrapHeight M ((N : ℤ), 0) - torusUnwrapHeight M (0, 0) =
      (((typeICount M + typeIICount M) / N : ℕ) : ℤ) :=
    mul_left_cancel₀ hNpos.ne' (by rw [hΔ1]; exact_mod_cast (Nat.mul_div_cancel' hd12).symm)
  have hval2 : torusUnwrapHeight M (0, (N : ℤ)) - torusUnwrapHeight M (0, 0) =
      -((typeIICount M / N : ℕ) : ℤ) :=
    mul_left_cancel₀ hNpos.ne' (by
      rw [hΔ2, mul_neg]; congr 1; exact_mod_cast (Nat.mul_div_cancel' hd2).symm)
  exact ⟨by linarith [hconst_fst u, hval1], by linarith [hconst_snd u, hval2]⟩

/-- Injectivity of restricting `torusUnwrapHeight` to `latticeBox 0 0 N` (`N ≥ 2`). -/
theorem injective_torusUnwrapHeight_on_box {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Function.Injective (fun (M : TorusDimerCovering N) (u : latticeBox 0 0 N) ↦
      torusUnwrapHeight M u.1) := by
  intro M₁ M₂ hEq
  have hne := zmod_sub_one_ne_self_of_two_le' hN
  refine TorusDimerCovering.ext (Equiv.ext fun w ↦ ?_)
  have hEqAt : ∀ x y : ℤ, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N →
      torusUnwrapHeight M₁ (x, y) = torusUnwrapHeight M₂ (x, y) := fun x y _ _ _ _ ↦
    congrFun hEq ⟨(x, y), by rw [mem_latticeBox]; omega⟩
  have h1lt := w.1.val_lt; have h2lt := w.2.val_lt
  set x : ℤ := (w.1.val : ℤ); set y : ℤ := (w.2.val : ℤ)
  have hH_eq : torusHStep M₁ (x, y) = torusHStep M₂ (x, y) := by
    rw [← torusUnwrapHeight_step_fst hN M₁, ← torusUnwrapHeight_step_fst hN M₂]
    linarith [hEqAt x y (by omega) (by omega) (by omega) (by omega),
      hEqAt (x + 1) y (by omega) (by omega) (by omega) (by omega)]
  have hV_eq : torusVStep M₁ (x, y - 1) = torusVStep M₂ (x, y - 1) := by
    by_cases hw2 : w.2.val = 0
    · have hw20 : w.2 = 0 := by rw [← ZMod.natCast_zmod_val w.2, hw2, Nat.cast_zero]
      have hv_per : ∀ M : TorusDimerCovering N,
          torusVStep M (x, y - 1) = torusVStep M (x, (N : ℤ) - 1) := fun M ↦ by
        simp [torusVStep, x, y, hw20]
      rw [hv_per M₁, hv_per M₂, ← torusUnwrapHeight_step_snd M₁, ← torusUnwrapHeight_step_snd M₂,
        show (N : ℤ) - 1 + 1 = (N : ℤ) by ring]
      linarith [hEqAt x (N : ℤ) (by omega) (by omega) (by omega) le_rfl,
        hEqAt x ((N : ℤ) - 1) (by omega) (by omega) (by omega) (by omega)]
    · rw [← torusUnwrapHeight_step_snd M₁, ← torusUnwrapHeight_step_snd M₂,
        show y - 1 + 1 = y by ring]
      linarith [hEqAt x y (by omega) (by omega) (by omega) (by omega),
        hEqAt x (y - 1) (by omega) (by omega) (by omega) (by omega)]
  have hH_iff : (M₁.perm w = w) ↔ (M₂.perm w = w) := by
    simp only [torusHStep, x, y, Int.cast_natCast, ZMod.natCast_zmod_val] at hH_eq
    split_ifs at hH_eq with h1 h2 <;> simp_all
  have hV_iff : (M₁.perm w = (w.1 - 1, w.2 - 1)) ↔ (M₂.perm w = (w.1 - 1, w.2 - 1)) := by
    simp only [torusVStep, x, y, sub_add_cancel, Int.cast_natCast, ZMod.natCast_zmod_val] at hV_eq
    split_ifs at hV_eq with h1 h2 <;> simp_all
  rcases M₁.isValid w with h1 | h1 | h1 <;> rcases M₂.isValid w with h2 | h2 | h2 <;>
    first
    | (rw [h1, h2]; done)
    | exact absurd (hH_iff.mp h1) (by rw [h2]; intro h; exact hne w.2 (congrArg Prod.snd h))
    | exact absurd (hH_iff.mpr h2) (by rw [h1]; intro h; exact hne w.2 (congrArg Prod.snd h))
    | exact absurd (hV_iff.mp h1) (by rw [h2]; intro h; exact hne w.1 (congrArg Prod.fst h).symm)
    | exact absurd (hV_iff.mpr h2) (by rw [h1]; intro h; exact hne w.1 (congrArg Prod.fst h).symm)

/-! ### 2. Converse Quasi-Periodic Toroidal Covering and Box-to-Torus Wrapping -/

private lemma int_csInf_mem {S : Set ℤ} (hne : S.Nonempty) (hbdd : BddBelow S) : sInf S ∈ S := by
  classical
  rcases hbdd with ⟨b, hb⟩; let T : Set ℕ := {k : ℕ | b + (k : ℤ) ∈ S}
  have hTne : T.Nonempty := by
    rcases hne with ⟨x, hx⟩; have := hb hx
    exact ⟨(x - b).toNat, by change b + ((x - b).toNat : ℤ) ∈ S; convert hx using 1; omega⟩
  let m := Nat.find hTne
  have hm_mem : b + (m : ℤ) ∈ S := Nat.find_spec hTne
  have hm_le : ∀ x ∈ S, b + (m : ℤ) ≤ x := fun x hx ↦ by
    have := hb hx; have := Nat.find_min' hTne
      (show (x - b).toNat ∈ T by change b + ((x - b).toNat : ℤ) ∈ S; convert hx using 1; omega)
    omega
  rw [le_antisymm (csInf_le ⟨b, hb⟩ hm_mem) (le_csInf hne hm_le)]; exact hm_mem

private lemma discreteAsymGauge_sub_inner_ge_of_liquid {p : ℝ × ℝ}
    (hp : p ∈ liquidSlopeTriangle) (w : ℝ × ℝ) :
    min (1 - p.1) (min (-p.2) (p.1 + p.2)) * max |w.1| |w.2| ≤
      asymmetricSlopeGauge w - (p.1 * w.1 + p.2 * w.2) := by
  rw [mem_liquidSlopeTriangle] at hp; rw [asymmetricSlopeGauge_def]
  set M := max (0 : ℝ) (max w.1 (w.1 - w.2)); set η := min (1 - p.1) (min (-p.2) (p.1 + p.2))
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM1 : w.1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : w.1 - w.2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hη1 : η ≤ 1 - p.1 := min_le_left _ _
  have hη2 : η ≤ -p.2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ p.1 + p.2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hge1 : η * (3 * M - (2 * w.1 - w.2)) ≤ M - (p.1 * w.1 + p.2 * w.2) := by
    rw [show M - (p.1 * w.1 + p.2 * w.2) =
      (1 - p.1) * M + (p.1 + p.2) * (M - w.1) + (-p.2) * (M - (w.1 - w.2)) by ring]
    nlinarith [mul_le_mul_of_nonneg_right hη1 hM0,
      mul_le_mul_of_nonneg_right hη3 (by linarith : 0 ≤ M - w.1),
      mul_le_mul_of_nonneg_right hη2 (by linarith : 0 ≤ M - (w.1 - w.2))]
  exact (mul_le_mul_of_nonneg_left (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)) hη_pos.le).trans hge1

private lemma quasiPeriodic_shift {M : ℕ} {Δ₁ Δ₂ : ℤ} {G : (ℤ × ℤ) → ℤ}
    (hper1 : ∀ u, G (u.1 + (M : ℤ), u.2) = G u + Δ₁)
    (hper2 : ∀ u, G (u.1, u.2 + (M : ℤ)) = G u + Δ₂)
    (u : ℤ × ℤ) (k₁ k₂ : ℤ) :
    G (u.1 + k₁ * (M : ℤ), u.2 + k₂ * (M : ℤ)) = G u + k₁ * Δ₁ + k₂ * Δ₂ := by
  have hx := int_shift_const (f := fun k ↦ G (u.1 + k * (M : ℤ), u.2)) (c := Δ₁)
    (fun k ↦ by
      rw [show u.1 + (k + 1) * (M : ℤ) = u.1 + k * (M : ℤ) + (M : ℤ) by ring]
      exact hper1 (u.1 + k * (M : ℤ), u.2)) k₁
  have hy := int_shift_const (f := fun k ↦ G (u.1 + k₁ * (M : ℤ), u.2 + k * (M : ℤ))) (c := Δ₂)
    (fun k ↦ by
      rw [show u.2 + (k + 1) * (M : ℤ) = u.2 + k * (M : ℤ) + (M : ℤ) by ring]
      exact hper2 (u.1 + k₁ * (M : ℤ), u.2 + k * (M : ℤ))) k₂
  simp only [zero_mul, add_zero] at hx hy; linarith

private lemma quasiPeriodic_steps_congr {M : ℕ} {Δ₁ Δ₂ : ℤ} {G : (ℤ × ℤ) → ℤ}
    (hper1 : ∀ u, G (u.1 + (M : ℤ), u.2) = G u + Δ₁)
    (hper2 : ∀ u, G (u.1, u.2 + (M : ℤ)) = G u + Δ₂)
    {x₁ x₂ y₁ y₂ : ℤ}
    (hx : (x₁ : ZMod M) = (x₂ : ZMod M)) (hy : (y₁ : ZMod M) = (y₂ : ZMod M)) :
    (G (x₁ + 1, y₁) - G (x₁, y₁) = G (x₂ + 1, y₂) - G (x₂, y₂)) ∧
    (G (x₁, y₁ + 1) - G (x₁, y₁) = G (x₂, y₂ + 1) - G (x₂, y₂)) := by
  have hdx : ((M : ℕ) : ℤ) ∣ (x₁ - x₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hx, sub_self]
  have hdy : ((M : ℕ) : ℤ) ∣ (y₁ - y₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy, sub_self]
  rcases hdx with ⟨k₁, hk₁⟩; rcases hdy with ⟨k₂, hk₂⟩
  have h0 := quasiPeriodic_shift hper1 hper2 (x₂, y₂) k₁ k₂
  have h1 := quasiPeriodic_shift hper1 hper2 (x₂ + 1, y₂) k₁ k₂
  have h2 := quasiPeriodic_shift hper1 hper2 (x₂, y₂ + 1) k₁ k₂
  rw [show x₁ = x₂ + k₁ * (M : ℤ) by linarith, show y₁ = y₂ + k₂ * (M : ℤ) by linarith]
  rw [show x₂ + k₁ * (M : ℤ) + 1 = x₂ + 1 + k₁ * (M : ℤ) by ring,
    show y₂ + k₂ * (M : ℤ) + 1 = y₂ + 1 + k₂ * (M : ℤ) by ring]
  exact ⟨by linarith, by linarith⟩

private lemma discreteHeight_local_steps {G : (ℤ × ℤ) → ℤ}
    (hG : IsDiscreteHeightOn Set.univ G) (x y : ℤ) :
    (G (x + 1, y) - G (x, y) = 0 ∨ G (x + 1, y) - G (x, y) = 1) ∧
    (G (x, y + 1) - G (x, y) = 0 ∨ G (x, y + 1) - G (x, y) = -1) ∧
    (G (x + 1, y + 1) - G (x, y) = 0 ∨ G (x + 1, y + 1) - G (x, y) = 1) := by
  rw [isDiscreteHeightOn_iff] at hG
  have ⟨h1, _, h3⟩ := hG (x, y) (Set.mem_univ _)
  have ⟨_, h2, _⟩ := hG (x, y + 1) (Set.mem_univ _)
  have h1' := h1 (Set.mem_univ _); have h2' := h2 (Set.mem_univ _); have h3' := h3 (Set.mem_univ _)
  simp only [Prod.mk_add_mk, add_zero, add_neg_cancel_right] at h1' h2' h3'
  exact ⟨h1', by rcases h2' with h | h <;> [left; right] <;> omega, h3'⟩

/-- Construct a `TorusDimerCovering M` from any global quasi-periodic discrete height function `G`
on `ℤ × ℤ`. -/
def torusCoveringOfQuasiPeriodic {M : ℕ} [NeZero M]
    {Δ₁ Δ₂ : ℤ} {G : (ℤ × ℤ) → ℤ} (hG : IsDiscreteHeightOn Set.univ G)
    (hper1 : ∀ u, G (u.1 + (M : ℤ), u.2) = G u + Δ₁)
    (hper2 : ∀ u, G (u.1, u.2 + (M : ℤ)) = G u + Δ₂) : TorusDimerCovering M := by
  let dH : ZMod M × ZMod M → ℤ :=
    fun w ↦ G ((w.1.val : ℤ) + 1, (w.2.val : ℤ)) - G ((w.1.val : ℤ), (w.2.val : ℤ))
  let dV : ZMod M × ZMod M → ℤ :=
    fun w ↦ G ((w.1.val : ℤ), (w.2.val : ℤ) + 1) - G ((w.1.val : ℤ), (w.2.val : ℤ))
  have hdH : ∀ x y : ℤ, dH ((x : ZMod M), (y : ZMod M)) = G (x + 1, y) - G (x, y) := fun x y ↦
    (quasiPeriodic_steps_congr hper1 hper2 (by simp) (by simp)).1
  have hdV : ∀ x y : ℤ, dV ((x : ZMod M), (y : ZMod M)) = G (x, y + 1) - G (x, y) := fun x y ↦
    (quasiPeriodic_steps_congr hper1 hper2 (by simp) (by simp)).2
  let fwd : ZMod M × ZMod M → ZMod M × ZMod M := fun w ↦
    if dH w = 0 then w
    else if dV (w.1, w.2 - 1) = -1 then (w.1 - 1, w.2 - 1) else (w.1, w.2 - 1)
  let bwd : ZMod M × ZMod M → ZMod M × ZMod M := fun b ↦
    if dH b = 0 then b
    else if dV (b.1 + 1, b.2) = -1 then (b.1 + 1, b.2 + 1) else (b.1, b.2 + 1)
  have hleft : Function.LeftInverse bwd fwd := by
    intro w; set x : ℤ := (w.1.val : ℤ); set y : ℤ := (w.2.val : ℤ)
    have hw : w = ((x : ZMod M), (y : ZMod M)) := by ext <;> simp [x, y]
    have hxy := discreteHeight_local_steps hG x y
    have hxm1 := discreteHeight_local_steps hG (x - 1) (y - 1)
    have hxy1 := discreteHeight_local_steps hG x (y - 1)
    have hx1y1 := discreteHeight_local_steps hG (x + 1) (y - 1)
    have hs1 : (w.1 - 1, w.2 - 1) = (((x - 1 : ℤ) : ZMod M), ((y - 1 : ℤ) : ZMod M)) := by
      ext <;> simp [x, y]
    have hs2 : (w.1, w.2 - 1) = ((x : ZMod M), ((y - 1 : ℤ) : ZMod M)) := by ext <;> simp [x, y]
    have hs3 : (w.1 + 1, w.2 - 1) = (((x + 1 : ℤ) : ZMod M), ((y - 1 : ℤ) : ZMod M)) := by
      ext <;> simp [x, y]
    have hdh_w : dH w = G (x + 1, y) - G (x, y) := by rw [hw]; exact hdH x y
    have hdv_w : dV (w.1, w.2 - 1) = G (x, y) - G (x, y - 1) := by rw [hs2, hdV, sub_add_cancel]
    dsimp only [fwd, bwd]; by_cases h1 : dH w = 0
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]; by_cases h2 : dV (w.1, w.2 - 1) = -1
      · simp only [h2, ↓reduceIte, sub_add_cancel, show dH (w.1 - 1, w.2 - 1) ≠ 0 by
          rw [hs1, hdH, sub_add_cancel]; have := hxm1.2.2
          rw [sub_add_cancel, sub_add_cancel] at this; omega]
      · simp only [h2, ↓reduceIte, sub_add_cancel,
          show dH (w.1, w.2 - 1) ≠ 0 by
            rw [hs2, hdH]; have := hxy1.1; have := hxy1.2.1; have := hx1y1.2.1; have := hxy.1
            rw [sub_add_cancel] at *; omega,
          show dV (w.1 + 1, w.2 - 1) ≠ -1 by
            rw [hs3, hdV, sub_add_cancel]; have := hxy1.1; have := hxy1.2.1; have := hx1y1.2.1
            have := hxy.1; rw [sub_add_cancel] at *; omega]
  have hright : Function.RightInverse bwd fwd := by
    intro b; set x : ℤ := (b.1.val : ℤ); set y : ℤ := (b.2.val : ℤ)
    have hb : b = ((x : ZMod M), (y : ZMod M)) := by ext <;> simp [x, y]
    have hxy := discreteHeight_local_steps hG x y
    have hx1y := discreteHeight_local_steps hG (x + 1) y
    have hxy1 := discreteHeight_local_steps hG x (y + 1)
    have hx1y1 := discreteHeight_local_steps hG (x + 1) (y + 1)
    have ha1 : (b.1 + 1, b.2 + 1) = (((x + 1 : ℤ) : ZMod M), ((y + 1 : ℤ) : ZMod M)) := by
      ext <;> simp [x, y]
    have ha2 : (b.1, b.2 + 1) = ((x : ZMod M), ((y + 1 : ℤ) : ZMod M)) := by ext <;> simp [x, y]
    have ha3 : (b.1 + 1, b.2) = (((x + 1 : ℤ) : ZMod M), (y : ZMod M)) := by ext <;> simp [x, y]
    have hdh_b : dH b = G (x + 1, y) - G (x, y) := by rw [hb]; exact hdH x y
    have hdv_r : dV (b.1 + 1, b.2) = G (x + 1, y + 1) - G (x + 1, y) := by rw [ha3, hdV]
    dsimp only [fwd, bwd]; by_cases h1 : dH b = 0
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]; by_cases h2 : dV (b.1 + 1, b.2) = -1
      · simp only [h2, ↓reduceIte, add_sub_cancel_right, show dH (b.1 + 1, b.2 + 1) ≠ 0 by
          rw [ha1, hdH]; have := hx1y.2.2; have := hx1y1.1; omega]
      · simp only [h2, ↓reduceIte, add_sub_cancel_right,
          show dH (b.1, b.2 + 1) ≠ 0 by
            rw [ha2, hdH]; have := hxy.1; have := hxy.2.1; have := hx1y.2.1; have := hxy1.1; omega,
          show dV b ≠ -1 by
            rw [hb, hdV]; have := hxy.1; have := hxy.2.1; have := hx1y.2.1; have := hxy1.1; omega]
  exact ⟨⟨fwd, bwd, hleft, hright⟩, fun w ↦ by
    dsimp only [Equiv.coe_fn_mk, fwd]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)⟩

/-- Unwrapping `torusCoveringOfQuasiPeriodic` recovers `G` up to the constant shift `G (0, 0)`. -/
theorem torusUnwrapHeight_torusCoveringOfQuasiPeriodic {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {Δ₁ Δ₂ : ℤ} {G : (ℤ × ℤ) → ℤ} (hG : IsDiscreteHeightOn Set.univ G)
    (hper1 : ∀ u, G (u.1 + (M : ℤ), u.2) = G u + Δ₁)
    (hper2 : ∀ u, G (u.1, u.2 + (M : ℤ)) = G u + Δ₂) (u : ℤ × ℤ) :
    torusUnwrapHeight (torusCoveringOfQuasiPeriodic hG hper1 hper2) u = G u - G (0, 0) := by
  set C := torusCoveringOfQuasiPeriodic hG hper1 hper2
  have hne := zmod_sub_one_ne_self_of_two_le' hM
  have hH : ∀ x y : ℤ, torusHStep C (x, y) = G (x + 1, y) - G (x, y) := fun x y ↦ by
    have hxy := discreteHeight_local_steps hG x y
    have hstep := (quasiPeriodic_steps_congr hper1 hper2
      (x₁ := ((x : ZMod M).val : ℤ)) (x₂ := x) (y₁ := ((y : ZMod M).val : ℤ)) (y₂ := y)
      (by simp) (by simp)).1
    dsimp only [torusHStep, C, torusCoveringOfQuasiPeriodic, Equiv.coe_fn_mk]
    by_cases h0 : G ((((x : ZMod M).val : ℤ) + 1), ((y : ZMod M).val : ℤ)) -
        G (((x : ZMod M).val : ℤ), ((y : ZMod M).val : ℤ)) = 0
    · simp only [h0, ↓reduceIte]; linarith
    · simp only [h0, ↓reduceIte]
      have hite : (if G (((x : ZMod M).val : ℤ), (((y : ZMod M) - 1).val : ℤ) + 1) -
            G (((x : ZMod M).val : ℤ), (((y : ZMod M) - 1).val : ℤ)) = -1
          then ((x : ZMod M) - 1, (y : ZMod M) - 1) else ((x : ZMod M), (y : ZMod M) - 1)) ≠
          ((x : ZMod M), (y : ZMod M)) := by
        split_ifs <;> exact fun h ↦ hne (y : ZMod M) (congrArg Prod.snd h)
      simp only [hite, ↓reduceIte]
      rcases hxy.1 with h | h <;> [exact absurd (by linarith) h0; exact h.symm]
  have hV : ∀ x y : ℤ, torusVStep C (x, y) = G (x, y + 1) - G (x, y) := fun x y ↦ by
    have hxy := discreteHeight_local_steps hG x y
    have hstepH : G ((((x : ZMod M).val : ℤ) + 1), (((y : ZMod M) + 1).val : ℤ)) -
        G (((x : ZMod M).val : ℤ), (((y : ZMod M) + 1).val : ℤ)) =
        G (x + 1, y + 1) - G (x, y + 1) := by
      simpa using (quasiPeriodic_steps_congr hper1 hper2
        (x₁ := ((x : ZMod M).val : ℤ)) (x₂ := x)
        (y₁ := (((y + 1 : ℤ) : ZMod M).val : ℤ)) (y₂ := y + 1) (by simp) (by simp)).1
    have hstepV : G (((x : ZMod M).val : ℤ), ((y : ZMod M).val : ℤ) + 1) -
        G (((x : ZMod M).val : ℤ), ((y : ZMod M).val : ℤ)) = G (x, y + 1) - G (x, y) :=
      (quasiPeriodic_steps_congr hper1 hper2 (by simp) (by simp)).2
    have hne_pair : ∀ a b : ZMod M, ((x : ZMod M), a) ≠ ((x : ZMod M) - 1, b) :=
      fun _ _ h ↦ hne (x : ZMod M) (congrArg Prod.fst h).symm
    dsimp only [torusVStep, C, torusCoveringOfQuasiPeriodic, Equiv.coe_fn_mk]
    simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right]
    by_cases h1 : G ((((x : ZMod M).val : ℤ) + 1), (((y : ZMod M) + 1).val : ℤ)) -
        G (((x : ZMod M).val : ℤ), (((y : ZMod M) + 1).val : ℤ)) = 0
    · simp only [h1, ↓reduceIte, hne_pair]
      rcases hxy.2.1 with h0 | hm1; · exact h0.symm
      · exfalso; have := hxy.2.2; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : G (((x : ZMod M).val : ℤ), ((y : ZMod M).val : ℤ) + 1) -
          G (((x : ZMod M).val : ℤ), ((y : ZMod M).val : ℤ)) = -1
      · simp only [h2, ↓reduceIte]; linarith
      · simp only [h2, ↓reduceIte, hne_pair]
        rcases hxy.2.1 with h0 | hm1; · exact h0.symm
        · exact absurd (by linarith) h2
  have htel_x : ∀ x : ℤ, torusUnwrapHeight C (x, 0) = G (x, 0) - G (0, 0) := fun x ↦
    Int.induction_on x (by simp)
      (fun n ih ↦ by linarith [torusUnwrapHeight_step_fst hM C ((n : ℤ), 0), hH n 0])
      (fun n ih ↦ by
        have hs := torusUnwrapHeight_step_fst hM C (-(n : ℤ) - 1, 0)
        rw [hH, show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hs; linarith)
  rcases u with ⟨x, y⟩
  exact Int.induction_on y (htel_x x)
    (fun n ih ↦ by linarith [torusUnwrapHeight_step_snd C (x, (n : ℤ)), hV x n])
    (fun n ih ↦ by
      have hs := torusUnwrapHeight_step_snd C (x, -(n : ℤ) - 1)
      rw [hV, show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hs; linarith)

/-- Exact lozenge type counts of `torusCoveringOfQuasiPeriodic` in terms of `(Δ₁, Δ₂)`. -/
theorem typeCounts_torusCoveringOfQuasiPeriodic {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {Δ₁ Δ₂ : ℤ} {G : (ℤ × ℤ) → ℤ} (hG : IsDiscreteHeightOn Set.univ G)
    (hper1 : ∀ u, G (u.1 + (M : ℤ), u.2) = G u + Δ₁)
    (hper2 : ∀ u, G (u.1, u.2 + (M : ℤ)) = G u + Δ₂) :
    ((typeICount (torusCoveringOfQuasiPeriodic hG hper1 hper2) : ℕ) : ℤ) =
      (M : ℤ) * (Δ₁ + Δ₂) ∧
    ((typeIICount (torusCoveringOfQuasiPeriodic hG hper1 hper2) : ℕ) : ℤ) =
      (M : ℤ) * (-Δ₂) := by
  set C := torusCoveringOfQuasiPeriodic hG hper1 hper2
  obtain ⟨hp1, hp2⟩ := torusUnwrapHeight_periodic hM C (0, 0)
  rw [torusUnwrapHeight_torusCoveringOfQuasiPeriodic hM hG hper1 hper2,
    torusUnwrapHeight_torusCoveringOfQuasiPeriodic hM hG hper1 hper2] at hp1 hp2
  have h1 := hper1 (0, 0); have h2 := hper2 (0, 0); simp only [zero_add] at hp1 hp2 h1 h2
  obtain ⟨hd2, hd12⟩ := dvd_typeIICount_and_add hM C
  have hΔ1 : Δ₁ = (((typeICount C + typeIICount C) / M : ℕ) : ℤ) := by linarith
  have hΔ2 : Δ₂ = -((typeIICount C / M : ℕ) : ℤ) := by linarith
  have hc2 : ((typeIICount C : ℕ) : ℤ) = (M : ℤ) * (-Δ₂) := by
    rw [hΔ2, neg_neg]; exact_mod_cast (Nat.mul_div_cancel' hd2).symm
  have hc12 : ((typeICount C + typeIICount C : ℕ) : ℤ) = (M : ℤ) * Δ₁ := by
    rw [hΔ1]; exact_mod_cast (Nat.mul_div_cancel' hd12).symm
  push_cast at hc12; exact ⟨by linarith, hc2⟩

/-- Quasi-periodic McShane extension of a discrete height function on `latticeBox 0 0 L` to a
global quasi-periodic discrete height function of period `M` with increments `(Δ₁, Δ₂)`. -/
theorem exists_quasiPeriodic_extension {L M : ℕ} {Δ₁ Δ₂ : ℤ} {g : (ℤ × ℤ) → ℤ}
    (hcond : ∀ u ∈ latticeBox 0 0 L, ∀ v ∈ latticeBox 0 0 L, ∀ k₁ k₂ : ℤ,
      g u - g v ≤ k₁ * Δ₁ + k₂ * Δ₂ +
        discreteAsymGauge (u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)))) :
    ∃ G : (ℤ × ℤ) → ℤ, IsDiscreteHeightOn Set.univ G ∧
      (∀ u, G (u.1 + (M : ℤ), u.2) = G u + Δ₁) ∧
      (∀ u, G (u.1, u.2 + (M : ℤ)) = G u + Δ₂) ∧
      (∀ u ∈ latticeBox 0 0 L, G u = g u) := by
  let S : (ℤ × ℤ) → Set ℤ := fun u ↦
    {z : ℤ | ∃ v ∈ latticeBox 0 0 L, ∃ k₁ k₂ : ℤ,
      z = g v + k₁ * Δ₁ + k₂ * Δ₂ +
        discreteAsymGauge (u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)))}
  have h0_mem : (0, 0) ∈ latticeBox 0 0 L := by rw [mem_latticeBox]; omega
  have hne : ∀ u, (S u).Nonempty := fun u ↦
    ⟨g (0, 0) + discreteAsymGauge u, (0, 0), h0_mem, 0, 0, by
      simp only [zero_mul, add_zero]; congr 2; ext <;> simp⟩
  have hbdd : ∀ u, BddBelow (S u) := fun u ↦
    ⟨g (0, 0) - discreteAsymGauge ((0, 0) - u), by
      rintro z ⟨v, hv, k₁, k₂, rfl⟩
      have h1 := hcond (0, 0) h0_mem v hv k₁ k₂
      have htri := discreteAsymGauge_add_le ((0, 0) - u) (u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)))
      rw [show ((0, 0) - u) + (u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ))) =
        (0, 0) - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)) by ext <;> (simp; ring)] at htri
      linarith⟩
  let G : (ℤ × ℤ) → ℤ := fun u ↦ sInf (S u)
  have hG_mem : ∀ u, G u ∈ S u := fun u ↦ int_csInf_mem (hne u) (hbdd u)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · rw [isDiscreteHeightOn_univ_iff_sub_le_discreteAsymGauge]
    intro u w; rcases hG_mem w with ⟨v, hv, k₁, k₂, hGw⟩
    have hle := csInf_le (hbdd u) ⟨v, hv, k₁, k₂, rfl⟩
    have htri := discreteAsymGauge_add_le (u - w) (w - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)))
    rw [show (u - w) + (w - v - (k₁ * (M : ℤ), k₂ * (M : ℤ))) =
      u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)) by ext <;> (simp; ring)] at htri
    linarith
  · intro u; refine le_antisymm ?_ ?_
    · rcases hG_mem u with ⟨v, hv, k₁, k₂, hGu⟩
      have hle := csInf_le (hbdd (u.1 + (M : ℤ), u.2)) ⟨v, hv, k₁ + 1, k₂, rfl⟩
      rw [show (u.1 + (M : ℤ), u.2) - v - ((k₁ + 1) * (M : ℤ), k₂ * (M : ℤ)) =
        u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)) from Prod.ext (by simp; ring) (by simp)] at hle
      linarith
    · rcases hG_mem (u.1 + (M : ℤ), u.2) with ⟨v, hv, k₁, k₂, hGu⟩
      have hle := csInf_le (hbdd u) ⟨v, hv, k₁ - 1, k₂, rfl⟩
      rw [show u - v - ((k₁ - 1) * (M : ℤ), k₂ * (M : ℤ)) = (u.1 + (M : ℤ), u.2) - v -
        (k₁ * (M : ℤ), k₂ * (M : ℤ)) from Prod.ext (by simp; ring) (by simp)] at hle; linarith
  · intro u; refine le_antisymm ?_ ?_
    · rcases hG_mem u with ⟨v, hv, k₁, k₂, hGu⟩
      have hle := csInf_le (hbdd (u.1, u.2 + (M : ℤ))) ⟨v, hv, k₁, k₂ + 1, rfl⟩
      rw [show (u.1, u.2 + (M : ℤ)) - v - (k₁ * (M : ℤ), (k₂ + 1) * (M : ℤ)) =
        u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ)) from Prod.ext (by simp) (by simp; ring)] at hle
      linarith
    · rcases hG_mem (u.1, u.2 + (M : ℤ)) with ⟨v, hv, k₁, k₂, hGu⟩
      have hle := csInf_le (hbdd u) ⟨v, hv, k₁, k₂ - 1, rfl⟩
      rw [show u - v - (k₁ * (M : ℤ), (k₂ - 1) * (M : ℤ)) = (u.1, u.2 + (M : ℤ)) - v -
        (k₁ * (M : ℤ), k₂ * (M : ℤ)) from Prod.ext (by simp) (by simp; ring)] at hle; linarith
  · intro u hu; refine le_antisymm ?_ (le_csInf (hne u) fun z ⟨v, hv, k₁, k₂, hz⟩ ↦ by
      subst hz; linarith [hcond u hu v hv k₁ k₂])
    refine csInf_le (hbdd u) ⟨u, hu, 0, 0, ?_⟩
    simp only [zero_mul, add_zero, sub_self]
    rw [show (0 : ℤ × ℤ) - (0, 0) = (0 : ℤ × ℤ) by ext <;> simp, discreteAsymGauge_zero]; ring

private lemma quasiPeriodic_cond_of_liquid {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle)
    {L K : ℕ} {δ : ℝ} {H : (ℤ × ℤ) → ℤ}
    (hHdisc : IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H)
    (hHclose : ∀ u ∈ latticeBox 0 0 L,
      |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ))
    (hK_ge : 2 * δ * (L : ℝ) + 2 ≤ min (1 - p.1) (min (-p.2) (p.1 + p.2)) * (K : ℝ)) :
    ∀ u ∈ latticeBox 0 0 L, ∀ v ∈ latticeBox 0 0 L, ∀ k₁ k₂ : ℤ,
      H u - H v ≤ k₁ * ⌊((L + K : ℕ) : ℝ) * p.1⌋ + k₂ * ⌊((L + K : ℕ) : ℝ) * p.2⌋ +
        discreteAsymGauge (u - v - (k₁ * ((L + K : ℕ) : ℤ), k₂ * ((L + K : ℕ) : ℤ))) := by
  set M : ℕ := L + K; set η : ℝ := min (1 - p.1) (min (-p.2) (p.1 + p.2))
  have hp_mem := mem_liquidSlopeTriangle.mp hp
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set Δ₁ : ℤ := ⌊(M : ℝ) * p.1⌋; set Δ₂ : ℤ := ⌊(M : ℝ) * p.2⌋
  have hΔ1_le := Int.floor_le ((M : ℝ) * p.1); have hΔ1_ge := Int.sub_one_lt_floor ((M : ℝ) * p.1)
  have hΔ2_le := Int.floor_le ((M : ℝ) * p.2); have hΔ2_ge := Int.sub_one_lt_floor ((M : ℝ) * p.2)
  intro u hu v hv k₁ k₂
  by_cases hk : k₁ = 0 ∧ k₂ = 0
  · rcases hk with ⟨rfl, rfl⟩
    simp only [zero_mul, add_zero, zero_add]; rw [show u - v - (0, 0) = u - v by ext <;> simp]
    rw [coe_latticeBox, isDiscreteHeightOn_box_iff_sub_le_discreteAsymGauge] at hHdisc
    exact hHdisc u (by rw [← coe_latticeBox]; exact Finset.mem_coe.mpr hu)
      v (by rw [← coe_latticeBox]; exact Finset.mem_coe.mpr hv)
  · suffices hreal : ((H u - H v : ℤ) : ℝ) ≤
        ((k₁ * Δ₁ + k₂ * Δ₂ +
          discreteAsymGauge (u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ))) : ℤ) : ℝ) by exact_mod_cast hreal
    set w : ℤ × ℤ := u - v - (k₁ * (M : ℤ), k₂ * (M : ℤ))
    have hgauge_cast : ((discreteAsymGauge w : ℤ) : ℝ) =
        asymmetricSlopeGauge ((w.1 : ℝ), (w.2 : ℝ)) := by
      have h := discreteAsymGauge_cast_eq_asymmetricSlopeGauge w (0, 0)
      rw [show w - (0, 0) = w by ext <;> simp] at h
      simpa [toShiftedReal_def, Prod.mk_sub_mk, sub_sub_sub_cancel_right] using h
    have hliq := discreteAsymGauge_sub_inner_ge_of_liquid hp ((w.1 : ℝ), (w.2 : ℝ))
    set m : ℝ := max |(k₁ : ℝ)| |(k₂ : ℝ)|
    have hm1 : 1 ≤ m := by
      by_cases hk1 : k₁ = 0
      · exact le_trans (by exact_mod_cast Int.one_le_abs (fun h ↦ hk ⟨hk1, h⟩)) (le_max_right _ _)
      · exact le_trans (by exact_mod_cast Int.one_le_abs hk1) (le_max_left _ _)
    have hclose_u := abs_le.mp (hHclose u hu); have hclose_v := abs_le.mp (hHclose v hv)
    rw [mem_latticeBox] at hu hv
    have huv1 : |(u.1 : ℝ) - (v.1 : ℝ)| ≤ (L : ℝ) := abs_le.mpr
      ⟨by exact_mod_cast (by omega : -(L : ℤ) ≤ u.1 - v.1),
       by exact_mod_cast (by omega : u.1 - v.1 ≤ (L : ℤ))⟩
    have huv2 : |(u.2 : ℝ) - (v.2 : ℝ)| ≤ (L : ℝ) := abs_le.mpr
      ⟨by exact_mod_cast (by omega : -(L : ℤ) ≤ u.2 - v.2),
       by exact_mod_cast (by omega : u.2 - v.2 ≤ (L : ℤ))⟩
    have hw1 : (w.1 : ℝ) = (u.1 : ℝ) - (v.1 : ℝ) - (k₁ : ℝ) * (M : ℝ) := by
      simp only [w, Prod.fst_sub, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hw2 : (w.2 : ℝ) = (u.2 : ℝ) - (v.2 : ℝ) - (k₂ : ℝ) * (M : ℝ) := by
      simp only [w, Prod.snd_sub, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hw_ge : m * (K : ℝ) ≤ max |(w.1 : ℝ)| |(w.2 : ℝ)| := by
      have h1 : |(k₁ : ℝ)| * (M : ℝ) - (L : ℝ) ≤ |(w.1 : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub ((k₁ : ℝ) * (M : ℝ)) ((u.1 : ℝ) - (v.1 : ℝ))
        rw [abs_sub_comm ((k₁ : ℝ) * (M : ℝ)) ((u.1 : ℝ) - (v.1 : ℝ)), ← hw1, abs_mul,
          abs_of_nonneg hM_nn] at htri; linarith
      have h2 : |(k₂ : ℝ)| * (M : ℝ) - (L : ℝ) ≤ |(w.2 : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub ((k₂ : ℝ) * (M : ℝ)) ((u.2 : ℝ) - (v.2 : ℝ))
        rw [abs_sub_comm ((k₂ : ℝ) * (M : ℝ)) ((u.2 : ℝ) - (v.2 : ℝ)), ← hw2, abs_mul,
          abs_of_nonneg hM_nn] at htri; linarith
      have hmK : m * (K : ℝ) ≤ m * (M : ℝ) - (L : ℝ) := by
        have hM_eq : (M : ℝ) = (L : ℝ) + (K : ℝ) := by exact_mod_cast rfl
        nlinarith [Nat.cast_nonneg (α := ℝ) L]
      rcases le_total |(k₁ : ℝ)| |(k₂ : ℝ)| with hle | hle
      · rw [show m = |(k₂ : ℝ)| from max_eq_right hle] at hmK ⊢
        exact hmK.trans (h2.trans (le_max_right _ _))
      · rw [show m = |(k₁ : ℝ)| from max_eq_left hle] at hmK ⊢
        exact hmK.trans (h1.trans (le_max_left _ _))
    have herr1' : (k₁ : ℝ) * ((M : ℝ) * p.1 - (Δ₁ : ℝ)) ≤ m := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      have h1 : |(M : ℝ) * p.1 - (Δ₁ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
        (by rw [mul_one]; exact le_max_left _ _)
    have herr2' : (k₂ : ℝ) * ((M : ℝ) * p.2 - (Δ₂ : ℝ)) ≤ m := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      have h2 : |(M : ℝ) * p.2 - (Δ₂ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans
        (by rw [mul_one]; exact le_max_right _ _)
    have hlin := mul_le_mul_of_nonneg_left hw_ge hη.le
    have hcomb : 2 * δ * (L : ℝ) + 2 * m ≤ η * (m * (K : ℝ)) := by
      have : 2 * δ * (L : ℝ) ≤ m * (2 * δ * (L : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
      nlinarith
    have hid : p.1 * (w.1 : ℝ) + p.2 * (w.2 : ℝ) =
        (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ)) - (p.1 * (v.1 : ℝ) + p.2 * (v.2 : ℝ)) -
        ((k₁ : ℝ) * ((M : ℝ) * p.1) + (k₂ : ℝ) * ((M : ℝ) * p.2)) := by rw [hw1, hw2]; ring
    have hd1 : (k₁ : ℝ) * ((M : ℝ) * p.1) - (k₁ : ℝ) * (Δ₁ : ℝ) =
        (k₁ : ℝ) * ((M : ℝ) * p.1 - (Δ₁ : ℝ)) := by ring
    have hd2 : (k₂ : ℝ) * ((M : ℝ) * p.2) - (k₂ : ℝ) * (Δ₂ : ℝ) =
        (k₂ : ℝ) * ((M : ℝ) * p.2 - (Δ₂ : ℝ)) := by ring
    push_cast; rw [hgauge_cast]; linarith

private lemma card_norm_boxHeights_near_liquid_le
    {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ L : ℕ in atTop,
      (Nat.card {g : latticeBox 0 0 L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧ H (0, 0) = 0 ∧
            IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ latticeBox 0 0 L,
              |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ)} : ℝ) ≤
        Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p + ε / 2)) := by
  have hp_mem := mem_liquidSlopeTriangle.mp hp
  set η := min (1 - p.1) (min (-p.2) (p.1 + p.2))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hcont_t : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ 2 * (lozengeSurfaceTension p + ε / 8)) 0 :=
    ((continuous_const.add continuous_id).pow 2 |>.mul continuous_const).continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcont_t.tendsto (ε / 4) (by linarith))
  obtain ⟨rσ, hrσ_pos, hrσ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp continuous_lozengeSurfaceTension.continuousAt.tendsto (ε / 16)
      (by linarith) : ∀ᶠ q in 𝓝 (swapSlope p), _)
  set δ := min (r * η / 6) 1
  refine ⟨δ, lt_min (by positivity) one_pos, ?_⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (eventually_torusFixedCount_log_le_surfaceTension (ε := ε / 16) (by linarith))
  obtain ⟨L₁, hL₁⟩ := exists_nat_gt (max (max (M₀ : ℝ) 2)
    (max (4 / η) (max (8 / rσ) (16 / (r * η)))))
  refine Filter.eventually_atTop.mpr ⟨L₁, fun L hL ↦ ?_⟩
  have hL_gt : max (max (M₀ : ℝ) 2) (max (4 / η) (max (8 / rσ) (16 / (r * η)))) < (L : ℝ) :=
    lt_of_lt_of_le hL₁ (Nat.cast_le.mpr hL)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    linarith [lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL_gt]
  set K : ℕ := Nat.ceil ((2 * δ * (L : ℝ) + 2) / η) + 2; set M : ℕ := L + K
  have hM_ge2 : 2 ≤ M := by have : 2 ≤ K := Nat.le_add_left _ _; omega
  have hM_ge_M0 : M₀ ≤ M := by
    have : M₀ < L := by
      exact_mod_cast lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hL_gt
    omega
  have : NeZero M := ⟨by omega⟩; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set Δ₁ : ℤ := ⌊(M : ℝ) * p.1⌋; set Δ₂ : ℤ := ⌊(M : ℝ) * p.2⌋
  have hΔ1_le := Int.floor_le ((M : ℝ) * p.1); have hΔ1_ge := Int.sub_one_lt_floor ((M : ℝ) * p.1)
  have hΔ2_le := Int.floor_le ((M : ℝ) * p.2); have hΔ2_ge := Int.sub_one_lt_floor ((M : ℝ) * p.2)
  have hM_ge_L : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_add_right L K
  have hMη : 4 < (M : ℝ) * η := by
    have h4η := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hL_gt
    have := (div_lt_iff₀ hη).mp h4η; nlinarith
  have hΔ12_nonneg : 0 ≤ Δ₁ + Δ₂ := by
    have : η ≤ p.1 + p.2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast (show (0 : ℝ) < (Δ₁ : ℝ) + (Δ₂ : ℝ) by nlinarith).le
  have hΔ2_nonpos : Δ₂ ≤ 0 := by
    have : η ≤ -p.2 := le_trans (min_le_right _ _) (min_le_left _ _)
    exact_mod_cast (show (Δ₂ : ℝ) ≤ 0 by nlinarith)
  set c₁ : ℕ := M * (Δ₁ + Δ₂).toNat; set c₂ : ℕ := M * (-Δ₂).toNat
  let BoxS := {g : latticeBox 0 0 L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧ H (0, 0) = 0 ∧
      IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox 0 0 L,
        |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ)}
  let TorS := {C : TorusDimerCovering M // typeICount C = c₁ ∧ typeIICount C = c₂}
  have hK_ge : 2 * δ * (L : ℝ) + 2 ≤ η * (K : ℝ) := by
    linarith [(div_le_iff₀ hη).mp (le_trans (Nat.le_ceil _)
      (by exact_mod_cast Nat.le_add_right _ 2 : (Nat.ceil _ : ℝ) ≤ (K : ℝ)))]
  have hex : ∀ g : BoxS, ∃ C : TorS,
      ∀ u : latticeBox 0 0 L, torusUnwrapHeight C.1 u.1 = g.1 u := by
    rintro ⟨g, H, hHg, hH0, hHdisc, hHclose⟩
    obtain ⟨G, hG, hper1, hper2, hGeq⟩ :=
      exists_quasiPeriodic_extension (quasiPeriodic_cond_of_liquid hp hHdisc hHclose hK_ge)
    let C := torusCoveringOfQuasiPeriodic hG hper1 hper2
    have hcounts := typeCounts_torusCoveringOfQuasiPeriodic hM_ge2 hG hper1 hper2
    refine ⟨⟨C, by exact_mod_cast (show ((typeICount C : ℕ) : ℤ) = ((c₁ : ℕ) : ℤ) by
      rw [hcounts.1]; simp only [c₁, Nat.cast_mul, Int.toNat_of_nonneg hΔ12_nonneg]; rfl),
      by exact_mod_cast (show ((typeIICount C : ℕ) : ℤ) = ((c₂ : ℕ) : ℤ) by
      rw [hcounts.2]; simp only [c₂, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ -Δ₂)]; rfl)⟩,
      fun u ↦ by
        dsimp only; rw [torusUnwrapHeight_torusCoveringOfQuasiPeriodic hM_ge2 hG hper1 hper2,
          hGeq u.1 u.2, hGeq (0, 0) (by rw [mem_latticeBox]; omega), hH0, sub_zero, hHg u]⟩
  choose Φ hΦ using hex
  have hcard_le : Nat.card BoxS ≤ torusFixedCount M c₁ c₂ := by
    rw [torusFixedCount_of_neZero, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Φ fun g₁ g₂ heq ↦
      Subtype.ext (funext fun u ↦ by rw [← hΦ g₁ u, ← hΦ g₂ u, heq])
  by_cases hzero : torusFixedCount M c₁ c₂ = 0
  · rw [show (Nat.card BoxS : ℝ) = 0 by
      exact_mod_cast Nat.eq_zero_of_le_zero (hzero ▸ hcard_le)]; positivity
  · have hpos : 0 < torusFixedCount M c₁ c₂ := Nat.pos_of_ne_zero hzero
    have hlog := hM₀ M hM_ge_M0 c₁ c₂ hpos
    have hslope_dist : dist (1 - (c₁ : ℝ) / ((M : ℝ) ^ 2), -((c₂ : ℝ) / ((M : ℝ) ^ 2)))
        (swapSlope p) < rσ := by
      have hc1_r : (c₁ : ℝ) = (M : ℝ) * ((Δ₁ : ℝ) + (Δ₂ : ℝ)) := by
        exact_mod_cast (show ((c₁ : ℕ) : ℤ) = (M : ℤ) * (Δ₁ + Δ₂) by
          simp only [c₁, Nat.cast_mul, Int.toNat_of_nonneg hΔ12_nonneg])
      have hc2_r : (c₂ : ℝ) = (M : ℝ) * (-(Δ₂ : ℝ)) := by
        exact_mod_cast (show ((c₂ : ℕ) : ℤ) = (M : ℤ) * (-Δ₂) by
          simp only [c₂, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ -Δ₂)])
      have h1_eq : 1 - (c₁ : ℝ) / ((M : ℝ) ^ 2) - (swapSlope p).1 =
          (((M : ℝ) * p.1 - (Δ₁ : ℝ)) + ((M : ℝ) * p.2 - (Δ₂ : ℝ))) / (M : ℝ) := by
        rw [hc1_r, swapSlope_fst]; field_simp; ring
      have h2_eq : -((c₂ : ℝ) / ((M : ℝ) ^ 2)) - (swapSlope p).2 =
          ((Δ₂ : ℝ) - (M : ℝ) * p.2) / (M : ℝ) := by rw [hc2_r, swapSlope_snd]; field_simp
      have hM_rσ : 8 / rσ < (M : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_gt) hM_ge_L
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, h1_eq, abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
        have : |((M : ℝ) * p.1 - (Δ₁ : ℝ)) + ((M : ℝ) * p.2 - (Δ₂ : ℝ))| ≤ 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        linarith [(div_lt_iff₀ hrσ_pos).mp hM_rσ]
      · rw [Real.dist_eq, h2_eq, abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
        have : |(Δ₂ : ℝ) - (M : ℝ) * p.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith [(div_lt_iff₀ hrσ_pos).mp hM_rσ]
    have hσ_near : lozengeSurfaceTension
        (1 - (c₁ : ℝ) / ((M : ℝ) ^ 2), -((c₂ : ℝ) / ((M : ℝ) ^ 2))) <
        lozengeSurfaceTension p + ε / 16 := by
      have h := hrσ hslope_dist; rw [lozengeSurfaceTension_swapSlope, Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hK_ratio : (K : ℝ) / (L : ℝ) < r := by
      have hceil_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 * δ * (L : ℝ) + 2) / η by positivity)
      have hK_lt : (K : ℝ) < (2 * δ * (L : ℝ) + 2) / η + 3 := by
        have : (K : ℝ) = (Nat.ceil ((2 * δ * (L : ℝ) + 2) / η) : ℝ) + 2 := by exact_mod_cast rfl
        linarith
      have hδ_le : δ ≤ r * η / 6 := min_le_left _ _; have hrη : 0 < r * η := mul_pos hr_pos hη
      have hL_rη : 16 < r * η * (L : ℝ) := by
        linarith [(div_lt_iff₀ hrη).mp (lt_of_le_of_lt
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_gt)]
      rw [div_lt_iff₀ hL_pos]
      have h2δL : 2 * δ * (L : ℝ) / η ≤ r * (L : ℝ) / 3 := by rw [div_le_iff₀ hη]; nlinarith
      have hconst : 2 / η + 3 < 2 * r * (L : ℝ) / 3 := by
        have hη_le1 : η ≤ 1 := le_trans (min_le_left _ _) (by linarith)
        have hnum : (2 + 3 * η) / η < 2 * r * (L : ℝ) / 3 := by rw [div_lt_iff₀ hη]; nlinarith
        rwa [show (2 + 3 * η) / η = 2 / η + 3 by field_simp] at hnum
      linarith [show (2 * δ * (L : ℝ) + 2) / η + 3 = 2 * δ * (L : ℝ) / η + (2 / η + 3) by ring]
    have hM_ratio_bound : (1 + (K : ℝ) / (L : ℝ)) ^ 2 * (lozengeSurfaceTension p + ε / 8) <
        lozengeSurfaceTension p + ε / 2 := by
      have h := hr (show dist ((K : ℝ) / (L : ℝ)) 0 < r by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hK_ratio)
      rw [Real.dist_eq] at h; have h0 := (abs_lt.mp h).2
      simp only [add_zero, one_pow, one_mul] at h0; linarith
    have hlog_M : Real.log (torusFixedCount M c₁ c₂ : ℝ) ≤
        ((M : ℝ) ^ 2) * (lozengeSurfaceTension p + ε / 8) := by
      have h1 : Real.log (torusFixedCount M c₁ c₂ : ℝ) / ((M : ℝ) ^ 2) ≤
          lozengeSurfaceTension p + ε / 8 := by
        linarith [show (1 / ((M : ℝ) ^ 2)) * Real.log (torusFixedCount M c₁ c₂ : ℝ) =
          Real.log (torusFixedCount M c₁ c₂ : ℝ) / ((M : ℝ) ^ 2) by ring]
      linarith [(div_le_iff₀ (show (0 : ℝ) < (M : ℝ) ^ 2 by positivity)).mp h1]
    have hM_sq_eq : (M : ℝ) ^ 2 = (L : ℝ) ^ 2 * (1 + (K : ℝ) / (L : ℝ)) ^ 2 := by
      rw [show (M : ℝ) = (L : ℝ) * (1 + (K : ℝ) / (L : ℝ)) by
        have : (M : ℝ) = (L : ℝ) + (K : ℝ) := by exact_mod_cast rfl
        field_simp; linarith, mul_pow]
    calc (Nat.card BoxS : ℝ)
        ≤ (torusFixedCount M c₁ c₂ : ℝ) := by exact_mod_cast hcard_le
      _ = Real.exp (Real.log (torusFixedCount M c₁ c₂ : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p + ε / 2)) :=
          Real.exp_le_exp.mpr (hlog_M.trans (by
            rw [hM_sq_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left hM_ratio_bound.le (sq_nonneg (L : ℝ))))

private lemma eq_of_zero_one_step_decide {L : ℕ} {f₁ f₂ : ℕ → ℤ}
    (h0 : f₁ 0 = f₂ 0)
    (hs₁ : ∀ i < L, f₁ (i + 1) - f₁ i = 0 ∨ f₁ (i + 1) - f₁ i = 1)
    (hs₂ : ∀ i < L, f₂ (i + 1) - f₂ i = 0 ∨ f₂ (i + 1) - f₂ i = 1)
    (hdec : ∀ i : Fin L, decide (f₁ (i.1 + 1) - f₁ i.1 = 1) = decide (f₂ (i.1 + 1) - f₂ i.1 = 1)) :
    ∀ k ≤ L, f₁ k = f₂ k := by
  intro k; induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk; have hk' : k < L := Nat.lt_of_succ_le hk
    have hih := ih (Nat.le_of_succ_le hk); have hd := hdec ⟨k, hk'⟩
    rcases hs₁ k hk' with h1 | h1 <;> rcases hs₂ k hk' with h2 | h2 <;> simp_all <;> omega

private lemma box_local_steps {L : ℕ} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H) :
    (∀ x y : ℕ, x < L → y ≤ L →
      H ((x : ℤ) + 1, (y : ℤ)) - H ((x : ℤ), (y : ℤ)) = 0 ∨
      H ((x : ℤ) + 1, (y : ℤ)) - H ((x : ℤ), (y : ℤ)) = 1) ∧
    (∀ x y : ℕ, x ≤ L → y < L →
      H ((x : ℤ), (y : ℤ)) - H ((x : ℤ), (y : ℤ) + 1) = 0 ∨
      H ((x : ℤ), (y : ℤ)) - H ((x : ℤ), (y : ℤ) + 1) = 1) ∧
    (∀ x y : ℕ, x < L → y < L →
      H ((x : ℤ) + 1, (y : ℤ) + 1) - H ((x : ℤ), (y : ℤ)) = 0 ∨
      H ((x : ℤ) + 1, (y : ℤ) + 1) - H ((x : ℤ), (y : ℤ)) = 1) := by
  rw [isDiscreteHeightOn_iff] at hH
  have hmem : ∀ a b : ℤ, 0 ≤ a → a ≤ L → 0 ≤ b → b ≤ L →
      (a, b) ∈ (latticeBox 0 0 L : Set (ℤ × ℤ)) := fun a b _ _ _ _ ↦ by
    rw [Finset.mem_coe, mem_latticeBox]; omega
  refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
  · simpa [Prod.mk_add_mk] using (hH _ (hmem x y (by omega) (by omega) (by omega) (by omega))).1
      (by simpa [Prod.mk_add_mk] using hmem (x + 1) y (by omega) (by omega) (by omega) (by omega))
  · simpa [Prod.mk_add_mk] using
      (hH _ (hmem x (y + 1) (by omega) (by omega) (by omega) (by omega))).2.1
      (by simpa [Prod.mk_add_mk] using hmem x y (by omega) (by omega) (by omega) (by omega))
  · simpa [Prod.mk_add_mk] using (hH _ (hmem x y (by omega) (by omega) (by omega) (by omega))).2.2
      (by simpa [Prod.mk_add_mk] using
        hmem (x + 1) (y + 1) (by omega) (by omega) (by omega) (by omega))

private lemma card_norm_boxHeights_near_boundary_le
    {p : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle \ liquidSlopeTriangle) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ L : ℕ in atTop,
      (Nat.card {g : latticeBox 0 0 L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧ H (0, 0) = 0 ∧
            IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ latticeBox 0 0 L,
              |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ)} : ℝ) ≤
        Real.exp (((L : ℝ) ^ 2) * (ε / 2)) := by
  classical
  set x : ℝ := min (Real.exp (ε / 24) - 1) 1
  have hx0 : 0 < x :=
    lt_min (by linarith [Real.add_one_lt_exp (show ε / 24 ≠ 0 by linarith)]) one_pos
  have hx1 : x ≤ 1 := min_le_right _ _
  have hlog1x : Real.log (1 + x) ≤ ε / 24 :=
    (Real.log_le_log (by linarith) (by linarith [min_le_left (Real.exp (ε / 24) - 1) 1])).trans
      (Real.log_exp _).le
  have hlog_inv_nonneg : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx0).mpr hx1)
  set δ : ℝ := min (ε / (72 * (Real.log (1 / x) + 1))) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  have hrate : 3 * (Real.log (1 + x) + 3 * δ * Real.log (1 / x)) ≤ 3 * ε / 8 := by
    have hδ_le : δ ≤ ε / (72 * (Real.log (1 / x) + 1)) := min_le_left _ _
    have hpos : 0 < Real.log (1 / x) + 1 := by linarith
    have h1 : 3 * δ * Real.log (1 / x) ≤ ε / 24 :=
      (show 3 * δ * Real.log (1 / x) ≤ 3 * (ε / (72 * (Real.log (1 / x) + 1))) *
        (Real.log (1 / x) + 1) by nlinarith).trans_eq (by field_simp; ring)
    linarith
  obtain ⟨L₁, hL₁⟩ := exists_nat_gt (max (max (2 / δ) 4) ((48 * (Real.log 2 + 1)) / ε))
  refine Filter.eventually_atTop.mpr ⟨L₁, fun L hL ↦ ?_⟩
  have hL_gt : max (max (2 / δ) 4) ((48 * (Real.log 2 + 1)) / ε) < (L : ℝ) :=
    lt_of_lt_of_le hL₁ (Nat.cast_le.mpr hL)
  have hL4 : 4 < (L : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL_gt
  set m : ℕ := Nat.floor (2 * δ * (L : ℝ))
  have hm_le : (m : ℝ) ≤ 2 * δ * (L : ℝ) := Nat.floor_le (by positivity)
  have hfl_eq : ⌊2 * δ * (L : ℝ)⌋ = (m : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hm_le, Nat.lt_floor_add_one _⟩
  let StepType := {f : Fin (L + 1) → ℤ // f 0 = 0 ∧
    (∀ i : Fin L, f i.succ - f i.castSucc = 0 ∨ f i.succ - f i.castSucc = 1) ∧
    f (Fin.last L) ≤ (m : ℤ)}
  let BoxS := {g : latticeBox 0 0 L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧ H (0, 0) = 0 ∧
      IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox 0 0 L,
        |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ)}
  have hBox_card : Nat.card BoxS ≤
    2 ^ (2 * L) * (Nat.ceil ((1 + x) ^ L / x ^ m)) ^ (2 * L + 1) := by
    have hcase : p.1 = 1 ∨ p.2 = 0 ∨ p.1 + p.2 = 0 := by
      rcases hp with ⟨h1, h2⟩
      rw [mem_closedSlopeTriangle] at h1; rw [mem_liquidSlopeTriangle] at h2
      by_contra hnot; push Not at hnot; rcases hnot with ⟨hn1, hn2, hn3⟩
      have := lt_of_le_of_ne h1.2.1 hn1; have := lt_of_le_of_ne h1.2.2.2.1 hn2
      have := lt_of_le_of_ne h1.2.2.2.2 (Ne.symm hn3)
      exact h2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hFinStep : Finite StepType := by
      have hbd : ∀ f : StepType, ∀ i : Fin (L + 1), 0 ≤ f.1 i ∧ f.1 i ≤ (i.1 : ℤ) := by
        rintro ⟨f, hf0, hst, _⟩ ⟨k, hk⟩
        induction k with
        | zero => dsimp only; rw [show (⟨0, hk⟩ : Fin (L + 1)) = 0 from rfl, hf0]; omega
        | succ k ih =>
          have hk' : k < L := Nat.lt_of_succ_lt_succ hk
          have h1 := hst ⟨k, hk'⟩; have hprev := ih (Nat.lt_succ_of_lt hk')
          have heq1 : (⟨k + 1, hk⟩ : Fin (L + 1)) = (⟨k, hk'⟩ : Fin L).succ := rfl
          have heq0 : (⟨k, Nat.lt_succ_of_lt hk'⟩ : Fin (L + 1)) = (⟨k, hk'⟩ : Fin L).castSucc :=
            rfl
          dsimp only at hprev ⊢; rw [heq1]; rw [heq0] at hprev; omega
      exact Finite.of_injective (fun f : StepType ↦ fun i : Fin (L + 1) ↦
        (⟨(f.1 i).toNat, by have := hbd f i; have := i.2; omega⟩ : Fin (L + 1))) fun f₁ f₂ hEq ↦
        Subtype.ext (funext fun i ↦ by
          have hv : (f₁.1 i).toNat = (f₂.1 i).toNat := congrArg Fin.val (congrFun hEq i)
          have := hbd f₁ i; have := hbd f₂ i; omega)
    let Enc := (Fin L → Bool × Bool) × (Fin (2 * L + 1) → StepType)
    have hEnc_card : Nat.card Enc ≤
        2 ^ (2 * L) * (Nat.ceil ((1 + x) ^ L / x ^ m)) ^ (2 * L + 1) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card,
        Fintype.card_bool, Nat.card_fin, Nat.card_fin,
        show (2 * 2) ^ L = 2 ^ (2 * L) by rw [pow_mul]; norm_num]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_monotone_steps_le L m hx0 hx1) _)
    refine le_trans ?_ hEnc_card
    have hleft_eq : ∀ {H₁ H₂ : (ℤ × ℤ) → ℤ}, H₁ (0, 0) = 0 → H₂ (0, 0) = 0 →
        IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H₁ →
        IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H₂ →
        (∀ i : Fin L, decide (-H₁ (0, (i.1 : ℤ) + 1) - (-H₁ (0, (i.1 : ℤ))) = 1) =
          decide (-H₂ (0, (i.1 : ℤ) + 1) - (-H₂ (0, (i.1 : ℤ))) = 1)) →
        ∀ k ≤ L, -H₁ (0, (k : ℤ)) = -H₂ (0, (k : ℤ)) := fun h01 h02 hd1 hd2 hdec ↦
      eq_of_zero_one_step_decide (L := L) (by simp [h01, h02])
        (fun i hi ↦ by
          have := (box_local_steps hd1).2.1 0 i (Nat.zero_le _) hi
          simp only [Nat.cast_zero] at this; push_cast; omega)
        (fun i hi ↦ by
          have := (box_local_steps hd2).2.1 0 i (Nat.zero_le _) hi
          simp only [Nat.cast_zero] at this; push_cast; omega) hdec
    have hbot_eq : ∀ {H₁ H₂ : (ℤ × ℤ) → ℤ}, H₁ (0, 0) = 0 → H₂ (0, 0) = 0 →
        IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H₁ →
        IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H₂ →
        (∀ i : Fin L, decide (H₁ ((i.1 : ℤ) + 1, 0) - H₁ ((i.1 : ℤ), 0) = 1) =
          decide (H₂ ((i.1 : ℤ) + 1, 0) - H₂ ((i.1 : ℤ), 0) = 1)) →
        ∀ k ≤ L, H₁ ((k : ℤ), 0) = H₂ ((k : ℤ), 0) := fun h01 h02 hd1 hd2 hdec ↦
      eq_of_zero_one_step_decide (L := L) (by simp [h01, h02])
        (fun i hi ↦ by have := (box_local_steps hd1).1 i 0 hi (by omega); push_cast; exact this)
        (fun i hi ↦ by have := (box_local_steps hd2).1 i 0 hi (by omega); push_cast; exact this)
        hdec
    rcases hcase with hp1 | hp2 | hpsum
    · let Φ : BoxS → Enc := fun ⟨_, hEx⟩ ↦
        let H := Classical.choose hEx; have hspec := Classical.choose_spec hEx
        have hst := box_local_steps hspec.2.2.1
        (fun i ↦ (decide (-H (0, (i.1 : ℤ) + 1) - (-H (0, (i.1 : ℤ))) = 1), false),
         fun k ↦ if hk : k.1 ≤ L then
           ⟨fun i ↦ (i.1 : ℤ) - (H ((i.1 : ℤ), (k.1 : ℤ)) - H (0, (k.1 : ℤ))), by
             refine ⟨by simp, fun i ↦ ?_, ?_⟩
             · have h1 := hst.1 i.1 k.1 i.2 hk
               have heq : ((i.succ.1 : ℤ) - (H ((i.succ.1 : ℤ), (k.1 : ℤ)) - H (0, (k.1 : ℤ)))) -
                   ((i.castSucc.1 : ℤ) - (H ((i.castSucc.1 : ℤ), (k.1 : ℤ)) - H (0, (k.1 : ℤ)))) =
                   1 - (H ((i.1 : ℤ) + 1, (k.1 : ℤ)) - H ((i.1 : ℤ), (k.1 : ℤ))) := by
                 simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
               rw [heq]; rcases h1 with h | h <;> [right; left] <;> linarith
             · have hu := abs_le.mp (hspec.2.2.2 ((L : ℤ), (k.1 : ℤ))
                 (by rw [mem_latticeBox]; omega))
               have hv := abs_le.mp (hspec.2.2.2 (0, (k.1 : ℤ)) (by rw [mem_latticeBox]; omega))
               simp only [Fin.val_last, hp1, one_mul, Int.cast_zero, mul_zero, zero_add] at hu hv ⊢
               have := Int.le_floor.mpr (show
                 (((L : ℤ) - (H ((L : ℤ), (k.1 : ℤ)) - H (0, (k.1 : ℤ))) : ℤ) : ℝ) ≤
                   2 * δ * (L : ℝ) by push_cast at hu hv ⊢; linarith)
               omega⟩
         else ⟨fun _ ↦ 0, by simp⟩)
      refine Nat.card_le_card_of_injective Φ fun ⟨g₁, hEx₁⟩ ⟨g₂, hEx₂⟩ hEq ↦ ?_
      apply Subtype.ext; funext ⟨⟨a, b⟩, hab⟩; have hab' := mem_latticeBox.mp hab
      have h1 := Classical.choose_spec hEx₁; have h2 := Classical.choose_spec hEx₂
      have hble : b.toNat ≤ L := by omega
      have hl := hleft_eq h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        (fun i ↦ congrArg Prod.fst (congrFun (congrArg Prod.fst hEq) i)) b.toNat hble
      have hrow := congrFun (congrArg Prod.snd hEq) ⟨b.toNat, by omega⟩
      dsimp only [Φ] at hrow; simp only [hble, ↓reduceDIte] at hrow
      have hval := congrFun (congrArg Subtype.val hrow) ⟨a.toNat, by omega⟩
      dsimp only at hval
      rw [show (a.toNat : ℤ) = a by omega, show (b.toNat : ℤ) = b by omega] at hval
      rw [show (b.toNat : ℤ) = b by omega] at hl
      dsimp only; rw [← h1.1 ⟨(a, b), hab⟩, ← h2.1 ⟨(a, b), hab⟩]; dsimp only; linarith
    · let Φ : BoxS → Enc := fun ⟨_, hEx⟩ ↦
        let H := Classical.choose hEx; have hspec := Classical.choose_spec hEx
        have hst := box_local_steps hspec.2.2.1
        (fun i ↦ (decide (H ((i.1 : ℤ) + 1, 0) - H ((i.1 : ℤ), 0) = 1), false),
         fun k ↦ if hk : k.1 ≤ L then
           ⟨fun j ↦ H ((k.1 : ℤ), 0) - H ((k.1 : ℤ), (j.1 : ℤ)), by
             refine ⟨by simp, fun j ↦ ?_, ?_⟩
             · have heq : (H ((k.1 : ℤ), 0) - H ((k.1 : ℤ), (j.succ.1 : ℤ))) -
                   (H ((k.1 : ℤ), 0) - H ((k.1 : ℤ), (j.castSucc.1 : ℤ))) =
                   H ((k.1 : ℤ), (j.1 : ℤ)) - H ((k.1 : ℤ), (j.1 : ℤ) + 1) := by
                 simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
               rw [heq]; exact hst.2.1 k.1 j.1 hk j.2
             · have hu := abs_le.mp (hspec.2.2.2 ((k.1 : ℤ), 0) (by rw [mem_latticeBox]; omega))
               have hv := abs_le.mp (hspec.2.2.2 ((k.1 : ℤ), (L : ℤ))
                 (by rw [mem_latticeBox]; omega))
               simp only [Fin.val_last, hp2, zero_mul, add_zero] at hu hv ⊢
               have := Int.le_floor.mpr (show
                 ((H ((k.1 : ℤ), 0) - H ((k.1 : ℤ), (L : ℤ)) : ℤ) : ℝ) ≤ 2 * δ * (L : ℝ) by
                   push_cast; linarith)
               omega⟩
         else ⟨fun _ ↦ 0, by simp⟩)
      refine Nat.card_le_card_of_injective Φ fun ⟨g₁, hEx₁⟩ ⟨g₂, hEx₂⟩ hEq ↦ ?_
      apply Subtype.ext; funext ⟨⟨a, b⟩, hab⟩; have hab' := mem_latticeBox.mp hab
      have h1 := Classical.choose_spec hEx₁; have h2 := Classical.choose_spec hEx₂
      have hale : a.toNat ≤ L := by omega
      have hb_a := hbot_eq h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        (fun i ↦ congrArg Prod.fst (congrFun (congrArg Prod.fst hEq) i)) a.toNat hale
      have hcol := congrFun (congrArg Prod.snd hEq) ⟨a.toNat, by omega⟩
      dsimp only [Φ] at hcol; simp only [hale, ↓reduceDIte] at hcol
      have hval := congrFun (congrArg Subtype.val hcol) ⟨b.toNat, by omega⟩
      dsimp only at hval
      rw [show (a.toNat : ℤ) = a by omega, show (b.toNat : ℤ) = b by omega] at hval
      rw [show (a.toNat : ℤ) = a by omega] at hb_a
      dsimp only; rw [← h1.1 ⟨(a, b), hab⟩, ← h2.1 ⟨(a, b), hab⟩]; dsimp only; linarith
    · have hp2_eq : p.2 = -p.1 := by linarith
      let diagBase : Fin (2 * L + 1) → ℕ × ℕ := fun k ↦ if k.1 ≤ L then (k.1, 0) else (0, k.1 - L)
      let diagLen : Fin (2 * L + 1) → ℕ := fun k ↦ if k.1 ≤ L then L - k.1 else 2 * L - k.1
      let Φ : BoxS → Enc := fun ⟨_, hEx⟩ ↦
        let H := Classical.choose hEx; have hspec := Classical.choose_spec hEx
        have hst := box_local_steps hspec.2.2.1
        (fun i ↦ (decide (H ((i.1 : ℤ) + 1, 0) - H ((i.1 : ℤ), 0) = 1),
                  decide (-H (0, (i.1 : ℤ) + 1) - (-H (0, (i.1 : ℤ))) = 1)),
         fun k ↦
           let x₀ := (diagBase k).1; let y₀ := (diagBase k).2; let len := diagLen k
           ⟨fun t ↦ H (((x₀ + min t.1 len : ℕ) : ℤ), ((y₀ + min t.1 len : ℕ) : ℤ)) -
              H ((x₀ : ℤ), (y₀ : ℤ)), by
             have hlen_le : len ≤ L := by dsimp [len, diagLen]; split_ifs <;> omega
             have hx_end : x₀ + len ≤ L := by
               dsimp [x₀, len, diagBase, diagLen]; split_ifs <;> omega
             have hy_end : y₀ + len ≤ L := by
               dsimp [y₀, len, diagBase, diagLen]; split_ifs <;> omega
             refine ⟨by simp, fun t ↦ ?_, ?_⟩
             · dsimp only; simp only [Fin.val_succ, Fin.val_castSucc]
               by_cases ht : t.1 < len
               · rw [Nat.min_eq_left (by omega : t.1 + 1 ≤ len),
                   Nat.min_eq_left (by omega : t.1 ≤ len)]
                 have h1 := hst.2.2 (x₀ + t.1) (y₀ + t.1) (by omega) (by omega)
                 have heq : H (((x₀ + (t.1 + 1) : ℕ) : ℤ), ((y₀ + (t.1 + 1) : ℕ) : ℤ)) -
                     H ((x₀ : ℤ), (y₀ : ℤ)) -
                     (H (((x₀ + t.1 : ℕ) : ℤ), ((y₀ + t.1 : ℕ) : ℤ)) - H ((x₀ : ℤ), (y₀ : ℤ))) =
                     H (((x₀ + t.1 : ℕ) : ℤ) + 1, ((y₀ + t.1 : ℕ) : ℤ) + 1) -
                     H (((x₀ + t.1 : ℕ) : ℤ), ((y₀ + t.1 : ℕ) : ℤ)) := by push_cast; ring_nf
                 rw [heq]; exact h1
               · rw [Nat.min_eq_right (by omega : len ≤ t.1 + 1),
                   Nat.min_eq_right (by omega : len ≤ t.1), sub_self]; left; rfl
             · dsimp only; simp only [Fin.val_last, Nat.min_eq_right hlen_le]
               have hu := abs_le.mp (hspec.2.2.2 (((x₀ + len : ℕ) : ℤ), ((y₀ + len : ℕ) : ℤ))
                 (by rw [mem_latticeBox]; omega))
               have hv := abs_le.mp (hspec.2.2.2 ((x₀ : ℤ), (y₀ : ℤ))
                 (by rw [mem_latticeBox]; omega))
               have hlin_eq : p.1 * (((x₀ + len : ℕ) : ℤ) : ℝ) +
                   p.2 * (((y₀ + len : ℕ) : ℤ) : ℝ) =
                   p.1 * ((x₀ : ℤ) : ℝ) + p.2 * ((y₀ : ℤ) : ℝ) := by push_cast; rw [hp2_eq]; ring
               have := Int.le_floor.mpr (show
                 ((H (((x₀ + len : ℕ) : ℤ), ((y₀ + len : ℕ) : ℤ)) -
                   H ((x₀ : ℤ), (y₀ : ℤ)) : ℤ) : ℝ) ≤ 2 * δ * (L : ℝ) by
                     push_cast at hu hv hlin_eq ⊢; linarith)
               omega⟩)
      refine Nat.card_le_card_of_injective Φ fun ⟨g₁, hEx₁⟩ ⟨g₂, hEx₂⟩ hEq ↦ ?_
      apply Subtype.ext; funext ⟨⟨a, b⟩, hab⟩; have hab' := mem_latticeBox.mp hab
      have h1 := Classical.choose_spec hEx₁; have h2 := Classical.choose_spec hEx₂
      have hbot := hbot_eq h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        (fun i ↦ congrArg Prod.fst (congrFun (congrArg Prod.fst hEq) i))
      have hleft := hleft_eq h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        (fun i ↦ congrArg Prod.snd (congrFun (congrArg Prod.fst hEq) i))
      set a' := a.toNat; set b' := b.toNat
      have ha_eq : (a' : ℤ) = a := by omega
      have hb_eq : (b' : ℤ) = b := by omega
      dsimp only; rw [← h1.1 ⟨(a, b), hab⟩, ← h2.1 ⟨(a, b), hab⟩]; dsimp only
      by_cases hba : b' ≤ a'
      · have hdiag := congrFun (congrArg Subtype.val
          (congrFun (congrArg Prod.snd hEq) ⟨a' - b', by omega⟩)) ⟨b', by omega⟩
        dsimp only [Φ, diagBase, diagLen] at hdiag
        simp only [show a' - b' ≤ L by omega, ↓reduceIte,
          Nat.min_eq_left (by omega : b' ≤ L - (a' - b')),
          show a' - b' + b' = a' by omega, zero_add, Nat.cast_zero] at hdiag
        have := hbot (a' - b') (by omega); rw [← ha_eq, ← hb_eq]; linarith
      · have hdiag := congrFun (congrArg Subtype.val
          (congrFun (congrArg Prod.snd hEq) ⟨L + (b' - a'), by omega⟩)) ⟨a', by omega⟩
        dsimp only [Φ, diagBase, diagLen] at hdiag
        simp only [show ¬ (L + (b' - a') ≤ L) by omega, ↓reduceIte,
          Nat.min_eq_left (by omega : a' ≤ 2 * L - (L + (b' - a'))),
          show L + (b' - a') - L = b' - a' by omega,
          show b' - a' + a' = b' by omega, zero_add, Nat.cast_zero] at hdiag
        have := hleft (b' - a') (by omega); rw [← ha_eq, ← hb_eq]; linarith
  have hceil_le : (Nat.ceil ((1 + x) ^ L / x ^ m) : ℝ) ≤ 2 * ((1 + x) ^ L / x ^ m) := by
    have hge1 : 1 ≤ (1 + x) ^ L / x ^ m :=
      (one_le_div (pow_pos hx0 m)).mpr ((pow_le_pow_left₀ hx0.le hx1 m).trans
        (by rw [one_pow]; exact one_le_pow₀ (by linarith)))
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (1 + x) ^ L / x ^ m)]
  have hlog_step : Real.log (2 * ((1 + x) ^ L / x ^ m)) ≤
      Real.log 2 + (L : ℝ) * (Real.log (1 + x) + 2 * δ * Real.log (1 / x)) := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have hneg : (m : ℝ) * Real.log (1 / x) = -((m : ℝ) * Real.log x) := by
      rw [Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub]; ring
    linarith [mul_le_mul_of_nonneg_right hm_le hlog_inv_nonneg]
  have hbound_real : (2 : ℝ) ^ (2 * L) * (Nat.ceil ((1 + x) ^ L / x ^ m) : ℝ) ^ (2 * L + 1) ≤
      Real.exp (((L : ℝ) ^ 2) * (ε / 2)) := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le _) (by positivity)).trans ?_
    rw [← Real.exp_log (by positivity : 0 < (2 : ℝ) ^ (2 * L) *
      (2 * ((1 + x) ^ L / x ^ m)) ^ (2 * L + 1))]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast
    have h2L1 : (2 * (L : ℝ) + 1) ≤ 3 * (L : ℝ) := by linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hL_eps' := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hL_gt)
    have hlin : 2 * (L : ℝ) * Real.log 2 + (2 * (L : ℝ) + 1) * Real.log 2 ≤
        (L : ℝ) ^ 2 * (ε / 8) := by
      have h7 := mul_le_mul_of_nonneg_left (show 6 * (Real.log 2 + 1) ≤ (L : ℝ) * ε / 8 by
        linarith) (show (0 : ℝ) ≤ (L : ℝ) by linarith)
      nlinarith [show (L : ℝ) * ((L : ℝ) * ε / 8) = (L : ℝ) ^ 2 * (ε / 8) by ring]
    have hquad : (2 * (L : ℝ) + 1) * ((L : ℝ) * (Real.log (1 + x) + 2 * δ * Real.log (1 / x))) ≤
        (L : ℝ) ^ 2 * (3 * ε / 8) := by
      have hnn : 0 ≤ Real.log (1 + x) + 2 * δ * Real.log (1 / x) := by
        have := Real.log_nonneg (show 1 ≤ 1 + x by linarith); positivity
      have hstep := mul_le_mul h2L1 (mul_le_mul_of_nonneg_left (show Real.log (1 + x) +
        2 * δ * Real.log (1 / x) ≤ Real.log (1 + x) + 3 * δ * Real.log (1 / x) by nlinarith)
        (show (0 : ℝ) ≤ (L : ℝ) by linarith)) (by positivity) (by linarith)
      rw [show 3 * (L : ℝ) * ((L : ℝ) * (Real.log (1 + x) + 3 * δ * Real.log (1 / x))) =
          (L : ℝ) ^ 2 * (3 * (Real.log (1 + x) + 3 * δ * Real.log (1 / x))) by ring] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left hrate (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hlog_step (show (0 : ℝ) ≤ 2 * (L : ℝ) + 1 by linarith)]
  exact (show (Nat.card BoxS : ℝ) ≤
    (2 : ℝ) ^ (2 * L) * (Nat.ceil ((1 + x) ^ L / x ^ m) : ℝ) ^ (2 * L + 1) by
      exact_mod_cast hBox_card).trans hbound_real

/-- Unified local box entropy upper bound for **all** slopes `p ∈ closedSlopeTriangle`: uniformly
over all shifts `(a, b) ∈ ℤ × ℤ` and offsets `c ∈ ℝ`, the number of discrete height functions on
`latticeBox a b L` staying within `δ L` of `p · (u - (a, b)) + c` is at most
`exp (L² (σ(p) + ε))` for all large `L`. -/
theorem eventually_card_boxHeights_near_affine_le
    {p : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ L : ℕ in atTop, ∀ (a b : ℤ) (c : ℝ),
      (Nat.card {g : latticeBox a b L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
            IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ latticeBox a b L,
              |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
                δ * (L : ℝ)} : ℝ) ≤
        Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p + ε)) := by
  have hnorm : ∃ δ' > 0, ∀ᶠ L : ℕ in atTop,
      (Nat.card {g : latticeBox 0 0 L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧ H (0, 0) = 0 ∧
            IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ latticeBox 0 0 L,
              |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ' * (L : ℝ)} : ℝ) ≤
        Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p + ε / 2)) := by
    by_cases hliq : p ∈ liquidSlopeTriangle
    · exact card_norm_boxHeights_near_liquid_le hliq hε
    · obtain ⟨δ', hδ', hev⟩ := card_norm_boxHeights_near_boundary_le ⟨hp, hliq⟩ hε
      exact ⟨δ', hδ', hev.mono fun L hL ↦ by rwa [lozengeSurfaceTension_eq_zero_of_boundary ⟨hp,
        hliq⟩, zero_add]⟩
  obtain ⟨δ', hδ', hev⟩ := hnorm; refine ⟨δ' / 2, by positivity, ?_⟩
  have hsub : ∀ᶠ L : ℕ in atTop, (2 * Nat.ceil ((δ' / 2) * (L : ℝ)) + 3 : ℝ) ≤
      Real.exp (((L : ℝ) ^ 2) * (ε / 2)) := by
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (max 4 ((2 * δ' + 10) / ε))
    refine Filter.eventually_atTop.mpr ⟨L₀, fun L hL ↦ ?_⟩
    have hLgt := lt_of_lt_of_le hL₀ (Nat.cast_le.mpr hL)
    have hL4 : 4 < (L : ℝ) := lt_of_le_of_lt (le_max_left _ _) hLgt
    have hLε' := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hLgt)
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (δ' / 2) * (L : ℝ) by positivity)
    exact (show (2 * Nat.ceil ((δ' / 2) * (L : ℝ)) + 3 : ℝ) ≤
      ((L : ℝ) ^ 2) * (ε / 2) + 1 by nlinarith).trans (Real.add_one_le_exp _)
  filter_upwards [hev, hsub] with L hL hsubL a b c
  let NormS := {g : latticeBox 0 0 L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧ H (0, 0) = 0 ∧
      IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox 0 0 L,
        |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ' * (L : ℝ)}
  let ShiftS := {g : latticeBox a b L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox a b L,
        |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
          (δ' / 2) * (L : ℝ)}
  set R : ℕ := Nat.ceil ((δ' / 2) * (L : ℝ))
  have hbase_bd : ∀ H : (ℤ × ℤ) → ℤ, |(H (a, b) : ℝ) - c| ≤ (δ' / 2) * (L : ℝ) →
      -(R : ℤ) - 1 ≤ H (a, b) - ⌊c⌋ ∧ H (a, b) - ⌊c⌋ ≤ (R : ℤ) + 1 := fun H hb ↦ by
    have hR : (δ' / 2) * (L : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
    have h1 := abs_le.mp hb; have := Int.floor_le c; have := Int.sub_one_lt_floor c
    exact ⟨(show -(R : ℤ) - 1 < H (a, b) - ⌊c⌋ by exact_mod_cast (by push_cast; linarith :
      -((R : ℤ) : ℝ) - 1 < ((H (a, b) - ⌊c⌋ : ℤ) : ℝ))).le,
      Int.lt_add_one_iff.mp (by exact_mod_cast (by push_cast; linarith :
        ((H (a, b) - ⌊c⌋ : ℤ) : ℝ) < ((R : ℤ) : ℝ) + 2))⟩
  let Φ : ShiftS → Fin (2 * R + 3) × NormS := fun ⟨_, hEx⟩ ↦
    let H := Classical.choose hEx; have hspec := Classical.choose_spec hEx
    have hdb := hbase_bd H (by simpa using hspec.2.2 (a, b) (by rw [mem_latticeBox]; omega))
    (⟨(H (a, b) - ⌊c⌋ + (R : ℤ) + 1).toNat, by omega⟩,
     ⟨fun u ↦ H (u.1.1 + a, u.1.2 + b) - H (a, b), fun v ↦ H (v.1 + a, v.2 + b) - H (a, b),
      fun _ ↦ rfl, by simp,
      by
        rw [isDiscreteHeightOn_iff] at hspec ⊢; intro v hv
        have ⟨h1, h2, h3⟩ := hspec.2.1 (v.1 + a, v.2 + b)
          (by rw [Finset.mem_coe, mem_latticeBox] at hv ⊢; omega)
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · simpa [Prod.mk_add_mk, add_assoc, add_comm, add_left_comm] using
            h1 (by rw [Finset.mem_coe, mem_latticeBox] at h ⊢; simp only [Prod.fst_add,
              Prod.snd_add] at h ⊢; omega)
        · simpa [Prod.mk_add_mk, add_assoc, add_comm, add_left_comm] using
            h2 (by rw [Finset.mem_coe, mem_latticeBox] at h ⊢; simp only [Prod.fst_add,
              Prod.snd_add] at h ⊢; omega)
        · simpa [Prod.mk_add_mk, add_assoc, add_comm, add_left_comm] using
            h3 (by rw [Finset.mem_coe, mem_latticeBox] at h ⊢; simp only [Prod.fst_add,
              Prod.snd_add] at h ⊢; omega),
      fun u hu ↦ by
        have hclose := hspec.2.2 (u.1 + a, u.2 + b) (by rw [mem_latticeBox] at hu ⊢; omega)
        have hbase : |(H (a, b) : ℝ) - c| ≤ (δ' / 2) * (L : ℝ) := by
          simpa using hspec.2.2 (a, b) (by rw [mem_latticeBox]; omega)
        simp only [add_sub_cancel_right] at hclose
        have htri := abs_sub ((H (u.1 + a, u.2 + b) : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ) + c))
          ((H (a, b) : ℝ) - c)
        rw [show ((H (u.1 + a, u.2 + b) - H (a, b) : ℤ) : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ)) =
          ((H (u.1 + a, u.2 + b) : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ) + c)) -
          ((H (a, b) : ℝ) - c) by push_cast; ring]; linarith⟩)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨g₁, hEx₁⟩ ⟨g₂, hEx₂⟩ hEq
    have h1 := Classical.choose_spec hEx₁; have h2 := Classical.choose_spec hEx₂
    set H₁ := Classical.choose hEx₁; set H₂ := Classical.choose hEx₂
    have hidx : (H₁ (a, b) - ⌊c⌋ + (R : ℤ) + 1).toNat =
        (H₂ (a, b) - ⌊c⌋ + (R : ℤ) + 1).toNat := congrArg (fun x ↦ x.1.1) hEq
    have hb1 := hbase_bd H₁ (by simpa using h1.2.2 (a, b) (by rw [mem_latticeBox]; omega))
    have hb2 := hbase_bd H₂ (by simpa using h2.2.2 (a, b) (by rw [mem_latticeBox]; omega))
    have hbase_eq : H₁ (a, b) = H₂ (a, b) := by omega
    apply Subtype.ext; funext ⟨⟨u1, u2⟩, hu⟩
    have hfun : H₁ (u1 - a + a, u2 - b + b) - H₁ (a, b) =
        H₂ (u1 - a + a, u2 - b + b) - H₂ (a, b) :=
      congrFun (congrArg (fun x ↦ x.2.1) hEq) ⟨(u1 - a, u2 -
        b), by rw [mem_latticeBox] at hu ⊢; omega⟩
    rw [sub_add_cancel, sub_add_cancel] at hfun
    dsimp only; rw [← h1.1 ⟨(u1, u2), hu⟩, ← h2.1 ⟨(u1, u2), hu⟩]; dsimp only; omega
  have hNorm_fin : Finite NormS := by
    have hbd : ∀ g : NormS, ∀ u : latticeBox 0 0 L, -(L : ℤ) ≤ g.1 u ∧ g.1 u ≤ (L : ℤ) := by
      rintro ⟨g, H, hHg, hH0, hHdisc, _⟩ ⟨u, hu⟩
      dsimp only; rw [← hHg ⟨u, hu⟩]; dsimp only
      rw [coe_latticeBox, isDiscreteHeightOn_box_iff_sub_le_discreteAsymGauge] at hHdisc
      have h0 : (0, 0) ∈ Icc (0 : ℤ) (0 + (L : ℤ)) ×ˢ Icc (0 : ℤ) (0 + (L : ℤ)) := by
        rw [← coe_latticeBox, Finset.mem_coe, mem_latticeBox]; omega
      have hu' : u ∈ Icc (0 : ℤ) (0 + (L : ℤ)) ×ˢ Icc (0 : ℤ) (0 + (L : ℤ)) := by
        rw [← coe_latticeBox]; exact Finset.mem_coe.mpr hu
      have hup := hHdisc u hu' (0, 0) h0; have hlo := hHdisc (0, 0) h0 u hu'
      rw [hH0, sub_zero, discreteAsymGauge_def] at hup
      rw [hH0, zero_sub, discreteAsymGauge_def] at hlo
      rw [mem_latticeBox] at hu
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, zero_sub] at hup hlo
      constructor <;> omega
    exact Finite.of_injective (fun g : NormS ↦ fun u : latticeBox 0 0 L ↦
      (⟨(g.1 u + (L : ℤ)).toNat, by have := hbd g u; omega⟩ : Fin (2 * L + 1))) fun g₁ g₂ hEq ↦
      Subtype.ext (funext fun u ↦ by
        have hval : (g₁.1 u + (L : ℤ)).toNat = (g₂.1 u + (L : ℤ)).toNat :=
          congrArg Fin.val (congrFun hEq u)
        have := hbd g₁ u; have := hbd g₂ u; omega)
  have hcard : Nat.card ShiftS ≤ (2 * R + 3) * Nat.card NormS := by
    have h := Nat.card_le_card_of_injective Φ hΦ_inj; rwa [Nat.card_prod, Nat.card_fin] at h
  exact ((show (Nat.card ShiftS : ℝ) ≤ ((2 * R + 3 : ℕ) : ℝ) * (Nat.card NormS : ℝ) by
      exact_mod_cast hcard).trans
    (mul_le_mul (by exact_mod_cast hsubL) hL (Nat.cast_nonneg _) (by positivity))).trans_eq
    (by rw [← Real.exp_add]; congr 1; push_cast; ring)

end PaperLib.Combinatorics.LozengeTiling
