/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.HodgeFiltration
public import PaperLib.NumberTheory.PadicHodge.PeriodAlgebra
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.PhiNModule
public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.EkedahlOort
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Parabolic Kostant Representatives, Weyl Dot Action, and BGG Hodge–Tate Weights

Under standard Lean axioms, this module develops the parabolic Kostant combinatorics for
$GL_n / (GL_1 \times GL_{n-1})$, the $\rho$-shifted Weyl dot action, dual BGG Hodge–Tate weights,
and the canonical BGG Hodge filtration with multiplicity-one graded jumps:

1. **Parabolic Kostant minimal coset representatives**: for the maximal parabolic root subset
   `parabolicRootsGL1GLSub n = {i | i.val ≠ 0}` (stabilizer of `0`) and its opposite
   `oppParabolicRootsGL1GLSub n = {i | i.val + 1 < n - 1}` (stabilizer of `n - 1`), we characterize
   minimal coset representatives via tail/head strict monotonicity, construct the explicit cycle
   representatives `kostantCycleRep n j` and `oppKostantCycleRep n j` of Coxeter length `j.val`,
   and establish their bijections with `Fin n` (for `NeZero n`) and cardinality formulas.
2. **$\rho$-shifted Weyl dot action and dual BGG weights**: using `rhoShiftVec n i = (n - 1) - i`
   and `weylDotAction w v`, we prove shift invariance, evaluate
   `bggShiftedHTWeight a j = a.1 j.rev + j` using `TauCeti.DominantWeight.dual`, prove strict
   monotonicity and conjugate duality for conjugate-dual weight families, and match
   `oppKostantCycleRep` at the top index.
3. **BGG Hodge filtration and multiplicity-one theorem**: we construct `bggHodgeFiltration K a`
   on `Fin n → K`, prove it is exhaustive, separated, decreasing, and adapted to the standard
   basis with weights `bggShiftedHTWeight a`, compute its Hodge endpoint, prove graded dimensions
   equal `1` at each BGG weight and `0` elsewhere, bridge to `Submodule.IsHodgeTateWeight` and
   `Submodule.hodgeTateMultiplicity`, and match `PadicLanglands.HodgeTateWeight` when `n = 2`.
4. **Sanity witnesses**: concrete evaluations on `(4, 1, -2)` in rank `3` and a negative minimal
   coset representative witness in `S₃`.

## Main declarations

* `PaperLib.PadicHodge.parabolicRootsGL1GLSub`, `PaperLib.PadicHodge.kostantCycleRep`,
  `PaperLib.PadicHodge.kostantCycleRepEquiv`, `PaperLib.PadicHodge.oppParabolicRootsGL1GLSub`,
  `PaperLib.PadicHodge.oppKostantCycleRep`, `PaperLib.PadicHodge.oppKostantCycleRepEquiv`.
* `PaperLib.PadicHodge.rhoShiftVec`, `PaperLib.PadicHodge.weylDotAction`,
  `PaperLib.PadicHodge.bggShiftedHTWeight`, `PaperLib.PadicHodge.IsConjugateDualWeights`.
* `PaperLib.PadicHodge.bggHodgeFiltration`,
  `PaperLib.PadicHodge.zGradedDim_bggHodgeFiltration_eq_one`,
  `PaperLib.PadicHodge.hasGradedJump_bggHodgeFiltration_iff`,
  `PaperLib.PadicHodge.isHodgeTateWeight_bggHodgeFiltration_iff`.

## References

* B. Kostant, *Lie algebra cohomology and the generalized Borel–Weil theorem*, Ann. of Math. (2)
  74 (1961), 329–387.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Springer, 1990, Ch. VI.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. 151, Princeton Univ. Press, 2001.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) 173 (2011), 1645–1741.
-/

public section

namespace PaperLib.PadicHodge

open TauCeti TauCeti.BraidGroup

/-! ### 1. Parabolic Kostant minimal coset representatives for GL_n / (GL_1 × GL_{n-1}) -/

section ParabolicKostant

/-- Simple-reflection index set `{i : Fin (n - 1) | i.val ≠ 0}` defining the standard maximal
parabolic subgroup $GL_1 \times GL_{n-1} \subset GL_n$ stabilizing index `0`. -/
def parabolicRootsGL1GLSub (n : ℕ) : Set (Fin (n - 1)) := {i | i.val ≠ 0}

/-- Unfolded definition of `PaperLib.PadicHodge.parabolicRootsGL1GLSub`. -/
theorem parabolicRootsGL1GLSub_def (n : ℕ) :
    parabolicRootsGL1GLSub n = {i : Fin (n - 1) | i.val ≠ 0} := (rfl)

/-- Membership characterization for `PaperLib.PadicHodge.parabolicRootsGL1GLSub`. -/
@[simp, grind =]
theorem mem_parabolicRootsGL1GLSub_iff {n : ℕ} {i : Fin (n - 1)} :
    i ∈ parabolicRootsGL1GLSub n ↔ i.val ≠ 0 := Iff.rfl

private def stabilizerZeroSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {w | ∀ h : 0 < n, w ⟨0, h⟩ = ⟨0, h⟩}
  one_mem' _ := rfl
  mul_mem' ha hb h := by simp [hb h, ha h]
  inv_mem' ha h := by
    apply (show Equiv.Perm (Fin n) from _).injective
    exact (Equiv.apply_symm_apply _ _).trans (ha h).symm

/-- Minimal coset representatives for `parabolicRootsGL1GLSub n` are permutations that are
strictly increasing on `{1, ..., n - 1}`. -/
theorem isMinimalCosetRep_iff_strictMono_tail (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (parabolicRootsGL1GLSub n) w ↔
      ∀ i j : Fin n, 0 < i.val → i < j → w i < w j := by
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  constructor
  · intro h i j hi hij
    suffices hstep : ∀ d : ℕ, ∀ a b : Fin n,
        0 < a.val → b.val = a.val + d → 0 < d → w a < w b from
      hstep (j.val - i.val) i j hi (by have : i.val < j.val := hij; omega)
        (by have : i.val < j.val := hij; omega)
    intro d
    induction d with
    | zero => intro _ _ _ _ hd; omega
    | succ d ih =>
      intro a b ha hab _
      rcases eq_or_ne d 0 with rfl | hd
      · have hbn := b.isLt
        have hklt : a.val < n - 1 := by omega
        let k : Fin (n - 1) := ⟨a.val, hklt⟩
        have hkmem : k ∈ parabolicRootsGL1GLSub n := by
          rw [mem_parabolicRootsGL1GLSub_iff]; exact ha.ne'
        have hnd := mt (isRightDescent_permCoxeterSystem_iff).mpr (h k hkmem)
        have hne : w (strandSucc k) ≠ w (strand k) :=
          w.injective.ne (strand_ne_strandSucc k).symm
        have hlt : w (strand k) < w (strandSucc k) := lt_of_le_of_ne (not_lt.mp hnd) hne.symm
        have haeq : strand k = a := Fin.ext (by simp [k])
        have hbeq : strandSucc k = b := Fin.ext (by simp [k, hab])
        rwa [← haeq, ← hbeq]
      · have hbn := b.isLt
        let m : Fin n := ⟨a.val + d, by omega⟩
        have hm : w a < w m := ih a m ha rfl (Nat.pos_of_ne_zero hd)
        have hklt : m.val < n - 1 := by dsimp [m]; omega
        let k : Fin (n - 1) := ⟨m.val, hklt⟩
        have hkmem : k ∈ parabolicRootsGL1GLSub n := by
          rw [mem_parabolicRootsGL1GLSub_iff]; dsimp [k, m]; omega
        have hnd := mt (isRightDescent_permCoxeterSystem_iff).mpr (h k hkmem)
        have hne : w (strandSucc k) ≠ w (strand k) :=
          w.injective.ne (strand_ne_strandSucc k).symm
        have hlt : w (strand k) < w (strandSucc k) := lt_of_le_of_ne (not_lt.mp hnd) hne.symm
        have hmeq : strand k = m := Fin.ext (by simp [k])
        have hbeq : strandSucc k = b := Fin.ext (by simp [k, m, hab]; omega)
        exact hm.trans (by rwa [← hmeq, ← hbeq])
  · intro h i hi hd
    rw [mem_parabolicRootsGL1GLSub_iff] at hi
    rw [isRightDescent_permCoxeterSystem_iff] at hd
    have hlt : w (strand i) < w (strandSucc i) :=
      h (strand i) (strandSucc i) (by simp [Nat.pos_of_ne_zero hi])
        (Fin.lt_def.mpr (by simp))
    exact lt_asymm hlt hd

private theorem eq_one_of_isMinimalCosetRep_of_apply_zero (n : ℕ) (u : Equiv.Perm (Fin n))
    (hu : (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (parabolicRootsGL1GLSub n) u)
    (hz : ∀ h : 0 < n, u ⟨0, h⟩ = ⟨0, h⟩) : u = 1 := by
  have hmono := (isMinimalCosetRep_iff_strictMono_tail n u).mp hu
  have hup : ∀ k : ℕ, ∀ hk : k < n, 0 < k → k ≤ (u ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _ hk0; omega
    | succ k ih =>
      intro hk _
      rcases eq_or_ne k 0 with rfl | hk0
      · have hne : u ⟨1, hk⟩ ≠ u ⟨0, Nat.lt_trans Nat.zero_lt_one hk⟩ :=
          u.injective.ne (by simp [Fin.ext_iff])
        rw [hz (Nat.lt_trans Nat.zero_lt_one hk)] at hne
        have hval : (u ⟨1, hk⟩).val ≠ 0 := fun h ↦ hne (Fin.ext h)
        exact Nat.pos_of_ne_zero hval
      · have ihk := ih (Nat.lt_of_succ_lt hk) (Nat.pos_of_ne_zero hk0)
        have hlt := hmono ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
          (Nat.pos_of_ne_zero hk0) (Fin.lt_def.mpr (by simp))
        rw [Fin.lt_def] at hlt
        omega
  have hdown : ∀ d : ℕ, ∀ hd : d < n, (u ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := (u ⟨n - 1 - 0, by omega⟩).isLt
      omega
    | succ d ih =>
      intro hd
      have ihd := ih (Nat.lt_of_succ_lt hd)
      rcases eq_or_ne (n - 1 - (d + 1)) 0 with h0 | hpos
      · have harg : (⟨n - 1 - (d + 1), by omega⟩ : Fin n) = ⟨0, Nat.zero_lt_of_lt hd⟩ :=
          Fin.ext h0
        rw [harg, hz (Nat.zero_lt_of_lt hd)]
        simp
      · have hlt := hmono ⟨n - 1 - (d + 1), by omega⟩ ⟨n - 1 - d, by omega⟩
          (Nat.pos_of_ne_zero hpos) (Fin.lt_def.mpr (by dsimp; omega))
        rw [Fin.lt_def] at hlt
        omega
  ext x
  rcases eq_or_ne x.val 0 with hx0 | hxpos
  · have := hz x.pos
    have hx : x = ⟨0, x.pos⟩ := Fin.ext hx0
    rw [hx, this]; rfl
  · have hxn := x.isLt
    have h1 : x.val ≤ (u x).val := hup x.val hxn (Nat.pos_of_ne_zero hxpos)
    have h2 := hdown (n - 1 - x.val) (by omega)
    have hx : (⟨n - 1 - (n - 1 - x.val), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    have h2' : (u x).val ≤ x.val := by
      rw [← hx]
      exact le_trans h2 (by dsimp only; omega)
    change (u x).val = x.val
    omega

/-- A permutation lies in the standard parabolic subgroup for `parabolicRootsGL1GLSub n` iff
it fixes `0` (vacuously true when `n = 0`). -/
theorem mem_parabolic_parabolicRootsGL1GLSub_iff (n : ℕ) (w : Equiv.Perm (Fin n)) :
    w ∈ (TauCeti.permCoxeterSystem n).parabolic (parabolicRootsGL1GLSub n) ↔
      ∀ h : 0 < n, w ⟨0, h⟩ = ⟨0, h⟩ := by
  have hle : (TauCeti.permCoxeterSystem n).parabolic (parabolicRootsGL1GLSub n) ≤
      stabilizerZeroSubgroup n := by
    rw [CoxeterSystem.parabolic_le_iff]
    intro i hi h0
    rw [mem_parabolicRootsGL1GLSub_iff] at hi
    rw [TauCeti.permCoxeterSystem_simple, transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne
      (by simp only [ne_eq, Fin.ext_iff, val_strand]; exact hi.symm)
      (by simp only [ne_eq, Fin.ext_iff, val_strandSucc]; omega)
  constructor
  · intro hw h
    exact hle hw h
  · intro hw
    obtain ⟨v, hv, hmin⟩ :=
      (TauCeti.permCoxeterSystem n).exists_isMinimalCosetRep (parabolicRootsGL1GLSub n) w
    have hv0 : ∀ h : 0 < n, v ⟨0, h⟩ = ⟨0, h⟩ := fun h ↦ hle hv h
    have hwv0 : ∀ h : 0 < n, (w * v) ⟨0, h⟩ = ⟨0, h⟩ := fun h ↦ by
      simp [hw h, hv0 h]
    have hwv1 : w * v = 1 := eq_one_of_isMinimalCosetRep_of_apply_zero n (w * v) hmin hwv0
    rw [eq_inv_of_mul_eq_one_left hwv1]
    exact inv_mem hv

/-- Explicit Kostant minimal coset representative in $S_n$ sending `0 ↦ j`, `k ↦ k - 1` for
`1 ≤ k ≤ j`, and fixing `k > j`. -/
def kostantCycleRep (n : ℕ) (j : Fin n) : Equiv.Perm (Fin n) where
  toFun x :=
    if x.val = 0 then j
    else if x.val ≤ j.val then ⟨x.val - 1, by have := x.isLt; omega⟩
    else x
  invFun y :=
    if h : y.val < j.val then ⟨y.val + 1, by have := j.isLt; omega⟩
    else if y.val = j.val then ⟨0, j.pos⟩
    else y
  left_inv x := by
    ext
    have := x.isLt
    have := j.isLt
    dsimp only
    rcases eq_or_ne x.val 0 with h1 | h1
    · simp only [h1, ↓reduceIte, lt_self_iff_false, dite_false]
    · rcases le_or_gt x.val j.val with h2 | h2
      · have hlt : x.val - 1 < j.val := by omega
        simp only [h1, ↓reduceIte, h2, hlt, dite_true]
        omega
      · have hnle : ¬ x.val ≤ j.val := not_le.mpr h2
        have hnlt : ¬ x.val < j.val := not_lt.mpr h2.le
        have hne : x.val ≠ j.val := h2.ne'
        simp only [h1, ↓reduceIte, hnle, hnlt, hne, dite_false]
  right_inv y := by
    ext
    have := y.isLt
    have := j.isLt
    dsimp only
    rcases lt_or_ge y.val j.val with h1 | h1
    · have hne : y.val + 1 ≠ 0 := Nat.succ_ne_zero _
      have hle : y.val + 1 ≤ j.val := h1
      simp only [h1, ↓reduceIte, dite_true, hne, hle]
      omega
    · rcases eq_or_ne y.val j.val with h2 | h2
      · simp only [h2, lt_self_iff_false, dite_false, ↓reduceIte]
      · have hnlt : ¬ y.val < j.val := not_lt.mpr h1
        have hne0 : y.val ≠ 0 := by omega
        have hnle : ¬ y.val ≤ j.val := by omega
        simp only [hnlt, ↓reduceIte, dite_false, h2, hne0, hnle]

/-- At `j = 0`, `kostantCycleRep n 0` is the identity permutation. -/
@[simp]
theorem kostantCycleRep_zero {n : ℕ} [NeZero n] : kostantCycleRep n 0 = 1 := by
  ext x
  dsimp only [kostantCycleRep, Equiv.Perm.coe_one, id_eq, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · simp [h1]
  · have hle : x.val ≤ 0 := h2
    omega
  · rfl

/-- If `j.val = 0`, then `kostantCycleRep n j = 1`. -/
theorem kostantCycleRep_eq_one_of_val_zero {n : ℕ} {j : Fin n} (hj : j.val = 0) :
    kostantCycleRep n j = 1 := by
  ext x
  dsimp only [kostantCycleRep, Equiv.Perm.coe_one, id_eq, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · simp [hj, h1]
  · omega
  · rfl

/-- `kostantCycleRep n j` sends `0` to `j`. -/
@[simp]
theorem kostantCycleRep_apply_zero (n : ℕ) (j : Fin n) :
    kostantCycleRep n j ⟨0, j.pos⟩ = j := by
  simp [kostantCycleRep]

/-- `kostantCycleRep n j` sends `0` to `j` (variant with `[NeZero n]`). -/
theorem kostantCycleRep_apply_zero' (n : ℕ) [NeZero n] (j : Fin n) :
    kostantCycleRep n j 0 = j := by
  simpa [Fin.ext_iff] using kostantCycleRep_apply_zero n j

/-- For `0 < k.val` and `k ≤ j`, `kostantCycleRep n j k` equals `k - 1`. -/
theorem kostantCycleRep_apply_of_le {n : ℕ} (j k : Fin n) (hk0 : 0 < k.val) (hkj : k ≤ j) :
    kostantCycleRep n j k = ⟨k.val - 1, by omega⟩ := by
  have hle : k.val ≤ j.val := hkj
  ext
  dsimp only [kostantCycleRep, Equiv.coe_fn_mk]
  simp only [hk0.ne', ↓reduceIte, hle]

/-- For `j < k`, `kostantCycleRep n j` fixes `k`. -/
theorem kostantCycleRep_apply_of_gt {n : ℕ} (j k : Fin n) (hjk : j < k) :
    kostantCycleRep n j k = k := by
  have hlt : j.val < k.val := hjk
  have hk0 : k.val ≠ 0 := by omega
  have hnle : ¬ k.val ≤ j.val := by omega
  ext
  dsimp only [kostantCycleRep, Equiv.coe_fn_mk]
  simp only [hk0, ↓reduceIte, hnle]

/-- For `k < j`, `(kostantCycleRep n j).symm k` equals `k + 1`. -/
theorem kostantCycleRep_symm_apply_lt {n : ℕ} (j k : Fin n) (hkj : k < j) :
    (kostantCycleRep n j).symm k = ⟨k.val + 1, by omega⟩ := by
  have hlt : k.val < j.val := hkj
  ext
  dsimp only [kostantCycleRep, Equiv.symm_mk, Equiv.coe_fn_mk]
  simp only [hlt, dite_true]

/-- `(kostantCycleRep n j).symm` sends `j` back to `0`. -/
@[simp]
theorem kostantCycleRep_symm_apply_self {n : ℕ} (j : Fin n) :
    (kostantCycleRep n j).symm j = ⟨0, j.pos⟩ := by
  simp [kostantCycleRep]

/-- For `j < k`, `(kostantCycleRep n j).symm` fixes `k`. -/
theorem kostantCycleRep_symm_apply_gt {n : ℕ} (j k : Fin n) (hjk : j < k) :
    (kostantCycleRep n j).symm k = k := by
  have hlt : j.val < k.val := hjk
  have hnlt : ¬ k.val < j.val := by omega
  have hne : k.val ≠ j.val := by omega
  ext
  dsimp only [kostantCycleRep, Equiv.symm_mk, Equiv.coe_fn_mk]
  simp only [hnlt, ↓reduceIte, dite_false, hne]

/-- Distinct indices `j : Fin n` give distinct `kostantCycleRep n j`. -/
theorem kostantCycleRep_injective (n : ℕ) : Function.Injective (kostantCycleRep n) := by
  intro j₁ j₂ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨0, j₁.pos⟩) h
  simpa using h0

/-- Every `kostantCycleRep n j` is a minimal coset representative for `parabolicRootsGL1GLSub n`. -/
theorem isMinimalCosetRep_kostantCycleRep (n : ℕ) (j : Fin n) :
    (TauCeti.permCoxeterSystem n).IsMinimalCosetRep
      (parabolicRootsGL1GLSub n) (kostantCycleRep n j) := by
  rw [isMinimalCosetRep_iff_strictMono_tail]
  intro a b ha hab
  rw [Fin.lt_def] at hab ⊢
  rcases le_or_gt a j with haj | haj <;> rcases le_or_gt b j with hbj | hbj
  · rw [kostantCycleRep_apply_of_le j a ha haj,
      kostantCycleRep_apply_of_le j b (by omega) hbj]
    dsimp only
    omega
  · rw [kostantCycleRep_apply_of_le j a ha haj, kostantCycleRep_apply_of_gt j b hbj]
    dsimp only
    have hja : a.val ≤ j.val := haj
    have hjb : j.val < b.val := hbj
    omega
  · have h1 : a.val < b.val := hab
    have h2 : b.val ≤ j.val := hbj
    have h3 : j.val < a.val := haj
    omega
  · rw [kostantCycleRep_apply_of_gt j a haj, kostantCycleRep_apply_of_gt j b hbj]
    exact hab

/-- The inverse `(kostantCycleRep n j)⁻¹` is a left minimal coset representative for
`parabolicRootsGL1GLSub n`. -/
theorem isLeftMinimalCosetRep_kostantCycleRep_inv (n : ℕ) (j : Fin n) :
    PaperLib.CoxeterSystem.IsLeftMinimalCosetRep (TauCeti.permCoxeterSystem n)
      (parabolicRootsGL1GLSub n) (kostantCycleRep n j)⁻¹ := by
  rw [PaperLib.CoxeterSystem.isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep, inv_inv]
  exact isMinimalCosetRep_kostantCycleRep n j

/-- The Coxeter length of `kostantCycleRep n j` equals `j.val`. -/
theorem length_kostantCycleRep (n : ℕ) (j : Fin n) :
    (TauCeti.permCoxeterSystem n).length (kostantCycleRep n j) = j.val := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  let f : Fin j.val → Fin n × Fin n :=
    fun k ↦ (⟨0, j.pos⟩, ⟨k.val + 1, by have := j.isLt; omega⟩)
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hk
    exact Fin.ext (by dsimp [f] at this; omega)
  have hset : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ kostantCycleRep n j p.2 < kostantCycleRep n j p.1) =
      Finset.univ.image f := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hxy, hinv⟩
      rcases eq_or_ne x.val 0 with hx0 | hxpos
      · have hx : x = ⟨0, j.pos⟩ := Fin.ext hx0
        rw [hx, kostantCycleRep_apply_zero] at hinv
        have hyj : y ≤ j := by
          by_contra hgt
          rw [kostantCycleRep_apply_of_gt j y (lt_of_not_ge hgt)] at hinv
          exact lt_asymm (lt_of_not_ge hgt) hinv
        have hy0 : 0 < y.val := by
          rw [Fin.lt_def] at hxy; rw [hx0] at hxy; exact hxy
        refine ⟨⟨y.val - 1, by have : y.val ≤ j.val := hyj; omega⟩, ?_⟩
        exact Prod.ext (Fin.ext (by simp [f, hx0])) (Fin.ext (by dsimp [f]; omega))
      · exfalso
        have hmin := (isMinimalCosetRep_iff_strictMono_tail n (kostantCycleRep n j)).mp
          (isMinimalCosetRep_kostantCycleRep n j) x y (Nat.pos_of_ne_zero hxpos) hxy
        exact lt_asymm hmin hinv
    · rintro ⟨k, hk⟩
      dsimp only [f] at hk
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hk
      have hkn := k.isLt
      have hjn := j.isLt
      refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      rw [kostantCycleRep_apply_zero,
        kostantCycleRep_apply_of_le j ⟨k.val + 1, by omega⟩ (by dsimp; omega)
          (Fin.le_def.mpr (by dsimp; omega))]
      exact Fin.lt_def.mpr (by dsimp; omega)
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- The Coxeter length of `(kostantCycleRep n j)⁻¹` equals `j.val`. -/
theorem length_kostantCycleRep_inv (n : ℕ) (j : Fin n) :
    (TauCeti.permCoxeterSystem n).length (kostantCycleRep n j)⁻¹ = j.val := by
  rw [CoxeterSystem.length_inv, length_kostantCycleRep]

/-- Bijection between `Fin n` and minimal coset representatives of `parabolicRootsGL1GLSub n`
when `0 < n` (`[NeZero n]`). -/
def kostantCycleRepEquiv (n : ℕ) [NeZero n] :
    Fin n ≃ {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (parabolicRootsGL1GLSub n) w} where
  toFun j := ⟨kostantCycleRep n j, isMinimalCosetRep_kostantCycleRep n j⟩
  invFun w := w.1 0
  left_inv j := by
    simpa [Fin.ext_iff] using kostantCycleRep_apply_zero n j
  right_inv w := by
    have hw0 : ((kostantCycleRep n (w.1 0))⁻¹ * w.1) ∈
        (TauCeti.permCoxeterSystem n).parabolic (parabolicRootsGL1GLSub n) := by
      rw [mem_parabolic_parabolicRootsGL1GLSub_iff]
      intro h
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [show (⟨0, h⟩ : Fin n) = 0 from Fin.ext rfl, kostantCycleRep_symm_apply_self]
      exact Fin.ext rfl
    exact Subtype.ext
      ((isMinimalCosetRep_kostantCycleRep n (w.1 0)).eq_of_inv_mul_mem _ w.2 hw0)

/-- Forward application of `PadicHodge.kostantCycleRepEquiv`. -/
@[simp]
theorem kostantCycleRepEquiv_apply_coe (n : ℕ) [NeZero n] (j : Fin n) :
    (kostantCycleRepEquiv n j : Equiv.Perm (Fin n)) = kostantCycleRep n j := (rfl)

/-- Inverse application of `PadicHodge.kostantCycleRepEquiv`. -/
@[simp]
theorem kostantCycleRepEquiv_symm_apply (n : ℕ) [NeZero n]
    (w : {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (parabolicRootsGL1GLSub n) w}) :
    (kostantCycleRepEquiv n).symm w = w.1 0 := (rfl)

/-- Bijection between `Fin n` and left minimal coset representatives of
`parabolicRootsGL1GLSub n` when `[NeZero n]`. -/
noncomputable def kostantLeftCycleRepEquiv (n : ℕ) [NeZero n] :
    Fin n ≃ {w : Equiv.Perm (Fin n) //
      PaperLib.CoxeterSystem.IsLeftMinimalCosetRep (TauCeti.permCoxeterSystem n)
        (parabolicRootsGL1GLSub n) w} :=
  (kostantCycleRepEquiv n).trans
    (PaperLib.CoxeterSystem.leftMinimalCosetRepEquiv
      (TauCeti.permCoxeterSystem n) (parabolicRootsGL1GLSub n)).symm

/-- Evaluation of `PadicHodge.kostantLeftCycleRepEquiv` as a permutation. -/
@[simp]
theorem kostantLeftCycleRepEquiv_apply_coe (n : ℕ) [NeZero n] (j : Fin n) :
    (kostantLeftCycleRepEquiv n j : Equiv.Perm (Fin n)) = (kostantCycleRep n j)⁻¹ := by
  simp [kostantLeftCycleRepEquiv]

/-- When `0 < n`, there are exactly `n` minimal coset representatives for
`parabolicRootsGL1GLSub n`. -/
theorem natCard_minimalCosetRep_parabolicGL1GLSub (n : ℕ) [NeZero n] :
    Nat.card {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (parabolicRootsGL1GLSub n) w} = n :=
  (Nat.card_congr (kostantCycleRepEquiv n).symm).trans (Nat.card_fin n)

/-- For `n = 0`, `Equiv.Perm (Fin 0)` has `1` element (`1`), which is minimal. -/
theorem natCard_minimalCosetRep_parabolicGL1GLSub_zero :
    Nat.card {w : Equiv.Perm (Fin 0) //
      (TauCeti.permCoxeterSystem 0).IsMinimalCosetRep (parabolicRootsGL1GLSub 0) w} = 1 := by
  have : Unique {w : Equiv.Perm (Fin 0) //
      (TauCeti.permCoxeterSystem 0).IsMinimalCosetRep (parabolicRootsGL1GLSub 0) w} :=
    ⟨⟨⟨1, CoxeterSystem.isMinimalCosetRep_one _ _⟩⟩,
      fun w ↦ Subtype.ext (Subsingleton.elim w.1 1)⟩
  exact Nat.card_unique

/-- General cardinality formula for minimal coset representatives of `parabolicRootsGL1GLSub n`. -/
theorem natCard_minimalCosetRep_parabolicGL1GLSub_eq (n : ℕ) :
    Nat.card {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (parabolicRootsGL1GLSub n) w} =
      max n 1 := by
  cases n with
  | zero => exact natCard_minimalCosetRep_parabolicGL1GLSub_zero
  | succ m => simpa using natCard_minimalCosetRep_parabolicGL1GLSub (m + 1)

/-! #### Opposite maximal parabolic GL_{n-1} × GL_1 -/

/-- Simple-reflection index set `{i : Fin (n - 1) | i.val + 1 < n - 1}` defining the opposite
standard maximal parabolic subgroup $GL_{n-1} \times GL_1 \subset GL_n$ stabilizing `n - 1`. -/
def oppParabolicRootsGL1GLSub (n : ℕ) : Set (Fin (n - 1)) := {i | i.val + 1 < n - 1}

/-- Unfolded definition of `PadicHodge.oppParabolicRootsGL1GLSub`. -/
theorem oppParabolicRootsGL1GLSub_def (n : ℕ) :
    oppParabolicRootsGL1GLSub n = {i : Fin (n - 1) | i.val + 1 < n - 1} := (rfl)

/-- Membership characterization for `PadicHodge.oppParabolicRootsGL1GLSub`. -/
@[simp, grind =]
theorem mem_oppParabolicRootsGL1GLSub_iff {n : ℕ} {i : Fin (n - 1)} :
    i ∈ oppParabolicRootsGL1GLSub n ↔ i.val + 1 < n - 1 := Iff.rfl

private def stabilizerLastSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {w | ∀ h : 0 < n, w ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ =
    ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩}
  one_mem' _ := rfl
  mul_mem' ha hb h := by simp [hb h, ha h]
  inv_mem' ha h := by
    apply (show Equiv.Perm (Fin n) from _).injective
    exact (Equiv.apply_symm_apply _ _).trans (ha h).symm

/-- Minimal coset representatives for `oppParabolicRootsGL1GLSub n` are permutations that are
strictly increasing on `{0, ..., n - 2}`. -/
theorem isMinimalCosetRep_oppParabolic_iff_strictMono_head (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (oppParabolicRootsGL1GLSub n) w ↔
      ∀ i j : Fin n, j.val < n - 1 → i < j → w i < w j := by
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  constructor
  · intro h i j hj hij
    suffices hstep : ∀ d : ℕ, ∀ a b : Fin n,
        b.val < n - 1 → b.val = a.val + d → 0 < d → w a < w b from
      hstep (j.val - i.val) i j hj (by have : i.val < j.val := hij; omega)
        (by have : i.val < j.val := hij; omega)
    intro d
    induction d with
    | zero => intro _ _ _ _ hd; omega
    | succ d ih =>
      intro a b hb hab _
      rcases eq_or_ne d 0 with rfl | hd
      · have hklt : a.val < n - 1 := by omega
        let k : Fin (n - 1) := ⟨a.val, hklt⟩
        have hkmem : k ∈ oppParabolicRootsGL1GLSub n := by
          rw [mem_oppParabolicRootsGL1GLSub_iff]; dsimp [k]; omega
        have hnd := mt (isRightDescent_permCoxeterSystem_iff).mpr (h k hkmem)
        have hne : w (strandSucc k) ≠ w (strand k) :=
          w.injective.ne (strand_ne_strandSucc k).symm
        have hlt : w (strand k) < w (strandSucc k) := lt_of_le_of_ne (not_lt.mp hnd) hne.symm
        have haeq : strand k = a := Fin.ext (by simp [k])
        have hbeq : strandSucc k = b := Fin.ext (by simp [k, hab])
        rwa [← haeq, ← hbeq]
      · let m : Fin n := ⟨a.val + d, by have := b.isLt; omega⟩
        have hm : w a < w m := ih a m (by dsimp [m]; omega) rfl (Nat.pos_of_ne_zero hd)
        let k : Fin (n - 1) := ⟨m.val, by dsimp [m]; omega⟩
        have hkmem : k ∈ oppParabolicRootsGL1GLSub n := by
          rw [mem_oppParabolicRootsGL1GLSub_iff]; dsimp [k, m]; omega
        have hnd := mt (isRightDescent_permCoxeterSystem_iff).mpr (h k hkmem)
        have hne : w (strandSucc k) ≠ w (strand k) :=
          w.injective.ne (strand_ne_strandSucc k).symm
        have hlt : w (strand k) < w (strandSucc k) := lt_of_le_of_ne (not_lt.mp hnd) hne.symm
        have hmeq : strand k = m := Fin.ext (by simp [k])
        have hbeq : strandSucc k = b := Fin.ext (by simp [k, m, hab]; omega)
        exact hm.trans (by rwa [← hmeq, ← hbeq])
  · intro h i hi hd
    rw [mem_oppParabolicRootsGL1GLSub_iff] at hi
    rw [isRightDescent_permCoxeterSystem_iff] at hd
    have hlt : w (strand i) < w (strandSucc i) :=
      h (strand i) (strandSucc i) (by simp [hi]) (Fin.lt_def.mpr (by simp))
    exact lt_asymm hlt hd

private theorem eq_one_of_isMinimalCosetRep_oppParabolic_of_apply_last (n : ℕ)
    (u : Equiv.Perm (Fin n))
    (hu : (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (oppParabolicRootsGL1GLSub n) u)
    (hlast : ∀ h : 0 < n,
      u ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩) :
    u = 1 := by
  have hmono := (isMinimalCosetRep_oppParabolic_iff_strictMono_head n u).mp hu
  have hup : ∀ k : ℕ, ∀ hk : k < n - 1, k ≤ (u ⟨k, by omega⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hlt := hmono ⟨k, by omega⟩ ⟨k + 1, by omega⟩ hk (Fin.lt_def.mpr (by simp))
      rw [Fin.lt_def] at hlt
      omega
  have hdown : ∀ d : ℕ, ∀ hd : d < n, (u ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := (u ⟨n - 1 - 0, by omega⟩).isLt
      omega
    | succ d ih =>
      intro hd
      have ihd := ih (Nat.lt_of_succ_lt hd)
      rcases eq_or_ne d 0 with rfl | hd0
      · have hn : 0 < n := Nat.zero_lt_of_lt hd
        change (u ⟨n - 1 - 1, by omega⟩).val ≤ n - 1 - 1
        have hlt : u ⟨n - 1 - 1, by omega⟩ ≠ u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
          u.injective.ne (by simp [Fin.ext_iff]; omega)
        rw [hlast hn] at hlt
        have hne : (u ⟨n - 1 - 1, by omega⟩).val ≠ n - 1 :=
          fun h ↦ hlt (Fin.ext (by dsimp only; exact h))
        have hlt' := (u ⟨n - 1 - 1, by omega⟩).isLt
        omega
      · have hlt := hmono ⟨n - 1 - (d + 1), by omega⟩ ⟨n - 1 - d, by omega⟩
          (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega))
        rw [Fin.lt_def] at hlt
        omega
  ext x
  rcases eq_or_ne x.val (n - 1) with hx | hx
  · have hpos := x.pos
    have hEq := hlast hpos
    have hxf : x = ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := Fin.ext hx
    rw [hxf, hEq]; rfl
  · have hxn := x.isLt
    have hxlt : x.val < n - 1 := by omega
    have h1 : x.val ≤ (u x).val := hup x.val hxlt
    have h2 := hdown (n - 1 - x.val) (by omega)
    have hxf : (⟨n - 1 - (n - 1 - x.val), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    have h2' : (u x).val ≤ x.val := by
      rw [← hxf]
      exact le_trans h2 (by dsimp only; omega)
    change (u x).val = x.val
    omega

/-- A permutation lies in the opposite parabolic subgroup for `oppParabolicRootsGL1GLSub n` iff
it fixes `n - 1` (vacuously true when `n = 0`). -/
theorem mem_parabolic_oppParabolicRootsGL1GLSub_iff (n : ℕ) (w : Equiv.Perm (Fin n)) :
    w ∈ (TauCeti.permCoxeterSystem n).parabolic (oppParabolicRootsGL1GLSub n) ↔
      ∀ h : 0 < n,
        w ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ := by
  have hle : (TauCeti.permCoxeterSystem n).parabolic (oppParabolicRootsGL1GLSub n) ≤
      stabilizerLastSubgroup n := by
    rw [CoxeterSystem.parabolic_le_iff]
    intro i hi h0
    rw [mem_oppParabolicRootsGL1GLSub_iff] at hi
    rw [TauCeti.permCoxeterSystem_simple, transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  constructor
  · intro hw h
    exact hle hw h
  · intro hw
    obtain ⟨v, hv, hmin⟩ :=
      (TauCeti.permCoxeterSystem n).exists_isMinimalCosetRep (oppParabolicRootsGL1GLSub n) w
    have hvlast : ∀ h : 0 < n,
        v ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ =
          ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ := fun h ↦ hle hv h
    have hwvlast : ∀ h : 0 < n,
        (w * v) ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ =
          ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ := fun h ↦ by
      simp [hw h, hvlast h]
    have hwv1 : w * v = 1 :=
      eq_one_of_isMinimalCosetRep_oppParabolic_of_apply_last n (w * v) hmin hwvlast
    rw [eq_inv_of_mul_eq_one_left hwv1]
    exact inv_mem hv

/-- Opposite Kostant minimal coset representative in $S_n$ of length `j.val`, sending
`n - 1 ↦ n - 1 - j` (`= j.rev`), fixing `k < n - 1 - j`, and sending `k ↦ k + 1` on
`n - 1 - j ≤ k < n - 1`. -/
def oppKostantCycleRep (n : ℕ) (j : Fin n) : Equiv.Perm (Fin n) where
  toFun x :=
    if h : x.val = n - 1 then j.rev
    else if n - 1 - j.val ≤ x.val then ⟨x.val + 1, by have := x.isLt; omega⟩
    else x
  invFun y :=
    if y = j.rev then ⟨n - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩
    else if h : j.rev < y then ⟨y.val - 1, by have := y.isLt; omega⟩
    else y
  left_inv x := by
    ext
    have := x.isLt
    have := j.isLt
    dsimp only
    by_cases h1 : x.val = n - 1
    · simp [h1]
    · by_cases h2 : n - 1 - j.val ≤ x.val
      · have hne : (⟨x.val + 1, by omega⟩ : Fin n) ≠ j.rev := by
          simp [Fin.ext_iff, Fin.val_rev]; omega
        have hgt : j.rev < ⟨x.val + 1, by omega⟩ := by
          simp [Fin.lt_def, Fin.val_rev]; omega
        simp [h1, h2, hne, hgt]
      · have hne : x ≠ j.rev := by
          simp [Fin.ext_iff, Fin.val_rev]; omega
        have hngt : ¬ j.rev < x := by
          simp [Fin.lt_def, Fin.val_rev]; omega
        simp [h1, h2, hne, hngt]
  right_inv y := by
    ext
    have := y.isLt
    have := j.isLt
    dsimp only
    by_cases h1 : y = j.rev
    · simp [h1, Fin.val_rev]
    · have h1v : y.val ≠ n - 1 - j.val := by
        intro h; exact h1 (Fin.ext (by simp [Fin.val_rev]; omega))
      by_cases h2 : j.rev < y
      · have h2v : n - 1 - j.val < y.val := by
          have := h2; rw [Fin.lt_def, Fin.val_rev] at this; omega
        have hne : y.val - 1 ≠ n - 1 := by omega
        have hle : n - 1 - j.val ≤ y.val - 1 := by omega
        simp [h1, h2, hne, hle]; omega
      · have h2v : y.val < n - 1 - j.val := by
          have := not_lt.mp h2; rw [Fin.le_def, Fin.val_rev] at this; omega
        have hne : y.val ≠ n - 1 := by omega
        have hnle : ¬ n - 1 - j.val ≤ y.val := by omega
        simp [h1, h2, hne, hnle]

/-- At `j = 0`, `oppKostantCycleRep n 0 = 1`. -/
@[simp]
theorem oppKostantCycleRep_zero {n : ℕ} [NeZero n] : oppKostantCycleRep n 0 = 1 := by
  ext x
  have hlt := x.isLt
  dsimp only [oppKostantCycleRep, Equiv.Perm.coe_one, id_eq, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · simp [Fin.val_rev, h1]
  · have hle : n - 1 - (0 : Fin n).val ≤ x.val := h2
    simp only [Fin.val_zero, Nat.sub_zero] at hle
    omega
  · rfl

/-- `oppKostantCycleRep n j` sends `n - 1` to `j.rev` (`n - 1 - j`). -/
@[simp]
theorem oppKostantCycleRep_apply_last (n : ℕ) (j : Fin n) :
    oppKostantCycleRep n j ⟨n - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩ = j.rev := by
  simp [oppKostantCycleRep]

/-- For `k < j.rev`, `oppKostantCycleRep n j` fixes `k`. -/
theorem oppKostantCycleRep_apply_of_lt {n : ℕ} (j k : Fin n) (hk : k < j.rev) :
    oppKostantCycleRep n j k = k := by
  have hlt : k.val < n - 1 - j.val := by
    have h1 : k.val < j.rev.val := hk
    rw [Fin.val_rev] at h1
    have := j.isLt
    omega
  have hne : k.val ≠ n - 1 := by omega
  have hnle : ¬ n - 1 - j.val ≤ k.val := by omega
  ext
  dsimp only [oppKostantCycleRep, Equiv.coe_fn_mk]
  simp only [hne, ↓reduceIte, dite_false, hnle]

/-- For `j.rev ≤ k` and `k.val < n - 1`, `oppKostantCycleRep n j k = k + 1`. -/
theorem oppKostantCycleRep_apply_of_le_lt {n : ℕ} (j k : Fin n)
    (hk1 : j.rev ≤ k) (hk2 : k.val < n - 1) :
    oppKostantCycleRep n j k = ⟨k.val + 1, by omega⟩ := by
  have hle : n - 1 - j.val ≤ k.val := by
    have h1 : j.rev.val ≤ k.val := hk1
    rw [Fin.val_rev] at h1
    have := j.isLt
    omega
  have hne : k.val ≠ n - 1 := by omega
  ext
  dsimp only [oppKostantCycleRep, Equiv.coe_fn_mk]
  simp only [hne, ↓reduceIte, dite_false, hle]

/-- `(oppKostantCycleRep n j).symm` sends `j.rev` back to `n - 1`. -/
@[simp]
theorem oppKostantCycleRep_symm_apply_rev {n : ℕ} (j : Fin n) :
    (oppKostantCycleRep n j).symm j.rev = ⟨n - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩ := by
  simp [oppKostantCycleRep]

/-- For `k < j.rev`, `(oppKostantCycleRep n j).symm` fixes `k`. -/
theorem oppKostantCycleRep_symm_apply_lt {n : ℕ} (j k : Fin n) (hk : k < j.rev) :
    (oppKostantCycleRep n j).symm k = k := by
  have hne : k ≠ j.rev := hk.ne
  have hnlt : ¬ j.rev < k := not_lt.mpr hk.le
  dsimp only [oppKostantCycleRep, Equiv.symm_mk, Equiv.coe_fn_mk]
  simp [hne, hnlt]

/-- For `j.rev < k`, `(oppKostantCycleRep n j).symm k = k - 1`. -/
theorem oppKostantCycleRep_symm_apply_gt {n : ℕ} (j k : Fin n) (hk : j.rev < k) :
    (oppKostantCycleRep n j).symm k = ⟨k.val - 1, by omega⟩ := by
  have hne : k ≠ j.rev := hk.ne'
  dsimp only [oppKostantCycleRep, Equiv.symm_mk, Equiv.coe_fn_mk]
  simp [hne, hk]

/-- Every `oppKostantCycleRep n j` is a minimal coset representative for
`oppParabolicRootsGL1GLSub n`. -/
theorem isMinimalCosetRep_oppKostantCycleRep (n : ℕ) (j : Fin n) :
    (TauCeti.permCoxeterSystem n).IsMinimalCosetRep
      (oppParabolicRootsGL1GLSub n) (oppKostantCycleRep n j) := by
  rw [isMinimalCosetRep_oppParabolic_iff_strictMono_head]
  intro a b hb hab
  rw [Fin.lt_def] at hab ⊢
  rcases lt_or_ge a j.rev with har | har <;> rcases lt_or_ge b j.rev with hbr | hbr
  · rw [oppKostantCycleRep_apply_of_lt j a har, oppKostantCycleRep_apply_of_lt j b hbr]
    exact hab
  · rw [oppKostantCycleRep_apply_of_lt j a har, oppKostantCycleRep_apply_of_le_lt j b hbr hb]
    dsimp only
    have har' : a.val < j.rev.val := har
    have hbr' : j.rev.val ≤ b.val := hbr
    omega
  · have h1 : a.val < b.val := hab
    have h2 : b.val < j.rev.val := hbr
    have h3 : j.rev.val ≤ a.val := har
    omega
  · rw [oppKostantCycleRep_apply_of_le_lt j a har (by omega),
      oppKostantCycleRep_apply_of_le_lt j b hbr hb]
    dsimp only
    omega

/-- The inverse `(oppKostantCycleRep n j)⁻¹` is a left minimal coset representative for
`oppParabolicRootsGL1GLSub n`. -/
theorem isLeftMinimalCosetRep_oppKostantCycleRep_inv (n : ℕ) (j : Fin n) :
    PaperLib.CoxeterSystem.IsLeftMinimalCosetRep (TauCeti.permCoxeterSystem n)
      (oppParabolicRootsGL1GLSub n) (oppKostantCycleRep n j)⁻¹ := by
  rw [PaperLib.CoxeterSystem.isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep, inv_inv]
  exact isMinimalCosetRep_oppKostantCycleRep n j

/-- The Coxeter length of `oppKostantCycleRep n j` equals `j.val`. -/
theorem length_oppKostantCycleRep (n : ℕ) (j : Fin n) :
    (TauCeti.permCoxeterSystem n).length (oppKostantCycleRep n j) = j.val := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  let f : Fin j.val → Fin n × Fin n :=
    fun k ↦ (⟨n - 1 - j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩,
      ⟨n - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩)
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hk
    exact Fin.ext (by dsimp [f] at this; omega)
  have hset : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ oppKostantCycleRep n j p.2 < oppKostantCycleRep n j p.1) =
      Finset.univ.image f := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hxy, hinv⟩
      rcases eq_or_ne y.val (n - 1) with hy | hy
      · have hyf : y = ⟨n - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩ := Fin.ext hy
        rw [hyf, oppKostantCycleRep_apply_last] at hinv
        have hxr : j.rev ≤ x := by
          by_contra hlt
          rw [oppKostantCycleRep_apply_of_lt j x (lt_of_not_ge hlt)] at hinv
          exact lt_asymm (lt_of_not_ge hlt) hinv
        have hxlt : x.val < n - 1 := by
          rw [Fin.lt_def] at hxy; rw [hy] at hxy; exact hxy
        have hxr' : n - 1 - j.val ≤ x.val := by
          have h1 : j.rev.val ≤ x.val := hxr
          rw [Fin.val_rev] at h1
          have := j.isLt
          omega
        refine ⟨⟨x.val - (n - 1 - j.val), by omega⟩, ?_⟩
        exact Prod.ext (Fin.ext (by dsimp [f]; omega)) (Fin.ext (by simp [f, hy]))
      · exfalso
        have hyn := y.isLt
        have hylt : y.val < n - 1 := by omega
        have hmin :=
          (isMinimalCosetRep_oppParabolic_iff_strictMono_head n (oppKostantCycleRep n j)).mp
            (isMinimalCosetRep_oppKostantCycleRep n j) x y hylt hxy
        exact lt_asymm hmin hinv
    · rintro ⟨k, hk⟩
      dsimp only [f] at hk
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hk
      have hkn := k.isLt
      have hjn := j.isLt
      refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      rw [oppKostantCycleRep_apply_last,
        oppKostantCycleRep_apply_of_le_lt j ⟨n - 1 - j.val + k.val, by omega⟩
          (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)]
      exact Fin.lt_def.mpr (by dsimp; omega)
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- The Coxeter length of `(oppKostantCycleRep n j)⁻¹` equals `j.val`. -/
theorem length_oppKostantCycleRep_inv (n : ℕ) (j : Fin n) :
    (TauCeti.permCoxeterSystem n).length (oppKostantCycleRep n j)⁻¹ = j.val := by
  rw [CoxeterSystem.length_inv, length_oppKostantCycleRep]

/-- Bijection between `Fin n` and minimal coset representatives of
`oppParabolicRootsGL1GLSub n` when `0 < n` (`[NeZero n]`). -/
def oppKostantCycleRepEquiv (n : ℕ) [NeZero n] :
    Fin n ≃ {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (oppParabolicRootsGL1GLSub n) w} where
  toFun j := ⟨oppKostantCycleRep n j, isMinimalCosetRep_oppKostantCycleRep n j⟩
  invFun w := (w.1 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩).rev
  left_inv j := by
    simp [oppKostantCycleRep_apply_last]
  right_inv w := by
    let j : Fin n := (w.1 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩).rev
    have hwlast : ((oppKostantCycleRep n j)⁻¹ * w.1) ∈
        (TauCeti.permCoxeterSystem n).parabolic (oppParabolicRootsGL1GLSub n) := by
      rw [mem_parabolic_oppParabolicRootsGL1GLSub_iff]
      intro h
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      have hjrev : w.1 ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = j.rev := by
        simp [j]
      rw [hjrev, oppKostantCycleRep_symm_apply_rev]
    exact Subtype.ext
      ((isMinimalCosetRep_oppKostantCycleRep n j).eq_of_inv_mul_mem _ w.2 hwlast)

/-- Forward application of `PadicHodge.oppKostantCycleRepEquiv`. -/
@[simp]
theorem oppKostantCycleRepEquiv_apply_coe (n : ℕ) [NeZero n] (j : Fin n) :
    (oppKostantCycleRepEquiv n j : Equiv.Perm (Fin n)) = oppKostantCycleRep n j := (rfl)

/-- Inverse application of `PadicHodge.oppKostantCycleRepEquiv`. -/
@[simp]
theorem oppKostantCycleRepEquiv_symm_apply (n : ℕ) [NeZero n]
    (w : {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (oppParabolicRootsGL1GLSub n) w}) :
    (oppKostantCycleRepEquiv n).symm w =
      (w.1 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩).rev := (rfl)

/-- When `0 < n`, there are exactly `n` minimal coset representatives for
`oppParabolicRootsGL1GLSub n`. -/
theorem natCard_minimalCosetRep_oppParabolicGL1GLSub (n : ℕ) [NeZero n] :
    Nat.card {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (oppParabolicRootsGL1GLSub n) w} = n :=
  (Nat.card_congr (oppKostantCycleRepEquiv n).symm).trans (Nat.card_fin n)

/-- For `n = 0`, `Equiv.Perm (Fin 0)` has `1` element, which is minimal for
`oppParabolicRootsGL1GLSub 0`. -/
theorem natCard_minimalCosetRep_oppParabolicGL1GLSub_zero :
    Nat.card {w : Equiv.Perm (Fin 0) //
      (TauCeti.permCoxeterSystem 0).IsMinimalCosetRep (oppParabolicRootsGL1GLSub 0) w} = 1 := by
  have : Unique {w : Equiv.Perm (Fin 0) //
      (TauCeti.permCoxeterSystem 0).IsMinimalCosetRep (oppParabolicRootsGL1GLSub 0) w} :=
    ⟨⟨⟨1, CoxeterSystem.isMinimalCosetRep_one _ _⟩⟩,
      fun w ↦ Subtype.ext (Subsingleton.elim w.1 1)⟩
  exact Nat.card_unique

/-- General cardinality formula for minimal coset representatives of
`oppParabolicRootsGL1GLSub n`. -/
theorem natCard_minimalCosetRep_oppParabolicGL1GLSub_eq (n : ℕ) :
    Nat.card {w : Equiv.Perm (Fin n) //
      (TauCeti.permCoxeterSystem n).IsMinimalCosetRep (oppParabolicRootsGL1GLSub n) w} =
      max n 1 := by
  cases n with
  | zero => exact natCard_minimalCosetRep_oppParabolicGL1GLSub_zero
  | succ m => simpa using natCard_minimalCosetRep_oppParabolicGL1GLSub (m + 1)

end ParabolicKostant

/-! ### 2. ρ-shifted Weyl dot action, dual dominant weights, and BGG Hodge–Tate weights -/

section WeylDotAndBGGWeights

/-- The standard half-sum-of-positive-roots shift vector $\rho_n(i) = (n - 1) - i$ on
`Fin n → ℤ`. -/
def rhoShiftVec (n : ℕ) : Fin n → ℤ := fun i ↦ (n - 1 : ℤ) - i

/-- Unfolded definition of `PadicHodge.rhoShiftVec`. -/
theorem rhoShiftVec_def (n : ℕ) : rhoShiftVec n = fun i : Fin n ↦ (n - 1 : ℤ) - i := (rfl)

/-- Evaluation of `PadicHodge.rhoShiftVec` at `i : Fin n`. -/
@[grind =]
theorem rhoShiftVec_apply (n : ℕ) (i : Fin n) : rhoShiftVec n i = (n - 1 : ℤ) - i := (rfl)

/-- For `i : Fin n`, `rhoShiftVec n i` equals `(i.rev : ℤ)`. -/
theorem rhoShiftVec_eq_rev {n : ℕ} (i : Fin n) : rhoShiftVec n i = (i.rev : ℤ) := by
  rw [rhoShiftVec_apply, Fin.val_rev]
  have hlt : i.val < n := i.isLt
  omega

/-- The $\rho$-shifted left Weyl dot action $w \cdot v := w(v + \rho_n) - \rho_n$, given
coordinatewise by $(w \cdot v)_i = (v(w^{-1} i) + \rho_n(w^{-1} i)) - \rho_n(i)$. -/
def weylDotAction {n : ℕ} (w : Equiv.Perm (Fin n)) (v : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ (v (w⁻¹ i) + rhoShiftVec n (w⁻¹ i)) - rhoShiftVec n i

/-- Unfolded definition of `PadicHodge.weylDotAction`. -/
theorem weylDotAction_def {n : ℕ} (w : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    weylDotAction w v = fun i ↦ (v (w⁻¹ i) + rhoShiftVec n (w⁻¹ i)) - rhoShiftVec n i := (rfl)

/-- Coordinate evaluation of `PadicHodge.weylDotAction`. -/
@[grind =]
theorem weylDotAction_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (v : Fin n → ℤ) (i : Fin n) :
    weylDotAction w v i = (v (w⁻¹ i) + rhoShiftVec n (w⁻¹ i)) - rhoShiftVec n i := (rfl)

/-- The identity permutation acts trivially under `PadicHodge.weylDotAction`. -/
@[simp, grind =]
theorem weylDotAction_one {n : ℕ} (v : Fin n → ℤ) : weylDotAction 1 v = v := by
  ext i
  simp [weylDotAction_apply]

/-- `PadicHodge.weylDotAction` is a left group action of `Equiv.Perm (Fin n)` on `Fin n → ℤ`. -/
theorem weylDotAction_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    weylDotAction (w₁ * w₂) v = weylDotAction w₁ (weylDotAction w₂ v) := by
  ext i
  simp only [weylDotAction_apply, mul_inv_rev, Equiv.Perm.mul_apply]
  ring

/-- Adding any constant `c : ℤ` to `rhoShiftVec n` leaves `PadicHodge.weylDotAction` invariant. -/
theorem weylDotAction_const_shift_invariant {n : ℕ} (w : Equiv.Perm (Fin n))
    (v : Fin n → ℤ) (c : ℤ) :
    (fun i ↦ (v (w⁻¹ i) + (rhoShiftVec n (w⁻¹ i) + c)) - (rhoShiftVec n i + c)) =
      weylDotAction w v := by
  ext i
  rw [weylDotAction_apply]
  ring

/-- The $j$-th dual BGG shifted Hodge–Tate weight of a dominant weight `a`, defined via the
$\rho$-shifted Weyl dot action of the left minimal Kostant representative `(kostantCycleRep n j)⁻¹`
on `a.dual` evaluated at coordinate `0`. -/
def bggShiftedHTWeight {n : ℕ} (a : TauCeti.DominantWeight n) (j : Fin n) : ℤ :=
  -(weylDotAction (kostantCycleRep n j)⁻¹ a.dual.1 ⟨0, j.pos⟩)

/-- Unfolded definition of `PadicHodge.bggShiftedHTWeight`. -/
theorem bggShiftedHTWeight_def {n : ℕ} (a : TauCeti.DominantWeight n) (j : Fin n) :
    bggShiftedHTWeight a j =
      -(weylDotAction (kostantCycleRep n j)⁻¹ a.dual.1 ⟨0, j.pos⟩) := (rfl)

/-- Explicit formula for `PadicHodge.bggShiftedHTWeight`:
`bggShiftedHTWeight a j = a.1 j.rev + (j : ℤ)`. -/
@[simp, grind =]
theorem bggShiftedHTWeight_eq {n : ℕ} (a : TauCeti.DominantWeight n) (j : Fin n) :
    bggShiftedHTWeight a j = a.1 j.rev + (j : ℤ) := by
  rw [bggShiftedHTWeight_def, weylDotAction_apply, inv_inv, kostantCycleRep_apply_zero,
    TauCeti.DominantWeight.dual_apply, rhoShiftVec_apply, rhoShiftVec_apply]
  simp only [Int.ofNat_zero, sub_zero]
  ring

/-- The opposite left Kostant representative `(oppKostantCycleRep n j)⁻¹` acting on `a` via the
Weyl dot action evaluates at the last coordinate `n - 1` to `a.1 j.rev + (j : ℤ)`. -/
theorem oppKostant_weylDotAction_last {n : ℕ} (a : TauCeti.DominantWeight n) (j : Fin n) :
    weylDotAction (oppKostantCycleRep n j)⁻¹ a.1 ⟨n - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩ =
      a.1 j.rev + (j : ℤ) := by
  rw [weylDotAction_apply, inv_inv, oppKostantCycleRep_apply_last, rhoShiftVec_eq_rev,
    Fin.rev_rev, rhoShiftVec_eq_rev]
  have hrevlast : (⟨n - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩ : Fin n).rev = ⟨0, j.pos⟩ := by
    rw [Fin.ext_iff, Fin.val_rev]
    have := j.pos
    dsimp only
    omega
  rw [hrevlast]
  simp only [Int.ofNat_zero, sub_zero]

/-- All `n` shifted BGG Hodge–Tate weights `bggShiftedHTWeight a j` are strictly increasing in
`j : Fin n`, hence pairwise distinct. -/
theorem strictMono_bggShiftedHTWeight {n : ℕ} (a : TauCeti.DominantWeight n) :
    StrictMono (bggShiftedHTWeight a) := by
  intro i j hij
  rw [bggShiftedHTWeight_eq, bggShiftedHTWeight_eq]
  have ha : a.1 i.rev ≤ a.1 j.rev := a.2 (Fin.rev_le_rev.mpr hij.le)
  have hlt : (i : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr hij
  omega

/-- Successive difference of adjacent BGG shifted Hodge–Tate weights. -/
theorem bggShiftedHTWeight_succ_sub {n : ℕ} (a : TauCeti.DominantWeight n) {j : ℕ}
    (h : j + 1 < n) :
    bggShiftedHTWeight a ⟨j + 1, h⟩ - bggShiftedHTWeight a ⟨j, Nat.lt_of_succ_lt h⟩ =
      (a.1 ⟨n - 2 - j, by omega⟩ - a.1 ⟨n - 1 - j, by omega⟩) + 1 := by
  rw [bggShiftedHTWeight_eq, bggShiftedHTWeight_eq]
  have hr1 : (⟨j + 1, h⟩ : Fin n).rev = ⟨n - 2 - j, by omega⟩ := by
    rw [Fin.ext_iff, Fin.val_rev]; dsimp only; omega
  have hr0 : (⟨j, Nat.lt_of_succ_lt h⟩ : Fin n).rev = ⟨n - 1 - j, by omega⟩ := by
    rw [Fin.ext_iff, Fin.val_rev]; dsimp only; omega
  rw [hr1, hr0]
  dsimp only
  omega

/-- Adjacent BGG shifted Hodge–Tate weights differ by at least `1`. -/
theorem one_le_bggShiftedHTWeight_succ_sub {n : ℕ} (a : TauCeti.DominantWeight n) {j : ℕ}
    (h : j + 1 < n) :
    1 ≤ bggShiftedHTWeight a ⟨j + 1, h⟩ - bggShiftedHTWeight a ⟨j, Nat.lt_of_succ_lt h⟩ := by
  rw [bggShiftedHTWeight_succ_sub a h]
  have ha : a.1 ⟨n - 1 - j, by omega⟩ ≤ a.1 ⟨n - 2 - j, by omega⟩ :=
    a.2 (Fin.le_def.mpr (by dsimp; omega))
  omega

/-- BGG shifted Hodge–Tate weights of a dual dominant weight satisfy the symmetry
`w_j(a^\vee) = (n - 1) - w_{n - 1 - j}(a)`. -/
theorem bggShiftedHTWeight_dual {n : ℕ} (a : TauCeti.DominantWeight n)
    (j : Fin n) :
    bggShiftedHTWeight a.dual j = (n - 1 : ℤ) - bggShiftedHTWeight a j.rev := by
  rw [bggShiftedHTWeight_eq, bggShiftedHTWeight_eq, TauCeti.DominantWeight.dual_apply,
    Fin.rev_rev, Fin.val_rev]
  have hj : j.val < n := j.isLt
  omega

/-- A labeled family of dominant weights `a : ι → TauCeti.DominantWeight n` is **conjugate dual**
with respect to `c : ι → ι` if `a (c τ) = (a τ).dual` for every `τ : ι`. -/
def IsConjugateDualWeights {ι : Type*} {n : ℕ} (c : ι → ι)
    (a : ι → TauCeti.DominantWeight n) : Prop :=
  ∀ τ : ι, a (c τ) = (a τ).dual

/-- Unfolded definition of `PadicHodge.IsConjugateDualWeights`. -/
theorem isConjugateDualWeights_def {ι : Type*} {n : ℕ} (c : ι → ι)
    (a : ι → TauCeti.DominantWeight n) :
    IsConjugateDualWeights c a = ∀ τ : ι, a (c τ) = (a τ).dual := (rfl)

/-- Equivalence characterization of `PaperLib.PadicHodge.IsConjugateDualWeights`. -/
@[grind =]
theorem isConjugateDualWeights_iff {ι : Type*} {n : ℕ} {c : ι → ι}
    {a : ι → TauCeti.DominantWeight n} :
    IsConjugateDualWeights c a ↔ ∀ τ : ι, a (c τ) = (a τ).dual := Iff.rfl

/-- Conjugate-dual BGG Hodge–Tate weight symmetry across embeddings `τ` and `c τ`. -/
theorem bggShiftedHTWeight_conjugate {ι : Type*} {n : ℕ} {c : ι → ι}
    {a : ι → TauCeti.DominantWeight n} (hc : IsConjugateDualWeights c a) (τ : ι) (j : Fin n) :
    bggShiftedHTWeight (a (c τ)) j = (n - 1 : ℤ) - bggShiftedHTWeight (a τ) j.rev := by
  rw [hc τ, bggShiftedHTWeight_dual]

end WeylDotAndBGGWeights

/-! ### 3. BGG Hodge filtration, multiplicity-one theorem, and n = 2 bridge -/

section BGGFiltration

/-- The canonical **BGG Hodge filtration** on `Fin n → K` associated to a dominant weight `a`,
with `i`-th step spanned by standard basis vectors of shifted weight at least `i`. -/
noncomputable def bggHodgeFiltration (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) : ℤ → Submodule K (Fin n → K) :=
  fun i ↦ Submodule.span K (Pi.basisFun K (Fin n) '' {j : Fin n | i ≤ bggShiftedHTWeight a j})

/-- Unfolded definition of `PadicHodge.bggHodgeFiltration`. -/
theorem bggHodgeFiltration_def (K : Type*) [Field K] {n : ℕ} (a : TauCeti.DominantWeight n) :
    bggHodgeFiltration K a = fun i ↦
      Submodule.span K (Pi.basisFun K (Fin n) '' {j : Fin n | i ≤ bggShiftedHTWeight a j}) :=
  (rfl)

/-- Evaluation of `PadicHodge.bggHodgeFiltration` at degree `i : ℤ`. -/
@[grind =]
theorem bggHodgeFiltration_apply (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (i : ℤ) :
    bggHodgeFiltration K a i =
      Submodule.span K (Pi.basisFun K (Fin n) '' {j : Fin n | i ≤ bggShiftedHTWeight a j}) :=
  (rfl)

/-- The standard basis `Pi.basisFun K (Fin n)` with weights `bggShiftedHTWeight a` is adapted to
`PadicHodge.bggHodgeFiltration K a`. -/
theorem isAdaptedZBasis_bggHodgeFiltration (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) :
    Submodule.IsAdaptedZBasis (bggHodgeFiltration K a) (Pi.basisFun K (Fin n))
      (bggShiftedHTWeight a) := by
  intro i
  rfl

/-- Membership characterization for `PadicHodge.bggHodgeFiltration`. -/
@[grind =]
theorem mem_bggHodgeFiltration_iff (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) {i : ℤ} {v : Fin n → K} :
    v ∈ bggHodgeFiltration K a i ↔ ∀ j : Fin n, bggShiftedHTWeight a j < i → v j = 0 := by
  have h := (Submodule.isAdaptedZBasis_iff_repr (Pi.basisFun K (Fin n))
    (bggShiftedHTWeight a)).mp (isAdaptedZBasis_bggHodgeFiltration K a) i v
  simpa using h

/-- `PadicHodge.bggHodgeFiltration K a` is an exhaustive separated decreasing filtration. -/
theorem isExhaustiveSeparatedDecreasing_bggHodgeFiltration (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) :
    Submodule.IsExhaustiveSeparatedDecreasing (bggHodgeFiltration K a) :=
  (isAdaptedZBasis_bggHodgeFiltration K a).isExhaustiveSeparatedDecreasing

/-- The Hodge endpoint of `PadicHodge.bggHodgeFiltration K a` equals the sum of all `n` BGG
shifted Hodge–Tate weights. -/
theorem hodgeEndpoint_bggHodgeFiltration (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) :
    Submodule.hodgeEndpoint (bggHodgeFiltration K a) = ∑ j : Fin n, bggShiftedHTWeight a j :=
  (isAdaptedZBasis_bggHodgeFiltration K a).hodgeEndpoint_eq_sum

/-- Explicit sum formula for the Hodge endpoint of `PadicHodge.bggHodgeFiltration K a`. -/
theorem hodgeEndpoint_bggHodgeFiltration_eq (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) :
    Submodule.hodgeEndpoint (bggHodgeFiltration K a) =
      (∑ j : Fin n, a.1 j) + ∑ j : Fin n, (j : ℤ) := by
  rw [hodgeEndpoint_bggHodgeFiltration]
  simp_rw [bggShiftedHTWeight_eq, Finset.sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩)
    _ _ fun _ ↦ rfl

/-- Dimension of the `i`-th step of `PadicHodge.bggHodgeFiltration K a`. -/
theorem finrank_bggHodgeFiltration (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (i : ℤ) :
    Module.finrank K (bggHodgeFiltration K a i) =
      (Finset.univ.filter fun j : Fin n ↦ i ≤ bggShiftedHTWeight a j).card := by
  rw [(isAdaptedZBasis_bggHodgeFiltration K a).finrank_eq_card i,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Graded dimension formula for `PadicHodge.bggHodgeFiltration K a` at degree `m : ℤ`. -/
theorem zGradedDim_bggHodgeFiltration_eq_card (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (m : ℤ) :
    Submodule.zGradedDim (bggHodgeFiltration K a) m =
      (Finset.univ.filter fun j : Fin n ↦ bggShiftedHTWeight a j = m).card := by
  have hanti := (isExhaustiveSeparatedDecreasing_bggHodgeFiltration K a).antitone
  rw [Submodule.zGradedDim_eq_sub (hanti (by omega)), finrank_bggHodgeFiltration,
    finrank_bggHodgeFiltration]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ m + 1 ≤ bggShiftedHTWeight a j) ⊆
      (Finset.univ.filter fun j : Fin n ↦ m ≤ bggShiftedHTWeight a j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- **Multiplicity-one theorem (graded jump value)**: at each BGG shifted Hodge–Tate weight
`bggShiftedHTWeight a j`, the associated graded piece of `bggHodgeFiltration K a` has dimension
`1`. -/
theorem zGradedDim_bggHodgeFiltration_eq_one (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (j : Fin n) :
    Submodule.zGradedDim (bggHodgeFiltration K a) (bggShiftedHTWeight a j) = 1 := by
  rw [zGradedDim_bggHodgeFiltration_eq_card]
  have hflt : (Finset.univ.filter fun k : Fin n ↦
        bggShiftedHTWeight a k = bggShiftedHTWeight a j) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (strictMono_bggShiftedHTWeight a).injective.eq_iff
  rw [hflt, Finset.card_singleton]

/-- Outside the BGG shifted Hodge–Tate weights, the associated graded piece of
`bggHodgeFiltration K a` has dimension `0`. -/
theorem zGradedDim_bggHodgeFiltration_eq_zero (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) {m : ℤ} (hm : ∀ j : Fin n, bggShiftedHTWeight a j ≠ m) :
    Submodule.zGradedDim (bggHodgeFiltration K a) m = 0 := by
  rw [zGradedDim_bggHodgeFiltration_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact hm j

/-- Every associated graded piece of `bggHodgeFiltration K a` has dimension at most `1`. -/
theorem zGradedDim_bggHodgeFiltration_le_one (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (m : ℤ) :
    Submodule.zGradedDim (bggHodgeFiltration K a) m ≤ 1 := by
  by_cases hm : ∃ j : Fin n, bggShiftedHTWeight a j = m
  · obtain ⟨j, rfl⟩ := hm
    rw [zGradedDim_bggHodgeFiltration_eq_one]
  · push Not at hm
    rw [zGradedDim_bggHodgeFiltration_eq_zero K a hm]
    exact Nat.zero_le 1

/-- The graded jumps of `PadicHodge.bggHodgeFiltration K a` are precisely the BGG shifted
Hodge–Tate weights `bggShiftedHTWeight a j`. -/
theorem hasGradedJump_bggHodgeFiltration_iff (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (m : ℤ) :
    Submodule.HasGradedJump (bggHodgeFiltration K a) m ↔
      ∃ j : Fin n, bggShiftedHTWeight a j = m := by
  have hanti := (isExhaustiveSeparatedDecreasing_bggHodgeFiltration K a).antitone
  rw [← Submodule.zGradedDim_pos_iff_hasGradedJump (hanti (by omega)),
    zGradedDim_bggHodgeFiltration_eq_card, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Under the arithmetic `-j` sign convention, the Hodge–Tate weights of
`PadicHodge.bggHodgeFiltration K a` are precisely `-bggShiftedHTWeight a j`. -/
theorem isHodgeTateWeight_bggHodgeFiltration_iff (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (m : ℤ) :
    Submodule.IsHodgeTateWeight (bggHodgeFiltration K a) m ↔
      ∃ j : Fin n, -bggShiftedHTWeight a j = m := by
  rw [Submodule.isHodgeTateWeight_iff_hasGradedJump_neg, hasGradedJump_bggHodgeFiltration_iff]
  exact exists_congr fun j ↦ neg_eq_iff_eq_neg.symm

/-- At every negated BGG weight `-bggShiftedHTWeight a j`, `Submodule.hodgeTateMultiplicity` of
`bggHodgeFiltration K a` equals `1`. -/
theorem hodgeTateMultiplicity_bggHodgeFiltration_eq_one (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (j : Fin n) :
    Submodule.hodgeTateMultiplicity (bggHodgeFiltration K a) (-bggShiftedHTWeight a j) = 1 := by
  rw [Submodule.hodgeTateMultiplicity_def, neg_neg]
  exact zGradedDim_bggHodgeFiltration_eq_one K a j

/-- Outside the negated BGG weights, `Submodule.hodgeTateMultiplicity` of
`bggHodgeFiltration K a` equals `0`. -/
theorem hodgeTateMultiplicity_bggHodgeFiltration_eq_zero (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) {m : ℤ}
    (hm : ∀ j : Fin n, -bggShiftedHTWeight a j ≠ m) :
    Submodule.hodgeTateMultiplicity (bggHodgeFiltration K a) m = 0 := by
  rw [Submodule.hodgeTateMultiplicity_def]
  exact zGradedDim_bggHodgeFiltration_eq_zero K a fun j h ↦ hm j (by omega)

/-- Every `Submodule.hodgeTateMultiplicity` of `bggHodgeFiltration K a` is at most `1`. -/
theorem hodgeTateMultiplicity_bggHodgeFiltration_le_one (K : Type*) [Field K] {n : ℕ}
    (a : TauCeti.DominantWeight n) (m : ℤ) :
    Submodule.hodgeTateMultiplicity (bggHodgeFiltration K a) m ≤ 1 := by
  rw [Submodule.hodgeTateMultiplicity_def]
  exact zGradedDim_bggHodgeFiltration_le_one K a (-m)

/-! #### Rank-two bridge to PadicLanglands.HodgeTateWeight -/

/-- For a regular dominant `lam : PadicLanglands.HodgeTateWeight`, the `0`-th BGG shifted
Hodge–Tate weight of `lam.toDominantWeight hlam` equals `lam.wt2`. -/
theorem bggShiftedHTWeight_toDominantWeight_zero
    {lam : PadicLanglands.HodgeTateWeight} (hlam : lam.IsRegularDominant) :
    bggShiftedHTWeight (lam.toDominantWeight hlam) 0 = lam.wt2 := by
  rw [bggShiftedHTWeight_eq, show (0 : Fin 2).rev = 1 from rfl,
    PadicLanglands.HodgeTateWeight.toDominantWeight_one]
  simp

/-- For a regular dominant `lam : PadicLanglands.HodgeTateWeight`, the `1`-st BGG shifted
Hodge–Tate weight of `lam.toDominantWeight hlam` equals `lam.wt1`. -/
theorem bggShiftedHTWeight_toDominantWeight_one
    {lam : PadicLanglands.HodgeTateWeight} (hlam : lam.IsRegularDominant) :
    bggShiftedHTWeight (lam.toDominantWeight hlam) 1 = lam.wt1 := by
  rw [bggShiftedHTWeight_eq, show (1 : Fin 2).rev = 0 from rfl,
    PadicLanglands.HodgeTateWeight.toDominantWeight_zero]
  simp

/-- General rank-two bridge matching `bggShiftedHTWeight` and `PadicLanglands.algTupleToHT`. -/
theorem bggShiftedHTWeight_toDominantWeight_rev
    {lam : PadicLanglands.HodgeTateWeight} (hlam : lam.IsRegularDominant) (j : Fin 2) :
    bggShiftedHTWeight (lam.toDominantWeight hlam) j.rev =
      PadicLanglands.algTupleToHT lam.toAlgTuple j := by
  fin_cases j <;> simp

/-- For `n = 2`, the Hodge endpoint of `bggHodgeFiltration K (lam.toDominantWeight hlam)`
equals `lam.totalWeight`. -/
theorem hodgeEndpoint_bggHodgeFiltration_toDominantWeight (K : Type*) [Field K]
    {lam : PadicLanglands.HodgeTateWeight} (hlam : lam.IsRegularDominant) :
    Submodule.hodgeEndpoint (bggHodgeFiltration K (lam.toDominantWeight hlam)) =
      lam.totalWeight := by
  rw [hodgeEndpoint_bggHodgeFiltration, Fin.sum_univ_two,
    bggShiftedHTWeight_toDominantWeight_zero, bggShiftedHTWeight_toDominantWeight_one,
    PadicLanglands.HodgeTateWeight.totalWeight_def, add_comm]

/-- For `n = 2`, the graded jumps of `bggHodgeFiltration K (lam.toDominantWeight hlam)` are
precisely `lam.wt2` and `lam.wt1`. -/
theorem hasGradedJump_bggHodgeFiltration_toDominantWeight_iff (K : Type*) [Field K]
    {lam : PadicLanglands.HodgeTateWeight} (hlam : lam.IsRegularDominant) (m : ℤ) :
    Submodule.HasGradedJump (bggHodgeFiltration K (lam.toDominantWeight hlam)) m ↔
      m = lam.wt2 ∨ m = lam.wt1 := by
  rw [hasGradedJump_bggHodgeFiltration_iff, Fin.exists_fin_two,
    bggShiftedHTWeight_toDominantWeight_zero, bggShiftedHTWeight_toDominantWeight_one]
  exact or_congr eq_comm eq_comm

/-- For `n = 2`, the Hodge–Tate weights (under the `-j` sign convention) of
`bggHodgeFiltration K (lam.toDominantWeight hlam)` are precisely `-lam.wt2` and `-lam.wt1`. -/
theorem isHodgeTateWeight_bggHodgeFiltration_toDominantWeight_iff (K : Type*) [Field K]
    {lam : PadicLanglands.HodgeTateWeight} (hlam : lam.IsRegularDominant) (m : ℤ) :
    Submodule.IsHodgeTateWeight (bggHodgeFiltration K (lam.toDominantWeight hlam)) m ↔
      m = -lam.wt2 ∨ m = -lam.wt1 := by
  rw [isHodgeTateWeight_bggHodgeFiltration_iff, Fin.exists_fin_two,
    bggShiftedHTWeight_toDominantWeight_zero, bggShiftedHTWeight_toDominantWeight_one]
  exact or_congr eq_comm eq_comm

end BGGFiltration

/-! ### 4. Sanity witnesses -/

section Witnesses

/- Concrete rank-3 dominant weight `(4, 1, -2)`. -/
private def bggWitnessWeight3 : TauCeti.DominantWeight 3 :=
  ⟨![4, 1, -2], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma bggWitnessWeight3_apply :
    bggWitnessWeight3.1 0 = 4 ∧ bggWitnessWeight3.1 1 = 1 ∧ bggWitnessWeight3.1 2 = -2 := by
  change ((![4, 1, -2] : Fin 3 → ℤ) 0 = 4) ∧ ((![4, 1, -2] : Fin 3 → ℤ) 1 = 1) ∧
    ((![4, 1, -2] : Fin 3 → ℤ) 2 = -2)
  decide

private lemma bggShiftedHTWeight_witness3_values :
    bggShiftedHTWeight bggWitnessWeight3 0 = -2 ∧
      bggShiftedHTWeight bggWitnessWeight3 1 = 2 ∧
      bggShiftedHTWeight bggWitnessWeight3 2 = 6 := by
  have ⟨h0, h1, h2⟩ := bggWitnessWeight3_apply
  simp only [bggShiftedHTWeight_eq, show (0 : Fin 3).rev = 2 from rfl,
    show (1 : Fin 3).rev = 1 from rfl, show (2 : Fin 3).rev = 0 from rfl, h0, h1, h2]
  decide

/- Positive witness: `bggWitnessWeight3.dual` has shifted weights `(-4, 0, 4)`,
matching `(3 - 1) - 6`, `(3 - 1) - 2`, and `(3 - 1) - (-2)`. -/
example :
    bggShiftedHTWeight bggWitnessWeight3.dual 0 = -4 ∧
      bggShiftedHTWeight bggWitnessWeight3.dual 1 = 0 ∧
      bggShiftedHTWeight bggWitnessWeight3.dual 2 = 4 ∧
      bggShiftedHTWeight bggWitnessWeight3.dual 0 =
        (3 - 1 : ℤ) - bggShiftedHTWeight bggWitnessWeight3 (0 : Fin 3).rev ∧
      bggShiftedHTWeight bggWitnessWeight3.dual 1 =
        (3 - 1 : ℤ) - bggShiftedHTWeight bggWitnessWeight3 (1 : Fin 3).rev ∧
      bggShiftedHTWeight bggWitnessWeight3.dual 2 =
        (3 - 1 : ℤ) - bggShiftedHTWeight bggWitnessWeight3 (2 : Fin 3).rev := by
  have ⟨h0, h1, h2⟩ := bggWitnessWeight3_apply
  have hd0 := bggShiftedHTWeight_dual bggWitnessWeight3 0
  have hd1 := bggShiftedHTWeight_dual bggWitnessWeight3 1
  have hd2 := bggShiftedHTWeight_dual bggWitnessWeight3 2
  refine ⟨?_, ?_, ?_, hd0, hd1, hd2⟩
  · simp only [bggShiftedHTWeight_eq, TauCeti.DominantWeight.dual_apply, Fin.rev_rev, h0]
    decide
  · simp only [bggShiftedHTWeight_eq, TauCeti.DominantWeight.dual_apply, Fin.rev_rev, h1]
    decide
  · simp only [bggShiftedHTWeight_eq, TauCeti.DominantWeight.dual_apply, Fin.rev_rev, h2]
    decide

/-- Negative non-vacuity witness: the simple reflection `s 1` in $S_3$ fails to be a minimal
coset representative for `parabolicRootsGL1GLSub 3`. -/
theorem not_isMinimalCosetRep_transposition_one_fin_three :
    ¬ (TauCeti.permCoxeterSystem 3).IsMinimalCosetRep
      (parabolicRootsGL1GLSub 3) ((TauCeti.permCoxeterSystem 3).simple (1 : Fin 2)) := by
  rw [isMinimalCosetRep_iff_strictMono_tail]
  intro h
  have hlt := h 1 2 (by decide) (by decide)
  rw [TauCeti.permCoxeterSystem_simple, transposition_eq_swap] at hlt
  have h1 : strand (n := 3) 1 = (1 : Fin 3) := Fin.ext (by simp)
  have h2 : strandSucc (n := 3) 1 = (2 : Fin 3) := Fin.ext (by simp)
  rw [h1, h2] at hlt
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
  exact absurd hlt (by decide)

/-- Non-vacuity witness for `PadicHodge.IsConjugateDualWeights` on `Bool` using
`(4, 1, -2)` and its dual. -/
theorem exists_isConjugateDualWeights_bool :
    ∃ (c : Bool → Bool) (a : Bool → TauCeti.DominantWeight 3),
      IsConjugateDualWeights c a := by
  refine ⟨Bool.not, fun b ↦ if b then bggWitnessWeight3 else bggWitnessWeight3.dual,
    fun b ↦ ?_⟩
  cases b <;> simp [TauCeti.DominantWeight.dual_dual]

/-- Negative non-tautology witness for `PadicHodge.IsConjugateDualWeights` on `Bool`. -/
theorem exists_not_isConjugateDualWeights_bool :
    ∃ (c : Bool → Bool) (a : Bool → TauCeti.DominantWeight 3),
      ¬ IsConjugateDualWeights c a := by
  refine ⟨id, fun _ ↦ bggWitnessWeight3, fun h ↦ ?_⟩
  have h0 := congrArg (fun x : TauCeti.DominantWeight 3 ↦ x.1 0) (h true)
  have ⟨w0, _, w2⟩ := bggWitnessWeight3_apply
  simp [TauCeti.DominantWeight.dual_apply, w0, w2] at h0

/- Concrete multiplicity-one and Hodge-endpoint witness for `bggHodgeFiltration ℚ
bggWitnessWeight3`. -/
example :
    Submodule.zGradedDim (bggHodgeFiltration ℚ bggWitnessWeight3) 2 = 1 ∧
      Submodule.zGradedDim (bggHodgeFiltration ℚ bggWitnessWeight3) 3 = 0 ∧
      Submodule.hodgeTateMultiplicity (bggHodgeFiltration ℚ bggWitnessWeight3) (-6) = 1 ∧
      Submodule.hodgeEndpoint (bggHodgeFiltration ℚ bggWitnessWeight3) = 6 := by
  have ⟨w0, w1, w2⟩ := bggShiftedHTWeight_witness3_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← w1]
    exact zGradedDim_bggHodgeFiltration_eq_one ℚ bggWitnessWeight3 1
  · refine zGradedDim_bggHodgeFiltration_eq_zero ℚ bggWitnessWeight3 fun j ↦ ?_
    fin_cases j
    · change bggShiftedHTWeight bggWitnessWeight3 0 ≠ 3; rw [w0]; decide
    · change bggShiftedHTWeight bggWitnessWeight3 1 ≠ 3; rw [w1]; decide
    · change bggShiftedHTWeight bggWitnessWeight3 2 ≠ 3; rw [w2]; decide
  · rw [show (-6 : ℤ) = -bggShiftedHTWeight bggWitnessWeight3 2 by omega]
    exact hodgeTateMultiplicity_bggHodgeFiltration_eq_one ℚ bggWitnessWeight3 2
  · rw [hodgeEndpoint_bggHodgeFiltration, Fin.sum_univ_three, w0, w1, w2]
    norm_num

end Witnesses

end PaperLib.PadicHodge
