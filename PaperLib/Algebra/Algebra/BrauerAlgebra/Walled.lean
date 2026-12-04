/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.BrauerAlgebra.Basic
public import TauCeti.Combinatorics.Brauer.Labelling

/-!
# Walled Brauer Subalgebras and Partial Transposition on Brauer Diagrams

This module develops the combinatorial and algebraic theory of the **walled Brauer algebra**
`PaperLib.WalledBrauer.walledSubalgebra R δ m n` as the subalgebra of
`TauCeti.BrauerAlgebra R δ (m + n)` spanned by walled Brauer diagrams with `m` left strands and
`n` right strands (`PaperLib.WalledBrauer.IsWalled`), together with diagrammatic and algebraic
partial transposition (`PaperLib.WalledBrauer.partialTransposeDiagram` and
`PaperLib.WalledBrauer.partialTransposeGroupAlg`) relating the group algebra `R[S_{m+n}]` linearly
to `PaperLib.WalledBrauer.walledSubalgebra R δ m n`.

## Main declarations

* `PaperLib.WalledBrauer.wallCharge`, `PaperLib.WalledBrauer.wallRightSwap`: boundary side-row
  parity charge on `Fin (m + n) ⊕ Fin (m + n)` and the involution swapping top and bottom endpoints
  on the right `n` strands.
* `PaperLib.WalledBrauer.IsWalled`: predicate characterizing Brauer diagrams whose arcs connect
  opposite sides of the wall when horizontal (caps/cups) and the same side when vertical (through
  strands), closed under `TauCeti.composeDiagram` and `TauCeti.BrauerDiagram.flip`.
* `PaperLib.WalledBrauer.partialTransposeDiagram`, `PaperLib.WalledBrauer.permToWalled`,
  `PaperLib.WalledBrauer.permToWalledEquiv`, `PaperLib.WalledBrauer.card_walledDiagram`: partial
  transposition on `TauCeti.BrauerDiagram (m + n)` giving an explicit bijection
  `Equiv.Perm (Fin (m + n)) ≃ {D : BrauerDiagram (m + n) // IsWalled m n D}` and rank
  `(m + n)!`.
* `PaperLib.WalledBrauer.walledSubalgebra`, `PaperLib.WalledBrauer.walledBasis`,
  `PaperLib.WalledBrauer.finrank_walledSubalgebra`,
  `PaperLib.WalledBrauer.partialTransposeGroupAlg`: the walled Brauer `R`-subalgebra of
  `BrauerAlgebra R δ (m + n)`, its canonical diagram basis of rank `(m + n)!`, stability under
  `flipLinearEquiv` and `mapRingHom`, and the linear isomorphism
  `MonoidAlgebra R (Equiv.Perm (Fin (m + n))) ≃ₗ[R] walledSubalgebra R δ m n`.
-/

public section

namespace PaperLib.WalledBrauer

open scoped Nat
open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra
open PaperLib.BrauerDiagram PaperLib.BrauerAlgebra

/-! ### 1. Wall Charge, Right-Strand Boundary Swap, and Walled Diagrams -/

section WalledCombinatorics

/-- Parity charge on boundary points `Fin (m + n) ⊕ Fin (m + n)` assigning `false` to bottom-left
and top-right points, and `true` to bottom-right and top-left points across the wall at `m`. -/
def wallCharge (m n : ℕ) : Fin (m + n) ⊕ Fin (m + n) → Bool
  | Sum.inl i => decide (m ≤ (i : ℕ))
  | Sum.inr j => decide ((j : ℕ) < m)

/-- Definitional expansion of `PaperLib.WalledBrauer.wallCharge`. -/
theorem wallCharge_def (m n : ℕ) (x : Fin (m + n) ⊕ Fin (m + n)) :
    wallCharge m n x = match x with
      | Sum.inl i => decide (m ≤ (i : ℕ))
      | Sum.inr j => decide ((j : ℕ) < m) := by rfl

@[simp, grind =]
theorem wallCharge_inl (m n : ℕ) (i : Fin (m + n)) :
    wallCharge m n (Sum.inl i) = decide (m ≤ (i : ℕ)) := by rfl

@[simp, grind =]
theorem wallCharge_inr (m n : ℕ) (j : Fin (m + n)) :
    wallCharge m n (Sum.inr j) = decide ((j : ℕ) < m) := by rfl

@[simp, grind =]
theorem wallCharge_swap (m n : ℕ) (x : Fin (m + n) ⊕ Fin (m + n)) :
    wallCharge m n x.swap = !(wallCharge m n x) := by
  rcases x with i | j
  · by_cases h : m ≤ (i : ℕ)
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  · by_cases h : (j : ℕ) < m
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]

private def wallRightSwapFun (m n : ℕ) :
    Fin (m + n) ⊕ Fin (m + n) → Fin (m + n) ⊕ Fin (m + n)
  | Sum.inl i => if m ≤ (i : ℕ) then Sum.inr i else Sum.inl i
  | Sum.inr j => if m ≤ (j : ℕ) then Sum.inl j else Sum.inr j

private theorem wallRightSwapFun_involutive (m n : ℕ) :
    Function.Involutive (wallRightSwapFun m n) := fun x ↦ by
  rcases x with i | j <;> dsimp only [wallRightSwapFun] <;> split_ifs <;> simp_all

/-- Boundary permutation on `Fin (m + n) ⊕ Fin (m + n)` fixing the left `m` strands and swapping
top and bottom endpoints on the right `n` strands. -/
def wallRightSwap (m n : ℕ) : Equiv.Perm (Fin (m + n) ⊕ Fin (m + n)) :=
  Function.Involutive.toPerm (wallRightSwapFun m n) (wallRightSwapFun_involutive m n)

/-- Pointwise formula for `PaperLib.WalledBrauer.wallRightSwap`. -/
theorem wallRightSwap_def (m n : ℕ) (x : Fin (m + n) ⊕ Fin (m + n)) :
    wallRightSwap m n x = match x with
      | Sum.inl i => if m ≤ (i : ℕ) then Sum.inr i else Sum.inl i
      | Sum.inr j => if m ≤ (j : ℕ) then Sum.inl j else Sum.inr j := by
  rcases x with i | j <;> rfl

@[simp, grind =]
theorem wallRightSwap_inl (m n : ℕ) (i : Fin (m + n)) :
    wallRightSwap m n (Sum.inl i) = if m ≤ (i : ℕ) then Sum.inr i else Sum.inl i := by rfl

@[simp, grind =]
theorem wallRightSwap_inr (m n : ℕ) (j : Fin (m + n)) :
    wallRightSwap m n (Sum.inr j) = if m ≤ (j : ℕ) then Sum.inl j else Sum.inr j := by rfl

theorem wallRightSwap_inl_of_lt (m n : ℕ) {i : Fin (m + n)} (hi : (i : ℕ) < m) :
    wallRightSwap m n (Sum.inl i) = Sum.inl i := by
  rw [wallRightSwap_inl, ite_eq_right (not_le.mpr hi)]

theorem wallRightSwap_inl_of_le (m n : ℕ) {i : Fin (m + n)} (hi : m ≤ (i : ℕ)) :
    wallRightSwap m n (Sum.inl i) = Sum.inr i := by
  rw [wallRightSwap_inl, ite_eq_left hi]

theorem wallRightSwap_inr_of_lt (m n : ℕ) {j : Fin (m + n)} (hj : (j : ℕ) < m) :
    wallRightSwap m n (Sum.inr j) = Sum.inr j := by
  rw [wallRightSwap_inr, ite_eq_right (not_le.mpr hj)]

theorem wallRightSwap_inr_of_le (m n : ℕ) {j : Fin (m + n)} (hj : m ≤ (j : ℕ)) :
    wallRightSwap m n (Sum.inr j) = Sum.inl j := by
  rw [wallRightSwap_inr, ite_eq_left hj]

@[simp, grind =]
theorem wallRightSwap_apply_apply (m n : ℕ) (x : Fin (m + n) ⊕ Fin (m + n)) :
    wallRightSwap m n (wallRightSwap m n x) = x :=
  wallRightSwapFun_involutive m n x

@[simp]
theorem wallRightSwap_symm (m n : ℕ) : (wallRightSwap m n).symm = wallRightSwap m n := by
  ext x; exact (wallRightSwap m n).symm_apply_eq.mpr (wallRightSwap_apply_apply m n x).symm

/-- Swapping right-strand top and bottom endpoints turns `wallCharge` into `Sum.isRight`. -/
theorem isRight_wallRightSwap (m n : ℕ) (x : Fin (m + n) ⊕ Fin (m + n)) :
    (wallRightSwap m n x).isRight = wallCharge m n x := by
  rcases x with i | j
  · by_cases h : m ≤ (i : ℕ) <;> simp [h]
  · by_cases h : m ≤ (j : ℕ) <;> simp [h]; omega

/-- Evaluating `wallCharge` after `wallRightSwap` recovers `Sum.isRight`. -/
theorem wallCharge_wallRightSwap (m n : ℕ) (x : Fin (m + n) ⊕ Fin (m + n)) :
    wallCharge m n (wallRightSwap m n x) = x.isRight := by
  simpa only [wallRightSwap_apply_apply] using
    (isRight_wallRightSwap m n (wallRightSwap m n x)).symm

/-- A Brauer diagram `D` on `m + n` strands is **walled** with respect to the wall between the
first `m` and last `n` strands when every arc connects opposite sides of the wall if it lies in a
single row, and the same side of the wall if it connects the bottom and top rows; equivalently,
every matched pair carries opposite `PaperLib.WalledBrauer.wallCharge`. -/
def IsWalled (m n : ℕ) (D : BrauerDiagram (m + n)) : Prop :=
  ∀ x : Fin (m + n) ⊕ Fin (m + n), wallCharge m n (D.val x) ≠ wallCharge m n x

/-- Definitional expansion of `PaperLib.WalledBrauer.IsWalled`. -/
theorem isWalled_def (m n : ℕ) (D : BrauerDiagram (m + n)) :
    IsWalled m n D ↔ ∀ x, wallCharge m n (D.val x) ≠ wallCharge m n x := Iff.rfl

instance instDecidablePredIsWalled (m n : ℕ) : DecidablePred (IsWalled m n) :=
  fun D ↦ inferInstanceAs (Decidable (∀ x, wallCharge m n (D.val x) ≠ wallCharge m n x))

/-- Explicit row-and-wall characterization of `PaperLib.WalledBrauer.IsWalled`. -/
theorem isWalled_iff (m n : ℕ) (D : BrauerDiagram (m + n)) :
    IsWalled m n D ↔
      (∀ i j, D.val (Sum.inl i) = Sum.inl j → (m ≤ (i : ℕ) ↔ (j : ℕ) < m)) ∧
      (∀ i j, D.val (Sum.inr i) = Sum.inr j → (m ≤ (i : ℕ) ↔ (j : ℕ) < m)) ∧
      (∀ i j, D.val (Sum.inl i) = Sum.inr j → (m ≤ (i : ℕ) ↔ m ≤ (j : ℕ))) := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hc := h (Sum.inl i); rw [hij] at hc
      simp only [wallCharge_inl, ne_eq, decide_eq_decide] at hc; omega
    · have hc := h (Sum.inr i); rw [hij] at hc
      simp only [wallCharge_inr, ne_eq, decide_eq_decide] at hc; omega
    · have hc := h (Sum.inl i); rw [hij] at hc
      simp only [wallCharge_inr, wallCharge_inl, ne_eq, decide_eq_decide] at hc; omega
  · rintro ⟨hbb, htt, hbt⟩ x
    rcases x with i | j
    · rcases h : D.val (Sum.inl i) with j | j
      · have := hbb i j h; simp only [wallCharge_inl, ne_eq, decide_eq_decide]; omega
      · have := hbt i j h
        simp only [wallCharge_inr, wallCharge_inl, ne_eq, decide_eq_decide]; omega
    · rcases h : D.val (Sum.inr j) with i | i
      · have := hbt i j (D.apply_eq_of_apply_eq h)
        simp only [wallCharge_inl, wallCharge_inr, ne_eq, decide_eq_decide]; omega
      · have := htt j i h; simp only [wallCharge_inr, ne_eq, decide_eq_decide]; omega

/-- The identity diagram is walled for all `(m, n)`. -/
@[simp]
theorem isWalled_permToBrauer_one (m n : ℕ) : IsWalled m n (permToBrauer 1) := by
  intro x; rcases x with i | j
  · simp [wallCharge_inl, wallCharge_inr]; omega
  · simp [wallCharge_inl, wallCharge_inr, ← Equiv.Perm.inv_def]; omega

/-- Vertical reflection `flip` preserves and reflects `PaperLib.WalledBrauer.IsWalled`. -/
@[simp]
theorem isWalled_flip_iff (m n : ℕ) (D : BrauerDiagram (m + n)) :
    IsWalled m n D.flip ↔ IsWalled m n D := by
  simp only [isWalled_def, flip_val, wallCharge_swap]
  constructor
  · intro h x; have hx := h x.swap; simp only [Sum.swap_swap] at hx; simpa using hx
  · intro h x; exact by simpa using h x.swap

private def stackStateCharge (m n : ℕ) : Fin (m + n) ⊕ Fin (m + n) → Bool :=
  wallCharge m n

private theorem stackStart_charge_of_isWalled {m n : ℕ} {D₁ D₂ : BrauerDiagram (m + n)}
    (h₁ : IsWalled m n D₁) (h₂ : IsWalled m n D₂) (x : Fin (m + n) ⊕ Fin (m + n)) :
    match stackStart D₁ D₂ x with
    | Sum.inl y => wallCharge m n y ≠ wallCharge m n x
    | Sum.inr s => stackStateCharge m n s = wallCharge m n x := by
  rcases x with i | j <;> simp only [stackStart_inl, stackStart_inr]
  · rcases h : D₂.val (Sum.inl i) with i' | a
    · simp only [Sum.elim_inl]
      have hc := h₂ (Sum.inl i); rwa [h] at hc
    · simp only [Sum.elim_inr, stackStateCharge, wallCharge_inl]
      have hc := h₂ (Sum.inl i); rw [h] at hc
      simp only [wallCharge_inr, wallCharge_inl, ne_eq, decide_eq_decide] at hc ⊢
      omega
  · rcases h : D₁.val (Sum.inr j) with a | j'
    · simp only [Sum.elim_inl, stackStateCharge, wallCharge_inr]
      have hc := h₁ (Sum.inr j); rw [h] at hc
      simp only [wallCharge_inl, wallCharge_inr, ne_eq, decide_eq_decide] at hc ⊢
      omega
    · simp only [Sum.elim_inr]
      have hc := h₁ (Sum.inr j); rwa [h] at hc

private theorem stackStep_charge_of_isWalled {m n : ℕ} {D₁ D₂ : BrauerDiagram (m + n)}
    (h₁ : IsWalled m n D₁) (h₂ : IsWalled m n D₂) (u : Fin (m + n) ⊕ Fin (m + n)) :
    match stackStep D₁ D₂ u with
    | Sum.inl y => wallCharge m n y ≠ stackStateCharge m n u
    | Sum.inr v => stackStateCharge m n v = stackStateCharge m n u := by
  rcases u with a | a <;> simp only [stackStep_inl, stackStep_inr]
  · rcases h : D₁.val (Sum.inl a) with a' | j
    · simp only [Sum.elim_inl, stackStateCharge, wallCharge_inr, wallCharge_inl]
      have hc := h₁ (Sum.inl a); rw [h] at hc
      simp only [wallCharge_inl, ne_eq, decide_eq_decide] at hc ⊢
      omega
    · simp only [Sum.elim_inr, stackStateCharge]
      have hc := h₁ (Sum.inl a); rwa [h] at hc
  · rcases h : D₂.val (Sum.inr a) with i | a'
    · simp only [Sum.elim_inl, stackStateCharge]
      have hc := h₂ (Sum.inr a); rwa [h] at hc
    · simp only [Sum.elim_inr, stackStateCharge, wallCharge_inl, wallCharge_inr]
      have hc := h₂ (Sum.inr a); rw [h] at hc
      simp only [wallCharge_inr, ne_eq, decide_eq_decide] at hc ⊢
      omega

private theorem stackStep_reflTransGen_charge {m n : ℕ} {D₁ D₂ : BrauerDiagram (m + n)}
    (h₁ : IsWalled m n D₁) (h₂ : IsWalled m n D₂) {s t : Fin (m + n) ⊕ Fin (m + n)}
    (h : Relation.ReflTransGen (fun u v ↦ stackStep D₁ D₂ u = Sum.inr v) s t) :
    stackStateCharge m n t = stackStateCharge m n s := by
  induction h with
  | refl => rfl
  | @tail u v _ huv ih =>
    have hstep := stackStep_charge_of_isWalled h₁ h₂ u
    rw [huv] at hstep
    exact hstep.trans ih

/-- Walled Brauer diagrams are closed under diagram composition `TauCeti.composeDiagram`. -/
theorem isWalled_composeDiagram {m n : ℕ} {D₁ D₂ : BrauerDiagram (m + n)}
    (h₁ : IsWalled m n D₁) (h₂ : IsWalled m n D₂) :
    IsWalled m n (composeDiagram D₁ D₂) := by
  intro x
  have hx := (composeDiagram_val_eq_iff D₁ D₂).mp (rfl : (composeDiagram D₁ D₂).val x = _)
  rcases hx with hstart | ⟨s, t, hstart, hpath, hstep⟩
  · have hcs := stackStart_charge_of_isWalled h₁ h₂ x
    rwa [hstart] at hcs
  · have hcs := stackStart_charge_of_isWalled h₁ h₂ x
    rw [hstart] at hcs
    have hct := stackStep_reflTransGen_charge h₁ h₂ hpath
    have hce := stackStep_charge_of_isWalled h₁ h₂ t
    rw [hstep, hct, hcs] at hce
    exact hce

/-- A cap-cup diagram `capCup a b` (`a ≠ b`) is walled iff `a` and `b` lie on opposite sides
of the wall at `m`. -/
theorem isWalled_capCup_iff {m n : ℕ} {a b : Fin (m + n)} (hab : a ≠ b) :
    IsWalled m n (capCup a b) ↔ ((a : ℕ) < m ↔ m ≤ (b : ℕ)) := by
  rw [isWalled_iff]
  constructor
  · intro ⟨hbb, _, _⟩
    have := hbb a b (capCup_val_inl_left hab); omega
  · intro hab_side
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases eq_or_ne i a with rfl | hia
      · rw [capCup_val_inl_left hab] at hij; cases hij; omega
      · rcases eq_or_ne i b with rfl | hib
        · rw [capCup_val_inl_right hab] at hij; cases hij; omega
        · rw [capCup_val_inl_of_ne hia hib] at hij; cases hij
    · rcases eq_or_ne i a with rfl | hia
      · rw [capCup_val_inr_left hab] at hij; cases hij; omega
      · rcases eq_or_ne i b with rfl | hib
        · rw [capCup_val_inr_right hab] at hij; cases hij; omega
        · rw [capCup_val_inr_of_ne hia hib] at hij; cases hij
    · rcases eq_or_ne i a with rfl | hia
      · rw [capCup_val_inl_left hab] at hij; cases hij
      · rcases eq_or_ne i b with rfl | hib
        · rw [capCup_val_inl_right hab] at hij; cases hij
        · rw [capCup_val_inl_of_ne hia hib] at hij; cases hij; rfl

/-- A permutation diagram `permToBrauer σ` is walled iff `σ` preserves the two sides of the
wall (`(σ i : ℕ) < m ↔ (i : ℕ) < m`), i.e., `σ` lies in `S_m × S_n`. -/
theorem isWalled_permToBrauer_iff {m n : ℕ} (σ : Equiv.Perm (Fin (m + n))) :
    IsWalled m n (permToBrauer σ) ↔ ∀ i : Fin (m + n), (σ i : ℕ) < m ↔ (i : ℕ) < m := by
  rw [isWalled_iff]
  constructor
  · intro ⟨_, _, hbt⟩ i
    have := hbt i (σ i) (permToBrauer_val_inl σ i); omega
  · intro hσ
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [permToBrauer_val_inl] at hij; cases hij
    · rw [permToBrauer_val_inr] at hij; cases hij
    · rw [permToBrauer_val_inl] at hij; cases hij; have := hσ i; omega

end WalledCombinatorics

/-! ### 2. Diagrammatic Partial Transposition and Enumeration -/

section PartialTransposeDiagram

/-- Diagrammatic **partial transposition** with respect to the right `n` strands, conjugating a
Brauer diagram on `m + n` strands by `PaperLib.WalledBrauer.wallRightSwap m n`. -/
def partialTransposeDiagram (m n : ℕ) (D : BrauerDiagram (m + n)) : BrauerDiagram (m + n) :=
  PerfectMatching.congr (wallRightSwap m n) D

/-- Definitional expansion of `PaperLib.WalledBrauer.partialTransposeDiagram`. -/
theorem partialTransposeDiagram_def (m n : ℕ) (D : BrauerDiagram (m + n)) :
    partialTransposeDiagram m n D = PerfectMatching.congr (wallRightSwap m n) D := by rfl

@[simp, grind =]
theorem partialTransposeDiagram_apply (m n : ℕ) (D : BrauerDiagram (m + n))
    (x : Fin (m + n) ⊕ Fin (m + n)) :
    (partialTransposeDiagram m n D).val x = wallRightSwap m n (D.val (wallRightSwap m n x)) := by
  rw [partialTransposeDiagram, PerfectMatching.congr_val_apply, wallRightSwap_symm]

@[simp, grind =]
theorem partialTransposeDiagram_partialTransposeDiagram (m n : ℕ) (D : BrauerDiagram (m + n)) :
    partialTransposeDiagram m n (partialTransposeDiagram m n D) = D := by
  have hsq : (wallRightSwap m n).trans (wallRightSwap m n) =
      Equiv.refl (Fin (m + n) ⊕ Fin (m + n)) :=
    Equiv.ext fun x ↦ wallRightSwap_apply_apply m n x
  rw [partialTransposeDiagram, partialTransposeDiagram, PerfectMatching.congr_trans, hsq,
    PerfectMatching.congr_refl]

/-- `partialTransposeDiagram m n D` is walled if and only if `D` is a permutation diagram (`∀ x,
D.IsThrough x`). -/
theorem isWalled_partialTransposeDiagram_iff (m n : ℕ) (D : BrauerDiagram (m + n)) :
    IsWalled m n (partialTransposeDiagram m n D) ↔ ∀ x, D.IsThrough x := by
  have hlr : ∀ z : Fin (m + n) ⊕ Fin (m + n), z.isRight = !z.isLeft := by
    intro z; cases z <;> rfl
  simp only [isWalled_def, partialTransposeDiagram_apply, isThrough_def]
  constructor
  · intro h x
    have hx := h (wallRightSwap m n x)
    rw [wallRightSwap_apply_apply, wallCharge_wallRightSwap, wallCharge_wallRightSwap, hlr,
      hlr] at hx
    cases h1 : (D.val x).isLeft <;> cases h2 : x.isLeft <;> simp_all
  · intro h y
    rw [wallCharge_wallRightSwap, ← isRight_wallRightSwap m n y, hlr, hlr]
    have hy := h (wallRightSwap m n y)
    cases h1 : (D.val (wallRightSwap m n y)).isLeft <;>
      cases h2 : (wallRightSwap m n y).isLeft <;> simp_all

/-- `partialTransposeDiagram m n D` is a permutation diagram iff `D` is walled. -/
theorem forall_isThrough_partialTransposeDiagram_iff (m n : ℕ) (D : BrauerDiagram (m + n)) :
    (∀ x, (partialTransposeDiagram m n D).IsThrough x) ↔ IsWalled m n D := by
  rw [← isWalled_partialTransposeDiagram_iff m n (partialTransposeDiagram m n D),
    partialTransposeDiagram_partialTransposeDiagram]

/-- Boundary labellings constant on the arcs of `partialTransposeDiagram m n D` correspond to
labellings rotated by `wallRightSwap m n` that are constant on the arcs of `D`. -/
theorem isConstantOnArcs_partialTransposeDiagram_iff {m n : ℕ} {ι : Type*}
    (D : BrauerDiagram (m + n)) (ℓ : Fin (m + n) ⊕ Fin (m + n) → ι) :
    (partialTransposeDiagram m n D).IsConstantOnArcs ℓ ↔
      D.IsConstantOnArcs (ℓ ∘ wallRightSwap m n) := by
  have h := isConstantOnArcs_congr_comp_symm_iff (wallRightSwap m n) D (ℓ ∘ wallRightSwap m n)
  rw [wallRightSwap_symm] at h
  have hcomp : (ℓ ∘ wallRightSwap m n) ∘ wallRightSwap m n = ℓ := funext fun x ↦ by simp
  rwa [hcomp, ← partialTransposeDiagram_def] at h

/-- The walled Brauer diagram obtained by partially transposing `permToBrauer σ` on the right
`n` strands. -/
def permToWalled (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) : BrauerDiagram (m + n) :=
  partialTransposeDiagram m n (permToBrauer σ)

/-- Definitional expansion of `PaperLib.WalledBrauer.permToWalled`. -/
theorem permToWalled_def (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) :
    permToWalled m n σ = partialTransposeDiagram m n (permToBrauer σ) := by rfl

/-- Every `PaperLib.WalledBrauer.permToWalled m n σ` satisfies
`PaperLib.WalledBrauer.IsWalled m n`. -/
@[simp]
theorem isWalled_permToWalled (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) :
    IsWalled m n (permToWalled m n σ) :=
  (isWalled_partialTransposeDiagram_iff m n (permToBrauer σ)).mpr (isThrough_permToBrauer σ)

@[simp]
theorem permToWalled_one (m n : ℕ) : permToWalled m n 1 = permToBrauer 1 := by
  refine Subtype.ext <| Equiv.ext fun x ↦ ?_
  rw [permToWalled_def, partialTransposeDiagram_apply]
  rcases x with i | j
  · by_cases h : m ≤ (i : ℕ) <;> simp [h, ← Equiv.Perm.inv_def]
  · by_cases h : m ≤ (j : ℕ) <;> simp [h, ← Equiv.Perm.inv_def]

/-- Explicit bijection `Equiv.Perm (Fin (m + n)) ≃ {D : BrauerDiagram (m + n) // IsWalled m n D}`
sending `σ` to `PaperLib.WalledBrauer.permToWalled m n σ`. -/
noncomputable def permToWalledEquiv (m n : ℕ) :
    Equiv.Perm (Fin (m + n)) ≃ {D : BrauerDiagram (m + n) // IsWalled m n D} :=
  (permToBrauerEquiv (m + n)).trans
    { toFun := fun D ↦ ⟨partialTransposeDiagram m n D.1,
        (isWalled_partialTransposeDiagram_iff m n D.1).mpr D.2⟩
      invFun := fun D ↦ ⟨partialTransposeDiagram m n D.1,
        (forall_isThrough_partialTransposeDiagram_iff m n D.1).mpr D.2⟩
      left_inv := fun D ↦ Subtype.ext (partialTransposeDiagram_partialTransposeDiagram m n D.1)
      right_inv := fun D ↦ Subtype.ext (partialTransposeDiagram_partialTransposeDiagram m n D.1) }

@[simp, grind =]
theorem permToWalledEquiv_apply (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) :
    ((permToWalledEquiv m n σ : BrauerDiagram (m + n))) = permToWalled m n σ := by
  rw [permToWalledEquiv, Equiv.trans_apply]
  dsimp only [Equiv.coe_fn_mk]
  rw [permToBrauerEquiv_apply, permToWalled_def]

@[simp, grind =]
theorem permToWalledEquiv_symm_apply (m n : ℕ)
    (D : {D : BrauerDiagram (m + n) // IsWalled m n D}) :
    (permToWalledEquiv m n).symm D =
      throughPerm (partialTransposeDiagram m n D.1)
        ((forall_isThrough_partialTransposeDiagram_iff m n D.1).mpr D.2) := by
  rw [permToWalledEquiv, Equiv.symm_trans_apply]
  dsimp only [Equiv.coe_fn_symm_mk]
  rw [permToBrauerEquiv_symm_apply]

/-- The number of walled Brauer diagrams with `m` left strands and `n` right strands is
`(m + n)!`. -/
@[simp]
theorem card_walledDiagram (m n : ℕ) :
    Fintype.card {D : BrauerDiagram (m + n) // IsWalled m n D} = (m + n)! := by
  rw [← Fintype.card_congr (permToWalledEquiv m n), Fintype.card_perm, Fintype.card_fin]

/-- Partial transposition maps distinct permutations to distinct walled Brauer diagrams. -/
theorem permToWalled_injective (m n : ℕ) : Function.Injective (permToWalled m n) := by
  intro σ τ h
  apply (permToWalledEquiv m n).injective
  apply Subtype.ext
  simpa only [permToWalledEquiv_apply] using h

/-- `permToWalled m n σ` is a permutation diagram iff `σ` respects the wall (`S_m × S_n`). -/
theorem isThrough_permToWalled_iff (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) :
    (∀ x, (permToWalled m n σ).IsThrough x) ↔
      ∀ i : Fin (m + n), (σ i : ℕ) < m ↔ (i : ℕ) < m := by
  rw [permToWalled_def, forall_isThrough_partialTransposeDiagram_iff, isWalled_permToBrauer_iff]

/-- If `σ` fixes all right-side strands `m ≤ i`, then `permToWalled m n σ = permToBrauer σ`. -/
theorem permToWalled_eq_permToBrauer_of_eqOn_right (m n : ℕ) {σ : Equiv.Perm (Fin (m + n))}
    (hσ : ∀ i : Fin (m + n), m ≤ (i : ℕ) → σ i = i) :
    permToWalled m n σ = permToBrauer σ := by
  have hinv : ∀ j : Fin (m + n), m ≤ (j : ℕ) → σ.symm j = j := fun j hj ↦
    σ.injective ((hσ j hj).symm ▸ σ.apply_symm_apply j)
  have hleft : ∀ i : Fin (m + n), (i : ℕ) < m → (σ i : ℕ) < m ∧ (σ.symm i : ℕ) < m := fun i hi ↦
    ⟨lt_of_not_ge fun hge ↦ absurd (σ.injective (hσ (σ i) hge))
        (by intro heq; rw [heq] at hge; omega),
      lt_of_not_ge fun hge ↦ absurd (σ.symm.injective (hinv (σ.symm i) hge))
        (by intro heq; rw [heq] at hge; omega)⟩
  refine Subtype.ext <| Equiv.ext fun x ↦ ?_
  rw [permToWalled_def, partialTransposeDiagram_apply]
  rcases x with i | j
  · by_cases h : m ≤ (i : ℕ)
    · simp [h, hinv _ h, hσ _ h]
    · have hl := (hleft _ (not_le.mp h)).1
      simp [h, not_le.mpr hl]
  · by_cases h : m ≤ (j : ℕ)
    · simp [h, hinv _ h, hσ _ h]
    · have hr := (hleft _ (not_le.mp h)).2
      simp [h, not_le.mpr hr]

end PartialTransposeDiagram

/-! ### 3. The Walled Brauer Subalgebra and Group-Algebra Partial Transposition -/

section WalledSubalgebra

private theorem mulCoeff_mem_supported_walled {R : Type*} [CommSemiring R] {δ : R} {m n : ℕ}
    {f g : BrauerDiagram (m + n) →₀ R}
    (hf : f ∈ Finsupp.supported R R {D : BrauerDiagram (m + n) | IsWalled m n D})
    (hg : g ∈ Finsupp.supported R R {D : BrauerDiagram (m + n) | IsWalled m n D}) :
    mulCoeff δ f g ∈ Finsupp.supported R R {D : BrauerDiagram (m + n) | IsWalled m n D} := by
  rw [Finsupp.supported_eq_span_single] at hf hg ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨D₁, hD₁, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨D₂, hD₂, rfl⟩ := hg
      rw [mulCoeff_single_single, one_mul, ← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, isWalled_composeDiagram hD₁ hD₂, rfl⟩)
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ => simpa only [map_add] using Submodule.add_mem _ h₁ h₂
    | smul r g _ h => simpa only [map_smul] using Submodule.smul_mem _ r h
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ h₁ h₂
  | smul r f _ h => simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ r h

variable (R : Type*) [CommSemiring R] (δ : R) (m n : ℕ)

/-- The **walled Brauer subalgebra** `walledSubalgebra R δ m n` of `BrauerAlgebra R δ (m + n)`,
spanned by all walled Brauer diagrams (`PaperLib.WalledBrauer.IsWalled m n`). -/
noncomputable def walledSubalgebra : Subalgebra R (BrauerAlgebra R δ (m + n)) where
  carrier := {x | x.coeff ∈ Finsupp.supported R R {D : BrauerDiagram (m + n) | IsWalled m n D}}
  mul_mem' hx hy := by
    rw [Set.mem_ofPred_eq, coeff_mul]; exact mulCoeff_mem_supported_walled hx hy
  one_mem' := by
    rw [Set.mem_ofPred_eq, coeff_one]
    exact Finsupp.single_mem_supported R 1 (isWalled_permToBrauer_one m n)
  add_mem' hx hy := by rw [Set.mem_ofPred_eq, coeff_add]; exact Submodule.add_mem _ hx hy
  zero_mem' := by rw [Set.mem_ofPred_eq, coeff_zero]; exact Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, Set.mem_ofPred_eq, coeff_smul, coeff_one]
    exact Submodule.smul_mem _ r
      (Finsupp.single_mem_supported R 1 (isWalled_permToBrauer_one m n))

variable {R δ m n}

/-- An element of `BrauerAlgebra R δ (m + n)` lies in `walledSubalgebra R δ m n` if and only if
every diagram in its support is walled. -/
@[grind =]
theorem mem_walledSubalgebra_iff {x : BrauerAlgebra R δ (m + n)} :
    x ∈ walledSubalgebra R δ m n ↔ ∀ D ∈ x.coeff.support, IsWalled m n D := by
  change x.coeff ∈ Finsupp.supported R R {D : BrauerDiagram (m + n) | IsWalled m n D} ↔ _
  simp [Finsupp.mem_supported, Set.subset_def]

/-- Every walled Brauer diagram defines a basis element inside `walledSubalgebra R δ m n`. -/
theorem of_mem_walledSubalgebra {D : BrauerDiagram (m + n)} (hD : IsWalled m n D) :
    (of D : BrauerAlgebra R δ (m + n)) ∈ walledSubalgebra R δ m n :=
  mem_walledSubalgebra_iff.mpr fun _ hE ↦
    Finset.mem_singleton.mp (Finsupp.support_single_subset (by rwa [coeff_of] at hE)) ▸ hD

/-- Over a nontrivial commutative semiring, `of D` lies in `walledSubalgebra R δ m n` iff `D` is
walled. -/
@[simp, grind =]
theorem of_mem_walledSubalgebra_iff [Nontrivial R] {D : BrauerDiagram (m + n)} :
    (of D : BrauerAlgebra R δ (m + n)) ∈ walledSubalgebra R δ m n ↔ IsWalled m n D := by
  simp [mem_walledSubalgebra_iff]

variable (R δ m n) in
/-- Canonical free `R`-module basis of `walledSubalgebra R δ m n` indexed by the subtype
`{D : BrauerDiagram (m + n) // IsWalled m n D}` of walled Brauer diagrams. -/
noncomputable def walledBasis :
    Module.Basis {D : BrauerDiagram (m + n) // IsWalled m n D} R (walledSubalgebra R δ m n) :=
  let e : walledSubalgebra R δ m n ≃ₗ[R]
      Finsupp.supported R R {D : BrauerDiagram (m + n) | IsWalled m n D} :=
    { toFun := fun x ↦ ⟨x.1.coeff, fun D hD ↦ mem_walledSubalgebra_iff.mp x.2 D hD⟩
      invFun := fun f ↦ ⟨ofCoeff f.1, mem_walledSubalgebra_iff.mpr fun _ hD ↦ f.2 hD⟩
      map_add' := fun x y ↦ Subtype.ext (coeff_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (coeff_smul r x.1)
      left_inv := fun x ↦ Subtype.ext (ofCoeff_coeff x.1)
      right_inv := fun _ ↦ rfl }
  Module.Basis.ofRepr (e.trans (Finsupp.supportedEquivFinsupp
    {D : BrauerDiagram (m + n) | IsWalled m n D}))

/-- Coercing `walledBasis R δ m n D` to `BrauerAlgebra R δ (m + n)` yields `of D.1`. -/
@[simp, grind =]
theorem coe_walledBasis_apply (D : {D : BrauerDiagram (m + n) // IsWalled m n D}) :
    (walledBasis R δ m n D : BrauerAlgebra R δ (m + n)) = of D.1 := by
  classical
  change (ofCoeff ((Finsupp.supportedEquivFinsupp
    {E : BrauerDiagram (m + n) | IsWalled m n E}).symm (Finsupp.single D 1)).1 :
      BrauerAlgebra R δ (m + n)) = of D.1
  rw [Finsupp.supportedEquivFinsupp_symm_single, ofCoeff_single, one_smul]

/-- Coordinates of `x : walledSubalgebra R δ m n` in `walledBasis R δ m n` read `x.1.coeff`. -/
@[simp, grind =]
theorem walledBasis_repr_apply (x : walledSubalgebra R δ m n)
    (D : {D : BrauerDiagram (m + n) // IsWalled m n D}) :
    (walledBasis R δ m n).repr x D = x.1.coeff D.1 := by
  rw [walledBasis]; rfl

/-- `walledSubalgebra R δ m n` is a free `R`-module. -/
instance instModuleFreeWalledSubalgebra : Module.Free R (walledSubalgebra R δ m n) :=
  .of_basis (walledBasis R δ m n)

/-- `walledSubalgebra R δ m n` is a finitely generated `R`-module. -/
instance instModuleFiniteWalledSubalgebra : Module.Finite R (walledSubalgebra R δ m n) :=
  .of_basis (walledBasis R δ m n)

variable (R δ m n) in
/-- Over any commutative semiring `R` satisfying `StrongRankCondition`, the walled Brauer
subalgebra on `(m, n)` strands is free of rank `(m + n)!`. -/
@[simp]
theorem finrank_walledSubalgebra [StrongRankCondition R] :
    Module.finrank R (walledSubalgebra R δ m n) = (m + n)! := by
  rw [Module.finrank_eq_card_basis (walledBasis R δ m n), card_walledDiagram]

/-- Vertical reflection `flipLinearEquiv` preserves and reflects membership in
`walledSubalgebra R δ m n`. -/
@[simp, grind =]
theorem flipLinearEquiv_mem_walledSubalgebra_iff {x : BrauerAlgebra R δ (m + n)} :
    flipLinearEquiv R δ (m + n) x ∈ walledSubalgebra R δ m n ↔ x ∈ walledSubalgebra R δ m n := by
  have hsub {y : BrauerAlgebra R δ (m + n)} (hy : y ∈ walledSubalgebra R δ m n) :
      flipLinearEquiv R δ (m + n) y ∈ walledSubalgebra R δ m n := by
    rw [mem_walledSubalgebra_iff] at hy ⊢
    intro D hD
    rw [← isWalled_flip_iff m n D]
    exact hy D.flip (by simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hD)
  exact ⟨fun h ↦ flipLinearEquiv_apply_apply x ▸ hsub h, hsub⟩

/-- Functorial ring change `mapRingHom f` maps `walledSubalgebra R δ m n` into
`walledSubalgebra S (f δ) m n`. -/
theorem mem_walledSubalgebra_mapRingHom {S : Type*} [CommSemiring S] (f : R →+* S)
    {x : BrauerAlgebra R δ (m + n)} (hx : x ∈ walledSubalgebra R δ m n) :
    mapRingHom f x ∈ walledSubalgebra S (f δ) m n := by
  rw [mem_walledSubalgebra_iff] at hx ⊢
  intro D hD
  exact hx D (Finsupp.mem_support_iff.mpr fun h0 ↦
    Finsupp.mem_support_iff.mp hD (by rw [coeff_mapRingHom, h0, map_zero]))

/-- For injective `f : R →+* S`, `mapRingHom f` preserves and reflects membership in
`walledSubalgebra`. -/
@[simp, grind =]
theorem mem_walledSubalgebra_mapRingHom_iff {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {x : BrauerAlgebra R δ (m + n)} :
    mapRingHom f x ∈ walledSubalgebra S (f δ) m n ↔ x ∈ walledSubalgebra R δ m n := by
  refine ⟨fun hx ↦ mem_walledSubalgebra_iff.mpr fun D hD ↦ ?_, mem_walledSubalgebra_mapRingHom f⟩
  refine mem_walledSubalgebra_iff.mp hx D (Finsupp.mem_support_iff.mpr fun h0 ↦ ?_)
  exact Finsupp.mem_support_iff.mp hD
    (hf ((coeff_mapRingHom f x D).symm.trans (h0.trans (map_zero f).symm)))

end WalledSubalgebra

section GroupAlgPartialTranspose

variable (R : Type*) [CommSemiring R] (δ : R) (m n : ℕ)

/-- Algebraic **partial transposition** `P^t_{m, n}` mapping the symmetric-group algebra
`R[S_{m + n}]` `R`-linearly and isomorphically onto `walledSubalgebra R δ m n`, sending `σ` to the
walled Brauer basis element `of (permToWalled m n σ)`. -/
noncomputable def partialTransposeGroupAlg :
    MonoidAlgebra R (Equiv.Perm (Fin (m + n))) ≃ₗ[R] walledSubalgebra R δ m n :=
  (MonoidAlgebra.basis (Equiv.Perm (Fin (m + n))) R).equiv
    (walledBasis R δ m n) (permToWalledEquiv m n)

variable {R δ m n}

/-- `partialTransposeGroupAlg` maps `MonoidAlgebra.single σ r` to
`r • ⟨of (permToWalled m n σ), ...⟩`. -/
@[simp, grind =]
theorem partialTransposeGroupAlg_single (σ : Equiv.Perm (Fin (m + n))) (r : R) :
    (partialTransposeGroupAlg R δ m n (MonoidAlgebra.single σ r) : BrauerAlgebra R δ (m + n)) =
      r • of (permToWalled m n σ) := by
  have hs : (MonoidAlgebra.single σ r : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) =
      r • MonoidAlgebra.basis (Equiv.Perm (Fin (m + n))) R σ := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, partialTransposeGroupAlg, Module.Basis.equiv_apply]
  change r • (walledBasis R δ m n (permToWalledEquiv m n σ) : BrauerAlgebra R δ (m + n)) = _
  rw [coe_walledBasis_apply, permToWalledEquiv_apply]

/-- `partialTransposeGroupAlg.symm` sends a walled diagram `of D` to `MonoidAlgebra.single` of
its underlying permutation `(permToWalledEquiv m n).symm D`. -/
@[simp, grind =]
theorem partialTransposeGroupAlg_symm_of (D : {D : BrauerDiagram (m + n) // IsWalled m n D}) :
    (partialTransposeGroupAlg R δ m n).symm
        ⟨of D.1, of_mem_walledSubalgebra D.2⟩ =
      MonoidAlgebra.single ((permToWalledEquiv m n).symm D) 1 := by
  apply (partialTransposeGroupAlg R δ m n).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [partialTransposeGroupAlg_single, one_smul]
  have h := congrArg Subtype.val ((permToWalledEquiv m n).apply_symm_apply D)
  rw [permToWalledEquiv_apply] at h
  rw [h]

/-- Coefficient formula for `partialTransposeGroupAlg`: the coefficient of a walled diagram
`permToWalled m n σ` equals the `σ`-coefficient of the input group-algebra element. -/
@[simp, grind =]
theorem coeff_partialTransposeGroupAlg (x : MonoidAlgebra R (Equiv.Perm (Fin (m + n))))
    (σ : Equiv.Perm (Fin (m + n))) :
    (partialTransposeGroupAlg R δ m n x : BrauerAlgebra R δ (m + n)).coeff
        (permToWalled m n σ) = x.coeff σ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single τ r =>
    rw [partialTransposeGroupAlg_single, coeff_smul, coeff_of]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      (permToWalled_injective m n).eq_iff]
    by_cases h : τ = σ <;> simp [h]

end GroupAlgPartialTranspose

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `(m, n) = (1, 1)`: the cap-cup `of (capCup 0 1)` lies in
`walledSubalgebra R δ 1 1`. -/
theorem of_capCup_mem_walledSubalgebra_one_one (R : Type*) [CommSemiring R] (δ : R) :
    (of (capCup (0 : Fin 2) 1) : BrauerAlgebra R δ (1 + 1)) ∈ walledSubalgebra R δ 1 1 :=
  of_mem_walledSubalgebra ((isWalled_capCup_iff (m := 1) (n := 1) (by decide)).mpr (by decide))

/-- Sharpness witness for `m + n ≥ 2` over nontrivial `R`: either a cross-wall swap (`m ≥ 1, n ≥ 1`)
or a same-side cap-cup (`m ≥ 2` or `n ≥ 2`) lies outside `walledSubalgebra R δ m n`, so
`walledSubalgebra R δ m n < ⊤`. -/
theorem walledSubalgebra_lt_top_of_two_le (R : Type*) [CommSemiring R] [Nontrivial R]
    (δ : R) {m n : ℕ} (hmn : 2 ≤ m + n) : walledSubalgebra R δ m n < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hmem : ∀ x : BrauerAlgebra R δ (m + n), x ∈ walledSubalgebra R δ m n := fun x ↦ by
    rw [heq]; trivial
  by_cases hm : 2 ≤ m
  · have hcc := hmem (of (capCup ⟨0, by omega⟩ ⟨1, by omega⟩))
    rw [of_mem_walledSubalgebra_iff, isWalled_capCup_iff (Fin.ne_of_val_ne (by dsimp; omega))]
      at hcc
    dsimp only [Fin.val_mk] at hcc
    omega
  · by_cases hn : 2 ≤ n
    · have hcc := hmem (of (capCup ⟨m, by omega⟩ ⟨m + 1, by omega⟩))
      rw [of_mem_walledSubalgebra_iff, isWalled_capCup_iff (Fin.ne_of_val_ne (by dsimp; omega))]
        at hcc
      dsimp only [Fin.val_mk] at hcc
      omega
    · have hm1 : m = 1 := by omega
      have hn1 : n = 1 := by omega
      let σ : Equiv.Perm (Fin (m + n)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hsw := hmem (of (permToBrauer σ))
      rw [of_mem_walledSubalgebra_iff, isWalled_permToBrauer_iff] at hsw
      have h0 := hsw ⟨0, by omega⟩
      simp [σ, hm1] at h0

end Witnesses

end PaperLib.WalledBrauer
