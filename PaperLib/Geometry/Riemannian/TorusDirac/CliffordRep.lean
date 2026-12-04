/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Explicit Chiral Clifford Representation on Even-Dimensional Euclidean Space

This module constructs an explicit finite-dimensional skew-Hermitian chiral Clifford representation
of `ℝ^{2m}` on the complex hypercube spinor space `SpinFiber m := EuclideanSpace ℂ (Fin m → Bool)`,
graded by Hamming parity into `SpinPosFiber m` and `SpinNegFiber m`.

We prove:
1. Bit-flip and Koszul prefix-sign combinatorics on the discrete hypercube `{0, 1}^m`, together
   with the orthogonal chiral parity decomposition (`ofPos`, `ofNeg`, `toPos`, `toNeg`,
   `spinSplitEquiv`).
2. Explicit even and odd skew-Hermitian Clifford generators `cliffMat m a` and their chiral
   restrictions `cliffPosMat m a` and `cliffNegMat m a`, satisfying Clifford anticommutation,
   skew-Hermitianity, unitarity (`norm_cliffMat`), and chiral symbol invertibility for every
   nonzero real covector (`bijective_cliffPos_sum`, `bijective_cliffNeg_sum`).
3. The Lie algebra representation `cliffMatSpinEnd m A` of `𝔰𝔬(2m)` on `SpinFiber m`, including
   skew-Hermitianity, parity preservation, the infinitesimal `SO(2m)` equivariance commutator
   `[ρ(A), c_d] = ∑_b A_{db} c_b`, and the Lie bracket identity
   `[ρ(A), ρ(B)] = ρ(BA - AB)`.
4. The algebraic quartic Lichnerowicz identity `cliffMat_lichnerowicz_quartic` for any tensor `R`
   with algebraic Riemann symmetries.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton Math. Ser., vol. 38,
  Princeton Univ. Press, 1989.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace

namespace PaperLib.TorusDirac

/-! ### 1. Hypercube parity, bit flips, Koszul signs, and spinor fibers -/

/-- Even-Hamming-weight vertices of the discrete hypercube `{0, 1}^m`. -/
abbrev ParityPos (m : ℕ) : Type :=
  {ε : Fin m → Bool // Even (Finset.univ.filter (fun i ↦ ε i = true)).card}

/-- Odd-Hamming-weight vertices of the discrete hypercube `{0, 1}^m`. -/
abbrev ParityNeg (m : ℕ) : Type :=
  {ε : Fin m → Bool // ¬ Even (Finset.univ.filter (fun i ↦ ε i = true)).card}

/-- Complex spinor fiber `ℂ^{{0, 1}^m}` of dimension `2^m` with its standard `ℓ²` inner product. -/
abbrev SpinFiber (m : ℕ) : Type :=
  EuclideanSpace ℂ (Fin m → Bool)

/-- Positive-chirality spinor fiber supported on even-Hamming-weight vertices of `{0, 1}^m`. -/
abbrev SpinPosFiber (m : ℕ) : Type :=
  EuclideanSpace ℂ (ParityPos m)

/-- Negative-chirality spinor fiber supported on odd-Hamming-weight vertices of `{0, 1}^m`. -/
abbrev SpinNegFiber (m : ℕ) : Type :=
  EuclideanSpace ℂ (ParityNeg m)

/-- Real sign `±1` associated with a Boolean value (`true ↦ 1`, `false ↦ -1`). -/
def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `bitSign`. -/
theorem bitSign_def (b : Bool) : bitSign b = if b then 1 else -1 := by rfl

@[simp]
theorem bitSign_true : bitSign true = 1 := by rfl

@[simp]
theorem bitSign_false : bitSign false = -1 := by rfl

@[simp]
theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign_def]

@[simp]
theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign_def]

@[simp]
theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign_def]

/-- Flipping coordinate `j` of a Boolean hypercube vertex `ε : Fin m → Bool`. -/
def flipBit {m : ℕ} (j : Fin m) (ε : Fin m → Bool) : Fin m → Bool :=
  Function.update ε j (!ε j)

/-- Definitional unfolding of `flipBit`. -/
theorem flipBit_def {m : ℕ} (j : Fin m) (ε : Fin m → Bool) :
    flipBit j ε = Function.update ε j (!ε j) := by rfl

@[simp]
theorem flipBit_same {m : ℕ} (j : Fin m) (ε : Fin m → Bool) :
    flipBit j ε j = !ε j := by
  rw [flipBit_def, Function.update_self]

@[simp]
theorem flipBit_of_ne {m : ℕ} {i j : Fin m} (ε : Fin m → Bool) (hij : i ≠ j) :
    flipBit j ε i = ε i := by
  rw [flipBit_def, Function.update_of_ne hij]

@[simp]
theorem flipBit_flipBit {m : ℕ} (j : Fin m) (ε : Fin m → Bool) :
    flipBit j (flipBit j ε) = ε := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Flipping distinct coordinates `i ≠ j` commutes on `{0, 1}^m`. -/
theorem flipBit_comm {m : ℕ} {i j : Fin m} (hij : i ≠ j) (ε : Fin m → Bool) :
    flipBit i (flipBit j ε) = flipBit j (flipBit i ε) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

private theorem card_filter_flipBit {m : ℕ} (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s)
    (ε : Fin m → Bool) :
    (s.filter (fun r ↦ flipBit i ε r = true)).card + 1 =
        (s.filter (fun r ↦ ε r = true)).card ∨
      (s.filter (fun r ↦ flipBit i ε r = true)).card =
        (s.filter (fun r ↦ ε r = true)).card + 1 := by
  let S := s.filter (fun r ↦ ε r = true)
  let T := s.filter (fun r ↦ flipBit i ε r = true)
  change T.card + 1 = S.card ∨ T.card = S.card + 1
  by_cases hε : ε i = true
  · left
    have hT : T = S.erase i := by
      ext r
      simp only [T, S, Finset.mem_filter, Finset.mem_erase]
      by_cases hri : r = i
      · subst hri; simp [hε]
      · simp [hri]
    rw [hT, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hi, hε⟩)]
  · right
    have hT : T = insert i S := by
      ext r
      simp only [T, S, Finset.mem_filter, Finset.mem_insert]
      by_cases hri : r = i
      · subst hri; simp [hi, Bool.eq_false_iff.2 hε]
      · simp [hri]
    rw [hT, Finset.card_insert_of_notMem (by simp [S, hε])]

/-- Flipping any single bit `j` reverses the Hamming-weight parity of `ε : Fin m → Bool`. -/
theorem even_card_filter_flipBit_iff {m : ℕ} (j : Fin m) (ε : Fin m → Bool) :
    Even (Finset.univ.filter (fun i ↦ flipBit j ε i = true)).card ↔
      ¬ Even (Finset.univ.filter (fun i ↦ ε i = true)).card := by
  rcases card_filter_flipBit Finset.univ j (Finset.mem_univ j) ε with h | h
  · rw [← h, Nat.even_add_one, not_not]
  · rw [h, Nat.even_add_one]

/-- Bit flip `j` mapping an even-parity vertex to an odd-parity vertex. -/
def flipBitPosToNeg {m : ℕ} (j : Fin m) (ε : ParityPos m) : ParityNeg m :=
  ⟨flipBit j ε.1, (even_card_filter_flipBit_iff j ε.1).1.mt (not_not.2 ε.2)⟩

/-- Bit flip `j` mapping an odd-parity vertex to an even-parity vertex. -/
def flipBitNegToPos {m : ℕ} (j : Fin m) (δ : ParityNeg m) : ParityPos m :=
  ⟨flipBit j δ.1, (even_card_filter_flipBit_iff j δ.1).2 δ.2⟩

@[simp]
theorem coe_flipBitPosToNeg {m : ℕ} (j : Fin m) (ε : ParityPos m) :
    (flipBitPosToNeg j ε : Fin m → Bool) = flipBit j ε.1 := by rfl

@[simp]
theorem coe_flipBitNegToPos {m : ℕ} (j : Fin m) (δ : ParityNeg m) :
    (flipBitNegToPos j δ : Fin m → Bool) = flipBit j δ.1 := by rfl

/-- The Koszul prefix sign `η_j(ε) = (-1)^{|{i < j : ε_i = true}|} ∈ {±1}` on `{0, 1}^m`. -/
def koszulPrefixSign {m : ℕ} (j : Fin m) (ε : Fin m → Bool) : ℤ :=
  (-1) ^ (Finset.univ.filter (fun i : Fin m ↦ i < j ∧ ε i = true)).card

/-- Definitional unfolding of `koszulPrefixSign`. -/
theorem koszulPrefixSign_def {m : ℕ} (j : Fin m) (ε : Fin m → Bool) :
    koszulPrefixSign j ε =
      (-1) ^ (Finset.univ.filter (fun i : Fin m ↦ i < j ∧ ε i = true)).card := by rfl

@[simp]
theorem koszulPrefixSign_flipBit_of_le {m : ℕ} {j k : Fin m} (hjk : j ≤ k)
    (ε : Fin m → Bool) :
    koszulPrefixSign j (flipBit k ε) = koszulPrefixSign j ε := by
  rw [koszulPrefixSign_def, koszulPrefixSign_def]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hij ↦ ?_
  rw [flipBit_of_ne ε (ne_of_lt (lt_of_lt_of_le hij hjk))]

/-- Flipping coordinate `i < j` negates the `j`-th Koszul prefix sign. -/
theorem koszulPrefixSign_flipBit_of_lt {m : ℕ} {i j : Fin m} (hij : i < j)
    (ε : Fin m → Bool) :
    koszulPrefixSign j (flipBit i ε) = -koszulPrefixSign j ε := by
  rw [koszulPrefixSign_def, koszulPrefixSign_def, ← Finset.filter_filter, ← Finset.filter_filter]
  rcases card_filter_flipBit (Finset.univ.filter (· < j)) i (by simp [hij]) ε with h | h
  · rw [← h, pow_succ]; ring
  · rw [h, pow_succ]; ring

@[simp]
theorem koszulPrefixSign_mul_self {m : ℕ} (j : Fin m) (ε : Fin m → Bool) :
    koszulPrefixSign j ε * koszulPrefixSign j ε = 1 := by
  rw [koszulPrefixSign_def, ← mul_pow]
  norm_num

/-- Off-diagonal Koszul anticommutation `η_i(ε) η_j(ε^{⊕ i}) + η_j(ε) η_i(ε^{⊕ j}) = 0` for
`i ≠ j`. -/
theorem koszulPrefixSign_anticomm {m : ℕ} {i j : Fin m} (hij : i ≠ j) (ε : Fin m → Bool) :
    koszulPrefixSign i ε * koszulPrefixSign j (flipBit i ε) +
      koszulPrefixSign j ε * koszulPrefixSign i (flipBit j ε) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [koszulPrefixSign_flipBit_of_lt hlt, koszulPrefixSign_flipBit_of_le (le_of_lt hlt)]; ring
  · rw [koszulPrefixSign_flipBit_of_le (le_of_lt hgt), koszulPrefixSign_flipBit_of_lt hgt]; ring

/-! ### 2. Chiral parity decomposition -/

private abbrev isEvenVertex {m : ℕ} (ε : Fin m → Bool) : Prop :=
  Even (Finset.univ.filter (fun i ↦ ε i = true)).card

/-- Isometric inclusion of positive-chirality spinors into `SpinFiber m`. -/
def ofPos (m : ℕ) : SpinPosFiber m →L[ℂ] SpinFiber m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun ε ↦
        if h : isEvenVertex ε then ψ.ofLp ⟨ε, h⟩ else 0
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ε
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext ε
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

/-- Isometric inclusion of negative-chirality spinors into `SpinFiber m`. -/
def ofNeg (m : ℕ) : SpinNegFiber m →L[ℂ] SpinFiber m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ WithLp.toLp 2 fun ε ↦
        if h : ¬ isEvenVertex ε then φ.ofLp ⟨ε, h⟩ else 0
      map_add' := fun φ₁ φ₂ ↦ by
        ext ε
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c φ ↦ by
        ext ε
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

/-- Orthogonal projection from `SpinFiber m` onto `SpinPosFiber m`. -/
def toPos (m : ℕ) : SpinFiber m →L[ℂ] SpinPosFiber m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun ε ↦ ψ.ofLp ε.1
      map_add' := fun _ _ ↦ by ext ε; rfl
      map_smul' := fun _ _ ↦ by ext ε; rfl }

/-- Orthogonal projection from `SpinFiber m` onto `SpinNegFiber m`. -/
def toNeg (m : ℕ) : SpinFiber m →L[ℂ] SpinNegFiber m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun δ ↦ ψ.ofLp δ.1
      map_add' := fun _ _ ↦ by ext δ; rfl
      map_smul' := fun _ _ ↦ by ext δ; rfl }

theorem ofPos_apply_of_even {m : ℕ} (ψ : SpinPosFiber m) {ε : Fin m → Bool}
    (h : Even (Finset.univ.filter (fun i ↦ ε i = true)).card) :
    (ofPos m ψ).ofLp ε = ψ.ofLp ⟨ε, h⟩ := by
  change (if h' : isEvenVertex ε then ψ.ofLp ⟨ε, h'⟩ else 0) = ψ.ofLp ⟨ε, h⟩
  simp [h]

theorem ofPos_apply_of_not_even {m : ℕ} (ψ : SpinPosFiber m) {ε : Fin m → Bool}
    (h : ¬ Even (Finset.univ.filter (fun i ↦ ε i = true)).card) :
    (ofPos m ψ).ofLp ε = 0 := by
  change (if h' : isEvenVertex ε then ψ.ofLp ⟨ε, h'⟩ else 0) = 0
  simp [h]

theorem ofNeg_apply_of_not_even {m : ℕ} (φ : SpinNegFiber m) {ε : Fin m → Bool}
    (h : ¬ Even (Finset.univ.filter (fun i ↦ ε i = true)).card) :
    (ofNeg m φ).ofLp ε = φ.ofLp ⟨ε, h⟩ := by
  change (if h' : ¬ isEvenVertex ε then φ.ofLp ⟨ε, h'⟩ else 0) = φ.ofLp ⟨ε, h⟩
  simp [h]

theorem ofNeg_apply_of_even {m : ℕ} (φ : SpinNegFiber m) {ε : Fin m → Bool}
    (h : Even (Finset.univ.filter (fun i ↦ ε i = true)).card) :
    (ofNeg m φ).ofLp ε = 0 := by
  change (if h' : ¬ isEvenVertex ε then φ.ofLp ⟨ε, h'⟩ else 0) = 0
  simp [h]

@[simp]
theorem toPos_apply (m : ℕ) (ψ : SpinFiber m) (ε : ParityPos m) :
    (toPos m ψ).ofLp ε = ψ.ofLp ε.1 := by rfl

@[simp]
theorem toNeg_apply (m : ℕ) (ψ : SpinFiber m) (δ : ParityNeg m) :
    (toNeg m ψ).ofLp δ = ψ.ofLp δ.1 := by rfl

@[simp]
theorem toPos_ofPos (m : ℕ) (ψ : SpinPosFiber m) : toPos m (ofPos m ψ) = ψ := by
  ext ε
  exact ofPos_apply_of_even ψ ε.2

@[simp]
theorem toNeg_ofNeg (m : ℕ) (φ : SpinNegFiber m) : toNeg m (ofNeg m φ) = φ := by
  ext δ
  exact ofNeg_apply_of_not_even φ δ.2

@[simp]
theorem toPos_ofNeg (m : ℕ) (φ : SpinNegFiber m) : toPos m (ofNeg m φ) = 0 := by
  ext ε
  exact ofNeg_apply_of_even φ ε.2

@[simp]
theorem toNeg_ofPos (m : ℕ) (ψ : SpinPosFiber m) : toNeg m (ofPos m ψ) = 0 := by
  ext δ
  exact ofPos_apply_of_not_even ψ δ.2

/-- Every spinor decomposes as the sum of its positive- and negative-chirality components. -/
theorem ofPos_toPos_add_ofNeg_toNeg (m : ℕ) (ψ : SpinFiber m) :
    ofPos m (toPos m ψ) + ofNeg m (toNeg m ψ) = ψ := by
  ext ε
  simp only [PiLp.add_apply]
  by_cases h : Even (Finset.univ.filter (fun i ↦ ε i = true)).card
  · rw [ofPos_apply_of_even _ h, ofNeg_apply_of_even _ h, toPos_apply, add_zero]
  · rw [ofPos_apply_of_not_even _ h, ofNeg_apply_of_not_even _ h, toNeg_apply, zero_add]

theorem ofPos_injective (m : ℕ) : Function.Injective (ofPos m) := fun ψ₁ ψ₂ h ↦ by
  simpa using congrArg (toPos m) h

theorem ofNeg_injective (m : ℕ) : Function.Injective (ofNeg m) := fun φ₁ φ₂ h ↦ by
  simpa using congrArg (toNeg m) h

/-- The inclusion `ofPos m` preserves the Hermitian inner product. -/
theorem inner_ofPos (m : ℕ) (ψ₁ ψ₂ : SpinPosFiber m) :
    ⟪ofPos m ψ₁, ofPos m ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε : Fin m → Bool ↦ isEvenVertex ε)]
  have hzero :
      ∑ ε ∈ Finset.univ.filter (fun ε : Fin m → Bool ↦ ¬ isEvenVertex ε),
        (ofPos m ψ₂).ofLp ε * (starRingEnd ℂ) ((ofPos m ψ₁).ofLp ε) = 0 :=
    Finset.sum_eq_zero fun ε hε ↦ by
      rw [ofPos_apply_of_not_even _ (Finset.mem_filter.1 hε).2, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun ε hε ↦ (⟨ε, (Finset.mem_filter.1 hε).2⟩ : ParityPos m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ε _ ↦ ⟨ε.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ε.2⟩, rfl⟩)
    (fun ε hε ↦ ?_)
  have he : isEvenVertex ε := (Finset.mem_filter.1 hε).2
  rw [ofPos_apply_of_even _ he, ofPos_apply_of_even _ he]

/-- The inclusion `ofNeg m` preserves the Hermitian inner product. -/
theorem inner_ofNeg (m : ℕ) (φ₁ φ₂ : SpinNegFiber m) :
    ⟪ofNeg m φ₁, ofNeg m φ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ε : Fin m → Bool ↦ ¬ isEvenVertex ε)]
  have hzero :
      ∑ ε ∈ Finset.univ.filter (fun ε : Fin m → Bool ↦ ¬ ¬ isEvenVertex ε),
        (ofNeg m φ₂).ofLp ε * (starRingEnd ℂ) ((ofNeg m φ₁).ofLp ε) = 0 :=
    Finset.sum_eq_zero fun ε hε ↦ by
      have he : isEvenVertex ε := not_not.1 (Finset.mem_filter.1 hε).2
      rw [ofNeg_apply_of_even _ he, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun ε hε ↦ (⟨ε, (Finset.mem_filter.1 hε).2⟩ : ParityNeg m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun δ _ ↦ ⟨δ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, δ.2⟩, rfl⟩)
    (fun ε hε ↦ ?_)
  have ho : ¬ isEvenVertex ε := (Finset.mem_filter.1 hε).2
  rw [ofNeg_apply_of_not_even _ ho, ofNeg_apply_of_not_even _ ho]

/-- Positive- and negative-chirality spinors are orthogonal inside `SpinFiber m`. -/
theorem inner_ofPos_ofNeg (m : ℕ) (ψ : SpinPosFiber m) (φ : SpinNegFiber m) :
    ⟪ofPos m ψ, ofNeg m φ⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  by_cases h : isEvenVertex ε
  · rw [ofNeg_apply_of_even _ h, zero_mul]
  · rw [ofPos_apply_of_not_even _ h, map_zero, mul_zero]

/-- Negative- and positive-chirality spinors are orthogonal inside `SpinFiber m`. -/
theorem inner_ofNeg_ofPos (m : ℕ) (φ : SpinNegFiber m) (ψ : SpinPosFiber m) :
    ⟪ofNeg m φ, ofPos m ψ⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_ofPos_ofNeg, map_zero]

private theorem norm_sq_eq_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re :=
  (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

@[simp]
theorem norm_ofPos (m : ℕ) (ψ : SpinPosFiber m) : ‖ofPos m ψ‖ = ‖ψ‖ := by
  have h : ‖ofPos m ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner, norm_sq_eq_re_inner, inner_ofPos]
  nlinarith [norm_nonneg (ofPos m ψ), norm_nonneg ψ]

@[simp]
theorem norm_ofNeg (m : ℕ) (φ : SpinNegFiber m) : ‖ofNeg m φ‖ = ‖φ‖ := by
  have h : ‖ofNeg m φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner, norm_sq_eq_re_inner, inner_ofNeg]
  nlinarith [norm_nonneg (ofNeg m φ), norm_nonneg φ]

/-- Unitary splitting equivalence `SpinPosFiber m ⊕₂ SpinNegFiber m ≃ₗᵢ[ℂ] SpinFiber m`. -/
def spinSplitEquiv (m : ℕ) :
    WithLp 2 (SpinPosFiber m × SpinNegFiber m) ≃ₗᵢ[ℂ] SpinFiber m :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ ofPos m (WithLp.ofLp x).1 + ofNeg m (WithLp.ofLp x).2
      map_add' := fun x y ↦ by simp [map_add]; abel
      map_smul' := fun c x ↦ by simp [map_smul]
      invFun := fun ψ ↦ WithLp.toLp 2 (toPos m ψ, toNeg m ψ)
      left_inv := fun x ↦ by
        rcases x with ⟨⟨ψ, φ⟩⟩
        apply WithLp.ofLp_injective
        ext <;> simp
      right_inv := fun ψ ↦ ofPos_toPos_add_ofNeg_toNeg m ψ }
    (fun x ↦ by
      rcases x with ⟨⟨ψ, φ⟩⟩
      change ‖ofPos m ψ + ofNeg m φ‖ ≤ ‖WithLp.toLp 2 (ψ, φ)‖
      have hsq : ‖ofPos m ψ + ofNeg m φ‖ ^ 2 = ‖ψ‖ ^ 2 + ‖φ‖ ^ 2 := by
        rw [norm_sq_eq_re_inner, inner_add_left, inner_add_right, inner_add_right,
          inner_ofPos, inner_ofNeg, inner_ofPos_ofNeg, inner_ofNeg_ofPos,
          add_zero, zero_add, Complex.add_re, ← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner]
      have hnorm : ‖WithLp.toLp 2 (ψ, φ)‖ ^ 2 = ‖ψ‖ ^ 2 + ‖φ‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        rfl
      nlinarith [norm_nonneg (ofPos m ψ + ofNeg m φ), norm_nonneg (WithLp.toLp 2 (ψ, φ))])
    (fun ψ ↦ by
      change ‖WithLp.toLp 2 (toPos m ψ, toNeg m ψ)‖ ≤ ‖ψ‖
      have hsq : ‖WithLp.toLp 2 (toPos m ψ, toNeg m ψ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖toPos m ψ‖ ^ 2 + ‖toNeg m ψ‖ ^ 2 = ‖ψ‖ ^ 2
        have hinner :
            ⟪ofPos m (toPos m ψ) + ofNeg m (toNeg m ψ),
                ofPos m (toPos m ψ) + ofNeg m (toNeg m ψ)⟫_ℂ =
              ⟪toPos m ψ, toPos m ψ⟫_ℂ + ⟪toNeg m ψ, toNeg m ψ⟫_ℂ := by
          rw [inner_add_left, inner_add_right, inner_add_right,
            inner_ofPos, inner_ofNeg, inner_ofPos_ofNeg, inner_ofNeg_ofPos,
            add_zero, zero_add]
        rw [ofPos_toPos_add_ofNeg_toNeg] at hinner
        rw [norm_sq_eq_re_inner, norm_sq_eq_re_inner, norm_sq_eq_re_inner, hinner, Complex.add_re]
      nlinarith [norm_nonneg (WithLp.toLp 2 (toPos m ψ, toNeg m ψ)), norm_nonneg ψ])

@[simp]
theorem spinSplitEquiv_apply (m : ℕ) (x : WithLp 2 (SpinPosFiber m × SpinNegFiber m)) :
    spinSplitEquiv m x = ofPos m (WithLp.ofLp x).1 + ofNeg m (WithLp.ofLp x).2 := by rfl

@[simp]
theorem spinSplitEquiv_symm_apply (m : ℕ) (ψ : SpinFiber m) :
    (spinSplitEquiv m).symm ψ = WithLp.toLp 2 (toPos m ψ, toNeg m ψ) := by rfl

/-! ### 3. Explicit skew-Hermitian Clifford operators -/

private def cliffIndex {m : ℕ} (a : Fin (2 * m)) : Fin m :=
  ⟨a.1 / 2, by omega⟩

private def cliffCoeff {m : ℕ} (a : Fin (2 * m)) (ε : Fin m → Bool) : ℂ :=
  if a.1 % 2 = 0 then
    Complex.I * (koszulPrefixSign (cliffIndex a) ε : ℂ)
  else
    (koszulPrefixSign (cliffIndex a) ε : ℂ) * (bitSign (ε (cliffIndex a)) : ℂ)

/-- Explicit skew-Hermitian Clifford generator `c_a : SpinFiber m →L[ℂ] SpinFiber m` for
`a : Fin (2 * m)`. -/
def cliffMat (m : ℕ) (a : Fin (2 * m)) : SpinFiber m →L[ℂ] SpinFiber m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun ε ↦
        cliffCoeff a ε * ψ.ofLp (flipBit (cliffIndex a) ε)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ε
        simp [mul_add]
      map_smul' := fun c ψ ↦ by
        ext ε
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }

/-- Chiral restriction `c_a^+ : SpinPosFiber m →L[ℂ] SpinNegFiber m` of `cliffMat m a`. -/
def cliffPosMat (m : ℕ) (a : Fin (2 * m)) : SpinPosFiber m →L[ℂ] SpinNegFiber m :=
  (toNeg m).comp ((cliffMat m a).comp (ofPos m))

/-- Chiral restriction `c_a^- : SpinNegFiber m →L[ℂ] SpinPosFiber m` of `cliffMat m a`. -/
def cliffNegMat (m : ℕ) (a : Fin (2 * m)) : SpinNegFiber m →L[ℂ] SpinPosFiber m :=
  (toPos m).comp ((cliffMat m a).comp (ofNeg m))

theorem cliffPosMat_def (m : ℕ) (a : Fin (2 * m)) :
    cliffPosMat m a = (toNeg m).comp ((cliffMat m a).comp (ofPos m)) := by rfl

theorem cliffNegMat_def (m : ℕ) (a : Fin (2 * m)) :
    cliffNegMat m a = (toPos m).comp ((cliffMat m a).comp (ofNeg m)) := by rfl

/-- Evaluation of `cliffMat m a` at an even index `a = 2j`. -/
theorem cliffMat_apply_even (m : ℕ) (a : Fin (2 * m)) (ha : a.1 % 2 = 0)
    (ψ : SpinFiber m) (ε : Fin m → Bool) :
    (cliffMat m a ψ).ofLp ε =
      Complex.I * (koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε : ℂ) *
        ψ.ofLp (flipBit ⟨a.1 / 2, by omega⟩ ε) := by
  change cliffCoeff a ε * ψ.ofLp (flipBit (cliffIndex a) ε) = _
  simp [cliffCoeff, cliffIndex, ha]

/-- Evaluation of `cliffMat m a` at an odd index `a = 2j + 1`. -/
theorem cliffMat_apply_odd (m : ℕ) (a : Fin (2 * m)) (ha : a.1 % 2 = 1)
    (ψ : SpinFiber m) (ε : Fin m → Bool) :
    (cliffMat m a ψ).ofLp ε =
      (koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε : ℂ) *
        (bitSign (ε ⟨a.1 / 2, by omega⟩) : ℂ) *
        ψ.ofLp (flipBit ⟨a.1 / 2, by omega⟩ ε) := by
  change cliffCoeff a ε * ψ.ofLp (flipBit (cliffIndex a) ε) = _
  have hne : a.1 % 2 ≠ 0 := by omega
  simp [cliffCoeff, cliffIndex, hne]

/-- Coordinate formula for `cliffPosMat m a`. -/
theorem cliffPosMat_apply (m : ℕ) (a : Fin (2 * m)) (ψ : SpinPosFiber m)
    (δ : ParityNeg m) :
    (cliffPosMat m a ψ).ofLp δ =
      (if a.1 % 2 = 0 then
        Complex.I * (koszulPrefixSign ⟨a.1 / 2, by omega⟩ δ.1 : ℂ)
      else
        (koszulPrefixSign ⟨a.1 / 2, by omega⟩ δ.1 : ℂ) *
          (bitSign (δ.1 ⟨a.1 / 2, by omega⟩) : ℂ)) *
        ψ.ofLp (flipBitNegToPos ⟨a.1 / 2, by omega⟩ δ) := by
  change cliffCoeff a δ.1 * (ofPos m ψ).ofLp (flipBit (cliffIndex a) δ.1) = _
  have he : isEvenVertex (flipBit (cliffIndex a) δ.1) :=
    (even_card_filter_flipBit_iff (cliffIndex a) δ.1).2 δ.2
  rw [ofPos_apply_of_even ψ he]
  rfl

/-- Coordinate formula for `cliffNegMat m a`. -/
theorem cliffNegMat_apply (m : ℕ) (a : Fin (2 * m)) (φ : SpinNegFiber m)
    (ε : ParityPos m) :
    (cliffNegMat m a φ).ofLp ε =
      (if a.1 % 2 = 0 then
        Complex.I * (koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ)
      else
        (koszulPrefixSign ⟨a.1 / 2, by omega⟩ ε.1 : ℂ) *
          (bitSign (ε.1 ⟨a.1 / 2, by omega⟩) : ℂ)) *
        φ.ofLp (flipBitPosToNeg ⟨a.1 / 2, by omega⟩ ε) := by
  change cliffCoeff a ε.1 * (ofNeg m φ).ofLp (flipBit (cliffIndex a) ε.1) = _
  have ho : ¬ isEvenVertex (flipBit (cliffIndex a) ε.1) :=
    (even_card_filter_flipBit_iff (cliffIndex a) ε.1).1.mt (not_not.2 ε.2)
  rw [ofNeg_apply_of_not_even φ ho]
  rfl

/-- Clifford action maps positive-chirality spinors into negative-chirality spinors. -/
theorem cliffMat_ofPos (m : ℕ) (a : Fin (2 * m)) (ψ : SpinPosFiber m) :
    cliffMat m a (ofPos m ψ) = ofNeg m (cliffPosMat m a ψ) := by
  ext ε
  by_cases h : isEvenVertex ε
  · rw [ofNeg_apply_of_even _ h]
    change cliffCoeff a ε * (ofPos m ψ).ofLp (flipBit (cliffIndex a) ε) = 0
    have ho : ¬ isEvenVertex (flipBit (cliffIndex a) ε) :=
      (even_card_filter_flipBit_iff (cliffIndex a) ε).1.mt (not_not.2 h)
    rw [ofPos_apply_of_not_even _ ho, mul_zero]
  · rw [ofNeg_apply_of_not_even _ h]
    rfl

/-- Clifford action maps negative-chirality spinors into positive-chirality spinors. -/
theorem cliffMat_ofNeg (m : ℕ) (a : Fin (2 * m)) (φ : SpinNegFiber m) :
    cliffMat m a (ofNeg m φ) = ofPos m (cliffNegMat m a φ) := by
  ext ε
  by_cases h : isEvenVertex ε
  · rw [ofPos_apply_of_even _ h]
    rfl
  · rw [ofPos_apply_of_not_even _ h]
    change cliffCoeff a ε * (ofNeg m φ).ofLp (flipBit (cliffIndex a) ε) = 0
    have he : isEvenVertex (flipBit (cliffIndex a) ε) :=
      (even_card_filter_flipBit_iff (cliffIndex a) ε).2 h
    rw [ofNeg_apply_of_even _ he, mul_zero]

/-! ### 4. Anticommutation, skew-Hermitianity, and chiral ellipticity -/

private theorem cliffCoeff_mul_self_flip {m : ℕ} (a : Fin (2 * m)) (ε : Fin m → Bool) :
    cliffCoeff a ε * cliffCoeff a (flipBit (cliffIndex a) ε) = -1 := by
  unfold cliffCoeff
  have hkos :
      (koszulPrefixSign (cliffIndex a) ε : ℂ) * (koszulPrefixSign (cliffIndex a) ε : ℂ) = 1 := by
    exact_mod_cast koszulPrefixSign_mul_self (cliffIndex a) ε
  rw [koszulPrefixSign_flipBit_of_le le_rfl]
  split_ifs
  · calc
      Complex.I * (koszulPrefixSign (cliffIndex a) ε : ℂ) *
          (Complex.I * (koszulPrefixSign (cliffIndex a) ε : ℂ)) =
        (Complex.I * Complex.I) *
          ((koszulPrefixSign (cliffIndex a) ε : ℂ) *
            (koszulPrefixSign (cliffIndex a) ε : ℂ)) := by ring
      _ = -1 := by rw [Complex.I_mul_I, hkos, mul_one]
  · rw [flipBit_same, bitSign_not, Complex.ofReal_neg]
    have hbit : (bitSign (ε (cliffIndex a)) : ℂ) * (bitSign (ε (cliffIndex a)) : ℂ) = 1 := by
      exact_mod_cast bitSign_mul_self (ε (cliffIndex a))
    calc
      (koszulPrefixSign (cliffIndex a) ε : ℂ) * (bitSign (ε (cliffIndex a)) : ℂ) *
          ((koszulPrefixSign (cliffIndex a) ε : ℂ) * -(bitSign (ε (cliffIndex a)) : ℂ)) =
        -((koszulPrefixSign (cliffIndex a) ε : ℂ) * (koszulPrefixSign (cliffIndex a) ε : ℂ)) *
          ((bitSign (ε (cliffIndex a)) : ℂ) * (bitSign (ε (cliffIndex a)) : ℂ)) := by ring
      _ = -1 := by rw [hkos, hbit]; ring

private theorem cliffCoeff_anticomm_of_ne {m : ℕ} {a b : Fin (2 * m)} (hab : a ≠ b)
    (ε : Fin m → Bool) :
    cliffCoeff a ε * cliffCoeff b (flipBit (cliffIndex a) ε) +
      cliffCoeff b ε * cliffCoeff a (flipBit (cliffIndex b) ε) = 0 := by
  by_cases hjk : cliffIndex a = cliffIndex b
  · have hmod : (a.1 % 2 = 0 ∧ b.1 % 2 = 1) ∨ (a.1 % 2 = 1 ∧ b.1 % 2 = 0) := by
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hjk
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      omega
    unfold cliffCoeff
    rw [← hjk, koszulPrefixSign_flipBit_of_le le_rfl, flipBit_same,
      bitSign_not, Complex.ofReal_neg]
    rcases hmod with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hbn : b.1 % 2 ≠ 0 := by omega
      simp only [ha, hbn, ↓reduceIte]
      ring
    · have han : a.1 % 2 ≠ 0 := by omega
      simp only [han, hb, ↓reduceIte]
      ring
  · have hkos :
        (koszulPrefixSign (cliffIndex a) ε : ℂ) *
            (koszulPrefixSign (cliffIndex b) (flipBit (cliffIndex a) ε) : ℂ) +
          (koszulPrefixSign (cliffIndex b) ε : ℂ) *
            (koszulPrefixSign (cliffIndex a) (flipBit (cliffIndex b) ε) : ℂ) = 0 := by
      exact_mod_cast koszulPrefixSign_anticomm hjk ε
    unfold cliffCoeff
    rw [flipBit_of_ne ε (Ne.symm hjk), flipBit_of_ne ε hjk]
    split_ifs
    · linear_combination (Complex.I * Complex.I) * hkos
    · linear_combination (Complex.I * (bitSign (ε (cliffIndex b)) : ℂ)) * hkos
    · linear_combination (Complex.I * (bitSign (ε (cliffIndex a)) : ℂ)) * hkos
    · linear_combination
        ((bitSign (ε (cliffIndex a)) : ℂ) * (bitSign (ε (cliffIndex b)) : ℂ)) * hkos

/-- Clifford anticommutation relation `c_a c_b + c_b c_a = -2 δ_{ab} • 1`. -/
theorem cliffMat_anticomm (m : ℕ) (a b : Fin (2 * m)) :
    cliffMat m a * cliffMat m b + cliffMat m b * cliffMat m a =
      (if a = b then (-2 : ℝ) else 0) • (1 : SpinFiber m →L[ℂ] SpinFiber m) := by
  ext ψ ε
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    mul_apply_eq_comp, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
  change cliffCoeff a ε *
      (cliffCoeff b (flipBit (cliffIndex a) ε) *
        ψ.ofLp (flipBit (cliffIndex b) (flipBit (cliffIndex a) ε))) +
    cliffCoeff b ε *
      (cliffCoeff a (flipBit (cliffIndex b) ε) *
        ψ.ofLp (flipBit (cliffIndex a) (flipBit (cliffIndex b) ε))) = _
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, flipBit_flipBit]
    have hsq := cliffCoeff_mul_self_flip a ε
    calc
      cliffCoeff a ε * (cliffCoeff a (flipBit (cliffIndex a) ε) * ψ.ofLp ε) +
          cliffCoeff a ε * (cliffCoeff a (flipBit (cliffIndex a) ε) * ψ.ofLp ε) =
        (cliffCoeff a ε * cliffCoeff a (flipBit (cliffIndex a) ε) +
          cliffCoeff a ε * cliffCoeff a (flipBit (cliffIndex a) ε)) * ψ.ofLp ε := by ring
      _ = ((-2 : ℝ) : ℂ) * ψ.ofLp ε := by rw [hsq]; push_cast; ring
  · simp only [hab, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    have hflip :
        flipBit (cliffIndex b) (flipBit (cliffIndex a) ε) =
          flipBit (cliffIndex a) (flipBit (cliffIndex b) ε) := by
      by_cases hjk : cliffIndex a = cliffIndex b
      · rw [hjk]
      · exact flipBit_comm (Ne.symm hjk) ε
    rw [hflip]
    calc
      cliffCoeff a ε * (cliffCoeff b (flipBit (cliffIndex a) ε) *
          ψ.ofLp (flipBit (cliffIndex a) (flipBit (cliffIndex b) ε))) +
        cliffCoeff b ε * (cliffCoeff a (flipBit (cliffIndex b) ε) *
          ψ.ofLp (flipBit (cliffIndex a) (flipBit (cliffIndex b) ε))) =
        (cliffCoeff a ε * cliffCoeff b (flipBit (cliffIndex a) ε) +
          cliffCoeff b ε * cliffCoeff a (flipBit (cliffIndex b) ε)) *
          ψ.ofLp (flipBit (cliffIndex a) (flipBit (cliffIndex b) ε)) := by ring
      _ = 0 := by rw [cliffCoeff_anticomm_of_ne hab ε, zero_mul]

/-- Pointwise Clifford anticommutation relation. -/
theorem cliffMat_anticomm_apply (m : ℕ) (a b : Fin (2 * m)) (ψ : SpinFiber m) :
    cliffMat m a (cliffMat m b ψ) + cliffMat m b (cliffMat m a ψ) =
      (if a = b then (-2 : ℝ) else 0) • ψ := by
  have h := congrArg (fun T : SpinFiber m →L[ℂ] SpinFiber m ↦ T ψ) (cliffMat_anticomm m a b)
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    mul_apply_eq_comp, one_apply_eq_self] at h
  exact h

/-- Every Clifford generator squares to `-1`. -/
theorem cliffMat_sq (m : ℕ) (a : Fin (2 * m)) :
    cliffMat m a * cliffMat m a = -(1 : SpinFiber m →L[ℂ] SpinFiber m) := by
  have h := cliffMat_anticomm m a a
  simp only [↓reduceIte] at h
  rw [← two_smul ℝ] at h
  exact smul_right_injective (M := SpinFiber m →L[ℂ] SpinFiber m)
    (by norm_num : (2 : ℝ) ≠ 0) (by dsimp only; rw [h]; module)

/-- Pointwise square relation `c_a (c_a ψ) = -ψ`. -/
theorem cliffMat_sq_apply (m : ℕ) (a : Fin (2 * m)) (ψ : SpinFiber m) :
    cliffMat m a (cliffMat m a ψ) = -ψ := by
  have h := congrArg (fun T : SpinFiber m →L[ℂ] SpinFiber m ↦ T ψ) (cliffMat_sq m a)
  simpa using h

/-- Distinct Clifford generators anticommute: `c_a c_b = -c_b c_a`. -/
theorem cliffMat_anticomm_of_ne (m : ℕ) {a b : Fin (2 * m)} (hab : a ≠ b) :
    cliffMat m a * cliffMat m b = -(cliffMat m b * cliffMat m a) := by
  have h := cliffMat_anticomm m a b
  simp only [hab, ↓reduceIte, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Product of paired even and odd Clifford generators is diagonal with eigenvalues `∓ i`. -/
theorem cliffMat_pair_even_odd (m : ℕ) (j : Fin m) (ψ : SpinFiber m) (ε : Fin m → Bool) :
    ((cliffMat m ⟨2 * j.1, by omega⟩ * cliffMat m ⟨2 * j.1 + 1, by omega⟩) ψ).ofLp ε =
      (-Complex.I * (bitSign (ε j) : ℂ)) * ψ.ofLp ε := by
  let a : Fin (2 * m) := ⟨2 * j.1, by omega⟩
  let b : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
  have ha : a.1 % 2 = 0 := by change (2 * j.1) % 2 = 0; omega
  have hb : b.1 % 2 = 1 := by change (2 * j.1 + 1) % 2 = 1; omega
  have hidx1 : (⟨a.1 / 2, by omega⟩ : Fin m) = j := Fin.ext (by change (2 * j.1) / 2 = j.1; omega)
  have hidx2 : (⟨b.1 / 2, by omega⟩ : Fin m) = j :=
    Fin.ext (by change (2 * j.1 + 1) / 2 = j.1; omega)
  change ((cliffMat m a * cliffMat m b) ψ).ofLp ε = _
  rw [mul_apply_eq_comp, cliffMat_apply_even m a ha, hidx1, cliffMat_apply_odd m b hb, hidx2,
    koszulPrefixSign_flipBit_of_le le_rfl, flipBit_same,
    flipBit_flipBit, bitSign_not, Complex.ofReal_neg]
  have hkos : (koszulPrefixSign j ε : ℂ) * (koszulPrefixSign j ε : ℂ) = 1 := by
    exact_mod_cast koszulPrefixSign_mul_self j ε
  calc
    Complex.I * (koszulPrefixSign j ε : ℂ) *
        ((koszulPrefixSign j ε : ℂ) * -(bitSign (ε j) : ℂ) * ψ.ofLp ε) =
      (-Complex.I * (bitSign (ε j) : ℂ)) *
        ((koszulPrefixSign j ε : ℂ) * (koszulPrefixSign j ε : ℂ)) *
        ψ.ofLp ε := by ring
    _ = (-Complex.I * (bitSign (ε j) : ℂ)) * ψ.ofLp ε := by rw [hkos, mul_one]

private theorem star_cliffCoeff_flip {m : ℕ} (a : Fin (2 * m)) (ε : Fin m → Bool) :
    star (cliffCoeff a (flipBit (cliffIndex a) ε)) = -cliffCoeff a ε := by
  unfold cliffCoeff
  rw [koszulPrefixSign_flipBit_of_le le_rfl]
  split_ifs
  · simp [star_mul']
  · rw [flipBit_same, bitSign_not]
    simp [star_mul']

/-- Every Clifford generator `cliffMat m a` is skew-Hermitian on `SpinFiber m`. -/
theorem cliffMat_skew (m : ℕ) (a : Fin (2 * m)) (ψ φ : SpinFiber m) :
    ⟪cliffMat m a ψ, φ⟫_ℂ = -⟪ψ, cliffMat m a φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← Finset.sum_neg_distrib]
  set j := cliffIndex a
  refine Finset.sum_bij (fun ε _ ↦ flipBit j ε)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ε₁ _ ε₂ _ h ↦ by simpa using congrArg (flipBit j) h)
    (fun δ _ ↦ ⟨flipBit j δ, Finset.mem_univ _, flipBit_flipBit j δ⟩)
    (fun ε _ ↦ ?_)
  change φ.ofLp ε * star (cliffCoeff a ε * ψ.ofLp (flipBit j ε)) =
    -(cliffCoeff a (flipBit j ε) *
      φ.ofLp (flipBit j (flipBit j ε)) *
      star (ψ.ofLp (flipBit j ε)))
  rw [flipBit_flipBit, star_mul']
  have hstar := star_cliffCoeff_flip a (flipBit j ε)
  rw [flipBit_flipBit] at hstar
  rw [hstar]
  ring

/-- Real-part skew-symmetry of `cliffMat m a`. -/
theorem cliffMat_skew_re (m : ℕ) (a : Fin (2 * m)) (ψ φ : SpinFiber m) :
    (⟪cliffMat m a ψ, φ⟫_ℂ).re = -(⟪ψ, cliffMat m a φ⟫_ℂ).re := by
  rw [cliffMat_skew, Complex.neg_re]

/-- Chiral skew-adjointness between `cliffPosMat m a` and `cliffNegMat m a`. -/
theorem cliffPosMat_skew (m : ℕ) (a : Fin (2 * m)) (ψ : SpinPosFiber m) (φ : SpinNegFiber m) :
    ⟪cliffPosMat m a ψ, φ⟫_ℂ = -⟪ψ, cliffNegMat m a φ⟫_ℂ := by
  calc
    ⟪cliffPosMat m a ψ, φ⟫_ℂ = ⟪ofNeg m (cliffPosMat m a ψ), ofNeg m φ⟫_ℂ :=
      (inner_ofNeg m _ _).symm
    _ = ⟪cliffMat m a (ofPos m ψ), ofNeg m φ⟫_ℂ := by rw [cliffMat_ofPos]
    _ = -⟪ofPos m ψ, cliffMat m a (ofNeg m φ)⟫_ℂ := cliffMat_skew m a _ _
    _ = -⟪ofPos m ψ, ofPos m (cliffNegMat m a φ)⟫_ℂ := by rw [cliffMat_ofNeg]
    _ = -⟪ψ, cliffNegMat m a φ⟫_ℂ := by rw [inner_ofPos]

/-- Real-part chiral skew-adjointness between `cliffPosMat m a` and `cliffNegMat m a`. -/
theorem cliffPosMat_skew_re (m : ℕ) (a : Fin (2 * m)) (ψ : SpinPosFiber m) (φ : SpinNegFiber m) :
    (⟪cliffPosMat m a ψ, φ⟫_ℂ).re = -(⟪ψ, cliffNegMat m a φ⟫_ℂ).re := by
  rw [cliffPosMat_skew, Complex.neg_re]

/-- Every Clifford generator `cliffMat m a` is an isometry on `SpinFiber m`. -/
theorem norm_cliffMat (m : ℕ) (a : Fin (2 * m)) (ψ : SpinFiber m) :
    ‖cliffMat m a ψ‖ = ‖ψ‖ := by
  have hinner : ⟪cliffMat m a ψ, cliffMat m a ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [cliffMat_skew, cliffMat_sq_apply, inner_neg_right, neg_neg]
  have hsq : ‖cliffMat m a ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner, norm_sq_eq_re_inner, hinner]
  nlinarith [norm_nonneg (cliffMat m a ψ), norm_nonneg ψ]

/-- Quadratic Clifford symbol identity `(∑ w_a c_a)² = -(∑ w_a²) • 1` on `SpinFiber m`. -/
theorem cliffMat_sum_sq (m : ℕ) (w : Fin (2 * m) → ℝ) :
    (∑ a, w a • cliffMat m a) * (∑ a, w a • cliffMat m a) =
      (-(∑ a, w a ^ 2)) • (1 : SpinFiber m →L[ℂ] SpinFiber m) := by
  apply smul_right_injective (M := SpinFiber m →L[ℂ] SpinFiber m) (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  have h2 : (2 : ℝ) • ((∑ a, w a • cliffMat m a) * (∑ b, w b • cliffMat m b)) =
      ∑ a, ∑ b, (w a * w b) •
        (cliffMat m a * cliffMat m b + cliffMat m b * cliffMat m a) := by
    rw [two_smul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, mul_comm (w _) (w _), ← smul_add]
  rw [h2]
  simp_rw [cliffMat_anticomm]
  have hcollapse : ∀ a : Fin (2 * m),
      (∑ b, (w a * w b) • ((if a = b then (-2 : ℝ) else 0) •
        (1 : SpinFiber m →L[ℂ] SpinFiber m))) =
      (-2 : ℝ) • ((w a ^ 2) • (1 : SpinFiber m →L[ℂ] SpinFiber m)) := fun a ↦ by
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, smul_smul]; congr 1; ring
    · intro b _ hba; simp [hba.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hcollapse, ← Finset.smul_sum, ← Finset.sum_smul, smul_smul]
  congr 1
  ring

/-- Positive-chirality quadratic symbol identity `c^-(w) ∘ c^+(w) = -(∑ w_a²) • id`. -/
theorem cliffNeg_comp_cliffPos_sum (m : ℕ) (w : Fin (2 * m) → ℝ) :
    (∑ a, w a • cliffNegMat m a).comp (∑ a, w a • cliffPosMat m a) =
      (-(∑ a, w a ^ 2)) • ContinuousLinearMap.id ℂ (SpinPosFiber m) := by
  ext ψ : 1
  apply ofPos_injective m
  have hstep :
      ofPos m (((∑ a, w a • cliffNegMat m a).comp (∑ a, w a • cliffPosMat m a)) ψ) =
        ((∑ a, w a • cliffMat m a) * (∑ a, w a • cliffMat m a)) (ofPos m ψ) := by
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum,
      ContinuousLinearMap.map_smul_of_tower, cliffMat_ofPos, cliffMat_ofNeg]
  calc
    ofPos m (((∑ a, w a • cliffNegMat m a).comp (∑ a, w a • cliffPosMat m a)) ψ) =
        ((∑ a, w a • cliffMat m a) * (∑ a, w a • cliffMat m a)) (ofPos m ψ) := hstep
    _ = (-(∑ a, w a ^ 2)) • ofPos m ψ := by rw [cliffMat_sum_sq]; simp
    _ = ofPos m (((-(∑ a, w a ^ 2)) • ContinuousLinearMap.id ℂ (SpinPosFiber m)) ψ) := by
      simp [ContinuousLinearMap.map_smul_of_tower]

/-- Negative-chirality quadratic symbol identity `c^+(w) ∘ c^-(w) = -(∑ w_a²) • id`. -/
theorem cliffPos_comp_cliffNeg_sum (m : ℕ) (w : Fin (2 * m) → ℝ) :
    (∑ a, w a • cliffPosMat m a).comp (∑ a, w a • cliffNegMat m a) =
      (-(∑ a, w a ^ 2)) • ContinuousLinearMap.id ℂ (SpinNegFiber m) := by
  ext φ : 1
  apply ofNeg_injective m
  have hstep :
      ofNeg m (((∑ a, w a • cliffPosMat m a).comp (∑ a, w a • cliffNegMat m a)) φ) =
        ((∑ a, w a • cliffMat m a) * (∑ a, w a • cliffMat m a)) (ofNeg m φ) := by
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum,
      ContinuousLinearMap.map_smul_of_tower, cliffMat_ofPos, cliffMat_ofNeg]
  calc
    ofNeg m (((∑ a, w a • cliffPosMat m a).comp (∑ a, w a • cliffNegMat m a)) φ) =
        ((∑ a, w a • cliffMat m a) * (∑ a, w a • cliffMat m a)) (ofNeg m φ) := hstep
    _ = (-(∑ a, w a ^ 2)) • ofNeg m φ := by rw [cliffMat_sum_sq]; simp
    _ = ofNeg m (((-(∑ a, w a ^ 2)) • ContinuousLinearMap.id ℂ (SpinNegFiber m)) φ) := by
      simp [ContinuousLinearMap.map_smul_of_tower]

private theorem neg_sum_sq_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    -(∑ a : Fin n, w a ^ 2) ≠ 0 := by
  have hex : ∃ a, w a ≠ 0 := Function.ne_iff.1 hw
  obtain ⟨a₀, ha₀⟩ := hex
  have hpos : 0 < ∑ a : Fin n, w a ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero ha₀)
      (Finset.single_le_sum (fun a _ ↦ sq_nonneg (w a)) (Finset.mem_univ a₀))
  linarith

/-- For every nonzero covector `w ≠ 0`, the positive chiral Clifford symbol is bijective. -/
theorem bijective_cliffPos_sum (m : ℕ) {w : Fin (2 * m) → ℝ} (hw : w ≠ 0) :
    Function.Bijective (∑ a, w a • cliffPosMat m a) := by
  rw [← FunLike.coe_sum]
  let S : SpinPosFiber m →L[ℂ] SpinNegFiber m := ∑ a, w a • cliffPosMat m a
  let c : ℝ := -(∑ a, w a ^ 2)
  have hc : c ≠ 0 := neg_sum_sq_ne_zero hw
  let T : SpinNegFiber m →L[ℂ] SpinPosFiber m := c⁻¹ • ∑ a, w a • cliffNegMat m a
  change Function.Bijective S
  refine ⟨Function.LeftInverse.injective (g := T) fun ψ ↦ ?_,
    Function.RightInverse.surjective (g := T) fun φ ↦ ?_⟩
  · have h := congrArg (fun L : SpinPosFiber m →L[ℂ] SpinPosFiber m ↦ L ψ)
      (cliffNeg_comp_cliffPos_sum m w)
    change (∑ a, w a • cliffNegMat m a) (S ψ) = c • ψ at h
    change c⁻¹ • (∑ a, w a • cliffNegMat m a) (S ψ) = ψ
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · have h := congrArg (fun L : SpinNegFiber m →L[ℂ] SpinNegFiber m ↦ L φ)
      (cliffPos_comp_cliffNeg_sum m w)
    change S ((∑ a, w a • cliffNegMat m a) φ) = c • φ at h
    change S (c⁻¹ • (∑ a, w a • cliffNegMat m a) φ) = φ
    rw [ContinuousLinearMap.map_smul_of_tower, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- For every nonzero covector `w ≠ 0`, the negative chiral Clifford symbol is bijective. -/
theorem bijective_cliffNeg_sum (m : ℕ) {w : Fin (2 * m) → ℝ} (hw : w ≠ 0) :
    Function.Bijective (∑ a, w a • cliffNegMat m a) := by
  rw [← FunLike.coe_sum]
  let S : SpinNegFiber m →L[ℂ] SpinPosFiber m := ∑ a, w a • cliffNegMat m a
  let c : ℝ := -(∑ a, w a ^ 2)
  have hc : c ≠ 0 := neg_sum_sq_ne_zero hw
  let T : SpinPosFiber m →L[ℂ] SpinNegFiber m := c⁻¹ • ∑ a, w a • cliffPosMat m a
  change Function.Bijective S
  refine ⟨Function.LeftInverse.injective (g := T) fun φ ↦ ?_,
    Function.RightInverse.surjective (g := T) fun ψ ↦ ?_⟩
  · have h := congrArg (fun L : SpinNegFiber m →L[ℂ] SpinNegFiber m ↦ L φ)
      (cliffPos_comp_cliffNeg_sum m w)
    change (∑ a, w a • cliffPosMat m a) (S φ) = c • φ at h
    change c⁻¹ • (∑ a, w a • cliffPosMat m a) (S φ) = φ
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · have h := congrArg (fun L : SpinPosFiber m →L[ℂ] SpinPosFiber m ↦ L ψ)
      (cliffNeg_comp_cliffPos_sum m w)
    change S ((∑ a, w a • cliffPosMat m a) ψ) = c • ψ at h
    change S (c⁻¹ • (∑ a, w a • cliffPosMat m a) ψ) = ψ
    rw [ContinuousLinearMap.map_smul_of_tower, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-! ### 5. Spin-connection endomorphisms and commutator identities -/

/-- Spin representation endomorphism `ρ(A) = (1/4) ∑_{a,b} A_{ab} c_a c_b` of a real matrix `A`. -/
def cliffMatSpinEnd (m : ℕ) (A : Fin (2 * m) → Fin (2 * m) → ℝ) :
    SpinFiber m →L[ℂ] SpinFiber m :=
  (1 / 4 : ℝ) • ∑ a, ∑ b, A a b • (cliffMat m a * cliffMat m b)

/-- Definitional unfolding of `cliffMatSpinEnd`. -/
theorem cliffMatSpinEnd_def (m : ℕ) (A : Fin (2 * m) → Fin (2 * m) → ℝ) :
    cliffMatSpinEnd m A =
      (1 / 4 : ℝ) • ∑ a, ∑ b, A a b • (cliffMat m a * cliffMat m b) := by rfl

/-- For skew-symmetric `A`, the spin endomorphism `cliffMatSpinEnd m A` is skew-Hermitian. -/
theorem cliffMatSpinEnd_skew (m : ℕ) {A : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hA : ∀ a b, A b a = -A a b) (ψ φ : SpinFiber m) :
    ⟪cliffMatSpinEnd m A ψ, φ⟫_ℂ = -⟪ψ, cliffMatSpinEnd m A φ⟫_ℂ := by
  rw [cliffMatSpinEnd_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    mul_apply_eq_comp, ← Complex.coe_smul, inner_smul_left, inner_smul_right, inner_sum,
    sum_inner, Complex.conj_ofReal]
  have hterm : ∀ a b : Fin (2 * m),
      ⟪cliffMat m a (cliffMat m b ψ), φ⟫_ℂ = ⟪ψ, cliffMat m b (cliffMat m a φ)⟫_ℂ := fun a b ↦ by
    rw [cliffMat_skew, cliffMat_skew, neg_neg]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hflip :
      (∑ b, ∑ a, (A a b : ℂ) * ⟪ψ, cliffMat m b (cliffMat m a φ)⟫_ℂ) =
        -(∑ a, ∑ b, (A a b : ℂ) * ⟪ψ, cliffMat m a (cliffMat m b φ)⟫_ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hA a b, Complex.ofReal_neg, neg_mul]
  rw [hflip, mul_neg]

private theorem cliffMat_pair_comm_single (m : ℕ) (a b d : Fin (2 * m)) :
    cliffMat m a * cliffMat m b * cliffMat m d - cliffMat m d * (cliffMat m a * cliffMat m b) =
      (if a = d then (2 : ℝ) else 0) • cliffMat m b -
        (if b = d then (2 : ℝ) else 0) • cliffMat m a := by
  have hbd : cliffMat m b * cliffMat m d =
      (if b = d then (-2 : ℝ) else 0) • (1 : SpinFiber m →L[ℂ] SpinFiber m) -
        cliffMat m d * cliffMat m b :=
    eq_sub_of_add_eq (cliffMat_anticomm m b d)
  have had : cliffMat m a * cliffMat m d =
      (if a = d then (-2 : ℝ) else 0) • (1 : SpinFiber m →L[ℂ] SpinFiber m) -
        cliffMat m d * cliffMat m a :=
    eq_sub_of_add_eq (cliffMat_anticomm m a d)
  calc
    cliffMat m a * cliffMat m b * cliffMat m d - cliffMat m d * (cliffMat m a * cliffMat m b) =
        cliffMat m a * (cliffMat m b * cliffMat m d) -
          cliffMat m d * cliffMat m a * cliffMat m b := by rw [mul_assoc, mul_assoc]
    _ = cliffMat m a * ((if b = d then (-2 : ℝ) else 0) • 1 - cliffMat m d * cliffMat m b) -
          cliffMat m d * cliffMat m a * cliffMat m b := by rw [hbd]
    _ = (if b = d then (-2 : ℝ) else 0) • cliffMat m a -
          (cliffMat m a * cliffMat m d) * cliffMat m b -
          cliffMat m d * cliffMat m a * cliffMat m b := by
      rw [mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
    _ = (if b = d then (-2 : ℝ) else 0) • cliffMat m a -
          ((if a = d then (-2 : ℝ) else 0) • 1 - cliffMat m d * cliffMat m a) * cliffMat m b -
          cliffMat m d * cliffMat m a * cliffMat m b := by rw [had]
    _ = (if b = d then (-2 : ℝ) else 0) • cliffMat m a -
          (if a = d then (-2 : ℝ) else 0) • cliffMat m b := by
      rw [sub_mul, smul_mul_assoc, one_mul]
      abel
    _ = (if a = d then (2 : ℝ) else 0) • cliffMat m b -
          (if b = d then (2 : ℝ) else 0) • cliffMat m a := by
      split_ifs <;> simp
      abel

/-- Infinitesimal `SO(2m)` equivariance: `[ρ(A), c_d] = ∑_b A_{db} c_b` for skew-symmetric `A`. -/
theorem cliffMatSpinEnd_comm_cliffMat (m : ℕ) {A : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hA : ∀ a b, A b a = -A a b) (d : Fin (2 * m)) :
    cliffMatSpinEnd m A * cliffMat m d - cliffMat m d * cliffMatSpinEnd m A =
      ∑ b, A d b • cliffMat m b := by
  rw [cliffMatSpinEnd_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ a : Fin (2 * m),
      (∑ b, A a b • (cliffMat m a * cliffMat m b)) * cliffMat m d -
        cliffMat m d * ∑ b, A a b • (cliffMat m a * cliffMat m b) =
      ∑ b, A a b •
        ((if a = d then (2 : ℝ) else 0) • cliffMat m b -
          (if b = d then (2 : ℝ) else 0) • cliffMat m a) := fun a ↦ by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, cliffMat_pair_comm_single]
  simp_rw [hinner, smul_sub, Finset.sum_sub_distrib]
  have h1 :
      (∑ a, ∑ b, A a b • ((if a = d then (2 : ℝ) else 0) • cliffMat m b)) =
        (2 : ℝ) • ∑ b, A d b • cliffMat m b := by
    rw [Finset.sum_eq_single d]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [↓reduceIte, smul_smul, mul_comm]
    · intro a _ had; simp [had]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 :
      (∑ a, ∑ b, A a b • ((if b = d then (2 : ℝ) else 0) • cliffMat m a)) =
        (-2 : ℝ) • ∑ b, A d b • cliffMat m b := by
    have hrow : ∀ a : Fin (2 * m),
        (∑ b, A a b • ((if b = d then (2 : ℝ) else 0) • cliffMat m a)) =
          (-2 : ℝ) • (A d a • cliffMat m a) := fun a ↦ by
      rw [Finset.sum_eq_single d]
      · simp only [↓reduceIte, smul_smul, hA d a]
        congr 1; ring
      · intro b _ hbd; simp [hbd]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hrow, ← Finset.smul_sum]
  rw [h1, h2]
  module

/-- Lie algebra homomorphism identity `[ρ(A), ρ(B)] = ρ(BA - AB)` for skew-symmetric `A` and
arbitrary real `B`. -/
theorem cliffMatSpinEnd_comm_spinEnd (m : ℕ) {A B : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hA : ∀ a b, A b a = -A a b) :
    cliffMatSpinEnd m A * cliffMatSpinEnd m B - cliffMatSpinEnd m B * cliffMatSpinEnd m A =
      cliffMatSpinEnd m (fun a b ↦ ∑ p, (B a p * A p b - A a p * B p b)) := by
  set X := cliffMatSpinEnd m A
  have hderiv : ∀ p q : Fin (2 * m),
      X * (cliffMat m p * cliffMat m q) - (cliffMat m p * cliffMat m q) * X =
        (∑ r, A p r • cliffMat m r) * cliffMat m q +
          cliffMat m p * ∑ r, A q r • cliffMat m r := fun p q ↦ by
    have hp := cliffMatSpinEnd_comm_cliffMat m hA p
    have hq := cliffMatSpinEnd_comm_cliffMat m hA q
    change X * cliffMat m p - cliffMat m p * X = _ at hp
    change X * cliffMat m q - cliffMat m q * X = _ at hq
    rw [← hp, ← hq, sub_mul, mul_sub]
    simp only [mul_assoc]
    abel
  have hL : X * cliffMatSpinEnd m B - cliffMatSpinEnd m B * X =
      (1 / 4 : ℝ) •
        ((∑ p, ∑ q, ∑ r, (B p q * A p r) • (cliffMat m r * cliffMat m q)) +
          (∑ p, ∑ q, ∑ r, (B p q * A q r) • (cliffMat m p * cliffMat m r))) := by
    rw [cliffMatSpinEnd_def m B, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hrow : ∀ p : Fin (2 * m),
        X * (∑ q, B p q • (cliffMat m p * cliffMat m q)) -
          (∑ q, B p q • (cliffMat m p * cliffMat m q)) * X =
        (∑ q, ∑ r, (B p q * A p r) • (cliffMat m r * cliffMat m q)) +
          (∑ q, ∑ r, (B p q * A q r) • (cliffMat m p * cliffMat m r)) := fun p ↦ by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hderiv p q, smul_add,
        Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_mul_assoc, smul_smul]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_smul_comm, smul_smul]
    simp_rw [hrow, Finset.sum_add_distrib]
  rw [hL, cliffMatSpinEnd_def]
  congr 1
  have hs1 :
      (∑ p, ∑ q, ∑ r, (B p q * A p r) • (cliffMat m r * cliffMat m q)) =
        ∑ a, ∑ b, (∑ p, -(A a p * B p b)) • (cliffMat m a * cliffMat m b) := by
    calc
      (∑ p, ∑ q, ∑ r, (B p q * A p r) • (cliffMat m r * cliffMat m q)) =
          ∑ p, ∑ r, ∑ q, (B p q * A p r) • (cliffMat m r * cliffMat m q) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ p, ∑ q, (B p q * A p r) • (cliffMat m r * cliffMat m q) := Finset.sum_comm
      _ = ∑ r, ∑ q, ∑ p, (B p q * A p r) • (cliffMat m r * cliffMat m q) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, (∑ p, -(A a p * B p b)) • (cliffMat m a * cliffMat m b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hA a p]
        congr 1; ring
  have hs2 :
      (∑ p, ∑ q, ∑ r, (B p q * A q r) • (cliffMat m p * cliffMat m r)) =
        ∑ a, ∑ b, (∑ p, B a p * A p b) • (cliffMat m a * cliffMat m b) := by
    calc
      (∑ p, ∑ q, ∑ r, (B p q * A q r) • (cliffMat m p * cliffMat m r)) =
          ∑ p, ∑ r, ∑ q, (B p q * A q r) • (cliffMat m p * cliffMat m r) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, (∑ p, B a p * A p b) • (cliffMat m a * cliffMat m b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_smul]
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← add_smul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- The spin endomorphism `cliffMatSpinEnd m A` preserves positive chirality. -/
theorem cliffMatSpinEnd_ofPos (m : ℕ) (A : Fin (2 * m) → Fin (2 * m) → ℝ)
    (ψ : SpinPosFiber m) :
    cliffMatSpinEnd m A (ofPos m ψ) =
      ofPos m (((1 / 4 : ℝ) • ∑ a, ∑ b, A a b • (cliffNegMat m a).comp (cliffPosMat m b)) ψ) := by
  rw [cliffMatSpinEnd_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_smul_of_tower, map_sum, cliffMat_ofPos, cliffMat_ofNeg]

/-- The spin endomorphism `cliffMatSpinEnd m A` preserves negative chirality. -/
theorem cliffMatSpinEnd_ofNeg (m : ℕ) (A : Fin (2 * m) → Fin (2 * m) → ℝ)
    (φ : SpinNegFiber m) :
    cliffMatSpinEnd m A (ofNeg m φ) =
      ofNeg m (((1 / 4 : ℝ) • ∑ a, ∑ b, A a b • (cliffPosMat m a).comp (cliffNegMat m b)) φ) := by
  rw [cliffMatSpinEnd_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_smul_of_tower, map_sum, cliffMat_ofPos, cliffMat_ofNeg]

/-! ### 6. Algebraic quartic Lichnerowicz identity -/

private theorem lichnerowicz_cyclic_zero (m : ℕ)
    (R : Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ)
    (hbianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0) (q : Fin (2 * m)) :
    (∑ i, ∑ j, ∑ p,
      if i ≠ j ∧ j ≠ p ∧ p ≠ i then
        R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)
      else 0) = 0 := by
  have hperm : ∀ G : Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ,
      (∑ i, ∑ j, ∑ p,
        if i ≠ j ∧ j ≠ p ∧ p ≠ i then
          G i j p • (cliffMat m i * cliffMat m j * cliffMat m p)
        else 0) =
      ∑ i, ∑ j, ∑ p,
        if i ≠ j ∧ j ≠ p ∧ p ≠ i then
          G j p i • (cliffMat m i * cliffMat m j * cliffMat m p)
        else 0 := fun G ↦ by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : i ≠ j ∧ j ≠ p ∧ p ≠ i
    · have h' : j ≠ p ∧ p ≠ i ∧ i ≠ j := ⟨h.2.1, h.2.2, h.1⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      congr 1
      rw [mul_assoc, cliffMat_anticomm_of_ne m h.2.2, mul_neg, ← mul_assoc,
        cliffMat_anticomm_of_ne m h.1.symm, neg_mul, neg_neg]
    · have h' : ¬ (j ≠ p ∧ p ≠ i ∧ i ≠ j) := fun ⟨a, b, d⟩ ↦ h ⟨d, a, b⟩
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
  have hperm1 := hperm (fun i j p ↦ R i j p q)
  have hperm2 := hperm1.trans (hperm (fun i j p ↦ R j p i q))
  have h3 : (3 : ℝ) • (∑ i, ∑ j, ∑ p,
      if i ≠ j ∧ j ≠ p ∧ p ≠ i then
        R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)
      else 0) =
      ∑ i, ∑ j, ∑ p,
        if i ≠ j ∧ j ≠ p ∧ p ≠ i then
          (R i j p q + R j p i q + R p i j q) •
            (cliffMat m i * cliffMat m j * cliffMat m p)
        else 0 := by
    have hthree : ∀ x : SpinFiber m →L[ℂ] SpinFiber m, (3 : ℝ) • x = x + x + x := fun x ↦ by
      module
    rw [hthree]
    conv_lhs => arg 1; arg 2; rw [hperm1]
    conv_lhs => arg 2; rw [hperm2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [add_smul]
  have hz : (∑ i, ∑ j, ∑ p,
      if i ≠ j ∧ j ≠ p ∧ p ≠ i then
        (R i j p q + R j p i q + R p i j q) •
          (cliffMat m i * cliffMat m j * cliffMat m p)
      else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      split_ifs <;> simp [hbianchi i j p q]
  rw [hz] at h3
  exact smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0) (by simpa using h3)

private theorem lichnerowicz_triple_sum (m : ℕ)
    (R : Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ)
    (hskew : ∀ i j p q, R i j p q = -R j i p q)
    (hbianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0) (q : Fin (2 * m)) :
    (∑ i, ∑ j, ∑ p, R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)) =
      (2 : ℝ) • ∑ j, (∑ i, R i j i q) • cliffMat m j := by
  have hdiag : ∀ i p q, R i i p q = 0 := fun i p q ↦ by
    have h := hskew i i p q; linarith
  have hsplit : (∑ i, ∑ j, ∑ p, R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)) =
      (∑ i, ∑ j, ∑ p,
        if i ≠ j ∧ j ≠ p ∧ p ≠ i then
          R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)
        else 0) +
      (∑ i, ∑ j, R i j i q • (cliffMat m i * cliffMat m j * cliffMat m i)) +
      (∑ i, ∑ j, R i j j q • (cliffMat m i * cliffMat m j * cliffMat m j)) := by
    have hterm : ∀ i j : Fin (2 * m),
        (∑ p, R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)) =
          (∑ p,
            if i ≠ j ∧ j ≠ p ∧ p ≠ i then
              R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)
            else 0) +
          R i j i q • (cliffMat m i * cliffMat m j * cliffMat m i) +
          R i j j q • (cliffMat m i * cliffMat m j * cliffMat m j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin (2 * m) ↦ p ≠ i ∧ p ≠ j)]
        have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m) ↦ p ≠ i ∧ p ≠ j),
            R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)) =
            ∑ p,
              if i ≠ j ∧ j ≠ p ∧ p ≠ i then
                R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)
              else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : p ≠ i ∧ p ≠ j
          · have h' : i ≠ j ∧ j ≠ p ∧ p ≠ i := ⟨hij, hp.2.symm, hp.1⟩
            simp [hp, h']
          · have h' : ¬ (i ≠ j ∧ j ≠ p ∧ p ≠ i) := fun ⟨_, a, b⟩ ↦ hp ⟨b, a.symm⟩
            simp [hp, h']
        have h2 : Finset.univ.filter (fun p : Fin (2 * m) ↦ ¬ (p ≠ i ∧ p ≠ j)) = {i, j} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and]
          tauto
        rw [h1, h2, Finset.sum_pair hij, add_assoc]
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsplit, lichnerowicz_cyclic_zero m R hbianchi q, zero_add]
  have hterm1 : (∑ i, ∑ j, R i j i q • (cliffMat m i * cliffMat m j * cliffMat m i)) =
      ∑ j, (∑ i, R i j i q) • cliffMat m j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · rw [mul_assoc, cliffMat_anticomm_of_ne m (Ne.symm hij), mul_neg, ← mul_assoc,
        cliffMat_sq, neg_mul, one_mul, neg_neg]
  have hterm2 : (∑ i, ∑ j, R i j j q • (cliffMat m i * cliffMat m j * cliffMat m j)) =
      ∑ j, (∑ i, R i j i q) • cliffMat m j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, cliffMat_sq, mul_neg, mul_one, hskew j i i q, neg_smul, smul_neg, neg_neg]
  rw [hterm1, hterm2, two_smul]

/-- **Algebraic quartic Lichnerowicz identity**: for any tensor `R` satisfying skew-symmetry in the
first pair, pair-exchange symmetry, and the first Bianchi identity,
`(1/8) ∑_{i,j,p,q} R_{ijpq} c_i c_j c_p c_q = -(1/4) (∑_{i,j} R_{ijij}) • 1`. -/
theorem cliffMat_lichnerowicz_quartic (m : ℕ)
    (R : Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ)
    (hskew : ∀ i j p q, R i j p q = -R j i p q)
    (hpair : ∀ i j p q, R i j p q = R p q i j)
    (hbianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0) :
    (1 / 8 : ℝ) • ∑ i, ∑ j, ∑ p, ∑ q,
        R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p * cliffMat m q) =
      (-(1 / 4 : ℝ) * ∑ i, ∑ j, R i j i j) • (1 : SpinFiber m →L[ℂ] SpinFiber m) := by
  have hreord : (∑ i, ∑ j, ∑ p, ∑ q,
      R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p * cliffMat m q)) =
      ∑ q, (∑ i, ∑ j, ∑ p,
        R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p)) * cliffMat m q := by
    simp_rw [Finset.sum_mul, smul_mul_assoc]
    calc
      ∑ i, ∑ j, ∑ p, ∑ q, R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p * cliffMat m q)
          = ∑ i, ∑ j, ∑ q, ∑ p,
              R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p * cliffMat m q) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ q, ∑ j, ∑ p,
            R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p * cliffMat m q) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ q, ∑ i, ∑ j, ∑ p,
            R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p * cliffMat m q) :=
          Finset.sum_comm
  have hsym_sum :
      (∑ q, ∑ j, (∑ i, R i j i q) • (cliffMat m j * cliffMat m q)) =
        -((∑ i, ∑ j, R i j i j) • (1 : SpinFiber m →L[ℂ] SpinFiber m)) := by
    have h2 : (2 : ℝ) • (∑ q, ∑ j, (∑ i, R i j i q) • (cliffMat m j * cliffMat m q)) =
        ∑ q, ∑ j, (∑ i, R i j i q) •
          (cliffMat m j * cliffMat m q + cliffMat m q * cliffMat m j) := by
      rw [two_smul]
      conv_lhs =>
        arg 2; rw [Finset.sum_comm]
        arg 2; ext q; arg 2; ext j
        rw [show (∑ i, R i q i j) = ∑ i, R i j i q from
          Finset.sum_congr rfl fun i _ ↦ (hpair i j i q).symm]
      simp_rw [← Finset.sum_add_distrib, ← smul_add]
    have hrhs :
        (∑ q, ∑ j, (∑ i, R i j i q) •
          (cliffMat m j * cliffMat m q + cliffMat m q * cliffMat m j)) =
          (-2 : ℝ) • ((∑ i, ∑ j, R i j i j) • (1 : SpinFiber m →L[ℂ] SpinFiber m)) := by
      simp_rw [cliffMat_anticomm]
      have hcollapse : ∀ q : Fin (2 * m),
          (∑ j, (∑ i, R i j i q) •
            ((if j = q then (-2 : ℝ) else 0) • (1 : SpinFiber m →L[ℂ] SpinFiber m))) =
          (-2 : ℝ) • ((∑ i, R i q i q) • (1 : SpinFiber m →L[ℂ] SpinFiber m)) := fun q ↦ by
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, smul_smul, mul_comm]
        · intro j _ hj; simp [hj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hcollapse, ← Finset.smul_sum, ← Finset.sum_smul]
      congr 2
      exact Finset.sum_comm
    rw [hrhs] at h2
    apply smul_right_injective (M := SpinFiber m →L[ℂ] SpinFiber m) (r := (2 : ℝ)) two_ne_zero
    dsimp only
    rw [h2, smul_neg, neg_smul]
  rw [hreord]
  simp_rw [lichnerowicz_triple_sum m R hskew hbianchi, smul_mul_assoc, Finset.sum_mul,
    smul_mul_assoc, ← Finset.smul_sum]
  rw [hsym_sum, smul_neg, smul_neg, ← neg_smul, smul_smul, smul_smul]
  congr 1
  ring

end PaperLib.TorusDirac

end
