/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.WeightShell
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Coweight
public import TauCeti.InformationTheory.Coding.Semilinear.Aut
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.InformationTheory.Coding.Semilinear.WeightEnumerator
import TauCeti.InformationTheory.Coding.Tetracode

/-!
# Constant-Weight Shells, Zero-Count Shells, and Semilinear Weight Enumerators

This module bridges the combinatorial Hamming shell framework (`TauCeti.weightShell`,
`TauCeti.weightAtLeastShell`, `TauCeti.zeroCountShell`, `TauCeti.weightOrthShell`,
`TauCeti.nowhereZeroDotFiber`) with `InformationTheory.wordCoweight` and the semilinear
equivalence and weight-enumerator APIs (`TauCeti.semilinearMonomialEquiv`,
`TauCeti.semilinearMonomialGroup`, `TauCeti.semilinearAut`, `Set.weightDistribution`,
`Set.weightEnumerator`). All results are proved unconditionally under standard Lean axioms.

1. **Weight shells, zero-count shells, and word coweights**: characterizes `weightShell`,
   `zeroCountShell`, and `weightAtLeastShell` via `wordCoweight`, and proves the complementary
   shell equality and equivalence `weightShell ι F w = zeroCountShell ι F (Fintype.card ι - w)`
   for `w ≤ Fintype.card ι`.
2. **Semilinear monomial action on shells and orthogonal fibers**: shows that
   `semilinearMonomialEquiv u e σ` restricts to exact bijections between `weightShell ι R w` and
   `weightShell κ R w` (likewise for `zeroCountShell` and `weightAtLeastShell`), defines
   shell-preserving `MulAction`s of `semilinearMonomialGroup`, and generalizes permutation
   invariance of `weightOrthShell` and `nowhereZeroDotFiber` to semilinear monomial maps.
3. **Tail-shell partition sums, weight distributions, and semilinear enumerators**: expresses
   `weightDistribution` and `weightEnumerator` via intersections with `weightShell` and
   `zeroCountShell`, proves the tail-shell partition sum
   `#(hC.toFinset ∩ weightAtLeastShell ι F k) = ∑ w ∈ Finset.Icc k n, C.weightDistribution w`,
   recovers `Nat.card C - 1` at the minimum distance, proves that `semilinearAut C` acts
   bijectively on each constant-weight code shell, and establishes constant-weight preservation
   under semilinear equivalence.

## Main definitions

* `PaperLib.InformationTheory.SourceCoding.weightShellEquivZeroCountShell`: explicit bijection
  `weightShell ι F w ≃ zeroCountShell ι F (Fintype.card ι - w)` for `w ≤ Fintype.card ι`.
* `PaperLib.InformationTheory.SourceCoding.semilinearMonomialEquivWeightShellEquiv`,
  `PaperLib.InformationTheory.SourceCoding.semilinearMonomialEquivZeroCountShellEquiv`,
  `PaperLib.InformationTheory.SourceCoding.semilinearMonomialEquivWeightAtLeastShellEquiv`:
  explicit bijections on weight shells, zero-count shells, and tail shells induced by
  `semilinearMonomialEquiv u e σ`.
* `PaperLib.InformationTheory.SourceCoding.semilinearMonomialGroupWeightShellAction`,
  `PaperLib.InformationTheory.SourceCoding.semilinearMonomialGroupZeroCountShellAction`:
  `MulAction` of `semilinearMonomialGroup R ι` on `weightShell ι R w` and `zeroCountShell ι R k`.

## Main results

* `PaperLib.InformationTheory.SourceCoding.mem_zeroCountShell_iff_wordCoweight`,
  `PaperLib.InformationTheory.SourceCoding.mem_weightShell_iff_wordCoweight`,
  `PaperLib.InformationTheory.SourceCoding.mem_weightAtLeastShell_iff_wordCoweight`,
  `PaperLib.InformationTheory.SourceCoding.weightShell_zeroCountShell_complement_eq`,
  `PaperLib.InformationTheory.SourceCoding.card_weightShell_eq_card_zeroCountShell`:
  word-coweight shell characterizations and complementarity.
* `PaperLib.InformationTheory.SourceCoding.semilinearMonomialEquiv_weightShell_bij`,
  `PaperLib.InformationTheory.SourceCoding.image_semilinearMonomialEquiv_weightShell`,
  `PaperLib.InformationTheory.SourceCoding.semilinearMonomialEquiv_mem_weightOrthShell_iff`,
  `PaperLib.InformationTheory.SourceCoding.card_weightOrthShell_semilinearMonomialEquiv`,
  `PaperLib.InformationTheory.SourceCoding.semilinearMonomialEquiv_mem_nowhereZeroDotFiber_iff`,
  `PaperLib.InformationTheory.SourceCoding.card_nowhereZeroDotFiber_semilinearMonomialEquiv`:
  semilinear shell bijections and cardinality invariance of orthogonal shells and fibers.
* `PaperLib.InformationTheory.SourceCoding.weightAtLeastShell_card_sum_weightShell`,
  `PaperLib.InformationTheory.SourceCoding.weightDistribution_eq_card_inter_weightShell`,
  `PaperLib.InformationTheory.SourceCoding.weightDistribution_eq_card_inter_zeroCountShell`,
  `PaperLib.InformationTheory.SourceCoding.weightAtLeastShell_tailPartition_sum`,
  `PaperLib.InformationTheory.SourceCoding.ncard_inter_weightAtLeastShell_eq_sum`,
  `PaperLib.InformationTheory.SourceCoding.weightEnumerator_eq_sum_weightShell`,
  `PaperLib.InformationTheory.SourceCoding.card_inter_weightAtLeastShell_hammingMinDist`:
  shell-intersection formulas and tail-shell partition sums for weight distributions and
  enumerators.
* `PaperLib.InformationTheory.SourceCoding.semilinearAut_codeWeightShell_bij`,
  `PaperLib.InformationTheory.SourceCoding.isSemilinearEquivalent_constantWeight_iff`:
  semilinear automorphism bijection on code shells and constant-weight characterization.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland, Amsterdam, Chapters 1 and 5, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge University
  Press, Cambridge, Chapter 1 (Sections 1.1, 1.6, 1.7) and Chapter 7 (Section 7.2), ISBN
  978-0-521-78280-7.

## Tags

weight shell, zero-count shell, word coweight, semilinear equivalence, weight enumerator
-/

public section

namespace PaperLib.InformationTheory.SourceCoding

open Finset Function TauCeti
open _root_.InformationTheory

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Section 1: Weight shells, zero-count shells, tail shells, and word coweight -/

section ShellCoweightBridge

variable {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]

private lemma hammingNorm_add_wordCoweight (x : ι → F) :
    hammingNorm x + wordCoweight x = Fintype.card ι := by
  have hsum := ncard_support_add_wordCoweight x
  have hnorm : hammingNorm x = (Function.support x).ncard := by
    rw [hammingNorm, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
    rfl
  rwa [Nat.card_eq_fintype_card, ← hnorm] at hsum

variable [Fintype F]

/-- Membership in `zeroCountShell ι F k` is equivalent to having `wordCoweight x = k`. -/
theorem mem_zeroCountShell_iff_wordCoweight {x : ι → F} {k : ℕ} :
    x ∈ zeroCountShell ι F k ↔ wordCoweight x = k := by
  classical
  rw [mem_zeroCountShell, wordCoweight_def, wordCosupport_def,
    ← Set.ncard_coe_finset, Finset.coe_filter_univ]

/-- Membership in `weightShell ι F w` implies `w ≤ Fintype.card ι` and
`wordCoweight x = Fintype.card ι - w`; conversely, for `w ≤ Fintype.card ι`,
`wordCoweight x = Fintype.card ι - w` implies `x ∈ weightShell ι F w`. -/
theorem mem_weightShell_iff_wordCoweight {x : ι → F} {w : ℕ} :
    x ∈ weightShell ι F w ↔ w ≤ Fintype.card ι ∧ wordCoweight x = Fintype.card ι - w := by
  rw [mem_weightShell]
  have hsum := hammingNorm_add_wordCoweight x
  have hle : hammingNorm x ≤ Fintype.card ι := hammingNorm_le_card_fintype
  constructor
  · rintro rfl
    exact ⟨hle, by omega⟩
  · rintro ⟨hw, hcowt⟩
    omega

/-- Characterization of `weightAtLeastShell ι F k` in terms of `wordCoweight`:
`k ≤ hammingNorm x` iff `k + wordCoweight x ≤ Fintype.card ι`. -/
theorem mem_weightAtLeastShell_iff_wordCoweight {x : ι → F} {k : ℕ} :
    x ∈ weightAtLeastShell ι F k ↔ k + wordCoweight x ≤ Fintype.card ι := by
  rw [mem_weightAtLeastShell]
  have hsum := hammingNorm_add_wordCoweight x
  omega

/-- Realization of `zeroCountShell ι F k` as the filter of words of `wordCoweight` equal to `k`. -/
theorem zeroCountShell_eq_filter_wordCoweight [DecidableEq ι] (k : ℕ) :
    zeroCountShell ι F k = Finset.univ.filter (fun x : ι → F ↦ wordCoweight x = k) := by
  ext x
  simp only [mem_zeroCountShell_iff_wordCoweight, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Realization of `weightShell ι F w` (for `w ≤ Fintype.card ι`) as the filter of words of
`wordCoweight` equal to `Fintype.card ι - w`. -/
theorem weightShell_eq_filter_wordCoweight [DecidableEq ι] {w : ℕ} (hw : w ≤ Fintype.card ι) :
    weightShell ι F w =
      Finset.univ.filter (fun x : ι → F ↦ wordCoweight x = Fintype.card ι - w) := by
  ext x
  simp only [mem_weightShell_iff_wordCoweight, hw, true_and, Finset.mem_filter, Finset.mem_univ]

/-- **Complementary shell equality**: for every `w ≤ Fintype.card ι`, the weight-`w` shell
`weightShell ι F w` equals the zero-count shell `zeroCountShell ι F (Fintype.card ι - w)`. -/
theorem weightShell_zeroCountShell_complement_eq {w : ℕ} (hw : w ≤ Fintype.card ι) :
    weightShell ι F w = zeroCountShell ι F (Fintype.card ι - w) := by
  ext x
  rw [mem_weightShell_iff_wordCoweight, mem_zeroCountShell_iff_wordCoweight, and_iff_right hw]

/-- Explicit equivalence between `weightShell ι F w` and
`zeroCountShell ι F (Fintype.card ι - w)` when `w ≤ Fintype.card ι`. -/
def weightShellEquivZeroCountShell {w : ℕ} (hw : w ≤ Fintype.card ι) :
    weightShell ι F w ≃ zeroCountShell ι F (Fintype.card ι - w) where
  toFun x := ⟨x.1, by rw [← weightShell_zeroCountShell_complement_eq hw]; exact x.2⟩
  invFun y := ⟨y.1, by rw [weightShell_zeroCountShell_complement_eq hw]; exact y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_weightShellEquivZeroCountShell {w : ℕ} (hw : w ≤ Fintype.card ι)
    (x : weightShell ι F w) :
    ((weightShellEquivZeroCountShell hw x : zeroCountShell ι F (Fintype.card ι - w)) : ι → F) =
      x.1 := by
  rfl

@[simp]
theorem coe_weightShellEquivZeroCountShell_symm {w : ℕ} (hw : w ≤ Fintype.card ι)
    (y : zeroCountShell ι F (Fintype.card ι - w)) :
    (((weightShellEquivZeroCountShell hw).symm y : weightShell ι F w) : ι → F) = y.1 := by
  rfl

/-- Equal-cardinality form of the weight-shell / zero-count-shell complementarity identity. -/
theorem card_weightShell_eq_card_zeroCountShell {w : ℕ} (hw : w ≤ Fintype.card ι) :
    (weightShell ι F w).card = (zeroCountShell ι F (Fintype.card ι - w)).card := by
  rw [weightShell_zeroCountShell_complement_eq hw]

end ShellCoweightBridge

/-! ### Section 2: Semilinear monomial action on weight shells and orthogonal fibers -/

section SemilinearShellAction

variable {R ι κ : Type*} [CommSemiring R] [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
private lemma dotProduct_semilinearMonomialEquiv_inv [Fintype ι] [Fintype κ]
    (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R) (x v : ι → R) :
    dotProduct (semilinearMonomialEquiv u e σ x)
      (semilinearMonomialEquiv u⁻¹ e σ v) = σ (dotProduct x v) := by
  simp only [dotProduct, map_sum, map_mul, semilinearMonomialEquiv_apply, Pi.inv_apply]
  refine (Fintype.sum_equiv e
    (fun i ↦ ((u i : R) * σ (x i)) * (((u i)⁻¹ : Rˣ) * σ (v i)))
    (fun j ↦ ((u (e.symm j) : R) * σ (x (e.symm j))) *
      (((u (e.symm j))⁻¹ : Rˣ) * σ (v (e.symm j))))
    fun i ↦ by simp).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ((u i : R) * σ (x i)) * (((u i)⁻¹ : Rˣ) * σ (v i)) =
        (((u i * (u i)⁻¹ : Rˣ) : R)) * (σ (x i) * σ (v i)) := by
          rw [Units.val_mul]
          ring
    _ = σ (x i) * σ (v i) := by rw [mul_inv_cancel, Units.val_one, one_mul]

private lemma mem_of_equiv_symm_mem_iff {A B : Type*} (e : A ≃ B) {S : Set A} {T : Set B}
    (hmem : ∀ x, e x ∈ T ↔ x ∈ S) {y : B} (hy : y ∈ T) : e.symm y ∈ S :=
  (hmem (e.symm y)).mp (by simp [hy])

private theorem card_eq_of_mem_equiv_iff {A B : Type*} (e : A ≃ B) {S : Finset A} {T : Finset B}
    (hmem : ∀ x, e x ∈ T ↔ x ∈ S) : T.card = S.card := by
  symm
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    exact (hmem x).mpr hx
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    exact ⟨e.symm y, mem_of_equiv_symm_mem_iff e hmem hy, e.apply_symm_apply y⟩

section TwoSpaces

variable [Fintype ι] [Fintype κ]

/-- A semilinear monomial equivalence preserves membership in `weightShell`. -/
theorem semilinearMonomialEquiv_mem_weightShell_iff (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) (w : ℕ) :
    semilinearMonomialEquiv u e σ x ∈ weightShell κ R w ↔ x ∈ weightShell ι R w := by
  simp [mem_weightShell]

/-- A semilinear monomial equivalence preserves membership in `zeroCountShell`. -/
theorem semilinearMonomialEquiv_mem_zeroCountShell_iff (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) (k : ℕ) :
    semilinearMonomialEquiv u e σ x ∈ zeroCountShell κ R k ↔ x ∈ zeroCountShell ι R k := by
  rw [mem_zeroCountShell_iff_wordCoweight, mem_zeroCountShell_iff_wordCoweight,
    wordCoweight_def, wordCoweight_def, wordCosupport_eq_compl_support,
    wordCosupport_eq_compl_support, support_semilinearMonomialEquiv,
    ← Equiv.image_compl e (Function.support x), Set.ncard_image_of_injective _ e.injective]

/-- A semilinear monomial equivalence preserves membership in `weightAtLeastShell`. -/
theorem semilinearMonomialEquiv_mem_weightAtLeastShell_iff (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (x : ι → R) (k : ℕ) :
    semilinearMonomialEquiv u e σ x ∈ weightAtLeastShell κ R k ↔
      x ∈ weightAtLeastShell ι R k := by
  simp [mem_weightAtLeastShell]

/-- **Semilinear shell bijection**: any `semilinearMonomialEquiv u e σ` restricts to a bijection
from `(weightShell ι R w : Set (ι → R))` onto `(weightShell κ R w : Set (κ → R))`. -/
theorem semilinearMonomialEquiv_weightShell_bij (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (w : ℕ) :
    Set.BijOn (semilinearMonomialEquiv u e σ)
      (weightShell ι R w : Set (ι → R)) (weightShell κ R w : Set (κ → R)) := by
  refine ⟨fun x hx ↦ ?_, fun x₁ _ x₂ _ h ↦ (semilinearMonomialEquiv u e σ).injective h,
    fun y hy ↦ ?_⟩
  · exact Finset.mem_coe.mpr
      ((semilinearMonomialEquiv_mem_weightShell_iff u e σ x w).mpr (Finset.mem_coe.mp hx))
  · refine ⟨(semilinearMonomialEquiv u e σ).symm y, ?_, by simp⟩
    exact Finset.mem_coe.mpr <| mem_of_equiv_symm_mem_iff (semilinearMonomialEquiv u e σ).toEquiv
      (fun x ↦ semilinearMonomialEquiv_mem_weightShell_iff u e σ x w) (Finset.mem_coe.mp hy)

/-- Explicit equivalence `weightShell ι R w ≃ weightShell κ R w` induced by
`semilinearMonomialEquiv u e σ`. -/
def semilinearMonomialEquivWeightShellEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (w : ℕ) :
    weightShell ι R w ≃ weightShell κ R w where
  toFun x := ⟨semilinearMonomialEquiv u e σ x.1,
    (semilinearMonomialEquiv_mem_weightShell_iff u e σ x.1 w).mpr x.2⟩
  invFun y := ⟨(semilinearMonomialEquiv u e σ).symm y.1,
    mem_of_equiv_symm_mem_iff (semilinearMonomialEquiv u e σ).toEquiv
      (fun x ↦ semilinearMonomialEquiv_mem_weightShell_iff u e σ x w) y.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

@[simp]
theorem coe_semilinearMonomialEquivWeightShellEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (w : ℕ) (x : weightShell ι R w) :
    ((semilinearMonomialEquivWeightShellEquiv u e σ w x : weightShell κ R w) : κ → R) =
      semilinearMonomialEquiv u e σ x.1 := by
  rfl

@[simp]
theorem coe_semilinearMonomialEquivWeightShellEquiv_symm (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (w : ℕ) (y : weightShell κ R w) :
    (((semilinearMonomialEquivWeightShellEquiv u e σ w).symm y : weightShell ι R w) : ι → R) =
      (semilinearMonomialEquiv u e σ).symm y.1 := by
  rfl

/-- Explicit equivalence `zeroCountShell ι R k ≃ zeroCountShell κ R k` induced by
`semilinearMonomialEquiv u e σ`. -/
def semilinearMonomialEquivZeroCountShellEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (k : ℕ) :
    zeroCountShell ι R k ≃ zeroCountShell κ R k where
  toFun x := ⟨semilinearMonomialEquiv u e σ x.1,
    (semilinearMonomialEquiv_mem_zeroCountShell_iff u e σ x.1 k).mpr x.2⟩
  invFun y := ⟨(semilinearMonomialEquiv u e σ).symm y.1,
    mem_of_equiv_symm_mem_iff (semilinearMonomialEquiv u e σ).toEquiv
      (fun x ↦ semilinearMonomialEquiv_mem_zeroCountShell_iff u e σ x k) y.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

@[simp]
theorem coe_semilinearMonomialEquivZeroCountShellEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (k : ℕ) (x : zeroCountShell ι R k) :
    ((semilinearMonomialEquivZeroCountShellEquiv u e σ k x : zeroCountShell κ R k) : κ → R) =
      semilinearMonomialEquiv u e σ x.1 := by
  rfl

@[simp]
theorem coe_semilinearMonomialEquivZeroCountShellEquiv_symm (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (k : ℕ) (y : zeroCountShell κ R k) :
    (((semilinearMonomialEquivZeroCountShellEquiv u e σ k).symm y :
        zeroCountShell ι R k) : ι → R) =
      (semilinearMonomialEquiv u e σ).symm y.1 := by
  rfl

/-- Explicit equivalence `weightAtLeastShell ι R k ≃ weightAtLeastShell κ R k` induced by
`semilinearMonomialEquiv u e σ`. -/
def semilinearMonomialEquivWeightAtLeastShellEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (k : ℕ) :
    weightAtLeastShell ι R k ≃ weightAtLeastShell κ R k where
  toFun x := ⟨semilinearMonomialEquiv u e σ x.1,
    (semilinearMonomialEquiv_mem_weightAtLeastShell_iff u e σ x.1 k).mpr x.2⟩
  invFun y := ⟨(semilinearMonomialEquiv u e σ).symm y.1,
    mem_of_equiv_symm_mem_iff (semilinearMonomialEquiv u e σ).toEquiv
      (fun x ↦ semilinearMonomialEquiv_mem_weightAtLeastShell_iff u e σ x k) y.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

@[simp]
theorem coe_semilinearMonomialEquivWeightAtLeastShellEquiv (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (k : ℕ) (x : weightAtLeastShell ι R k) :
    ((semilinearMonomialEquivWeightAtLeastShellEquiv u e σ k x :
        weightAtLeastShell κ R k) : κ → R) =
      semilinearMonomialEquiv u e σ x.1 := by
  rfl

@[simp]
theorem coe_semilinearMonomialEquivWeightAtLeastShellEquiv_symm (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (k : ℕ) (y : weightAtLeastShell κ R k) :
    (((semilinearMonomialEquivWeightAtLeastShellEquiv u e σ k).symm y :
        weightAtLeastShell ι R k) : ι → R) =
      (semilinearMonomialEquiv u e σ).symm y.1 := by
  rfl

/-- Image of `weightShell ι R w` under `semilinearMonomialEquiv u e σ` as a finset equality. -/
@[simp]
theorem image_semilinearMonomialEquiv_weightShell (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (w : ℕ) :
    (weightShell ι R w).image (semilinearMonomialEquiv u e σ) = weightShell κ R w := by
  classical
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (semilinearMonomialEquiv_mem_weightShell_iff u e σ x w).mpr hx
  · intro hy
    refine ⟨(semilinearMonomialEquiv u e σ).symm y, ?_, by simp⟩
    exact mem_of_equiv_symm_mem_iff (semilinearMonomialEquiv u e σ).toEquiv
      (fun x ↦ semilinearMonomialEquiv_mem_weightShell_iff u e σ x w) hy

/-- Semilinear monomial equivalences transform `weightOrthShell v k` bijectively onto
`weightOrthShell (semilinearMonomialEquiv u⁻¹ e σ v) k`. -/
theorem semilinearMonomialEquiv_mem_weightOrthShell_iff (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (v : ι → R) (x : ι → R) (k : ℕ) :
    semilinearMonomialEquiv u e σ x ∈
        weightOrthShell (semilinearMonomialEquiv u⁻¹ e σ v) k ↔
      x ∈ weightOrthShell v k := by
  rw [mem_weightOrthShell, mem_weightOrthShell, hammingNorm_semilinearMonomialEquiv,
    dotProduct_semilinearMonomialEquiv_inv,
    show (σ (dotProduct x v) = 0 ↔ dotProduct x v = 0) from
      ⟨fun h ↦ σ.injective (h.trans (map_zero σ).symm), fun h ↦ by rw [h, map_zero]⟩]

/-- Cardinality invariance of `weightOrthShell` under general semilinear monomial
transformations (extending coordinate-permutation invariance). -/
theorem card_weightOrthShell_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (v : ι → R) (k : ℕ) :
    (weightOrthShell (semilinearMonomialEquiv u⁻¹ e σ v) k).card =
      (weightOrthShell v k).card :=
  card_eq_of_mem_equiv_iff (semilinearMonomialEquiv u e σ).toEquiv
    fun x ↦ semilinearMonomialEquiv_mem_weightOrthShell_iff u e σ v x k

/-- Semilinear monomial equivalences transform `nowhereZeroDotFiber v β` bijectively onto
`nowhereZeroDotFiber (semilinearMonomialEquiv u⁻¹ e σ v) (σ β)`. -/
theorem semilinearMonomialEquiv_mem_nowhereZeroDotFiber_iff (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (v : ι → R) (β : R) (x : ι → R) :
    semilinearMonomialEquiv u e σ x ∈
        nowhereZeroDotFiber (semilinearMonomialEquiv u⁻¹ e σ v) (σ β) ↔
      x ∈ nowhereZeroDotFiber v β := by
  rw [mem_nowhereZeroDotFiber, mem_nowhereZeroDotFiber]
  have hnz : (∀ j : κ, semilinearMonomialEquiv u e σ x j ≠ 0) ↔ ∀ i : ι, x i ≠ 0 := by
    constructor
    · intro h i hi
      apply h (e i)
      simp [semilinearMonomialEquiv_apply, hi]
    · intro h j hj
      apply h (e.symm j)
      simpa [semilinearMonomialEquiv_apply, Units.mul_right_eq_zero,
        map_eq_zero_iff σ σ.injective] using hj
  rw [hnz, dotProduct_semilinearMonomialEquiv_inv]
  exact and_congr_right fun _ ↦ σ.injective.eq_iff

/-- Cardinality invariance of `nowhereZeroDotFiber` under semilinear monomial transformations. -/
theorem card_nowhereZeroDotFiber_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (v : ι → R) (β : R) :
    (nowhereZeroDotFiber (semilinearMonomialEquiv u⁻¹ e σ v) (σ β)).card =
      (nowhereZeroDotFiber v β).card :=
  card_eq_of_mem_equiv_iff (semilinearMonomialEquiv u e σ).toEquiv
    fun x ↦ semilinearMonomialEquiv_mem_nowhereZeroDotFiber_iff u e σ v β x

end TwoSpaces

section OneSpace

variable [Fintype ι]

/-- Every element of `semilinearMonomialGroup R ι` stabilizes `weightShell ι R w`. -/
theorem semilinearMonomialGroup_mem_weightShell_iff {f : Equiv.Perm (ι → R)}
    (hf : f ∈ semilinearMonomialGroup R ι) (x : ι → R) (w : ℕ) :
    f x ∈ weightShell ι R w ↔ x ∈ weightShell ι R w := by
  obtain ⟨σ, u, e, rfl⟩ := mem_semilinearMonomialGroup.mp hf
  exact semilinearMonomialEquiv_mem_weightShell_iff u e σ x w

/-- Every element of `semilinearMonomialGroup R ι` stabilizes `zeroCountShell ι R k`. -/
theorem semilinearMonomialGroup_mem_zeroCountShell_iff {f : Equiv.Perm (ι → R)}
    (hf : f ∈ semilinearMonomialGroup R ι) (x : ι → R) (k : ℕ) :
    f x ∈ zeroCountShell ι R k ↔ x ∈ zeroCountShell ι R k := by
  obtain ⟨σ, u, e, rfl⟩ := mem_semilinearMonomialGroup.mp hf
  exact semilinearMonomialEquiv_mem_zeroCountShell_iff u e σ x k

/-- Every element of `semilinearMonomialGroup R ι` stabilizes `weightAtLeastShell ι R k`. -/
theorem semilinearMonomialGroup_mem_weightAtLeastShell_iff {f : Equiv.Perm (ι → R)}
    (hf : f ∈ semilinearMonomialGroup R ι) (x : ι → R) (k : ℕ) :
    f x ∈ weightAtLeastShell ι R k ↔ x ∈ weightAtLeastShell ι R k := by
  obtain ⟨σ, u, e, rfl⟩ := mem_semilinearMonomialGroup.mp hf
  exact semilinearMonomialEquiv_mem_weightAtLeastShell_iff u e σ x k

/-- Explicit `MulAction` of `semilinearMonomialGroup R ι` on the constant-weight shell
`weightShell ι R w`. -/
@[expose, instance_reducible]
def semilinearMonomialGroupWeightShellAction (w : ℕ) :
    MulAction (semilinearMonomialGroup R ι) (weightShell ι R w) where
  smul f x := ⟨(f : Equiv.Perm (ι → R)) x.1,
    (semilinearMonomialGroup_mem_weightShell_iff f.2 x.1 w).mpr x.2⟩
  one_smul x := Subtype.ext (by
    change ((1 : semilinearMonomialGroup R ι) : Equiv.Perm (ι → R)) x.1 = x.1
    simp)
  mul_smul f g x := Subtype.ext (by
    change (((f * g : semilinearMonomialGroup R ι) : Equiv.Perm (ι → R)) x.1) =
      (f : Equiv.Perm (ι → R)) ((g : Equiv.Perm (ι → R)) x.1)
    simp)

/-- Ambient word coercion of `semilinearMonomialGroupWeightShellAction`. -/
@[simp]
theorem coe_smul_semilinearMonomialGroupWeightShellAction (w : ℕ)
    (f : semilinearMonomialGroup R ι) (x : weightShell ι R w) :
    (((semilinearMonomialGroupWeightShellAction w).smul f x : weightShell ι R w) : ι → R) =
      (f : Equiv.Perm (ι → R)) x.1 :=
  rfl

/-- Explicit `MulAction` of `semilinearMonomialGroup R ι` on the zero-count shell
`zeroCountShell ι R k`. -/
@[expose, instance_reducible]
def semilinearMonomialGroupZeroCountShellAction (k : ℕ) :
    MulAction (semilinearMonomialGroup R ι) (zeroCountShell ι R k) where
  smul f x := ⟨(f : Equiv.Perm (ι → R)) x.1,
    (semilinearMonomialGroup_mem_zeroCountShell_iff f.2 x.1 k).mpr x.2⟩
  one_smul x := Subtype.ext (by
    change ((1 : semilinearMonomialGroup R ι) : Equiv.Perm (ι → R)) x.1 = x.1
    simp)
  mul_smul f g x := Subtype.ext (by
    change (((f * g : semilinearMonomialGroup R ι) : Equiv.Perm (ι → R)) x.1) =
      (f : Equiv.Perm (ι → R)) ((g : Equiv.Perm (ι → R)) x.1)
    simp)

/-- Ambient word coercion of `semilinearMonomialGroupZeroCountShellAction`. -/
@[simp]
theorem coe_smul_semilinearMonomialGroupZeroCountShellAction (k : ℕ)
    (f : semilinearMonomialGroup R ι) (x : zeroCountShell ι R k) :
    (((semilinearMonomialGroupZeroCountShellAction k).smul f x :
        zeroCountShell ι R k) : ι → R) =
      (f : Equiv.Perm (ι → R)) x.1 :=
  rfl

end OneSpace

end SemilinearShellAction

/-! ### Section 3: Tail-shell partition sums, weight distributions, and semilinear enumerators -/

section EnumeratorAndTailPartition

section ShellsAndDistributions

variable {R ι : Type*} [Fintype ι] [Zero R] [Fintype R] [DecidableEq R]

/-- Ambient partition sum: `(weightAtLeastShell ι R k).card` equals the sum of shell
cardinalities `(weightShell ι R w).card` over `w ∈ Finset.Icc k (Fintype.card ι)`. -/
theorem weightAtLeastShell_card_sum_weightShell (k : ℕ) :
    (weightAtLeastShell ι R k).card =
      ∑ w ∈ Finset.Icc k (Fintype.card ι), (weightShell ι R w).card := by
  rw [weightAtLeastShell_eq_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_weightShell ι R _)]

/-- For any set of words `C : Set (ι → R)` with `hC : C.Finite`, its weight distribution at `w`
counts the intersection `hC.toFinset ∩ weightShell ι R w`. -/
theorem weightDistribution_eq_card_inter_weightShell {C : Set (ι → R)}
    (hC : C.Finite) (w : ℕ) :
    C.weightDistribution w = (hC.toFinset ∩ weightShell ι R w).card := by
  classical
  rw [Set.weightDistribution_eq_card_filter hC]
  congr 1
  ext x
  simp [Finset.mem_inter, mem_weightShell]

/-- For `w ≤ Fintype.card ι`, `C.weightDistribution w` equals the intersection cardinality with
`zeroCountShell ι R (Fintype.card ι - w)`. -/
theorem weightDistribution_eq_card_inter_zeroCountShell {C : Set (ι → R)}
    (hC : C.Finite) {w : ℕ} (hw : w ≤ Fintype.card ι) :
    C.weightDistribution w =
      (hC.toFinset ∩ zeroCountShell ι R (Fintype.card ι - w)).card := by
  rw [weightDistribution_eq_card_inter_weightShell hC w,
    weightShell_zeroCountShell_complement_eq hw]

/-- **Tail-shell partition sum**: for any finite set of words `C : Set (ι → R)`, the number of
codewords in `C ∩ weightAtLeastShell ι R k` equals
`∑ w ∈ Finset.Icc k (Fintype.card ι), C.weightDistribution w`. -/
theorem weightAtLeastShell_tailPartition_sum {C : Set (ι → R)}
    (hC : C.Finite) (k : ℕ) :
    (hC.toFinset ∩ weightAtLeastShell ι R k).card =
      ∑ w ∈ Finset.Icc k (Fintype.card ι), C.weightDistribution w := by
  classical
  have hpart : hC.toFinset ∩ weightAtLeastShell ι R k =
      (Finset.Icc k (Fintype.card ι)).biUnion fun w ↦ hC.toFinset ∩ weightShell ι R w := by
    ext x
    simp only [Finset.mem_inter, mem_weightAtLeastShell, Finset.mem_biUnion,
      Finset.mem_Icc, mem_weightShell]
    constructor
    · rintro ⟨hxC, hkx⟩
      exact ⟨hammingNorm x, ⟨hkx, hammingNorm_le_card_fintype⟩, hxC, rfl⟩
    · rintro ⟨w, ⟨hkw, _⟩, hxC, rfl⟩
      exact ⟨hxC, hkw⟩
  have hdisj : (Finset.Icc k (Fintype.card ι) : Set ℕ).PairwiseDisjoint
      fun w ↦ hC.toFinset ∩ weightShell ι R w := by
    intro w₁ hw₁ w₂ hw₂ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Finset.disjoint_left.mp
        (pairwiseDisjoint_weightShell ι R (Finset.Icc k (Fintype.card ι) : Set ℕ) hw₁ hw₂ hne)
        (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact (weightDistribution_eq_card_inter_weightShell hC w).symm

/-- `Set.ncard` form of `weightAtLeastShell_tailPartition_sum`. -/
theorem ncard_inter_weightAtLeastShell_eq_sum {C : Set (ι → R)} (hC : C.Finite) (k : ℕ) :
    (C ∩ (weightAtLeastShell ι R k : Set (ι → R))).ncard =
      ∑ w ∈ Finset.Icc k (Fintype.card ι), C.weightDistribution w := by
  classical
  have heq : (C ∩ (weightAtLeastShell ι R k : Set (ι → R))) =
      ((hC.toFinset ∩ weightAtLeastShell ι R k : Finset (ι → R)) : Set (ι → R)) := by
    ext x
    simp
  rw [heq, Set.ncard_coe_finset]
  exact weightAtLeastShell_tailPartition_sum hC k

/-- Homogeneous weight enumerator expressed as a shell-intersection sum. -/
theorem weightEnumerator_eq_sum_weightShell {C : Set (ι → R)} (hC : C.Finite) :
    C.weightEnumerator =
      ∑ w ∈ Finset.range (Fintype.card ι + 1),
        MvPolynomial.C ((hC.toFinset ∩ weightShell ι R w).card : ℤ) *
          MvPolynomial.X 0 ^ (Fintype.card ι - w) * MvPolynomial.X 1 ^ w := by
  rw [Set.weightEnumerator_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [weightDistribution_eq_card_inter_weightShell hC w]

end ShellsAndDistributions

section AdditiveAndLinearShells

/-- For a nontrivial finite additive code `E`, every nonzero codeword lies in
`weightAtLeastShell ι R (hammingMinDist (E : Set (ι → R)))`, so the intersection cardinality
equals `Nat.card E - 1`. -/
theorem card_inter_weightAtLeastShell_hammingMinDist {R ι : Type*} [Fintype ι]
    [AddGroup R] [Fintype R] [DecidableEq R] {E : AddSubgroup (ι → R)} (hE : E ≠ ⊥) :
    let hfin : (E : Set (ι → R)).Finite := Set.toFinite _
    (hfin.toFinset ∩ weightAtLeastShell ι R (Set.hammingMinDist (E : Set (ι → R)))).card =
      Nat.card E - 1 := by
  classical
  intro hfin
  have h0 : (0 : ι → R) ∈ (E : Set (ι → R)) := E.zero_mem
  have hnt : (E : Set (ι → R)).Nontrivial := by
    obtain ⟨x, hxE, hx0⟩ : ∃ x ∈ E, x ≠ 0 := by
      by_contra! hzero
      apply hE
      ext x
      exact ⟨fun hx ↦ hzero x hx, fun hx ↦ hx ▸ E.zero_mem⟩
    exact ⟨0, h0, x, hxE, hx0.symm⟩
  have hpos : 0 < Set.hammingMinDist (E : Set (ι → R)) :=
    Set.hammingMinDist_pos_iff.mpr hnt
  have hsub : hfin.toFinset ∩ weightAtLeastShell ι R (Set.hammingMinDist (E : Set (ι → R))) =
      hfin.toFinset.erase 0 := by
    ext x
    simp only [Finset.mem_inter, mem_weightAtLeastShell, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hxE, hle⟩
      refine ⟨fun hx0 ↦ ?_, hxE⟩
      rw [hx0, hammingNorm_zero] at hle
      omega
    · rintro ⟨hx0, hxE⟩
      exact ⟨hxE, Set.hammingMinDist_le_hammingNorm h0 (hfin.mem_toFinset.mp hxE) hx0⟩
  have hcard : hfin.toFinset.card = Nat.card E := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    exact (Nat.card_coe_set_eq (E : Set (ι → R))).symm
  rw [hsub, Finset.card_erase_of_mem (hfin.mem_toFinset.mpr h0), hcard]

end AdditiveAndLinearShells

section SemilinearAutShell

variable {R ι : Type*} [CommSemiring R] [Fintype R] [DecidableEq R] [Fintype ι]

/-- `semilinearAut C` acts bijectively on each constant-weight shell
`{c : ι → R | c ∈ C ∧ c ∈ weightShell ι R w}` of codewords of `C`. -/
theorem semilinearAut_codeWeightShell_bij (C : LinearCode R ι) (f : semilinearAut C) (w : ℕ) :
    Set.BijOn (f : Equiv.Perm (ι → R))
      {c : ι → R | c ∈ C ∧ c ∈ weightShell ι R w}
      {c : ι → R | c ∈ C ∧ c ∈ weightShell ι R w} := by
  refine ⟨?_, fun x₁ _ x₂ _ h ↦ (f : Equiv.Perm (ι → R)).injective h, ?_⟩
  · rintro c ⟨hcC, hcW⟩
    exact ⟨apply_mem_of_mem_semilinearAut f.2 hcC,
      (semilinearMonomialGroup_mem_weightShell_iff
        (semilinearAut_le_semilinearMonomialGroup f.2) c w).mpr hcW⟩
  · rintro d ⟨hdC, hdW⟩
    refine ⟨((f⁻¹ : semilinearAut C) : Equiv.Perm (ι → R)) d, ?_, by simp⟩
    exact ⟨apply_mem_of_mem_semilinearAut (f⁻¹).2 hdC,
      (semilinearMonomialGroup_mem_weightShell_iff
        (semilinearAut_le_semilinearMonomialGroup (f⁻¹).2) d w).mpr hdW⟩

end SemilinearAutShell

section SemilinearConstantWeight

variable {R ι κ : Type*} [CommSemiring R] [Fintype R] [DecidableEq R] [Fintype ι] [Fintype κ]

/-- A linear code `C` is constant-weight of weight `d` (every nonzero codeword lies in
`weightShell ι R d`) iff any semilinearly equivalent code `D` is constant-weight of weight `d`;
moreover in this case `C.weightDistribution w` and `D.weightDistribution w` share the exact
constant-weight distribution formula. -/
theorem isSemilinearEquivalent_constantWeight_iff {C : LinearCode R ι} {D : LinearCode R κ}
    (h : IsSemilinearEquivalent C D) (d : ℕ) :
    ((∀ x ∈ C, x ≠ 0 → x ∈ weightShell ι R d) ↔
      (∀ y ∈ D, y ≠ 0 → y ∈ weightShell κ R d)) ∧
    ((∀ x ∈ C, x ≠ 0 → x ∈ weightShell ι R d) →
      ∀ w : ℕ, (D : Set (κ → R)).weightDistribution w =
        if w = 0 then 1 else if w = d then Nat.card C - 1 else 0) := by
  obtain ⟨σ, u, e, rfl⟩ := isSemilinearEquivalent_iff.mp h
  have hiff : (∀ x ∈ C, x ≠ 0 → x ∈ weightShell ι R d) ↔
      (∀ y ∈ C.map (semilinearMonomialEquiv u e σ).toLinearMap,
        y ≠ 0 → y ∈ weightShell κ R d) := by
    constructor
    · intro hC y hy hy0
      rcases Submodule.mem_map.mp hy with ⟨x, hxC, rfl⟩
      have hx0 : x ≠ 0 := by
        intro hx
        apply hy0
        simp [hx]
      exact (semilinearMonomialEquiv_mem_weightShell_iff u e σ x d).mpr (hC x hxC hx0)
    · intro hD x hxC hx0
      have hy0 : semilinearMonomialEquiv u e σ x ≠ 0 := by
        intro hy
        apply hx0
        exact (semilinearMonomialEquiv u e σ).injective (by simpa using hy)
      exact (semilinearMonomialEquiv_mem_weightShell_iff u e σ x d).mp
        (hD _ (Submodule.mem_map_of_mem hxC) hy0)
  refine ⟨hiff, fun hC w ↦ ?_⟩
  rw [← (isSemilinearEquivalent_iff.mpr ⟨σ, u, e, rfl⟩).weightDistribution_eq w]
  exact weightDistribution_eq_of_constant_weight (Set.toFinite _) C.zero_mem
    (fun x hx hx0 ↦ (mem_weightShell (ι := ι) (F := R)).mp (hC x hx hx0)) w

end SemilinearConstantWeight

end EnumeratorAndTailPartition

/-! ### Section 4: Concrete sharpness and non-vacuity examples -/

section Examples

-- Sharpness example for `w ≤ Fintype.card ι` in `weightShell_zeroCountShell_complement_eq`:
-- on `Fin 3 → ZMod 2` at `w = 4 > 3`, `weightShell (Fin 3) (ZMod 2) 4 = ∅` has cardinality `0`,
-- whereas `zeroCountShell (Fin 3) (ZMod 2) (3 - 4) = zeroCountShell (Fin 3) (ZMod 2) 0` has
-- cardinality `1`.
example :
    weightShell (Fin 3) (ZMod 2) 4 ≠ zeroCountShell (Fin 3) (ZMod 2) (Fintype.card (Fin 3) - 4) ∧
      (weightShell (Fin 3) (ZMod 2) 4).card = 0 ∧
      (zeroCountShell (Fin 3) (ZMod 2) (Fintype.card (Fin 3) - 4)).card = 1 := by
  have h1 : weightShell (Fin 3) (ZMod 2) 4 = ∅ := weightShell_eq_empty_of_lt (Fin 3) (ZMod 2)
    (by simp)
  have h2 : (zeroCountShell (Fin 3) (ZMod 2) (Fintype.card (Fin 3) - 4)).card = 1 := by
    simp [card_zeroCountShell]
  refine ⟨fun heq ↦ ?_, by simp [h1], h2⟩
  have hcard := congrArg Finset.card heq
  rw [h1, Finset.card_empty] at hcard
  omega

-- Concrete example on the `[4, 2, 3]_3` ternary constant-weight tetracode: verifies
-- `weightShell_zeroCountShell_complement_eq` (`weightShell 3 = zeroCountShell 1`) and
-- `weightAtLeastShell_tailPartition_sum` at `k = 1, 3, 4`.
example :
    ∃ C : LinearCode (ZMod 3) (Fin 4),
      let hfin : (C : Set (Fin 4 → ZMod 3)).Finite := Set.toFinite _
      Nat.card C = 9 ∧
      weightShell (Fin 4) (ZMod 3) 3 = zeroCountShell (Fin 4) (ZMod 3) 1 ∧
      (hfin.toFinset ∩ weightAtLeastShell (Fin 4) (ZMod 3) 1).card = 8 ∧
      (hfin.toFinset ∩ weightAtLeastShell (Fin 4) (ZMod 3) 3).card = 8 ∧
      (hfin.toFinset ∩ weightAtLeastShell (Fin 4) (ZMod 3) 4).card = 0 := by
  let hfin : (tetracode : Set (Fin 4 → ZMod 3)).Finite := Set.toFinite _
  have hcomp : weightShell (Fin 4) (ZMod 3) 3 = zeroCountShell (Fin 4) (ZMod 3) 1 := by
    simpa using weightShell_zeroCountShell_complement_eq (ι := Fin 4) (F := ZMod 3)
      (w := 3) (by decide)
  have hsum1 : (hfin.toFinset ∩ weightAtLeastShell (Fin 4) (ZMod 3) 1).card = 8 := by
    rw [weightAtLeastShell_tailPartition_sum hfin 1]
    simp only [Fintype.card_fin, weightDistribution_tetracode]
    decide
  have hsum3 : (hfin.toFinset ∩ weightAtLeastShell (Fin 4) (ZMod 3) 3).card = 8 := by
    rw [weightAtLeastShell_tailPartition_sum hfin 3]
    simp only [Fintype.card_fin, weightDistribution_tetracode]
    decide
  have hsum4 : (hfin.toFinset ∩ weightAtLeastShell (Fin 4) (ZMod 3) 4).card = 0 := by
    rw [weightAtLeastShell_tailPartition_sum hfin 4]
    simp only [Fintype.card_fin, weightDistribution_tetracode]
    decide
  exact ⟨tetracode, natCard_tetracode, hcomp, hsum1, hsum3, hsum4⟩

-- Non-vacuity example over an order-`4` field `F` with nontrivial Frobenius automorphism `σ ≠ 1`:
-- constructs two distinct semilinearly equivalent 1-dimensional constant-weight codes `C ≠ D` of
-- length `3` and weight `2`, verifying `IsSemilinearEquivalent C D`, weight distribution and
-- weight enumerator invariance, and minimum Hamming distance equality.
example :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (C D : LinearCode F (Fin 3)),
      Fintype.card F = 4 ∧
      C ≠ D ∧
      IsSemilinearEquivalent C D ∧
      (∀ x ∈ C, x ≠ 0 → x ∈ weightShell (Fin 3) F 2) ∧
      (∀ y ∈ D, y ≠ 0 → y ∈ weightShell (Fin 3) F 2) ∧
      (∀ w : ℕ, (C : Set (Fin 3 → F)).weightDistribution w =
        (D : Set (Fin 3 → F)).weightDistribution w) ∧
      (C : Set (Fin 3 → F)).weightEnumerator = (D : Set (Fin 3 → F)).weightEnumerator ∧
      (C : Set (Fin 3 → F)).hammingMinDist = (D : Set (Fin 3 → F)).hammingMinDist := by
  classical
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank (ZMod 2) F = 2 := GaloisField.finrank 2 (by decide)
  let eGal : RingAut F ≃* Gal(F / ZMod 2) :=
    { toFun := fun σ ↦ AlgEquiv.ofRingEquiv (f := σ) fun x ↦ by
        have hhom : (σ : F →+* F).comp (algebraMap (ZMod 2) F) = algebraMap (ZMod 2) F :=
          Subsingleton.elim _ _
        exact RingHom.congr_fun hhom x
      invFun := fun τ ↦ τ.toRingEquiv
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  have _ : Finite (RingAut F) := Finite.of_equiv _ eGal.symm.toEquiv
  have hcard_aut : Nat.card (RingAut F) = 2 := by
    rw [Nat.card_congr eGal.toEquiv, IsGalois.card_aut_eq_finrank, hfin]
  have _ : Nontrivial (RingAut F) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (RingEquiv.refl F)
  obtain ⟨ω, hω⟩ : ∃ ω : F, σ ω ≠ ω := DFunLike.ne_iff.mp hσ
  have hω0 : ω ≠ 0 := by
    rintro rfl
    exact hω (map_zero σ)
  let v : Fin 3 → F := ![1, ω, 0]
  let C : LinearCode F (Fin 3) := Submodule.span F ({v} : Set (Fin 3 → F))
  let D : LinearCode F (Fin 3) :=
    C.map (semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ).toLinearMap
  have heq : IsSemilinearEquivalent C D :=
    isSemilinearEquivalent_iff.mpr ⟨σ, 1, Equiv.refl (Fin 3), rfl⟩
  have hne : C ≠ D := by
    intro hCD
    have hmem : semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ v ∈ C := by
      rw [hCD]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton v))
    rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
    have ha0 : a = 1 := by
      have h0 := congrFun ha 0
      simpa [v, semilinearMonomialEquiv_apply] using h0
    have h1 := congrFun ha 1
    simp only [ha0, one_smul, v, semilinearMonomialEquiv_apply, Equiv.refl_symm,
      Equiv.refl_apply, Pi.one_apply, Units.val_one, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    exact hω h1.symm
  have hCcw : ∀ x ∈ C, x ≠ 0 → x ∈ weightShell (Fin 3) F 2 := by
    intro x hx hx0
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 (zero_smul F v)
    rw [mem_weightShell]
    have hnorm : hammingNorm (a • v) = hammingNorm v := by
      simp only [hammingNorm]
      congr 1
      ext i
      simp [ha0]
    rw [hnorm]
    have hsupp : Function.support v = ({0, 1} : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp [v, hω0]
    have hnc : hammingNorm v = (Function.support v).ncard := by
      rw [hammingNorm, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
      rfl
    rw [hnc, hsupp, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hDcw : ∀ y ∈ D, y ≠ 0 → y ∈ weightShell (Fin 3) F 2 :=
    (isSemilinearEquivalent_constantWeight_iff heq 2).1.mp hCcw
  have hcardF : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  exact ⟨F, inferInstance, inferInstance, inferInstance, C, D, hcardF, hne, heq, hCcw, hDcw,
    fun w ↦ heq.weightDistribution_eq w, heq.weightEnumerator_eq, heq.hammingMinDist_eq⟩

end Examples

end PaperLib.InformationTheory.SourceCoding
