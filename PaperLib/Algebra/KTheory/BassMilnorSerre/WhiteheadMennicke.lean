/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Whitehead Commutator Reduction and Mennicke Power-Torsion

Develops unstable `SL_2(R)` normalization of `elemSubgroup N R`, Bass stable-range coset
reduction (`3 ≤ N`), Whitehead normality and commutator inclusion (`4 ≤ N`), Mennicke's `3 × 3`
row-multiplication identity, and Mennicke power-torsion over number fields. All proofs use
standard Lean axioms.

## Main results

* `slPairEmbed_conj_mem_elem`: For `3 ≤ N`, the upper-left `2 × 2` block embedding `slPairEmbed`
  normalizes `elemSubgroup N R`.
* `exists_slPairEmbed_coset`: Under `HasBassStab R` and `3 ≤ N`, every matrix in `SL_N(R)` reduces
  right-coset-wise modulo `elemSubgroup N R` to the image of `SL_2(R)` under `slPairEmbed`.
* `elemSubgroup_normal_and_comm`: Under `HasBassStab R` and `4 ≤ N`, `elemSubgroup N R` is normal
  in `SL_N(R)` and contains all commutators `⁅x, y⁆`.
* `mennicke_row_mul_mod_elem`: Under `HasBassStab R` and `4 ≤ N`, two elements of `SL_2(R)`
  sharing their `(0, 0)` entry multiply in their `(0, 1)` entry modulo `elemSubgroup N R`.
* `normal_pair_comm_of_hasBassStab`: Combined normality, `SL_2(R)` coset reduction, and
  commutator inclusion for `4 ≤ N`.
* `exists_pow_mem_elem_numberField`: Over the ring of integers `𝓞 F₀` of a number field `F₀`
  satisfying `HasBassStab (𝓞 F₀)`, every element of `SL_N(𝓞 F₀)` (`4 ≤ N`) has a positive power
  lying in `elemSubgroup N (𝓞 F₀)`.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS **22** (1964), 5–60.
* H. Bass, J. Milnor, and J.-P. Serre, *Solution of the congruence subgroup problem for `SL_n`
  (`n ≥ 3`) and `Sp_{2n}` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), 59–137.
* J. Mennicke, *Finite factor groups of the unimodular group*, Ann. of Math. **81** (1965),
  31–37.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies **72**,
  Princeton Univ. Press, 1971.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013.
-/

public noncomputable section

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.WhiteheadMennicke

open IsDedekindDomain NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open scoped BigOperators commutatorElement NumberField

/-! ### 1. Elementary Transvections, Rank-`m` Block Stabilization, and Normalization -/

private def elemTransvec {N : ℕ} {R : Type*} [CommRing R] {i j : Fin N} (hij : i ≠ j) (r : R) :
    Matrix.SpecialLinearGroup (Fin N) R :=
  steinbergToSpecial N R (steinbergGenOf N R hij r)

private theorem elemTransvec_val {N : ℕ} {R : Type*} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) : (elemTransvec hij r).1 = 1 + Matrix.single i j r :=
  steinbergToSpecial_gen N R hij r

private theorem elemTransvec_mem {N : ℕ} {R : Type*} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) : elemTransvec hij r ∈ elemSubgroup N R :=
  mem_elemSubgroup.mpr ⟨steinbergGenOf N R hij r, rfl⟩

private theorem elemSubgroup_le_of_transvec {N : ℕ} {R : Type*} [CommRing R]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin N) R))
    (hH : ∀ (i j : Fin N) (hij : i ≠ j) (r : R), elemTransvec hij r ∈ H) :
    elemSubgroup N R ≤ H := fun _ hg ↦ by
  rcases mem_elemSubgroup.mp hg with ⟨x, rfl⟩
  exact PresentedGroup.generated_by _ (H.comap (steinbergToSpecial N R))
    (fun gen ↦ hH gen.row gen.col gen.neIdx gen.val) x

private theorem single_mul_single_ne {N : ℕ} {R : Type*} [CommRing R] {i j k l : Fin N}
    (hjk : j ≠ k) (r s : R) : Matrix.single i j r * Matrix.single k l s = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hjm : j = m
  · simp [show k ≠ m from fun h ↦ hjk (hjm.trans h.symm)]
  · simp [hjm]

private theorem single_mul_single_eq {N : ℕ} {R : Type*} [CommRing R] (i j k : Fin N) (r s : R) :
    Matrix.single i j r * Matrix.single j k s = Matrix.single i k (r * s) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hia : i = a
    · by_cases hkb : k = b
      · simp [hia, hkb]
      · simp [hia, hkb]
    · simp [hia]
  · exact fun m _ hmj ↦ by simp [hmj.symm]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

private theorem mul_single_mul_apply {N : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin N) (Fin N) R) (i j : Fin N) (r : R) (a b : Fin N) :
    (X * Matrix.single i j r * Y) a b = X a i * r * Y j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · exact fun m _ hmi ↦ by simp [hmi.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  · intro k _ hkj
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun m _ ↦ by simp [hkj.symm]), zero_mul]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

private theorem mul_single_apply {N : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin N) (Fin N) R)
    (i j : Fin N) (r : R) (a b : Fin N) :
    (X * Matrix.single i j r) a b = if j = b then X a i * r else 0 := by
  have h := mul_single_mul_apply X 1 i j r a b
  rw [mul_one] at h
  rw [h, Matrix.one_apply]
  by_cases hjb : j = b
  · simp [hjb]
  · simp [hjb]

private theorem single_mul_apply {N : ℕ} {R : Type*} [CommRing R] (Y : Matrix (Fin N) (Fin N) R)
    (i j : Fin N) (r : R) (a b : Fin N) :
    (Matrix.single i j r * Y) a b = if i = a then r * Y j b else 0 := by
  have h := mul_single_mul_apply 1 Y i j r a b
  rw [one_mul] at h
  rw [h, Matrix.one_apply]
  by_cases hia : i = a
  · subst hia
    simp
  · simp [hia, show a ≠ i from fun h0 ↦ hia h0.symm]

private def slBlockEmbed {m N : ℕ} (hm : m ≤ N) (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin m) R →* Matrix.SpecialLinearGroup (Fin N) R where
  toFun M :=
    let e : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
    ⟨Matrix.reindex e e (Matrix.fromBlocks M.1 0 0 1), by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, M.2, Matrix.det_one, mul_one]⟩
  map_one' := Subtype.ext <| by
    change (Matrix.reindexAlgEquiv R R _) (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' A B := Subtype.ext <| by
    let ρ := Matrix.reindexAlgEquiv R R (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
    change ρ (Matrix.fromBlocks (A.1 * B.1) 0 0 1) =
      ρ (Matrix.fromBlocks A.1 0 0 1) * ρ (Matrix.fromBlocks B.1 0 0 1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp

private theorem slPairEmbed_eq_block {N : ℕ} (hN : 2 ≤ N) (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slPairEmbed hN R A = slBlockEmbed hN R A :=
  Subtype.ext rfl

private theorem reindex_fromBlocks_apply {m N : ℕ} (hm : m ≤ N) {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin N) :
    (Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
      (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (N - m)) (Fin (N - m)) R))) i j =
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < m then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if (j : ℕ) < m then 0 else if i = j then 1 else 0 := by
  let e : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let B := Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (N - m)) (Fin (N - m)) R)
  have hs_lt : ∀ (x : Fin N) (hx : (x : ℕ) < m), e.symm x = Sum.inl ⟨x.1, hx⟩ := fun x hx ↦
    (e.symm_apply_eq).mpr (Fin.ext (by simp [e, finSumFinEquiv_apply_left])).symm
  have hs_ge : ∀ (x : Fin N) (hx : ¬ (x : ℕ) < m), e.symm x = Sum.inr ⟨x.1 - m, by omega⟩ :=
    fun x hx ↦ (e.symm_apply_eq).mpr (Fin.ext (by
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd]
      omega)).symm
  change (Matrix.reindex e e B) i j = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : (i : ℕ) < m
  · by_cases hj : (j : ℕ) < m
    · rw [congrArg₂ B (hs_lt i hi) (hs_lt j hj)]
      simp [B, hi, hj]
    · rw [congrArg₂ B (hs_lt i hi) (hs_ge j hj)]
      simp [B, hi, hj]
  · by_cases hj : (j : ℕ) < m
    · rw [congrArg₂ B (hs_ge i hi) (hs_lt j hj)]
      simp [B, hi, hj]
    · rw [congrArg₂ B (hs_ge i hi) (hs_ge j hj)]
      dsimp only [B]
      rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp [hi]
      · have hne : (⟨i.1 - m, by omega⟩ : Fin (N - m)) ≠ ⟨j.1 - m, by omega⟩ := fun h ↦ by
          have hv := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
        simp [hi, hj, hij, hne]

private theorem slBlockEmbed_apply {m N : ℕ} (hm : m ≤ N) {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin m) R) (i j : Fin N) :
    (slBlockEmbed hm R M).1 i j =
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < m then M.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if (j : ℕ) < m then 0 else if i = j then 1 else 0 :=
  reindex_fromBlocks_apply hm M.1 i j

private theorem slBlockEmbed_comp_pair {m N : ℕ} (h2m : 2 ≤ m) (hm : m ≤ N) (R : Type*)
    [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slBlockEmbed hm R (slPairEmbed h2m R A) = slPairEmbed (le_trans h2m hm) R A := by
  apply Subtype.ext
  refine Matrix.ext fun i j ↦ ?_
  rw [slPairEmbed_eq_block h2m R A, slPairEmbed_eq_block (le_trans h2m hm) R A,
    slBlockEmbed_apply, slBlockEmbed_apply]
  by_cases hi2 : (i : ℕ) < 2
  · have him : (i : ℕ) < m := lt_of_lt_of_le hi2 h2m
    by_cases hj2 : (j : ℕ) < 2
    · simp [hi2, hj2, him, lt_of_lt_of_le hj2 h2m, slBlockEmbed_apply]
    · by_cases hjm : (j : ℕ) < m
      · simp [hi2, hj2, him, hjm, slBlockEmbed_apply]
      · simp [hi2, hj2, him, hjm]
  · by_cases him : (i : ℕ) < m
    · by_cases hj2 : (j : ℕ) < 2
      · simp [hi2, hj2, him, lt_of_lt_of_le hj2 h2m, slBlockEmbed_apply]
      · by_cases hjm : (j : ℕ) < m
        · by_cases hij : i = j
          · subst hij
            simp [hi2, him, slBlockEmbed_apply]
          · simp [hi2, hj2, him, hjm, slBlockEmbed_apply, hij,
              show (⟨i.1, him⟩ : Fin m) ≠ ⟨j.1, hjm⟩ from fun h ↦ hij (Fin.ext (Fin.mk.inj h))]
        · simp [hi2, hj2, him, hjm, show i ≠ j from fun h ↦ hjm (h ▸ him)]
    · by_cases hj2 : (j : ℕ) < 2
      · simp [hi2, hj2, him, lt_of_lt_of_le hj2 h2m]
      · by_cases hjm : (j : ℕ) < m
        · simp [hi2, hj2, him, hjm, show i ≠ j from fun h ↦ him (h ▸ hjm)]
        · simp [hi2, hj2, him, hjm]

private theorem slBlockEmbed_mem_elem {m N : ℕ} (hm : m ≤ N) {R : Type*} [CommRing R]
    {u : Matrix.SpecialLinearGroup (Fin m) R} (hu : u ∈ elemSubgroup m R) :
    slBlockEmbed hm R u ∈ elemSubgroup N R := by
  refine elemSubgroup_le_of_transvec ((elemSubgroup N R).comap (slBlockEmbed hm R))
    (fun i j hij r ↦ ?_) hu
  change slBlockEmbed hm R (elemTransvec hij r) ∈ elemSubgroup N R
  let i' : Fin N := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  let j' : Fin N := ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
  suffices hEq : slBlockEmbed hm R (elemTransvec hij r) = elemTransvec hij' r by
    rw [hEq]
    exact elemTransvec_mem hij' r
  apply Subtype.ext
  change (slBlockEmbed hm R (elemTransvec hij r)).1 = (elemTransvec hij' r).1
  rw [elemTransvec_val]
  refine Matrix.ext fun a b ↦ ?_
  rw [slBlockEmbed_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases ha : (a : ℕ) < m
  · by_cases hb : (b : ℕ) < m
    · have hL : (elemTransvec hij r).1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ =
          (if (⟨a.1, ha⟩ : Fin m) = ⟨b.1, hb⟩ then 1 else 0) +
            if i = ⟨a.1, ha⟩ ∧ j = ⟨b.1, hb⟩ then r else 0 := by
        rw [elemTransvec_val, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      have hai : (i = ⟨a.1, ha⟩) ↔ (i' = a) := by simp [Fin.ext_iff, i']
      have hbj : (j = ⟨b.1, hb⟩) ↔ (j' = b) := by simp [Fin.ext_iff, j']
      have hab : ((⟨a.1, ha⟩ : Fin m) = ⟨b.1, hb⟩) ↔ (a = b) := by simp [Fin.ext_iff]
      simp [ha, hb, hL, hai, hbj, hab]
    · simp [ha, hb, show a ≠ b from fun h ↦ hb (h ▸ ha),
        show j' ≠ b from fun h ↦ hb (congrArg Fin.val h ▸ j.2)]
  · by_cases hb : (b : ℕ) < m
    · simp [ha, hb, show a ≠ b from fun h ↦ ha (h ▸ hb),
        show i' ≠ a from fun h ↦ ha (congrArg Fin.val h ▸ i.2)]
    · simp [ha, hb, show i' ≠ a from fun h ↦ ha (congrArg Fin.val h ▸ i.2)]

private theorem conj_transvec_val {N : ℕ} {R : Type*} [CommRing R]
    (G : Matrix.SpecialLinearGroup (Fin N) R) {i j : Fin N} (hij : i ≠ j) (r : R)
    (a b : Fin N) :
    (G * elemTransvec hij r * G⁻¹).1 a b =
      (1 : Matrix (Fin N) (Fin N) R) a b + G.1 a i * r * (G⁻¹).1 j b := by
  have hGG : G.1 * (G⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel G)
  have hval : (G * elemTransvec hij r * G⁻¹).1 = 1 + G.1 * Matrix.single i j r * (G⁻¹).1 := by
    change G.1 * (elemTransvec hij r).1 * (G⁻¹).1 = _
    rw [elemTransvec_val, mul_add, mul_one, add_mul, hGG]
  rw [hval, Matrix.add_apply, mul_single_mul_apply]

private theorem slPair_col_high {N : ℕ} (hN : 2 ≤ N) {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) (a i : Fin N) (hi : ¬ (i : ℕ) < 2) :
    (slPairEmbed hN R A).1 a i = if a = i then 1 else 0 := by
  rw [slPairEmbed_eq_block hN R A, slBlockEmbed_apply]
  by_cases ha2 : (a : ℕ) < 2
  · simp [ha2, hi, show a ≠ i from fun h ↦ hi (h ▸ ha2)]
  · simp [ha2, hi]

private theorem slPair_row_high {N : ℕ} (hN : 2 ≤ N) {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) (j b : Fin N) (hj : ¬ (j : ℕ) < 2) :
    (slPairEmbed hN R A).1 j b = if j = b then 1 else 0 := by
  rw [slPairEmbed_eq_block hN R A, slBlockEmbed_apply]
  by_cases hb2 : (b : ℕ) < 2
  · simp [hj, hb2, show j ≠ b from fun h ↦ hj (h ▸ hb2)]
  · simp [hj, hb2]

private theorem conj_slPair_high_col {N : ℕ} (hN : 3 ≤ N) {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) {i j : Fin N} (hij : i ≠ j)
    (hi : (i : ℕ) < 2) (hj : ¬ (j : ℕ) < 2) (r : R) :
    slPairEmbed (by omega : 2 ≤ N) R A * elemTransvec hij r *
      (slPairEmbed (by omega : 2 ≤ N) R A)⁻¹ ∈ elemSubgroup N R := by
  let A₀ := slPairEmbed (by omega : 2 ≤ N) R A
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h0j : i0 ≠ j := fun h ↦ hj (h ▸ (by norm_num : (i0 : ℕ) < 2))
  have h1j : i1 ≠ j := fun h ↦ hj (h ▸ (by norm_num : (i1 : ℕ) < 2))
  suffices hEq : A₀ * elemTransvec hij r * A₀⁻¹ =
      elemTransvec h0j (A₀.1 i0 i * r) * elemTransvec h1j (A₀.1 i1 i * r) by
    rw [hEq]
    exact (elemSubgroup N R).mul_mem (elemTransvec_mem h0j _) (elemTransvec_mem h1j _)
  have hRHS : (elemTransvec h0j (A₀.1 i0 i * r) * elemTransvec h1j (A₀.1 i1 i * r)).1 =
      1 + Matrix.single i0 j (A₀.1 i0 i * r) + Matrix.single i1 j (A₀.1 i1 i * r) := by
    change (elemTransvec h0j _).1 * (elemTransvec h1j _).1 = _
    rw [elemTransvec_val, elemTransvec_val, add_mul, one_mul, mul_add, mul_one,
      single_mul_single_ne h1j.symm, add_zero]
    abel
  apply Subtype.ext
  change (A₀ * elemTransvec hij r * A₀⁻¹).1 = _
  rw [hRHS]
  refine Matrix.ext fun a b ↦ ?_
  have hInv : (A₀⁻¹).1 j b = if j = b then 1 else 0 := by
    dsimp only [A₀]
    rw [← map_inv]
    exact slPair_row_high (by omega : 2 ≤ N) A⁻¹ j b hj
  rw [conj_transvec_val, Matrix.add_apply, Matrix.add_apply, hInv]
  by_cases hjb : j = b
  · subst hjb
    by_cases ha2 : (a : ℕ) < 2
    · interval_cases ha_val : (a : ℕ)
      · rw [show a = i0 from Fin.ext ha_val]
        simp [show i1 ≠ i0 from fun h ↦ absurd (congrArg Fin.val h) (by norm_num)]
      · rw [show a = i1 from Fin.ext ha_val]
        simp [show i0 ≠ i1 from fun h ↦ absurd (congrArg Fin.val h) (by norm_num)]
    · have hA0 : A₀.1 a i = 0 := by
        dsimp only [A₀]
        rw [slPairEmbed_eq_block (by omega : 2 ≤ N) R A, slBlockEmbed_apply]
        simp [ha2, hi]
      simp [hA0, show i0 ≠ a from fun h ↦ ha2 (h ▸ (by norm_num : (i0 : ℕ) < 2)),
        show i1 ≠ a from fun h ↦ ha2 (h ▸ (by norm_num : (i1 : ℕ) < 2))]
  · simp [hjb]

private theorem conj_slPair_high_row {N : ℕ} (hN : 3 ≤ N) {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) {i j : Fin N} (hij : i ≠ j)
    (hi : ¬ (i : ℕ) < 2) (hj : (j : ℕ) < 2) (r : R) :
    slPairEmbed (by omega : 2 ≤ N) R A * elemTransvec hij r *
      (slPairEmbed (by omega : 2 ≤ N) R A)⁻¹ ∈ elemSubgroup N R := by
  let A₀ := slPairEmbed (by omega : 2 ≤ N) R A
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi0 : i ≠ i0 := fun h ↦ hi (h ▸ (by norm_num : (i0 : ℕ) < 2))
  have hi1 : i ≠ i1 := fun h ↦ hi (h ▸ (by norm_num : (i1 : ℕ) < 2))
  suffices hEq : A₀ * elemTransvec hij r * A₀⁻¹ =
      elemTransvec hi0 (r * (A₀⁻¹).1 j i0) * elemTransvec hi1 (r * (A₀⁻¹).1 j i1) by
    rw [hEq]
    exact (elemSubgroup N R).mul_mem (elemTransvec_mem hi0 _) (elemTransvec_mem hi1 _)
  have hRHS : (elemTransvec hi0 (r * (A₀⁻¹).1 j i0) * elemTransvec hi1 (r * (A₀⁻¹).1 j i1)).1 =
      1 + Matrix.single i i0 (r * (A₀⁻¹).1 j i0) + Matrix.single i i1 (r * (A₀⁻¹).1 j i1) := by
    change (elemTransvec hi0 _).1 * (elemTransvec hi1 _).1 = _
    rw [elemTransvec_val, elemTransvec_val, add_mul, one_mul, mul_add, mul_one,
      single_mul_single_ne hi0.symm, add_zero]
    abel
  apply Subtype.ext
  change (A₀ * elemTransvec hij r * A₀⁻¹).1 = _
  rw [hRHS]
  refine Matrix.ext fun a b ↦ ?_
  rw [conj_transvec_val, Matrix.add_apply, Matrix.add_apply,
    slPair_col_high (by omega : 2 ≤ N) A a i hi]
  by_cases hai : a = i
  · subst hai
    by_cases hb2 : (b : ℕ) < 2
    · interval_cases hb_val : (b : ℕ)
      · rw [show b = i0 from Fin.ext hb_val]
        simp [show i1 ≠ i0 from fun h ↦ absurd (congrArg Fin.val h) (by norm_num)]
      · rw [show b = i1 from Fin.ext hb_val]
        simp [show i0 ≠ i1 from fun h ↦ absurd (congrArg Fin.val h) (by norm_num)]
    · have hInv : (A₀⁻¹).1 j b = 0 := by
        dsimp only [A₀]
        rw [← map_inv, slPairEmbed_eq_block (by omega : 2 ≤ N) R A⁻¹, slBlockEmbed_apply]
        simp [hj, hb2]
      simp [hInv, show i0 ≠ b from fun h ↦ hb2 (h ▸ (by norm_num : (i0 : ℕ) < 2)),
        show i1 ≠ b from fun h ↦ hb2 (h ▸ (by norm_num : (i1 : ℕ) < 2))]
  · simp [hai, show i ≠ a from fun h ↦ hai h.symm]

/-- Upper-left `2 × 2` block embeddings `slPairEmbed` normalize `elemSubgroup N R` for `3 ≤ N`
(`\label{prop:bms-wm-norm-sl2}`). -/
theorem slPairEmbed_conj_mem_elem (R : Type*) [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    (A : Matrix.SpecialLinearGroup (Fin 2) R) {x : Matrix.SpecialLinearGroup (Fin N) R}
    (hx : x ∈ elemSubgroup N R) :
    slPairEmbed (by omega : 2 ≤ N) R A * x *
      (slPairEmbed (by omega : 2 ≤ N) R A)⁻¹ ∈ elemSubgroup N R := by
  let A₀ := slPairEmbed (by omega : 2 ≤ N) R A
  let E := elemSubgroup N R
  refine elemSubgroup_le_of_transvec (E.comap (MulAut.conj A₀).toMonoidHom) (fun i j hij r ↦ ?_) hx
  change A₀ * elemTransvec hij r * A₀⁻¹ ∈ E
  by_cases hi : (i : ℕ) < 2
  · by_cases hj : (j : ℕ) < 2
    · let i2 : Fin N := ⟨2, by omega⟩
      have hi2 : ¬ (i2 : ℕ) < 2 := by norm_num [i2]
      have hii2 : i ≠ i2 := fun h ↦ hi2 (h ▸ hi)
      have hi2j : i2 ≠ j := fun h ↦ hi2 (h ▸ hj)
      have hcomm : ⁅elemTransvec hii2 r, elemTransvec hi2j (1 : R)⁆ = elemTransvec hij r := by
        let u := elemTransvec hii2 r
        let v := elemTransvec hi2j (1 : R)
        let w := elemTransvec hij r
        have hwvu : w * (v * u) = u * v := by
          apply Subtype.ext
          change w.1 * (v.1 * u.1) = u.1 * v.1
          have hvu : v.1 * u.1 = 1 + Matrix.single i2 j 1 + Matrix.single i i2 r := by
            rw [elemTransvec_val, elemTransvec_val, add_mul, one_mul, mul_add, mul_one,
              single_mul_single_ne hij.symm]
            abel
          have huv : u.1 * v.1 =
              1 + Matrix.single i i2 r + Matrix.single i2 j 1 + Matrix.single i j r := by
            rw [elemTransvec_val, elemTransvec_val, add_mul, one_mul, mul_add, mul_one,
              single_mul_single_eq, mul_one]
            abel
          rw [hvu, huv, elemTransvec_val, add_mul, one_mul, mul_add, mul_add, mul_one,
            single_mul_single_ne hi2j.symm, single_mul_single_ne hij.symm]
          abel
        change ⁅u, v⁆ = w
        rw [commutatorElement_def, ← hwvu]
        group
      rw [← hcomm, show A₀ * ⁅elemTransvec hii2 r, elemTransvec hi2j (1 : R)⁆ * A₀⁻¹ =
          ⁅A₀ * elemTransvec hii2 r * A₀⁻¹, A₀ * elemTransvec hi2j (1 : R) * A₀⁻¹⁆ by
        simp only [commutatorElement_def]
        group, commutatorElement_def]
      dsimp only [A₀]
      have hu := conj_slPair_high_col hN A hii2 hi hi2 r
      have hv := conj_slPair_high_row hN A hi2j hi2 hj (1 : R)
      exact E.mul_mem (E.mul_mem (E.mul_mem hu hv) (E.inv_mem hu)) (E.inv_mem hv)
    · exact conj_slPair_high_col hN A hij hi hj r
  · by_cases hj : (j : ℕ) < 2
    · exact conj_slPair_high_row hN A hij hi hj r
    · suffices hEq : A₀ * elemTransvec hij r * A₀⁻¹ = elemTransvec hij r by
        rw [hEq]
        exact elemTransvec_mem hij r
      apply Subtype.ext
      change (A₀ * elemTransvec hij r * A₀⁻¹).1 = (elemTransvec hij r).1
      rw [elemTransvec_val]
      refine Matrix.ext fun a b ↦ ?_
      have hInv : (A₀⁻¹).1 j b = if j = b then 1 else 0 := by
        dsimp only [A₀]
        rw [← map_inv]
        exact slPair_row_high (by omega : 2 ≤ N) A⁻¹ j b hj
      rw [conj_transvec_val, Matrix.add_apply, slPair_col_high (by omega : 2 ≤ N) A a i hi, hInv]
      by_cases hai : a = i
      · subst hai
        by_cases hjb : j = b
        · subst hjb
          simp
        · simp [hjb]
      · simp [hai, show i ≠ a from fun h ↦ hai h.symm]

private theorem fin_mk_ne {N a b : ℕ} {ha : a < N} {hb : b < N} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ :=
  fun hab ↦ h (Fin.mk.inj hab)

private theorem block_reduced_mul {N : ℕ} {R : Type*} [CommRing R] (m : ℕ)
    {g h : Matrix.SpecialLinearGroup (Fin N) R}
    (hg : ∀ i j : Fin N, (m ≤ (i : ℕ) ∨ m ≤ (j : ℕ)) → g.1 i j = if i = j then 1 else 0)
    (hh : ∀ i j : Fin N, (m ≤ (i : ℕ) ∨ m ≤ (j : ℕ)) → h.1 i j = if i = j then 1 else 0) :
    ∀ i j : Fin N, (m ≤ (i : ℕ) ∨ m ≤ (j : ℕ)) → (g * h).1 i j = if i = j then 1 else 0 := by
  intro i j hij
  change (g.1 * h.1) i j = _
  rw [Matrix.mul_apply]
  rcases hij with hi | hj
  · rw [Finset.sum_eq_single i]
    · rw [show g.1 i i = 1 by simp [hg i i (Or.inl hi)], one_mul, hh i j (Or.inl hi)]
    · exact fun l _ hli ↦ by simp [hg i l (Or.inl hi), hli.symm]
    · exact fun hi_mem ↦ False.elim (hi_mem (Finset.mem_univ i))
  · rw [Finset.sum_eq_single j]
    · rw [show h.1 j j = 1 by simp [hh j j (Or.inr hj)], mul_one, hg i j (Or.inr hj)]
    · exact fun l _ hlj ↦ by simp [hh l j (Or.inr hj), hlj]
    · exact fun hj_mem ↦ False.elim (hj_mem (Finset.mem_univ j))

private theorem transvec_block_reduced {N : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    {p q : Fin N} (hpq : p ≠ q) (hp : (p : ℕ) ≤ k) (hq : (q : ℕ) ≤ k) (r : R) :
    ∀ a b : Fin N, (k + 1 ≤ (a : ℕ) ∨ k + 1 ≤ (b : ℕ)) →
      (elemTransvec hpq r).1 a b = if a = b then 1 else 0 := by
  intro a b hab
  rw [elemTransvec_val, Matrix.add_apply, Matrix.one_apply]
  rcases hab with ha | hb
  · simp [show p ≠ a from fun h ↦ absurd (congrArg Fin.val h) (by omega)]
  · simp [show q ≠ b from fun h ↦ absurd (congrArg Fin.val h) (by omega)]

private theorem exists_elem_col_comb {N : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (S : Finset (Fin N)) (q : Fin N) (hq_not : q ∉ S) (hq_le : (q : ℕ) ≤ k)
    (hS_le : ∀ i ∈ S, (i : ℕ) ≤ k) (f : Fin N → R) :
    ∃ e ∈ elemSubgroup N R,
      (∀ a b : Fin N, (k + 1 ≤ (a : ℕ) ∨ k + 1 ≤ (b : ℕ)) →
        e.1 a b = if a = b then 1 else 0) ∧
      e.1 = 1 + ∑ i ∈ S, Matrix.single i q (f i) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, (elemSubgroup N R).one_mem, fun _ _ _ ↦ Matrix.one_apply, by simp⟩
  | cons i₀ S hi₀ ih =>
    have hq_ne_i₀ : i₀ ≠ q := fun h ↦ hq_not (h ▸ Finset.mem_cons_self i₀ S)
    have hq_not_S : q ∉ S := fun h ↦ hq_not (Finset.mem_cons.mpr (Or.inr h))
    obtain ⟨e₀, he₀_mem, he₀_red, he₀_val⟩ :=
      ih hq_not_S fun i hi ↦ hS_le i (Finset.mem_cons.mpr (Or.inr hi))
    let e := elemTransvec hq_ne_i₀ (f i₀) * e₀
    have he_val : e.1 = 1 + ∑ i ∈ Finset.cons i₀ S hi₀, Matrix.single i q (f i) := by
      change (elemTransvec hq_ne_i₀ (f i₀)).1 * e₀.1 = _
      rw [elemTransvec_val, he₀_val, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum,
        Finset.sum_eq_zero (fun x _ ↦
          single_mul_single_ne (fun h ↦ hq_not_S (by rwa [h])) (f i₀) (f x)),
        add_zero, Finset.sum_cons]
      abel
    exact ⟨e, (elemSubgroup N R).mul_mem (elemTransvec_mem hq_ne_i₀ (f i₀)) he₀_mem,
      block_reduced_mul (k + 1)
        (transvec_block_reduced k hq_ne_i₀ (hS_le i₀ (Finset.mem_cons_self i₀ S)) hq_le (f i₀))
        he₀_red, he_val⟩

private theorem exists_elem_row_comb {N : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (S : Finset (Fin N)) (p : Fin N) (hp_not : p ∉ S) (hp_le : (p : ℕ) ≤ k)
    (hS_le : ∀ j ∈ S, (j : ℕ) ≤ k) (f : Fin N → R) :
    ∃ e ∈ elemSubgroup N R,
      (∀ a b : Fin N, (k + 1 ≤ (a : ℕ) ∨ k + 1 ≤ (b : ℕ)) →
        e.1 a b = if a = b then 1 else 0) ∧
      e.1 = 1 + ∑ j ∈ S, Matrix.single p j (f j) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, (elemSubgroup N R).one_mem, fun _ _ _ ↦ Matrix.one_apply, by simp⟩
  | cons j₀ S hj₀ ih =>
    have hp_ne_j₀ : p ≠ j₀ := fun h ↦ hp_not (h ▸ Finset.mem_cons_self j₀ S)
    have hp_not_S : p ∉ S := fun h ↦ hp_not (Finset.mem_cons.mpr (Or.inr h))
    obtain ⟨e₀, he₀_mem, he₀_red, he₀_val⟩ :=
      ih hp_not_S fun j hj ↦ hS_le j (Finset.mem_cons.mpr (Or.inr hj))
    let e := elemTransvec hp_ne_j₀ (f j₀) * e₀
    have he_val : e.1 = 1 + ∑ j ∈ Finset.cons j₀ S hj₀, Matrix.single p j (f j) := by
      change (elemTransvec hp_ne_j₀ (f j₀)).1 * e₀.1 = _
      rw [elemTransvec_val, he₀_val, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum,
        Finset.sum_eq_zero (fun x _ ↦ single_mul_single_ne hp_ne_j₀.symm (f j₀) (f x)),
        add_zero, Finset.sum_cons]
      abel
    exact ⟨e, (elemSubgroup N R).mul_mem (elemTransvec_mem hp_ne_j₀ (f j₀)) he₀_mem,
      block_reduced_mul (k + 1)
        (transvec_block_reduced k hp_ne_j₀ hp_le (hS_le j₀ (Finset.mem_cons_self j₀ S)) (f j₀))
        he₀_red, he_val⟩

private theorem bass_reduce_step {N : ℕ} {R : Type*} [CommRing R] (hBass : HasBassStab R)
    {k : ℕ} (hk2 : 2 ≤ k) (hkN : k + 1 ≤ N) (g : Matrix.SpecialLinearGroup (Fin N) R)
    (hg : ∀ i j : Fin N, (k + 1 ≤ (i : ℕ) ∨ k + 1 ≤ (j : ℕ)) → g.1 i j = if i = j then 1 else 0) :
    ∃ eL ∈ elemSubgroup N R, ∃ eR ∈ elemSubgroup N R,
      ∀ i j : Fin N, (k ≤ (i : ℕ) ∨ k ≤ (j : ℕ)) →
        (eL * g * eR).1 i j = if i = j then 1 else 0 := by
  let E := elemSubgroup N R
  let ik : Fin N := ⟨k, by omega⟩
  let ik1 : Fin N := ⟨k - 1, by omega⟩
  let i0 : Fin N := ⟨0, by omega⟩
  let S_low : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k - 1)
  have hik1_not_low : ik1 ∉ S_low := by simp [S_low, ik1]
  have hik_not_low : ik ∉ S_low :=
    fun h ↦ (Nat.not_lt_of_ge (Nat.sub_le k 1)) (Finset.mem_filter.mp h).2
  have hik_ne_ik1 : ik ≠ ik1 := fin_mk_ne (by omega)
  have hrow_unimod :
      (∑ j ∈ S_low, g.1 ik j * (g⁻¹).1 j ik) +
        g.1 ik ik1 * (g⁻¹).1 ik1 ik + g.1 ik ik * (g⁻¹).1 ik ik = 1 := by
    have h1 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    have hmul : (g.1 * (g⁻¹).1) ik ik = 1 := by rw [h1, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hmul
    let T : Finset (Fin N) := insert ik (insert ik1 S_low)
    have hik_not_ins : ik ∉ insert ik1 S_low := by simp [hik_ne_ik1, hik_not_low]
    have hsub : (∑ j ∈ T, g.1 ik j * (g⁻¹).1 j ik) = ∑ j : Fin N, g.1 ik j * (g⁻¹).1 j ik := by
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_
      have hj_ne_ik : j ≠ ik := fun h ↦ hjT (h ▸ Finset.mem_insert_self ik _)
      have hj_ne_ik1 : j ≠ ik1 := fun h ↦
        hjT (Finset.mem_insert.mpr (Or.inr (h ▸ Finset.mem_insert_self ik1 S_low)))
      have hj_not_low : ¬ ((j : ℕ) < k - 1) := fun h ↦
        hjT (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)))))
      have hjk1 : j.1 ≠ k - 1 := fun h ↦ hj_ne_ik1 (Fin.ext h)
      have hjk : j.1 ≠ k := fun h ↦ hj_ne_ik (Fin.ext h)
      simp [hg ik j (Or.inr (by omega)), hj_ne_ik.symm]
    rw [← hsub, Finset.sum_insert hik_not_ins, Finset.sum_insert hik1_not_low] at hmul
    exact (by ring : (∑ j ∈ S_low, g.1 ik j * (g⁻¹).1 j ik) +
      g.1 ik ik1 * (g⁻¹).1 ik1 ik + g.1 ik ik * (g⁻¹).1 ik ik =
      g.1 ik ik * (g⁻¹).1 ik ik +
        (g.1 ik ik1 * (g⁻¹).1 ik1 ik + ∑ j ∈ S_low, g.1 ik j * (g⁻¹).1 j ik)).trans hmul
  let a := g.1 ik ik1
  let b := g.1 ik ik
  let c := ∑ j ∈ S_low, g.1 ik j * (g⁻¹).1 j ik
  have htop : Ideal.span ({a, b, c} : Set R) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hmem := Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.subset_span (by simp : c ∈ ({a, b, c} : Set R)))
        (Ideal.mul_mem_right ((g⁻¹).1 ik1 ik) _
          (Ideal.subset_span (by simp : a ∈ ({a, b, c} : Set R)))))
      (Ideal.mul_mem_right ((g⁻¹).1 ik ik) _
        (Ideal.subset_span (by simp : b ∈ ({a, b, c} : Set R))))
    rwa [hrow_unimod] at hmem
  obtain ⟨s, t, hst⟩ := (hasBassStab_iff R).mp hBass a b c htop
  have hik1_le : (ik1 : ℕ) ≤ k := Nat.sub_le k 1
  have hS_low_le : ∀ j ∈ S_low, (j : ℕ) ≤ k := fun j hj ↦
    Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hik1_le)
  obtain ⟨e₁, he₁_mem, he₁_red, he₁_val⟩ :=
    exists_elem_col_comb k S_low ik1 hik1_not_low hik1_le hS_low_le (fun j ↦ (g⁻¹).1 j ik * s)
  obtain ⟨e₂, he₂_mem, he₂_red, he₂_val⟩ :=
    exists_elem_col_comb k S_low ik hik_not_low le_rfl hS_low_le (fun j ↦ (g⁻¹).1 j ik * t)
  let g₁ := g * e₁ * e₂
  have hg₁_red := block_reduced_mul (k + 1) (block_reduced_mul (k + 1) hg he₁_red) he₂_red
  have hg_e₁_low : ∀ j ∈ S_low, (g * e₁).1 ik j = g.1 ik j := fun j hj ↦ by
    change (g.1 * e₁.1) ik j = _
    rw [he₁_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply,
      Finset.sum_eq_zero (fun x _ ↦ by
        simp [mul_single_apply, show ik1 ≠ j from fun h ↦ hik1_not_low (h ▸ hj)]), add_zero]
  have hg₁_ik1 : g₁.1 ik ik1 = a + s * c := by
    have hstep2 : g₁.1 ik ik1 = (g * e₁).1 ik ik1 := by
      change ((g * e₁).1 * e₂.1) ik ik1 = _
      rw [he₂_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply,
        Finset.sum_eq_zero (fun x _ ↦ by simp [mul_single_apply, hik_ne_ik1]), add_zero]
    rw [hstep2]
    change (g.1 * e₁.1) ik ik1 = _
    rw [he₁_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply,
      show (∑ x ∈ S_low, (g.1 * Matrix.single x ik1 ((g⁻¹).1 x ik * s)) ik ik1) =
        ∑ x ∈ S_low, s * (g.1 ik x * (g⁻¹).1 x ik) from Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_single_apply]
          simp only [↓reduceIte]
          ring, ← Finset.mul_sum]
  have hg₁_ik : g₁.1 ik ik = b + t * c := by
    have hstep1 : (g * e₁).1 ik ik = b := by
      change (g.1 * e₁.1) ik ik = _
      rw [he₁_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply,
        Finset.sum_eq_zero (fun x _ ↦ by simp [mul_single_apply, hik_ne_ik1.symm]), add_zero]
    change ((g * e₁).1 * e₂.1) ik ik = _
    rw [he₂_val, mul_add, mul_one, Matrix.add_apply, hstep1, Finset.mul_sum, Matrix.sum_apply,
      show (∑ x ∈ S_low, ((g * e₁).1 * Matrix.single x ik ((g⁻¹).1 x ik * t)) ik ik) =
        ∑ x ∈ S_low, t * (g.1 ik x * (g⁻¹).1 x ik) from Finset.sum_congr rfl fun x hx ↦ by
          rw [mul_single_apply, hg_e₁_low x hx]
          simp only [↓reduceIte]
          ring, ← Finset.mul_sum]
  rw [← hg₁_ik1, ← hg₁_ik] at hst
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp (hst ▸ Submodule.mem_top : (1 : R) ∈ _)
  have hik1_ne_0 : ik1 ≠ i0 := fin_mk_ne (by omega)
  have hik_ne_0 : ik ≠ i0 := fin_mk_ne (by omega)
  let δ := 1 - g₁.1 ik i0
  let e₃a := elemTransvec hik1_ne_0 (p * δ)
  let e₃b := elemTransvec hik_ne_0 (q * δ)
  let g₂ := g₁ * e₃a * e₃b
  have hg₂_red := block_reduced_mul (k + 1)
    (block_reduced_mul (k + 1) hg₁_red
      (transvec_block_reduced k hik1_ne_0 hik1_le (Nat.zero_le k) (p * δ)))
    (transvec_block_reduced k hik_ne_0 le_rfl (Nat.zero_le k) (q * δ))
  have hg₂_0 : g₂.1 ik i0 = 1 := by
    have h_a0 : (g₁ * e₃a).1 ik i0 = g₁.1 ik i0 + g₁.1 ik ik1 * (p * δ) := by
      change (g₁.1 * e₃a.1) ik i0 = _
      rw [elemTransvec_val, mul_add, mul_one, Matrix.add_apply, mul_single_apply]
      simp
    have h_ak : (g₁ * e₃a).1 ik ik = g₁.1 ik ik := by
      change (g₁.1 * e₃a.1) ik ik = _
      rw [elemTransvec_val, mul_add, mul_one, Matrix.add_apply, mul_single_apply]
      simp [hik_ne_0.symm]
    change ((g₁ * e₃a).1 * e₃b.1) ik i0 = 1
    rw [elemTransvec_val, mul_add, mul_one, Matrix.add_apply, mul_single_apply, h_a0, h_ak]
    simp only [↓reduceIte]
    calc g₁.1 ik i0 + g₁.1 ik ik1 * (p * δ) + g₁.1 ik ik * (q * δ)
        = g₁.1 ik i0 + (p * g₁.1 ik ik1 + q * g₁.1 ik ik) * δ := by ring
      _ = g₁.1 ik i0 + 1 * (1 - g₁.1 ik i0) := by rw [hpq]
      _ = 1 := by ring
  let e₄ := elemTransvec hik_ne_0.symm (1 - g₂.1 ik ik)
  let g₃ := g₂ * e₄
  have hg₃_red := block_reduced_mul (k + 1) hg₂_red
    (transvec_block_reduced k hik_ne_0.symm (Nat.zero_le k) le_rfl (1 - g₂.1 ik ik))
  have hg₃_ik : g₃.1 ik ik = 1 := by
    change (g₂.1 * e₄.1) ik ik = 1
    rw [elemTransvec_val, mul_add, mul_one, Matrix.add_apply, mul_single_apply, hg₂_0]
    simp
  let S_lt : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k)
  have hik_not_lt : ik ∉ S_lt := by simp [S_lt, ik]
  have hS_lt_le : ∀ j ∈ S_lt, (j : ℕ) ≤ k := fun j hj ↦
    Nat.le_of_lt (Finset.mem_filter.mp hj).2
  obtain ⟨e₅, he₅_mem, he₅_red, he₅_val⟩ :=
    exists_elem_row_comb k S_lt ik hik_not_lt le_rfl hS_lt_le (fun j ↦ -g₃.1 ik j)
  let g₄ := g₃ * e₅
  have hg₄_red := block_reduced_mul (k + 1) hg₃_red he₅_red
  have hg₄_row : ∀ j : Fin N, g₄.1 ik j = if ik = j then 1 else 0 := fun j ↦ by
    by_cases hjk : (j : ℕ) < k
    · have hj_mem : j ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
      have hik_ne_j : ik ≠ j := fun h ↦ Nat.ne_of_gt hjk (congrArg Fin.val h)
      simp only [hik_ne_j, ↓reduceIte]
      change (g₃.1 * e₅.1) ik j = 0
      rw [he₅_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply,
        Finset.sum_eq_single j]
      · simp [hg₃_ik]
      · exact fun x _ hxj ↦ by simp [mul_single_apply, hxj]
      · exact fun hj_abs ↦ False.elim (hj_abs hj_mem)
    · by_cases hjeq : j = ik
      · subst hjeq
        simp only [↓reduceIte]
        change (g₃.1 * e₅.1) ik ik = 1
        rw [he₅_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply,
          Finset.sum_eq_zero (fun x hx ↦ by
            simp [mul_single_apply, show x ≠ ik from fun h ↦ hik_not_lt (h ▸ hx)]),
          add_zero, hg₃_ik]
      · have hj_val_ne : j.1 ≠ k := fun h ↦ hjeq (Fin.ext h)
        exact hg₄_red ik j (Or.inr (by omega))
  obtain ⟨eL, heL_mem, heL_red, heL_val⟩ :=
    exists_elem_col_comb k S_lt ik hik_not_lt le_rfl hS_lt_le (fun i ↦ -g₄.1 i ik)
  let eR := e₁ * e₂ * e₃a * e₃b * e₄ * e₅
  have heR_mem : eR ∈ E :=
    E.mul_mem (E.mul_mem (E.mul_mem (E.mul_mem (E.mul_mem he₁_mem he₂_mem)
      (elemTransvec_mem hik1_ne_0 _)) (elemTransvec_mem hik_ne_0 _))
      (elemTransvec_mem hik_ne_0.symm _)) he₅_mem
  refine ⟨eL, heL_mem, eR, heR_mem, ?_⟩
  rw [show eL * g * eR = eL * g₄ by
    dsimp only [eR, g₄, g₃, g₂, g₁]
    group]
  have hfinal_red := block_reduced_mul (k + 1) heL_red hg₄_red
  intro i j hij
  by_cases hi1 : k + 1 ≤ (i : ℕ)
  · exact hfinal_red i j (Or.inl hi1)
  · by_cases hj1 : k + 1 ≤ (j : ℕ)
    · exact hfinal_red i j (Or.inr hj1)
    · rcases hij with hi | hj
      · have hieq : i = ik :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi1)) hi)
        subst hieq
        change (eL.1 * g₄.1) ik j = _
        rw [heL_val, add_mul, one_mul, Matrix.add_apply, Finset.sum_mul, Matrix.sum_apply,
          Finset.sum_eq_zero (fun x hx ↦ by
            simp [single_mul_apply, show x ≠ ik from fun h ↦ hik_not_lt (h ▸ hx)]),
          add_zero, hg₄_row j]
      · have hjeq : j = ik :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hj1)) hj)
        subst hjeq
        by_cases hieq : i = ik
        · subst hieq
          simp only [↓reduceIte]
          change (eL.1 * g₄.1) ik ik = 1
          rw [heL_val, add_mul, one_mul, Matrix.add_apply, Finset.sum_mul, Matrix.sum_apply,
            Finset.sum_eq_zero (fun x hx ↦ by
              simp [single_mul_apply, show x ≠ ik from fun h ↦ hik_not_lt (h ▸ hx)]),
            add_zero, hg₄_row ik]
          simp
        · have hi_val_ne : i.1 ≠ k := fun h ↦ hieq (Fin.ext h)
          have hi_mem : i ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          simp only [hieq, ↓reduceIte]
          change (eL.1 * g₄.1) i ik = 0
          rw [heL_val, add_mul, one_mul, Matrix.add_apply, Finset.sum_mul, Matrix.sum_apply,
            Finset.sum_eq_single i]
          · rw [single_mul_apply, hg₄_row ik]
            simp
          · intro x _ hxi
            rw [single_mul_apply]
            simp [hxi]
          · exact fun hi_abs ↦ False.elim (hi_abs hi_mem)

private theorem bass_reduce_to_two {N : ℕ} {R : Type*} [CommRing R] (hBass : HasBassStab R) :
    ∀ (d : ℕ) (g : Matrix.SpecialLinearGroup (Fin N) R),
      (∀ i j : Fin N, (N - d ≤ (i : ℕ) ∨ N - d ≤ (j : ℕ)) →
        g.1 i j = if i = j then 1 else 0) →
      ∃ eL ∈ elemSubgroup N R, ∃ eR ∈ elemSubgroup N R,
        ∀ i j : Fin N, (2 ≤ (i : ℕ) ∨ 2 ≤ (j : ℕ)) →
          (eL * g * eR).1 i j = if i = j then 1 else 0 := by
  intro d
  induction hrem : N - d generalizing d with
  | zero =>
    refine fun g hg ↦ ⟨1, (elemSubgroup N R).one_mem, 1, (elemSubgroup N R).one_mem, fun i j _ ↦ ?_⟩
    rw [one_mul, mul_one]
    exact hg i j (Or.inl (by omega))
  | succ k ih =>
    by_cases hk2 : 2 ≤ k
    · intro g hg
      obtain ⟨eL₁, heL₁, eR₁, heR₁, hg₁⟩ := bass_reduce_step hBass hk2 (by omega) g fun i j hij ↦
        hg i j (hij.imp (by omega) (by omega))
      obtain ⟨eL₂, heL₂, eR₂, heR₂, hg₂⟩ := ih (d + 1) (by omega) (eL₁ * g * eR₁) fun i j hij ↦
        hg₁ i j (hij.imp (by omega) (by omega))
      refine ⟨eL₂ * eL₁, (elemSubgroup N R).mul_mem heL₂ heL₁,
        eR₁ * eR₂, (elemSubgroup N R).mul_mem heR₁ heR₂, ?_⟩
      rw [show (eL₂ * eL₁) * g * (eR₁ * eR₂) = eL₂ * (eL₁ * g * eR₁) * eR₂ by group]
      exact hg₂
    · refine fun g hg ↦
        ⟨1, (elemSubgroup N R).one_mem, 1, (elemSubgroup N R).one_mem, fun i j hij ↦ ?_⟩
      rw [one_mul, mul_one]
      exact hg i j (hij.imp (by omega) (by omega))

/-- Under `HasBassStab R` and `3 ≤ N`, every matrix in `SL_N(R)` reduces right-coset-wise modulo
`elemSubgroup N R` to the upper-left `SL_2(R)` block image (`\label{prop:bms-wm-bass-red}`). -/
theorem exists_slPairEmbed_coset (R : Type*) [CommRing R] (hBass : HasBassStab R)
    {N : ℕ} (hN : 3 ≤ N) (g : Matrix.SpecialLinearGroup (Fin N) R) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) R,
      g * (slPairEmbed (by omega : 2 ≤ N) R A)⁻¹ ∈ elemSubgroup N R := by
  have h2N : 2 ≤ N := by omega
  obtain ⟨eL, heL, eR, heR, hred⟩ := bass_reduce_to_two hBass 0 g fun i j hij ↦
    hij.elim (fun hi ↦ False.elim (Nat.not_le_of_lt i.2 (by simpa using hi)))
      (fun hj ↦ False.elim (Nat.not_le_of_lt j.2 (by simpa using hj)))
  let h := eL * g * eR
  let A_mat : Matrix (Fin 2) (Fin 2) R :=
    fun a b ↦ h.1 ⟨a.1, lt_of_lt_of_le a.2 h2N⟩ ⟨b.1, lt_of_lt_of_le b.2 h2N⟩
  let e : Fin 2 ⊕ Fin (N - 2) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h2N))
  have hBlock : Matrix.reindex e e (Matrix.fromBlocks A_mat 0 0
      (1 : Matrix (Fin (N - 2)) (Fin (N - 2)) R)) = h.1 := by
    ext i j
    rw [reindex_fromBlocks_apply h2N A_mat i j]
    by_cases hi : (i : ℕ) < 2
    · by_cases hj : (j : ℕ) < 2
      · simp [hi, hj, A_mat]
      · rw [hred i j (Or.inr (by omega))]
        simp [hi, hj, show i ≠ j from fun h0 ↦ hj (h0 ▸ hi)]
    · by_cases hj : (j : ℕ) < 2
      · rw [hred i j (Or.inl (by omega))]
        simp [hi, hj, show i ≠ j from fun h0 ↦ hi (h0 ▸ hj)]
      · rw [hred i j (Or.inl (by omega))]
        simp [hi, hj]
  have hdetA : A_mat.det = 1 := by
    have hdet1 := congrArg Matrix.det hBlock
    rwa [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
      h.2] at hdet1
  let A : Matrix.SpecialLinearGroup (Fin 2) R := ⟨A_mat, hdetA⟩
  have hsl : slPairEmbed h2N R A = h := Subtype.ext hBlock
  refine ⟨A, ?_⟩
  let A₀ := slPairEmbed h2N R A
  rw [show g * A₀⁻¹ = eL⁻¹ * (A₀ * eR⁻¹ * A₀⁻¹) by
    dsimp only [A₀]
    rw [hsl]
    dsimp only [h]
    group]
  exact (elemSubgroup N R).mul_mem ((elemSubgroup N R).inv_mem heL)
    (slPairEmbed_conj_mem_elem R hN A ((elemSubgroup N R).inv_mem heR))

private def slLowerEmbed4 (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin 4) R where
  toFun B :=
    ⟨Matrix.reindex (@finSumFinEquiv 2 2) (@finSumFinEquiv 2 2)
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 B.1), by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, B.2, mul_one]⟩
  map_one' := Subtype.ext <| by
    change (Matrix.reindexAlgEquiv R R (@finSumFinEquiv 2 2))
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' A B := Subtype.ext <| by
    let ρ := Matrix.reindexAlgEquiv R R (@finSumFinEquiv 2 2)
    change ρ (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 (A.1 * B.1)) =
      ρ (Matrix.fromBlocks 1 0 0 A.1) * ρ (Matrix.fromBlocks 1 0 0 B.1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp

private def blockUpper4 {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix.SpecialLinearGroup (Fin 4) R :=
  ⟨Matrix.reindex (@finSumFinEquiv 2 2) (@finSumFinEquiv 2 2)
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) X 0 (1 : Matrix (Fin 2) (Fin 2) R)), by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]⟩

private def blockLower4 {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix.SpecialLinearGroup (Fin 4) R :=
  ⟨Matrix.reindex (@finSumFinEquiv 2 2) (@finSumFinEquiv 2 2)
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 Y (1 : Matrix (Fin 2) (Fin 2) R)), by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]⟩

private theorem mat2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem mat2_eq_sum_single {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    X = Matrix.single 0 0 (X 0 0) + Matrix.single 0 1 (X 0 1) +
      Matrix.single 1 0 (X 1 0) + Matrix.single 1 1 (X 1 1) :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem blockUpper4_add {R : Type*} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R) :
    blockUpper4 (X + Y) = blockUpper4 X * blockUpper4 Y := Subtype.ext <| by
  let ρ := Matrix.reindexAlgEquiv R R (@finSumFinEquiv 2 2)
  let I2 : Matrix (Fin 2) (Fin 2) R := 1
  change ρ (Matrix.fromBlocks I2 (X + Y) 0 I2) =
    ρ (Matrix.fromBlocks I2 X 0 I2) * ρ (Matrix.fromBlocks I2 Y 0 I2)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp [I2, add_comm]

private theorem blockLower4_add {R : Type*} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R) :
    blockLower4 (X + Y) = blockLower4 X * blockLower4 Y := Subtype.ext <| by
  let ρ := Matrix.reindexAlgEquiv R R (@finSumFinEquiv 2 2)
  let I2 : Matrix (Fin 2) (Fin 2) R := 1
  change ρ (Matrix.fromBlocks I2 0 (X + Y) I2) =
    ρ (Matrix.fromBlocks I2 0 X I2) * ρ (Matrix.fromBlocks I2 0 Y I2)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp [I2, add_comm]

private theorem blockUpper4_mem_elem {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    blockUpper4 X ∈ elemSubgroup 4 R := by
  let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := @finSumFinEquiv 2 2
  let E := elemSubgroup 4 R
  have hsingle : ∀ (a b : Fin 2) (r : R), blockUpper4 (Matrix.single a b r) ∈ E := fun a b r ↦ by
    let i : Fin 4 := e4 (Sum.inl a)
    let j : Fin 4 := e4 (Sum.inr b)
    have hij : i ≠ j := fun h ↦ Sum.inl_ne_inr (e4.injective h)
    suffices hEq : blockUpper4 (Matrix.single a b r) = elemTransvec hij r by
      rw [hEq]
      exact elemTransvec_mem hij r
    apply Subtype.ext
    change (blockUpper4 (Matrix.single a b r)).1 = (elemTransvec hij r).1
    rw [elemTransvec_val]
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    change (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) (Matrix.single a b r) 0
      (1 : Matrix (Fin 2) (Fin 2) R)) (e4.symm u) (e4.symm v) = _
    dsimp only [i, j]
    rcases e4.surjective u with ⟨ua | ua, rfl⟩
    · rcases e4.surjective v with ⟨vb | vb, rfl⟩
      · simp [e4.injective.eq_iff, Matrix.one_apply]
      · simp [e4.injective.eq_iff, Matrix.single_apply]
    · rcases e4.surjective v with ⟨vb | vb, rfl⟩
      · simp [e4.injective.eq_iff]
      · simp [e4.injective.eq_iff, Matrix.one_apply]
  rw [mat2_eq_sum_single X, blockUpper4_add, blockUpper4_add, blockUpper4_add]
  exact E.mul_mem (E.mul_mem (E.mul_mem (hsingle 0 0 _) (hsingle 0 1 _)) (hsingle 1 0 _))
    (hsingle 1 1 _)

private theorem blockLower4_mem_elem {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) :
    blockLower4 Y ∈ elemSubgroup 4 R := by
  let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := @finSumFinEquiv 2 2
  let E := elemSubgroup 4 R
  have hsingle : ∀ (a b : Fin 2) (r : R), blockLower4 (Matrix.single a b r) ∈ E := fun a b r ↦ by
    let i : Fin 4 := e4 (Sum.inr a)
    let j : Fin 4 := e4 (Sum.inl b)
    have hij : i ≠ j := fun h ↦ Sum.inr_ne_inl (e4.injective h)
    suffices hEq : blockLower4 (Matrix.single a b r) = elemTransvec hij r by
      rw [hEq]
      exact elemTransvec_mem hij r
    apply Subtype.ext
    change (blockLower4 (Matrix.single a b r)).1 = (elemTransvec hij r).1
    rw [elemTransvec_val]
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    change (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 (Matrix.single a b r)
      (1 : Matrix (Fin 2) (Fin 2) R)) (e4.symm u) (e4.symm v) = _
    dsimp only [i, j]
    rcases e4.surjective u with ⟨ua | ua, rfl⟩
    · rcases e4.surjective v with ⟨vb | vb, rfl⟩
      · simp [e4.injective.eq_iff, Matrix.one_apply]
      · simp [e4.injective.eq_iff]
    · rcases e4.surjective v with ⟨vb | vb, rfl⟩
      · simp [e4.injective.eq_iff, Matrix.single_apply]
      · simp [e4.injective.eq_iff, Matrix.one_apply]
  rw [mat2_eq_sum_single Y, blockLower4_add, blockLower4_add, blockLower4_add]
  exact E.mul_mem (E.mul_mem (E.mul_mem (hsingle 0 0 _) (hsingle 0 1 _)) (hsingle 1 0 _))
    (hsingle 1 1 _)

private theorem slPairEmbed4_eq_reindex {R : Type*} [CommRing R]
    (B : Matrix.SpecialLinearGroup (Fin 2) R) :
    (slPairEmbed (by norm_num : 2 ≤ 4) R B).1 =
      (Matrix.reindexAlgEquiv R R (@finSumFinEquiv 2 2))
        (Matrix.fromBlocks B.1 0 0 (1 : Matrix (Fin 2) (Fin 2) R)) := by
  have he : finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by norm_num : 2 ≤ 4))) =
      @finSumFinEquiv 2 2 := Equiv.ext fun _ ↦ rfl
  exact congrArg (fun e ↦ Matrix.reindex e e
    (Matrix.fromBlocks B.1 0 0 (1 : Matrix (Fin 2) (Fin 2) R))) he

private theorem fromBlocks_weyl {R : Type*} [CommRing R] (M C : Matrix (Fin 2) (Fin 2) R)
    (hMC : M * C = 1) (hCM : C * M = 1) :
    Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) M 0 1 *
      Matrix.fromBlocks 1 0 (-C) 1 * Matrix.fromBlocks 1 M 0 1 =
      Matrix.fromBlocks 0 M (-C) 0 := by
  have b11 : (1 : Matrix (Fin 2) (Fin 2) R) * 1 + M * (-C) = 0 := by
    rw [one_mul, mul_neg, hMC, add_neg_cancel]
  have h1 : Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) M 0 1 *
      Matrix.fromBlocks 1 0 (-C) 1 = Matrix.fromBlocks 0 M (-C) 1 := by
    rw [Matrix.fromBlocks_multiply, b11]
    simp
  have b22 : -C * M + (1 : Matrix (Fin 2) (Fin 2) R) * 1 = 0 := by
    rw [neg_mul, hCM, one_mul, neg_add_cancel]
  rw [h1, Matrix.fromBlocks_multiply, b22]
  simp

private theorem fromBlocks_whitehead {R : Type*} [CommRing R] (M C : Matrix (Fin 2) (Fin 2) R)
    (hMC : M * C = 1) (hCM : C * M = 1) :
    Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 2) (Fin 2) R) * Matrix.fromBlocks 1 0 0 C =
      (Matrix.fromBlocks 1 M 0 1 * Matrix.fromBlocks 1 0 (-C) 1 * Matrix.fromBlocks 1 M 0 1) *
        (Matrix.fromBlocks 1 (-1) 0 1 * Matrix.fromBlocks 1 0 1 1 *
          Matrix.fromBlocks 1 (-1) 0 1) := by
  have hw1 := fromBlocks_weyl M C hMC hCM
  have hw2 := fromBlocks_weyl (-1 : Matrix (Fin 2) (Fin 2) R) (-1) (by simp) (by simp)
  rw [neg_neg] at hw2
  rw [hw1, hw2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

private theorem whitehead_shift4 {R : Type*} [CommRing R]
    (B : Matrix.SpecialLinearGroup (Fin 2) R) :
    slPairEmbed (by norm_num : 2 ≤ 4) R B * (slLowerEmbed4 R B)⁻¹ ∈ elemSubgroup 4 R := by
  let E := elemSubgroup 4 R
  let I2 : Matrix (Fin 2) (Fin 2) R := 1
  let wB := blockUpper4 B.1 * blockLower4 (-(B⁻¹).1) * blockUpper4 B.1
  let wI := blockUpper4 (-I2) * blockLower4 I2 * blockUpper4 (-I2)
  have hwB : wB ∈ E := E.mul_mem (E.mul_mem (blockUpper4_mem_elem _) (blockLower4_mem_elem _))
    (blockUpper4_mem_elem _)
  have hwI : wI ∈ E := E.mul_mem (E.mul_mem (blockUpper4_mem_elem _) (blockLower4_mem_elem _))
    (blockUpper4_mem_elem _)
  suffices hEq : slPairEmbed (by norm_num : 2 ≤ 4) R B * (slLowerEmbed4 R B)⁻¹ = wB * wI by
    rw [hEq]
    exact E.mul_mem hwB hwI
  rw [← map_inv (slLowerEmbed4 R) B]
  apply Subtype.ext
  change (slPairEmbed (by norm_num : 2 ≤ 4) R B).1 * (slLowerEmbed4 R B⁻¹).1 =
    ((blockUpper4 B.1).1 * (blockLower4 (-(B⁻¹).1)).1 * (blockUpper4 B.1).1) *
      ((blockUpper4 (-I2)).1 * (blockLower4 I2).1 * (blockUpper4 (-I2)).1)
  rw [slPairEmbed4_eq_reindex B]
  let ρ := Matrix.reindexAlgEquiv R R (@finSumFinEquiv 2 2)
  change ρ (Matrix.fromBlocks B.1 0 0 1) * ρ (Matrix.fromBlocks 1 0 0 (B⁻¹).1) =
    (ρ (Matrix.fromBlocks 1 B.1 0 1) * ρ (Matrix.fromBlocks 1 0 (-(B⁻¹).1) 1) *
      ρ (Matrix.fromBlocks 1 B.1 0 1)) *
    (ρ (Matrix.fromBlocks 1 (-1) 0 1) * ρ (Matrix.fromBlocks 1 0 1 1) *
      ρ (Matrix.fromBlocks 1 (-1) 0 1))
  simp only [← map_mul]
  exact congrArg ρ (fromBlocks_whitehead B.1 (B⁻¹).1
    (congrArg Subtype.val (mul_inv_cancel B)) (congrArg Subtype.val (inv_mul_cancel B)))

private theorem pair_comm_lower4 {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    slPairEmbed (by norm_num : 2 ≤ 4) R A * slLowerEmbed4 R B =
      slLowerEmbed4 R B * slPairEmbed (by norm_num : 2 ≤ 4) R A := Subtype.ext <| by
  change (slPairEmbed (by norm_num : 2 ≤ 4) R A).1 * (slLowerEmbed4 R B).1 =
    (slLowerEmbed4 R B).1 * (slPairEmbed (by norm_num : 2 ≤ 4) R A).1
  rw [slPairEmbed4_eq_reindex A]
  let ρ := Matrix.reindexAlgEquiv R R (@finSumFinEquiv 2 2)
  change ρ (Matrix.fromBlocks A.1 0 0 1) * ρ (Matrix.fromBlocks 1 0 0 B.1) =
    ρ (Matrix.fromBlocks 1 0 0 B.1) * ρ (Matrix.fromBlocks A.1 0 0 1)
  simp only [← map_mul, Matrix.fromBlocks_multiply]
  simp

private theorem mem_elem_iff_mk {N : ℕ} {R : Type*} [CommRing R] [(elemSubgroup N R).Normal]
    (z : Matrix.SpecialLinearGroup (Fin N) R) :
    z ∈ elemSubgroup N R ↔ QuotientGroup.mk' (elemSubgroup N R) z = 1 :=
  (QuotientGroup.eq_one_iff z).symm

private theorem quot_elem_eq {N : ℕ} {R : Type*} [CommRing R] [(elemSubgroup N R).Normal]
    {x y : Matrix.SpecialLinearGroup (Fin N) R} (h : x * y⁻¹ ∈ elemSubgroup N R) :
    QuotientGroup.mk' (elemSubgroup N R) x = QuotientGroup.mk' (elemSubgroup N R) y := by
  have h1 : QuotientGroup.mk' (elemSubgroup N R) (x * y⁻¹) = 1 := (mem_elem_iff_mk _).mp h
  rwa [map_mul, map_inv, mul_inv_eq_one] at h1

/-- Under `HasBassStab R` and `4 ≤ N`, `elemSubgroup N R` is normal in `SL_N(R)` and contains
all commutators `⁅x, y⁆` (`\label{thm:bms-wm-whitehead}`). -/
theorem elemSubgroup_normal_and_comm (R : Type*) [CommRing R] (hBass : HasBassStab R)
    {N : ℕ} (hN : 4 ≤ N) :
    (elemSubgroup N R).Normal ∧
      ∀ x y : Matrix.SpecialLinearGroup (Fin N) R, ⁅x, y⁆ ∈ elemSubgroup N R := by
  let E := elemSubgroup N R
  have hNorm : E.Normal := ⟨fun n hn g ↦ by
    obtain ⟨A, hA⟩ := exists_slPairEmbed_coset R hBass (by omega : 3 ≤ N) g
    let A₀ := slPairEmbed (by omega : 2 ≤ N) R A
    let u := g * A₀⁻¹
    rw [show g * n * g⁻¹ = u * (A₀ * n * A₀⁻¹) * u⁻¹ by
      dsimp only [u]
      group]
    exact E.mul_mem (E.mul_mem hA (slPairEmbed_conj_mem_elem R (by omega : 3 ≤ N) A hn))
      (E.inv_mem hA)⟩
  refine ⟨hNorm, fun x y ↦ ?_⟩
  let _ : (elemSubgroup N R).Normal := hNorm
  rw [mem_elem_iff_mk, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  obtain ⟨A, hAx⟩ := exists_slPairEmbed_coset R hBass (by omega : 3 ≤ N) x
  obtain ⟨B, hBy⟩ := exists_slPairEmbed_coset R hBass (by omega : 3 ≤ N) y
  let eb01 := slPairEmbed (by omega : 2 ≤ N) R
  let ι4 := slBlockEmbed hN R
  let eb23_B := ι4 (slLowerEmbed4 R B)
  have heb01_A : eb01 A = ι4 (slPairEmbed (by norm_num : 2 ≤ 4) R A) :=
    (slBlockEmbed_comp_pair (by norm_num : 2 ≤ 4) hN R A).symm
  have heb01_B : eb01 B = ι4 (slPairEmbed (by norm_num : 2 ≤ 4) R B) :=
    (slBlockEmbed_comp_pair (by norm_num : 2 ≤ 4) hN R B).symm
  have hshift_N : eb01 B * eb23_B⁻¹ ∈ elemSubgroup N R := by
    rw [heb01_B]
    change ι4 (slPairEmbed (by norm_num : 2 ≤ 4) R B) * (ι4 (slLowerEmbed4 R B))⁻¹ ∈ _
    rw [← map_inv, ← map_mul]
    exact slBlockEmbed_mem_elem hN (whitehead_shift4 B)
  have hcomm_N : eb01 A * eb23_B = eb23_B * eb01 A := by
    rw [heb01_A]
    change ι4 (slPairEmbed (by norm_num : 2 ≤ 4) R A) * ι4 (slLowerEmbed4 R B) =
      ι4 (slLowerEmbed4 R B) * ι4 (slPairEmbed (by norm_num : 2 ≤ 4) R A)
    rw [← map_mul, ← map_mul, pair_comm_lower4]
  rw [quot_elem_eq hAx, quot_elem_eq hBy, quot_elem_eq hshift_N, ← map_mul, hcomm_N, map_mul]

private theorem mat2_of_eq {R : Type*} {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : R}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) :
    Matrix.of ![![a₁₁, a₁₂], ![a₂₁, a₂₂]] = Matrix.of ![![b₁₁, b₁₂], ![b₂₁, b₂₂]] := by
  subst h₁₁ h₁₂ h₂₁ h₂₂
  rfl

private theorem mat2_eta {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] :=
  mat2_ext rfl rfl rfl rfl

private theorem mat2_mul {R : Type*} [CommRing R] (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : R) :
    Matrix.of ![![a₁₁, a₁₂], ![a₂₁, a₂₂]] * Matrix.of ![![b₁₁, b₁₂], ![b₂₁, b₂₂]] =
      Matrix.of ![![a₁₁ * b₁₁ + a₁₂ * b₂₁, a₁₁ * b₁₂ + a₁₂ * b₂₂],
        ![a₂₁ * b₁₁ + a₂₂ * b₂₁, a₂₁ * b₁₂ + a₂₂ * b₂₂]] :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem elemTransvec2_01 {R : Type*} [CommRing R] (h01 : (0 : Fin 2) ≠ 1) (r : R) :
    (elemTransvec h01 r).1 = Matrix.of ![![1, r], ![0, 1]] := by
  rw [elemTransvec_val]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem elemTransvec2_10 {R : Type*} [CommRing R] (h10 : (1 : Fin 2) ≠ 0) (r : R) :
    (elemTransvec h10 r).1 = Matrix.of ![![1, 0], ![r, 1]] := by
  rw [elemTransvec_val]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem mat3_ext {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22

private theorem mat3_of_eq {R : Type*}
    {a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : R}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₁₃ : a₁₃ = b₁₃)
    (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) (h₂₃ : a₂₃ = b₂₃)
    (h₃₁ : a₃₁ = b₃₁) (h₃₂ : a₃₂ = b₃₂) (h₃₃ : a₃₃ = b₃₃) :
    Matrix.of ![![a₁₁, a₁₂, a₁₃], ![a₂₁, a₂₂, a₂₃], ![a₃₁, a₃₂, a₃₃]] =
      Matrix.of ![![b₁₁, b₁₂, b₁₃], ![b₂₁, b₂₂, b₂₃], ![b₃₁, b₃₂, b₃₃]] := by
  subst h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃ h₃₁ h₃₂ h₃₃
  rfl

private theorem mat3_mul {R : Type*} [CommRing R]
    (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : R) :
    Matrix.of ![![a₁₁, a₁₂, a₁₃], ![a₂₁, a₂₂, a₂₃], ![a₃₁, a₃₂, a₃₃]] *
      Matrix.of ![![b₁₁, b₁₂, b₁₃], ![b₂₁, b₂₂, b₂₃], ![b₃₁, b₃₂, b₃₃]] =
    Matrix.of ![![a₁₁ * b₁₁ + a₁₂ * b₂₁ + a₁₃ * b₃₁,
        a₁₁ * b₁₂ + a₁₂ * b₂₂ + a₁₃ * b₃₂, a₁₁ * b₁₃ + a₁₂ * b₂₃ + a₁₃ * b₃₃],
      ![a₂₁ * b₁₁ + a₂₂ * b₂₁ + a₂₃ * b₃₁,
        a₂₁ * b₁₂ + a₂₂ * b₂₂ + a₂₃ * b₃₂, a₂₁ * b₁₃ + a₂₂ * b₂₃ + a₂₃ * b₃₃],
      ![a₃₁ * b₁₁ + a₃₂ * b₂₁ + a₃₃ * b₃₁,
        a₃₁ * b₁₂ + a₃₂ * b₂₂ + a₃₃ * b₃₂, a₃₁ * b₁₃ + a₃₂ * b₂₃ + a₃₃ * b₃₃]] :=
  mat3_ext (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])
    (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])
    (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])

private theorem elemTransvec3_02 {R : Type*} [CommRing R] (h02 : (0 : Fin 3) ≠ 2) (r : R) :
    (elemTransvec h02 r).1 = Matrix.of ![![1, 0, r], ![0, 1, 0], ![0, 0, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private theorem elemTransvec3_20 {R : Type*} [CommRing R] (h20 : (2 : Fin 3) ≠ 0) (r : R) :
    (elemTransvec h20 r).1 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![r, 0, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private theorem elemTransvec3_12 {R : Type*} [CommRing R] (h12 : (1 : Fin 3) ≠ 2) (r : R) :
    (elemTransvec h12 r).1 = Matrix.of ![![1, 0, 0], ![0, 1, r], ![0, 0, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private theorem elemTransvec3_21 {R : Type*} [CommRing R] (h21 : (2 : Fin 3) ≠ 1) (r : R) :
    (elemTransvec h21 r).1 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, r, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private def weyl3 {R : Type*} [CommRing R] {i j : Fin 3} (hij : i ≠ j) (u : R) :
    Matrix.SpecialLinearGroup (Fin 3) R :=
  elemTransvec hij u * elemTransvec hij.symm (-u) * elemTransvec hij u

private theorem weyl3_mem {R : Type*} [CommRing R] {i j : Fin 3} (hij : i ≠ j) (u : R) :
    weyl3 hij u ∈ elemSubgroup 3 R :=
  (elemSubgroup 3 R).mul_mem
    ((elemSubgroup 3 R).mul_mem (elemTransvec_mem hij u) (elemTransvec_mem hij.symm (-u)))
    (elemTransvec_mem hij u)

private theorem weyl3_12_val {R : Type*} [CommRing R] (h12 : (1 : Fin 3) ≠ 2) (u : R)
    (hu : u * u = 1) : (weyl3 h12 u).1 = Matrix.of ![![1, 0, 0], ![0, 0, u], ![0, -u, 0]] := by
  change (elemTransvec h12 u).1 * (elemTransvec h12.symm (-u)).1 * (elemTransvec h12 u).1 = _
  rw [elemTransvec3_12, elemTransvec3_21, mat3_mul, mat3_mul]
  exact mat3_of_eq (by ring) (by ring) (by ring) (by ring)
    ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm))
    ((by ring : _ = u - u * (u * u - 1)).trans (by rw [hu, sub_self, mul_zero, sub_zero]))
    (by ring) (by ring) ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm))

private theorem weyl3_02_val {R : Type*} [CommRing R] (h02 : (0 : Fin 3) ≠ 2) (u : R)
    (hu : u * u = 1) : (weyl3 h02 u).1 = Matrix.of ![![0, 0, u], ![0, 1, 0], ![-u, 0, 0]] := by
  change (elemTransvec h02 u).1 * (elemTransvec h02.symm (-u)).1 * (elemTransvec h02 u).1 = _
  rw [elemTransvec3_02, elemTransvec3_20, mat3_mul, mat3_mul]
  exact mat3_of_eq ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm)) (by ring)
    ((by ring : _ = u - u * (u * u - 1)).trans (by rw [hu, sub_self, mul_zero, sub_zero]))
    (by ring) (by ring) (by ring) (by ring) (by ring)
    ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm))

private theorem eb3_val {R : Type*} [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (slPairEmbed (by norm_num : 2 ≤ 3) R A).1 =
      Matrix.of ![![A.1 0 0, A.1 0 1, 0], ![A.1 1 0, A.1 1 1, 0], ![0, 0, 1]] := by
  rw [slPairEmbed_eq_block]
  exact mat3_ext (by simp [slBlockEmbed_apply]) (by simp [slBlockEmbed_apply])
    (by simp [slBlockEmbed_apply]) (by simp [slBlockEmbed_apply]) (by simp [slBlockEmbed_apply])
    (by simp [slBlockEmbed_apply]) (by simp [slBlockEmbed_apply]) (by simp [slBlockEmbed_apply])
    (by simp [slBlockEmbed_apply])

private theorem sl2_same_top_row_mem_elem {R : Type*} [CommRing R]
    (A A' : Matrix.SpecialLinearGroup (Fin 2) R)
    (h00 : A'.1 0 0 = A.1 0 0) (h01 : A'.1 0 1 = A.1 0 1) (hA : A ∈ elemSubgroup 2 R) :
    A' ∈ elemSubgroup 2 R := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
    (Matrix.det_fin_two A.1).symm.trans A.2
  have hdet' : A.1 0 0 * A'.1 1 1 - A.1 0 1 * A'.1 1 0 = 1 := by
    rw [← h00, ← h01, ← Matrix.det_fin_two]
    exact A'.2
  have h10 : (1 : Fin 2) ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let r := A'.1 1 0 * A.1 1 1 - A'.1 1 1 * A.1 1 0
  suffices hEq : A' = elemTransvec h10 r * A by
    rw [hEq]
    exact (elemSubgroup 2 R).mul_mem (elemTransvec_mem h10 r) hA
  apply Subtype.ext
  change A'.1 = (elemTransvec h10 r).1 * A.1
  rw [mat2_eta A'.1, elemTransvec2_10 h10 r, mat2_eta A.1, mat2_mul]
  refine mat2_of_eq ((by ring : _ = A.1 0 0).trans h00.symm).symm
    ((by ring : _ = A.1 0 1).trans h01.symm).symm ?_ ?_
  · dsimp only [r]
    calc A'.1 1 0 = A'.1 1 0 * 1 - A.1 1 0 * (1 - 1) := by ring
      _ = A'.1 1 0 * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) -
            A.1 1 0 * (A.1 0 0 * A'.1 1 1 - A.1 0 1 * A'.1 1 0 - 1) := by rw [hdet, hdet']
      _ = (A'.1 1 0 * A.1 1 1 - A'.1 1 1 * A.1 1 0) * A.1 0 0 + 1 * A.1 1 0 := by ring
  · dsimp only [r]
    calc A'.1 1 1 = A.1 1 1 * (1 - 1) + A'.1 1 1 * 1 := by ring
      _ = A.1 1 1 * (1 - (A.1 0 0 * A'.1 1 1 - A.1 0 1 * A'.1 1 0)) +
            A'.1 1 1 * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) := by rw [hdet', hdet]
      _ = (A'.1 1 0 * A.1 1 1 - A'.1 1 1 * A.1 1 0) * A.1 0 1 + 1 * A.1 1 1 := by ring

private theorem sl2_zero_left_mem_elem {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) (ha : A.1 0 0 = 0) :
    A ∈ elemSubgroup 2 R := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
    (Matrix.det_fin_two A.1).symm.trans A.2
  rw [ha, zero_mul, zero_sub] at hdet
  have hbc : A.1 0 1 * A.1 1 0 = -1 :=
    (by ring : A.1 0 1 * A.1 1 0 = -(-(A.1 0 1 * A.1 1 0))).trans (by rw [hdet])
  have h01 : (0 : Fin 2) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let E := elemSubgroup 2 R
  let W := elemTransvec h01 (A.1 0 1) * elemTransvec h01.symm (A.1 1 0) * elemTransvec h01 (A.1 0 1)
  have hW_mem : W ∈ E := E.mul_mem
    (E.mul_mem (elemTransvec_mem h01 _) (elemTransvec_mem h01.symm _)) (elemTransvec_mem h01 _)
  have hW_val : W.1 = Matrix.of ![![0, A.1 0 1], ![A.1 1 0, 0]] := by
    change (elemTransvec h01 (A.1 0 1)).1 * (elemTransvec h01.symm (A.1 1 0)).1 *
      (elemTransvec h01 (A.1 0 1)).1 = _
    rw [elemTransvec2_01, elemTransvec2_10, mat2_mul, mat2_mul]
    have hbc1 : 1 + A.1 0 1 * A.1 1 0 = 0 := by rw [hbc, add_neg_cancel]
    refine mat2_of_eq ((by ring : _ = 1 + A.1 0 1 * A.1 1 0).trans hbc1) ?_ (by ring)
      ((by ring : _ = 1 + A.1 0 1 * A.1 1 0).trans hbc1)
    calc (1 * 1 + A.1 0 1 * A.1 1 0) * A.1 0 1 + (1 * 0 + A.1 0 1 * 1) * 1
        = (1 + A.1 0 1 * A.1 1 0) * A.1 0 1 + A.1 0 1 := by ring
      _ = 0 * A.1 0 1 + A.1 0 1 := by rw [hbc1]
      _ = A.1 0 1 := by ring
  exact sl2_same_top_row_mem_elem W A
    (ha.trans (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 0) hW_val).symm)
    (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 1) hW_val).symm hW_mem

private theorem sl2_cong_one_mem_elem {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) {q : R} (hb : A.1 0 1 = 1 + A.1 0 0 * q) :
    A ∈ elemSubgroup 2 R := by
  have h01 : (0 : Fin 2) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let E := elemSubgroup 2 R
  let B := A * elemTransvec h01 (-q)
  let M := elemTransvec h01 (-A.1 0 0) *
    (elemTransvec h01 1 * elemTransvec h01.symm (-1) * elemTransvec h01 1)
  have hM_mem : M ∈ E := E.mul_mem (elemTransvec_mem h01 _)
    (E.mul_mem (E.mul_mem (elemTransvec_mem h01 _) (elemTransvec_mem h01.symm _))
      (elemTransvec_mem h01 _))
  have hM_val : M.1 = Matrix.of ![![A.1 0 0, 1], ![-1, 0]] := by
    change (elemTransvec h01 (-A.1 0 0)).1 *
      ((elemTransvec h01 1).1 * (elemTransvec h01.symm (-1)).1 * (elemTransvec h01 1).1) = _
    rw [elemTransvec2_01 h01 (-A.1 0 0), elemTransvec2_01 h01 1, elemTransvec2_10 h01.symm (-1),
      mat2_mul, mat2_mul, mat2_mul]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)
  have hB_top : B.1 = Matrix.of ![![A.1 0 0, 1],
      ![A.1 1 0 * 1 + A.1 1 1 * 0, A.1 1 0 * (-q) + A.1 1 1 * 1]] := by
    refine (congrArg₂ (· * ·) (mat2_eta A.1) (elemTransvec2_01 h01 (-q))).trans ?_
    rw [mat2_mul]
    exact mat2_of_eq (by ring) ((by ring : _ = A.1 0 1 - A.1 0 0 * q).trans
      (by rw [hb, add_sub_cancel_right])) rfl rfl
  have hB_mem : B ∈ E := sl2_same_top_row_mem_elem M B
    ((congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 0) hB_top).trans
      (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 0) hM_val).symm)
    ((congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 1) hB_top).trans
      (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 1) hM_val).symm) hM_mem
  rw [show A = B * (elemTransvec h01 (-q))⁻¹ by
    dsimp only [B]
    group]
  exact E.mul_mem hB_mem (E.inv_mem (elemTransvec_mem h01 _))

/-- **Mennicke's `3 × 3` Multiplicativity Identity**: under `HasBassStab R` and `4 ≤ N`, two
`SL_2(R)` matrices sharing top-left entry `a` multiply in their `(0, 1)` entry modulo
`elemSubgroup N R` (`\label{thm:bms-wm-mennicke-mul}`). -/
theorem mennicke_row_mul_mod_elem (R : Type*) [CommRing R] (hBass : HasBassStab R)
    {N : ℕ} (hN : 4 ≤ N) (A₁ A₂ : Matrix.SpecialLinearGroup (Fin 2) R)
    (ha : A₁.1 0 0 = A₂.1 0 0) :
    ∃ A₃ : Matrix.SpecialLinearGroup (Fin 2) R,
      A₃.1 0 0 = A₁.1 0 0 ∧ A₃.1 0 1 = A₁.1 0 1 * A₂.1 0 1 ∧
      (slPairEmbed (by omega : 2 ≤ N) R A₁ * slPairEmbed (by omega : 2 ≤ N) R A₂) *
        (slPairEmbed (by omega : 2 ≤ N) R A₃)⁻¹ ∈ elemSubgroup N R := by
  let a := A₁.1 0 0
  let b₁ := A₁.1 0 1
  let c₁ := A₁.1 1 0
  let d₁ := A₁.1 1 1
  let b₂ := A₂.1 0 1
  let c₂ := A₂.1 1 0
  let d₂ := A₂.1 1 1
  have hdet₁ : a * d₁ - b₁ * c₁ = 1 := (Matrix.det_fin_two A₁.1).symm.trans A₁.2
  have hdet₂ : a * d₂ - b₂ * c₂ = 1 := by
    dsimp only [a, b₂, c₂, d₂]
    rw [ha, ← Matrix.det_fin_two]
    exact A₂.2
  let A₃_mat : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of ![![a, b₁ * b₂], ![-c₁ * c₂, d₂ - c₂ * d₁ * b₂]]
  have hdet₃ : A₃_mat.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp only [A₃_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc a * (d₂ - c₂ * d₁ * b₂) - b₁ * b₂ * (-c₁ * c₂)
        = (a * d₂ - b₂ * c₂) - c₂ * b₂ * (a * d₁ - b₁ * c₁ - 1) := by ring
      _ = 1 - c₂ * b₂ * (1 - 1) := by rw [hdet₂, hdet₁]
      _ = 1 := by ring
  let A₃ : Matrix.SpecialLinearGroup (Fin 2) R := ⟨A₃_mat, hdet₃⟩
  refine ⟨A₃, rfl, rfl, ?_⟩
  let _ : (elemSubgroup N R).Normal := (elemSubgroup_normal_and_comm R hBass hN).1
  let π := QuotientGroup.mk' (elemSubgroup N R)
  rw [mem_elem_iff_mk, map_mul, map_inv, mul_inv_eq_one]
  let ι3 := slBlockEmbed (by omega : 3 ≤ N) R
  let eb3 := slPairEmbed (by norm_num : 2 ≤ 3) R
  let φ := π.comp ι3
  have hφ_elem : ∀ u : Matrix.SpecialLinearGroup (Fin 3) R, u ∈ elemSubgroup 3 R → φ u = 1 :=
    fun u hu ↦ (mem_elem_iff_mk (ι3 u)).mp (slBlockEmbed_mem_elem (by omega : 3 ≤ N) hu)
  have hcomp : ∀ B : Matrix.SpecialLinearGroup (Fin 2) R,
      π (slPairEmbed (by omega : 2 ≤ N) R B) = φ (eb3 B) := fun B ↦ by
    change π (slPairEmbed (by omega : 2 ≤ N) R B) = π (ι3 (eb3 B))
    rw [slBlockEmbed_comp_pair (by norm_num : 2 ≤ 3) (by omega : 3 ≤ N) R B]
  rw [map_mul, hcomp A₁, hcomp A₂, hcomp A₃]
  have h02 : (0 : Fin 3) ≠ 2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have h12 : (1 : Fin 3) ≠ 2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let P₂ := weyl3 h12 1 * weyl3 h02 (-1) * eb3 A₂ * weyl3 h02 1
  have hφP₂ : φ P₂ = φ (eb3 A₂) := by
    dsimp only [P₂]
    rw [map_mul, map_mul, map_mul, hφ_elem _ (weyl3_mem h12 1), hφ_elem _ (weyl3_mem h02 (-1)),
      hφ_elem _ (weyl3_mem h02 1), one_mul, one_mul, mul_one]
  let M₃ := elemTransvec h12.symm c₂ * (eb3 A₁ * P₂ * elemTransvec h02 (-b₁)) *
    elemTransvec h02.symm (-c₁) * elemTransvec h12.symm (-(d₁ * b₂))
  have hA₃_eq : weyl3 h12 (-1) * M₃ = eb3 A₃ := by
    apply Subtype.ext
    have hP₂_val : P₂.1 = Matrix.of ![![1, 0, 0], ![0, b₂, a], ![0, -d₂, -c₂]] := by
      change (weyl3 h12 1).1 * (weyl3 h02 (-1)).1 * (eb3 A₂).1 * (weyl3 h02 1).1 = _
      rw [weyl3_12_val h12 1 (mul_one 1), weyl3_02_val h02 (-1) (by ring), eb3_val A₂, ← ha,
        weyl3_02_val h02 1 (mul_one 1), mat3_mul, mat3_mul, mat3_mul]
      dsimp only [a, b₂, c₂, d₂]
      exact mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) (by ring) (by ring)
    have hM₁_val : (eb3 A₁ * P₂ * elemTransvec h02 (-b₁)).1 =
        Matrix.of ![![a, b₁ * b₂, 0], ![c₁, d₁ * b₂, 1], ![0, -d₂, -c₂]] := by
      change (eb3 A₁).1 * P₂.1 * (elemTransvec h02 (-b₁)).1 = _
      rw [eb3_val A₁, hP₂_val, elemTransvec3_02, mat3_mul, mat3_mul]
      dsimp only [a, b₁, c₁, d₁]
      refine mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) ?_
        (by ring) (by ring) (by ring)
      exact (by ring : _ = A₁.1 0 0 * A₁.1 1 1 - A₁.1 0 1 * A₁.1 1 0).trans hdet₁
    change (weyl3 h12 (-1)).1 * ((elemTransvec h12.symm c₂).1 *
      (eb3 A₁ * P₂ * elemTransvec h02 (-b₁)).1 *
      (elemTransvec h02.symm (-c₁)).1 * (elemTransvec h12.symm (-(d₁ * b₂))).1) = (eb3 A₃).1
    rw [weyl3_12_val h12 (-1) (by ring), elemTransvec3_21 h12.symm c₂, hM₁_val,
      elemTransvec3_20 h02.symm (-c₁), elemTransvec3_21 h12.symm (-(d₁ * b₂)), eb3_val A₃,
      mat3_mul, mat3_mul, mat3_mul, mat3_mul]
    dsimp only [A₃, A₃_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  rw [← hA₃_eq, ← hφP₂]
  dsimp only [M₃]
  simp only [map_mul, hφ_elem _ (weyl3_mem h12 (-1)),
    hφ_elem _ (elemTransvec_mem h12.symm c₂), hφ_elem _ (elemTransvec_mem h02 (-b₁)),
    hφ_elem _ (elemTransvec_mem h02.symm (-c₁)),
    hφ_elem _ (elemTransvec_mem h12.symm (-(d₁ * b₂))), one_mul, mul_one]

private theorem mennicke_pow_mod_elem {R : Type*} [CommRing R] (hBass : HasBassStab R)
    {N : ℕ} (hN : 4 ≤ N) (A : Matrix.SpecialLinearGroup (Fin 2) R) (n : ℕ) :
    ∃ An : Matrix.SpecialLinearGroup (Fin 2) R,
      An.1 0 0 = A.1 0 0 ∧ An.1 0 1 = (A.1 0 1) ^ (n + 1) ∧
      (slPairEmbed (by omega : 2 ≤ N) R A) ^ (n + 1) *
        (slPairEmbed (by omega : 2 ≤ N) R An)⁻¹ ∈ elemSubgroup N R := by
  induction n with
  | zero =>
    refine ⟨A, rfl, (pow_one _).symm, ?_⟩
    rw [pow_one, mul_inv_cancel]
    exact (elemSubgroup N R).one_mem
  | succ n ih =>
    obtain ⟨An, h00, h01, hmem⟩ := ih
    obtain ⟨An1, h1_00, h1_01, hmem1⟩ := mennicke_row_mul_mod_elem R hBass hN An A h00
    refine ⟨An1, h1_00.trans h00, by rw [h1_01, h01, ← pow_succ], ?_⟩
    let _ : (elemSubgroup N R).Normal := (elemSubgroup_normal_and_comm R hBass hN).1
    rw [mem_elem_iff_mk, map_mul, map_inv, mul_inv_eq_one, pow_succ, map_mul,
      quot_elem_eq hmem, ← map_mul, quot_elem_eq hmem1]


/-- **Whitehead Normality, `SL_2(R)` Coset Reduction, and Commutator Inclusion (`4 ≤ N`)**
(`\label{thm:bms-wm-normal}`). -/
theorem normal_pair_comm_of_hasBassStab (R : Type*) [CommRing R] (hBass : HasBassStab R)
    {N : ℕ} (hN : 4 ≤ N) :
    (elemSubgroup N R).Normal ∧
      (∀ g : Matrix.SpecialLinearGroup (Fin N) R,
        ∃ A : Matrix.SpecialLinearGroup (Fin 2) R,
          g * (slPairEmbed (by omega : 2 ≤ N) R A)⁻¹ ∈ elemSubgroup N R) ∧
      (∀ g h : Matrix.SpecialLinearGroup (Fin N) R, ⁅g, h⁆ ∈ elemSubgroup N R) := by
  obtain ⟨hNorm, hComm⟩ := elemSubgroup_normal_and_comm R hBass hN
  exact ⟨hNorm, exists_slPairEmbed_coset R hBass (by omega : 3 ≤ N), hComm⟩

/-- **Mennicke Power-Torsion of `SL_N(𝓞 F₀) ⧸ elemSubgroup N (𝓞 F₀)` (`4 ≤ N`)**
(`\label{thm:bms-wm-pow}`). -/
theorem exists_pow_mem_elem_numberField (F₀ : Type*) [Field F₀] [NumberField F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 4 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ elemSubgroup N (𝓞 F₀) := by
  let _ : (elemSubgroup N (𝓞 F₀)).Normal := (elemSubgroup_normal_and_comm (𝓞 F₀) hBass hN).1
  obtain ⟨A, hAg⟩ := exists_slPairEmbed_coset (𝓞 F₀) hBass (by omega : 3 ≤ N) g
  let eb01 := slPairEmbed (by omega : 2 ≤ N) (𝓞 F₀)
  have h2_to_N : ∀ B : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F₀),
      B ∈ elemSubgroup 2 (𝓞 F₀) → eb01 B ∈ elemSubgroup N (𝓞 F₀) := fun B hB ↦ by
    dsimp only [eb01]
    rw [slPairEmbed_eq_block]
    exact slBlockEmbed_mem_elem (by omega : 2 ≤ N) hB
  by_cases ha0 : A.1 0 0 = 0
  · refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, mem_elem_iff_mk, quot_elem_eq hAg, ← mem_elem_iff_mk]
    exact h2_to_N A (sl2_zero_left_mem_elem A ha0)
  · let a := A.1 0 0
    let b := A.1 0 1
    let c := A.1 1 0
    have hdet : a * A.1 1 1 - b * c = 1 := (Matrix.det_fin_two A.1).symm.trans A.2
    let I : Ideal (𝓞 F₀) := Ideal.span ({a} : Set (𝓞 F₀))
    have hI_ne : I ≠ ⊥ := fun hbot ↦ ha0 (Ideal.span_singleton_eq_bot.mp hbot)
    let Q := 𝓞 F₀ ⧸ I
    have _ : Finite Q := Ideal.finiteQuotientOfFreeOfNeBot I hI_ne
    have _ : Finite Qˣ :=
      Finite.of_injective (fun v : Qˣ ↦ (v.val, v.inv)) fun _ _ hv ↦
        Units.ext (congrArg Prod.fst hv)
    let mkQ : 𝓞 F₀ →+* Q := Ideal.Quotient.mk I
    have hmk_a : mkQ a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))
    have hbc_unit : mkQ b * (-mkQ c) = 1 := by
      have hmap := congrArg mkQ hdet
      rw [map_sub, map_mul, map_mul, map_one, hmk_a, zero_mul, zero_sub] at hmap
      exact (by ring : mkQ b * (-mkQ c) = -(mkQ b * mkQ c)).trans hmap
    let uQ : Qˣ := ⟨mkQ b, -mkQ c, hbc_unit, by rw [mul_comm, hbc_unit]⟩
    let m : ℕ := Nat.card Qˣ
    have hm_pos : 0 < m := Nat.card_pos
    have hu_pow : uQ ^ m = 1 := pow_card_eq_one'
    have hbm_mk : mkQ (b ^ m) = 1 := (map_pow mkQ b m).trans (congrArg Units.val hu_pow)
    have hsub_mem : b ^ m - 1 ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hbm_mk, map_one, sub_self])
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub_mem
    have hbm_eq : b ^ m = 1 + a * q := (by ring : b ^ m = 1 + (b ^ m - 1)).trans (by rw [hq])
    obtain ⟨Am, hAm00, hAm01, hAm_mem⟩ := mennicke_pow_mod_elem hBass hN A (m - 1)
    rw [Nat.sub_add_cancel hm_pos] at hAm01 hAm_mem
    have hAm_N : eb01 Am ∈ elemSubgroup N (𝓞 F₀) :=
      h2_to_N Am (sl2_cong_one_mem_elem Am (by rw [hAm01, hAm00, hbm_eq]))
    exact ⟨m, hm_pos, by
      rwa [mem_elem_iff_mk, map_pow, quot_elem_eq hAg, ← map_pow, quot_elem_eq hAm_mem,
        ← mem_elem_iff_mk]⟩

end PaperLib.Algebra.KTheory.BassMilnorSerre.WhiteheadMennicke

end
