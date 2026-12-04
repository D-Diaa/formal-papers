module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularPulling

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pulling Triangulations and Hilbert Bases for Mod-Four Lattices

Criteria and certified pulling triangulations for the mod-four sublattices `modFourLattice d p`
in `Fin (d + 1) → ℤ` on the nonnegative orthant when `4 ∤ (d + 1) + 2 * p`. Combining
determinant tracking under two-scaled row replacement, an explicit upper-triangular `ℤ`-basis
criterion, a parity-sum Hilbert-basis criterion invariant under coordinate pair swaps, and orbit
pulling along integer barycentric certificates yields regular unimodular Hilbert triangulations
in the small-dimensional instances `(n, p) = (4, 1)` and `(6, 0)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.IsHilbVert`: Hilbert-basis vertex predicate for `modFourLattice d p` in the
  nonnegative orthant.

## Main results

* `PaperLib.Matrix.isHilbVert_iff`: characterization of `PaperLib.Matrix.IsHilbVert`.
* `PaperLib.Matrix.det_updateRow_of_two_smul`: determinant tracking under two-scaled row
  replacement `2 • v = ∑ k, twoC k • B k`.
* `PaperLib.Matrix.span_int_eq_modFour_of_det_natAbs`: determinant-index `ℤ`-basis criterion for
  even-order mod-four lattices.
* `PaperLib.Matrix.isHilbVert_of_modFour`: parity-sum criterion for mod-four Hilbert vertices when
  `4 ∤ (d + 1) + 2 * p`.
* `PaperLib.Matrix.isHilbVert_swapAct`: invariance of `PaperLib.Matrix.IsHilbVert` under
  coordinate pair swaps.
* `PaperLib.Matrix.modFour_odd4_spec`: regular unimodular Hilbert triangulation of
  `nonnegOrthant 4` for `modFourLattice 3 1`.
* `PaperLib.Matrix.modFour_even6_spec`: regular unimodular Hilbert triangulation of
  `nonnegOrthant 6` for `modFourLattice 5 0`.

## References

* W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Springer Monographs in Mathematics,
  Springer, New York, 2009, `doi:10.1007/b105283`.
* P. Chervet, R. Grappe, and L.-H. Robert, *Box-total dual integrality, box-integrality, and
  equimodular matrices*, Math. Program. **188** (2020), no. 1, 319–349,
  `doi:10.1007/s10107-020-01514-0`.
* H. Ohsugi and T. Hibi, *A normal (0, 1)-polytope none of whose regular triangulations is
  unimodular*, Discrete Comput. Geom. **21** (1999), no. 2, 201–204, `doi:10.1007/pl00009415`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Determinant tracking and basis criterion -/

/-- Determinant tracking under two-scaled row replacement: if `∑ k, twoC k * B k j = 2 * v j`
for all `j`, then `2 * (_root_.Matrix.of (Function.update B i v)).det =
twoC i * (_root_.Matrix.of B).det`. -/
theorem det_updateRow_of_two_smul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B : n → n → R) (v twoC : n → R) (hcomb : ∀ j : n, ∑ k : n, twoC k * B k j = 2 * v j)
    (i : n) :
    2 * (_root_.Matrix.of (Function.update B i v)).det = twoC i * (_root_.Matrix.of B).det := by
  have hupd : ∀ w : n → R,
      _root_.Matrix.of (Function.update B i w) = (_root_.Matrix.of B).updateRow i w := fun w ↦ by
    ext a b; by_cases ha : a = i <;> simp [_root_.Matrix.updateRow_apply, ha]
  have hrow : (2 : R) • v = ∑ k : n, twoC k • (_root_.Matrix.of B) k := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, _root_.Matrix.of_apply, hcomb j]
  rw [hupd v, ← _root_.Matrix.det_updateRow_smul (_root_.Matrix.of B) i (2 : R) v, hrow,
    _root_.Matrix.det_updateRow_sum]
  exact smul_eq_mul _ _

/-- Determinant-index `ℤ`-basis criterion for even-order mod-four lattices: if `2 ∣ d + 1` and
rows `B : Fin (d + 1) → Fin (d + 1) → ℤ` lie in `modFourLattice d p` with
`|(_root_.Matrix.of B).det| = 2 ^ (d + 1)`, then their `ℤ`-span equals `modFourLattice d p`. -/
theorem span_int_eq_modFour_of_det_natAbs {d p : ℕ} (heven : 2 ∣ d + 1)
    {B : Fin (d + 1) → Fin (d + 1) → ℤ}
    (hmem : ∀ i, B i ∈ _root_.Matrix.modFourLattice d p)
    (hdet : (_root_.Matrix.of B).det.natAbs = 2 ^ (d + 1)) :
    (Submodule.span ℤ (Finset.univ.image B : Set (Fin (d + 1) → ℤ)) : Set (Fin (d + 1) → ℤ)) =
      (_root_.Matrix.modFourLattice d p : Set (Fin (d + 1) → ℤ)) := by
  classical
  have hd : 1 ≤ d := by obtain ⟨q, hq⟩ := heven; omega
  -- Construct explicit upper-triangular ℤ-basis E of modFourLattice d p with det = 2^(d+1)
  let cLast : ℤ := if (4 : ℤ) ∣ (d + 1 : ℤ) + 2 * (p : ℤ) then 1 else 3
  let E : Fin (d + 1) → Fin (d + 1) → ℤ := fun i ↦
    if i = 0 then fun j ↦ if j = Fin.last d then cLast else 1
    else if i = Fin.last d then (4 : ℤ) • Pi.single (Fin.last d) 1
    else (2 : ℤ) • Pi.single i 1 + (2 : ℤ) • Pi.single (Fin.last d) 1
  have h0_ne_last : (0 : Fin (d + 1)) ≠ Fin.last d := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hE_mem : ∀ i, E i ∈ modFourLattice d p := fun i ↦ by
    rw [mem_modFourLattice_iff]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [E, ↓reduceIte]
      have hpar : ∀ j : Fin (d + 1), (2 : ℤ) ∣ (if j = Fin.last d then cLast else 1) -
          (if (0 : Fin (d + 1)) = Fin.last d then cLast else 1) := fun j ↦ by
        simp only [h0_ne_last, ↓reduceIte]
        by_cases hj : j = Fin.last d
        · simp only [hj, ↓reduceIte, cLast]; split_ifs <;> decide
        · simp [hj]
      refine ⟨hpar, ?_⟩
      simp only [h0_ne_last, ↓reduceIte, mul_one]
      have hsum : ∑ j : Fin (d + 1), (if j = Fin.last d then cLast else 1) =
          (d : ℤ) + cLast := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))]
        simp only [↓reduceIte]
        have hrest : ∑ j ∈ Finset.univ.erase (Fin.last d),
            (if j = Fin.last d then cLast else (1 : ℤ)) = (d : ℤ) := by
          calc ∑ j ∈ Finset.univ.erase (Fin.last d),
                (if j = Fin.last d then cLast else (1 : ℤ))
              = ∑ _j ∈ Finset.univ.erase (Fin.last d), (1 : ℤ) :=
                Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
            _ = (d : ℤ) := by simp [Finset.card_erase_of_mem]
        rw [hrest]; ring
      rw [hsum]
      obtain ⟨q, hq⟩ := heven
      by_cases h4 : (4 : ℤ) ∣ (d + 1 : ℤ) + 2 * (p : ℤ)
      · simp [cLast, h4]
      · simp only [cLast, h4, ↓reduceIte]
        have h2 : (2 : ℤ) ∣ (d + 1 : ℤ) + 2 * (p : ℤ) := ⟨(q : ℤ) + (p : ℤ), by omega⟩
        obtain ⟨r, hr⟩ := h2
        rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact (h4 ⟨k, by omega⟩).elim
        · exact ⟨k + 1, by omega⟩
    · by_cases hil : i = Fin.last d
      · subst hil
        simp only [E, h0_ne_last.symm, ↓reduceIte]
        refine ⟨fun j ↦ ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, h0_ne_last, ↓reduceIte,
            mul_zero, sub_zero]
          split_ifs <;> decide
        · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, h0_ne_last, ↓reduceIte,
            mul_zero, add_zero, ← Finset.mul_sum]
          exact dvd_mul_right 4 _
      · simp only [E, hi0, hil, ↓reduceIte]
        have h0_eq :
            ((2 : ℤ) • (Pi.single i (1 : ℤ) : Fin (d + 1) → ℤ) +
              (2 : ℤ) • (Pi.single (Fin.last d) (1 : ℤ) : Fin (d + 1) → ℤ)) 0 = 0 := by
          simp [Pi.single_eq_of_ne (Ne.symm hi0), Pi.single_eq_of_ne h0_ne_last]
        refine ⟨fun j ↦ ?_, ?_⟩
        · rw [h0_eq, sub_zero]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> decide
        · rw [h0_eq, mul_zero, add_zero]
          simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_sum, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          decide
  have hE_det : (_root_.Matrix.of E).det = (2 : ℤ) ^ (d + 1) := by
    have hut : (_root_.Matrix.of E).IsUpperTriangular := by
      intro i j hij
      have hji : j < i := hij
      have hi0 : i ≠ 0 := Fin.ne_zero_of_lt hji
      have hj_ne_i : j ≠ i := Fin.ne_of_lt hji
      have hj_ne_last : j ≠ Fin.last d := Fin.ne_of_lt (lt_of_lt_of_le hji (Fin.le_last i))
      simp only [_root_.Matrix.of_apply, E, hi0, ↓reduceIte]
      split_ifs
      · simp [Pi.single_eq_of_ne hj_ne_last]
      · simp [Pi.single_eq_of_ne hj_ne_i, Pi.single_eq_of_ne hj_ne_last]
    rw [_root_.Matrix.det_of_isUpperTriangular hut]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))]
    have hlast_er : Fin.last d ∈ Finset.univ.erase (0 : Fin (d + 1)) :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hlast_er]
    have h00 : _root_.Matrix.of E 0 0 = 1 := by simp [E, h0_ne_last]
    have hll : _root_.Matrix.of E (Fin.last d) (Fin.last d) = 4 := by
      simp [E, h0_ne_last.symm]
    have hmid : ∏ i ∈ (Finset.univ.erase (0 : Fin (d + 1))).erase (Fin.last d),
        _root_.Matrix.of E i i = (2 : ℤ) ^ (d - 1) := by
      have hval : ∀ i ∈ (Finset.univ.erase (0 : Fin (d + 1))).erase (Fin.last d),
          _root_.Matrix.of E i i = 2 := fun i hi ↦ by
        have hil := (Finset.mem_erase.mp hi).1
        have hi0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        simp [E, hi0, hil]
      rw [Finset.prod_congr rfl hval, Finset.prod_const]
      rw [Finset.card_erase_of_mem hlast_er, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      rfl
    rw [h00, hll, hmid, one_mul]
    have hpow : d + 1 = (d - 1) + 2 := by omega
    rw [hpow, pow_add]; ring
  -- Every y ∈ modFourLattice d p is an integer combination of rows of E
  have hE_span : ∀ y ∈ modFourLattice d p,
      ∃ c : Fin (d + 1) → ℤ, y = ∑ i : Fin (d + 1), c i • E i := by
    intro y hy
    let y₁ : Fin (d + 1) → ℤ := y - y 0 • E 0
    have hy₁_mem : y₁ ∈ modFourLattice d p :=
      AddSubgroup.sub_mem _ hy (AddSubgroup.zsmul_mem _ (hE_mem 0) _)
    have hy₁_0 : y₁ 0 = 0 := by simp [y₁, E, h0_ne_last]
    have hy₁_even : ∀ j, (2 : ℤ) ∣ y₁ j := fun j ↦ by
      have := (mem_modFourLattice_iff.mp hy₁_mem).1 j; rwa [hy₁_0, sub_zero] at this
    let mid : Finset (Fin (d + 1)) := (Finset.univ.erase 0).erase (Fin.last d)
    let y₂ : Fin (d + 1) → ℤ := y₁ - ∑ i ∈ mid, (y₁ i / 2) • E i
    have hy₂_mem : y₂ ∈ modFourLattice d p :=
      AddSubgroup.sub_mem _ hy₁_mem (AddSubgroup.sum_mem _ fun i _ ↦
        AddSubgroup.zsmul_mem _ (hE_mem i) _)
    have hy₂_zero : ∀ j : Fin (d + 1), j ≠ Fin.last d → y₂ j = 0 := fun j hj ↦ by
      simp only [y₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj0 : j = 0
      · subst hj0
        rw [hy₁_0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hil := (Finset.mem_erase.mp hi).1
        have hi0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        simp [E, hi0, hil, Pi.single_eq_of_ne h0_ne_last]
      · have hj_mid : j ∈ mid := Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hj0,
          Finset.mem_univ _⟩⟩
        rw [Finset.sum_eq_single j (fun i hi hij ↦ by
          have hil := (Finset.mem_erase.mp hi).1
          have hi0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
          simp [E, hi0, hil, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hj])
          (fun h ↦ (h hj_mid).elim)]
        simp only [E, hj0, hj, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hj, mul_one, mul_zero, add_zero]
        have := Int.mul_ediv_cancel' (hy₁_even j); omega
    have hy₂_last_dvd : (4 : ℤ) ∣ y₂ (Fin.last d) := by
      have h4 := (mem_modFourLattice_iff.mp hy₂_mem).2
      rw [hy₂_zero 0 h0_ne_last, mul_zero, add_zero] at h4
      rw [Finset.sum_eq_single (Fin.last d) (fun j _ hj ↦ hy₂_zero j hj)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at h4
      exact h4
    let c : Fin (d + 1) → ℤ := fun i ↦
      if i = 0 then y 0
      else if i = Fin.last d then y₂ (Fin.last d) / 4
      else y₁ i / 2
    refine ⟨c, ?_⟩
    have hy₂_eq : y₂ = (y₂ (Fin.last d) / 4) • E (Fin.last d) := by
      ext j
      by_cases hj : j = Fin.last d
      · subst hj
        simp only [E, h0_ne_last.symm, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one]
        have := Int.mul_ediv_cancel' hy₂_last_dvd; linarith
      · rw [hy₂_zero j hj]
        simp [E, h0_ne_last.symm, Pi.single_eq_of_ne hj]
    have hsum_c : ∑ i : Fin (d + 1), c i • E i =
        y 0 • E 0 + (y₂ (Fin.last d) / 4) • E (Fin.last d) + ∑ i ∈ mid, (y₁ i / 2) • E i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))]
      have hlast_er : Fin.last d ∈ Finset.univ.erase (0 : Fin (d + 1)) :=
        Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hlast_er]
      have h0 : c 0 = y 0 := by simp [c]
      have hl : c (Fin.last d) = y₂ (Fin.last d) / 4 := by simp [c, h0_ne_last.symm]
      have hm : ∑ i ∈ mid, c i • E i = ∑ i ∈ mid, (y₁ i / 2) • E i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hil := (Finset.mem_erase.mp hi).1
          have hi0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
          simp [c, hi0, hil]
      rw [h0, hl, show (Finset.univ.erase (0 : Fin (d + 1))).erase (Fin.last d) = mid from rfl, hm]
      abel
    rw [hsum_c, ← hy₂_eq]
    simp only [y₂, y₁]; abel
  -- Express `of B = U * of E`; show `|det U| = 1`, hence `E` rows lie in `span B`
  choose U hU using fun i ↦ hE_span (B i) (hmem i)
  have hBU : _root_.Matrix.of B = _root_.Matrix.of U * _root_.Matrix.of E := by
    ext i j
    simp only [_root_.Matrix.of_apply, _root_.Matrix.mul_apply]
    have hij := congrFun (hU i) j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hij
  have hU_det_na : (_root_.Matrix.of U).det.natAbs = 1 := by
    have hmul :=
      congrArg (fun M : _root_.Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ ↦ M.det.natAbs) hBU
    rw [_root_.Matrix.det_mul, Int.natAbs_mul, hdet, hE_det, Int.natAbs_pow] at hmul
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2] at hmul
    have hpos : 0 < 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
    exact (Nat.eq_of_mul_eq_mul_right hpos (by simpa [one_mul] using hmul)).symm
  have hU_det_sq : (_root_.Matrix.of U).det * (_root_.Matrix.of U).det = 1 := by
    rcases Int.natAbs_eq_iff.mp hU_det_na with h | h <;> simp [h]
  let V : _root_.Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    (_root_.Matrix.of U).det • (_root_.Matrix.of U).adjugate
  have hEB : _root_.Matrix.of E = V * _root_.Matrix.of B := by
    rw [hBU, ← _root_.Matrix.mul_assoc, _root_.Matrix.smul_mul, _root_.Matrix.adjugate_mul,
      smul_smul, hU_det_sq, one_smul, _root_.Matrix.one_mul]
  apply Set.Subset.antisymm
  · intro y hy
    refine Submodule.span_induction (fun _ hx ↦ ?_) (AddSubgroup.zero_mem _)
      (fun _ _ _ _ hx hy ↦ AddSubgroup.add_mem _ hx hy)
      (fun a _ _ hx ↦ AddSubgroup.zsmul_mem _ hx a) hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    exact hmem i
  · intro y hy
    obtain ⟨c, rfl⟩ := hE_span y hy
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hEi : E i = ∑ k : Fin (d + 1), V i k • B k := by
      ext j
      have hij := congrFun (congrFun hEB i) j
      simpa only [_root_.Matrix.of_apply, _root_.Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hij
    rw [hEi]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem B (Finset.mem_univ k)))

/-! ### Hilbert-basis vertices and pair-swap invariance -/

/-- A vector `v : Fin (d + 1) → ℤ` is a *Hilbert-basis vertex* of
`modFourLattice d p ∩ nonnegOrthant (d + 1)` if `v ∈ modFourLattice d p`, `v ≠ 0`,
`castZ v ∈ nonnegOrthant (d + 1)`, and `v` admits no nontrivial nonnegative decomposition
`v = u + w` inside `modFourLattice d p`. -/
def IsHilbVert (d p : ℕ) (v : Fin (d + 1) → ℤ) : Prop :=
  v ∈ _root_.Matrix.modFourLattice d p ∧ v ≠ 0 ∧ castZ v ∈ nonnegOrthant (d + 1) ∧
    ∀ u ∈ _root_.Matrix.modFourLattice d p, ∀ w ∈ _root_.Matrix.modFourLattice d p,
      castZ u ∈ nonnegOrthant (d + 1) → castZ w ∈ nonnegOrthant (d + 1) →
      v = u + w → u = 0 ∨ w = 0

/-- Characterization of `PaperLib.Matrix.IsHilbVert`. -/
lemma isHilbVert_iff {d p : ℕ} {v : Fin (d + 1) → ℤ} :
    IsHilbVert d p v ↔
      v ∈ _root_.Matrix.modFourLattice d p ∧ v ≠ 0 ∧ castZ v ∈ nonnegOrthant (d + 1) ∧
        ∀ u ∈ _root_.Matrix.modFourLattice d p, ∀ w ∈ _root_.Matrix.modFourLattice d p,
          castZ u ∈ nonnegOrthant (d + 1) → castZ w ∈ nonnegOrthant (d + 1) →
          v = u + w → u = 0 ∨ w = 0 :=
  Iff.rfl

/-- Parity-sum criterion for mod-four Hilbert vertices: when `4 ∤ (d + 1) + 2 * p`, any
nonnegative vector `v ∈ modFourLattice d p` whose coordinates are either all even with sum `4` or
all odd with sum `(d + 1) + 2` satisfies `IsHilbVert d p v`. -/
theorem isHilbVert_of_modFour {d p : ℕ}
    (hno_ones : ¬ ((4 : ℤ) ∣ (d + 1 : ℤ) + 2 * (p : ℤ)))
    {v : Fin (d + 1) → ℤ} (hv_m4 : v ∈ _root_.Matrix.modFourLattice d p)
    (hv_nn : ∀ i, 0 ≤ v i)
    (hv_spec : ((∀ i, (2 : ℤ) ∣ v i) ∧ ∑ i, v i = 4) ∨
      ((∀ i, ¬ (2 : ℤ) ∣ v i) ∧ ∑ i, v i = (d + 1 : ℤ) + 2)) :
    IsHilbVert d p v := by
  have hv0 : v ≠ 0 := fun h ↦ by
    rcases hv_spec with ⟨_, hs⟩ | ⟨_, hs⟩
    · simp [h] at hs
    · simp [h] at hs; omega
  refine ⟨hv_m4, hv0, mem_nonnegOrthant_iff.mpr fun i ↦ by
    simp only [castZ_apply]; exact_mod_cast hv_nn i, ?_⟩
  have hmin_even : ∀ u ∈ modFourLattice d p, (∀ i, 0 ≤ u i) → u ≠ 0 → (2 : ℤ) ∣ u 0 →
      4 ≤ ∑ i, u i := by
    intro u hu hu0 hune hev0
    have h4 := (mem_modFourLattice_iff.mp hu).2
    obtain ⟨q, hq⟩ := hev0
    have h4s : (4 : ℤ) ∣ ∑ i, u i := by
      obtain ⟨k, hk⟩ := h4
      exact ⟨k - (p : ℤ) * q, by rw [hq] at hk; linarith⟩
    have hpos : 0 < ∑ i, u i := by
      have hex : ∃ i, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hune (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hge : u i₀ ≤ ∑ i, u i := Finset.single_le_sum (fun i _ ↦ hu0 i) (Finset.mem_univ i₀)
      have := hu0 i₀; omega
    obtain ⟨k, hk⟩ := h4s; omega
  have hmin_odd : ∀ u ∈ modFourLattice d p, (∀ i, 0 ≤ u i) → ¬ (2 : ℤ) ∣ u 0 →
      1 ≤ d ∧ (d + 1 : ℤ) + 2 ≤ ∑ i, u i := by
    intro u hu hu0 hodd0
    have hd : 1 ≤ d := by
      by_contra hd0
      have h0 : d = 0 := by omega
      subst h0
      have h4 := (mem_modFourLattice_iff.mp hu).2
      have hsum1 : ∑ i : Fin (0 + 1), u i = u 0 := Fin.sum_univ_one u
      rw [hsum1] at h4
      obtain ⟨k, hk⟩ := h4
      exact hodd0 ⟨2 * k - (p : ℤ) * u 0, by linarith⟩
    have hall_odd : ∀ i, ¬ (2 : ℤ) ∣ u i := fun i h2 ↦ by
      have hd' := (mem_modFourLattice_iff.mp hu).1 i
      obtain ⟨a, ha⟩ := h2; obtain ⟨b, hb⟩ := hd'
      exact hodd0 ⟨a - b, by linarith⟩
    have hge1 : ∀ i, 1 ≤ u i := fun i ↦ by
      have := hu0 i; have h0 : u i ≠ 0 := fun h ↦ hall_odd i (h ▸ dvd_zero 2); omega
    have hex3 : ∃ i₀, 3 ≤ u i₀ := by
      by_contra hall; push Not at hall
      have hall1 : ∀ i, u i = 1 := fun i ↦ by
        have hlt := hall i; have h1 := hge1 i
        have hne2 : u i ≠ 2 := fun h ↦ hall_odd i (by rw [h])
        omega
      have h4 := (mem_modFourLattice_iff.mp hu).2
      simp only [hall1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h4
      exact hno_ones (by exact_mod_cast h4)
    obtain ⟨i₀, hi₀⟩ := hex3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : (d : ℤ) ≤ ∑ i ∈ Finset.univ.erase i₀, u i := by
      have hle : ∑ _i ∈ Finset.univ.erase i₀, (1 : ℤ) ≤ ∑ i ∈ Finset.univ.erase i₀, u i :=
        Finset.sum_le_sum fun i _ ↦ hge1 i
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
      exact_mod_cast hle
    exact ⟨hd, by omega⟩
  intro u hu w hw hu0 hw0 heq
  have huZ : ∀ i, 0 ≤ u i := fun i ↦ by
    have h := mem_nonnegOrthant_iff.mp hu0 i; simp only [castZ_apply] at h; exact_mod_cast h
  have hwZ : ∀ i, 0 ≤ w i := fun i ↦ by
    have h := mem_nonnegOrthant_iff.mp hw0 i; simp only [castZ_apply] at h; exact_mod_cast h
  have hsum_eq : ∑ i, v i = ∑ i, u i + ∑ i, w i := by
    rw [heq, ← Finset.sum_add_distrib]; rfl
  by_contra hboth; push Not at hboth
  obtain ⟨hu_ne, hw_ne⟩ := hboth
  rcases hv_spec with ⟨hv_ev, hv_sum⟩ | ⟨hv_odd, hv_sum⟩
  · have hu_ge : 4 ≤ ∑ i, u i := by
      by_cases h2 : (2 : ℤ) ∣ u 0
      · exact hmin_even u hu huZ hu_ne h2
      · obtain ⟨hd, hsum⟩ := hmin_odd u hu huZ h2; omega
    have hw_ge : 4 ≤ ∑ i, w i := by
      by_cases h2 : (2 : ℤ) ∣ w 0
      · exact hmin_even w hw hwZ hw_ne h2
      · obtain ⟨hd, hsum⟩ := hmin_odd w hw hwZ h2; omega
    omega
  · have hv0_eq : v 0 = u 0 + w 0 := congrFun heq 0
    by_cases h2u : (2 : ℤ) ∣ u 0
    · have h2w : ¬ (2 : ℤ) ∣ w 0 := fun hw2 ↦ hv_odd 0 (hv0_eq ▸ dvd_add h2u hw2)
      have := hmin_even u hu huZ hu_ne h2u
      obtain ⟨_, hsum⟩ := hmin_odd w hw hwZ h2w
      omega
    · by_cases h2w : (2 : ℤ) ∣ w 0
      · obtain ⟨_, hsum⟩ := hmin_odd u hu huZ h2u
        have := hmin_even w hw hwZ hw_ne h2w
        omega
      · obtain ⟨a, ha⟩ : ∃ a, u 0 = 2 * a + 1 := Int.odd_iff.mpr (by omega)
        obtain ⟨b, hb⟩ : ∃ b, w 0 = 2 * b + 1 := Int.odd_iff.mpr (by omega)
        exact hv_odd 0 ⟨a + b + 1, by omega⟩

/-- Pair-swap invariance of mod-four Hilbert vertices under `swapAct s`. -/
theorem isHilbVert_swapAct {m p : ℕ} (hm : 1 ≤ m) (s : Fin m → Bool)
    {v : Fin (2 * m) → ℤ}
    (hv : IsHilbVert (2 * m - 1) p (v ∘ Fin.cast (by omega))) :
    IsHilbVert (2 * m - 1) p ((swapAct s v) ∘ Fin.cast (by omega)) := by
  let e : Fin (2 * m - 1 + 1) ≃ Fin (2 * m) := finCongr (by omega)
  let σ : Equiv.Perm (Fin (2 * m - 1 + 1)) := e.trans ((swapPerm s).trans e.symm)
  have hact : ∀ (x : Fin (2 * m - 1 + 1) → ℤ),
      x ∈ modFourLattice (2 * m - 1) p → (fun i ↦ x (σ i)) ∈ modFourLattice (2 * m - 1) p := by
    intro x hx
    rw [mem_modFourLattice_iff] at hx ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h1 := hx.1 (σ i); have h2 := hx.1 (σ 0)
      obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a - b, by linarith⟩
    · have hsum : ∑ i, x (σ i) = ∑ i, x i := Equiv.sum_comp σ x
      rw [hsum]
      obtain ⟨q, hq⟩ := hx.1 (σ 0)
      obtain ⟨k, hk⟩ := hx.2
      exact ⟨k + (p : ℤ) * q, by linear_combination hk + 2 * (p : ℤ) * hq⟩
  have heq : (swapAct s v) ∘ Fin.cast (by omega) = fun i ↦ (v ∘ Fin.cast (by omega)) (σ i) := by
    ext i; rfl
  obtain ⟨hv_m4, hv_ne, hv_nn, hv_irr⟩ := hv
  rw [heq]
  refine ⟨hact _ hv_m4, fun h0 ↦ hv_ne (funext fun i ↦ by
      have := congrFun h0 (σ.symm i); simpa using this),
    mem_nonnegOrthant_iff.mpr fun i ↦ mem_nonnegOrthant_iff.mp hv_nn (σ i), ?_⟩
  intro u hu w hw hu0 hw0 hadd
  have hinv : σ.symm = σ := by
    ext i; simp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply]; rfl
  have hu' : (fun i ↦ u (σ.symm i)) ∈ modFourLattice (2 * m - 1) p := by
    rw [hinv]; exact hact u hu
  have hw' : (fun i ↦ w (σ.symm i)) ∈ modFourLattice (2 * m - 1) p := by
    rw [hinv]; exact hact w hw
  have hadd' : v ∘ Fin.cast (by omega) = (fun i ↦ u (σ.symm i)) + (fun i ↦ w (σ.symm i)) := by
    ext i; have := congrFun hadd (σ.symm i); simpa using this
  rcases hv_irr _ hu' _ hw'
      (mem_nonnegOrthant_iff.mpr fun i ↦ mem_nonnegOrthant_iff.mp hu0 (σ.symm i))
      (mem_nonnegOrthant_iff.mpr fun i ↦ mem_nonnegOrthant_iff.mp hw0 (σ.symm i)) hadd' with
    h | h
  · left; ext i; have := congrFun h (σ i); simpa using this
  · right; ext i; have := congrFun h (σ i); simpa using this

example : IsHilbVert 3 1 ![3, 1, 1, 1] :=
  isHilbVert_of_modFour (by decide) (by rw [mem_modFourLattice_iff]; decide) (by decide)
    (Or.inr ⟨by decide, by decide⟩)

/-! ### Executable certificate verifier and pulling-plan soundness -/

private def sumFin {n : ℕ} (f : Fin n → ℤ) : ℤ := ((List.finRange n).map f).sum

private lemma sumFin_eq_sum {n : ℕ} (f : Fin n → ℤ) : sumFin f = ∑ i : Fin n, f i := by
  simp only [sumFin, Fin.sum_univ_def]

private def checkPair {n : ℕ} (v : Fin n → ℤ) (B : Fin n → Fin n → ℤ) (d : ℕ)
    (twoC : Fin n → ℤ) : Bool :=
  (List.finRange n).all (fun j ↦ decide (sumFin (fun k ↦ twoC k * B k j) = 2 * v j)) &&
  (if (List.finRange n).all (fun i ↦ decide (0 ≤ twoC i)) then
    (List.finRange n).all (fun i ↦ decide (0 < twoC i → 2 ∣ (twoC i).natAbs * d))
  else true)

private def expandPair {n : ℕ} (v : Fin n → ℤ) (B : Fin n → Fin n → ℤ) (d : ℕ)
    (twoC : Fin n → ℤ) : List ((Fin n → Fin n → ℤ) × ℕ) :=
  if (List.finRange n).all (fun i ↦ decide (0 ≤ twoC i)) then
    (List.finRange n).filterMap (fun i ↦
      if 0 < twoC i then some (Function.update B i v, (twoC i).natAbs * d / 2) else none)
  else [(B, d)]

private def vecEq {n : ℕ} (u v : Fin n → ℤ) : Bool :=
  (List.finRange n).all (fun i ↦ decide (u i = v i))

private lemma vecEq_eq_true_iff {n : ℕ} (u v : Fin n → ℤ) : vecEq u v = true ↔ u = v := by
  simp only [vecEq, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    funext_iff]

private def stepRun {n : ℕ} (v : Fin n → ℤ) (cur : List ((Fin n → Fin n → ℤ) × ℕ))
    (cs : List (Fin n → ℤ)) : Option (List ((Fin n → Fin n → ℤ) × ℕ)) :=
  if cur.length == cs.length &&
      cur.all (fun p ↦ (List.finRange n).all (fun i ↦ !vecEq (p.1 i) v)) &&
      (List.zipWith (fun p tc ↦ checkPair v p.1 p.2 tc) cur cs).all id then
    some (List.zipWith (fun p tc ↦ expandPair v p.1 p.2 tc) cur cs).flatten
  else none

private def runPlan {n : ℕ} (cur : List ((Fin n → Fin n → ℤ) × ℕ))
    (steps : List ((Fin n → ℤ) × List (Fin n → ℤ))) :
    Option (List ((Fin n → Fin n → ℤ) × ℕ)) :=
  steps.foldl (fun acc st ↦ acc.bind (fun c ↦ stepRun st.1 c st.2)) (some cur)

private def checkFinalDets {n : ℕ} (target : ℕ)
    (res : Option (List ((Fin n → Fin n → ℤ) × ℕ))) : Bool :=
  match res with
  | none => false
  | some L => L.all (fun p ↦ p.2 == target)

private def isModFourVec {m : ℕ} (p : ℕ) (v : Fin (2 * m) → ℤ) : Bool :=
  if h : 0 < 2 * m then
    (List.finRange (2 * m)).all (fun i ↦ decide ((2 : ℤ) ∣ v i - v ⟨0, h⟩)) &&
    decide ((4 : ℤ) ∣ sumFin v + 2 * (p : ℤ) * v ⟨0, h⟩)
  else false

private def isChamberVec {m : ℕ} (v : Fin (2 * m) → ℤ) : Bool :=
  (List.finRange (2 * m)).all (fun i ↦ decide (0 ≤ v i)) &&
  (List.finRange m).all (fun j ↦ decide (v ⟨2 * j.val + 1, by omega⟩ ≤ v ⟨2 * j.val, by omega⟩))

private def isHilbSpecVec {m : ℕ} (v : Fin (2 * m) → ℤ) : Bool :=
  ((List.finRange (2 * m)).all (fun i ↦ decide ((2 : ℤ) ∣ v i)) && decide (sumFin v = 4)) ||
  ((List.finRange (2 * m)).all (fun i ↦ decide (¬ (2 : ℤ) ∣ v i)) &&
    decide (sumFin v = (2 * m : ℤ) + 2))

private def allBools : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 => (allBools m).map (Fin.cons false) ++ (allBools m).map (Fin.cons true)

private lemma mem_allBools {m : ℕ} (s : Fin m → Bool) : s ∈ allBools m := by
  induction m with
  | zero =>
    simp only [allBools, List.mem_singleton]
    ext i; exact i.elim0
  | succ m ih =>
    simp only [allBools, List.mem_append, List.mem_map]
    have hcons : Fin.cons (s 0) (fun i ↦ s i.succ) = s := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : s 0
    · left; exact ⟨fun i ↦ s i.succ, ih _, by rw [← h0, hcons]⟩
    · right; exact ⟨fun i ↦ s i.succ, ih _, by rw [← h0, hcons]⟩

private def isOrbitSepVec {m : ℕ} (v : Fin (2 * m) → ℤ) : Bool :=
  (allBools m).all (fun s ↦
    !isChamberVec (swapAct s v) || vecEq (swapAct s v) v)

private lemma validCur_step {m p : ℕ} (hm : 1 ≤ m)
    {v : Fin (2 * m) → ℤ} {cur next : List ((Fin (2 * m) → Fin (2 * m) → ℤ) × ℕ)}
    {cs : List (Fin (2 * m) → ℤ)}
    (hv_m4 : (v ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p)
    (hv_ch : inChamber v)
    (hv_hilb : IsHilbVert (2 * m - 1) p (v ∘ Fin.cast (by omega)))
    (hv_sep : ∀ s : Fin m → Bool, inChamber (swapAct s v) → swapAct s v = v)
    (hstep : stepRun v cur cs = some next)
    (hreg : IsRegTriang (2 * m)
      (orbitLift (cur.map (fun q ↦ Finset.univ.image q.1)).toFinset))
    (hcur : ∀ q ∈ cur, (_root_.Matrix.of q.1).det.natAbs = q.2 ∧ 0 < q.2 ∧
      (∀ i, (q.1 i ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p) ∧
      (∀ i, inChamber (q.1 i)) ∧
      (∀ i, IsHilbVert (2 * m - 1) p (q.1 i ∘ Fin.cast (by omega)))) :
    IsRegTriang (2 * m)
      (orbitLift (next.map (fun q ↦ Finset.univ.image q.1)).toFinset) ∧
    (∀ q ∈ next, (_root_.Matrix.of q.1).det.natAbs = q.2 ∧ 0 < q.2 ∧
      (∀ i, (q.1 i ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p) ∧
      (∀ i, inChamber (q.1 i)) ∧
      (∀ i, IsHilbVert (2 * m - 1) p (q.1 i ∘ Fin.cast (by omega)))) := by
  classical
  simp only [stepRun] at hstep
  split_ifs at hstep with hcond
  injection hstep with hnext_eq
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
  obtain ⟨⟨hlen_b, hfresh_b⟩, hchk_b⟩ := hcond
  have hlen : cur.length = cs.length := beq_iff_eq.mp hlen_b
  have hfresh : ∀ q ∈ cur, ∀ i : Fin (2 * m), q.1 i ≠ v := fun q hq i ↦ by
    have h1 := List.all_eq_true.mp hfresh_b q hq
    have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
    simp only [Bool.not_eq_true', Bool.eq_false_iff] at h2
    exact fun heq ↦ h2 ((vecEq_eq_true_iff _ _).mpr heq)
  let T₀ := (cur.map (fun q ↦ Finset.univ.image q.1)).toFinset
  have hv_new : ∀ σ ∈ T₀, v ∉ σ := fun σ hσ hv_in ↦ by
    rw [List.mem_toFinset, List.mem_map] at hσ
    obtain ⟨q, hq, rfl⟩ := hσ
    rcases Finset.mem_image.mp hv_in with ⟨i, _, hi⟩
    exact hfresh q hq i hi
  have hv0 : v ≠ 0 := fun h0 ↦ hv_hilb.2.1 (by ext i; exact congrFun h0 (Fin.cast (by omega) i))
  have hT₀_ch : ∀ σ ∈ T₀, ∀ u ∈ σ, inChamber u := fun σ hσ u hu ↦ by
    rw [List.mem_toFinset, List.mem_map] at hσ
    obtain ⟨q, hq, rfl⟩ := hσ
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact (hcur q hq).2.2.2.1 i
  have hreg_pull := orbit_pull_preserves_regular hreg hT₀_ch hv0 hv_ch hv_sep hv_new
  -- Helper for each paired (q, tc)
  have hpair_chk : ∀ idx (hi : idx < cur.length),
      checkPair v (cur[idx]).1 (cur[idx]).2 (cs[idx]'(hlen ▸ hi)) = true := fun idx hi ↦ by
    have hmem : checkPair v (cur[idx]).1 (cur[idx]).2 (cs[idx]'(hlen ▸ hi)) ∈
        List.zipWith (fun p tc ↦ checkPair v p.1 p.2 tc) cur cs := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by rw [List.length_zipWith, ← hlen, min_self]; exact hi, by simp⟩
    exact List.all_eq_true.mp hchk_b _ hmem
  have hpair_spec : ∀ q tc, q ∈ cur → checkPair v q.1 q.2 tc = true →
      ((expandPair v q.1 q.2 tc).map (fun r ↦ Finset.univ.image r.1)).toFinset =
        pullOne (2 * m) (Finset.univ.image q.1) v ∧
      (∀ r ∈ expandPair v q.1 q.2 tc, (_root_.Matrix.of r.1).det.natAbs = r.2 ∧ 0 < r.2 ∧
        (∀ i, (r.1 i ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p) ∧
        (∀ i, inChamber (r.1 i)) ∧
        (∀ i, IsHilbVert (2 * m - 1) p (r.1 i ∘ Fin.cast (by omega)))) := by
    intro q tc hq hchk
    obtain ⟨hdet_q, hpos_q, hm4_q, hch_q, hhilb_q⟩ := hcur q hq
    rw [checkPair, Bool.and_eq_true] at hchk
    obtain ⟨hdot_b, hdvd_b⟩ := hchk
    have hcomb : ∀ j : Fin (2 * m), ∑ k : Fin (2 * m), tc k * q.1 k j = 2 * v j := fun j ↦ by
      have h := List.all_eq_true.mp hdot_b j (List.mem_finRange j)
      rwa [decide_eq_true_eq, sumFin_eq_sum] at h
    let σ := Finset.univ.image q.1
    have hσ_T₀ : σ ∈ T₀ := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hσ_orb : σ ∈ orbitLift T₀ :=
      mem_orbitLift_iff.mpr ⟨fun _ ↦ false, σ, hσ_T₀, by ext u; simp [swapAct_false]⟩
    have hcard := hreg.1 σ hσ_orb
    have hli := hreg.2.1 σ hσ_orb
    have hinj : Function.Injective q.1 := by
      have hce : σ.card = (Finset.univ : Finset (Fin (2 * m))).card := by
        rw [hcard, Finset.card_univ, Fintype.card_fin]
      exact fun a b h ↦
        Finset.card_image_iff.mp hce (Finset.mem_univ a) (Finset.mem_univ b) h
    let invQ : σ → Fin (2 * m) := fun u ↦ (Finset.mem_image.mp u.2).choose
    have hinvQ_eq : ∀ u : σ, q.1 (invQ u) = u.1 := fun u ↦ (Finset.mem_image.mp u.2).choose_spec.2
    have hinvQ_self : ∀ i : Fin (2 * m),
        invQ ⟨q.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = i :=
      fun i ↦ hinj (hinvQ_eq _)
    have hsum_R : ∑ u : σ, ((tc (invQ u) : ℝ) / 2) • castZ u.1 = castZ v := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castZ_apply]
      let e : Fin (2 * m) ≃ σ :=
        { toFun := fun i ↦ ⟨q.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
          invFun := invQ
          left_inv := hinvQ_self
          right_inv := fun u ↦ Subtype.ext (hinvQ_eq u) }
      rw [← Fintype.sum_equiv e (fun i ↦ ((tc i : ℝ) / 2) * (q.1 i j : ℝ)) _
        (fun i ↦ by simp [e, hinvQ_self])]
      have hR : ∑ i : Fin (2 * m), (tc i : ℝ) * (q.1 i j : ℝ) = 2 * (v j : ℝ) := by
        exact_mod_cast hcomb j
      have : ∑ i : Fin (2 * m), ((tc i : ℝ) / 2) * (q.1 i j : ℝ) =
          (∑ i : Fin (2 * m), (tc i : ℝ) * (q.1 i j : ℝ)) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, hR]; ring
    have hrepr : ∀ i : Fin (2 * m),
        (simplexBasis hcard hli).repr (castZ v)
          ⟨q.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = (tc i : ℝ) / 2 := fun i ↦ by
      rw [simplexBasis_repr_eq_of_sum hcard hli hsum_R, hinvQ_self]
    by_cases hall_nn : (List.finRange (2 * m)).all (fun i ↦ decide (0 ≤ tc i)) = true
    · have htc_nn : ∀ i, 0 ≤ tc i := fun i ↦
        decide_eq_true_eq.mp (List.all_eq_true.mp hall_nn i (List.mem_finRange i))
      simp only [hall_nn, ↓reduceIte] at hdvd_b
      have hvc : castZ v ∈ finsetCone σ := (mem_finsetCone_iff_repr_nonneg hcard hli).mpr fun u ↦ by
        rcases Finset.mem_image.mp u.2 with ⟨i, _, hi⟩
        have hu : u = ⟨q.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ := Subtype.ext hi.symm
        rw [hu, hrepr i]; have := htc_nn i; positivity
      constructor
      · rw [pullOne_of_mem_cone hcard hli hvc]
        simp only [expandPair, hall_nn, ↓reduceIte]
        ext τ
        simp only [List.mem_toFinset, List.mem_map, List.mem_filterMap, List.mem_finRange, true_and,
          Finset.mem_image, Finset.mem_filter, Finset.mem_attach, Subtype.exists]
        constructor
        · rintro ⟨r, ⟨i, hi_opt⟩, rfl⟩
          split_ifs at hi_opt with hi_pos
          injection hi_opt with hr_eq; subst hr_eq
          refine ⟨q.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_, ?_⟩
          · rw [hrepr i]; positivity
          · ext u; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
              Finset.mem_univ, true_and, σ]
            constructor
            · rintro (hu_eq | ⟨hne, k, rfl⟩)
              · exact ⟨i, by rw [hu_eq, Function.update_self]⟩
              · have hki : k ≠ i := fun h ↦ hne (h ▸ rfl)
                exact ⟨k, Function.update_of_ne hki v q.1⟩
            · rintro ⟨k, rfl⟩
              by_cases hki : k = i
              · left; rw [hki, Function.update_self]
              · right; rw [Function.update_of_ne hki]
                exact ⟨fun h ↦ hki (hinj h), k, rfl⟩
        · rintro ⟨u, hu, hu_pos, rfl⟩
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          rw [hrepr i] at hu_pos
          have hi_pos : 0 < tc i := by
            have : (0 : ℝ) < (tc i : ℝ) := by linarith
            exact_mod_cast this
          refine ⟨(Function.update q.1 i v, (tc i).natAbs * q.2 / 2), ⟨i, by simp [hi_pos]⟩, ?_⟩
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, σ]
          constructor
          · rintro ⟨k, rfl⟩
            by_cases hki : k = i
            · left; rw [hki, Function.update_self]
            · right; rw [Function.update_of_ne hki]
              exact ⟨fun h ↦ hki (hinj h), k, rfl⟩
          · rintro (hx_eq | ⟨hne, k, rfl⟩)
            · exact ⟨i, by rw [hx_eq, Function.update_self]⟩
            · have hki : k ≠ i := fun h ↦ hne (h ▸ rfl)
              exact ⟨k, Function.update_of_ne hki v q.1⟩
      · intro r hr
        simp only [expandPair, hall_nn, ↓reduceIte, List.mem_filterMap, List.mem_finRange,
          true_and] at hr
        obtain ⟨i, hi_opt⟩ := hr
        split_ifs at hi_opt with hi_pos
        injection hi_opt with hr_eq; subst hr_eq
        have hdvd :=
          decide_eq_true_eq.mp (List.all_eq_true.mp hdvd_b i (List.mem_finRange i)) hi_pos
        have hdet_eq : 2 * (_root_.Matrix.of (Function.update q.1 i v)).det.natAbs =
            (tc i).natAbs * q.2 := by
          have h := congrArg Int.natAbs (det_updateRow_of_two_smul q.1 v tc hcomb i)
          rw [Int.natAbs_mul, Int.natAbs_mul, hdet_q] at h; exact h
        have hdet_r : (_root_.Matrix.of (Function.update q.1 i v)).det.natAbs =
            (tc i).natAbs * q.2 / 2 := by omega
        have hna_pos : 0 < (tc i).natAbs := Int.natAbs_pos.mpr hi_pos.ne'
        have hmul_pos : 0 < (tc i).natAbs * q.2 := Nat.mul_pos hna_pos hpos_q
        have hdiv_pos : 0 < (tc i).natAbs * q.2 / 2 := by
          obtain ⟨k, hk⟩ := hdvd; omega
        refine ⟨hdet_r, hdiv_pos, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · dsimp only
          by_cases hki : k = i
          · rw [hki, Function.update_self]; exact hv_m4
          · rw [Function.update_of_ne hki]; exact hm4_q k
        · dsimp only
          by_cases hki : k = i
          · rw [hki, Function.update_self]; exact hv_ch
          · rw [Function.update_of_ne hki]; exact hch_q k
        · dsimp only
          by_cases hki : k = i
          · rw [hki, Function.update_self]; exact hv_hilb
          · rw [Function.update_of_ne hki]; exact hhilb_q k
    · have hnot_vc : castZ v ∉ finsetCone σ := by
        intro hvc
        apply hall_nn
        rw [List.all_eq_true]
        intro i _
        rw [decide_eq_true_eq]
        have hge := (mem_finsetCone_iff_repr_nonneg hcard hli).mp hvc
          ⟨q.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        rw [hrepr i] at hge
        have : (0 : ℝ) ≤ (tc i : ℝ) := by linarith
        exact_mod_cast this
      simp only [expandPair, hall_nn, Bool.false_eq_true, ↓reduceIte]
      rw [pullOne_of_not_mem_cone hcard hli hnot_vc]
      refine ⟨by simp [σ], fun r hr ↦ ?_⟩
      rw [List.mem_singleton.mp hr]; exact hcur q hq
  -- Combine across all zipped pairs
  have hnext_T : (next.map (fun q ↦ Finset.univ.image q.1)).toFinset = pullSet (2 * m) T₀ v := by
    rw [← hnext_eq]
    ext τ
    simp only [List.mem_toFinset, List.mem_map, List.mem_flatten, mem_pullSet_iff, T₀]
    constructor
    · rintro ⟨r, ⟨L, hL, hrL⟩, rfl⟩
      rw [List.mem_iff_getElem] at hL
      obtain ⟨idx, hidx, rfl⟩ := hL
      rw [List.length_zipWith, ← hlen, min_self] at hidx
      have hq_mem : cur[idx] ∈ cur := List.getElem_mem _
      have hsp := (hpair_spec cur[idx] (cs[idx]'(hlen ▸ hidx)) hq_mem (hpair_chk idx hidx)).1
      simp only [List.getElem_zipWith] at hrL
      have hτ_in : Finset.univ.image r.1 ∈
          ((expandPair v cur[idx].1 cur[idx].2 (cs[idx]'(hlen ▸ hidx))).map
            (fun q ↦ Finset.univ.image q.1)).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hrL, rfl⟩)
      rw [hsp] at hτ_in
      exact ⟨Finset.univ.image cur[idx].1, ⟨cur[idx], hq_mem, rfl⟩, hτ_in⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, hτ⟩
      rw [List.mem_iff_getElem] at hq
      obtain ⟨idx, hidx, rfl⟩ := hq
      have hsp := (hpair_spec cur[idx] (cs[idx]'(hlen ▸ hidx)) (List.getElem_mem _)
        (hpair_chk idx hidx)).1
      rw [← hsp, List.mem_toFinset, List.mem_map] at hτ
      obtain ⟨r, hr, rfl⟩ := hτ
      refine ⟨r, ⟨expandPair v cur[idx].1 cur[idx].2 (cs[idx]'(hlen ▸ hidx)), ?_, hr⟩, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨idx, by rw [List.length_zipWith, ← hlen, min_self]; exact hidx, by simp⟩
  refine ⟨hnext_T ▸ hreg_pull, fun r hr ↦ ?_⟩
  rw [← hnext_eq, List.mem_flatten] at hr
  obtain ⟨L, hL, hrL⟩ := hr
  rw [List.mem_iff_getElem] at hL
  obtain ⟨idx, hidx, rfl⟩ := hL
  rw [List.length_zipWith, ← hlen, min_self] at hidx
  simp only [List.getElem_zipWith] at hrL
  exact (hpair_spec cur[idx] (cs[idx]'(hlen ▸ hidx)) (List.getElem_mem _)
    (hpair_chk idx hidx)).2 r hrL

private lemma runPlan_sound {m p : ℕ} (hm : 1 ≤ m)
    (hno_ones : ¬ ((4 : ℤ) ∣ (2 * m : ℤ) + 2 * (p : ℤ)))
    (steps : List ((Fin (2 * m) → ℤ) × List (Fin (2 * m) → ℤ)))
    (hsteps_ok : steps.all (fun st ↦
      isModFourVec p st.1 && isChamberVec st.1 && isHilbSpecVec st.1 && isOrbitSepVec st.1) = true)
    (hfinal_ok : checkFinalDets (2 ^ (2 * m))
      (runPlan [(chamberInitRow m, 8 ^ m)] steps) = true) :
    ∃ T : Finset (Finset (Fin (2 * m - 1 + 1) → ℤ)),
      (∀ σ ∈ T, (σ : Set (Fin (2 * m - 1 + 1) → ℤ)) ⊆
        (modFourLattice (2 * m - 1) p : Set (Fin (2 * m - 1 + 1) → ℤ))) ∧
      (∀ σ ∈ T, ∀ v ∈ σ, v ≠ 0 ∧ castZ v ∈ nonnegOrthant (2 * m - 1 + 1) ∧
        ∀ u ∈ modFourLattice (2 * m - 1) p, ∀ w ∈ modFourLattice (2 * m - 1) p,
          castZ u ∈ nonnegOrthant (2 * m - 1 + 1) →
          castZ w ∈ nonnegOrthant (2 * m - 1 + 1) →
          v = u + w → u = 0 ∨ w = 0) ∧
      (∀ σ ∈ T, LinearIndependent ℝ (fun v : σ ↦ castZ v.1)) ∧
      (∀ σ ∈ T,
        (Submodule.span ℤ (σ : Set (Fin (2 * m - 1 + 1) → ℤ)) : Set (Fin (2 * m - 1 + 1) → ℤ)) =
          (modFourLattice (2 * m - 1) p : Set (Fin (2 * m - 1 + 1) → ℤ))) ∧
      ((⋃ σ ∈ T, finsetCone σ) = nonnegOrthant (2 * m - 1 + 1)) ∧
      (∃ ω : (Fin (2 * m - 1 + 1) → ℤ) → ℝ, ∀ σ ∈ T,
        ∃ l : (Fin (2 * m - 1 + 1) → ℝ) →ₗ[ℝ] ℝ,
          (∀ v ∈ σ, l (castZ v) = ω v) ∧
          (∀ τ ∈ T, ∀ v ∈ τ, v ∉ σ → l (castZ v) < ω v)) := by
  classical
  have hsum_cast : ∀ f : Fin (2 * m) → ℤ,
      ∑ j : Fin (2 * m - 1 + 1), (f ∘ Fin.cast (by omega)) j = ∑ j : Fin (2 * m), f j :=
    fun f ↦ Fintype.sum_equiv (finCongr (by omega)) _ f (fun _ ↦ rfl)
  -- Unpack initial validity for [(chamberInitRow m, 8 ^ m)]
  have hinit_even : ∀ i j : Fin (2 * m), (2 : ℤ) ∣ chamberInitRow m i j := fun i j ↦ by
    simp only [chamberInitRow_def]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨2 * (Pi.single i (1 : ℤ) : Fin (2 * m) → ℤ) j, by ring⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨pairVec ⟨i.val - 1, by omega⟩ i j, by ring⟩
  have hinit_sum : ∀ i : Fin (2 * m), ∑ j : Fin (2 * m), chamberInitRow m i j = 4 := fun i ↦ by
    simp only [chamberInitRow_def]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.single_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, pairVec_sum]; norm_num
  have hinit_m4 : ∀ i : Fin (2 * m),
      (chamberInitRow m i ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p := fun i ↦ by
    rw [mem_modFourLattice_iff]
    refine ⟨fun j ↦ dvd_sub (hinit_even i _) (hinit_even i _), ?_⟩
    rw [hsum_cast, hinit_sum]
    obtain ⟨q, hq⟩ := hinit_even i (Fin.cast (by omega) (0 : Fin (2 * m - 1 + 1)))
    exact ⟨1 + (p : ℤ) * q, by
      change 4 + 2 * (p : ℤ) *
        chamberInitRow m i (Fin.cast (by omega) (0 : Fin (2 * m - 1 + 1))) = _
      rw [hq]; ring⟩
  have hinit_ch : ∀ i : Fin (2 * m), inChamber (chamberInitRow m i) := fun i ↦ by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [chamberInitRow_def]
      split_ifs
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> norm_num
      · simp only [Pi.smul_apply, smul_eq_mul]
        have hnn := mem_nonnegOrthant_iff.mp (pairVec_nonneg ⟨i.val - 1, by omega⟩ i) j
        have : (0 : ℤ) ≤ pairVec ⟨i.val - 1, by omega⟩ i j := by exact_mod_cast hnn
        omega
    · simp only [chamberInitRow_def]
      split_ifs with he
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [Pi.smul_apply, smul_eq_mul, pairVec_apply, Pi.single_apply]
        by_cases hj : j.val = i.val / 2
        · have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
          have h2 : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = ⟨i.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hne : (⟨i.val - 1, by omega⟩ : Fin (2 * m)) ≠ i := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2, hne, hne.symm]
        · have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) ≠ i := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
          split_ifs <;> norm_num
  have hinit_hilb : ∀ i : Fin (2 * m),
      IsHilbVert (2 * m - 1) p (chamberInitRow m i ∘ Fin.cast (by omega)) := fun i ↦ by
    refine isHilbVert_of_modFour (by convert hno_ones using 1; omega) (hinit_m4 i)
      (fun j ↦ (hinit_ch i).1 _) (Or.inl ⟨fun j ↦ hinit_even i _, ?_⟩)
    rw [hsum_cast, hinit_sum]
  have hinit_valid :
      IsRegTriang (2 * m)
        (orbitLift (([(chamberInitRow m, 8 ^ m)].map (fun q ↦ Finset.univ.image q.1)).toFinset)) ∧
      (∀ q ∈ [(chamberInitRow m, 8 ^ m)], (_root_.Matrix.of q.1).det.natAbs = q.2 ∧ 0 < q.2 ∧
        (∀ i, (q.1 i ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p) ∧
        (∀ i, inChamber (q.1 i)) ∧
        (∀ i, IsHilbVert (2 * m - 1) p (q.1 i ∘ Fin.cast (by omega)))) := by
    refine ⟨by simpa using stageOne_regular m, fun q hq ↦ ?_⟩
    rw [List.mem_singleton.mp hq]
    refine ⟨by rw [chamberInitRow_det, Int.natAbs_pow]; simp, by positivity,
      hinit_m4, hinit_ch, hinit_hilb⟩
  -- Induct over steps
  have hfold : ∀ (st : List ((Fin (2 * m) → ℤ) × List (Fin (2 * m) → ℤ)))
      (cur : List ((Fin (2 * m) → Fin (2 * m) → ℤ) × ℕ)),
      st.all (fun x ↦
        isModFourVec p x.1 && isChamberVec x.1 && isHilbSpecVec x.1 && isOrbitSepVec x.1) = true →
      (IsRegTriang (2 * m) (orbitLift (cur.map (fun q ↦ Finset.univ.image q.1)).toFinset) ∧
        (∀ q ∈ cur, (_root_.Matrix.of q.1).det.natAbs = q.2 ∧ 0 < q.2 ∧
          (∀ i, (q.1 i ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p) ∧
          (∀ i, inChamber (q.1 i)) ∧
          (∀ i, IsHilbVert (2 * m - 1) p (q.1 i ∘ Fin.cast (by omega))))) →
      ∀ finL, runPlan cur st = some finL →
        IsRegTriang (2 * m) (orbitLift (finL.map (fun q ↦ Finset.univ.image q.1)).toFinset) ∧
        (∀ q ∈ finL, (_root_.Matrix.of q.1).det.natAbs = q.2 ∧ 0 < q.2 ∧
          (∀ i, (q.1 i ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p) ∧
          (∀ i, inChamber (q.1 i)) ∧
          (∀ i, IsHilbVert (2 * m - 1) p (q.1 i ∘ Fin.cast (by omega)))) := by
    intro st
    induction st with
    | nil =>
      intro cur _ hval finL hres
      simp only [runPlan, List.foldl_nil, Option.some.injEq] at hres
      exact hres ▸ hval
    | cons hd tl ih =>
      intro cur hok hval finL hres
      rw [List.all_cons, Bool.and_eq_true] at hok
      simp only [runPlan, List.foldl_cons, Option.bind_some] at hres
      cases hs : stepRun hd.1 cur hd.2 with
      | none =>
        rw [hs] at hres
        have hnone : ∀ l : List ((Fin (2 * m) → ℤ) × List (Fin (2 * m) → ℤ)),
            l.foldl (fun acc x ↦ acc.bind (fun c ↦ stepRun x.1 c x.2)) none = none := fun l ↦ by
          induction l with | nil => rfl | cons _ _ ih' => exact ih'
        rw [hnone] at hres; cases hres
      | some nxt =>
        rw [hs] at hres
        have hhd := hok.1
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hhd
        obtain ⟨⟨⟨hm4_b, hch_b⟩, hhilb_b⟩, hsep_b⟩ := hhd
        have hv_m4 : (hd.1 ∘ Fin.cast (by omega)) ∈ modFourLattice (2 * m - 1) p := by
          simp only [isModFourVec, show 0 < 2 * m by omega, ↓reduceDIte, Bool.and_eq_true] at hm4_b
          rw [mem_modFourLattice_iff]
          refine ⟨fun j ↦ ?_, ?_⟩
          · have h := List.all_eq_true.mp hm4_b.1 (Fin.cast (by omega) j) (List.mem_finRange _)
            exact decide_eq_true_eq.mp h
          · have h := decide_eq_true_eq.mp hm4_b.2
            rw [sumFin_eq_sum] at h
            rw [hsum_cast]
            exact h
        have hv_ch : inChamber hd.1 := by
          rw [isChamberVec, Bool.and_eq_true] at hch_b
          exact ⟨fun i ↦ decide_eq_true_eq.mp (List.all_eq_true.mp hch_b.1 i (List.mem_finRange i)),
            fun j ↦ decide_eq_true_eq.mp (List.all_eq_true.mp hch_b.2 j (List.mem_finRange j))⟩
        have hv_hilb : IsHilbVert (2 * m - 1) p (hd.1 ∘ Fin.cast (by omega)) := by
          refine isHilbVert_of_modFour (by convert hno_ones using 1; omega) hv_m4
            (fun i ↦ hv_ch.1 _) ?_
          rw [isHilbSpecVec, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hhilb_b
          rcases hhilb_b with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨fun i ↦ decide_eq_true_eq.mp
                (List.all_eq_true.mp h1 (Fin.cast (by omega) i) (List.mem_finRange _)), ?_⟩
            rw [hsum_cast]
            have := decide_eq_true_eq.mp h2; rwa [sumFin_eq_sum] at this
          · right; refine ⟨fun i ↦ decide_eq_true_eq.mp
                (List.all_eq_true.mp h1 (Fin.cast (by omega) i) (List.mem_finRange _)), ?_⟩
            rw [hsum_cast]
            have := decide_eq_true_eq.mp h2; rw [sumFin_eq_sum] at this; omega
        have hv_sep : ∀ s : Fin m → Bool, inChamber (swapAct s hd.1) → swapAct s hd.1 = hd.1 := by
          intro s hch_s
          have h := List.all_eq_true.mp hsep_b s (mem_allBools s)
          rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, vecEq_eq_true_iff] at h
          refine h.resolve_left (fun hfalse ↦ hfalse ?_)
          rw [isChamberVec, Bool.and_eq_true]
          exact ⟨List.all_eq_true.mpr fun i _ ↦ decide_eq_true_eq.mpr (hch_s.1 i),
            List.all_eq_true.mpr fun j _ ↦ decide_eq_true_eq.mpr (hch_s.2 j)⟩
        exact ih nxt hok.2 (validCur_step hm hv_m4 hv_ch hv_hilb hv_sep hs hval.1 hval.2)
          finL hres
  cases hres : runPlan [(chamberInitRow m, 8 ^ m)] steps with
  | none => simp [checkFinalDets, hres] at hfinal_ok
  | some finL =>
    simp only [checkFinalDets, hres, List.all_eq_true, beq_iff_eq] at hfinal_ok
    obtain ⟨hreg_fin, hfin_val⟩ := hfold steps [(chamberInitRow m, 8 ^ m)] hsteps_ok hinit_valid
      finL hres
    -- Reindex from Fin (2 * m) to Fin (2 * m - 1 + 1)
    let castV : (Fin (2 * m) → ℤ) → (Fin (2 * m - 1 + 1) → ℤ) := fun v ↦ v ∘ Fin.cast (by omega)
    have hcastV_inj : Function.Injective castV := fun u v h ↦ funext fun i ↦ by
      have := congrFun h (Fin.cast (by omega) i); simpa [castV] using this
    let castR : (Fin (2 * m) → ℝ) ≃ₗ[ℝ] (Fin (2 * m - 1 + 1) → ℝ) :=
      { toFun := fun x i ↦ x (Fin.cast (by omega) i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y i ↦ y (Fin.cast (by omega) i)
        left_inv := fun x ↦ by ext i; simp
        right_inv := fun y ↦ by ext i; simp }
    let T0 := orbitLift (finL.map (fun q ↦ Finset.univ.image q.1)).toFinset
    let T := T0.image (fun σ ↦ σ.image castV)
    obtain ⟨hT0_card, hT0_li, hT0_nn, hT0_cov, ⟨ω₀, hω₀⟩⟩ := hreg_fin
    refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Subset of modFourLattice
      intro σ' hσ' v hv
      rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases mem_orbitLift_iff.mp hσ with ⟨s, ρ, hρ, rfl⟩
      rw [List.mem_toFinset, List.mem_map] at hρ
      obtain ⟨q, hq, rfl⟩ := hρ
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact (isHilbVert_swapAct hm s ((hfin_val q hq).2.2.2.2 i)).1
    · -- 2. Hilbert vertices
      intro σ' hσ' v hv
      rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases mem_orbitLift_iff.mp hσ with ⟨s, ρ, hρ, rfl⟩
      rw [List.mem_toFinset, List.mem_map] at hρ
      obtain ⟨q, hq, rfl⟩ := hρ
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact (isHilbVert_swapAct hm s ((hfin_val q hq).2.2.2.2 i)).2
    · -- 3. Linear independence
      intro σ' hσ'
      rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc u
      let e : σ ≃ σ.image castV :=
        { toFun := fun w ↦ ⟨castV w.1, Finset.mem_image_of_mem _ w.2⟩
          invFun := fun w ↦ ⟨(Finset.mem_image.mp w.2).choose,
            (Finset.mem_image.mp w.2).choose_spec.1⟩
          left_inv := fun w ↦ Subtype.ext
            (hcastV_inj (Finset.mem_image.mp (Finset.mem_image_of_mem castV w.2)).choose_spec.2)
          right_inv := fun w ↦ Subtype.ext (Finset.mem_image.mp w.2).choose_spec.2 }
      have h0 : ∑ w : σ, c (e w) • castZ w.1 = 0 := by
        ext j
        have hj := congrFun hc (Fin.cast (by omega) j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        rw [← hj]
        refine Fintype.sum_equiv e _ _ fun w ↦ ?_
        simp [e, castV, castZ_apply]
      have hzero := (Fintype.linearIndependent_iff.mp (hT0_li σ hσ)) _ h0
      have := hzero (e.symm u); rwa [e.apply_symm_apply] at this
    · -- 4. Span = modFourLattice (via det.natAbs = 2^(2*m))
      intro σ' hσ'
      rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
      rcases mem_orbitLift_iff.mp hσ with ⟨s, ρ, hρ, rfl⟩
      rw [List.mem_toFinset, List.mem_map] at hρ
      obtain ⟨q, hq, rfl⟩ := hρ
      let B : Fin (2 * m - 1 + 1) → Fin (2 * m - 1 + 1) → ℤ :=
        fun i ↦ castV (swapAct s (q.1 (Fin.cast (by omega) i)))
      have hB_img : Finset.univ.image B =
          ((Finset.univ.image q.1).image (swapAct s)).image castV := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, B]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, ⟨_, ⟨Fin.cast (by omega) i, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
          exact ⟨Fin.cast (by omega) i, by simp⟩
      rw [← hB_img]
      have hB_m4 : ∀ i, B i ∈ _root_.Matrix.modFourLattice (2 * m - 1) p := fun i ↦
        (isHilbVert_swapAct hm s ((hfin_val q hq).2.2.2.2 (Fin.cast (by omega) i))).1
      have hB_det : (_root_.Matrix.of B).det.natAbs = 2 ^ (2 * m - 1 + 1) := by
        let e : Fin (2 * m - 1 + 1) ≃ Fin (2 * m) := finCongr (by omega)
        have hsub :
            _root_.Matrix.of B = (_root_.Matrix.of q.1).submatrix e (e.trans (swapPerm s)) := by
          ext i j; rfl
        have hdet_sub : ((_root_.Matrix.of q.1).submatrix e (e.trans (swapPerm s))).det.natAbs =
            (_root_.Matrix.of q.1).det.natAbs := by
          have h1 : (_root_.Matrix.of q.1).submatrix e (e.trans (swapPerm s)) =
              ((_root_.Matrix.of q.1).submatrix id (swapPerm s)).submatrix e e := rfl
          rw [h1, _root_.Matrix.det_submatrix_equiv_self, ← _root_.Matrix.det_transpose]
          have h2 : ((_root_.Matrix.of q.1).submatrix id (swapPerm s))ᵀ =
              (_root_.Matrix.of q.1)ᵀ.submatrix (swapPerm s) id := rfl
          rw [h2, _root_.Matrix.det_permute, _root_.Matrix.det_transpose, Int.natAbs_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign (swapPerm s)) with h | h <;> simp [h]
        rw [hsub, hdet_sub, (hfin_val q hq).1, hfinal_ok q hq]
        congr 1; omega
      exact span_int_eq_modFour_of_det_natAbs ⟨m, by omega⟩ hB_m4 hB_det
    · -- 5. Covering
      ext y
      simp only [Set.mem_iUnion, exists_prop, T, Finset.mem_image]
      have hy_iff : y ∈ nonnegOrthant (2 * m - 1 + 1) ↔
          castR.symm y ∈ nonnegOrthant (2 * m) := by
        simp only [mem_nonnegOrthant_iff]
        constructor
        · intro h i; exact h (Fin.cast (by omega) i)
        · intro h i
          have := h (Fin.cast (by omega) i)
          simpa [castR] using this
      rw [hy_iff, ← hT0_cov]
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨_, ⟨σ, hσ, rfl⟩, hy⟩
        refine ⟨σ, hσ, ?_⟩
        rw [mem_finsetCone_iff] at hy ⊢
        obtain ⟨c, hc0, rfl⟩ := hy
        refine ⟨fun u ↦ c (castV u), fun u hu ↦ hc0 _ (Finset.mem_image_of_mem _ hu), ?_⟩
        rw [Finset.sum_image (fun a _ b _ h ↦ hcastV_inj h), map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul]; rfl
      · rintro ⟨σ, hσ, hy⟩
        refine ⟨σ.image castV, ⟨σ, hσ, rfl⟩, ?_⟩
        rw [mem_finsetCone_iff] at hy ⊢
        obtain ⟨c, hc0, hy_eq⟩ := hy
        refine ⟨fun v ↦ if h : ∃ u, castV u = v then c h.choose else 0, fun v hv ↦ ?_, ?_⟩
        · rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          have hex : ∃ w, castV w = castV u := ⟨u, rfl⟩
          simp only [hex, ↓reduceDIte, hcastV_inj hex.choose_spec]; exact hc0 u hu
        · rw [Finset.sum_image (fun a _ b _ h ↦ hcastV_inj h)]
          have hy2 := congrArg castR hy_eq
          rw [castR.apply_symm_apply] at hy2
          rw [hy2, map_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hex : ∃ w, castV w = castV u := ⟨u, rfl⟩
          simp only [hex, ↓reduceDIte, hcastV_inj hex.choose_spec, map_smul]; rfl
    · -- 6. Regularity
      let ω : (Fin (2 * m - 1 + 1) → ℤ) → ℝ := fun v ↦ ω₀ (v ∘ Fin.cast (by omega))
      refine ⟨ω, fun σ' hσ' ↦ ?_⟩
      rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
      obtain ⟨l₀, hl_eq, hl_lt⟩ := hω₀ σ hσ
      refine ⟨l₀.comp castR.symm.toLinearMap, fun v hv ↦ ?_, fun τ' hτ' v hv hv_not ↦ ?_⟩
      · rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hcomp : castR.symm (castZ (castV u)) = castZ u := rfl
        have hom : ω (castV u) = ω₀ u := rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomp, hom]
        exact hl_eq u hu
      · rcases Finset.mem_image.mp hτ' with ⟨τ, hτ, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hu_not : u ∉ σ := fun huσ ↦ hv_not (Finset.mem_image_of_mem _ huσ)
        have hcomp : castR.symm (castZ (castV u)) = castZ u := rfl
        have hom : ω (castV u) = ω₀ u := rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomp, hom]
        exact hl_lt τ hτ u hu hu_not

/-! ### Certified pulling triangulations for `(n, p) = (4, 1)` and `(6, 0)` -/

private def planOdd4 : List ((Fin 4 → ℤ) × List (Fin 4 → ℤ)) := [
  (![3, 1, 1, 1], [
    ![1, 1, 0, 1]
  ]),
  (![1, 1, 3, 1], [
    ![0, 1, 1, 1], ![-1, 2, 1, 0], ![-1, 0, 1, 2]
  ]),
  (![2, 0, 2, 0], [
    ![2, -2, 2, 0], ![2, -2, 2, -2], ![2, 0, 2, -2],
    ![1, 0, 1, 0], ![1, 0, 1, 0]
  ])
]

private def planEven6 : List ((Fin 6 → ℤ) × List (Fin 6 → ℤ)) := [
  (![3, 1, 1, 1, 1, 1], [
    ![1, 1, 0, 1, 0, 1]
  ]),
  (![1, 1, 3, 1, 1, 1], [
    ![0, 1, 1, 1, 0, 1], ![-1, 2, 1, 0, 0, 0],
    ![-1, 0, 1, 2, 0, 0], ![-1, 0, 1, 0, 0, 2]
  ]),
  (![1, 1, 1, 1, 3, 1], [
    ![0, 2, -1, 0, 1, 0], ![0, 1, 0, 1, 1, 1],
    ![0, 0, -1, 2, 1, 0], ![0, 0, -1, 0, 1, 2],
    ![-1, 2, 0, 0, 1, 0], ![-1, 0, 0, 2, 1, 0],
    ![-1, 0, 0, 0, 1, 2]
  ]),
  (![2, 0, 2, 0, 0, 0], [
    ![2, -2, 2, 0, 0, 0], ![2, -4, 2, 0, 2, 0],
    ![2, 0, 2, -4, 2, 0], ![2, -2, 2, -2, 0, -2],
    ![2, 0, 2, 0, 2, -4], ![2, 0, 2, -2, 0, 0],
    ![2, 0, 2, 0, 0, -2], ![1, 0, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 0, 0]
  ]),
  (![2, 0, 0, 0, 2, 0], [
    ![2, -2, 1, 0, 1, 0], ![2, -2, 0, 0, 2, 0],
    ![2, 0, 0, -2, 2, 0], ![2, -2, 0, -2, 2, -2],
    ![2, 0, 0, 0, 2, -2], ![2, 0, 1, -2, 1, 0],
    ![2, 0, 1, 0, 1, -2], ![2, 0, -1, 0, 1, 0],
    ![1, 0, 0, 0, 1, 0], ![2, 0, -1, 0, 1, 0],
    ![1, 0, 0, 0, 1, 0], ![2, 0, -1, 0, 1, 0],
    ![1, 0, 0, 0, 1, 0]
  ]),
  (![0, 0, 2, 0, 2, 0], [
    ![0, 0, 1, 0, 1, 0], ![0, -2, 2, 0, 2, 0],
    ![0, 0, 2, -2, 2, 0], ![0, -2, 2, -2, 2, -2],
    ![0, 0, 2, 0, 2, -2], ![0, 0, 1, 0, 1, 0],
    ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 1, 0],
    ![-2, 0, 2, 0, 2, 0], ![-2, 0, 2, 0, 2, 0],
    ![0, 0, 1, 0, 1, 0], ![-2, 0, 2, 0, 2, 0],
    ![-2, 0, 2, 0, 2, 0], ![0, 0, 1, 0, 1, 0],
    ![-2, 0, 2, 0, 2, 0], ![-2, 0, 2, 0, 2, 0]
  ])
]

/-- Existence of a regular unimodular Hilbert triangulation of `nonnegOrthant 4` with respect to
the lattice `modFourLattice 3 1` (`(n, p) = (4, 1)`), certified via orbit pulling. -/
theorem modFour_odd4_spec :
    ∃ T : Finset (Finset (Fin 4 → ℤ)),
      (∀ σ ∈ T, (σ : Set (Fin 4 → ℤ)) ⊆ (modFourLattice 3 1 : Set (Fin 4 → ℤ))) ∧
      (∀ σ ∈ T, ∀ v ∈ σ, v ≠ 0 ∧ (fun i ↦ (v i : ℝ)) ∈ nonnegOrthant 4 ∧
        ∀ u ∈ modFourLattice 3 1, ∀ w ∈ modFourLattice 3 1,
          (fun i ↦ (u i : ℝ)) ∈ nonnegOrthant 4 →
          (fun i ↦ (w i : ℝ)) ∈ nonnegOrthant 4 →
          v = u + w → u = 0 ∨ w = 0) ∧
      (∀ σ ∈ T, LinearIndependent ℝ (fun v : σ ↦ fun i ↦ (v.1 i : ℝ))) ∧
      (∀ σ ∈ T,
        (Submodule.span ℤ (σ : Set (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) =
          (modFourLattice 3 1 : Set (Fin 4 → ℤ))) ∧
      ((⋃ σ ∈ T, finsetCone σ) = nonnegOrthant 4) ∧
      (∃ ω : (Fin 4 → ℤ) → ℝ, ∀ σ ∈ T,
        ∃ l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ,
          (∀ v ∈ σ, l (fun i ↦ (v i : ℝ)) = ω v) ∧
          (∀ τ ∈ T, ∀ v ∈ τ, v ∉ σ → l (fun i ↦ (v i : ℝ)) < ω v)) :=
  runPlan_sound (m := 2) (p := 1) (by decide) (by decide) planOdd4 (by decide) (by decide)

/-- Existence of a regular unimodular Hilbert triangulation of `nonnegOrthant 6` with respect to
the lattice `modFourLattice 5 0` (`(n, p) = (6, 0)`), certified via orbit pulling. -/
theorem modFour_even6_spec :
    ∃ T : Finset (Finset (Fin 6 → ℤ)),
      (∀ σ ∈ T, (σ : Set (Fin 6 → ℤ)) ⊆ (modFourLattice 5 0 : Set (Fin 6 → ℤ))) ∧
      (∀ σ ∈ T, ∀ v ∈ σ, v ≠ 0 ∧ (fun i ↦ (v i : ℝ)) ∈ nonnegOrthant 6 ∧
        ∀ u ∈ modFourLattice 5 0, ∀ w ∈ modFourLattice 5 0,
          (fun i ↦ (u i : ℝ)) ∈ nonnegOrthant 6 →
          (fun i ↦ (w i : ℝ)) ∈ nonnegOrthant 6 →
          v = u + w → u = 0 ∨ w = 0) ∧
      (∀ σ ∈ T, LinearIndependent ℝ (fun v : σ ↦ fun i ↦ (v.1 i : ℝ))) ∧
      (∀ σ ∈ T,
        (Submodule.span ℤ (σ : Set (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) =
          (modFourLattice 5 0 : Set (Fin 6 → ℤ))) ∧
      ((⋃ σ ∈ T, finsetCone σ) = nonnegOrthant 6) ∧
      (∃ ω : (Fin 6 → ℤ) → ℝ, ∀ σ ∈ T,
        ∃ l : (Fin 6 → ℝ) →ₗ[ℝ] ℝ,
          (∀ v ∈ σ, l (fun i ↦ (v i : ℝ)) = ω v) ∧
          (∀ τ ∈ T, ∀ v ∈ τ, v ∉ σ → l (fun i ↦ (v i : ℝ)) < ω v)) :=
  runPlan_sound (m := 3) (p := 0) (by decide) (by decide) planEven6 (by decide) (by decide)

end PaperLib.Matrix
