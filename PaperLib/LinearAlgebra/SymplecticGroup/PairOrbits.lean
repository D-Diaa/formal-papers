module

public import PaperLib.LinearAlgebra.SymplecticGroup.Card
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.LinearAlgebra.Matrix.Action
public import TauCeti.GroupTheory.GroupAction.Burnside

import PaperLib.LinearAlgebra.SymplecticGroup.TransvectionGen
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.SymplecticGroup.BlockSucc

/-!
# Orbits of Finite Symplectic Groups on Vectors and Pairs over $\mathbb{F}_2$

This module classifies the orbits of the matrix symplectic group `Matrix.symplecticGroup` on
vectors and ordered pairs of vectors over the binary field `ZMod 2`, and applies Burnside's lemma
to evaluate the first and second moments of fixed-point counts.

## Main declarations

- `Matrix.SymplecticGroup.symplecticGroup_smul_eq_mulVec`: identification of the canonical
  submonoid action of `Matrix.symplecticGroup (Fin n) K` on `(Fin n ⊕ Fin n) → K` with `mulVec`.
- `Matrix.SymplecticGroup.exists_symplecticGroup_mulVec_eq_iff`: orbit equivalence for single
  vectors over any field `K` (`u` and `v` lie in the same orbit iff `u = 0 ↔ v = 0`).
- `Matrix.SymplecticGroup.exists_symplecticGroup_mulVec_prod_eq_iff`: orbit equivalence for
  ordered pairs `(u₁, v₁)` and `(u₂, v₂)` over `ZMod 2` in terms of the four invariants `u = 0`,
  `v = 0`, `u = v`, and `stdSympForm n (ZMod 2) u v`.
- `Matrix.SymplecticGroup.natCard_orbits_symplecticGroup_zmodTwo`: exact count of orbits on
  `(Fin n ⊕ Fin n) → ZMod 2` (`1` if `n = 0`, else `2`).
- `Matrix.SymplecticGroup.natCard_orbits_symplecticGroup_zmodTwo_prod`: exact count of orbits on
  `((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n) → ZMod 2)` (`1` if `n = 0`, `5` if `n = 1`, else
  `6`).
- `Matrix.SymplecticGroup.sum_card_fixedBy_symplecticGroup_zmodTwo`,
  `Matrix.SymplecticGroup.sum_card_fixedBy_sq_symplecticGroup_zmodTwo`: first and second moments
  of fixed-point cardinalities over `Matrix.symplecticGroup (Fin n) (ZMod 2)` via Burnside's
  lemma.
-/

public section

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

/-! ### Part 1: Canonical Action and Single-Vector Orbits -/

section SingleVectorOrbits

/-- The canonical left action of `Matrix.symplecticGroup (Fin n) K` on `(Fin n ⊕ Fin n) → K`
is left matrix-vector multiplication `mulVec`. -/
theorem symplecticGroup_smul_eq_mulVec {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix.symplecticGroup (Fin n) K) (v : (Fin n ⊕ Fin n) → K) :
    A • v = (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v :=
  rfl

private lemma mulVec_symplecticGroup_eq_iff_eq {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix.symplecticGroup (Fin n) K) (u v : (Fin n ⊕ Fin n) → K) :
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ u =
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v ↔
      u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := congrArg
    (((A⁻¹ : Matrix.symplecticGroup (Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
    Submonoid.coe_one, Matrix.one_mulVec] using h1

/-- Two vectors in `(Fin n ⊕ Fin n) → K` over a field `K` lie in the same orbit of
`Matrix.symplecticGroup (Fin n) K` if and only if both are zero or both are nonzero. -/
theorem exists_symplecticGroup_mulVec_eq_iff {n : ℕ} {K : Type*} [Field K]
    (u v : (Fin n ⊕ Fin n) → K) :
    (∃ A : Matrix.symplecticGroup (Fin n) K,
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ u = v) ↔
      (u = 0 ↔ v = 0) := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨fun hu ↦ by rw [hu, Matrix.mulVec_zero], fun hv ↦ ?_⟩
    rw [← Matrix.mulVec_zero (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)] at hv
    exact (mulVec_symplecticGroup_eq_iff_eq A u 0).mp hv
  · intro huv
    by_cases hu : u = 0
    · exact ⟨1, by rw [hu, huv.mp hu, Submonoid.coe_one, Matrix.one_mulVec]⟩
    · have hv : v ≠ 0 := fun hv0 ↦ hu (huv.mpr hv0)
      obtain ⟨A, -, hA⟩ := exists_mem_transvectionSubgroup_mulVec_eq hu hv
      exact ⟨A, hA⟩

/-- The number of orbits of `Matrix.symplecticGroup (Fin n) (ZMod 2)` on
`(Fin n ⊕ Fin n) → ZMod 2` is `1` when `n = 0` and `2` when `n ≥ 1`. -/
theorem natCard_orbits_symplecticGroup_zmodTwo (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Matrix.symplecticGroup (Fin n) (ZMod 2))
      ((Fin n ⊕ Fin n) → ZMod 2)) = if n = 0 then 1 else 2 := by
  classical
  cases n with
  | zero =>
    simp only [↓reduceIte]
    have : Subsingleton ((Fin 0 ⊕ Fin 0) → ZMod 2) :=
      ⟨fun u v ↦ funext fun x ↦ isEmptyElim x⟩
    let _ : Unique (MulAction.orbitRel.Quotient (Matrix.symplecticGroup (Fin 0) (ZMod 2))
        ((Fin 0 ⊕ Fin 0) → ZMod 2)) :=
      { default := Quotient.mk _ 0
        uniq := fun q ↦ Quotient.inductionOn' q fun x ↦ by
          rw [Subsingleton.elim x 0] }
    exact Nat.card_unique
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    let e₀ : (Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2 := Pi.single (Sum.inl 0) 1
    have he₀ : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrFun h (Sum.inl 0)
      simp [e₀] at h0
    let f : MulAction.orbitRel.Quotient (Matrix.symplecticGroup (Fin (m + 1)) (ZMod 2))
        ((Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2) ≃ Bool :=
      { toFun := Quotient.lift (fun v ↦ decide (v = 0)) fun u v huv ↦ by
          obtain ⟨A, hA⟩ := MulAction.orbitRel_apply.mp huv
          have hiff : (u = 0 ↔ v = 0) :=
            (exists_symplecticGroup_mulVec_eq_iff v u).mp ⟨A, hA⟩ |>.symm
          simp [hiff]
        invFun := fun b ↦ if b then Quotient.mk _ 0 else Quotient.mk _ e₀
        left_inv := fun q ↦ Quotient.inductionOn' q fun v ↦ by
          by_cases hv : v = 0
          · subst hv; dsimp; simp
          · change (if decide (v = 0) then Quotient.mk _ 0 else Quotient.mk _ e₀) =
              Quotient.mk _ v
            simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
            apply Quotient.sound
            change MulAction.orbitRel (Matrix.symplecticGroup (Fin (m + 1)) (ZMod 2))
              ((Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2) e₀ v
            rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
            simp_rw [symplecticGroup_smul_eq_mulVec]
            exact (exists_symplecticGroup_mulVec_eq_iff v e₀).mpr ⟨fun h ↦ (hv h).elim,
              fun h ↦ (he₀ h).elim⟩
        right_inv := fun b ↦ by cases b <;> simp [he₀] }
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_bool]

end SingleVectorOrbits

/-! ### Part 2: Pair Orbits over `ZMod 2` -/

section PairOrbits

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma stdSympForm_zero_left {n : ℕ} {K : Type*} [CommRing K]
    (v : (Fin n ⊕ Fin n) → K) : stdSympForm n K 0 v = 0 := by
  rw [stdSympForm_def, zero_dotProduct]

private lemma stdSympForm_zero_right {n : ℕ} {K : Type*} [CommRing K]
    (u : (Fin n ⊕ Fin n) → K) : stdSympForm n K u 0 = 0 := by
  rw [stdSympForm_def, Matrix.mulVec_zero, dotProduct_zero]

private lemma stdSympForm_single_inl {n : ℕ} {K : Type*} [CommRing K]
    (i : Fin n) (v : (Fin n ⊕ Fin n) → K) :
    stdSympForm n K (Pi.single (Sum.inl i) 1) v = -v (Sum.inr i) := by
  rw [stdSympForm_def, single_dotProduct, one_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  simp [Matrix.J, Matrix.one_apply]

private lemma stdSympForm_single_inr_single_inl {n : ℕ} {K : Type*} [CommRing K]
    (i j : Fin n) :
    stdSympForm n K (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inl j) 1) =
      if i = j then 1 else 0 := by
  rw [stdSympForm_def, single_dotProduct, one_mul, Matrix.mulVec_single_one]
  simp only [Matrix.J]
  split_ifs with h <;> simp [h]

private lemma stdSympForm_one_zmodTwo_eq_one_of_ne {u v : (Fin 1 ⊕ Fin 1) → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    stdSympForm 1 (ZMod 2) u v = 1 := by
  have hu' : u = Sum.elim (fun _ ↦ u (Sum.inl 0)) (fun _ ↦ u (Sum.inr 0)) := by
    ext x; rcases x with i | i <;> rw [Subsingleton.elim i 0] <;> simp
  have hv' : v = Sum.elim (fun _ ↦ v (Sum.inl 0)) (fun _ ↦ v (Sum.inr 0)) := by
    ext x; rcases x with i | i <;> rw [Subsingleton.elim i 0] <;> simp
  have hu_ne : u (Sum.inl 0) ≠ 0 ∨ u (Sum.inr 0) ≠ 0 := by
    by_contra! h
    apply hu; ext x; rcases x with i | i <;> rw [Subsingleton.elim i 0]
    exacts [h.1, h.2]
  have hv_ne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
    by_contra! h
    apply hv; ext x; rcases x with i | i <;> rw [Subsingleton.elim i 0]
    exacts [h.1, h.2]
  have huv_ne : u (Sum.inl 0) ≠ v (Sum.inl 0) ∨ u (Sum.inr 0) ≠ v (Sum.inr 0) := by
    by_contra! h
    apply huv; ext x; rcases x with i | i <;> rw [Subsingleton.elim i 0]
    exacts [h.1, h.2]
  rw [hu', hv', stdSympForm_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
    Fin.sum_univ_one, Fin.isValue, ↓reduceIte, zero_mul, add_zero, zero_add, Sum.elim_inl,
    Sum.elim_inr]
  revert hu_ne hv_ne huv_ne
  generalize u (Sum.inl 0) = a
  generalize u (Sum.inr 0) = b
  generalize v (Sum.inl 0) = c
  generalize v (Sum.inr 0) = d
  revert a b c d
  decide

/-- Elementary block-diagonal symplectic shear matrix mapping `e_i ↦ e_i + e_j` and fixing `e_j`
for distinct indices `i ≠ j`. -/
private def blockShearMatrix {n : ℕ} {K : Type*} [CommRing K] (i j : Fin n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks (1 + Matrix.single j i 1) 0 0 (1 - Matrix.single i j 1)

private lemma blockShearMatrix_mem {n : ℕ} {K : Type*} [CommRing K] {i j : Fin n}
    (hij : i ≠ j) :
    blockShearMatrix i j ∈ Matrix.symplecticGroup (Fin n) K := by
  rw [blockShearMatrix, _root_.SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_single]
  have hsq : Matrix.single i j (1 : K) * Matrix.single i j 1 = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk; simp [Matrix.single_apply, hij.symm]
    · simp [Matrix.single_apply, Ne.symm hk]
  calc
    (1 + Matrix.single i j (1 : K)) * (1 - Matrix.single i j 1)
        = (1 - Matrix.single i j 1) + (Matrix.single i j 1 -
            Matrix.single i j 1 * Matrix.single i j 1) := by
          rw [add_mul, one_mul, mul_sub, mul_one]
    _ = 1 := by rw [hsq, sub_zero, sub_add_cancel]

private lemma blockShearMatrix_mulVec_single_inl_same {n : ℕ} {K : Type*} [CommRing K]
    {i j : Fin n} (hij : i ≠ j) :
    (blockShearMatrix i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
        Pi.single (Sum.inl j) 1 =
      Pi.single (Sum.inl j) 1 := by
  rw [Matrix.mulVec_single_one]
  ext x
  rcases x with r | r
  · simp [blockShearMatrix, Matrix.one_apply, hij, Pi.single_apply, eq_comm]
  · simp [blockShearMatrix]

private lemma blockShearMatrix_mulVec_single_inl_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (blockShearMatrix i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ
        (Pi.single (Sum.inl i) 1 + Pi.single (Sum.inl j) 1) =
      Pi.single (Sum.inl i) 1 := by
  have h1 : (blockShearMatrix i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ
      Pi.single (Sum.inl i) 1 = Pi.single (Sum.inl i) 1 + Pi.single (Sum.inl j) 1 := by
    rw [Matrix.mulVec_single_one]
    ext x
    rcases x with r | r
    · rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
      change (1 + Matrix.single j i (1 : ZMod 2)) r i =
        (if Sum.inl r = Sum.inl i then (1 : ZMod 2) else 0) +
          (if Sum.inl r = Sum.inl j then (1 : ZMod 2) else 0)
      rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      simp only [Sum.inl.injEq]
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exact (hij (hri.symm.trans hrj)).elim
      · subst hri; simp [hrj, Ne.symm hrj]
      · subst hrj; simp [hri]
      · simp [hri, hrj, Ne.symm hrj]
    · simp [blockShearMatrix]
  rw [Matrix.mulVec_add, h1, blockShearMatrix_mulVec_single_inl_same hij]
  ext x
  simp only [Pi.add_apply]
  have hz : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [add_assoc, hz, add_zero]

private lemma exists_symplecticGroup_mulVec_eq_canon_pair {m : ℕ}
    {u v : (Fin (m + 2) ⊕ Fin (m + 2)) → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hω : stdSympForm (m + 2) (ZMod 2) u v = 0) :
    ∃ A : Matrix.symplecticGroup (Fin (m + 2)) (ZMod 2),
      (A : Matrix (Fin (m + 2) ⊕ Fin (m + 2)) (Fin (m + 2) ⊕ Fin (m + 2)) (ZMod 2)) *ᵥ u =
        Pi.single (Sum.inl (Fin.last (m + 1))) 1 ∧
      (A : Matrix (Fin (m + 2) ⊕ Fin (m + 2)) (Fin (m + 2) ⊕ Fin (m + 2)) (ZMod 2)) *ᵥ v =
        Pi.single (Sum.inl (0 : Fin (m + 2))) 1 := by
  let Mat := Matrix (Fin (m + 2) ⊕ Fin (m + 2)) (Fin (m + 2) ⊕ Fin (m + 2)) (ZMod 2)
  let i : Fin (m + 2) := 0
  let j : Fin (m + 2) := Fin.last (m + 1)
  have hij : i ≠ j := by
    intro h
    have hv0 := congrArg Fin.val h
    simp [i, j] at hv0
  let ej : (Fin (m + 2) ⊕ Fin (m + 2)) → ZMod 2 := Pi.single (Sum.inl j) 1
  let ei : (Fin (m + 2) ⊕ Fin (m + 2)) → ZMod 2 := Pi.single (Sum.inl i) 1
  have hej : ej ≠ 0 := fun h ↦ by
    have h0 := congrFun h (Sum.inl j); simp [ej] at h0
  obtain ⟨A₁, hA₁u⟩ := (exists_symplecticGroup_mulVec_eq_iff u ej).mpr
    ⟨fun h ↦ (hu h).elim, fun h ↦ (hej h).elim⟩
  let v₁ : (Fin (m + 2) ⊕ Fin (m + 2)) → ZMod 2 := (A₁ : Mat) *ᵥ v
  have hv₁_ne0 : v₁ ≠ 0 := by
    intro hv₁0
    apply hv
    rw [← Matrix.mulVec_zero (A₁ : Mat)] at hv₁0
    exact (mulVec_symplecticGroup_eq_iff_eq A₁ v 0).mp hv₁0
  have hv₁_nej : v₁ ≠ ej := by
    intro hv₁j
    apply huv
    rw [← hA₁u] at hv₁j
    exact ((mulVec_symplecticGroup_eq_iff_eq A₁ u v).mp hv₁j.symm)
  have hω₁ : stdSympForm (m + 2) (ZMod 2) ej v₁ = 0 := by
    rw [← hA₁u]
    change stdSympForm (m + 2) (ZMod 2) ((A₁ : Mat) *ᵥ u) ((A₁ : Mat) *ᵥ v) = 0
    rw [stdSympForm_mulVec, hω]
  have hv₁_inr : v₁ (Sum.inr j) = 0 := by
    rw [stdSympForm_single_inl, neg_eq_zero] at hω₁
    exact hω₁
  let e := TauCeti.finSuccSumFinSuccEquiv (m + 1)
  let w : (Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2 := fun x ↦ v₁ (e.symm (Sum.inl x))
  let c : ZMod 2 := v₁ (Sum.inl j)
  have hw_ne0 : w ≠ 0 := by
    intro hw0
    rcases zmodTwo_eq_zero_or_one c with hc | hc
    · apply hv₁_ne0
      ext x
      rw [← e.symm_apply_apply x]
      rcases e x with y | y
      · exact congrFun hw0 y
      · rcases y with y | y
        · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inr_inl]; exact hc
        · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inr_inr]; exact hv₁_inr
    · apply hv₁_nej
      ext x
      rw [← e.symm_apply_apply x]
      rcases e x with y | y
      · have hwy : w y = 0 := congrFun hw0 y
        have hne : e.symm (Sum.inl y) ≠ Sum.inl j := by
          rw [← TauCeti.finSuccSumFinSuccEquiv_symm_inr_inl (m + 1) 0]
          exact e.symm.injective.ne Sum.inl_ne_inr
        simpa [ej, w, Pi.single_eq_of_ne hne] using hwy
      · rcases y with y | y
        · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inr_inl]; simpa [ej, j, c] using hc
        · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inr_inr]
          have hne : (Sum.inr j : Fin (m + 2) ⊕ Fin (m + 2)) ≠ Sum.inl j := Sum.inr_ne_inl
          simpa [ej, Pi.single_eq_of_ne hne] using hv₁_inr
  let e₀ : (Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2 := Pi.single (Sum.inl 0) 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h (Sum.inl 0); simp [e₀] at h0
  obtain ⟨B, hBw⟩ := (exists_symplecticGroup_mulVec_eq_iff w e₀).mpr
    ⟨fun h ↦ (hw_ne0 h).elim, fun h ↦ (he₀ h).elim⟩
  let A₂ : Matrix.symplecticGroup (Fin (m + 2)) (ZMod 2) :=
    TauCeti.symplecticBlockSucc (m + 1) (ZMod 2) B
  have hA₂_ej : (A₂ : Mat) *ᵥ ej = ej := by
    have hfix := (TauCeti.exists_symplecticBlockSucc_eq_iff_mulVec_single (m + 1)
      (ZMod 2) A₂).mp ⟨B, rfl⟩
    exact hfix.1
  have hA₂_v₁ : (A₂ : Mat) *ᵥ v₁ = ei + c • ej := by
    ext x
    rw [← e.symm_apply_apply x]
    rcases e x with y | y
    · rw [show (A₂ : Mat) = Matrix.sumBlockSucc
          (B : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) (ZMod 2)) from
        TauCeti.coe_symplecticBlockSucc (m + 1) (ZMod 2) B]
      rw [Matrix.sumBlockSucc_mulVec_symm_inl]
      have hwy := congrFun hBw y
      change ((B : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1))
        (ZMod 2)) *ᵥ w) y = e₀ y at hwy
      rw [hwy]
      have hne_ej : e.symm (Sum.inl y) ≠ Sum.inl j := by
        rw [← TauCeti.finSuccSumFinSuccEquiv_symm_inr_inl (m + 1) 0]
        exact e.symm.injective.ne Sum.inl_ne_inr
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ei, ej, e₀,
        Pi.single_eq_of_ne hne_ej, mul_zero, add_zero]
      rcases y with k | k
      · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inl_inl]
        by_cases hk : k = 0
        · subst hk; simp [i]
        · have hk' : k.castSucc ≠ i :=
            fun h ↦ hk (Fin.ext (by simpa [i] using congrArg Fin.val h))
          simp [hk, hk']
      · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inl_inr]
        simp
    · rw [show (A₂ : Mat) = Matrix.sumBlockSucc
          (B : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) (ZMod 2)) from
        TauCeti.coe_symplecticBlockSucc (m + 1) (ZMod 2) B]
      rw [Matrix.sumBlockSucc_mulVec_symm_inr]
      rcases y with y | y
      · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inr_inl]
        dsimp only [ei, ej, c]
        rw [show Fin.last (m + 1) = j from rfl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (fun h ↦ hij (Sum.inl.inj h).symm), Pi.single_eq_same,
          mul_one, zero_add]
      · rw [TauCeti.finSuccSumFinSuccEquiv_symm_inr_inr]
        simpa [ei, ej] using hv₁_inr
  rcases zmodTwo_eq_zero_or_one c with hc | hc
  · refine ⟨A₂ * A₁, ?_, ?_⟩
    · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hA₁u, hA₂_ej]
    · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      change (A₂ : Mat) *ᵥ v₁ = ei
      rw [hA₂_v₁, hc, zero_smul, add_zero]
  · let S : Matrix.symplecticGroup (Fin (m + 2)) (ZMod 2) :=
      ⟨blockShearMatrix i j, blockShearMatrix_mem hij⟩
    refine ⟨S * (A₂ * A₁), ?_, ?_⟩
    · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec, hA₁u, hA₂_ej]
      exact blockShearMatrix_mulVec_single_inl_same hij
    · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec]
      change (S : Mat) *ᵥ ((A₂ : Mat) *ᵥ v₁) = ei
      rw [hA₂_v₁, hc, one_smul]
      exact blockShearMatrix_mulVec_single_inl_add hij

/-- Two ordered pairs `(u₁, v₁)` and `(u₂, v₂)` in `((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n)
→ ZMod 2)` lie in the same orbit of `Matrix.symplecticGroup (Fin n) (ZMod 2)` if and only if
they share the four invariants `(u = 0)`, `(v = 0)`, `(u = v)`, and `stdSympForm n (ZMod 2) u v`.
-/
theorem exists_symplecticGroup_mulVec_prod_eq_iff {n : ℕ}
    (u₁ v₁ u₂ v₂ : (Fin n ⊕ Fin n) → ZMod 2) :
    (∃ A : Matrix.symplecticGroup (Fin n) (ZMod 2),
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ u₁ = u₂ ∧
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ v₁ = v₂) ↔
      (u₁ = 0 ↔ u₂ = 0) ∧ (v₁ = 0 ↔ v₂ = 0) ∧ (u₁ = v₁ ↔ u₂ = v₂) ∧
        stdSympForm n (ZMod 2) u₁ v₁ = stdSympForm n (ZMod 2) u₂ v₂ := by
  constructor
  · rintro ⟨A, hu, hv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (exists_symplecticGroup_mulVec_eq_iff u₁ u₂).mp ⟨A, hu⟩
    · exact (exists_symplecticGroup_mulVec_eq_iff v₁ v₂).mp ⟨A, hv⟩
    · rw [← hu, ← hv, mulVec_symplecticGroup_eq_iff_eq]
    · rw [← hu, ← hv, stdSympForm_mulVec]
  · rintro ⟨hu0, hv0, huv, homega⟩
    by_cases hu1 : u₁ = 0
    · have hu2 : u₂ = 0 := hu0.mp hu1
      obtain ⟨A, hAv⟩ := (exists_symplecticGroup_mulVec_eq_iff v₁ v₂).mpr hv0
      exact ⟨A, by rw [hu1, hu2, Matrix.mulVec_zero], hAv⟩
    · have hu2 : u₂ ≠ 0 := fun h ↦ hu1 (hu0.mpr h)
      by_cases hv1 : v₁ = 0
      · have hv2 : v₂ = 0 := hv0.mp hv1
        obtain ⟨A, hAu⟩ := (exists_symplecticGroup_mulVec_eq_iff u₁ u₂).mpr hu0
        exact ⟨A, hAu, by rw [hv1, hv2, Matrix.mulVec_zero]⟩
      · have hv2 : v₂ ≠ 0 := fun h ↦ hv1 (hv0.mpr h)
        by_cases huv1 : u₁ = v₁
        · have huv2 : u₂ = v₂ := huv.mp huv1
          obtain ⟨A, hAu⟩ := (exists_symplecticGroup_mulVec_eq_iff u₁ u₂).mpr hu0
          exact ⟨A, hAu, by rw [← huv1, ← huv2, hAu]⟩
        · have huv2 : u₂ ≠ v₂ := fun h ↦ huv1 (huv.mpr h)
          rcases zmodTwo_eq_zero_or_one (stdSympForm n (ZMod 2) u₁ v₁) with hω | hω
          · have hω2 : stdSympForm n (ZMod 2) u₂ v₂ = 0 := homega.symm.trans hω
            rcases n with _ | _ | m
            · exact (hu1 (funext fun x ↦ isEmptyElim x)).elim
            · exact absurd hω (by
                rw [stdSympForm_one_zmodTwo_eq_one_of_ne hu1 hv1 huv1]; decide)
            · obtain ⟨A₁, hA₁u, hA₁v⟩ :=
                exists_symplecticGroup_mulVec_eq_canon_pair hu1 hv1 huv1 hω
              obtain ⟨A₂, hA₂u, hA₂v⟩ :=
                exists_symplecticGroup_mulVec_eq_canon_pair hu2 hv2 huv2 hω2
              refine ⟨A₂⁻¹ * A₁, ?_, ?_⟩
              · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hA₁u, ← hA₂u,
                  Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
                  Submonoid.coe_one, Matrix.one_mulVec]
              · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hA₁v, ← hA₂v,
                  Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
                  Submonoid.coe_one, Matrix.one_mulVec]
          · have hω2 : stdSympForm n (ZMod 2) u₂ v₂ = 1 := homega.symm.trans hω
            obtain ⟨t₁, -, ht₁u⟩ := exists_mem_transvectionSubgroup_mulVec_eq hu1 hu2
            have hω' : stdSympForm n (ZMod 2) u₂ ((t₁ : Matrix _ _ (ZMod 2)) *ᵥ v₁) = 1 := by
              rw [← ht₁u, stdSympForm_mulVec, hω]
            obtain ⟨t₂, -, ht₂u, ht₂v⟩ :=
              exists_mem_transvectionSubgroup_mulVec_eq_of_stdSympForm_eq_one hω' hω2
            refine ⟨t₂ * t₁, ?_, ?_⟩
            · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ht₁u, ht₂u]
            · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ht₂v]

private noncomputable def pairOrbitClass (n : ℕ)
    (p : ((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n) → ZMod 2)) : Fin 6 :=
  if p.1 = 0 ∧ p.2 = 0 then 0
  else if p.1 = 0 then 1
  else if p.2 = 0 then 2
  else if p.1 = p.2 then 3
  else if stdSympForm n (ZMod 2) p.1 p.2 = 1 then 4
  else 5

private lemma pairOrbitClass_eq_iff {n : ℕ}
    (p₁ p₂ : ((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n) → ZMod 2)) :
    pairOrbitClass n p₁ = pairOrbitClass n p₂ ↔
      (p₁.1 = 0 ↔ p₂.1 = 0) ∧ (p₁.2 = 0 ↔ p₂.2 = 0) ∧ (p₁.1 = p₁.2 ↔ p₂.1 = p₂.2) ∧
        stdSympForm n (ZMod 2) p₁.1 p₁.2 = stdSympForm n (ZMod 2) p₂.1 p₂.2 := by
  classical
  rcases p₁ with ⟨u₁, v₁⟩
  rcases p₂ with ⟨u₂, v₂⟩
  have h01 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := fun x hx ↦ (zmodTwo_eq_zero_or_one x).resolve_right hx
  constructor
  · intro h
    dsimp only [pairOrbitClass] at h
    split_ifs at h
    all_goals try exact absurd h (by decide)
    all_goals simp_all [stdSympForm_zero_left, stdSympForm_zero_right, stdSympForm_self, eq_comm]
  · rintro ⟨hu0, hv0, huv, homega⟩
    simp only [pairOrbitClass, hu0, hv0, huv, homega]

private lemma orbitRel_prod_iff_pairOrbitClass {n : ℕ}
    (p₁ p₂ : ((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n) → ZMod 2)) :
    MulAction.orbitRel (Matrix.symplecticGroup (Fin n) (ZMod 2))
        (((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n) → ZMod 2)) p₁ p₂ ↔
      pairOrbitClass n p₁ = pairOrbitClass n p₂ := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  have hprod : (∃ A : Matrix.symplecticGroup (Fin n) (ZMod 2), A • p₂ = p₁) ↔
      ∃ A : Matrix.symplecticGroup (Fin n) (ZMod 2),
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ p₂.1 = p₁.1 ∧
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) *ᵥ p₂.2 = p₁.2 := by
    refine exists_congr fun A ↦ ?_
    exact Prod.ext_iff
  rw [hprod, exists_symplecticGroup_mulVec_prod_eq_iff, pairOrbitClass_eq_iff]
  tauto

/-- The number of orbits of `Matrix.symplecticGroup (Fin n) (ZMod 2)` on pairs of vectors in
`((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n) → ZMod 2)` is `1` for `n = 0`, `5` for `n = 1`,
and `6` for `n ≥ 2`. -/
theorem natCard_orbits_symplecticGroup_zmodTwo_prod (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Matrix.symplecticGroup (Fin n) (ZMod 2))
      (((Fin n ⊕ Fin n) → ZMod 2) × ((Fin n ⊕ Fin n) → ZMod 2))) =
      if n = 0 then 1 else if n = 1 then 5 else 6 := by
  classical
  rcases n with _ | _ | m
  · simp only [↓reduceIte]
    have : Subsingleton ((Fin 0 ⊕ Fin 0) → ZMod 2) :=
      ⟨fun u v ↦ funext fun x ↦ isEmptyElim x⟩
    let _ : Unique (MulAction.orbitRel.Quotient (Matrix.symplecticGroup (Fin 0) (ZMod 2))
        (((Fin 0 ⊕ Fin 0) → ZMod 2) × ((Fin 0 ⊕ Fin 0) → ZMod 2))) :=
      { default := Quotient.mk _ (0, 0)
        uniq := fun q ↦ Quotient.inductionOn' q fun p ↦ by
          rw [Subsingleton.elim p (0, 0)] }
    exact Nat.card_unique
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    let V := (Fin 1 ⊕ Fin 1) → ZMod 2
    let G := Matrix.symplecticGroup (Fin 1) (ZMod 2)
    let e : V := Pi.single (Sum.inl 0) 1
    let f : V := Pi.single (Sum.inr 0) 1
    have he : e ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [e, V] using (congrFun h (Sum.inl 0)).symm)
    have hf : f ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [f, V] using (congrFun h (Sum.inr 0)).symm)
    have hfe : f ≠ e := fun h ↦ by have h0 := congrFun h (Sum.inl 0); simp [e, f] at h0
    have hωfe : stdSympForm 1 (ZMod 2) f e = 1 := by
      simpa [f, e] using stdSympForm_single_inr_single_inl (n := 1) (K := ZMod 2) 0 0
    let rep : Fin 5 → V × V := ![ (0, 0), (0, e), (e, 0), (e, e), (f, e) ]
    have hclass : ∀ k : Fin 5, (pairOrbitClass 1 (rep k)).val = k.val := by
      intro k
      fin_cases k <;> simp [rep, pairOrbitClass, he, hf, hfe, hωfe]
    have hlt : ∀ p : V × V, (pairOrbitClass 1 p).val < 5 := by
      intro ⟨u, v⟩
      by_cases hu : u = 0
      · by_cases hv : v = 0 <;> simp [pairOrbitClass, hu, hv]
      · by_cases hv : v = 0
        · simp [pairOrbitClass, hu, hv]
        · by_cases huv : u = v
          · simp [pairOrbitClass, hv, huv]
          · have hω1 := stdSympForm_one_zmodTwo_eq_one_of_ne hu hv huv
            simp [pairOrbitClass, hu, hv, huv, hω1]
    let eQ : MulAction.orbitRel.Quotient G (V × V) ≃ Fin 5 :=
      { toFun := Quotient.lift (fun p ↦ ⟨(pairOrbitClass 1 p).val, hlt p⟩) fun p₁ p₂ hp ↦ by
          have hc := (orbitRel_prod_iff_pairOrbitClass p₁ p₂).mp hp
          exact Fin.ext (congrArg (fun x : Fin 6 ↦ x.val) hc)
        invFun := fun k ↦ Quotient.mk _ (rep k)
        left_inv := fun q ↦ Quotient.inductionOn' q fun p ↦ by
          apply Quotient.sound
          change MulAction.orbitRel G (V × V) _ p
          rw [orbitRel_prod_iff_pairOrbitClass]
          dsimp
          exact Fin.ext (hclass ⟨(pairOrbitClass 1 p).val, hlt p⟩)
        right_inv := fun k ↦ by
          dsimp
          exact Fin.ext (hclass k) }
    rw [Nat.card_congr eQ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.reduceEqDiff]
    let V := (Fin (m + 2) ⊕ Fin (m + 2)) → ZMod 2
    let G := Matrix.symplecticGroup (Fin (m + 2)) (ZMod 2)
    let i : Fin (m + 2) := 0
    let j : Fin (m + 2) := Fin.last (m + 1)
    have hij : i ≠ j := by
      intro h; have hv0 := congrArg Fin.val h; simp [i, j] at hv0
    let e₁ : V := Pi.single (Sum.inl i) 1
    let f₁ : V := Pi.single (Sum.inr i) 1
    let e₂ : V := Pi.single (Sum.inl j) 1
    have he₁ : e₁ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [e₁, V] using (congrFun h (Sum.inl i)).symm)
    have hf₁ : f₁ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [f₁, V] using (congrFun h (Sum.inr i)).symm)
    have he₂ : e₂ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [e₂, V] using (congrFun h (Sum.inl j)).symm)
    have hf₁e₁ : f₁ ≠ e₁ := fun h ↦ by have h0 := congrFun h (Sum.inl i); simp [e₁, f₁] at h0
    have he₁e₂ : e₁ ≠ e₂ := fun h ↦ by
      have h0 := congrFun h (Sum.inl i); simp [e₁, e₂, hij] at h0
    have hωfe : stdSympForm (m + 2) (ZMod 2) f₁ e₁ = 1 := by
      simpa [f₁, e₁] using stdSympForm_single_inr_single_inl (n := m + 2) (K := ZMod 2) i i
    have hωee : stdSympForm (m + 2) (ZMod 2) e₁ e₂ = 0 := by
      simp [e₁, e₂, stdSympForm_single_inl]
    let rep : Fin 6 → V × V := ![ (0, 0), (0, e₁), (e₁, 0), (e₁, e₁), (f₁, e₁), (e₁, e₂) ]
    have hclass : ∀ k : Fin 6, pairOrbitClass (m + 2) (rep k) = k := by
      intro k
      fin_cases k <;> simp [rep, pairOrbitClass, he₁, hf₁, he₂, hf₁e₁, he₁e₂, hωfe, hωee]
    let eQ : MulAction.orbitRel.Quotient G (V × V) ≃ Fin 6 :=
      { toFun := Quotient.lift (pairOrbitClass (m + 2)) fun p₁ p₂ hp ↦
          (orbitRel_prod_iff_pairOrbitClass p₁ p₂).mp hp
        invFun := fun k ↦ Quotient.mk _ (rep k)
        left_inv := fun q ↦ Quotient.inductionOn' q fun p ↦ by
          apply Quotient.sound
          change MulAction.orbitRel G (V × V) _ p
          rw [orbitRel_prod_iff_pairOrbitClass]
          dsimp
          exact hclass (pairOrbitClass (m + 2) p)
        right_inv := fun k ↦ hclass k }
    rw [Nat.card_congr eQ, Nat.card_eq_fintype_card, Fintype.card_fin]

end PairOrbits

/-! ### Part 3: Burnside Moments of Fixed-Point Counts -/

section BurnsideMoments

/-- Over `ZMod 2`, the cardinality of `Matrix.symplecticGroup (Fin n) (ZMod 2)` equals
`symplecticGroupOrder 2 n`. -/
theorem natCard_symplecticGroup_zmodTwo (n : ℕ) :
    Nat.card (Matrix.symplecticGroup (Fin n) (ZMod 2)) = symplecticGroupOrder 2 n := by
  rw [natCard_eq, ZMod.card]

/-- **First moment of fixed-point counts** on `(Fin n ⊕ Fin n) → ZMod 2` for
`Matrix.symplecticGroup (Fin n) (ZMod 2)`:
`∑ A, Nat.card (MulAction.fixedBy ((Fin n ⊕ Fin n) → ZMod 2) A)` equals
`(if n = 0 then 1 else 2) * Nat.card (Matrix.symplecticGroup (Fin n) (ZMod 2))`. -/
theorem sum_card_fixedBy_symplecticGroup_zmodTwo (n : ℕ)
    [Fintype (Matrix.symplecticGroup (Fin n) (ZMod 2))] :
    ∑ A : Matrix.symplecticGroup (Fin n) (ZMod 2),
        Nat.card (MulAction.fixedBy ((Fin n ⊕ Fin n) → ZMod 2) A) =
      (if n = 0 then 1 else 2) * Nat.card (Matrix.symplecticGroup (Fin n) (ZMod 2)) := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Matrix.symplecticGroup (Fin n) (ZMod 2)) ((Fin n ⊕ Fin n) → ZMod 2)
  simp_rw [← Nat.card_eq_fintype_card] at hburn
  rw [hburn, natCard_orbits_symplecticGroup_zmodTwo]

/-- Explicit closed-form order version of `sum_card_fixedBy_symplecticGroup_zmodTwo`. -/
theorem sum_card_fixedBy_symplecticGroup_zmodTwo_eq_mul_order (n : ℕ)
    [Fintype (Matrix.symplecticGroup (Fin n) (ZMod 2))] :
    ∑ A : Matrix.symplecticGroup (Fin n) (ZMod 2),
        Nat.card (MulAction.fixedBy ((Fin n ⊕ Fin n) → ZMod 2) A) =
      (if n = 0 then 1 else 2) * symplecticGroupOrder 2 n := by
  rw [sum_card_fixedBy_symplecticGroup_zmodTwo, natCard_symplecticGroup_zmodTwo]

/-- **Second moment of fixed-point counts** on `(Fin n ⊕ Fin n) → ZMod 2` for
`Matrix.symplecticGroup (Fin n) (ZMod 2)`:
`∑ A, (Nat.card (MulAction.fixedBy ((Fin n ⊕ Fin n) → ZMod 2) A)) ^ 2` equals `|Sp|` for `n = 0`,
`5 * |Sp|` for `n = 1`, and `6 * |Sp|` for `n ≥ 2`. -/
theorem sum_card_fixedBy_sq_symplecticGroup_zmodTwo (n : ℕ)
    [Fintype (Matrix.symplecticGroup (Fin n) (ZMod 2))] :
    ∑ A : Matrix.symplecticGroup (Fin n) (ZMod 2),
        (Nat.card (MulAction.fixedBy ((Fin n ⊕ Fin n) → ZMod 2) A)) ^ 2 =
      (if n = 0 then 1 else if n = 1 then 5 else 6) *
        Nat.card (Matrix.symplecticGroup (Fin n) (ZMod 2)) := by
  have hburn := TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group
    (G := Matrix.symplecticGroup (Fin n) (ZMod 2))
    ((Fin n ⊕ Fin n) → ZMod 2) ((Fin n ⊕ Fin n) → ZMod 2)
  simp_rw [← sq] at hburn
  rw [hburn, natCard_orbits_symplecticGroup_zmodTwo_prod]

/-- Explicit closed-form order version of `sum_card_fixedBy_sq_symplecticGroup_zmodTwo`. -/
theorem sum_card_fixedBy_sq_symplecticGroup_zmodTwo_eq_mul_order (n : ℕ)
    [Fintype (Matrix.symplecticGroup (Fin n) (ZMod 2))] :
    ∑ A : Matrix.symplecticGroup (Fin n) (ZMod 2),
        (Nat.card (MulAction.fixedBy ((Fin n ⊕ Fin n) → ZMod 2) A)) ^ 2 =
      (if n = 0 then 1 else if n = 1 then 5 else 6) * symplecticGroupOrder 2 n := by
  rw [sum_card_fixedBy_sq_symplecticGroup_zmodTwo, natCard_symplecticGroup_zmodTwo]

end BurnsideMoments

end Matrix.SymplecticGroup
