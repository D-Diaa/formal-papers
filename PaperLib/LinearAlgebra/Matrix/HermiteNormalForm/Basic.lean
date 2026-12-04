module

public import PaperLib.LinearAlgebra.Matrix.HermiteNormalForm.Defs

/-!
# Column Hermite Normal Form: Existence, Bijections, and Separating Examples

This module establishes universal existence of the column Hermite normal form for finite-index
additive subgroups of `Fin n → ℤ`, constructs the canonical representative and fixed-index
classification bijections, and records concrete separating examples in dimensions `2` and `3`:

1. **Existence and canonical representative**: inductive coordinate-slice realization proving unique
   existence of a column Hermite normal form generator for every finite-index subgroup
   `H ≤ (Fin n → ℤ)` (`AddSubgroup.exists_isColHermiteNormalForm_intLatticeSubgroup_eq`), the
   canonical representative `AddSubgroup.hermiteNormalForm`, and its determinant-index law
   `AddSubgroup.det_hermiteNormalForm_eq_index`.
2. **Classification bijections (`Equiv`)**: canonical equivalences classifying all finite-index
   subgroups (`AddSubgroup.finiteIndexEquivColHermiteNormalForm`) and all subgroups of fixed
   positive index `k` (`AddSubgroup.indexEquivColHermiteNormalForm`).
3. **Low-dimensional separating examples**: concrete positive and negative examples on `Fin 2` and
   `Fin 3` separating every defining clause of `Matrix.IsColHermiteNormalForm`, together with a
   sheared `Fin 2` generator recovery example.

## Main declarations

* `AddSubgroup.exists_isColHermiteNormalForm_intLatticeSubgroup_eq`,
  `AddSubgroup.hermiteNormalForm`, `AddSubgroup.hermiteNormalForm_spec`,
  `AddSubgroup.hermiteNormalForm_isColHermiteNormalForm`,
  `AddSubgroup.intLatticeSubgroup_hermiteNormalForm`,
  `AddSubgroup.hermiteNormalForm_intLatticeSubgroup`,
  `AddSubgroup.hermiteNormalForm_eq_iff`, `AddSubgroup.hermiteNormalForm_top`,
  `AddSubgroup.det_hermiteNormalForm_eq_index`: unique existence and canonical column HNF
  representative of finite-index subgroups of `Fin n → ℤ`.
* `AddSubgroup.finiteIndexEquivColHermiteNormalForm`,
  `AddSubgroup.finiteIndexEquivColHermiteNormalForm_apply`,
  `AddSubgroup.finiteIndexEquivColHermiteNormalForm_symm_apply`,
  `AddSubgroup.indexEquivColHermiteNormalForm`,
  `AddSubgroup.indexEquivColHermiteNormalForm_apply`,
  `AddSubgroup.indexEquivColHermiteNormalForm_symm_apply`: canonical bijections classifying
  finite-index and index-`k` subgroups of `Fin n → ℤ`.
* `Matrix.isColHermiteNormalForm_finTwo_example`,
  `Matrix.isColHermiteNormalForm_finThree_example`,
  `Matrix.not_isColHermiteNormalForm_lower_entry_example`,
  `Matrix.not_isColHermiteNormalForm_nonpos_diag_example`,
  `Matrix.not_isColHermiteNormalForm_neg_entry_example`,
  `Matrix.not_isColHermiteNormalForm_ge_diag_example`,
  `Matrix.not_isColHermiteNormalForm_finThree_example`,
  `AddSubgroup.hermiteNormalForm_finTwo_sheared_example`: concrete `Fin 2` and `Fin 3` examples.
-/

@[expose] public section

open scoped Matrix

/-! ### Existence and canonical column HNF representative -/

namespace AddSubgroup

section Existence

private lemma exists_pos_mem_zmultiples_eq (K : AddSubgroup ℤ)
    (hpos : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ K) :
    ∃ d : ℤ, 0 < d ∧ K = AddSubgroup.zmultiples d := by
  classical
  let d : ℕ := Nat.find hpos
  have hd_spec : 0 < d ∧ (d : ℤ) ∈ K := Nat.find_spec hpos
  refine ⟨(d : ℤ), Int.natCast_pos.mpr hd_spec.1, le_antisymm ?_ ?_⟩
  · intro z hz
    rw [Int.mem_zmultiples_iff]
    have hrem_mem : z % (d : ℤ) ∈ K := by
      have hdiv : z % (d : ℤ) = z - (z / (d : ℤ)) • (d : ℤ) := by
        rw [zsmul_eq_mul, Int.cast_id]
        linarith [Int.mul_ediv_add_emod z (d : ℤ)]
      rw [hdiv]
      exact K.sub_mem hz (K.zsmul_mem hd_spec.2 _)
    have hrem_nonneg : 0 ≤ z % (d : ℤ) :=
      Int.emod_nonneg z (Int.natCast_ne_zero.mpr hd_spec.1.ne')
    have hrem_lt : z % (d : ℤ) < (d : ℤ) :=
      Int.emod_lt_of_pos z (Int.natCast_pos.mpr hd_spec.1)
    let r : ℕ := (z % (d : ℤ)).natAbs
    have hr_cast : (r : ℤ) = z % (d : ℤ) := Int.natAbs_of_nonneg hrem_nonneg
    have hr_lt : r < d := by
      rw [← Int.ofNat_lt, hr_cast]
      exact hrem_lt
    have hr_zero : r = 0 := by
      by_contra hr0
      exact Nat.find_min hpos hr_lt ⟨Nat.pos_of_ne_zero hr0, hr_cast ▸ hrem_mem⟩
    have hmod0 : z % (d : ℤ) = 0 := by
      rw [← hr_cast, hr_zero, Int.ofNat_zero]
    exact Int.dvd_of_emod_eq_zero hmod0
  · rw [AddSubgroup.zmultiples_le]
    exact hd_spec.2

private lemma exists_isColHermiteNormalForm_intLatticeSubgroup_eq_aux :
    ∀ {n : ℕ} (H : AddSubgroup (Fin n → ℤ)), H.FiniteIndex →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A.IsColHermiteNormalForm ∧ H = Matrix.intLatticeSubgroup A
  | 0, H, _ => by
    refine ⟨1, Matrix.IsColHermiteNormalForm.one, ?_⟩
    ext v
    simp only [Matrix.intLatticeSubgroup_one, AddSubgroup.mem_top, iff_true]
    have hv : v = 0 := funext fun i ↦ Fin.elim0 i
    rw [hv]
    exact H.zero_mem
  | n + 1, H, hH => by
    let snocZero : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) :=
      { toFun := fun u ↦ Fin.snoc u 0
        map_zero' := by
          ext k
          refine Fin.lastCases ?_ ?_ k <;> simp
        map_add' := fun u v ↦ by
          ext k
          refine Fin.lastCases ?_ ?_ k <;> simp }
    let evalLast : (Fin (n + 1) → ℤ) →+ ℤ :=
      { toFun := fun v ↦ v (Fin.last n)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let H' : AddSubgroup (Fin n → ℤ) := H.comap snocZero
    have : H.FiniteIndex := hH
    have hH' : H'.FiniteIndex := inferInstance
    obtain ⟨A', hA', hH'eq⟩ := exists_isColHermiteNormalForm_intLatticeSubgroup_eq_aux H' hH'
    let K : AddSubgroup ℤ := H.map evalLast
    have hposK : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ K := by
      refine ⟨H.index, AddSubgroup.index_pos, ?_⟩
      refine ⟨H.index • Pi.single (Fin.last n) 1, H.nsmul_index_mem _, ?_⟩
      simp [evalLast, nsmul_eq_mul]
    obtain ⟨d, hd_pos, hK⟩ := exists_pos_mem_zmultiples_eq K hposK
    have hd_mem : d ∈ K := by
      rw [hK]
      exact AddSubgroup.mem_zmultiples d
    obtain ⟨c₀, hc₀_mem, hc₀_last⟩ := hd_mem
    obtain ⟨y, r, hc₀_top, hr_bounds⟩ :=
      hA'.isUpperTriangular.exists_mulVec_add_remainder hA'.diag_pos (fun i ↦ c₀ i.castSucc)
    let c : Fin (n + 1) → ℤ := c₀ - snocZero (A' *ᵥ y)
    have hc_mem : c ∈ H := by
      refine H.sub_mem hc₀_mem ?_
      change A' *ᵥ y ∈ H'
      rw [hH'eq]
      exact ⟨y, rfl⟩
    have hc_last : c (Fin.last n) = d := by
      have hsz : snocZero (A' *ᵥ y) (Fin.last n) = 0 := by simp [snocZero]
      dsimp only [c]
      rw [Pi.sub_apply, hsz, sub_zero]
      exact hc₀_last
    have hc_top : ∀ i : Fin n, c i.castSucc = r i := by
      intro i
      have hsz : snocZero (A' *ᵥ y) i.castSucc = (A' *ᵥ y) i := by simp [snocZero]
      have hi := congrFun hc₀_top i
      dsimp only [c]
      rw [Pi.sub_apply, hsz, hi, Pi.add_apply, add_sub_cancel_left]
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of fun i j ↦ Fin.lastCases (c i) (fun j' ↦ snocZero (A'.col j') i) j
    have hA_lastCol : ∀ i : Fin (n + 1), A i (Fin.last n) = c i := fun i ↦ by
      simp [A]
    have hA_castCol : ∀ (i : Fin (n + 1)) (j' : Fin n),
        A i j'.castSucc = snocZero (A'.col j') i := fun i j' ↦ by
      simp [A]
    have hA_HNF : A.IsColHermiteNormalForm := by
      rw [Matrix.isColHermiteNormalForm_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hji
        induction j using Fin.lastCases with
        | last => exact absurd hji (Fin.le_last i).not_gt
        | cast j' =>
          induction i using Fin.lastCases with
          | last =>
            rw [hA_castCol]
            simp [snocZero]
          | cast i' =>
            rw [hA_castCol]
            simp only [snocZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc,
              Matrix.col_apply]
            exact hA'.eq_zero_of_lt (Fin.castSucc_lt_castSucc_iff.mp hji)
      · intro i
        induction i using Fin.lastCases with
        | last =>
          rw [hA_lastCol, hc_last]
          exact hd_pos
        | cast i' =>
          rw [hA_castCol]
          simp only [snocZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc,
            Matrix.col_apply]
          exact hA'.diag_pos i'
      · intro i j hij
        induction i using Fin.lastCases with
        | last => exact absurd hij (Fin.le_last j).not_gt
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            rw [hA_lastCol, hA_castCol]
            simp only [snocZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc,
              Matrix.col_apply, hc_top]
            exact hr_bounds i'
          | cast j' =>
            rw [hA_castCol, hA_castCol]
            simp only [snocZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc,
              Matrix.col_apply]
            have hi'j' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
            exact ⟨hA'.entry_nonneg hi'j', hA'.entry_lt_diag hi'j'⟩
    refine ⟨A, hA_HNF, le_antisymm ?_ ?_⟩
    · intro v hv
      have hv_last : v (Fin.last n) ∈ K := ⟨v, hv, rfl⟩
      rw [hK, Int.mem_zmultiples_iff] at hv_last
      obtain ⟨q, hq⟩ := hv_last
      let w : Fin (n + 1) → ℤ := v - q • c
      have hw_mem : w ∈ H := H.sub_mem hv (H.zsmul_mem hc_mem q)
      have hw_last : w (Fin.last n) = 0 := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc_last, hq, mul_comm d q,
          sub_self]
      have hw_snoc : w = snocZero (fun i : Fin n ↦ w i.castSucc) := by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simpa [snocZero] using hw_last
        · intro i
          simp [snocZero]
      have hw_top_mem : (fun i : Fin n ↦ w i.castSucc) ∈ Matrix.intLatticeSubgroup A' := by
        rw [← hH'eq]
        change snocZero (fun i : Fin n ↦ w i.castSucc) ∈ H
        rwa [← hw_snoc]
      obtain ⟨x', hx'⟩ := Matrix.mem_intLatticeSubgroup_iff.mp hw_top_mem
      let x : Fin (n + 1) → ℤ := Fin.snoc x' q
      refine Matrix.mem_intLatticeSubgroup_iff.mpr ⟨x, ?_⟩
      ext k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hlast : x (Fin.last n) = q := by simp [x]
      have hcast : ∀ j' : Fin n, x j'.castSucc = x' j' := fun j' ↦ by simp [x]
      have hsum' : ∑ j' : Fin n, A k j'.castSucc * x j'.castSucc =
          snocZero (A' *ᵥ x') k := by
        refine Fin.lastCases ?_ ?_ k
        · simp [snocZero, hA_castCol]
        · intro i
          simp only [snocZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc,
            hA_castCol, Matrix.col_apply, Matrix.mulVec, dotProduct, hcast]
      rw [hsum', hlast, hA_lastCol, hx', ← hw_snoc]
      simp [w, zsmul_eq_mul, mul_comm]
    · rw [Matrix.intLatticeSubgroup_eq_closure_cols, AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      refine Fin.lastCases ?_ ?_ j
      · have hcol : A.col (Fin.last n) = c := funext hA_lastCol
        rwa [hcol]
      · intro j'
        have hcol : A.col j'.castSucc = snocZero (A'.col j') :=
          funext fun i ↦ hA_castCol i j'
        rw [hcol]
        change A'.col j' ∈ H'
        rw [hH'eq, Matrix.intLatticeSubgroup_eq_closure_cols]
        exact AddSubgroup.subset_closure (Set.mem_range_self j')

/-- **Existence and uniqueness of column Hermite normal form**: every finite-index additive
subgroup `H ≤ (Fin n → ℤ)` is generated as `H = Matrix.intLatticeSubgroup A` by a unique square
integer matrix `A : Matrix (Fin n) (Fin n) ℤ` in column Hermite normal form. -/
theorem exists_isColHermiteNormalForm_intLatticeSubgroup_eq {n : ℕ}
    (H : AddSubgroup (Fin n → ℤ)) (hH : H.FiniteIndex) :
    ∃! A : Matrix (Fin n) (Fin n) ℤ,
      A.IsColHermiteNormalForm ∧ H = Matrix.intLatticeSubgroup A := by
  obtain ⟨A, hA, hHA⟩ := exists_isColHermiteNormalForm_intLatticeSubgroup_eq_aux H hH
  refine ⟨A, ⟨hA, hHA⟩, fun B ⟨hB, hHB⟩ ↦ ?_⟩
  exact Matrix.eq_of_isColHermiteNormalForm_of_intLatticeSubgroup_eq hB hA (hHB.symm.trans hHA)

/-- The canonical column Hermite normal form matrix `A : Matrix (Fin n) (Fin n) ℤ` generating a
finite-index additive subgroup `H : AddSubgroup (Fin n → ℤ)`. -/
noncomputable def hermiteNormalForm {n : ℕ} (H : AddSubgroup (Fin n → ℤ)) (hH : H.FiniteIndex) :
    Matrix (Fin n) (Fin n) ℤ :=
  (exists_isColHermiteNormalForm_intLatticeSubgroup_eq H hH).exists.choose

/-- Specification of `AddSubgroup.hermiteNormalForm`: it is in column Hermite normal form and
generates `H` as an integer lattice subgroup. -/
theorem hermiteNormalForm_spec {n : ℕ} (H : AddSubgroup (Fin n → ℤ)) (hH : H.FiniteIndex) :
    (H.hermiteNormalForm hH).IsColHermiteNormalForm ∧
      H = Matrix.intLatticeSubgroup (H.hermiteNormalForm hH) :=
  (exists_isColHermiteNormalForm_intLatticeSubgroup_eq H hH).exists.choose_spec

/-- `AddSubgroup.hermiteNormalForm H hH` is in column Hermite normal form. -/
theorem hermiteNormalForm_isColHermiteNormalForm {n : ℕ} (H : AddSubgroup (Fin n → ℤ))
    (hH : H.FiniteIndex) : (H.hermiteNormalForm hH).IsColHermiteNormalForm :=
  (hermiteNormalForm_spec H hH).1

/-- The integer lattice subgroup generated by `AddSubgroup.hermiteNormalForm H hH` equals `H`. -/
@[simp]
theorem intLatticeSubgroup_hermiteNormalForm {n : ℕ} (H : AddSubgroup (Fin n → ℤ))
    (hH : H.FiniteIndex) : Matrix.intLatticeSubgroup (H.hermiteNormalForm hH) = H :=
  (hermiteNormalForm_spec H hH).2.symm

/-- Taking the column Hermite normal form of `Matrix.intLatticeSubgroup A` recovers `A` whenever
`A` is already in column Hermite normal form. -/
theorem hermiteNormalForm_intLatticeSubgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm)
    (hH : (Matrix.intLatticeSubgroup A).FiniteIndex := hA.finiteIndex_intLatticeSubgroup) :
    (Matrix.intLatticeSubgroup A).hermiteNormalForm hH = A :=
  Matrix.eq_of_isColHermiteNormalForm_of_intLatticeSubgroup_eq
    (hermiteNormalForm_isColHermiteNormalForm _ hH) hA (intLatticeSubgroup_hermiteNormalForm _ hH)

/-- Characterization of `AddSubgroup.hermiteNormalForm H hH = A` by column Hermite normal form
and lattice generation. -/
theorem hermiteNormalForm_eq_iff {n : ℕ} {H : AddSubgroup (Fin n → ℤ)} (hH : H.FiniteIndex)
    {A : Matrix (Fin n) (Fin n) ℤ} :
    H.hermiteNormalForm hH = A ↔ A.IsColHermiteNormalForm ∧ H = Matrix.intLatticeSubgroup A := by
  constructor
  · rintro rfl
    exact hermiteNormalForm_spec H hH
  · rintro ⟨hA, rfl⟩
    exact hermiteNormalForm_intLatticeSubgroup hA hH

/-- The column Hermite normal form of the full lattice `⊤ : AddSubgroup (Fin n → ℤ)` is the
identity matrix `1`. -/
@[simp]
theorem hermiteNormalForm_top (n : ℕ)
    (hH : (⊤ : AddSubgroup (Fin n → ℤ)).FiniteIndex := inferInstance) :
    (⊤ : AddSubgroup (Fin n → ℤ)).hermiteNormalForm hH = 1 := by
  rw [hermiteNormalForm_eq_iff]
  exact ⟨Matrix.IsColHermiteNormalForm.one, Matrix.intLatticeSubgroup_one.symm⟩

/-- The determinant of `AddSubgroup.hermiteNormalForm H hH` equals the index `H.index` in `ℤ`. -/
theorem det_hermiteNormalForm_eq_index {n : ℕ} (H : AddSubgroup (Fin n → ℤ)) (hH : H.FiniteIndex) :
    (H.hermiteNormalForm hH).det = (H.index : ℤ) := by
  rw [← (hermiteNormalForm_isColHermiteNormalForm H hH).intCast_index_intLatticeSubgroup,
    intLatticeSubgroup_hermiteNormalForm]

end Existence

/-! ### Canonical bijections (`Equiv`) -/

section Equivalences

/-- Canonical bijection between finite-index additive subgroups of `Fin n → ℤ` and `n × n` integer
matrices in column Hermite normal form. -/
noncomputable def finiteIndexEquivColHermiteNormalForm (n : ℕ) :
    {H : AddSubgroup (Fin n → ℤ) // H.FiniteIndex} ≃
      {A : Matrix (Fin n) (Fin n) ℤ // A.IsColHermiteNormalForm} where
  toFun H := ⟨H.1.hermiteNormalForm H.2, H.1.hermiteNormalForm_isColHermiteNormalForm H.2⟩
  invFun A := ⟨Matrix.intLatticeSubgroup A.1, A.2.finiteIndex_intLatticeSubgroup⟩
  left_inv H := Subtype.ext (intLatticeSubgroup_hermiteNormalForm H.1 H.2)
  right_inv A := Subtype.ext (hermiteNormalForm_intLatticeSubgroup A.2)

/-- Forward evaluation of `AddSubgroup.finiteIndexEquivColHermiteNormalForm` returns
`H.1.hermiteNormalForm H.2`. -/
@[simp]
theorem finiteIndexEquivColHermiteNormalForm_apply (n : ℕ)
    (H : {H : AddSubgroup (Fin n → ℤ) // H.FiniteIndex}) :
    (finiteIndexEquivColHermiteNormalForm n H).1 = H.1.hermiteNormalForm H.2 :=
  rfl

/-- Inverse evaluation of `AddSubgroup.finiteIndexEquivColHermiteNormalForm` returns
`Matrix.intLatticeSubgroup A.1`. -/
@[simp]
theorem finiteIndexEquivColHermiteNormalForm_symm_apply (n : ℕ)
    (A : {A : Matrix (Fin n) (Fin n) ℤ // A.IsColHermiteNormalForm}) :
    ((finiteIndexEquivColHermiteNormalForm n).symm A).1 = Matrix.intLatticeSubgroup A.1 :=
  rfl

/-- Canonical bijection between additive subgroups of `Fin n → ℤ` of exact positive index `k` and
`n × n` integer matrices in column Hermite normal form of determinant `k`. -/
noncomputable def indexEquivColHermiteNormalForm (n k : ℕ) (hk : 0 < k) :
    {H : AddSubgroup (Fin n → ℤ) // H.index = k} ≃
      {A : Matrix (Fin n) (Fin n) ℤ // A.IsColHermiteNormalForm ∧ A.det = (k : ℤ)} where
  toFun H :=
    let hH : H.1.FiniteIndex := finiteIndex_iff.mpr (H.2.symm ▸ hk.ne')
    ⟨H.1.hermiteNormalForm hH, H.1.hermiteNormalForm_isColHermiteNormalForm hH, by
      rw [det_hermiteNormalForm_eq_index, H.2]⟩
  invFun A :=
    ⟨Matrix.intLatticeSubgroup A.1, by
      rw [A.2.1.index_intLatticeSubgroup, A.2.2, Int.natAbs_natCast]⟩
  left_inv H :=
    Subtype.ext
      (intLatticeSubgroup_hermiteNormalForm H.1 (finiteIndex_iff.mpr (H.2.symm ▸ hk.ne')))
  right_inv A := Subtype.ext (hermiteNormalForm_intLatticeSubgroup A.2.1)

/-- Forward evaluation of `AddSubgroup.indexEquivColHermiteNormalForm` returns the canonical
column Hermite normal form of `H.1`. -/
@[simp]
theorem indexEquivColHermiteNormalForm_apply (n k : ℕ) (hk : 0 < k)
    (H : {H : AddSubgroup (Fin n → ℤ) // H.index = k}) :
    (indexEquivColHermiteNormalForm n k hk H).1 =
      H.1.hermiteNormalForm (finiteIndex_iff.mpr (H.2.symm ▸ hk.ne')) :=
  rfl

/-- Inverse evaluation of `AddSubgroup.indexEquivColHermiteNormalForm` returns
`Matrix.intLatticeSubgroup A.1`. -/
@[simp]
theorem indexEquivColHermiteNormalForm_symm_apply (n k : ℕ) (hk : 0 < k)
    (A : {A : Matrix (Fin n) (Fin n) ℤ // A.IsColHermiteNormalForm ∧ A.det = (k : ℤ)}) :
    ((indexEquivColHermiteNormalForm n k hk).symm A).1 = Matrix.intLatticeSubgroup A.1 :=
  rfl

end Equivalences

end AddSubgroup

/-! ### Concrete `Fin 2` and `Fin 3` examples -/

namespace Matrix

section Examples

/-- Positive `Fin 2` example: `[[2, 1], [0, 3]]` is in column Hermite normal form with
determinant `6`. -/
theorem isColHermiteNormalForm_finTwo_example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 3
    A.IsColHermiteNormalForm ∧ A.det = 6 := by
  intro A
  refine ⟨Matrix.isColHermiteNormalForm_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.IsUpperTriangular, Matrix.BlockTriangular, id_eq, Fin.forall_fin_two]
    decide
  · simp only [Fin.forall_fin_two]
    decide
  · simp only [Fin.forall_fin_two]
    decide
  · rw [Matrix.det_fin_two]
    simp [A]

/-- Positive `Fin 3` example: `[[4, 2, 3], [0, 3, 1], [0, 0, 5]]` is in column Hermite normal form
with determinant `60`. -/
theorem isColHermiteNormalForm_finThree_example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 4
      | 0, 1 => 2
      | 0, 2 => 3
      | 1, 0 => 0
      | 1, 1 => 3
      | 1, 2 => 1
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 5
    A.IsColHermiteNormalForm ∧ A.det = 60 := by
  intro A
  have hHNF : A.IsColHermiteNormalForm := by
    rw [Matrix.isColHermiteNormalForm_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      revert hij
      revert j
      revert i
      simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
    · intro i j hij
      revert hij
      revert j
      revert i
      simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
  refine ⟨hHNF, ?_⟩
  rw [hHNF.det_eq_prod, Fin.prod_univ_three]
  simp [A]

/-- Negative `Fin 2` example (non-upper-triangular): `[[1, 0], [1, 1]]` fails
`Matrix.IsColHermiteNormalForm` due to its nonzero subdiagonal entry. -/
theorem not_isColHermiteNormalForm_lower_entry_example :
    ¬ (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (1 : ℤ)
      | 0, 1 => 0
      | 1, 0 => 1
      | 1, 1 => 1).IsColHermiteNormalForm := by
  intro h
  have h10 := h.eq_zero_of_lt (by decide : (0 : Fin 2) < 1)
  simp at h10

/-- Negative `Fin 2` example (non-positive diagonal): `[[2, 0], [0, -3]]` fails
`Matrix.IsColHermiteNormalForm` due to its negative diagonal entry. -/
theorem not_isColHermiteNormalForm_nonpos_diag_example :
    ¬ (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (2 : ℤ)
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -3).IsColHermiteNormalForm := by
  intro h
  have h11 := h.diag_pos 1
  simp at h11

/-- Negative `Fin 2` example (negative superdiagonal entry): `[[2, -1], [0, 3]]` fails
`Matrix.IsColHermiteNormalForm` despite being upper triangular with positive diagonal and
`A 0 1 < A 0 0`. -/
theorem not_isColHermiteNormalForm_neg_entry_example :
    ¬ (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (2 : ℤ)
      | 0, 1 => -1
      | 1, 0 => 0
      | 1, 1 => 3).IsColHermiteNormalForm := by
  intro h
  have h01 := h.entry_nonneg (by decide : (0 : Fin 2) < 1)
  simp at h01

/-- Negative `Fin 2` example (unreduced superdiagonal entry): `[[2, 2], [0, 3]]` fails
`Matrix.IsColHermiteNormalForm` because `A 0 1 ≥ A 0 0`. -/
theorem not_isColHermiteNormalForm_ge_diag_example :
    ¬ (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (2 : ℤ)
      | 0, 1 => 2
      | 1, 0 => 0
      | 1, 1 => 3).IsColHermiteNormalForm := by
  intro h
  have h01 := h.entry_lt_diag (by decide : (0 : Fin 2) < 1)
  simp at h01

/-- Negative `Fin 3` example: `[[3, 1, 3], [0, 2, 1], [0, 0, 5]]` fails
`Matrix.IsColHermiteNormalForm` at entry `(0, 2)` because `A 0 2 = 3 ≥ A 0 0`. -/
theorem not_isColHermiteNormalForm_finThree_example :
    ¬ (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (3 : ℤ)
      | 0, 1 => 1
      | 0, 2 => 3
      | 1, 0 => 0
      | 1, 1 => 2
      | 1, 2 => 1
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 5).IsColHermiteNormalForm := by
  intro h
  have h02 := h.entry_lt_diag (by decide : (0 : Fin 3) < 2)
  simp at h02

end Examples

end Matrix

namespace AddSubgroup

/-- Sheared `Fin 2` recovery example: right-multiplying `A = [[2, 1], [0, 3]]` by the unimodular
shear `U = [[1, 1], [0, 1]]` produces a non-HNF matrix `B = [[2, 3], [0, 3]]` generating the same
lattice subgroup whose canonical column Hermite normal form recovers `A`. -/
theorem hermiteNormalForm_finTwo_sheared_example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 3
    let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 1
    ¬ (A * U).IsColHermiteNormalForm ∧
      ∃ hAU : (Matrix.intLatticeSubgroup (A * U)).FiniteIndex,
        (Matrix.intLatticeSubgroup (A * U)).hermiteNormalForm hAU = A := by
  intro A U
  have hUdet : IsUnit U.det := by
    rw [Matrix.det_fin_two]
    simp [U]
  have hsub : Matrix.intLatticeSubgroup (A * U) = Matrix.intLatticeSubgroup A :=
    Matrix.intLatticeSubgroup_mul_of_isUnit_det hUdet
  have hA : A.IsColHermiteNormalForm := Matrix.isColHermiteNormalForm_finTwo_example.1
  have hAU_fin : (Matrix.intLatticeSubgroup (A * U)).FiniteIndex := by
    rw [hsub]
    exact hA.finiteIndex_intLatticeSubgroup
  refine ⟨?_, hAU_fin, ?_⟩
  · intro hAU
    have h01 := hAU.entry_lt_diag (by decide : (0 : Fin 2) < 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, A, U] at h01
    omega
  · rw [hermiteNormalForm_eq_iff]
    exact ⟨hA, hsub⟩

end AddSubgroup
