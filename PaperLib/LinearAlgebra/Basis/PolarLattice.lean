module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Basis.LatticeOfMatrix

import PaperLib.LinearAlgebra.Basis.MatrixLattice
import Mathlib.LinearAlgebra.FreeModule.Int
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Matrix Column Sublattices, Polar Values, Polar Boxes, and Lattice Index Counting

This module develops the arithmetic, lattice-index, and box-counting theory of finite-index
additive subgroups of `ι → ℤ` (for finite `ι`), bridging `Module.Basis.latticeOfMatrix` from
`TauCeti.LinearAlgebra.Basis.LatticeOfMatrix` and `PaperLib.LinearAlgebra.Basis.MatrixLattice`
with subgroup index divisibility and rectangular polar boxes:

1. **Matrix column sublattices and basis matrices**:
   - `Matrix.colAddSubgroup N`: the additive subgroup of `ι → ℤ` underlying
     `(Pi.basisFun ℤ ι).latticeOfMatrix N`, together with `Matrix.colAddSubgroup_def`,
     `Matrix.mem_colAddSubgroup_iff`, `Matrix.toIntSubmodule_colAddSubgroup`,
     `Matrix.colAddSubgroup_eq_range_mulVecLin`, `Matrix.index_colAddSubgroup_eq_natAbs_det`, and
     `Matrix.finiteIndex_colAddSubgroup`;
   - `AddSubgroup.exists_matrix_colAddSubgroup` and `AddSubgroup.basisMatrix`: every finite-index
     subgroup `L : AddSubgroup (ι → ℤ)` is realized as `Matrix.colAddSubgroup L.basisMatrix` for a
     square integer matrix of nonzero determinant satisfying `L.index = L.basisMatrix.det.natAbs`.
2. **General finite-index subgroup criteria**:
   - `AddSubgroup.sublattice_eq_iff_index_eq`, `AddSubgroup.sup_zmultiples_eq_top_of_index_prime`,
     `AddSubgroup.index_biSup_dvd_gcd_index`, `AddSubgroup.biSup_eq_top_of_gcd_index_eq_one`,
     `AddSubgroup.sup_eq_top_of_coprime_index`, and
     `AddSubgroup.exists_sub_mem_and_sub_mem_of_coprime_index`.
3. **Polar values, polar sublattices, boxes, and reduction**:
   - `AddSubgroup.polarValue L j`: the least positive integer `t` with `Pi.single j (t : ℤ) ∈ L`,
     characterizing `Pi.single j k ∈ L ↔ (L.polarValue j : ℤ) ∣ k`, identifying the quotient
     additive order `addOrderOf (QuotientAddGroup.mk (Pi.single j 1))`, and proving
     `L.polarValue j ∣ L.index`;
   - `AddSubgroup.polarSublattice t`, `AddSubgroup.polarBox t`, and `AddSubgroup.polarMod t`:
     rectangular coordinate sublattices of index `∏ j, t j`, half-open boxes of cardinality
     `∏ j, t j`, modular reduction, and `AddSubgroup.polarSublattice_polarValue_le`.
4. **Canonical coset bijection and box counting**:
   - `AddSubgroup.polarBoxFilterEquivQuotient` and
     `AddSubgroup.polarBoxFilterPolarValueEquivQuotient`, yielding exact product and division
     counting formulas (`card_polarBox_filter_mul_index`, `card_polarBox_filter_eq_div`, and their
     `v = 0` and `L.polarValue` specializations).
5. **Two-dimensional Cramer formulas and concrete examples**:
   - `AddSubgroup.exists_cramer_fin_two_iff` and exact formulas for `polarValue` of `!![a, c; b, d]`
     and its transpose `!![a, b; c, d]` whenever `a * d - b * c ≠ 0`, together with concrete
     strict-inclusion and box-counting examples on `Fin 2 → ℤ`.

## Main declarations

- `Matrix.colAddSubgroup`, `Matrix.colAddSubgroup_def`, `Matrix.mem_colAddSubgroup_iff`,
  `Matrix.index_colAddSubgroup_eq_natAbs_det`, `Matrix.finiteIndex_colAddSubgroup`.
- `AddSubgroup.exists_matrix_colAddSubgroup`, `AddSubgroup.basisMatrix`,
  `AddSubgroup.basisMatrix_def`, `AddSubgroup.det_basisMatrix_ne_zero`,
  `AddSubgroup.eq_colAddSubgroup_basisMatrix`, `AddSubgroup.index_eq_natAbs_det_basisMatrix`.
- `AddSubgroup.sublattice_eq_iff_index_eq`, `AddSubgroup.sup_zmultiples_eq_top_of_index_prime`,
  `AddSubgroup.index_biSup_dvd_gcd_index`, `AddSubgroup.biSup_eq_top_of_gcd_index_eq_one`,
  `AddSubgroup.sup_eq_top_of_coprime_index`,
  `AddSubgroup.exists_sub_mem_and_sub_mem_of_coprime_index`.
- `AddSubgroup.polarValue`, `AddSubgroup.polarValue_def`,
  `AddSubgroup.piSingle_mem_iff_polarValue_dvd`,
  `AddSubgroup.addOrderOf_mk_piSingle_eq_polarValue`, `AddSubgroup.polarValue_dvd_index`.
- `AddSubgroup.polarSublattice`, `AddSubgroup.polarSublattice_def`,
  `AddSubgroup.mem_polarSublattice_iff`, `AddSubgroup.index_polarSublattice`,
  `AddSubgroup.polarSublattice_polarValue_le`, `AddSubgroup.polarBox`,
  `AddSubgroup.polarBox_def`, `AddSubgroup.mem_polarBox_iff`, `AddSubgroup.card_polarBox`,
  `AddSubgroup.polarMod`, `AddSubgroup.polarMod_def`, `AddSubgroup.polarMod_apply`.
- `AddSubgroup.polarBoxFilterEquivQuotient`,
  `AddSubgroup.polarBoxFilterPolarValueEquivQuotient`,
  `AddSubgroup.card_polarBox_filter_mul_index`, `AddSubgroup.card_polarBox_filter_eq_div`,
  `AddSubgroup.card_polarBox_filter_zero_mul_index`, `AddSubgroup.card_polarBox_filter_zero_eq_div`,
  `AddSubgroup.card_polarBox_polarValue_filter_mul_index`,
  `AddSubgroup.card_polarBox_polarValue_filter_eq_div`.
- `AddSubgroup.exists_cramer_fin_two_iff`, `AddSubgroup.polarValue_colAddSubgroup_fin_two_zero`,
  `AddSubgroup.polarValue_colAddSubgroup_fin_two_one`,
  `AddSubgroup.polarValue_colAddSubgroup_transpose_fin_two_zero`,
  `AddSubgroup.polarValue_colAddSubgroup_transpose_fin_two_one`,
  `AddSubgroup.polarSublattice_fourOneTwoThree_lt`.
-/

@[expose] public section

namespace Matrix

/- ### Matrix column sublattices and basis matrices -/

section ColAddSubgroup

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The additive subgroup of `ι → ℤ` generated by the columns of an integer matrix
`N : Matrix ι κ ℤ`, realized via `Module.Basis.latticeOfMatrix` in the standard basis
`Pi.basisFun ℤ ι`. -/
noncomputable def colAddSubgroup (N : Matrix ι κ ℤ) : AddSubgroup (ι → ℤ) :=
  ((Pi.basisFun ℤ ι).latticeOfMatrix N).toAddSubgroup

/-- Defining equation for `Matrix.colAddSubgroup` in terms of `Module.Basis.latticeOfMatrix`. -/
theorem colAddSubgroup_def (N : Matrix ι κ ℤ) :
    colAddSubgroup N = ((Pi.basisFun ℤ ι).latticeOfMatrix N).toAddSubgroup :=
  rfl

/-- An integer vector `v : ι → ℤ` lies in `Matrix.colAddSubgroup N` if and only if it is an
integer linear combination `N *ᵥ c` of the columns of `N`. -/
@[simp, grind =]
theorem mem_colAddSubgroup_iff {N : Matrix ι κ ℤ} {v : ι → ℤ} :
    v ∈ colAddSubgroup N ↔ ∃ c : κ → ℤ, N *ᵥ c = v := by
  rw [colAddSubgroup_def, Submodule.mem_toAddSubgroup, Module.Basis.mem_latticeOfMatrix]
  simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply]

/-- The `ℤ`-submodule underlying `Matrix.colAddSubgroup N` coincides with
`(Pi.basisFun ℤ ι).latticeOfMatrix N`. -/
theorem toIntSubmodule_colAddSubgroup (N : Matrix ι κ ℤ) :
    (colAddSubgroup N).toIntSubmodule = (Pi.basisFun ℤ ι).latticeOfMatrix N :=
  Submodule.toAddSubgroup_toIntSubmodule _

/-- `Matrix.colAddSubgroup N` equals the additive subgroup underlying
`LinearMap.range N.mulVecLin`. -/
theorem colAddSubgroup_eq_range_mulVecLin (N : Matrix ι κ ℤ) :
    colAddSubgroup N = (LinearMap.range N.mulVecLin).toAddSubgroup := by
  ext v
  simp [mem_colAddSubgroup_iff]

end ColAddSubgroup

section SquareColAddSubgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplication by a square integer matrix `N : Matrix ι ι ℤ` of nonzero determinant is
injective on `ι → ℤ`. -/
theorem mulVecLin_injective_of_det_ne_zero {N : Matrix ι ι ℤ} (hN : N.det ≠ 0) :
    Function.Injective N.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hmul : N *ᵥ x = 0 := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
  have hadj : N.det • x = 0 := by
    calc
      N.det • x = (N.adjugate * N) *ᵥ x := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = N.adjugate *ᵥ (N *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp hadj).resolve_left hN

/-- For a square integer matrix `N : Matrix ι ι ℤ` with `N.det ≠ 0`, the subgroup index of
`Matrix.colAddSubgroup N` in `ι → ℤ` equals `N.det.natAbs`. -/
theorem index_colAddSubgroup_eq_natAbs_det {N : Matrix ι ι ℤ} (hN : N.det ≠ 0) :
    (colAddSubgroup N).index = N.det.natAbs := by
  have _ := hN
  rw [colAddSubgroup_eq_range_mulVecLin,
    LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) N.mulVecLin]
  congr 2
  ext i j
  simp

/-- Any square integer matrix `N : Matrix ι ι ℤ` with `N.det ≠ 0` cuts out a finite-index
additive subgroup `Matrix.colAddSubgroup N` of `ι → ℤ`. -/
theorem finiteIndex_colAddSubgroup {N : Matrix ι ι ℤ} (hN : N.det ≠ 0) :
    (colAddSubgroup N).FiniteIndex :=
  ⟨by rw [index_colAddSubgroup_eq_natAbs_det hN]; exact Int.natAbs_ne_zero.mpr hN⟩

end SquareColAddSubgroup

end Matrix

namespace AddSubgroup

section BasisMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every finite-index additive subgroup `L ≤ (ι → ℤ)` is the column lattice
`Matrix.colAddSubgroup N` of a square integer matrix `N : Matrix ι ι ℤ` with `N.det ≠ 0` and
`L.index = N.det.natAbs`. -/
theorem exists_matrix_colAddSubgroup (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    ∃ N : Matrix ι ι ℤ, N.det ≠ 0 ∧ L = Matrix.colAddSubgroup N ∧ L.index = N.det.natAbs := by
  obtain ⟨e⟩ := Int.addSubgroup_index_ne_zero_iff.mp L.index_ne_zero
  let bL : Module.Basis ι ℤ L.toIntSubmodule :=
    (Pi.basisFun ℤ ι).map e.symm.toIntLinearEquiv
  let N : Matrix ι ι ℤ := (Pi.basisFun ℤ ι).toMatrix (fun j ↦ (bL j : ι → ℤ))
  have hL_sub : (Pi.basisFun ℤ ι).latticeOfMatrix N = L.toIntSubmodule := by
    rw [Module.Basis.latticeOfMatrix_toMatrix]
    apply le_antisymm
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro j
      exact (bL j).2
    · intro x hx
      have hx_span : (⟨x, hx⟩ : L.toIntSubmodule) ∈ Submodule.span ℤ (Set.range bL) :=
        bL.span_eq ▸ Submodule.mem_top
      have hmap := Submodule.mem_map_of_mem (f := L.toIntSubmodule.subtype) hx_span
      rw [Submodule.map_span, ← Set.range_comp] at hmap
      exact hmap
  have hL : L = Matrix.colAddSubgroup N := by
    rw [Matrix.colAddSubgroup_def, hL_sub, AddSubgroup.toIntSubmodule_toAddSubgroup]
  have hidx : L.index = N.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) L bL, Module.Basis.det_apply]
    rfl
  refine ⟨N, ?_, hL, hidx⟩
  intro hdet
  exact L.index_ne_zero (by rw [hidx, hdet, Int.natAbs_zero])

/-- A chosen square integer basis matrix `N : Matrix ι ι ℤ` realizing a finite-index sublattice
`L ≤ (ι → ℤ)` as `Matrix.colAddSubgroup N`. -/
noncomputable def basisMatrix (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] : Matrix ι ι ℤ :=
  Classical.choose (exists_matrix_colAddSubgroup L)

/-- Defining choice specification for `AddSubgroup.basisMatrix`. -/
theorem basisMatrix_def (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.basisMatrix = Classical.choose (exists_matrix_colAddSubgroup L) :=
  rfl

/-- The basis matrix `L.basisMatrix` of any finite-index sublattice `L ≤ (ι → ℤ)` has nonzero
determinant. -/
theorem det_basisMatrix_ne_zero (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.basisMatrix.det ≠ 0 :=
  (Classical.choose_spec (exists_matrix_colAddSubgroup L)).1

/-- Any finite-index sublattice `L ≤ (ι → ℤ)` equals `Matrix.colAddSubgroup L.basisMatrix`. -/
theorem eq_colAddSubgroup_basisMatrix (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L = Matrix.colAddSubgroup L.basisMatrix :=
  (Classical.choose_spec (exists_matrix_colAddSubgroup L)).2.1

/-- The subgroup index of a finite-index sublattice `L ≤ (ι → ℤ)` equals the absolute value of
`L.basisMatrix.det`. -/
theorem index_eq_natAbs_det_basisMatrix (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.index = L.basisMatrix.det.natAbs :=
  (Classical.choose_spec (exists_matrix_colAddSubgroup L)).2.2

end BasisMatrix

/- ### General finite-index subgroup criteria -/

section FiniteIndexDivisibility

variable {G : Type*} [AddGroup G]

/-- Under an inclusion `L₁ ≤ L₂` with `[L₂.FiniteIndex]`, `L₁ = L₂` holds if and only if
`L₁.index = L₂.index`. -/
theorem sublattice_eq_iff_index_eq {L₁ L₂ : AddSubgroup G} [L₂.FiniteIndex] (hle : L₁ ≤ L₂) :
    L₁ = L₂ ↔ L₁.index = L₂.index :=
  ⟨fun h ↦ by rw [h], fun h ↦ eq_of_index_dvd_index hle (dvd_of_eq h)⟩

/-- Any subgroup `L ≤ G` of prime index `L.index.Prime` is maximal: adjoining any element
`v ∉ L` generates the entire group `⊤`. -/
theorem sup_zmultiples_eq_top_of_index_prime {L : AddSubgroup G} (hp : L.index.Prime)
    {v : G} (hv : v ∉ L) :
    L ⊔ zmultiples v = ⊤ := by
  have hfinL : L.FiniteIndex := ⟨hp.ne_zero⟩
  have hfinSup : (L ⊔ zmultiples v).FiniteIndex := finiteIndex_of_le le_sup_left
  rcases hp.eq_one_or_self_of_dvd _ (index_dvd_of_le (le_sup_left : L ≤ L ⊔ zmultiples v)) with
    h1 | heq
  · exact index_eq_one.mp h1
  · exfalso
    have hEq : L = L ⊔ zmultiples v := (sublattice_eq_iff_index_eq le_sup_left).mpr heq.symm
    exact hv (hEq ▸ (le_sup_right : zmultiples v ≤ L ⊔ zmultiples v) (mem_zmultiples v))

/-- The index of a finite supremum `⨆ i ∈ s, L i` divides the greatest common divisor of the
indices `(L i).index` for `i ∈ s`. -/
theorem index_biSup_dvd_gcd_index {ι : Type*} (s : Finset ι) (L : ι → AddSubgroup G) :
    (⨆ i ∈ s, L i).index ∣ s.gcd fun i ↦ (L i).index :=
  Finset.dvd_gcd fun _ hi ↦ index_dvd_of_le (le_biSup L hi)

/-- If the indices `(L i).index` of a finite family `(L i)_{i ∈ s}` have greatest common
divisor `1`, then `⨆ i ∈ s, L i = ⊤`. -/
theorem biSup_eq_top_of_gcd_index_eq_one {ι : Type*} (s : Finset ι) (L : ι → AddSubgroup G)
    (hgcd : s.gcd (fun i ↦ (L i).index) = 1) :
    (⨆ i ∈ s, L i) = ⊤ :=
  index_eq_one.mp (Nat.dvd_one.mp (hgcd ▸ index_biSup_dvd_gcd_index s L))

/-- Two subgroups `L₁, L₂ ≤ G` with coprime indices generate the whole group `⊤`. -/
theorem sup_eq_top_of_coprime_index {L₁ L₂ : AddSubgroup G} (hcop : L₁.index.Coprime L₂.index) :
    L₁ ⊔ L₂ = ⊤ :=
  index_eq_one.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (index_dvd_of_le le_sup_left)
    (index_dvd_of_le le_sup_right)))

/-- Chinese remainder compatibility for coprime-index subgroups of an additive commutative group:
if `L₁.index` and `L₂.index` are coprime, then any cosets `v₁ + L₁` and `v₂ + L₂` intersect. -/
theorem exists_sub_mem_and_sub_mem_of_coprime_index {H : Type*} [AddCommGroup H]
    {L₁ L₂ : AddSubgroup H} (hcop : L₁.index.Coprime L₂.index) (v₁ v₂ : H) :
    ∃ w : H, w - v₁ ∈ L₁ ∧ w - v₂ ∈ L₂ := by
  have hv : v₁ - v₂ ∈ L₁ ⊔ L₂ := (sup_eq_top_of_coprime_index hcop).symm ▸ mem_top _
  obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := mem_sup.mp hv
  refine ⟨v₁ - y₁, ?_, ?_⟩
  · simpa using L₁.neg_mem hy₁
  · have heq : v₁ - y₁ - v₂ = y₂ := by
      rw [sub_right_comm, ← hsum, add_sub_cancel_left]
    exact heq ▸ hy₂

end FiniteIndexDivisibility

/- ### Polar values, polar sublattices, boxes, and reduction -/

section PolarValue

variable {ι : Type*}

/-- Scaling the `j`-th standard basis vector `Pi.single j 1` by `L.index` always lands in `L`. -/
theorem piSingle_index_mem [DecidableEq ι] (L : AddSubgroup (ι → ℤ)) (j : ι) :
    Pi.single j (L.index : ℤ) ∈ L := by
  have h := L.nsmul_index_mem (Pi.single j (1 : ℤ))
  have hsmul : L.index • (Pi.single j (1 : ℤ) : ι → ℤ) = Pi.single j (L.index : ℤ) := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  exact hsmul ▸ h

/-- For a finite-index subgroup `L ≤ (ι → ℤ)`, every coordinate direction `j` admits a positive
integer `t > 0` with `Pi.single j (t : ℤ) ∈ L`. -/
theorem exists_pos_piSingle_mem [DecidableEq ι] (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (j : ι) :
    ∃ t : ℕ, 0 < t ∧ Pi.single j (t : ℤ) ∈ L :=
  ⟨L.index, L.index_pos, L.piSingle_index_mem j⟩

/-- The `j`-th polar value of a finite-index sublattice `L ≤ (ι → ℤ)`, defined as the least
positive integer `t` such that `Pi.single j (t : ℤ) ∈ L`. -/
noncomputable def polarValue (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (j : ι) : ℕ :=
  let _ : DecidableEq ι := Classical.decEq ι
  @Nat.find (fun n : ℕ ↦ 0 < n ∧ Pi.single j (n : ℤ) ∈ L) (Classical.decPred _)
    (L.exists_pos_piSingle_mem j)

/-- Definitional characterization of `AddSubgroup.polarValue` via `Nat.find`. -/
theorem polarValue_def (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (j : ι) :
    L.polarValue j =
      let _ : DecidableEq ι := Classical.decEq ι
      @Nat.find (fun n : ℕ ↦ 0 < n ∧ Pi.single j (n : ℤ) ∈ L) (Classical.decPred _)
        (L.exists_pos_piSingle_mem j) :=
  rfl

/-- Every polar value of a finite-index sublattice is strictly positive. -/
theorem polarValue_pos (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (j : ι) :
    0 < L.polarValue j := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact (@Nat.find_spec (fun n : ℕ ↦ 0 < n ∧ Pi.single j (n : ℤ) ∈ L) (Classical.decPred _)
    (L.exists_pos_piSingle_mem j)).1

/-- The polar vector `Pi.single j (L.polarValue j : ℤ)` belongs to `L`. -/
theorem piSingle_polarValue_mem [inst : DecidableEq ι] (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (j : ι) :
    Pi.single j (L.polarValue j : ℤ) ∈ L := by
  rw [Subsingleton.elim inst (Classical.decEq ι)]
  let _ : DecidableEq ι := Classical.decEq ι
  exact (@Nat.find_spec (fun n : ℕ ↦ 0 < n ∧ Pi.single j (n : ℤ) ∈ L) (Classical.decPred _)
    (L.exists_pos_piSingle_mem j)).2

/-- No positive integer strictly smaller than `L.polarValue j` places a multiple of the `j`-th
standard basis vector into `L`. -/
theorem piSingle_notMem_of_pos_of_lt_polarValue [inst : DecidableEq ι] (L : AddSubgroup (ι → ℤ))
    [L.FiniteIndex] (j : ι) {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < L.polarValue j) :
    Pi.single j (m : ℤ) ∉ L := by
  intro hmem
  rw [Subsingleton.elim inst (Classical.decEq ι)] at hmem
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidablePred (fun n : ℕ ↦ 0 < n ∧ Pi.single j (n : ℤ) ∈ L) := Classical.decPred _
  exact Nat.find_min (L.exists_pos_piSingle_mem j) hm_lt ⟨hm_pos, hmem⟩

/-- An integer multiple `Pi.single j k` of the `j`-th standard basis vector lies in `L` if and
only if `(L.polarValue j : ℤ) ∣ k`. -/
@[simp, grind =]
theorem piSingle_mem_iff_polarValue_dvd [DecidableEq ι] (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (j : ι) (k : ℤ) :
    Pi.single j k ∈ L ↔ (L.polarValue j : ℤ) ∣ k := by
  constructor
  · intro hk
    set t : ℕ := L.polarValue j
    have ht_pos : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr (L.polarValue_pos j)
    set q : ℤ := k / (t : ℤ)
    set r : ℤ := k % (t : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg k ht_pos.ne'
    have hr_lt : r < (t : ℤ) := Int.emod_lt_of_pos k ht_pos
    have hsplit :
        (Pi.single j k : ι → ℤ) - q • (Pi.single j (t : ℤ) : ι → ℤ) =
          (Pi.single j r : ι → ℤ) := by
      ext i
      by_cases hi : i = j
      · subst hi
        have hdecomp := Int.emod_add_mul_ediv k (t : ℤ)
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, q, r]
        rw [sub_eq_iff_eq_add, eq_comm, mul_comm (k / (t : ℤ)) (t : ℤ)]
        exact hdecomp
      · simp [Pi.single_eq_of_ne hi]
    have hr_mem : Pi.single j (r.toNat : ℤ) ∈ L := by
      rw [Int.toNat_of_nonneg hr_nonneg, ← hsplit]
      exact L.sub_mem hk (L.zsmul_mem (L.piSingle_polarValue_mem j) q)
    have hr0 : r.toNat = 0 := by
      by_contra hr_ne
      exact L.piSingle_notMem_of_pos_of_lt_polarValue j (Nat.pos_of_ne_zero hr_ne)
        (Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hr_nonneg]; exact hr_lt)) hr_mem
    have hr_zero : r = 0 := by
      rw [← Int.toNat_of_nonneg hr_nonneg, hr0, Int.ofNat_zero]
    exact Int.dvd_of_emod_eq_zero hr_zero
  · rintro ⟨m, rfl⟩
    have hsmul :
        (Pi.single j ((L.polarValue j : ℤ) * m) : ι → ℤ) =
          m • (Pi.single j (L.polarValue j : ℤ) : ι → ℤ) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [mul_comm]
      · simp [Pi.single_eq_of_ne hi]
    rw [hsmul]
    exact L.zsmul_mem (L.piSingle_polarValue_mem j) m

/-- Uniqueness criterion for `L.polarValue j`: any `t : ℕ` satisfying
`∀ k : ℤ, Pi.single j k ∈ L ↔ (t : ℤ) ∣ k` equals `L.polarValue j`. -/
theorem polarValue_eq_of_dvd_iff [DecidableEq ι] {L : AddSubgroup (ι → ℤ)} [L.FiniteIndex]
    {j : ι} {t : ℕ} (hiff : ∀ k : ℤ, Pi.single j k ∈ L ↔ (t : ℤ) ∣ k) :
    L.polarValue j = t := by
  have hdvd₁ : L.polarValue j ∣ t :=
    Int.natCast_dvd_natCast.mp ((L.piSingle_mem_iff_polarValue_dvd j t).mp ((hiff t).mpr dvd_rfl))
  have hdvd₂ : t ∣ L.polarValue j :=
    Int.natCast_dvd_natCast.mp ((hiff (L.polarValue j)).mp (L.piSingle_polarValue_mem j))
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-- `L.polarValue j` is the least element of `{t : ℕ | 0 < t ∧ Pi.single j (t : ℤ) ∈ L}`. -/
theorem isLeast_polarValue [DecidableEq ι] (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (j : ι) :
    IsLeast {t : ℕ | 0 < t ∧ Pi.single j (t : ℤ) ∈ L} (L.polarValue j) :=
  ⟨⟨L.polarValue_pos j, L.piSingle_polarValue_mem j⟩, fun _ ⟨hm_pos, hm_mem⟩ ↦
    Nat.le_of_dvd hm_pos
      (Int.natCast_dvd_natCast.mp ((L.piSingle_mem_iff_polarValue_dvd j _).mp hm_mem))⟩

/-- The additive order of the `j`-th standard basis coset in `(ι → ℤ) ⧸ L` equals
`L.polarValue j`. -/
theorem addOrderOf_mk_piSingle_eq_polarValue [DecidableEq ι] (L : AddSubgroup (ι → ℤ))
    [L.FiniteIndex] (j : ι) :
    addOrderOf (QuotientAddGroup.mk (Pi.single j (1 : ℤ)) : (ι → ℤ) ⧸ L) = L.polarValue j := by
  have hsingle (n : ℕ) : n • (Pi.single j (1 : ℤ) : ι → ℤ) = Pi.single j (n : ℤ) := by
    ext i
    simp [Pi.single_apply]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, hsingle]
    exact L.piSingle_polarValue_mem j
  · rw [← Int.natCast_dvd_natCast, ← L.piSingle_mem_iff_polarValue_dvd,
      ← QuotientAddGroup.eq_zero_iff, ← hsingle, QuotientAddGroup.mk_nsmul,
      addOrderOf_nsmul_eq_zero]

/-- Each polar value `L.polarValue j` divides the subgroup index `L.index`. -/
theorem polarValue_dvd_index (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (j : ι) :
    L.polarValue j ∣ L.index := by
  classical
  exact Int.natCast_dvd_natCast.mp
    ((L.piSingle_mem_iff_polarValue_dvd j (L.index : ℤ)).mp (L.piSingle_index_mem j))

end PolarValue

section PolarSublatticeAndBox

variable {ι : Type*}

/-- The rectangular polar sublattice of `ι → ℤ` associated to `t : ι → ℕ`, consisting of all
integer vectors whose `j`-th coordinate is divisible by `(t j : ℤ)`. -/
def polarSublattice (t : ι → ℕ) : AddSubgroup (ι → ℤ) where
  carrier := {x : ι → ℤ | ∀ j : ι, (t j : ℤ) ∣ x j}
  zero_mem' _ := dvd_zero _
  add_mem' hx hy j := dvd_add (hx j) (hy j)
  neg_mem' hx j := dvd_neg.mpr (hx j)

/-- Defining equation for `AddSubgroup.polarSublattice`. -/
theorem polarSublattice_def (t : ι → ℕ) :
    polarSublattice t =
      { carrier := {x : ι → ℤ | ∀ j : ι, (t j : ℤ) ∣ x j}
        zero_mem' := fun _ ↦ dvd_zero _
        add_mem' := fun hx hy j ↦ dvd_add (hx j) (hy j)
        neg_mem' := fun hx j ↦ dvd_neg.mpr (hx j) } :=
  rfl

/-- An integer vector `x : ι → ℤ` lies in `AddSubgroup.polarSublattice t` if and only if
`(t j : ℤ) ∣ x j` for every coordinate `j : ι`. -/
@[simp, grind =]
theorem mem_polarSublattice_iff {t : ι → ℕ} {x : ι → ℤ} :
    x ∈ polarSublattice t ↔ ∀ j : ι, (t j : ℤ) ∣ x j :=
  Iff.rfl

/-- `AddSubgroup.polarSublattice t` equals the product subgroup `AddSubgroup.pi Set.univ` of the
cyclic subgroups `AddSubgroup.zmultiples (t j : ℤ)`. -/
theorem polarSublattice_eq_pi (t : ι → ℕ) :
    polarSublattice t = AddSubgroup.pi Set.univ (fun j : ι ↦ zmultiples (t j : ℤ)) := by
  ext x
  simp [mem_polarSublattice_iff, AddSubgroup.mem_pi, Int.mem_zmultiples_iff]

/-- The subgroup index of `AddSubgroup.polarSublattice t` in `ι → ℤ` equals `∏ j, t j`. -/
theorem index_polarSublattice [Fintype ι] (t : ι → ℕ) :
    (polarSublattice t).index = ∏ j : ι, t j := by
  rw [polarSublattice_eq_pi, AddSubgroup.index_pi]
  simp [Int.index_zmultiples]

/-- Whenever `∀ j, 0 < t j`, `AddSubgroup.polarSublattice t` has finite index in `ι → ℤ`. -/
theorem finiteIndex_polarSublattice [Finite ι] {t : ι → ℕ} (ht : ∀ j : ι, 0 < t j) :
    (polarSublattice t).FiniteIndex := by
  let _ := Fintype.ofFinite ι
  exact ⟨by rw [index_polarSublattice]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ht j).ne'⟩

/-- Every finite-index sublattice `L ≤ (ι → ℤ)` contains the polar sublattice
`AddSubgroup.polarSublattice L.polarValue`. -/
theorem polarSublattice_polarValue_le [Finite ι] (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    polarSublattice L.polarValue ≤ L := by
  let _ := Fintype.ofFinite ι
  classical
  intro x hx
  rw [mem_polarSublattice_iff] at hx
  rw [← Finset.univ_sum_single x]
  exact L.sum_mem fun j _ ↦ (L.piSingle_mem_iff_polarValue_dvd j (x j)).mpr (hx j)

/-- The half-open polar box of `t : ι → ℕ` in `ι → ℤ`, consisting of all `w : ι → ℤ` with
`0 ≤ w j < (t j : ℤ)` for every coordinate `j : ι`. -/
def polarBox [Fintype ι] [DecidableEq ι] (t : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun j ↦ (Finset.range (t j)).map Nat.castEmbedding

/-- Defining equation for `AddSubgroup.polarBox`. -/
theorem polarBox_def [Fintype ι] [DecidableEq ι] (t : ι → ℕ) :
    polarBox t = Fintype.piFinset fun j ↦ (Finset.range (t j)).map Nat.castEmbedding :=
  rfl

/-- An integer vector `w : ι → ℤ` belongs to `AddSubgroup.polarBox t` if and only if
`0 ≤ w j ∧ w j < (t j : ℤ)` for every coordinate `j : ι`. -/
@[simp, grind =]
theorem mem_polarBox_iff [Fintype ι] [DecidableEq ι] {t : ι → ℕ} {w : ι → ℤ} :
    w ∈ polarBox t ↔ ∀ j : ι, 0 ≤ w j ∧ w j < (t j : ℤ) := by
  rw [polarBox_def, Fintype.mem_piFinset]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
  constructor
  · rintro ⟨n, hn, hEq⟩
    rw [← hEq]
    exact ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr hn⟩
  · rintro ⟨h0, hlt⟩
    refine ⟨(w j).toNat, ?_, Int.toNat_of_nonneg h0⟩
    exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hlt)

/-- The cardinality of `AddSubgroup.polarBox t` equals `∏ j, t j`. -/
theorem card_polarBox [Fintype ι] [DecidableEq ι] (t : ι → ℕ) :
    (polarBox t).card = ∏ j : ι, t j := by
  rw [polarBox_def, Fintype.card_piFinset]
  simp

/-- Coordinatewise Euclidean remainder modulo `t : ι → ℕ` on `ι → ℤ`. -/
def polarMod (t : ι → ℕ) (w : ι → ℤ) : ι → ℤ :=
  fun j ↦ w j % (t j : ℤ)

/-- Defining equation for `AddSubgroup.polarMod`. -/
theorem polarMod_def (t : ι → ℕ) (w : ι → ℤ) :
    polarMod t w = fun j ↦ w j % (t j : ℤ) :=
  rfl

/-- Coordinate evaluation of `AddSubgroup.polarMod`. -/
@[simp]
theorem polarMod_apply (t : ι → ℕ) (w : ι → ℤ) (j : ι) :
    polarMod t w j = w j % (t j : ℤ) :=
  rfl

/-- When all entries of `t` are strictly positive, `AddSubgroup.polarMod t w` lands in
`AddSubgroup.polarBox t`. -/
theorem polarMod_mem_polarBox [Fintype ι] [DecidableEq ι] {t : ι → ℕ} (ht : ∀ j : ι, 0 < t j)
    (w : ι → ℤ) :
    polarMod t w ∈ polarBox t := by
  rw [mem_polarBox_iff]
  intro j
  have hpos : (0 : ℤ) < (t j : ℤ) := Int.natCast_pos.mpr (ht j)
  exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩

/-- The discrepancy `w - AddSubgroup.polarMod t w` always lies in
`AddSubgroup.polarSublattice t`. -/
theorem sub_polarMod_mem_polarSublattice (t : ι → ℕ) (w : ι → ℤ) :
    w - polarMod t w ∈ polarSublattice t := by
  rw [mem_polarSublattice_iff]
  intro j
  refine ⟨w j / (t j : ℤ), ?_⟩
  simp only [Pi.sub_apply, polarMod_apply]
  have h := Int.emod_add_mul_ediv (w j) (t j : ℤ)
  omega

/-- Any element already inside `AddSubgroup.polarBox t` is fixed by `AddSubgroup.polarMod t`. -/
theorem polarMod_eq_self_of_mem_polarBox [Fintype ι] [DecidableEq ι] {t : ι → ℕ} {w : ι → ℤ}
    (hw : w ∈ polarBox t) :
    polarMod t w = w := by
  rw [mem_polarBox_iff] at hw
  ext j
  exact Int.emod_eq_of_lt (hw j).1 (hw j).2

/-- Two vectors in `AddSubgroup.polarBox t` whose difference lies in
`AddSubgroup.polarSublattice t` must be equal. -/
theorem eq_of_mem_polarBox_of_sub_mem_polarSublattice [Fintype ι] [DecidableEq ι] {t : ι → ℕ}
    {w₁ w₂ : ι → ℤ} (hw₁ : w₁ ∈ polarBox t) (hw₂ : w₂ ∈ polarBox t)
    (hsub : w₁ - w₂ ∈ polarSublattice t) :
    w₁ = w₂ := by
  rw [mem_polarBox_iff] at hw₁ hw₂
  rw [mem_polarSublattice_iff] at hsub
  ext j
  obtain ⟨h0₁, hlt₁⟩ := hw₁ j
  obtain ⟨h0₂, hlt₂⟩ := hw₂ j
  obtain ⟨q, hq⟩ := hsub j
  have hq_diff : w₁ j - w₂ j = (t j : ℤ) * q := hq
  have hq0 : q = 0 := by
    have hlt_abs : -(t j : ℤ) < (t j : ℤ) * q ∧ (t j : ℤ) * q < (t j : ℤ) := by omega
    have ht_pos : (0 : ℤ) < (t j : ℤ) := lt_of_le_of_lt h0₁ hlt₁
    nlinarith
  have hzero : w₁ j - w₂ j = 0 := by rw [hq_diff, hq0, mul_zero]
  omega

/-- `AddSubgroup.polarMod t` is constant on cosets of `AddSubgroup.polarSublattice t`. -/
theorem polarMod_eq_of_sub_mem_polarSublattice {t : ι → ℕ} {w₁ w₂ : ι → ℤ}
    (hsub : w₁ - w₂ ∈ polarSublattice t) :
    polarMod t w₁ = polarMod t w₂ := by
  rw [mem_polarSublattice_iff] at hsub
  ext j
  obtain ⟨q, hq⟩ := hsub j
  have hq_diff : w₁ j - w₂ j = (t j : ℤ) * q := hq
  have hw₁ : w₁ j = w₂ j + (t j : ℤ) * q := by omega
  rw [polarMod_apply, polarMod_apply, hw₁, Int.add_mul_emod_self_left]

end PolarSublatticeAndBox

/- ### Canonical coset bijection and rectangular box counting -/

section BoxCounting

variable {ι : Type*} [Fintype ι]

/-- Whenever `polarSublattice t ≤ L`, the subgroup index `L.index` divides `∏ j, t j`. -/
theorem index_dvd_prod_of_polarSublattice_le {L : AddSubgroup (ι → ℤ)} {t : ι → ℕ}
    (hsub : polarSublattice t ≤ L) :
    L.index ∣ ∏ j : ι, t j := by
  rw [← index_polarSublattice t]
  exact index_dvd_of_le hsub

/-- For any finite-index sublattice `L ≤ (ι → ℤ)`, `L.index` divides `∏ j, L.polarValue j`. -/
theorem index_dvd_prod_polarValue (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.index ∣ ∏ j : ι, L.polarValue j :=
  index_dvd_prod_of_polarSublattice_le L.polarSublattice_polarValue_le

section PolarBoxEquiv

variable [DecidableEq ι]

/-- Canonical bijection between `{w : ι → ℤ // w ∈ polarBox t ∧ w - v ∈ L}` and the relative
quotient `L ⧸ (polarSublattice t).addSubgroupOf L`, valid for every positive tuple `t` satisfying
`polarSublattice t ≤ L` and every translate `v : ι → ℤ`. -/
def polarBoxFilterEquivQuotient (L : AddSubgroup (ι → ℤ)) {t : ι → ℕ}
    (ht : ∀ j : ι, 0 < t j) (hsub : polarSublattice t ≤ L) (v : ι → ℤ) :
    {w : ι → ℤ // w ∈ polarBox t ∧ w - v ∈ L} ≃ L ⧸ (polarSublattice t).addSubgroupOf L where
  toFun w := QuotientAddGroup.mk ⟨w.1 - v, w.2.2⟩
  invFun q :=
    Quotient.liftOn' q
      (fun u ↦
        ⟨polarMod t (u.1 + v), polarMod_mem_polarBox ht (u.1 + v), by
          have hpol : u.1 + v - polarMod t (u.1 + v) ∈ L :=
            hsub (sub_polarMod_mem_polarSublattice t (u.1 + v))
          have hrew : polarMod t (u.1 + v) - v = u.1 - (u.1 + v - polarMod t (u.1 + v)) := by
            abel
          rw [hrew]
          exact L.sub_mem u.2 hpol⟩)
      (fun u₁ u₂ hu ↦ by
        rw [QuotientAddGroup.leftRel_apply, mem_addSubgroupOf] at hu
        have hu' : ∀ j : ι, (t j : ℤ) ∣ -u₁.1 j + u₂.1 j := hu
        have hdiff : (u₂.1 + v) - (u₁.1 + v) ∈ polarSublattice t := by
          rw [mem_polarSublattice_iff]
          intro j
          have heq : ((u₂.1 + v) - (u₁.1 + v)) j = -u₁.1 j + u₂.1 j := by
            dsimp only [Pi.sub_apply, Pi.add_apply]
            ring
          rw [heq]
          exact hu' j
        ext1
        exact (polarMod_eq_of_sub_mem_polarSublattice hdiff).symm)
  left_inv w := by
    ext1
    change polarMod t ((w.1 - v) + v) = w.1
    rw [sub_add_cancel]
    exact polarMod_eq_self_of_mem_polarBox w.2.1
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H u =>
      have hmem : polarMod t (u.1 + v) - v ∈ L := by
        have hpol : u.1 + v - polarMod t (u.1 + v) ∈ L :=
          hsub (sub_polarMod_mem_polarSublattice t (u.1 + v))
        have hrew : polarMod t (u.1 + v) - v = u.1 - (u.1 + v - polarMod t (u.1 + v)) := by
          abel
        rw [hrew]
        exact L.sub_mem u.2 hpol
      change QuotientAddGroup.mk ⟨polarMod t (u.1 + v) - v, hmem⟩ = QuotientAddGroup.mk u
      rw [QuotientAddGroup.eq, mem_addSubgroupOf]
      have hdiff :
          (((-⟨polarMod t (u.1 + v) - v, hmem⟩ + u : L) : ι → ℤ)) =
            (u.1 + v) - polarMod t (u.1 + v) := by
        change -(polarMod t (u.1 + v) - v) + u.1 = (u.1 + v) - polarMod t (u.1 + v)
        abel
      rw [hdiff]
      exact sub_polarMod_mem_polarSublattice t (u.1 + v)

/-- Forward evaluation of `AddSubgroup.polarBoxFilterEquivQuotient`. -/
@[simp]
theorem polarBoxFilterEquivQuotient_apply (L : AddSubgroup (ι → ℤ)) {t : ι → ℕ}
    (ht : ∀ j : ι, 0 < t j) (hsub : polarSublattice t ≤ L) (v : ι → ℤ)
    (w : {w : ι → ℤ // w ∈ polarBox t ∧ w - v ∈ L}) :
    polarBoxFilterEquivQuotient L ht hsub v w = QuotientAddGroup.mk ⟨w.1 - v, w.2.2⟩ :=
  rfl

/-- Inverse evaluation of `AddSubgroup.polarBoxFilterEquivQuotient` on a quotient class `mk u`. -/
@[simp]
theorem polarBoxFilterEquivQuotient_symm_mk (L : AddSubgroup (ι → ℤ)) {t : ι → ℕ}
    (ht : ∀ j : ι, 0 < t j) (hsub : polarSublattice t ≤ L) (v : ι → ℤ) (u : L) :
    ((polarBoxFilterEquivQuotient L ht hsub v).symm (QuotientAddGroup.mk u)).1 =
      polarMod t (u.1 + v) :=
  rfl

/-- Specialization of `AddSubgroup.polarBoxFilterEquivQuotient` to the polar values
`t = L.polarValue` of a finite-index sublattice `L`. -/
noncomputable def polarBoxFilterPolarValueEquivQuotient (L : AddSubgroup (ι → ℤ))
    [L.FiniteIndex] (v : ι → ℤ) :
    {w : ι → ℤ // w ∈ polarBox L.polarValue ∧ w - v ∈ L} ≃
      L ⧸ (polarSublattice L.polarValue).addSubgroupOf L :=
  polarBoxFilterEquivQuotient L L.polarValue_pos L.polarSublattice_polarValue_le v

/-- Forward evaluation of `AddSubgroup.polarBoxFilterPolarValueEquivQuotient`. -/
@[simp]
theorem polarBoxFilterPolarValueEquivQuotient_apply (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (v : ι → ℤ) (w : {w : ι → ℤ // w ∈ polarBox L.polarValue ∧ w - v ∈ L}) :
    polarBoxFilterPolarValueEquivQuotient L v w = QuotientAddGroup.mk ⟨w.1 - v, w.2.2⟩ :=
  rfl

/-- Inverse evaluation of `AddSubgroup.polarBoxFilterPolarValueEquivQuotient` on `mk u`. -/
@[simp]
theorem polarBoxFilterPolarValueEquivQuotient_symm_mk (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (v : ι → ℤ) (u : L) :
    ((polarBoxFilterPolarValueEquivQuotient L v).symm (QuotientAddGroup.mk u)).1 =
      polarMod L.polarValue (u.1 + v) :=
  rfl

/-- Box counting identity for general polar tuples `t`: for `∀ j, 0 < t j` and
`polarSublattice t ≤ L`, the number of translate points in `polarBox t ∩ (v + L)` multiplied by
`L.index` equals `∏ j, t j`. -/
theorem card_polarBox_filter_mul_index (L : AddSubgroup (ι → ℤ)) [DecidablePred (· ∈ L)]
    {t : ι → ℕ} (ht : ∀ j : ι, 0 < t j) (hsub : polarSublattice t ≤ L) (v : ι → ℤ) :
    ((polarBox t).filter (fun w ↦ w - v ∈ L)).card * L.index = ∏ j : ι, t j := by
  have hfin_pol : (polarSublattice t).FiniteIndex := finiteIndex_polarSublattice ht
  have hfin_rel : (polarSublattice t).IsFiniteRelIndex L :=
    isFiniteRelIndex_iff_finiteIndex.mpr inferInstance
  let _ : Fintype (L ⧸ (polarSublattice t).addSubgroupOf L) :=
    fintypeQuotientOfFiniteIndex
  let s : Finset (ι → ℤ) := (polarBox t).filter fun w ↦ w - v ∈ L
  let _ : Fintype {w : ι → ℤ // w ∈ polarBox t ∧ w - v ∈ L} :=
    Fintype.ofEquiv s (Equiv.subtypeEquivRight fun w ↦ by simp [s])
  have hcard : s.card = (polarSublattice t).relIndex L := by
    have heqv : s ≃ {w : ι → ℤ // w ∈ polarBox t ∧ w - v ∈ L} :=
      Equiv.subtypeEquivRight fun w ↦ by simp [s]
    rw [← Fintype.card_coe s, Fintype.card_congr heqv,
      Fintype.card_congr (polarBoxFilterEquivQuotient L ht hsub v),
      ← Nat.card_eq_fintype_card, AddSubgroup.relIndex]
    rfl
  change s.card * L.index = ∏ j : ι, t j
  rw [hcard, relIndex_mul_index hsub, index_polarSublattice]

/-- Exact division form of `AddSubgroup.card_polarBox_filter_mul_index`. -/
theorem card_polarBox_filter_eq_div (L : AddSubgroup (ι → ℤ)) [DecidablePred (· ∈ L)]
    {t : ι → ℕ} (ht : ∀ j : ι, 0 < t j) (hsub : polarSublattice t ≤ L) (v : ι → ℤ) :
    ((polarBox t).filter (fun w ↦ w - v ∈ L)).card = (∏ j : ι, t j) / L.index := by
  have hfin_pol : (polarSublattice t).FiniteIndex := finiteIndex_polarSublattice ht
  have hfinL : L.FiniteIndex := finiteIndex_of_le hsub
  rw [← card_polarBox_filter_mul_index L ht hsub v, Nat.mul_div_cancel _ L.index_pos]

/-- Zero-translate specialization of `AddSubgroup.card_polarBox_filter_mul_index`. -/
theorem card_polarBox_filter_zero_mul_index (L : AddSubgroup (ι → ℤ)) [DecidablePred (· ∈ L)]
    {t : ι → ℕ} (ht : ∀ j : ι, 0 < t j) (hsub : polarSublattice t ≤ L) :
    ((polarBox t).filter (fun w ↦ w ∈ L)).card * L.index = ∏ j : ι, t j := by
  have hcongr : (polarBox t).filter (fun w ↦ w ∈ L) = (polarBox t).filter (fun w ↦ w - 0 ∈ L) :=
    Finset.filter_congr fun w _ ↦ by simp
  rw [hcongr]
  exact card_polarBox_filter_mul_index L ht hsub 0

/-- Exact division form of `AddSubgroup.card_polarBox_filter_zero_mul_index`. -/
theorem card_polarBox_filter_zero_eq_div (L : AddSubgroup (ι → ℤ)) [DecidablePred (· ∈ L)]
    {t : ι → ℕ} (ht : ∀ j : ι, 0 < t j) (hsub : polarSublattice t ≤ L) :
    ((polarBox t).filter (fun w ↦ w ∈ L)).card = (∏ j : ι, t j) / L.index := by
  have hfin_pol : (polarSublattice t).FiniteIndex := finiteIndex_polarSublattice ht
  have hfinL : L.FiniteIndex := finiteIndex_of_le hsub
  rw [← card_polarBox_filter_zero_mul_index L ht hsub, Nat.mul_div_cancel _ L.index_pos]

/-- Polar-value box counting identity for any finite-index sublattice `L ≤ (ι → ℤ)` and any
translate `v : ι → ℤ`. -/
theorem card_polarBox_polarValue_filter_mul_index (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    [DecidablePred (· ∈ L)] (v : ι → ℤ) :
    ((polarBox L.polarValue).filter (fun w ↦ w - v ∈ L)).card * L.index =
      ∏ j : ι, L.polarValue j :=
  card_polarBox_filter_mul_index L L.polarValue_pos L.polarSublattice_polarValue_le v

/-- Exact division form of `AddSubgroup.card_polarBox_polarValue_filter_mul_index`. -/
theorem card_polarBox_polarValue_filter_eq_div (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    [DecidablePred (· ∈ L)] (v : ι → ℤ) :
    ((polarBox L.polarValue).filter (fun w ↦ w - v ∈ L)).card =
      (∏ j : ι, L.polarValue j) / L.index :=
  card_polarBox_filter_eq_div L L.polarValue_pos L.polarSublattice_polarValue_le v

/-- Polar-value box counting identity at the zero translate `v = 0`. -/
theorem card_polarBox_polarValue_filter_zero_mul_index (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    [DecidablePred (· ∈ L)] :
    ((polarBox L.polarValue).filter (fun w ↦ w ∈ L)).card * L.index = ∏ j : ι, L.polarValue j :=
  card_polarBox_filter_zero_mul_index L L.polarValue_pos L.polarSublattice_polarValue_le

/-- Exact division form of `AddSubgroup.card_polarBox_polarValue_filter_zero_mul_index`. -/
theorem card_polarBox_polarValue_filter_zero_eq_div (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    [DecidablePred (· ∈ L)] :
    ((polarBox L.polarValue).filter (fun w ↦ w ∈ L)).card =
      (∏ j : ι, L.polarValue j) / L.index :=
  card_polarBox_filter_zero_eq_div L L.polarValue_pos L.polarSublattice_polarValue_le

end PolarBoxEquiv

end BoxCounting

/- ### Two-dimensional Cramer polar value formulas -/

section CramerFinTwo

open Matrix

/-- Cramer solvability criterion over `ℤ`: when `D = a * d - b * c ≠ 0`, an integer system
`a * x + c * y = u`, `b * x + d * y = v` admits a solution `(x, y) ∈ ℤ × ℤ` if and only if
`D ∣ (d * u - c * v)` and `D ∣ (-b * u + a * v)`. -/
theorem exists_cramer_fin_two_iff (a b c d u v : ℤ) (hdet : a * d - b * c ≠ 0) :
    (∃ x y : ℤ, a * x + c * y = u ∧ b * x + d * y = v) ↔
      (a * d - b * c) ∣ (d * u - c * v) ∧ (a * d - b * c) ∣ (-b * u + a * v) := by
  constructor
  · rintro ⟨x, y, h1, h2⟩
    refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
    · calc
        d * u - c * v = d * (a * x + c * y) - c * (b * x + d * y) := by rw [h1, h2]
        _ = (a * d - b * c) * x := by ring
    · calc
        -b * u + a * v = -b * (a * x + c * y) + a * (b * x + d * y) := by rw [h1, h2]
        _ = (a * d - b * c) * y := by ring
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨x, y, ?_, ?_⟩
    · apply Int.eq_of_mul_eq_mul_left hdet
      calc
        (a * d - b * c) * (a * x + c * y)
          = a * ((a * d - b * c) * x) + c * ((a * d - b * c) * y) := by ring
        _ = a * (d * u - c * v) + c * (-b * u + a * v) := by rw [← hx, ← hy]
        _ = (a * d - b * c) * u := by ring
    · apply Int.eq_of_mul_eq_mul_left hdet
      calc
        (a * d - b * c) * (b * x + d * y)
          = b * ((a * d - b * c) * x) + d * ((a * d - b * c) * y) := by ring
        _ = b * (d * u - c * v) + d * (-b * u + a * v) := by rw [← hx, ← hy]
        _ = (a * d - b * c) * v := by ring

/-- `Nat.gcd b.natAbs d.natAbs` divides `(a * d - b * c).natAbs`. -/
theorem gcd_natAbs_snd_dvd_natAbs_det_fin_two (a b c d : ℤ) :
    Nat.gcd b.natAbs d.natAbs ∣ (a * d - b * c).natAbs := by
  rw [← Int.natCast_dvd]
  have hb : (Nat.gcd b.natAbs d.natAbs : ℤ) ∣ b := Int.gcd_dvd_left b d
  have hd : (Nat.gcd b.natAbs d.natAbs : ℤ) ∣ d := Int.gcd_dvd_right b d
  exact dvd_sub (hd.mul_left a) (hb.mul_right c)

/-- `Nat.gcd a.natAbs c.natAbs` divides `(a * d - b * c).natAbs`. -/
theorem gcd_natAbs_fst_dvd_natAbs_det_fin_two (a b c d : ℤ) :
    Nat.gcd a.natAbs c.natAbs ∣ (a * d - b * c).natAbs := by
  rw [← Int.natCast_dvd]
  have ha : (Nat.gcd a.natAbs c.natAbs : ℤ) ∣ a := Int.gcd_dvd_left a c
  have hc : (Nat.gcd a.natAbs c.natAbs : ℤ) ∣ c := Int.gcd_dvd_right a c
  exact dvd_sub (ha.mul_right d) (hc.mul_left b)

private theorem natAbs_dvd_mul_and_mul_iff_div_gcd_dvd {D u v : ℕ} {k : ℤ}
    (hD : 0 < D) (hg_dvd : Nat.gcd u v ∣ D) :
    (D ∣ v * k.natAbs ∧ D ∣ u * k.natAbs) ↔ ((D / Nat.gcd u v : ℕ) : ℤ) ∣ k := by
  set g := Nat.gcd u v
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ hD.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hg_dvd))
  have hD_eq : D = (D / g) * g := (Nat.div_mul_cancel hg_dvd).symm
  calc
    D ∣ v * k.natAbs ∧ D ∣ u * k.natAbs
      ↔ D ∣ u * k.natAbs ∧ D ∣ v * k.natAbs := and_comm
    _ ↔ D ∣ Nat.gcd (u * k.natAbs) (v * k.natAbs) := Nat.dvd_gcd_iff.symm
    _ ↔ (D / g) * g ∣ g * k.natAbs := by
        rw [Nat.gcd_mul_right u k.natAbs v, mul_comm g k.natAbs]
        nth_rw 1 [hD_eq]
    _ ↔ (D / g) ∣ k.natAbs := by
        rw [mul_comm (D / g) g]
        exact Nat.mul_dvd_mul_iff_left hg_pos
    _ ↔ ((D / g : ℕ) : ℤ) ∣ k := Int.natCast_dvd.symm

/-- Membership criterion for `(k, 0)` in `Matrix.colAddSubgroup !![a, c; b, d]`. -/
theorem piSingle_zero_mem_colAddSubgroup_fin_two_iff {a b c d : ℤ}
    (hdet : a * d - b * c ≠ 0) (k : ℤ) :
    Pi.single (0 : Fin 2) k ∈ Matrix.colAddSubgroup !![a, c; b, d] ↔
      (((a * d - b * c).natAbs / Nat.gcd b.natAbs d.natAbs : ℕ) : ℤ) ∣ k := by
  rw [Matrix.mem_colAddSubgroup_iff]
  have hcol : (∃ x : Fin 2 → ℤ, !![a, c; b, d] *ᵥ x = Pi.single 0 k) ↔
      ∃ x y : ℤ, a * x + c * y = k ∧ b * x + d * y = 0 := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x 0, x 1, ?_, ?_⟩
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨![x, y], ?_⟩
      ext i
      fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hy
  rw [hcol, exists_cramer_fin_two_iff a b c d k 0 hdet]
  simp only [mul_zero, sub_zero, add_zero]
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_neg]
  exact natAbs_dvd_mul_and_mul_iff_div_gcd_dvd (Int.natAbs_pos.mpr hdet)
    (gcd_natAbs_snd_dvd_natAbs_det_fin_two a b c d)

/-- Membership criterion for `(0, k)` in `Matrix.colAddSubgroup !![a, c; b, d]`. -/
theorem piSingle_one_mem_colAddSubgroup_fin_two_iff {a b c d : ℤ}
    (hdet : a * d - b * c ≠ 0) (k : ℤ) :
    Pi.single (1 : Fin 2) k ∈ Matrix.colAddSubgroup !![a, c; b, d] ↔
      (((a * d - b * c).natAbs / Nat.gcd a.natAbs c.natAbs : ℕ) : ℤ) ∣ k := by
  rw [Matrix.mem_colAddSubgroup_iff]
  have hcol : (∃ x : Fin 2 → ℤ, !![a, c; b, d] *ᵥ x = Pi.single 1 k) ↔
      ∃ x y : ℤ, a * x + c * y = 0 ∧ b * x + d * y = k := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x 0, x 1, ?_, ?_⟩
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨![x, y], ?_⟩
      ext i
      fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hy
  rw [hcol, exists_cramer_fin_two_iff a b c d 0 k hdet]
  simp only [mul_zero, zero_sub, zero_add]
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs, Int.natAbs_neg, Int.natAbs_mul,
    Int.natAbs_mul]
  exact natAbs_dvd_mul_and_mul_iff_div_gcd_dvd (Int.natAbs_pos.mpr hdet)
    (gcd_natAbs_fst_dvd_natAbs_det_fin_two a b c d)

/-- First polar value of the `2`-dimensional column sublattice
`Matrix.colAddSubgroup !![a, c; b, d]` when `a * d - b * c ≠ 0`. -/
theorem polarValue_colAddSubgroup_fin_two_zero {a b c d : ℤ} (hdet : a * d - b * c ≠ 0)
    [(Matrix.colAddSubgroup !![a, c; b, d]).FiniteIndex] :
    (Matrix.colAddSubgroup !![a, c; b, d]).polarValue 0 =
      (a * d - b * c).natAbs / Nat.gcd b.natAbs d.natAbs :=
  polarValue_eq_of_dvd_iff (piSingle_zero_mem_colAddSubgroup_fin_two_iff hdet)

/-- Second polar value of the `2`-dimensional column sublattice
`Matrix.colAddSubgroup !![a, c; b, d]` when `a * d - b * c ≠ 0`. -/
theorem polarValue_colAddSubgroup_fin_two_one {a b c d : ℤ} (hdet : a * d - b * c ≠ 0)
    [(Matrix.colAddSubgroup !![a, c; b, d]).FiniteIndex] :
    (Matrix.colAddSubgroup !![a, c; b, d]).polarValue 1 =
      (a * d - b * c).natAbs / Nat.gcd a.natAbs c.natAbs :=
  polarValue_eq_of_dvd_iff (piSingle_one_mem_colAddSubgroup_fin_two_iff hdet)

/-- First polar value of the transposed `2 × 2` column sublattice
`Matrix.colAddSubgroup !![a, b; c, d]` when `a * d - b * c ≠ 0`. -/
theorem polarValue_colAddSubgroup_transpose_fin_two_zero {a b c d : ℤ}
    (hdet : a * d - b * c ≠ 0) [(Matrix.colAddSubgroup !![a, b; c, d]).FiniteIndex] :
    (Matrix.colAddSubgroup !![a, b; c, d]).polarValue 0 =
      (a * d - b * c).natAbs / Nat.gcd c.natAbs d.natAbs := by
  have hdet' : a * d - c * b ≠ 0 := by rwa [mul_comm c b]
  rw [polarValue_colAddSubgroup_fin_two_zero hdet', mul_comm c b]

/-- Second polar value of the transposed `2 × 2` column sublattice
`Matrix.colAddSubgroup !![a, b; c, d]` when `a * d - b * c ≠ 0`. -/
theorem polarValue_colAddSubgroup_transpose_fin_two_one {a b c d : ℤ}
    (hdet : a * d - b * c ≠ 0) [(Matrix.colAddSubgroup !![a, b; c, d]).FiniteIndex] :
    (Matrix.colAddSubgroup !![a, b; c, d]).polarValue 1 =
      (a * d - b * c).natAbs / Nat.gcd a.natAbs b.natAbs := by
  have hdet' : a * d - c * b ≠ 0 := by rwa [mul_comm c b]
  rw [polarValue_colAddSubgroup_fin_two_one hdet', mul_comm c b]

end CramerFinTwo

/- ### Non-vacuity and sharpness witnesses on `ℤ²` -/

section Witnesses

/-- The concrete `2`-dimensional sublattice `span {(4, 1), (2, 3)} ≤ (Fin 2 → ℤ)` has subgroup
index `10`. -/
theorem index_colAddSubgroup_fourOneTwoThree :
    (Matrix.colAddSubgroup !![(4 : ℤ), 2; 1, 3]).index = 10 := by
  have hdet : (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    norm_num
  rw [Matrix.index_colAddSubgroup_eq_natAbs_det hdet, Matrix.det_fin_two_of]
  norm_num

/-- First polar value of `span {(4, 1), (2, 3)} ≤ (Fin 2 → ℤ)` is `10`. -/
theorem polarValue_fourOneTwoThree_zero :
    let _ := Matrix.finiteIndex_colAddSubgroup
      (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
    (Matrix.colAddSubgroup !![(4 : ℤ), 2; 1, 3]).polarValue 0 = 10 := by
  dsimp only
  let _ := Matrix.finiteIndex_colAddSubgroup
    (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
  rw [polarValue_colAddSubgroup_fin_two_zero (by norm_num)]
  norm_num

/-- Second polar value of `span {(4, 1), (2, 3)} ≤ (Fin 2 → ℤ)` is `5`. -/
theorem polarValue_fourOneTwoThree_one :
    let _ := Matrix.finiteIndex_colAddSubgroup
      (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
    (Matrix.colAddSubgroup !![(4 : ℤ), 2; 1, 3]).polarValue 1 = 5 := by
  dsimp only
  let _ := Matrix.finiteIndex_colAddSubgroup
    (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
  rw [polarValue_colAddSubgroup_fin_two_one (by norm_num)]
  norm_num

/-- Sharpness witness: the polar sublattice `polarSublattice L.polarValue` of
`L = span {(4, 1), (2, 3)}` has index `50 > 10` and is therefore strictly contained in `L`. -/
theorem polarSublattice_fourOneTwoThree_lt :
    let L := Matrix.colAddSubgroup !![(4 : ℤ), 2; 1, 3]
    let _ := Matrix.finiteIndex_colAddSubgroup
      (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
    polarSublattice L.polarValue < L := by
  intro L
  dsimp only
  let _ := Matrix.finiteIndex_colAddSubgroup
    (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
  refine lt_of_le_of_ne L.polarSublattice_polarValue_le fun hEq ↦ ?_
  have hidx := congrArg AddSubgroup.index hEq
  rw [index_polarSublattice, Fin.prod_univ_two, polarValue_fourOneTwoThree_zero,
    polarValue_fourOneTwoThree_one, index_colAddSubgroup_fourOneTwoThree] at hidx
  norm_num at hidx

/-- Exact box count on `L = span {(4, 1), (2, 3)}`:
`|(polarBox L.polarValue).filter (· ∈ L)| = 5`. -/
theorem card_polarBox_filter_zero_fourOneTwoThree :
    let L := Matrix.colAddSubgroup !![(4 : ℤ), 2; 1, 3]
    let _ := Matrix.finiteIndex_colAddSubgroup
      (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
    let _ : DecidablePred (· ∈ L) := Classical.decPred _
    ((polarBox L.polarValue).filter (fun w ↦ w ∈ L)).card = 5 := by
  intro L
  dsimp only
  let _ := Matrix.finiteIndex_colAddSubgroup
    (show (!![(4 : ℤ), 2; 1, 3]).det ≠ 0 by rw [Matrix.det_fin_two_of]; norm_num)
  let _ : DecidablePred (· ∈ L) := Classical.decPred _
  rw [card_polarBox_polarValue_filter_zero_eq_div L, Fin.prod_univ_two,
    polarValue_fourOneTwoThree_zero, polarValue_fourOneTwoThree_one,
    index_colAddSubgroup_fourOneTwoThree]
  norm_num

/-- Coprime-index join witness on `ℤ²`: `polarSublattice ![2, 1]` (index `2`) and
`polarSublattice ![3, 1]` (index `3`) span the whole lattice `⊤`. -/
theorem sup_polarSublattice_two_one_three_one_eq_top :
    polarSublattice ![2, 1] ⊔ polarSublattice ![3, 1] = ⊤ := by
  refine sup_eq_top_of_coprime_index ?_
  rw [index_polarSublattice, index_polarSublattice, Fin.prod_univ_two, Fin.prod_univ_two]
  decide

end Witnesses

end AddSubgroup
