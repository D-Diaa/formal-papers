module

public import PaperLib.Combinatorics.Additive.OrderedGroupDensity.Basic
public import Mathlib.Algebra.Order.Pi

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Pi

/-!
# Integer Lattice Shnirel'man Inequality and Basis Theorem

This module specializes the order-theoretic Shnirel'man machinery of
`PaperLib.Combinatorics.Additive.OrderedGroupDensity.Basic` to the partially ordered lattice
group `ι → ℤ` (for `[Finite ι]`, equipped with the product coordinatewise order):

- `Set.finite_Ioo_pi_int`: finiteness of open coordinate boxes `(a, b)` in `ι → ℤ`.
- `AddGroup.posAtoms_pi_int_eq_range_single`: identification of the atoms of `AddGroup.posCone`
  on `ι → ℤ` as the standard unit basis vectors `Pi.single i 1`.
- `AddGroup.lattice_shnirelmann_inequality`, `AddGroup.one_sub_latticeDensity_sumWithZero_le`, and
  `AddGroup.one_sub_latticeDensity_nsmulWithZero_le`: unconditional Shnirel'man addition
  inequality and $h$-fold inductive bounds for `ι → ℤ`.
- `AddGroup.exists_lattice_basis_of_pos` and
  `AddGroup.exists_nsmulWithZero_eq_insert_zero_posCone_pi_int_of_pos`: lattice Shnirel'man
  basis theorem showing every positive-density subset spans `insert 0 (posCone _)`.

## Main declarations

- `Set.finite_Ioo_pi_int`.
- `AddGroup.posAtoms_pi_int_eq_range_single`.
- `AddGroup.lattice_shnirelmann_inequality`, `AddGroup.one_sub_latticeDensity_sumWithZero_le`,
  `AddGroup.one_sub_latticeDensity_nsmulWithZero_le`, `AddGroup.exists_lattice_basis_of_pos`,
  `AddGroup.exists_nsmulWithZero_eq_insert_zero_posCone_pi_int_of_pos`.
-/

namespace Set

/-- Open intervals `Set.Ioo a b` in `ι → ℤ` are finite whenever `ι` is finite. -/
public theorem finite_Ioo_pi_int {ι : Type*} [Finite ι] (a b : ι → ℤ) : (Set.Ioo a b).Finite := by
  have hIcc : (Set.Icc a b).Finite := by
    rw [← Set.pi_univ_Icc]
    exact Set.Finite.pi fun i ↦ Set.finite_Icc (a i) (b i)
  exact hIcc.subset Set.Ioo_subset_Icc_self

end Set

namespace AddGroup

section LatticePoints

private lemma exists_pos_coord_of_pos {ι : Type*} {x : ι → ℤ} (hx : (0 : ι → ℤ) < x) :
    ∃ i : ι, 0 < x i := by
  by_contra hnone
  push Not at hnone
  exact hx.not_ge fun i ↦ hnone i

private lemma single_one_pos {ι : Type*} [DecidableEq ι] (i : ι) :
    (0 : ι → ℤ) < Pi.single i (1 : ℤ) := by
  refine lt_of_le_of_ne (fun j ↦ ?_) fun h0 ↦ ?_
  · by_cases hji : j = i <;> simp [hji]
  · have h1 := congrFun h0 i
    simp at h1

private lemma single_one_le_of_pos_coord {ι : Type*} [DecidableEq ι] {x : ι → ℤ}
    (hx : (0 : ι → ℤ) ≤ x) {i : ι} (hxi : 0 < x i) : Pi.single i (1 : ℤ) ≤ x := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simpa using Int.add_one_le_of_lt hxi
  · simp only [Pi.single_apply, hji, ↓reduceIte]
    exact hx j

/-- Atoms of `AddGroup.posCone (ι → ℤ)` are exactly the standard unit vectors `Pi.single i 1`. -/
public theorem posAtoms_pi_int_eq_range_single {ι : Type*} [DecidableEq ι] :
    posAtoms (ι → ℤ) = Set.range (fun i : ι ↦ Pi.single i (1 : ℤ)) := by
  ext x
  simp only [mem_posAtoms, Set.mem_range]
  constructor
  · rintro ⟨hxpos, hIoo⟩
    obtain ⟨i, hxi⟩ := exists_pos_coord_of_pos hxpos
    refine ⟨i, ?_⟩
    have he_pos := single_one_pos i
    have he_le := single_one_le_of_pos_coord hxpos.le hxi
    by_contra hne
    have hmem : Pi.single i (1 : ℤ) ∈ Set.Ioo 0 x := ⟨he_pos, lt_of_le_of_ne he_le hne⟩
    rw [hIoo] at hmem
    exact Set.notMem_empty _ hmem
  · rintro ⟨i, rfl⟩
    refine ⟨single_one_pos i, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro y ⟨hy0, hylt⟩
    have hy_zero : ∀ j, j ≠ i → y j = 0 := fun j hji ↦ by
      have h1 : 0 ≤ y j := hy0.le j
      have h2 : y j ≤ 0 := by simpa [hji] using hylt.le j
      exact le_antisymm h2 h1
    have hy_i : 0 ≤ y i ∧ y i ≤ 1 := ⟨hy0.le i, by simpa using hylt.le i⟩
    rcases (by omega : y i = 0 ∨ y i = 1) with h0 | h1
    · apply hy0.ne'
      ext j
      by_cases hji : j = i
      · subst hji; exact h0
      · exact hy_zero j hji
    · apply hylt.ne
      ext j
      by_cases hji : j = i
      · subst hji; simpa using h1
      · simpa [hji] using hy_zero j hji

/-- **Lattice Shnirel'man inequality**: unconditionally for any subsets `A, B` of `ι → ℤ`
(`[Finite ι]`), `σ_𝒥(A) + σ_𝒥(B) - σ_𝒥(A) σ_𝒥(B) ≤ σ_𝒥(A +₀ B)`. -/
public theorem lattice_shnirelmann_inequality {ι : Type*} [Finite ι] (A B : Set (ι → ℤ)) :
    let 𝒥 := downwardFinitePosSubsets (ι → ℤ)
    Set.familyDensity 𝒥 A + Set.familyDensity 𝒥 B -
        Set.familyDensity 𝒥 A * Set.familyDensity 𝒥 B ≤
      Set.familyDensity 𝒥 (Set.addWithZero A B) := by
  classical
  intro 𝒥
  by_cases hB0 : Set.familyDensity 𝒥 B = 0
  · rw [hB0, add_zero, mul_zero, sub_zero]
    exact Set.familyDensity_mono (Set.subset_addWithZero_left A B)
      (fun _ hJ ↦ finite_of_mem_downwardFinitePosSubsets hJ)
  have hBpos : 0 < Set.familyDensity 𝒥 B :=
    lt_of_le_of_ne (Set.familyDensity_nonneg _ _) (Ne.symm hB0)
  refine shnirelmann_inequality_downward_right fun J hJ x hx ↦ ?_
  have hxpos : (0 : ι → ℤ) < x :=
    (mem_posCone (ι → ℤ)).mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hx.1)
  obtain ⟨i, hxi⟩ := exists_pos_coord_of_pos hxpos
  have heAtom : Pi.single i (1 : ℤ) ∈ posAtoms (ι → ℤ) := by
    rw [posAtoms_pi_int_eq_range_single]
    exact ⟨i, rfl⟩
  have heB : Pi.single i (1 : ℤ) ∈ B := Set.mem_of_singleton_mem_of_familyDensity_pos
    ((singleton_mem_downwardFinitePosSubsets_iff).mpr heAtom) hBpos
  have he_le := single_one_le_of_pos_coord hxpos.le hxi
  have he_ne : Pi.single i (1 : ℤ) ≠ x := fun heq ↦ hx.2 (heq ▸ heB)
  exact ⟨⟨Pi.single i 1, ⟨(mem_posAtoms _).mp heAtom |>.1, lt_of_le_of_ne he_le he_ne⟩, heB⟩,
    (Set.finite_Ioo_pi_int 0 x).inter_of_left B⟩

/-- Inductive complement bound `1 - σ_𝒥(∑₀ As) ≤ ∏ (1 - σ_𝒥(A))` on `ι → ℤ`. -/
public theorem one_sub_latticeDensity_sumWithZero_le {ι : Type*} [Finite ι] :
    ∀ As : List (Set (ι → ℤ)),
      1 - Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) (List.sumWithZero As) ≤
        (As.map fun A ↦ 1 - Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) A).prod
  | [] => by
    simp only [List.sumWithZero_nil, List.map_nil, List.prod_nil]
    linarith [Set.familyDensity_nonneg (downwardFinitePosSubsets (ι → ℤ)) ({0} : Set (ι → ℤ))]
  | A :: As => by
    rw [List.sumWithZero_cons_eq_addWithZero, List.map_cons, List.prod_cons]
    have hih := one_sub_latticeDensity_sumWithZero_le As
    have hsh := lattice_shnirelmann_inequality A (List.sumWithZero As)
    have hineq : 1 - Set.familyDensity (downwardFinitePosSubsets (ι → ℤ))
          (Set.addWithZero A (List.sumWithZero As)) ≤
        (1 - Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) A) *
          (1 - Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) (List.sumWithZero As)) := by
      linarith
    exact hineq.trans (mul_le_mul_of_nonneg_left hih
      (sub_nonneg.mpr (Set.familyDensity_le_one _ _)))

/-- $h$-fold inductive complement bound `1 - σ_𝒥(h •₀ A) ≤ (1 - σ_𝒥(A)) ^ h` on `ι → ℤ`. -/
public theorem one_sub_latticeDensity_nsmulWithZero_le {ι : Type*} [Finite ι]
    (A : Set (ι → ℤ)) (h : ℕ) :
    1 - Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) (Set.nsmulWithZero A h) ≤
      (1 - Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) A) ^ h := by
  rw [Set.nsmulWithZero_eq_sumWithZero]
  simpa [List.map_replicate] using one_sub_latticeDensity_sumWithZero_le (List.replicate h A)

/-- **Lattice Shnirel'man basis theorem**: every subset `A` of `ι → ℤ` (`[Finite ι]`) with
positive downward density is a finite-order basis for `insert 0 (posCone (ι → ℤ))`. -/
public theorem exists_lattice_basis_of_pos {ι : Type*} [Finite ι] {A : Set (ι → ℤ)}
    (hpos : 0 < Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) A) :
    ∃ h : ℕ, 1 ≤ h ∧ insert (0 : ι → ℤ) (posCone (ι → ℤ)) ⊆ Set.nsmulWithZero A h := by
  classical
  refine exists_insert_zero_posCone_subset_nsmulWithZero_of_pos
    (fun x _ ↦ Set.finite_Ioo_pi_int 0 x) ?_ hpos
  intro J hJ x hx
  have hxpos : (0 : ι → ℤ) < x :=
    (mem_posCone (ι → ℤ)).mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hx.1)
  obtain ⟨i, hxi⟩ := exists_pos_coord_of_pos hxpos
  have heAtom : Pi.single i (1 : ℤ) ∈ posAtoms (ι → ℤ) := by
    rw [posAtoms_pi_int_eq_range_single]
    exact ⟨i, rfl⟩
  have heA : Pi.single i (1 : ℤ) ∈ A := Set.mem_of_singleton_mem_of_familyDensity_pos
    ((singleton_mem_downwardFinitePosSubsets_iff).mpr heAtom) hpos
  have he_le := single_one_le_of_pos_coord hxpos.le hxi
  exact ⟨Pi.single i 1, ⟨(mem_posAtoms _).mp heAtom |>.1,
    lt_of_le_of_ne he_le fun heq ↦ hx.2 (heq ▸ heA)⟩, heA⟩

private lemma nsmulWithZero_subset_insert_zero_posCone {ι : Type*} {A : Set (ι → ℤ)}
    (hA : A ⊆ posCone (ι → ℤ)) :
    ∀ k : ℕ, Set.nsmulWithZero A k ⊆ insert (0 : ι → ℤ) (posCone (ι → ℤ))
  | 0 => by simp
  | k + 1 => by
    rw [Set.nsmulWithZero_succ]
    intro z hz
    rw [Set.mem_addWithZero] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ insert (0 : ι → ℤ) (posCone (ι → ℤ)) := by
      rcases ha with rfl | ha'
      · exact Set.mem_insert 0 _
      · exact nsmulWithZero_subset_insert_zero_posCone hA k ha'
    have hb' : b ∈ insert (0 : ι → ℤ) (posCone (ι → ℤ)) := by
      rcases hb with rfl | hb'
      · exact Set.mem_insert 0 _
      · exact Or.inr (hA hb')
    rcases ha' with rfl | ha_pos <;> rcases hb' with rfl | hb_pos
    · simp
    · simpa using Or.inr hb_pos
    · simpa using Or.inr ha_pos
    · exact Or.inr (add_mem_posCone_of_addRightMono ha_pos hb_pos)

/-- When additionally `A ⊆ posCone (ι → ℤ)`, `0 < σ_𝒥(A)` yields the equality
`h •₀ A = insert 0 (posCone (ι → ℤ))` for some `h ≥ 1`. -/
public theorem exists_nsmulWithZero_eq_insert_zero_posCone_pi_int_of_pos {ι : Type*} [Finite ι]
    {A : Set (ι → ℤ)} (hA : A ⊆ posCone (ι → ℤ))
    (hpos : 0 < Set.familyDensity (downwardFinitePosSubsets (ι → ℤ)) A) :
    ∃ h : ℕ, 1 ≤ h ∧ Set.nsmulWithZero A h = insert (0 : ι → ℤ) (posCone (ι → ℤ)) := by
  obtain ⟨h, hh, hsub⟩ := exists_lattice_basis_of_pos hpos
  exact ⟨h, hh, Set.Subset.antisymm (nsmulWithZero_subset_insert_zero_posCone hA h) hsub⟩

end LatticePoints

end AddGroup
