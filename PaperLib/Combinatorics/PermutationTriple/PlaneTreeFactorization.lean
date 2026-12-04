module

public import PaperLib.Combinatorics.PermutationTriple.Ramification
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Linarith

/-!
# Plane-Tree Permutation-Triple Factorizations with Prescribed Cycle Profiles

This module develops existence, necessity, conjugacy, and non-uniqueness for bicolored plane trees
(`TauCeti.PermutationTriple.IsPlaneTree`) with prescribed nontrivial cycle multiplicities
`(d₀, d₁)` over branch points `0` and `1`:

* **Cycle-multiplicity predicates (`HasCycleMultiplicity`, `nontrivialCycleProfile`)**:
  `HasCycleMultiplicity σ d` asserts that every cycle length `j ≥ 2` occurs `d j` times in
  `σ.partition.parts`. The canonical finitely supported profile `nontrivialCycleProfile σ`
  determines `σ.partition.parts`, conjugacy, `σ.reflectionLength`, and `σ.support.card`.
* **Admissible profiles (`IsAdmissiblePlaneTreeProfile`)**: `1 ≤ m`, `d₀, d₁ : ℕ →₀ ℕ` supported
  on `{j | 2 ≤ j}`, `∑ (j - 1) d₀(j) + ∑ (j - 1) d₁(j) + 1 = m`, `∑ j d₀(j) ≤ m`, and
  `∑ j d₁(j) ≤ m`. Necessity holds for every plane tree via `isPlaneTree_iff_reflectionLength_add`.
* **Existence (`exists_isPlaneTree_of_isAdmissiblePlaneTreeProfile`)**: every admissible profile is
  realized by a plane tree `t : PermutationTriple m`, proved by strong induction on `m` via
  fixed-point cycle attachment and `List.IsSwapForest.orbitCount_mul_add_length`, together with a
  `Finset.Icc 2 n` function form (`exists_isPlaneTree_of_finset_profile`).
* **Conjugacy and witnesses**: plane trees with identical `(d₀, d₁)` have pairwise conjugate
  components (`isConj_components_of_hasCycleMultiplicity`) and are simultaneously conjugate when
  one branch vanishes (`equivalent_of_isPlaneTree_of_eq_zero_right`, `_left`). In degree `6` with
  `(Finsupp.single 4 1, Finsupp.single 2 2)`, two explicit plane trees are not simultaneously
  conjugate (`planeTreeNonUniqueWitness_spec`), and
  `not_isAdmissiblePlaneTreeProfile_support_overflow` shows sharpness of the support-size bound.

## Main declarations

* `TauCeti.PermutationTriple.HasCycleMultiplicity`, `nontrivialCycleProfile`,
  `HasCycleMultiplicity.isConj_of_eq`, `HasCycleMultiplicity.reflectionLength_eq`,
  `HasCycleMultiplicity.support_sum_le`.
* `TauCeti.PermutationTriple.IsAdmissiblePlaneTreeProfile`,
  `IsPlaneTree.isAdmissiblePlaneTreeProfile`.
* `TauCeti.PermutationTriple.exists_isPlaneTree_of_isAdmissiblePlaneTreeProfile`,
  `exists_isPlaneTree_hasCycleMultiplicity_iff`, `exists_isPlaneTree_of_finset_profile`.
* `TauCeti.PermutationTriple.isConj_components_of_hasCycleMultiplicity`,
  `equivalent_of_isPlaneTree_of_eq_zero_right`, `equivalent_of_isPlaneTree_of_eq_zero_left`.
* `TauCeti.PermutationTriple.planeTreeNonUniqueWitness₁`, `planeTreeNonUniqueWitness₂`,
  `planeTreeNonUniqueWitness_spec`, `not_isAdmissiblePlaneTreeProfile_support_overflow`.
-/

public section

namespace TauCeti.PermutationTriple

open Equiv Equiv.Perm

/-! ### Cycle-multiplicity predicates and nontrivial cycle profiles -/

section CycleMultiplicity

variable {m n : ℕ}

/-- A permutation `σ : Perm (Fin m)` has nontrivial cycle multiplicity `d : ℕ → ℕ` if every cycle
length `j ≥ 2` occurs `d j` times in the full cycle partition `σ.partition.parts`. -/
def HasCycleMultiplicity (σ : Perm (Fin m)) (d : ℕ → ℕ) : Prop :=
  ∀ j, 2 ≤ j → σ.partition.parts.count j = d j

/-- Defining formula for `TauCeti.PermutationTriple.HasCycleMultiplicity`. -/
theorem hasCycleMultiplicity_def (σ : Perm (Fin m)) (d : ℕ → ℕ) :
    HasCycleMultiplicity σ d ↔ ∀ j, 2 ≤ j → σ.partition.parts.count j = d j :=
  Iff.rfl

/-- Characterization of `HasCycleMultiplicity` in terms of `σ.partition.parts.count`. -/
@[grind =] theorem hasCycleMultiplicity_iff (σ : Perm (Fin m)) (d : ℕ → ℕ) :
    HasCycleMultiplicity σ d ↔ ∀ j, 2 ≤ j → σ.partition.parts.count j = d j :=
  Iff.rfl

/-- Characterization of `HasCycleMultiplicity` in terms of `σ.cycleType.count`. -/
theorem hasCycleMultiplicity_iff_cycleType_count (σ : Perm (Fin m)) (d : ℕ → ℕ) :
    HasCycleMultiplicity σ d ↔ ∀ j, 2 ≤ j → σ.cycleType.count j = d j :=
  forall_congr' fun j ↦ imp_congr_right fun hj ↦ by
    rw [count_parts_partition_of_ne_one σ (by omega)]

/-- The canonical finitely supported nontrivial cycle profile of `σ : Perm (Fin m)`, recording the
multiplicity of every cycle of length at least `2`. -/
def nontrivialCycleProfile (σ : Perm (Fin m)) : ℕ →₀ ℕ :=
  Multiset.toFinsupp σ.cycleType

/-- Defining formula for `TauCeti.PermutationTriple.nontrivialCycleProfile`. -/
theorem nontrivialCycleProfile_def (σ : Perm (Fin m)) :
    nontrivialCycleProfile σ = Multiset.toFinsupp σ.cycleType := by rfl

/-- Pointwise evaluation of `nontrivialCycleProfile σ` at `j` counts cycles of length `j`. -/
@[simp, grind =] theorem nontrivialCycleProfile_apply (σ : Perm (Fin m)) (j : ℕ) :
    nontrivialCycleProfile σ j = σ.cycleType.count j := by rfl

/-- Every cycle length in the support of `nontrivialCycleProfile σ` is at least `2`. -/
theorem two_le_of_mem_support_nontrivialCycleProfile {σ : Perm (Fin m)} {j : ℕ}
    (hj : j ∈ (nontrivialCycleProfile σ).support) : 2 ≤ j := by
  rw [nontrivialCycleProfile_def, Multiset.toFinsupp_support, Multiset.mem_toFinset] at hj
  exact two_le_of_mem_cycleType hj

/-- Every permutation satisfies `HasCycleMultiplicity` with its canonical
`nontrivialCycleProfile`. -/
theorem hasCycleMultiplicity_nontrivialCycleProfile (σ : Perm (Fin m)) :
    HasCycleMultiplicity σ (nontrivialCycleProfile σ) :=
  (hasCycleMultiplicity_iff_cycleType_count σ _).mpr fun _ _ ↦ rfl

@[simp, grind =] theorem nontrivialCycleProfile_one :
    nontrivialCycleProfile (1 : Perm (Fin m)) = 0 := by simp [nontrivialCycleProfile_def]

@[simp, grind =] theorem nontrivialCycleProfile_conj (τ σ : Perm (Fin m)) :
    nontrivialCycleProfile (τ * σ * τ⁻¹) = nontrivialCycleProfile σ := by
  simp [nontrivialCycleProfile_def]

@[simp, grind =] theorem nontrivialCycleProfile_permCongr (e : Fin m ≃ Fin n) (σ : Perm (Fin m)) :
    nontrivialCycleProfile (e.permCongr σ) = nontrivialCycleProfile σ := by
  simp [nontrivialCycleProfile_def]

@[simp, grind =] theorem nontrivialCycleProfile_inv (σ : Perm (Fin m)) :
    nontrivialCycleProfile σ⁻¹ = nontrivialCycleProfile σ := by
  simp [nontrivialCycleProfile_def]

/-- For a finitely supported profile `d` supported on `{j | 2 ≤ j}`, `HasCycleMultiplicity σ d`
holds if and only if `nontrivialCycleProfile σ = d`. -/
theorem hasCycleMultiplicity_finsupp_iff {σ : Perm (Fin m)} {d : ℕ →₀ ℕ}
    (hd : ∀ j ∈ d.support, 2 ≤ j) :
    HasCycleMultiplicity σ d ↔ nontrivialCycleProfile σ = d := by
  rw [hasCycleMultiplicity_iff_cycleType_count, Finsupp.ext_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ h j⟩
  by_cases hj : 2 ≤ j
  · exact h j hj
  · have hσ : σ.cycleType.count j = 0 :=
      Multiset.count_eq_zero_of_notMem fun hmem ↦ hj (two_le_of_mem_cycleType hmem)
    have hd0 : d j = 0 := by
      by_contra hne
      exact hj (hd j (Finsupp.mem_support_iff.mpr hne))
    simp [hσ, hd0]

/-- For `d` supported on `{j | 2 ≤ j}`, `HasCycleMultiplicity σ d` is equivalent to
`σ.cycleType = d.toMultiset`. -/
theorem hasCycleMultiplicity_iff_cycleType_eq {σ : Perm (Fin m)} {d : ℕ →₀ ℕ}
    (hd : ∀ j ∈ d.support, 2 ≤ j) :
    HasCycleMultiplicity σ d ↔ σ.cycleType = d.toMultiset := by
  rw [hasCycleMultiplicity_finsupp_iff hd, nontrivialCycleProfile_def, Multiset.toFinsupp_eq_iff]

@[simp, grind =] theorem hasCycleMultiplicity_conj_iff (τ σ : Perm (Fin m)) (d : ℕ → ℕ) :
    HasCycleMultiplicity (τ * σ * τ⁻¹) d ↔ HasCycleMultiplicity σ d := by
  simp [hasCycleMultiplicity_def]

/-- If `σ` has cycle multiplicity `d`, then so does any conjugate `τ * σ * τ⁻¹`. -/
theorem HasCycleMultiplicity.conj {σ : Perm (Fin m)} {d : ℕ → ℕ}
    (h : HasCycleMultiplicity σ d) (τ : Perm (Fin m)) : HasCycleMultiplicity (τ * σ * τ⁻¹) d :=
  (hasCycleMultiplicity_conj_iff τ σ d).mpr h

@[simp, grind =] theorem hasCycleMultiplicity_permCongr_iff (e : Fin m ≃ Fin n)
    (σ : Perm (Fin m)) (d : ℕ → ℕ) :
    HasCycleMultiplicity (e.permCongr σ) d ↔ HasCycleMultiplicity σ d := by
  simp [hasCycleMultiplicity_def]

/-- If `σ` has cycle multiplicity `d`, then so does `e.permCongr σ`. -/
theorem HasCycleMultiplicity.permCongr {σ : Perm (Fin m)} {d : ℕ → ℕ}
    (h : HasCycleMultiplicity σ d) (e : Fin m ≃ Fin n) : HasCycleMultiplicity (e.permCongr σ) d :=
  (hasCycleMultiplicity_permCongr_iff e σ d).mpr h

@[simp, grind =] theorem hasCycleMultiplicity_inv_iff (σ : Perm (Fin m)) (d : ℕ → ℕ) :
    HasCycleMultiplicity σ⁻¹ d ↔ HasCycleMultiplicity σ d := by simp [hasCycleMultiplicity_def]

/-- If `σ` has cycle multiplicity `d`, then so does `σ⁻¹`. -/
theorem HasCycleMultiplicity.inv {σ : Perm (Fin m)} {d : ℕ → ℕ}
    (h : HasCycleMultiplicity σ d) : HasCycleMultiplicity σ⁻¹ d :=
  (hasCycleMultiplicity_inv_iff σ d).mpr h

/-- Two permutations of `Fin m` with the same nontrivial cycle multiplicities have equal
`cycleType`. -/
theorem HasCycleMultiplicity.cycleType_eq {σ τ : Perm (Fin m)} {d : ℕ → ℕ}
    (hσ : HasCycleMultiplicity σ d) (hτ : HasCycleMultiplicity τ d) :
    σ.cycleType = τ.cycleType := by
  ext j
  by_cases hj : 2 ≤ j
  · rw [(hasCycleMultiplicity_iff_cycleType_count σ d).mp hσ j hj,
      (hasCycleMultiplicity_iff_cycleType_count τ d).mp hτ j hj]
  · rw [Multiset.count_eq_zero_of_notMem fun hm ↦ hj (two_le_of_mem_cycleType hm),
      Multiset.count_eq_zero_of_notMem fun hm ↦ hj (two_le_of_mem_cycleType hm)]

/-- Two permutations of `Fin m` with the same nontrivial cycle multiplicities have equal full
cycle partitions `partition.parts`. -/
theorem HasCycleMultiplicity.parts_partition_eq {σ τ : Perm (Fin m)} {d : ℕ → ℕ}
    (hσ : HasCycleMultiplicity σ d) (hτ : HasCycleMultiplicity τ d) :
    σ.partition.parts = τ.partition.parts := by
  have hct := hσ.cycleType_eq hτ
  have hsupp : σ.support.card = τ.support.card := by rw [← sum_cycleType, ← sum_cycleType, hct]
  rw [parts_partition, parts_partition, hct, hsupp]

/-- Two permutations of `Fin m` with the same nontrivial cycle multiplicities are conjugate in
`Equiv.Perm (Fin m)`. -/
theorem HasCycleMultiplicity.isConj_of_eq {σ τ : Perm (Fin m)} {d : ℕ → ℕ}
    (hσ : HasCycleMultiplicity σ d) (hτ : HasCycleMultiplicity τ d) : IsConj σ τ :=
  partition_eq_of_isConj.mpr (Nat.Partition.ext (hσ.parts_partition_eq hτ))

@[simp] theorem hasCycleMultiplicity_zero_fun_iff {σ : Perm (Fin m)} :
    HasCycleMultiplicity σ (0 : ℕ → ℕ) ↔ σ = 1 := by
  have h : HasCycleMultiplicity σ (0 : ℕ →₀ ℕ) ↔ σ = 1 := by
    rw [hasCycleMultiplicity_iff_cycleType_eq (by simp), map_zero, cycleType_eq_zero]
  simpa using h

theorem hasCycleMultiplicity_zero_iff {σ : Perm (Fin m)} :
    HasCycleMultiplicity σ (0 : ℕ →₀ ℕ) ↔ σ = 1 := by
  simp

private lemma sum_map_toMultiset (d : ℕ →₀ ℕ) (f : ℕ → ℕ) :
    (d.toMultiset.map f).sum = d.sum (fun j c ↦ f j * c) := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b g ha hb ih =>
    rw [map_add, Finsupp.toMultiset_single, Multiset.map_add, Multiset.sum_add,
      Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
      smul_eq_mul, ih, Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
      Finsupp.sum_single_index (mul_zero _), mul_comm]

private lemma sum_map_sub_one_parts_eq_cycleType (σ : Perm (Fin m)) :
    (σ.partition.parts.map (· - 1)).sum = (σ.cycleType.map (· - 1)).sum := by
  rw [parts_partition, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate]; simp

/-- Reflection length expressed in terms of a finitely supported nontrivial cycle profile:
`σ.reflectionLength = d.sum (fun j c ↦ (j - 1) * c)`. -/
theorem HasCycleMultiplicity.reflectionLength_eq {σ : Perm (Fin m)} {d : ℕ →₀ ℕ}
    (hd : ∀ j ∈ d.support, 2 ≤ j) (hσ : HasCycleMultiplicity σ d) :
    σ.reflectionLength = d.sum (fun j c ↦ (j - 1) * c) := by
  rw [reflectionLength_eq_sum_pred_parts, sum_map_sub_one_parts_eq_cycleType,
    (hasCycleMultiplicity_iff_cycleType_eq hd).mp hσ, sum_map_toMultiset]

/-- The support size of a permutation with finitely supported nontrivial cycle profile `d` equals
`d.sum (fun j c ↦ j * c)`. -/
theorem HasCycleMultiplicity.card_support_eq {σ : Perm (Fin m)} {d : ℕ →₀ ℕ}
    (hd : ∀ j ∈ d.support, 2 ≤ j) (hσ : HasCycleMultiplicity σ d) :
    σ.support.card = d.sum (fun j c ↦ j * c) := by
  rw [← sum_cycleType, (hasCycleMultiplicity_iff_cycleType_eq hd).mp hσ]
  simpa only [Multiset.map_id', id_eq] using sum_map_toMultiset d id

/-- The total length `d.sum (fun j c ↦ j * c)` of all nontrivial cycles of `σ : Perm (Fin m)` is
at most `m`. -/
theorem HasCycleMultiplicity.support_sum_le {σ : Perm (Fin m)} {d : ℕ →₀ ℕ}
    (hd : ∀ j ∈ d.support, 2 ≤ j) (hσ : HasCycleMultiplicity σ d) :
    d.sum (fun j c ↦ j * c) ≤ m := by
  rw [← hσ.card_support_eq hd]
  simpa only [Fintype.card_fin] using σ.support.card_le_univ

end CycleMultiplicity

/-! ### Admissible plane-tree profiles and necessity -/

section AdmissibleProfiles

variable {m : ℕ}

/-- A degree `m` and pair of finitely supported nontrivial cycle profiles `(d₀, d₁)` form an
*admissible plane-tree profile* if `1 ≤ m`, both profiles are supported on cycle lengths `≥ 2`,
their ramification excesses satisfy `∑ (j - 1) d₀(j) + ∑ (j - 1) d₁(j) + 1 = m`, and each
total nontrivial cycle support size is at most `m`. -/
def IsAdmissiblePlaneTreeProfile (m : ℕ) (d₀ d₁ : ℕ →₀ ℕ) : Prop :=
  1 ≤ m ∧ (∀ j ∈ d₀.support, 2 ≤ j) ∧ (∀ j ∈ d₁.support, 2 ≤ j) ∧
  d₀.sum (fun j c ↦ (j - 1) * c) + d₁.sum (fun j c ↦ (j - 1) * c) + 1 = m ∧
  d₀.sum (fun j c ↦ j * c) ≤ m ∧ d₁.sum (fun j c ↦ j * c) ≤ m

/-- Defining formula for `TauCeti.PermutationTriple.IsAdmissiblePlaneTreeProfile`. -/
theorem isAdmissiblePlaneTreeProfile_def (m : ℕ) (d₀ d₁ : ℕ →₀ ℕ) :
    IsAdmissiblePlaneTreeProfile m d₀ d₁ ↔
      1 ≤ m ∧ (∀ j ∈ d₀.support, 2 ≤ j) ∧ (∀ j ∈ d₁.support, 2 ≤ j) ∧
      d₀.sum (fun j c ↦ (j - 1) * c) + d₁.sum (fun j c ↦ (j - 1) * c) + 1 = m ∧
      d₀.sum (fun j c ↦ j * c) ≤ m ∧ d₁.sum (fun j c ↦ j * c) ≤ m := Iff.rfl

@[grind =] theorem isAdmissiblePlaneTreeProfile_iff (m : ℕ) (d₀ d₁ : ℕ →₀ ℕ) :
    IsAdmissiblePlaneTreeProfile m d₀ d₁ ↔
      1 ≤ m ∧ (∀ j ∈ d₀.support, 2 ≤ j) ∧ (∀ j ∈ d₁.support, 2 ≤ j) ∧
      d₀.sum (fun j c ↦ (j - 1) * c) + d₁.sum (fun j c ↦ (j - 1) * c) + 1 = m ∧
      d₀.sum (fun j c ↦ j * c) ≤ m ∧ d₁.sum (fun j c ↦ j * c) ≤ m := Iff.rfl

/-- Admissibility of a plane-tree profile is symmetric in the two branch profiles `d₀` and `d₁`. -/
theorem IsAdmissiblePlaneTreeProfile.symm {d₀ d₁ : ℕ →₀ ℕ}
    (h : IsAdmissiblePlaneTreeProfile m d₀ d₁) : IsAdmissiblePlaneTreeProfile m d₁ d₀ :=
  ⟨h.1, h.2.2.1, h.2.1, by linarith [h.2.2.2.1], h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- Admissibility of `(d₀, d₁)` is equivalent to admissibility of `(d₁, d₀)`. -/
theorem isAdmissiblePlaneTreeProfile_comm (m : ℕ) (d₀ d₁ : ℕ →₀ ℕ) :
    IsAdmissiblePlaneTreeProfile m d₀ d₁ ↔ IsAdmissiblePlaneTreeProfile m d₁ d₀ :=
  ⟨IsAdmissiblePlaneTreeProfile.symm, IsAdmissiblePlaneTreeProfile.symm⟩

/-- Branch-point braiding `swap01` preserves being a bicolored plane tree. -/
@[simp, grind =] theorem isPlaneTree_swap01_iff (t : PermutationTriple m) :
    (swap01 t).IsPlaneTree ↔ t.IsPlaneTree := by
  simp only [isPlaneTree_iff_orbitCount_add, swap01_σ0, swap01_σ1, swap01_σinf]
  have hconj : orbitCount (t.σ1⁻¹ * t.σinf * t.σ1) = orbitCount t.σinf := by
    simpa only [inv_inv] using orbitCount_conj t.σ1⁻¹ t.σinf
  rw [hconj, add_comm (orbitCount t.σ1)]

/-- **Necessity of plane-tree profile admissibility**: every bicolored plane tree induces an
admissible plane-tree profile via its canonical `nontrivialCycleProfile`s. -/
theorem IsPlaneTree.isAdmissiblePlaneTreeProfile {t : PermutationTriple m} (ht : t.IsPlaneTree) :
    IsAdmissiblePlaneTreeProfile m
      (nontrivialCycleProfile t.σ0) (nontrivialCycleProfile t.σ1) := by
  obtain ⟨hm, hinf, hadd⟩ := (isPlaneTree_iff_reflectionLength_add t).mp ht
  have h2₀ : ∀ j ∈ (nontrivialCycleProfile t.σ0).support, 2 ≤ j :=
    fun _ hj ↦ two_le_of_mem_support_nontrivialCycleProfile hj
  have h2₁ : ∀ j ∈ (nontrivialCycleProfile t.σ1).support, 2 ≤ j :=
    fun _ hj ↦ two_le_of_mem_support_nontrivialCycleProfile hj
  have h0 := hasCycleMultiplicity_nontrivialCycleProfile t.σ0
  have h1 := hasCycleMultiplicity_nontrivialCycleProfile t.σ1
  have hr0 := h0.reflectionLength_eq h2₀
  have hr1 := h1.reflectionLength_eq h2₁
  have hrinf : t.σinf.reflectionLength + 1 = m := by
    have := t.σinf.reflectionLength_add_orbitCount
    omega
  exact ⟨Nat.pos_of_ne_zero hm, h2₀, h2₁, by omega, h0.support_sum_le h2₀, h1.support_sum_le h2₁⟩

/-- Necessity formulated directly for arbitrary finitely supported profiles realized by a plane
tree. -/
theorem IsPlaneTree.isAdmissiblePlaneTreeProfile_of_hasCycleMultiplicity {t : PermutationTriple m}
    (ht : t.IsPlaneTree) {d₀ d₁ : ℕ →₀ ℕ} (hd₀ : ∀ j ∈ d₀.support, 2 ≤ j)
    (hd₁ : ∀ j ∈ d₁.support, 2 ≤ j) (h0 : HasCycleMultiplicity t.σ0 d₀)
    (h1 : HasCycleMultiplicity t.σ1 d₁) :
    IsAdmissiblePlaneTreeProfile m d₀ d₁ := by
  rw [← (hasCycleMultiplicity_finsupp_iff hd₀).mp h0,
    ← (hasCycleMultiplicity_finsupp_iff hd₁).mp h1]
  exact ht.isAdmissiblePlaneTreeProfile

end AdmissibleProfiles

/-! ### Cycle-leaf attachment and existence of plane-tree factorizations -/

section PlaneTreeExistence

private lemma cycleType_finSumPerm {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (finSumPerm σ τ).cycleType = σ.cycleType + τ.cycleType := by
  rw [← filter_parts_partition_eq_cycleType, parts_partition_finSumPerm,
    Multiset.filter_add, filter_parts_partition_eq_cycleType,
    filter_parts_partition_eq_cycleType]

private lemma zip_swap_prod_eq_formPerm {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    ((List.zip (a :: l) l).map (Function.uncurry Equiv.swap)).prod = (a :: l).formPerm := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, Function.uncurry_apply_pair,
      List.formPerm_cons_cons, ih b]

private lemma zip_append_singleton_eq {α : Type*} (a : α) (l : List α) (p : α) :
    List.zip (a :: (l ++ [p])) (l ++ [p]) =
      List.zip (a :: l) l ++ [((a :: l).getLast (List.cons_ne_nil _ _), p)] := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.cons_append, List.zip_cons_cons, ih b, List.getLast_cons_cons]

private lemma isSwapForest_reverse_zip {α : Type*} [DecidableEq α] (a : α) (l : List α)
    (hnd : (a :: l).Nodup) : (List.zip (a :: l) l).reverse.IsSwapForest := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l p ih =>
    rw [zip_append_singleton_eq, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.isSwapForest_cons]
    have hsplit : (a :: l) ++ [p] = a :: (l ++ [p]) := rfl
    rw [← hsplit, List.nodup_append] at hnd
    have hp : p ∉ a :: l := fun hm ↦ hnd.2.2 p hm p (List.mem_singleton_self p) rfl
    refine ⟨ih hnd.1, ?_, fun heq ↦ hp (heq ▸ List.getLast_mem (List.cons_ne_nil a l))⟩
    rw [List.reverse_reverse, zip_swap_prod_eq_formPerm]
    exact List.formPerm_apply_of_notMem hp

private lemma orbitCount_mul_formPerm_add_length {α : Type*} [DecidableEq α] [Finite α]
    (τ : Perm α) (a : α) (l : List α) (hnd : (a :: l).Nodup) (hfix : ∀ y ∈ l, τ y = y) :
    orbitCount (τ * (a :: l).formPerm) + l.length = orbitCount τ := by
  have hlen : (List.zip (a :: l) l).reverse.length = l.length := by
    simp [List.length_reverse, List.length_zip]
  have hfix' : ∀ f ∈ (List.zip (a :: l) l).reverse, τ f.2 = f.2 :=
    fun f hf ↦ hfix f.2 (List.of_mem_zip (List.mem_reverse.mp hf)).2
  have hcount := (isSwapForest_reverse_zip a l hnd).orbitCount_mul_add_length τ hfix'
  rwa [List.reverse_reverse, zip_swap_prod_eq_formPerm, hlen] at hcount

/-- Attaching a new `(k + 1)`-cycle (`k ≥ 1`) to `t.σ1` at a fixed point `x` of `t.σ1`, while
extending `t.σ0` by the identity on the `k` new sheets, preserves `IsPlaneTree`, keeps the
nontrivial cycle profile of `σ0` unchanged, and adds one cycle of length `k + 1` to `σ1`. -/
private lemma exists_attachCycle_σ1 {m' k : ℕ} {t : PermutationTriple m'} (ht : t.IsPlaneTree)
    {x : Fin m'} (hx : t.σ1 x = x) (hk : 1 ≤ k) :
    ∃ t' : PermutationTriple (m' + k),
      t'.IsPlaneTree ∧ t'.σ0.cycleType = t.σ0.cycleType ∧
      t'.σ1.cycleType = t.σ1.cycleType + {k + 1} := by
  let a : Fin (m' + k) := Fin.castAdd k x
  let l : List (Fin (m' + k)) := List.ofFn (Fin.natAdd m' : Fin k → Fin (m' + k))
  have hl_len : l.length = k := List.length_ofFn
  have ha_notMem : a ∉ l := by
    simp only [l, List.mem_ofFn, not_exists]
    intro r hr; have hval := congrArg Fin.val hr
    simp only [a, Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  have hl_nd : l.Nodup := List.nodup_ofFn.mpr fun i j hij ↦ by
    ext; have hval := congrArg Fin.val hij; simp only [Fin.val_natAdd] at hval; omega
  have hnd : (a :: l).Nodup := List.nodup_cons.mpr ⟨ha_notMem, hl_nd⟩
  let c : Perm (Fin (m' + k)) := (a :: l).formPerm
  have hc_ct : c.cycleType = {k + 1} := by
    have hcyc := List.isCycle_formPerm hnd (by simp [hl_len]; omega)
    have hsupp := List.support_formPerm_of_nodup (a :: l) hnd fun y hy ↦ by
      have hlen := congrArg List.length hy; simp [hl_len] at hlen; omega
    rw [hcyc.cycleType, hsupp, List.toFinset_card_of_nodup hnd]; simp [hl_len]
  have hfix_l : ∀ (π : Perm (Fin m')) (y : Fin (m' + k)), y ∈ l →
      finSumPerm π (1 : Perm (Fin k)) y = y := fun π y hy ↦ by
    simp only [l, List.mem_ofFn] at hy; obtain ⟨r, rfl⟩ := hy; simp
  have hdisj : Disjoint (finSumPerm t.σ1 (1 : Perm (Fin k))) c := by
    rw [Perm.disjoint_iff_eq_or_eq]
    intro y
    by_cases hy : y ∈ a :: l
    · left; rcases List.mem_cons.mp hy with rfl | hyl
      · simp [a, hx]
      · exact hfix_l t.σ1 y hyl
    · right; exact List.formPerm_apply_of_notMem hy
  let t' : PermutationTriple (m' + k) := ofTwo (finSumPerm t.σ0 1) (finSumPerm t.σ1 1 * c)
  have hσ0_ct : t'.σ0.cycleType = t.σ0.cycleType := by
    rw [show t'.σ0 = finSumPerm t.σ0 (1 : Perm (Fin k)) from rfl,
      cycleType_finSumPerm, cycleType_one, add_zero]
  have hσ1_ct : t'.σ1.cycleType = t.σ1.cycleType + {k + 1} := by
    rw [show t'.σ1 = finSumPerm t.σ1 (1 : Perm (Fin k)) * c from rfl,
      hdisj.cycleType_mul, cycleType_finSumPerm, cycleType_one, add_zero, hc_ct]
  obtain ⟨hm', hinf, hadd⟩ := (isPlaneTree_iff_orbitCount_add t).mp ht
  have hσ0_oc : orbitCount t'.σ0 = orbitCount t.σ0 + k := by
    rw [show t'.σ0 = finSumPerm t.σ0 (1 : Perm (Fin k)) from rfl,
      orbitCount_finSumPerm, orbitCount_one, Nat.card_fin]
  have hσ1_oc : orbitCount t'.σ1 = orbitCount t.σ1 := by
    have h1 := orbitCount_mul_formPerm_add_length (finSumPerm t.σ1 (1 : Perm (Fin k))) a l hnd
      (hfix_l t.σ1)
    rw [hl_len, orbitCount_finSumPerm, orbitCount_one, Nat.card_fin] at h1
    change orbitCount (finSumPerm t.σ1 (1 : Perm (Fin k)) * (a :: l).formPerm) = orbitCount t.σ1
    omega
  have hσinf_oc : orbitCount t'.σinf = 1 := by
    have hprod : finSumPerm t.σ1 (1 : Perm (Fin k)) * c * finSumPerm t.σ0 1 =
        c * finSumPerm (t.σ1 * t.σ0) (1 : Perm (Fin k)) := by
      rw [hdisj.commute.eq, mul_assoc, finSumPerm_mul, mul_one]
    have hinv : orbitCount t'.σinf =
        orbitCount (finSumPerm (t.σ1 * t.σ0) (1 : Perm (Fin k)) * (a :: l).formPerm) := by
      rw [show t'.σinf = (finSumPerm t.σ1 (1 : Perm (Fin k)) * c * finSumPerm t.σ0 1)⁻¹ from rfl,
        orbitCount_inv, hprod, orbitCount_mul_comm]
    have h2 := orbitCount_mul_formPerm_add_length (finSumPerm (t.σ1 * t.σ0) (1 : Perm (Fin k)))
      a l hnd (hfix_l (t.σ1 * t.σ0))
    have ht_prod : orbitCount (t.σ1 * t.σ0) = 1 := by
      rw [t.σ1_mul_σ0_eq_σinf_inv, orbitCount_inv, hinf]
    rw [hl_len, orbitCount_finSumPerm, orbitCount_one, Nat.card_fin, ht_prod] at h2; omega
  exact ⟨t', (isPlaneTree_iff_orbitCount_add t').mpr ⟨by omega, hσinf_oc, by omega⟩, hσ0_ct, hσ1_ct⟩

private lemma exists_fixedPt_of_card_support_lt {m : ℕ} {σ : Perm (Fin m)}
    (h : σ.support.card < m) : ∃ x : Fin m, σ x = x := by
  have hne : σ.support ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.card_univ, Fintype.card_fin] at h; exact lt_irrefl m h
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (Finset.univ : Finset (Fin m)), x ∉ σ.support := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr fun x ↦ hall x (Finset.mem_univ x))
  exact ⟨x, Perm.notMem_support.mp hx⟩

private lemma sum_pred_add_sum_count_eq_sum_mul {d : ℕ →₀ ℕ} (hd : ∀ j ∈ d.support, 2 ≤ j) :
    d.sum (fun j c ↦ (j - 1) * c) + d.sum (fun _ c ↦ c) = d.sum (fun j c ↦ j * c) := by
  simp only [Finsupp.sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h2 := hd j hj; cases j with | zero => omega | succ k => simp [Nat.succ_mul]

private lemma mul_sum_count_le_sum_mul {d : ℕ →₀ ℕ} {b : ℕ} (hb : ∀ j ∈ d.support, b ≤ j) :
    b * d.sum (fun _ c ↦ c) ≤ d.sum (fun j c ↦ j * c) := by
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right (d j) (hb j hj)

private lemma sum_count_eq_zero_iff (d : ℕ →₀ ℕ) : d.sum (fun _ c ↦ c) = 0 ↔ d = 0 := by
  simp only [Finsupp.sum, Finset.sum_eq_zero_iff, Finsupp.mem_support_iff, Finsupp.ext_iff,
    Finsupp.zero_apply]
  exact ⟨fun h j ↦ by by_cases hj : d j = 0 <;> simp_all, fun h j _ ↦ h j⟩

private lemma exists_single_of_sum_count_eq_one {d : ℕ →₀ ℕ} (h : d.sum (fun _ c ↦ c) = 1) :
    ∃ k ∈ d.support, d = Finsupp.single k 1 := by
  have hne : d.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
    rw [Finsupp.sum, he, Finset.sum_empty] at h; omega
  obtain ⟨k, hk⟩ := hne
  have hk_pos : 1 ≤ d k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  have hsum_k : d k + ∑ j ∈ d.support.erase k, d j = 1 := by
    simpa only [Finsupp.sum] using (Finset.add_sum_erase d.support (fun j ↦ d j) hk).trans h
  have hdk : d k = 1 := by omega
  have hrest : ∀ j ∈ d.support.erase k, d j = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ d.support.erase k, d j = 0)
  refine ⟨k, hk, Finsupp.ext fun j ↦ ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp [hdk]
  · simp only [Finsupp.single_eq_of_ne hjk]
    by_contra hj0
    exact hj0 (hrest j (Finset.mem_erase.mpr ⟨hjk, Finsupp.mem_support_iff.mpr hj0⟩))

private lemma finsupp_sub_single_add {d : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ d.support) :
    (d - Finsupp.single i 1) + Finsupp.single i 1 = d := by
  have hpos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  ext j
  by_cases hji : j = i
  · subst hji; simp [Nat.sub_add_cancel hpos]
  · simp [Ne.symm hji]

private lemma support_sub_single_subset {d : ℕ →₀ ℕ} {i : ℕ} :
    (d - Finsupp.single i 1).support ⊆ d.support := fun j hj ↦ by
  rw [Finsupp.mem_support_iff] at hj ⊢
  intro hdj; apply hj; simp [hdj]

private lemma sum_sub_single {d : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ d.support) (f : ℕ → ℕ) :
    (d - Finsupp.single i 1).sum (fun j c ↦ f j * c) + f i = d.sum (fun j c ↦ f j * c) := by
  have h := congrArg (fun g : ℕ →₀ ℕ ↦ g.sum (fun j c ↦ f j * c)) (finsupp_sub_single_add hi)
  rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), mul_one] at h
  exact h

private lemma exists_planeTree_of_zero_right {m : ℕ} {d₀ : ℕ →₀ ℕ}
    (h : IsAdmissiblePlaneTreeProfile m d₀ 0) :
    ∃ t : PermutationTriple m,
      t.IsPlaneTree ∧ HasCycleMultiplicity t.σ0 d₀ ∧ HasCycleMultiplicity t.σ1 (0 : ℕ →₀ ℕ) := by
  obtain ⟨hm, hd₀, -, hR, hS₀, -⟩ := h
  simp only [Finsupp.sum_zero_index, add_zero] at hR
  have hRN := sum_pred_add_sum_count_eq_sum_mul hd₀
  have hN_le : d₀.sum (fun _ c ↦ c) ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN_le with hN0 | hN1
  · have hd0 : d₀ = 0 := (sum_count_eq_zero_iff d₀).mp hN0
    subst hd0
    simp only [Finsupp.sum_zero_index, zero_add] at hR
    subst hR
    exact ⟨1, (isPlaneTree_iff_orbitCount_add (1 : PermutationTriple 1)).mpr
      ⟨one_ne_zero, by simp, by simp⟩,
      hasCycleMultiplicity_zero_iff.mpr rfl, hasCycleMultiplicity_zero_iff.mpr rfl⟩
  · obtain ⟨k, hk_supp, rfl⟩ := exists_single_of_sum_count_eq_one hN1
    have hk2 : 2 ≤ k := hd₀ k hk_supp
    simp [Finsupp.sum_single_index] at hR
    obtain rfl : k = m := by omega
    have hk0 : k ≠ 0 := by omega
    refine ⟨ofTwo (finRotate k) 1,
      (isPlaneTree_iff_orbitCount_add _).mpr ⟨hk0, by simp [hk0], by simp [hk0, add_comm]⟩, ?_,
      hasCycleMultiplicity_zero_iff.mpr rfl⟩
    rw [hasCycleMultiplicity_iff_cycleType_eq hd₀, Finsupp.toMultiset_single, one_nsmul,
      ofTwo_σ0, ← filter_parts_partition_eq_cycleType, parts_partition_finRotate hk0]
    simp [hk2]

private lemma lift_planeTree_step_σ1 {m m' i : ℕ} {d₀ d₁ : ℕ →₀ ℕ}
    (hi_supp : i ∈ d₁.support) (hi2 : 2 ≤ i) (hd₀ : ∀ j ∈ d₀.support, 2 ≤ j)
    (hd₁ : ∀ j ∈ d₁.support, 2 ≤ j) (hm_eq : m' + (i - 1) = m)
    (hS₁' : (d₁ - Finsupp.single i 1).sum (fun j c ↦ j * c) < m')
    {t' : PermutationTriple m'} (ht' : t'.IsPlaneTree)
    (h0' : HasCycleMultiplicity t'.σ0 d₀)
    (h1' : HasCycleMultiplicity t'.σ1 (d₁ - Finsupp.single i 1 : ℕ →₀ ℕ)) :
    ∃ t : PermutationTriple m,
      t.IsPlaneTree ∧ HasCycleMultiplicity t.σ0 d₀ ∧ HasCycleMultiplicity t.σ1 d₁ := by
  have hd₁' : ∀ j ∈ (d₁ - Finsupp.single i 1).support, 2 ≤ j :=
    fun j hj ↦ hd₁ j (support_sub_single_subset hj)
  obtain ⟨x, hx⟩ := exists_fixedPt_of_card_support_lt (by rwa [h1'.card_support_eq hd₁'])
  obtain ⟨t₁, ht₁, hct0, hct1⟩ := exists_attachCycle_σ1 ht' hx (show 1 ≤ i - 1 by omega)
  let e : Fin (m' + (i - 1)) ≃ Fin m := finCongr hm_eq
  refine ⟨transport e t₁, (isPlaneTree_transport_iff e t₁).mpr ht₁, ?_, ?_⟩
  · rw [transport_apply_σ0, Equiv.permCongrHom_coe, hasCycleMultiplicity_permCongr_iff,
      hasCycleMultiplicity_iff_cycleType_eq hd₀, hct0]
    exact (hasCycleMultiplicity_iff_cycleType_eq hd₀).mp h0'
  · rw [transport_apply_σ1, Equiv.permCongrHom_coe, hasCycleMultiplicity_permCongr_iff,
      hasCycleMultiplicity_iff_cycleType_eq hd₁, hct1,
      (hasCycleMultiplicity_iff_cycleType_eq hd₁').mp h1',
      show i - 1 + 1 = i by omega]
    conv_rhs => rw [← finsupp_sub_single_add hi_supp]
    simp [map_add, Finsupp.toMultiset_single]

private lemma swap01_realize {m : ℕ} {d₀ d₁ : ℕ →₀ ℕ} {t : PermutationTriple m}
    (ht : t.IsPlaneTree) (h0 : HasCycleMultiplicity t.σ0 d₁) (h1 : HasCycleMultiplicity t.σ1 d₀) :
    ∃ t' : PermutationTriple m,
      t'.IsPlaneTree ∧ HasCycleMultiplicity t'.σ0 d₀ ∧ HasCycleMultiplicity t'.σ1 d₁ :=
  ⟨swap01 t, (isPlaneTree_swap01_iff t).mpr ht, by simpa only [swap01_σ0] using h1,
    by simpa only [swap01_σ1] using h0⟩

/-- **Existence of bicolored plane-tree factorizations**: every admissible plane-tree profile
`(m, d₀, d₁)` is realized by a bicolored plane tree `t : PermutationTriple m` with
`HasCycleMultiplicity t.σ0 d₀` and `HasCycleMultiplicity t.σ1 d₁`. -/
theorem exists_isPlaneTree_of_isAdmissiblePlaneTreeProfile {m : ℕ} {d₀ d₁ : ℕ →₀ ℕ}
    (h : IsAdmissiblePlaneTreeProfile m d₀ d₁) :
    ∃ t : PermutationTriple m,
      t.IsPlaneTree ∧ HasCycleMultiplicity t.σ0 d₀ ∧ HasCycleMultiplicity t.σ1 d₁ := by
  induction m using Nat.strongRecOn generalizing d₀ d₁ with
  | ind m ih =>
    by_cases h1_zero : d₁ = 0
    · subst h1_zero; exact exists_planeTree_of_zero_right h
    by_cases h0_zero : d₀ = 0
    · subst h0_zero
      obtain ⟨t, ht, h0, h1⟩ := exists_planeTree_of_zero_right h.symm
      exact swap01_realize ht h0 h1
    obtain ⟨hm, hd₀, hd₁, hR, hS₀, hS₁⟩ := h
    have hN₀_pos : 1 ≤ d₀.sum (fun _ c ↦ c) :=
      Nat.pos_of_ne_zero (mt (sum_count_eq_zero_iff d₀).mp h0_zero)
    have hN₁_pos : 1 ≤ d₁.sum (fun _ c ↦ c) :=
      Nat.pos_of_ne_zero (mt (sum_count_eq_zero_iff d₁).mp h1_zero)
    have hRN₀ := sum_pred_add_sum_count_eq_sum_mul hd₀
    have hRN₁ := sum_pred_add_sum_count_eq_sum_mul hd₁
    have reduce_right : ∀ (a b : ℕ →₀ ℕ) (i : ℕ), IsAdmissiblePlaneTreeProfile m a b →
        i ∈ b.support → a.sum (fun j c ↦ j * c) + (i - 1) ≤ m →
        ∃ t : PermutationTriple m,
          t.IsPlaneTree ∧ HasCycleMultiplicity t.σ0 a ∧ HasCycleMultiplicity t.σ1 b := by
      intro a b i hab hi_supp hSa_le
      obtain ⟨-, ha2, hb2, hRab, hSa, hSb⟩ := hab
      have hi2 : 2 ≤ i := hb2 i hi_supp
      have hRb_sub := sum_sub_single hi_supp (· - 1)
      have hSb_sub := by simpa only [id_eq] using sum_sub_single hi_supp id
      set b' : ℕ →₀ ℕ := b - Finsupp.single i 1
      set m' := m - (i - 1)
      have hSb'_lt : b'.sum (fun j c ↦ j * c) < m' := by omega
      have hadm' : IsAdmissiblePlaneTreeProfile m' a b' :=
        ⟨by omega, ha2, fun j hj ↦ hb2 j (support_sub_single_subset hj),
          by omega, by omega, le_of_lt hSb'_lt⟩
      obtain ⟨t', ht', ha', hb'⟩ := ih m' (by omega) hadm'
      exact lift_planeTree_step_σ1 hi_supp hi2 ha2 hb2 (by omega) hSb'_lt ht' ha' hb'
    by_cases hN₀_one : d₀.sum (fun _ c ↦ c) = 1
    · obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr h1_zero
      have hi2 := hd₁ i hi_supp; have hR₁_sub := sum_sub_single hi_supp (· - 1)
      exact reduce_right d₀ d₁ i ⟨hm, hd₀, hd₁, hR, hS₀, hS₁⟩ hi_supp (by omega)
    by_cases hN₁_one : d₁.sum (fun _ c ↦ c) = 1
    · obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr h0_zero
      have hi2 := hd₀ i hi_supp; have hR₀_sub := sum_sub_single hi_supp (· - 1)
      obtain ⟨t, ht, h1, h0⟩ :=
        reduce_right d₁ d₀ i ⟨hm, hd₁, hd₀, by omega, hS₁, hS₀⟩ hi_supp (by omega)
      exact swap01_realize ht h1 h0
    have step_min : ∀ (a b : ℕ →₀ ℕ), IsAdmissiblePlaneTreeProfile m a b →
        2 ≤ b.sum (fun _ c ↦ c) → a.sum (fun j c ↦ j * c) ≤ b.sum (fun j c ↦ j * c) →
        ∃ t : PermutationTriple m,
          t.IsPlaneTree ∧ HasCycleMultiplicity t.σ0 a ∧ HasCycleMultiplicity t.σ1 b := by
      intro a b hab hNb hSle
      have ⟨ha2, hb2, hRab⟩ := (⟨hab.2.1, hab.2.2.1, hab.2.2.2.1⟩ : _ ∧ _ ∧ _)
      have hne_b : b.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hb0 ↦ by
        rw [hb0, Finsupp.sum_zero_index] at hNb; omega
      let i : ℕ := b.support.min' hne_b
      have hi_supp : i ∈ b.support := Finset.min'_mem _ _
      have hi2 : 2 ≤ i := hb2 i hi_supp
      have hRNa := sum_pred_add_sum_count_eq_sum_mul ha2
      have hRNb := sum_pred_add_sum_count_eq_sum_mul hb2
      have h2Na := mul_sum_count_le_sum_mul ha2
      have hiNb : i * b.sum (fun _ c ↦ c) ≤ b.sum (fun j c ↦ j * c) :=
        mul_sum_count_le_sum_mul (fun j hj ↦ Finset.min'_le b.support j hj)
      have hquad : 2 * i + 2 * b.sum (fun _ c ↦ c) ≤ 4 + i * b.sum (fun _ c ↦ c) := by nlinarith
      exact reduce_right a b i hab hi_supp (by omega)
    by_cases hSle : d₀.sum (fun j c ↦ j * c) ≤ d₁.sum (fun j c ↦ j * c)
    · exact step_min d₀ d₁ ⟨hm, hd₀, hd₁, hR, hS₀, hS₁⟩ (by omega) hSle
    · obtain ⟨t, ht, h1, h0⟩ :=
        step_min d₁ d₀ ⟨hm, hd₁, hd₀, by omega, hS₁, hS₀⟩ (by omega) (by omega)
      exact swap01_realize ht h1 h0

/-- Complete characterization of realizable finitely supported cycle profiles for bicolored plane
trees of degree `m`. -/
theorem exists_isPlaneTree_hasCycleMultiplicity_iff {m : ℕ} {d₀ d₁ : ℕ →₀ ℕ}
    (hd₀ : ∀ j ∈ d₀.support, 2 ≤ j) (hd₁ : ∀ j ∈ d₁.support, 2 ≤ j) :
    (∃ t : PermutationTriple m,
      t.IsPlaneTree ∧ HasCycleMultiplicity t.σ0 d₀ ∧ HasCycleMultiplicity t.σ1 d₁) ↔
      IsAdmissiblePlaneTreeProfile m d₀ d₁ :=
  ⟨fun ⟨_, ht, h0, h1⟩ ↦ ht.isAdmissiblePlaneTreeProfile_of_hasCycleMultiplicity hd₀ hd₁ h0 h1,
    exists_isPlaneTree_of_isAdmissiblePlaneTreeProfile⟩

/-- Bounded-length function form of plane-tree factorization existence: given `1 ≤ m`, a cycle
length bound `n`, and multiplicity functions `d₀, d₁ : ℕ → ℕ` vanishing above `n` and satisfying
the Riemann–Hurwitz and support-size bounds over `Finset.Icc 2 n`, there exists a bicolored plane
tree `t : PermutationTriple m` realizing `d₀` and `d₁`. -/
theorem exists_isPlaneTree_of_finset_profile {m n : ℕ} {d₀ d₁ : ℕ → ℕ}
    (h1 : 1 ≤ m) (hzero₀ : ∀ j, n < j → d₀ j = 0) (hzero₁ : ∀ j, n < j → d₁ j = 0)
    (hsum : (∑ j ∈ Finset.Icc 2 n, (j - 1) * d₀ j) +
      (∑ j ∈ Finset.Icc 2 n, (j - 1) * d₁ j) + 1 = m)
    (hsupp₀ : ∑ j ∈ Finset.Icc 2 n, j * d₀ j ≤ m)
    (hsupp₁ : ∑ j ∈ Finset.Icc 2 n, j * d₁ j ≤ m) :
    ∃ t : PermutationTriple m,
      t.IsPlaneTree ∧ HasCycleMultiplicity t.σ0 d₀ ∧ HasCycleMultiplicity t.σ1 d₁ := by
  let toProf (d : ℕ → ℕ) : ℕ →₀ ℕ :=
    Finsupp.onFinset (Finset.Icc 2 n) (fun j ↦ if j ∈ Finset.Icc 2 n then d j else 0)
      fun j hj ↦ by by_contra hmem; simp [hmem] at hj
  have hsupp_mem (d : ℕ → ℕ) : ∀ j ∈ (toProf d).support, 2 ≤ j :=
    fun j hj ↦ (Finset.mem_Icc.mp (Finsupp.support_onFinset_subset hj)).1
  have hsum_eq (d : ℕ → ℕ) (f : ℕ → ℕ) :
      (toProf d).sum (fun j c ↦ f j * c) = ∑ j ∈ Finset.Icc 2 n, f j * d j := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ mul_zero _)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change f j * (if j ∈ Finset.Icc 2 n then d j else 0) = f j * d j
    simp [hj]
  have hadm : IsAdmissiblePlaneTreeProfile m (toProf d₀) (toProf d₁) := by
    refine ⟨h1, hsupp_mem d₀, hsupp_mem d₁, ?_, ?_, ?_⟩
    · rw [hsum_eq d₀ (· - 1), hsum_eq d₁ (· - 1)]; exact hsum
    · rw [hsum_eq d₀ (fun j ↦ j)]; exact hsupp₀
    · rw [hsum_eq d₁ (fun j ↦ j)]; exact hsupp₁
  obtain ⟨t, ht, h0, h1'⟩ := exists_isPlaneTree_of_isAdmissiblePlaneTreeProfile hadm
  have hagree (d : ℕ → ℕ) (hzero : ∀ j, n < j → d j = 0) {σ : Perm (Fin m)}
      (hσ : HasCycleMultiplicity σ (toProf d)) : HasCycleMultiplicity σ d := fun j hj ↦ by
    rw [hσ j hj]
    change (if j ∈ Finset.Icc 2 n then d j else 0) = d j
    split_ifs with hjn
    · rfl
    · rw [Finset.mem_Icc] at hjn
      exact (hzero j (by omega)).symm
  exact ⟨t, ht, hagree d₀ hzero₀ h0, hagree d₁ hzero₁ h1'⟩

end PlaneTreeExistence

/-! ### Componentwise conjugacy and unibranch simultaneous conjugacy -/

section Conjugacy

variable {m : ℕ}

/-- A permutation of `Fin m` with a single orbit has full cycle partition `{m}`. -/
theorem parts_partition_eq_singleton_of_orbitCount_eq_one {σ : Perm (Fin m)}
    (h : orbitCount σ = 1) : σ.partition.parts = {m} := by
  have hcard := σ.orbitCount_eq_card_parts_partition
  rw [h, eq_comm, Multiset.card_eq_one] at hcard
  obtain ⟨k, hk⟩ := hcard
  have hsum := σ.partition.parts_sum
  rw [hk, Multiset.sum_singleton, Fintype.card_fin] at hsum
  rw [hk, hsum]

/-- Any two permutations of `Fin m` each having a single orbit are conjugate in `Perm (Fin m)`. -/
theorem isConj_of_orbitCount_eq_one {σ τ : Perm (Fin m)}
    (hσ : orbitCount σ = 1) (hτ : orbitCount τ = 1) : IsConj σ τ :=
  partition_eq_of_isConj.mpr <| Nat.Partition.ext <|
    (parts_partition_eq_singleton_of_orbitCount_eq_one hσ).trans
      (parts_partition_eq_singleton_of_orbitCount_eq_one hτ).symm

/-- Any two bicolored plane trees realizing the same nontrivial cycle multiplicities `(d₀, d₁)`
have pairwise conjugate components `σ0`, `σ1`, and `σinf`. -/
theorem isConj_components_of_hasCycleMultiplicity {t₁ t₂ : PermutationTriple m}
    {d₀ d₁ : ℕ → ℕ} (ht₁ : t₁.IsPlaneTree) (ht₂ : t₂.IsPlaneTree)
    (h0₁ : HasCycleMultiplicity t₁.σ0 d₀) (h0₂ : HasCycleMultiplicity t₂.σ0 d₀)
    (h1₁ : HasCycleMultiplicity t₁.σ1 d₁) (h1₂ : HasCycleMultiplicity t₂.σ1 d₁) :
    IsConj t₁.σ0 t₂.σ0 ∧ IsConj t₁.σ1 t₂.σ1 ∧ IsConj t₁.σinf t₂.σinf :=
  ⟨h0₁.isConj_of_eq h0₂, h1₁.isConj_of_eq h1₂,
    isConj_of_orbitCount_eq_one ((isPlaneTree_iff t₁).mp ht₁).2.1
      ((isPlaneTree_iff t₂).mp ht₂).2.1⟩

/-- **Unibranch simultaneous conjugacy (right branch unramified)**: any two bicolored plane trees
whose `σ1`-profile vanishes are simultaneously conjugate (`Equivalent`). -/
theorem equivalent_of_isPlaneTree_of_eq_zero_right {t₁ t₂ : PermutationTriple m}
    (ht₁ : t₁.IsPlaneTree) (ht₂ : t₂.IsPlaneTree)
    (h1₁ : HasCycleMultiplicity t₁.σ1 (0 : ℕ →₀ ℕ))
    (h1₂ : HasCycleMultiplicity t₂.σ1 (0 : ℕ →₀ ℕ)) :
    Equivalent t₁ t₂ := by
  have hs₁ : t₁.σ1 = 1 := hasCycleMultiplicity_zero_iff.mp h1₁
  have hs₂ : t₂.σ1 = 1 := hasCycleMultiplicity_zero_iff.mp h1₂
  have hc₁ : orbitCount t₁.σ0 = 1 := by
    have h := t₁.σ1_mul_σ0_eq_σinf_inv
    rw [hs₁, one_mul] at h
    rw [h, orbitCount_inv, ((isPlaneTree_iff t₁).mp ht₁).2.1]
  have hc₂ : orbitCount t₂.σ0 = 1 := by
    have h := t₂.σ1_mul_σ0_eq_σinf_inv
    rw [hs₂, one_mul] at h
    rw [h, orbitCount_inv, ((isPlaneTree_iff t₂).mp ht₂).2.1]
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (isConj_of_orbitCount_eq_one hc₁ hc₂)
  refine equivalent_iff_exists_smul_eq.mpr ⟨τ, ext_of_two ?_ ?_⟩
  · simpa only [smul_σ0] using hτ
  · simp [smul_σ1, hs₁, hs₂]

/-- **Unibranch simultaneous conjugacy (left branch unramified)**: any two bicolored plane trees
whose `σ0`-profile vanishes are simultaneously conjugate (`Equivalent`). -/
theorem equivalent_of_isPlaneTree_of_eq_zero_left {t₁ t₂ : PermutationTriple m}
    (ht₁ : t₁.IsPlaneTree) (ht₂ : t₂.IsPlaneTree)
    (h0₁ : HasCycleMultiplicity t₁.σ0 (0 : ℕ →₀ ℕ))
    (h0₂ : HasCycleMultiplicity t₂.σ0 (0 : ℕ →₀ ℕ)) :
    Equivalent t₁ t₂ := by
  have heq : Equivalent (swap01 t₁) (swap01 t₂) :=
    equivalent_of_isPlaneTree_of_eq_zero_right
      ((isPlaneTree_swap01_iff t₁).mpr ht₁) ((isPlaneTree_swap01_iff t₂).mpr ht₂)
      (by simpa only [swap01_σ1] using h0₁) (by simpa only [swap01_σ1] using h0₂)
  obtain ⟨τ, hτ⟩ := equivalent_iff_exists_smul_eq.mp heq
  refine equivalent_iff_exists_smul_eq.mpr ⟨τ, ?_⟩
  simpa only [swap01_smul, swap01_swap01] using congrArg swap01 hτ

end Conjugacy

/-! ### Non-uniqueness and non-admissibility witnesses -/

section Witnesses

/-- In degree `6`, the profile `(Finsupp.single 4 1, Finsupp.single 2 2)` is an admissible
plane-tree profile. -/
theorem isAdmissiblePlaneTreeProfile_six_witness :
    IsAdmissiblePlaneTreeProfile 6 (Finsupp.single 4 1) (Finsupp.single 2 2) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; have := Finset.mem_singleton.mp (Finsupp.support_single_subset hj); omega
  · intro j hj; have := Finset.mem_singleton.mp (Finsupp.support_single_subset hj); omega
  · simp [Finsupp.sum_single_index]
  · simp [Finsupp.sum_single_index]
  · simp [Finsupp.sum_single_index]

/-- First degree-`6` plane tree realizing `(Finsupp.single 4 1, Finsupp.single 2 2)`:
`σ₀ = (0 1 2 3)` and `σ₁ = (0 4)(1 5)` (adjacent white-branching leaves). -/
def planeTreeNonUniqueWitness₁ : PermutationTriple 6 :=
  ofTwo (([0, 1, 2, 3] : List (Fin 6)).formPerm) (Equiv.swap (0 : Fin 6) 4 * Equiv.swap 1 5)

/-- Second degree-`6` plane tree realizing `(Finsupp.single 4 1, Finsupp.single 2 2)`:
`σ₀ = (0 1 2 3)` and `σ₁ = (0 4)(2 5)` (opposite white-branching leaves). -/
def planeTreeNonUniqueWitness₂ : PermutationTriple 6 :=
  ofTwo (([0, 1, 2, 3] : List (Fin 6)).formPerm) (Equiv.swap (0 : Fin 6) 4 * Equiv.swap 2 5)

private lemma planeTreeWitness_σ0_cycleType :
    (([0, 1, 2, 3] : List (Fin 6)).formPerm).cycleType = {4} := by
  have hnd : ([0, 1, 2, 3] : List (Fin 6)).Nodup := by decide
  rw [(List.isCycle_formPerm hnd (by decide)).cycleType,
    List.support_formPerm_of_nodup _ hnd (by decide), List.toFinset_card_of_nodup hnd]; rfl

private lemma planeTreeWitness_swap_mul_cycleType {a b c d : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (Equiv.swap a b * Equiv.swap c d).cycleType = {2, 2} := by
  have hdisj : Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
    rw [Perm.disjoint_iff_eq_or_eq]
    intro x
    by_cases hxa : x = a
    · right; subst hxa; exact swap_apply_of_ne_of_ne hac had
    · by_cases hxb : x = b
      · right; subst hxb; exact swap_apply_of_ne_of_ne hbc hbd
      · left; exact swap_apply_of_ne_of_ne hxa hxb
  rw [hdisj.cycleType_mul, (isCycle_swap hab).cycleType, card_support_swap hab,
    (isCycle_swap hcd).cycleType, card_support_swap hcd]; rfl

private lemma orbitCount_eq_one_of_sameCycle_zero {m : ℕ} [NeZero m] {σ : Perm (Fin m)}
    (hstep : ∀ x : Fin m, σ.SameCycle 0 x) : orbitCount σ = 1 :=
  orbitCount_eq_one_of_forall_sameCycle fun x y ↦ (hstep x).symm.trans (hstep y)

/-- **Non-uniqueness of plane-tree factorizations**: `planeTreeNonUniqueWitness₁` and
`planeTreeNonUniqueWitness₂` are both bicolored plane trees realizing the same admissible profile
`(Finsupp.single 4 1, Finsupp.single 2 2)` in degree `6`, yet they are not simultaneously
conjugate (`¬ Equivalent`). -/
theorem planeTreeNonUniqueWitness_spec :
    planeTreeNonUniqueWitness₁.IsPlaneTree ∧ planeTreeNonUniqueWitness₂.IsPlaneTree ∧
    HasCycleMultiplicity planeTreeNonUniqueWitness₁.σ0 (Finsupp.single 4 1) ∧
    HasCycleMultiplicity planeTreeNonUniqueWitness₁.σ1 (Finsupp.single 2 2) ∧
    HasCycleMultiplicity planeTreeNonUniqueWitness₂.σ0 (Finsupp.single 4 1) ∧
    HasCycleMultiplicity planeTreeNonUniqueWitness₂.σ1 (Finsupp.single 2 2) ∧
    ¬ Equivalent planeTreeNonUniqueWitness₁ planeTreeNonUniqueWitness₂ := by
  have hd4 : ∀ j ∈ (Finsupp.single 4 1 : ℕ →₀ ℕ).support, 2 ≤ j := fun j hj ↦ by
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hj); omega
  have hd2 : ∀ j ∈ (Finsupp.single 2 2 : ℕ →₀ ℕ).support, 2 ≤ j := fun j hj ↦ by
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hj); omega
  have h0₁ : HasCycleMultiplicity planeTreeNonUniqueWitness₁.σ0 (Finsupp.single 4 1) := by
    rw [hasCycleMultiplicity_iff_cycleType_eq hd4, Finsupp.toMultiset_single]
    exact planeTreeWitness_σ0_cycleType
  have h1₁ : HasCycleMultiplicity planeTreeNonUniqueWitness₁.σ1 (Finsupp.single 2 2) := by
    rw [hasCycleMultiplicity_iff_cycleType_eq hd2, Finsupp.toMultiset_single]
    exact planeTreeWitness_swap_mul_cycleType (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h1₂ : HasCycleMultiplicity planeTreeNonUniqueWitness₂.σ1 (Finsupp.single 2 2) := by
    rw [hasCycleMultiplicity_iff_cycleType_eq hd2, Finsupp.toMultiset_single]
    exact planeTreeWitness_swap_mul_cycleType (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have mkPt : ∀ {t : PermutationTriple 6}, orbitCount t.σinf = 1 →
      HasCycleMultiplicity t.σ0 (Finsupp.single 4 1) →
      HasCycleMultiplicity t.σ1 (Finsupp.single 2 2) → t.IsPlaneTree := fun hinf h0 h1 ↦ by
    refine (isPlaneTree_iff_reflectionLength_add _).mpr ⟨by decide, hinf, ?_⟩
    rw [h0.reflectionLength_eq hd4, h1.reflectionLength_eq hd2, reflectionLength_def, hinf]
    simp [Finsupp.sum_single_index]
  have hinf₁ : orbitCount planeTreeNonUniqueWitness₁.σinf = 1 := by
    rw [planeTreeNonUniqueWitness₁, ofTwo_σinf, orbitCount_inv]
    exact orbitCount_eq_one_of_sameCycle_zero fun x ↦
      ⟨(![0, 2, 3, 4, 5, 1] : Fin 6 → ℤ) x, by fin_cases x <;> decide⟩
  have hinf₂ : orbitCount planeTreeNonUniqueWitness₂.σinf = 1 := by
    rw [planeTreeNonUniqueWitness₂, ofTwo_σinf, orbitCount_inv]
    exact orbitCount_eq_one_of_sameCycle_zero fun x ↦
      ⟨(![0, 1, 3, 4, 5, 2] : Fin 6 → ℤ) x, by fin_cases x <;> decide⟩
  have hneq : ¬ Equivalent planeTreeNonUniqueWitness₁ planeTreeNonUniqueWitness₂ := by
    intro heq
    obtain ⟨τ, hτ⟩ := equivalent_iff_exists_smul_eq.mp heq
    have hσ0 : τ * planeTreeNonUniqueWitness₁.σ0 * τ⁻¹ = planeTreeNonUniqueWitness₂.σ0 := by
      simpa only [smul_σ0] using congrArg PermutationTriple.σ0 hτ
    have hσ1 : τ * planeTreeNonUniqueWitness₁.σ1 * τ⁻¹ = planeTreeNonUniqueWitness₂.σ1 := by
      simpa only [smul_σ1] using congrArg PermutationTriple.σ1 hτ
    have hconj : ∀ (α β : Perm (Fin 6)), τ * α * τ⁻¹ = β → ∀ x : Fin 6, β (τ x) = τ (α x) :=
      fun α β h x ↦ by rw [← h]; simp
    have hno : ∀ y : Fin 6, ¬ (planeTreeNonUniqueWitness₂.σ0 y ≠ y ∧
        planeTreeNonUniqueWitness₂.σ1 y ≠ y ∧
        planeTreeNonUniqueWitness₂.σ1 (planeTreeNonUniqueWitness₂.σ0 y) ≠
          planeTreeNonUniqueWitness₂.σ0 y) := by decide
    refine hno (τ 0) ⟨?_, ?_, ?_⟩
    · rw [hconj _ _ hσ0 0]; exact fun h ↦ absurd (τ.injective h) (by decide)
    · rw [hconj _ _ hσ1 0]; exact fun h ↦ absurd (τ.injective h) (by decide)
    · rw [hconj _ _ hσ0 0, hconj _ _ hσ1]; exact fun h ↦ absurd (τ.injective h) (by decide)
  exact ⟨mkPt hinf₁ h0₁ h1₁, mkPt hinf₂ h0₁ h1₂, h0₁, h1₁, h0₁, h1₂, hneq⟩

/-- **Sharpness of the support-size constraint**: in degree `3`, the profile
`(Finsupp.single 2 2, 0)` satisfies the Riemann–Hurwitz ramification identity `(2 - 1) * 2 + 0 + 1
= 3`, yet is not an admissible plane-tree profile because `2 * 2 = 4 > 3`. -/
theorem not_isAdmissiblePlaneTreeProfile_support_overflow :
    ¬ IsAdmissiblePlaneTreeProfile 3 (Finsupp.single 2 2) 0 := by
  intro h
  have hle := h.2.2.2.2.1
  simp [Finsupp.sum_single_index] at hle

end Witnesses

end TauCeti.PermutationTriple
