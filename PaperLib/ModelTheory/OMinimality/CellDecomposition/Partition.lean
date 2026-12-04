module

public import PaperLib.ModelTheory.OMinimality.CellDecomposition.Defs
public import Mathlib.Order.Setoid.Partition

import PaperLib.ModelTheory.OMinimality.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.Rat

/-!
# Cylindrical Cell Partitions, Adapted Decompositions, Type Uniqueness, and Euler Weights

Partition and adaptedness theorems for cylindrical o-minimal cell decompositions (`0`D and `1`D
adapted decompositions, `IsOMinimalCellDecomp.isPartition`, `IsOMinimalCellDecomp.image_tail`),
uniqueness of binary cell types (`IsTypedOMinimalCell.eq_of_isTypedOMinimalCell`), intrinsic cell
dimension (`oMinimalCellDim`), Euler weights (`oMinimalCellEuler`), decomposition Euler
characteristic (`decompEulerChar`), inclusion-exclusion, and non-vacuity witnesses.

## Main declarations

- `FirstOrder.Language.exists_isOMinimalCellDecomp_zero_adapted`,
  `FirstOrder.Language.isTypedOMinimalCell_stack_section`,
  `FirstOrder.Language.isTypedOMinimalCell_stack_sector`,
  `FirstOrder.Language.IsOMinimalCellDecomp.isOMinimalCell`,
  `FirstOrder.Language.IsOMinimalCellDecomp.nonempty_of_mem`,
  `FirstOrder.Language.IsOMinimalCellDecomp.isPartition`,
  `FirstOrder.Language.IsOMinimalCellDecomp.pairwiseDisjoint`,
  `FirstOrder.Language.IsOMinimalCellDecomp.sUnion_eq_univ`,
  `FirstOrder.Language.IsOMinimalCellDecomp.image_tail`,
  `FirstOrder.Language.exists_isOMinimalCellDecomp_one_adapted`.
- `FirstOrder.Language.fiber_subsingleton_of_cons_false`,
  `FirstOrder.Language.isTypedOMinimalCell_univ_true`,
  `FirstOrder.Language.fiber_infinite_of_cons_true`,
  `FirstOrder.Language.IsTypedOMinimalCell.eq_of_isTypedOMinimalCell`.
- `FirstOrder.Language.oMinimalCellDim`, `FirstOrder.Language.oMinimalCellEuler`,
  `FirstOrder.Language.decompEulerChar`, `FirstOrder.Language.decompEulerChar_eq_sum_filter`,
  `FirstOrder.Language.decompEulerChar_union_add_inter`.
- `FirstOrder.Language.exists_nontrivial_isOMinimalCell`,
  `FirstOrder.Language.exists_nontrivial_not_isOMinimalCell`,
  `FirstOrder.Language.exists_nontrivial_isOMinimalCellDecomp`,
  `FirstOrder.Language.exists_nontrivial_not_isOMinimalCellDecomp`,
  `FirstOrder.Language.exists_nontrivial_isAdaptedCellDecomp`,
  `FirstOrder.Language.exists_nontrivial_not_isAdaptedCellDecomp`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set Topology

section DecompAndAdapted

variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [L.Structure M]

/-- Every collection `𝒮` of subsets of `M^0` admits an adapted cylindrical cell decomposition. -/
theorem exists_isOMinimalCellDecomp_zero_adapted (𝒮 : Set (Set (Fin 0 → M))) :
    ∃ 𝒟 : Set (Set (Fin 0 → M)),
      L.IsOMinimalCellDecomp 0 𝒟 ∧ ∀ S ∈ 𝒮, IsAdaptedCellDecomp 𝒟 S := by
  refine ⟨{Set.univ}, .zero, fun S _ E hE ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hE]
  by_cases h0 : (Fin.elim0 : Fin 0 → M) ∈ S
  · exact Or.inl fun x _ ↦ Subsingleton.elim Fin.elim0 x ▸ h0
  · exact Or.inr (Set.disjoint_left.mpr fun x _ hxS ↦ h0 (Subsingleton.elim x Fin.elim0 ▸ hxS))

/-- Each section cell of a continuous `M`-definable stack over an `ι`-cell `B` is an `L`-definable
`(false, ι)`-cell. -/
public theorem isTypedOMinimalCell_stack_section {n k : ℕ} {ι : Fin n → Bool}
    {B : Set (Fin n → M)} (hB : L.IsTypedOMinimalCell ι B)
    {θ : Fin k → (Fin n → M) → M} (i : Fin k)
    (hdef : (Set.univ : Set M).DefinableFun L (θ i)) (hcont : ContinuousOn (θ i) B) :
    L.IsTypedOMinimalCell (Fin.cons false ι)
      (TauCeti.cylinder B '' TauCeti.sectionSet (fun r (x : B) ↦ θ r x.1) i) := by
  have heq : TauCeti.cylinder B '' TauCeti.sectionSet (fun r (x : B) ↦ θ r x.1) i =
      {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ y 0 = θ i (Fin.tail y)} := by
    ext y; rw [TauCeti.mem_image_cylinder]
    simp only [TauCeti.mem_sectionSet, mem_ofPred_eq, eq_comm]
    exact ⟨fun ⟨hyB, hy0⟩ ↦ ⟨hyB, hy0⟩, fun ⟨hyB, hy0⟩ ↦ ⟨hyB, hy0⟩⟩
  exact heq ▸ .sectionCell hB hdef hcont

/-- Over a nonempty densely ordered `L`-structure without endpoints, each sector cell of a
pointwise strictly ordered continuous `M`-definable stack over an `ι`-cell `B` is an `L`-definable
`(true, ι)`-cell. -/
public theorem isTypedOMinimalCell_stack_sector [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n k : ℕ} {ι : Fin n → Bool} {B : Set (Fin n → M)}
    (hB : L.IsTypedOMinimalCell ι B) {θ : Fin k → (Fin n → M) → M}
    (hdef : ∀ i : Fin k, (Set.univ : Set M).DefinableFun L (θ i))
    (hcont : ∀ i : Fin k, ContinuousOn (θ i) B)
    (hmono : ∀ x ∈ B, StrictMono fun i : Fin k ↦ θ i x) (j : Fin (k + 1)) :
    L.IsTypedOMinimalCell (Fin.cons true ι)
      (TauCeti.cylinder B '' TauCeti.sectorSet (fun r (x : B) ↦ θ r x.1) j) := by
  cases k with
  | zero =>
    rw [TauCeti.sectorSet_fin_zero, Set.image_univ, TauCeti.range_cylinder]
    exact .sectorUniv hB ‹Nonempty M›
  | succ k =>
    have hm : ∀ x : B, Monotone fun i : Fin (k + 1) ↦ θ i x.1 := fun x ↦ (hmono x.1 x.2).monotone
    cases j using Fin.cases with
    | zero =>
      convert IsTypedOMinimalCell.sectorIio hB (hdef 0) (hcont 0) (fun x _ ↦ exists_lt (θ 0 x))
        using 1
      ext y; rw [TauCeti.mem_image_cylinder, TauCeti.sectorSet_zero hm]
      exact ⟨fun ⟨hyB, hlt⟩ ↦ ⟨hyB, hlt⟩, fun ⟨hyB, hlt⟩ ↦ ⟨hyB, hlt⟩⟩
    | succ j' =>
      cases j' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last]
        convert IsTypedOMinimalCell.sectorIoi hB (hdef (Fin.last k)) (hcont (Fin.last k))
          (fun x _ ↦ exists_gt (θ (Fin.last k) x)) using 1
        ext y; rw [TauCeti.mem_image_cylinder, TauCeti.sectorSet_last hm]
        exact ⟨fun ⟨hyB, hlt⟩ ↦ ⟨hyB, hlt⟩, fun ⟨hyB, hlt⟩ ↦ ⟨hyB, hlt⟩⟩
      | cast i =>
        convert IsTypedOMinimalCell.sectorIoo hB (hdef i.castSucc) (hdef i.succ)
          (hcont i.castSucc) (hcont i.succ)
          (fun x hx ↦ exists_between (hmono x hx i.castSucc_lt_succ)) using 1
        ext y; rw [TauCeti.mem_image_cylinder, TauCeti.sectorSet_castSucc_succ hm i]
        exact ⟨fun ⟨hyB, hlt⟩ ↦ ⟨hyB, hlt⟩, fun ⟨hyB, hlt⟩ ↦ ⟨hyB, hlt⟩⟩

/-- Every member of a cylindrical o-minimal cell decomposition is an `L`-definable cell. -/
theorem IsOMinimalCellDecomp.isOMinimalCell [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {𝒟 : Set (Set (Fin n → M))} (h : L.IsOMinimalCellDecomp n 𝒟)
    {E : Set (Fin n → M)} (hE : E ∈ 𝒟) : L.IsOMinimalCell n E := by
  induction h with
  | zero => exact ⟨Fin.elim0, Set.mem_singleton_iff.mp hE ▸ .zero⟩
  | succ k θ _ hdef hcont hmono ih =>
    obtain ⟨B, hB, hEB⟩ := Set.mem_iUnion₂.mp hE
    obtain ⟨ι, hBcell⟩ := ih hB
    rcases TauCeti.mem_stackCells.mp hEB with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Fin.cons false ι,
        isTypedOMinimalCell_stack_section hBcell i (hdef B hB i) (hcont B hB i)⟩
    · exact ⟨Fin.cons true ι,
        isTypedOMinimalCell_stack_sector hBcell (hdef B hB) (hcont B hB) (hmono B hB) j⟩

/-- Every cell in a cylindrical o-minimal cell decomposition is nonempty. -/
theorem IsOMinimalCellDecomp.nonempty_of_mem [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {𝒟 : Set (Set (Fin n → M))} (h : L.IsOMinimalCellDecomp n 𝒟)
    {E : Set (Fin n → M)} (hE : E ∈ 𝒟) : E.Nonempty :=
  let ⟨_, hcell⟩ := h.isOMinimalCell hE; hcell.nonempty

/-- Every cylindrical o-minimal cell decomposition of `M^n` is a partition of `M^n`. -/
theorem IsOMinimalCellDecomp.isPartition [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {𝒟 : Set (Set (Fin n → M))}
    (h : L.IsOMinimalCellDecomp n 𝒟) : Setoid.IsPartition 𝒟 := by
  induction h with
  | zero =>
    exact ⟨fun h₀ ↦ empty_ne_univ (Set.mem_singleton_iff.mp h₀),
      fun a ↦ ⟨Set.univ, by simp, by simp⟩⟩
  | @succ m ℬ k θ hℬ hdef hcont hmono ih =>
    refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ (fun y ↦ ?_) fun h₀ ↦ ?_
    · simp only [Set.PairwiseDisjoint, Set.Pairwise, mem_iUnion₂, Function.onFun, id]
      rintro E ⟨B, hB, hEB⟩ E' ⟨B', hB', hE'B'⟩ hne
      rcases eq_or_ne B B' with rfl | hBB'
      · exact TauCeti.pairwiseDisjoint_stackCells
          (fun x ↦ (hmono B hB x.1 x.2).injective) hEB hE'B' hne
      · refine Disjoint.of_image (f := Fin.tail) ?_
        rw [TauCeti.image_tail_of_mem_stackCells (fun x ↦ hmono B hB x.1 x.2) hEB,
          TauCeti.image_tail_of_mem_stackCells (fun x ↦ hmono B' hB' x.1 x.2) hE'B']
        exact ih.pairwiseDisjoint hB hB' hBB'
    · obtain ⟨B, ⟨hB, hyB⟩, -⟩ := ih.2 (Fin.tail y)
      have hy : y ∈ ⋃₀ TauCeti.stackCells B (fun i (x : B) ↦ θ B i x.1) := by
        rw [TauCeti.sUnion_stackCells fun x ↦ (hmono B hB x.1 x.2).monotone]; exact hyB
      obtain ⟨E, hEB, hyE⟩ := hy
      exact ⟨E, Set.mem_iUnion₂.mpr ⟨B, hB, hEB⟩, hyE⟩
    · exact not_nonempty_empty
        ((IsOMinimalCellDecomp.succ k θ hℬ hdef hcont hmono).nonempty_of_mem h₀)

/-- Distinct cells in a cylindrical o-minimal cell decomposition are disjoint. -/
theorem IsOMinimalCellDecomp.pairwiseDisjoint [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {𝒟 : Set (Set (Fin n → M))}
    (h : L.IsOMinimalCellDecomp n 𝒟) : 𝒟.PairwiseDisjoint id :=
  h.isPartition.pairwiseDisjoint

/-- The cells of a cylindrical o-minimal cell decomposition cover `M^n`. -/
theorem IsOMinimalCellDecomp.sUnion_eq_univ [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {𝒟 : Set (Set (Fin n → M))}
    (h : L.IsOMinimalCellDecomp n 𝒟) : ⋃₀ 𝒟 = Set.univ :=
  h.isPartition.sUnion_eq_univ

/-- The tail projections of a cylindrical o-minimal cell decomposition of `M^(n+1)` form a
cylindrical o-minimal cell decomposition of `M^n`. -/
theorem IsOMinimalCellDecomp.image_tail [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {𝒟 : Set (Set (Fin (n + 1) → M))}
    (h : L.IsOMinimalCellDecomp (n + 1) 𝒟) :
    L.IsOMinimalCellDecomp n (Set.image Fin.tail '' 𝒟) := by
  cases h with
  | succ k θ _ _ _ hmono =>
    rwa [TauCeti.image_image_tail_iUnion_stackCells fun B hB x ↦ hmono B hB x.1 x.2]

/-- **Adapted 1D cell decomposition.** In a densely ordered o-minimal structure equipped with its
order topology, every finite family `𝒮` of `M`-definable subsets of `M^1` admits a cylindrical
o-minimal cell decomposition `𝒟` of `M^1` simultaneously adapted to all `S ∈ 𝒮`. -/
theorem exists_isOMinimalCellDecomp_one_adapted [DenselyOrdered M] [OrderTopology M]
    [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    (𝒮 : Set (Set (Fin 1 → M))) (hfin : 𝒮.Finite)
    (hdef : ∀ S ∈ 𝒮, (Set.univ : Set M).Definable L S) :
    ∃ 𝒟 : Set (Set (Fin 1 → M)),
      L.IsOMinimalCellDecomp 1 𝒟 ∧ ∀ S ∈ 𝒮, IsAdaptedCellDecomp 𝒟 S := by
  classical
  let toSet1 : Set (Fin 1 → M) → Set M := fun S ↦ {t : M | Fin.cons t Fin.elim0 ∈ S}
  have hcons1 : ∀ y : Fin 1 → M, Fin.cons (y 0) Fin.elim0 = y := fun y ↦ by
    ext i; rw [Fin.eq_zero i]; rfl
  have hdef1 : ∀ S ∈ 𝒮, (Set.univ : Set M).Definable₁ L (toSet1 S) := fun S hS ↦ by
    change (Set.univ : Set M).Definable L {y : Fin 1 → M | Fin.cons (y 0) Fin.elim0 ∈ S}
    convert hdef S hS using 1; ext y; simp [hcons1 y]
  have hPfin : (⋃ S ∈ 𝒮, frontier (toSet1 S)).Finite :=
    hfin.biUnion fun S hS ↦ (hdef1 S hS).finite_frontier
  let F : Finset M := hPfin.toFinset
  let c : Fin F.card → M := fun i ↦ F.orderEmbOfFin rfl i
  have hc_range : Set.range c = ⋃ S ∈ 𝒮, frontier (toSet1 S) :=
    (Finset.range_orderEmbOfFin F rfl).trans hPfin.coe_toFinset
  let 𝒟 : Set (Set (Fin 1 → M)) :=
    ⋃ B ∈ ({Set.univ} : Set (Set (Fin 0 → M))), TauCeti.stackCells B fun i (_ : B) ↦ c i
  have h𝒟 : L.IsOMinimalCellDecomp 1 𝒟 :=
    .succ (fun _ ↦ F.card) (fun _ i _ ↦ c i) .zero
      (fun _ _ i ↦ L.definableFun_const _ (Set.mem_univ (c i)))
      (fun _ _ _ ↦ continuous_const.continuousOn)
      (fun _ _ _ _ ↦ (F.orderEmbOfFin rfl).strictMono)
  refine ⟨𝒟, h𝒟, fun S hS E hE ↦ ?_⟩
  obtain ⟨B, hB, hEB⟩ := Set.mem_iUnion₂.mp hE
  rw [Set.mem_singleton_iff.mp hB] at hEB
  rcases TauCeti.mem_stackCells.mp hEB with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hy_eq : ∀ y ∈ TauCeti.cylinder (Set.univ : Set (Fin 0 → M)) ''
        TauCeti.sectionSet (fun r (_ : (Set.univ : Set (Fin 0 → M))) ↦ c r) i,
        y = Fin.cons (c i) Fin.elim0 := fun y hy ↦ by
      obtain ⟨_, hy0⟩ := TauCeti.mem_image_cylinder.mp hy
      rw [TauCeti.mem_sectionSet] at hy0; dsimp only at hy0; rw [← hcons1 y, ← hy0]
    by_cases hci : Fin.cons (c i) Fin.elim0 ∈ S
    · exact Or.inl fun y hy ↦ hy_eq y hy ▸ hci
    · exact Or.inr (Set.disjoint_left.mpr fun y hy hyS ↦ hci (hy_eq y hy ▸ hyS))
  · by_contra! hnot
    rcases hnot with ⟨hnot_sub, hnot_disj⟩
    obtain ⟨y₂, hy₂E, hy₂nS⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨y₁, hy₁E, hy₁S⟩ := Set.not_disjoint_iff.mp hnot_disj
    let E₀ := TauCeti.cylinder (Set.univ : Set (Fin 0 → M)) ''
      TauCeti.sectorSet (fun r (_ : (Set.univ : Set (Fin 0 → M))) ↦ c r) j
    let I : Set M := {t : M | Fin.cons t Fin.elim0 ∈ E₀}
    have hIord : I.OrdConnected :=
      TauCeti.ordConnected_setOf_cons_mem_of_mem_stackCells
        (TauCeti.image_cylinder_sectorSet_mem_stackCells j) Fin.elim0
    have hIno_fr : ∀ t ∈ I, t ∉ frontier (toSet1 S) := fun t ht hfr ↦ by
      rcases (hc_range.symm ▸ Set.mem_biUnion hS hfr : t ∈ Set.range c) with ⟨i, rfl⟩
      obtain ⟨_, hsec⟩ := TauCeti.mem_image_cylinder.mp ht
      exact (TauCeti.disjoint_sectionSet_sectorSet
        (fun r (_ : (Set.univ : Set (Fin 0 → M))) ↦ c r) i j).le_bot
        ⟨TauCeti.mem_sectionSet.mpr rfl, hsec⟩
    have ht₁I : y₁ 0 ∈ I := by simpa [I, E₀, hcons1 y₁] using hy₁E
    have ht₂I : y₂ 0 ∈ I := by simpa [I, E₀, hcons1 y₂] using hy₂E
    let a := min (y₁ 0) (y₂ 0)
    let b := max (y₁ 0) (y₂ 0)
    have hIsub : Set.Icc a b ⊆ I := fun t ht ↦
      (le_total (y₁ 0) (y₂ 0)).elim
        (fun hle ↦ hIord.out ht₁I ht₂I ⟨min_eq_left hle ▸ ht.1, max_eq_right hle ▸ ht.2⟩)
        (fun hle ↦ hIord.out ht₂I ht₁I ⟨min_eq_right hle ▸ ht.1, max_eq_left hle ▸ ht.2⟩)
    have hUopen : IsOpen ((Subtype.val : Set.Icc a b → M) ⁻¹' (Set.Icc a b ∩ toSet1 S)) := by
      have heq : ((Subtype.val : Set.Icc a b → M) ⁻¹' (Set.Icc a b ∩ toSet1 S)) =
          (Subtype.val : Set.Icc a b → M) ⁻¹' interior (toSet1 S) := by
        ext z; simp only [mem_preimage, mem_inter_iff, z.2, true_and]
        exact ⟨fun hzS ↦ by_contra fun hzInt ↦
          hIno_fr z.1 (hIsub z.2) ⟨subset_closure hzS, hzInt⟩, fun hzInt ↦ interior_subset hzInt⟩
      exact heq ▸ isOpen_interior.preimage continuous_subtype_val
    have hVopen : IsOpen ((Subtype.val : Set.Icc a b → M) ⁻¹' (Set.Icc a b ∩ (toSet1 S)ᶜ)) := by
      have heq : ((Subtype.val : Set.Icc a b → M) ⁻¹' (Set.Icc a b ∩ (toSet1 S)ᶜ)) =
          (Subtype.val : Set.Icc a b → M) ⁻¹' (closure (toSet1 S))ᶜ := by
        ext z; simp only [mem_preimage, mem_inter_iff, mem_compl_iff, z.2, true_and]
        exact ⟨fun hznS hzCl ↦
          hIno_fr z.1 (hIsub z.2) ⟨hzCl, fun hzInt ↦ hznS (interior_subset hzInt)⟩,
          fun hznCl hzS ↦ hznCl (subset_closure hzS)⟩
      exact heq ▸ isClosed_closure.isOpen_compl.preimage continuous_subtype_val
    exact not_exists_definable₁_open_partition_Icc (L := L) (min_le_max : a ≤ b)
      ⟨Set.Icc a b ∩ toSet1 S, Set.Icc a b ∩ (toSet1 S)ᶜ,
        (L.definable₁_Icc_of_mem (mem_univ a) (mem_univ b)).inter (hdef1 S hS),
        (L.definable₁_Icc_of_mem (mem_univ a) (mem_univ b)).inter (hdef1 S hS).compl,
        inter_subset_left, inter_subset_left,
        ⟨y₁ 0, ⟨min_le_left _ _, le_max_left _ _⟩, by simpa [toSet1, hcons1 y₁] using hy₁S⟩,
        ⟨y₂ 0, ⟨min_le_right _ _, le_max_right _ _⟩, by simpa [toSet1, hcons1 y₂] using hy₂nS⟩,
        Set.disjoint_left.mpr fun t htU htV ↦ htV.2 htU.2,
        Subset.antisymm (fun t ht ↦ (em (t ∈ toSet1 S)).elim
          (fun h ↦ Or.inl ⟨ht, h⟩) fun h ↦ Or.inr ⟨ht, h⟩)
          (union_subset inter_subset_left inter_subset_left),
        hUopen, hVopen⟩

end DecompAndAdapted

section TypeUniquenessAndEuler

variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [L.Structure M]

/-- Every vertical fiber `{t : M | Fin.cons t x ∈ C}` of a `(false, ι)`-cell is a subsingleton. -/
public theorem fiber_subsingleton_of_cons_false {n : ℕ} {ι : Fin n → Bool}
    {C : Set (Fin (n + 1) → M)} (hC : L.IsTypedOMinimalCell (Fin.cons false ι) C)
    (x : Fin n → M) : {t : M | Fin.cons t x ∈ C}.Subsingleton := by
  generalize hκ : (Fin.cons false ι : Fin (n + 1) → Bool) = κ at hC
  cases hC with
  | sectionCell _ _ _ => exact fun _ ht₁ _ ht₂ ↦ ht₁.2.trans ht₂.2.symm
  | sectorUniv _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorIio _ _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorIoi _ _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorIoo _ _ _ _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)

/-- Over a nonempty linearly ordered `L`-structure `M`, `Set.univ ⊆ M^n` is a
`(true, …, true)`-cell. -/
public theorem isTypedOMinimalCell_univ_true [Nonempty M] (n : ℕ) :
    L.IsTypedOMinimalCell (fun _ : Fin n ↦ true) (Set.univ : Set (Fin n → M)) := by
  induction n with
  | zero => exact .zero
  | succ m ih =>
    have h := IsTypedOMinimalCell.sectorUniv ih ‹Nonempty M›
    have hι : Fin.cons true (fun _ : Fin m ↦ true) = fun _ : Fin (m + 1) ↦ true := by
      ext i; cases i using Fin.cases <;> rfl
    simpa [hι] using h

/-- Over a densely ordered `L`-structure without endpoints, every vertical fiber of a
`(true, ι)`-cell over `x ∈ Fin.tail '' C` is infinite. -/
public theorem fiber_infinite_of_cons_true [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin (n + 1) → M)}
    (hC : L.IsTypedOMinimalCell (Fin.cons true ι) C) {x : Fin n → M}
    (hx : x ∈ Fin.tail '' C) : {t : M | Fin.cons t x ∈ C}.Infinite := by
  generalize hκ : (Fin.cons true ι : Fin (n + 1) → Bool) = κ at hC
  cases hC with
  | sectionCell _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorUniv _ hne =>
    rcases hx with ⟨y, hyB, rfl⟩
    have : Infinite M := @NoMaxOrder.infinite M _ hne _
    convert (Set.infinite_univ : (Set.univ : Set M).Infinite) using 1
    ext t; exact ⟨fun _ ↦ trivial, fun _ ↦ hyB⟩
  | @sectorIio _ _ _ g _ _ _ _ =>
    rcases hx with ⟨y, hy, rfl⟩
    convert Set.Iio_infinite (g (Fin.tail y)) using 1; ext t; simp [hy.1]
  | @sectorIoi _ _ _ f _ _ _ _ =>
    rcases hx with ⟨y, hy, rfl⟩
    convert Set.Ioi_infinite (f (Fin.tail y)) using 1; ext t; simp [hy.1]
  | @sectorIoo _ _ _ f g _ _ _ _ _ hfib =>
    rcases hx with ⟨y, hy, rfl⟩
    obtain ⟨t₀, ht₀⟩ := hfib (Fin.tail y) hy.1
    convert Set.Ioo_infinite (ht₀.1.trans ht₀.2) using 1; ext t; simp [hy.1]

/-- **Uniqueness of binary cell type.** Over a densely ordered `L`-structure without endpoints,
if `C ⊆ M^n` is both an `ι`-cell and a `κ`-cell, then `ι = κ`. -/
theorem IsTypedOMinimalCell.eq_of_isTypedOMinimalCell [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {ι κ : Fin n → Bool} {C : Set (Fin n → M)}
    (h₁ : L.IsTypedOMinimalCell ι C) (h₂ : L.IsTypedOMinimalCell κ C) : ι = κ := by
  induction n with
  | zero => exact Subsingleton.elim ι κ
  | succ m ih =>
    have htail : Fin.tail ι = Fin.tail κ := ih h₁.image_tail h₂.image_tail
    obtain ⟨y, hy⟩ := h₁.nonempty
    have hx : Fin.tail y ∈ Fin.tail '' C := Set.mem_image_of_mem _ hy
    have h₁' : L.IsTypedOMinimalCell (Fin.cons (ι 0) (Fin.tail ι)) C := by
      simpa only [Fin.cons_self_tail] using h₁
    have h₂' : L.IsTypedOMinimalCell (Fin.cons (κ 0) (Fin.tail κ)) C := by
      simpa only [Fin.cons_self_tail] using h₂
    have h0 : ι 0 = κ 0 := by
      cases hι0 : ι 0 <;> cases hκ0 : κ 0
      · rfl
      · rw [hι0] at h₁'; rw [hκ0] at h₂'
        exact False.elim ((fiber_infinite_of_cons_true h₂' hx)
          (fiber_subsingleton_of_cons_false h₁' (Fin.tail y)).finite)
      · rw [hι0] at h₁'; rw [hκ0] at h₂'
        exact False.elim ((fiber_infinite_of_cons_true h₁' hx)
          (fiber_subsingleton_of_cons_false h₂' (Fin.tail y)).finite)
      · rfl
    rw [← Fin.cons_self_tail ι, ← Fin.cons_self_tail κ, h0, htail]

end TypeUniquenessAndEuler

/-- Intrinsic combinatorial dimension of an `L`-definable cell `C ⊆ M^n` (`0` for non-cells). -/
noncomputable def oMinimalCellDim (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] {n : ℕ} (C : Set (Fin n → M)) : ℕ := by
  classical
  exact if h : L.IsOMinimalCell n C then cellTypeDim h.choose else 0

/-- Definitional equality for `FirstOrder.Language.oMinimalCellDim`. -/
lemma oMinimalCellDim_def (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] {n : ℕ} (C : Set (Fin n → M)) :
    L.oMinimalCellDim C =
      @dite _ (L.IsOMinimalCell n C) (Classical.propDecidable _)
        (fun h ↦ cellTypeDim h.choose) (fun _ ↦ 0) := rfl

/-- Intrinsic combinatorial Euler weight `χ_cell(C) ∈ {-1, 1}` of an `L`-definable cell (`0` for
non-cells). -/
noncomputable def oMinimalCellEuler (L : Language) {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] {n : ℕ} (C : Set (Fin n → M)) : ℤ := by
  classical
  exact if h : L.IsOMinimalCell n C then cellTypeEuler h.choose else 0

/-- Definitional equality for `FirstOrder.Language.oMinimalCellEuler`. -/
lemma oMinimalCellEuler_def (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] {n : ℕ} (C : Set (Fin n → M)) :
    L.oMinimalCellEuler C =
      @dite _ (L.IsOMinimalCell n C) (Classical.propDecidable _)
        (fun h ↦ cellTypeEuler h.choose) (fun _ ↦ 0) := rfl

/-- Combinatorial Euler characteristic `χ_𝒟(S) := ∑_{E ∈ 𝒟, E ⊆ S} χ_cell(E)` of `S ⊆ M^n`. -/
noncomputable def decompEulerChar (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] {n : ℕ} (𝒟 : Set (Set (Fin n → M))) (S : Set (Fin n → M)) : ℤ :=
  ∑ᶠ E ∈ {E ∈ 𝒟 | E ⊆ S}, L.oMinimalCellEuler E

/-- Definitional equality for `FirstOrder.Language.decompEulerChar`. -/
lemma decompEulerChar_def (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] {n : ℕ} (𝒟 : Set (Set (Fin n → M))) (S : Set (Fin n → M)) :
    L.decompEulerChar 𝒟 S = ∑ᶠ E ∈ {E ∈ 𝒟 | E ⊆ S}, L.oMinimalCellEuler E := rfl

section EulerProperties
variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [L.Structure M]

/-- A non-cell has intrinsic combinatorial dimension `0`. -/
@[simp, grind =] theorem oMinimalCellDim_of_not_isOMinimalCell {n : ℕ} {C : Set (Fin n → M)}
    (hC : ∀ ι : Fin n → Bool, ¬ L.IsTypedOMinimalCell ι C) : L.oMinimalCellDim C = 0 := by
  have hnot : ¬ L.IsOMinimalCell n C := fun ⟨ι, h⟩ ↦ hC ι h
  simp only [oMinimalCellDim_def, hnot, ↓reduceDIte]

/-- A non-cell has intrinsic combinatorial Euler weight `0`. -/
@[simp, grind =] theorem oMinimalCellEuler_of_not_isOMinimalCell {n : ℕ} {C : Set (Fin n → M)}
    (hC : ∀ ι : Fin n → Bool, ¬ L.IsTypedOMinimalCell ι C) : L.oMinimalCellEuler C = 0 := by
  have hnot : ¬ L.IsOMinimalCell n C := fun ⟨ι, h⟩ ↦ hC ι h
  simp only [oMinimalCellEuler_def, hnot, ↓reduceDIte]

/-- The decomposition Euler characteristic with respect to the empty family is `0`. -/
@[simp, grind =] theorem decompEulerChar_empty_decomp {n : ℕ} (S : Set (Fin n → M)) :
    L.decompEulerChar (∅ : Set (Set (Fin n → M))) S = 0 := by
  simp [decompEulerChar_def]

/-- Intrinsic dimension of an `ι`-cell equals `cellTypeDim ι`. -/
theorem IsTypedOMinimalCell.oMinimalCellDim_eq [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)}
    (hC : L.IsTypedOMinimalCell ι C) : L.oMinimalCellDim C = cellTypeDim ι := by
  have hex : L.IsOMinimalCell n C := ⟨ι, hC⟩
  simp only [oMinimalCellDim_def, hex, ↓reduceDIte, hex.choose_spec.eq_of_isTypedOMinimalCell hC]

/-- Intrinsic Euler weight of an `ι`-cell equals `cellTypeEuler ι`. -/
theorem IsTypedOMinimalCell.oMinimalCellEuler_eq [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)}
    (hC : L.IsTypedOMinimalCell ι C) : L.oMinimalCellEuler C = cellTypeEuler ι := by
  have hex : L.IsOMinimalCell n C := ⟨ι, hC⟩
  simp only [oMinimalCellEuler_def, hex, ↓reduceDIte, hex.choose_spec.eq_of_isTypedOMinimalCell hC]

/-- For every `L`-definable cell `C ⊆ M^n`, its Euler weight equals `(-1) ^ L.oMinimalCellDim C`. -/
theorem IsOMinimalCell.oMinimalCellEuler_eq_pow {n : ℕ} {C : Set (Fin n → M)}
    (hC : L.IsOMinimalCell n C) :
    L.oMinimalCellEuler C = (-1) ^ L.oMinimalCellDim C := by
  simp only [oMinimalCellEuler_def, oMinimalCellDim_def, hC, ↓reduceDIte, cellTypeEuler_def]

/-- Filtered finite-sum expression for `FirstOrder.Language.decompEulerChar` when `𝒟` is finite. -/
theorem decompEulerChar_eq_sum_filter {n : ℕ} {𝒟 : Set (Set (Fin n → M))} (hfin : 𝒟.Finite)
    (S : Set (Fin n → M)) [DecidablePred fun E : Set (Fin n → M) ↦ E ⊆ S] :
    L.decompEulerChar 𝒟 S =
      ∑ E ∈ hfin.toFinset.filter (fun E ↦ E ⊆ S), L.oMinimalCellEuler E := by
  have hsub : {E ∈ 𝒟 | E ⊆ S}.Finite := hfin.subset (Set.sep_subset _ _)
  rw [decompEulerChar_def, finsum_mem_eq_finite_toFinset_sum _ hsub]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext E; simp [hsub.mem_toFinset, hfin.mem_toFinset]

/-- **Inclusion-exclusion for decomposition Euler characteristic.** Whenever `𝒟` is finite and
adapted to `S₁`, `χ_𝒟(S₁ ∪ S₂) + χ_𝒟(S₁ ∩ S₂) = χ_𝒟(S₁) + χ_𝒟(S₂)` for every `S₂ ⊆ M^n`. -/
theorem decompEulerChar_union_add_inter {n : ℕ} {𝒟 : Set (Set (Fin n → M))} (hfin : 𝒟.Finite)
    {S₁ : Set (Fin n → M)} (h₁ : IsAdaptedCellDecomp 𝒟 S₁) (S₂ : Set (Fin n → M)) :
    L.decompEulerChar 𝒟 (S₁ ∪ S₂) + L.decompEulerChar 𝒟 (S₁ ∩ S₂) =
      L.decompEulerChar 𝒟 S₁ + L.decompEulerChar 𝒟 S₂ := by
  classical
  simp only [decompEulerChar_eq_sum_filter hfin, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hE𝒟 : E ∈ 𝒟 := hfin.mem_toFinset.mp hE
  by_cases hES₁ : E ⊆ S₁
  · have hU : E ⊆ S₁ ∪ S₂ := hES₁.trans Set.subset_union_left
    have hI : E ⊆ S₁ ∩ S₂ ↔ E ⊆ S₂ :=
      ⟨fun h ↦ h.trans Set.inter_subset_right, fun h ↦ Set.subset_inter hES₁ h⟩
    by_cases hES₂ : E ⊆ S₂ <;> simp [hES₁, hES₂, hU, hI.mpr, mt hI.mp]
  · have hdisj : Disjoint E S₁ := (h₁ E hE𝒟).resolve_left hES₁
    have hU : E ⊆ S₁ ∪ S₂ ↔ E ⊆ S₂ :=
      ⟨fun h x hx ↦ (h hx).resolve_left (Set.disjoint_left.mp hdisj hx),
        fun h ↦ h.trans Set.subset_union_right⟩
    have hI : ¬ E ⊆ S₁ ∩ S₂ := fun h ↦ hES₁ (h.trans Set.inter_subset_left)
    by_cases hES₂ : E ⊆ S₂ <;> simp [hES₁, hES₂, hI, hU.mpr, mt hU.mp]

end EulerProperties

section Witnesses

/-- Nontrivial positive witness for `FirstOrder.Language.IsOMinimalCell` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_isOMinimalCell :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : TopologicalSpace M)
      (_ : L.Structure M) (C : Set (Fin 1 → M)),
      Nontrivial M ∧ L.IsOMinimalCell 1 C := by
  let := orderStructure ℚ
  refine ⟨Language.order, ℚ, inferInstance, inferInstance, orderStructure ℚ,
    {y : Fin 1 → ℚ | (0 : ℚ) < y 0 ∧ y 0 < 1}, inferInstance, ![true], ?_⟩
  have hcell : Language.order.IsTypedOMinimalCell (Fin.cons true Fin.elim0)
      {y : Fin 1 → ℚ | Fin.tail y ∈ (Set.univ : Set (Fin 0 → ℚ)) ∧
        (0 : ℚ) < y 0 ∧ y 0 < 1} :=
    .sectorIoo .zero
      (Language.order.definableFun_const _ (Set.mem_univ (0 : ℚ)))
      (Language.order.definableFun_const _ (Set.mem_univ (1 : ℚ)))
      continuous_const.continuousOn continuous_const.continuousOn
      fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  convert hcell using 1
  · ext i; rw [Fin.eq_zero i]; rfl
  · ext y; simp

/-- Nontrivial negative witness for `FirstOrder.Language.IsOMinimalCell` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_not_isOMinimalCell :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : TopologicalSpace M)
      (_ : L.Structure M) (C : Set (Fin 1 → M)),
      Nontrivial M ∧ ¬ L.IsOMinimalCell 1 C := by
  let := orderStructure ℚ
  let C : Set (Fin 1 → ℚ) := {y | y 0 = 0 ∨ y 0 = 1}
  refine ⟨Language.order, ℚ, inferInstance, inferInstance, orderStructure ℚ, C, inferInstance, ?_⟩
  rintro ⟨ι, hC⟩
  have hC' : Language.order.IsTypedOMinimalCell (Fin.cons (ι 0) (Fin.tail ι)) C := by
    simpa only [Fin.cons_self_tail] using hC
  cases h0 : ι 0
  · rw [h0] at hC'
    have h01 : (0 : ℚ) = 1 :=
      fiber_subsingleton_of_cons_false hC' Fin.elim0 (Or.inl rfl) (Or.inr rfl)
    norm_num at h01
  · rw [h0] at hC'
    have hx : Fin.elim0 ∈ Fin.tail '' C := ⟨![0], Or.inl rfl, Subsingleton.elim _ _⟩
    exact fiber_infinite_of_cons_true hC' hx
      (((Set.finite_singleton (0 : ℚ)).union (Set.finite_singleton 1)).subset fun _ ht ↦ ht)

/-- Nontrivial positive witness for `FirstOrder.Language.IsOMinimalCellDecomp` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_isOMinimalCellDecomp :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : TopologicalSpace M)
      (_ : L.Structure M) (𝒟 : Set (Set (Fin 1 → M))),
      Nontrivial M ∧ L.IsOMinimalCellDecomp 1 𝒟 := by
  let := orderStructure ℚ
  have : Language.order.IsOMinimal ℚ := isOMinimal_rat_order
  obtain ⟨𝒟, h𝒟, _⟩ := exists_isOMinimalCellDecomp_one_adapted (L := Language.order) (M := ℚ) ∅
    Set.finite_empty fun _ h ↦ False.elim h
  exact ⟨Language.order, ℚ, inferInstance, inferInstance, orderStructure ℚ, 𝒟, inferInstance, h𝒟⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsOMinimalCellDecomp` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_not_isOMinimalCellDecomp :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : TopologicalSpace M)
      (_ : L.Structure M) (𝒟 : Set (Set (Fin 1 → M))),
      Nontrivial M ∧ ¬ L.IsOMinimalCellDecomp 1 𝒟 := by
  let := orderStructure ℚ
  refine ⟨Language.order, ℚ, inferInstance, inferInstance, orderStructure ℚ, ∅, inferInstance,
    fun h ↦ ?_⟩
  have hmem : (![(0 : ℚ)] : Fin 1 → ℚ) ∈ ⋃₀ (∅ : Set (Set (Fin 1 → ℚ))) :=
    h.sUnion_eq_univ.symm ▸ Set.mem_univ _
  simp at hmem

/-- Nontrivial positive witness for `FirstOrder.Language.IsAdaptedCellDecomp` on `ℚ`. -/
theorem exists_nontrivial_isAdaptedCellDecomp :
    ∃ (M : Type) (𝒟 : Set (Set M)) (S : Set M),
      Nontrivial M ∧ IsAdaptedCellDecomp 𝒟 S :=
  ⟨ℚ, {Set.Iio 0, {0}, Set.Ioi 0}, Set.Iic 0, inferInstance, by
    rintro E (rfl | rfl | rfl)
    · exact Or.inl Set.Iio_subset_Iic_self
    · exact Or.inl (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
    · exact Or.inr (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        not_lt_of_ge (Set.mem_Iic.mp hx₂) (Set.mem_Ioi.mp hx₁))⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsAdaptedCellDecomp` on `ℚ`. -/
theorem exists_nontrivial_not_isAdaptedCellDecomp :
    ∃ (M : Type) (𝒟 : Set (Set M)) (S : Set M),
      Nontrivial M ∧ ¬ IsAdaptedCellDecomp 𝒟 S :=
  ⟨ℚ, {Set.univ}, {(0 : ℚ)}, inferInstance, fun h ↦ by
    rcases h Set.univ (Set.mem_singleton _) with hsub | hdisj
    · have h1 : (1 : ℚ) = 0 := Set.mem_singleton_iff.mp (hsub (Set.mem_univ 1))
      norm_num at h1
    · exact hdisj.le_bot ⟨Set.mem_univ (0 : ℚ), Set.mem_singleton 0⟩⟩

end Witnesses

end FirstOrder.Language
