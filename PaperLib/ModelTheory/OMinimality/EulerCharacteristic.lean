module

public import PaperLib.ModelTheory.OMinimality.CellDecomposition.Partition
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

import PaperLib.ModelTheory.OMinimality.CellDecomposition.Homeomorph
import PaperLib.ModelTheory.OMinimality.RealClosedField

/-!
# O-Minimal Euler Characteristic, Refinement Invariance, and the Real CAD Bridge

Single-cell subdivision invariance of combinatorial Euler weights, refinement invariance of
decomposition Euler characteristics, unconditional one-dimensional invariance over o-minimal
structures, and the cylindrical algebraic decomposition bridge defining the canonical
decomposition-independent Euler characteristic of real semialgebraic sets.

## Main declarations

- `FirstOrder.Language.IsOMinimalCellDecomp.decompEulerChar_cell`,
  `FirstOrder.Language.IsOMinimalCellDecomp.sum_oMinimalCellEuler_filter_subset_cell`,
  `FirstOrder.Language.IsOMinimalCellDecomp.decompEulerChar_univ`,
  `FirstOrder.Language.IsOMinimalCellDecomp.sum_oMinimalCellEuler_eq`.
- `FirstOrder.Language.IsOMinimalCellDecomp.decompEulerChar_eq_of_refinement`,
  `FirstOrder.Language.decompEulerChar_eq_of_common_adapted`,
  `FirstOrder.Language.decompEulerChar_eq_one_dim`.
- `TauCeti.IsCAD.isOMinimalCellDecomp`, `TauCeti.IsCAD.semialgebraicDim_eq_oMinimalCellDim`,
  `TauCeti.exists_isCAD_adapted_finset`, `TauCeti.IsCAD.exists_common_refinement`.
- `TauCeti.realSemialgebraicEulerChar`,
  `TauCeti.IsSemialgebraic.realSemialgebraicEulerChar_eq_decompEulerChar`,
  `TauCeti.IsSemialgebraic.realSemialgebraicEulerChar_eq_cad`,
  `TauCeti.IsSemialgebraic.realSemialgebraicEulerChar_union_add_inter`,
  `TauCeti.IsSemialgebraic.realSemialgebraicEulerChar_union_of_disjoint`,
  `TauCeti.realSemialgebraicEulerChar_union_add_inter_of_definable`.
- `TauCeti.realSemialgebraicEulerChar_empty`, `TauCeti.realSemialgebraicEulerChar_univ`,
  `TauCeti.realSemialgebraicEulerChar_singleton`, `TauCeti.realSemialgebraicEulerChar_Ioo`,
  `TauCeti.realSemialgebraicEulerChar_Icc`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set Topology

section AdaptedAlgebra
/-- Every cell collection is adapted to the empty set. -/
theorem IsAdaptedCellDecomp.empty {α : Type*} (𝒟 : Set (Set α)) :
    IsAdaptedCellDecomp 𝒟 ∅ := fun _ _ ↦ Or.inr (Set.disjoint_empty _)

/-- Every cell collection is adapted to `Set.univ`. -/
theorem IsAdaptedCellDecomp.univ {α : Type*} (𝒟 : Set (Set α)) :
    IsAdaptedCellDecomp 𝒟 Set.univ := fun _ _ ↦ Or.inl (Set.subset_univ _)

/-- Binary union closure for `FirstOrder.Language.IsAdaptedCellDecomp`. -/
theorem IsAdaptedCellDecomp.union {α : Type*} {𝒟 : Set (Set α)} {S₁ S₂ : Set α}
    (h₁ : IsAdaptedCellDecomp 𝒟 S₁) (h₂ : IsAdaptedCellDecomp 𝒟 S₂) :
    IsAdaptedCellDecomp 𝒟 (S₁ ∪ S₂) := fun E hE ↦
  (h₁ E hE).elim (fun hs ↦ Or.inl (hs.trans Set.subset_union_left)) fun hd₁ ↦
    (h₂ E hE).elim (fun hs ↦ Or.inl (hs.trans Set.subset_union_right)) fun hd₂ ↦
      Or.inr (hd₁.union_right hd₂)

/-- Binary intersection closure for `FirstOrder.Language.IsAdaptedCellDecomp`. -/
theorem IsAdaptedCellDecomp.inter {α : Type*} {𝒟 : Set (Set α)} {S₁ S₂ : Set α}
    (h₁ : IsAdaptedCellDecomp 𝒟 S₁) (h₂ : IsAdaptedCellDecomp 𝒟 S₂) :
    IsAdaptedCellDecomp 𝒟 (S₁ ∩ S₂) := fun E hE ↦
  (h₁ E hE).elim (fun hs₁ ↦ (h₂ E hE).elim (fun hs₂ ↦ Or.inl (Set.subset_inter hs₁ hs₂))
    fun hd₂ ↦ Or.inr (hd₂.mono_right Set.inter_subset_right))
    fun hd₁ ↦ Or.inr (hd₁.mono_right Set.inter_subset_left)

/-- The Euler characteristic of `∅` with respect to any cylindrical o-minimal cell decomposition
is `0`. -/
theorem IsOMinimalCellDecomp.decompEulerChar_empty {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {n : ℕ} {𝒟 : Set (Set (Fin n → M))} (h𝒟 : L.IsOMinimalCellDecomp n 𝒟) :
    L.decompEulerChar 𝒟 ∅ = 0 := by
  classical
  rw [decompEulerChar_eq_sum_filter h𝒟.finite]
  exact Finset.sum_eq_zero fun E hE ↦ False.elim <|
    let ⟨x, hx⟩ := h𝒟.nonempty_of_mem (h𝒟.finite.mem_toFinset.mp (Finset.mem_filter.mp hE).1)
    (Finset.mem_filter.mp hE).2 hx

end AdaptedAlgebra
section SubdivisionAndRefinement
section FiberCombinatorics
variable {M : Type*} [LinearOrder M]

private def fiberSector {k : ℕ} (c : Fin k → M) (j : Fin (k + 1)) : Set M :=
  {t : M | (∀ i : Fin k, i.castSucc < j → c i < t) ∧ ∀ i : Fin k, j ≤ i.castSucc → t < c i}

private lemma mem_fiberSector_iff_sectorSet {k : ℕ} (c : Fin k → M) (j : Fin (k + 1)) (t : M) :
    t ∈ fiberSector c j ↔ ((), t) ∈ TauCeti.sectorSet (fun i (_ : Unit) ↦ c i) j := by
  rw [TauCeti.mem_sectorSet]; rfl

private lemma fiberSector_infinite [Nonempty M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    {k : ℕ} {c : Fin k → M} (hc : StrictMono c) (j : Fin (k + 1)) :
    (fiberSector c j).Infinite := by
  cases k with
  | zero =>
    have : Infinite M := @NoMaxOrder.infinite M _ ‹_› _
    have heq : fiberSector c j = Set.univ := by ext t; simp [fiberSector]
    exact heq ▸ Set.infinite_univ
  | succ m =>
    have hm : ∀ _ : Unit, Monotone fun i : Fin (m + 1) ↦ c i := fun _ ↦ hc.monotone
    cases j using Fin.cases with
    | zero =>
      have heq : fiberSector c 0 = Set.Iio (c 0) := by
        ext t; rw [mem_fiberSector_iff_sectorSet, TauCeti.sectorSet_zero hm]; rfl
      exact heq ▸ Set.Iio_infinite (c 0)
    | succ j' =>
      cases j' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last]
        have heq : fiberSector c (Fin.last (m + 1)) = Set.Ioi (c (Fin.last m)) := by
          ext t; rw [mem_fiberSector_iff_sectorSet, TauCeti.sectorSet_last hm]; rfl
        exact heq ▸ Set.Ioi_infinite (c (Fin.last m))
      | cast i =>
        have heq : fiberSector c i.castSucc.succ = Set.Ioo (c i.castSucc) (c i.succ) := by
          ext t; rw [mem_fiberSector_iff_sectorSet, TauCeti.sectorSet_castSucc_succ hm i]; rfl
        exact heq ▸ Set.Ioo_infinite (hc i.castSucc_lt_succ)

private lemma not_sub_of_disjoint [Nonempty M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    {k : ℕ} {c : Fin k → M} (hc : StrictMono c) {j : Fin (k + 1)} {F : Set M}
    (hd : Disjoint (fiberSector c j) F) : ¬ fiberSector c j ⊆ F := fun hsub ↦
  let ⟨_, hu⟩ := (fiberSector_infinite hc j).nonempty
  Set.disjoint_left.mp hd hu (hsub hu)

private lemma fiberSector_zero_succ {k : ℕ} {c : Fin (k + 1) → M} (hc : StrictMono c) :
    fiberSector c 0 = Set.Iio (c 0) := by
  have hm : ∀ _ : Unit, Monotone fun i : Fin (k + 1) ↦ c i := fun _ ↦ hc.monotone
  ext t; rw [mem_fiberSector_iff_sectorSet, TauCeti.sectorSet_zero hm]; rfl

private lemma mem_fiberSector_succ_zero_iff {k : ℕ} (c : Fin (k + 1) → M) (t : M) :
    t ∈ fiberSector c (0 : Fin (k + 1)).succ ↔ c 0 < t ∧ t ∈ fiberSector (Fin.tail c) 0 := by
  simp only [fiberSector, mem_ofPred_eq, Fin.tail]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0 (by simp), fun _ h ↦ False.elim (Nat.not_lt_zero _ h),
      fun i _ ↦ h2 i.succ (by simp [Fin.le_def])⟩,
    fun ⟨hc0, _, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · cases i using Fin.cases with
    | zero => exact hc0
    | succ j => exact False.elim (by simp [Fin.lt_def] at hi)
  · cases i using Fin.cases with
    | zero => exact False.elim (by simp at hi)
    | succ j => exact h2 j (Fin.zero_le _)

private lemma fiberSector_tail_zero_eq {k : ℕ} {c : Fin (k + 1) → M} (hc : StrictMono c) :
    fiberSector (Fin.tail c) 0 =
      fiberSector c 0 ∪ {c 0} ∪ fiberSector c (0 : Fin (k + 1)).succ := by
  ext t
  rw [fiberSector_zero_succ hc, mem_union, mem_union, mem_Iio, mem_singleton_iff,
    mem_fiberSector_succ_zero_iff]
  refine ⟨fun ht ↦ (lt_trichotomy t (c 0)).elim (fun h ↦ Or.inl (Or.inl h)) fun h ↦
      h.elim (fun h0 ↦ Or.inl (Or.inr h0)) fun hgt ↦ Or.inr ⟨hgt, ht⟩, ?_⟩
  rintro ((hlt | rfl) | ⟨_, ht⟩)
  · exact ⟨fun _ h ↦ False.elim (Nat.not_lt_zero _ h), fun i _ ↦ hlt.trans (hc (Fin.succ_pos i))⟩
  · exact ⟨fun _ h ↦ False.elim (Nat.not_lt_zero _ h), fun i _ ↦ hc (Fin.succ_pos i)⟩
  · exact ht

private lemma fiberSector_succ_succ_eq {k : ℕ} {c : Fin (k + 1) → M} (hc : StrictMono c)
    (r : Fin k) : fiberSector c r.succ.succ = fiberSector (Fin.tail c) r.succ := by
  let z0 : Fin k := ⟨0, r.pos⟩
  ext t; simp only [fiberSector, mem_ofPred_eq, Fin.tail]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 i.succ (Fin.succ_lt_succ_iff.mpr hi),
      fun i hi ↦ h2 i.succ (Fin.succ_le_succ_iff.mpr hi)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · cases i using Fin.cases with
    | zero => exact (hc (Fin.succ_pos z0)).trans (h1 z0 (by simp [Fin.lt_def, z0]))
    | succ j => exact h1 j (Fin.succ_lt_succ_iff.mp hi)
  · cases i using Fin.cases with
    | zero => exact False.elim (by simp at hi)
    | succ j => exact h2 j (Fin.succ_le_succ_iff.mp hi)

private lemma c_zero_lt_of_mem_fiberSector_tail_succ {k : ℕ} {c : Fin (k + 1) → M}
    (hc : StrictMono c) {r : Fin k} {t : M} (ht : t ∈ fiberSector (Fin.tail c) r.succ) :
    c 0 < t :=
  let z0 : Fin k := ⟨0, r.pos⟩
  (hc (Fin.succ_pos z0)).trans (ht.1 z0 (by simp [Fin.lt_def, z0]))

private lemma fiber_euler_singleton [Nonempty M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    {k : ℕ} {c : Fin k → M} (hc : StrictMono c) (a : M)
    (hadap : ∀ j : Fin (k + 1), fiberSector c j ⊆ {a} ∨ Disjoint (fiberSector c j) {a})
    [DecidablePred fun i : Fin k ↦ c i = a]
    [DecidablePred fun j : Fin (k + 1) ↦ fiberSector c j ⊆ {a}] :
    (∑ i : Fin k, if c i = a then (1 : ℤ) else 0) -
      (∑ j : Fin (k + 1), if fiberSector c j ⊆ {a} then (1 : ℤ) else 0) = 1 := by
  have hnot_sub : ∀ j : Fin (k + 1), ¬ fiberSector c j ⊆ {a} := fun j hsub ↦
    fiberSector_infinite hc j ((Set.finite_singleton a).subset hsub)
  have hcov : (((), a) : Unit × M) ∈
      (⋃ i, TauCeti.sectionSet (fun r (_ : Unit) ↦ c r) i) ∪
        ⋃ j, TauCeti.sectorSet (fun r (_ : Unit) ↦ c r) j := by
    rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet fun _ ↦ hc.monotone]; exact Set.mem_univ _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, c i₀ = a := hcov.elim
    (fun h ↦ let ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp h; ⟨i₀, TauCeti.mem_sectionSet.mp hi₀⟩)
    fun h ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp h; False.elim <|
      Set.disjoint_right.mp ((hadap j).resolve_left (hnot_sub j)) rfl
        ((mem_fiberSector_iff_sectorSet c j a).mpr hj)
  have hsec : (∑ i : Fin k, if c i = a then (1 : ℤ) else 0) = 1 := by
    have heq : ∀ i : Fin k, (c i = a) ↔ i = i₀ :=
      fun i ↦ ⟨fun h ↦ hc.injective (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
    simp [heq]
  have hsct : (∑ j : Fin (k + 1), if fiberSector c j ⊆ {a} then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hnot_sub j]
  rw [hsec, hsct]; ring

private def IsOpenOrdConnectedNoEndpoints (F : Set M) : Prop :=
  F.Nonempty ∧ F.OrdConnected ∧ ∀ t ∈ F, (∃ u ∈ F, u < t) ∧ (∃ v ∈ F, t < v)

private lemma not_exists_le_and_ge_of_disjoint_one [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] {k : ℕ} {c : Fin (k + 1) → M} (hc : StrictMono c) {F : Set M}
    (hF : IsOpenOrdConnectedNoEndpoints F)
    (hd1 : Disjoint (fiberSector c (0 : Fin (k + 1)).succ) F)
    (hx : ∃ x ∈ F, x ≤ c 0) (hy : ∃ y ∈ F, c 0 ≤ y) : False := by
  obtain ⟨x, hxF, hxc⟩ := hx
  obtain ⟨y₀, hy₀F, hcy₀⟩ := hy
  obtain ⟨y, hyF, hcy⟩ : ∃ y ∈ F, c 0 < y :=
    hcy₀.eq_or_lt.elim (fun heq ↦ let ⟨v, hvF, htv⟩ := (hF.2.2 y₀ hy₀F).2; ⟨v, hvF, heq ▸ htv⟩)
      fun hlt ↦ ⟨y₀, hy₀F, hlt⟩
  by_cases hy1 : y ∈ fiberSector c (0 : Fin (k + 1)).succ
  · exact Set.disjoint_left.mp hd1 hy1 hyF
  · rw [mem_fiberSector_succ_zero_iff] at hy1
    have hnot : ¬ y ∈ fiberSector (Fin.tail c) 0 := fun h ↦ hy1 ⟨hcy, h⟩
    simp only [fiberSector, mem_ofPred_eq, Fin.tail, not_and_or, not_forall, not_lt] at hnot
    obtain ⟨i, _, hci⟩ := hnot.resolve_left fun ⟨i, hi, _⟩ ↦ Nat.not_lt_zero _ hi
    obtain ⟨w, hw1⟩ := (fiberSector_infinite hc (0 : Fin (k + 1)).succ).nonempty
    have hw_lt : w < y :=
      (((mem_fiberSector_succ_zero_iff c w).mp hw1).2.2 i (Fin.zero_le _)).trans_le hci
    have hw_gt : x < w := hxc.trans_lt ((mem_fiberSector_succ_zero_iff c w).mp hw1).1
    exact Set.disjoint_left.mp hd1 hw1 (hF.2.1.out hxF hyF ⟨hw_gt.le, hw_lt.le⟩)

private lemma fiber_euler_open_ordConnected [Nonempty M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] : ∀ (k : ℕ) {c : Fin k → M} (_ : StrictMono c) {F : Set M}
      (_ : IsOpenOrdConnectedNoEndpoints F)
      (_ : ∀ j : Fin (k + 1), fiberSector c j ⊆ F ∨ Disjoint (fiberSector c j) F),
      (∑ i : Fin k, @ite _ (c i ∈ F) (Classical.propDecidable _) (1 : ℤ) 0) -
        (∑ j : Fin (k + 1), @ite _ (fiberSector c j ⊆ F) (Classical.propDecidable _) (1 : ℤ) 0) =
        -1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro c _ F hF hadap
    obtain ⟨t₀, ht₀F⟩ := hF.1
    have hsub : fiberSector c 0 ⊆ F :=
      (hadap 0).resolve_right fun hd ↦ Set.disjoint_left.mp hd (by simp [fiberSector]) ht₀F
    rw [Fin.sum_univ_zero, Fin.sum_univ_one]; simp [hsub]
  | succ k ih =>
    intro c hc F hF hadap
    let j1 : Fin (k + 2) := (0 : Fin (k + 1)).succ
    let c' : Fin k → M := Fin.tail c
    have hc' : StrictMono c' := fun i₁ i₂ h ↦ hc (Fin.succ_lt_succ_iff.mpr h)
    have hadap_succ : ∀ r : Fin k, fiberSector c' r.succ ⊆ F ∨ Disjoint (fiberSector c' r.succ) F :=
      fun r ↦ fiberSector_succ_succ_eq hc r ▸ hadap r.succ.succ
    have hsec_tail : (∑ x : Fin k, if c' x ∈ F then (1 : ℤ) else 0) =
        ∑ x : Fin k, if c x.succ ∈ F then (1 : ℤ) else 0 := rfl
    rcases hadap 0 with hs0 | hd0 <;> rcases hadap j1 with hs1 | hd1
    · obtain ⟨u, hu0⟩ := (fiberSector_infinite hc 0).nonempty
      obtain ⟨v, hv1⟩ := (fiberSector_infinite hc j1).nonempty
      have hc0F : c 0 ∈ F := hF.2.1.out (hs0 hu0) (hs1 hv1)
        ⟨((fiberSector_zero_succ hc ▸ hu0 : u ∈ Set.Iio (c 0))).le,
          ((mem_fiberSector_succ_zero_iff c v).mp hv1).1.le⟩
      have hs0' : fiberSector c' 0 ⊆ F := by
        rw [fiberSector_tail_zero_eq hc]
        exact Set.union_subset (Set.union_subset hs0 (Set.singleton_subset_iff.mpr hc0F)) hs1
      have hih := ih hc' hF (fun j ↦ Fin.cases (Or.inl hs0') hadap_succ j)
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ, hsec_tail] at hih
      simp only [hc0F, ↓reduceIte, hs0, hs1, hs0', fiberSector_succ_succ_eq hc, j1, c'] at hih ⊢
      linarith
    · obtain ⟨u, hu0⟩ := (fiberSector_infinite hc 0).nonempty
      have hu_le : u ≤ c 0 := ((fiberSector_zero_succ hc ▸ hu0 : u ∈ Set.Iio (c 0))).le
      have hF_lt : ∀ y ∈ F, y < c 0 := fun y hyF ↦ by_contra fun hnot ↦
        not_exists_le_and_ge_of_disjoint_one hc hF hd1 ⟨u, hs0 hu0, hu_le⟩ ⟨y, hyF, not_lt.mp hnot⟩
      have hsec_zero : (∑ i : Fin (k + 1), if c i ∈ F then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hi : c i ∉ F := fun hci ↦ not_lt_of_ge (hc.monotone (Fin.zero_le i)) (hF_lt _ hci)
          simp [hi]
      have hsct_succ : ∀ j : Fin (k + 1), ¬ fiberSector c j.succ ⊆ F := fun j hsub ↦
        let ⟨t, ht⟩ := (fiberSector_infinite hc j.succ).nonempty
        not_lt_of_ge (ht.1 0 (Fin.succ_pos j)).le (hF_lt t (hsub ht))
      rw [hsec_zero, Fin.sum_univ_succ]; simp [hs0, hsct_succ]
    · have hF_gt : ∀ y ∈ F, c 0 < y := fun y hyF ↦ by_contra fun hnot ↦
        let ⟨u, huF, huy⟩ := (hF.2.2 y hyF).1
        Set.disjoint_left.mp hd0 ((fiberSector_zero_succ hc).symm ▸ huy.trans_le
          (not_lt.mp hnot)) huF
      have hc0_notF : c 0 ∉ F := fun h ↦ lt_irrefl _ (hF_gt _ h)
      let F' : Set M := F ∪ Set.Iic (c 0)
      have hgt_iff : ∀ {t : M}, c 0 < t → (t ∈ F' ↔ t ∈ F) := fun {t} hgt ↦
        ⟨fun h ↦ h.resolve_right (not_le_of_gt hgt), Or.inl⟩
      have hF' : IsOpenOrdConnectedNoEndpoints F' := by
        refine ⟨⟨c 0, Or.inr le_rfl⟩, ⟨fun x hx y hy z hz ↦ ?_⟩, fun t ht ↦ ?_⟩
        · rcases le_or_gt z (c 0) with hzc | hcz
          · exact Or.inr hzc
          · have hyF : y ∈ F := (hgt_iff (hcz.trans_le hz.2)).mp hy
            by_cases hz1 : z ∈ fiberSector c j1
            · exact Or.inl (hs1 hz1)
            · rw [mem_fiberSector_succ_zero_iff] at hz1
              have hnot : ¬ z ∈ fiberSector (Fin.tail c) 0 := fun h ↦ hz1 ⟨hcz, h⟩
              simp only [fiberSector, mem_ofPred_eq, Fin.tail, not_and_or, not_forall,
                not_lt] at hnot
              obtain ⟨i, _, hci⟩ := hnot.resolve_left fun ⟨i, hi, _⟩ ↦ Nat.not_lt_zero _ hi
              obtain ⟨w, hw1⟩ := (fiberSector_infinite hc j1).nonempty
              have hwz : w ≤ z :=
                (((mem_fiberSector_succ_zero_iff c w).mp hw1).2.2 i (Fin.zero_le _)).le.trans hci
              exact Or.inl (hF.2.1.out (hs1 hw1) hyF ⟨hwz, hz.2⟩)
        · rcases ht with htF | htc
          · obtain ⟨v, hvF, htv⟩ := (hF.2.2 t htF).2
            exact ⟨⟨c 0, Or.inr le_rfl, hF_gt t htF⟩, ⟨v, Or.inl hvF, htv⟩⟩
          · obtain ⟨u, hut⟩ := exists_lt t
            obtain ⟨v, hv1⟩ := (fiberSector_infinite hc j1).nonempty
            exact ⟨⟨u, Or.inr (hut.le.trans htc), hut⟩,
              ⟨v, Or.inl (hs1 hv1), htc.trans_lt ((mem_fiberSector_succ_zero_iff c v).mp hv1).1⟩⟩
      have hs0' : fiberSector c' 0 ⊆ F' := by
        rw [fiberSector_tail_zero_eq hc, fiberSector_zero_succ hc]
        exact Set.union_subset (Set.union_subset
          (Set.Iio_subset_Iic_self.trans Set.subset_union_right)
          (Set.singleton_subset_iff.mpr (Or.inr le_rfl))) (hs1.trans Set.subset_union_left)
      have hadap' : ∀ j : Fin (k + 1), fiberSector c' j ⊆ F' ∨ Disjoint (fiberSector c' j) F' :=
        fun j ↦ Fin.cases (Or.inl hs0') (fun r ↦ (hadap_succ r).elim
          (fun hs ↦ Or.inl (hs.trans Set.subset_union_left)) fun hd ↦ Or.inr <|
            Set.disjoint_left.mpr fun t ht htF' ↦ Set.disjoint_left.mp hd ht
              ((hgt_iff (c_zero_lt_of_mem_fiberSector_tail_succ hc ht)).mp htF')) j
      have hih := ih hc' hF' hadap'
      have hsec_eq : ∀ i : Fin k, (c' i ∈ F') ↔ (c i.succ ∈ F) :=
        fun i ↦ hgt_iff (hc (Fin.succ_pos i))
      have hsct_eq : ∀ r : Fin k, (fiberSector c' r.succ ⊆ F') ↔ (fiberSector c r.succ.succ ⊆ F) :=
        fun r ↦ by
          rw [fiberSector_succ_succ_eq hc r]
          exact ⟨fun h t ht ↦ (hgt_iff (c_zero_lt_of_mem_fiberSector_tail_succ hc ht)).mp (h ht),
            fun h ↦ h.trans Set.subset_union_left⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ] at hih
      simp only [hc0_notF, ↓reduceIte, not_sub_of_disjoint hc hd0, hs1, hs0', hsec_eq, hsct_eq,
        j1] at hih ⊢
      linarith
    · have hc0_notF : c 0 ∉ F := fun hc0F ↦
        not_exists_le_and_ge_of_disjoint_one hc hF hd1 ⟨c 0, hc0F, le_rfl⟩ ⟨c 0, hc0F, le_rfl⟩
      have hd0' : Disjoint (fiberSector c' 0) F := by
        rw [fiberSector_tail_zero_eq hc]
        exact (hd0.union_left (Set.disjoint_singleton_left.mpr hc0_notF)).union_left hd1
      have hih := ih hc' hF (fun j ↦ Fin.cases (Or.inr hd0') hadap_succ j)
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ, hsec_tail] at hih
      simp only [hc0_notF, ↓reduceIte, not_sub_of_disjoint hc hd0, not_sub_of_disjoint hc hd1,
        not_sub_of_disjoint hc' hd0', fiberSector_succ_succ_eq hc, j1, c'] at hih ⊢
      linarith

end FiberCombinatorics
section SubdivisionTheorems
private lemma fiber_eq_singleton_of_cons_false {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] {n : ℕ} {ι : Fin n → Bool}
    {C : Set (Fin (n + 1) → M)} (hC : L.IsTypedOMinimalCell (Fin.cons false ι) C)
    {x₀ : Fin n → M} (hx₀ : x₀ ∈ Fin.tail '' C) :
    ∃ a : M, {t : M | Fin.cons t x₀ ∈ C} = {a} := by
  generalize hκ : (Fin.cons false ι : Fin (n + 1) → Bool) = κ at hC
  cases hC with
  | @sectionCell _ _ _ f _ _ _ =>
    rcases hx₀ with ⟨y, hy, rfl⟩; exact ⟨f (Fin.tail y), by ext; simp [hy.1]⟩
  | sectorUniv _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorIio _ _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorIoi _ _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorIoo _ _ _ _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)

private lemma fiber_open_ordConnected_of_cons_true {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin (n + 1) → M)}
    (hC : L.IsTypedOMinimalCell (Fin.cons true ι) C)
    {x₀ : Fin n → M} (hx₀ : x₀ ∈ Fin.tail '' C) :
    IsOpenOrdConnectedNoEndpoints {t : M | Fin.cons t x₀ ∈ C} := by
  generalize hκ : (Fin.cons true ι : Fin (n + 1) → Bool) = κ at hC
  cases hC with
  | sectionCell _ _ _ => exact False.elim (by simpa using congr_fun hκ 0)
  | sectorUniv _ hne =>
    rcases hx₀ with ⟨y, hyB, rfl⟩
    exact ⟨let ⟨t₀⟩ := hne; ⟨t₀, hyB⟩, ⟨fun _ _ _ _ _ _ ↦ hyB⟩, fun t _ ↦
      ⟨let ⟨u, hu⟩ := exists_lt t; ⟨u, hyB, hu⟩, let ⟨v, hv⟩ := exists_gt t; ⟨v, hyB, hv⟩⟩⟩
  | sectorIio _ _ _ _ =>
    rcases hx₀ with ⟨y, hy, rfl⟩
    exact ⟨⟨y 0, hy.1, hy.2⟩,
      ⟨fun _ ha _ hb _ ht ↦ ⟨hy.1, ht.2.trans_lt hb.2⟩⟩, fun t ⟨_, ht⟩ ↦
      ⟨let ⟨u, hu⟩ := exists_lt t; ⟨u, ⟨hy.1, hu.trans ht⟩, hu⟩,
       let ⟨v, htv, hvg⟩ := exists_between ht; ⟨v, ⟨hy.1, hvg⟩, htv⟩⟩⟩
  | sectorIoi _ _ _ _ =>
    rcases hx₀ with ⟨y, hy, rfl⟩
    exact ⟨⟨y 0, hy.1, hy.2⟩,
      ⟨fun _ ha _ _ _ ht ↦ ⟨hy.1, ha.2.trans_le ht.1⟩⟩, fun t ⟨_, ht⟩ ↦
      ⟨let ⟨u, hfu, hut⟩ := exists_between ht; ⟨u, ⟨hy.1, hfu⟩, hut⟩,
       let ⟨v, hv⟩ := exists_gt t; ⟨v, ⟨hy.1, ht.trans hv⟩, hv⟩⟩⟩
  | sectorIoo _ _ _ _ _ hfib =>
    rcases hx₀ with ⟨y, hy, rfl⟩
    obtain ⟨t₀, ht₀⟩ := hfib (Fin.tail y) hy.1
    exact ⟨⟨t₀, hy.1, ht₀⟩,
      ⟨fun _ ha _ hb _ ht ↦ ⟨hy.1, ha.2.1.trans_le ht.1, ht.2.trans_lt hb.2.2⟩⟩,
      fun t ⟨_, hft, htg⟩ ↦
      ⟨let ⟨u, hfu, hut⟩ := exists_between hft; ⟨u, ⟨hy.1, hfu, hut.trans htg⟩, hut⟩,
       let ⟨v, htv, hvg⟩ := exists_between htg; ⟨v, ⟨hy.1, hft.trans htv, hvg⟩, htv⟩⟩⟩
variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [L.Structure M]
  [Nonempty M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
private lemma sum_stackCells_oMinimalCellEuler {n k : ℕ} {ιB : Fin n → Bool}
    {B : Set (Fin n → M)} (hB : L.IsTypedOMinimalCell ιB B) {θ : Fin k → (Fin n → M) → M}
    (hdef : ∀ i : Fin k, (Set.univ : Set M).DefinableFun L (θ i))
    (hcont : ∀ i : Fin k, ContinuousOn (θ i) B)
    (hmono : ∀ x ∈ B, StrictMono fun i : Fin k ↦ θ i x)
    {b : Bool} {ι : Fin n → Bool} {C : Set (Fin (n + 1) → M)}
    (hC : L.IsTypedOMinimalCell (Fin.cons b ι) C) (hBC : B ⊆ Fin.tail '' C)
    (hadap : ∀ E ∈ TauCeti.stackCells B (fun i (x : B) ↦ θ i x.1), E ⊆ C ∨ Disjoint E C)
    [DecidablePred fun E : Set (Fin (n + 1) → M) ↦ E ⊆ C] :
    ∑ E ∈ (TauCeti.finite_stackCells B (fun i (x : B) ↦ θ i x.1)).toFinset.filter (· ⊆ C),
      L.oMinimalCellEuler E = (if b then -1 else 1) * L.oMinimalCellEuler B := by
  classical
  let θB : Fin k → B → M := fun i x ↦ θ i x.1
  let sec : Fin k → Set (Fin (n + 1) → M) := fun i ↦ TauCeti.cylinder B '' TauCeti.sectionSet θB i
  let sct : Fin (k + 1) → Set (Fin (n + 1) → M) :=
    fun j ↦ TauCeti.cylinder B '' TauCeti.sectorSet θB j
  have hsec_cell : ∀ i, L.IsTypedOMinimalCell (Fin.cons false ιB) (sec i) :=
    fun i ↦ isTypedOMinimalCell_stack_section hB i (hdef i) (hcont i)
  have hsct_cell : ∀ j, L.IsTypedOMinimalCell (Fin.cons true ιB) (sct j) :=
    fun j ↦ isTypedOMinimalCell_stack_sector hB hdef hcont hmono j
  have hsec_inj : Function.Injective sec := fun i₁ i₂ heq ↦ by_contra fun hne ↦ by
    obtain ⟨y, hy⟩ := (hsec_cell i₁).nonempty
    have hy₂ : y ∈ sec i₂ := heq ▸ hy
    exact ((Set.disjoint_image_iff TauCeti.cylinder_injective).mpr
      (TauCeti.pairwise_disjoint_sectionSet (fun x ↦ (hmono x.1 x.2).injective) hne)).le_bot
      ⟨hy, hy₂⟩
  have hsct_inj : Function.Injective sct := fun j₁ j₂ heq ↦ by_contra fun hne ↦ by
    obtain ⟨y, hy⟩ := (hsct_cell j₁).nonempty
    have hy₂ : y ∈ sct j₂ := heq ▸ hy
    exact ((Set.disjoint_image_iff TauCeti.cylinder_injective).mpr
      (TauCeti.pairwise_disjoint_sectorSet θB hne)).le_bot ⟨hy, hy₂⟩
  have hdisj_img : Disjoint (Finset.univ.image sec) (Finset.univ.image sct) :=
    Finset.disjoint_left.mpr fun E hE₁ hE₂ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE₁
      obtain ⟨j, _, hEj⟩ := Finset.mem_image.mp hE₂
      obtain ⟨y, hy⟩ := (hsec_cell i).nonempty
      have hy₂ : y ∈ sct j := hEj.symm ▸ hy
      exact ((Set.disjoint_image_iff TauCeti.cylinder_injective).mpr
        (TauCeti.disjoint_sectionSet_sectorSet θB i j)).le_bot ⟨hy, hy₂⟩
  have hfin_eq : (TauCeti.finite_stackCells B θB).toFinset =
      Finset.univ.image sec ∪ Finset.univ.image sct := by
    ext E; simp [TauCeti.mem_stackCells, sec, sct]
  have hsec_euler : ∀ i, L.oMinimalCellEuler (sec i) = L.oMinimalCellEuler B := fun i ↦ by
    rw [(hsec_cell i).oMinimalCellEuler_eq, hB.oMinimalCellEuler_eq, cellTypeEuler_cons]; simp
  have hsct_euler : ∀ j, L.oMinimalCellEuler (sct j) = -L.oMinimalCellEuler B := fun j ↦ by
    rw [(hsct_cell j).oMinimalCellEuler_eq, hB.oMinimalCellEuler_eq, cellTypeEuler_cons]; simp
  rw [Finset.sum_filter, hfin_eq, Finset.sum_union hdisj_img,
    Finset.sum_image (fun _ _ _ _ h ↦ hsec_inj h), Finset.sum_image (fun _ _ _ _ h ↦ hsct_inj h)]
  have hfactor :
      (∑ i : Fin k, if sec i ⊆ C then L.oMinimalCellEuler (sec i) else 0) +
        (∑ j : Fin (k + 1), if sct j ⊆ C then L.oMinimalCellEuler (sct j) else 0) =
      ((∑ i : Fin k, if sec i ⊆ C then (1 : ℤ) else 0) -
        (∑ j : Fin (k + 1), if sct j ⊆ C then (1 : ℤ) else 0)) * L.oMinimalCellEuler B := by
    simp only [hsec_euler, hsct_euler, Finset.sum_mul, ite_mul, one_mul, zero_mul, sub_mul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
  rw [hfactor]
  obtain ⟨x₀, hx₀B⟩ := hB.nonempty
  let c : Fin k → M := fun i ↦ θ i x₀
  have hc : StrictMono c := hmono x₀ hx₀B
  let FC : Set M := {t : M | Fin.cons t x₀ ∈ C}
  have hsec_iff : ∀ i, sec i ⊆ C ↔ c i ∈ FC := fun i ↦
    let hmem : Fin.cons (c i) x₀ ∈ sec i :=
      TauCeti.mem_image_cylinder.mpr ⟨hx₀B, TauCeti.mem_sectionSet.mpr rfl⟩
    ⟨fun hsub ↦ hsub hmem, fun hFC ↦
      (hadap (sec i) (TauCeti.image_cylinder_sectionSet_mem_stackCells i)).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hmem hFC⟩
  have hsct_mem : ∀ j t, t ∈ fiberSector c j ↔ Fin.cons t x₀ ∈ sct j :=
    fun j t ↦ ⟨fun ht ↦ TauCeti.mem_image_cylinder.mpr ⟨hx₀B, TauCeti.mem_sectorSet.mpr ht⟩,
      fun ht ↦ TauCeti.mem_sectorSet.mp (TauCeti.mem_image_cylinder.mp ht).2⟩
  have hsct_iff : ∀ j, sct j ⊆ C ↔ fiberSector c j ⊆ FC := fun j ↦
    ⟨fun hsub t ht ↦ hsub ((hsct_mem j t).mp ht), fun hsub ↦
      let ⟨t₀, ht₀⟩ := (fiberSector_infinite hc j).nonempty
      (hadap (sct j) (TauCeti.image_cylinder_sectorSet_mem_stackCells j)).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd ((hsct_mem j t₀).mp ht₀) (hsub ht₀)⟩
  have hsct_adap : ∀ j, fiberSector c j ⊆ FC ∨ Disjoint (fiberSector c j) FC := fun j ↦
    (hadap (sct j) (TauCeti.image_cylinder_sectorSet_mem_stackCells j)).elim
      (fun hsub ↦ Or.inl ((hsct_iff j).mp hsub)) fun hd ↦
      Or.inr (Set.disjoint_left.mpr fun t ht hFC ↦ Set.disjoint_left.mp hd
        ((hsct_mem j t).mp ht) hFC)
  simp only [hsec_iff, hsct_iff]
  cases b with
  | false =>
    obtain ⟨a, ha⟩ := fiber_eq_singleton_of_cons_false hC (hBC hx₀B)
    have hdiff : (∑ i : Fin k, if c i ∈ FC then (1 : ℤ) else 0) -
        (∑ j : Fin (k + 1), if fiberSector c j ⊆ FC then (1 : ℤ) else 0) = 1 := by
      have hadap_a : ∀ j, fiberSector c j ⊆ {a} ∨ Disjoint (fiberSector c j) {a} := ha ▸ hsct_adap
      simp only [FC, ha, mem_singleton_iff]
      exact fiber_euler_singleton hc a hadap_a
    rw [hdiff]; simp
  | true =>
    rw [fiber_euler_open_ordConnected k hc (fiber_open_ordConnected_of_cons_true hC (hBC hx₀B))
      hsct_adap]; simp

/-- **Single-cell subdivision identity.** For every cylindrical o-minimal cell decomposition `𝒟`
of `M^n` adapted to an `L`-definable cell `C ⊆ M^n`, the decomposition Euler characteristic
`L.decompEulerChar 𝒟 C` equals the intrinsic cell Euler weight `L.oMinimalCellEuler C`. -/
theorem IsOMinimalCellDecomp.decompEulerChar_cell {n : ℕ} {𝒟 : Set (Set (Fin n → M))}
    (h𝒟 : L.IsOMinimalCellDecomp n 𝒟) {C : Set (Fin n → M)} (hC : L.IsOMinimalCell n C)
    (hadap : IsAdaptedCellDecomp 𝒟 C) :
    L.decompEulerChar 𝒟 C = L.oMinimalCellEuler C := by
  classical
  induction h𝒟 with
  | zero =>
    rcases isOMinimalCell_zero_iff.mp hC with rfl
    have heq : {E ∈ ({Set.univ} : Set (Set (Fin 0 → M))) | E ⊆ Set.univ} = {Set.univ} := by simp
    rw [decompEulerChar_def, heq, finsum_mem_singleton]
  | @succ m ℬ k θ hℬ hdef hcont hmono ih =>
    obtain ⟨κ, hCκ⟩ := hC
    let b : Bool := κ 0
    let ι : Fin m → Bool := Fin.tail κ
    have hC_typed : L.IsTypedOMinimalCell (Fin.cons b ι) C := by
      simpa only [b, ι, Fin.cons_self_tail] using hCκ
    let BC : Set (Fin m → M) := Fin.tail '' C
    have hBC_typed : L.IsTypedOMinimalCell ι BC := hCκ.image_tail
    let S_stack : Set (Fin m → M) → Set (Set (Fin (m + 1) → M)) :=
      fun B ↦ TauCeti.stackCells B (fun i (x : B) ↦ θ B i x.1)
    have htail_eq : ∀ {B}, B ∈ ℬ → ∀ {E}, E ∈ S_stack B → Fin.tail '' E = B := fun {B} hB {_} hEB ↦
      TauCeti.image_tail_of_mem_stackCells (fun x ↦ hmono B hB x.1 x.2) hEB
    have hadap_base : IsAdaptedCellDecomp ℬ BC := fun B hB ↦ by
      by_cases hd : Disjoint B BC
      · exact Or.inr hd
      · obtain ⟨x₀, hx₀B, y₀, hy₀C, rfl⟩ := Set.not_disjoint_iff.mp hd
        have hy₀_cov : y₀ ∈ ⋃₀ S_stack B := by
          rw [TauCeti.sUnion_stackCells fun x ↦ (hmono B hB x.1 x.2).monotone]; exact hx₀B
        obtain ⟨E, hEB, hy₀E⟩ := hy₀_cov
        exact Or.inl (htail_eq hB hEB ▸ Set.image_mono
          ((hadap E (Set.mem_iUnion₂.mpr ⟨B, hB, hEB⟩)).resolve_right
            fun hdE ↦ Set.disjoint_left.mp hdE hy₀E hy₀C))
    have hfin_𝒟 : (IsOMinimalCellDecomp.succ k θ hℬ hdef hcont hmono).finite.toFinset.filter
        (· ⊆ C) = (hℬ.finite.toFinset.filter (· ⊆ BC)).biUnion
          fun B ↦ (TauCeti.finite_stackCells B (fun i (x : B) ↦ θ B i x.1)).toFinset.filter
            (· ⊆ C) := by
      ext E; simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_biUnion, mem_iUnion₂]
      exact ⟨fun ⟨⟨B, hB, hEB⟩, hEC⟩ ↦ ⟨B, ⟨hB, htail_eq hB hEB ▸ Set.image_mono hEC⟩, hEB, hEC⟩,
        fun ⟨B, ⟨hB, _⟩, hEB, hEC⟩ ↦ ⟨⟨B, hB, hEB⟩, hEC⟩⟩
    have hdisj_biUnion :
        ((hℬ.finite.toFinset.filter (· ⊆ BC)) : Set (Set (Fin m → M))).PairwiseDisjoint
          fun B ↦ (TauCeti.finite_stackCells B (fun i (x : B) ↦ θ B i x.1)).toFinset.filter
            (· ⊆ C) := fun B₁ hB₁ B₂ hB₂ hne ↦ Finset.disjoint_left.mpr fun E hE₁ hE₂ ↦
      hne <| (htail_eq (hℬ.finite.mem_toFinset.mp (Finset.mem_filter.mp hB₁).1)
        ((TauCeti.finite_stackCells B₁ _).mem_toFinset.mp (Finset.mem_filter.mp hE₁).1)).symm.trans
        (htail_eq (hℬ.finite.mem_toFinset.mp (Finset.mem_filter.mp hB₂).1)
          ((TauCeti.finite_stackCells B₂ _).mem_toFinset.mp (Finset.mem_filter.mp hE₂).1))
    rw [decompEulerChar_eq_sum_filter (IsOMinimalCellDecomp.succ k θ hℬ hdef hcont hmono).finite C,
      hfin_𝒟, Finset.sum_biUnion hdisj_biUnion]
    have hinner : ∀ B ∈ hℬ.finite.toFinset.filter (· ⊆ BC),
        (∑ E ∈ (TauCeti.finite_stackCells B (fun i (x : B) ↦ θ B i x.1)).toFinset.filter (· ⊆ C),
          L.oMinimalCellEuler E) = (if b then -1 else 1) * L.oMinimalCellEuler B := fun B hBf ↦ by
      have hB : B ∈ ℬ := hℬ.finite.mem_toFinset.mp (Finset.mem_filter.mp hBf).1
      obtain ⟨ιB, hB_typed⟩ := hℬ.isOMinimalCell hB
      exact sum_stackCells_oMinimalCellEuler hB_typed (hdef B hB) (hcont B hB) (hmono B hB)
        hC_typed (Finset.mem_filter.mp hBf).2 fun E hEB ↦ hadap E (Set.mem_iUnion₂.mpr ⟨B, hB, hEB⟩)
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      ← decompEulerChar_eq_sum_filter hℬ.finite BC, ih ⟨ι, hBC_typed⟩ hadap_base,
      hBC_typed.oMinimalCellEuler_eq, hC_typed.oMinimalCellEuler_eq, cellTypeEuler_cons]
    cases b <;> simp

/-- Filtered finite-sum form of the single-cell subdivision identity for cylindrical o-minimal cell
decompositions. -/
theorem IsOMinimalCellDecomp.sum_oMinimalCellEuler_filter_subset_cell
    {n : ℕ} {𝒟 : Set (Set (Fin n → M))} (h𝒟 : L.IsOMinimalCellDecomp n 𝒟)
    {C : Set (Fin n → M)} (hC : L.IsOMinimalCell n C) (hadap : IsAdaptedCellDecomp 𝒟 C)
    [DecidablePred fun E : Set (Fin n → M) ↦ E ⊆ C] :
    ∑ E ∈ h𝒟.finite.toFinset.filter (fun E ↦ E ⊆ C), L.oMinimalCellEuler E =
      L.oMinimalCellEuler C := by
  rw [← decompEulerChar_eq_sum_filter h𝒟.finite C, h𝒟.decompEulerChar_cell hC hadap]

/-- The Euler characteristic of `Set.univ ⊆ M^n` with respect to every cylindrical o-minimal cell
decomposition `𝒟` of `M^n` equals `(-1) ^ n`. -/
@[simp, grind =]
theorem IsOMinimalCellDecomp.decompEulerChar_univ {n : ℕ} {𝒟 : Set (Set (Fin n → M))}
    (h𝒟 : L.IsOMinimalCellDecomp n 𝒟) : L.decompEulerChar 𝒟 Set.univ = (-1 : ℤ) ^ n := by
  have huniv : L.IsTypedOMinimalCell (fun _ : Fin n ↦ true) (Set.univ : Set (Fin n → M)) :=
    isTypedOMinimalCell_univ_true n
  rw [h𝒟.decompEulerChar_cell ⟨_, huniv⟩ (.univ 𝒟), huniv.oMinimalCellEuler_eq, cellTypeEuler_true]

/-- Total Euler-weight sum over all cells of any cylindrical o-minimal cell decomposition `𝒟` of
`M^n`. -/
theorem IsOMinimalCellDecomp.sum_oMinimalCellEuler_eq {n : ℕ} {𝒟 : Set (Set (Fin n → M))}
    (h𝒟 : L.IsOMinimalCellDecomp n 𝒟) :
    ∑ E ∈ h𝒟.finite.toFinset, L.oMinimalCellEuler E = (-1 : ℤ) ^ n := by
  classical
  have h := h𝒟.decompEulerChar_univ
  rwa [decompEulerChar_eq_sum_filter h𝒟.finite Set.univ,
    Finset.filter_true_of_mem fun _ _ ↦ Set.subset_univ _] at h

/-- If a cylindrical o-minimal cell decomposition `𝒟` is adapted to every cell of `𝒟₁`, then
`L.decompEulerChar 𝒟 S = L.decompEulerChar 𝒟₁ S` for every `S ⊆ M^n` to which `𝒟₁` is adapted. -/
theorem IsOMinimalCellDecomp.decompEulerChar_eq_of_refinement {n : ℕ}
    {𝒟₁ 𝒟 : Set (Set (Fin n → M))} (h𝒟₁ : L.IsOMinimalCellDecomp n 𝒟₁)
    (h𝒟 : L.IsOMinimalCellDecomp n 𝒟) {S : Set (Fin n → M)} (hS₁ : IsAdaptedCellDecomp 𝒟₁ S)
    (href : ∀ E₁ ∈ 𝒟₁, IsAdaptedCellDecomp 𝒟 E₁) :
    L.decompEulerChar 𝒟 S = L.decompEulerChar 𝒟₁ S := by
  classical
  have hbiUnion : h𝒟.finite.toFinset.filter (· ⊆ S) =
      (h𝒟₁.finite.toFinset.filter (· ⊆ S)).biUnion
        fun E₁ ↦ h𝒟.finite.toFinset.filter (· ⊆ E₁) := by
    ext E; simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_biUnion]
    refine ⟨fun ⟨hE, hES⟩ ↦ ?_, fun ⟨E₁, ⟨_, hE₁S⟩, hE, hEE₁⟩ ↦ ⟨hE, hEE₁.trans hE₁S⟩⟩
    obtain ⟨x, hxE⟩ := h𝒟.nonempty_of_mem hE
    obtain ⟨E₁, hE₁, hxE₁⟩ := Set.mem_sUnion.mp (h𝒟₁.sUnion_eq_univ ▸ Set.mem_univ x)
    exact ⟨E₁, ⟨hE₁, (hS₁ E₁ hE₁).resolve_right fun hd ↦ Set.disjoint_left.mp hd hxE₁ (hES hxE)⟩,
      hE, (href E₁ hE₁ E hE).resolve_right fun hd ↦ Set.disjoint_left.mp hd hxE hxE₁⟩
  have hdisj : ((h𝒟₁.finite.toFinset.filter (· ⊆ S)) : Set (Set (Fin n → M))).PairwiseDisjoint
      fun E₁ ↦ h𝒟.finite.toFinset.filter (· ⊆ E₁) :=
    fun E₁ hE₁ E₂ hE₂ hne ↦ Finset.disjoint_left.mpr fun E hEE₁ hEE₂ ↦
      let ⟨x, hxE⟩ := h𝒟.nonempty_of_mem (h𝒟.finite.mem_toFinset.mp (Finset.mem_filter.mp hEE₁).1)
      (h𝒟₁.pairwiseDisjoint (h𝒟₁.finite.mem_toFinset.mp (Finset.mem_filter.mp hE₁).1)
        (h𝒟₁.finite.mem_toFinset.mp (Finset.mem_filter.mp hE₂).1) hne).le_bot
        ⟨(Finset.mem_filter.mp hEE₁).2 hxE, (Finset.mem_filter.mp hEE₂).2 hxE⟩
  rw [decompEulerChar_eq_sum_filter h𝒟.finite S, hbiUnion, Finset.sum_biUnion hdisj,
    decompEulerChar_eq_sum_filter h𝒟₁.finite S]
  exact Finset.sum_congr rfl fun E₁ hE₁filt ↦
    let hE₁ := h𝒟₁.finite.mem_toFinset.mp (Finset.mem_filter.mp hE₁filt).1
    h𝒟.sum_oMinimalCellEuler_filter_subset_cell (h𝒟₁.isOMinimalCell hE₁) (href E₁ hE₁)

/-- **Refinement invariance of Euler characteristic.** Whenever two cylindrical o-minimal cell
decompositions `𝒟₁, 𝒟₂` of `M^n` are adapted to `S ⊆ M^n` and admit a common cylindrical o-minimal
cell decomposition `𝒟` adapted to every cell of `𝒟₁` and `𝒟₂`, their Euler characteristics agree. -/
theorem decompEulerChar_eq_of_common_adapted {n : ℕ} {𝒟₁ 𝒟₂ 𝒟 : Set (Set (Fin n → M))}
    (h𝒟₁ : L.IsOMinimalCellDecomp n 𝒟₁) (h𝒟₂ : L.IsOMinimalCellDecomp n 𝒟₂)
    (h𝒟 : L.IsOMinimalCellDecomp n 𝒟) {S : Set (Fin n → M)}
    (hS₁ : IsAdaptedCellDecomp 𝒟₁ S) (hS₂ : IsAdaptedCellDecomp 𝒟₂ S)
    (href₁ : ∀ E₁ ∈ 𝒟₁, IsAdaptedCellDecomp 𝒟 E₁) (href₂ : ∀ E₂ ∈ 𝒟₂, IsAdaptedCellDecomp 𝒟 E₂) :
    L.decompEulerChar 𝒟₁ S = L.decompEulerChar 𝒟₂ S :=
  (h𝒟₁.decompEulerChar_eq_of_refinement h𝒟 hS₁ href₁).symm.trans
    (h𝒟₂.decompEulerChar_eq_of_refinement h𝒟 hS₂ href₂)

/-- **Unconditional 1D Euler-characteristic invariance.** In a nonempty densely ordered o-minimal
structure without endpoints equipped with its order topology, any two cylindrical o-minimal cell
decompositions of `M^1` adapted to `S ⊆ M^1` assign the same Euler characteristic to `S`. -/
theorem decompEulerChar_eq_one_dim [OrderTopology M] [L.IsOrdered] [L.OrderedStructure M]
    [L.IsOMinimal M] {𝒟₁ 𝒟₂ : Set (Set (Fin 1 → M))}
    (h𝒟₁ : L.IsOMinimalCellDecomp 1 𝒟₁) (h𝒟₂ : L.IsOMinimalCellDecomp 1 𝒟₂)
    {S : Set (Fin 1 → M)} (hS₁ : IsAdaptedCellDecomp 𝒟₁ S) (hS₂ : IsAdaptedCellDecomp 𝒟₂ S) :
    L.decompEulerChar 𝒟₁ S = L.decompEulerChar 𝒟₂ S := by
  obtain ⟨𝒟, h𝒟, hadap⟩ := exists_isOMinimalCellDecomp_one_adapted (L := L) (𝒟₁ ∪ 𝒟₂)
    (h𝒟₁.finite.union h𝒟₂.finite) fun E hE ↦
      hE.elim (fun h₁ ↦ (h𝒟₁.isOMinimalCell h₁).definable)
        fun h₂ ↦ (h𝒟₂.isOMinimalCell h₂).definable
  exact decompEulerChar_eq_of_common_adapted h𝒟₁ h𝒟₂ h𝒟 hS₁ hS₂
    (fun E₁ hE₁ ↦ hadap E₁ (Or.inl hE₁)) (fun E₂ hE₂ ↦ hadap E₂ (Or.inr hE₂))

end SubdivisionTheorems
end SubdivisionAndRefinement
section LanguageWitnesses
/-- Active nontrivial witness on `(ℚ, ≤)` for `FirstOrder.Language.decompEulerChar_eq_one_dim`,
exhibiting two distinct 1D cylindrical cell decompositions adapted to `Set.univ` with equal Euler
characteristic `-1`. -/
theorem exists_nontrivial_decompEulerChar_eq_one_dim :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : TopologicalSpace M)
      (_ : OrderTopology M) (_ : L.Structure M) (_ : L.IsOrdered) (_ : L.OrderedStructure M)
      (_ : L.IsOMinimal M) (𝒟₁ 𝒟₂ : Set (Set (Fin 1 → M))) (S : Set (Fin 1 → M)),
      Nontrivial M ∧ Nonempty M ∧ DenselyOrdered M ∧ NoMinOrder M ∧ NoMaxOrder M ∧
        𝒟₁ ≠ 𝒟₂ ∧ L.IsOMinimalCellDecomp 1 𝒟₁ ∧ L.IsOMinimalCellDecomp 1 𝒟₂ ∧
        IsAdaptedCellDecomp 𝒟₁ S ∧ IsAdaptedCellDecomp 𝒟₂ S ∧
        L.decompEulerChar 𝒟₁ S = -1 ∧ L.decompEulerChar 𝒟₂ S = -1 := by
  let := orderStructure ℚ
  let U0 : Set (Fin 0 → ℚ) := Set.univ
  let 𝒟₁ : Set (Set (Fin 1 → ℚ)) :=
    ⋃ B ∈ ({U0} : Set (Set (Fin 0 → ℚ))), TauCeti.stackCells B fun (i : Fin 0) _ ↦ Fin.elim0 i
  let 𝒟₂ : Set (Set (Fin 1 → ℚ)) :=
    ⋃ B ∈ ({U0} : Set (Set (Fin 0 → ℚ))), TauCeti.stackCells B fun (_ : Fin 1) _ ↦ (0 : ℚ)
  have h𝒟₁ : Language.order.IsOMinimalCellDecomp 1 𝒟₁ :=
    .succ (fun _ ↦ 0) (fun _ i _ ↦ Fin.elim0 i) .zero (fun _ _ i ↦ Fin.elim0 i)
      (fun _ _ i ↦ Fin.elim0 i) (fun _ _ _ _ i ↦ Fin.elim0 i)
  have h𝒟₂ : Language.order.IsOMinimalCellDecomp 1 𝒟₂ :=
    .succ (fun _ ↦ 1) (fun _ _ _ ↦ (0 : ℚ)) .zero
      (fun _ _ _ ↦ Language.order.definableFun_const _ (Set.mem_univ (0 : ℚ)))
      (fun _ _ _ ↦ continuous_const.continuousOn) (fun _ _ _ _ ↦ Subsingleton.strictMono _)
  have hne : 𝒟₁ ≠ 𝒟₂ := fun heq ↦ by
    have huniv_eq : TauCeti.cylinder U0 '' TauCeti.sectorSet (fun (i : Fin 0) (_ : U0) ↦
        Fin.elim0 i) 0 = Set.univ := by
      rw [TauCeti.sectorSet_fin_zero, Set.image_univ, TauCeti.range_cylinder]; simp [U0]
    have huniv₁ : (Set.univ : Set (Fin 1 → ℚ)) ∈ 𝒟₁ :=
      Set.mem_iUnion₂.mpr ⟨U0, Set.mem_singleton _,
        huniv_eq ▸ TauCeti.image_cylinder_sectorSet_mem_stackCells 0⟩
    let E₀ : Set (Fin 1 → ℚ) :=
      TauCeti.cylinder U0 '' TauCeti.sectionSet (fun (_ : Fin 1) (_ : U0) ↦ (0 : ℚ)) 0
    have hE₀ : E₀ ∈ 𝒟₂ :=
      Set.mem_iUnion₂.mpr ⟨U0, Set.mem_singleton _,
        TauCeti.image_cylinder_sectionSet_mem_stackCells 0⟩
    have hE₀_ne : E₀ ≠ Set.univ := fun hEq ↦ by
      obtain ⟨_, h01⟩ := TauCeti.mem_image_cylinder.mp (hEq ▸ Set.mem_univ (![(1 : ℚ)] : Fin 1 → ℚ))
      rw [TauCeti.mem_sectionSet] at h01; norm_num at h01
    obtain ⟨y, hy⟩ := h𝒟₂.nonempty_of_mem hE₀
    exact (h𝒟₂.pairwiseDisjoint hE₀ (heq ▸ huniv₁) hE₀_ne).le_bot ⟨hy, Set.mem_univ y⟩
  exact ⟨Language.order, ℚ, inferInstance, inferInstance, inferInstance, orderStructure ℚ,
    inferInstance, inferInstance, isOMinimal_rat_order, 𝒟₁, 𝒟₂, Set.univ, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hne, h𝒟₁, h𝒟₂, .univ 𝒟₁, .univ 𝒟₂,
    by simpa using h𝒟₁.decompEulerChar_univ,
    (decompEulerChar_eq_one_dim (M := ℚ) h𝒟₁ h𝒟₂ (.univ 𝒟₁) (.univ 𝒟₂)).symm.trans
      (by simpa using h𝒟₁.decompEulerChar_univ)⟩

end LanguageWitnesses
end FirstOrder.Language

namespace TauCeti

open FirstOrder FirstOrder.Language MvPolynomial Set Topology

section CADBridge
private lemma definableFun_extend_section {m k : ℕ} {C : Set (Fin m → ℝ)} (hC : IsSemialgebraic C)
    {θ : Fin k → C → ℝ} (hθ : IsSemialgebraicStack C θ) (i : Fin k) :
    let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
    (Set.univ : Set ℝ).DefinableFun (Language.ring.sum Language.order)
      (fun x : Fin m → ℝ ↦ @dite _ (x ∈ C) (Classical.propDecidable _) (fun hx ↦ θ i ⟨x, hx⟩)
        fun _ ↦ 0) := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  let f : (Fin m → ℝ) → ℝ := fun x ↦ if hx : x ∈ C then θ i ⟨x, hx⟩ else 0
  let e : Fin (m + 1) → Option (Fin m) := Fin.cases none some
  have hgraph_eq : f.tupleGraph =
      ((fun w : Option (Fin m) → ℝ ↦ w ∘ e) ⁻¹' (cylinder C '' sectionSet θ i)) ∪
        (((fun w : Option (Fin m) → ℝ ↦ w ∘ some) ⁻¹' Cᶜ) ∩
          {w : Option (Fin m) → ℝ | eval w (X none) = 0}) := by
    ext w
    have htail : Fin.tail (w ∘ e) = w ∘ some := rfl
    have hzero : (w ∘ e) 0 = w none := rfl
    simp only [Function.tupleGraph, mem_ofPred_eq, mem_union, mem_preimage, mem_image_cylinder,
      mem_sectionSet, htail, hzero, mem_inter_iff, mem_compl_iff, eval_X, f]
    by_cases hw : w ∘ some ∈ C <;> simp [hw, eq_comm]
  change (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order) f.tupleGraph
  rw [hgraph_eq]
  exact (((hθ.isSemialgebraic_sectionSet i).preimage_comp e).union
    ((hC.compl.preimage_comp some).inter (isSemialgebraic_eval_eq_zero (X none)))).definable

/-- Every cylindrical algebraic decomposition `𝒞` of `ℝ^n` is a cylindrical o-minimal cell
decomposition of `ℝ^n` in `Language.ring.sum Language.order`. -/
theorem IsCAD.isOMinimalCellDecomp {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsCAD n 𝒞) :
    let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
    (Language.ring.sum Language.order).IsOMinimalCellDecomp n 𝒞 := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  induction h𝒞 with
  | zero => exact .zero
  | @succ m 𝒟 k θ h𝒟 hθ ih =>
    let θ_ext : ∀ B : Set (Fin m → ℝ), Fin (k B) → (Fin m → ℝ) → ℝ :=
      fun B i x ↦ if hx : x ∈ B then θ B i ⟨x, hx⟩ else 0
    have hrestrict : ∀ B : Set (Fin m → ℝ), (fun i (x : B) ↦ θ_ext B i x.1) = θ B :=
      fun B ↦ by ext i x; simp [θ_ext, x.2]
    have hdecomp : (Language.ring.sum Language.order).IsOMinimalCellDecomp (m + 1)
        (⋃ B ∈ 𝒟, stackCells B (fun i (x : B) ↦ θ_ext B i x.1)) :=
      .succ k θ_ext ih
        (fun B hB i ↦ definableFun_extend_section (h𝒟.isSemialgebraic hB) (hθ B hB) i)
        (fun B hB i ↦ by
          rw [continuousOn_iff_continuous_domRestrict]
          have hreq : B.domRestrict (θ_ext B i) = θ B i := by ext x; simp [Set.domRestrict, θ_ext]
          exact hreq ▸ (hθ B hB).continuous i)
        (fun B hB x hx ↦ by
          have hxeq : (fun i : Fin (k B) ↦ θ_ext B i x) = fun i ↦ θ B i ⟨x, hx⟩ := by
            ext i; simp [θ_ext, hx]
          exact hxeq ▸ (hθ B hB).strictMono ⟨x, hx⟩)
    have hiUnion_eq : (⋃ B ∈ 𝒟, stackCells B (fun i (x : B) ↦ θ_ext B i x.1)) =
        ⋃ B ∈ 𝒟, stackCells B (θ B) := by simp only [hrestrict]
    exact hiUnion_eq ▸ hdecomp

/-- For every cell `C` of a cylindrical algebraic decomposition `𝒞` of `ℝ^n`, its semialgebraic
dimension coincides with its intrinsic o-minimal cell dimension. -/
theorem IsCAD.semialgebraicDim_eq_oMinimalCellDim {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))}
    (h𝒞 : IsCAD n 𝒞) {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒞) :
    semialgebraicDim C =
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      ((Language.ring.sum Language.order).oMinimalCellDim C : WithBot ℕ∞) := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  obtain ⟨ι, hC_typed⟩ := h𝒞.isOMinimalCellDecomp.isOMinimalCell hC
  obtain ⟨_, hopen, e, _, _, _, _, _⟩ := hC_typed.exists_openCell_homeomorph
  dsimp only
  rw [hC_typed.oMinimalCellDim_eq]
  exact semialgebraicDim_eq_of_isOpenEmbedding hC_typed.nonempty
    (hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

/-- Every finite `Finset` of semialgebraic subsets of `ℝ^n` admits a cylindrical algebraic
decomposition `𝒞` of `ℝ^n` simultaneously adapted to all of its members. -/
theorem exists_isCAD_adapted_finset {n : ℕ} (𝒮 : Finset (Set (Fin n → ℝ)))
    (hsemi : ∀ S ∈ 𝒮, IsSemialgebraic S) :
    ∃ 𝒞 : Set (Set (Fin n → ℝ)), IsCAD n 𝒞 ∧ ∀ S ∈ 𝒮, IsAdaptedCellDecomp 𝒞 S := by
  classical
  choose m p Φ hp using fun S : 𝒮 ↦ (hsemi S.1 S.2).exists_eq_setOf_sign_eval
  let F : Finset (MvPolynomial (Fin n) ℝ) :=
    Finset.univ.biUnion fun S : 𝒮 ↦ Finset.univ.image (p S)
  obtain ⟨𝒞, h𝒞, hsign⟩ := exists_isCAD_signInvariant F
  refine ⟨𝒞, h𝒞, fun S hS E hE ↦ ?_⟩
  have hSeq : S = {x | Φ ⟨S, hS⟩ fun i ↦ SignType.sign (eval x (p ⟨S, hS⟩ i))} := hp ⟨S, hS⟩
  rw [hSeq]
  exact subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p ⟨S, hS⟩ i))
    (fun i ↦ hsign (p ⟨S, hS⟩ i) (Finset.mem_biUnion.mpr ⟨⟨S, hS⟩, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) E hE) (Φ ⟨S, hS⟩)

private lemma exists_isCAD_adapted_finite {n : ℕ} {𝒮 : Set (Set (Fin n → ℝ))} (hfin : 𝒮.Finite)
    (hsemi : ∀ S ∈ 𝒮, IsSemialgebraic S) :
    ∃ 𝒞 : Set (Set (Fin n → ℝ)), IsCAD n 𝒞 ∧ ∀ S ∈ 𝒮, IsAdaptedCellDecomp 𝒞 S := by
  obtain ⟨𝒞, h𝒞, hadap⟩ := exists_isCAD_adapted_finset hfin.toFinset
    fun S hS ↦ hsemi S (hfin.mem_toFinset.mp hS)
  exact ⟨𝒞, h𝒞, fun S hS ↦ hadap S (hfin.mem_toFinset.mpr hS)⟩

/-- Any two cylindrical algebraic decompositions `𝒞₁, 𝒞₂` of `ℝ^n` admit a common refining
cylindrical algebraic decomposition `𝒞` adapted to every cell of `𝒞₁` and `𝒞₂`. -/
theorem IsCAD.exists_common_refinement {n : ℕ} {𝒞₁ 𝒞₂ : Set (Set (Fin n → ℝ))}
    (h𝒞₁ : IsCAD n 𝒞₁) (h𝒞₂ : IsCAD n 𝒞₂) :
    ∃ 𝒞 : Set (Set (Fin n → ℝ)), IsCAD n 𝒞 ∧
      (∀ E₁ ∈ 𝒞₁, IsAdaptedCellDecomp 𝒞 E₁) ∧ (∀ E₂ ∈ 𝒞₂, IsAdaptedCellDecomp 𝒞 E₂) := by
  obtain ⟨𝒞, h𝒞, hadap⟩ := exists_isCAD_adapted_finite (h𝒞₁.finite.union h𝒞₂.finite)
    fun E hE ↦ hE.elim (fun h₁ ↦ h𝒞₁.isSemialgebraic h₁) fun h₂ ↦ h𝒞₂.isSemialgebraic h₂
  exact ⟨𝒞, h𝒞, fun E₁ hE₁ ↦ hadap E₁ (Or.inl hE₁), fun E₂ hE₂ ↦ hadap E₂ (Or.inr hE₂)⟩

end CADBridge
section RealSemialgebraicEulerChar
/-- Canonical decomposition-independent o-minimal Euler characteristic `χ(S) ∈ ℤ` of a subset
`S ⊆ ℝ^n`, returning `0` when `S` is not semialgebraic. -/
noncomputable def realSemialgebraicEulerChar {n : ℕ} (S : Set (Fin n → ℝ)) : ℤ := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  exact if hS : IsSemialgebraic S then
    (Language.ring.sum Language.order).decompEulerChar
      hS.exists_isCAD_subset_or_disjoint.choose S
  else 0

/-- Definitional equality for `TauCeti.realSemialgebraicEulerChar`. -/
lemma realSemialgebraicEulerChar_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    realSemialgebraicEulerChar S =
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      @dite _ (IsSemialgebraic S) (Classical.propDecidable _)
        (fun hS ↦ (Language.ring.sum Language.order).decompEulerChar
          hS.exists_isCAD_subset_or_disjoint.choose S)
        (fun _ ↦ 0) := rfl

/-- Outside semialgebraic sets, `TauCeti.realSemialgebraicEulerChar` takes the guard value `0`. -/
theorem realSemialgebraicEulerChar_of_not_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : ¬ IsSemialgebraic S) : realSemialgebraicEulerChar S = 0 := by
  simp [realSemialgebraicEulerChar_def, hS]

/-- **Decomposition independence over `ℝ^n`.** For every semialgebraic subset `S ⊆ ℝ^n` and every
cylindrical o-minimal cell decomposition `𝒟` of `ℝ^n` adapted to `S`, `realSemialgebraicEulerChar S`
agrees with `(Language.ring.sum Language.order).decompEulerChar 𝒟 S`. -/
theorem IsSemialgebraic.realSemialgebraicEulerChar_eq_decompEulerChar
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) {𝒟 : Set (Set (Fin n → ℝ))}
    (h𝒟 :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).IsOMinimalCellDecomp n 𝒟)
    (hadap : IsAdaptedCellDecomp 𝒟 S) :
    realSemialgebraicEulerChar S =
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).decompEulerChar 𝒟 S := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  let 𝒞₀ : Set (Set (Fin n → ℝ)) := hS.exists_isCAD_subset_or_disjoint.choose
  have h𝒞₀ : IsCAD n 𝒞₀ := hS.exists_isCAD_subset_or_disjoint.choose_spec.1
  have hadap₀ : IsAdaptedCellDecomp 𝒞₀ S := hS.exists_isCAD_subset_or_disjoint.choose_spec.2
  simp only [realSemialgebraicEulerChar_def, hS, ↓reduceDIte]
  obtain ⟨𝒞, h𝒞, hadap_common⟩ := exists_isCAD_adapted_finite (h𝒞₀.finite.union h𝒟.finite)
    fun E hE ↦ hE.elim (fun h₀ ↦ h𝒞₀.isSemialgebraic h₀)
      fun h₁ ↦ (h𝒟.isOMinimalCell h₁).definable.isSemialgebraic
  exact decompEulerChar_eq_of_common_adapted h𝒞₀.isOMinimalCellDecomp h𝒟 h𝒞.isOMinimalCellDecomp
    hadap₀ hadap (fun E₀ hE₀ ↦ hadap_common E₀ (Or.inl hE₀))
    (fun E hE ↦ hadap_common E (Or.inr hE))

/-- For every semialgebraic subset `S ⊆ ℝ^n` and every cylindrical algebraic decomposition `𝒞` of
`ℝ^n` adapted to `S`, `realSemialgebraicEulerChar S` equals `decompEulerChar 𝒞 S`. -/
theorem IsSemialgebraic.realSemialgebraicEulerChar_eq_cad
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsCAD n 𝒞) (hadap : IsAdaptedCellDecomp 𝒞 S) :
    realSemialgebraicEulerChar S =
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).decompEulerChar 𝒞 S :=
  hS.realSemialgebraicEulerChar_eq_decompEulerChar h𝒞.isOMinimalCellDecomp hadap

/-- For every o-minimal cell `C ⊆ ℝ^n` in `Language.ring.sum Language.order`,
`realSemialgebraicEulerChar C` equals the intrinsic cell Euler weight `oMinimalCellEuler C`. -/
theorem realSemialgebraicEulerChar_eq_oMinimalCellEuler {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).IsOMinimalCell n C) :
    realSemialgebraicEulerChar C =
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).oMinimalCellEuler C := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have hsemi : IsSemialgebraic C := hC.definable.isSemialgebraic
  obtain ⟨𝒞, h𝒞, hadap⟩ := hsemi.exists_isCAD_subset_or_disjoint
  rw [hsemi.realSemialgebraicEulerChar_eq_cad h𝒞 hadap]
  exact h𝒞.isOMinimalCellDecomp.decompEulerChar_cell hC hadap

/-- The Euler characteristic of the empty subset of `ℝ^n` is `0`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_empty (n : ℕ) :
    realSemialgebraicEulerChar (∅ : Set (Fin n → ℝ)) = 0 := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  rw [isSemialgebraic_empty.realSemialgebraicEulerChar_eq_cad (isCAD_singleton_univ n) (.empty _)]
  exact (isCAD_singleton_univ n).isOMinimalCellDecomp.decompEulerChar_empty

/-- The Euler characteristic of the ambient Euclidean space `Set.univ ⊆ ℝ^n` is `(-1) ^ n`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_univ (n : ℕ) :
    realSemialgebraicEulerChar (Set.univ : Set (Fin n → ℝ)) = (-1 : ℤ) ^ n := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  rw [isSemialgebraic_univ.realSemialgebraicEulerChar_eq_cad (isCAD_singleton_univ n) (.univ _)]
  exact (isCAD_singleton_univ n).isOMinimalCellDecomp.decompEulerChar_univ

/-- **Inclusion-exclusion for real semialgebraic Euler characteristic.** For any two semialgebraic
subsets `S₁, S₂ ⊆ ℝ^n`, `χ(S₁ ∪ S₂) + χ(S₁ ∩ S₂) = χ(S₁) + χ(S₂)`. -/
theorem IsSemialgebraic.realSemialgebraicEulerChar_union_add_inter
    {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)} (hS₁ : IsSemialgebraic S₁) (hS₂ : IsSemialgebraic S₂) :
    realSemialgebraicEulerChar (S₁ ∪ S₂) + realSemialgebraicEulerChar (S₁ ∩ S₂) =
      realSemialgebraicEulerChar S₁ + realSemialgebraicEulerChar S₂ := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  obtain ⟨𝒞, h𝒞, hadap⟩ := exists_isCAD_adapted_finset {S₁, S₂} fun S hS ↦ by
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hS₁
    · exact Finset.mem_singleton.mp hS ▸ hS₂
  have h₁ : IsAdaptedCellDecomp 𝒞 S₁ := hadap S₁ (Finset.mem_insert_self S₁ {S₂})
  have h₂ : IsAdaptedCellDecomp 𝒞 S₂ :=
    hadap S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂))
  rw [(hS₁.union hS₂).realSemialgebraicEulerChar_eq_cad h𝒞 (h₁.union h₂),
    (hS₁.inter hS₂).realSemialgebraicEulerChar_eq_cad h𝒞 (h₁.inter h₂),
    hS₁.realSemialgebraicEulerChar_eq_cad h𝒞 h₁,
    hS₂.realSemialgebraicEulerChar_eq_cad h𝒞 h₂]
  exact decompEulerChar_union_add_inter h𝒞.finite h₁ S₂

/-- **Finite additivity across disjoint semialgebraic sets.** For disjoint semialgebraic subsets
`S₁, S₂ ⊆ ℝ^n`, `χ(S₁ ∪ S₂) = χ(S₁) + χ(S₂)`. -/
theorem IsSemialgebraic.realSemialgebraicEulerChar_union_of_disjoint
    {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)} (hS₁ : IsSemialgebraic S₁) (hS₂ : IsSemialgebraic S₂)
    (hdisj : Disjoint S₁ S₂) :
    realSemialgebraicEulerChar (S₁ ∪ S₂) =
      realSemialgebraicEulerChar S₁ + realSemialgebraicEulerChar S₂ := by
  have h := hS₁.realSemialgebraicEulerChar_union_add_inter hS₂
  rwa [Set.disjoint_iff_inter_eq_empty.mp hdisj, realSemialgebraicEulerChar_empty, add_zero] at h

/-- **Inclusion-exclusion across definable subsets of `ℝ^n`.** For any two subsets `S₁, S₂ ⊆ ℝ^n`
definable with parameters in `Language.ring.sum Language.order`,
`χ(S₁ ∪ S₂) + χ(S₁ ∩ S₂) = χ(S₁) + χ(S₂)`. -/
theorem realSemialgebraicEulerChar_union_add_inter_of_definable
    {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (hS₁ :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order) S₁)
    (hS₂ :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order) S₂) :
    realSemialgebraicEulerChar (S₁ ∪ S₂) + realSemialgebraicEulerChar (S₁ ∩ S₂) =
      realSemialgebraicEulerChar S₁ + realSemialgebraicEulerChar S₂ := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  exact hS₁.isSemialgebraic.realSemialgebraicEulerChar_union_add_inter hS₂.isSemialgebraic

private lemma isTypedOMinimalCell_singleton_false :
    ∀ {n : ℕ} (x : Fin n → ℝ),
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).IsTypedOMinimalCell (fun _ : Fin n ↦ false) {x}
  | 0, x => by
    let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
    have heq : ({x} : Set (Fin 0 → ℝ)) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x
    exact heq ▸ .zero
  | m + 1, x => by
    let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
    have hcell : (Language.ring.sum Language.order).IsTypedOMinimalCell
        (Fin.cons false (fun _ : Fin m ↦ false))
        {y : Fin (m + 1) → ℝ | Fin.tail y ∈ ({Fin.tail x} : Set (Fin m → ℝ)) ∧ y 0 = x 0} :=
      .sectionCell (isTypedOMinimalCell_singleton_false (Fin.tail x))
        ((Language.ring.sum Language.order).definableFun_const _ (Set.mem_univ (x 0)))
        continuous_const.continuousOn
    have hι : Fin.cons false (fun _ : Fin m ↦ false) = fun _ : Fin (m + 1) ↦ false := by
      ext i; cases i using Fin.cases <;> rfl
    have hset : {y : Fin (m + 1) → ℝ |
        Fin.tail y ∈ ({Fin.tail x} : Set (Fin m → ℝ)) ∧ y 0 = x 0} = {x} := by
      ext y; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨ht, h0⟩ ↦ by rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, ht, h0],
        fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    rw [← hι, ← hset]; exact hcell

/-- Every singleton `{x} ⊆ ℝ^n` has semialgebraic Euler characteristic `1`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_singleton {n : ℕ} (x : Fin n → ℝ) :
    realSemialgebraicEulerChar ({x} : Set (Fin n → ℝ)) = 1 := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have htyped := isTypedOMinimalCell_singleton_false x
  rw [realSemialgebraicEulerChar_eq_oMinimalCellEuler ⟨_, htyped⟩]; dsimp only
  rw [htyped.oMinimalCellEuler_eq]; simp [cellTypeEuler_def, cellTypeDim_def]

private lemma fin_one_le_iff {a b : Fin 1 → ℝ} : a ≤ b ↔ a 0 ≤ b 0 := Unique.forall_iff

private lemma fin_one_lt_iff {a b : Fin 1 → ℝ} : a < b ↔ a 0 < b 0 := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, fin_one_le_iff, fin_one_le_iff]

private lemma isSemialgebraic_Ioo_fin_one (a b : Fin 1 → ℝ) :
    IsSemialgebraic (Set.Ioo a b) := by
  have heq : Set.Ioo a b =
      {y : Fin 1 → ℝ | eval y (C (a 0)) < eval y (X 0)} ∩
        {y : Fin 1 → ℝ | eval y (X 0) < eval y (C (b 0))} := by
    ext y; simp [Set.mem_Ioo, fin_one_lt_iff]
  rw [heq]
  exact (isSemialgebraic_eval_lt (C (a 0)) (X 0)).inter (isSemialgebraic_eval_lt (X 0) (C (b 0)))

/-- Every nonempty bounded open interval `Set.Ioo a b ⊆ ℝ^1` (`a < b`) has Euler characteristic
`-1`. -/
@[grind =]
theorem realSemialgebraicEulerChar_Ioo {a b : Fin 1 → ℝ} (hab : a < b) :
    realSemialgebraicEulerChar (Set.Ioo a b) = -1 := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  obtain ⟨m, hm⟩ := exists_between (fin_one_lt_iff.mp hab)
  have hcell : (Language.ring.sum Language.order).IsTypedOMinimalCell (Fin.cons true Fin.elim0)
      {y : Fin 1 → ℝ | Fin.tail y ∈ (Set.univ : Set (Fin 0 → ℝ)) ∧ a 0 < y 0 ∧ y 0 < b 0} :=
    .sectorIoo .zero
      ((Language.ring.sum Language.order).definableFun_const _ (Set.mem_univ (a 0)))
      ((Language.ring.sum Language.order).definableFun_const _ (Set.mem_univ (b 0)))
      continuous_const.continuousOn continuous_const.continuousOn fun _ _ ↦ ⟨m, hm⟩
  have heq : {y : Fin 1 → ℝ | Fin.tail y ∈ (Set.univ : Set (Fin 0 → ℝ)) ∧
      a 0 < y 0 ∧ y 0 < b 0} = Set.Ioo a b := by ext y; simp [Set.mem_Ioo, fin_one_lt_iff]
  have htyped : (Language.ring.sum Language.order).IsTypedOMinimalCell (Fin.cons true Fin.elim0)
      (Set.Ioo a b) := heq ▸ hcell
  rw [realSemialgebraicEulerChar_eq_oMinimalCellEuler ⟨_, htyped⟩]; dsimp only
  rw [htyped.oMinimalCellEuler_eq, cellTypeEuler_cons, cellTypeEuler_zero]; rfl

/-- Every nonempty closed interval `Set.Icc a b ⊆ ℝ^1` (`a ≤ b`) has Euler characteristic `1`. -/
@[grind =]
theorem realSemialgebraicEulerChar_Icc {a b : Fin 1 → ℝ} (hab : a ≤ b) :
    realSemialgebraicEulerChar (Set.Icc a b) = 1 := by
  rcases (hab 0).eq_or_lt with heq0 | hlt0
  · have hab_eq : a = b := funext fun i ↦ Subsingleton.elim i 0 ▸ heq0
    rw [hab_eq, Set.Icc_self, realSemialgebraicEulerChar_singleton]
  · have hlt : a < b := fin_one_lt_iff.mpr hlt0
    have heq : Set.Icc a b = ({a} ∪ Set.Ioo a b) ∪ {b} := by
      ext y
      have hya : y = a ↔ y 0 = a 0 :=
        ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h⟩
      have hyb : y = b ↔ y 0 = b 0 :=
        ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h⟩
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, fin_one_lt_iff,
        fin_one_le_iff, hya, hyb]
      simp only [le_iff_lt_or_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h2' ↦ Or.inl (h1.elim (fun h1' ↦ Or.inr ⟨h1', h2'⟩)
          fun h1' ↦ Or.inl h1'.symm)) Or.inr,
        fun h ↦ h.elim (fun h' ↦ h'.elim (fun h0 ↦ ⟨Or.inr h0.symm, Or.inl (h0 ▸ hlt0)⟩)
          fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inl h2⟩) fun h0 ↦ ⟨Or.inl (h0.symm ▸ hlt0), Or.inr h0⟩⟩
    have hdisj_a : Disjoint ({a} : Set (Fin 1 → ℝ)) (Set.Ioo a b) :=
      Set.disjoint_singleton_left.mpr fun ha ↦ lt_irrefl _ ha.1
    have hdisj_b : Disjoint ({a} ∪ Set.Ioo a b) ({b} : Set (Fin 1 → ℝ)) :=
      Set.disjoint_singleton_right.mpr fun hb ↦ hb.elim
        (fun hba ↦ lt_irrefl _ (hba ▸ hlt0)) fun hb' ↦ lt_irrefl _ hb'.2
    rw [heq, ((isSemialgebraic_singleton a).union
        (isSemialgebraic_Ioo_fin_one a b)).realSemialgebraicEulerChar_union_of_disjoint
        (isSemialgebraic_singleton b) hdisj_b,
      (isSemialgebraic_singleton a).realSemialgebraicEulerChar_union_of_disjoint
        (isSemialgebraic_Ioo_fin_one a b) hdisj_a,
      realSemialgebraicEulerChar_singleton, realSemialgebraicEulerChar_singleton,
      realSemialgebraicEulerChar_Ioo hlt]
    ring

end RealSemialgebraicEulerChar
section RealWitnesses
/-- Concrete semialgebraic witnesses in `ℝ^1` realizing Euler characteristics `-1`, `0`, `1`, and
`2`. -/
theorem exists_nontrivial_realSemialgebraicEulerChar_values :
    ∃ S_neg S_zero S_one S_two : Set (Fin 1 → ℝ),
      IsSemialgebraic S_neg ∧ IsSemialgebraic S_zero ∧
        IsSemialgebraic S_one ∧ IsSemialgebraic S_two ∧
        realSemialgebraicEulerChar S_neg = -1 ∧
        realSemialgebraicEulerChar S_zero = 0 ∧
        realSemialgebraicEulerChar S_one = 1 ∧
        realSemialgebraicEulerChar S_two = 2 := by
  let a : Fin 1 → ℝ := ![0]
  let b : Fin 1 → ℝ := ![1]
  have hab : a < b := fin_one_lt_iff.mpr zero_lt_one
  have hIcc : IsSemialgebraic (Set.Icc a b) := by
    have heq : Set.Icc a b =
        {y : Fin 1 → ℝ | eval y (C (0 : ℝ)) ≤ eval y (X 0)} ∩
          {y : Fin 1 → ℝ | eval y (X 0) ≤ eval y (C (1 : ℝ))} := by
      ext y; simp [Set.mem_Icc, fin_one_le_iff, a, b]
    rw [heq]
    exact (isSemialgebraic_eval_le (C 0) (X 0)).inter (isSemialgebraic_eval_le (X 0) (C 1))
  refine ⟨Set.Ioo a b, ∅, Set.Icc a b, {a} ∪ {b},
    isSemialgebraic_Ioo_fin_one a b, isSemialgebraic_empty, hIcc,
    (isSemialgebraic_singleton a).union (isSemialgebraic_singleton b),
    realSemialgebraicEulerChar_Ioo hab, realSemialgebraicEulerChar_empty 1,
    realSemialgebraicEulerChar_Icc hab.le, ?_⟩
  rw [(isSemialgebraic_singleton a).realSemialgebraicEulerChar_union_of_disjoint
    (isSemialgebraic_singleton b) (Set.disjoint_singleton.mpr hab.ne),
    realSemialgebraicEulerChar_singleton, realSemialgebraicEulerChar_singleton]
  norm_num

/-- Non-semialgebraic witness `{y : Fin 1 → ℝ | ∃ z : ℤ, y 0 = z}` verifying the guard branch
`realSemialgebraicEulerChar S = 0`. -/
theorem exists_not_isSemialgebraic_realSemialgebraicEulerChar_eq_zero :
    ∃ S : Set (Fin 1 → ℝ), ¬ IsSemialgebraic S ∧ realSemialgebraicEulerChar S = 0 := by
  let S : Set (Fin 1 → ℝ) := {y | ∃ z : ℤ, y 0 = z}
  have hnot : ¬ IsSemialgebraic S := fun hsemi ↦ by
    have hfinU := hsemi.isFiniteUnionOfPointsAndIntervals_fin_one
    have hrange : {x : ℝ | ![x] ∈ S} = Set.range (Int.cast : ℤ → ℝ) := by
      ext x; simp [S, eq_comm]
    rw [hrange] at hfinU
    obtain ⟨u, v, huv, hsub⟩ := hfinU.infinite_iff_exists_Ioo_subset.mp
      (Set.infinite_range_of_injective Int.cast_injective)
    obtain ⟨x₁, hx₁⟩ := exists_between huv
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ℝ) = x₁ := hsub hx₁
    obtain ⟨x₂, hx₂⟩ := exists_between (lt_min hx₁.2 (lt_add_one (m : ℝ)))
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℝ) = x₂ :=
      hsub ⟨hx₁.1.trans hx₂.1, hx₂.2.trans_le (min_le_left _ _)⟩
    have hmn : m < n := by exact_mod_cast hx₂.1
    have hnm1 : n < m + 1 := by exact_mod_cast hx₂.2.trans_le (min_le_right _ _)
    omega
  exact ⟨S, hnot, realSemialgebraicEulerChar_of_not_isSemialgebraic hnot⟩

end RealWitnesses
end TauCeti
