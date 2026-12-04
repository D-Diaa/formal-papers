module

public import PaperLib.Combinatorics.Derangements.CycleStatistics
public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Right-to-Left Minimum Values, Type-2 Descents, Pure Excedances, Ear Peaks, and Inversion Tables

This module develops combinatorial permutation statistics on `Equiv.Perm (Fin n)` extending
`PaperLib.Equiv.Perm.leftToRightMaxima`, `Equiv.Perm.rightToLeftMinima`,
`Equiv.Perm.exclusiveAntirecords`, `Equiv.Perm.cyclePeakSet`, `Equiv.Perm.excedanceSet`,
`Equiv.Perm.deficiencySet`, `Equiv.Perm.descentSet`, and `Equiv.Perm.fixedPointFinset`:

1. **Right-to-left minimum counts and values**: boundary evaluations for `rightToLeftMinima`,
   `antirecordCount`, and `rminValueSet` (values at right-to-left minimum positions), together with
   the inversion identity `rminValueSet_eq_leftToRightMaxima_inv`.
2. **Descents of type 2**: `IsDescentTwoAt`, `descentTwoSet`, and `descentTwoCount` (positions
   that are simultaneously descents and left-to-right maxima), along with the record-gap
   characterization `castSucc_mem_descentTwoSet_iff`.
3. **Pure excedances and pure drops**: `IsPureExcedanceAt`, `pureExcedanceSet`,
   `pureExcedanceCount`, `IsPureDropAt`, `pureDropSet`, `pureDropCount`, crossing-free
   characterizations, and `Fin.revPerm` conjugation dualities.
4. **Exclusive antirecord cycle peaks and cycle counts**: `IsExclusiveAntirecordCyclePeakAt`,
   `earSet`, `earCount`, intersection identities with `cyclePeakSet` and `exclusiveAntirecords`,
   pure cycle count `pureCycleCount`, orbit-count decompositions for `TauCeti.orbitCount`, and the
   cycle-maximum characterization `IsCycleMaxAt`.
5. **Top-insertion and canonical inversion table bijection**: `insertTopAt`, `insertTopEquiv`,
   `inversionTableEquiv`, and the step recurrences for `descentTwoSet`, `rightToLeftMinima`, and
   `antirecordCount` under top insertion.

## Main declarations

- `Equiv.Perm.last_mem_rightToLeftMinima`, `Equiv.Perm.antirecordCount`,
  `Equiv.Perm.rminValueSet`, `Equiv.Perm.rminValueSet_eq_leftToRightMaxima_inv`: antirecord counts
  and right-to-left minimum value sets.
- `Equiv.Perm.IsDescentTwoAt`, `Equiv.Perm.descentTwoSet`, `Equiv.Perm.descentTwoCount`,
  `Equiv.Perm.mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima`,
  `Equiv.Perm.castSucc_mem_descentTwoSet_iff`: descents of type 2 and their record-adjacency
  characterization.
- `Equiv.Perm.IsPureExcedanceAt`, `Equiv.Perm.pureExcedanceSet`,
  `Equiv.Perm.pureExcedanceCount`, `Equiv.Perm.IsPureDropAt`, `Equiv.Perm.pureDropSet`,
  `Equiv.Perm.pureDropCount`, `Equiv.Perm.pureDropCount_revPerm_conj`: pure excedances, pure drops,
  and reversal conjugation duality.
- `Equiv.Perm.IsExclusiveAntirecordCyclePeakAt`, `Equiv.Perm.earSet`, `Equiv.Perm.earCount`,
  `Equiv.Perm.earSet_eq_cyclePeakSet_inter_exclusiveAntirecords`,
  `Equiv.Perm.earSet_eq_cyclePeakSet_inter_rightToLeftMinima`, `Equiv.Perm.pureCycleCount`,
  `Equiv.Perm.IsCycleMaxAt`, `Equiv.Perm.orbitCount_eq_pureCycleCount_add_fixedPointCount`,
  `Equiv.Perm.orbitCount_eq_card_filter_isCycleMaxAt`,
  `Equiv.Perm.pureCycleCount_eq_card_filter_isCycleMaxAt`: exclusive antirecord cycle peaks,
  pure-cycle and orbit decompositions, and cycle-maximum filters.
- `Equiv.Perm.insertTopAt`, `Equiv.Perm.insertTopEquiv`, `Equiv.Perm.inversionTableEquiv`,
  `Equiv.Perm.descentTwoSet_insertTopAt_last`, `Equiv.Perm.descentTwoSet_insertTopAt_castSucc`:
  top-element insertion, inversion-table bijection onto `Combinatorics.InversionSequence n`, and
  exact step recurrences for type-2 descents.
-/

@[expose] public section

namespace Equiv.Perm

/-! ### Right-to-left minimum counts and values -/

section Antirecords

variable {n : ℕ}

/-- The last position `Fin.last n` is always a right-to-left minimum (antirecord) of
`π : Perm (Fin (n + 1))`. -/
theorem last_mem_rightToLeftMinima (π : Perm (Fin (n + 1))) :
    Fin.last n ∈ π.rightToLeftMinima := by
  simp [not_lt_of_ge (Fin.le_last _)]

@[simp, grind =] theorem rightToLeftMinima_zero (π : Perm (Fin 0)) : π.rightToLeftMinima = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem rightToLeftMinima_one (π : Perm (Fin 1)) :
    π.rightToLeftMinima = Finset.univ := by
  ext i; simp [Subsingleton.elim i 0]

variable (n) in
@[simp, grind =] theorem rightToLeftMinima_perm_one :
    (1 : Perm (Fin n)).rightToLeftMinima = Finset.univ := by
  ext i; simp

/-- The number of antirecords (right-to-left minima) of `π : Perm (Fin n)`. -/
def antirecordCount (π : Perm (Fin n)) : ℕ := π.rightToLeftMinima.card

theorem antirecordCount_def (π : Perm (Fin n)) :
    π.antirecordCount = π.rightToLeftMinima.card := rfl

@[simp, grind =] theorem antirecordCount_zero (π : Perm (Fin 0)) : π.antirecordCount = 0 := by
  simp [antirecordCount_def]

@[simp, grind =] theorem antirecordCount_one (π : Perm (Fin 1)) : π.antirecordCount = 1 := by
  simp [antirecordCount_def]

variable (n) in
@[simp, grind =] theorem antirecordCount_perm_one : (1 : Perm (Fin n)).antirecordCount = n := by
  simp [antirecordCount_def]

/-- The finset of right-to-left minimum values `{π k | k ∈ π.rightToLeftMinima}` of `π`. -/
def rminValueSet (π : Perm (Fin n)) : Finset (Fin n) :=
  π.rightToLeftMinima.map π.toEmbedding

theorem rminValueSet_def (π : Perm (Fin n)) :
    π.rminValueSet = π.rightToLeftMinima.map π.toEmbedding := rfl

@[simp, grind =] theorem mem_rminValueSet_iff (π : Perm (Fin n)) (v : Fin n) :
    v ∈ π.rminValueSet ↔ π⁻¹ v ∈ π.rightToLeftMinima := by
  simp only [rminValueSet_def, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk, fun h ↦ ⟨π⁻¹ v, h, by simp⟩⟩

/-- Every value `v` is a right-to-left minimum value of `π` if and only if `v` is a left-to-right
maximum position of `π⁻¹`. -/
theorem rminValueSet_eq_leftToRightMaxima_inv (π : Perm (Fin n)) :
    π.rminValueSet = PaperLib.Equiv.Perm.leftToRightMaxima π⁻¹ := by
  ext v
  rw [mem_rminValueSet_iff, mem_rightToLeftMinima_iff,
    PaperLib.Equiv.Perm.mem_leftToRightMaxima]
  constructor
  · intro hv i hiv
    by_contra hnot
    have hle : π⁻¹ v ≤ π⁻¹ i := not_lt.mp hnot
    have hne : π⁻¹ v ≠ π⁻¹ i := fun h ↦ hiv.ne' (π⁻¹.injective h)
    have hlt := hv (π⁻¹ i) (lt_of_le_of_ne hle hne)
    rw [show π (π⁻¹ v) = v by simp, show π (π⁻¹ i) = i by simp] at hlt
    exact hiv.asymm hlt
  · intro hv j hj
    by_contra hnot
    have hle : π j ≤ π (π⁻¹ v) := not_lt.mp hnot
    rw [show π (π⁻¹ v) = v by simp] at hle
    have hne : π j ≠ v := fun h ↦ hj.ne (by rw [← h]; simp)
    have hlt := hv (π j) (lt_of_le_of_ne hle hne)
    rw [show π⁻¹ (π j) = j by simp] at hlt
    exact hj.asymm hlt

/-- The cardinality of `π.rminValueSet` equals `π.antirecordCount`. -/
@[simp, grind =] theorem card_rminValueSet_eq_antirecordCount (π : Perm (Fin n)) :
    π.rminValueSet.card = π.antirecordCount := by
  rw [rminValueSet_def, Finset.card_map, ← antirecordCount_def]

/-- The antirecord count of `π` equals the left-to-right maximum count of `π⁻¹`. -/
theorem antirecordCount_eq_card_leftToRightMaxima_inv (π : Perm (Fin n)) :
    π.antirecordCount = (PaperLib.Equiv.Perm.leftToRightMaxima π⁻¹).card := by
  rw [← card_rminValueSet_eq_antirecordCount, rminValueSet_eq_leftToRightMaxima_inv]

/-- Left-to-right maxima of the identity permutation cover all positions of `Fin n`. -/
@[simp] theorem leftToRightMaxima_perm_one (n : ℕ) :
    PaperLib.Equiv.Perm.leftToRightMaxima (1 : Perm (Fin n)) = Finset.univ := by
  ext i; simp [PaperLib.Equiv.Perm.mem_leftToRightMaxima]

end Antirecords

/-! ### Descents of type 2 -/

section DescentTwo

variable {n : ℕ}

/-- A permutation `π : Perm (Fin n)` has a descent of type 2 at position `i` if `i` is both a
descent and a left-to-right maximum (`i ∈ PaperLib.Equiv.Perm.leftToRightMaxima π`). -/
def IsDescentTwoAt (π : Perm (Fin n)) (i : Fin n) : Prop :=
  π.IsDescentAt i ∧ i ∈ PaperLib.Equiv.Perm.leftToRightMaxima π

@[simp, grind =] theorem isDescentTwoAt_iff (π : Perm (Fin n)) (i : Fin n) :
    π.IsDescentTwoAt i ↔ π.IsDescentAt i ∧ i ∈ PaperLib.Equiv.Perm.leftToRightMaxima π :=
  Iff.rfl

/-- Decidability of `IsDescentTwoAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsDescentTwoAt (π : Perm (Fin n)) : DecidablePred π.IsDescentTwoAt :=
  fun i ↦
    let _ : DecidablePred π.IsDescentAt := instDecidablePredIsDescentAt π
    inferInstanceAs (Decidable (π.IsDescentAt i ∧ i ∈ PaperLib.Equiv.Perm.leftToRightMaxima π))

attribute [local instance] instDecidablePredIsDescentTwoAt

/-- The finset of type-2 descents of `π : Perm (Fin n)`. -/
def descentTwoSet (π : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred π.IsDescentTwoAt := instDecidablePredIsDescentTwoAt π
  Finset.univ.filter π.IsDescentTwoAt

theorem descentTwoSet_def (π : Perm (Fin n)) :
    π.descentTwoSet = Finset.univ.filter π.IsDescentTwoAt := rfl

@[simp, grind =] theorem mem_descentTwoSet_iff (π : Perm (Fin n)) (i : Fin n) :
    i ∈ π.descentTwoSet ↔ π.IsDescentAt i ∧ i ∈ PaperLib.Equiv.Perm.leftToRightMaxima π := by
  simp [descentTwoSet_def]

theorem not_mem_descentTwoSet_last (π : Perm (Fin (n + 1))) :
    Fin.last n ∉ π.descentTwoSet := by
  simp [Fin.val_last]

@[simp, grind =] theorem descentTwoSet_zero (π : Perm (Fin 0)) : π.descentTwoSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem descentTwoSet_one (π : Perm (Fin 1)) : π.descentTwoSet = ∅ := by
  ext i
  refine iff_of_false ?_ (Finset.notMem_empty i)
  rw [Subsingleton.elim i (Fin.last 0)]
  exact not_mem_descentTwoSet_last π

variable (n) in
@[simp, grind =] theorem descentTwoSet_perm_one : (1 : Perm (Fin n)).descentTwoSet = ∅ := by
  ext i
  simp only [mem_descentTwoSet_iff, isDescentAt_iff, Perm.one_apply, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨_, hlt⟩
  exact absurd hlt (not_lt_of_ge (Fin.le_def.mpr (Nat.le_succ _)))

/-- The number of descents of type 2 of `π : Perm (Fin n)`. -/
def descentTwoCount (π : Perm (Fin n)) : ℕ := π.descentTwoSet.card

theorem descentTwoCount_def (π : Perm (Fin n)) :
    π.descentTwoCount = π.descentTwoSet.card := rfl

@[simp, grind =] theorem descentTwoCount_zero (π : Perm (Fin 0)) : π.descentTwoCount = 0 := by
  simp [descentTwoCount_def]

@[simp, grind =] theorem descentTwoCount_one (π : Perm (Fin 1)) : π.descentTwoCount = 0 := by
  simp [descentTwoCount_def]

variable (n) in
@[simp, grind =] theorem descentTwoCount_perm_one : (1 : Perm (Fin n)).descentTwoCount = 0 := by
  simp [descentTwoCount_def]

theorem descentTwoSet_subset_descentSet (π : Perm (Fin n)) :
    π.descentTwoSet ⊆ π.descentSet := fun i hi ↦
  (mem_descentSet_iff π i).mpr ((mem_descentTwoSet_iff π i).mp hi).1

theorem descentTwoSet_subset_leftToRightMaxima (π : Perm (Fin n)) :
    π.descentTwoSet ⊆ PaperLib.Equiv.Perm.leftToRightMaxima π := fun i hi ↦
  ((mem_descentTwoSet_iff π i).mp hi).2

theorem descentTwoCount_le_descentCount (π : Perm (Fin n)) :
    π.descentTwoCount ≤ π.descentCount :=
  Finset.card_le_card (descentTwoSet_subset_descentSet π)

theorem descentTwoCount_le_card_leftToRightMaxima (π : Perm (Fin n)) :
    π.descentTwoCount ≤ (PaperLib.Equiv.Perm.leftToRightMaxima π).card :=
  Finset.card_le_card (descentTwoSet_subset_leftToRightMaxima π)

/-- A position `i` is a type-2 descent of `π` if and only if `i` is a left-to-right maximum,
`(i : ℕ) + 1 < n`, and `i + 1` is not a left-to-right maximum. -/
theorem mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima (π : Perm (Fin n)) (i : Fin n) :
    i ∈ π.descentTwoSet ↔
      i ∈ PaperLib.Equiv.Perm.leftToRightMaxima π ∧
        ∃ h : (i : ℕ) + 1 < n,
          (⟨(i : ℕ) + 1, h⟩ : Fin n) ∉ PaperLib.Equiv.Perm.leftToRightMaxima π := by
  rw [mem_descentTwoSet_iff, isDescentAt_iff]
  constructor
  · rintro ⟨⟨h, hlt⟩, hirec⟩
    refine ⟨hirec, h, fun hsucc ↦ ?_⟩
    exact hlt.asymm ((PaperLib.Equiv.Perm.mem_leftToRightMaxima.mp hsucc) i
      (Fin.lt_def.mpr (Nat.lt_succ_self _)))
  · rintro ⟨hirec, h, hnot⟩
    refine ⟨⟨h, ?_⟩, hirec⟩
    rw [PaperLib.Equiv.Perm.mem_leftToRightMaxima, not_forall] at hnot
    obtain ⟨j, hjnot⟩ := hnot
    rw [not_imp, not_lt] at hjnot
    obtain ⟨hji, hjle⟩ := hjnot
    have hjne : j ≠ ⟨(i : ℕ) + 1, h⟩ := hji.ne
    have hltj : π ⟨(i : ℕ) + 1, h⟩ < π j :=
      lt_of_le_of_ne hjle (fun heq ↦ hjne (π.injective heq.symm))
    have hji_le : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hji))
    rcases eq_or_lt_of_le hji_le with rfl | hjlt
    · exact hltj
    · exact hltj.trans (PaperLib.Equiv.Perm.mem_leftToRightMaxima.mp hirec j hjlt)

/-- Specialization of `mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima` to `j.castSucc` on
`Fin (n + 1)`. -/
theorem castSucc_mem_descentTwoSet_iff (π : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ π.descentTwoSet ↔
      j.castSucc ∈ PaperLib.Equiv.Perm.leftToRightMaxima π ∧
        j.succ ∉ PaperLib.Equiv.Perm.leftToRightMaxima π := by
  rw [mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima]
  have hsucc : (⟨(j.castSucc : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) = j.succ :=
    Fin.ext rfl
  constructor
  · rintro ⟨hj, _, hnot⟩
    rw [hsucc] at hnot
    exact ⟨hj, hnot⟩
  · rintro ⟨hj, hnot⟩
    refine ⟨hj, Nat.succ_lt_succ j.isLt, ?_⟩
    rwa [hsucc]

/-- On `Fin (n + 1)`, `π.descentTwoSet` is the `Fin.castSuccEmb` image of pairs with
`j.castSucc ∈ PaperLib.Equiv.Perm.leftToRightMaxima π` and
`j.succ ∉ PaperLib.Equiv.Perm.leftToRightMaxima π`. -/
theorem descentTwoSet_succ_eq_map (π : Perm (Fin (n + 1))) :
    π.descentTwoSet =
      (Finset.univ.filter fun j : Fin n ↦
        j.castSucc ∈ PaperLib.Equiv.Perm.leftToRightMaxima π ∧
          j.succ ∉ PaperLib.Equiv.Perm.leftToRightMaxima π).map
          Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · rw [castSucc_mem_descentTwoSet_iff, Finset.mem_map]
    simp

/-- Equal left-to-right maximum finsets force equal type-2 descent finsets. -/
theorem descentTwoSet_eq_of_leftToRightMaxima_eq {π₁ π₂ : Perm (Fin n)}
    (h : PaperLib.Equiv.Perm.leftToRightMaxima π₁ =
      PaperLib.Equiv.Perm.leftToRightMaxima π₂) :
    π₁.descentTwoSet = π₂.descentTwoSet := by
  ext i
  rw [mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima,
    mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima, h]

/-- Equal left-to-right maximum finsets force equal type-2 descent counts. -/
theorem descentTwoCount_eq_of_leftToRightMaxima_eq {π₁ π₂ : Perm (Fin n)}
    (h : PaperLib.Equiv.Perm.leftToRightMaxima π₁ =
      PaperLib.Equiv.Perm.leftToRightMaxima π₂) :
    π₁.descentTwoCount = π₂.descentTwoCount := by
  rw [descentTwoCount_def, descentTwoCount_def, descentTwoSet_eq_of_leftToRightMaxima_eq h]

end DescentTwo

/-! ### Pure excedances and pure drops -/

section PureExcedanceAndDrop

variable {n : ℕ}

/-- A permutation `π : Perm (Fin n)` has a pure excedance at `i` if `i < π i` and no earlier
position `j < i` satisfies `i ≤ π j ≤ π i`. -/
def IsPureExcedanceAt (π : Perm (Fin n)) (i : Fin n) : Prop :=
  π.IsExcedanceAt i ∧ ∀ j : Fin n, j < i → ¬ (i ≤ π j ∧ π j ≤ π i)

@[simp, grind =] theorem isPureExcedanceAt_iff (π : Perm (Fin n)) (i : Fin n) :
    π.IsPureExcedanceAt i ↔ i < π i ∧ ∀ j : Fin n, j < i → ¬ (i ≤ π j ∧ π j ≤ π i) :=
  Iff.rfl

/-- Decidability of `IsPureExcedanceAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsPureExcedanceAt (π : Perm (Fin n)) :
    DecidablePred π.IsPureExcedanceAt := fun i ↦
  let _ : DecidablePred π.IsExcedanceAt := instDecidablePredIsExcedanceAt π
  inferInstanceAs (Decidable (π.IsExcedanceAt i ∧ ∀ j : Fin n, j < i → ¬ (i ≤ π j ∧ π j ≤ π i)))

attribute [local instance] instDecidablePredIsPureExcedanceAt

/-- The finset of pure excedances of `π : Perm (Fin n)`. -/
def pureExcedanceSet (π : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred π.IsPureExcedanceAt := instDecidablePredIsPureExcedanceAt π
  Finset.univ.filter π.IsPureExcedanceAt

theorem pureExcedanceSet_def (π : Perm (Fin n)) :
    π.pureExcedanceSet = Finset.univ.filter π.IsPureExcedanceAt := rfl

@[simp, grind =] theorem mem_pureExcedanceSet_iff (π : Perm (Fin n)) (i : Fin n) :
    i ∈ π.pureExcedanceSet ↔ π.IsPureExcedanceAt i := by simp [pureExcedanceSet_def]

@[simp, grind =] theorem pureExcedanceSet_zero (π : Perm (Fin 0)) : π.pureExcedanceSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
@[simp, grind =] theorem pureExcedanceSet_one : (1 : Perm (Fin n)).pureExcedanceSet = ∅ := by
  ext i; simp

theorem not_mem_pureExcedanceSet_last (π : Perm (Fin (n + 1))) :
    Fin.last n ∉ π.pureExcedanceSet := by
  simp [not_lt_of_ge (Fin.le_last _)]

/-- The number of pure excedances of `π : Perm (Fin n)`. -/
def pureExcedanceCount (π : Perm (Fin n)) : ℕ := π.pureExcedanceSet.card

theorem pureExcedanceCount_def (π : Perm (Fin n)) :
    π.pureExcedanceCount = π.pureExcedanceSet.card := rfl

@[simp, grind =] theorem pureExcedanceCount_zero (π : Perm (Fin 0)) : π.pureExcedanceCount = 0 := by
  simp [pureExcedanceCount_def]

variable (n) in
@[simp, grind =] theorem pureExcedanceCount_one : (1 : Perm (Fin n)).pureExcedanceCount = 0 := by
  simp [pureExcedanceCount_def]

/-- Equivalent crossing-free characterization of `IsPureExcedanceAt`: `i < π i` and no `j < i`
satisfies `i ≤ π j < π i`. -/
theorem isPureExcedanceAt_iff_lt_and_forall_lt (π : Perm (Fin n)) (i : Fin n) :
    π.IsPureExcedanceAt i ↔ i < π i ∧ ∀ j : Fin n, j < i → ¬ (i ≤ π j ∧ π j < π i) := by
  rw [isPureExcedanceAt_iff]
  constructor
  · rintro ⟨hlt, h⟩
    exact ⟨hlt, fun j hj ⟨h1, h2⟩ ↦ h j hj ⟨h1, h2.le⟩⟩
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, fun j hj ⟨h1, h2⟩ ↦ ?_⟩
    have hne : π j ≠ π i := fun heq ↦ hj.ne (π.injective heq)
    exact h j hj ⟨h1, lt_of_le_of_ne h2 hne⟩

/-- A permutation `π : Perm (Fin n)` has a pure drop at `i` if `π i < i` and no later position
`j > i` satisfies `π i ≤ π j ≤ i`. -/
def IsPureDropAt (π : Perm (Fin n)) (i : Fin n) : Prop :=
  π.IsDeficiencyAt i ∧ ∀ j : Fin n, i < j → ¬ (π i ≤ π j ∧ π j ≤ i)

@[simp, grind =] theorem isPureDropAt_iff (π : Perm (Fin n)) (i : Fin n) :
    π.IsPureDropAt i ↔ π i < i ∧ ∀ j : Fin n, i < j → ¬ (π i ≤ π j ∧ π j ≤ i) :=
  Iff.rfl

/-- Decidability of `IsPureDropAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsPureDropAt (π : Perm (Fin n)) : DecidablePred π.IsPureDropAt := fun i ↦
  let _ : DecidablePred π.IsDeficiencyAt := instDecidablePredIsDeficiencyAt π
  inferInstanceAs (Decidable (π.IsDeficiencyAt i ∧ ∀ j : Fin n, i < j → ¬ (π i ≤ π j ∧ π j ≤ i)))

attribute [local instance] instDecidablePredIsPureDropAt

/-- The finset of pure drops of `π : Perm (Fin n)`. -/
def pureDropSet (π : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred π.IsPureDropAt := instDecidablePredIsPureDropAt π
  Finset.univ.filter π.IsPureDropAt

theorem pureDropSet_def (π : Perm (Fin n)) :
    π.pureDropSet = Finset.univ.filter π.IsPureDropAt := rfl

@[simp, grind =] theorem mem_pureDropSet_iff (π : Perm (Fin n)) (i : Fin n) :
    i ∈ π.pureDropSet ↔ π.IsPureDropAt i := by simp [pureDropSet_def]

@[simp, grind =] theorem pureDropSet_zero (π : Perm (Fin 0)) : π.pureDropSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
@[simp, grind =] theorem pureDropSet_one : (1 : Perm (Fin n)).pureDropSet = ∅ := by
  ext i; simp

theorem zero_not_mem_pureDropSet (π : Perm (Fin (n + 1))) :
    (0 : Fin (n + 1)) ∉ π.pureDropSet := by simp

/-- The number of pure drops of `π : Perm (Fin n)`. -/
def pureDropCount (π : Perm (Fin n)) : ℕ := π.pureDropSet.card

theorem pureDropCount_def (π : Perm (Fin n)) :
    π.pureDropCount = π.pureDropSet.card := rfl

@[simp, grind =] theorem pureDropCount_zero (π : Perm (Fin 0)) :
    π.pureDropCount = 0 := by simp [pureDropCount_def]

variable (n) in
@[simp, grind =] theorem pureDropCount_one : (1 : Perm (Fin n)).pureDropCount = 0 := by
  simp [pureDropCount_def]

/-- Crossing-free cycle-peak characterization of pure drops: `i` is a pure drop of `π` if and only
if `π i < i`, `π⁻¹ i < i`, and no `j > i` satisfies `π i < π j < i`. -/
theorem isPureDropAt_iff_cyclePeak_and_forall_gt (π : Perm (Fin n)) (i : Fin n) :
    π.IsPureDropAt i ↔
      (π i < i ∧ π⁻¹ i < i) ∧ ∀ j : Fin n, i < j → ¬ (π i < π j ∧ π j < i) := by
  rw [isPureDropAt_iff]
  constructor
  · rintro ⟨hlt, h⟩
    have hinv : π⁻¹ i < i := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have hpi : π i = i := by
          have h' : π (π⁻¹ i) = i := by simp
          rwa [← heq] at h'
        exact hlt.ne hpi
      · refine h (π⁻¹ i) hgt ⟨?_, ?_⟩
        · rw [show π (π⁻¹ i) = i by simp]; exact hlt.le
        · rw [show π (π⁻¹ i) = i by simp]
    exact ⟨⟨hlt, hinv⟩, fun j hj ⟨h1, h2⟩ ↦ h j hj ⟨h1.le, h2.le⟩⟩
  · rintro ⟨⟨hlt, hinv⟩, h⟩
    refine ⟨hlt, fun j hj ⟨h1, h2⟩ ↦ ?_⟩
    have hne1 : π j ≠ π i := fun heq ↦ hj.ne' (π.injective heq)
    have hne2 : π j ≠ i := fun heq ↦ by
      have : j = π⁻¹ i := by rw [← heq]; simp
      exact (hinv.trans hj).ne this.symm
    exact h j hj ⟨lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2⟩

/-- Positionwise duality under conjugation by `Fin.revPerm`: `i` is a pure drop of
`Fin.revPerm * π * Fin.revPerm` if and only if `i.rev` is a pure excedance of `π`. -/
theorem isPureDropAt_revPerm_conj_iff (π : Perm (Fin n)) (i : Fin n) :
    (Fin.revPerm * π * Fin.revPerm).IsPureDropAt i ↔ π.IsPureExcedanceAt i.rev := by
  rw [isPureDropAt_iff, isPureExcedanceAt_iff]
  simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_iff]
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, fun j hj ⟨h1, h2⟩ ↦ ?_⟩
    have hgt : i < j.rev := Fin.lt_rev_iff.mp hj
    refine h j.rev hgt ⟨?_, ?_⟩
    · rw [Fin.rev_rev]; exact Fin.rev_le_rev.mpr h2
    · rw [Fin.rev_rev, Fin.rev_le_iff]; exact h1
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, fun j hj ⟨h1, h2⟩ ↦ ?_⟩
    have hltj : j.rev < i.rev := Fin.rev_lt_rev.mpr hj
    exact h j.rev hltj ⟨Fin.rev_le_iff.mp h2, Fin.rev_le_rev.mp h1⟩

/-- Conjugation by `Fin.revPerm` preserves pure-excedance/pure-drop counts. -/
theorem pureDropCount_revPerm_conj (π : Perm (Fin n)) :
    (Fin.revPerm * π * Fin.revPerm).pureDropCount = π.pureExcedanceCount := by
  rw [pureDropCount_def, pureExcedanceCount_def]
  refine Finset.card_bij (fun i _ ↦ i.rev)
    (fun i hi ↦ (mem_pureExcedanceSet_iff π i.rev).mpr
      ((isPureDropAt_revPerm_conj_iff π i).mp ((mem_pureDropSet_iff _ i).mp hi)))
    (fun i j _ _ h ↦ Fin.rev_inj.mp h)
    (fun i hi ↦ ⟨i.rev, (mem_pureDropSet_iff _ i.rev).mpr
      ((isPureDropAt_revPerm_conj_iff π i.rev).mpr
        (by simpa [Fin.rev_rev] using (mem_pureExcedanceSet_iff π i).mp hi)), Fin.rev_rev i⟩)

end PureExcedanceAndDrop

/-! ### Exclusive antirecord cycle peaks and cycle counts -/

section CyclePeaksAndCounts

variable {n : ℕ}

attribute [local instance] instDecidablePredIsCyclePeakAt

/-- Every index `i` with `π i < i` fails to be a left-to-right maximum. -/
theorem not_mem_leftToRightMaxima_of_apply_lt (π : Perm (Fin n)) {i : Fin n} (h : π i < i) :
    i ∉ PaperLib.Equiv.Perm.leftToRightMaxima π :=
  fun hirec ↦ h.not_ge (le_apply_of_mem_leftToRightMaxima hirec)

/-- Any cycle peak fails to be a left-to-right maximum. -/
theorem cyclePeak_not_mem_leftToRightMaxima (π : Perm (Fin n)) {i : Fin n}
    (h : π.IsCyclePeakAt i) : i ∉ PaperLib.Equiv.Perm.leftToRightMaxima π :=
  not_mem_leftToRightMaxima_of_apply_lt π h.2

/-- An exclusive antirecord cycle peak is a position `i` that is simultaneously a cycle peak, a
right-to-left minimum (antirecord), and not a left-to-right maximum (record). -/
def IsExclusiveAntirecordCyclePeakAt (π : Perm (Fin n)) (i : Fin n) : Prop :=
  π.IsCyclePeakAt i ∧ i ∈ π.rightToLeftMinima ∧ i ∉ PaperLib.Equiv.Perm.leftToRightMaxima π

/-- Any cycle peak automatically fails to be a left-to-right maximum, so exclusive antirecord cycle
peaks are characterized simply by `π.IsCyclePeakAt i ∧ i ∈ π.rightToLeftMinima`. -/
@[simp, grind =] theorem isExclusiveAntirecordCyclePeakAt_iff (π : Perm (Fin n)) (i : Fin n) :
    π.IsExclusiveAntirecordCyclePeakAt i ↔ π.IsCyclePeakAt i ∧ i ∈ π.rightToLeftMinima :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hp, ha⟩ ↦ ⟨hp, ha, cyclePeak_not_mem_leftToRightMaxima π hp⟩⟩

/-- Decidability of `IsExclusiveAntirecordCyclePeakAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsExclusiveAntirecordCyclePeakAt (π : Perm (Fin n)) :
    DecidablePred π.IsExclusiveAntirecordCyclePeakAt := fun i ↦
  let _ : DecidablePred π.IsCyclePeakAt := instDecidablePredIsCyclePeakAt π
  inferInstanceAs
    (Decidable (π.IsCyclePeakAt i ∧ i ∈ π.rightToLeftMinima ∧
      i ∉ PaperLib.Equiv.Perm.leftToRightMaxima π))

attribute [local instance] instDecidablePredIsExclusiveAntirecordCyclePeakAt

/-- The finset of exclusive antirecord cycle peaks of `π : Perm (Fin n)`. -/
def earSet (π : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred π.IsExclusiveAntirecordCyclePeakAt :=
    instDecidablePredIsExclusiveAntirecordCyclePeakAt π
  Finset.univ.filter π.IsExclusiveAntirecordCyclePeakAt

theorem earSet_def (π : Perm (Fin n)) :
    π.earSet = Finset.univ.filter π.IsExclusiveAntirecordCyclePeakAt := rfl

@[simp, grind =] theorem mem_earSet_iff (π : Perm (Fin n)) (i : Fin n) :
    i ∈ π.earSet ↔ π.IsCyclePeakAt i ∧ i ∈ π.rightToLeftMinima := by
  simp [earSet_def]

/-- `π.earSet` equals the intersection `π.cyclePeakSet ∩ π.exclusiveAntirecords`. -/
theorem earSet_eq_cyclePeakSet_inter_exclusiveAntirecords (π : Perm (Fin n)) :
    π.earSet = π.cyclePeakSet ∩ π.exclusiveAntirecords := by
  ext i
  rw [mem_earSet_iff, Finset.mem_inter, mem_cyclePeakSet_iff, mem_exclusiveAntirecords_iff,
    isCyclePeakAt_iff]
  exact ⟨fun ⟨hp, ha⟩ ↦ ⟨hp, ha, cyclePeak_not_mem_leftToRightMaxima π hp⟩,
    fun ⟨hp, ha, _⟩ ↦ ⟨hp, ha⟩⟩

/-- `π.earSet` equals the intersection `π.cyclePeakSet ∩ π.rightToLeftMinima`. -/
theorem earSet_eq_cyclePeakSet_inter_rightToLeftMinima (π : Perm (Fin n)) :
    π.earSet = π.cyclePeakSet ∩ π.rightToLeftMinima := by
  ext i
  rw [mem_earSet_iff, Finset.mem_inter, mem_cyclePeakSet_iff, isCyclePeakAt_iff]

@[simp, grind =] theorem earSet_zero (π : Perm (Fin 0)) : π.earSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
@[simp, grind =] theorem earSet_one : (1 : Perm (Fin n)).earSet = ∅ := by
  ext i; simp

/-- The number of exclusive antirecord cycle peaks (`ear`) of `π : Perm (Fin n)`. -/
def earCount (π : Perm (Fin n)) : ℕ := π.earSet.card

theorem earCount_def (π : Perm (Fin n)) : π.earCount = π.earSet.card := rfl

@[simp, grind =] theorem earCount_zero (π : Perm (Fin 0)) : π.earCount = 0 := by
  simp [earCount_def]

variable (n) in
@[simp, grind =] theorem earCount_one : (1 : Perm (Fin n)).earCount = 0 := by
  simp [earCount_def]

/-- Number of pure cycles (cycles of length at least `2`) of `σ : Perm (Fin n)`. -/
def pureCycleCount (σ : Perm (Fin n)) : ℕ :=
  σ.cycleType.card

theorem pureCycleCount_def (σ : Perm (Fin n)) : σ.pureCycleCount = σ.cycleType.card := rfl

@[simp, grind =] theorem pureCycleCount_one (n : ℕ) : (1 : Perm (Fin n)).pureCycleCount = 0 := by
  simp [pureCycleCount_def]

@[simp, grind =] theorem pureCycleCount_inv (σ : Perm (Fin n)) :
    σ⁻¹.pureCycleCount = σ.pureCycleCount := by
  rw [pureCycleCount_def, pureCycleCount_def, cycleType_inv]

@[simp, grind =] theorem pureCycleCount_conj (τ σ : Perm (Fin n)) :
    (τ * σ * τ⁻¹).pureCycleCount = σ.pureCycleCount := by
  rw [pureCycleCount_def, pureCycleCount_def, cycleType_conj]

/-- Decomposition of `TauCeti.orbitCount` into pure cycles and fixed points:
`TauCeti.orbitCount σ = σ.pureCycleCount + σ.fixedPointCount`. -/
theorem orbitCount_eq_pureCycleCount_add_fixedPointCount (σ : Perm (Fin n)) :
    TauCeti.orbitCount σ = σ.pureCycleCount + σ.fixedPointCount := by
  rw [orbitCount_eq_card_parts_partition, card_parts_partition, pureCycleCount_def,
    fixedPointCount_eq_card_sub_card_support, Fintype.card_fin]

/-- Predicate asserting that `i : Fin n` is the largest element of its `σ`-cycle. -/
def IsCycleMaxAt (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, σ.SameCycle i j → j ≤ i

@[simp, grind =] theorem isCycleMaxAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsCycleMaxAt i ↔ ∀ j : Fin n, σ.SameCycle i j → j ≤ i := Iff.rfl

/-- Decidability of `IsCycleMaxAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsCycleMaxAt (σ : Perm (Fin n)) : DecidablePred σ.IsCycleMaxAt :=
  fun i ↦ inferInstanceAs (Decidable (∀ j : Fin n, σ.SameCycle i j → j ≤ i))

attribute [local instance] instDecidablePredIsCycleMaxAt

/-- Any moved element that is largest in its cycle is a cycle peak (`σ⁻¹ i < i ∧ σ i < i`). -/
theorem isCyclePeakAt_of_isCycleMaxAt_of_ne {σ : Perm (Fin n)} {i : Fin n}
    (hmax : σ.IsCycleMaxAt i) (hne : σ i ≠ i) : σ.IsCyclePeakAt i := by
  have h1 : σ i ≤ i := hmax (σ i) ⟨1, by simp⟩
  have h2 : σ⁻¹ i ≤ i := hmax (σ⁻¹ i) ⟨-1, by simp⟩
  have hne2 : σ⁻¹ i ≠ i := fun h ↦ hne (by simpa using (congrArg (⇑σ) h).symm)
  exact ⟨lt_of_le_of_ne h2 hne2, lt_of_le_of_ne h1 hne⟩

/-- Fixed points automatically satisfy `IsCycleMaxAt`. -/
theorem isCycleMaxAt_of_eq {σ : Perm (Fin n)} {i : Fin n} (hfix : σ i = i) :
    σ.IsCycleMaxAt i := by
  intro j hij
  have : i = j := hij.eq_of_left hfix
  subst this
  exact le_rfl

/-- Number of pure cycles of `σ` equals the number of moved positions that are maximal in their
cycle. -/
theorem pureCycleCount_eq_card_filter_isCycleMaxAt (σ : Perm (Fin n)) :
    let _ : DecidablePred σ.IsCycleMaxAt := instDecidablePredIsCycleMaxAt σ
    σ.pureCycleCount = (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i ∧ σ.IsCycleMaxAt i).card := by
  rw [pureCycleCount_def, cycleType_def, Multiset.card_map, ← Finset.card_def]
  have hne_of_mem : ∀ c ∈ σ.cycleFactorsFinset, c.support.Nonempty := fun c hc ↦
    (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  refine Finset.card_bij
    (fun c hc ↦ c.support.max' (hne_of_mem c hc)) ?_ ?_ ?_
  · intro c hc
    have hm : c.support.max' (hne_of_mem c hc) ∈ c.support := Finset.max'_mem _ _
    have hc_eq : c = σ.cycleOf (c.support.max' (hne_of_mem c hc)) :=
      (eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc _).mpr hm
    have hmoved : σ (c.support.max' (hne_of_mem c hc)) ≠ c.support.max' (hne_of_mem c hc) := by
      rw [← (mem_cycleFactorsFinset_iff.mp hc).2 _ hm]
      exact mem_support.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmoved, fun j hj ↦ ?_⟩
    have hj_supp : j ∈ (σ.cycleOf (c.support.max' (hne_of_mem c hc))).support :=
      mem_support_cycleOf_iff.mpr ⟨hj, mem_support.mpr hmoved⟩
    rw [← hc_eq] at hj_supp
    exact Finset.le_max' _ j hj_supp
  · intro c₁ hc₁ c₂ hc₂ heq
    have hm₁ := (eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c₁ hc₁ _).mpr
      (Finset.max'_mem c₁.support (hne_of_mem c₁ hc₁))
    have hm₂ := (eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c₂ hc₂ _).mpr
      (Finset.max'_mem c₂.support (hne_of_mem c₂ hc₂))
    rw [hm₁, hm₂, heq]
  · intro i hi
    obtain ⟨_, hmoved, hmax⟩ := Finset.mem_filter.mp hi
    refine ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hmoved), ?_⟩
    have hi_mem : i ∈ (σ.cycleOf i).support := (mem_support_cycleOf_iff' hmoved).mpr SameCycle.rfl
    exact le_antisymm
      (Finset.max'_le _ _ _ fun j hj ↦ hmax j ((mem_support_cycleOf_iff' hmoved).mp hj))
      (Finset.le_max' _ i hi_mem)

/-- Total orbit (cycle) count of `σ` equals the number of positions maximal in their cycle. -/
theorem orbitCount_eq_card_filter_isCycleMaxAt (σ : Perm (Fin n)) :
    let _ : DecidablePred σ.IsCycleMaxAt := instDecidablePredIsCycleMaxAt σ
    TauCeti.orbitCount σ = (Finset.univ.filter σ.IsCycleMaxAt).card := by
  dsimp only
  have hpart :
      (Finset.univ.filter σ.IsCycleMaxAt) =
        (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i ∧ σ.IsCycleMaxAt i) ∪
          σ.fixedPointFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_fixedPointFinset_iff]
    by_cases h : σ i = i
    · exact iff_of_true (isCycleMaxAt_of_eq h) (Or.inr h)
    · simp [h]
  have hdisj :
      _root_.Disjoint (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i ∧ σ.IsCycleMaxAt i)
        σ.fixedPointFinset := by
    rw [Finset.disjoint_left]
    intro i hi hfix
    rw [Finset.mem_filter] at hi
    rw [mem_fixedPointFinset_iff] at hfix
    exact hi.2.1 hfix
  rw [orbitCount_eq_pureCycleCount_add_fixedPointCount, pureCycleCount_eq_card_filter_isCycleMaxAt,
    fixedPointCount_def, hpart, Finset.card_union_of_disjoint hdisj]

end CyclePeaksAndCounts

/-! ### Top-element insertion and inversion table bijection -/

section TopInsertionAndInversionTable

/-- Insert the largest value `Fin.last m` at index `q : Fin (m + 1)` into `e : Perm (Fin m)`. -/
def insertTopAt {m : ℕ} (q : Fin (m + 1)) (e : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := q.insertNth (α := fun _ ↦ Fin (m + 1)) (Fin.last m) (Fin.castSucc ∘ e)
  invFun i :=
    if h : i = Fin.last m then q
    else q.succAbove (e⁻¹ (i.castPred h))
  left_inv i := by
    induction i using q.succAboveCases with
    | x => simp
    | p j => simp [Fin.castSucc_ne_last]
  right_inv i := by
    by_cases h : i = Fin.last m
    · subst h; simp
    · simp [h, Fin.castSucc_castPred]

@[simp, grind =] theorem insertTopAt_apply_same {m : ℕ} (q : Fin (m + 1)) (e : Perm (Fin m)) :
    insertTopAt q e q = Fin.last m :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 1)) q (Fin.last m) (Fin.castSucc ∘ e)

@[simp, grind =] theorem insertTopAt_apply_succAbove {m : ℕ} (q : Fin (m + 1))
    (e : Perm (Fin m)) (j : Fin m) :
    insertTopAt q e (q.succAbove j) = (e j).castSucc :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 1)) q (Fin.last m) (Fin.castSucc ∘ e) j

@[simp, grind =] theorem insertTopAt_symm_last {m : ℕ} (q : Fin (m + 1)) (e : Perm (Fin m)) :
    (insertTopAt q e).symm (Fin.last m) = q := by
  apply (insertTopAt q e).injective
  simp

@[simp, grind =] theorem insertTopAt_inv_last {m : ℕ} (q : Fin (m + 1)) (e : Perm (Fin m)) :
    (insertTopAt q e)⁻¹ (Fin.last m) = q :=
  insertTopAt_symm_last q e

@[simp, grind =] theorem insertTopAt_symm_castSucc {m : ℕ} (q : Fin (m + 1))
    (e : Perm (Fin m)) (v : Fin m) :
    (insertTopAt q e).symm v.castSucc = q.succAbove (e.symm v) := by
  apply (insertTopAt q e).injective
  simp

@[simp, grind =] theorem insertTopAt_inv_castSucc {m : ℕ} (q : Fin (m + 1))
    (e : Perm (Fin m)) (v : Fin m) :
    (insertTopAt q e)⁻¹ v.castSucc = q.succAbove (e⁻¹ v) :=
  insertTopAt_symm_castSucc q e v

/-- Equivalence decomposing `Perm (Fin (m + 1))` into the position of `Fin.last m` and the
relative permutation on `Fin m`. -/
def insertTopEquiv (m : ℕ) : Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) where
  toFun p := insertTopAt p.1 p.2
  invFun π :=
    (π.symm (Fin.last m),
      { toFun j :=
          (π ((π.symm (Fin.last m)).succAbove j)).castPred fun h ↦
            Fin.succAbove_ne (π.symm (Fin.last m)) j
              (π.injective (h.trans (π.apply_symm_apply _).symm))
        invFun v :=
          if hlt : π.symm v.castSucc < π.symm (Fin.last m) then
            (π.symm v.castSucc).castPred (Fin.ne_last_of_lt hlt)
          else
            (π.symm v.castSucc).pred
              (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le _)
                ((Fin.lt_or_lt_of_ne fun h ↦ Fin.castSucc_ne_last v
                  (π.symm.injective h)).resolve_left hlt)))
        left_inv j := by
          apply Fin.succAbove_right_injective (p := π.symm (Fin.last m))
          dsimp only
          have hj_ne : π ((π.symm (Fin.last m)).succAbove j) ≠ Fin.last m := fun h ↦
            Fin.succAbove_ne (π.symm (Fin.last m)) j
              (π.injective (h.trans (π.apply_symm_apply _).symm))
          have hcast :
              π.symm ((π ((π.symm (Fin.last m)).succAbove j)).castPred hj_ne).castSucc =
                (π.symm (Fin.last m)).succAbove j := by
            rw [Fin.castSucc_castPred, π.symm_apply_apply]
          have hne :
              π.symm ((π ((π.symm (Fin.last m)).succAbove j)).castPred hj_ne).castSucc ≠
                π.symm (Fin.last m) := by
            rw [hcast]
            exact Fin.succAbove_ne _ _
          split_ifs with hlt
          · rw [Fin.succAbove_castPred_of_lt _ _ hlt, hcast]
          · rw [Fin.succAbove_pred_of_lt _ _ ((Fin.lt_or_lt_of_ne hne).resolve_left hlt), hcast]
        right_inv v := by
          dsimp only
          have hne : π.symm v.castSucc ≠ π.symm (Fin.last m) := fun h ↦
            Fin.castSucc_ne_last v (π.symm.injective h)
          have h_sa :
              (π.symm (Fin.last m)).succAbove
                  (if hlt : π.symm v.castSucc < π.symm (Fin.last m) then
                    (π.symm v.castSucc).castPred (Fin.ne_last_of_lt hlt)
                  else
                    (π.symm v.castSucc).pred
                      (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le _)
                        ((Fin.lt_or_lt_of_ne hne).resolve_left hlt)))) =
                π.symm v.castSucc := by
            split_ifs with hlt
            · exact Fin.succAbove_castPred_of_lt _ _ hlt
            · exact Fin.succAbove_pred_of_lt _ _ ((Fin.lt_or_lt_of_ne hne).resolve_left hlt)
          apply Fin.castSucc_inj.mp
          rw [Fin.castSucc_castPred, h_sa, π.apply_symm_apply] })
  left_inv := by
    rintro ⟨q, e⟩
    refine Prod.ext (insertTopAt_symm_last q e) ?_
    ext j
    simp [insertTopAt_symm_last]
  right_inv π := by
    refine Equiv.ext fun i ↦ ?_
    induction i using (π.symm (Fin.last m)).succAboveCases with
    | x => simp
    | p j =>
      simp only [insertTopAt_apply_succAbove, Equiv.coe_fn_mk]
      exact Fin.castSucc_castPred _ _

@[simp, grind =] theorem insertTopEquiv_apply (m : ℕ) (q : Fin (m + 1)) (e : Perm (Fin m)) :
    insertTopEquiv m (q, e) = insertTopAt q e := rfl

@[simp, grind =] theorem insertTopEquiv_symm_fst (m : ℕ) (π : Perm (Fin (m + 1))) :
    ((insertTopEquiv m).symm π).1 = π.symm (Fin.last m) := rfl

theorem insertTopAt_last_apply_castSucc {m : ℕ} (e : Perm (Fin m)) (j : Fin m) :
    insertTopAt (Fin.last m) e j.castSucc = (e j).castSucc := by
  simpa [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last j)] using
    insertTopAt_apply_succAbove (Fin.last m) e j

/-- Left-to-right maxima under inserting `Fin.last m` at the last position `Fin.last m`. -/
theorem leftToRightMaxima_insertTopAt_last {m : ℕ} (e : Perm (Fin m)) :
    PaperLib.Equiv.Perm.leftToRightMaxima (insertTopAt (Fin.last m) e) =
      insert (Fin.last m)
        ((PaperLib.Equiv.Perm.leftToRightMaxima e).map Fin.castSuccEmb) := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [Finset.mem_insert]
    refine iff_of_true ?_ (Or.inl rfl)
    rw [PaperLib.Equiv.Perm.mem_leftToRightMaxima, insertTopAt_apply_same]
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj.ne
    rw [insertTopAt_last_apply_castSucc]
    exact Fin.castSucc_lt_last _
  · simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
      Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right,
      PaperLib.Equiv.Perm.mem_leftToRightMaxima]
    constructor
    · intro h j hj
      have := h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
      rwa [insertTopAt_last_apply_castSucc, insertTopAt_last_apply_castSucc,
        Fin.castSucc_lt_castSucc_iff] at this
    · intro h j hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (hj.trans r.castSucc_lt_last).ne
      rw [insertTopAt_last_apply_castSucc, insertTopAt_last_apply_castSucc,
        Fin.castSucc_lt_castSucc_iff]
      exact h k (Fin.castSucc_lt_castSucc_iff.mp hj)

/-- Type-2 descents when inserting `Fin.last m` at the end. -/
theorem descentTwoSet_insertTopAt_last {m : ℕ} (e : Perm (Fin m)) :
    (insertTopAt (Fin.last m) e).descentTwoSet = e.descentTwoSet.map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · exact iff_of_false (not_mem_descentTwoSet_last _) (by simp [Fin.castSucc_ne_last])
  · rw [Finset.mem_map]
    simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
    rw [castSucc_mem_descentTwoSet_iff, leftToRightMaxima_insertTopAt_last]
    simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
      Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
    rw [mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima]
    by_cases hr : (r : ℕ) + 1 < m
    · let r' : Fin m := ⟨(r : ℕ) + 1, hr⟩
      have hr'_cast : r'.castSucc = r.succ := Fin.ext rfl
      rw [← hr'_cast]
      simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hr, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    · have hreq : r.succ = Fin.last m := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_last]
        have := r.isLt
        omega)
      rw [hreq]
      simp [hr]

/-- Type-2 descent count is unchanged when inserting `Fin.last m` at the end. -/
theorem descentTwoCount_insertTopAt_last {m : ℕ} (e : Perm (Fin m)) :
    (insertTopAt (Fin.last m) e).descentTwoCount = e.descentTwoCount := by
  rw [descentTwoCount_def, descentTwoSet_insertTopAt_last, Finset.card_map, ← descentTwoCount_def]

/-- Antirecord count increases by `1` when inserting `Fin.last m` at the end. -/
theorem antirecordCount_insertTopAt_last {m : ℕ} (e : Perm (Fin m)) :
    (insertTopAt (Fin.last m) e).antirecordCount = e.antirecordCount + 1 := by
  have hset :
      (insertTopAt (Fin.last m) e).rightToLeftMinima =
        insert (Fin.last m) (e.rightToLeftMinima.map Fin.castSuccEmb) := by
    ext i
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · exact iff_of_true (last_mem_rightToLeftMinima _) (Finset.mem_insert_self _ _)
    · simp only [mem_rightToLeftMinima_iff, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj,
        exists_eq_right]
      constructor
      · intro h j hj
        have := h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
        rwa [insertTopAt_last_apply_castSucc, insertTopAt_last_apply_castSucc,
          Fin.castSucc_lt_castSucc_iff] at this
      · intro h j hj
        refine Fin.lastCases (fun _ ↦ ?_) (fun k hk ↦ ?_) j hj
        · rw [insertTopAt_last_apply_castSucc, insertTopAt_apply_same]
          exact Fin.castSucc_lt_last _
        · rw [insertTopAt_last_apply_castSucc, insertTopAt_last_apply_castSucc,
            Fin.castSucc_lt_castSucc_iff]
          exact h k (Fin.castSucc_lt_castSucc_iff.mp hk)
  rw [antirecordCount_def, hset, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
    Finset.card_map, ← antirecordCount_def]

/-- Left-to-right maxima under inserting `Fin.last m` at an interior position `k.castSucc`. -/
theorem leftToRightMaxima_insertTopAt_castSucc {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    PaperLib.Equiv.Perm.leftToRightMaxima (insertTopAt k.castSucc e) =
      insert k.castSucc
        (((PaperLib.Equiv.Perm.leftToRightMaxima e).filter fun r : Fin m ↦ r < k).map
          Fin.castSuccEmb) := by
  ext i
  rcases lt_trichotomy i k.castSucc with hik | rfl | hki
  · rw [Finset.mem_insert, Finset.mem_map]
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr (hik.trans (Fin.castSucc_lt_last k)).ne
    have hrk : r < k := Fin.castSucc_lt_castSucc_iff.mp hik
    have hk_not : r.castSucc ≠ k.castSucc := hik.ne
    simp only [hk_not, false_or, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right,
      Finset.mem_filter, hrk, and_true, PaperLib.Equiv.Perm.mem_leftToRightMaxima]
    constructor
    · intro h j hj
      have hjlt : j < k := hj.trans hrk
      have hj_sa : k.castSucc.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hjlt)
      have hr_sa : k.castSucc.succAbove r = r.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ hik
      have hlt := h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
      rw [← hj_sa, ← hr_sa, insertTopAt_apply_succAbove, insertTopAt_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff] at hlt
      exact hlt
    · intro h j hj
      have hj_last : j ≠ Fin.last m :=
        ((hj.trans hik).trans (Fin.castSucc_lt_last k)).ne
      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hj_last
      have hjlt : r' < k := Fin.castSucc_lt_castSucc_iff.mp (hj.trans hik)
      have hj_sa : k.castSucc.succAbove r' = r'.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hjlt)
      have hr_sa : k.castSucc.succAbove r = r.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ hik
      rw [← hj_sa, ← hr_sa, insertTopAt_apply_succAbove, insertTopAt_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff]
      exact h r' (Fin.castSucc_lt_castSucc_iff.mp hj)
  · rw [Finset.mem_insert]
    refine iff_of_true ?_ (Or.inl rfl)
    rw [PaperLib.Equiv.Perm.mem_leftToRightMaxima, insertTopAt_apply_same]
    intro j hj
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr (hj.trans (Fin.castSucc_lt_last k)).ne
    have hr_sa : k.castSucc.succAbove r = r.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ hj
    rw [← hr_sa, insertTopAt_apply_succAbove]
    exact Fin.castSucc_lt_last _
  · have hk_not : i ∉ insert k.castSucc
        (((PaperLib.Equiv.Perm.leftToRightMaxima e).filter fun r : Fin m ↦ r < k).map
          Fin.castSuccEmb) := by
      simp only [Finset.mem_insert, hki.ne', false_or, Finset.mem_map, Finset.mem_filter,
        Fin.coe_castSuccEmb, not_exists, not_and]
      rintro r ⟨_, hr⟩ heq
      rw [← heq, Fin.castSucc_lt_castSucc_iff] at hki
      exact hr.asymm hki
    refine iff_of_false (fun hi ↦ ?_) hk_not
    have hlt := PaperLib.Equiv.Perm.mem_leftToRightMaxima.mp hi k.castSucc hki
    rw [insertTopAt_apply_same] at hlt
    exact (Fin.le_last _).not_gt hlt

/-- Exact step recurrence for `descentTwoSet` under interior top insertion
`insertTopAt k.castSucc e`: a prior type-2 descent `r` survives iff `(r : ℕ) + 1 < (k : ℕ)`
(strictly before `k - 1`), and `k.castSucc` itself becomes a new type-2 descent. -/
theorem descentTwoSet_insertTopAt_castSucc {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    (insertTopAt k.castSucc e).descentTwoSet =
      insert k.castSucc
        ((e.descentTwoSet.filter fun r : Fin m ↦ (r : ℕ) + 1 < (k : ℕ)).map
          Fin.castSuccEmb) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact iff_of_false (not_mem_descentTwoSet_last _) (by simp [(Fin.castSucc_lt_last k).ne'])
  · rw [castSucc_mem_descentTwoSet_iff, leftToRightMaxima_insertTopAt_castSucc]
    simp only [Finset.mem_insert, Fin.castSucc_inj, Finset.mem_map, Finset.mem_filter,
      Fin.coe_castSuccEmb, exists_eq_right]
    rcases lt_trichotomy j k with hjk | heq | hkj
    · have hjk_ne : j ≠ k := hjk.ne
      simp only [hjk_ne, false_or, hjk, and_true]
      by_cases hsucc : (j : ℕ) + 1 < (k : ℕ)
      · have hne_k : j.succ ≠ k.castSucc := by
          intro heq
          have : (j : ℕ) + 1 = (k : ℕ) := congrArg Fin.val heq
          omega
        let j' : Fin m := ⟨(j : ℕ) + 1, hsucc.trans k.isLt⟩
        have hj'eq : j'.castSucc = j.succ := Fin.ext rfl
        have hj'k : j' < k := hsucc
        have hm_eq :
            (∃ r : Fin m, (r ∈ PaperLib.Equiv.Perm.leftToRightMaxima e ∧ r < k) ∧
              r.castSucc = j.succ) ↔
              j' ∈ PaperLib.Equiv.Perm.leftToRightMaxima e := by
          rw [← hj'eq]
          simp [Fin.castSucc_inj, hj'k]
        rw [not_or, and_iff_right hne_k, hm_eq, iff_true_intro hsucc, and_true,
          mem_descentTwoSet_iff_succ_notMem_leftToRightMaxima]
        have hjm : (j : ℕ) + 1 < m := hsucc.trans k.isLt
        constructor
        · rintro ⟨hjrec, hj'not⟩
          exact ⟨hjrec, hjm, hj'not⟩
        · rintro ⟨hjrec, _, hnot⟩
          exact ⟨hjrec, hnot⟩
      · have hsucc_eq : j.succ = k.castSucc := Fin.ext (by
          simp only [Fin.val_succ, Fin.val_castSucc]
          have : (j : ℕ) < (k : ℕ) := hjk
          omega)
        simp [hsucc_eq, hsucc]
    · subst heq
      have hk_not : j.succ ≠ j.castSucc := (@Fin.castSucc_lt_succ m j).ne'
      have hnone :
          ∀ x : Fin m, (∀ i < x, e i < e x) → x < j → x.castSucc ≠ j.succ := by
        intro x _ hxj heqx
        have h1 : (x : ℕ) = (j : ℕ) + 1 := congrArg Fin.val heqx
        have h2 : (x : ℕ) < (j : ℕ) := hxj
        omega
      simp only [PaperLib.Equiv.Perm.mem_leftToRightMaxima, lt_self_iff_false, and_false, or_false,
        not_or, not_exists, not_and, and_imp, true_and, mem_descentTwoSet_iff, isDescentAt_iff,
        add_lt_iff_neg_left, not_lt_zero, iff_true, hk_not]
      exact ⟨not_false, hnone⟩
    · refine iff_of_false ?_ ?_
      · intro h
        rcases h.1 with rfl | ⟨_, hlt⟩
        · exact hkj.ne rfl
        · exact hkj.asymm hlt
      · rintro (heq | ⟨_, hlt⟩)
        · exact hkj.ne' heq
        · have : (k : ℕ) < (j : ℕ) := hkj
          omega

/-- Step recurrence for `descentTwoCount` under interior top insertion. -/
theorem descentTwoCount_insertTopAt_castSucc {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    (insertTopAt k.castSucc e).descentTwoCount =
      (e.descentTwoSet.filter fun r : Fin m ↦ (r : ℕ) + 1 < (k : ℕ)).card + 1 := by
  have hk_not :
      k.castSucc ∉
        ((e.descentTwoSet.filter fun r : Fin m ↦ (r : ℕ) + 1 < (k : ℕ)).map
          Fin.castSuccEmb) := by
    simp only [Finset.mem_map, Finset.mem_filter, Fin.coe_castSuccEmb, not_exists, not_and]
    rintro r ⟨_, hr⟩ heq
    have h1 : (r : ℕ) = (k : ℕ) := congrArg Fin.val (Fin.castSucc_inj.mp heq)
    omega
  rw [descentTwoCount_def, descentTwoSet_insertTopAt_castSucc,
    Finset.card_insert_of_notMem hk_not, Finset.card_map]

/-- Right-to-left minimum positions under interior top insertion `insertTopAt k.castSucc e`. -/
theorem rightToLeftMinima_insertTopAt_castSucc {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    (insertTopAt k.castSucc e).rightToLeftMinima =
      e.rightToLeftMinima.map ⟨k.castSucc.succAbove, Fin.succAbove_right_injective⟩ := by
  ext i
  induction i using k.castSucc.succAboveCases with
  | x =>
    have hnot_map : k.castSucc ∉ e.rightToLeftMinima.map
        ⟨k.castSucc.succAbove, Fin.succAbove_right_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro r _ hr
      exact Fin.succAbove_ne k.castSucc r hr
    refine iff_of_false ?_ hnot_map
    intro hi
    rw [mem_rightToLeftMinima_iff] at hi
    have hlt := hi (Fin.last m) (Fin.castSucc_lt_last k)
    have hlast_ne : Fin.last m ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hlast_ne
    rw [← hr, insertTopAt_apply_succAbove, insertTopAt_apply_same] at hlt
    exact (Fin.castSucc_lt_last (e r)).not_gt hlt
  | p r =>
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succAbove_right_inj,
      exists_eq_right, mem_rightToLeftMinima_iff]
    constructor
    · intro h r' hr'
      have hlt := h (k.castSucc.succAbove r')
        (Fin.succAbove_lt_succAbove_iff.mpr hr')
      rwa [insertTopAt_apply_succAbove, insertTopAt_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff] at hlt
    · intro h j hj
      induction j using k.castSucc.succAboveCases with
      | x =>
        rw [insertTopAt_apply_succAbove, insertTopAt_apply_same]
        exact Fin.castSucc_lt_last _
      | p r' =>
        have hr' : r < r' := Fin.succAbove_lt_succAbove_iff.mp hj
        rw [insertTopAt_apply_succAbove, insertTopAt_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff]
        exact h r' hr'

/-- Antirecord count is unchanged under interior top insertion `insertTopAt k.castSucc e`. -/
theorem antirecordCount_insertTopAt_castSucc {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    (insertTopAt k.castSucc e).antirecordCount = e.antirecordCount := by
  rw [antirecordCount_def, rightToLeftMinima_insertTopAt_castSucc, Finset.card_map,
    ← antirecordCount_def]

/-- Map a permutation `π : Perm (Fin n)` to its subdiagonal inversion sequence
`i ↦ #{j < i | π⁻¹ j < π⁻¹ i}`. -/
def toInversionSeq {n : ℕ} (π : Perm (Fin n)) : Combinatorics.InversionSequence n :=
  fun i ↦
    ⟨(Finset.univ.filter fun j : Fin n ↦ j < i ∧ π⁻¹ j < π⁻¹ i).card, by
      have hsub : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ π⁻¹ j < π⁻¹ i) ⊆ Finset.Iio i :=
        fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2.1
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      exact Nat.lt_succ_of_le hcard⟩

theorem toInversionSeq_insertTopAt_last {m : ℕ} (q : Fin (m + 1)) (e : Perm (Fin m)) :
    (toInversionSeq (insertTopAt q e) (Fin.last m) : ℕ) = (q : ℕ) := by
  rw [toInversionSeq, Fin.val_mk]
  have heq :
      (Finset.univ.filter fun j : Fin (m + 1) ↦
          j < Fin.last m ∧ (insertTopAt q e)⁻¹ j < (insertTopAt q e)⁻¹ (Fin.last m)) =
        (Finset.Iio q).map (insertTopAt q e).toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_Iio,
      Equiv.toEmbedding_apply]
    rw [insertTopAt_inv_last]
    constructor
    · rintro ⟨_, hq⟩
      exact ⟨(insertTopAt q e)⁻¹ j, hq, (insertTopAt q e).apply_symm_apply j⟩
    · rintro ⟨p, hpq, rfl⟩
      have hne : insertTopAt q e p ≠ Fin.last m := fun h ↦
        hpq.ne (by simpa [insertTopAt_inv_last] using congrArg (⇑(insertTopAt q e)⁻¹) h)
      exact ⟨hne.lt_of_le (Fin.le_last _), by simpa using hpq⟩
  rw [heq, Finset.card_map, Fin.card_Iio]

theorem toInversionSeq_insertTopAt_castSucc {m : ℕ} (q : Fin (m + 1)) (e : Perm (Fin m))
    (i : Fin m) :
    (toInversionSeq (insertTopAt q e) i.castSucc : ℕ) = (toInversionSeq e i : ℕ) := by
  rw [toInversionSeq, toInversionSeq, Fin.val_mk, Fin.val_mk]
  have heq :
      (Finset.univ.filter fun j : Fin (m + 1) ↦
          j < i.castSucc ∧ (insertTopAt q e)⁻¹ j < (insertTopAt q e)⁻¹ i.castSucc) =
        (Finset.univ.filter fun j : Fin m ↦ j < i ∧ e⁻¹ j < e⁻¹ i).map Fin.castSuccEmb := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · rintro ⟨hrlt, hinv⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (hrlt.trans (Fin.castSucc_lt_last i)).ne
      rw [insertTopAt_inv_castSucc, insertTopAt_inv_castSucc,
        Fin.succAbove_lt_succAbove_iff] at hinv
      exact ⟨j, ⟨Fin.castSucc_lt_castSucc_iff.mp hrlt, hinv⟩, rfl⟩
    · rintro ⟨j, ⟨hji, hinv⟩, rfl⟩
      rw [insertTopAt_inv_castSucc, insertTopAt_inv_castSucc, Fin.succAbove_lt_succAbove_iff]
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hji, hinv⟩
  rw [heq, Finset.card_map]

/-- Reconstruct a permutation `Perm (Fin n)` recursively from an inversion sequence
`Combinatorics.InversionSequence n` via `insertTopAt`. -/
def fromInversionSeq : ∀ {n : ℕ}, Combinatorics.InversionSequence n → Perm (Fin n)
  | 0, _ => 1
  | m + 1, s =>
    insertTopAt ((s (Fin.last m)).cast (by simp))
      (fromInversionSeq (fun i : Fin m ↦ s i.castSucc))

theorem fromInversionSeq_toInversionSeq {n : ℕ} (π : Perm (Fin n)) :
    fromInversionSeq (toInversionSeq π) = π := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hdecomp := (insertTopEquiv m).apply_symm_apply π
    set q : Fin (m + 1) := ((insertTopEquiv m).symm π).1
    set e : Perm (Fin m) := ((insertTopEquiv m).symm π).2
    have hπ : π = insertTopAt q e := by
      rw [← hdecomp]
      exact (insertTopEquiv_apply m q e).symm
    have hlast : (toInversionSeq π (Fin.last m)).cast (by simp) = q := by
      apply Fin.ext
      rw [Fin.val_cast, hπ, toInversionSeq_insertTopAt_last]
    have hinit : (fun i : Fin m ↦ toInversionSeq π i.castSucc) = toInversionSeq e := by
      funext i
      apply Fin.ext
      rw [hπ, toInversionSeq_insertTopAt_castSucc]
    rw [fromInversionSeq, hlast, hinit, ih e, ← hπ]

theorem toInversionSeq_fromInversionSeq {n : ℕ} (s : Combinatorics.InversionSequence n) :
    toInversionSeq (fromInversionSeq s) = s := by
  induction n with
  | zero =>
    funext i
    exact i.elim0
  | succ m ih =>
    funext i
    let q : Fin (m + 1) := (s (Fin.last m)).cast (by simp)
    let s' : Combinatorics.InversionSequence m := fun j ↦ s j.castSucc
    have hstep : fromInversionSeq s = insertTopAt q (fromInversionSeq s') := rfl
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · apply Fin.ext
      rw [hstep, toInversionSeq_insertTopAt_last]
      rfl
    · apply Fin.ext
      rw [hstep, toInversionSeq_insertTopAt_castSucc, ih s']

/-- Canonical bijection between permutations `Perm (Fin n)` and subdiagonal inversion
sequences `Combinatorics.InversionSequence n`. -/
def inversionTableEquiv (n : ℕ) : Perm (Fin n) ≃ Combinatorics.InversionSequence n where
  toFun := toInversionSeq
  invFun := fromInversionSeq
  left_inv := fromInversionSeq_toInversionSeq
  right_inv := toInversionSeq_fromInversionSeq

/-- Entrywise cardinality formula for `inversionTableEquiv`. -/
theorem val_inversionTableEquiv_apply {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    ((inversionTableEquiv n π) i : ℕ) =
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ π⁻¹ j < π⁻¹ i).card := rfl

/-- Recursive top-insertion formula for the inverse map `(inversionTableEquiv (m + 1)).symm`. -/
theorem inversionTableEquiv_symm_succ {m : ℕ} (s : Combinatorics.InversionSequence (m + 1)) :
    (inversionTableEquiv (m + 1)).symm s =
      insertTopAt ((s (Fin.last m)).cast (by simp))
        ((inversionTableEquiv m).symm (fun i : Fin m ↦ s i.castSucc)) := rfl

end TopInsertionAndInversionTable

/-! ### Concrete witness on `Fin 7` -/

section SampleWitnesses

private def samplePerm6571423 : Perm (Fin 7) where
  toFun := ![5, 4, 6, 0, 3, 1, 2]
  invFun := ![3, 5, 6, 4, 1, 0, 2]
  left_inv := by decide
  right_inv := by decide

/-- Existence of a derangement on `Fin 7` simultaneously having `2` type-2 descents, `2` pure
excedances, `2` pure drops, and `2` exclusive antirecord cycle peaks. -/
theorem exists_record_pure_ear_witness :
    ∃ π : Perm (Fin 7),
      π.descentTwoCount = 2 ∧ π.pureExcedanceCount = 2 ∧ π.pureDropCount = 2 ∧
        π.earCount = 2 ∧ π.fixedPointCount = 0 :=
  ⟨samplePerm6571423, by decide, by decide, by decide, by decide, by decide⟩

end SampleWitnesses

end Equiv.Perm
