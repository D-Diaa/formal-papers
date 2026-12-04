module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Boundary-Safe Multivariate Unit-Cube Grid Partitions

Boundary-safe partitions of the unit hypercube $[0, 1]^\iota$ into closed-left initial coordinate
cells $[0, 1/m]$ and half-open interior cells $((j-1)/m, j/m]$ for $1 < j \le m$, avoiding
boundary loss at $x_k = 0$.

## Main declarations

* `ProbabilityTheory.unitCoordCell`, `ProbabilityTheory.unitCoordCell_def`,
  `ProbabilityTheory.mem_unitCoordCell_iff`, `ProbabilityTheory.measurableSet_unitCoordCell`,
  `ProbabilityTheory.unitCoordCell_subset_Icc_zero_one`: 1D boundary-safe grid cell on $[0, 1]$.
* `ProbabilityTheory.unitCoordIndex`, `ProbabilityTheory.unitCoordIndex_def`,
  `ProbabilityTheory.unitCoordIndex_apply`, `ProbabilityTheory.unitCoordIndex_mono`,
  `ProbabilityTheory.one_le_unitCoordIndex`, `ProbabilityTheory.unitCoordIndex_le`,
  `ProbabilityTheory.mem_unitCoordCell_iff_unitCoordIndex_eq_of_one_le`,
  `ProbabilityTheory.mem_unitCoordCell_iff_unitCoordIndex_eq`,
  `ProbabilityTheory.unitCoordCell_inter_Ioi`, `ProbabilityTheory.unitCoordCell_ae_eq_Ioc`:
  monotone bin index `max 1 ⌈x * m⌉`, exact partition equivalence on $[0, 1]$, and Lebesgue
  a.e. agreement with `((j - 1)/m, j/m]`.
* `ProbabilityTheory.unitCubePi`, `ProbabilityTheory.unitCubePi_def`,
  `ProbabilityTheory.mem_unitCubePi_iff`, `ProbabilityTheory.measurableSet_unitCubePi`,
  `ProbabilityTheory.unitGridCell`, `ProbabilityTheory.unitGridCell_def`,
  `ProbabilityTheory.mem_unitGridCell_iff`, `ProbabilityTheory.measurableSet_unitGridCell`,
  `ProbabilityTheory.unitGridIndex`, `ProbabilityTheory.unitGridIndex_def`,
  `ProbabilityTheory.unitGridIndex_apply`, `ProbabilityTheory.unitGridIndex_mono`,
  `ProbabilityTheory.mem_unitGridCell_iff_unitGridIndex_eq_of_one_le`,
  `ProbabilityTheory.unitGridCell_inter_pi_Ioc`: multivariate unit hypercube, grid cells,
  monotone grid index map, and open-left agreement on $(0, 1]^\iota$.
* `ProbabilityTheory.gridLatticeBox`, `ProbabilityTheory.gridLatticeBox_def`,
  `ProbabilityTheory.mem_gridLatticeBox_iff`, `ProbabilityTheory.unitGridIndex_mem_gridLatticeBox`,
  `ProbabilityTheory.unitGridCell_subset_unitCubePi`,
  `ProbabilityTheory.mem_unitGridCell_iff_unitGridIndex_eq`,
  `ProbabilityTheory.disjoint_unitGridCell`, `ProbabilityTheory.iUnion_unitGridCell_eq_unitCubePi`,
  `ProbabilityTheory.unitGridCell_ae_eq_pi_Ioc`: finite index lattice box, pairwise disjointness,
  exact cover of $[0, 1]^\iota$, and product-Lebesgue a.e. equality with open-left cells.
-/

public section

namespace ProbabilityTheory

section UnitGridPartition

/-- Coordinate cell on `[0, 1]` with `m` bins: closed `[0, 1/m]` for `j ≤ 1` and half-open
`((j - 1) / m, j / m]` for `1 < j`. -/
noncomputable def unitCoordCell (m : ℕ) (j : ℤ) : Set ℝ :=
  if j ≤ 1 then Set.Icc 0 (1 / (m : ℝ)) else Set.Ioc (((j : ℝ) - 1) / (m : ℝ)) ((j : ℝ) / (m : ℝ))

/-- Definitional expansion of `unitCoordCell`. -/
theorem unitCoordCell_def (m : ℕ) (j : ℤ) :
    unitCoordCell m j =
      if j ≤ 1 then Set.Icc 0 (1 / (m : ℝ))
      else Set.Ioc (((j : ℝ) - 1) / (m : ℝ)) ((j : ℝ) / (m : ℝ)) := by
  rfl

/-- Membership characterization of `unitCoordCell m j`. -/
theorem mem_unitCoordCell_iff (m : ℕ) (j : ℤ) (x : ℝ) :
    x ∈ unitCoordCell m j ↔
      if j ≤ 1 then 0 ≤ x ∧ x ≤ (m : ℝ)⁻¹
      else ((j : ℝ) - 1) / (m : ℝ) < x ∧ x ≤ (j : ℝ) / (m : ℝ) := by
  rw [unitCoordCell_def]; split_ifs <;> simp only [Set.mem_Icc, Set.mem_Ioc, one_div]

@[simp, grind =] theorem mem_unitCoordCell_of_le_one {m : ℕ} {j : ℤ} (hj : j ≤ 1) {x : ℝ} :
    x ∈ unitCoordCell m j ↔ 0 ≤ x ∧ x ≤ (m : ℝ)⁻¹ := by
  rw [mem_unitCoordCell_iff, ite_eq_left hj]

@[simp, grind =] theorem mem_unitCoordCell_of_one_lt {m : ℕ} {j : ℤ} (hj : 1 < j) {x : ℝ} :
    x ∈ unitCoordCell m j ↔ ((j : ℝ) - 1) / (m : ℝ) < x ∧ x ≤ (j : ℝ) / (m : ℝ) := by
  rw [mem_unitCoordCell_iff, ite_eq_right (not_le_of_gt hj)]

/-- Measurability of `unitCoordCell m j`. -/
theorem measurableSet_unitCoordCell (m : ℕ) (j : ℤ) : MeasurableSet (unitCoordCell m j) := by
  rw [unitCoordCell_def]; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

/-- For `0 < m` and `1 ≤ j ≤ m`, `unitCoordCell m j` is a subset of `Set.Icc 0 1`. -/
theorem unitCoordCell_subset_Icc_zero_one {m : ℕ} (hm : 0 < m) {j : ℤ}
    (hj1 : 1 ≤ j) (hjm : j ≤ (m : ℤ)) : unitCoordCell m j ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [mem_unitCoordCell_iff] at hx
  split_ifs at hx with hj
  · exact ⟨hx.1, hx.2.trans (inv_le_one_of_one_le₀ hm_ge1)⟩
  · have hj0 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
    refine ⟨?_, ?_⟩
    · exact le_trans (div_nonneg hj0 hm_pos.le) hx.1.le
    · exact hx.2.trans ((div_le_one hm_pos).mpr hjm')

/-- Grid bin index `max 1 ⌈x * m⌉` assigning `x ∈ [0, 1]` to its cell in `{1, ..., m}`. -/
noncomputable def unitCoordIndex (m : ℕ) (x : ℝ) : ℤ := max 1 ⌈x * (m : ℝ)⌉

/-- Definitional expansion of `unitCoordIndex`. -/
theorem unitCoordIndex_def (m : ℕ) : unitCoordIndex m = fun x ↦ max 1 ⌈x * (m : ℝ)⌉ := by
  rfl

/-- Pointwise evaluation of `unitCoordIndex`. -/
theorem unitCoordIndex_apply (m : ℕ) (x : ℝ) : unitCoordIndex m x = max 1 ⌈x * (m : ℝ)⌉ := by
  rfl

@[simp, grind =] theorem unitCoordIndex_zero_bins (x : ℝ) : unitCoordIndex 0 x = 1 := by
  simp only [unitCoordIndex_apply, Nat.cast_zero, mul_zero, Int.ceil_zero, max_eq_left_iff,
    zero_le_one]

@[simp, grind =] theorem unitCoordIndex_of_nonpos (m : ℕ) {x : ℝ} (hx : x ≤ 0) :
    unitCoordIndex m x = 1 := by
  rw [unitCoordIndex_apply, max_eq_left_iff]
  exact Int.ceil_le.mpr (by simpa only [Int.cast_one] using
    (mul_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg m)).trans zero_le_one)

/-- Monotonicity of `unitCoordIndex m` on `ℝ`. -/
theorem unitCoordIndex_mono (m : ℕ) : Monotone (unitCoordIndex m) := fun _ _ hxy ↦
  max_le_max le_rfl (Int.ceil_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg m)))

/-- Lower bound `1 ≤ unitCoordIndex m x`. -/
theorem one_le_unitCoordIndex (m : ℕ) (x : ℝ) : 1 ≤ unitCoordIndex m x := le_max_left 1 _

/-- Upper bound `unitCoordIndex m x ≤ m` for `0 < m` and `x ≤ 1`. -/
theorem unitCoordIndex_le {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ≤ 1) :
    unitCoordIndex m x ≤ (m : ℤ) := by
  rw [unitCoordIndex_apply]
  refine max_le (by exact_mod_cast hm) (Int.ceil_le.mpr ?_)
  simpa only [Int.cast_natCast, one_mul] using mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m)

/-- Cell membership on `[0, 1]` is equivalent to `unitCoordIndex m x = j` for `1 ≤ j`. -/
theorem mem_unitCoordCell_iff_unitCoordIndex_eq_of_one_le {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {j : ℤ} (hj : 1 ≤ j) :
    x ∈ unitCoordCell m j ↔ unitCoordIndex m x = j := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le hj with rfl | hj1
  · rw [mem_unitCoordCell_of_le_one le_rfl, unitCoordIndex_apply]
    simp only [hx.1, true_and, max_eq_left_iff, Int.ceil_le, Int.cast_one]
    rw [← one_div, le_div_iff₀ hm_pos, mul_comm]
  · rw [mem_unitCoordCell_of_one_lt hj1, unitCoordIndex_apply]
    have h1 : ((j - 1 : ℤ) : ℝ) < x * m ↔ j ≤ ⌈x * m⌉ := by
      rw [← Int.lt_ceil]; omega
    have h2 : x * m ≤ (j : ℝ) ↔ ⌈x * m⌉ ≤ j := Int.ceil_le.symm
    rw [div_lt_iff₀ hm_pos, le_div_iff₀ hm_pos]
    have hcast : ((j - 1 : ℤ) : ℝ) = (j : ℝ) - 1 := by push_cast; rfl
    rw [← hcast, h1, h2]
    constructor
    · rintro ⟨hle1, hle2⟩
      have heq : ⌈x * m⌉ = j := le_antisymm hle2 hle1
      rw [heq, max_eq_right hj1.le]
    · intro hmax
      have hne : (1 : ℤ) ≠ j := hj1.ne
      rcases max_choice 1 ⌈x * m⌉ with h | h
      · exact absurd (h.symm.trans hmax) hne
      · have heq : ⌈x * m⌉ = j := h.symm.trans hmax
        exact ⟨heq.ge, heq.le⟩

/-- Cell membership on `[0, 1]` is equivalent to `unitCoordIndex m x = j` for `j ∈ [1, m]`. -/
theorem mem_unitCoordCell_iff_unitCoordIndex_eq {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {j : ℤ} (hj : j ∈ Finset.Icc (1 : ℤ) (m : ℤ)) :
    x ∈ unitCoordCell m j ↔ unitCoordIndex m x = j :=
  mem_unitCoordCell_iff_unitCoordIndex_eq_of_one_le hm hx (Finset.mem_Icc.mp hj).1

/-- Agreement of `unitCoordCell m j` with the open-left cell `((j - 1)/m, j/m]` on `(0, ∞)`. -/
theorem unitCoordCell_inter_Ioi {m : ℕ} {j : ℤ} (hj : 1 ≤ j) :
    unitCoordCell m j ∩ Set.Ioi 0 =
      Set.Ioc (((j : ℝ) - 1) / (m : ℝ)) ((j : ℝ) / (m : ℝ)) := by
  rcases eq_or_lt_of_le hj with rfl | hj1
  · ext x
    simp only [Set.mem_inter_iff, mem_unitCoordCell_of_le_one le_rfl, Set.mem_Ioi, Set.mem_Ioc,
      Int.cast_one, sub_self, zero_div, one_div]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
  · ext x
    simp only [Set.mem_inter_iff, mem_unitCoordCell_of_one_lt hj1, Set.mem_Ioi, Set.mem_Ioc]
    refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, lt_of_le_of_lt ?_ h.1⟩⟩
    have hj0 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    exact div_nonneg hj0 (Nat.cast_nonneg m)

/-- Lebesgue a.e. equality between `unitCoordCell m j` and the open-left cell `((j-1)/m, j/m]`. -/
theorem unitCoordCell_ae_eq_Ioc {m : ℕ} {j : ℤ} (hj : 1 ≤ j) :
    (unitCoordCell m j : Set ℝ) =ᵐ[MeasureTheory.volume]
      Set.Ioc (((j : ℝ) - 1) / (m : ℝ)) ((j : ℝ) / (m : ℝ)) := by
  rcases eq_or_lt_of_le hj with rfl | hj1
  · rw [unitCoordCell_def, ite_eq_left le_rfl]
    simpa only [Int.cast_one, sub_self, zero_div] using
      (MeasureTheory.Ioc_ae_eq_Icc (μ := MeasureTheory.volume) (a := (0 : ℝ))
        (b := 1 / (m : ℝ))).symm
  · rw [unitCoordCell_def, ite_eq_right (not_le_of_gt hj1)]

section MultivariateGrid
variable {ι : Type*}

/-- The unit hypercube `[0, 1]^ι` in `ι → ℝ`. -/
noncomputable def unitCubePi (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional expansion of `unitCubePi`. -/
theorem unitCubePi_def (ι : Type*) : unitCubePi ι = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  rfl

@[simp, grind =] theorem mem_unitCubePi_iff {x : ι → ℝ} :
    x ∈ unitCubePi ι ↔ ∀ k, 0 ≤ x k ∧ x k ≤ 1 := by
  simp only [unitCubePi_def, Set.mem_univ_pi, Set.mem_Icc]

/-- Measurability of `unitCubePi ι` for countable `ι`. -/
theorem measurableSet_unitCubePi [Countable ι] : MeasurableSet (unitCubePi ι) := by
  rw [unitCubePi_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Multivariate grid cell indexed by `j : ι → ℤ` with resolution `J : ι → ℕ`. -/
noncomputable def unitGridCell (J : ι → ℕ) (j : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi fun k ↦ unitCoordCell (J k) (j k)

/-- Definitional expansion of `unitGridCell`. -/
theorem unitGridCell_def (J : ι → ℕ) (j : ι → ℤ) :
    unitGridCell J j = Set.univ.pi fun k ↦ unitCoordCell (J k) (j k) := by
  rfl

@[simp, grind =] theorem mem_unitGridCell_iff {J : ι → ℕ} {j : ι → ℤ} {x : ι → ℝ} :
    x ∈ unitGridCell J j ↔ ∀ k, x k ∈ unitCoordCell (J k) (j k) := by
  simp only [unitGridCell_def, Set.mem_univ_pi]

/-- Measurability of `unitGridCell J j` for countable `ι`. -/
theorem measurableSet_unitGridCell [Countable ι] (J : ι → ℕ) (j : ι → ℤ) :
    MeasurableSet (unitGridCell J j) := by
  rw [unitGridCell_def]
  exact MeasurableSet.univ_pi fun k ↦ measurableSet_unitCoordCell (J k) (j k)

/-- Multivariate grid index `k ↦ unitCoordIndex (J k) (x k)`. -/
noncomputable def unitGridIndex (J : ι → ℕ) (x : ι → ℝ) : ι → ℤ :=
  fun k ↦ unitCoordIndex (J k) (x k)

/-- Definitional expansion of `unitGridIndex`. -/
theorem unitGridIndex_def (J : ι → ℕ) (x : ι → ℝ) :
    unitGridIndex J x = fun k ↦ unitCoordIndex (J k) (x k) := by
  rfl

@[simp, grind =] theorem unitGridIndex_apply (J : ι → ℕ) (x : ι → ℝ) (k : ι) :
    unitGridIndex J x k = unitCoordIndex (J k) (x k) := by
  rfl

/-- Coordinatewise monotonicity of `unitGridIndex J`. -/
theorem unitGridIndex_mono (J : ι → ℕ) : Monotone (unitGridIndex J) := fun _ _ hxy k ↦
  unitCoordIndex_mono (J k) (hxy k)

/-- For `∀ k, 0 < J k`, `x ∈ unitCubePi ι`, and `∀ k, 1 ≤ j k`, cell membership equals
`unitGridIndex J x = j`. -/
theorem mem_unitGridCell_iff_unitGridIndex_eq_of_one_le {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {x : ι → ℝ} (hx : x ∈ unitCubePi ι) {j : ι → ℤ} (hj : ∀ k, 1 ≤ j k) :
    x ∈ unitGridCell J j ↔ unitGridIndex J x = j := by
  rw [mem_unitGridCell_iff, funext_iff]
  rw [mem_unitCubePi_iff] at hx
  exact forall_congr' fun k ↦
    mem_unitCoordCell_iff_unitCoordIndex_eq_of_one_le (hJ k) (hx k) (hj k)

/-- Agreement of `unitGridCell J j` with the product of open-left cells on `(0, 1]^ι`. -/
theorem unitGridCell_inter_pi_Ioc {J : ι → ℕ} {j : ι → ℤ} (hj : ∀ k, 1 ≤ j k) {x : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1) :
    x ∈ unitGridCell J j ↔
      ∀ k, ((j k : ℝ) - 1) / (J k : ℝ) < x k ∧ x k ≤ (j k : ℝ) / (J k : ℝ) := by
  rw [mem_unitGridCell_iff]
  refine forall_congr' fun k ↦ ?_
  have hxk : x k ∈ Set.Ioi (0 : ℝ) := (hx k (Set.mem_univ k)).1
  have hmem : x k ∈ unitCoordCell (J k) (j k) ↔ x k ∈ unitCoordCell (J k) (j k) ∩ Set.Ioi 0 :=
    ⟨fun h ↦ ⟨h, hxk⟩, fun h ↦ h.1⟩
  rw [hmem, unitCoordCell_inter_Ioi (hj k), Set.mem_Ioc]

end MultivariateGrid

section FiniteGrid
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite lattice box `∏ k, {1, ..., J k}` of grid indices in `ι → ℤ`. -/
def gridLatticeBox (J : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc 1 (J k : ℤ)

/-- Definitional expansion of `gridLatticeBox`. -/
theorem gridLatticeBox_def (J : ι → ℕ) :
    gridLatticeBox J = Fintype.piFinset fun k ↦ Finset.Icc 1 (J k : ℤ) := by
  rfl

@[simp, grind =] theorem mem_gridLatticeBox_iff {J : ι → ℕ} {j : ι → ℤ} :
    j ∈ gridLatticeBox J ↔ ∀ k, 1 ≤ j k ∧ j k ≤ (J k : ℤ) := by
  simp only [gridLatticeBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- For `∀ k, 0 < J k`, `unitGridIndex J x ∈ gridLatticeBox J` whenever `x ∈ unitCubePi ι`. -/
theorem unitGridIndex_mem_gridLatticeBox {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {x : ι → ℝ} (hx : x ∈ unitCubePi ι) : unitGridIndex J x ∈ gridLatticeBox J := by
  rw [mem_gridLatticeBox_iff]
  rw [mem_unitCubePi_iff] at hx
  intro k
  exact ⟨one_le_unitCoordIndex (J k) (x k), unitCoordIndex_le (hJ k) (hx k).2⟩

/-- For `∀ k, 0 < J k` and `j ∈ gridLatticeBox J`, `unitGridCell J j ⊆ unitCubePi ι`. -/
theorem unitGridCell_subset_unitCubePi {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {j : ι → ℤ} (hj : j ∈ gridLatticeBox J) : unitGridCell J j ⊆ unitCubePi ι := by
  intro x hx
  rw [mem_unitGridCell_iff] at hx
  rw [mem_gridLatticeBox_iff] at hj
  rw [mem_unitCubePi_iff]
  intro k
  exact unitCoordCell_subset_Icc_zero_one (hJ k) (hj k).1 (hj k).2 (hx k)

/-- On `unitCubePi ι`, `x ∈ unitGridCell J j ↔ unitGridIndex J x = j` for `j ∈ gridLatticeBox J`.
-/
theorem mem_unitGridCell_iff_unitGridIndex_eq {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {x : ι → ℝ} (hx : x ∈ unitCubePi ι) {j : ι → ℤ} (hj : j ∈ gridLatticeBox J) :
    x ∈ unitGridCell J j ↔ unitGridIndex J x = j :=
  mem_unitGridCell_iff_unitGridIndex_eq_of_one_le hJ hx
    (fun k ↦ (mem_gridLatticeBox_iff.mp hj k).1)

/-- Distinct grid indices `j₁ ≠ j₂` in `gridLatticeBox J` define disjoint cells when
`∀ k, 0 < J k`. -/
theorem disjoint_unitGridCell {J : ι → ℕ} (hJ : ∀ k, 0 < J k)
    {j₁ j₂ : ι → ℤ} (hj₁ : j₁ ∈ gridLatticeBox J) (hj₂ : j₂ ∈ gridLatticeBox J)
    (hne : j₁ ≠ j₂) : Disjoint (unitGridCell J j₁) (unitGridCell J j₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hx : x ∈ unitCubePi ι := unitGridCell_subset_unitCubePi hJ hj₁ hx₁
  have h1 := (mem_unitGridCell_iff_unitGridIndex_eq hJ hx hj₁).mp hx₁
  have h2 := (mem_unitGridCell_iff_unitGridIndex_eq hJ hx hj₂).mp hx₂
  exact hne (h1.symm.trans h2)

/-- Full boundary-safe coverage: `⋃ j ∈ gridLatticeBox J, unitGridCell J j = unitCubePi ι`. -/
theorem iUnion_unitGridCell_eq_unitCubePi {J : ι → ℕ} (hJ : ∀ k, 0 < J k) :
    ⋃ j ∈ gridLatticeBox J, unitGridCell J j = unitCubePi ι := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ unitGridCell_subset_unitCubePi hJ hj hx, fun hx ↦ ?_⟩
  have hmem := unitGridIndex_mem_gridLatticeBox hJ hx
  exact ⟨unitGridIndex J x, hmem,
    (mem_unitGridCell_iff_unitGridIndex_eq hJ hx hmem).mpr rfl⟩

end FiniteGrid

section
variable {ι : Type*} [Fintype ι]

/-- Multivariate Lebesgue a.e. equality between `unitGridCell J j` and the product of open-left
cells when `∀ k, 1 ≤ j k`. -/
theorem unitGridCell_ae_eq_pi_Ioc {J : ι → ℕ} {j : ι → ℤ} (hj : ∀ k, 1 ≤ j k) :
    (unitGridCell J j : Set (ι → ℝ)) =ᵐ[MeasureTheory.volume]
      Set.univ.pi fun k ↦ Set.Ioc (((j k : ℝ) - 1) / (J k : ℝ)) ((j k : ℝ) / (J k : ℝ)) := by
  classical
  have hnull : ∀ k : ι,
      MeasureTheory.volume {x : ι → ℝ | x k = 0} = (0 : ENNReal) := fun k ↦ by
    have hset : {x : ι → ℝ | x k = 0} =
        Set.univ.pi (Function.update (fun _ : ι ↦ (Set.univ : Set ℝ)) k {0}) := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_univ_pi]
      constructor
      · intro hx i
        by_cases hik : i = k
        · subst hik; simpa only [Function.update_self, Set.mem_singleton_iff] using hx
        · simp only [Function.update_of_ne hik, Set.mem_univ]
      · intro hx
        simpa only [Function.update_self, Set.mem_singleton_iff] using hx k
    rw [hset, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [Function.update_self, Real.volume_singleton]
  have hdiffL :
      (unitGridCell J j \
        (Set.univ.pi fun k ↦ Set.Ioc (((j k : ℝ) - 1) / (J k : ℝ)) ((j k : ℝ) / (J k : ℝ)))) ⊆
        ⋃ k : ι, {x : ι → ℝ | x k = 0} := by
    intro x hx
    rw [Set.mem_sdiff] at hx
    rcases hx with ⟨hL, hR⟩
    simp only [mem_unitGridCell_iff, Set.mem_univ_pi, Set.mem_Ioc, not_forall] at hL hR
    obtain ⟨k, hk⟩ := hR
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hLk := hL k
    rw [mem_unitCoordCell_iff] at hLk
    split_ifs at hLk with hjk
    · have hjk1 : j k = 1 := le_antisymm hjk (hj k)
      rw [hjk1, Int.cast_one, sub_self, zero_div, one_div] at hk
      have hnot : ¬ (0 < x k) := fun hpos ↦ hk ⟨hpos, hLk.2⟩
      exact le_antisymm (not_lt.mp hnot) hLk.1
    · exact False.elim (hk hLk)
  have hdiffR :
      ((Set.univ.pi fun k ↦ Set.Ioc (((j k : ℝ) - 1) / (J k : ℝ)) ((j k : ℝ) / (J k : ℝ))) \
        unitGridCell J j) ⊆
        ⋃ k : ι, {x : ι → ℝ | x k = 0} := by
    intro x hx
    rw [Set.mem_sdiff] at hx
    rcases hx with ⟨hR, hL⟩
    simp only [mem_unitGridCell_iff, Set.mem_univ_pi, Set.mem_Ioc, not_forall] at hL hR
    obtain ⟨k, hk⟩ := hL
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hRk := hR k
    rw [mem_unitCoordCell_iff] at hk
    split_ifs at hk with hjk
    · have hjk1 : j k = 1 := le_antisymm hjk (hj k)
      rw [hjk1, Int.cast_one, sub_self, zero_div, one_div] at hRk
      exact False.elim (hk ⟨hRk.1.le, hRk.2⟩)
    · exact False.elim (hk hRk)
  rw [MeasureTheory.ae_eq_set]
  exact ⟨MeasureTheory.measure_mono_null hdiffL (MeasureTheory.measure_iUnion_null hnull),
    MeasureTheory.measure_mono_null hdiffR (MeasureTheory.measure_iUnion_null hnull)⟩

end
end UnitGridPartition

end ProbabilityTheory
