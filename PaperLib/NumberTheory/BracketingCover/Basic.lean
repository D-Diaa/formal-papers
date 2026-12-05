module

public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.Probability.EmpiricalProcess.Bracketing

/-!
# Bracketing Covers for Axis-Parallel Boxes: Foundations

Foundational theory of $\delta$-brackets, finite $\delta$-bracketing covers, `ENat`-valued
bracketing numbers $N_{[\,]}(\mathcal{F}, \delta) \in \mathbb{N}_\infty$, and bracketing entropy
for anchored boxes $\mathcal{C}_d = \{[0, x) : x \in [0, 1]^d\}$ and unanchored boxes
$\mathcal{R}_d = \{[x, y) : x, y \in [0, 1]^d\}$ inside $[0, 1]^d \subset \mathbb{R}^d$.

## Main declarations

* `closedUnitCube`, `closedBox`, `anchoredBox`, `anchoredBoxes`, `unanchoredBoxes`: closed unit
  cube $[0, 1]^d$, closed boxes $[x, y]$, anchored half-open boxes $[0, x)$ reusing
  `NumberTheory.Discrepancy.axisBox`, and the families $\mathcal{C}_d$ and $\mathcal{R}_d$.
* `cornerVolume`, `boxVolume`, `volume_real_axisBox_eq_boxVolume`, `volume_real_anchoredBox`:
  unconditional coordinate-product and Lebesgue volume bridges.
* `setSystemBracket`, `setBracketWeight`, `IsSetDeltaBracket`, `IsSetBracketingCover`,
  `setBracketingNumber`, `setBracketingEntropy`: set-system $\delta$-brackets, covers, `ℕ∞`
  bracketing numbers, and entropy.
* `IsSetDeltaBracket.isL1Bracket_indicator`, `bracketingNumber_indicator_le_setBracketingNumber`:
  bridge to `ProbabilityTheory.IsL1Bracket` and `ProbabilityTheory.bracketingNumber`.
* `bracketWeight`, `IsDeltaBracket`, `IsBracketingCoverOn`, `IsBracketingCover`,
  `bracketingNumberOn`, `bracketingNumber`, `bracketingEntropy`: corner-space $\delta$-brackets,
  covers, `ℕ∞` bracketing numbers, and nontrivial witnesses on `Fin 2 → ℝ`.
* `exists_isSetBracketingCover_anchoredBoxes_of_isBracketingCover`,
  `exists_isBracketingCover_of_isSetBracketingCover_anchoredBoxes`,
  `bracketingNumber_eq_setBracketingNumber_anchoredBoxes`,
  `bracketingEntropy_eq_setBracketingEntropy_anchoredBoxes`: unconditional equivalence between
  corner-space and set-system bracketing covers of $\mathcal{C}_d$.
* `prod_sub_prod_le_sum_sub`, `gridLower`, `gridUpper`, `equidistantGridCover`,
  `isBracketingCover_equidistantGridCover`, `bracketingNumber_ne_top_of_pos`,
  `bracketingNumber_le_ceil_pow`: telescoping product bound, equidistant grid cover, and
  finiteness for $\delta > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NumberTheory.BracketingCover

private lemma sInf_coverCard_ne_top_iff {α : Type*} (P : Finset α → Prop) :
    sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ ℬ : Finset α, P ℬ ∧ ℬ.card = m} ≠ ⊤ ↔
      ∃ ℬ : Finset α, P ℬ := by
  refine ⟨fun hne ↦ ?_, fun ⟨ℬ, hℬ⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top ℬ.card) (sInf_le ⟨ℬ.card, rfl, ℬ, hℬ, rfl⟩)⟩
  by_contra! hall
  have hemp : {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ ℬ : Finset α, P ℬ ∧ ℬ.card = m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, ℬ, hℬ, _⟩ ↦ hall ℬ hℬ
  exact hne (by rw [hemp, sInf_empty])

private lemma exists_coverCard_eq_sInf {α : Type*} {P : Finset α → Prop}
    (h : sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ ℬ : Finset α, P ℬ ∧ ℬ.card = m} ≠ ⊤) :
    ∃ ℬ : Finset α, P ℬ ∧ (ℬ.card : ℕ∞) =
      sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ ℬ : Finset α, P ℬ ∧ ℬ.card = m} := by
  obtain ⟨ℬ₀, hℬ₀⟩ := (sInf_coverCard_ne_top_iff P).mp h
  rcases csInf_mem (s := {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ∃ ℬ : Finset α, P ℬ ∧ ℬ.card = m})
    ⟨ℬ₀.card, ℬ₀.card, rfl, ℬ₀, hℬ₀, rfl⟩ with ⟨m, hm, ℬ, hℬ, hcard⟩
  exact ⟨ℬ, hℬ, by rw [hcard, ← hm]⟩

/-! ### 1. Closed Unit Cube, Boxes, and Axis-Parallel Families -/

section Boxes
/-- The closed unit cube $[0, 1]^d \subset \mathbb{R}^d$. -/
def closedUnitCube (d : ℕ) : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) 1

theorem closedUnitCube_def (d : ℕ) : closedUnitCube d = Set.Icc (0 : Fin d → ℝ) 1 := rfl

@[simp, grind =] theorem mem_closedUnitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ closedUnitCube d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

theorem mem_closedUnitCube_iff_le {d : ℕ} {x : Fin d → ℝ} :
    x ∈ closedUnitCube d ↔ (0 : Fin d → ℝ) ≤ x ∧ x ≤ 1 := Iff.rfl

theorem zero_mem_closedUnitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ closedUnitCube d :=
  mem_closedUnitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩

theorem one_mem_closedUnitCube (d : ℕ) : (1 : Fin d → ℝ) ∈ closedUnitCube d :=
  mem_closedUnitCube_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩

theorem closedUnitCube_eq_pi_Icc (d : ℕ) :
    closedUnitCube d = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
  ext x; rw [mem_closedUnitCube_iff]; simp only [Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc]

@[measurability] theorem measurableSet_closedUnitCube (d : ℕ) :
    MeasurableSet (closedUnitCube d) := by
  rw [closedUnitCube_eq_pi_Icc]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

@[simp, grind =] theorem volume_closedUnitCube (d : ℕ) : volume (closedUnitCube d) = 1 := by
  rw [closedUnitCube_eq_pi_Icc, volume_pi_pi]; simp [Real.volume_Icc]

@[simp, grind =] theorem volume_real_closedUnitCube (d : ℕ) :
    volume.real (closedUnitCube d) = 1 := by
  rw [measureReal_def, volume_closedUnitCube, ENNReal.toReal_one]

/-- The closed axis-aligned box $[x, y] = \prod_{i=1}^d [x_i, y_i] \subset \mathbb{R}^d$. -/
def closedBox {d : ℕ} (x y : Fin d → ℝ) : Set (Fin d → ℝ) := Set.Icc x y

theorem closedBox_def {d : ℕ} (x y : Fin d → ℝ) : closedBox x y = Set.Icc x y := rfl

@[simp, grind =] theorem mem_closedBox_iff {d : ℕ} {x y z : Fin d → ℝ} :
    z ∈ closedBox x y ↔ x ≤ z ∧ z ≤ y := Iff.rfl

theorem mem_closedBox_iff_forall {d : ℕ} {x y z : Fin d → ℝ} :
    z ∈ closedBox x y ↔ ∀ i, x i ≤ z i ∧ z i ≤ y i :=
  ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

@[simp, grind =] theorem closedBox_zero_one (d : ℕ) :
    closedBox (0 : Fin d → ℝ) 1 = closedUnitCube d := rfl

variable {d : ℕ} in
theorem closedBox_subset_closedBox {x₁ y₁ x₂ y₂ : Fin d → ℝ} (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) :
    closedBox x₁ y₁ ⊆ closedBox x₂ y₂ := Set.Icc_subset_Icc hx hy

theorem closedBox_subset_closedUnitCube {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ closedUnitCube d) (hy : y ∈ closedUnitCube d) :
    closedBox x y ⊆ closedUnitCube d :=
  closedBox_subset_closedBox (mem_closedUnitCube_iff_le.mp hx).1 (mem_closedUnitCube_iff_le.mp hy).2

theorem closedBox_eq_pi_Icc {d : ℕ} (x y : Fin d → ℝ) :
    closedBox x y = Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i) := by
  ext z; rw [mem_closedBox_iff_forall]; simp only [Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc]

@[measurability] theorem measurableSet_closedBox {d : ℕ} (x y : Fin d → ℝ) :
    MeasurableSet (closedBox x y) := by
  rw [closedBox_eq_pi_Icc]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem isClosed_closedBox {d : ℕ} (x y : Fin d → ℝ) : IsClosed (closedBox x y) := isClosed_Icc

/-- Anchored half-open box $[0, x) = \prod_{i=1}^d [0, x_i)$, via `Discrepancy.axisBox 0 x`. -/
def anchoredBox {d : ℕ} (x : Fin d → ℝ) : Set (Fin d → ℝ) := Discrepancy.axisBox 0 x

theorem anchoredBox_def {d : ℕ} (x : Fin d → ℝ) : anchoredBox x = Discrepancy.axisBox 0 x := rfl

@[simp, grind =] theorem mem_anchoredBox_iff {d : ℕ} {x z : Fin d → ℝ} :
    z ∈ anchoredBox x ↔ ∀ i, 0 ≤ z i ∧ z i < x i := by
  simp [anchoredBox_def, Discrepancy.mem_axisBox]

@[measurability] theorem measurableSet_anchoredBox {d : ℕ} (x : Fin d → ℝ) :
    MeasurableSet (anchoredBox x) := Discrepancy.measurableSet_axisBox 0 x
section AxisBoxAPI
variable {d : ℕ}
theorem axisBox_subset_closedBox (x y : Fin d → ℝ) :
    Discrepancy.axisBox x y ⊆ closedBox x y := fun _ hz ↦
  mem_closedBox_iff_forall.mpr fun i ↦ let hi := Discrepancy.mem_axisBox.mp hz i; ⟨hi.1, hi.2.le⟩

theorem axisBox_mono {x₁ y₁ x₂ y₂ : Fin d → ℝ} (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) :
    Discrepancy.axisBox x₁ y₁ ⊆ Discrepancy.axisBox x₂ y₂ := fun _ hz ↦
  Discrepancy.mem_axisBox.mpr fun i ↦
    let hi := Discrepancy.mem_axisBox.mp hz i; ⟨(hx i).trans hi.1, hi.2.trans_le (hy i)⟩

theorem axisBox_nonempty_iff {x y : Fin d → ℝ} :
    (Discrepancy.axisBox x y).Nonempty ↔ ∀ i, x i < y i :=
  ⟨fun ⟨_, hz⟩ i ↦ let hi := Discrepancy.mem_axisBox.mp hz i; hi.1.trans_lt hi.2,
    fun h ↦ ⟨x, Discrepancy.mem_axisBox.mpr fun i ↦ ⟨le_rfl, h i⟩⟩⟩

theorem axisBox_eq_empty_iff {x y : Fin d → ℝ} :
    Discrepancy.axisBox x y = ∅ ↔ ∃ i, y i ≤ x i := by
  rw [← Set.not_nonempty_iff_eq_empty, axisBox_nonempty_iff]; push Not; rfl

/-- Coordinatewise inclusion characterization for nonempty half-open boxes. -/
theorem axisBox_subset_axisBox_iff {x₁ y₁ x₂ y₂ : Fin d → ℝ} (h : ∀ i, x₁ i < y₁ i) :
    Discrepancy.axisBox x₁ y₁ ⊆ Discrepancy.axisBox x₂ y₂ ↔ x₂ ≤ x₁ ∧ y₁ ≤ y₂ := by
  classical
  refine ⟨fun hsub ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun h' ↦ axisBox_mono h'.1 h'.2⟩
  · have hx₁ : x₁ ∈ Discrepancy.axisBox x₁ y₁ :=
      Discrepancy.mem_axisBox.mpr fun j ↦ ⟨le_rfl, h j⟩
    exact (Discrepancy.mem_axisBox.mp (hsub hx₁) i).1
  · by_contra hlt; push Not at hlt
    let z : Fin d → ℝ := Function.update x₁ i (max (x₁ i) (y₂ i))
    have hz : z ∈ Discrepancy.axisBox x₁ y₁ := Discrepancy.mem_axisBox.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [z, Function.update_self, Set.mem_Ico]
        exact ⟨le_max_left _ _, max_lt (h j) hlt⟩
      · simp only [z, Function.update_of_ne hj, Set.mem_Ico]; exact ⟨le_rfl, h j⟩
    have hzi := (Discrepancy.mem_axisBox.mp (hsub hz) i).2
    simp only [z, Function.update_self] at hzi
    exact (le_max_right (x₁ i) (y₂ i)).not_gt hzi

theorem anchoredBox_mono {x y : Fin d → ℝ} (hxy : x ≤ y) :
    anchoredBox x ⊆ anchoredBox y := axisBox_mono le_rfl hxy

theorem anchoredBox_zero (hd : 0 < d) : anchoredBox (0 : Fin d → ℝ) = ∅ :=
  axisBox_eq_empty_iff.mpr ⟨⟨0, hd⟩, le_rfl⟩

theorem anchoredBox_nonempty_iff {x : Fin d → ℝ} :
    (anchoredBox x).Nonempty ↔ ∀ i, 0 < x i := axisBox_nonempty_iff

theorem anchoredBox_subset_anchoredBox_iff {x y : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    anchoredBox x ⊆ anchoredBox y ↔ x ≤ y := by
  simpa [anchoredBox_def] using
    axisBox_subset_axisBox_iff (x₁ := 0) (y₁ := x) (x₂ := 0) (y₂ := y) hx

theorem anchoredBox_subset_closedUnitCube {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    anchoredBox x ⊆ closedUnitCube d :=
  (axisBox_subset_closedBox 0 x).trans
    (closedBox_subset_closedUnitCube (zero_mem_closedUnitCube d) hx)

/-- If a nonempty half-open box `[x, y)` lies inside `[0, z)`, then `y ≤ z`. -/
theorem le_of_axisBox_subset_anchoredBox {x y z : Fin d → ℝ}
    (hne : (Discrepancy.axisBox x y).Nonempty)
    (hsub : Discrepancy.axisBox x y ⊆ anchoredBox z) : y ≤ z :=
  ((axisBox_subset_axisBox_iff (axisBox_nonempty_iff.mp hne)).mp hsub).2

/-- If a nonempty anchored box `[0, z)` lies inside `[x, y)` with `0 ≤ x`, then `x = 0`. -/
theorem eq_zero_of_anchoredBox_subset_axisBox {x y z : Fin d → ℝ}
    (hne : (anchoredBox z).Nonempty) (hx : 0 ≤ x)
    (hsub : anchoredBox z ⊆ Discrepancy.axisBox x y) : x = 0 :=
  le_antisymm ((axisBox_subset_axisBox_iff (anchoredBox_nonempty_iff.mp hne)).mp hsub).1 hx
end AxisBoxAPI

/-- The set system $\mathcal{C}_d = \{[0, x) : x \in [0, 1]^d\}$ of anchored boxes. -/
def anchoredBoxes (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {B | ∃ x ∈ closedUnitCube d, B = anchoredBox x}

theorem anchoredBoxes_def (d : ℕ) :
    anchoredBoxes d = {B | ∃ x ∈ closedUnitCube d, B = anchoredBox x} := rfl

@[simp, grind =] theorem mem_anchoredBoxes_iff {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ anchoredBoxes d ↔ ∃ x ∈ closedUnitCube d, B = anchoredBox x := Iff.rfl

/-- The set system $\mathcal{R}_d = \{[x, y) : x, y \in [0, 1]^d\}$ of unanchored boxes. -/
def unanchoredBoxes (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {B | ∃ x ∈ closedUnitCube d, ∃ y ∈ closedUnitCube d, B = Discrepancy.axisBox x y}

theorem unanchoredBoxes_def (d : ℕ) : unanchoredBoxes d =
    {B | ∃ x ∈ closedUnitCube d, ∃ y ∈ closedUnitCube d, B = Discrepancy.axisBox x y} := rfl

@[simp, grind =] theorem mem_unanchoredBoxes_iff {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ unanchoredBoxes d ↔
      ∃ x ∈ closedUnitCube d, ∃ y ∈ closedUnitCube d, B = Discrepancy.axisBox x y := Iff.rfl

theorem anchoredBoxes_subset_unanchoredBoxes (d : ℕ) :
    anchoredBoxes d ⊆ unanchoredBoxes d := fun _ ⟨x, hx, hB⟩ ↦
  ⟨0, zero_mem_closedUnitCube d, x, hx, hB⟩

theorem anchoredBoxes_nonempty (d : ℕ) : (anchoredBoxes d).Nonempty :=
  ⟨anchoredBox (0 : Fin d → ℝ), 0, zero_mem_closedUnitCube d, rfl⟩
section FamilyMem
variable {d : ℕ} {B : Set (Fin d → ℝ)}
theorem subset_closedUnitCube_of_mem_anchoredBoxes (hB : B ∈ anchoredBoxes d) :
    B ⊆ closedUnitCube d := by
  rcases hB with ⟨x, hx, rfl⟩; exact anchoredBox_subset_closedUnitCube hx

theorem subset_closedUnitCube_of_mem_unanchoredBoxes (hB : B ∈ unanchoredBoxes d) :
    B ⊆ closedUnitCube d := by
  rcases hB with ⟨x, hx, y, hy, rfl⟩
  exact (axisBox_subset_closedBox x y).trans (closedBox_subset_closedUnitCube hx hy)

theorem measurableSet_of_mem_anchoredBoxes (hB : B ∈ anchoredBoxes d) : MeasurableSet B := by
  rcases hB with ⟨x, _, rfl⟩; exact measurableSet_anchoredBox x

theorem measurableSet_of_mem_unanchoredBoxes (hB : B ∈ unanchoredBoxes d) : MeasurableSet B := by
  rcases hB with ⟨x, _, y, _, rfl⟩; exact Discrepancy.measurableSet_axisBox x y
end FamilyMem
end Boxes

/-! ### 2. Corner and Box Volumes -/

section Volumes
/-- The volume product $V_x = \prod_{i=1}^d x_i$ associated with a corner $x \in \mathbb{R}^d$. -/
def cornerVolume {d : ℕ} (x : Fin d → ℝ) : ℝ := ∏ i : Fin d, x i

theorem cornerVolume_def {d : ℕ} (x : Fin d → ℝ) : cornerVolume x = ∏ i : Fin d, x i := rfl

@[simp, grind =] theorem cornerVolume_one (d : ℕ) : cornerVolume (1 : Fin d → ℝ) = 1 := by
  simp [cornerVolume_def]

/-- Unconditional box volume product $\prod_{i=1}^d \max(y_i - x_i, 0)$. -/
def boxVolume {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∏ i : Fin d, max (y i - x i) 0

theorem boxVolume_def {d : ℕ} (x y : Fin d → ℝ) :
    boxVolume x y = ∏ i : Fin d, max (y i - x i) 0 := rfl

private lemma toReal_ofReal_eq_max_zero (r : ℝ) : (ENNReal.ofReal r).toReal = max r 0 := by
  by_cases hr : 0 ≤ r
  · rw [ENNReal.toReal_ofReal hr, max_eq_left hr]
  · have hle : r ≤ 0 := le_of_not_ge hr
    rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.toReal_zero, max_eq_right hle]
section VolumeAPI
variable {d : ℕ}
theorem cornerVolume_zero (hd : 0 < d) : cornerVolume (0 : Fin d → ℝ) = 0 := by
  rw [cornerVolume_def]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl

theorem cornerVolume_nonneg {x : Fin d → ℝ} (hx : 0 ≤ x) : 0 ≤ cornerVolume x :=
  Finset.prod_nonneg fun i _ ↦ hx i

theorem cornerVolume_mono {x y : Fin d → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cornerVolume x ≤ cornerVolume y := Finset.prod_le_prod₀ (fun i _ ↦ hx i) (fun i _ ↦ hxy i)

theorem cornerVolume_le_one {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) : cornerVolume x ≤ 1 :=
  (cornerVolume_mono (mem_closedUnitCube_iff_le.mp hx).1
    (mem_closedUnitCube_iff_le.mp hx).2).trans_eq (cornerVolume_one d)

theorem cornerVolume_mem_Icc {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    cornerVolume x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cornerVolume_nonneg (mem_closedUnitCube_iff_le.mp hx).1, cornerVolume_le_one hx⟩

theorem pos_of_cornerVolume_pos {x : Fin d → ℝ} (hx : 0 ≤ x) (hpos : 0 < cornerVolume x)
    (i : Fin d) : 0 < x i := by
  by_contra hle
  exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (not_lt.mp hle) (hx i)))

theorem cornerVolume_pos_iff {x : Fin d → ℝ} (hx : 0 ≤ x) :
    0 < cornerVolume x ↔ ∀ i, 0 < x i :=
  ⟨pos_of_cornerVolume_pos hx, fun h ↦ Finset.prod_pos fun i _ ↦ h i⟩

theorem cornerVolume_two (x : Fin 2 → ℝ) : cornerVolume x = x 0 * x 1 := by
  simp [cornerVolume_def, Fin.prod_univ_two]

theorem boxVolume_nonneg (x y : Fin d → ℝ) : 0 ≤ boxVolume x y :=
  Finset.prod_nonneg fun _ _ ↦ le_max_right _ _

theorem boxVolume_of_le {x y : Fin d → ℝ} (hxy : x ≤ y) :
    boxVolume x y = ∏ i : Fin d, (y i - x i) :=
  Finset.prod_congr rfl fun i _ ↦ max_eq_left (sub_nonneg.mpr (hxy i))

theorem boxVolume_zero_left {x : Fin d → ℝ} (hx : 0 ≤ x) : boxVolume 0 x = cornerVolume x := by
  simpa [cornerVolume_def] using boxVolume_of_le hx

theorem boxVolume_eq_zero_of_not_le {x y : Fin d → ℝ} (h : ¬ x ≤ y) : boxVolume x y = 0 := by
  rw [Pi.le_def] at h; push Not at h; rcases h with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (sub_nonpos.mpr hi.le))

/-- Unconditional real-valued Lebesgue volume of `closedBox x y`. -/
theorem volume_real_closedBox_eq_boxVolume (x y : Fin d → ℝ) :
    volume.real (closedBox x y) = boxVolume x y := by
  rw [measureReal_def, closedBox_eq_pi_Icc, volume_pi_pi, ENNReal.toReal_prod, boxVolume_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.volume_Icc, toReal_ofReal_eq_max_zero]

/-- Real-valued Lebesgue volume of `closedBox x y` when `x ≤ y`. -/
theorem volume_real_closedBox {x y : Fin d → ℝ} (hxy : x ≤ y) :
    volume.real (closedBox x y) = ∏ i : Fin d, (y i - x i) := by
  rw [volume_real_closedBox_eq_boxVolume, boxVolume_of_le hxy]

/-- Real-valued Lebesgue volume of `closedBox 0 x` when `0 ≤ x`. -/
theorem volume_real_closedBox_zero {x : Fin d → ℝ} (hx : 0 ≤ x) :
    volume.real (closedBox 0 x) = cornerVolume x := by
  rw [volume_real_closedBox_eq_boxVolume, boxVolume_zero_left hx]

/-- Unconditional real-valued Lebesgue volume of `NumberTheory.Discrepancy.axisBox x y`. -/
theorem volume_real_axisBox_eq_boxVolume (x y : Fin d → ℝ) :
    volume.real (Discrepancy.axisBox x y) = boxVolume x y := by
  rw [measureReal_def, Discrepancy.axisBox_def, volume_pi_pi, ENNReal.toReal_prod, boxVolume_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.volume_Ico, toReal_ofReal_eq_max_zero]

/-- Real-valued Lebesgue volume of `anchoredBox x` when `0 ≤ x`. -/
theorem volume_real_anchoredBox {x : Fin d → ℝ} (hx : 0 ≤ x) :
    volume.real (anchoredBox x) = cornerVolume x := by
  rw [anchoredBox_def, volume_real_axisBox_eq_boxVolume, boxVolume_zero_left hx]

theorem volume_ne_top_of_subset_closedUnitCube {A : Set (Fin d → ℝ)} (hA : A ⊆ closedUnitCube d) :
    volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_closedUnitCube]; exact ENNReal.one_ne_top) (measure_mono hA)

/-- Any subset of `[0, 1]^d` has real-valued Lebesgue volume at most `1`. -/
theorem volume_real_le_one_of_subset_closedUnitCube {A : Set (Fin d → ℝ)}
    (hA : A ⊆ closedUnitCube d) : volume.real A ≤ 1 :=
  (measureReal_mono hA (by rw [volume_closedUnitCube]; exact ENNReal.one_ne_top)).trans_eq
    (volume_real_closedUnitCube d)
end VolumeAPI
end Volumes

/-! ### 3. Set-System Brackets and `ENat`-Valued Bracketing Numbers -/

section SetSystemBrackets
variable {d : ℕ}
/-- The set-system bracket $[A, B]_{\mathcal{F}} := \{C \in \mathcal{F} \mid A \subseteq C
\subseteq B\}$. -/
def setSystemBracket (𝓕 : Set (Set (Fin d → ℝ))) (A B : Set (Fin d → ℝ)) :
    Set (Set (Fin d → ℝ)) := {C ∈ 𝓕 | A ⊆ C ∧ C ⊆ B}

theorem setSystemBracket_def (𝓕 : Set (Set (Fin d → ℝ))) (A B : Set (Fin d → ℝ)) :
    setSystemBracket 𝓕 A B = {C ∈ 𝓕 | A ⊆ C ∧ C ⊆ B} := rfl

@[simp, grind =] theorem mem_setSystemBracket_iff {𝓕 : Set (Set (Fin d → ℝ))}
    {A B C : Set (Fin d → ℝ)} :
    C ∈ setSystemBracket 𝓕 A B ↔ C ∈ 𝓕 ∧ A ⊆ C ∧ C ⊆ B := Iff.rfl

/-- The weight $W([A, B]) = \lambda^d(B) - \lambda^d(A)$ of a set bracket $[A, B]$. -/
noncomputable def setBracketWeight (A B : Set (Fin d → ℝ)) : ℝ := volume.real B - volume.real A

theorem setBracketWeight_def (A B : Set (Fin d → ℝ)) :
    setBracketWeight A B = volume.real B - volume.real A := rfl

theorem setBracketWeight_nonneg {A B : Set (Fin d → ℝ)} (hAB : A ⊆ B) (hB : volume B ≠ ⊤) :
    0 ≤ setBracketWeight A B := sub_nonneg.mpr (measureReal_mono hAB hB)

/-- Predicate stating that $(A, B)$ is a $\delta$-bracket in the set system $\mathcal{F}$. -/
def IsSetDeltaBracket (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) (A B : Set (Fin d → ℝ)) : Prop :=
  A ∈ 𝓕 ∧ B ∈ 𝓕 ∧ A ⊆ B ∧ setBracketWeight A B ≤ δ

theorem isSetDeltaBracket_def (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) (A B : Set (Fin d → ℝ)) :
    IsSetDeltaBracket 𝓕 δ A B = (A ∈ 𝓕 ∧ B ∈ 𝓕 ∧ A ⊆ B ∧ setBracketWeight A B ≤ δ) := rfl

@[simp, grind =] theorem isSetDeltaBracket_iff {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {A B : Set (Fin d → ℝ)} :
    IsSetDeltaBracket 𝓕 δ A B ↔ A ∈ 𝓕 ∧ B ∈ 𝓕 ∧ A ⊆ B ∧ setBracketWeight A B ≤ δ := Iff.rfl
section SetBracketProj
variable {𝓕 : Set (Set (Fin d → ℝ))} {δ δ₁ δ₂ : ℝ} {A B : Set (Fin d → ℝ)}
theorem IsSetDeltaBracket.left_mem (h : IsSetDeltaBracket 𝓕 δ A B) : A ∈ 𝓕 := h.1

theorem IsSetDeltaBracket.right_mem (h : IsSetDeltaBracket 𝓕 δ A B) : B ∈ 𝓕 := h.2.1

theorem IsSetDeltaBracket.subset (h : IsSetDeltaBracket 𝓕 δ A B) : A ⊆ B := h.2.2.1

theorem IsSetDeltaBracket.weight_le (h : IsSetDeltaBracket 𝓕 δ A B) :
    setBracketWeight A B ≤ δ := h.2.2.2

theorem IsSetDeltaBracket.mono_delta (h : IsSetDeltaBracket 𝓕 δ₁ A B) (hδ : δ₁ ≤ δ₂) :
    IsSetDeltaBracket 𝓕 δ₂ A B := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hδ⟩

theorem IsSetDeltaBracket.delta_nonneg (h : IsSetDeltaBracket 𝓕 δ A B) (hB : volume B ≠ ⊤) :
    0 ≤ δ := (setBracketWeight_nonneg h.subset hB).trans h.weight_le
end SetBracketProj
/-- Finite $\delta$-bracketing cover $\mathcal{B}$ of a set system $\mathcal{F}$. -/
def IsSetBracketingCover (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ)
    (ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))) : Prop :=
  (∀ p ∈ ℬ, IsSetDeltaBracket 𝓕 δ p.1 p.2) ∧
    ∀ C ∈ 𝓕, ∃ p ∈ ℬ, C ∈ setSystemBracket 𝓕 p.1 p.2

theorem isSetBracketingCover_def (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ)
    (ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))) :
    IsSetBracketingCover 𝓕 δ ℬ = ((∀ p ∈ ℬ, IsSetDeltaBracket 𝓕 δ p.1 p.2) ∧
      ∀ C ∈ 𝓕, ∃ p ∈ ℬ, C ∈ setSystemBracket 𝓕 p.1 p.2) := rfl

@[simp, grind =] theorem isSetBracketingCover_iff {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))} :
    IsSetBracketingCover 𝓕 δ ℬ ↔ (∀ p ∈ ℬ, IsSetDeltaBracket 𝓕 δ p.1 p.2) ∧
      ∀ C ∈ 𝓕, ∃ p ∈ ℬ, C ∈ setSystemBracket 𝓕 p.1 p.2 := Iff.rfl

theorem IsSetBracketingCover.mono_delta {𝓕 : Set (Set (Fin d → ℝ))} {δ₁ δ₂ : ℝ}
    {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))}
    (hℬ : IsSetBracketingCover 𝓕 δ₁ ℬ) (hδ : δ₁ ≤ δ₂) : IsSetBracketingCover 𝓕 δ₂ ℬ :=
  ⟨fun p hp ↦ (hℬ.1 p hp).mono_delta hδ, hℬ.2⟩

/-- The `ENat`-valued bracketing number $N_{[\,]}(\mathcal{F}, \delta) \in \mathbb{N}_\infty$,
equal to $\top$ when no finite $\delta$-bracketing cover exists. -/
noncomputable def setBracketingNumber (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧
    ∃ ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
      IsSetBracketingCover 𝓕 δ ℬ ∧ ℬ.card = m}

theorem setBracketingNumber_def (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) :
    setBracketingNumber 𝓕 δ = sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧
      ∃ ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
        IsSetBracketingCover 𝓕 δ ℬ ∧ ℬ.card = m} := rfl

/-- The bracketing entropy $\ln N_{[\,]}(\mathcal{F}, \delta)$. -/
noncomputable def setBracketingEntropy (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) : ℝ :=
  Real.log ((setBracketingNumber 𝓕 δ).toNat : ℝ)

theorem setBracketingEntropy_def (𝓕 : Set (Set (Fin d → ℝ))) (δ : ℝ) :
    setBracketingEntropy 𝓕 δ = Real.log ((setBracketingNumber 𝓕 δ).toNat : ℝ) := rfl

theorem setBracketingNumber_le_card {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))}
    (hℬ : IsSetBracketingCover 𝓕 δ ℬ) : setBracketingNumber 𝓕 δ ≤ ℬ.card :=
  sInf_le ⟨ℬ.card, rfl, ℬ, hℬ, rfl⟩

theorem setBracketingNumber_ne_top_iff {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ} :
    setBracketingNumber 𝓕 δ ≠ ⊤ ↔ ∃ ℬ, IsSetBracketingCover 𝓕 δ ℬ :=
  sInf_coverCard_ne_top_iff (IsSetBracketingCover 𝓕 δ)

theorem exists_isSetBracketingCover_card_eq {𝓕 : Set (Set (Fin d → ℝ))} {δ : ℝ}
    (h : setBracketingNumber 𝓕 δ ≠ ⊤) :
    ∃ ℬ, IsSetBracketingCover 𝓕 δ ℬ ∧ (ℬ.card : ℕ∞) = setBracketingNumber 𝓕 δ :=
  exists_coverCard_eq_sInf h

theorem setBracketingNumber_anti_delta (𝓕 : Set (Set (Fin d → ℝ))) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : setBracketingNumber 𝓕 δ₂ ≤ setBracketingNumber 𝓕 δ₁ :=
  le_sInf fun _ ⟨_, hm, _, hℬ, hcard⟩ ↦
    hm ▸ hcard ▸ setBracketingNumber_le_card (hℬ.mono_delta hδ)
end SetSystemBrackets

/-! ### 4. Direct Bridge to `ProbabilityTheory.Bracketing` -/

section ProbabilityBridge
/-- Any measurable set $\delta$-bracket $(A, B)$ with finite upper volume induces an $L^1$
$\delta$-bracket of indicator functions `(A.indicator 1, B.indicator 1)`. -/
theorem IsSetDeltaBracket.isL1Bracket_indicator {d : ℕ} {𝓕 : Set (Set (Fin d → ℝ))}
    {δ : ℝ} {A B : Set (Fin d → ℝ)} (h : IsSetDeltaBracket 𝓕 δ A B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hB_fin : volume B ≠ ⊤) :
    ProbabilityTheory.IsL1Bracket (volume : Measure (Fin d → ℝ)) δ
      (A.indicator (1 : (Fin d → ℝ) → ℝ)) (B.indicator 1) := by
  have hB_lt : volume B < ⊤ := lt_top_iff_ne_top.mpr hB_fin
  have hIntA : Integrable (A.indicator (1 : (Fin d → ℝ) → ℝ)) volume :=
    (integrable_indicator_iff hA).mpr
      (integrableOn_const ((measure_mono h.subset).trans_lt hB_lt).ne)
  have hIntB : Integrable (B.indicator (1 : (Fin d → ℝ) → ℝ)) volume :=
    (integrable_indicator_iff hB).mpr (integrableOn_const hB_lt.ne)
  refine ⟨hIntA, hIntB, fun x ↦ Set.indicator_le_indicator_of_subset h.subset
    (fun _ ↦ zero_le_one) x, ?_⟩
  rw [integral_sub hIntB hIntA, integral_indicator_one hB, integral_indicator_one hA]
  exact h.weight_le

/-- The $L^1(\lambda^d)$ bracketing number of $\{\mathbf{1}_A : A \in \mathcal{F}\}$ is
bounded above by the set-system bracketing number of $\mathcal{F}$. -/
theorem bracketingNumber_indicator_le_setBracketingNumber {d : ℕ}
    {𝓕 : Set (Set (Fin d → ℝ))} (δ : ℝ)
    (hmeas : ∀ A ∈ 𝓕, MeasurableSet A) (hfin : ∀ A ∈ 𝓕, volume A ≠ ⊤) :
    ProbabilityTheory.bracketingNumber (volume : Measure (Fin d → ℝ)) δ
      ((fun A : Set (Fin d → ℝ) ↦ A.indicator (1 : (Fin d → ℝ) → ℝ)) '' 𝓕) ≤
      setBracketingNumber 𝓕 δ := by
  classical
  refine le_sInf fun n ⟨m, hm, ℬ, hℬ, hcard⟩ ↦ ?_
  let ind : Set (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun A ↦ A.indicator 1
  let φ : Set (Fin d → ℝ) × Set (Fin d → ℝ) → _ := fun p ↦ (ind p.1, ind p.2)
  have hcov : ProbabilityTheory.IsBracketingCover (volume : Measure (Fin d → ℝ)) δ
      (ind '' 𝓕) (ℬ.image φ) := by
    refine ⟨fun q hq ↦ ?_, fun f hf ↦ ?_⟩
    · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp' := hℬ.1 p hp
      exact hp'.isL1Bracket_indicator (hmeas p.1 hp'.left_mem) (hmeas p.2 hp'.right_mem)
        (hfin p.2 hp'.right_mem)
    · rcases hf with ⟨C, hC, rfl⟩; rcases hℬ.2 C hC with ⟨p, hp, hCp⟩
      exact ⟨φ p, Finset.mem_image_of_mem φ hp, fun x ↦
        ⟨Set.indicator_le_indicator_of_subset hCp.2.1 (fun _ ↦ zero_le_one) x,
          Set.indicator_le_indicator_of_subset hCp.2.2 (fun _ ↦ zero_le_one) x⟩⟩
  exact (ProbabilityTheory.bracketingNumber_le_card hcov).trans
    ((Nat.cast_le.mpr Finset.card_image_le).trans_eq (by rw [hm, hcard]))
end ProbabilityBridge

/-! ### 5. Corner-Space Brackets and `ENat`-Valued Bracketing Numbers -/

section CornerBrackets
/-- Corner-space bracket weight $W([x, y]) = V_y - V_x = \prod_i y_i - \prod_i x_i$. -/
def bracketWeight {d : ℕ} (x y : Fin d → ℝ) : ℝ := cornerVolume y - cornerVolume x

theorem bracketWeight_def {d : ℕ} (x y : Fin d → ℝ) :
    bracketWeight x y = cornerVolume y - cornerVolume x := rfl

theorem bracketWeight_nonneg {d : ℕ} {x y : Fin d → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ bracketWeight x y := sub_nonneg.mpr (cornerVolume_mono hx hxy)

theorem bracketWeight_two (x y : Fin 2 → ℝ) :
    bracketWeight x y = y 0 * y 1 - x 0 * x 1 := by simp [bracketWeight_def, cornerVolume_two]

theorem setBracketWeight_anchoredBox {d : ℕ} {x y : Fin d → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    setBracketWeight (anchoredBox x) (anchoredBox y) = bracketWeight x y := by
  rw [setBracketWeight_def, volume_real_anchoredBox hx, volume_real_anchoredBox hy,
    bracketWeight_def]

/-- Predicate stating that $(x, y)$ is a corner-space $\delta$-bracket in $[0, 1]^d$. -/
def IsDeltaBracket {d : ℕ} (δ : ℝ) (x y : Fin d → ℝ) : Prop :=
  x ∈ closedUnitCube d ∧ y ∈ closedUnitCube d ∧ x ≤ y ∧ bracketWeight x y ≤ δ

theorem isDeltaBracket_def {d : ℕ} (δ : ℝ) (x y : Fin d → ℝ) :
    IsDeltaBracket δ x y =
      (x ∈ closedUnitCube d ∧ y ∈ closedUnitCube d ∧ x ≤ y ∧ bracketWeight x y ≤ δ) := rfl

@[simp, grind =] theorem isDeltaBracket_iff {d : ℕ} {δ : ℝ} {x y : Fin d → ℝ} :
    IsDeltaBracket δ x y ↔
      x ∈ closedUnitCube d ∧ y ∈ closedUnitCube d ∧ x ≤ y ∧ bracketWeight x y ≤ δ := Iff.rfl
section DeltaBracketProj
variable {d : ℕ} {δ δ₁ δ₂ : ℝ} {x y : Fin d → ℝ}
theorem IsDeltaBracket.left_mem_closedUnitCube (h : IsDeltaBracket δ x y) :
    x ∈ closedUnitCube d := h.1

theorem IsDeltaBracket.right_mem_closedUnitCube (h : IsDeltaBracket δ x y) :
    y ∈ closedUnitCube d := h.2.1

theorem IsDeltaBracket.le (h : IsDeltaBracket δ x y) : x ≤ y := h.2.2.1

theorem IsDeltaBracket.weight_le (h : IsDeltaBracket δ x y) : bracketWeight x y ≤ δ := h.2.2.2

theorem IsDeltaBracket.delta_nonneg (h : IsDeltaBracket δ x y) : 0 ≤ δ :=
  (bracketWeight_nonneg (mem_closedUnitCube_iff_le.mp h.1).1 h.le).trans h.weight_le

theorem IsDeltaBracket.mono_delta (h : IsDeltaBracket δ₁ x y) (hδ : δ₁ ≤ δ₂) :
    IsDeltaBracket δ₂ x y := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hδ⟩

theorem IsDeltaBracket.isSetDeltaBracket_anchoredBoxes (h : IsDeltaBracket δ x y) :
    IsSetDeltaBracket (anchoredBoxes d) δ (anchoredBox x) (anchoredBox y) := by
  refine ⟨⟨x, h.1, rfl⟩, ⟨y, h.2.1, rfl⟩, anchoredBox_mono h.le, ?_⟩
  rw [setBracketWeight_anchoredBox (mem_closedUnitCube_iff_le.mp h.1).1
    (mem_closedUnitCube_iff_le.mp h.2.1).1]
  exact h.weight_le
end DeltaBracketProj
/-- Finite corner-space $\delta$-bracketing cover $\mathcal{B}$ of $S \subseteq \mathbb{R}^d$. -/
def IsBracketingCoverOn {d : ℕ} (S : Set (Fin d → ℝ)) (δ : ℝ)
    (ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))) : Prop :=
  (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧ S ⊆ ⋃ p ∈ ℬ, closedBox p.1 p.2

theorem isBracketingCoverOn_def {d : ℕ} (S : Set (Fin d → ℝ)) (δ : ℝ)
    (ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))) :
    IsBracketingCoverOn S δ ℬ =
      ((∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧ S ⊆ ⋃ p ∈ ℬ, closedBox p.1 p.2) := rfl

@[simp, grind =] theorem isBracketingCoverOn_iff {d : ℕ} {S : Set (Fin d → ℝ)} {δ : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} :
    IsBracketingCoverOn S δ ℬ ↔
      (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧ S ⊆ ⋃ p ∈ ℬ, closedBox p.1 p.2 := Iff.rfl
section CoverOnProj
variable {d : ℕ} {S S₁ S₂ : Set (Fin d → ℝ)} {δ δ₁ δ₂ : ℝ}
  {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))}
theorem IsBracketingCoverOn.mono_set (hℬ : IsBracketingCoverOn S₂ δ ℬ) (hsub : S₁ ⊆ S₂) :
    IsBracketingCoverOn S₁ δ ℬ := ⟨hℬ.1, hsub.trans hℬ.2⟩

theorem IsBracketingCoverOn.mono_delta (hℬ : IsBracketingCoverOn S δ₁ ℬ) (hδ : δ₁ ≤ δ₂) :
    IsBracketingCoverOn S δ₂ ℬ := ⟨fun p hp ↦ (hℬ.1 p hp).mono_delta hδ, hℬ.2⟩

theorem IsBracketingCoverOn.nonempty_of_nonempty (hℬ : IsBracketingCoverOn S δ ℬ)
    (hS : S.Nonempty) : ℬ.Nonempty := by
  rcases hS with ⟨x, hx⟩; rcases Set.mem_iUnion₂.mp (hℬ.2 hx) with ⟨p, hp, _⟩; exact ⟨p, hp⟩
end CoverOnProj
/-- Finite corner-space $\delta$-bracketing cover of the closed unit cube $[0, 1]^d$. -/
def IsBracketingCover (d : ℕ) (δ : ℝ) (ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))) : Prop :=
  IsBracketingCoverOn (closedUnitCube d) δ ℬ

theorem isBracketingCover_def (d : ℕ) (δ : ℝ) (ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))) :
    IsBracketingCover d δ ℬ = IsBracketingCoverOn (closedUnitCube d) δ ℬ := rfl

@[simp, grind =] theorem isBracketingCover_iff {d : ℕ} {δ : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} :
    IsBracketingCover d δ ℬ ↔ (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧
      closedUnitCube d ⊆ ⋃ p ∈ ℬ, closedBox p.1 p.2 := Iff.rfl

/-- For $\delta \ge 1$, the single bracket $\{(0, 1)\}$ covers $[0, 1]^d$. -/
theorem isBracketingCover_singleton_zero_one (d : ℕ) {δ : ℝ} (hδ : 1 ≤ δ) :
    IsBracketingCover d δ {((0 : Fin d → ℝ), 1)} := by
  refine ⟨fun p hp ↦ ?_, fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨(0, 1), Finset.mem_singleton_self _, hx⟩⟩
  rw [Finset.mem_singleton.mp hp]
  refine ⟨zero_mem_closedUnitCube d, one_mem_closedUnitCube d, fun _ ↦ zero_le_one, ?_⟩
  rw [bracketWeight_def, cornerVolume_one]
  linarith [cornerVolume_nonneg (x := (0 : Fin d → ℝ)) le_rfl]

/-- The `ENat`-valued corner-space bracketing number of $S \subseteq \mathbb{R}^d$. -/
noncomputable def bracketingNumberOn {d : ℕ} (S : Set (Fin d → ℝ)) (δ : ℝ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧
    ∃ ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ)), IsBracketingCoverOn S δ ℬ ∧ ℬ.card = m}

theorem bracketingNumberOn_def {d : ℕ} (S : Set (Fin d → ℝ)) (δ : ℝ) :
    bracketingNumberOn S δ = sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧
      ∃ ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ)), IsBracketingCoverOn S δ ℬ ∧ ℬ.card = m} := rfl

/-- The `ENat`-valued corner-space bracketing number $N_{[\,]}([0, 1]^d, \delta)$. -/
noncomputable def bracketingNumber (d : ℕ) (δ : ℝ) : ℕ∞ :=
  bracketingNumberOn (closedUnitCube d) δ

theorem bracketingNumber_def (d : ℕ) (δ : ℝ) :
    bracketingNumber d δ = bracketingNumberOn (closedUnitCube d) δ := rfl

/-- The corner-space bracketing entropy $\ln N_{[\,]}([0, 1]^d, \delta)$. -/
noncomputable def bracketingEntropy (d : ℕ) (δ : ℝ) : ℝ :=
  Real.log ((bracketingNumber d δ).toNat : ℝ)

theorem bracketingEntropy_def (d : ℕ) (δ : ℝ) :
    bracketingEntropy d δ = Real.log ((bracketingNumber d δ).toNat : ℝ) := rfl
section BracketingNumberAPI
variable {d : ℕ} {S S₁ S₂ : Set (Fin d → ℝ)} {δ δ₁ δ₂ : ℝ}
  {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))}
theorem bracketingNumberOn_le_card (hℬ : IsBracketingCoverOn S δ ℬ) :
    bracketingNumberOn S δ ≤ ℬ.card := sInf_le ⟨ℬ.card, rfl, ℬ, hℬ, rfl⟩

theorem bracketingNumber_le_card (hℬ : IsBracketingCover d δ ℬ) :
    bracketingNumber d δ ≤ ℬ.card := bracketingNumberOn_le_card hℬ

theorem bracketingNumberOn_ne_top_iff :
    bracketingNumberOn S δ ≠ ⊤ ↔ ∃ ℬ, IsBracketingCoverOn S δ ℬ :=
  sInf_coverCard_ne_top_iff (IsBracketingCoverOn S δ)

theorem bracketingNumber_ne_top_iff :
    bracketingNumber d δ ≠ ⊤ ↔ ∃ ℬ, IsBracketingCover d δ ℬ := bracketingNumberOn_ne_top_iff

theorem exists_isBracketingCoverOn_card_eq (h : bracketingNumberOn S δ ≠ ⊤) :
    ∃ ℬ, IsBracketingCoverOn S δ ℬ ∧ (ℬ.card : ℕ∞) = bracketingNumberOn S δ :=
  exists_coverCard_eq_sInf h

theorem exists_isBracketingCover_card_eq (h : bracketingNumber d δ ≠ ⊤) :
    ∃ ℬ, IsBracketingCover d δ ℬ ∧ (ℬ.card : ℕ∞) = bracketingNumber d δ :=
  exists_isBracketingCoverOn_card_eq h

theorem bracketingNumberOn_mono_set (hsub : S₁ ⊆ S₂) :
    bracketingNumberOn S₁ δ ≤ bracketingNumberOn S₂ δ :=
  le_sInf fun _ ⟨_, hm, _, hℬ, hcard⟩ ↦ hm ▸ hcard ▸ bracketingNumberOn_le_card (hℬ.mono_set hsub)

theorem bracketingNumberOn_anti_delta (S : Set (Fin d → ℝ)) (hδ : δ₁ ≤ δ₂) :
    bracketingNumberOn S δ₂ ≤ bracketingNumberOn S δ₁ :=
  le_sInf fun _ ⟨_, hm, _, hℬ, hcard⟩ ↦ hm ▸ hcard ▸ bracketingNumberOn_le_card (hℬ.mono_delta hδ)

theorem bracketingNumber_anti_delta (d : ℕ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    bracketingNumber d δ₂ ≤ bracketingNumber d δ₁ :=
  bracketingNumberOn_anti_delta (closedUnitCube d) hδ

/-- For $\delta < 0$, `bracketingNumber d δ = ⊤`. -/
theorem bracketingNumber_eq_top_of_neg (hδ : δ < 0) : bracketingNumber d δ = ⊤ := by
  by_contra hne
  obtain ⟨ℬ, hℬ⟩ := bracketingNumber_ne_top_iff.mp hne
  obtain ⟨p, hp⟩ := hℬ.nonempty_of_nonempty ⟨0, zero_mem_closedUnitCube d⟩
  exact hδ.not_ge (hℬ.1 p hp).delta_nonneg
end BracketingNumberAPI

private lemma isDeltaBracket_two_of_coords {δ x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀ ∧ x₀ ≤ 1) (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1)
    (hy₀ : 0 ≤ y₀ ∧ y₀ ≤ 1) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 1)
    (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) (hw : y₀ * y₁ - x₀ * x₁ ≤ δ) :
    IsDeltaBracket δ ![x₀, x₁] ![y₀, y₁] := by
  refine ⟨mem_closedUnitCube_iff.mpr fun i ↦ by fin_cases i <;> simpa,
    mem_closedUnitCube_iff.mpr fun i ↦ by fin_cases i <;> simpa,
    fun i ↦ by fin_cases i <;> simpa, ?_⟩
  rw [bracketWeight_two]; simpa using hw

/-- Nontrivial positive witness for `IsDeltaBracket` on `Fin 2 → ℝ`. -/
theorem exists_nontrivial_isDeltaBracket :
    ∃ x y : Fin 2 → ℝ, x ≠ y ∧ IsDeltaBracket (1 / 2 : ℝ) x y :=
  ⟨![1 / 2, 1 / 2], ![1, 3 / 4], fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    isDeltaBracket_two_of_coords (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Nontrivial negative witness for `IsDeltaBracket` on `Fin 2 → ℝ`. -/
theorem exists_nontrivial_not_isDeltaBracket :
    ∃ x y : Fin 2 → ℝ, x ∈ closedUnitCube 2 ∧ y ∈ closedUnitCube 2 ∧ x ≤ y ∧
      ¬ IsDeltaBracket (1 / 4 : ℝ) x y :=
  ⟨0, 1, zero_mem_closedUnitCube 2, one_mem_closedUnitCube 2, fun _ ↦ zero_le_one,
    fun h ↦ by have hw := h.weight_le; rw [bracketWeight_two] at hw; norm_num at hw⟩

/-- Nontrivial positive witness for `IsBracketingCover` on `Fin 2 → ℝ` with `δ = 3 / 4 < 1`. -/
theorem exists_nontrivial_isBracketingCover :
    ∃ ℬ : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
      1 < ℬ.card ∧ IsBracketingCover 2 (3 / 4 : ℝ) ℬ := by
  classical
  let p₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, 0], ![1, 1 / 2])
  let p₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, 1 / 2], ![1 / 2, 1])
  let p₃ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1 / 2, 1 / 2], ![1, 1])
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have h' := congrFun (congrArg Prod.fst h) 1; norm_num [p₁, p₂] at h'
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have h' := congrFun (congrArg Prod.fst h) 0; norm_num [p₁, p₃] at h'
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have h' := congrFun (congrArg Prod.fst h) 0; norm_num [p₂, p₃] at h'
  refine ⟨{p₁, p₂, p₃}, by simp [h12, h13, h23], fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact isDeltaBracket_two_of_coords (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
  · have hz' := mem_closedUnitCube_iff.mp hz
    by_cases h1 : z 1 ≤ 1 / 2
    · exact Set.mem_iUnion₂.mpr ⟨p₁, by simp, mem_closedBox_iff_forall.mpr fun i ↦ by
        fin_cases i <;> [exact hz' 0; exact ⟨(hz' 1).1, h1⟩]⟩
    · by_cases h0 : z 0 ≤ 1 / 2
      · exact Set.mem_iUnion₂.mpr ⟨p₂, by simp, mem_closedBox_iff_forall.mpr fun i ↦ by
          fin_cases i <;> [exact ⟨(hz' 0).1, h0⟩; exact ⟨le_of_not_ge h1, (hz' 1).2⟩]⟩
      · exact Set.mem_iUnion₂.mpr ⟨p₃, by simp, mem_closedBox_iff_forall.mpr fun i ↦ by
          fin_cases i <;> [exact ⟨le_of_not_ge h0, (hz' 0).2⟩; exact ⟨le_of_not_ge h1, (hz' 1).2⟩]⟩

/-- Nontrivial negative witness for `IsBracketingCover` on `Fin 2 → ℝ`. -/
theorem exists_nontrivial_not_isBracketingCover :
    ∃ ℬ : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
      ℬ.Nonempty ∧ ¬ IsBracketingCover 2 (1 / 2 : ℝ) ℬ :=
  ⟨{((0 : Fin 2 → ℝ), 1)}, Finset.singleton_nonempty _, fun h ↦ by
    have hw := (h.1 (0, 1) (Finset.mem_singleton_self _)).weight_le
    rw [bracketWeight_two] at hw; norm_num at hw⟩
end CornerBrackets

/-! ### 6. Bidirectional Corner-Space Equivalence -/

section Equivalence
/-- Every finite corner-space $\delta$-bracketing cover of $[0, 1]^d$ yields a finite
$\delta$-bracketing cover of $\mathcal{C}_d$ of cardinality at most `ℬ.card`. -/
theorem exists_isSetBracketingCover_anchoredBoxes_of_isBracketingCover {d : ℕ} {δ : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} (hℬ : IsBracketingCover d δ ℬ) :
    ∃ ℬ' : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
      IsSetBracketingCover (anchoredBoxes d) δ ℬ' ∧ ℬ'.card ≤ ℬ.card := by
  classical
  let φ : (Fin d → ℝ) × (Fin d → ℝ) → Set (Fin d → ℝ) × Set (Fin d → ℝ) :=
    fun p ↦ (anchoredBox p.1, anchoredBox p.2)
  refine ⟨ℬ.image φ, ⟨fun q hq ↦ ?_, fun C hC ↦ ?_⟩, Finset.card_image_le⟩
  · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (hℬ.1 p hp).isSetDeltaBracket_anchoredBoxes
  · rcases hC with ⟨z, hz, rfl⟩; rcases Set.mem_iUnion₂.mp (hℬ.2 hz) with ⟨p, hp, hzp⟩
    exact ⟨φ p, Finset.mem_image_of_mem φ hp, ⟨z, hz, rfl⟩,
      anchoredBox_mono hzp.1, anchoredBox_mono hzp.2⟩

private noncomputable def chooseCorner {d : ℕ} (A : Set (Fin d → ℝ)) : Fin d → ℝ := by
  classical
  exact if h : ∃ x ∈ closedUnitCube d, A = anchoredBox x ∧ A.Nonempty then Classical.choose h else 0

private lemma chooseCorner_mem_closedUnitCube {d : ℕ} (A : Set (Fin d → ℝ)) :
    chooseCorner A ∈ closedUnitCube d := by
  classical
  rw [chooseCorner]; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact zero_mem_closedUnitCube d

private lemma anchoredBox_chooseCorner {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : A ∈ anchoredBoxes d) : anchoredBox (chooseCorner A) = A := by
  classical
  rw [chooseCorner]; split_ifs with h
  · exact (Classical.choose_spec h).2.1.symm
  · rcases hA with ⟨x, hx, rfl⟩
    have hemp : ¬ (anchoredBox x).Nonempty := fun hne ↦ h ⟨x, hx, rfl, hne⟩
    have hd : 0 < d := by
      by_contra h0; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
      exact hemp ⟨0, mem_anchoredBox_iff.mpr fun i ↦ Fin.elim0 i⟩
    rw [anchoredBox_zero hd, Set.not_nonempty_iff_eq_empty.mp hemp]

private lemma chooseCorner_le_of_subset_anchoredBox {d : ℕ} {A : Set (Fin d → ℝ)}
    {z : Fin d → ℝ} (hA : A ∈ anchoredBoxes d) (hz : 0 ≤ z)
    (hsub : A ⊆ anchoredBox z) : chooseCorner A ≤ z := by
  classical
  by_cases hne : A.Nonempty
  · have hpos : ∀ i, 0 < chooseCorner A i :=
      anchoredBox_nonempty_iff.mp (by rwa [anchoredBox_chooseCorner hA])
    exact (anchoredBox_subset_anchoredBox_iff hpos).mp (by rwa [anchoredBox_chooseCorner hA])
  · rw [chooseCorner]; split_ifs with h
    · exact absurd (Classical.choose_spec h).2.2 hne
    · exact hz

/-- Every finite $\delta$-bracketing cover of $\mathcal{C}_d$ yields a finite corner-space
$\delta$-bracketing cover of $[0, 1]^d$ of cardinality at most `ℬ.card`. -/
theorem exists_isBracketingCover_of_isSetBracketingCover_anchoredBoxes {d : ℕ} {δ : ℝ}
    {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))}
    (hℬ : IsSetBracketingCover (anchoredBoxes d) δ ℬ) :
    ∃ ℬ' : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
      IsBracketingCover d δ ℬ' ∧ ℬ'.card ≤ ℬ.card := by
  classical
  let ψ : Set (Fin d → ℝ) × Set (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun p ↦ (chooseCorner p.1, chooseCorner p.2)
  refine ⟨ℬ.image ψ, ⟨fun q hq ↦ ?_, fun z hz ↦ ?_⟩, Finset.card_image_le⟩
  · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp' := hℬ.1 p hp
    have hx := chooseCorner_mem_closedUnitCube p.1
    have hy := chooseCorner_mem_closedUnitCube p.2
    refine ⟨hx, hy, chooseCorner_le_of_subset_anchoredBox hp'.left_mem
      (mem_closedUnitCube_iff_le.mp hy).1
      (by rw [anchoredBox_chooseCorner hp'.right_mem]; exact hp'.subset), ?_⟩
    rw [← setBracketWeight_anchoredBox (mem_closedUnitCube_iff_le.mp hx).1
      (mem_closedUnitCube_iff_le.mp hy).1,
      anchoredBox_chooseCorner hp'.left_mem, anchoredBox_chooseCorner hp'.right_mem]
    exact hp'.weight_le
  · let U : Set (Fin d → ℝ) := ⋃ q ∈ ℬ.image ψ, closedBox q.1 q.2
    have hU_closed : IsClosed U :=
      (ℬ.image ψ).finite_toSet.isClosed_biUnion fun q _ ↦ isClosed_closedBox q.1 q.2
    let seq : ℕ → Fin d → ℝ := fun n i ↦ max (z i) (1 / ((n : ℝ) + 1))
    have hseq_mem : ∀ n, seq n ∈ U := fun n ↦ by
      have hpos : ∀ i, 0 < seq n i := fun i ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hseq_cube : seq n ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
        have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨(hpos i).le, max_le (mem_closedUnitCube_iff.mp hz i).2 hinv⟩
      rcases hℬ.2 (anchoredBox (seq n)) ⟨seq n, hseq_cube, rfl⟩ with ⟨p, hp, hmem⟩
      have hp' := hℬ.1 p hp
      refine Set.mem_iUnion₂.mpr ⟨ψ p, Finset.mem_image_of_mem ψ hp,
        chooseCorner_le_of_subset_anchoredBox hp'.left_mem (fun i ↦ (hpos i).le) hmem.2.1,
        (anchoredBox_subset_anchoredBox_iff hpos).mp ?_⟩
      rw [anchoredBox_chooseCorner hp'.right_mem]; exact hmem.2.2
    have htend : Tendsto seq atTop (𝓝 z) := by
      rw [tendsto_pi_nhds]; intro i
      have hmax := (tendsto_const_nhds (x := z i)).max tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [max_eq_left (mem_closedUnitCube_iff.mp hz i).1] at hmax
    exact hU_closed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)

/-- Unconditional equality between corner-space and set-system bracketing numbers of
$\mathcal{C}_d$ for all $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem bracketingNumber_eq_setBracketingNumber_anchoredBoxes (d : ℕ) (δ : ℝ) :
    bracketingNumber d δ = setBracketingNumber (anchoredBoxes d) δ := by
  refine le_antisymm ?_ ?_
  · refine le_sInf fun n ⟨_, hm, _, hℬ, hcard⟩ ↦ ?_
    obtain ⟨ℬ', hℬ', hle⟩ := exists_isBracketingCover_of_isSetBracketingCover_anchoredBoxes hℬ
    exact (bracketingNumber_le_card hℬ').trans (hm ▸ hcard ▸ Nat.cast_le.mpr hle)
  · refine le_sInf fun n ⟨_, hm, _, hℬ, hcard⟩ ↦ ?_
    obtain ⟨ℬ', hℬ', hle⟩ := exists_isSetBracketingCover_anchoredBoxes_of_isBracketingCover hℬ
    exact (setBracketingNumber_le_card hℬ').trans (hm ▸ hcard ▸ Nat.cast_le.mpr hle)

/-- Unconditional equality between corner-space and set-system bracketing entropies of
$\mathcal{C}_d$ for all $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem bracketingEntropy_eq_setBracketingEntropy_anchoredBoxes (d : ℕ) (δ : ℝ) :
    bracketingEntropy d δ = setBracketingEntropy (anchoredBoxes d) δ := by
  rw [bracketingEntropy_def, setBracketingEntropy_def,
    bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
end Equivalence

/-! ### 7. Equidistant Grid Cover and Finiteness for $\delta > 0$ -/

section EquidistantGrid
/-- General finite telescoping bound: if $0 \le a_i \le b_i \le 1$ on $s$, then
$\prod_{i \in s} b_i - \prod_{i \in s} a_i \le \sum_{i \in s} (b_i - a_i)$. -/
theorem prod_sub_prod_le_sum_sub {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb : ∀ i ∈ s, b i ≤ 1) :
    (∏ i ∈ s, b i) - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hab_i := hab i (Finset.mem_insert_self i s)
    have hb_i := hb i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hab_s : ∀ j ∈ s, a j ≤ b j := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, b j ≤ 1 := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have h1 := mul_le_of_le_one_right (sub_nonneg.mpr hab_i)
      (Finset.prod_le_one₀ (fun j hj ↦ (ha_s j hj).trans (hab_s j hj)) hb_s)
    have h2 := mul_le_of_le_one_left (sub_nonneg.mpr (Finset.prod_le_prod₀ ha_s hab_s))
      (hab_i.trans hb_i)
    have hid : b i * (∏ j ∈ s, b j) - a i * (∏ j ∈ s, a j) =
        (b i - a i) * (∏ j ∈ s, b j) + a i * ((∏ j ∈ s, b j) - ∏ j ∈ s, a j) := by ring
    linarith [ih ha_s hab_s hb_s]
section GridCoords
variable {d : ℕ}
/-- Lower corner of the equidistant grid cell: $x_i = k_i / m$. -/
noncomputable def gridLower (m : ℕ) (k : Fin d → Fin m) : Fin d → ℝ := fun i ↦ (k i : ℝ) / m

theorem gridLower_def (m : ℕ) (k : Fin d → Fin m) :
    gridLower m k = fun i ↦ (k i : ℝ) / m := rfl

@[simp, grind =] theorem gridLower_apply (m : ℕ) (k : Fin d → Fin m) (i : Fin d) :
    gridLower m k i = (k i : ℝ) / m := rfl

/-- Upper corner of the equidistant grid cell: $y_i = (k_i + 1) / m$. -/
noncomputable def gridUpper (m : ℕ) (k : Fin d → Fin m) : Fin d → ℝ :=
  fun i ↦ ((k i : ℕ) + 1 : ℝ) / m

theorem gridUpper_def (m : ℕ) (k : Fin d → Fin m) :
    gridUpper m k = fun i ↦ ((k i : ℕ) + 1 : ℝ) / m := rfl

@[simp, grind =] theorem gridUpper_apply (m : ℕ) (k : Fin d → Fin m) (i : Fin d) :
    gridUpper m k i = ((k i : ℕ) + 1 : ℝ) / m := rfl

theorem gridLower_mem_closedUnitCube (m : ℕ) (k : Fin d → Fin m) :
    gridLower m k ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt (k i).isLt)
  rw [gridLower_apply]; exact ⟨by positivity, (div_le_one hm).mpr (Nat.cast_le.mpr (k i).isLt.le)⟩

theorem gridUpper_mem_closedUnitCube (m : ℕ) (k : Fin d → Fin m) :
    gridUpper m k ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt (k i).isLt)
  rw [gridUpper_apply]; exact ⟨by positivity, (div_le_one hm).mpr (by exact_mod_cast (k i).isLt)⟩

theorem gridLower_le_gridUpper (m : ℕ) (k : Fin d → Fin m) :
    gridLower m k ≤ gridUpper m k := fun i ↦ by
  rw [gridLower_apply, gridUpper_apply]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)

theorem gridLower_injective (m : ℕ) : Function.Injective (gridLower (d := d) m) := by
  intro k₁ k₂ h; ext i
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt (k₁ i).isLt).ne'
  have hi := congrFun h i
  rw [gridLower_apply, gridLower_apply, div_left_inj₀ hm] at hi; exact Nat.cast_injective hi

/-- Embedding sending `k : Fin d → Fin m` to `(gridLower m k, gridUpper m k)`. -/
noncomputable def gridCellEmbedding (m : ℕ) : (Fin d → Fin m) ↪ (Fin d → ℝ) × (Fin d → ℝ) :=
  ⟨fun k ↦ (gridLower m k, gridUpper m k),
    fun _ _ h ↦ gridLower_injective m (congrArg Prod.fst h)⟩

theorem gridCellEmbedding_def (m : ℕ) :
    gridCellEmbedding (d := d) m = ⟨fun k ↦ (gridLower m k, gridUpper m k),
      fun _ _ h ↦ gridLower_injective m (congrArg Prod.fst h)⟩ := rfl

@[simp, grind =] theorem gridCellEmbedding_apply (m : ℕ) (k : Fin d → Fin m) :
    gridCellEmbedding m k = (gridLower m k, gridUpper m k) := rfl
end GridCoords
/-- Equidistant grid $\delta$-bracketing cover of $[0, 1]^d$ with mesh $m = \max(1,
\lceil d / \delta \rceil)$. -/
noncomputable def equidistantGridCover (d : ℕ) (δ : ℝ) : Finset ((Fin d → ℝ) × (Fin d → ℝ)) :=
  Finset.univ.map (gridCellEmbedding (d := d) (max 1 ⌈(d : ℝ) / δ⌉₊))

theorem equidistantGridCover_def (d : ℕ) (δ : ℝ) :
    equidistantGridCover d δ =
      Finset.univ.map (gridCellEmbedding (d := d) (max 1 ⌈(d : ℝ) / δ⌉₊)) := rfl

@[simp, grind =] theorem mem_equidistantGridCover_iff {d : ℕ} {δ : ℝ}
    {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    p ∈ equidistantGridCover d δ ↔
      ∃ k : Fin d → Fin (max 1 ⌈(d : ℝ) / δ⌉₊),
        (gridLower (max 1 ⌈(d : ℝ) / δ⌉₊) k, gridUpper (max 1 ⌈(d : ℝ) / δ⌉₊) k) = p := by
  simp [equidistantGridCover_def]

theorem card_equidistantGridCover (d : ℕ) (δ : ℝ) :
    (equidistantGridCover d δ).card = (max 1 ⌈(d : ℝ) / δ⌉₊) ^ d := by
  simp [equidistantGridCover_def]

theorem card_equidistantGridCover_le {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) :
    (equidistantGridCover d δ).card ≤ ⌈(d : ℝ) / δ⌉₊ ^ d := by
  rw [card_equidistantGridCover, max_eq_right (Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hd) hδ))]

/-- For every $\delta > 0$ and $d \in \mathbb{N}$, `equidistantGridCover d δ` is a
$\delta$-bracketing cover of $[0, 1]^d$. -/
theorem isBracketingCover_equidistantGridCover (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsBracketingCover d δ (equidistantGridCover d δ) := by
  set m : ℕ := max 1 ⌈(d : ℝ) / δ⌉₊
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hceil_le : (d : ℝ) / δ ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · rcases mem_equidistantGridCover_iff.mp hp with ⟨k, rfl⟩
    refine ⟨gridLower_mem_closedUnitCube m k, gridUpper_mem_closedUnitCube m k,
      gridLower_le_gridUpper m k, ?_⟩
    have htel := prod_sub_prod_le_sum_sub Finset.univ (a := gridLower m k) (b := gridUpper m k)
      (fun i _ ↦ (mem_closedUnitCube_iff.mp (gridLower_mem_closedUnitCube m k) i).1)
      (fun i _ ↦ gridLower_le_gridUpper m k i)
      (fun i _ ↦ (mem_closedUnitCube_iff.mp (gridUpper_mem_closedUnitCube m k) i).2)
    have hsum : ∑ i : Fin d, (gridUpper m k i - gridLower m k i) = (d : ℝ) / (m : ℝ) := by
      have hdiff : ∀ i : Fin d, gridUpper m k i - gridLower m k i = 1 / (m : ℝ) := fun i ↦ by
        rw [gridUpper_apply, gridLower_apply, ← sub_div]; ring
      simp_rw [hdiff]; simp [div_eq_mul_inv]
    calc bracketWeight (gridLower m k) (gridUpper m k)
        ≤ ∑ i : Fin d, (gridUpper m k i - gridLower m k i) := htel
      _ = (d : ℝ) / (m : ℝ) := hsum
      _ ≤ δ := by
          rw [div_le_iff₀ hm_pos_r]
          have h1 : (d : ℝ) ≤ m * δ := by rwa [div_le_iff₀ hδ] at hceil_le
          linarith
  · let k : Fin d → Fin m := fun i ↦ ⟨min ⌊x i * m⌋₊ (m - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos Nat.zero_lt_one)⟩
    refine Set.mem_iUnion₂.mpr ⟨(gridLower m k, gridUpper m k),
      mem_equidistantGridCover_iff.mpr ⟨k, rfl⟩, mem_closedBox_iff_forall.mpr fun i ↦ ?_⟩
    have hxi := mem_closedUnitCube_iff.mp hx i
    have hxm_nonneg : 0 ≤ x i * m := mul_nonneg hxi.1 hm_pos_r.le
    dsimp only
    by_cases hfl : ⌊x i * m⌋₊ ≤ m - 1
    · have hk : (k i : ℕ) = ⌊x i * m⌋₊ := min_eq_left hfl
      exact ⟨by rw [gridLower_apply, hk, div_le_iff₀ hm_pos_r]; exact Nat.floor_le hxm_nonneg,
        by rw [gridUpper_apply, hk, le_div_iff₀ hm_pos_r]; exact (Nat.lt_floor_add_one _).le⟩
    · have hge : m ≤ ⌊x i * m⌋₊ := by omega
      have hxm_ge : (m : ℝ) ≤ x i * m := (Nat.cast_le.mpr hge).trans (Nat.floor_le hxm_nonneg)
      have hxi1 : x i = 1 := le_antisymm hxi.2 (by nlinarith)
      have hk : (k i : ℕ) = m - 1 := min_eq_right (by omega)
      refine ⟨by rw [gridLower_apply, hk, hxi1, div_le_one hm_pos_r]
                 exact Nat.cast_le.mpr (Nat.sub_le m 1),
        by rw [gridUpper_apply, hk, hxi1, le_div_iff₀ hm_pos_r, one_mul]
           have : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm_pos]; simp
           linarith⟩

/-- For every $\delta > 0$, there exists a finite $\delta$-bracketing cover of $[0, 1]^d$. -/
theorem exists_isBracketingCover_of_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℬ, IsBracketingCover d δ ℬ :=
  ⟨equidistantGridCover d δ, isBracketingCover_equidistantGridCover d hδ⟩

/-- For every $\delta > 0$, `bracketingNumber d δ` is finite. -/
theorem bracketingNumber_ne_top_of_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    bracketingNumber d δ ≠ ⊤ :=
  bracketingNumber_ne_top_iff.mpr (exists_isBracketingCover_of_pos d hδ)

/-- For every $\delta > 0$, `setBracketingNumber (anchoredBoxes d) δ` is finite. -/
theorem setBracketingNumber_anchoredBoxes_ne_top_of_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    setBracketingNumber (anchoredBoxes d) δ ≠ ⊤ := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact bracketingNumber_ne_top_of_pos d hδ

/-- Upper bound $N_{[\,]}([0, 1]^d, \delta) \le \lceil d / \delta \rceil^d$ in $\mathbb{N}_\infty$
for $d \ge 1$ and $\delta > 0$. -/
theorem bracketingNumber_le_ceil_pow {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) :
    bracketingNumber d δ ≤ (⌈(d : ℝ) / δ⌉₊ ^ d : ℕ) :=
  (bracketingNumber_le_card (isBracketingCover_equidistantGridCover d hδ)).trans
    (Nat.cast_le.mpr (card_equidistantGridCover_le hd hδ))

/-- Upper bound on `(bracketingNumber d δ).toNat` for $d \ge 1$ and $\delta > 0$. -/
theorem bracketingNumber_toNat_le_ceil_pow {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) :
    (bracketingNumber d δ).toNat ≤ ⌈(d : ℝ) / δ⌉₊ ^ d :=
  ENat.toNat_le_of_le_natCast (bracketingNumber_le_ceil_pow hd hδ)
end EquidistantGrid

end NumberTheory.BracketingCover
