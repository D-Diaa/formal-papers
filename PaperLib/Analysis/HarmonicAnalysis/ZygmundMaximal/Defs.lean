module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicSparseA2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Antichain
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Dyadic Intervals, Axis-Parallel and Zygmund Rectangles, and Geometric Maximal Operators

Foundational definitions and API for multiparameter and Zygmund maximal operator theory:

1. **One-dimensional dyadic and shifted dyadic intervals**: `MeasureTheory.dyadicCube1D` and
   `MeasureTheory.shiftedDyadicInterval`, bridged to `TauCeti.dyadicCube` and
   `MeasureTheory.shiftedDyadicCube` on `Fin 1 → ℝ`, together with measurability, volume,
   injectivity, dichotomy, and the 1D three-lattice covering lemma
   (`MeasureTheory.exists_shiftedDyadicInterval_superset_Icc`).
2. **Axis-parallel, dyadic, and Zygmund rectangles in `Fin d → ℝ`**:
   `MeasureTheory.dyadicRectangle`, `MeasureTheory.shiftedDyadicRectangle`,
   `MeasureTheory.dyadicRectangles`, `MeasureTheory.shiftedDyadicRectangles`,
   `MeasureTheory.IsAxisParallelRectangle`, `MeasureTheory.axisParallelRectangles`, and
   `MeasureTheory.zygmundFamily`, together with measurability, positive finite volume, countability,
   and the $6^d$ shifted-dyadic covering theorem for arbitrary axis-parallel rectangles
   (`MeasureTheory.exists_shiftedDyadicRectangle_superset_of_isAxisParallelRectangle`).
3. **Geometric maximal operators, Orlicz weights, sparsity, shadow, and height**:
   `MeasureTheory.geometricMaximal`, `MeasureTheory.psiLog`, `MeasureTheory.IsWeakTypePsi`,
   `MeasureTheory.IsEtaSparse`, `MeasureTheory.shadow`, `MeasureTheory.heightFn`, and
   `MeasureTheory.ennrealExpPow`, with measurability, monotonicity, the Carleson packing bound
   (`MeasureTheory.IsEtaSparse.tsum_measure_le`), `heightFn` finite sums and set-integral identity
   (`MeasureTheory.lintegral_heightFn_eq_tsum_measure`), and benchmark sanity witnesses.

## Main declarations

* `MeasureTheory.dyadicCube1D`, `MeasureTheory.shiftedDyadicInterval`,
  `MeasureTheory.dyadicCube1D_dichotomy`,
  `MeasureTheory.exists_shiftedDyadicInterval_superset_Icc`.
* `MeasureTheory.dyadicRectangle`, `MeasureTheory.shiftedDyadicRectangle`,
  `MeasureTheory.dyadicRectangles`, `MeasureTheory.shiftedDyadicRectangles`,
  `MeasureTheory.IsAxisParallelRectangle`, `MeasureTheory.axisParallelRectangles`,
  `MeasureTheory.zygmundFamily`,
  `MeasureTheory.exists_shiftedDyadicRectangle_superset_of_isAxisParallelRectangle`.
* `MeasureTheory.geometricMaximal`, `MeasureTheory.psiLog`, `MeasureTheory.IsWeakTypePsi`,
  `MeasureTheory.IsEtaSparse`, `MeasureTheory.shadow`, `MeasureTheory.heightFn`,
  `MeasureTheory.ennrealExpPow`, `MeasureTheory.IsEtaSparse.tsum_measure_le`,
  `MeasureTheory.lintegral_heightFn_eq_tsum_measure`,
  `MeasureTheory.dyadicRectangle_cross_isAntichain`.
-/

open Set Filter MeasureTheory Function
open scoped ENNReal

namespace MeasureTheory

@[expose] public section

/-! ### 1. One-Dimensional Dyadic and Shifted Dyadic Intervals -/

section OneDimDyadic

/-- The 1D dyadic interval `[m * 2^k, (m + 1) * 2^k)` of level `k` and position `m`. -/
noncomputable def dyadicCube1D (k m : ℤ) : Set ℝ :=
  Set.Ico ((m : ℝ) * 2 ^ k) (((m : ℝ) + 1) * 2 ^ k)

lemma dyadicCube1D_def (k m : ℤ) :
    dyadicCube1D k m = Set.Ico ((m : ℝ) * 2 ^ k) (((m : ℝ) + 1) * 2 ^ k) := rfl

@[simp, grind =]
lemma mem_dyadicCube1D {k m : ℤ} {x : ℝ} :
    x ∈ dyadicCube1D k m ↔ (m : ℝ) * 2 ^ k ≤ x ∧ x < ((m : ℝ) + 1) * 2 ^ k := Iff.rfl

/-- Bridge from `MeasureTheory.dyadicCube1D` to `TauCeti.dyadicCube` on `Fin 1 → ℝ`. -/
theorem dyadicCube1D_eq_preimage_dyadicCube (k m : ℤ) :
    dyadicCube1D k m = (fun x (_ : Fin 1) ↦ x) ⁻¹' TauCeti.dyadicCube k (fun _ ↦ m) := by
  ext x
  rw [mem_preimage, TauCeti.dyadicCube_eq_pi, mem_univ_pi]
  simp [dyadicCube1D]

/-- A product of 1D dyadic intervals at level `k` is `TauCeti.dyadicCube`. -/
theorem dyadicCube_eq_pi_dyadicCube1D {ι : Type*} (k : ℤ) (m : ι → ℤ) :
    TauCeti.dyadicCube k m = Set.univ.pi fun i ↦ dyadicCube1D k (m i) := by
  rw [TauCeti.dyadicCube_eq_pi]
  rfl

/-- Characterization of membership in `dyadicCube1D k m` by floor division. -/
theorem mem_dyadicCube1D_iff_floor {k m : ℤ} {x : ℝ} :
    x ∈ dyadicCube1D k m ↔ ⌊x / 2 ^ k⌋ = m := by
  rw [dyadicCube1D_eq_preimage_dyadicCube, mem_preimage, TauCeti.mem_dyadicCube, funext_iff]
  simp [TauCeti.dyadicIndex_apply]

/-- Every 1D dyadic interval is Borel measurable. -/
theorem measurableSet_dyadicCube1D (k m : ℤ) : MeasurableSet (dyadicCube1D k m) :=
  measurableSet_Ico

/-- Every 1D dyadic interval is nonempty. -/
theorem dyadicCube1D_nonempty (k m : ℤ) : (dyadicCube1D k m).Nonempty := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  exact ⟨(m : ℝ) * 2 ^ k, le_rfl, by nlinarith⟩

/-- The Lebesgue measure of `dyadicCube1D k m` is `2^k`. -/
theorem volume_dyadicCube1D (k m : ℤ) :
    volume (dyadicCube1D k m) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [dyadicCube1D, Real.volume_Ico]
  congr 1
  ring

/-- Every 1D dyadic interval has positive Lebesgue measure. -/
theorem volume_dyadicCube1D_pos (k m : ℤ) : 0 < volume (dyadicCube1D k m) := by
  rw [volume_dyadicCube1D]
  exact ENNReal.ofReal_pos.2 (zpow_pos two_pos k)

/-- Every 1D dyadic interval has finite Lebesgue measure. -/
theorem volume_dyadicCube1D_ne_top (k m : ℤ) : volume (dyadicCube1D k m) ≠ ⊤ := by
  rw [volume_dyadicCube1D]
  exact ENNReal.ofReal_ne_top

/-- Two 1D dyadic intervals at the same level are disjoint if and only if their indices differ. -/
@[simp]
theorem disjoint_dyadicCube1D {k m₁ m₂ : ℤ} :
    Disjoint (dyadicCube1D k m₁) (dyadicCube1D k m₂) ↔ m₁ ≠ m₂ := by
  refine ⟨fun h hm ↦ ?_, fun h ↦ ?_⟩
  · subst hm
    exact (dyadicCube1D_nonempty k m₁).ne_empty (disjoint_self.1 h)
  · rw [dyadicCube1D_eq_preimage_dyadicCube, dyadicCube1D_eq_preimage_dyadicCube]
    refine (TauCeti.disjoint_dyadicCube (ι := Fin 1).2 fun heq ↦ h ?_).preimage _
    exact congr_fun heq 0

/-- Two 1D dyadic intervals are equal if and only if they have the same level and position. -/
theorem dyadicCube1D_inj {j k m₁ m₂ : ℤ} :
    dyadicCube1D j m₁ = dyadicCube1D k m₂ ↔ j = k ∧ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hvol : volume (dyadicCube1D j m₁) = volume (dyadicCube1D k m₂) := congrArg volume h
    rw [volume_dyadicCube1D, volume_dyadicCube1D,
      ENNReal.ofReal_eq_ofReal_iff (zpow_nonneg zero_le_two j) (zpow_nonneg zero_le_two k)] at hvol
    have hjk : j = k := zpow_right_injective₀ two_pos (by norm_num) hvol
    subst hjk
    have hnd : ¬ Disjoint (dyadicCube1D j m₁) (dyadicCube1D j m₂) := by
      intro hd
      rw [h] at hd
      exact (dyadicCube1D_nonempty j m₂).ne_empty (disjoint_self.1 hd)
    exact ⟨rfl, not_ne_iff.1 ((not_congr disjoint_dyadicCube1D).1 hnd)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For `j ≤ k`, a level-`j` dyadic interval is either contained in or disjoint from any level-`k`
dyadic interval. -/
theorem dyadicCube1D_subset_or_disjoint {j k : ℤ} (hjk : j ≤ k) (m₁ m₂ : ℤ) :
    dyadicCube1D j m₁ ⊆ dyadicCube1D k m₂ ∨
      Disjoint (dyadicCube1D j m₁) (dyadicCube1D k m₂) := by
  rw [dyadicCube1D_eq_preimage_dyadicCube, dyadicCube1D_eq_preimage_dyadicCube]
  rcases TauCeti.dyadicCube_subset_or_disjoint (ι := Fin 1) hjk (fun _ ↦ m₁) (fun _ ↦ m₂) with
    hsub | hdisj
  · exact Or.inl (preimage_mono hsub)
  · exact Or.inr (hdisj.preimage _)

/-- Any two 1D dyadic intervals satisfy the nesting dichotomy: one is contained in the other or
they are disjoint. -/
theorem dyadicCube1D_dichotomy (j k m₁ m₂ : ℤ) :
    dyadicCube1D j m₁ ⊆ dyadicCube1D k m₂ ∨
      dyadicCube1D k m₂ ⊆ dyadicCube1D j m₁ ∨
      Disjoint (dyadicCube1D j m₁) (dyadicCube1D k m₂) := by
  rcases le_total j k with hjk | hkj
  · rcases dyadicCube1D_subset_or_disjoint hjk m₁ m₂ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases dyadicCube1D_subset_or_disjoint hkj m₂ m₁ with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)

/-- The 1D shifted dyadic interval `I^ω(k, m)` with shift parameter `ω : Fin 3`. -/
noncomputable def shiftedDyadicInterval (ω : Fin 3) (k m : ℤ) : Set ℝ :=
  Set.Ico (((m : ℝ) + (shiftedSign k : ℝ) * (ω.val : ℝ) / 3) * 2 ^ k)
    (((m : ℝ) + 1 + (shiftedSign k : ℝ) * (ω.val : ℝ) / 3) * 2 ^ k)

lemma shiftedDyadicInterval_def (ω : Fin 3) (k m : ℤ) :
    shiftedDyadicInterval ω k m =
      Set.Ico (((m : ℝ) + (shiftedSign k : ℝ) * (ω.val : ℝ) / 3) * 2 ^ k)
        (((m : ℝ) + 1 + (shiftedSign k : ℝ) * (ω.val : ℝ) / 3) * 2 ^ k) := rfl

@[simp, grind =]
lemma mem_shiftedDyadicInterval {ω : Fin 3} {k m : ℤ} {x : ℝ} :
    x ∈ shiftedDyadicInterval ω k m ↔
      ((m : ℝ) + (shiftedSign k : ℝ) * (ω.val : ℝ) / 3) * 2 ^ k ≤ x ∧
        x < ((m : ℝ) + 1 + (shiftedSign k : ℝ) * (ω.val : ℝ) / 3) * 2 ^ k := Iff.rfl

/-- Bridge from `MeasureTheory.shiftedDyadicInterval` to `MeasureTheory.shiftedDyadicCube` on
`Fin 1 → ℝ`. -/
theorem shiftedDyadicInterval_eq_preimage_shiftedDyadicCube (ω : Fin 3) (k m : ℤ) :
    shiftedDyadicInterval ω k m =
      (fun x (_ : Fin 1) ↦ x) ⁻¹' shiftedDyadicCube (fun _ ↦ ω) k (fun _ ↦ m) := by
  ext x
  rw [mem_preimage, shiftedDyadicCube_eq_pi, mem_univ_pi]
  simp [shiftedDyadicInterval]

/-- A product of 1D shifted dyadic intervals at level `k` is `MeasureTheory.shiftedDyadicCube`. -/
theorem shiftedDyadicCube_eq_pi_shiftedDyadicInterval {ι : Type*} (ω : ι → Fin 3) (k : ℤ)
    (m : ι → ℤ) :
    shiftedDyadicCube ω k m = Set.univ.pi fun i ↦ shiftedDyadicInterval (ω i) k (m i) := by
  rw [shiftedDyadicCube_eq_pi]
  rfl

/-- The zero-shift interval `shiftedDyadicInterval 0 k m` equals `dyadicCube1D k m`. -/
@[simp]
theorem shiftedDyadicInterval_zero (k m : ℤ) :
    shiftedDyadicInterval 0 k m = dyadicCube1D k m := by
  simp [shiftedDyadicInterval, dyadicCube1D]

/-- Every 1D shifted dyadic interval is Borel measurable. -/
theorem measurableSet_shiftedDyadicInterval (ω : Fin 3) (k m : ℤ) :
    MeasurableSet (shiftedDyadicInterval ω k m) := measurableSet_Ico

/-- Every 1D shifted dyadic interval is nonempty. -/
theorem shiftedDyadicInterval_nonempty (ω : Fin 3) (k m : ℤ) :
    (shiftedDyadicInterval ω k m).Nonempty := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  refine ⟨((m : ℝ) + (shiftedSign k : ℝ) * (ω.val : ℝ) / 3) * 2 ^ k, le_rfl, ?_⟩
  nlinarith

/-- The Lebesgue measure of `shiftedDyadicInterval ω k m` is `2^k`. -/
theorem volume_shiftedDyadicInterval (ω : Fin 3) (k m : ℤ) :
    volume (shiftedDyadicInterval ω k m) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [shiftedDyadicInterval, Real.volume_Ico]
  congr 1
  ring

/-- **1D three-lattice covering lemma**: any closed interval `[a, b]` with `a ≤ b` and
`b - a < 2^k / 3` is contained in `shiftedDyadicInterval ω k m` for some `ω : Fin 3` and `m : ℤ`. -/
theorem exists_shiftedDyadicInterval_superset_Icc {k : ℤ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : b - a < 2 ^ k / 3) :
    ∃ (ω : Fin 3) (m : ℤ), Set.Icc a b ⊆ shiftedDyadicInterval ω k m := by
  obtain ⟨ω, m, hcov⟩ := exists_shiftedDyadicCube_superset_pi_Icc (ι := Fin 1)
    (k := k) (a := fun _ ↦ a) (b := fun _ ↦ b) (fun _ ↦ hab) (fun _ ↦ hdiff)
  refine ⟨ω 0, m 0, fun x hx ↦ ?_⟩
  have hxpi : (fun _ : Fin 1 ↦ x) ∈ Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b := fun _ _ ↦ hx
  have hmem := hcov hxpi
  rw [shiftedDyadicCube_eq_pi_shiftedDyadicInterval, mem_univ_pi] at hmem
  exact hmem 0

end OneDimDyadic

/-! ### 2. Axis-Parallel, Dyadic, and Zygmund Rectangles in `Fin d → ℝ` -/

section Rectangles

/-- A dyadic rectangle in `Fin d → ℝ` with coordinate scales `k : Fin d → ℤ` and positions
`m : Fin d → ℤ`. -/
noncomputable def dyadicRectangle {d : ℕ} (k m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ dyadicCube1D (k i) (m i)

lemma dyadicRectangle_def {d : ℕ} (k m : Fin d → ℤ) :
    dyadicRectangle k m = Set.univ.pi fun i ↦ dyadicCube1D (k i) (m i) := rfl

@[simp, grind =]
lemma mem_dyadicRectangle {d : ℕ} {k m : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ dyadicRectangle k m ↔ ∀ i, x i ∈ dyadicCube1D (k i) (m i) := by
  simp [dyadicRectangle]

/-- A uniform-scale dyadic rectangle equals `TauCeti.dyadicCube`. -/
theorem dyadicRectangle_const_eq_dyadicCube {d : ℕ} (k : ℤ) (m : Fin d → ℤ) :
    dyadicRectangle (fun _ ↦ k) m = TauCeti.dyadicCube k m := by
  rw [dyadicRectangle, dyadicCube_eq_pi_dyadicCube1D]

/-- A shifted dyadic rectangle in `Fin d → ℝ` with shifts `ω`, scales `k`, and positions `m`. -/
noncomputable def shiftedDyadicRectangle {d : ℕ} (ω : Fin d → Fin 3) (k m : Fin d → ℤ) :
    Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ shiftedDyadicInterval (ω i) (k i) (m i)

lemma shiftedDyadicRectangle_def {d : ℕ} (ω : Fin d → Fin 3) (k m : Fin d → ℤ) :
    shiftedDyadicRectangle ω k m =
      Set.univ.pi fun i ↦ shiftedDyadicInterval (ω i) (k i) (m i) := rfl

@[simp, grind =]
lemma mem_shiftedDyadicRectangle {d : ℕ} {ω : Fin d → Fin 3} {k m : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ shiftedDyadicRectangle ω k m ↔
      ∀ i, x i ∈ shiftedDyadicInterval (ω i) (k i) (m i) := by
  simp [shiftedDyadicRectangle]

/-- A uniform-scale shifted dyadic rectangle equals `MeasureTheory.shiftedDyadicCube`. -/
theorem shiftedDyadicRectangle_const_eq_shiftedDyadicCube {d : ℕ} (ω : Fin d → Fin 3) (k : ℤ)
    (m : Fin d → ℤ) :
    shiftedDyadicRectangle ω (fun _ ↦ k) m = shiftedDyadicCube ω k m := by
  rw [shiftedDyadicRectangle, shiftedDyadicCube_eq_pi_shiftedDyadicInterval]

@[simp]
theorem shiftedDyadicRectangle_zero {d : ℕ} (k m : Fin d → ℤ) :
    shiftedDyadicRectangle (fun _ : Fin d ↦ (0 : Fin 3)) k m = dyadicRectangle k m := by
  ext x
  simp

/-- The family of all dyadic rectangles in `Fin d → ℝ`. -/
def dyadicRectangles (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {R | ∃ k m, R = dyadicRectangle k m}

lemma dyadicRectangles_def (d : ℕ) :
    dyadicRectangles d = {R | ∃ k m, R = dyadicRectangle k m} := rfl

@[simp, grind =]
lemma mem_dyadicRectangles {d : ℕ} {R : Set (Fin d → ℝ)} :
    R ∈ dyadicRectangles d ↔ ∃ k m, R = dyadicRectangle k m := Iff.rfl

/-- The family of all `ω`-shifted dyadic rectangles in `Fin d → ℝ`. -/
def shiftedDyadicRectangles {d : ℕ} (ω : Fin d → Fin 3) : Set (Set (Fin d → ℝ)) :=
  {R | ∃ k m, R = shiftedDyadicRectangle ω k m}

lemma shiftedDyadicRectangles_def {d : ℕ} (ω : Fin d → Fin 3) :
    shiftedDyadicRectangles ω = {R | ∃ k m, R = shiftedDyadicRectangle ω k m} := rfl

@[simp, grind =]
lemma mem_shiftedDyadicRectangles {d : ℕ} {ω : Fin d → Fin 3} {R : Set (Fin d → ℝ)} :
    R ∈ shiftedDyadicRectangles ω ↔ ∃ k m, R = shiftedDyadicRectangle ω k m := Iff.rfl

/-- Predicate characterizing bounded non-degenerate axis-parallel rectangles in `Fin d → ℝ`:
products of order-connected intervals sandwiched between `(aᵢ, bᵢ)` and `[aᵢ, bᵢ]` with
`aᵢ < bᵢ`. -/
def IsAxisParallelRectangle {d : ℕ} (R : Set (Fin d → ℝ)) : Prop :=
  ∃ s : Fin d → Set ℝ,
    (∀ i, (s i).OrdConnected) ∧
    (∀ i, ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ s i ∧ s i ⊆ Set.Icc a b) ∧
    R = Set.univ.pi s

lemma isAxisParallelRectangle_def {d : ℕ} (R : Set (Fin d → ℝ)) :
    IsAxisParallelRectangle R =
      (∃ s : Fin d → Set ℝ,
        (∀ i, (s i).OrdConnected) ∧
        (∀ i, ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ s i ∧ s i ⊆ Set.Icc a b) ∧
        R = Set.univ.pi s) := rfl

@[simp, grind =]
lemma isAxisParallelRectangle_iff {d : ℕ} {R : Set (Fin d → ℝ)} :
    IsAxisParallelRectangle R ↔
      ∃ s : Fin d → Set ℝ,
        (∀ i, (s i).OrdConnected) ∧
        (∀ i, ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ s i ∧ s i ⊆ Set.Icc a b) ∧
        R = Set.univ.pi s := Iff.rfl

/-- The family of all bounded non-degenerate axis-parallel rectangles in `Fin d → ℝ`. -/
def axisParallelRectangles (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {R | IsAxisParallelRectangle R}

lemma axisParallelRectangles_def (d : ℕ) :
    axisParallelRectangles d = {R | IsAxisParallelRectangle R} := rfl

@[simp, grind =]
lemma mem_axisParallelRectangles {d : ℕ} {R : Set (Fin d → ℝ)} :
    R ∈ axisParallelRectangles d ↔ IsAxisParallelRectangle R := Iff.rfl

/-- The Zygmund family of dyadic rectangles in `Fin d → ℝ` determined by a scale-coupling
function `Φ : (Fin (d - 1) → ℤ) → ℤ`, where the last coordinate scale is `Φ k`. -/
noncomputable def zygmundFamily (d : ℕ) (Φ : (Fin (d - 1) → ℤ) → ℤ) : Set (Set (Fin d → ℝ)) :=
  {R | ∃ (k : Fin (d - 1) → ℤ) (m : Fin d → ℤ),
    R = dyadicRectangle (fun i ↦ if h : i.val < d - 1 then k ⟨i.val, h⟩ else Φ k) m}

lemma zygmundFamily_def (d : ℕ) (Φ : (Fin (d - 1) → ℤ) → ℤ) :
    zygmundFamily d Φ =
      {R | ∃ (k : Fin (d - 1) → ℤ) (m : Fin d → ℤ),
        R = dyadicRectangle (fun i ↦ if h : i.val < d - 1 then k ⟨i.val, h⟩ else Φ k) m} := rfl

@[simp, grind =]
lemma mem_zygmundFamily {d : ℕ} {Φ : (Fin (d - 1) → ℤ) → ℤ} {R : Set (Fin d → ℝ)} :
    R ∈ zygmundFamily d Φ ↔
      ∃ (k : Fin (d - 1) → ℤ) (m : Fin d → ℤ),
        R = dyadicRectangle (fun i ↦ if h : i.val < d - 1 then k ⟨i.val, h⟩ else Φ k) m :=
  Iff.rfl

/-- Every dyadic rectangle is nonempty. -/
theorem dyadicRectangle_nonempty {d : ℕ} (k m : Fin d → ℤ) : (dyadicRectangle k m).Nonempty := by
  have hex : ∀ i : Fin d, ∃ x : ℝ, x ∈ dyadicCube1D (k i) (m i) :=
    fun i ↦ dyadicCube1D_nonempty (k i) (m i)
  choose x hx using hex
  exact ⟨x, mem_dyadicRectangle.2 hx⟩

/-- Every shifted dyadic rectangle is nonempty. -/
theorem shiftedDyadicRectangle_nonempty {d : ℕ} (ω : Fin d → Fin 3) (k m : Fin d → ℤ) :
    (shiftedDyadicRectangle ω k m).Nonempty := by
  have hex : ∀ i : Fin d, ∃ x : ℝ, x ∈ shiftedDyadicInterval (ω i) (k i) (m i) :=
    fun i ↦ shiftedDyadicInterval_nonempty (ω i) (k i) (m i)
  choose x hx using hex
  exact ⟨x, mem_shiftedDyadicRectangle.2 hx⟩

/-- Two dyadic rectangles coincide if and only if their scale and position tuples coincide. -/
theorem dyadicRectangle_inj {d : ℕ} {k₁ k₂ m₁ m₂ : Fin d → ℤ} :
    dyadicRectangle k₁ m₁ = dyadicRectangle k₂ m₂ ↔ k₁ = k₂ ∧ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hpi : ∀ i : Fin d, dyadicCube1D (k₁ i) (m₁ i) = dyadicCube1D (k₂ i) (m₂ i) := by
      have hne : ∀ i : Fin d, (dyadicCube1D (k₁ i) (m₁ i)).Nonempty :=
        fun i ↦ dyadicCube1D_nonempty (k₁ i) (m₁ i)
      intro i
      ext x
      have hx : ∀ j : Fin d, ∃ y, y ∈ dyadicCube1D (k₁ j) (m₁ j) := hne
      choose y hy using hx
      let f : Fin d → ℝ := Function.update y i x
      have hf₁ : x ∈ dyadicCube1D (k₁ i) (m₁ i) ↔ f ∈ dyadicRectangle k₁ m₁ := by
        refine ⟨fun hxi ↦ mem_dyadicRectangle.2 fun j ↦ ?_, fun hf ↦ ?_⟩
        · by_cases hj : j = i
          · subst hj; simpa [f] using hxi
          · simpa [f, hj] using hy j
        · simpa [f] using mem_dyadicRectangle.1 hf i
      have hf₂ : x ∈ dyadicCube1D (k₂ i) (m₂ i) ↔ f ∈ dyadicRectangle k₂ m₂ := by
        refine ⟨fun hxi ↦ mem_dyadicRectangle.2 fun j ↦ ?_, fun hf ↦ ?_⟩
        · by_cases hj : j = i
          · subst hj; simpa [f] using hxi
          · have hf' : Function.update y i (y i) ∈ dyadicRectangle k₁ m₁ := by
              rw [Function.update_eq_self]
              exact mem_dyadicRectangle.2 hy
            rw [h] at hf'
            simpa [f, hj] using mem_dyadicRectangle.1 hf' j
        · simpa [f] using mem_dyadicRectangle.1 hf i
      rw [hf₁, hf₂, h]
    constructor
    · ext i; exact (dyadicCube1D_inj.1 (hpi i)).1
    · ext i; exact (dyadicCube1D_inj.1 (hpi i)).2
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every dyadic rectangle is Borel measurable. -/
theorem measurableSet_dyadicRectangle {d : ℕ} (k m : Fin d → ℤ) :
    MeasurableSet (dyadicRectangle k m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_dyadicCube1D _ _

/-- Every shifted dyadic rectangle is Borel measurable. -/
theorem measurableSet_shiftedDyadicRectangle {d : ℕ} (ω : Fin d → Fin 3) (k m : Fin d → ℤ) :
    MeasurableSet (shiftedDyadicRectangle ω k m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_shiftedDyadicInterval _ _ _

/-- The Lebesgue measure of `dyadicRectangle k m` is `∏ i, ENNReal.ofReal (2 ^ k i)`. -/
theorem volume_dyadicRectangle {d : ℕ} (k m : Fin d → ℤ) :
    volume (dyadicRectangle k m) = ∏ i : Fin d, ENNReal.ofReal ((2 : ℝ) ^ k i) := by
  rw [dyadicRectangle, volume_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact volume_dyadicCube1D (k i) (m i)

/-- The Lebesgue measure of `shiftedDyadicRectangle ω k m` is `∏ i, ENNReal.ofReal (2 ^ k i)`. -/
theorem volume_shiftedDyadicRectangle {d : ℕ} (ω : Fin d → Fin 3) (k m : Fin d → ℤ) :
    volume (shiftedDyadicRectangle ω k m) = ∏ i : Fin d, ENNReal.ofReal ((2 : ℝ) ^ k i) := by
  rw [shiftedDyadicRectangle, volume_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact volume_shiftedDyadicInterval (ω i) (k i) (m i)

/-- Every dyadic rectangle has positive Lebesgue measure. -/
theorem volume_dyadicRectangle_pos {d : ℕ} (k m : Fin d → ℤ) :
    0 < volume (dyadicRectangle k m) := by
  rw [volume_dyadicRectangle, pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (ENNReal.ofReal_pos.2 (zpow_pos two_pos (k i))).ne'

/-- Every dyadic rectangle has finite Lebesgue measure. -/
theorem volume_dyadicRectangle_ne_top {d : ℕ} (k m : Fin d → ℤ) :
    volume (dyadicRectangle k m) ≠ ⊤ := by
  rw [volume_dyadicRectangle]
  exact ENNReal.prod_ne_top fun i _ ↦ ENNReal.ofReal_ne_top

private lemma eq_interval_of_Ioo_subset_Icc {s : Set ℝ} {a b : ℝ} (hab : a < b)
    (h1 : Set.Ioo a b ⊆ s) (h2 : s ⊆ Set.Icc a b) :
    s = Set.Icc a b ∨ s = Set.Ico a b ∨ s = Set.Ioc a b ∨ s = Set.Ioo a b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · refine Or.inl (Subset.antisymm h2 fun x hx ↦ ?_)
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact ha
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact hb
      · exact h1 ⟨hax, hxb⟩
  · refine Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)))
    · have hcc := h2 hx
      exact ⟨hcc.1, lt_of_le_of_ne hcc.2 fun hxb ↦ hb (hxb ▸ hx)⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact ha
      · exact h1 ⟨hax, hx.2⟩
  · refine Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_))))
    · have hcc := h2 hx
      exact ⟨lt_of_le_of_ne hcc.1 fun hax ↦ ha (hax.symm ▸ hx), hcc.2⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact hb
      · exact h1 ⟨hx.1, hxb⟩
  · refine Or.inr (Or.inr (Or.inr (Subset.antisymm (fun x hx ↦ ?_) h1)))
    have hcc := h2 hx
    exact ⟨lt_of_le_of_ne hcc.1 fun hax ↦ ha (hax.symm ▸ hx),
      lt_of_le_of_ne hcc.2 fun hxb ↦ hb (hxb ▸ hx)⟩

private lemma measurableSet_of_Ioo_subset_Icc {s : Set ℝ} {a b : ℝ} (hab : a < b)
    (h1 : Set.Ioo a b ⊆ s) (h2 : s ⊆ Set.Icc a b) : MeasurableSet s := by
  rcases eq_interval_of_Ioo_subset_Icc hab h1 h2 with rfl | rfl | rfl | rfl
  · exact measurableSet_Icc
  · exact measurableSet_Ico
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo

private lemma volume_of_Ioo_subset_Icc {s : Set ℝ} {a b : ℝ} (hab : a < b)
    (h1 : Set.Ioo a b ⊆ s) (h2 : s ⊆ Set.Icc a b) :
    volume s = ENNReal.ofReal (b - a) := by
  rcases eq_interval_of_Ioo_subset_Icc hab h1 h2 with rfl | rfl | rfl | rfl
  · exact Real.volume_Icc
  · exact Real.volume_Ico
  · exact Real.volume_Ioc
  · exact Real.volume_Ioo

/-- Every dyadic rectangle is an axis-parallel rectangle. -/
theorem dyadicRectangle_mem_axisParallelRectangles {d : ℕ} (k m : Fin d → ℤ) :
    dyadicRectangle k m ∈ axisParallelRectangles d := by
  refine ⟨fun i ↦ dyadicCube1D (k i) (m i), fun _ ↦ ordConnected_Ico, fun i ↦ ?_, rfl⟩
  have h2 : (0 : ℝ) < 2 ^ k i := zpow_pos two_pos (k i)
  refine ⟨(m i : ℝ) * 2 ^ k i, ((m i : ℝ) + 1) * 2 ^ k i, by nlinarith,
    Ioo_subset_Ico_self, Ico_subset_Icc_self⟩

/-- Every axis-parallel rectangle in `Fin d → ℝ` is Borel measurable. -/
theorem measurableSet_of_mem_axisParallelRectangles {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : R ∈ axisParallelRectangles d) : MeasurableSet R := by
  rcases hR with ⟨s, _, hs, rfl⟩
  refine MeasurableSet.univ_pi fun i ↦ ?_
  obtain ⟨a, b, hab, h1, h2⟩ := hs i
  exact measurableSet_of_Ioo_subset_Icc hab h1 h2

/-- Every axis-parallel rectangle in `Fin d → ℝ` has positive Lebesgue measure. -/
theorem volume_pos_of_mem_axisParallelRectangles {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : R ∈ axisParallelRectangles d) : 0 < volume R := by
  rcases hR with ⟨s, _, hs, rfl⟩
  rw [volume_pi, Measure.pi_pi, pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
  obtain ⟨a, b, hab, h1, h2⟩ := hs i
  rw [volume_of_Ioo_subset_Icc hab h1 h2]
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'

/-- Every axis-parallel rectangle in `Fin d → ℝ` has finite Lebesgue measure. -/
theorem volume_lt_top_of_mem_axisParallelRectangles {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : R ∈ axisParallelRectangles d) : volume R < ⊤ := by
  rcases hR with ⟨s, _, hs, rfl⟩
  rw [volume_pi, Measure.pi_pi]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  obtain ⟨a, b, hab, h1, h2⟩ := hs i
  rw [volume_of_Ioo_subset_Icc hab h1 h2]
  exact ENNReal.ofReal_lt_top

/-- The family of all dyadic rectangles in `Fin d → ℝ` is countable. -/
theorem countable_dyadicRectangles (d : ℕ) : (dyadicRectangles d).Countable := by
  have hsub : dyadicRectangles d = Set.range fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      dyadicRectangle p.1 p.2 := by
    ext R
    simp [dyadicRectangles, eq_comm]
  rw [hsub]
  exact Set.countable_range _

/-- Every subfamily of `dyadicRectangles d` is countable. -/
theorem countable_subset_dyadicRectangles {d : ℕ} {ℰ : Set (Set (Fin d → ℝ))}
    (hℰ : ℰ ⊆ dyadicRectangles d) : ℰ.Countable :=
  (countable_dyadicRectangles d).mono hℰ

/-- Every Zygmund family is contained in `dyadicRectangles d`. -/
theorem zygmundFamily_subset_dyadicRectangles (d : ℕ) (Φ : (Fin (d - 1) → ℤ) → ℤ) :
    zygmundFamily d Φ ⊆ dyadicRectangles d := by
  rintro R ⟨k, m, rfl⟩
  exact ⟨_, m, rfl⟩

/-- **Three-lattice covering theorem for axis-parallel rectangles**: every axis-parallel
rectangle `R` in `Fin d → ℝ` is contained in a shifted dyadic rectangle of volume at most
`6^d * volume R`. -/
theorem exists_shiftedDyadicRectangle_superset_of_isAxisParallelRectangle {d : ℕ}
    {R : Set (Fin d → ℝ)} (hR : R ∈ axisParallelRectangles d) :
    ∃ (ω : Fin d → Fin 3) (k m : Fin d → ℤ),
      R ⊆ shiftedDyadicRectangle ω k m ∧
        volume (shiftedDyadicRectangle ω k m) ≤ (6 : ℝ≥0∞) ^ d * volume R := by
  rcases hR with ⟨s, _, hs, rfl⟩
  have h1d : ∀ i : Fin d, ∃ p : Fin 3 × ℤ × ℤ × ℝ × ℝ,
      p.2.2.2.1 < p.2.2.2.2 ∧
      Set.Ioo p.2.2.2.1 p.2.2.2.2 ⊆ s i ∧
      s i ⊆ Set.Icc p.2.2.2.1 p.2.2.2.2 ∧
      Set.Icc p.2.2.2.1 p.2.2.2.2 ⊆ shiftedDyadicInterval p.1 p.2.1 p.2.2.1 ∧
      (2 : ℝ) ^ p.2.1 ≤ 6 * (p.2.2.2.2 - p.2.2.2.1) := by
    intro i
    obtain ⟨a, b, hab, h1, h2⟩ := hs i
    set r : ℝ := 3 * (b - a)
    have hr : 0 < r := by positivity
    set k : ℤ := ⌊Real.log r / Real.log 2⌋ + 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hkm1 : ((k - 1 : ℤ) : ℝ) ≤ Real.log r / Real.log 2 := by
      have : (k - 1 : ℤ) = ⌊Real.log r / Real.log 2⌋ := by omega
      rw [this]
      exact Int.floor_le _
    have hlt_k : Real.log r / Real.log 2 < (k : ℝ) := by
      simp [k]
    have hpow_le : (2 : ℝ) ^ (k - 1) ≤ r := by
      have hexp : Real.exp (((k - 1 : ℤ) : ℝ) * Real.log 2) ≤ Real.exp (Real.log r) :=
        Real.exp_le_exp.2 ((le_div_iff₀ hlog2).1 hkm1)
      rw [Real.exp_log hr] at hexp
      have heq : Real.exp (((k - 1 : ℤ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (k - 1) := by
        rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_intCast]
      rwa [heq] at hexp
    have hr_lt : r < (2 : ℝ) ^ k := by
      have hexp : Real.exp (Real.log r) < Real.exp ((k : ℝ) * Real.log 2) :=
        Real.exp_lt_exp.2 ((div_lt_iff₀ hlog2).1 hlt_k)
      rw [Real.exp_log hr] at hexp
      have heq : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
        rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_intCast]
      rwa [heq] at hexp
    have hdiff : b - a < (2 : ℝ) ^ k / 3 := by
      dsimp only [r] at hr_lt
      linarith
    have hle6 : (2 : ℝ) ^ k ≤ 6 * (b - a) := by
      have hsub : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [zpow_add_one₀ two_ne_zero, mul_comm]
      rw [hsub]
      dsimp only [r] at hpow_le
      linarith
    obtain ⟨ωi, mi, hcov⟩ := exists_shiftedDyadicInterval_superset_Icc hab.le hdiff
    exact ⟨(ωi, k, mi, a, b), hab, h1, h2, hcov, hle6⟩
  choose p hp using h1d
  refine ⟨fun i ↦ (p i).1, fun i ↦ (p i).2.1, fun i ↦ (p i).2.2.1, ?_, ?_⟩
  · intro x hx
    rw [mem_shiftedDyadicRectangle]
    intro i
    exact (hp i).2.2.2.1 ((hp i).2.2.1 (hx i (mem_univ i)))
  · rw [volume_shiftedDyadicRectangle, volume_pi, Measure.pi_pi]
    have hvol_s : ∀ i : Fin d, volume (s i) = ENNReal.ofReal ((p i).2.2.2.2 - (p i).2.2.2.1) :=
      fun i ↦ volume_of_Ioo_subset_Icc (hp i).1 (hp i).2.1 (hp i).2.2.1
    simp_rw [hvol_s]
    calc ∏ i : Fin d, ENNReal.ofReal ((2 : ℝ) ^ (p i).2.1)
        ≤ ∏ i : Fin d, ENNReal.ofReal (6 * ((p i).2.2.2.2 - (p i).2.2.2.1)) := by
          refine Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (hp i).2.2.2.2
      _ = ∏ i : Fin d, ((6 : ℝ≥0∞) * ENNReal.ofReal ((p i).2.2.2.2 - (p i).2.2.2.1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = (6 : ℝ≥0∞) ^ d * ∏ i : Fin d, ENNReal.ofReal ((p i).2.2.2.2 - (p i).2.2.2.1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Rectangles

/-! ### 3. Geometric Maximal Operators, Orlicz Weight `ψ_k`, Sparsity, Shadow, and Height -/

section GeometricMaximal

/-- The geometric maximal operator associated to a family `ℰ : Set (Set α)` and measure `μ`:
`M_ℰ f x = sup_{R ∈ ℰ} 1_R(x) ⨍_R ‖f‖ₑ dμ`. -/
noncomputable def geometricMaximal {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (ℰ : Set (Set α)) (f : α → E) (x : α) : ℝ≥0∞ :=
  ⨆ R ∈ ℰ, R.indicator (fun _ ↦ ⨍⁻ y in R, ‖f y‖ₑ ∂μ) x

lemma geometricMaximal_def {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (ℰ : Set (Set α)) (f : α → E) (x : α) :
    geometricMaximal μ ℰ f x = ⨆ R ∈ ℰ, R.indicator (fun _ ↦ ⨍⁻ y in R, ‖f y‖ₑ ∂μ) x := rfl

/-- If `x ∈ R` and `R ∈ ℰ`, then `⨍⁻ y in R, ‖f y‖ₑ ∂μ ≤ geometricMaximal μ ℰ f x`. -/
theorem setLAverage_le_geometricMaximal {α E : Type*} [MeasurableSpace α] [ENorm E]
    {μ : Measure α} {ℰ : Set (Set α)} {f : α → E} {R : Set α} {x : α}
    (hR : R ∈ ℰ) (hx : x ∈ R) :
    ⨍⁻ y in R, ‖f y‖ₑ ∂μ ≤ geometricMaximal μ ℰ f x := by
  refine le_iSup₂_of_le R hR ?_
  rw [indicator_of_mem hx]

/-- Monotonicity of `geometricMaximal` in the family `ℰ`. -/
theorem geometricMaximal_mono_family {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) {ℰ₁ ℰ₂ : Set (Set α)} (hℰ : ℰ₁ ⊆ ℰ₂) (f : α → E) (x : α) :
    geometricMaximal μ ℰ₁ f x ≤ geometricMaximal μ ℰ₂ f x :=
  iSup₂_le fun R hR ↦ le_iSup₂_of_le R (hℰ hR) le_rfl

/-- Monotonicity of `geometricMaximal` in the pointwise enorm of `f`. -/
theorem geometricMaximal_mono_fun {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (ℰ : Set (Set α)) {f g : α → E} (hfg : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : α) :
    geometricMaximal μ ℰ f x ≤ geometricMaximal μ ℰ g x := by
  refine iSup₂_mono fun R _ ↦ ?_
  by_cases hx : x ∈ R
  · simp only [indicator_of_mem hx]
    exact setLAverage_mono_ae R (.of_forall hfg)
  · simp [indicator_of_notMem hx]

/-- For a countable family of measurable sets, `geometricMaximal μ ℰ f` is measurable. -/
theorem measurable_geometricMaximal {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) {ℰ : Set (Set α)} (hℰ : ℰ.Countable)
    (hmeas : ∀ R ∈ ℰ, MeasurableSet R) (f : α → E) :
    Measurable (geometricMaximal μ ℰ f) := by
  unfold geometricMaximal
  exact Measurable.biSup (s := ℰ) hℰ fun R hR ↦ measurable_const.indicator (hmeas R hR)

/-- The Orlicz-Zygmund weight `ψ_k(x) = x * (log (e + x))^k` on `ℝ≥0∞`. At `x = ⊤`,
`x.toReal = 0` and `log(e + 0) = 1`, so `psiLog k ⊤ = ⊤`. -/
noncomputable def psiLog (k : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  x * ENNReal.ofReal (Real.log (Real.exp 1 + x.toReal)) ^ k

lemma psiLog_def (k : ℕ) (x : ℝ≥0∞) :
    psiLog k x = x * ENNReal.ofReal (Real.log (Real.exp 1 + x.toReal)) ^ k := rfl

@[grind =]
lemma psiLog_apply (k : ℕ) (x : ℝ≥0∞) :
    psiLog k x = x * ENNReal.ofReal (Real.log (Real.exp 1 + x.toReal)) ^ k := rfl

@[simp]
theorem psiLog_zero (k : ℕ) : psiLog k 0 = 0 := by
  simp [psiLog]

@[simp]
theorem psiLog_top (k : ℕ) : psiLog k ⊤ = ⊤ := by
  simp [psiLog, Real.log_exp]

@[simp]
theorem psiLog_exponent_zero (x : ℝ≥0∞) : psiLog 0 x = x := by
  simp [psiLog]

/-- `psiLog k x` dominates `x` for all `k : ℕ` and `x : ℝ≥0∞`. -/
theorem le_psiLog (k : ℕ) (x : ℝ≥0∞) : x ≤ psiLog k x := by
  have hlog : 1 ≤ Real.log (Real.exp 1 + x.toReal) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + x.toReal) :=
          Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hpow : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.log (Real.exp 1 + x.toReal)) ^ k :=
    one_le_pow₀ (ENNReal.one_le_ofReal.2 hlog)
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * ENNReal.ofReal (Real.log (Real.exp 1 + x.toReal)) ^ k := mul_le_mul_right hpow x

/-- Monotonicity of `psiLog k` in `x : ℝ≥0∞`. -/
theorem psiLog_mono (k : ℕ) : Monotone (psiLog k) := by
  intro x y hxy
  by_cases hy : y = ⊤
  · subst hy
    simp
  · have hto : x.toReal ≤ y.toReal := ENNReal.toReal_mono hy hxy
    have hlog : Real.log (Real.exp 1 + x.toReal) ≤ Real.log (Real.exp 1 + y.toReal) :=
      Real.log_le_log (by positivity) (by linarith)
    exact mul_le_mul' hxy (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hlog) k)

/-- Monotonicity of `psiLog k x` in the exponent `k`. -/
theorem psiLog_mono_exponent {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℝ≥0∞) :
    psiLog k₁ x ≤ psiLog k₂ x := by
  have hlog : 1 ≤ Real.log (Real.exp 1 + x.toReal) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + x.toReal) :=
          Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  exact mul_le_mul_right (pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 hlog) hk) x

/-- Measurability of `psiLog k : ℝ≥0∞ → ℝ≥0∞`. -/
theorem measurable_psiLog (k : ℕ) : Measurable (psiLog k) :=
  measurable_id.mul
    (((ENNReal.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp (measurable_const.add ENNReal.measurable_toReal)))).pow_const k)

/-- Weak-type `ψ_k` bound for the geometric maximal operator associated to `ℰ` and `μ` with
constant `C`. -/
def IsWeakTypePsi {α : Type*} [MeasurableSpace α] (μ : Measure α) (ℰ : Set (Set α))
    (k : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ (f : α → ℝ), Measurable f → ∀ (lam : ℝ), 0 < lam →
    μ {x | ENNReal.ofReal lam < geometricMaximal μ ℰ f x} ≤
      C * ∫⁻ x, psiLog k (‖f x‖ₑ / ENNReal.ofReal lam) ∂μ

lemma isWeakTypePsi_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (ℰ : Set (Set α))
    (k : ℕ) (C : ℝ≥0∞) :
    IsWeakTypePsi μ ℰ k C =
      (∀ (f : α → ℝ), Measurable f → ∀ (lam : ℝ), 0 < lam →
        μ {x | ENNReal.ofReal lam < geometricMaximal μ ℰ f x} ≤
          C * ∫⁻ x, psiLog k (‖f x‖ₑ / ENNReal.ofReal lam) ∂μ) := rfl

@[simp, grind =]
lemma isWeakTypePsi_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {ℰ : Set (Set α)}
    {k : ℕ} {C : ℝ≥0∞} :
    IsWeakTypePsi μ ℰ k C ↔
      ∀ (f : α → ℝ), Measurable f → ∀ (lam : ℝ), 0 < lam →
        μ {x | ENNReal.ofReal lam < geometricMaximal μ ℰ f x} ≤
          C * ∫⁻ x, psiLog k (‖f x‖ₑ / ENNReal.ofReal lam) ∂μ := Iff.rfl

/-- `IsWeakTypePsi` is monotone in the constant `C`. -/
theorem IsWeakTypePsi.mono_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ℰ : Set (Set α)} {k : ℕ} {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) (h : IsWeakTypePsi μ ℰ k C₁) :
    IsWeakTypePsi μ ℰ k C₂ := fun f hf lam hlam ↦
  (h f hf lam hlam).trans (mul_le_mul_left hC _)

/-- `IsWeakTypePsi` is antitone in the set family `ℰ`. -/
theorem IsWeakTypePsi.mono_family {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ℰ₁ ℰ₂ : Set (Set α)} {k : ℕ} {C : ℝ≥0∞} (hℰ : ℰ₁ ⊆ ℰ₂) (h : IsWeakTypePsi μ ℰ₂ k C) :
    IsWeakTypePsi μ ℰ₁ k C := by
  intro f hf lam hlam
  refine le_trans (measure_mono fun x hx ↦ ?_) (h f hf lam hlam)
  exact lt_of_lt_of_le hx (geometricMaximal_mono_family μ hℰ f x)

/-- A family `ℰ : Set (Set α)` is `η`-sparse with respect to `μ` if each `R ∈ ℰ` has a
measurable subset `E R ⊆ R` with `η * μ R ≤ μ (E R)`, pairwise disjoint across `ℰ`. -/
def IsEtaSparse {α : Type*} [MeasurableSpace α] (μ : Measure α) (η : ℝ≥0∞)
    (ℰ : Set (Set α)) : Prop :=
  ∃ E : ℰ → Set α,
    (∀ R, MeasurableSet (E R)) ∧
    (∀ R, E R ⊆ R.1) ∧
    Pairwise (Disjoint on E) ∧
    ∀ R, η * μ R.1 ≤ μ (E R)

lemma isEtaSparse_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (η : ℝ≥0∞)
    (ℰ : Set (Set α)) :
    IsEtaSparse μ η ℰ =
      (∃ E : ℰ → Set α,
        (∀ R, MeasurableSet (E R)) ∧
        (∀ R, E R ⊆ R.1) ∧
        Pairwise (Disjoint on E) ∧
        ∀ R, η * μ R.1 ≤ μ (E R)) := rfl

@[simp, grind =]
lemma isEtaSparse_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {η : ℝ≥0∞}
    {ℰ : Set (Set α)} :
    IsEtaSparse μ η ℰ ↔
      ∃ E : ℰ → Set α,
        (∀ R, MeasurableSet (E R)) ∧
        (∀ R, E R ⊆ R.1) ∧
        Pairwise (Disjoint on E) ∧
        ∀ R, η * μ R.1 ≤ μ (E R) := Iff.rfl

/-- `IsEtaSparse` is antitone in `η`. -/
theorem IsEtaSparse.mono_eta {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {η₁ η₂ : ℝ≥0∞} {ℰ : Set (Set α)} (hη : η₁ ≤ η₂) (h : IsEtaSparse μ η₂ ℰ) :
    IsEtaSparse μ η₁ ℰ :=
  let ⟨E, hm, hs, hd, hv⟩ := h
  ⟨E, hm, hs, hd, fun R ↦ (mul_le_mul_left hη _).trans (hv R)⟩

/-- `IsEtaSparse` is inherited by subfamilies `ℰ₁ ⊆ ℰ₂`. -/
theorem IsEtaSparse.mono_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {η : ℝ≥0∞} {ℰ₁ ℰ₂ : Set (Set α)} (hℰ : ℰ₁ ⊆ ℰ₂) (h : IsEtaSparse μ η ℰ₂) :
    IsEtaSparse μ η ℰ₁ := by
  obtain ⟨E, hm, hs, hd, hv⟩ := h
  refine ⟨fun R ↦ E ⟨R.1, hℰ R.2⟩, fun R ↦ hm _, fun R ↦ hs _, fun R S hRS ↦ hd ?_, fun R ↦ ?_⟩
  · intro heq
    exact hRS (Subtype.ext (congrArg (fun z : ℰ₂ ↦ z.1) heq))
  · exact hv ⟨R.1, hℰ R.2⟩

/-- The shadow (union) `⋃ R ∈ ℰ, R` of a family `ℰ : Set (Set α)`. -/
def shadow {α : Type*} (ℰ : Set (Set α)) : Set α :=
  ⋃ R ∈ ℰ, R

lemma shadow_def {α : Type*} (ℰ : Set (Set α)) : shadow ℰ = ⋃ R ∈ ℰ, R := rfl

@[simp, grind =]
lemma mem_shadow {α : Type*} {ℰ : Set (Set α)} {x : α} :
    x ∈ shadow ℰ ↔ ∃ R ∈ ℰ, x ∈ R := by
  simp [shadow]

/-- Monotonicity of `shadow`. -/
theorem shadow_mono {α : Type*} {ℰ₁ ℰ₂ : Set (Set α)} (hℰ : ℰ₁ ⊆ ℰ₂) :
    shadow ℰ₁ ⊆ shadow ℰ₂ :=
  biUnion_subset_biUnion_left hℰ

/-- Measurability of `shadow ℰ` for a countable family of measurable sets. -/
theorem measurableSet_shadow {α : Type*} [MeasurableSpace α] {ℰ : Set (Set α)}
    (hℰ : ℰ.Countable) (hmeas : ∀ R ∈ ℰ, MeasurableSet R) :
    MeasurableSet (shadow ℰ) :=
  MeasurableSet.biUnion hℰ hmeas

/-- **Carleson packing bound**: for a countable `η`-sparse family `ℰ` with `0 < η` and `η ≠ ⊤`,
`∑' R : ℰ, μ R ≤ η⁻¹ * μ (shadow ℰ)`. -/
theorem IsEtaSparse.tsum_measure_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {η : ℝ≥0∞} {ℰ : Set (Set α)} (hℰ : ℰ.Countable) (hη0 : 0 < η) (hηtop : η ≠ ⊤)
    (hsp : IsEtaSparse μ η ℰ) :
    (∑' R : ℰ, μ R.1) ≤ η⁻¹ * μ (shadow ℰ) := by
  have hcount : Countable ℰ := hℰ.to_subtype
  obtain ⟨E, hm, hs, hd, hv⟩ := hsp
  have hterm : ∀ R : ℰ, μ R.1 ≤ η⁻¹ * μ (E R) := fun R ↦ by
    calc μ R.1 = (η⁻¹ * η) * μ R.1 := by
          rw [ENNReal.inv_mul_cancel hη0.ne' hηtop, one_mul]
      _ = η⁻¹ * (η * μ R.1) := by rw [mul_assoc]
      _ ≤ η⁻¹ * μ (E R) := mul_le_mul_right (hv R) _
  calc (∑' R : ℰ, μ R.1) ≤ ∑' R : ℰ, η⁻¹ * μ (E R) := tsum_le_tsum hterm
    _ = η⁻¹ * ∑' R : ℰ, μ (E R) := ENNReal.tsum_mul_left
    _ = η⁻¹ * μ (⋃ R : ℰ, E R) := by rw [measure_iUnion hd hm]
    _ ≤ η⁻¹ * μ (shadow ℰ) := by
        refine mul_le_mul_right (measure_mono ?_) _
        exact iUnion_subset fun R ↦ (hs R).trans (subset_biUnion_of_mem (u := id) R.2)

/-- The height (counting) function `∑' R : ℰ, 1_R(x)` of a family `ℰ : Set (Set α)`. -/
noncomputable def heightFn {α : Type*} (ℰ : Set (Set α)) (x : α) : ℝ≥0∞ :=
  ∑' R : ℰ, R.1.indicator (1 : α → ℝ≥0∞) x

lemma heightFn_def {α : Type*} (ℰ : Set (Set α)) (x : α) :
    heightFn ℰ x = ∑' R : ℰ, R.1.indicator (1 : α → ℝ≥0∞) x := rfl

/-- On a finite set `s : Finset (Set α)`, `heightFn ↑s x` equals the finite indicator sum. -/
theorem heightFn_coe_finset {α : Type*} (s : Finset (Set α)) (x : α) :
    heightFn (s : Set (Set α)) x = ∑ R ∈ s, R.indicator (1 : α → ℝ≥0∞) x := by
  rw [heightFn, tsum_fintype]
  exact Finset.sum_coe_sort s fun R ↦ R.indicator (1 : α → ℝ≥0∞) x

/-- Monotonicity of `heightFn` in the family `ℰ`. -/
theorem heightFn_mono {α : Type*} {ℰ₁ ℰ₂ : Set (Set α)} (hℰ : ℰ₁ ⊆ ℰ₂) (x : α) :
    heightFn ℰ₁ x ≤ heightFn ℰ₂ x := by
  classical
  let ι : ℰ₁ → ℰ₂ := fun R ↦ ⟨R.1, hℰ R.2⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (fun z : ℰ₂ ↦ z.1) h)
  rw [heightFn, heightFn]
  exact tsum_comp_le_tsum_of_injective hinj fun R ↦ R.1.indicator (1 : α → ℝ≥0∞) x

/-- Measurability of `heightFn ℰ` for a countable family of measurable sets. -/
theorem measurable_heightFn {α : Type*} [MeasurableSpace α] {ℰ : Set (Set α)}
    (hℰ : ℰ.Countable) (hmeas : ∀ R ∈ ℰ, MeasurableSet R) :
    Measurable (heightFn ℰ) := by
  have hcount : Countable ℰ := hℰ.to_subtype
  have heq : heightFn ℰ = fun x ↦ ⨆ s : Finset ℰ, ∑ R ∈ s, R.1.indicator (1 : α → ℝ≥0∞) x := by
    ext x
    exact tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun R _ ↦
    measurable_const.indicator (hmeas R.1 R.2)

/-- Integral of `heightFn ℰ` over `U` equals `∑' R : ℰ, μ (R ∩ U)` for countable measurable
families `ℰ`. -/
theorem lintegral_heightFn_eq_tsum_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ℰ : Set (Set α)} (hℰ : ℰ.Countable) (hmeas : ∀ R ∈ ℰ, MeasurableSet R) (U : Set α) :
    ∫⁻ x in U, heightFn ℰ x ∂μ = ∑' R : ℰ, μ (R.1 ∩ U) := by
  have hcount : Countable ℰ := hℰ.to_subtype
  simp_rw [heightFn]
  rw [lintegral_tsum (f := fun (R : ℰ) x ↦ R.1.indicator (1 : α → ℝ≥0∞) x)
    fun R ↦ (measurable_const.indicator (hmeas R.1 R.2)).aemeasurable]
  refine tsum_congr fun R ↦ ?_
  rw [lintegral_indicator (hmeas R.1 R.2)]
  change ∫⁻ _ in R.1, (1 : ℝ≥0∞) ∂μ.restrict U = μ (R.1 ∩ U)
  rw [setLIntegral_one, Measure.restrict_apply (hmeas R.1 R.2)]

/-- Exponential-power function `exp(c * h^α)` on `ℝ≥0∞`, guarded at `h = ⊤`. -/
noncomputable def ennrealExpPow (c α : ℝ) (h : ℝ≥0∞) : ℝ≥0∞ :=
  if h = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (c * h.toReal ^ α))

lemma ennrealExpPow_def (c α : ℝ) (h : ℝ≥0∞) :
    ennrealExpPow c α h = if h = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (c * h.toReal ^ α)) := rfl

@[simp]
theorem ennrealExpPow_top (c α : ℝ) : ennrealExpPow c α ⊤ = ⊤ := by
  simp [ennrealExpPow]

/-- Monotonicity of `ennrealExpPow c α` for `0 ≤ c` and `0 ≤ α`. -/
theorem ennrealExpPow_mono {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) :
    Monotone (ennrealExpPow c α) := by
  intro h₁ h₂ hle
  by_cases h2 : h₂ = ⊤
  · subst h2
    simp
  · have h1 : h₁ ≠ ⊤ := ne_top_of_le_ne_top h2 hle
    simp only [ennrealExpPow, h1, h2, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc))
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono h2 hle) hα

/-- Measurability of `ennrealExpPow c α`. -/
theorem measurable_ennrealExpPow (c α : ℝ) : Measurable (ennrealExpPow c α) := by
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact ENNReal.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (ENNReal.measurable_toReal.pow_const α)))

end GeometricMaximal

/-! ### 4. Benchmark Sanity Checks -/

section Sanity

/-- The unit dyadic interval `[0, 1)` equals `dyadicCube1D 0 0`. -/
theorem dyadicCube1D_zero_zero : dyadicCube1D 0 0 = Set.Ico (0 : ℝ) 1 := by
  simp [dyadicCube1D]

/-- Two crossing dyadic rectangles `[0, 1) × [0, 1/2)` and `[0, 1/2) × [0, 1)` in `Fin 2 → ℝ`
form a nontrivial antichain under set inclusion (`IsAntichain (· ⊆ ·)`). -/
theorem dyadicRectangle_cross_isAntichain :
    IsAntichain (· ⊆ ·)
      ({dyadicRectangle ![0, -1] ![0, 0], dyadicRectangle ![-1, 0] ![0, 0]} :
        Set (Set (Fin 2 → ℝ))) := by
  let R₁ := dyadicRectangle ![0, -1] ![0, 0]
  let R₂ := dyadicRectangle ![-1, 0] ![0, 0]
  intro R hR S hS hne hRS
  have h12 : ¬ R₁ ⊆ R₂ := by
    intro hsub
    have hp : ![(1 / 2 : ℝ), 1 / 4] ∈ R₁ := by
      rw [mem_dyadicRectangle]
      intro i
      fin_cases i <;> simp [dyadicCube1D] <;> norm_num
    have hp2 := mem_dyadicRectangle.1 (hsub hp) 0
    simp [dyadicCube1D] at hp2
  have h21 : ¬ R₂ ⊆ R₁ := by
    intro hsub
    have hp : ![(1 / 4 : ℝ), 1 / 2] ∈ R₂ := by
      rw [mem_dyadicRectangle]
      intro i
      fin_cases i <;> simp [dyadicCube1D] <;> norm_num
    have hp1 := mem_dyadicRectangle.1 (hsub hp) 1
    simp [dyadicCube1D] at hp1
  rcases hR with rfl | rfl <;> rcases hS with rfl | rfl
  · exact hne rfl
  · exact h12 hRS
  · exact h21 hRS
  · exact hne rfl

/-- The nested pair `{[0, 1), [0, 1/2)}` of 1D dyadic intervals is `(1/2)`-sparse for Lebesgue
measure, and fails to be `(3/4)`-sparse, showing `IsEtaSparse` is neither vacuous nor
tautological. -/
theorem dyadicCube1D_nested_isEtaSparse_witness :
    IsEtaSparse (volume : Measure ℝ) (1 / 2) {dyadicCube1D 0 0, dyadicCube1D (-1) 0} ∧
      ¬ IsEtaSparse (volume : Measure ℝ) (3 / 4) {dyadicCube1D 0 0, dyadicCube1D (-1) 0} := by
  let I₀ := dyadicCube1D 0 0
  let I₁ := dyadicCube1D (-1) 0
  have hI₀ : I₀ = Set.Ico (0 : ℝ) 1 := by simp [I₀, dyadicCube1D]
  have hI₁ : I₁ = Set.Ico (0 : ℝ) (1 / 2) := by simp [I₁, dyadicCube1D]
  have hne : I₀ ≠ I₁ := by
    intro h
    have hmem : (1 / 2 : ℝ) ∈ I₁ := by rw [← h, hI₀]; norm_num
    rw [hI₁] at hmem
    norm_num at hmem
  constructor
  · refine ⟨fun R ↦ if R.1 = I₀ then Set.Ico (1 / 2 : ℝ) 1 else I₁, ?_, ?_, ?_, ?_⟩
    · intro R
      dsimp only
      split_ifs <;> exact measurableSet_Ico
    · intro R
      dsimp only
      rcases R.2 with h0 | h1
      · have h0' : R.1 = I₀ := h0
        simp only [h0', ↓reduceIte, hI₀]
        exact Set.Ico_subset_Ico_left (by norm_num)
      · have h1'' : R.1 = I₁ := h1
        rw [h1'', ite_eq_right hne.symm]
    · intro R S hRS
      dsimp only [Function.onFun]
      rcases R.2 with hR | hR <;> rcases S.2 with hS | hS
      · exact absurd (Subtype.ext (hR.trans hS.symm)) hRS
      · have hR0 : R.1 = I₀ := hR
        have hS1 : S.1 = I₁ := hS
        rw [hR0, hS1, ite_eq_left rfl, ite_eq_right hne.symm, hI₁, Set.disjoint_left]
        intro x hx₁ hx₂
        linarith [hx₁.1, hx₂.2]
      · have hR1 : R.1 = I₁ := hR
        have hS0 : S.1 = I₀ := hS
        rw [hR1, hS0, ite_eq_right hne.symm, ite_eq_left rfl, hI₁, Set.disjoint_left]
        intro x hx₁ hx₂
        linarith [hx₁.2, hx₂.1]
      · exact absurd (Subtype.ext (hR.trans hS.symm)) hRS
    · intro R
      dsimp only
      rcases R.2 with hR | hR
      · have hR0 : R.1 = I₀ := hR
        rw [hR0, ite_eq_left rfl, hI₀, Real.volume_Ico, Real.volume_Ico]
        norm_num
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
          one_div]
      · have hR1 : R.1 = I₁ := hR
        rw [hR1, ite_eq_right hne.symm, hI₁, Real.volume_Ico]
        have hle : (1 / 2 : ℝ≥0∞) ≤ 1 := by
          rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two
        exact mul_le_of_le_one_left' hle
  · rintro ⟨E, hmeas, hsub, hdisj, hvol⟩
    let R₀ : ({I₀, I₁} : Set (Set ℝ)) := ⟨I₀, Or.inl rfl⟩
    let R₁ : ({I₀, I₁} : Set (Set ℝ)) := ⟨I₁, Or.inr rfl⟩
    have hR01 : R₀ ≠ R₁ := fun h ↦ hne (congrArg Subtype.val h)
    have hU : E R₀ ∪ E R₁ ⊆ Set.Ico (0 : ℝ) 1 := by
      refine union_subset ?_ ?_
      · rw [← hI₀]; exact hsub R₀
      · refine (hsub R₁).trans ?_
        have hR1_eq : R₁.1 = I₁ := rfl
        rw [hR1_eq, hI₁]
        exact Set.Ico_subset_Ico_right (by norm_num)
    have hsum : (3 / 4 : ℝ≥0∞) * 1 + (3 / 4 : ℝ≥0∞) * (1 / 2) ≤ 1 := by
      have hv0 : (3 / 4 : ℝ≥0∞) * 1 ≤ volume (E R₀) := by
        have h := hvol R₀
        simpa [R₀, hI₀, Real.volume_Ico] using h
      have hv1 : (3 / 4 : ℝ≥0∞) * (1 / 2) ≤ volume (E R₁) := by
        have h := hvol R₁
        simpa [R₁, hI₁, Real.volume_Ico] using h
      calc (3 / 4 : ℝ≥0∞) * 1 + (3 / 4 : ℝ≥0∞) * (1 / 2)
          ≤ volume (E R₀) + volume (E R₁) := add_le_add hv0 hv1
        _ = volume (E R₀ ∪ E R₁) := (measure_union (hdisj hR01) (hmeas R₁)).symm
        _ ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono hU
        _ = 1 := by simp [Real.volume_Ico]
    have hcalc : (3 / 4 : ℝ≥0∞) * 1 + (3 / 4 : ℝ≥0∞) * (1 / 2) = 9 / 8 := by
      rw [mul_one, show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        show (9 / 8 : ℝ≥0∞) = ENNReal.ofReal (9 / 8) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hcalc] at hsum
    have hgt : (1 : ℝ≥0∞) < 9 / 8 := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
        show (9 / 8 : ℝ≥0∞) = ENNReal.ofReal (9 / 8) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    exact (hgt.trans_le hsum).false

end Sanity

end

end MeasureTheory
