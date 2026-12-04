module

public import PaperLib.NumericalAnalysis.FiniteDifference.DiscreteLattice.GridLaplacian
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Hyperoctahedral Reflection-Sorting Reductions on Cartesian Lattices

Reusable reflection folding, hyperoctahedral ($B_d$) signed-permutation symmetry actions, and
canonical reflection-sorting reductions on $[0, 1]^d$ and on $d$-dimensional finite Cartesian
grids `GridPoint d n`:

1. **Normalized grid coordinates and midpoint reflection**: boundary characterizations (`= 0` and
   `= 1`) and the midpoint reflection identity
   `normalizeIndex (Fin.rev i) = 1 - normalizeIndex i` for `2 ≤ n` (with sharpness at `n = 1`).
2. **Reflection folding `foldHalf` and canonical fold-sort `canonicalFoldSort`**: piecewise-linear
   folding `1 / 2 - |x - 1 / 2|`, fiber characterization
   `foldHalf x = foldHalf y ↔ y = x ∨ y = 1 - x`, idempotence, monotonicity, `[0, 1 / 2]` range,
   explicit 2D `min`/`max` formulas, and hyperoctahedral invariance of `trigBoundaryMask`,
   `IsGridInterior`, and `gridLaplacian`.
3. **Exact hyperoctahedral orbit theorems & invariant factorization**: characterization of equal
   `canonicalFoldSort` outputs by existence of `(σ, s) : Equiv.Perm (Fin d) × (Fin d → Bool)` with
   `y = hyperoctAct σ s x` (and discrete specialization `j = gridHyperoctAct σ s i` for `2 ≤ n`),
   plus exact factorization of `gridHyperoctAct`-invariant grid functions through
   `canonicalFoldSort ∘ normalizeVec`.
4. **2D fundamental-domain cardinality**: exact orbit count `m * (m + 1) / 2` for both
   site-centered (`2 * m - 1`, `2 ≤ m`) and bond-centered (`2 * m`, `1 ≤ m`) 2D grids (and
   `(m - 1) * m / 2` on interior points).

## Main definitions

- `PaperLib.NumericalAnalysis.foldHalf`, `PaperLib.NumericalAnalysis.hyperoctAct`,
  `PaperLib.NumericalAnalysis.gridHyperoctAct`, `PaperLib.NumericalAnalysis.canonicalFoldSort`,
  `PaperLib.NumericalAnalysis.IsGridHyperoctInvariant`, `PaperLib.NumericalAnalysis.fundDomain2D`.

## Main results

- `PaperLib.NumericalAnalysis.normalizeIndex_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.normalizeIndex_eq_one_iff`,
  `PaperLib.NumericalAnalysis.normalizeIndex_rev`,
  `PaperLib.NumericalAnalysis.not_normalizeIndex_rev_fin_one`.
- `PaperLib.NumericalAnalysis.foldHalf_eq_min`, `PaperLib.NumericalAnalysis.foldHalf_one_sub`,
  `PaperLib.NumericalAnalysis.foldHalf_mem_Icc`, `PaperLib.NumericalAnalysis.foldHalf_eq_iff`,
  `PaperLib.NumericalAnalysis.foldHalf_foldHalf`.
- `PaperLib.NumericalAnalysis.hyperoctAct_one_false`, `PaperLib.NumericalAnalysis.hyperoctAct_mul`,
  `PaperLib.NumericalAnalysis.hyperoctAct_mem_Icc`,
  `PaperLib.NumericalAnalysis.trigBoundaryMask_hyperoctAct`,
  `PaperLib.NumericalAnalysis.gridHyperoctAct_one_false`,
  `PaperLib.NumericalAnalysis.normalizeVec_gridHyperoctAct`,
  `PaperLib.NumericalAnalysis.isGridInterior_gridHyperoctAct_iff`,
  `PaperLib.NumericalAnalysis.gridLaplacian_comp_gridHyperoctAct`.
- `PaperLib.NumericalAnalysis.monotone_canonicalFoldSort`,
  `PaperLib.NumericalAnalysis.canonicalFoldSort_mem_Icc`,
  `PaperLib.NumericalAnalysis.canonicalFoldSort_idem`,
  `PaperLib.NumericalAnalysis.canonicalFoldSort_two_zero`,
  `PaperLib.NumericalAnalysis.canonicalFoldSort_two_one`,
  `PaperLib.NumericalAnalysis.canonicalFoldSort_two_chain`,
  `PaperLib.NumericalAnalysis.canonicalFoldSort_eq_iff`,
  `PaperLib.NumericalAnalysis.canonicalFoldSort_normalizeVec_eq_iff`,
  `PaperLib.NumericalAnalysis.isGridHyperoctInvariant_iff_exists_factor`,
  `PaperLib.NumericalAnalysis.exists_factor_of_isGridHyperoctInvariant`.
- `PaperLib.NumericalAnalysis.card_fundDomain2D`,
  `PaperLib.NumericalAnalysis.card_image_canonicalFoldSort_siteCentered`,
  `PaperLib.NumericalAnalysis.card_image_canonicalFoldSort_bondCentered`,
  `PaperLib.NumericalAnalysis.card_image_canonicalFoldSort_interior_siteCentered`,
  `PaperLib.NumericalAnalysis.card_image_canonicalFoldSort_interior_bondCentered`.

## References

- J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  DOI: `10.1017/cbo9780511623646`.
- R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, DOI: `10.1137/1.9780898717839`.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Normalized Coordinates and Midpoint Reflection -/

section NormalizedReflection

/-- Boundary characterization at `0` for `normalizeIndex` when `2 ≤ n`. -/
theorem normalizeIndex_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    normalizeIndex i = 0 ↔ i.val = 0 := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [normalizeIndex_eq, div_eq_zero_iff, or_iff_left hden.ne', Nat.cast_eq_zero]

/-- Boundary characterization at `1` for `normalizeIndex` when `2 ≤ n`. -/
theorem normalizeIndex_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    normalizeIndex i = 1 ↔ i.val + 1 = n := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : 1 ≤ n := by omega
  rw [normalizeIndex_eq, div_eq_one_iff_eq hden.ne']
  constructor
  · intro h
    have hcast : (i.val : ℝ) = ((n - 1 : ℕ) : ℝ) := by rwa [Nat.cast_sub h1, Nat.cast_one]
    have hnat : i.val = n - 1 := by exact_mod_cast hcast
    omega
  · intro h
    have hnat : i.val = n - 1 := by omega
    rw [hnat, Nat.cast_sub h1, Nat.cast_one]

/-- Exact midpoint reflection identity `normalizeIndex (Fin.rev i) = 1 - normalizeIndex i`
for `2 ≤ n`. -/
theorem normalizeIndex_rev {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    normalizeIndex (Fin.rev i) = 1 - normalizeIndex i := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  have h1 : 1 ≤ n := by omega
  rw [normalizeIndex_eq, normalizeIndex_eq, Fin.val_rev,
    show n - (i.val + 1) = n - 1 - i.val by omega, Nat.cast_sub hi, Nat.cast_sub h1, Nat.cast_one]
  field_simp [hden.ne']

/-- Sharpness of `2 ≤ n`: at `n = 1`, `normalizeIndex (Fin.rev 0) ≠ 1 - normalizeIndex 0`. -/
theorem not_normalizeIndex_rev_fin_one :
    normalizeIndex (Fin.rev (0 : Fin 1)) ≠ 1 - normalizeIndex (0 : Fin 1) := by
  simp [normalizeIndex_eq]

end NormalizedReflection

/-! ### 2. Reflection Folding and Hyperoctahedral Group Actions -/

section FoldHalfAndActions

/-- Piecewise-linear reflection folding map `x ↦ 1 / 2 - |x - 1 / 2|` onto `(-∞, 1 / 2]`,
identifying `[0, 1]` with `[0, 1 / 2]` modulo `x ↔ 1 - x`. -/
noncomputable def foldHalf (x : ℝ) : ℝ :=
  1 / 2 - |x - 1 / 2|

/-- Exact minimum representation `foldHalf x = min x (1 - x)` for all `x : ℝ`. -/
theorem foldHalf_eq_min (x : ℝ) : foldHalf x = min x (1 - x) := by
  rw [foldHalf]
  rcases le_total x (1 / 2 : ℝ) with hx | hx
  · rw [abs_of_nonpos (sub_nonpos.mpr hx), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hx), min_eq_right (by linarith)]; ring

/-- Reflection invariance of `foldHalf`: `foldHalf (1 - x) = foldHalf x`. -/
@[simp, grind =]
theorem foldHalf_one_sub (x : ℝ) : foldHalf (1 - x) = foldHalf x := by
  rw [foldHalf_eq_min, foldHalf_eq_min, sub_sub_cancel, min_comm]

/-- `foldHalf 0 = 0`. -/
@[simp, grind =]
theorem foldHalf_zero : foldHalf 0 = 0 := by rw [foldHalf_eq_min]; norm_num

/-- `foldHalf 1 = 0`. -/
@[simp, grind =]
theorem foldHalf_one : foldHalf 1 = 0 := by rw [foldHalf_eq_min]; norm_num

/-- `foldHalf (1 / 2) = 1 / 2`. -/
@[grind =]
theorem foldHalf_half : foldHalf (1 / 2) = 1 / 2 := by rw [foldHalf]; norm_num

/-- Upper bound `foldHalf x ≤ 1 / 2` for all `x : ℝ`. -/
theorem foldHalf_le_half (x : ℝ) : foldHalf x ≤ 1 / 2 := by
  rw [foldHalf]; linarith [abs_nonneg (x - 1 / 2)]

/-- `0 ≤ foldHalf x ↔ x ∈ Set.Icc 0 1`. -/
theorem foldHalf_nonneg_iff (x : ℝ) : 0 ≤ foldHalf x ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [foldHalf_eq_min, le_min_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, sub_nonneg.mp h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, sub_nonneg.mpr h1⟩⟩

/-- For `x ∈ Set.Icc 0 1`, `foldHalf x ∈ Set.Icc 0 (1 / 2)`. -/
theorem foldHalf_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    foldHalf x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨(foldHalf_nonneg_iff x).mpr hx, foldHalf_le_half x⟩

/-- Fixed-point characterization: `foldHalf x = x ↔ x ≤ 1 / 2`. -/
theorem foldHalf_eq_self_iff (x : ℝ) : foldHalf x = x ↔ x ≤ 1 / 2 := by
  rw [foldHalf_eq_min, min_eq_left_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Fiber characterization of `foldHalf`: `foldHalf x = foldHalf y ↔ y = x ∨ y = 1 - x`. -/
theorem foldHalf_eq_iff (x y : ℝ) : foldHalf x = foldHalf y ↔ y = x ∨ y = 1 - x := by
  rw [foldHalf, foldHalf]
  have habs : 1 / 2 - |x - 1 / 2| = 1 / 2 - |y - 1 / 2| ↔ |y - 1 / 2| = |x - 1 / 2| :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [habs, abs_eq_abs]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h1 ↦ Or.inr (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h1 ↦ Or.inr (by linarith))⟩

/-- Idempotence of `foldHalf`. -/
@[simp, grind =]
theorem foldHalf_foldHalf (x : ℝ) : foldHalf (foldHalf x) = foldHalf x :=
  (foldHalf_eq_self_iff (foldHalf x)).mpr (foldHalf_le_half x)

/-- Action of the hyperoctahedral group `Equiv.Perm (Fin d) ⋉ (Fin d → Bool)` on `Fin d → ℝ`
by coordinate permutation and reflection `y ↦ 1 - y`. -/
def hyperoctAct {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) (x : Fin d → ℝ) :
    Fin d → ℝ := fun k ↦ let y := x (σ k); if s k then 1 - y else y

/-- Coordinatewise evaluation of `PaperLib.NumericalAnalysis.hyperoctAct`. -/
@[simp, grind =] theorem hyperoctAct_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    (x : Fin d → ℝ) (k : Fin d) :
    hyperoctAct σ s x k = if s k then 1 - x (σ k) else x (σ k) := by rfl

/-- Identity action of `hyperoctAct`. -/
@[simp] theorem hyperoctAct_one_false {d : ℕ} (x : Fin d → ℝ) :
    hyperoctAct 1 (fun _ ↦ false) x = x := by ext k; simp

/-- Semidirect-product composition law for `hyperoctAct`. -/
theorem hyperoctAct_mul {d : ℕ} (τ σ : Equiv.Perm (Fin d)) (t s : Fin d → Bool) (x : Fin d → ℝ) :
    hyperoctAct τ t (hyperoctAct σ s x) =
      hyperoctAct (σ * τ) (fun k ↦ xor (t k) (s (τ k))) x := by
  ext k; simp only [hyperoctAct_apply, Equiv.Perm.mul_apply]
  cases ht : t k <;> cases hs : s (τ k) <;> simp

/-- `hyperoctAct` preserves `[0, 1]^d`. -/
theorem hyperoctAct_mem_Icc {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    {x : Fin d → ℝ} (hx : ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1) (k : Fin d) :
    hyperoctAct σ s x k ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [hyperoctAct_apply]
  cases s k
  · exact hx (σ k)
  · exact ⟨sub_nonneg.mpr (hx (σ k)).2, sub_le_self 1 (hx (σ k)).1⟩

/-- Invariance of `trigBoundaryMask` under the full hyperoctahedral action `hyperoctAct`. -/
theorem trigBoundaryMask_hyperoctAct {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    (x : Fin d → ℝ) : trigBoundaryMask (hyperoctAct σ s x) = trigBoundaryMask x := by
  simp only [trigBoundaryMask_apply, hyperoctAct_apply]
  have hterm : ∀ k : Fin d,
      Real.sin (Real.pi * (if s k then 1 - x (σ k) else x (σ k))) =
        Real.sin (Real.pi * x (σ k)) := fun k ↦ by
    cases s k
    · rfl
    · simp only [↓reduceIte, mul_sub, mul_one, Real.sin_pi_sub]
  simp_rw [hterm]
  exact Fintype.prod_equiv σ (fun k ↦ Real.sin (Real.pi * x (σ k)))
    (fun k ↦ Real.sin (Real.pi * x k)) (fun _ ↦ rfl)

/-- Discrete hyperoctahedral group action on `GridPoint d n` via coordinate permutation `σ` and
reflection `Fin.rev`. -/
def gridHyperoctAct {d n : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) (i : GridPoint d n) :
    GridPoint d n :=
  fun k ↦ let j := i (σ k); if s k then Fin.rev j else j

/-- Coordinatewise evaluation of `PaperLib.NumericalAnalysis.gridHyperoctAct`. -/
@[simp, grind =]
theorem gridHyperoctAct_apply {d n : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    (i : GridPoint d n) (k : Fin d) :
    gridHyperoctAct σ s i k = if s k then Fin.rev (i (σ k)) else i (σ k) := by rfl

/-- Identity action of `gridHyperoctAct`. -/
@[simp]
theorem gridHyperoctAct_one_false {d n : ℕ} (i : GridPoint d n) :
    gridHyperoctAct 1 (fun _ ↦ false) i = i := by
  ext k; simp

/-- Intertwining between `gridHyperoctAct` and `hyperoctAct` under `normalizeVec` for `2 ≤ n`. -/
theorem normalizeVec_gridHyperoctAct {d n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin d))
    (s : Fin d → Bool) (i : GridPoint d n) :
    normalizeVec (gridHyperoctAct σ s i) = hyperoctAct σ s (normalizeVec i) := by
  ext k; simp only [normalizeVec_apply, gridHyperoctAct_apply, hyperoctAct_apply]
  cases s k
  · rfl
  · exact normalizeIndex_rev hn (i (σ k))

/-- `gridHyperoctAct` preserves and reflects `IsGridInterior`. -/
theorem isGridInterior_gridHyperoctAct_iff {d n : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    (i : GridPoint d n) : IsGridInterior (gridHyperoctAct σ s i) ↔ IsGridInterior i := by
  have hcoord : ∀ k : Fin d,
      (0 < (gridHyperoctAct σ s i k).val ∧ (gridHyperoctAct σ s i k).val + 1 < n) ↔
        (0 < (i (σ k)).val ∧ (i (σ k)).val + 1 < n) := fun k ↦ by
    simp only [gridHyperoctAct_apply]
    cases s k
    · rfl
    · simp only [↓reduceIte, Fin.val_rev]; have hlt := (i (σ k)).isLt; omega
  exact ⟨fun h r ↦ by
      simpa only [Equiv.apply_symm_apply] using (hcoord (σ.symm r)).mp (h (σ.symm r)),
    fun h k ↦ (hcoord k).mpr (h (σ k))⟩

/-- Hyperoctahedral equivariance of the discrete $d$-dimensional Laplacian `gridLaplacian`. -/
theorem gridLaplacian_comp_gridHyperoctAct {d n : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    (u : GridPoint d n → ℝ) (i : GridPoint d n) :
    gridLaplacian (u ∘ gridHyperoctAct σ s) i = gridLaplacian u (gridHyperoctAct σ s i) := by
  by_cases hi : IsGridInterior i
  · have hi' : IsGridInterior (gridHyperoctAct σ s i) :=
      (isGridInterior_gridHyperoctAct_iff σ s i).mpr hi
    rw [gridLaplacian_of_isGridInterior _ hi, gridLaplacian_of_isGridInterior _ hi']
    refine (Fintype.sum_equiv σ
      (fun k ↦ u (gridStepUp (gridHyperoctAct σ s i) hi' k) -
        2 * u (gridHyperoctAct σ s i) +
        u (gridStepDown (gridHyperoctAct σ s i) hi' k))
      (fun r ↦ (u ∘ gridHyperoctAct σ s) (gridStepUp i hi r) -
        2 * (u ∘ gridHyperoctAct σ s) i +
        (u ∘ gridHyperoctAct σ s) (gridStepDown i hi r)) fun k ↦ ?_).symm
    have hstep_false : s k = false →
        gridHyperoctAct σ s (gridStepUp i hi (σ k)) =
          gridStepUp (gridHyperoctAct σ s i) hi' k ∧
        gridHyperoctAct σ s (gridStepDown i hi (σ k)) =
          gridStepDown (gridHyperoctAct σ s i) hi' k := fun hs ↦ by
      constructor <;> ext r <;> by_cases hr : r = k
      · subst r; simp [hs]
      · simp [hr]
      · subst r; simp [hs]
      · simp [hr]
    have hstep_true : s k = true →
        gridHyperoctAct σ s (gridStepUp i hi (σ k)) =
          gridStepDown (gridHyperoctAct σ s i) hi' k ∧
        gridHyperoctAct σ s (gridStepDown i hi (σ k)) =
          gridStepUp (gridHyperoctAct σ s i) hi' k := fun hs ↦ by
      constructor <;> ext r <;> by_cases hr : r = k
      · subst r
        simp only [gridHyperoctAct_apply, hs, ↓reduceIte, gridStepUp_apply_self, Fin.val_rev,
          Fin.val_mk, gridStepDown_apply_self]
        have := (i (σ k)).isLt; have := (hi (σ k)).1; omega
      · simp [hr]
      · subst r
        simp only [gridHyperoctAct_apply, hs, ↓reduceIte, gridStepDown_apply_self, Fin.val_rev,
          Fin.val_mk, gridStepUp_apply_self]
        have := (i (σ k)).isLt; have := (hi (σ k)).1; omega
      · simp [hr]
    cases hs : s k
    · obtain ⟨h1, h2⟩ := hstep_false hs
      simp only [Function.comp_apply, h1, h2]
    · obtain ⟨h1, h2⟩ := hstep_true hs
      simp only [Function.comp_apply, h1, h2]; ring
  · have hi' : ¬ IsGridInterior (gridHyperoctAct σ s i) :=
      fun h ↦ hi ((isGridInterior_gridHyperoctAct_iff σ s i).mp h)
    rw [gridLaplacian_of_isGridBoundary _ hi, gridLaplacian_of_isGridBoundary _ hi']

end FoldHalfAndActions

/-! ### 3. Canonical Reflection-Sorting Reduction and Orbit Theorems -/

section CanonicalFoldSort

/-- Canonical hyperoctahedral representative of `x : Fin d → ℝ`, obtained by folding every
coordinate via `foldHalf` and sorting into nondecreasing order via `Tuple.sort`. -/
noncomputable def canonicalFoldSort {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  (fun k ↦ foldHalf (x k)) ∘ Tuple.sort (fun k ↦ foldHalf (x k))

/-- Coordinate evaluation of `PaperLib.NumericalAnalysis.canonicalFoldSort`. -/
theorem canonicalFoldSort_apply {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    canonicalFoldSort x k = foldHalf (x (Tuple.sort (fun r ↦ foldHalf (x r)) k)) := by rfl

/-- `canonicalFoldSort x` is monotonically nondecreasing. -/
theorem monotone_canonicalFoldSort {d : ℕ} (x : Fin d → ℝ) : Monotone (canonicalFoldSort x) :=
  Tuple.monotone_sort (fun k ↦ foldHalf (x k))

/-- Every coordinate of `canonicalFoldSort x` is bounded above by `1 / 2`. -/
theorem canonicalFoldSort_le_half {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    canonicalFoldSort x k ≤ 1 / 2 :=
  foldHalf_le_half _

/-- When `x ∈ [0, 1]^d`, every coordinate of `canonicalFoldSort x` lies in `[0, 1 / 2]`. -/
theorem canonicalFoldSort_mem_Icc {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1) (k : Fin d) :
    canonicalFoldSort x k ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  foldHalf_mem_Icc (hx _)

/-- Fixed-point property of `canonicalFoldSort` on monotone tuples in `(-∞, 1 / 2]^d`. -/
theorem canonicalFoldSort_eq_self_of_monotone_of_le_half {d : ℕ} {x : Fin d → ℝ}
    (hmono : Monotone x) (hhalf : ∀ k : Fin d, x k ≤ 1 / 2) : canonicalFoldSort x = x := by
  have hfold : (fun k ↦ foldHalf (x k)) = x := funext fun k ↦
    (foldHalf_eq_self_iff (x k)).mpr (hhalf k)
  rw [canonicalFoldSort, hfold, Tuple.sort_eq_refl_iff_monotone.mpr hmono]
  rfl

/-- Idempotence of `canonicalFoldSort`. -/
@[simp, grind =]
theorem canonicalFoldSort_idem {d : ℕ} (x : Fin d → ℝ) :
    canonicalFoldSort (canonicalFoldSort x) = canonicalFoldSort x :=
  canonicalFoldSort_eq_self_of_monotone_of_le_half
    (monotone_canonicalFoldSort x) (canonicalFoldSort_le_half x)

/-- Explicit 2D formula for coordinate `0` of `canonicalFoldSort`. -/
theorem canonicalFoldSort_two_zero (x : Fin 2 → ℝ) :
    canonicalFoldSort x 0 = min (foldHalf (x 0)) (foldHalf (x 1)) := by
  let f : Fin 2 → ℝ := fun k ↦ foldHalf (x k)
  rcases le_or_gt (f 0) (f 1) with hle | hlt
  · have hmono : Monotone f := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
    rw [canonicalFoldSort_apply]
    change f (Tuple.sort f 0) = min (f 0) (f 1)
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.refl_apply, min_eq_left hle]
  · have hanti : Tuple.sort f 0 = 1 := by
      by_contra hne
      have h0 : Tuple.sort f 0 = 0 := by omega
      have h1 : Tuple.sort f 1 = 1 := by
        have hinj : Tuple.sort f 1 ≠ Tuple.sort f 0 := (Tuple.sort f).injective.ne (by decide)
        omega
      have hm := Tuple.monotone_sort f (by decide : (0 : Fin 2) ≤ 1)
      simp only [Function.comp_apply, h0, h1] at hm
      linarith
    rw [canonicalFoldSort_apply]
    change f (Tuple.sort f 0) = min (f 0) (f 1)
    rw [hanti, min_eq_right hlt.le]

/-- Explicit 2D formula for coordinate `1` of `canonicalFoldSort`. -/
theorem canonicalFoldSort_two_one (x : Fin 2 → ℝ) :
    canonicalFoldSort x 1 = max (foldHalf (x 0)) (foldHalf (x 1)) := by
  let f : Fin 2 → ℝ := fun k ↦ foldHalf (x k)
  have hsum : canonicalFoldSort x 0 + canonicalFoldSort x 1 = f 0 + f 1 := by
    have hs := Equiv.sum_comp (Tuple.sort f) f
    change f (Tuple.sort f 0) + f (Tuple.sort f 1) = f 0 + f 1
    simpa [Fin.sum_univ_two] using hs
  have hmin := canonicalFoldSort_two_zero x
  change canonicalFoldSort x 0 = min (f 0) (f 1) at hmin
  rcases le_total (f 0) (f 1) with hle | hle
  · rw [min_eq_left hle] at hmin; rw [max_eq_right hle]; linarith
  · rw [min_eq_right hle] at hmin; rw [max_eq_left hle]; linarith

/-- Ordering chain `0 ≤ canonicalFoldSort x 0 ≤ canonicalFoldSort x 1 ≤ 1 / 2` for
`x ∈ [0, 1]^2`. -/
theorem canonicalFoldSort_two_chain {x : Fin 2 → ℝ}
    (hx : ∀ k : Fin 2, x k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ canonicalFoldSort x 0 ∧
      canonicalFoldSort x 0 ≤ canonicalFoldSort x 1 ∧
      canonicalFoldSort x 1 ≤ 1 / 2 :=
  ⟨(canonicalFoldSort_mem_Icc hx 0).1,
    monotone_canonicalFoldSort x (by decide : (0 : Fin 2) ≤ 1),
    (canonicalFoldSort_mem_Icc hx 1).2⟩

/-- Invariance of `canonicalFoldSort` under the hyperoctahedral group action `hyperoctAct`. -/
theorem canonicalFoldSort_hyperoctAct {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    (x : Fin d → ℝ) : canonicalFoldSort (hyperoctAct σ s x) = canonicalFoldSort x := by
  have hfold : (fun k ↦ foldHalf (hyperoctAct σ s x k)) = (fun k ↦ foldHalf (x k)) ∘ σ := by
    ext k; simp only [hyperoctAct_apply, Function.comp_apply]; cases s k <;> simp
  rw [canonicalFoldSort, hfold, Tuple.comp_perm_comp_sort_eq_comp_sort, canonicalFoldSort]

/-- Exact hyperoctahedral orbit theorem: two vectors `x, y : Fin d → ℝ` have the same
`canonicalFoldSort` if and only if they lie in the same orbit of `hyperoctAct`. -/
theorem canonicalFoldSort_eq_iff {d : ℕ} (x y : Fin d → ℝ) :
    canonicalFoldSort x = canonicalFoldSort y ↔
      ∃ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool), y = hyperoctAct σ s x := by
  constructor
  · intro hEq
    classical
    let fx : Fin d → ℝ := fun k ↦ foldHalf (x k)
    let fy : Fin d → ℝ := fun k ↦ foldHalf (y k)
    let σ : Equiv.Perm (Fin d) := Tuple.sort fx * (Tuple.sort fy)⁻¹
    have hfold_eq : ∀ k : Fin d, foldHalf (x (σ k)) = foldHalf (y k) := fun k ↦ by
      have h0 := congrFun hEq ((Tuple.sort fy)⁻¹ k)
      change fx (Tuple.sort fx ((Tuple.sort fy)⁻¹ k)) = fy (Tuple.sort fy ((Tuple.sort fy)⁻¹ k))
        at h0
      simpa [σ, fx, fy, Equiv.Perm.mul_apply] using h0
    let s : Fin d → Bool := fun k ↦ decide (y k ≠ x (σ k))
    refine ⟨σ, s, funext fun k ↦ ?_⟩
    simp only [hyperoctAct_apply, s]
    by_cases hk : y k = x (σ k)
    · simp [hk]
    · have hpair := (foldHalf_eq_iff (x (σ k)) (y k)).mp (hfold_eq k)
      simp [hpair.resolve_left hk]
  · rintro ⟨σ, s, rfl⟩; exact (canonicalFoldSort_hyperoctAct σ s x).symm

/-- Discrete invariance of `canonicalFoldSort ∘ normalizeVec` under `gridHyperoctAct` for
`2 ≤ n`. -/
theorem canonicalFoldSort_normalizeVec_gridHyperoctAct {d n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) (i : GridPoint d n) :
    canonicalFoldSort (normalizeVec (gridHyperoctAct σ s i)) =
      canonicalFoldSort (normalizeVec i) := by
  rw [normalizeVec_gridHyperoctAct hn, canonicalFoldSort_hyperoctAct]

/-- Exact discrete hyperoctahedral orbit theorem: for `2 ≤ n`, `i` and `j` have the same
`canonicalFoldSort (normalizeVec ·)` if and only if `j = gridHyperoctAct σ s i` for some
`(σ, s)`. -/
theorem canonicalFoldSort_normalizeVec_eq_iff {d n : ℕ} (hn : 2 ≤ n) (i j : GridPoint d n) :
    canonicalFoldSort (normalizeVec i) = canonicalFoldSort (normalizeVec j) ↔
      ∃ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool), j = gridHyperoctAct σ s i := by
  rw [canonicalFoldSort_eq_iff]
  constructor
  · rintro ⟨σ, s, hEq⟩
    refine ⟨σ, s, normalizeVec_injective hn ?_⟩
    rw [normalizeVec_gridHyperoctAct hn, hEq]
  · rintro ⟨σ, s, rfl⟩
    exact ⟨σ, s, normalizeVec_gridHyperoctAct hn σ s i⟩

/-- Invariance of a grid function `F : GridPoint d n → α` under `gridHyperoctAct`. -/
@[expose] def IsGridHyperoctInvariant {d n : ℕ} {α : Type*} (F : GridPoint d n → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) (i : GridPoint d n),
    F (gridHyperoctAct σ s i) = F i

/-- Characterization of `PaperLib.NumericalAnalysis.IsGridHyperoctInvariant`. -/
theorem isGridHyperoctInvariant_iff {d n : ℕ} {α : Type*} {F : GridPoint d n → α} :
    IsGridHyperoctInvariant F ↔
      ∀ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) (i : GridPoint d n),
        F (gridHyperoctAct σ s i) = F i := Iff.rfl

/-- Exact factorization theorem: for `2 ≤ n`, a grid function `F : GridPoint d n → α` is
`gridHyperoctAct`-invariant if and only if it factors through
`canonicalFoldSort ∘ normalizeVec`. -/
theorem isGridHyperoctInvariant_iff_exists_factor {d n : ℕ} {α : Type*} (hn : 2 ≤ n)
    (F : GridPoint d n → α) :
    IsGridHyperoctInvariant F ↔
      ∃ G : (Fin d → ℝ) → α, ∀ i : GridPoint d n, F i = G (canonicalFoldSort (normalizeVec i)) := by
  constructor
  · intro hinv
    classical
    let i₀ : GridPoint d n := fun _ ↦ ⟨0, by omega⟩
    let G : (Fin d → ℝ) → α := fun y ↦
      if h : ∃ i : GridPoint d n, canonicalFoldSort (normalizeVec i) = y then F h.choose else F i₀
    refine ⟨G, fun i ↦ ?_⟩
    have hex : ∃ j : GridPoint d n,
        canonicalFoldSort (normalizeVec j) = canonicalFoldSort (normalizeVec i) := ⟨i, rfl⟩
    simp only [G, dite_eq_left_of_eq_true (eq_true hex)]
    let j := hex.choose
    obtain ⟨σ, s, hact⟩ := (canonicalFoldSort_normalizeVec_eq_iff hn j i).mp hex.choose_spec
    calc F i = F (gridHyperoctAct σ s j) := by rw [hact]
      _ = F j := hinv σ s j
  · rintro ⟨G, hG⟩ σ s i
    rw [hG (gridHyperoctAct σ s i), hG i, canonicalFoldSort_normalizeVec_gridHyperoctAct hn]

/-- Factorization of a `gridHyperoctAct`-invariant function through
`canonicalFoldSort ∘ normalizeVec` (`2 ≤ n`). -/
theorem exists_factor_of_isGridHyperoctInvariant {d n : ℕ} {α : Type*} (hn : 2 ≤ n)
    {F : GridPoint d n → α} (hinv : IsGridHyperoctInvariant F) :
    ∃ G : (Fin d → ℝ) → α, ∀ i : GridPoint d n, F i = G (canonicalFoldSort (normalizeVec i)) :=
  (isGridHyperoctInvariant_iff_exists_factor hn F).mp hinv

end CanonicalFoldSort

/-! ### 4. Two-Dimensional Fundamental Domain Cardinality and Witnesses -/

section FundamentalDomain2D

/-- Upper-triangular 2D discrete simplex `{(a, b) : Fin m × Fin m | a ≤ b}`. -/
def fundDomain2D (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 ≤ p.2

/-- Exact cardinality of the 2D fundamental domain `fundDomain2D m`: `m * (m + 1) / 2`. -/
theorem card_fundDomain2D (m : ℕ) : (fundDomain2D m).card = m * (m + 1) / 2 := by
  induction m with
  | zero => simp [fundDomain2D]
  | succ m ih =>
    let upper := (fundDomain2D (m + 1)).filter fun p ↦ p.2.val < m
    let edge := (fundDomain2D (m + 1)).filter fun p ↦ ¬ p.2.val < m
    have hsplit := (Finset.card_filter_add_card_filter_not
      (s := fundDomain2D (m + 1)) (p := fun p ↦ p.2.val < m)).symm
    have hupper : upper.card = (fundDomain2D m).card := by
      refine Finset.card_bij
        (fun p hp ↦ (⟨p.1.val, lt_of_le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          (Finset.mem_filter.mp hp).2⟩, ⟨p.2.val, (Finset.mem_filter.mp hp).2⟩))
        (fun p hp ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩)
        (fun p₁ _ p₂ _ hEq ↦ by ext <;> simp_all [Prod.ext_iff])
        (fun q hq ↦ ⟨(q.1.castSucc, q.2.castSucc),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, q.2.isLt⟩, by ext <;> simp⟩)
    have hedge : edge.card = m + 1 := by
      have hbij : edge.card = (Finset.univ : Finset (Fin (m + 1))).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
            have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
            ext
            · exact congrArg Fin.val hEq
            · have := p₁.2.isLt; have := p₂.2.isLt; omega)
          (fun a _ ↦ ⟨(a, Fin.last m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.le_of_lt_succ a.isLt⟩, by simp⟩, rfl⟩)
      simpa using hbij
    have hcard : (fundDomain2D (m + 1)).card = m * (m + 1) / 2 + (m + 1) := by
      dsimp only [upper, edge] at hsplit hupper hedge
      omega
    rw [hcard]
    have hdiv := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have h2 : (m + 1) * (m + 1 + 1) = 2 * (m * (m + 1) / 2 + (m + 1)) := by linarith
    rw [h2, Nat.mul_div_right _ (by decide)]

/-- Folding an index `i : Fin n` to `min i.val (n - 1 - i.val)` agrees with `foldHalf` under
`normalizeIndex` when `2 ≤ n`. -/
private lemma foldHalf_normalizeIndex {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    foldHalf (normalizeIndex i) =
      normalizeIndex ⟨min i.val (n - 1 - i.val), min_lt_of_left_lt i.isLt⟩ := by
  have hrev : normalizeIndex (Fin.rev i) = 1 - normalizeIndex i := normalizeIndex_rev hn i
  rw [foldHalf_eq_min, ← hrev]
  have hlt := i.isLt
  have hval : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
  rcases le_total i.val (n - 1 - i.val) with hle | hle
  · have hmono := (strictMono_normalizeIndex hn).monotone
    have hle' : i ≤ Fin.rev i := Fin.le_iff_val_le_val.mpr (by omega)
    have hmin : (⟨min i.val (n - 1 - i.val), min_lt_of_left_lt i.isLt⟩ : Fin n) = i :=
      Fin.ext (min_eq_left hle)
    rw [min_eq_left (hmono hle'), hmin]
  · have hmono := (strictMono_normalizeIndex hn).monotone
    have hle' : Fin.rev i ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
    have hmin : (⟨min i.val (n - 1 - i.val), min_lt_of_left_lt i.isLt⟩ : Fin n) = Fin.rev i :=
      Fin.ext (by dsimp only; rw [min_eq_right hle, hval])
    rw [min_eq_right (hmono hle'), hmin]

/-- Canonical fold-sort of a 2-tuple of normalized indices already in the fundamental wedge. -/
private lemma canonicalFoldSort_normalizeVec_pair {n : ℕ} (hn : 2 ≤ n) {a b : Fin n}
    (hab : a.val ≤ b.val) (ha : a.val ≤ n - 1 - a.val) (hb : b.val ≤ n - 1 - b.val) :
    canonicalFoldSort (normalizeVec ![a, b]) = ![normalizeIndex a, normalizeIndex b] := by
  have hfa : foldHalf (normalizeIndex a) = normalizeIndex a := by
    rw [foldHalf_normalizeIndex hn]
    exact congrArg normalizeIndex (Fin.ext (by dsimp only; exact min_eq_left ha))
  have hfb : foldHalf (normalizeIndex b) = normalizeIndex b := by
    rw [foldHalf_normalizeIndex hn]
    exact congrArg normalizeIndex (Fin.ext (by dsimp only; exact min_eq_left hb))
  have hle : normalizeIndex a ≤ normalizeIndex b :=
    (strictMono_normalizeIndex hn).monotone (Fin.le_iff_val_le_val.mpr hab)
  have h0 :
      canonicalFoldSort (normalizeVec ![a, b]) 0 = ![normalizeIndex a, normalizeIndex b] 0 := by
    rw [canonicalFoldSort_two_zero]
    simp only [normalizeVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hfa, hfb,
      min_eq_left hle]
  have h1 :
      canonicalFoldSort (normalizeVec ![a, b]) 1 = ![normalizeIndex a, normalizeIndex b] 1 := by
    rw [canonicalFoldSort_two_one]
    simp only [normalizeVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hfa, hfb,
      max_eq_right hle]
  refine funext fun k ↦ ?_
  fin_cases k
  · exact h0
  · exact h1

/-- Unified 2D orbit-count helper on the filtered box `{i : GridPoint 2 n | ∀ k, lo ≤ (i k).val ∧
(i k).val + lo < n}` for `lo < m`, `1 ≤ m`, `2 ≤ n`, and `2 * m - 1 ≤ n ≤ 2 * m`. -/
private lemma card_image_canonicalFoldSort_2D_box {n m lo : ℕ} (hn : 2 ≤ n)
    (hm_bound : 2 * m - 1 ≤ n ∧ n ≤ 2 * m) (hm1 : 1 ≤ m) (hlo : lo < m) :
    ((Finset.univ.filter fun i : GridPoint 2 n ↦ ∀ k, lo ≤ (i k).val ∧ (i k).val + lo < n).image
      (fun i ↦ canonicalFoldSort (normalizeVec i))).card =
      (m - lo) * (m - lo + 1) / 2 := by
  rw [← card_fundDomain2D (m - lo)]
  symm
  refine Finset.card_bij
    (fun p _ ↦ ![normalizeIndex (⟨p.1.val + lo, by omega⟩ : Fin n),
      normalizeIndex (⟨p.2.val + lo, by omega⟩ : Fin n)])
    (fun p hp ↦ by
      have hp_le : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      have ha_lt : p.1.val + lo < n := by have := p.1.isLt; omega
      have hb_lt : p.2.val + lo < n := by have := p.2.isLt; omega
      let a : Fin n := ⟨p.1.val + lo, ha_lt⟩
      let b : Fin n := ⟨p.2.val + lo, hb_lt⟩
      have hpair := canonicalFoldSort_normalizeVec_pair hn (a := a) (b := b)
        (by dsimp [a, b]; omega) (by have := p.1.isLt; dsimp [a]; omega)
        (by have := p.2.isLt; dsimp [b]; omega)
      refine Finset.mem_image.mpr ⟨![a, b], ?_, hpair⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ by
        fin_cases k <;> simp [a, b] <;> omega⟩)
    (fun p₁ _ p₂ _ hEq ↦ by
      have h0 := normalizeIndex_injective hn (congrFun hEq 0)
      have h1 := normalizeIndex_injective hn (congrFun hEq 1)
      have hv0 := congrArg Fin.val h0
      have hv1 := congrArg Fin.val h1
      simp only [Nat.add_right_cancel_iff] at hv0 hv1
      ext <;> simp [hv0, hv1])
    (fun y hy ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hi_box := (Finset.mem_filter.mp hi).2
      let a₀ : ℕ := min (i 0).val (n - 1 - (i 0).val)
      let a₁ : ℕ := min (i 1).val (n - 1 - (i 1).val)
      have ha₀_lo : lo ≤ a₀ := by have h0 := hi_box 0; omega
      have ha₁_lo : lo ≤ a₁ := by have h1 := hi_box 1; omega
      have ha₀_hi : a₀ < m := by omega
      have ha₁_hi : a₁ < m := by omega
      let p : Fin (m - lo) × Fin (m - lo) :=
        (⟨min a₀ a₁ - lo, by omega⟩, ⟨max a₀ a₁ - lo, by omega⟩)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p]; omega⟩, ?_⟩
      have ha_val : p.1.val + lo = min a₀ a₁ := by simp [p]; omega
      have hb_val : p.2.val + lo = max a₀ a₁ := by simp [p]; omega
      let j₀ : Fin n := ⟨a₀, by omega⟩
      let j₁ : Fin n := ⟨a₁, by omega⟩
      let jmin : Fin n := ⟨min a₀ a₁, by omega⟩
      let jmax : Fin n := ⟨max a₀ a₁, by omega⟩
      have hf0 : foldHalf (normalizeVec i 0) = normalizeIndex j₀ := by
        rw [normalizeVec_apply, foldHalf_normalizeIndex hn]
      have hf1 : foldHalf (normalizeVec i 1) = normalizeIndex j₁ := by
        rw [normalizeVec_apply, foldHalf_normalizeIndex hn]
      have hmono := (strictMono_normalizeIndex hn).monotone
      have hle_a : min (normalizeIndex j₀) (normalizeIndex j₁) = normalizeIndex jmin := by
        rcases le_total a₀ a₁ with h | h
        · rw [min_eq_left (hmono (Fin.mk_le_mk.mpr h))]
          exact congrArg normalizeIndex (Fin.ext (min_eq_left h).symm)
        · rw [min_eq_right (hmono (Fin.mk_le_mk.mpr h))]
          exact congrArg normalizeIndex (Fin.ext (min_eq_right h).symm)
      have hmax_a : max (normalizeIndex j₀) (normalizeIndex j₁) = normalizeIndex jmax := by
        rcases le_total a₀ a₁ with h | h
        · rw [max_eq_right (hmono (Fin.mk_le_mk.mpr h))]
          exact congrArg normalizeIndex (Fin.ext (max_eq_right h).symm)
        · rw [max_eq_left (hmono (Fin.mk_le_mk.mpr h))]
          exact congrArg normalizeIndex (Fin.ext (max_eq_left h).symm)
      have hk0 : ![normalizeIndex (⟨p.1.val + lo, by omega⟩ : Fin n),
          normalizeIndex (⟨p.2.val + lo, by omega⟩ : Fin n)] 0 =
          canonicalFoldSort (normalizeVec i) 0 := by
        rw [canonicalFoldSort_two_zero, hf0, hf1, hle_a]
        exact congrArg normalizeIndex (Fin.ext (by simp [jmin, ha_val]))
      have hk1 : ![normalizeIndex (⟨p.1.val + lo, by omega⟩ : Fin n),
          normalizeIndex (⟨p.2.val + lo, by omega⟩ : Fin n)] 1 =
          canonicalFoldSort (normalizeVec i) 1 := by
        rw [canonicalFoldSort_two_one, hf0, hf1, hmax_a]
        exact congrArg normalizeIndex (Fin.ext (by simp [jmax, hb_val]))
      refine funext fun k ↦ ?_
      fin_cases k
      · exact hk0
      · exact hk1)

private lemma card_image_canonicalFoldSort_2D_of_range {n m : ℕ} (hn : 2 ≤ n)
    (hm_bound : 2 * m - 1 ≤ n ∧ n ≤ 2 * m) (hm1 : 1 ≤ m) :
    (Finset.univ.image (fun i : GridPoint 2 n ↦ canonicalFoldSort (normalizeVec i))).card =
      m * (m + 1) / 2 := by
  have hfilt : (Finset.univ.filter fun i : GridPoint 2 n ↦
      ∀ k, 0 ≤ (i k).val ∧ (i k).val + 0 < n) = Finset.univ := by
    ext i; simp
  simpa [hfilt] using card_image_canonicalFoldSort_2D_box (lo := 0) hn hm_bound hm1 hm1

/-- Exact 2D fundamental-domain cardinality for site-centered grids `n = 2 * m - 1` (`2 ≤ m`):
`m * (m + 1) / 2`. -/
theorem card_image_canonicalFoldSort_siteCentered (m : ℕ) (hm : 2 ≤ m) :
    (Finset.univ.image (fun i : GridPoint 2 (2 * m - 1) ↦
      canonicalFoldSort (normalizeVec i))).card = m * (m + 1) / 2 :=
  card_image_canonicalFoldSort_2D_of_range (by omega) ⟨le_rfl, by omega⟩ (by omega)

/-- Exact 2D fundamental-domain cardinality for bond-centered grids `n = 2 * m` (`1 ≤ m`):
`m * (m + 1) / 2`. -/
theorem card_image_canonicalFoldSort_bondCentered (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.image (fun i : GridPoint 2 (2 * m) ↦
      canonicalFoldSort (normalizeVec i))).card = m * (m + 1) / 2 :=
  card_image_canonicalFoldSort_2D_of_range (by omega) ⟨by omega, le_rfl⟩ hm

private lemma card_image_canonicalFoldSort_interior_2D_of_range {n m : ℕ} (hn : 2 ≤ n)
    (hm_bound : 2 * m - 1 ≤ n ∧ n ≤ 2 * m) (hm1 : 1 ≤ m) :
    (Finset.univ.image (fun i : GridInterior 2 n ↦
      canonicalFoldSort (normalizeVec i.1))).card = (m - 1) * m / 2 := by
  by_cases hm2 : m = 1
  · subst hm2
    have _ : IsEmpty (GridInterior 2 n) := isEmpty_gridInterior_of_le_two (by decide) (by omega)
    norm_num
  · have hm_lt : 1 < m := by omega
    have himg :
        Finset.univ.image (fun i : GridInterior 2 n ↦ canonicalFoldSort (normalizeVec i.1)) =
          (Finset.univ.filter fun i : GridPoint 2 n ↦
            ∀ k, 1 ≤ (i k).val ∧ (i k).val + 1 < n).image
              (fun i ↦ canonicalFoldSort (normalizeVec i)) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.1, fun k ↦ i.2 k, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    rw [himg, card_image_canonicalFoldSort_2D_box (lo := 1) hn hm_bound hm1 hm_lt,
      show m - 1 + 1 = m by omega]

/-- Exact 2D interior fundamental-domain cardinality for site-centered grids `n = 2 * m - 1`
(`2 ≤ m`): `(m - 1) * m / 2`. -/
theorem card_image_canonicalFoldSort_interior_siteCentered (m : ℕ) (hm : 2 ≤ m) :
    (Finset.univ.image (fun i : GridInterior 2 (2 * m - 1) ↦
      canonicalFoldSort (normalizeVec i.1))).card = (m - 1) * m / 2 :=
  card_image_canonicalFoldSort_interior_2D_of_range (by omega) ⟨le_rfl, by omega⟩ (by omega)

/-- Exact 2D interior fundamental-domain cardinality for bond-centered grids `n = 2 * m` (`1 ≤ m`):
`(m - 1) * m / 2`. -/
theorem card_image_canonicalFoldSort_interior_bondCentered (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.image (fun i : GridInterior 2 (2 * m) ↦
      canonicalFoldSort (normalizeVec i.1))).card = (m - 1) * m / 2 :=
  card_image_canonicalFoldSort_interior_2D_of_range (by omega) ⟨by omega, le_rfl⟩ hm

/- Non-vacuity witness for `d = 2`, `m = 8`, site-centered `n = 15`: `225` total grid points and
`169` interior points reduce under `B_2` symmetry to `36` and `28` canonical orbits. -/
example :
    Fintype.card (GridPoint 2 15) = 225 ∧
      Fintype.card (GridInterior 2 15) = 169 ∧
      (Finset.univ.image (fun i : GridPoint 2 15 ↦ canonicalFoldSort (normalizeVec i))).card = 36 ∧
      (Finset.univ.image (fun i : GridInterior 2 15 ↦
        canonicalFoldSort (normalizeVec i.1))).card = 28 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_gridPoint 2 15]; norm_num
  · rw [card_gridInterior_siteCentered 2 8 (by decide)]; norm_num
  · simpa using card_image_canonicalFoldSort_siteCentered 8 (by decide)
  · simpa using card_image_canonicalFoldSort_interior_siteCentered 8 (by decide)

/- Non-vacuity witness for `d = 2`, `m = 8`, bond-centered `n = 16`: `256` total grid points and
`196` interior points reduce under `B_2` symmetry to `36` and `28` canonical orbits. -/
example :
    Fintype.card (GridPoint 2 16) = 256 ∧
      Fintype.card (GridInterior 2 16) = 196 ∧
      (Finset.univ.image (fun i : GridPoint 2 16 ↦ canonicalFoldSort (normalizeVec i))).card = 36 ∧
      (Finset.univ.image (fun i : GridInterior 2 16 ↦
        canonicalFoldSort (normalizeVec i.1))).card = 28 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_gridPoint 2 16]; norm_num
  · rw [card_gridInterior_bondCentered 2 8 (by decide)]; norm_num
  · simpa using card_image_canonicalFoldSort_bondCentered 8 (by decide)
  · simpa using card_image_canonicalFoldSort_interior_bondCentered 8 (by decide)

/- Orbit equivalence witness on `GridPoint 2 15`: `![1, 3]` and `![11, 13]` lie in the same
hyperoctahedral orbit and have identical `canonicalFoldSort (normalizeVec ·)`. -/
example :
    canonicalFoldSort (normalizeVec (![1, 3] : GridPoint 2 15)) =
      canonicalFoldSort (normalizeVec (![11, 13] : GridPoint 2 15)) := by
  refine (canonicalFoldSort_normalizeVec_eq_iff (by decide) _ _).mpr ?_
  refine ⟨Equiv.swap 0 1, fun _ ↦ true, funext fun k ↦ ?_⟩
  fin_cases k <;> decide

/- Orbit separation witness on `GridPoint 2 15`: `![1, 3]` and `![1, 4]` lie in distinct
hyperoctahedral orbits and have distinct `canonicalFoldSort (normalizeVec ·)`. -/
example :
    canonicalFoldSort (normalizeVec (![1, 3] : GridPoint 2 15)) ≠
      canonicalFoldSort (normalizeVec (![1, 4] : GridPoint 2 15)) := by
  intro hEq
  obtain ⟨σ, s, hact⟩ := (canonicalFoldSort_normalizeVec_eq_iff (by decide) _ _).mp hEq
  have hval0 := congrArg (fun f : GridPoint 2 15 ↦ (f 0).val) hact
  have hval1 := congrArg (fun f : GridPoint 2 15 ↦ (f 1).val) hact
  have fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    rcases Nat.eq_zero_or_pos x.val with hx | hx
    · exact Or.inl (Fin.ext hx)
    · exact Or.inr (Fin.ext (by have := x.isLt; omega))
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    rcases fin2_cases (σ 0) with h0 | h0
    · left; ext k; fin_cases k
      · exact congrArg Fin.val h0
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rcases fin2_cases (σ 1) with h10 | h11
        · exfalso; exact h1 (h10.trans h0.symm)
        · exact congrArg Fin.val h11
    · right; ext k; fin_cases k
      · exact congrArg Fin.val h0
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rcases fin2_cases (σ 1) with h10 | h11
        · exact congrArg Fin.val h10
        · exfalso; exact h1 (h11.trans h0.symm)
  rcases hσ with rfl | rfl <;> cases hs0 : s 0 <;> cases hs1 : s 1 <;>
    simp [hs0, hs1] at hval0 hval1

/- Non-vacuity witness for `IsGridHyperoctInvariant`: `trigBoundaryMask ∘ normalizeVec` on
`2 × 5`. -/
example : IsGridHyperoctInvariant (fun i : GridPoint 2 5 ↦ trigBoundaryMask (normalizeVec i)) :=
  fun σ s i ↦ by
    dsimp only; rw [normalizeVec_gridHyperoctAct (by decide), trigBoundaryMask_hyperoctAct]

end FundamentalDomain2D

end PaperLib.NumericalAnalysis
