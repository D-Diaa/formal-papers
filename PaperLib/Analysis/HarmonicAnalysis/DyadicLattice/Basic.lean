module

public import PaperLib.Analysis.FunctionSpace.SparseRieszMorrey.Basic

/-!
# Positive-Side Axis-Aligned Cubes and Lerner–Nazarov Dyadic Lattices

This module develops positive-side half-open axis-aligned cubes in `ι → ℝ`, their canonical corner
and side-length projections, dyadic subcube generations and trees, and Lerner–Nazarov dyadic
lattices (`IsDyadicLattice`). In positive finite dimension, we prove that every cube inside a root
cube contains a dyadic subcube of comparable measure, establish unique dyadic parents,
countability, and closure under integer side-length shifts for every dyadic lattice, construct an
explicit shifted dyadic lattice (`altDyadicLattice`) via alternating root cubes, and show that
the standard origin-anchored dyadic grid fails compact exhaustion (`dl3`).

## Main declarations

* `MeasureTheory.IsAxisCube`, `MeasureTheory.axisCube_eq_axisCube_iff`,
  `MeasureTheory.cubeCorner`, `MeasureTheory.cubeSideLen`,
  `MeasureTheory.closure_axisCube_of_pos`, `MeasureTheory.interior_axisCube_of_pos`:
  positive-side half-open cubes in `ι → ℝ`, unique `(c, L)` recovery, and closure/interior
  formulas.
* `MeasureTheory.dyadicGen`, `MeasureTheory.dyadicSubtree`,
  `MeasureTheory.mem_dyadicGen_add_of_mem_dyadicGen`,
  `MeasureTheory.mem_dyadicGen_sub_of_subset`,
  `MeasureTheory.exists_mem_dyadicSubtree_subset_of_isAxisCube`:
  dyadic generations and subcube trees, composition and nesting recovery, and existence of a
  comparable-volume dyadic subcube inside any subcube.
* `MeasureTheory.IsDyadicLattice`, `MeasureTheory.parentCube`,
  `MeasureTheory.IsDyadicLattice.existsUnique_parent`,
  `MeasureTheory.IsDyadicLattice.countable`,
  `MeasureTheory.IsDyadicLattice.axisCube_int_shift_mem`:
  Lerner–Nazarov dyadic lattices, unique parents, ancestor iteration, countability, and closure
  under integer-multiple shifts.
* `MeasureTheory.altLeft`, `MeasureTheory.altRootCube`, `MeasureTheory.altDyadicLattice`,
  `MeasureTheory.isDyadicLattice_altDyadicLattice`,
  `MeasureTheory.not_isDyadicLattice_standardDyadicCubes`:
  existence of shifted dyadic lattices via alternating root cubes and sharpness showing the
  standard dyadic grid is not a Lerner–Nazarov dyadic lattice.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Section 1: Positive-Side Half-Open Axis-Aligned Cubes -/

section PositiveSideCubes

variable {ι : Type*}

/-- Predicate that `Q ⊆ (ι → ℝ)` is a half-open axis-aligned cube of positive side length. -/
def IsAxisCube (Q : Set (ι → ℝ)) : Prop := ∃ c : ι → ℝ, ∃ L > 0, Q = axisCube c L

lemma isAxisCube_def (Q : Set (ι → ℝ)) :
    IsAxisCube Q = (∃ c : ι → ℝ, ∃ L > 0, Q = axisCube c L) := rfl

@[simp, grind =] theorem isAxisCube_iff {Q : Set (ι → ℝ)} :
    IsAxisCube Q ↔ ∃ c : ι → ℝ, ∃ L > 0, Q = axisCube c L := Iff.rfl

/-- Every `axisCube c L` with `0 < L` is a positive-side axis-aligned cube. -/
theorem isAxisCube_axisCube {c : ι → ℝ} {L : ℝ} (hL : 0 < L) : IsAxisCube (axisCube c L) :=
  ⟨c, L, hL, rfl⟩

/-- Every positive-side axis-aligned cube is nonempty. -/
theorem IsAxisCube.nonempty {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) : Q.Nonempty := by
  obtain ⟨c, L, hL, rfl⟩ := hQ; exact axisCube_nonempty c hL

/-- Every positive-side axis-aligned cube in `ι → ℝ` is measurable when `ι` is countable. -/
theorem IsAxisCube.measurableSet [Countable ι] {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) :
    MeasurableSet Q := by obtain ⟨c, L, _, rfl⟩ := hQ; exact measurableSet_axisCube c L

/-- Every positive-side axis-aligned cube in `ι → ℝ` (`[Fintype ι]`) has positive measure. -/
theorem IsAxisCube.volume_pos [Fintype ι] {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) :
    0 < volume Q := by
  obtain ⟨c, L, hL, rfl⟩ := hQ
  rw [volume_axisCube c hL.le]; exact ENNReal.ofReal_pos.2 (pow_pos hL _)

/-- Every positive-side axis-aligned cube in `ι → ℝ` (`[Fintype ι]`) has finite measure. -/
theorem IsAxisCube.volume_ne_top [Fintype ι] {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) :
    volume Q ≠ ∞ := by
  obtain ⟨c, L, hL, rfl⟩ := hQ; rw [volume_axisCube c hL.le]; exact ENNReal.ofReal_ne_top

/-- The closure of a positive-side half-open cube `axisCube c L` is `∏ i, [c i, c i + L]`. -/
theorem closure_axisCube_of_pos {c : ι → ℝ} {L : ℝ} (hL : 0 < L) :
    closure (axisCube c L) = Set.univ.pi fun i ↦ Set.Icc (c i) (c i + L) := by
  rw [axisCube_def, closure_pi_set]; exact Set.pi_congr rfl fun _ _ ↦ closure_Ico (by linarith)

/-- The interior of a positive-side half-open cube `axisCube c L` (`[Finite ι]`) is
`∏ i, (c i, c i + L)`. -/
theorem interior_axisCube_of_pos [Finite ι] {c : ι → ℝ} {L : ℝ} (hL : 0 < L) :
    interior (axisCube c L) = Set.univ.pi fun i ↦ Set.Ioo (c i) (c i + L) := by
  cases nonempty_fintype ι
  have hball : Metric.ball (fun i ↦ c i + L / 2) (L / 2) =
      Set.univ.pi fun i ↦ Set.Ioo (c i) (c i + L) := by
    ext x
    simp only [Metric.mem_ball, dist_pi_lt_iff (half_pos hL), Real.dist_eq, abs_sub_lt_iff,
      Set.mem_univ_pi, Set.mem_Ioo]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine Subset.antisymm ?_ ?_
  · rw [axisCube_def, interior_pi_set Set.finite_univ]
    exact Set.pi_mono fun _ _ ↦ interior_Ico.subset
  · rw [← hball]
    exact interior_maximal
      (hball ▸ axisCube_def c L ▸ Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ico_self) Metric.isOpen_ball

private lemma corner_eq_of_axisCube_eq {c₁ c₂ : ι → ℝ} {L₁ L₂ : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h : axisCube c₁ L₁ = axisCube c₂ L₂) : c₁ = c₂ := by
  have hc₁ : c₁ ∈ axisCube c₂ L₂ := h ▸ mem_axisCube.2 fun _ ↦ ⟨le_rfl, by linarith⟩
  have hc₂ : c₂ ∈ axisCube c₁ L₁ := h.symm ▸ mem_axisCube.2 fun _ ↦ ⟨le_rfl, by linarith⟩
  exact funext fun i ↦ le_antisymm (mem_axisCube.1 hc₂ i).1 (mem_axisCube.1 hc₁ i).1

/-- When `ι` is nonempty, two positive-side half-open axis-aligned cubes are equal if and only if
they have the same corner and the same side length. -/
theorem axisCube_eq_axisCube_iff [Nonempty ι] {c₁ c₂ : ι → ℝ} {L₁ L₂ : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    axisCube c₁ L₁ = axisCube c₂ L₂ ↔ c₁ = c₂ ∧ L₁ = L₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hL⟩ ↦ by rw [hc, hL]⟩
  have hc : c₁ = c₂ := corner_eq_of_axisCube_eq h₁ h₂ h
  subst hc; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcl := congrArg closure h
  rw [closure_axisCube_of_pos h₁, closure_axisCube_of_pos h₂] at hcl
  have h12 : (fun i ↦ c₁ i + L₁) ∈ Set.univ.pi fun i ↦ Set.Icc (c₁ i) (c₁ i + L₂) :=
    hcl ▸ fun _ _ ↦ ⟨by linarith, le_rfl⟩
  have h21 : (fun i ↦ c₁ i + L₂) ∈ Set.univ.pi fun i ↦ Set.Icc (c₁ i) (c₁ i + L₁) :=
    hcl.symm ▸ fun _ _ ↦ ⟨by linarith, le_rfl⟩
  exact ⟨rfl, by linarith [(h12 i₀ (Set.mem_univ i₀)).2, (h21 i₀ (Set.mem_univ i₀)).2]⟩

/-- Lower-left corner `c : ι → ℝ` of `Q = axisCube c L`, defaulting to `0` otherwise. -/
noncomputable def cubeCorner (Q : Set (ι → ℝ)) : ι → ℝ :=
  @dite _ (IsAxisCube Q) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

lemma cubeCorner_def (Q : Set (ι → ℝ)) : cubeCorner Q =
    @dite _ (IsAxisCube Q) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Side length `L > 0` of `Q = axisCube c L`, defaulting to `0` otherwise. -/
noncomputable def cubeSideLen (Q : Set (ι → ℝ)) : ℝ :=
  @dite _ (IsAxisCube Q) (Classical.propDecidable _) (fun h ↦ h.choose_spec.choose) (fun _ ↦ 0)

lemma cubeSideLen_def (Q : Set (ι → ℝ)) : cubeSideLen Q =
    @dite _ (IsAxisCube Q) (Classical.propDecidable _)
      (fun h ↦ h.choose_spec.choose) (fun _ ↦ 0) := rfl

/-- Every positive-side axis-aligned cube `Q` equals `axisCube (cubeCorner Q) (cubeSideLen Q)`. -/
theorem IsAxisCube.eq_axisCube {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) :
    Q = axisCube (cubeCorner Q) (cubeSideLen Q) := by
  rw [cubeCorner_def, cubeSideLen_def, dite_eq_left hQ, dite_eq_left hQ]
  exact hQ.choose_spec.choose_spec.2

/-- The side length `cubeSideLen Q` of a positive-side axis-aligned cube is strictly positive. -/
theorem IsAxisCube.cubeSideLen_pos {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) : 0 < cubeSideLen Q := by
  rw [cubeSideLen_def, dite_eq_left hQ]; exact hQ.choose_spec.choose_spec.1

/-- Every positive-side axis-aligned cube contains its corner `cubeCorner Q`. -/
theorem IsAxisCube.cubeCorner_mem {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) :
    cubeCorner Q ∈ Q := by
  have hmem : cubeCorner Q ∈ axisCube (cubeCorner Q) (cubeSideLen Q) :=
    mem_axisCube.2 fun _ ↦ ⟨le_rfl, lt_add_of_pos_right _ hQ.cubeSideLen_pos⟩
  rwa [← hQ.eq_axisCube] at hmem

/-- The Lebesgue measure of `Q` (`[Fintype ι]`) is `cubeSideLen Q ^ Fintype.card ι`. -/
theorem IsAxisCube.volume_eq [Fintype ι] {Q : Set (ι → ℝ)} (hQ : IsAxisCube Q) :
    volume Q = ENNReal.ofReal (cubeSideLen Q ^ Fintype.card ι) := by
  conv_lhs => rw [hQ.eq_axisCube]
  exact volume_axisCube (cubeCorner Q) hQ.cubeSideLen_pos.le

@[simp] theorem cubeCorner_axisCube {c : ι → ℝ} {L : ℝ} (hL : 0 < L) :
    cubeCorner (axisCube c L) = c := by
  have hQ : IsAxisCube (axisCube c L) := isAxisCube_axisCube hL
  exact (corner_eq_of_axisCube_eq hL hQ.cubeSideLen_pos hQ.eq_axisCube).symm

@[simp] theorem cubeSideLen_axisCube [Nonempty ι] {c : ι → ℝ} {L : ℝ} (hL : 0 < L) :
    cubeSideLen (axisCube c L) = L := by
  have hQ : IsAxisCube (axisCube c L) := isAxisCube_axisCube hL
  exact ((axisCube_eq_axisCube_iff hL hQ.cubeSideLen_pos).1 hQ.eq_axisCube).2.symm

/-- Inclusion of positive-side axis-aligned cubes implies monotonicity of side lengths. -/
theorem IsAxisCube.cubeSideLen_le_of_subset [Nonempty ι] {Q₁ Q₂ : Set (ι → ℝ)}
    (h₁ : IsAxisCube Q₁) (h₂ : IsAxisCube Q₂) (hsub : Q₁ ⊆ Q₂) :
    cubeSideLen Q₁ ≤ cubeSideLen Q₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcl : closure Q₁ ⊆ closure Q₂ := closure_mono hsub
  rw [h₁.eq_axisCube, closure_axisCube_of_pos h₁.cubeSideLen_pos,
    h₂.eq_axisCube, closure_axisCube_of_pos h₂.cubeSideLen_pos] at hcl
  have hlo : cubeCorner Q₁ ∈ Set.univ.pi fun i ↦
      Set.Icc (cubeCorner Q₂ i) (cubeCorner Q₂ i + cubeSideLen Q₂) :=
    hcl fun _ _ ↦ ⟨le_rfl, (lt_add_of_pos_right _ h₁.cubeSideLen_pos).le⟩
  have hhi : (fun i ↦ cubeCorner Q₁ i + cubeSideLen Q₁) ∈ Set.univ.pi fun i ↦
      Set.Icc (cubeCorner Q₂ i) (cubeCorner Q₂ i + cubeSideLen Q₂) :=
    hcl fun _ _ ↦ ⟨(lt_add_of_pos_right _ h₁.cubeSideLen_pos).le, le_rfl⟩
  linarith [(hlo i₀ (Set.mem_univ i₀)).1, (hhi i₀ (Set.mem_univ i₀)).2]

end PositiveSideCubes

/-! ### Section 2: Dyadic Generations and Subcubes -/

section DyadicGenerations

variable {ι : Type*}

/-- Generation-`j` dyadic subcubes of `R`, or `∅` if `R` is not a positive-side axis cube. -/
noncomputable def dyadicGen (j : ℕ) (R : Set (ι → ℝ)) : Set (Set (ι → ℝ)) :=
  @ite _ (IsAxisCube R) (Classical.propDecidable _)
    (Set.range (dyadicSubcube (cubeCorner R) (cubeSideLen R) j)) ∅

lemma dyadicGen_def (j : ℕ) (R : Set (ι → ℝ)) : dyadicGen j R =
    @ite _ (IsAxisCube R) (Classical.propDecidable _)
      (Set.range (dyadicSubcube (cubeCorner R) (cubeSideLen R) j)) ∅ := rfl

/-- Unfolding of `dyadicGen j R` when `R` is a positive-side axis-aligned cube. -/
theorem dyadicGen_of_isAxisCube {R : Set (ι → ℝ)} (hR : IsAxisCube R) (j : ℕ) :
    dyadicGen j R = Set.range (dyadicSubcube (cubeCorner R) (cubeSideLen R) j) := by
  rw [dyadicGen_def, ite_eq_left hR]

/-- When `R` is not a positive-side axis-aligned cube, `dyadicGen j R` is empty. -/
theorem dyadicGen_of_not_isAxisCube {R : Set (ι → ℝ)} (hR : ¬ IsAxisCube R) (j : ℕ) :
    dyadicGen j R = ∅ := by rw [dyadicGen_def, ite_eq_right hR]

/-- For `0 < L`, `dyadicGen j (axisCube c L)` is the range of `dyadicSubcube c L j`. -/
theorem dyadicGen_axisCube {c : ι → ℝ} {L : ℝ} (hL : 0 < L) (j : ℕ) :
    dyadicGen j (axisCube c L) = Set.range (dyadicSubcube c L j) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · rw [dyadicGen_of_isAxisCube (isAxisCube_axisCube hL)]
    ext Q; simp only [Set.mem_range]
    constructor <;> rintro ⟨m, rfl⟩ <;> exact ⟨m, by ext x; simp [dyadicSubcube_def]⟩
  · rw [dyadicGen_of_isAxisCube (isAxisCube_axisCube hL), cubeCorner_axisCube hL,
      cubeSideLen_axisCube hL]

/-- The set of all dyadic subcubes of `R` across all generations `j : ℕ`. -/
noncomputable def dyadicSubtree (R : Set (ι → ℝ)) : Set (Set (ι → ℝ)) := ⋃ j : ℕ, dyadicGen j R

lemma dyadicSubtree_def (R : Set (ι → ℝ)) : dyadicSubtree R = ⋃ j : ℕ, dyadicGen j R := rfl

@[simp, grind =] theorem mem_dyadicSubtree {Q R : Set (ι → ℝ)} :
    Q ∈ dyadicSubtree R ↔ ∃ j : ℕ, Q ∈ dyadicGen j R := Set.mem_iUnion

private lemma isAxisCube_right_of_mem_dyadicGen {j : ℕ} {Q R : Set (ι → ℝ)}
    (hQ : Q ∈ dyadicGen j R) : IsAxisCube R := by
  by_contra hR; rw [dyadicGen_of_not_isAxisCube hR] at hQ; exact hQ

/-- Every positive-side axis-aligned cube belongs to its own generation-`0` dyadic subcubes. -/
theorem self_mem_dyadicGen_zero {R : Set (ι → ℝ)} (hR : IsAxisCube R) : R ∈ dyadicGen 0 R := by
  rw [dyadicGen_of_isAxisCube hR]
  exact ⟨fun _ ↦ 0, (dyadicSubcube_zero _ _ _).trans hR.eq_axisCube.symm⟩

/-- Generation `0` of a positive-side axis-aligned cube `R` is the singleton `{R}`. -/
theorem dyadicGen_zero_eq_singleton {R : Set (ι → ℝ)} (hR : IsAxisCube R) :
    dyadicGen 0 R = {R} := by
  refine Subset.antisymm (fun Q hQ ↦ ?_) (Set.singleton_subset_iff.2 (self_mem_dyadicGen_zero hR))
  rw [dyadicGen_of_isAxisCube hR] at hQ
  obtain ⟨m, rfl⟩ := hQ; rw [dyadicSubcube_zero, ← hR.eq_axisCube]; rfl

/-- Every positive-side axis-aligned cube belongs to `dyadicSubtree R`. -/
theorem self_mem_dyadicSubtree {R : Set (ι → ℝ)} (hR : IsAxisCube R) :
    R ∈ dyadicSubtree R := mem_dyadicSubtree.2 ⟨0, self_mem_dyadicGen_zero hR⟩

/-- Every generation `dyadicGen j R` is contained in `dyadicSubtree R`. -/
theorem dyadicGen_subset_dyadicSubtree (j : ℕ) (R : Set (ι → ℝ)) :
    dyadicGen j R ⊆ dyadicSubtree R := Set.subset_iUnion (fun k ↦ dyadicGen k R) j

/-- Every cube in `dyadicGen j R` is a positive-side axis-aligned cube. -/
theorem IsAxisCube.of_mem_dyadicGen {j : ℕ} {Q R : Set (ι → ℝ)} (hQ : Q ∈ dyadicGen j R) :
    IsAxisCube Q := by
  have hR := isAxisCube_right_of_mem_dyadicGen hQ
  rw [dyadicGen_of_isAxisCube hR] at hQ
  obtain ⟨m, rfl⟩ := hQ; rw [dyadicSubcube_def]
  exact isAxisCube_axisCube (div_pos hR.cubeSideLen_pos (by positivity))

/-- Every cube in `dyadicSubtree R` is a positive-side axis-aligned cube. -/
theorem IsAxisCube.of_mem_dyadicSubtree {Q R : Set (ι → ℝ)} (hQ : Q ∈ dyadicSubtree R) :
    IsAxisCube Q := by
  obtain ⟨j, hj⟩ := mem_dyadicSubtree.1 hQ; exact IsAxisCube.of_mem_dyadicGen hj

/-- Every generation-`j` dyadic subcube of `R` is contained in `R`. -/
theorem subset_of_mem_dyadicGen {j : ℕ} {Q R : Set (ι → ℝ)} (hQ : Q ∈ dyadicGen j R) : Q ⊆ R := by
  have hR := isAxisCube_right_of_mem_dyadicGen hQ
  rw [dyadicGen_of_isAxisCube hR] at hQ
  obtain ⟨m, rfl⟩ := hQ; conv_rhs => rw [hR.eq_axisCube]
  exact dyadicSubcube_subset_axisCube _ _ _ _

/-- Every dyadic subcube of `R` is contained in `R`. -/
theorem subset_of_mem_dyadicSubtree {Q R : Set (ι → ℝ)} (hQ : Q ∈ dyadicSubtree R) :
    Q ⊆ R := by obtain ⟨j, hj⟩ := mem_dyadicSubtree.1 hQ; exact subset_of_mem_dyadicGen hj

/-- A generation-`j` dyadic subcube of `R` has side length `cubeSideLen R / 2 ^ j`. -/
theorem cubeSideLen_of_mem_dyadicGen [Nonempty ι] {j : ℕ} {Q R : Set (ι → ℝ)}
    (hQ : Q ∈ dyadicGen j R) : cubeSideLen Q = cubeSideLen R / 2 ^ j := by
  have hR := isAxisCube_right_of_mem_dyadicGen hQ
  rw [dyadicGen_of_isAxisCube hR] at hQ
  obtain ⟨m, rfl⟩ := hQ; rw [dyadicSubcube_def]
  exact cubeSideLen_axisCube (div_pos hR.cubeSideLen_pos (by positivity))

/-- Scaling law `(2 ^ |ι|) ^ j * volume Q = volume R` for `Q ∈ dyadicGen j R`. -/
theorem mul_volume_of_mem_dyadicGen [Fintype ι] {j : ℕ} {Q R : Set (ι → ℝ)}
    (hQ : Q ∈ dyadicGen j R) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι) ^ j * volume Q = volume R := by
  have hR := isAxisCube_right_of_mem_dyadicGen hQ
  rw [dyadicGen_of_isAxisCube hR] at hQ; obtain ⟨m, rfl⟩ := hQ
  rw [volume_dyadicSubcube _ hR.cubeSideLen_pos.le, hR.volume_eq]
  have hpow : ((2 : ℝ≥0∞) ^ Fintype.card ι) ^ j =
      ENNReal.ofReal (((2 : ℝ) ^ j) ^ Fintype.card ι) := by
    rw [← pow_mul, mul_comm, pow_mul, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [hpow, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ _ (by positivity)]

/-- A generation-`j` dyadic subcube `Q ∈ dyadicGen j R` has volume `volume R / (2 ^ |ι|) ^ j`. -/
theorem volume_of_mem_dyadicGen [Fintype ι] {j : ℕ} {Q R : Set (ι → ℝ)}
    (hQ : Q ∈ dyadicGen j R) :
    volume Q = volume R / ((2 : ℝ≥0∞) ^ Fintype.card ι) ^ j := by
  have hR := isAxisCube_right_of_mem_dyadicGen hQ
  rw [dyadicGen_of_isAxisCube hR] at hQ; obtain ⟨m, rfl⟩ := hQ
  rw [volume_dyadicSubcube _ hR.cubeSideLen_pos.le, hR.volume_eq, div_pow,
    ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [← pow_mul, mul_comm, pow_mul, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- Distinct cubes in `dyadicGen j R` are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicGen (j : ℕ) (R : Set (ι → ℝ)) :
    (dyadicGen j R).PairwiseDisjoint id := by
  by_cases hR : IsAxisCube R
  · rw [dyadicGen_of_isAxisCube hR]; rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne
    exact pairwise_disjoint_dyadicSubcube _ _ j (mt (congrArg _) hne)
  · rw [dyadicGen_of_not_isAxisCube hR]; exact Set.pairwiseDisjoint_empty

/-- The union of `dyadicGen j R` equals `R` for every positive-side axis-aligned cube `R`. -/
theorem sUnion_dyadicGen_eq (j : ℕ) {R : Set (ι → ℝ)} (hR : IsAxisCube R) :
    ⋃₀ dyadicGen j R = R := by
  rw [dyadicGen_of_isAxisCube hR, Set.sUnion_range, iUnion_dyadicSubcube_eq, ← hR.eq_axisCube]

private lemma injective_dyadicSubcube {c : ι → ℝ} {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Function.Injective (dyadicSubcube c L j) := by
  intro m₁ m₂ heq; by_contra hne
  have hdisj := pairwise_disjoint_dyadicSubcube c L j hne
  rw [Function.onFun, heq, disjoint_self, Set.bot_eq_empty] at hdisj
  exact (dyadicSubcube_nonempty c hL j m₂).ne_empty hdisj

/-- Each generation `dyadicGen j R` is finite when `ι` is finite. -/
theorem finite_dyadicGen [Finite ι] (j : ℕ) (R : Set (ι → ℝ)) : (dyadicGen j R).Finite := by
  by_cases hR : IsAxisCube R
  · rw [dyadicGen_of_isAxisCube hR]; exact Set.finite_range _
  · rw [dyadicGen_of_not_isAxisCube hR]; exact Set.finite_empty

/-- For a positive-side axis-aligned cube `R` in `ι → ℝ` (`[Fintype ι]`), generation `j` consists
of exactly `(2 ^ j) ^ |ι|` subcubes. -/
theorem ncard_dyadicGen [Fintype ι] (j : ℕ) {R : Set (ι → ℝ)} (hR : IsAxisCube R) :
    (dyadicGen j R).ncard = (2 ^ j) ^ Fintype.card ι := by
  classical
  rw [dyadicGen_of_isAxisCube hR,
    Set.ncard_range_of_injective (injective_dyadicSubcube hR.cubeSideLen_pos j),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Upper bound `(dyadicGen j R).ncard ≤ (2 ^ j) ^ |ι|` for every set `R ⊆ (ι → ℝ)`. -/
theorem card_dyadicGen_le [Fintype ι] (j : ℕ) (R : Set (ι → ℝ)) :
    (dyadicGen j R).ncard ≤ (2 ^ j) ^ Fintype.card ι := by
  by_cases hR : IsAxisCube R
  · exact (ncard_dyadicGen j hR).le
  · rw [dyadicGen_of_not_isAxisCube hR, Set.ncard_empty]; exact Nat.zero_le _

/-- The collection `dyadicSubtree R` of all dyadic subcubes of `R` is countable when `ι` is
finite. -/
theorem countable_dyadicSubtree [Finite ι] (R : Set (ι → ℝ)) : (dyadicSubtree R).Countable := by
  rw [dyadicSubtree_def]; exact Set.countable_iUnion fun j ↦ (finite_dyadicGen j R).countable

/-- Transitivity of dyadic generations: a generation-`j₁` subcube of a generation-`j₂` subcube of
`Q₃` is a generation-`(j₁ + j₂)` subcube of `Q₃`. -/
theorem mem_dyadicGen_add_of_mem_dyadicGen {j₁ j₂ : ℕ}
    {Q₁ Q₂ Q₃ : Set (ι → ℝ)} (h₁ : Q₁ ∈ dyadicGen j₁ Q₂) (h₂ : Q₂ ∈ dyadicGen j₂ Q₃) :
    Q₁ ∈ dyadicGen (j₁ + j₂) Q₃ := by
  have hQ₃ := isAxisCube_right_of_mem_dyadicGen h₂
  rw [dyadicGen_of_isAxisCube hQ₃] at h₂ ⊢; obtain ⟨m₂, rfl⟩ := h₂
  have hstep₂ : 0 < cubeSideLen Q₃ / 2 ^ j₂ := div_pos hQ₃.cubeSideLen_pos (by positivity)
  rw [dyadicSubcube_def, dyadicGen_axisCube hstep₂] at h₁; obtain ⟨m₁, rfl⟩ := h₁
  let m : ι → Fin (2 ^ (j₁ + j₂)) := fun i ↦
    ⟨(m₂ i : ℕ) * 2 ^ j₁ + (m₁ i : ℕ), by
      have hm₂ : (m₂ i : ℕ) + 1 ≤ 2 ^ j₂ := Nat.succ_le_of_lt (m₂ i).isLt
      have hm₁ : (m₁ i : ℕ) < 2 ^ j₁ := (m₁ i).isLt
      calc (m₂ i : ℕ) * 2 ^ j₁ + (m₁ i : ℕ)
          < ((m₂ i : ℕ) + 1) * 2 ^ j₁ := by rw [add_one_mul]; omega
        _ ≤ 2 ^ j₂ * 2 ^ j₁ := Nat.mul_le_mul_right _ hm₂
        _ = 2 ^ (j₁ + j₂) := by rw [← pow_add, add_comm]⟩
  refine ⟨m, ?_⟩
  simp only [dyadicSubcube_def]
  have hlen : cubeSideLen Q₃ / 2 ^ j₂ / 2 ^ j₁ = cubeSideLen Q₃ / 2 ^ (j₁ + j₂) := by
    rw [div_div, ← pow_add, add_comm]
  rw [hlen]; congr 1; ext i
  change cubeCorner Q₃ i + (((m₂ i : ℕ) * 2 ^ j₁ + (m₁ i : ℕ) : ℕ) : ℝ) *
      (cubeSideLen Q₃ / 2 ^ (j₁ + j₂)) = _
  rw [← hlen]; push_cast
  have h2ne : (2 : ℝ) ^ j₁ ≠ 0 := by positivity
  field_simp; ring

/-- Transitivity of `dyadicSubtree`: dyadic subcubes of dyadic subcubes of `Q₃` are dyadic
subcubes of `Q₃`. -/
theorem mem_dyadicSubtree_trans {Q₁ Q₂ Q₃ : Set (ι → ℝ)}
    (h₁ : Q₁ ∈ dyadicSubtree Q₂) (h₂ : Q₂ ∈ dyadicSubtree Q₃) :
    Q₁ ∈ dyadicSubtree Q₃ := by
  obtain ⟨j₁, hj₁⟩ := mem_dyadicSubtree.1 h₁; obtain ⟨j₂, hj₂⟩ := mem_dyadicSubtree.1 h₂
  exact mem_dyadicSubtree.2 ⟨j₁ + j₂, mem_dyadicGen_add_of_mem_dyadicGen hj₁ hj₂⟩

/-- Any two dyadic subcubes of a common cube `R` are either nested or disjoint. -/
theorem subset_or_subset_or_disjoint_of_mem_dyadicSubtree {Q₁ Q₂ R : Set (ι → ℝ)}
    (h₁ : Q₁ ∈ dyadicSubtree R) (h₂ : Q₂ ∈ dyadicSubtree R) :
    Q₁ ⊆ Q₂ ∨ Q₂ ⊆ Q₁ ∨ Disjoint Q₁ Q₂ := by
  obtain ⟨j₁, hj₁⟩ := mem_dyadicSubtree.1 h₁; obtain ⟨j₂, hj₂⟩ := mem_dyadicSubtree.1 h₂
  have hR := isAxisCube_right_of_mem_dyadicGen hj₁
  rw [dyadicGen_of_isAxisCube hR] at hj₁ hj₂
  obtain ⟨m₁, rfl⟩ := hj₁; obtain ⟨m₂, rfl⟩ := hj₂
  rcases le_total j₁ j₂ with hj | hj
  · exact (dyadicSubcube_subset_or_disjoint _ _ hj m₁ m₂).elim
      (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h.symm))
  · exact (dyadicSubcube_subset_or_disjoint _ _ hj m₂ m₁).elim
      (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr h))

/-- If `Q₁ ∈ dyadicGen j₁ R`, `Q₂ ∈ dyadicGen j₂ R`, and `Q₁ ⊆ Q₂`, then `j₂ ≤ j₁` and
`Q₁ ∈ dyadicGen (j₁ - j₂) Q₂`. -/
theorem mem_dyadicGen_sub_of_subset [Nonempty ι] {j₁ j₂ : ℕ} {Q₁ Q₂ R : Set (ι → ℝ)}
    (h₁ : Q₁ ∈ dyadicGen j₁ R) (h₂ : Q₂ ∈ dyadicGen j₂ R) (hsub : Q₁ ⊆ Q₂) :
    j₂ ≤ j₁ ∧ Q₁ ∈ dyadicGen (j₁ - j₂) Q₂ := by
  have hR := isAxisCube_right_of_mem_dyadicGen h₁
  have hQ₁ := IsAxisCube.of_mem_dyadicGen h₁; have hQ₂ := IsAxisCube.of_mem_dyadicGen h₂
  have hj : j₂ ≤ j₁ := by
    have hlen := hQ₁.cubeSideLen_le_of_subset hQ₂ hsub
    rw [cubeSideLen_of_mem_dyadicGen h₁, cubeSideLen_of_mem_dyadicGen h₂] at hlen
    by_contra! hlt
    linarith [div_lt_div_of_pos_left hR.cubeSideLen_pos (by positivity)
      (pow_lt_pow_right₀ (one_lt_two (α := ℝ)) hlt)]
  refine ⟨hj, ?_⟩
  obtain ⟨x, hx₁⟩ := hQ₁.nonempty
  have hx₂ : x ∈ ⋃₀ dyadicGen (j₁ - j₂) Q₂ := by
    rw [sUnion_dyadicGen_eq (j₁ - j₂) hQ₂]; exact hsub hx₁
  obtain ⟨Q', hQ', hx'⟩ := hx₂
  have hQ'R : Q' ∈ dyadicGen j₁ R := by
    simpa [Nat.sub_add_cancel hj] using mem_dyadicGen_add_of_mem_dyadicGen hQ' h₂
  have heq : Q₁ = Q' := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicGen j₁ R h₁ hQ'R hne) hx₁ hx'
  exact heq ▸ hQ'

/-- If two dyadic subcubes of `R` satisfy `Q₁ ⊆ Q₂`, then `Q₁` is a dyadic subcube of `Q₂`. -/
theorem mem_dyadicSubtree_of_subset_of_mem_dyadicSubtree [Nonempty ι] {Q₁ Q₂ R : Set (ι → ℝ)}
    (h₁ : Q₁ ∈ dyadicSubtree R) (h₂ : Q₂ ∈ dyadicSubtree R) (hsub : Q₁ ⊆ Q₂) :
    Q₁ ∈ dyadicSubtree Q₂ := by
  obtain ⟨j₁, hj₁⟩ := mem_dyadicSubtree.1 h₁; obtain ⟨j₂, hj₂⟩ := mem_dyadicSubtree.1 h₂
  exact mem_dyadicSubtree.2 ⟨j₁ - j₂, (mem_dyadicGen_sub_of_subset hj₁ hj₂ hsub).2⟩

/-- Every positive-side axis-aligned cube `M` contained in a positive-side axis-aligned cube `R`
contains a dyadic subcube `Q' ∈ dyadicSubtree R` satisfying `volume M ≤ 4 ^ |ι| * volume Q'`. -/
theorem exists_mem_dyadicSubtree_subset_of_isAxisCube [Fintype ι] [Nonempty ι]
    {R M : Set (ι → ℝ)} (hR : IsAxisCube R) (hM : IsAxisCube M) (hMR : M ⊆ R) :
    ∃ Q' ∈ dyadicSubtree R, Q' ⊆ M ∧ volume M ≤ (4 : ℝ≥0∞) ^ Fintype.card ι * volume Q' := by
  classical
  let LR := cubeSideLen R; let LM := cubeSideLen M
  have hLR : 0 < LR := hR.cubeSideLen_pos; have hLM : 0 < LM := hM.cubeSideLen_pos
  have hle : LM ≤ LR := hM.cubeSideLen_le_of_subset hR hMR
  have hex : ∃ k : ℕ, LR / (2 : ℝ) ^ k ≤ LM / 2 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (LR / (LM / 2))
    refine ⟨k, (div_le_iff₀ (by positivity)).2 ?_⟩
    have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    have hlt := (div_lt_iff₀ (half_pos hLM)).1 hk; nlinarith
  let k := Nat.find hex
  have hk_le : LR / (2 : ℝ) ^ k ≤ LM / 2 := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra! hk0; rw [show k = 0 by omega, pow_zero, div_one] at hk_le; linarith
  have hk_gt : LM / 4 < LR / (2 : ℝ) ^ k := by
    have hprev : ¬ LR / (2 : ℝ) ^ (k - 1) ≤ LM / 2 := Nat.find_min hex (by omega)
    push Not at hprev
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    rw [hpow, ← div_div]; linarith
  let z : ι → ℝ := fun i ↦ cubeCorner M i + LM / 2
  have hzM : z ∈ M := by
    rw [hM.eq_axisCube, mem_axisCube]
    exact fun _ ↦ ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hzR : z ∈ ⋃₀ dyadicGen k R := by rw [sUnion_dyadicGen_eq k hR]; exact hMR hzM
  obtain ⟨Q', hQ'k, hzQ'⟩ := hzR
  refine ⟨Q', dyadicGen_subset_dyadicSubtree k R hQ'k, ?_, ?_⟩
  · rw [dyadicGen_of_isAxisCube hR] at hQ'k; obtain ⟨m, rfl⟩ := hQ'k; intro x hx
    rw [dyadicSubcube_def, mem_axisCube] at hx hzQ'
    rw [hM.eq_axisCube, mem_axisCube]; intro i
    obtain ⟨hx_lo, hx_hi⟩ := hx i; obtain ⟨hz_lo, hz_hi⟩ := hzQ' i
    exact ⟨by dsimp [z] at hz_hi; linarith, by dsimp [z] at hz_lo; linarith⟩
  · rw [dyadicGen_of_isAxisCube hR] at hQ'k; obtain ⟨m, rfl⟩ := hQ'k
    rw [hM.volume_eq, volume_dyadicSubcube _ hLR.le]
    have h4 : (4 : ℝ≥0∞) ^ Fintype.card ι = ENNReal.ofReal ((4 : ℝ) ^ Fintype.card ι) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    rw [h4, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hLM.le (by linarith) _)

end DyadicGenerations

/-! ### Section 3: Lerner–Nazarov Dyadic Lattices -/

section DyadicLattices

variable {ι : Type*}

/-- A collection `𝒟` of subsets of `ι → ℝ` is a Lerner–Nazarov dyadic lattice if every element of
`𝒟` is a positive-side axis-aligned cube, `𝒟` is closed under dyadic subdivision (`dl1`), any two
cubes in `𝒟` have a common dyadic ancestor in `𝒟` (`dl2`), and every compact set in `ι → ℝ` is
contained in some cube of `𝒟` (`dl3`). -/
def IsDyadicLattice (𝒟 : Set (Set (ι → ℝ))) : Prop :=
  (∀ ⦃Q⦄, Q ∈ 𝒟 → IsAxisCube Q) ∧
    (∀ ⦃Q⦄, Q ∈ 𝒟 → dyadicSubtree Q ⊆ 𝒟) ∧
    (∀ ⦃Q₁⦄, Q₁ ∈ 𝒟 → ∀ ⦃Q₂⦄, Q₂ ∈ 𝒟 → ∃ Q ∈ 𝒟, Q₁ ∈ dyadicSubtree Q ∧ Q₂ ∈ dyadicSubtree Q) ∧
    (∀ ⦃K : Set (ι → ℝ)⦄, IsCompact K → ∃ Q ∈ 𝒟, K ⊆ Q)

lemma isDyadicLattice_def (𝒟 : Set (Set (ι → ℝ))) : IsDyadicLattice 𝒟 =
    ((∀ ⦃Q⦄, Q ∈ 𝒟 → IsAxisCube Q) ∧ (∀ ⦃Q⦄, Q ∈ 𝒟 → dyadicSubtree Q ⊆ 𝒟) ∧
      (∀ ⦃Q₁⦄, Q₁ ∈ 𝒟 → ∀ ⦃Q₂⦄, Q₂ ∈ 𝒟 →
        ∃ Q ∈ 𝒟, Q₁ ∈ dyadicSubtree Q ∧ Q₂ ∈ dyadicSubtree Q) ∧
      (∀ ⦃K : Set (ι → ℝ)⦄, IsCompact K → ∃ Q ∈ 𝒟, K ⊆ Q)) := rfl

theorem isDyadicLattice_iff {𝒟 : Set (Set (ι → ℝ))} : IsDyadicLattice 𝒟 ↔
    (∀ ⦃Q⦄, Q ∈ 𝒟 → IsAxisCube Q) ∧ (∀ ⦃Q⦄, Q ∈ 𝒟 → dyadicSubtree Q ⊆ 𝒟) ∧
      (∀ ⦃Q₁⦄, Q₁ ∈ 𝒟 → ∀ ⦃Q₂⦄, Q₂ ∈ 𝒟 →
        ∃ Q ∈ 𝒟, Q₁ ∈ dyadicSubtree Q ∧ Q₂ ∈ dyadicSubtree Q) ∧
      (∀ ⦃K : Set (ι → ℝ)⦄, IsCompact K → ∃ Q ∈ 𝒟, K ⊆ Q) := Iff.rfl

/-- Every cube in a dyadic lattice is a positive-side axis-aligned cube. -/
theorem IsDyadicLattice.isAxisCube {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟)
    {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) : IsAxisCube Q := h𝒟.1 hQ

/-- First Lerner–Nazarov axiom (`dl1`): every dyadic subcube of `Q ∈ 𝒟` belongs to `𝒟`. -/
theorem IsDyadicLattice.dl1 {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟)
    {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) : dyadicSubtree Q ⊆ 𝒟 := h𝒟.2.1 hQ

/-- Second Lerner–Nazarov axiom (`dl2`): any two cubes in `𝒟` share a common ancestor in `𝒟`. -/
theorem IsDyadicLattice.dl2 {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟)
    {Q₁ Q₂ : Set (ι → ℝ)} (hQ₁ : Q₁ ∈ 𝒟) (hQ₂ : Q₂ ∈ 𝒟) :
    ∃ Q ∈ 𝒟, Q₁ ∈ dyadicSubtree Q ∧ Q₂ ∈ dyadicSubtree Q := h𝒟.2.2.1 hQ₁ hQ₂

/-- Third Lerner–Nazarov axiom (`dl3`): every compact subset of `ι → ℝ` is contained in some cube
of `𝒟`. -/
theorem IsDyadicLattice.dl3 {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟)
    {K : Set (ι → ℝ)} (hK : IsCompact K) : ∃ Q ∈ 𝒟, K ⊆ Q := h𝒟.2.2.2 hK

/-- Every Lerner–Nazarov dyadic lattice is nonempty. -/
theorem IsDyadicLattice.nonempty {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) :
    𝒟.Nonempty := by obtain ⟨Q, hQ, _⟩ := h𝒟.dl3 isCompact_empty; exact ⟨Q, hQ⟩

/-- Trichotomy in a dyadic lattice: `Q ⊆ R`, `R ⊆ Q`, or `Disjoint Q R`. -/
theorem IsDyadicLattice.subset_or_subset_or_disjoint {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q R : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) (hR : R ∈ 𝒟) :
    Q ⊆ R ∨ R ⊆ Q ∨ Disjoint Q R := by
  obtain ⟨A, _, hQA, hRA⟩ := h𝒟.dl2 hQ hR
  exact subset_or_subset_or_disjoint_of_mem_dyadicSubtree hQA hRA

/-- Intersection trichotomy in a dyadic lattice: `Q ∩ R` is `Q`, `R`, or `∅`. -/
theorem IsDyadicLattice.inter_eq_self_or_right_or_empty {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q R : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) (hR : R ∈ 𝒟) :
    Q ∩ R = Q ∨ Q ∩ R = R ∨ Q ∩ R = ∅ := by
  rcases h𝒟.subset_or_subset_or_disjoint hQ hR with h | h | h
  · exact Or.inl (Set.inter_eq_left.2 h)
  · exact Or.inr (Or.inl (Set.inter_eq_right.2 h))
  · exact Or.inr (Or.inr h.inter_eq)

/-- For `Q, R ∈ 𝒟` (`[Nonempty ι]`), `Q ⊆ R` holds if and only if `Q ∈ dyadicSubtree R`. -/
theorem IsDyadicLattice.subset_iff_mem_dyadicSubtree [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q R : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) (hR : R ∈ 𝒟) :
    Q ⊆ R ↔ Q ∈ dyadicSubtree R := by
  refine ⟨fun hsub ↦ ?_, subset_of_mem_dyadicSubtree⟩
  obtain ⟨A, _, hQA, hRA⟩ := h𝒟.dl2 hQ hR
  exact mem_dyadicSubtree_of_subset_of_mem_dyadicSubtree hQA hRA hsub

private lemma exists_parent_of_mem_dyadicGen [Nonempty ι] {j : ℕ} {Q A : Set (ι → ℝ)}
    (hj : 1 ≤ j) (hQ : Q ∈ dyadicGen j A) :
    ∃ P ∈ dyadicGen (j - 1) A, Q ∈ dyadicGen 1 P := by
  have hA := isAxisCube_right_of_mem_dyadicGen hQ
  have hQ' := hQ; rw [dyadicGen_of_isAxisCube hA] at hQ'; obtain ⟨m, rfl⟩ := hQ'
  let m' : ι → Fin (2 ^ (j - 1)) := fun i ↦
    ⟨(m i : ℕ) / 2, by
      have hlt : (m i : ℕ) < 2 ^ (j - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hj]; exact (m i).isLt
      omega⟩
  let P := dyadicSubcube (cubeCorner A) (cubeSideLen A) (j - 1) m'
  have hPA : P ∈ dyadicGen (j - 1) A := (dyadicGen_of_isAxisCube hA _) ▸ ⟨m', rfl⟩
  have hsub : dyadicSubcube (cubeCorner A) (cubeSideLen A) j m ⊆ P :=
    dyadicSubcube_subset_parent (cubeCorner A) (cubeSideLen A) hj m
  have hQP := (mem_dyadicGen_sub_of_subset hQ hPA hsub).2
  rw [show j - (j - 1) = 1 by omega] at hQP; exact ⟨P, hPA, hQP⟩

/-- Every cube `Q ∈ 𝒟` (`[Nonempty ι]`) has a unique dyadic parent `P ∈ 𝒟` satisfying
`Q ∈ dyadicGen 1 P`. -/
theorem IsDyadicLattice.existsUnique_parent [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) :
    ∃! P, P ∈ 𝒟 ∧ Q ∈ dyadicGen 1 P := by
  have hQ_cube := h𝒟.isAxisCube hQ
  let y : ι → ℝ := fun i ↦ cubeCorner Q i - 1
  obtain ⟨B, hB, hyB⟩ := h𝒟.dl3 (isCompact_singleton (x := y))
  obtain ⟨A, hA, hQA, hBA⟩ := h𝒟.dl2 hQ hB
  obtain ⟨j, hjQA⟩ := mem_dyadicSubtree.1 hQA
  have hj_pos : 1 ≤ j := by
    by_contra! hj0
    rw [show j = 0 by omega, dyadicGen_zero_eq_singleton (h𝒟.isAxisCube hA),
      Set.mem_singleton_iff] at hjQA
    have hyQ : y ∈ Q := hjQA ▸ subset_of_mem_dyadicSubtree hBA (hyB rfl)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [hQ_cube.eq_axisCube, mem_axisCube] at hyQ
    have hbad := (hyQ i₀).1; dsimp [y] at hbad; linarith
  obtain ⟨P, hPA, hQP⟩ := exists_parent_of_mem_dyadicGen hj_pos hjQA
  have hP𝒟 : P ∈ 𝒟 := h𝒟.dl1 hA (dyadicGen_subset_dyadicSubtree _ A hPA)
  refine ⟨P, ⟨hP𝒟, hQP⟩, ?_⟩
  rintro P' ⟨hP'𝒟, hQP'⟩
  obtain ⟨C, hC, hP'C, hPC⟩ := h𝒟.dl2 hP'𝒟 hP𝒟
  obtain ⟨k₁, hk₁⟩ := mem_dyadicSubtree.1 hP'C; obtain ⟨k₂, hk₂⟩ := mem_dyadicSubtree.1 hPC
  have hQC₁ : Q ∈ dyadicGen (1 + k₁) C := mem_dyadicGen_add_of_mem_dyadicGen hQP' hk₁
  have hQC₂ : Q ∈ dyadicGen (1 + k₂) C := mem_dyadicGen_add_of_mem_dyadicGen hQP hk₂
  have hk_eq : k₁ = k₂ := by
    have hC_pos := (h𝒟.isAxisCube hC).cubeSideLen_pos
    have hdiv_eq : cubeSideLen C / (2 : ℝ) ^ (1 + k₁) = cubeSideLen C / (2 : ℝ) ^ (1 + k₂) :=
      (cubeSideLen_of_mem_dyadicGen hQC₁).symm.trans (cubeSideLen_of_mem_dyadicGen hQC₂)
    rw [div_eq_div_iff (by positivity) (by positivity)] at hdiv_eq
    have hpow_eq : (2 : ℝ) ^ (1 + k₁) = (2 : ℝ) ^ (1 + k₂) :=
      mul_left_cancel₀ hC_pos.ne' hdiv_eq.symm
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exfalso; linarith [pow_lt_pow_right₀ (one_lt_two (α := ℝ)) (Nat.add_lt_add_left hlt 1)]
    · exact heq
    · exfalso; linarith [pow_lt_pow_right₀ (one_lt_two (α := ℝ)) (Nat.add_lt_add_left hgt 1)]
  subst hk_eq
  obtain ⟨x, hx⟩ := hQ_cube.nonempty; by_contra hne
  exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicGen k₁ C hk₁ hk₂ hne)
    (subset_of_mem_dyadicGen hQP' hx) (subset_of_mem_dyadicGen hQP hx)

/-- The unique dyadic parent of `Q` in `𝒟` (`P ∈ 𝒟` with `Q ∈ dyadicGen 1 P`), defaulting to `Q`. -/
noncomputable def parentCube (𝒟 : Set (Set (ι → ℝ))) (Q : Set (ι → ℝ)) : Set (ι → ℝ) :=
  @dite _ (∃ P, P ∈ 𝒟 ∧ Q ∈ dyadicGen 1 P) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ Q)

lemma parentCube_def (𝒟 : Set (Set (ι → ℝ))) (Q : Set (ι → ℝ)) : parentCube 𝒟 Q =
    @dite _ (∃ P, P ∈ 𝒟 ∧ Q ∈ dyadicGen 1 P) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ Q) := rfl

/-- The dyadic parent of `Q ∈ 𝒟` belongs to `𝒟`. -/
theorem IsDyadicLattice.parentCube_mem [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) : parentCube 𝒟 Q ∈ 𝒟 := by
  have hex := (h𝒟.existsUnique_parent hQ).exists
  rw [parentCube_def, dite_eq_left hex]; exact hex.choose_spec.1

/-- Every `Q ∈ 𝒟` is a generation-`1` dyadic child of `parentCube 𝒟 Q`. -/
theorem IsDyadicLattice.mem_dyadicGen_one_parentCube [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) :
    Q ∈ dyadicGen 1 (parentCube 𝒟 Q) := by
  have hex := (h𝒟.existsUnique_parent hQ).exists
  rw [parentCube_def, dite_eq_left hex]; exact hex.choose_spec.2

/-- Uniqueness characterization: if `P ∈ 𝒟` and `Q ∈ dyadicGen 1 P`, then `parentCube 𝒟 Q = P`. -/
theorem IsDyadicLattice.parentCube_eq_of_mem_dyadicGen_one [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q P : Set (ι → ℝ)} (hP : P ∈ 𝒟) (hQP : Q ∈ dyadicGen 1 P) :
    parentCube 𝒟 Q = P := by
  have hQ : Q ∈ 𝒟 := h𝒟.dl1 hP (dyadicGen_subset_dyadicSubtree 1 P hQP)
  exact (h𝒟.existsUnique_parent hQ).unique
    ⟨h𝒟.parentCube_mem hQ, h𝒟.mem_dyadicGen_one_parentCube hQ⟩ ⟨hP, hQP⟩

/-- The side length of `parentCube 𝒟 Q` is twice the side length of `Q`. -/
theorem IsDyadicLattice.cubeSideLen_parentCube [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) :
    cubeSideLen (parentCube 𝒟 Q) = 2 * cubeSideLen Q := by
  have h := cubeSideLen_of_mem_dyadicGen (h𝒟.mem_dyadicGen_one_parentCube hQ)
  rw [pow_one] at h; linarith

/-- Every `Q ∈ 𝒟` is strictly contained in `parentCube 𝒟 Q`. -/
theorem IsDyadicLattice.ssubset_parentCube [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) : Q ⊂ parentCube 𝒟 Q := by
  refine ssubset_iff_subset_ne.2 ⟨subset_of_mem_dyadicGen (h𝒟.mem_dyadicGen_one_parentCube hQ),
    fun heq ↦ ?_⟩
  have hlen := h𝒟.cubeSideLen_parentCube hQ
  rw [← heq] at hlen; linarith [(h𝒟.isAxisCube hQ).cubeSideLen_pos]

/-- The Lebesgue measure of `parentCube 𝒟 Q` is `2 ^ |ι| * volume Q`. -/
theorem IsDyadicLattice.volume_parentCube [Fintype ι] [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) :
    volume (parentCube 𝒟 Q) = (2 : ℝ≥0∞) ^ Fintype.card ι * volume Q := by
  simpa using (mul_volume_of_mem_dyadicGen (h𝒟.mem_dyadicGen_one_parentCube hQ)).symm

/-- Iterating `parentCube 𝒟` `n` times from `Q ∈ 𝒟` stays in `𝒟`. -/
theorem IsDyadicLattice.iterate_parentCube_mem [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) (n : ℕ) :
    (parentCube 𝒟)^[n] Q ∈ 𝒟 := by
  induction n with
  | zero => exact hQ
  | succ _ ih => rw [Function.iterate_succ_apply']; exact h𝒟.parentCube_mem ih

/-- Every `Q ∈ 𝒟` belongs to `dyadicGen n ((parentCube 𝒟)^[n] Q)`. -/
theorem IsDyadicLattice.mem_dyadicGen_iterate_parentCube [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) (n : ℕ) :
    Q ∈ dyadicGen n ((parentCube 𝒟)^[n] Q) := by
  induction n with
  | zero => exact self_mem_dyadicGen_zero (h𝒟.isAxisCube hQ)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mem_dyadicGen_add_of_mem_dyadicGen ih
      (h𝒟.mem_dyadicGen_one_parentCube (h𝒟.iterate_parentCube_mem hQ n))

/-- If `R ∈ 𝒟` and `Q ∈ dyadicGen n R`, then `(parentCube 𝒟)^[n] Q = R`. -/
theorem IsDyadicLattice.iterate_parentCube_eq_of_mem_dyadicGen [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {Q R : Set (ι → ℝ)} {n : ℕ}
    (hR : R ∈ 𝒟) (hQR : Q ∈ dyadicGen n R) : (parentCube 𝒟)^[n] Q = R := by
  induction n generalizing Q with
  | zero =>
    rw [dyadicGen_zero_eq_singleton (h𝒟.isAxisCube hR), Set.mem_singleton_iff] at hQR; exact hQR
  | succ n ih =>
    obtain ⟨P, hPR, hQP⟩ := exists_parent_of_mem_dyadicGen (Nat.succ_pos n) hQR
    have hP𝒟 : P ∈ 𝒟 := h𝒟.dl1 hR (dyadicGen_subset_dyadicSubtree n R hPR)
    rw [Function.iterate_succ_apply, h𝒟.parentCube_eq_of_mem_dyadicGen_one hP𝒟 hQP]
    exact ih hPR

/-- For `Q, R ∈ 𝒟` (`[Nonempty ι]`), `Q ⊆ R` holds iff `R` is an iterated dyadic parent of `Q`. -/
theorem IsDyadicLattice.subset_iff_exists_iterate_parentCube [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {Q R : Set (ι → ℝ)}
    (hQ : Q ∈ 𝒟) (hR : R ∈ 𝒟) : Q ⊆ R ↔ ∃ n : ℕ, (parentCube 𝒟)^[n] Q = R := by
  rw [h𝒟.subset_iff_mem_dyadicSubtree hQ hR, mem_dyadicSubtree]
  exact exists_congr fun n ↦ ⟨h𝒟.iterate_parentCube_eq_of_mem_dyadicGen hR,
    fun h ↦ h ▸ h𝒟.mem_dyadicGen_iterate_parentCube hQ n⟩

/-- Every Lerner–Nazarov dyadic lattice on `ι → ℝ` (`[Finite ι] [Nonempty ι]`) is countable. -/
theorem IsDyadicLattice.countable [Finite ι] [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) : 𝒟.Countable := by
  obtain ⟨R₀, hR₀⟩ := h𝒟.nonempty
  refine Set.Countable.mono (s₂ := ⋃ n : ℕ, dyadicSubtree ((parentCube 𝒟)^[n] R₀))
    (fun Q hQ ↦ ?_) (Set.countable_iUnion fun _ ↦ countable_dyadicSubtree _)
  obtain ⟨A, hA, hQA, hR₀A⟩ := h𝒟.dl2 hQ hR₀
  obtain ⟨n, hn⟩ := (h𝒟.subset_iff_exists_iterate_parentCube hR₀ hA).1
    (subset_of_mem_dyadicSubtree hR₀A)
  exact Set.mem_iUnion.2 ⟨n, hn ▸ hQA⟩

/-- Closure of a Lerner–Nazarov dyadic lattice under integer-multiple shifts: for any `Q ∈ 𝒟` and
`v : ι → ℤ`, shifting `Q` by `i ↦ v i * cubeSideLen Q` stays in `𝒟`. -/
theorem IsDyadicLattice.axisCube_int_shift_mem [Nonempty ι] {𝒟 : Set (Set (ι → ℝ))}
    (h𝒟 : IsDyadicLattice 𝒟) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒟) (v : ι → ℤ) :
    axisCube (fun i ↦ cubeCorner Q i + (v i : ℝ) * cubeSideLen Q) (cubeSideLen Q) ∈ 𝒟 := by
  have hQ_cube := h𝒟.isAxisCube hQ
  let c := cubeCorner Q; let L := cubeSideLen Q
  have hL : 0 < L := hQ_cube.cubeSideLen_pos
  let c_v : ι → ℝ := fun i ↦ c i + (v i : ℝ) * L
  obtain ⟨B, hB, hc_vB⟩ := h𝒟.dl3 (isCompact_singleton (x := c_v))
  obtain ⟨A, hA, hQA, hBA⟩ := h𝒟.dl2 hQ hB
  have hc_vA : c_v ∈ A := subset_of_mem_dyadicSubtree hBA (hc_vB rfl)
  obtain ⟨j, hjQA⟩ := mem_dyadicSubtree.1 hQA
  have hA_cube := h𝒟.isAxisCube hA
  rw [dyadicGen_of_isAxisCube hA_cube] at hjQA; obtain ⟨m, hm⟩ := hjQA
  have hstep : 0 < cubeSideLen A / 2 ^ j := div_pos hA_cube.cubeSideLen_pos (by positivity)
  have hQ_eq : axisCube c L =
      axisCube (fun i ↦ cubeCorner A i + (m i : ℝ) * (cubeSideLen A / 2 ^ j))
        (cubeSideLen A / 2 ^ j) := by rw [← hQ_cube.eq_axisCube, ← hm, dyadicSubcube_def]
  obtain ⟨hc_eq, hL_eq⟩ := (axisCube_eq_axisCube_iff hL hstep).1 hQ_eq
  have hLA : cubeSideLen A = ((2 ^ j : ℕ) : ℝ) * L := by
    rw [hL_eq, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  rw [hA_cube.eq_axisCube, mem_axisCube] at hc_vA
  have hmv_bounds : ∀ i, 0 ≤ ((m i : ℕ) : ℤ) + v i ∧ ((m i : ℕ) : ℤ) + v i < (2 ^ j : ℕ) := by
    intro i; obtain ⟨hlo, hhi⟩ := hc_vA i
    have hcv_i : c_v i = cubeCorner A i + (((m i : ℕ) : ℤ) + v i : ℝ) * L := by
      have hci := congrFun hc_eq i; dsimp [c_v]; rw [hci, ← hL_eq]; push_cast; ring
    rw [hcv_i] at hlo hhi; rw [hLA] at hhi
    have hr_lo : (0 : ℝ) ≤ (((m i : ℕ) : ℤ) + v i : ℝ) := by nlinarith
    have hr_hi : (((m i : ℕ) : ℤ) + v i : ℝ) < ((2 ^ j : ℕ) : ℝ) := by nlinarith
    exact ⟨by exact_mod_cast hr_lo, by exact_mod_cast hr_hi⟩
  let m_v : ι → Fin (2 ^ j) := fun i ↦
    ⟨(((m i : ℕ) : ℤ) + v i).toNat, by obtain ⟨_, _⟩ := hmv_bounds i; omega⟩
  have hQv_mem : axisCube c_v L ∈ dyadicGen j A := by
    rw [dyadicGen_of_isAxisCube hA_cube]; refine ⟨m_v, ?_⟩
    rw [dyadicSubcube_def, ← hL_eq]; congr 1; ext i
    have hci := congrFun hc_eq i
    have hcast : ((m_v i : ℕ) : ℝ) = (((m i : ℕ) : ℤ) + v i : ℝ) := by
      change ((((m i : ℕ) : ℤ) + v i).toNat : ℝ) = _
      exact_mod_cast Int.toNat_of_nonneg (hmv_bounds i).1
    dsimp [c_v]; rw [hcast, hci, ← hL_eq]; push_cast; ring
  exact h𝒟.dl1 hA (dyadicGen_subset_dyadicSubtree j A hQv_mem)

end DyadicLattices

/-! ### Section 4: Existence of Shifted Dyadic Lattices and Sharpness -/

section ShiftedDyadicLattice

/-- One-dimensional left endpoints of the alternating shifted root cubes: `altLeft 0 = 0` and
`altLeft (n + 1) = altLeft n - 2 ^ n` for even `n`, `altLeft n` for odd `n`. -/
noncomputable def altLeft : ℕ → ℝ
  | 0 => 0
  | n + 1 => if Even n then altLeft n - (2 : ℝ) ^ n else altLeft n

lemma altLeft_def : ∀ n : ℕ, altLeft n = match n with
    | 0 => 0
    | k + 1 => if Even k then altLeft k - (2 : ℝ) ^ k else altLeft k
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] theorem altLeft_zero : altLeft 0 = 0 := rfl

@[simp, grind =] theorem altLeft_succ (n : ℕ) :
    altLeft (n + 1) = if Even n then altLeft n - (2 : ℝ) ^ n else altLeft n := rfl

/-- The `n`-th alternating root cube `∏ _, [altLeft n, altLeft n + 2 ^ n)` in `ι → ℝ`. -/
noncomputable def altRootCube (ι : Type*) (n : ℕ) : Set (ι → ℝ) :=
  axisCube (fun _ : ι ↦ altLeft n) ((2 : ℝ) ^ n)

lemma altRootCube_def (ι : Type*) (n : ℕ) :
    altRootCube ι n = axisCube (fun _ : ι ↦ altLeft n) ((2 : ℝ) ^ n) := rfl

/-- Every alternating root cube is a positive-side axis-aligned cube. -/
theorem isAxisCube_altRootCube (ι : Type*) (n : ℕ) : IsAxisCube (altRootCube ι n) :=
  isAxisCube_axisCube (by positivity)

/-- Each `altRootCube ι n` is a generation-`1` dyadic child of `altRootCube ι (n + 1)`. -/
theorem altRootCube_mem_dyadicGen_one (ι : Type*) (n : ℕ) :
    altRootCube ι n ∈ dyadicGen 1 (altRootCube ι (n + 1)) := by
  rw [altRootCube_def, altRootCube_def, dyadicGen_axisCube (by positivity)]
  have hstep : (2 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (1 : ℕ) = (2 : ℝ) ^ n := by
    rw [pow_succ, pow_one, mul_div_cancel_right₀ _ two_ne_zero]
  by_cases hn : Even n
  · refine ⟨fun _ ↦ ⟨1, by omega⟩, ?_⟩
    rw [dyadicSubcube_def, hstep]; congr 1; ext _; simp [altLeft_succ, hn]
  · refine ⟨fun _ ↦ ⟨0, by omega⟩, ?_⟩
    rw [dyadicSubcube_def, hstep]; congr 1; ext _; simp [altLeft_succ, hn]

private lemma altRootCube_mem_dyadicSubtree_of_le {ι : Type*} {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) : altRootCube ι n₁ ∈ dyadicSubtree (altRootCube ι n₂) := by
  induction n₂, h using Nat.le_induction with
  | base => exact self_mem_dyadicSubtree (isAxisCube_altRootCube ι n₁)
  | succ k _ ih =>
    exact mem_dyadicSubtree_trans ih
      (dyadicGen_subset_dyadicSubtree 1 _ (altRootCube_mem_dyadicGen_one ι k))

private lemma altLeft_even_bounds (m : ℕ) :
    altLeft (2 * m) ≤ -(m : ℝ) ∧ (m : ℝ) + 1 ≤ altLeft (2 * m) + (2 : ℝ) ^ (2 * m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := by rintro ⟨l, hl⟩; omega
    have hstep : altLeft (2 * (m + 1)) = altLeft (2 * m) - (2 : ℝ) ^ (2 * m) := by
      change altLeft (2 * m + 1 + 1) = _
      rw [altLeft_succ, ite_eq_right hodd, altLeft_succ, ite_eq_left hev]
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ one_le_two
    have hpow4 : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
    rw [hstep, hpow4]; push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- The alternating shifted dyadic lattice on `ι → ℝ`, formed by all dyadic subcubes of the
alternating root cubes `altRootCube ι n`. -/
noncomputable def altDyadicLattice (ι : Type*) : Set (Set (ι → ℝ)) :=
  ⋃ n : ℕ, dyadicSubtree (axisCube (fun _ : ι ↦ altLeft n) ((2 : ℝ) ^ n))

lemma altDyadicLattice_def (ι : Type*) : altDyadicLattice ι =
    ⋃ n : ℕ, dyadicSubtree (axisCube (fun _ : ι ↦ altLeft n) ((2 : ℝ) ^ n)) := rfl

@[simp, grind =] theorem mem_altDyadicLattice {ι : Type*} {Q : Set (ι → ℝ)} :
    Q ∈ altDyadicLattice ι ↔ ∃ n : ℕ, Q ∈ dyadicSubtree (altRootCube ι n) := Set.mem_iUnion

/-- On any finite coordinate type `[Finite ι]`, `altDyadicLattice ι` is a Lerner–Nazarov
dyadic lattice. -/
theorem isDyadicLattice_altDyadicLattice {ι : Type*} [Finite ι] :
    IsDyadicLattice (altDyadicLattice ι) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q hQ; obtain ⟨n, hn⟩ := mem_altDyadicLattice.1 hQ
    exact IsAxisCube.of_mem_dyadicSubtree hn
  · intro Q hQ Q' hQ'; obtain ⟨n, hn⟩ := mem_altDyadicLattice.1 hQ
    exact mem_altDyadicLattice.2 ⟨n, mem_dyadicSubtree_trans hQ' hn⟩
  · intro Q₁ hQ₁ Q₂ hQ₂
    obtain ⟨n₁, hn₁⟩ := mem_altDyadicLattice.1 hQ₁
    obtain ⟨n₂, hn₂⟩ := mem_altDyadicLattice.1 hQ₂
    let N := max n₁ n₂
    refine ⟨altRootCube ι N, mem_altDyadicLattice.2
      ⟨N, self_mem_dyadicSubtree (isAxisCube_altRootCube ι N)⟩,
      mem_dyadicSubtree_trans hn₁ (altRootCube_mem_dyadicSubtree_of_le (le_max_left _ _)),
      mem_dyadicSubtree_trans hn₂ (altRootCube_mem_dyadicSubtree_of_le (le_max_right _ _))⟩
  · cases nonempty_fintype ι; intro K hK
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    obtain ⟨m, hm⟩ := exists_nat_gt (max C 0)
    have hCm : C < (m : ℝ) := (le_max_left C 0).trans_lt hm
    obtain ⟨hlo, hhi⟩ := altLeft_even_bounds m
    refine ⟨altRootCube ι (2 * m), mem_altDyadicLattice.2
      ⟨2 * m, self_mem_dyadicSubtree (isAxisCube_altRootCube ι (2 * m))⟩, fun x hx ↦ ?_⟩
    rw [altRootCube_def, mem_axisCube]; intro i
    have hxi : |x i| < (m : ℝ) := by
      calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := norm_le_pi_norm x i
        _ ≤ C := hC x hx
        _ < (m : ℝ) := hCm
    rw [abs_lt] at hxi; exact ⟨by linarith, by linarith⟩

/-- Sharpness: when `ι` is nonempty, the standard origin-anchored dyadic grid
`{TauCeti.dyadicCube k m | k, m}` is not a Lerner–Nazarov dyadic lattice because no single standard
dyadic cube covers the compact box `[-1, 1]^ι`. -/
theorem not_isDyadicLattice_standardDyadicCubes {ι : Type*} [Nonempty ι] :
    ¬ IsDyadicLattice {Q : Set (ι → ℝ) | ∃ (k : ℤ) (m : ι → ℤ), Q = TauCeti.dyadicCube k m} := by
  intro h𝒟
  obtain ⟨Q, ⟨k, m, rfl⟩, hsub⟩ :=
    h𝒟.dl3 (isCompact_univ_pi fun (_ : ι) ↦ isCompact_Icc (a := -1) (b := 1))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0_mem : (0 : ι → ℝ) ∈ TauCeti.dyadicCube k m :=
    hsub fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hneg_mem : (fun _ : ι ↦ (-1 : ℝ)) ∈ TauCeti.dyadicCube k m :=
    hsub fun _ _ ↦ ⟨le_rfl, by norm_num⟩
  rw [TauCeti.dyadicCube_eq_pi] at h0_mem hneg_mem
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hneg_lo : (m i₀ : ℝ) * (2 : ℝ) ^ k ≤ -1 := (hneg_mem i₀ (Set.mem_univ i₀)).1
  have h0_hi : (0 : ℝ) < ((m i₀ : ℝ) + 1) * (2 : ℝ) ^ k := (h0_mem i₀ (Set.mem_univ i₀)).2
  have hm_neg : m i₀ < 0 := by
    have hmr : (m i₀ : ℝ) < 0 := by nlinarith
    exact_mod_cast hmr
  have hm1 : (m i₀ : ℝ) + 1 ≤ 0 := by
    have hmi : m i₀ + 1 ≤ 0 := by omega
    exact_mod_cast hmi
  linarith [mul_nonpos_of_nonpos_of_nonneg hm1 h2.le]

end ShiftedDyadicLattice

end MeasureTheory
