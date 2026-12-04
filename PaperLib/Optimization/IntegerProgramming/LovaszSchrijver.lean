module

public import PaperLib.Optimization.IntegerProgramming.BitPrecision.Symmetry
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Lovász–Schrijver Lift-and-Project Closures, Cook–Dash Face Preservation, and Orbit Barycenters

Reusable optimization infrastructure for the Balas–Ceria–Cornuéjols and Lovász–Schrijver
lift-and-project hierarchies over `ℝ`, Cook–Dash single-face integrality preservation, and
permutation-group orbit barycenters:

- **Coordinate slices and Balas–Ceria–Cornuéjols steps**: `Optimization.coordSlice`,
  `Optimization.bccStep`, convexity, monotonicity, inclusion in convex sets, and the exact
  convex-combination decomposition `Optimization.mem_bccStep_iff_of_convex`.
- **Lift-and-project closures**: `Optimization.ls0Closure` and `Optimization.ls0Iter`, proving
  unconditional convexity, unit-hypercube containment, monotonicity, antitone nesting on convex
  sets, and containment of `integerHull P` for subsets of `[0, 1]^ι`.
- **Homogenized cone and matrix lift-and-project closures**: `Optimization.homogCone`,
  `Optimization.IsLS0Matrix`, `Optimization.ls0MatrixClosure`, `Optimization.lsClosure`, and
  `Optimization.lsIter`, establishing `ls0MatrixClosure P ⊆ ls0Closure P` unconditionally,
  `ls0Closure P = ls0MatrixClosure P` for convex `P`, and convexity, symmetry preservation, and
  `integerHull P ⊆ lsIter k P`.
- **Cook–Dash single-face integrality preservation and finite rank**:
  `Optimization.ls0Closure_inter_coordSlice_eq`, `Optimization.ls0Iter_inter_coordSlice_eq`,
  `Optimization.exists_coordSlice_of_mem_ls0Closure`, `Optimization.ls0Iter_card_eq_integerHull`,
  and `Optimization.lsIter_card_eq_integerHull`.
- **Permutation invariance and Reynolds orbit barycenters**: `PaperLib.Optimization.permVec` (from
  `PaperLib.Optimization.IntegerProgramming.BitPrecision.Symmetry`) compatibility with addition,
  scaling, and convex hulls, preservation of `ls0Closure`, `lsClosure`, `ls0Iter`, and `lsIter`,
  and `Optimization.orbitBarycenter` with fixed-point intersection equivalence
  `Optimization.nonempty_inter_fixed_iff_of_permInvariant`.
- **Nontrivial `Fin 2 → ℝ` witnesses**: positive membership and strict separation between
  `integerHull`, `lsClosure`, `ls0Closure`, and `P`, together with finite-step collapse and
  symmetric barycenter computation.

## Main declarations

- `Optimization.coordSlice`, `Optimization.bccStep`, `Optimization.mem_bccStep_iff_of_convex`
- `Optimization.ls0Closure`, `Optimization.ls0Iter`, `Optimization.integerHull_subset_ls0Closure`,
  `Optimization.integerHull_subset_ls0Iter`
- `Optimization.homogCone`, `Optimization.IsLS0Matrix`, `Optimization.ls0MatrixClosure`,
  `Optimization.lsClosure`, `Optimization.lsIter`,
  `Optimization.ls0MatrixClosure_subset_ls0Closure`, `Optimization.ls0Closure_eq_ls0MatrixClosure`
- `Optimization.ls0Closure_inter_coordSlice_eq`, `Optimization.ls0Iter_inter_coordSlice_eq`,
  `Optimization.ls0Iter_succ_inter_coordSlice_eq`,
  `Optimization.exists_coordSlice_of_mem_ls0Closure`,
  `Optimization.ls0Iter_card_eq_integerHull`, `Optimization.lsIter_card_eq_integerHull`
- `Optimization.permVec_mem_ls0Closure`, `Optimization.permVec_mem_lsClosure`,
  `Optimization.permVec_mem_ls0Iter`, `Optimization.permVec_mem_lsIter`,
  `Optimization.orbitBarycenter`, `Optimization.orbitBarycenter_mem_of_convex`,
  `Optimization.permVec_orbitBarycenter_eq`,
  `Optimization.nonempty_inter_fixed_iff_of_permInvariant`
- `Optimization.ls_fin2_closure_witness`,
  `Optimization.ls_fin2_lsClosure_strict_subset_ls0Closure`
-/

public section

open Set PaperLib.Optimization
open scoped Matrix

namespace Optimization

section Helpers

private lemma mem_convexHull_pos_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ (α : Type) (_ : Fintype α) (S : Finset α) (w : α → ℝ) (z : α → E),
      (∀ a ∈ S, 0 < w a) ∧ ∑ a ∈ S, w a = 1 ∧ (∀ a ∈ S, z a ∈ s) ∧ ∑ a ∈ S, w a • z a = x := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hx
  rcases hx with ⟨α, _, w, z, hw₀, hw₁, hz, hsum⟩
  let S : Finset α := Finset.univ.filter fun a ↦ 0 < w a
  refine ⟨α, inferInstance, S, w, z, fun a ha ↦ (Finset.mem_filter.mp ha).2, ?_,
    fun a _ ↦ hz a, ?_⟩
  · rw [← hw₁]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haS
    exact le_antisymm haS (hw₀ a)
  · rw [← hsum]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haS
    rw [le_antisymm haS (hw₀ a), zero_smul]

end Helpers

/-! ### 1. Coordinate slices and Balas–Ceria–Cornuéjols step -/

section CoordSliceAndBCC

variable {ι : Type*}

/-- Coordinate slice `P ∩ {x | x i = c}` of `P : Set (ι → ℝ)` at coordinate `i` and value `c`. -/
def coordSlice (P : Set (ι → ℝ)) (i : ι) (c : ℝ) : Set (ι → ℝ) := P ∩ {x | x i = c}

/-- Definitional equality for `Optimization.coordSlice`. -/
lemma coordSlice_def (P : Set (ι → ℝ)) (i : ι) (c : ℝ) :
    coordSlice P i c = P ∩ {x | x i = c} := by rfl

/-- Membership characterization for `Optimization.coordSlice`. -/
@[simp, grind =]
lemma mem_coordSlice_iff {P : Set (ι → ℝ)} {i : ι} {c : ℝ} {x : ι → ℝ} :
    x ∈ coordSlice P i c ↔ x ∈ P ∧ x i = c := by exact Iff.rfl

/-- Every coordinate slice of `P` is contained in `P`. -/
theorem coordSlice_subset (P : Set (ι → ℝ)) (i : ι) (c : ℝ) :
    coordSlice P i c ⊆ P := by exact Set.inter_subset_left

/-- `coordSlice` is monotone in the ambient set `P`. -/
theorem coordSlice_mono {P Q : Set (ι → ℝ)} (h : P ⊆ Q) (i : ι) (c : ℝ) :
    coordSlice P i c ⊆ coordSlice Q i c := by exact Set.inter_subset_inter_left _ h

/-- The coordinate slice of `∅` is `∅`. -/
@[simp]
lemma coordSlice_empty (i : ι) (c : ℝ) :
    coordSlice (∅ : Set (ι → ℝ)) i c = ∅ := by exact Set.empty_inter _

/-- Every coordinate slice of a convex set is convex. -/
theorem convex_coordSlice {P : Set (ι → ℝ)} (hP : Convex ℝ P) (i : ι) (c : ℝ) :
    Convex ℝ (coordSlice P i c) := by
  intro x hx y hy a b ha hb hab
  rw [mem_coordSlice_iff] at hx hy ⊢
  refine ⟨hP hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2]
  calc a * c + b * c = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

/-- Balas–Ceria–Cornuéjols step on coordinate `i`: convex hull of `coordSlice P i 0 ∪
coordSlice P i 1`. -/
def bccStep (i : ι) (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  convexHull ℝ (coordSlice P i 0 ∪ coordSlice P i 1)

/-- Definitional equality for `Optimization.bccStep`. -/
lemma bccStep_def (i : ι) (P : Set (ι → ℝ)) :
    bccStep i P = convexHull ℝ (coordSlice P i 0 ∪ coordSlice P i 1) := by rfl

/-- Membership characterization for `Optimization.bccStep`. -/
@[simp, grind =]
lemma mem_bccStep_iff {i : ι} {P : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ bccStep i P ↔ x ∈ convexHull ℝ (coordSlice P i 0 ∪ coordSlice P i 1) := by exact Iff.rfl

/-- `bccStep i` is monotone with respect to set inclusion. -/
theorem bccStep_mono (i : ι) {P Q : Set (ι → ℝ)} (h : P ⊆ Q) :
    bccStep i P ⊆ bccStep i Q := by
  exact convexHull_mono (Set.union_subset_union (coordSlice_mono h i 0) (coordSlice_mono h i 1))

/-- The Balas–Ceria–Cornuéjols step of `∅` is `∅`. -/
@[simp]
lemma bccStep_empty (i : ι) : bccStep i (∅ : Set (ι → ℝ)) = ∅ := by simp [bccStep_def]

/-- `bccStep i P` is always convex. -/
theorem convex_bccStep (i : ι) (P : Set (ι → ℝ)) : Convex ℝ (bccStep i P) := by
  exact convex_convexHull ℝ _

/-- The `0`-slice of `P` at coordinate `i` is contained in `bccStep i P`. -/
theorem coordSlice_zero_subset_bccStep (i : ι) (P : Set (ι → ℝ)) :
    coordSlice P i 0 ⊆ bccStep i P := by
  exact Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)

/-- The `1`-slice of `P` at coordinate `i` is contained in `bccStep i P`. -/
theorem coordSlice_one_subset_bccStep (i : ι) (P : Set (ι → ℝ)) :
    coordSlice P i 1 ⊆ bccStep i P := by
  exact Set.Subset.trans Set.subset_union_right (subset_convexHull ℝ _)

/-- For convex `P`, `bccStep i P` is contained in `P`. -/
theorem bccStep_subset_of_convex (i : ι) {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    bccStep i P ⊆ P := by
  exact convexHull_min (Set.union_subset (coordSlice_subset P i 0) (coordSlice_subset P i 1)) hP

/-- Any point in `bccStep i P` has its `i`-th coordinate in `[0, 1]`. -/
theorem mem_bccStep_unit_interval {i : ι} {P : Set (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ bccStep i P) :
    0 ≤ x i ∧ x i ≤ 1 := by
  have hConv : Convex ℝ {y : ι → ℝ | 0 ≤ y i ∧ y i ≤ 1} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    exact ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1), by nlinarith⟩
  have hSub : coordSlice P i 0 ∪ coordSlice P i 1 ⊆ {y : ι → ℝ | 0 ≤ y i ∧ y i ≤ 1} := by
    rintro y (hy | hy)
    · simp only [Set.mem_ofPred_eq, (mem_coordSlice_iff.mp hy).2]; exact ⟨le_rfl, zero_le_one⟩
    · simp only [Set.mem_ofPred_eq, (mem_coordSlice_iff.mp hy).2]; exact ⟨zero_le_one, le_rfl⟩
  exact convexHull_min hSub hConv (mem_bccStep_iff.mp hx)

/-- Exact convex-combination decomposition of `bccStep i P` when `P` is convex. -/
theorem mem_bccStep_iff_of_convex {i : ι} {P : Set (ι → ℝ)} (hP : Convex ℝ P) {x : ι → ℝ} :
    x ∈ bccStep i P ↔
      x ∈ coordSlice P i 0 ∨ x ∈ coordSlice P i 1 ∨
        (x i ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∃ x₀ ∈ coordSlice P i 0, ∃ x₁ ∈ coordSlice P i 1,
            x = (1 - x i) • x₀ + x i • x₁) := by
  classical
  constructor
  · intro hx
    obtain ⟨α, _, S, w, z, hw_pos, hSumS, hz, hVecS⟩ :=
      mem_convexHull_pos_weights (mem_bccStep_iff.mp hx)
    have hw₀ : ∀ a ∈ S, 0 ≤ w a := fun a ha ↦ (hw_pos a ha).le
    let S₀ : Finset α := S.filter fun a ↦ z a i = 0
    let S₁ : Finset α := S.filter fun a ↦ z a i = 1
    have hS_sub : ∀ a ∈ S, z a i = 0 ∨ z a i = 1 := fun a ha ↦ by
      rcases hz a ha with h0 | h1
      · exact Or.inl (mem_coordSlice_iff.mp h0).2
      · exact Or.inr (mem_coordSlice_iff.mp h1).2
    have hS_union : S₀ ∪ S₁ = S := by
      ext a; simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]
      exact ⟨by rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha,
        fun ha ↦ (hS_sub a ha).imp (fun h ↦ ⟨ha, h⟩) (fun h ↦ ⟨ha, h⟩)⟩
    have hDisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun a ha₀ ha₁ ↦ by
      linarith [(Finset.mem_filter.mp ha₀).2, (Finset.mem_filter.mp ha₁).2]
    let w₀ : ℝ := ∑ a ∈ S₀, w a
    let w₁ : ℝ := ∑ a ∈ S₁, w a
    have hw₀_nn : 0 ≤ w₀ := Finset.sum_nonneg fun a ha ↦ hw₀ a (Finset.filter_subset _ _ ha)
    have hw₁_nn : 0 ≤ w₁ := Finset.sum_nonneg fun a ha ↦ hw₀ a (Finset.filter_subset _ _ ha)
    have hw_sum : w₀ + w₁ = 1 := by rw [← Finset.sum_union hDisj, hS_union, hSumS]
    have hxi_eq : x i = w₁ := by
      rw [← hVecS, Finset.sum_apply, ← hS_union, Finset.sum_union hDisj]
      have hz0 : ∑ a ∈ S₀, (w a • z a) i = 0 := Finset.sum_eq_zero fun a ha ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, (Finset.mem_filter.mp ha).2, mul_zero]
      have hz1 : ∑ a ∈ S₁, (w a • z a) i = w₁ := Finset.sum_congr rfl fun a ha ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, (Finset.mem_filter.mp ha).2, mul_one]
      rw [hz0, zero_add, hz1]
    have hzS₀ : ∀ a ∈ S₀, z a ∈ coordSlice P i 0 := fun a ha ↦ by
      rcases hz a (Finset.filter_subset _ _ ha) with h0 | h1
      · exact h0
      · exfalso; linarith [(Finset.mem_filter.mp ha).2, (mem_coordSlice_iff.mp h1).2]
    have hzS₁ : ∀ a ∈ S₁, z a ∈ coordSlice P i 1 := fun a ha ↦ by
      rcases hz a (Finset.filter_subset _ _ ha) with h0 | h1
      · exfalso; linarith [(Finset.mem_filter.mp ha).2, (mem_coordSlice_iff.mp h0).2]
      · exact h1
    rcases hw₁_nn.eq_or_lt with hw₁0 | hw₁_pos
    · have hS₁_emp : S₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        have hle := Finset.single_le_sum (fun b hb ↦ hw₀ b (Finset.filter_subset _ _ hb)) ha
        linarith [hw_pos a (Finset.filter_subset _ _ ha), hw₁0]
      left; rw [← hVecS, ← hS_union, hS₁_emp, Finset.union_empty]
      exact (convex_coordSlice hP i 0).sum_mem (fun a ha ↦ hw₀ a (Finset.filter_subset _ _ ha))
        (by linarith) hzS₀
    · rcases hw₀_nn.eq_or_lt with hw₀0 | hw₀_pos
      · have hS₀_emp : S₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
          have hle := Finset.single_le_sum (fun b hb ↦ hw₀ b (Finset.filter_subset _ _ hb)) ha
          linarith [hw_pos a (Finset.filter_subset _ _ ha), hw₀0]
        right; left; rw [← hVecS, ← hS_union, hS₀_emp, Finset.empty_union]
        exact (convex_coordSlice hP i 1).sum_mem (fun a ha ↦ hw₀ a (Finset.filter_subset _ _ ha))
          (by linarith) hzS₁
      · right; right
        refine ⟨⟨by linarith, by linarith⟩, S₀.centerMass w z,
          (convex_coordSlice hP i 0).centerMass_mem
            (fun a ha ↦ hw₀ a (Finset.filter_subset _ _ ha)) hw₀_pos hzS₀,
          S₁.centerMass w z,
          (convex_coordSlice hP i 1).centerMass_mem
            (fun a ha ↦ hw₀ a (Finset.filter_subset _ _ ha)) hw₁_pos hzS₁, ?_⟩
        have hw₀_eq : w₀ = 1 - x i := by linarith
        rw [← hw₀_eq, hxi_eq, Finset.centerMass, Finset.centerMass, ← mul_smul, ← mul_smul,
          mul_inv_cancel₀ hw₀_pos.ne', mul_inv_cancel₀ hw₁_pos.ne', one_smul, one_smul,
          ← Finset.sum_union hDisj, hS_union, hVecS]
  · rintro (hx0 | hx1 | ⟨⟨h0, h1⟩, x₀, hx₀, x₁, hx₁, hx_eq⟩)
    · exact coordSlice_zero_subset_bccStep i P hx0
    · exact coordSlice_one_subset_bccStep i P hx1
    · rw [hx_eq]
      exact convex_bccStep i P (coordSlice_zero_subset_bccStep i P hx₀)
        (coordSlice_one_subset_bccStep i P hx₁) (sub_nonneg.mpr h1.le) h0.le
        (sub_add_cancel 1 (x i))

end CoordSliceAndBCC

/-! ### 2. Lift-and-project closures `ls0Closure` and `ls0Iter` -/

section LS0ClosureAndIter

variable {ι : Type*}

private lemma isBinaryVec_of_unit_of_intPoints {P : Set (ι → ℝ)}
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) {x : ι → ℝ} (hxP : x ∈ P) (hxZ : x ∈ intPoints ι) :
    IsBinaryVec x := by
  intro i
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ i
  have hz_bounds : 0 ≤ z ∧ z ≤ 1 := by exact_mod_cast (hz.symm ▸ hUnit x hxP i)
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl
  · left; simpa using hz.symm
  · right; simpa using hz.symm

/-- The Lovász–Schrijver `N₀` lift-and-project closure `⋂ i, bccStep i P`. -/
def ls0Closure (P : Set (ι → ℝ)) : Set (ι → ℝ) := ⋂ i : ι, bccStep i P

/-- Definitional equality for `Optimization.ls0Closure`. -/
lemma ls0Closure_def (P : Set (ι → ℝ)) : ls0Closure P = ⋂ i : ι, bccStep i P := by rfl

/-- Membership characterization for `Optimization.ls0Closure`. -/
@[simp, grind =]
lemma mem_ls0Closure_iff {P : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ ls0Closure P ↔ ∀ i : ι, x ∈ bccStep i P := by exact Set.mem_iInter

/-- `ls0Closure` is monotone with respect to set inclusion. -/
theorem ls0Closure_mono {P Q : Set (ι → ℝ)} (h : P ⊆ Q) : ls0Closure P ⊆ ls0Closure Q := by
  rw [ls0Closure_def, ls0Closure_def]
  exact Set.iInter_mono fun i ↦ bccStep_mono i h

/-- `ls0Closure P` is always convex. -/
theorem convex_ls0Closure (P : Set (ι → ℝ)) : Convex ℝ (ls0Closure P) := by
  rw [ls0Closure_def]; exact convex_iInter fun i ↦ convex_bccStep i P

/-- On a nonempty coordinate type, `ls0Closure P ⊆ P` whenever `P` is convex. -/
theorem ls0Closure_subset_of_convex [Nonempty ι] {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    ls0Closure P ⊆ P := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [ls0Closure_def]
  exact Set.Subset.trans (Set.iInter_subset _ i) (bccStep_subset_of_convex i hP)

/-- On a nonempty coordinate type, `ls0Closure ∅ = ∅`. -/
@[simp]
lemma ls0Closure_empty [Nonempty ι] : ls0Closure (∅ : Set (ι → ℝ)) = ∅ := by
  obtain ⟨i⟩ := ‹Nonempty ι›; ext x; simp

/-- Every point in `ls0Closure P` belongs to the unit hypercube `[0, 1]^ι`. -/
theorem isUnitIntervalVec_of_mem_ls0Closure {P : Set (ι → ℝ)} {x : ι → ℝ}
    (hx : x ∈ ls0Closure P) : IsUnitIntervalVec x :=
  fun i ↦ mem_bccStep_unit_interval (mem_ls0Closure_iff.mp hx i)

/-- Every binary point of `P` belongs to `ls0Closure P`. -/
theorem inter_binary_subset_ls0Closure (P : Set (ι → ℝ)) :
    P ∩ {x | IsBinaryVec x} ⊆ ls0Closure P := by
  rintro x ⟨hxP, hxBin⟩
  refine mem_ls0Closure_iff.mpr fun i ↦ ?_
  rcases hxBin i with h0 | h1
  · exact coordSlice_zero_subset_bccStep i P (mem_coordSlice_iff.mpr ⟨hxP, h0⟩)
  · exact coordSlice_one_subset_bccStep i P (mem_coordSlice_iff.mpr ⟨hxP, h1⟩)

/-- For any subset `P` of `[0, 1]^ι`, `integerHull P ⊆ ls0Closure P`. -/
theorem integerHull_subset_ls0Closure {P : Set (ι → ℝ)} (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) :
    integerHull P ⊆ ls0Closure P := by
  rw [integerHull_def]
  exact convexHull_min
    (fun x ⟨hxP, hxZ⟩ ↦
      inter_binary_subset_ls0Closure P ⟨hxP, isBinaryVec_of_unit_of_intPoints hUnit hxP hxZ⟩)
    (convex_ls0Closure P)

/-- The `k`-fold iterated `N₀` lift-and-project closure `ls0Closure^[k] P`. -/
def ls0Iter (k : ℕ) (P : Set (ι → ℝ)) : Set (ι → ℝ) := ls0Closure^[k] P

/-- Definitional equality for `Optimization.ls0Iter`. -/
lemma ls0Iter_def (k : ℕ) (P : Set (ι → ℝ)) : ls0Iter k P = ls0Closure^[k] P := by rfl

/-- Zero iterations of `ls0Iter` return `P`. -/
@[simp] lemma ls0Iter_zero (P : Set (ι → ℝ)) : ls0Iter 0 P = P := by rfl

/-- One iteration of `ls0Iter` equals `ls0Closure P`. -/
@[simp] lemma ls0Iter_one (P : Set (ι → ℝ)) : ls0Iter 1 P = ls0Closure P := by rfl

/-- Successor identity for `ls0Iter`. -/
theorem ls0Iter_succ (k : ℕ) (P : Set (ι → ℝ)) :
    ls0Iter (k + 1) P = ls0Closure (ls0Iter k P) := by
  exact Function.iterate_succ_apply' ls0Closure k P

/-- Additive composition identity for `ls0Iter`. -/
theorem ls0Iter_add (j k : ℕ) (P : Set (ι → ℝ)) :
    ls0Iter (j + k) P = ls0Iter j (ls0Iter k P) := by
  exact Function.iterate_add_apply ls0Closure j k P

/-- `ls0Iter k` is monotone with respect to set inclusion. -/
theorem ls0Iter_mono (k : ℕ) {P Q : Set (ι → ℝ)} (h : P ⊆ Q) : ls0Iter k P ⊆ ls0Iter k Q := by
  induction k with
  | zero => exact h
  | succ k ih => rw [ls0Iter_succ, ls0Iter_succ]; exact ls0Closure_mono ih

/-- Every `ls0Iter k P` is convex whenever `P` is convex. -/
theorem convex_ls0Iter {k : ℕ} {P : Set (ι → ℝ)} (hP : Convex ℝ P) : Convex ℝ (ls0Iter k P) := by
  cases k with
  | zero => exact hP
  | succ k => rw [ls0Iter_succ]; exact convex_ls0Closure _

/-- Every positive iterate `ls0Iter (k + 1) P` is convex without assuming `Convex ℝ P`. -/
theorem convex_ls0Iter_succ (k : ℕ) (P : Set (ι → ℝ)) : Convex ℝ (ls0Iter (k + 1) P) := by
  rw [ls0Iter_succ]; exact convex_ls0Closure _

/-- On a nonempty coordinate type, `ls0Iter k P ⊆ P` whenever `P` is convex. -/
theorem ls0Iter_subset_of_convex [Nonempty ι] (k : ℕ) {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    ls0Iter k P ⊆ P := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [ls0Iter_succ]
    exact Set.Subset.trans (ls0Closure_subset_of_convex (convex_ls0Iter hP)) ih

/-- On a nonempty coordinate type, `k ↦ ls0Iter k P` is antitone for convex `P`. -/
theorem ls0Iter_antitone [Nonempty ι] {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    Antitone (fun k ↦ ls0Iter k P) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [ls0Iter_succ]; exact ls0Closure_subset_of_convex (convex_ls0Iter hP)

/-- On a nonempty coordinate type, `ls0Iter k ∅ = ∅`. -/
@[simp]
lemma ls0Iter_empty [Nonempty ι] (k : ℕ) : ls0Iter k (∅ : Set (ι → ℝ)) = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ls0Iter_succ, ih, ls0Closure_empty]

/-- If `P ⊆ [0, 1]^ι`, then `ls0Iter k P ⊆ [0, 1]^ι` for all `k`. -/
theorem isUnitIntervalVec_of_mem_ls0Iter {k : ℕ} {P : Set (ι → ℝ)}
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) {x : ι → ℝ} (hx : x ∈ ls0Iter k P) :
    IsUnitIntervalVec x := by
  cases k with
  | zero => exact hUnit x hx
  | succ k => rw [ls0Iter_succ] at hx; exact isUnitIntervalVec_of_mem_ls0Closure hx

/-- Every binary point of `P` belongs to `ls0Iter k P` for all `k`. -/
theorem inter_binary_subset_ls0Iter (k : ℕ) (P : Set (ι → ℝ)) :
    P ∩ {x | IsBinaryVec x} ⊆ ls0Iter k P := by
  induction k with
  | zero => exact Set.inter_subset_left
  | succ k ih =>
    intro x hx; rw [ls0Iter_succ]; exact inter_binary_subset_ls0Closure _ ⟨ih hx, hx.2⟩

/-- For convex `P ⊆ [0, 1]^ι`, `integerHull P ⊆ ls0Iter k P` for all `k`. -/
theorem integerHull_subset_ls0Iter (k : ℕ) {P : Set (ι → ℝ)} (hP : Convex ℝ P)
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) :
    integerHull P ⊆ ls0Iter k P := by
  rw [integerHull_def]
  exact convexHull_min
    (fun x ⟨hxP, hxZ⟩ ↦
      inter_binary_subset_ls0Iter k P ⟨hxP, isBinaryVec_of_unit_of_intPoints hUnit hxP hxZ⟩)
    (convex_ls0Iter hP)

end LS0ClosureAndIter

/-! ### 3. Homogenized cone and Lovász–Schrijver matrix closures -/

section HomogConeAndMatrixClosures

variable {ι : Type*}

/-- Homogenized cone of `P : Set (ι → ℝ)` inside `Option ι → ℝ`, where `none` indexes the
homogenization coordinate `lam ≥ 0` and `some i` indexes `lam * x i` for `x ∈ P`. -/
def homogCone (P : Set (ι → ℝ)) : Set (Option ι → ℝ) :=
  {v | ∃ (lam : ℝ) (x : ι → ℝ),
    0 ≤ lam ∧ x ∈ P ∧ v = fun r ↦ Option.elim r lam (fun i ↦ lam * x i)}

/-- Definitional equality for `Optimization.homogCone`. -/
lemma homogCone_def (P : Set (ι → ℝ)) :
    homogCone P = {v | ∃ (lam : ℝ) (x : ι → ℝ),
      0 ≤ lam ∧ x ∈ P ∧ v = fun r ↦ Option.elim r lam (fun i ↦ lam * x i)} := by rfl

/-- Membership characterization for `Optimization.homogCone`. -/
@[simp, grind =]
lemma mem_homogCone_iff {P : Set (ι → ℝ)} {v : Option ι → ℝ} :
    v ∈ homogCone P ↔ ∃ (lam : ℝ) (x : ι → ℝ),
      0 ≤ lam ∧ x ∈ P ∧ v = fun r ↦ Option.elim r lam (fun i ↦ lam * x i) := by exact Iff.rfl

/-- For nonempty `P`, the zero vector belongs to `homogCone P`. -/
theorem zero_mem_homogCone {P : Set (ι → ℝ)} (hP : P.Nonempty) :
    (0 : Option ι → ℝ) ∈ homogCone P := by
  obtain ⟨x, hx⟩ := hP
  refine mem_homogCone_iff.mpr ⟨0, x, le_rfl, hx, ?_⟩
  ext r; cases r <;> simp

/-- `homogCone` is monotone with respect to set inclusion. -/
theorem homogCone_mono {P Q : Set (ι → ℝ)} (h : P ⊆ Q) : homogCone P ⊆ homogCone Q := by
  intro v hv
  rcases mem_homogCone_iff.mp hv with ⟨lam, x, hlam, hx, rfl⟩
  exact mem_homogCone_iff.mpr ⟨lam, x, hlam, h hx, rfl⟩

/-- The homogenized cone of `∅` is `∅`. -/
@[simp] lemma homogCone_empty : homogCone (∅ : Set (ι → ℝ)) = ∅ := by ext v; simp

/-- Lifting `x ∈ P` at height `1` produces a vector in `homogCone P`. -/
theorem option_elim_one_mem_homogCone {P : Set (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ P) :
    (fun r ↦ Option.elim r (1 : ℝ) x) ∈ homogCone P :=
  mem_homogCone_iff.mpr ⟨1, x, zero_le_one, hx, by ext r; cases r <;> simp⟩

/-- `homogCone P` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_homogCone {P : Set (ι → ℝ)} {c : ℝ} (hc : 0 ≤ c) {v : Option ι → ℝ}
    (hv : v ∈ homogCone P) : c • v ∈ homogCone P := by
  rcases mem_homogCone_iff.mp hv with ⟨lam, x, hlam, hx, rfl⟩
  refine mem_homogCone_iff.mpr ⟨c * lam, x, mul_nonneg hc hlam, hx, ?_⟩
  ext r; cases r <;> simp [mul_assoc]

/-- Whenever `P` is convex, `homogCone P` is closed under vector addition. -/
theorem add_mem_homogCone {P : Set (ι → ℝ)} (hP : Convex ℝ P) {u v : Option ι → ℝ}
    (hu : u ∈ homogCone P) (hv : v ∈ homogCone P) : u + v ∈ homogCone P := by
  rcases mem_homogCone_iff.mp hu with ⟨lam₁, x₁, hlam₁, hx₁, rfl⟩
  rcases mem_homogCone_iff.mp hv with ⟨lam₂, x₂, hlam₂, hx₂, rfl⟩
  let mu : ℝ := lam₁ + lam₂
  have hmu_nn : 0 ≤ mu := add_nonneg hlam₁ hlam₂
  rcases hmu_nn.eq_or_lt with hmu0 | hmu_pos
  · have h1 : lam₁ = 0 := by linarith
    have h2 : lam₂ = 0 := by linarith
    have hzero : (fun r ↦ Option.elim r lam₁ (fun i ↦ lam₁ * x₁ i)) +
        (fun r ↦ Option.elim r lam₂ (fun i ↦ lam₂ * x₂ i)) = 0 := by
      ext r; cases r <;> simp [h1, h2]
    rw [hzero]; exact zero_mem_homogCone ⟨x₁, hx₁⟩
  · refine mem_homogCone_iff.mpr ⟨mu, (lam₁ / mu) • x₁ + (lam₂ / mu) • x₂, hmu_nn, ?_, ?_⟩
    · refine hP hx₁ hx₂ (div_nonneg hlam₁ hmu_nn) (div_nonneg hlam₂ hmu_nn) ?_
      rw [← add_div, div_self hmu_pos.ne']
    · ext r; cases r with
      | none => simp [mu]
      | some i => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Option.elim_some]
                  field_simp [hmu_pos.ne']

/-- Whenever `P` is convex, `homogCone P` is convex. -/
theorem convex_homogCone {P : Set (ι → ℝ)} (hP : Convex ℝ P) : Convex ℝ (homogCone P) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_homogCone hP (smul_mem_homogCone ha hu) (smul_mem_homogCone hb hv)

/-- Lovász–Schrijver lifted matrix predicate `IsLS0Matrix P x Y` for `Y` indexed by `Option ι`. -/
def IsLS0Matrix (P : Set (ι → ℝ)) (x : ι → ℝ)
    (Y : Matrix (Option ι) (Option ι) ℝ) : Prop :=
  Y none none = 1 ∧
    (∀ i : ι, Y (some i) none = x i ∧ Y none (some i) = x i ∧ Y (some i) (some i) = x i) ∧
    (∀ i : ι, (fun r ↦ Y r (some i)) ∈ homogCone P) ∧
    (∀ i : ι, (fun r ↦ Y r none - Y r (some i)) ∈ homogCone P)

/-- Definitional equality for `Optimization.IsLS0Matrix`. -/
lemma isLS0Matrix_def (P : Set (ι → ℝ)) (x : ι → ℝ) (Y : Matrix (Option ι) (Option ι) ℝ) :
    IsLS0Matrix P x Y =
      (Y none none = 1 ∧
        (∀ i : ι, Y (some i) none = x i ∧ Y none (some i) = x i ∧ Y (some i) (some i) = x i) ∧
        (∀ i : ι, (fun r ↦ Y r (some i)) ∈ homogCone P) ∧
        (∀ i : ι, (fun r ↦ Y r none - Y r (some i)) ∈ homogCone P)) := by rfl

/-- Characterization of `Optimization.IsLS0Matrix`. -/
@[simp, grind =]
lemma isLS0Matrix_iff {P : Set (ι → ℝ)} {x : ι → ℝ} {Y : Matrix (Option ι) (Option ι) ℝ} :
    IsLS0Matrix P x Y ↔
      Y none none = 1 ∧
        (∀ i : ι, Y (some i) none = x i ∧ Y none (some i) = x i ∧ Y (some i) (some i) = x i) ∧
        (∀ i : ι, (fun r ↦ Y r (some i)) ∈ homogCone P) ∧
        (∀ i : ι, (fun r ↦ Y r none - Y r (some i)) ∈ homogCone P) := by exact Iff.rfl

/-- `IsLS0Matrix` is monotone in the ambient set `P`. -/
theorem IsLS0Matrix.mono {P Q : Set (ι → ℝ)} (h : P ⊆ Q) {x : ι → ℝ}
    {Y : Matrix (Option ι) (Option ι) ℝ} (hY : IsLS0Matrix P x Y) : IsLS0Matrix Q x Y := by
  rcases isLS0Matrix_iff.mp hY with ⟨h00, hdiag, hcol, hdiff⟩
  exact isLS0Matrix_iff.mpr
    ⟨h00, hdiag, fun i ↦ homogCone_mono h (hcol i), fun i ↦ homogCone_mono h (hdiff i)⟩

private lemma isLS0Matrix_add_smul {P : Set (ι → ℝ)} (hP : Convex ℝ P)
    {x₁ x₂ : ι → ℝ} {Y₁ Y₂ : Matrix (Option ι) (Option ι) ℝ}
    (hY₁ : IsLS0Matrix P x₁ Y₁) (hY₂ : IsLS0Matrix P x₂ Y₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsLS0Matrix P (a • x₁ + b • x₂) (a • Y₁ + b • Y₂) := by
  rcases isLS0Matrix_iff.mp hY₁ with ⟨h1_00, h1_diag, h1_col, h1_diff⟩
  rcases isLS0Matrix_iff.mp hY₂ with ⟨h2_00, h2_diag, h2_col, h2_diff⟩
  refine isLS0Matrix_iff.mpr ⟨by simp [h1_00, h2_00, hab], ?_, ?_, ?_⟩
  · intro i; have h₁ := h1_diag i; have h₂ := h2_diag i
    refine ⟨?_, ?_, ?_⟩ <;> simp [h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₂.2.1, h₂.2.2]
  · intro i
    have hcol : (fun r ↦ (a • Y₁ + b • Y₂) r (some i)) =
        a • (fun r ↦ Y₁ r (some i)) + b • (fun r ↦ Y₂ r (some i)) := by ext r; simp
    rw [hcol]; exact convex_homogCone hP (h1_col i) (h2_col i) ha hb hab
  · intro i
    have hdiff : (fun r ↦ (a • Y₁ + b • Y₂) r none - (a • Y₁ + b • Y₂) r (some i)) =
        a • (fun r ↦ Y₁ r none - Y₁ r (some i)) +
          b • (fun r ↦ Y₂ r none - Y₂ r (some i)) := by ext r; simp; ring
    rw [hdiff]; exact convex_homogCone hP (h1_diff i) (h2_diff i) ha hb hab

/-- The matrix `N₀` lift-and-project closure `{x | ∃ Y, IsLS0Matrix P x Y}`. -/
def ls0MatrixClosure (P : Set (ι → ℝ)) : Set (ι → ℝ) := {x | ∃ Y, IsLS0Matrix P x Y}

/-- Definitional equality for `Optimization.ls0MatrixClosure`. -/
lemma ls0MatrixClosure_def (P : Set (ι → ℝ)) :
    ls0MatrixClosure P = {x | ∃ Y, IsLS0Matrix P x Y} := by rfl

/-- Membership characterization for `Optimization.ls0MatrixClosure`. -/
@[simp, grind =]
lemma mem_ls0MatrixClosure_iff {P : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ ls0MatrixClosure P ↔ ∃ Y, IsLS0Matrix P x Y := by exact Iff.rfl

/-- `ls0MatrixClosure` is monotone with respect to set inclusion. -/
theorem ls0MatrixClosure_mono {P Q : Set (ι → ℝ)} (h : P ⊆ Q) :
    ls0MatrixClosure P ⊆ ls0MatrixClosure Q := by
  intro x hx; rcases mem_ls0MatrixClosure_iff.mp hx with ⟨Y, hY⟩
  exact mem_ls0MatrixClosure_iff.mpr ⟨Y, hY.mono h⟩

/-- Whenever `P` is convex, `ls0MatrixClosure P` is convex. -/
theorem convex_ls0MatrixClosure {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    Convex ℝ (ls0MatrixClosure P) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rcases mem_ls0MatrixClosure_iff.mp hx₁ with ⟨Y₁, hY₁⟩
  rcases mem_ls0MatrixClosure_iff.mp hx₂ with ⟨Y₂, hY₂⟩
  exact mem_ls0MatrixClosure_iff.mpr ⟨a • Y₁ + b • Y₂, isLS0Matrix_add_smul hP hY₁ hY₂ ha hb hab⟩

/-- Unconditional inclusion `ls0MatrixClosure P ⊆ ls0Closure P`. -/
theorem ls0MatrixClosure_subset_ls0Closure (P : Set (ι → ℝ)) :
    ls0MatrixClosure P ⊆ ls0Closure P := by
  intro x hx
  rcases mem_ls0MatrixClosure_iff.mp hx with ⟨Y, hY⟩
  rcases isLS0Matrix_iff.mp hY with ⟨h00, hdiag, hcol, hdiff⟩
  refine mem_ls0Closure_iff.mpr fun i ↦ ?_
  rcases mem_homogCone_iff.mp (hcol i) with ⟨lam₁, x₁, hlam₁, hx₁, hcol₁⟩
  rcases mem_homogCone_iff.mp (hdiff i) with ⟨lam₀, x₀, hlam₀, hx₀, hcol₀⟩
  have hY_diag := hdiag i
  have hv₁_none : lam₁ = x i := by simpa [hY_diag.2.1] using (congrFun hcol₁ none).symm
  have hv₁_some : lam₁ * x₁ i = x i := by simpa [hY_diag.2.2] using (congrFun hcol₁ (some i)).symm
  have hv₀_none : lam₀ = 1 - x i := by simpa [h00, hY_diag.2.1] using (congrFun hcol₀ none).symm
  have hv₀_some : lam₀ * x₀ i = 0 := by
    simpa [hY_diag.1, hY_diag.2.2] using (congrFun hcol₀ (some i)).symm
  have hxi_nn : 0 ≤ x i := hv₁_none ▸ hlam₁
  have hxi_le : x i ≤ 1 := by linarith [hv₀_none ▸ hlam₀]
  rcases hxi_nn.eq_or_lt with hxi0 | hxi_pos
  · have hlam₀_one : lam₀ = 1 := by linarith
    have hx₀i : x₀ i = 0 := by simpa [hlam₀_one] using hv₀_some
    have hx_eq : x = x₀ := by
      ext j; have hc₀ := congrFun hcol₀ (some j); have hc₁ := congrFun hcol₁ (some j)
      have hj1 : lam₁ = 0 := by linarith
      simp only [Option.elim_some, hlam₀_one, one_mul] at hc₀
      simp only [Option.elim_some, hj1, zero_mul] at hc₁
      linarith [hc₀, hc₁, (hdiag j).1]
    rw [hx_eq]
    exact coordSlice_zero_subset_bccStep i P (mem_coordSlice_iff.mpr ⟨hx₀, hx₀i⟩)
  · rcases hxi_le.eq_or_lt with hxi1 | hxi_lt
    · have hlam₁_one : lam₁ = 1 := by linarith
      have hx₁i : x₁ i = 1 := by simpa [hlam₁_one, hxi1] using hv₁_some
      have hx_eq : x = x₁ := by
        ext j; have hc₀ := congrFun hcol₀ (some j); have hc₁ := congrFun hcol₁ (some j)
        have hj0 : lam₀ = 0 := by linarith
        simp only [Option.elim_some, hj0, zero_mul] at hc₀
        simp only [Option.elim_some, hlam₁_one, one_mul] at hc₁
        linarith [hc₀, hc₁, (hdiag j).1]
      rw [hx_eq]
      exact coordSlice_one_subset_bccStep i P (mem_coordSlice_iff.mpr ⟨hx₁, hx₁i⟩)
    · have hx₀i : x₀ i = 0 :=
        (mul_eq_zero.mp hv₀_some).resolve_left (by linarith : 0 < lam₀).ne'
      have hx₁i : x₁ i = 1 := by apply mul_left_cancel₀ (by linarith : lam₁ ≠ 0); linarith
      have hx_eq : x = (1 - x i) • x₀ + x i • x₁ := by
        ext j; have hc₀ := congrFun hcol₀ (some j); have hc₁ := congrFun hcol₁ (some j)
        simp only [Option.elim_some] at hc₀ hc₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hv₀_none, ← hv₁_none, ← hc₀, ← hc₁, (hdiag j).1]; ring
      rw [hx_eq]
      exact convex_bccStep i P
        (coordSlice_zero_subset_bccStep i P (mem_coordSlice_iff.mpr ⟨hx₀, hx₀i⟩))
        (coordSlice_one_subset_bccStep i P (mem_coordSlice_iff.mpr ⟨hx₁, hx₁i⟩))
        (sub_nonneg.mpr hxi_lt.le) hxi_pos.le (sub_add_cancel 1 (x i))

/-- For convex `P`, `ls0Closure P` coincides with `ls0MatrixClosure P`. -/
theorem ls0Closure_eq_ls0MatrixClosure {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    ls0Closure P = ls0MatrixClosure P := by
  refine Set.Subset.antisymm ?_ (ls0MatrixClosure_subset_ls0Closure P)
  intro x hx
  have hcol : ∀ i : ι, ∃ v : Option ι → ℝ,
      v none = x i ∧ v (some i) = x i ∧ v ∈ homogCone P ∧
        ((fun r ↦ Option.elim r (1 : ℝ) x) - v) ∈ homogCone P := by
    intro i
    rcases (mem_bccStep_iff_of_convex hP).mp (mem_ls0Closure_iff.mp hx i) with
      hx0 | hx1 | ⟨⟨h0, h1⟩, x₀, hx₀, x₁, hx₁, hx_eq⟩
    · rw [mem_coordSlice_iff] at hx0
      refine ⟨0, hx0.2.symm, hx0.2.symm, zero_mem_homogCone ⟨x, hx0.1⟩, ?_⟩
      simpa using option_elim_one_mem_homogCone hx0.1
    · rw [mem_coordSlice_iff] at hx1
      refine ⟨fun r ↦ Option.elim r (1 : ℝ) x, hx1.2.symm, rfl,
        option_elim_one_mem_homogCone hx1.1, ?_⟩
      simpa using zero_mem_homogCone ⟨x, hx1.1⟩
    · rw [mem_coordSlice_iff] at hx₀ hx₁
      refine ⟨fun r ↦ Option.elim r (x i) (fun j ↦ x i * x₁ j), rfl, ?_,
        mem_homogCone_iff.mpr ⟨x i, x₁, h0.le, hx₁.1, rfl⟩,
        mem_homogCone_iff.mpr ⟨1 - x i, x₀, sub_nonneg.mpr h1.le, hx₀.1, ?_⟩⟩
      · simp [hx₁.2]
      · ext r; cases r with
        | none => simp
        | some j =>
          have hj := congrFun hx_eq j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj; simp [hj]
  choose v hv_none hv_some hv_cone hv_diff using hcol
  let Y : Matrix (Option ι) (Option ι) ℝ := Matrix.of fun r c ↦ match c with
    | none => Option.elim r (1 : ℝ) x
    | some i => v i r
  refine mem_ls0MatrixClosure_iff.mpr ⟨Y, isLS0Matrix_iff.mpr ⟨rfl,
    fun i ↦ ⟨rfl, hv_none i, hv_some i⟩, fun i ↦ hv_cone i, fun i ↦ ?_⟩⟩
  have hsub : (fun r ↦ Y r none - Y r (some i)) = (fun r ↦ Option.elim r (1 : ℝ) x) - v i := rfl
  rw [hsub]
  exact hv_diff i

/-- The symmetric Lovász–Schrijver closure `N(P) = {x | ∃ Y, Y.IsSymm ∧ IsLS0Matrix P x Y}`. -/
def lsClosure (P : Set (ι → ℝ)) : Set (ι → ℝ) := {x | ∃ Y, Y.IsSymm ∧ IsLS0Matrix P x Y}

/-- Definitional equality for `Optimization.lsClosure`. -/
lemma lsClosure_def (P : Set (ι → ℝ)) :
    lsClosure P = {x | ∃ Y, Y.IsSymm ∧ IsLS0Matrix P x Y} := by rfl

/-- Membership characterization for `Optimization.lsClosure`. -/
@[simp, grind =]
lemma mem_lsClosure_iff {P : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ lsClosure P ↔ ∃ Y, Y.IsSymm ∧ IsLS0Matrix P x Y := by exact Iff.rfl

/-- `lsClosure` is monotone with respect to set inclusion. -/
theorem lsClosure_mono {P Q : Set (ι → ℝ)} (h : P ⊆ Q) : lsClosure P ⊆ lsClosure Q := by
  intro x hx; rcases mem_lsClosure_iff.mp hx with ⟨Y, hSymm, hY⟩
  exact mem_lsClosure_iff.mpr ⟨Y, hSymm, hY.mono h⟩

/-- Whenever `P` is convex, `lsClosure P` is convex. -/
theorem convex_lsClosure {P : Set (ι → ℝ)} (hP : Convex ℝ P) : Convex ℝ (lsClosure P) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rcases mem_lsClosure_iff.mp hx₁ with ⟨Y₁, hS₁, hY₁⟩
  rcases mem_lsClosure_iff.mp hx₂ with ⟨Y₂, hS₂, hY₂⟩
  exact mem_lsClosure_iff.mpr ⟨a • Y₁ + b • Y₂, (hS₁.smul a).add (hS₂.smul b),
    isLS0Matrix_add_smul hP hY₁ hY₂ ha hb hab⟩

/-- Every point of `lsClosure P` lies in `ls0MatrixClosure P`. -/
theorem lsClosure_subset_ls0MatrixClosure (P : Set (ι → ℝ)) :
    lsClosure P ⊆ ls0MatrixClosure P := by
  intro x hx; rcases mem_lsClosure_iff.mp hx with ⟨Y, _, hY⟩
  exact mem_ls0MatrixClosure_iff.mpr ⟨Y, hY⟩

/-- Every point of `lsClosure P` lies in `ls0Closure P`. -/
theorem lsClosure_subset_ls0Closure (P : Set (ι → ℝ)) : lsClosure P ⊆ ls0Closure P :=
  Set.Subset.trans (lsClosure_subset_ls0MatrixClosure P) (ls0MatrixClosure_subset_ls0Closure P)

/-- On a nonempty coordinate type, `lsClosure P ⊆ P` whenever `P` is convex. -/
theorem lsClosure_subset_of_convex [Nonempty ι] {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    lsClosure P ⊆ P :=
  Set.Subset.trans (lsClosure_subset_ls0Closure P) (ls0Closure_subset_of_convex hP)

/-- On a nonempty coordinate type, `lsClosure ∅ = ∅`. -/
@[simp]
lemma lsClosure_empty [Nonempty ι] : lsClosure (∅ : Set (ι → ℝ)) = ∅ :=
  Set.eq_empty_of_subset_empty ((lsClosure_subset_ls0Closure ∅).trans (by simp))

/-- Every binary point of `P` belongs to `lsClosure P`. -/
theorem inter_binary_subset_lsClosure (P : Set (ι → ℝ)) :
    P ∩ {x | IsBinaryVec x} ⊆ lsClosure P := by
  rintro x ⟨hxP, hxBin⟩
  let u : Option ι → ℝ := fun r ↦ Option.elim r (1 : ℝ) x
  let Y : Matrix (Option ι) (Option ι) ℝ := Matrix.of fun r c ↦ u r * u c
  have hSymm : Y.IsSymm := Matrix.IsSymm.ext fun r c ↦ by simp [Y, mul_comm]
  refine mem_lsClosure_iff.mpr ⟨Y, hSymm, isLS0Matrix_iff.mpr
    ⟨by simp [Y, u], fun i ↦ ⟨by simp [Y, u], by simp [Y, u], by simp [Y, u, (hxBin i).mul_self]⟩,
      fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases hxBin i with hi0 | hi1
    · have hzero : (fun r ↦ Y r (some i)) = 0 := by ext r; simp [Y, u, hi0]
      rw [hzero]; exact zero_mem_homogCone ⟨x, hxP⟩
    · have heq : (fun r ↦ Y r (some i)) = fun r ↦ Option.elim r (1 : ℝ) x := by
        ext r; cases r <;> simp [Y, u, hi1]
      rw [heq]; exact option_elim_one_mem_homogCone hxP
  · rcases hxBin i with hi0 | hi1
    · have heq : (fun r ↦ Y r none - Y r (some i)) = fun r ↦ Option.elim r (1 : ℝ) x := by
        ext r; cases r <;> simp [Y, u, hi0]
      rw [heq]; exact option_elim_one_mem_homogCone hxP
    · have hzero : (fun r ↦ Y r none - Y r (some i)) = 0 := by
        ext r; cases r <;> simp [Y, u, hi1]
      rw [hzero]; exact zero_mem_homogCone ⟨x, hxP⟩

/-- For convex `P ⊆ [0, 1]^ι`, `integerHull P ⊆ lsClosure P`. -/
theorem integerHull_subset_lsClosure {P : Set (ι → ℝ)} (hP : Convex ℝ P)
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) : integerHull P ⊆ lsClosure P := by
  rw [integerHull_def]
  exact convexHull_min
    (fun x ⟨hxP, hxZ⟩ ↦
      inter_binary_subset_lsClosure P ⟨hxP, isBinaryVec_of_unit_of_intPoints hUnit hxP hxZ⟩)
    (convex_lsClosure hP)

/-- The `k`-fold iterated symmetric Lovász–Schrijver closure `lsClosure^[k] P`. -/
def lsIter (k : ℕ) (P : Set (ι → ℝ)) : Set (ι → ℝ) := lsClosure^[k] P

/-- Definitional equality for `Optimization.lsIter`. -/
lemma lsIter_def (k : ℕ) (P : Set (ι → ℝ)) : lsIter k P = lsClosure^[k] P := by rfl

/-- Zero iterations of `lsIter` return `P`. -/
@[simp] lemma lsIter_zero (P : Set (ι → ℝ)) : lsIter 0 P = P := by rfl

/-- One iteration of `lsIter` equals `lsClosure P`. -/
@[simp] lemma lsIter_one (P : Set (ι → ℝ)) : lsIter 1 P = lsClosure P := by rfl

/-- Successor identity for `lsIter`. -/
theorem lsIter_succ (k : ℕ) (P : Set (ι → ℝ)) : lsIter (k + 1) P = lsClosure (lsIter k P) := by
  exact Function.iterate_succ_apply' lsClosure k P

/-- Additive composition identity for `lsIter`. -/
theorem lsIter_add (j k : ℕ) (P : Set (ι → ℝ)) :
    lsIter (j + k) P = lsIter j (lsIter k P) := by
  exact Function.iterate_add_apply lsClosure j k P

/-- `lsIter k` is monotone with respect to set inclusion. -/
theorem lsIter_mono (k : ℕ) {P Q : Set (ι → ℝ)} (h : P ⊆ Q) : lsIter k P ⊆ lsIter k Q := by
  induction k with
  | zero => exact h
  | succ k ih => rw [lsIter_succ, lsIter_succ]; exact lsClosure_mono ih

/-- Every `lsIter k P` is convex whenever `P` is convex. -/
theorem convex_lsIter {k : ℕ} {P : Set (ι → ℝ)} (hP : Convex ℝ P) : Convex ℝ (lsIter k P) := by
  induction k with
  | zero => exact hP
  | succ k ih => rw [lsIter_succ]; exact convex_lsClosure ih

/-- Unconditional inclusion `lsIter k P ⊆ ls0Iter k P`. -/
theorem lsIter_subset_ls0Iter (k : ℕ) (P : Set (ι → ℝ)) : lsIter k P ⊆ ls0Iter k P := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [lsIter_succ, ls0Iter_succ]
    exact Set.Subset.trans (lsClosure_subset_ls0Closure _) (ls0Closure_mono ih)

/-- On a nonempty coordinate type, `lsIter k P ⊆ P` whenever `P` is convex. -/
theorem lsIter_subset_of_convex [Nonempty ι] (k : ℕ) {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    lsIter k P ⊆ P :=
  Set.Subset.trans (lsIter_subset_ls0Iter k P) (ls0Iter_subset_of_convex k hP)

/-- On a nonempty coordinate type, `k ↦ lsIter k P` is antitone for convex `P`. -/
theorem lsIter_antitone [Nonempty ι] {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    Antitone (fun k ↦ lsIter k P) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [lsIter_succ]; exact lsClosure_subset_of_convex (convex_lsIter hP)

/-- On a nonempty coordinate type, `lsIter k ∅ = ∅`. -/
@[simp]
lemma lsIter_empty [Nonempty ι] (k : ℕ) : lsIter k (∅ : Set (ι → ℝ)) = ∅ :=
  Set.eq_empty_of_subset_empty ((lsIter_subset_ls0Iter k ∅).trans (by simp))

/-- If `P ⊆ [0, 1]^ι`, then `lsIter k P ⊆ [0, 1]^ι` for all `k`. -/
theorem isUnitIntervalVec_of_mem_lsIter {k : ℕ} {P : Set (ι → ℝ)}
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) {x : ι → ℝ} (hx : x ∈ lsIter k P) :
    IsUnitIntervalVec x :=
  isUnitIntervalVec_of_mem_ls0Iter hUnit (lsIter_subset_ls0Iter k P hx)

/-- Every binary point of `P` belongs to `lsIter k P` for all `k`. -/
theorem inter_binary_subset_lsIter (k : ℕ) (P : Set (ι → ℝ)) :
    P ∩ {x | IsBinaryVec x} ⊆ lsIter k P := by
  induction k with
  | zero => exact Set.inter_subset_left
  | succ k ih => intro x hx; rw [lsIter_succ]; exact inter_binary_subset_lsClosure _ ⟨ih hx, hx.2⟩

/-- For convex `P ⊆ [0, 1]^ι`, `integerHull P ⊆ lsIter k P` for all `k`. -/
theorem integerHull_subset_lsIter (k : ℕ) {P : Set (ι → ℝ)} (hP : Convex ℝ P)
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) : integerHull P ⊆ lsIter k P := by
  rw [integerHull_def]
  exact convexHull_min
    (fun x ⟨hxP, hxZ⟩ ↦
      inter_binary_subset_lsIter k P ⟨hxP, isBinaryVec_of_unit_of_intPoints hUnit hxP hxZ⟩)
    (convex_lsIter hP)

end HomogConeAndMatrixClosures

/-! ### 4. Cook–Dash single-face integrality preservation and finite rank -/

section CookDashFacePreservation

variable {ι : Type*}

/-- Cook–Dash single-step face commutation: for `P ⊆ [0, 1]^ι` and binary `c ∈ {0, 1}`,
slicing `ls0Closure P` on coordinate `i` equals taking `ls0Closure` of the slice. -/
theorem ls0Closure_inter_coordSlice_eq {P : Set (ι → ℝ)}
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) (i : ι) {c : ℝ} (hc : IsBinary c) :
    coordSlice (ls0Closure P) i c = ls0Closure (coordSlice P i c) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rcases mem_coordSlice_iff.mp hx with ⟨hxLS, hxi⟩
    refine mem_ls0Closure_iff.mpr fun k ↦ ?_
    obtain ⟨α, _, S, w, z, hw_pos, hSumS, hz, hVecS⟩ :=
      mem_convexHull_pos_weights (mem_bccStep_iff.mp (mem_ls0Closure_iff.mp hxLS k))
    have hw₀ : ∀ a ∈ S, 0 ≤ w a := fun a ha ↦ (hw_pos a ha).le
    have hzP : ∀ a ∈ S, z a ∈ P := fun a ha ↦ by
      rcases hz a ha with h0 | h1
      · exact (mem_coordSlice_iff.mp h0).1
      · exact (mem_coordSlice_iff.mp h1).1
    have hxi_sum : ∑ a ∈ S, w a * z a i = c := by
      have hxi' := congrFun hVecS i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxi] using hxi'
    have hzi_eq : ∀ a ∈ S, z a i = c := fun a ha ↦ by
      rcases hc with rfl | rfl
      · have hterm := Finset.sum_eq_zero_iff_of_nonneg
          (fun b hb ↦ mul_nonneg (hw₀ b hb) (hUnit (z b) (hzP b hb) i).1)
          |>.mp hxi_sum a ha
        exact (mul_eq_zero.mp hterm).resolve_left (hw_pos a ha).ne'
      · have hsum_zero : ∑ b ∈ S, w b * (1 - z b i) = 0 := by
          have : ∑ b ∈ S, w b * (1 - z b i) = ∑ b ∈ S, w b - ∑ b ∈ S, w b * z b i := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
          linarith
        have hterm := Finset.sum_eq_zero_iff_of_nonneg
          (fun b hb ↦ mul_nonneg (hw₀ b hb) (sub_nonneg.mpr (hUnit (z b) (hzP b hb) i).2))
          |>.mp hsum_zero a ha
        have h1 : 1 - z a i = 0 := (mul_eq_zero.mp hterm).resolve_left (hw_pos a ha).ne'
        linarith
    rw [mem_bccStep_iff, ← hVecS]
    refine (convex_bccStep k (coordSlice P i c)).sum_mem hw₀ hSumS fun a ha ↦ ?_
    rcases hz a ha with h0 | h1
    · rw [mem_coordSlice_iff] at h0
      exact coordSlice_zero_subset_bccStep k _
        (mem_coordSlice_iff.mpr ⟨mem_coordSlice_iff.mpr ⟨h0.1, hzi_eq a ha⟩, h0.2⟩)
    · rw [mem_coordSlice_iff] at h1
      exact coordSlice_one_subset_bccStep k _
        (mem_coordSlice_iff.mpr ⟨mem_coordSlice_iff.mpr ⟨h1.1, hzi_eq a ha⟩, h1.2⟩)
  · intro x hx
    refine mem_coordSlice_iff.mpr ⟨ls0Closure_mono (coordSlice_subset P i c) hx, ?_⟩
    have hConv : Convex ℝ {y : ι → ℝ | y i = c} := by
      intro u hu v hv a b _ _ hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      rw [hu, hv]; calc a * c + b * c = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
    have hSub : coordSlice (coordSlice P i c) i 0 ∪ coordSlice (coordSlice P i c) i 1 ⊆
        {y : ι → ℝ | y i = c} := by
      rintro y (hy | hy)
      · exact (mem_coordSlice_iff.mp (mem_coordSlice_iff.mp hy).1).2
      · exact (mem_coordSlice_iff.mp (mem_coordSlice_iff.mp hy).1).2
    exact convexHull_min hSub hConv (mem_bccStep_iff.mp (mem_ls0Closure_iff.mp hx i))

/-- Cook–Dash iterated face commutation: for `P ⊆ [0, 1]^ι`, `j : ℕ`, and `c ∈ {0, 1}`,
`coordSlice (ls0Iter j P) i c = ls0Iter j (coordSlice P i c)`. -/
theorem ls0Iter_inter_coordSlice_eq {P : Set (ι → ℝ)}
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) (j : ℕ) (i : ι) {c : ℝ} (hc : IsBinary c) :
    coordSlice (ls0Iter j P) i c = ls0Iter j (coordSlice P i c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ls0Iter_succ, ls0Iter_succ,
      ls0Closure_inter_coordSlice_eq (fun x hx ↦ isUnitIntervalVec_of_mem_ls0Iter hUnit hx) i hc,
      ih]

/-- Cook–Dash step-commutation form:
`ls0Iter (j + 1) P ∩ {x | x i = c} = ls0Closure (ls0Iter j P ∩ {x | x i = c})`. -/
theorem ls0Iter_succ_inter_coordSlice_eq {P : Set (ι → ℝ)}
    (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) (j : ℕ) (i : ι) {c : ℝ} (hc : IsBinary c) :
    ls0Iter (j + 1) P ∩ {x | x i = c} = ls0Closure (ls0Iter j P ∩ {x | x i = c}) := by
  rw [ls0Iter_succ]
  simpa only [coordSlice_def] using
    ls0Closure_inter_coordSlice_eq (fun x hx ↦ isUnitIntervalVec_of_mem_ls0Iter hUnit hx) i hc

/-- Convex-combination splitting of a fractional point `x ∈ ls0Closure P` on `coordSlice P i 0`
and `coordSlice P i 1`, preserving all binary coordinates of `x`. -/
theorem exists_coordSlice_convexComb_of_mem_ls0Closure {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) {x : ι → ℝ}
    (hx : x ∈ ls0Closure P) {i : ι} (hxi : x i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x₀ ∈ coordSlice P i 0, ∃ x₁ ∈ coordSlice P i 1,
      x = (1 - x i) • x₀ + x i • x₁ ∧ ∀ r, IsBinary (x r) → x₀ r = x r ∧ x₁ r = x r := by
  rcases (mem_bccStep_iff_of_convex hP).mp (mem_ls0Closure_iff.mp hx i) with
    hx0 | hx1 | ⟨_, x₀, hx₀, x₁, hx₁, hx_eq⟩
  · exfalso; linarith [(mem_coordSlice_iff.mp hx0).2, hxi.1]
  · exfalso; linarith [(mem_coordSlice_iff.mp hx1).2, hxi.2]
  · refine ⟨x₀, hx₀, x₁, hx₁, hx_eq, fun r hr ↦ ?_⟩
    have h0 : 0 < 1 - x i := sub_pos.mpr hxi.2
    have h1 : 0 < x i := hxi.1
    have hxr := congrFun hx_eq r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxr
    have hr₀ := hUnit x₀ (mem_coordSlice_iff.mp hx₀).1 r
    have hr₁ := hUnit x₁ (mem_coordSlice_iff.mp hx₁).1 r
    rcases hr with hr0 | hr1
    · have hsum : (1 - x i) * x₀ r + x i * x₁ r = 0 := by linarith
      have ht₀ : (1 - x i) * x₀ r = 0 := by nlinarith
      have ht₁ : x i * x₁ r = 0 := by nlinarith
      exact ⟨(mul_eq_zero.mp ht₀).resolve_left h0.ne' |>.trans hr0.symm,
        (mul_eq_zero.mp ht₁).resolve_left h1.ne' |>.trans hr0.symm⟩
    · have hsum : (1 - x i) * (1 - x₀ r) + x i * (1 - x₁ r) = 0 := by linarith
      have ht₀ : (1 - x i) * (1 - x₀ r) = 0 := by nlinarith
      have ht₁ : x i * (1 - x₁ r) = 0 := by nlinarith
      have h₀eq : 1 - x₀ r = 0 := (mul_eq_zero.mp ht₀).resolve_left h0.ne'
      have h₁eq : 1 - x₁ r = 0 := (mul_eq_zero.mp ht₁).resolve_left h1.ne'
      exact ⟨by linarith, by linarith⟩

/-- Cook–Dash binary-coordinate preservation on `ls0Closure P`: any `x ∈ ls0Closure P` with
`x i ∈ (0, 1)` lies between `x₀ ∈ coordSlice P i 0` and `x₁ ∈ coordSlice P i 1` agreeing with `x`
on every binary coordinate. -/
theorem exists_coordSlice_of_mem_ls0Closure {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) {x : ι → ℝ}
    (hx : x ∈ ls0Closure P) {i : ι} (hxi : x i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x₀ ∈ coordSlice P i 0, ∃ x₁ ∈ coordSlice P i 1,
      ∀ r, IsBinary (x r) → x₀ r = x r ∧ x₁ r = x r := by
  obtain ⟨x₀, hx₀, x₁, hx₁, _, hbin⟩ :=
    exists_coordSlice_convexComb_of_mem_ls0Closure hP hUnit hx hxi
  exact ⟨x₀, hx₀, x₁, hx₁, hbin⟩

private lemma mem_integerHull_of_mem_ls0Iter_of_card_fractionalCoords_le [Fintype ι] [Nonempty ι]
    {k : ℕ} {P : Set (ι → ℝ)} (hP : Convex ℝ P) (hUnit : ∀ x ∈ P, IsUnitIntervalVec x)
    {x : ι → ℝ} (hx : x ∈ ls0Iter k P) (hk : (fractionalCoords x).card ≤ k) :
    x ∈ integerHull P := by
  classical
  induction k generalizing P x with
  | zero =>
    have hbin : IsBinaryVec x := fractionalCoords_eq_empty_iff.mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk))
    have hxZ : x ∈ intPoints ι := mem_intPoints_iff.mpr fun i ↦ by
      rcases hbin i with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    exact inter_intPoints_subset_integerHull P ⟨hx, hxZ⟩
  | succ k ih =>
    by_cases hbin : IsBinaryVec x
    · have hxZ : x ∈ intPoints ι := mem_intPoints_iff.mpr fun i ↦ by
        rcases hbin i with h0 | h1
        · exact ⟨0, by simp [h0]⟩
        · exact ⟨1, by simp [h1]⟩
      exact inter_intPoints_subset_integerHull P ⟨ls0Iter_subset_of_convex (k + 1) hP hx, hxZ⟩
    · have hne_frac : (fractionalCoords x).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, fractionalCoords_eq_empty_iff]; exact hbin
      obtain ⟨i, hi⟩ := hne_frac
      have hxi : x i ∈ Set.Ioo (0 : ℝ) 1 :=
        (mem_fractionalCoords_iff_mem_Ioo (isUnitIntervalVec_of_mem_ls0Iter hUnit hx)).mp hi
      rw [ls0Iter_succ] at hx
      obtain ⟨x₀, hx₀, x₁, hx₁, hx_eq, hagree⟩ :=
        exists_coordSlice_convexComb_of_mem_ls0Closure (convex_ls0Iter hP)
          (fun y hy ↦ isUnitIntervalVec_of_mem_ls0Iter hUnit hy) hx hxi
      rw [mem_coordSlice_iff] at hx₀ hx₁
      have hfrac₀ : fractionalCoords x₀ ⊆ (fractionalCoords x).erase i := by
        intro r hr; rw [Finset.mem_erase, mem_fractionalCoords_iff]
        have hr_nb : ¬ IsBinary (x₀ r) := mem_fractionalCoords_iff.mp hr
        exact ⟨fun hri ↦ hr_nb (by rw [hri, hx₀.2]; exact isBinary_zero),
          fun hrx ↦ hr_nb (by rw [(hagree r hrx).1]; exact hrx)⟩
      have hfrac₁ : fractionalCoords x₁ ⊆ (fractionalCoords x).erase i := by
        intro r hr; rw [Finset.mem_erase, mem_fractionalCoords_iff]
        have hr_nb : ¬ IsBinary (x₁ r) := mem_fractionalCoords_iff.mp hr
        exact ⟨fun hri ↦ hr_nb (by rw [hri, hx₁.2]; exact isBinary_one),
          fun hrx ↦ hr_nb (by rw [(hagree r hrx).2]; exact hrx)⟩
      have hcard_erase : ((fractionalCoords x).erase i).card ≤ k := by
        have := Finset.card_erase_of_mem hi; omega
      rw [hx_eq]
      exact convex_integerHull P
        (ih hP hUnit hx₀.1 (le_trans (Finset.card_le_card hfrac₀) hcard_erase))
        (ih hP hUnit hx₁.1 (le_trans (Finset.card_le_card hfrac₁) hcard_erase))
        (sub_nonneg.mpr hxi.2.le) hxi.1.le (sub_add_cancel 1 (x i))

/-- Lovász–Schrijver finite-rank theorem for `ls0Iter`: for any convex `P ⊆ [0, 1]^ι` on a
finite coordinate type `ι`, `ls0Iter (Fintype.card ι) P = integerHull P`. -/
theorem ls0Iter_card_eq_integerHull [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) :
    ls0Iter (Fintype.card ι) P = integerHull P := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (integerHull_subset_ls0Iter (Fintype.card ι) hP hUnit)
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · let _ := hEmpty; rw [Fintype.card_eq_zero, ls0Iter_zero] at hx
    exact inter_intPoints_subset_integerHull P
      ⟨hx, mem_intPoints_iff.mpr fun i ↦ (IsEmpty.false i).elim⟩
  · let _ := hNe
    exact mem_integerHull_of_mem_ls0Iter_of_card_fractionalCoords_le hP hUnit hx
      (Finset.card_le_univ _)

/-- Lovász–Schrijver finite-rank theorem for `lsIter`: for any convex `P ⊆ [0, 1]^ι` on a
finite coordinate type `ι`, `lsIter (Fintype.card ι) P = integerHull P`. -/
theorem lsIter_card_eq_integerHull [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) (hUnit : ∀ x ∈ P, IsUnitIntervalVec x) :
    lsIter (Fintype.card ι) P = integerHull P :=
  Set.Subset.antisymm
    ((lsIter_subset_ls0Iter (Fintype.card ι) P).trans (ls0Iter_card_eq_integerHull hP hUnit).le)
    (integerHull_subset_lsIter (Fintype.card ι) hP hUnit)

end CookDashFacePreservation

/-! ### 5. Coordinate permutation action and Reynolds orbit barycenter -/

section PermActionAndReynoldsBarycenter

variable {ι α R : Type*}

/-- Evaluating `permVec π x` at `π i` recovers `x i`. -/
theorem permVec_symm_apply (π : Equiv.Perm ι) (x : ι → α) (i : ι) :
    permVec π x (π i) = x i := by simp

/-- Coordinate permutation distributes over vector addition. -/
theorem permVec_add [Add α] (π : Equiv.Perm ι) (x y : ι → α) :
    permVec π (x + y) = permVec π x + permVec π y := rfl

/-- Coordinate permutation commutes with scalar multiplication. -/
theorem permVec_smul [SMul R α] (π : Equiv.Perm ι) (c : R) (x : ι → α) :
    permVec π (c • x) = c • permVec π x := rfl

/-- Coordinate permutation commutes with taking real convex hulls. -/
theorem permVec_convexHull (π : Equiv.Perm ι) (S : Set (ι → ℝ)) :
    permVec π '' convexHull ℝ S = convexHull ℝ (permVec π '' S) := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := permVec π, map_add' := permVec_add π, map_smul' := permVec_smul π }
  have hL : (L : (ι → ℝ) → ι → ℝ) = permVec π := rfl
  rw [← hL]
  exact L.image_convexHull S

/-- Coordinate permutation preserves binary vectors. -/
theorem isBinaryVec_permVec (π : Equiv.Perm ι) {x : ι → ℝ} (hx : IsBinaryVec x) :
    IsBinaryVec (permVec π x) := isBinaryVec_permVec_iff.mpr hx

/-- Coordinate permutation preserves and reflects membership in `[0, 1]^ι`. -/
theorem isUnitIntervalVec_permVec_iff (π : Equiv.Perm ι) {x : ι → ℝ} :
    IsUnitIntervalVec (permVec π x) ↔ IsUnitIntervalVec x :=
  ⟨fun h i ↦ by simpa using h (π i), fun h i ↦ h (π.symm i)⟩

/-- Coordinate permutation preserves membership in `[0, 1]^ι`. -/
theorem isUnitIntervalVec_permVec (π : Equiv.Perm ι) {x : ι → ℝ} (hx : IsUnitIntervalVec x) :
    IsUnitIntervalVec (permVec π x) := (isUnitIntervalVec_permVec_iff π).mpr hx

/-- If `P` is closed under `permVec π`, then so is `ls0Closure P`. -/
theorem permVec_mem_ls0Closure {P : Set (ι → ℝ)} {π : Equiv.Perm ι}
    (hP : ∀ x ∈ P, permVec π x ∈ P) {x : ι → ℝ} (hx : x ∈ ls0Closure P) :
    permVec π x ∈ ls0Closure P := by
  refine mem_ls0Closure_iff.mpr fun i ↦ ?_
  have hxi : x ∈ bccStep (π.symm i) P := mem_ls0Closure_iff.mp hx (π.symm i)
  have himg : permVec π '' bccStep (π.symm i) P ⊆ bccStep i P := by
    rw [bccStep_def, bccStep_def, permVec_convexHull]
    refine convexHull_mono (Set.image_subset_iff.mpr ?_)
    rintro y (hy | hy)
    · rw [mem_coordSlice_iff] at hy
      exact Set.subset_union_left (mem_coordSlice_iff.mpr ⟨hP y hy.1, by simp [hy.2]⟩)
    · rw [mem_coordSlice_iff] at hy
      exact Set.subset_union_right (mem_coordSlice_iff.mpr ⟨hP y hy.1, by simp [hy.2]⟩)
  exact himg ⟨x, hxi, rfl⟩

/-- If `P` is closed under `permVec π`, then so is `lsClosure P`. -/
theorem permVec_mem_lsClosure {P : Set (ι → ℝ)} {π : Equiv.Perm ι}
    (hP : ∀ x ∈ P, permVec π x ∈ P) {x : ι → ℝ} (hx : x ∈ lsClosure P) :
    permVec π x ∈ lsClosure P := by
  rcases mem_lsClosure_iff.mp hx with ⟨Y, hSymm, hY⟩
  rcases isLS0Matrix_iff.mp hY with ⟨h00, hdiag, hcol, hdiff⟩
  let e : Equiv.Perm (Option ι) := Equiv.optionCongr π
  have he_none : e.symm none = none := rfl
  have he_some (j : ι) : e.symm (some j) = some (π.symm j) := rfl
  have hhomog : ∀ {v : Option ι → ℝ}, v ∈ homogCone P → (fun r ↦ v (e.symm r)) ∈ homogCone P := by
    intro v hv
    rcases mem_homogCone_iff.mp hv with ⟨lam, z, hlam, hz, rfl⟩
    refine mem_homogCone_iff.mpr ⟨lam, permVec π z, hlam, hP z hz, ?_⟩
    ext r; cases r with
    | none => simp [he_none]
    | some j => simp [he_some, permVec_apply]
  refine mem_lsClosure_iff.mpr ⟨Y.reindex e e, hSymm.reindex e, isLS0Matrix_iff.mpr
    ⟨by simpa [he_none] using h00, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hi := hdiag (π.symm i)
    simp only [Matrix.reindex_apply, permVec_apply]
    exact hi
  · simpa [Matrix.reindex_apply, he_some] using hhomog (hcol (π.symm i))
  · simpa [Matrix.reindex_apply, he_none, he_some] using hhomog (hdiff (π.symm i))

/-- If `P` is closed under `permVec π`, then so is `ls0Iter k P` for all `k`. -/
theorem permVec_mem_ls0Iter (k : ℕ) {P : Set (ι → ℝ)} {π : Equiv.Perm ι}
    (hP : ∀ x ∈ P, permVec π x ∈ P) {x : ι → ℝ} (hx : x ∈ ls0Iter k P) :
    permVec π x ∈ ls0Iter k P := by
  induction k generalizing x with
  | zero => exact hP x hx
  | succ k ih => rw [ls0Iter_succ] at hx ⊢; exact permVec_mem_ls0Closure (fun y hy ↦ ih hy) hx

/-- If `P` is closed under `permVec π`, then so is `lsIter k P` for all `k`. -/
theorem permVec_mem_lsIter (k : ℕ) {P : Set (ι → ℝ)} {π : Equiv.Perm ι}
    (hP : ∀ x ∈ P, permVec π x ∈ P) {x : ι → ℝ} (hx : x ∈ lsIter k P) :
    permVec π x ∈ lsIter k P := by
  induction k generalizing x with
  | zero => exact hP x hx
  | succ k ih => rw [lsIter_succ] at hx ⊢; exact permVec_mem_lsClosure (fun y hy ↦ ih hy) hx

/-- Every feasibility symmetry of `P` is a feasibility symmetry of `ls0Closure P`. -/
theorem feasSymSubgroup_le_ls0Closure (P : Set (ι → ℝ)) :
    feasSymSubgroup P ≤ feasSymSubgroup (ls0Closure P) := by
  intro π hπ; rw [mem_feasSymSubgroup_iff] at hπ ⊢; intro x
  refine ⟨permVec_mem_ls0Closure fun y hy ↦ (hπ y).mp hy, fun hx ↦ ?_⟩
  simpa using permVec_mem_ls0Closure (π := π⁻¹)
    (fun y hy ↦ (hπ (permVec π⁻¹ y)).mpr (by simpa using hy)) hx

/-- Every feasibility symmetry of `P` is a feasibility symmetry of `lsClosure P`. -/
theorem feasSymSubgroup_le_lsClosure (P : Set (ι → ℝ)) :
    feasSymSubgroup P ≤ feasSymSubgroup (lsClosure P) := by
  intro π hπ; rw [mem_feasSymSubgroup_iff] at hπ ⊢; intro x
  refine ⟨permVec_mem_lsClosure fun y hy ↦ (hπ y).mp hy, fun hx ↦ ?_⟩
  simpa using permVec_mem_lsClosure (π := π⁻¹)
    (fun y hy ↦ (hπ (permVec π⁻¹ y)).mpr (by simpa using hy)) hx

/-- Every feasibility symmetry of `P` is a feasibility symmetry of `ls0Iter k P`. -/
theorem feasSymSubgroup_le_ls0Iter (k : ℕ) (P : Set (ι → ℝ)) :
    feasSymSubgroup P ≤ feasSymSubgroup (ls0Iter k P) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [ls0Iter_succ]; exact ih.trans (feasSymSubgroup_le_ls0Closure _)

/-- Every feasibility symmetry of `P` is a feasibility symmetry of `lsIter k P`. -/
theorem feasSymSubgroup_le_lsIter (k : ℕ) (P : Set (ι → ℝ)) :
    feasSymSubgroup P ≤ feasSymSubgroup (lsIter k P) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [lsIter_succ]; exact ih.trans (feasSymSubgroup_le_lsClosure _)

/-- Reynolds orbit barycenter `(Nat.card G : ℝ)⁻¹ • ∑ π : G, permVec π.1 x` over a subgroup
`G ≤ Equiv.Perm ι` on a finite coordinate type `ι`. -/
noncomputable def orbitBarycenter [Fintype ι]
    (G : Subgroup (Equiv.Perm ι)) (x : ι → ℝ) : ι → ℝ :=
  let _ : Fintype G := Fintype.ofFinite G
  (Nat.card G : ℝ)⁻¹ • ∑ π : G, permVec π.1 x

/-- Definitional equality for `Optimization.orbitBarycenter`. -/
lemma orbitBarycenter_def [Fintype ι]
    (G : Subgroup (Equiv.Perm ι)) [Fintype G] (x : ι → ℝ) :
    orbitBarycenter G x = (Nat.card G : ℝ)⁻¹ • ∑ π : G, permVec π.1 x := by
  dsimp [orbitBarycenter]; rw [Subsingleton.elim (Fintype.ofFinite G) ‹Fintype G›]

/-- Coordinatewise evaluation of `Optimization.orbitBarycenter`. -/
@[simp]
lemma orbitBarycenter_apply [Fintype ι]
    (G : Subgroup (Equiv.Perm ι)) [Fintype G] (x : ι → ℝ) (i : ι) :
    orbitBarycenter G x i = (Nat.card G : ℝ)⁻¹ * ∑ π : G, x (π.1.symm i) := by
  rw [orbitBarycenter_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp only [permVec_apply]

/-- For a convex `G`-invariant set `P` and `x ∈ P`, `orbitBarycenter G x ∈ P`. -/
theorem orbitBarycenter_mem_of_convex [Fintype ι] {G : Subgroup (Equiv.Perm ι)}
    {P : Set (ι → ℝ)} (hP : Convex ℝ P) (hInv : ∀ π ∈ G, ∀ y ∈ P, permVec π y ∈ P)
    {x : ι → ℝ} (hx : x ∈ P) : orbitBarycenter G x ∈ P := by
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  have hmem : Finset.univ.centerMass (fun _ : G ↦ (1 : ℝ)) (fun π : G ↦ permVec π.1 x) ∈ P :=
    hP.centerMass_mem (fun _ _ ↦ zero_le_one) (by simpa using hcard)
      (fun π _ ↦ hInv π.1 π.2 x hx)
  simpa [orbitBarycenter_def, Finset.centerMass, Nat.card_eq_fintype_card] using hmem

/-- `orbitBarycenter G x` is fixed by every permutation `π ∈ G`. -/
theorem permVec_orbitBarycenter_eq [Fintype ι] (G : Subgroup (Equiv.Perm ι))
    {π : Equiv.Perm ι} (hπ : π ∈ G) (x : ι → ℝ) :
    permVec π (orbitBarycenter G x) = orbitBarycenter G x := by
  let _ : Fintype G := Fintype.ofFinite G
  ext i; simp only [permVec_apply, orbitBarycenter_apply]; congr 1
  let e : G ≃ G := Equiv.mulLeft ⟨π, hπ⟩
  rw [← Fintype.sum_equiv e (fun τ : G ↦ x (τ.1.symm (π.symm i)))
    (fun σ : G ↦ x (σ.1.symm i)) fun _ ↦ rfl]

/-- Reynolds fixed-point reduction: on a finite coordinate type, a convex `G`-invariant set `P` is
nonempty iff its `G`-fixed slice `P ∩ {x | ∀ π ∈ G, permVec π x = x}` is nonempty. -/
theorem nonempty_inter_fixed_iff_of_permInvariant [Finite ι]
    {G : Subgroup (Equiv.Perm ι)} {P : Set (ι → ℝ)} (hP : Convex ℝ P)
    (hInv : ∀ π ∈ G, ∀ y ∈ P, permVec π y ∈ P) :
    (P ∩ {x | ∀ π ∈ G, permVec π x = x}).Nonempty ↔ P.Nonempty := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨Set.Nonempty.mono Set.inter_subset_left, fun ⟨x, hx⟩ ↦ ?_⟩
  exact ⟨orbitBarycenter G x, orbitBarycenter_mem_of_convex hP hInv hx,
    fun π hπ ↦ permVec_orbitBarycenter_eq G hπ x⟩

end PermActionAndReynoldsBarycenter

/-! ### 6. Nontrivial witnesses and separation on `Fin 2 → ℝ` -/

section Witnesses

private lemma convex_fin2_witnessSet :
    Convex ℝ {x : Fin 2 → ℝ | IsUnitIntervalVec x ∧ x 0 + x 1 ≤ 3 / 2} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hxi := hx.1 i; have hyi := hy.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hb hyi.1), by nlinarith⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2, hy.2]

private lemma convex_fin2_sepSet :
    Convex ℝ {x : Fin 2 → ℝ |
      IsUnitIntervalVec x ∧ x 0 + 3 * x 1 ≤ 3 ∧ 8 * x 0 - 3 * x 1 ≤ 6} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have hxi := hx.1 i; have hyi := hy.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hb hyi.1), by nlinarith⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]

/-- Nontrivial witness on `Fin 2 → ℝ`: on the symmetric polytope
`P = {x ∈ [0, 1]^2 | x 0 + x 1 ≤ 3 / 2}`, `(2 / 3, 2 / 3)` lies in `lsClosure P` (and
`ls0Closure P`) yet outside `integerHull P`, `(3 / 4, 3 / 4)` lies in `P` yet outside
`ls0Closure P`, two iterations collapse to `integerHull P`, and the `⊤`-orbit barycenter of
`(1, 0)` equals `(1 / 2, 1 / 2) ∈ P`. -/
theorem ls_fin2_closure_witness :
    let P : Set (Fin 2 → ℝ) := {x | IsUnitIntervalVec x ∧ x 0 + x 1 ≤ 3 / 2}
    let xFrac : Fin 2 → ℝ := fun _ ↦ 2 / 3
    let xOut : Fin 2 → ℝ := fun _ ↦ 3 / 4
    (xFrac ∈ lsClosure P ∧ xFrac ∈ ls0Closure P ∧ xFrac ∉ integerHull P) ∧
      (xOut ∈ P ∧ xOut ∉ ls0Closure P) ∧
      (ls0Iter 2 P = integerHull P ∧ lsIter 2 P = integerHull P ∧ xFrac ∉ lsIter 2 P) ∧
      (Equiv.swap (0 : Fin 2) 1 ∈ feasSymSubgroup P ∧
        orbitBarycenter (⊤ : Subgroup (Equiv.Perm (Fin 2))) ![1, 0] = ![1 / 2, 1 / 2] ∧
        ![(1 / 2 : ℝ), 1 / 2] ∈ P) := by
  classical
  intro P xFrac xOut
  have hConv : Convex ℝ P := convex_fin2_witnessSet
  have hUnit : ∀ x ∈ P, IsUnitIntervalVec x := fun _ hx ↦ hx.1
  let Y : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ := Matrix.of fun r c ↦ match r, c with
    | none, none => 1 | none, some _ => 2 / 3 | some _, none => 2 / 3
    | some 0, some 0 => 2 / 3 | some 1, some 1 => 2 / 3
    | some 0, some 1 => 1 / 3 | some 1, some 0 => 1 / 3
  have hSymm : Y.IsSymm := Matrix.IsSymm.ext fun r c ↦ by
    rcases r with _ | r <;> rcases c with _ | c
    · rfl
    · rfl
    · rfl
    · fin_cases r <;> fin_cases c <;> rfl
  have hY : IsLS0Matrix P xFrac Y := by
    refine isLS0Matrix_iff.mpr ⟨rfl, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
    · fin_cases i
      · refine mem_homogCone_iff.mpr ⟨2 / 3, ![1, 1 / 2], by norm_num,
          ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩, ?_⟩
        ext r; rcases r with _ | r
        · simp [Y]
        · fin_cases r
          · simp [Y]
          · simp [Y]; norm_num
      · refine mem_homogCone_iff.mpr ⟨2 / 3, ![1 / 2, 1], by norm_num,
          ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩, ?_⟩
        ext r; rcases r with _ | r
        · simp [Y]
        · fin_cases r
          · simp [Y]; norm_num
          · simp [Y]
    · fin_cases i
      · refine mem_homogCone_iff.mpr ⟨1 / 3, ![0, 1], by norm_num,
          ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩, ?_⟩
        ext r; rcases r with _ | r
        · simp [Y]; norm_num
        · fin_cases r
          · simp [Y]
          · simp [Y]; norm_num
      · refine mem_homogCone_iff.mpr ⟨1 / 3, ![1, 0], by norm_num,
          ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩, ?_⟩
        ext r; rcases r with _ | r
        · simp [Y]; norm_num
        · fin_cases r
          · simp [Y]; norm_num
          · simp [Y]
  have hxFrac_ls : xFrac ∈ lsClosure P := mem_lsClosure_iff.mpr ⟨Y, hSymm, hY⟩
  have hxFrac_ls0 : xFrac ∈ ls0Closure P := lsClosure_subset_ls0Closure P hxFrac_ls
  have hIntBound : ∀ y ∈ integerHull P, y 0 + y 1 ≤ 1 := by
    have hConvLe : Convex ℝ {y : Fin 2 → ℝ | y 0 + y 1 ≤ 1} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      nlinarith
    rw [integerHull_def]
    refine convexHull_min (fun y hy ↦ ?_) hConvLe
    obtain ⟨hyP, hyZ⟩ := hy
    have hyBin := isBinaryVec_of_unit_of_intPoints hUnit hyP hyZ
    rcases hyBin 0 with h0 | h0 <;> rcases hyBin 1 with h1 | h1
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
    · exfalso; have hySum := hyP.2; simp [h0, h1] at hySum; norm_num at hySum
  have hxFrac_not_int : xFrac ∉ integerHull P := fun h ↦ by
    have := hIntBound xFrac h; norm_num [xFrac] at this
  have hxOut_P : xOut ∈ P := ⟨fun _ ↦ by norm_num [xOut], by norm_num [xOut]⟩
  have hxOut_not_ls0 : xOut ∉ ls0Closure P := by
    intro h
    rcases (mem_bccStep_iff_of_convex hConv).mp (mem_ls0Closure_iff.mp h 0) with
      h0 | h1 | ⟨_, x₀, hx₀, x₁, hx₁, hxeq⟩
    · have := (mem_coordSlice_iff.mp h0).2; norm_num [xOut] at this
    · have := (mem_coordSlice_iff.mp h1).2; norm_num [xOut] at this
    · rw [mem_coordSlice_iff] at hx₀ hx₁
      have h_1 := congrFun hxeq 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xOut] at h_1
      have hx₀_le : x₀ 1 ≤ 1 := (hx₀.1.1 1).2
      have hx₁_le : x₁ 1 ≤ 1 / 2 := by linarith [hx₁.1.2, hx₁.2]
      nlinarith
  have hCollapse0 : ls0Iter 2 P = integerHull P := by
    simpa using ls0Iter_card_eq_integerHull hConv hUnit
  have hCollapse : lsIter 2 P = integerHull P := by
    simpa using lsIter_card_eq_integerHull hConv hUnit
  have hxFrac_not_iter2 : xFrac ∉ lsIter 2 P := by rw [hCollapse]; exact hxFrac_not_int
  have hSwapMem : Equiv.swap (0 : Fin 2) 1 ∈ feasSymSubgroup P := by
    rw [mem_feasSymSubgroup_iff]; intro x
    have hsum_eq : permVec (Equiv.swap (0 : Fin 2) 1) x 0 +
        permVec (Equiv.swap (0 : Fin 2) 1) x 1 = x 0 + x 1 := by simp [permVec_apply]; ring
    exact ⟨fun ⟨hu, hs⟩ ↦ ⟨isUnitIntervalVec_permVec _ hu, by linarith⟩,
      fun ⟨hu, hs⟩ ↦ ⟨(isUnitIntervalVec_permVec_iff _).mp hu, by linarith⟩⟩
  have hBary :
      orbitBarycenter (⊤ : Subgroup (Equiv.Perm (Fin 2))) ![1, 0] = ![1 / 2, 1 / 2] := by
    let _ : Fintype (⊤ : Subgroup (Equiv.Perm (Fin 2))) := Fintype.ofFinite _
    ext i; rw [orbitBarycenter_apply]
    have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 2))) = 2 := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_perm, Fintype.card_fin]; rfl
    have huniv : (Finset.univ : Finset (⊤ : Subgroup (Equiv.Perm (Fin 2)))) =
        {⟨1, trivial⟩, ⟨Equiv.swap 0 1, trivial⟩} := by
      ext ⟨σ, _⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hcases : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
      rcases hcases σ with rfl | rfl <;> [left; right] <;> rfl
    have hne : (⟨1, trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 2)))) ≠
        ⟨Equiv.swap 0 1, trivial⟩ := by
      intro h; have : (1 : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := congrArg Subtype.val h
      revert this; decide
    rw [hcard, huniv, Finset.sum_pair hne]
    fin_cases i
    · have h0 : (Equiv.symm (1 : Equiv.Perm (Fin 2))) 0 = 0 := rfl
      simp [h0]
    · have h1 : (Equiv.symm (1 : Equiv.Perm (Fin 2))) 1 = 1 := rfl
      simp [h1]
  have hBaryMem : ![(1 / 2 : ℝ), 1 / 2] ∈ P := ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩
  exact ⟨⟨hxFrac_ls, hxFrac_ls0, hxFrac_not_int⟩, ⟨hxOut_P, hxOut_not_ls0⟩,
    ⟨hCollapse0, hCollapse, hxFrac_not_iter2⟩, ⟨hSwapMem, hBary, hBaryMem⟩⟩

/-- Strict separation `lsClosure Q ⊂ ls0Closure Q = ls0MatrixClosure Q` on `Fin 2 → ℝ` for the
polytope `Q = {x ∈ [0, 1]^2 | x 0 + 3 * x 1 ≤ 3 ∧ 8 * x 0 - 3 * x 1 ≤ 6}` at `x = (1 / 2, 1 / 3)`.
-/
theorem ls_fin2_lsClosure_strict_subset_ls0Closure :
    let Q : Set (Fin 2 → ℝ) :=
      {x | IsUnitIntervalVec x ∧ x 0 + 3 * x 1 ≤ 3 ∧ 8 * x 0 - 3 * x 1 ≤ 6}
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    x ∈ ls0Closure Q ∧ x ∈ ls0MatrixClosure Q ∧ x ∉ lsClosure Q := by
  intro Q x
  have hConv : Convex ℝ Q := convex_fin2_sepSet
  have hx0 : (![0, 0] : Fin 2 → ℝ) ∈ Q :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num, by norm_num⟩
  have hx01 : (![0, 1] : Fin 2 → ℝ) ∈ Q :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num, by norm_num⟩
  have hx34 : (![3 / 4, 0] : Fin 2 → ℝ) ∈ Q :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num, by norm_num⟩
  have hx123 : (![1, 2 / 3] : Fin 2 → ℝ) ∈ Q :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num, by norm_num⟩
  have hx_ls0 : x ∈ ls0Closure Q := by
    refine mem_ls0Closure_iff.mpr fun i ↦ (mem_bccStep_iff_of_convex hConv).mpr ?_
    fin_cases i
    · right; right
      refine ⟨by norm_num [x], ![0, 0], mem_coordSlice_iff.mpr ⟨hx0, rfl⟩,
        ![1, 2 / 3], mem_coordSlice_iff.mpr ⟨hx123, rfl⟩, ?_⟩
      ext j; fin_cases j <;> norm_num [x]
    · right; right
      refine ⟨by norm_num [x], ![3 / 4, 0], mem_coordSlice_iff.mpr ⟨hx34, rfl⟩,
        ![0, 1], mem_coordSlice_iff.mpr ⟨hx01, rfl⟩, ?_⟩
      ext j; fin_cases j <;> norm_num [x]
  have hx_mat : x ∈ ls0MatrixClosure Q := (ls0Closure_eq_ls0MatrixClosure hConv) ▸ hx_ls0
  have hx_not_ls : x ∉ lsClosure Q := by
    intro h
    rcases mem_lsClosure_iff.mp h with ⟨Y, hSymm, hY⟩
    rcases isLS0Matrix_iff.mp hY with ⟨_, hdiag, hcol, _⟩
    rcases mem_homogCone_iff.mp (hcol 0) with ⟨lam₀, z₀, hlam₀, hz₀, hcol₀⟩
    rcases mem_homogCone_iff.mp (hcol 1) with ⟨lam₁, z₁, hlam₁, hz₁, hcol₁⟩
    have hx0' : x 0 = 1 / 2 := by norm_num [x]
    have hx1' : x 1 = 1 / 3 := by norm_num [x]
    have hlam₀_eq : lam₀ = 1 / 2 := by
      simpa [hx0', (hdiag 0).2.1] using (congrFun hcol₀ none).symm
    have hlam₁_eq : lam₁ = 1 / 3 := by
      simpa [hx1', (hdiag 1).2.1] using (congrFun hcol₁ none).symm
    have hz₀_0 : z₀ 0 = 1 := by
      have := congrFun hcol₀ (some 0)
      simp only [Option.elim_some, hlam₀_eq, (hdiag 0).2.2, hx0'] at this; linarith
    have hz₁_1 : z₁ 1 = 1 := by
      have := congrFun hcol₁ (some 1)
      simp only [Option.elim_some, hlam₁_eq, (hdiag 1).2.2, hx1'] at this; linarith
    have hz₀_1 : z₀ 1 = 2 / 3 := by
      have hA := hz₀.2.1; have hB := hz₀.2.2; rw [hz₀_0] at hA hB; linarith
    have hz₁_0 : z₁ 0 = 0 := by
      have hA := hz₁.2.1; have hB := (hz₁.1 0).1; rw [hz₁_1] at hA; linarith
    have hY10 : Y (some 1) (some 0) = 1 / 3 := by
      have := congrFun hcol₀ (some 1)
      simp only [Option.elim_some, hlam₀_eq, hz₀_1] at this; linarith
    have hY01 : Y (some 0) (some 1) = 0 := by
      have := congrFun hcol₁ (some 0)
      simp only [Option.elim_some, hlam₁_eq, hz₁_0, mul_zero] at this; exact this
    have hEq := hSymm.apply (some 0) (some 1)
    linarith
  exact ⟨hx_ls0, hx_mat, hx_not_ls⟩

end Witnesses

end Optimization
