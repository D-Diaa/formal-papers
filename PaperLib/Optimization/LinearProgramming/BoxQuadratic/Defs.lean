module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Box-Constrained Quadratic Programs: Feasible Set, Vertices, and Optimality Conditions

This module develops the foundational theory of finite-dimensional quadratic programs with unit-box
constraints:
$$\ell^* = \min_{x \in \mathbb{R}^\iota} \left\{ \tfrac{1}{2} x^\top Q x + c^\top x :
0 \le x \le e \right\},$$
where $Q \in \mathbb{R}^{\iota \times \iota}$ is symmetric and $c \in \mathbb{R}^\iota$:

1. **Unit hypercube and vertex characterization**: `PaperLib.Optimization.unitHypercube`,
   `PaperLib.Optimization.unitBoxVertices`, `PaperLib.Optimization.indicatorVertex`, convexity,
   compactness, closedness, Krein–Milman vertex convex-hull representation
   `PaperLib.Optimization.unitHypercube_eq_convexHull_vertices`, and extreme-point equivalence
   `PaperLib.Optimization.mem_extremePoints_unitHypercube_iff`.
2. **Active and interior index partition**: `PaperLib.Optimization.boxLowerActive`,
   `PaperLib.Optimization.boxInteriorIdx`, and `PaperLib.Optimization.boxUpperActive`, pairwise
   disjointness, exhaustiveness on `PaperLib.Optimization.unitHypercube`, and vertex
   characterization via empty interior index set.
3. **Quadratic objective, Weierstrass attainment, and concave vertex attainment**:
   `PaperLib.Optimization.boxQuadObj`, `PaperLib.Optimization.boxQuadVal`, Taylor increment
   formulas, convexity and strict convexity under `PosSemidef` and `PosDef`, attainment
   `PaperLib.Optimization.exists_isMinOn_boxQuadObj_unitHypercube`, and vertex attainment for
   concave objectives `PaperLib.Optimization.exists_mem_unitBoxVertices_isMinOn_of_neg_posSemidef`.
4. **First-order KKT and second-order optimality conditions**: `PaperLib.Optimization.IsBoxQPKKT`,
   `PaperLib.Optimization.boxCriticalCone`, `PaperLib.Optimization.IsBoxQPSecondOrder`, KKT and
   second-order necessity (`PaperLib.Optimization.exists_isBoxQPKKT_of_isLocalMinOn`,
   `PaperLib.Optimization.isBoxQPSecondOrder_of_isLocalMinOn`), principal interior submatrix
   positive semidefiniteness
   `PaperLib.Optimization.posSemidef_submatrix_boxInteriorIdx_of_isLocalMinOn`, Majthay's complete
   first- and second-order local minimizer equivalence
   `PaperLib.Optimization.isLocalMinOn_boxQuadObj_iff_kkt_and_secondOrder`, and `Fin 2` witnesses.

## Main definitions

- `PaperLib.Optimization.unitHypercube`, `PaperLib.Optimization.unitBoxVertices`,
  `PaperLib.Optimization.indicatorVertex`.
- `PaperLib.Optimization.boxLowerActive`, `PaperLib.Optimization.boxInteriorIdx`,
  `PaperLib.Optimization.boxUpperActive`.
- `PaperLib.Optimization.boxQuadObj`, `PaperLib.Optimization.boxQuadVal`.
- `PaperLib.Optimization.IsBoxQPKKT`, `PaperLib.Optimization.boxCriticalCone`,
  `PaperLib.Optimization.IsBoxQPSecondOrder`.

## Main results

- `PaperLib.Optimization.unitHypercube_eq_convexHull_vertices`,
  `PaperLib.Optimization.mem_extremePoints_unitHypercube_iff`,
  `PaperLib.Optimization.mem_unitBoxVertices_iff_boxInteriorIdx_eq_empty`.
- `PaperLib.Optimization.exists_isMinOn_boxQuadObj_unitHypercube`,
  `PaperLib.Optimization.exists_mem_unitBoxVertices_isMinOn_of_neg_posSemidef`.
- `PaperLib.Optimization.exists_isBoxQPKKT_of_isLocalMinOn`,
  `PaperLib.Optimization.isBoxQPSecondOrder_of_isLocalMinOn`,
  `PaperLib.Optimization.posSemidef_submatrix_boxInteriorIdx_of_isLocalMinOn`,
  `PaperLib.Optimization.isLocalMinOn_boxQuadObj_iff_kkt_and_secondOrder`.

## References

- O. L. Mangasarian and S. Fromovitz, *The Fritz John necessary optimality conditions in the
  presence of equality and inequality constraints*, J. Math. Anal. Appl. (1967),
  DOI: 10.1016/0022-247x(67)90163-1.
- J.-B. Hiriart-Urruty, J.-J. Strodiot, and V. H. Nguyen, *Generalized Hessian matrix and
  second-order optimality conditions for problems with $C^{1,1}$ data*, Appl. Math. Optim. (1984),
  DOI: 10.1007/bf01442169.
- S. Burer and D. Vandenbussche, *A finite branch-and-bound algorithm for nonconvex quadratic
  programming via semidefinite relaxations*, Math. Program. (2008),
  DOI: 10.1007/s10107-006-0080-6.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer (2006),
  DOI: 10.1007/978-0-387-40065-5.
- R. Fletcher, *Practical Methods of Optimization*, John Wiley & Sons (2000),
  DOI: 10.1002/9781118723203.
- O. L. Mangasarian, *Nonlinear Programming*, SIAM (1994), DOI: 10.1137/1.9781611971255.
-/

public section

open Matrix Set Optimization
open scoped BigOperators Topology

namespace PaperLib.Optimization

/-! ### Unit Box, Vertices, and Index Partition -/

section UnitBoxGeometry

variable {ι : Type*}

/-- The unit hypercube `[0, 1]^ι = {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}`. -/
@[expose] def unitHypercube (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional set equality for `PaperLib.Optimization.unitHypercube`. -/
lemma unitHypercube_def (ι : Type*) :
    unitHypercube ι = {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := rfl

/-- Membership in `PaperLib.Optimization.unitHypercube ι` means `0 ≤ x i ∧ x i ≤ 1` for every
`i`. -/
@[grind =] lemma mem_unitHypercube_iff {x : ι → ℝ} :
    x ∈ unitHypercube ι ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := .rfl

/-- The zero vector belongs to `PaperLib.Optimization.unitHypercube ι`. -/
theorem zero_mem_unitHypercube (ι : Type*) : (0 : ι → ℝ) ∈ unitHypercube ι :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The all-ones vector belongs to `PaperLib.Optimization.unitHypercube ι`. -/
theorem one_mem_unitHypercube (ι : Type*) : (fun _ : ι ↦ (1 : ℝ)) ∈ unitHypercube ι :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- `PaperLib.Optimization.unitHypercube ι` is nonempty for every index type `ι`. -/
theorem unitHypercube_nonempty (ι : Type*) : (unitHypercube ι).Nonempty :=
  ⟨0, zero_mem_unitHypercube ι⟩

/-- `PaperLib.Optimization.unitHypercube ι` as the Cartesian product of `[0, 1]` over `Set.univ`. -/
theorem unitHypercube_eq_pi_Icc (ι : Type*) :
    unitHypercube ι = Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp [mem_unitHypercube_iff, Pi.le_def, forall_and]

/-- `PaperLib.Optimization.unitHypercube ι` is convex over `ℝ`. -/
theorem convex_unitHypercube (ι : Type*) : Convex ℝ (unitHypercube ι) := by
  rw [unitHypercube_eq_pi_Icc]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

/-- For any index type `ι`, `PaperLib.Optimization.unitHypercube ι` is compact by Tychonoff's
theorem. -/
theorem isCompact_unitHypercube {ι : Type*} : IsCompact (unitHypercube ι) := by
  rw [unitHypercube_eq_pi_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `PaperLib.Optimization.unitHypercube ι` is closed in the product topology. -/
theorem isClosed_unitHypercube (ι : Type*) : IsClosed (unitHypercube ι) := by
  rw [unitHypercube_eq_pi_Icc]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- The set of binary vertices `{0, 1}^ι = {x : ι → ℝ | ∀ i, x i = 0 ∨ x i = 1}` of the unit
box. -/
@[expose] def unitBoxVertices (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, x i = 0 ∨ x i = 1}

/-- Definitional set equality for `PaperLib.Optimization.unitBoxVertices`. -/
lemma unitBoxVertices_def (ι : Type*) :
    unitBoxVertices ι = {x : ι → ℝ | ∀ i, x i = 0 ∨ x i = 1} := rfl

/-- Membership in `PaperLib.Optimization.unitBoxVertices ι` means `x i = 0 ∨ x i = 1` for every
`i`. -/
@[grind =] lemma mem_unitBoxVertices_iff {x : ι → ℝ} :
    x ∈ unitBoxVertices ι ↔ ∀ i, x i = 0 ∨ x i = 1 := .rfl

/-- Every vertex in `PaperLib.Optimization.unitBoxVertices ι` belongs to
`PaperLib.Optimization.unitHypercube ι`. -/
theorem unitBoxVertices_subset_unitHypercube (ι : Type*) : unitBoxVertices ι ⊆ unitHypercube ι := by
  intro x hx i
  rcases hx i with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- The zero vector is a vertex of `PaperLib.Optimization.unitHypercube ι`. -/
theorem zero_mem_unitBoxVertices (ι : Type*) : (0 : ι → ℝ) ∈ unitBoxVertices ι :=
  fun _ ↦ Or.inl rfl

/-- The all-ones vector is a vertex of `PaperLib.Optimization.unitHypercube ι`. -/
theorem one_mem_unitBoxVertices (ι : Type*) : (fun _ : ι ↦ (1 : ℝ)) ∈ unitBoxVertices ι :=
  fun _ ↦ Or.inr rfl

/-- For any finite index type `ι`, `PaperLib.Optimization.unitBoxVertices ι` is finite. -/
theorem finite_unitBoxVertices [Finite ι] : (unitBoxVertices ι).Finite := by
  have hsub : unitBoxVertices ι ⊆ {f : ι → ℝ | ∀ i, f i ∈ ({0, 1} : Set ℝ)} := by
    intro x hx i
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx i
  exact ((Set.finite_singleton (1 : ℝ)).insert 0 |> fun hf ↦
    Set.Finite.pi' fun _ ↦ hf).subset hsub

/-- Extreme points of `PaperLib.Optimization.unitHypercube ι` over `ℝ` coincide with binary
vertices `PaperLib.Optimization.unitBoxVertices ι`. -/
theorem mem_extremePoints_unitHypercube_iff (ι : Type*) {x : ι → ℝ} :
    x ∈ (unitHypercube ι).extremePoints ℝ ↔ x ∈ unitBoxVertices ι := by
  classical
  refine ⟨fun ⟨hxbox, hext⟩ i ↦ ?_, fun hv ↦ ⟨unitBoxVertices_subset_unitHypercube ι hv, ?_⟩⟩
  · by_contra hne
    push Not at hne
    obtain ⟨h0, h1⟩ := hxbox i
    have h0' : 0 < x i := lt_of_le_of_ne h0 (Ne.symm hne.1)
    have h1' : x i < 1 := lt_of_le_of_ne h1 hne.2
    let δ : ℝ := min (x i) (1 - x i) / 2
    have hδ : 0 < δ := by positivity
    let y₁ : ι → ℝ := Function.update x i (x i - δ)
    let y₂ : ι → ℝ := Function.update x i (x i + δ)
    have hy₁ : y₁ ∈ unitHypercube ι := fun j ↦ by
      rcases eq_or_ne j i with hj | hji
      · rw [hj]
        simp only [y₁, Function.update_self]
        have hle : δ ≤ x i := (div_le_self (by positivity) one_le_two).trans (min_le_left _ _)
        have hle1 : x i - δ ≤ 1 := by linarith
        exact ⟨sub_nonneg.mpr hle, hle1⟩
      · simpa [y₁, Function.update_of_ne hji] using hxbox j
    have hy₂ : y₂ ∈ unitHypercube ι := fun j ↦ by
      rcases eq_or_ne j i with hj | hji
      · rw [hj]
        simp only [y₂, Function.update_self]
        have hle : δ ≤ 1 - x i := (div_le_self (by positivity) one_le_two).trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      · simpa [y₂, Function.update_of_ne hji] using hxbox j
    have hseg : x ∈ openSegment ℝ y₁ y₂ := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      ext j
      rcases eq_or_ne j i with hj | hji
      · rw [hj]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₁, y₂, Function.update_self]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₁, y₂, Function.update_of_ne hji]
        ring
    have heq : y₁ = x := hext hy₁ hy₂ hseg
    have hi := congrFun heq i
    simp only [y₁, Function.update_self, sub_eq_self] at hi
    exact hδ.ne' hi
  · rintro y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hxy⟩
    ext i
    have hci : a * y₁ i + b * y₂ i = x i := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hxy i
    rcases hv i with h0 | h1
    · rw [h0] at hci ⊢
      have h1' : a * y₁ i = 0 := by
        nlinarith [(hy₁ i).1, (hy₁ i).2, (hy₂ i).1, (hy₂ i).2]
      exact (mul_eq_zero.mp h1').resolve_left ha.ne'
    · rw [h1] at hci ⊢
      have h1' : a * (1 - y₁ i) = 0 := by
        nlinarith [(hy₁ i).1, (hy₁ i).2, (hy₂ i).1, (hy₂ i).2]
      linarith [(mul_eq_zero.mp h1').resolve_left ha.ne']

/-- Every point of `PaperLib.Optimization.unitHypercube ι` lies in the convex hull of
`PaperLib.Optimization.unitBoxVertices ι` over any finite index type `ι`. -/
theorem unitHypercube_eq_convexHull_vertices [Finite ι] :
    unitHypercube ι = convexHull ℝ (unitBoxVertices ι) := by
  classical
  let _ := Fintype.ofFinite ι
  refine Subset.antisymm ?_
    ((convex_unitHypercube ι).convexHull_subset_iff.mpr (unitBoxVertices_subset_unitHypercube ι))
  intro x hx
  have hind : ∀ s : Finset ι, ∀ b : ι → ℝ, b ∈ unitBoxVertices ι →
      (fun i ↦ if i ∈ s then x i else b i) ∈ convexHull ℝ (unitBoxVertices ι) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro b hb
      simpa using subset_convexHull ℝ (unitBoxVertices ι) hb
    | insert a s ha ih =>
      intro b hb
      let b₀ : ι → ℝ := fun i ↦ if i = a then 0 else b i
      let b₁ : ι → ℝ := fun i ↦ if i = a then 1 else b i
      have hb₀ : b₀ ∈ unitBoxVertices ι := fun i ↦ by
        by_cases hi : i = a
        · simp [b₀, hi]
        · simpa [b₀, hi] using hb i
      have hb₁ : b₁ ∈ unitBoxVertices ι := fun i ↦ by
        by_cases hi : i = a
        · simp [b₁, hi]
        · simpa [b₁, hi] using hb i
      have hz₀ := ih b₀ hb₀
      have hz₁ := ih b₁ hb₁
      have hcomb : (fun i ↦ if i ∈ insert a s then x i else b i) =
          (1 - x a) • (fun i ↦ if i ∈ s then x i else b₀ i) +
            x a • (fun i ↦ if i ∈ s then x i else b₁ i) := by
        ext i
        simp only [Finset.mem_insert, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₀, b₁]
        by_cases hia : i = a
        · subst hia
          simp only [true_or, ↓reduceIte, ha]
          ring
        · simp only [hia, false_or, ↓reduceIte]
          split_ifs <;> ring
      rw [hcomb]
      exact (convex_convexHull ℝ (unitBoxVertices ι)) hz₀ hz₁
        (sub_nonneg.mpr (hx a).2) (hx a).1 (by ring)
  simpa using hind Finset.univ 0 (zero_mem_unitBoxVertices ι)

/-- The vertex of `PaperLib.Optimization.unitHypercube ι` equal to `0` on `L` and `1` on `Lᶜ`. -/
@[expose] noncomputable def indicatorVertex (L : Set ι) : ι → ℝ :=
  Set.indicator Lᶜ (fun _ ↦ (1 : ℝ))

/-- Definitional formula for `PaperLib.Optimization.indicatorVertex`. -/
lemma indicatorVertex_apply (L : Set ι) (i : ι) :
    indicatorVertex L i = Set.indicator Lᶜ (fun _ ↦ (1 : ℝ)) i := rfl

/-- Evaluation of `PaperLib.Optimization.indicatorVertex L` on `i ∈ L`. -/
@[simp, grind =] lemma indicatorVertex_apply_of_mem {L : Set ι} {i : ι} (hi : i ∈ L) :
    indicatorVertex L i = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi) _

/-- Evaluation of `PaperLib.Optimization.indicatorVertex L` on `i ∉ L`. -/
@[simp, grind =] lemma indicatorVertex_apply_of_notMem {L : Set ι} {i : ι} (hi : i ∉ L) :
    indicatorVertex L i = 1 :=
  Set.indicator_of_mem (Set.mem_compl hi) _

/-- Every `PaperLib.Optimization.indicatorVertex L` belongs to
`PaperLib.Optimization.unitBoxVertices ι`. -/
theorem indicatorVertex_mem_unitBoxVertices (L : Set ι) :
    indicatorVertex L ∈ unitBoxVertices ι := by
  intro i
  by_cases hi : i ∈ L
  · exact Or.inl (indicatorVertex_apply_of_mem hi)
  · exact Or.inr (indicatorVertex_apply_of_notMem hi)

/-- Lower active index set `𝕃(x) = {i | x i = 0}`. -/
@[expose] def boxLowerActive (x : ι → ℝ) : Set ι := {i | x i = 0}

/-- Strictly interior index set `𝔹(x) = {i | 0 < x i ∧ x i < 1}`. -/
@[expose] def boxInteriorIdx (x : ι → ℝ) : Set ι := {i | 0 < x i ∧ x i < 1}

/-- Upper active index set `𝕌(x) = {i | x i = 1}`. -/
@[expose] def boxUpperActive (x : ι → ℝ) : Set ι := {i | x i = 1}

/-- Definitional equality for `PaperLib.Optimization.boxLowerActive`. -/
lemma boxLowerActive_def (x : ι → ℝ) : boxLowerActive x = {i | x i = 0} := rfl

/-- Definitional equality for `PaperLib.Optimization.boxInteriorIdx`. -/
lemma boxInteriorIdx_def (x : ι → ℝ) : boxInteriorIdx x = {i | 0 < x i ∧ x i < 1} := rfl

/-- Definitional equality for `PaperLib.Optimization.boxUpperActive`. -/
lemma boxUpperActive_def (x : ι → ℝ) : boxUpperActive x = {i | x i = 1} := rfl

/-- Membership in `PaperLib.Optimization.boxLowerActive x`. -/
@[simp, grind =] lemma mem_boxLowerActive_iff {x : ι → ℝ} {i : ι} :
    i ∈ boxLowerActive x ↔ x i = 0 := .rfl

/-- Membership in `PaperLib.Optimization.boxInteriorIdx x`. -/
@[simp, grind =] lemma mem_boxInteriorIdx_iff {x : ι → ℝ} {i : ι} :
    i ∈ boxInteriorIdx x ↔ 0 < x i ∧ x i < 1 := .rfl

/-- Membership in `PaperLib.Optimization.boxUpperActive x`. -/
@[simp, grind =] lemma mem_boxUpperActive_iff {x : ι → ℝ} {i : ι} :
    i ∈ boxUpperActive x ↔ x i = 1 := .rfl

/-- `PaperLib.Optimization.boxLowerActive x` and `PaperLib.Optimization.boxInteriorIdx x` are
disjoint. -/
theorem boxLowerActive_disjoint_boxInteriorIdx (x : ι → ℝ) :
    Disjoint (boxLowerActive x) (boxInteriorIdx x) :=
  Set.disjoint_left.mpr fun _ hi0 hiB ↦ hiB.1.ne' hi0

/-- `PaperLib.Optimization.boxLowerActive x` and `PaperLib.Optimization.boxUpperActive x` are
disjoint. -/
theorem boxLowerActive_disjoint_boxUpperActive (x : ι → ℝ) :
    Disjoint (boxLowerActive x) (boxUpperActive x) :=
  Set.disjoint_left.mpr fun _ hi0 hi1 ↦ zero_ne_one (hi0.symm.trans hi1)

/-- `PaperLib.Optimization.boxInteriorIdx x` and `PaperLib.Optimization.boxUpperActive x` are
disjoint. -/
theorem boxInteriorIdx_disjoint_boxUpperActive (x : ι → ℝ) :
    Disjoint (boxInteriorIdx x) (boxUpperActive x) :=
  Set.disjoint_left.mpr fun _ hiB hi1 ↦ hiB.2.ne hi1

/-- Every coordinate `i` of `x ∈ PaperLib.Optimization.unitHypercube ι` lies in `𝕃(x)`, `𝔹(x)`, or
`𝕌(x)`. -/
theorem mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) (i : ι) :
    i ∈ boxLowerActive x ∨ i ∈ boxInteriorIdx x ∨ i ∈ boxUpperActive x := by
  obtain ⟨h0, h1⟩ := hx i
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · exact Or.inl h0'.symm
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact Or.inr (Or.inr h1')
    · exact Or.inr (Or.inl ⟨h0', h1'⟩)

/-- A point `x ∈ PaperLib.Optimization.unitHypercube ι` is a vertex iff its interior index set
`𝔹(x)` is empty. -/
theorem mem_unitBoxVertices_iff_boxInteriorIdx_eq_empty {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    x ∈ unitBoxVertices ι ↔ boxInteriorIdx x = ∅ := by
  refine ⟨fun hv ↦ Set.eq_empty_iff_forall_notMem.mpr fun i hiB ↦ ?_, fun hemp i ↦ ?_⟩
  · rcases hv i with h0 | h1
    · exact hiB.1.ne' h0
    · exact hiB.2.ne h1
  · rcases mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive hx i with hiL | hiB | hiU
    · exact Or.inl hiL
    · rw [hemp] at hiB; exact False.elim hiB
    · exact Or.inr hiU

/-- Lower active set of `PaperLib.Optimization.indicatorVertex L` equals `L`. -/
@[simp] theorem boxLowerActive_indicatorVertex (L : Set ι) :
    boxLowerActive (indicatorVertex L) = L := by
  ext i
  by_cases hi : i ∈ L <;> simp [hi]

/-- Interior index set of `PaperLib.Optimization.indicatorVertex L` is empty. -/
@[simp] theorem boxInteriorIdx_indicatorVertex (L : Set ι) :
    boxInteriorIdx (indicatorVertex L) = ∅ :=
  (mem_unitBoxVertices_iff_boxInteriorIdx_eq_empty
    (unitBoxVertices_subset_unitHypercube ι (indicatorVertex_mem_unitBoxVertices L))).mp
    (indicatorVertex_mem_unitBoxVertices L)

/-- Upper active set of `PaperLib.Optimization.indicatorVertex L` equals `Lᶜ`. -/
@[simp] theorem boxUpperActive_indicatorVertex (L : Set ι) :
    boxUpperActive (indicatorVertex L) = Lᶜ := by
  ext i
  by_cases hi : i ∈ L <;> simp [hi]

end UnitBoxGeometry

/-! ### Box-Constrained Quadratic Objective, Optimal Value, and Attainment -/

section BoxQPObjective

variable {ι : Type*} [Fintype ι]

/-- Quadratic objective $q(x) = \frac{1}{2} x^\top Q x + c^\top x$ for box-constrained quadratic
programming. -/
@[expose] noncomputable def boxQuadObj (Q : Matrix ι ι ℝ) (c x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + c ⬝ᵥ x

/-- Definitional formula for `PaperLib.Optimization.boxQuadObj`. -/
lemma boxQuadObj_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) :
    boxQuadObj Q c x = (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + c ⬝ᵥ x := rfl

/-- `PaperLib.Optimization.boxQuadObj` agrees with `Optimization.qpObj`. -/
theorem boxQuadObj_eq_qpObj (Q : Matrix ι ι ℝ) (c x : ι → ℝ) :
    boxQuadObj Q c x = qpObj Q c x := by
  rw [boxQuadObj_def, qpObj_def, add_comm]

/-- Evaluating `PaperLib.Optimization.boxQuadObj` at `0` yields `0`. -/
@[simp, grind =] lemma boxQuadObj_zero (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    boxQuadObj Q c 0 = 0 := by
  simp [boxQuadObj_def]

/-- Evaluating `PaperLib.Optimization.boxQuadObj` with zero Hessian yields `c ⬝ᵥ x`. -/
@[simp, grind =] lemma boxQuadObj_zero_matrix (c x : ι → ℝ) :
    boxQuadObj (0 : Matrix ι ι ℝ) c x = c ⬝ᵥ x := by
  simp [boxQuadObj_def]

/-- Evaluating `PaperLib.Optimization.boxQuadObj` with zero linear term yields
`(1 / 2) * (x ⬝ᵥ Q *ᵥ x)`. -/
@[simp, grind =] lemma boxQuadObj_zero_linear (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    boxQuadObj Q 0 x = (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) := by
  simp [boxQuadObj_def]

/-- `PaperLib.Optimization.boxQuadObj Q c` is continuous on `ι → ℝ`. -/
theorem continuous_boxQuadObj (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    Continuous (boxQuadObj Q c) := by
  simpa only [funext (boxQuadObj_eq_qpObj Q c)] using continuous_qpObj Q c

/-- Exact Taylor increment identity for `PaperLib.Optimization.boxQuadObj` when `Q` is symmetric. -/
theorem boxQuadObj_add {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c x d : ι → ℝ) :
    boxQuadObj Q c (x + d) =
      boxQuadObj Q c x + (Q *ᵥ x + c) ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (Q *ᵥ d)) := by
  simp only [boxQuadObj_eq_qpObj, qpObj_add hQ, one_div, add_comm (Q *ᵥ x) c]

/-- Exact difference identity `q(y) - q(x)` for `PaperLib.Optimization.boxQuadObj` when `Q` is
symmetric. -/
theorem boxQuadObj_sub_eq {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c x y : ι → ℝ) :
    boxQuadObj Q c y - boxQuadObj Q c x =
      (Q *ᵥ x + c) ⬝ᵥ (y - x) + (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (Q *ᵥ (y - x))) := by
  have h := boxQuadObj_add hQ c x (y - x)
  rw [add_sub_cancel] at h
  linarith

/-- When `Q` is positive semidefinite, `PaperLib.Optimization.boxQuadObj Q c` is convex on
`Set.univ`. -/
theorem convexOn_boxQuadObj_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (c : ι → ℝ) :
    ConvexOn ℝ Set.univ (boxQuadObj Q c) := by
  simpa only [funext (boxQuadObj_eq_qpObj Q c)] using convexOn_qpObj_of_posSemidef hQ c

/-- When `Q` is positive definite, `PaperLib.Optimization.boxQuadObj Q c` is strictly convex on
`Set.univ`. -/
theorem strictConvexOn_boxQuadObj_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (c : ι → ℝ) :
    StrictConvexOn ℝ Set.univ (boxQuadObj Q c) := by
  simpa only [funext (boxQuadObj_eq_qpObj Q c)] using strictConvexOn_qpObj_of_posDef hQ c

/-- Optimal value $\ell^* = \min_{x \in [0, 1]^\iota} q(x)$ of a box-constrained quadratic
program. -/
@[expose] noncomputable def boxQuadVal (Q : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  sInf (boxQuadObj Q c '' unitHypercube ι)

/-- Definitional formula for `PaperLib.Optimization.boxQuadVal`. -/
lemma boxQuadVal_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    boxQuadVal Q c = sInf (boxQuadObj Q c '' unitHypercube ι) := rfl

/-- The image of `PaperLib.Optimization.unitHypercube ι` under
`PaperLib.Optimization.boxQuadObj Q c` is bounded below. -/
theorem bddBelow_boxQuadObj_unitHypercube (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    BddBelow (boxQuadObj Q c '' unitHypercube ι) :=
  (isCompact_unitHypercube.image (continuous_boxQuadObj Q c)).bddBelow

/-- Weierstrass attainment: every `(Q, c)` attains its minimum over
`PaperLib.Optimization.unitHypercube ι`. -/
theorem exists_isMinOn_boxQuadObj_unitHypercube (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    ∃ x ∈ unitHypercube ι, IsMinOn (boxQuadObj Q c) (unitHypercube ι) x :=
  isCompact_unitHypercube.exists_isMinOn (unitHypercube_nonempty ι)
    (continuous_boxQuadObj Q c).continuousOn

/-- For every feasible `x ∈ PaperLib.Optimization.unitHypercube ι`,
`boxQuadVal Q c ≤ boxQuadObj Q c x`. -/
theorem boxQuadVal_le_of_mem {Q : Matrix ι ι ℝ} {c x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    boxQuadVal Q c ≤ boxQuadObj Q c x :=
  csInf_le (bddBelow_boxQuadObj_unitHypercube Q c) ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `PaperLib.Optimization.boxQuadVal`. -/
theorem le_boxQuadVal_iff {Q : Matrix ι ι ℝ} {c : ι → ℝ} {r : ℝ} :
    r ≤ boxQuadVal Q c ↔ ∀ x ∈ unitHypercube ι, r ≤ boxQuadObj Q c x := by
  rw [boxQuadVal_def, le_csInf_iff (bddBelow_boxQuadObj_unitHypercube Q c)
    ((unitHypercube_nonempty ι).image (boxQuadObj Q c))]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- A feasible `x ∈ PaperLib.Optimization.unitHypercube ι` minimizes `boxQuadObj Q c` on
`unitHypercube ι` iff `boxQuadObj Q c x = boxQuadVal Q c`. -/
theorem isMinOn_boxQuadObj_iff_eq_boxQuadVal {Q : Matrix ι ι ℝ} {c x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    IsMinOn (boxQuadObj Q c) (unitHypercube ι) x ↔ boxQuadObj Q c x = boxQuadVal Q c :=
  ⟨fun hmin ↦ le_antisymm (le_boxQuadVal_iff.mpr fun _ hy ↦ hmin hy) (boxQuadVal_le_of_mem hx),
    fun heq _ hy ↦ heq.symm ▸ boxQuadVal_le_of_mem hy⟩

private lemma concave_step_le [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : (-Q).PosSemidef)
    (c x : ι → ℝ) (hx : x ∈ unitHypercube ι) (i : ι) :
    min (boxQuadObj Q c (Function.update x i 0)) (boxQuadObj Q c (Function.update x i 1)) ≤
      boxQuadObj Q c x := by
  have hsymm : Q.IsSymm := by
    have hs := hQ.isHermitian
    ext a b
    have h := congrFun (congrFun hs a) b
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, star_trivial, neg_inj] at h
    exact h
  let e : ι → ℝ := Pi.single i 1
  have hQii : Q i i ≤ 0 := by
    have hnn : 0 ≤ star e ⬝ᵥ ((-Q) *ᵥ e) := hQ.dotProduct_mulVec_nonneg e
    have heq : star e ⬝ᵥ ((-Q) *ᵥ e) = -(Q i i) := by
      dsimp [e]
      rw [star_trivial, single_dotProduct, one_mul, mulVec_single]
      simp
    linarith
  have hupd0 : Function.update x i 0 = x + (-x i) • e := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [e]
    · simp [e, hji]
  have hupd1 : Function.update x i 1 = x + (1 - x i) • e := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [e]
    · simp [e, hji]
  have hval : ∀ t : ℝ, boxQuadObj Q c (x + t • e) =
      boxQuadObj Q c x + t * ((Q *ᵥ x + c) ⬝ᵥ e) + (1 / 2 : ℝ) * t ^ 2 * Q i i := by
    intro t
    rw [boxQuadObj_add hsymm, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    have hquad : e ⬝ᵥ (Q *ᵥ e) = Q i i := by
      dsimp [e]
      rw [single_dotProduct, one_mul, mulVec_single]
      simp
    rw [hquad]
    simp only [smul_eq_mul]
    ring
  rw [hupd0, hupd1, hval (-x i), hval (1 - x i)]
  obtain ⟨hx0, hx1⟩ := hx i
  have hlin : (1 - x i) * ((-x i) * ((Q *ᵥ x + c) ⬝ᵥ e)) +
      x i * ((1 - x i) * ((Q *ᵥ x + c) ⬝ᵥ e)) = 0 := by ring
  have hq0 : (1 / 2 : ℝ) * (-x i) ^ 2 * Q i i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hQii
  have hq1 : (1 / 2 : ℝ) * (1 - x i) ^ 2 * Q i i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hQii
  have hcombo : (1 - x i) * (boxQuadObj Q c x + (-x i) * ((Q *ᵥ x + c) ⬝ᵥ e) +
      (1 / 2 : ℝ) * (-x i) ^ 2 * Q i i) +
      x i * (boxQuadObj Q c x + (1 - x i) * ((Q *ᵥ x + c) ⬝ᵥ e) +
      (1 / 2 : ℝ) * (1 - x i) ^ 2 * Q i i) ≤ boxQuadObj Q c x := by
    nlinarith [sub_nonneg.mpr hx1, hlin]
  by_contra hlt
  push Not at hlt
  have ha : boxQuadObj Q c x < boxQuadObj Q c x + (-x i) * ((Q *ᵥ x + c) ⬝ᵥ e) +
      (1 / 2 : ℝ) * (-x i) ^ 2 * Q i i := (lt_min_iff.mp hlt).1
  have hb : boxQuadObj Q c x < boxQuadObj Q c x + (1 - x i) * ((Q *ᵥ x + c) ⬝ᵥ e) +
      (1 / 2 : ℝ) * (1 - x i) ^ 2 * Q i i := (lt_min_iff.mp hlt).2
  rcases eq_or_lt_of_le hx0 with hx0' | hx0'
  · rw [← hx0'] at ha; norm_num at ha
  · rcases eq_or_lt_of_le hx1 with hx1' | hx1'
    · rw [hx1', sub_self] at hb; norm_num at hb
    · have h1 : (1 - x i) * boxQuadObj Q c x < (1 - x i) * (boxQuadObj Q c x +
          (-x i) * ((Q *ᵥ x + c) ⬝ᵥ e) + (1 / 2 : ℝ) * (-x i) ^ 2 * Q i i) :=
        mul_lt_mul_of_pos_left ha (sub_pos.mpr hx1')
      have h2 : x i * boxQuadObj Q c x < x i * (boxQuadObj Q c x +
          (1 - x i) * ((Q *ᵥ x + c) ⬝ᵥ e) + (1 / 2 : ℝ) * (1 - x i) ^ 2 * Q i i) :=
        mul_lt_mul_of_pos_left hb hx0'
      linarith

/-- For a concave quadratic objective (`(-Q).PosSemidef`), the global minimum over
`PaperLib.Optimization.unitHypercube ι` is attained at a binary vertex in
`PaperLib.Optimization.unitBoxVertices ι`. -/
theorem exists_mem_unitBoxVertices_isMinOn_of_neg_posSemidef {Q : Matrix ι ι ℝ}
    (hQ : (-Q).PosSemidef) (c : ι → ℝ) :
    ∃ v ∈ unitBoxVertices ι, IsMinOn (boxQuadObj Q c) (unitHypercube ι) v := by
  classical
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_boxQuadObj_unitHypercube Q c
  have hind : ∀ s : Finset ι, ∃ y ∈ unitHypercube ι,
      (∀ i ∈ s, y i = 0 ∨ y i = 1) ∧ boxQuadObj Q c y ≤ boxQuadObj Q c x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), le_rfl⟩
    | insert a s ha ih =>
      obtain ⟨y, hy, hys, hle⟩ := ih
      have hy0 : Function.update y a 0 ∈ unitHypercube ι := fun j ↦ by
        rcases eq_or_ne j a with rfl | hja
        · simp [zero_le_one]
        · simpa [hja] using hy j
      have hy1 : Function.update y a 1 ∈ unitHypercube ι := fun j ↦ by
        rcases eq_or_ne j a with rfl | hja
        · simp [zero_le_one]
        · simpa [hja] using hy j
      rcases le_total (boxQuadObj Q c (Function.update y a 0))
          (boxQuadObj Q c (Function.update y a 1)) with h01 | h10
      · refine ⟨Function.update y a 0, hy0, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | his
          · simp
          · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
            simpa [hne] using hys i his
        · exact (min_eq_left h01 ▸ concave_step_le hQ c y hy a).trans hle
      · refine ⟨Function.update y a 1, hy1, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | his
          · simp
          · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
            simpa [hne] using hys i his
        · exact (min_eq_right h10 ▸ concave_step_le hQ c y hy a).trans hle
  obtain ⟨v, _hvbox, hvvert, hvle⟩ := hind Finset.univ
  refine ⟨v, fun i ↦ hvvert i (Finset.mem_univ i), fun z hz ↦ hvle.trans (hmin hz)⟩

end BoxQPObjective

/-! ### First-Order KKT and Second-Order Optimality Conditions -/

section BoxQPOptimality

variable {ι : Type*} [Fintype ι]

/-- First-order Karush–Kuhn–Tucker (KKT) optimality conditions for `(BoxQP)`:
`x ∈ [0, 1]^ι`, `Q x + c + u - v = 0`, `u = 0` off `𝕌(x)`, `v = 0` off `𝕃(x)`, and `u, v ≥ 0`. -/
@[expose] def IsBoxQPKKT (Q : Matrix ι ι ℝ) (c x u v : ι → ℝ) : Prop :=
  x ∈ unitHypercube ι ∧ Q *ᵥ x + c + u - v = 0 ∧
    (∀ i ∉ boxUpperActive x, u i = 0) ∧ (∀ i ∉ boxLowerActive x, v i = 0) ∧
    (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i)

/-- Definitional equality for `PaperLib.Optimization.IsBoxQPKKT`. -/
lemma isBoxQPKKT_def (Q : Matrix ι ι ℝ) (c x u v : ι → ℝ) :
    IsBoxQPKKT Q c x u v =
      (x ∈ unitHypercube ι ∧ Q *ᵥ x + c + u - v = 0 ∧
        (∀ i ∉ boxUpperActive x, u i = 0) ∧ (∀ i ∉ boxLowerActive x, v i = 0) ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i)) := rfl

/-- Characterization of `PaperLib.Optimization.IsBoxQPKKT`. -/
@[grind =] lemma isBoxQPKKT_iff {Q : Matrix ι ι ℝ} {c x u v : ι → ℝ} :
    IsBoxQPKKT Q c x u v ↔
      x ∈ unitHypercube ι ∧ Q *ᵥ x + c + u - v = 0 ∧
        (∀ i ∉ boxUpperActive x, u i = 0) ∧ (∀ i ∉ boxLowerActive x, v i = 0) ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) := .rfl

/-- Equivalent `𝕃(x) ∪ 𝔹(x)` / `𝔹(x) ∪ 𝕌(x)` complementarity form of `IsBoxQPKKT`. -/
theorem isBoxQPKKT_iff_union {Q : Matrix ι ι ℝ} {c x u v : ι → ℝ} :
    IsBoxQPKKT Q c x u v ↔
      x ∈ unitHypercube ι ∧ Q *ᵥ x + c + u - v = 0 ∧
        (∀ i ∈ boxLowerActive x ∪ boxInteriorIdx x, u i = 0) ∧
        (∀ i ∈ boxInteriorIdx x ∪ boxUpperActive x, v i = 0) ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) := by
  rw [isBoxQPKKT_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
  have hu : (∀ i ∉ boxUpperActive x, u i = 0) ↔
      ∀ i ∈ boxLowerActive x ∪ boxInteriorIdx x, u i = 0 := by
    refine ⟨fun h i hi ↦ h i ?_, fun h i hi ↦ h i ?_⟩
    · rcases hi with hiL | hiB
      · exact Set.disjoint_left.mp (boxLowerActive_disjoint_boxUpperActive x) hiL
      · exact Set.disjoint_left.mp (boxInteriorIdx_disjoint_boxUpperActive x) hiB
    · rcases mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive hx i with hiL | hiB | hiU
      · exact Or.inl hiL
      · exact Or.inr hiB
      · exact absurd hiU hi
  have hv : (∀ i ∉ boxLowerActive x, v i = 0) ↔
      ∀ i ∈ boxInteriorIdx x ∪ boxUpperActive x, v i = 0 := by
    refine ⟨fun h i hi ↦ h i ?_, fun h i hi ↦ h i ?_⟩
    · rcases hi with hiB | hiU
      · exact (Set.disjoint_left.mp (boxLowerActive_disjoint_boxInteriorIdx x) · hiB)
      · exact (Set.disjoint_left.mp (boxLowerActive_disjoint_boxUpperActive x) · hiU)
    · rcases mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive hx i with hiL | hiB | hiU
      · exact absurd hiL hi
      · exact Or.inl hiB
      · exact Or.inr hiU
  rw [hu, hv]

/-- Cone of feasible critical directions `D(x) = {d | (Q x + c) ⬝ᵥ d = 0, d_𝕃 ≥ 0, d_𝕌 ≤ 0}`. -/
@[expose] def boxCriticalCone (Q : Matrix ι ι ℝ) (c x : ι → ℝ) : Set (ι → ℝ) :=
  {d | (Q *ᵥ x + c) ⬝ᵥ d = 0 ∧
    (∀ i ∈ boxLowerActive x, 0 ≤ d i) ∧ (∀ i ∈ boxUpperActive x, d i ≤ 0)}

/-- Definitional equality for `PaperLib.Optimization.boxCriticalCone`. -/
lemma boxCriticalCone_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) :
    boxCriticalCone Q c x =
      {d | (Q *ᵥ x + c) ⬝ᵥ d = 0 ∧
        (∀ i ∈ boxLowerActive x, 0 ≤ d i) ∧ (∀ i ∈ boxUpperActive x, d i ≤ 0)} := rfl

/-- Membership in `PaperLib.Optimization.boxCriticalCone Q c x`. -/
@[grind =] lemma mem_boxCriticalCone_iff {Q : Matrix ι ι ℝ} {c x d : ι → ℝ} :
    d ∈ boxCriticalCone Q c x ↔
      (Q *ᵥ x + c) ⬝ᵥ d = 0 ∧
        (∀ i ∈ boxLowerActive x, 0 ≤ d i) ∧ (∀ i ∈ boxUpperActive x, d i ≤ 0) := .rfl

/-- Second-order optimality condition `0 ≤ d ⬝ᵥ (Q *ᵥ d)` for all critical directions
`d ∈ boxCriticalCone Q c x`. -/
@[expose] def IsBoxQPSecondOrder (Q : Matrix ι ι ℝ) (c x : ι → ℝ) : Prop :=
  ∀ d ∈ boxCriticalCone Q c x, 0 ≤ d ⬝ᵥ (Q *ᵥ d)

/-- Definitional equality for `PaperLib.Optimization.IsBoxQPSecondOrder`. -/
lemma isBoxQPSecondOrder_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) :
    IsBoxQPSecondOrder Q c x = ∀ d ∈ boxCriticalCone Q c x, 0 ≤ d ⬝ᵥ (Q *ᵥ d) := rfl

/-- Characterization of `PaperLib.Optimization.IsBoxQPSecondOrder`. -/
@[grind =] lemma isBoxQPSecondOrder_iff {Q : Matrix ι ι ℝ} {c x : ι → ℝ} :
    IsBoxQPSecondOrder Q c x ↔ ∀ d ∈ boxCriticalCone Q c x, 0 ≤ d ⬝ᵥ (Q *ᵥ d) := .rfl

/-- First-order KKT necessity for any local minimizer of `(BoxQP)` with symmetric `Q`. -/
theorem exists_isBoxQPKKT_of_isLocalMinOn {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {c x : ι → ℝ} (hx : x ∈ unitHypercube ι)
    (hmin : IsLocalMinOn (boxQuadObj Q c) (unitHypercube ι) x) :
    ∃ u v : ι → ℝ, IsBoxQPKKT Q c x u v := by
  classical
  let A : Matrix (ι ⊕ ι) ι ℝ :=
    Matrix.of fun k j ↦ match k with
      | Sum.inl i => if i = j then 1 else 0
      | Sum.inr i => if i = j then -1 else 0
  let b : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
  have hfeas : ∀ y, IsQPFeasible A b y ↔ y ∈ unitHypercube ι := by
    intro y
    rw [isQPFeasible_iff, Sum.forall, mem_unitHypercube_iff]
    have h1 : (∀ i : ι, (A *ᵥ y) (Sum.inl i) ≤ b (Sum.inl i)) ↔ ∀ i, y i ≤ 1 :=
      forall_congr' fun i ↦ by simp [A, b, mulVec, dotProduct]
    have h2 : (∀ i : ι, (A *ᵥ y) (Sum.inr i) ≤ b (Sum.inr i)) ↔ ∀ i, 0 ≤ y i :=
      forall_congr' fun i ↦ by simp [A, b, mulVec, dotProduct]
    rw [h1, h2]
    exact forall_and.symm.trans (forall_congr' fun _ ↦ and_comm)
  have hset : qpFeasibleSet A b = unitHypercube ι := by ext y; exact hfeas y
  have hmin' : IsLocalMinOn (qpObj Q c) (qpFeasibleSet A b) x := by
    rwa [hset, show qpObj Q c = boxQuadObj Q c from funext fun y ↦ (boxQuadObj_eq_qpObj Q c y).symm]
  obtain ⟨lam, _, hnonneg, hcomp, hstat⟩ :=
    exists_isQPKKT_of_isLocalMinOn hQ ((hfeas x).mpr hx) hmin'
  refine ⟨fun i ↦ lam (Sum.inl i), fun i ↦ lam (Sum.inr i), hx, ?_, ?_, ?_,
    fun i ↦ hnonneg (Sum.inl i), fun i ↦ hnonneg (Sum.inr i)⟩
  · ext j
    have hj := congrFun hstat j
    have hmul : (Aᵀ *ᵥ lam) j = lam (Sum.inl j) - lam (Sum.inr j) := by
      simp [A, mulVec, dotProduct, Fintype.sum_sum_type]
      ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
    linarith
  · intro i hiU
    have hci := hcomp (Sum.inl i)
    have hmul : (A *ᵥ x) (Sum.inl i) - b (Sum.inl i) = x i - 1 := by
      simp [A, b, mulVec, dotProduct]
    rw [hmul] at hci
    have hne : x i - 1 ≠ 0 := sub_ne_zero.mpr hiU
    exact (mul_eq_zero.mp hci).resolve_right hne
  · intro i hiL
    have hci := hcomp (Sum.inr i)
    have hmul : (A *ᵥ x) (Sum.inr i) - b (Sum.inr i) = -x i := by
      simp [A, b, mulVec, dotProduct]
    rw [hmul] at hci
    have hne : -x i ≠ 0 := neg_ne_zero.mpr hiL
    exact (mul_eq_zero.mp hci).resolve_right hne

omit [Fintype ι] in
private lemma exists_pos_step_mem_unitHypercube [Finite ι] {x d : ι → ℝ} (hx : x ∈ unitHypercube ι)
    (hdL : ∀ i ∈ boxLowerActive x, 0 ≤ d i) (hdU : ∀ i ∈ boxUpperActive x, d i ≤ 0) :
    ∃ T > 0, ∀ t ∈ Set.Ioo (0 : ℝ) T, x + t • d ∈ unitHypercube ι := by
  classical
  let _ := Fintype.ofFinite ι
  let bound : ι → ℝ := fun i ↦
    if 0 < d i then (1 - x i) / d i else if d i < 0 then x i / (-d i) else 1
  have hbound_pos : ∀ i, 0 < bound i := by
    intro i
    dsimp [bound]
    split_ifs with hpos hneg
    · have hlt : x i < 1 := by
        rcases eq_or_lt_of_le (hx i).2 with h1 | h1
        · exact absurd (hdU i h1) hpos.not_ge
        · exact h1
      exact div_pos (sub_pos.mpr hlt) hpos
    · have hgt : 0 < x i := by
        rcases eq_or_lt_of_le (hx i).1 with h0 | h0
        · exact absurd (hdL i h0.symm) hneg.not_ge
        · exact h0
      exact div_pos hgt (neg_pos.mpr hneg)
    · exact zero_lt_one
  let s : Finset ℝ := insert 1 (Finset.univ.image bound)
  let T : ℝ := s.min' (Finset.insert_nonempty 1 _)
  have hT_pos : 0 < T := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hbound_pos i
  refine ⟨T, hT_pos, fun t ⟨ht0, htT⟩ i ↦ ?_⟩
  have hle_bi : T ≤ bound i :=
    Finset.min'_le s (bound i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bound (Finset.mem_univ i)))
  have ht_bi : t ≤ bound i := htT.le.trans hle_bi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (d i) 0 with hneg | hzero | hpos
  · have hbi : bound i = x i / (-d i) := by simp [bound, hneg.not_gt, hneg]
    rw [hbi] at ht_bi
    have hnd : 0 < -d i := neg_pos.mpr hneg
    have hmul : t * (-d i) ≤ x i := (le_div_iff₀ hnd).mp ht_bi
    have hle1 : x i + t * d i ≤ 1 := by nlinarith [(hx i).2]
    exact ⟨by linarith, hle1⟩
  · rw [hzero, mul_zero, add_zero]
    exact hx i
  · have hbi : bound i = (1 - x i) / d i := by simp [bound, hpos]
    rw [hbi] at ht_bi
    have hmul : t * d i ≤ 1 - x i := (le_div_iff₀ hpos).mp ht_bi
    have hge0 : 0 ≤ x i + t * d i := by nlinarith [(hx i).1]
    exact ⟨hge0, by linarith⟩

/-- Second-order necessary optimality condition for any local minimizer of `(BoxQP)` with
symmetric `Q`. -/
theorem isBoxQPSecondOrder_of_isLocalMinOn {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {c x : ι → ℝ} (hx : x ∈ unitHypercube ι)
    (hmin : IsLocalMinOn (boxQuadObj Q c) (unitHypercube ι) x) :
    IsBoxQPSecondOrder Q c x := by
  intro d ⟨hgrad, hdL, hdU⟩
  obtain ⟨T, hT, hstep⟩ := exists_pos_step_mem_unitHypercube hx hdL hdU
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin
  obtain ⟨U, hU, hle⟩ := hmin
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hVopen, hxV, hVU⟩ := hU
  have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hmemV : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • d ∈ V := htend (hVopen.mem_nhds hxV)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmemV
  let t : ℝ := min (T / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_T : t < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hxt_box : x + t • d ∈ unitHypercube ι := hstep t ⟨ht_pos, ht_lt_T⟩
  have hxt_V : x + t • d ∈ V := hball (by simpa [Real.norm_eq_abs, abs_of_pos ht_pos] using ht_lt_δ)
  have hle_t := hle (x + t • d) (hVU ⟨hxt_V, hxt_box⟩)
  rw [boxQuadObj_add hQ, dotProduct_smul, hgrad, smul_zero, add_zero,
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hle_t
  have hsq : 0 < (1 / 2 : ℝ) * (t * t) := by positivity
  by_contra hneg
  push Not at hneg
  have hlt : boxQuadObj Q c x + (1 / 2 : ℝ) * (t * (t * (d ⬝ᵥ (Q *ᵥ d)))) < boxQuadObj Q c x := by
    nlinarith
  linarith

/-- Positive semidefiniteness of the interior principal block $Q_{\mathbb{B}\mathbb{B}} \succeq 0$
from KKT and second-order optimality conditions. -/
theorem posSemidef_submatrix_boxInteriorIdx_of_isBoxQPSecondOrder {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) {c x u v : ι → ℝ} (hkkt : IsBoxQPKKT Q c x u v)
    (hso : IsBoxQPSecondOrder Q c x) :
    (Q.submatrix (Subtype.val : boxInteriorIdx x → ι) Subtype.val).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · ext ⟨i, _⟩ ⟨j, _⟩
    simp [Matrix.conjTranspose_apply, hQ.apply j i]
  · let d : ι → ℝ := fun i ↦ if hi : i ∈ boxInteriorIdx x then y ⟨i, hi⟩ else 0
    have hd_neg : ∀ {i}, i ∉ boxInteriorIdx x → d i = 0 := fun {i} hi ↦ by
      change (if h : i ∈ boxInteriorIdx x then y ⟨i, h⟩ else 0) = 0
      split_ifs
      rfl
    have hd_cone : d ∈ boxCriticalCone Q c x := by
      refine ⟨?_, fun i hiL ↦ ?_, fun i hiU ↦ ?_⟩
      · have hgradB : ∀ i ∈ boxInteriorIdx x, (Q *ᵥ x + c) i = 0 := by
          intro i hiB
          have hui : u i = 0 :=
            hkkt.2.2.1 i (Set.disjoint_left.mp (boxInteriorIdx_disjoint_boxUpperActive x) hiB)
          have hvi : v i = 0 :=
            hkkt.2.2.2.1 i (fun hiL ↦ Set.disjoint_left.mp
              (boxLowerActive_disjoint_boxInteriorIdx x) hiL hiB)
          have hst := congrFun hkkt.2.1 i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hui, hvi, add_zero, sub_zero] at hst
          exact hst
        simp only [dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hiB : i ∈ boxInteriorIdx x
        · simp [hgradB i hiB]
        · rw [hd_neg hiB, mul_zero]
      · have hiB : i ∉ boxInteriorIdx x :=
          Set.disjoint_left.mp (boxLowerActive_disjoint_boxInteriorIdx x) hiL
        rw [hd_neg hiB]
      · have hiB : i ∉ boxInteriorIdx x := fun hi ↦
          Set.disjoint_left.mp (boxInteriorIdx_disjoint_boxUpperActive x) hi hiU
        rw [hd_neg hiB]
    have hqd := hso d hd_cone
    have hquad : star y ⬝ᵥ
        ((Q.submatrix (Subtype.val : boxInteriorIdx x → ι) Subtype.val) *ᵥ y) =
        d ⬝ᵥ (Q *ᵥ d) := by
      simp only [dotProduct, mulVec, star_trivial, Matrix.submatrix_apply]
      have hsplit : ∀ f : ι → ℝ, (∑ j : ι, f j) =
          (∑ j : boxInteriorIdx x, f j.1) +
            ∑ j : {j : ι // ¬ j ∈ boxInteriorIdx x}, f j.1 :=
        fun f ↦ (Fintype.sum_subtype_add_sum_subtype (· ∈ boxInteriorIdx x) f).symm
      rw [hsplit]
      have hz₁ : ∑ i : {i : ι // ¬ i ∈ boxInteriorIdx x}, d i.1 * ∑ j : ι, Q i.1 j * d j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hd_neg i.2, zero_mul]
      rw [hz₁, add_zero]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      rw [hsplit (fun j ↦ Q i.1 j * d j)]
      have hz₂ : ∑ j : {j : ι // ¬ j ∈ boxInteriorIdx x}, Q i.1 j.1 * d j.1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hd_neg j.2, mul_zero]
      rw [hz₂, add_zero]
      simp only [d, i.2, ↓reduceDIte]
      congr 1
      exact Fintype.sum_congr _ _ fun j ↦ by simp [j.2]
    linarith

/-- For any local minimizer `x` of `(BoxQP)` with symmetric `Q`, the principal interior block
$Q_{\mathbb{B}\mathbb{B}}$ is positive semidefinite. -/
theorem posSemidef_submatrix_boxInteriorIdx_of_isLocalMinOn {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {c x : ι → ℝ} (hx : x ∈ unitHypercube ι)
    (hmin : IsLocalMinOn (boxQuadObj Q c) (unitHypercube ι) x) :
    (Q.submatrix (Subtype.val : boxInteriorIdx x → ι) Subtype.val).PosSemidef := by
  obtain ⟨u, v, hkkt⟩ := exists_isBoxQPKKT_of_isLocalMinOn hQ hx hmin
  exact posSemidef_submatrix_boxInteriorIdx_of_isBoxQPSecondOrder hQ hkkt
    (isBoxQPSecondOrder_of_isLocalMinOn hQ hx hmin)

/-- **Majthay's first- and second-order characterization** of local minimizers of `(BoxQP)`:
`x ∈ unitHypercube ι` is a local minimizer of `boxQuadObj Q c` on `unitHypercube ι` iff KKT and
second-order conditions hold at `x`. -/
theorem isLocalMinOn_boxQuadObj_iff_kkt_and_secondOrder {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {c x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    IsLocalMinOn (boxQuadObj Q c) (unitHypercube ι) x ↔
      (∃ u v : ι → ℝ, IsBoxQPKKT Q c x u v) ∧ IsBoxQPSecondOrder Q c x := by
  classical
  refine ⟨fun hmin ↦ ⟨exists_isBoxQPKKT_of_isLocalMinOn hQ hx hmin,
    isBoxQPSecondOrder_of_isLocalMinOn hQ hx hmin⟩, fun ⟨⟨u, v, hkkt⟩, hso⟩ ↦ ?_⟩
  let g : ι → ℝ := Q *ᵥ x + c
  have hgL : ∀ i ∈ boxLowerActive x, 0 ≤ g i := by
    intro i hiL
    have hui : u i = 0 :=
      hkkt.2.2.1 i (Set.disjoint_left.mp (boxLowerActive_disjoint_boxUpperActive x) hiL)
    have hst := congrFun hkkt.2.1 i
    simp only [g, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hui, add_zero] at hst ⊢
    linarith [hkkt.2.2.2.2.2 i]
  have hgB : ∀ i ∈ boxInteriorIdx x, g i = 0 := by
    intro i hiB
    have hui : u i = 0 :=
      hkkt.2.2.1 i (Set.disjoint_left.mp (boxInteriorIdx_disjoint_boxUpperActive x) hiB)
    have hvi : v i = 0 :=
      hkkt.2.2.2.1 i (fun hiL ↦ Set.disjoint_left.mp
        (boxLowerActive_disjoint_boxInteriorIdx x) hiL hiB)
    have hst := congrFun hkkt.2.1 i
    simp only [g, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hui, hvi, add_zero, sub_zero] at hst ⊢
    exact hst
  have hgU : ∀ i ∈ boxUpperActive x, g i ≤ 0 := by
    intro i hiU
    have hvi : v i = 0 :=
      hkkt.2.2.2.1 i (fun hiL ↦ Set.disjoint_left.mp
        (boxLowerActive_disjoint_boxUpperActive x) hiL hiU)
    have hst := congrFun hkkt.2.1 i
    simp only [g, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hvi, sub_zero] at hst ⊢
    linarith [hkkt.2.2.2.2.1 i]
  let strictIdx : Finset ι :=
    Finset.univ.filter fun i ↦
      (i ∈ boxLowerActive x ∧ 0 < g i) ∨ (i ∈ boxUpperActive x ∧ g i < 0)
  let M : ℝ := ∑ i : ι, ∑ j : ι, |Q i j|
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hne : strictIdx.Nonempty
  · let μ : ℝ := (strictIdx.image fun i ↦ |g i|).min' (hne.image _)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_min'_iff]
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      rcases (Finset.mem_filter.mp hi).2 with ⟨_, hpos⟩ | ⟨_, hneg⟩
      · exact abs_pos.mpr hpos.ne'
      · exact abs_pos.mpr hneg.ne
    let δ : ℝ := μ / (2 * (M + 1))
    have hδ_pos : 0 < δ := div_pos hμ_pos (by positivity)
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Metric.ball x δ ∩ unitHypercube ι,
      Set.inter_comm (Metric.ball x δ) (unitHypercube ι) ▸
        inter_mem_nhdsWithin (unitHypercube ι) (Metric.ball_mem_nhds x hδ_pos),
      fun y ⟨hyball, hybox⟩ ↦ ?_⟩
    have hy_dist : ∀ i, |y i - x i| < δ := fun i ↦ by
      simpa [Real.norm_eq_abs, Real.dist_eq] using (dist_pi_lt_iff hδ_pos).mp hyball i
    let d₁ : ι → ℝ := fun i ↦ if i ∈ strictIdx then 0 else y i - x i
    let d₂ : ι → ℝ := fun i ↦ if i ∈ strictIdx then y i - x i else 0
    have hd₂_neg : ∀ {i}, i ∉ strictIdx → d₂ i = 0 := fun {i} hi ↦ by
      dsimp [d₂]
      split_ifs
      rfl
    have hd_split : y - x = d₁ + d₂ := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, d₁, d₂]
      split_ifs <;> ring
    have hd₁_cone : d₁ ∈ boxCriticalCone Q c x := by
      refine ⟨?_, fun i hiL ↦ ?_, fun i hiU ↦ ?_⟩
      · simp only [dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases his : i ∈ strictIdx
        · simp [d₁, his]
        · have hgi0 : g i = 0 := by
            rcases mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive hx i with hiL | hiB | hiU
            · exact le_antisymm (not_lt.mp fun hlt ↦ his (Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, Or.inl ⟨hiL, hlt⟩⟩)) (hgL i hiL)
            · exact hgB i hiB
            · exact le_antisymm (hgU i hiU) (not_lt.mp fun hlt ↦ his (Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, Or.inr ⟨hiU, hlt⟩⟩))
          simp [g, hgi0]
      · by_cases his : i ∈ strictIdx
        · simp [d₁, his]
        · simp only [d₁, his, ↓reduceIte]
          rw [show x i = 0 from hiL, sub_zero]
          exact (hybox i).1
      · by_cases his : i ∈ strictIdx
        · simp [d₁, his]
        · simp only [d₁, his, ↓reduceIte]
          rw [show x i = 1 from hiU, sub_nonpos]
          exact (hybox i).2
    have hquad₁ : 0 ≤ d₁ ⬝ᵥ (Q *ᵥ d₁) := hso d₁ hd₁_cone
    have hd₁_bound : ∀ i, |d₁ i| ≤ δ := fun i ↦ by
      dsimp [d₁]
      split_ifs
      · simpa only [abs_zero] using hδ_pos.le
      · exact (hy_dist i).le
    have hd₂_bound : ∀ i, |d₂ i| ≤ δ := fun i ↦ by
      dsimp [d₂]
      split_ifs
      · exact (hy_dist i).le
      · simpa only [abs_zero] using hδ_pos.le
    have hrem : |d₁ ⬝ᵥ (Q *ᵥ d₂) + (1 / 2 : ℝ) * (d₂ ⬝ᵥ (Q *ᵥ d₂))| ≤
        (M * δ) * ∑ i ∈ strictIdx, |y i - x i| := by
      have hcomm : d₁ ⬝ᵥ (Q *ᵥ d₂) = d₂ ⬝ᵥ (Q *ᵥ d₁) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQ.apply j i]; ring
      have hrewrite : d₁ ⬝ᵥ (Q *ᵥ d₂) + (1 / 2 : ℝ) * (d₂ ⬝ᵥ (Q *ᵥ d₂)) =
          ∑ i ∈ strictIdx, (y i - x i) *
            ∑ j : ι, Q i j * (d₁ j + (1 / 2 : ℝ) * d₂ j) := by
        rw [hcomm]
        simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ strictIdx)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ strictIdx),
            ∑ j : ι, (d₂ i * (Q i j * d₁ j) + 1 / 2 * (d₂ i * (Q i j * d₂ j))) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [hd₂_neg (Finset.mem_filter.mp hi).2]
            simp
        rw [hz, add_zero, Finset.filter_univ_mem]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [d₂, hi, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hrewrite, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, mul_comm (M * δ)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hrow : ∑ j : ι, |Q i j * (d₁ j + (1 / 2 : ℝ) * d₂ j)| ≤
          ∑ j : ι, |Q i j| * δ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have htri : |d₁ j + (1 / 2 : ℝ) * d₂ j| ≤ |d₁ j| + (1 / 2 : ℝ) * |d₂ j| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
        have hzero : d₁ j = 0 ∨ d₂ j = 0 := by
          by_cases hj : j ∈ strictIdx
          · exact Or.inl (by dsimp [d₁]; split_ifs; rfl)
          · exact Or.inr (hd₂_neg hj)
        rcases hzero with h0 | h0
        · have habs0 : |d₁ j| = 0 := by simp [h0]
          linarith [htri, hd₂_bound j, abs_nonneg (d₂ j)]
        · have habs0 : |d₂ j| = 0 := by simp [h0]
          linarith [htri, hd₁_bound j]
      refine hrow.trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
      exact Finset.single_le_sum (f := fun k : ι ↦ ∑ j : ι, |Q k j|)
        (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hlin₂ : μ * ∑ i ∈ strictIdx, |y i - x i| ≤ g ⬝ᵥ d₂ := by
      have heq : g ⬝ᵥ d₂ = ∑ i ∈ strictIdx, |g i| * |y i - x i| := by
        rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ strictIdx)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ strictIdx), g i * d₂ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hd₂_neg (Finset.mem_filter.mp hi).2, mul_zero]
        rw [hz, add_zero, Finset.filter_univ_mem]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [d₂, hi, ↓reduceIte]
        rcases (Finset.mem_filter.mp hi).2 with ⟨hiL, hpos⟩ | ⟨hiU, hneg⟩
        · have hy0 : 0 ≤ y i - x i := by rw [show x i = 0 from hiL, sub_zero]; exact (hybox i).1
          rw [abs_of_pos hpos, abs_of_nonneg hy0]
        · have hy1 : y i - x i ≤ 0 := by rw [show x i = 1 from hiU, sub_nonpos]; exact (hybox i).2
          rw [abs_of_neg hneg, abs_of_nonpos hy1]; ring
      rw [heq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
        (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)) (abs_nonneg _)
    have hMδ : M * δ ≤ μ := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hlin₁ : g ⬝ᵥ d₁ = 0 := hd₁_cone.1
    have hdiff : boxQuadObj Q c y - boxQuadObj Q c x =
        g ⬝ᵥ d₁ + g ⬝ᵥ d₂ + (1 / 2 : ℝ) * (d₁ ⬝ᵥ (Q *ᵥ d₁)) +
          (d₁ ⬝ᵥ (Q *ᵥ d₂) + (1 / 2 : ℝ) * (d₂ ⬝ᵥ (Q *ᵥ d₂))) := by
      rw [boxQuadObj_sub_eq hQ, hd_split]
      dsimp [g]
      simp only [dotProduct_add, add_dotProduct, mulVec_add]
      have hcomm : d₂ ⬝ᵥ (Q *ᵥ d₁) = d₁ ⬝ᵥ (Q *ᵥ d₂) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQ.apply j i]; ring
      rw [hcomm]
      ring
    have hsum_nn : 0 ≤ ∑ i ∈ strictIdx, |y i - x i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have habs_le := (abs_le.mp hrem).1
    have hlow : -(μ * ∑ i ∈ strictIdx, |y i - x i|) ≤
        d₁ ⬝ᵥ (Q *ᵥ d₂) + (1 / 2 : ℝ) * (d₂ ⬝ᵥ (Q *ᵥ d₂)) := by
      nlinarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun y hybox ↦ ?_
    have hd_cone : y - x ∈ boxCriticalCone Q c x := by
      refine ⟨Finset.sum_eq_zero fun i _ ↦ ?_, fun i hiL ↦ ?_, fun i hiU ↦ ?_⟩
      · have hgi0 : g i = 0 := by
          rcases mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive hx i with hiL | hiB | hiU
          · exact le_antisymm (not_lt.mp fun hlt ↦ by
              have hmem : i ∈ strictIdx :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ⟨hiL, hlt⟩⟩
              rw [hne] at hmem; exact Finset.notMem_empty i hmem) (hgL i hiL)
          · exact hgB i hiB
          · exact le_antisymm (hgU i hiU) (not_lt.mp fun hlt ↦ by
              have hmem : i ∈ strictIdx :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr ⟨hiU, hlt⟩⟩
              rw [hne] at hmem; exact Finset.notMem_empty i hmem)
        simp [g, hgi0]
      · simp only [Pi.sub_apply]
        rw [show x i = 0 from hiL, sub_zero]
        exact (hybox i).1
      · simp only [Pi.sub_apply]
        rw [show x i = 1 from hiU, sub_nonpos]
        exact (hybox i).2
    have hdiff := boxQuadObj_sub_eq hQ c x y
    have hgrad : (Q *ᵥ x + c) ⬝ᵥ (y - x) = 0 := hd_cone.1
    have hquad : 0 ≤ (y - x) ⬝ᵥ (Q *ᵥ (y - x)) := hso (y - x) hd_cone
    linarith

end BoxQPOptimality

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def boxWitnessMatFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 2 else 0

private lemma boxWitnessMatFin2_isSymm : boxWitnessMatFin2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boxWitnessMatFin2]

/-- Concrete indefinite `Fin 2` witness illustrating KKT, second-order optimality, interior block
positive semidefiniteness, and strict local vs global minimizer separation on
`unitHypercube (Fin 2)`. -/
private theorem exists_indefinite_boxQP_local_vs_global_witness_fin2 :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (c xLoc xGlob : Fin 2 → ℝ),
      Q.IsSymm ∧ ¬ Q.PosSemidef ∧ ¬ (-Q).PosSemidef ∧
      xLoc ∈ unitHypercube (Fin 2) ∧ xGlob ∈ unitHypercube (Fin 2) ∧
      (∃ u v, IsBoxQPKKT Q c xLoc u v) ∧ IsBoxQPSecondOrder Q c xLoc ∧
      IsLocalMinOn (boxQuadObj Q c) (unitHypercube (Fin 2)) xLoc ∧
      IsMinOn (boxQuadObj Q c) (unitHypercube (Fin 2)) xGlob ∧
      boxQuadObj Q c xGlob < boxQuadObj Q c xLoc := by
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else (-1 : ℝ)
  let xLoc : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else (1 / 2 : ℝ)
  let xGlob : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else (1 / 2 : ℝ)
  have hxLoc : xLoc ∈ unitHypercube (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [xLoc]
  have hxGlob : xGlob ∈ unitHypercube (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [xGlob]
  have hQ_not_psd : ¬ boxWitnessMatFin2.PosSemidef := by
    intro hpsd
    have h0 := hpsd.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    simp [boxWitnessMatFin2, dotProduct, mulVec] at h0
    norm_num at h0
  have hQ_not_nsd : ¬ (-boxWitnessMatFin2).PosSemidef := by
    intro hnsd
    have h1 := hnsd.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 1 then 1 else 0)
    simp [boxWitnessMatFin2, dotProduct, mulVec] at h1
    norm_num at h1
  let u : Fin 2 → ℝ := 0
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else 0
  have hkkt : IsBoxQPKKT boxWitnessMatFin2 c xLoc u v := by
    refine ⟨hxLoc, ?_, ?_, ?_, fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num [v]⟩
    · ext i
      fin_cases i <;> simp [boxWitnessMatFin2, c, xLoc, u, v, mulVec, dotProduct]
    · intro i _
      rfl
    · intro i hiL
      fin_cases i
      · exact absurd (rfl : xLoc 0 = 0) hiL
      · rfl
  have hso : IsBoxQPSecondOrder boxWitnessMatFin2 c xLoc := by
    intro d hd
    have hquad : d ⬝ᵥ (boxWitnessMatFin2 *ᵥ d) = -(d 0) ^ 2 + 2 * (d 1) ^ 2 := by
      simp [boxWitnessMatFin2, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hgrad : (boxWitnessMatFin2 *ᵥ xLoc + c) ⬝ᵥ d = (1 / 4 : ℝ) * d 0 := by
      simp [boxWitnessMatFin2, xLoc, c, dotProduct, mulVec, Fin.sum_univ_two]
    have hd0 : d 0 = 0 := by linarith [hd.1, hgrad]
    rw [hquad, hd0]
    positivity
  have hloc : IsLocalMinOn (boxQuadObj boxWitnessMatFin2 c) (unitHypercube (Fin 2)) xLoc :=
    (isLocalMinOn_boxQuadObj_iff_kkt_and_secondOrder boxWitnessMatFin2_isSymm hxLoc).mpr
      ⟨⟨u, v, hkkt⟩, hso⟩
  have hglob : IsMinOn (boxQuadObj boxWitnessMatFin2 c) (unitHypercube (Fin 2)) xGlob := by
    intro y hy
    change boxQuadObj boxWitnessMatFin2 c xGlob ≤ boxQuadObj boxWitnessMatFin2 c y
    have hval_y : boxQuadObj boxWitnessMatFin2 c y =
        -(1 / 2 : ℝ) * (y 0) ^ 2 + (1 / 4 : ℝ) * y 0 + (y 1 - 1 / 2) ^ 2 - (1 / 4 : ℝ) := by
      simp [boxQuadObj_def, boxWitnessMatFin2, c, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    have hval_g : boxQuadObj boxWitnessMatFin2 c xGlob = -(1 / 2 : ℝ) := by
      simp [boxQuadObj_def, boxWitnessMatFin2, c, xGlob, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [hval_y, hval_g]
    obtain ⟨hy00, hy01⟩ := hy 0
    have hquad0 : 0 ≤ (1 / 2 : ℝ) * y 0 * (1 - y 0) := by nlinarith
    have hsq1 : 0 ≤ (y 1 - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith [hsq1]
  have hlt : boxQuadObj boxWitnessMatFin2 c xGlob < boxQuadObj boxWitnessMatFin2 c xLoc := by
    have h1 : boxQuadObj boxWitnessMatFin2 c xGlob = -(1 / 2 : ℝ) := by
      simp [boxQuadObj_def, boxWitnessMatFin2, c, xGlob, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    have h2 : boxQuadObj boxWitnessMatFin2 c xLoc = -(1 / 4 : ℝ) := by
      simp [boxQuadObj_def, boxWitnessMatFin2, c, xLoc, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    linarith
  exact ⟨boxWitnessMatFin2, c, xLoc, xGlob, boxWitnessMatFin2_isSymm, hQ_not_psd, hQ_not_nsd,
    hxLoc, hxGlob, ⟨u, v, hkkt⟩, hso, hloc, hglob, hlt⟩

end Witnesses

end PaperLib.Optimization
