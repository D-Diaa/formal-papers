module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphonInterop.SimpleGraphBridge
public import PaperLib.Combinatorics.Hypergraph.CutNorm

import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback

/-!
# Matrix, Kernel, and `2`-Uniform Hypergraph Cut-Norm Equivalences and Grothendieck Sandwich

This module establishes sharp cross-stack equivalences between discrete matrix cut norms, analytic
symmetric-kernel cut norms on finite uniform probability spaces, unit-interval step-graphon cut
norms, and `2`-uniform hypergraph cut norms (`Hypergraph.cutNorm`) under standard Lean axioms:

1. **Discrete Matrix Cut Norms and Bilinear Rounding** (`matrixRectPairing`, `matrixTestPairing`,
   `matrixCutNormRect`, `matrixCutNormPmOne`):
   - `{0, 1}` rectangular cut norm `‖A‖_□` and `{-1, +1}` Grothendieck-form cut norm `‖A‖_{∞→1}`
     for real `V × V` matrices on finite vertex types, defined via total `Finset.sup'` maxima;
   - exact `[0, 1]` bilinear indicator rounding
     (`abs_matrixTestPairing_Icc_zero_one_le_matrixCutNormRect`, no factor loss) and `[-1, 1]`
     extreme-point rounding (`abs_matrixTestPairing_Icc_neg_one_one_le_matrixCutNormPmOne`).
2. **Grothendieck Factor-`4` Sandwich, Kernel Bridges, and `2`-Uniform Hypergraph Cut Norm**
   (`cutNorm_rect_vs_pmOne_sandwich`, `cutNorm_graphon_eq_matrixCutNorm`,
   `hypergraphCutNorm_two_one_eq_matrixCutNormRect`):
   - `‖A‖_□ ≤ ‖A‖_{∞→1} ≤ 4 ‖A‖_□` for both finite matrices and `SymmKernel`s, together with
     concrete nonzero witnesses attaining the lower ratio `1` on `Fin 1` and the upper ratio `4` on
     `Fin 2`;
   - `symmKernelOfMatrix` identifying `cutNorm` and `cutNormSigned` on `(V, uniformOn Set.univ)`
     with `matrixCutNormRect` and `matrixCutNormPmOne`, and equating the unit-interval graphon cut
     distance `‖W_{G₁} - W_{G₂}‖_□` with `matrixCutNormRect (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ)`;
   - exact equality between the `2`-uniform order-`1` hypergraph cut norm `Hypergraph.cutNorm 1`
     (and `Hypergraph.SymUniform.discrepancy 1`) and `matrixCutNormRect`.

## Main declarations

- `SimpleGraph.GraphonInterop.matrixRectPairing`,
  `SimpleGraph.GraphonInterop.matrixTestPairing`,
  `SimpleGraph.GraphonInterop.matrixCutNormRect`,
  `SimpleGraph.GraphonInterop.matrixCutNormPmOne`,
  `SimpleGraph.GraphonInterop.symmKernelOfMatrix`.
- `SimpleGraph.GraphonInterop.matrixCutNorm_rect_vs_pmOne_sandwich`,
  `SimpleGraph.GraphonInterop.cutNorm_rect_vs_pmOne_sandwich`,
  `SimpleGraph.GraphonInterop.witness_matrixCutNorm_pmOne_eq_rect`,
  `SimpleGraph.GraphonInterop.witness_matrixCutNorm_pmOne_eq_four_mul_rect`.
- `SimpleGraph.GraphonInterop.cutNorm_symmKernelOfMatrix_eq_matrixCutNormRect`,
  `SimpleGraph.GraphonInterop.cutNormSigned_symmKernelOfMatrix_eq_matrixCutNormPmOne`,
  `SimpleGraph.GraphonInterop.cutNorm_graphon_eq_matrixCutNorm`,
  `SimpleGraph.GraphonInterop.hypergraphCutNorm_two_one_eq_matrixCutNormRect`,
  `SimpleGraph.GraphonInterop.discrepancy_symUniform_two_eq_matrixCutNormRect`.

## References

- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §§8.1–8.2.
- S. Janson, *Graphons, cut norm and distance, couplings and rearrangements*, NYJM Monographs 4
  (2013), §4.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped BigOperators ENNReal unitInterval

namespace SimpleGraph.GraphonInterop

/-! ### 1. Discrete Matrix Cut Norms and Bilinear Rounding -/

section MatrixCutNorms

/-- Normalized rectangle sum `(∑_{i ∈ S} ∑_{j ∈ T} A_{i, j}) / |V|²` of a real `V × V` matrix. -/
def matrixRectPairing {V : Type*} [Fintype V] (A : Matrix V V ℝ) (S T : Finset V) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ T, A i j) / (Fintype.card V : ℝ) ^ 2

/-- Definitional formula for `matrixRectPairing`. -/
theorem matrixRectPairing_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (S T : Finset V) :
    matrixRectPairing A S T = (∑ i ∈ S, ∑ j ∈ T, A i j) / (Fintype.card V : ℝ) ^ 2 := by
  rfl

/-- `matrixRectPairing` vanishes when the left vertex set is empty. -/
@[simp]
theorem matrixRectPairing_empty_left {V : Type*} [Fintype V] (A : Matrix V V ℝ) (T : Finset V) :
    matrixRectPairing A ∅ T = 0 := by
  simp [matrixRectPairing_def]

/-- `matrixRectPairing` vanishes when the right vertex set is empty. -/
@[simp]
theorem matrixRectPairing_empty_right {V : Type*} [Fintype V] (A : Matrix V V ℝ) (S : Finset V) :
    matrixRectPairing A S ∅ = 0 := by
  simp [matrixRectPairing_def]

/-- `matrixRectPairing` commutes with matrix negation. -/
@[simp]
theorem matrixRectPairing_neg {V : Type*} [Fintype V] (A : Matrix V V ℝ) (S T : Finset V) :
    matrixRectPairing (-A) S T = -matrixRectPairing A S T := by
  simp only [matrixRectPairing_def, Matrix.neg_apply, Finset.sum_neg_distrib, neg_div]

/-- `matrixRectPairing` is additive in the matrix argument. -/
theorem matrixRectPairing_add {V : Type*} [Fintype V] (A B : Matrix V V ℝ) (S T : Finset V) :
    matrixRectPairing (A + B) S T = matrixRectPairing A S T + matrixRectPairing B S T := by
  simp only [matrixRectPairing_def, Matrix.add_apply, Finset.sum_add_distrib, add_div]

/-- `matrixRectPairing` preserves subtraction in the matrix argument. -/
theorem matrixRectPairing_sub {V : Type*} [Fintype V] (A B : Matrix V V ℝ) (S T : Finset V) :
    matrixRectPairing (A - B) S T = matrixRectPairing A S T - matrixRectPairing B S T := by
  rw [sub_eq_add_neg, matrixRectPairing_add, matrixRectPairing_neg, sub_eq_add_neg]

/-- `matrixRectPairing` is homogeneous under real scalar multiplication. -/
theorem matrixRectPairing_smul {V : Type*} [Fintype V] (c : ℝ) (A : Matrix V V ℝ)
    (S T : Finset V) :
    matrixRectPairing (c • A) S T = c * matrixRectPairing A S T := by
  simp only [matrixRectPairing_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Normalized bilinear test pairing `(∑_{i, j} u_i v_j A_{i, j}) / |V|²` of a `V × V` matrix. -/
def matrixTestPairing {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u v : V → ℝ) : ℝ :=
  (∑ i : V, ∑ j : V, u i * v j * A i j) / (Fintype.card V : ℝ) ^ 2

/-- Definitional formula for `matrixTestPairing`. -/
theorem matrixTestPairing_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u v : V → ℝ) :
    matrixTestPairing A u v =
      (∑ i : V, ∑ j : V, u i * v j * A i j) / (Fintype.card V : ℝ) ^ 2 := by
  rfl

/-- Testing `matrixTestPairing` against `{0, 1}` finset indicators recovers `matrixRectPairing`. -/
theorem matrixTestPairing_indicator {V : Type*} [Fintype V] (A : Matrix V V ℝ) (S T : Finset V) :
    matrixTestPairing A
        (fun i ↦ by classical exact if i ∈ S then 1 else 0)
        (fun j ↦ by classical exact if j ∈ T then 1 else 0) =
      matrixRectPairing A S T := by
  classical
  have hS : (Finset.univ.filter fun i : V ↦ i ∈ S) = S := by ext i; simp
  have hT : (Finset.univ.filter fun j : V ↦ j ∈ T) = T := by ext j; simp
  rw [matrixTestPairing_def, matrixRectPairing_def]
  congr 1
  have hrow : ∀ i : V,
      (∑ j : V, (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ T then (1 : ℝ) else 0) * A i j) =
        if i ∈ S then ∑ j ∈ T, A i j else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, one_mul, ite_mul, zero_mul, ← Finset.sum_filter, hT]
    · simp [hi]
  simp_rw [hrow, ← Finset.sum_filter, hS]

/-- Discrete `{0, 1}` rectangular cut norm `‖A‖_□ = max_{S, T ⊆ V} |matrixRectPairing A S T|`. -/
def matrixCutNormRect {V : Type*} [Fintype V] (A : Matrix V V ℝ) : ℝ := by
  classical
  exact (Finset.univ : Finset (Finset V × Finset V)).sup'
    ⟨(∅, ∅), Finset.mem_univ _⟩
    fun ST ↦ |matrixRectPairing A ST.1 ST.2|

/-- Definitional formula for `matrixCutNormRect`. -/
theorem matrixCutNormRect_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    matrixCutNormRect A =
      (by classical
          exact (Finset.univ : Finset (Finset V × Finset V)).sup'
            ⟨(∅, ∅), Finset.mem_univ _⟩
            fun ST ↦ |matrixRectPairing A ST.1 ST.2|) := by
  rfl

/-- Every rectangle pairing is bounded in absolute value by `matrixCutNormRect A`. -/
theorem abs_matrixRectPairing_le_matrixCutNormRect {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (S T : Finset V) :
    |matrixRectPairing A S T| ≤ matrixCutNormRect A := by
  classical
  rw [matrixCutNormRect_def]
  exact Finset.le_sup' (f := fun ST : Finset V × Finset V ↦ |matrixRectPairing A ST.1 ST.2|)
    (Finset.mem_univ (S, T))

/-- Upper-bound elimination rule for `matrixCutNormRect`. -/
theorem matrixCutNormRect_le {V : Type*} [Fintype V] {A : Matrix V V ℝ} {C : ℝ}
    (h : ∀ S T : Finset V, |matrixRectPairing A S T| ≤ C) :
    matrixCutNormRect A ≤ C := by
  classical
  rw [matrixCutNormRect_def]
  exact Finset.sup'_le _ _ fun ST _ ↦ h ST.1 ST.2

/-- Upper-bound characterization of `matrixCutNormRect`. -/
@[grind =]
theorem matrixCutNormRect_le_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ) {C : ℝ} :
    matrixCutNormRect A ≤ C ↔ ∀ S T : Finset V, |matrixRectPairing A S T| ≤ C :=
  ⟨fun h S T ↦ (abs_matrixRectPairing_le_matrixCutNormRect A S T).trans h, matrixCutNormRect_le⟩

/-- Attainment of `matrixCutNormRect A` on finite subsets `S, T : Finset V`. -/
theorem exists_eq_matrixCutNormRect {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    ∃ S T : Finset V, |matrixRectPairing A S T| = matrixCutNormRect A := by
  classical
  rw [matrixCutNormRect_def]
  obtain ⟨⟨S, T⟩, _, hST⟩ := Finset.exists_mem_eq_sup' ⟨(∅, ∅), Finset.mem_univ _⟩
    (fun ST : Finset V × Finset V ↦ |matrixRectPairing A ST.1 ST.2|)
  exact ⟨S, T, hST.symm⟩

/-- `matrixCutNormRect A` is nonnegative. -/
theorem matrixCutNormRect_nonneg {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    0 ≤ matrixCutNormRect A :=
  (abs_nonneg _).trans (abs_matrixRectPairing_le_matrixCutNormRect A ∅ ∅)

/-- The zero matrix has rectangular cut norm zero. -/
@[simp]
theorem matrixCutNormRect_zero {V : Type*} [Fintype V] :
    matrixCutNormRect (0 : Matrix V V ℝ) = 0 :=
  le_antisymm (matrixCutNormRect_le fun S T ↦ by simp [matrixRectPairing_def])
    (matrixCutNormRect_nonneg 0)

/-- Negating a matrix preserves `matrixCutNormRect`. -/
@[simp]
theorem matrixCutNormRect_neg {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    matrixCutNormRect (-A) = matrixCutNormRect A := by
  refine le_antisymm (matrixCutNormRect_le fun S T ↦ ?_) (matrixCutNormRect_le fun S T ↦ ?_)
  · rw [matrixRectPairing_neg, abs_neg]
    exact abs_matrixRectPairing_le_matrixCutNormRect A S T
  · have h := abs_matrixRectPairing_le_matrixCutNormRect (-A) S T
    rwa [matrixRectPairing_neg, abs_neg] at h

/-- Scalar homogeneity of `matrixCutNormRect`. -/
@[simp]
theorem matrixCutNormRect_smul {V : Type*} [Fintype V] (c : ℝ) (A : Matrix V V ℝ) :
    matrixCutNormRect (c • A) = |c| * matrixCutNormRect A := by
  refine le_antisymm (matrixCutNormRect_le fun S T ↦ ?_) ?_
  · rw [matrixRectPairing_smul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_matrixRectPairing_le_matrixCutNormRect A S T)
      (abs_nonneg c)
  · obtain ⟨S, T, hST⟩ := exists_eq_matrixCutNormRect A
    rw [← hST, ← abs_mul, ← matrixRectPairing_smul]
    exact abs_matrixRectPairing_le_matrixCutNormRect (c • A) S T

/-- Triangle inequality for `matrixCutNormRect`. -/
theorem matrixCutNormRect_add_le {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    matrixCutNormRect (A + B) ≤ matrixCutNormRect A + matrixCutNormRect B :=
  matrixCutNormRect_le fun S T ↦ by
    rw [matrixRectPairing_add]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_matrixRectPairing_le_matrixCutNormRect A S T)
        (abs_matrixRectPairing_le_matrixCutNormRect B S T))

/-- Discrete `{-1, +1}` Grothendieck-form cut norm
`‖A‖_{∞→1} = max_{s, t : V → {±1}} |(∑_{i, j} s_i t_j A_{i, j}) / |V|²|`. -/
def matrixCutNormPmOne {V : Type*} [Fintype V] (A : Matrix V V ℝ) : ℝ := by
  classical
  exact (Finset.univ : Finset ((V → Bool) × (V → Bool))).sup'
    ⟨(fun _ ↦ true, fun _ ↦ true), Finset.mem_univ _⟩
    fun pq ↦ |matrixTestPairing A
      (fun i ↦ if pq.1 i then 1 else -1)
      (fun j ↦ if pq.2 j then 1 else -1)|

/-- Definitional formula for `matrixCutNormPmOne`. -/
theorem matrixCutNormPmOne_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    matrixCutNormPmOne A =
      (by classical
          exact (Finset.univ : Finset ((V → Bool) × (V → Bool))).sup'
            ⟨(fun _ ↦ true, fun _ ↦ true), Finset.mem_univ _⟩
            fun pq ↦ |matrixTestPairing A
              (fun i ↦ if pq.1 i then 1 else -1)
              (fun j ↦ if pq.2 j then 1 else -1)|) := by
  rfl

/-- Every `{-1, +1}` sign pairing is bounded in absolute value by `matrixCutNormPmOne A`. -/
theorem abs_pmOne_le_matrixCutNormPmOne {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (p q : V → Bool) :
    |matrixTestPairing A (fun i ↦ if p i then 1 else -1) (fun j ↦ if q j then 1 else -1)| ≤
      matrixCutNormPmOne A := by
  classical
  rw [matrixCutNormPmOne_def]
  exact Finset.le_sup'
    (f := fun pq : (V → Bool) × (V → Bool) ↦
      |matrixTestPairing A (fun i ↦ if pq.1 i then 1 else -1)
        (fun j ↦ if pq.2 j then 1 else -1)|)
    (Finset.mem_univ (p, q))

/-- Upper-bound elimination rule for `matrixCutNormPmOne`. -/
theorem matrixCutNormPmOne_le {V : Type*} [Fintype V] {A : Matrix V V ℝ} {C : ℝ}
    (h : ∀ p q : V → Bool,
      |matrixTestPairing A (fun i ↦ if p i then 1 else -1) (fun j ↦ if q j then 1 else -1)| ≤ C) :
    matrixCutNormPmOne A ≤ C := by
  classical
  rw [matrixCutNormPmOne_def]
  exact Finset.sup'_le _ _ fun pq _ ↦ h pq.1 pq.2

/-- Upper-bound characterization of `matrixCutNormPmOne`. -/
@[grind =]
theorem matrixCutNormPmOne_le_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ) {C : ℝ} :
    matrixCutNormPmOne A ≤ C ↔
      ∀ p q : V → Bool,
        |matrixTestPairing A (fun i ↦ if p i then 1 else -1)
          (fun j ↦ if q j then 1 else -1)| ≤ C :=
  ⟨fun h p q ↦ (abs_pmOne_le_matrixCutNormPmOne A p q).trans h, matrixCutNormPmOne_le⟩

/-- Attainment of `matrixCutNormPmOne A` at sign vectors `p, q : V → Bool`. -/
theorem exists_eq_matrixCutNormPmOne {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    ∃ p q : V → Bool,
      |matrixTestPairing A (fun i ↦ if p i then 1 else -1) (fun j ↦ if q j then 1 else -1)| =
        matrixCutNormPmOne A := by
  classical
  rw [matrixCutNormPmOne_def]
  obtain ⟨⟨p, q⟩, _, hpq⟩ := Finset.exists_mem_eq_sup'
    ⟨(fun _ ↦ true, fun _ ↦ true), Finset.mem_univ _⟩
    (fun pq : (V → Bool) × (V → Bool) ↦
      |matrixTestPairing A (fun i ↦ if pq.1 i then 1 else -1)
        (fun j ↦ if pq.2 j then 1 else -1)|)
  exact ⟨p, q, hpq.symm⟩

/-- `matrixCutNormPmOne A` is nonnegative. -/
theorem matrixCutNormPmOne_nonneg {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    0 ≤ matrixCutNormPmOne A :=
  (abs_nonneg _).trans (abs_pmOne_le_matrixCutNormPmOne A (fun _ ↦ true) (fun _ ↦ true))

private theorem abs_sum_mul_Icc_zero_one_le_indicator {V : Type*} [Fintype V] (w c : V → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : Finset V, |∑ i : V, w i * c i| ≤ |∑ i ∈ S, c i| := by
  classical
  let Spos : Finset V := Finset.univ.filter fun i ↦ 0 ≤ c i
  let Sneg : Finset V := Finset.univ.filter fun i ↦ c i < 0
  have hlo : ∑ i ∈ Sneg, c i ≤ ∑ i : V, w i * c i := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hw i
    split_ifs with hlt <;> nlinarith [hi.1, hi.2]
  have hhi : ∑ i : V, w i * c i ≤ ∑ i ∈ Spos, c i := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hw i
    split_ifs with hge <;> nlinarith [hi.1, hi.2]
  have hpos_nn : 0 ≤ ∑ i ∈ Spos, c i :=
    Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hneg_np : ∑ i ∈ Sneg, c i ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ (Finset.mem_filter.mp hi).2.le
  rcases le_total (-(∑ i ∈ Sneg, c i)) (∑ i ∈ Spos, c i) with hcmp | hcmp
  · refine ⟨Spos, ?_⟩
    rw [abs_of_nonneg hpos_nn]
    exact abs_le.mpr ⟨by linarith, hhi⟩
  · refine ⟨Sneg, ?_⟩
    rw [abs_of_nonpos hneg_np]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Exact `[0, 1]` bilinear rounding bound**: testing any `V × V` matrix against `[0, 1]`-valued
vectors `u, v : V → ℝ` never exceeds `matrixCutNormRect A` (with constant `1`). -/
theorem abs_matrixTestPairing_Icc_zero_one_le_matrixCutNormRect {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) {u v : V → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    |matrixTestPairing A u v| ≤ matrixCutNormRect A := by
  let c : V → ℝ := fun i ↦ ∑ j : V, v j * A i j
  obtain ⟨S, hS⟩ := abs_sum_mul_Icc_zero_one_le_indicator u c hu
  let d : V → ℝ := fun j ↦ ∑ i ∈ S, A i j
  obtain ⟨T, hT⟩ := abs_sum_mul_Icc_zero_one_le_indicator v d hv
  have h1 : (∑ i : V, ∑ j : V, u i * v j * A i j) = ∑ i : V, u i * c i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i ∈ S, c i) = ∑ j : V, v j * d j := by
    simp only [c, d, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h3 : (∑ j ∈ T, d j) = ∑ i ∈ S, ∑ j ∈ T, A i j := by
    simp only [d]
    rw [Finset.sum_comm]
  have hnum : |∑ i : V, ∑ j : V, u i * v j * A i j| ≤ |∑ i ∈ S, ∑ j ∈ T, A i j| := by
    rw [h1]
    refine hS.trans ?_
    rw [h2, ← h3]
    exact hT
  have hden : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  calc |matrixTestPairing A u v|
      = |∑ i : V, ∑ j : V, u i * v j * A i j| / (Fintype.card V : ℝ) ^ 2 := by
        rw [matrixTestPairing_def, abs_div, abs_of_nonneg hden]
    _ ≤ |∑ i ∈ S, ∑ j ∈ T, A i j| / (Fintype.card V : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum hden
    _ = |matrixRectPairing A S T| := by
        rw [matrixRectPairing_def, abs_div, abs_of_nonneg hden]
    _ ≤ matrixCutNormRect A := abs_matrixRectPairing_le_matrixCutNormRect A S T

private theorem abs_sum_mul_Icc_neg_one_one_le_pmOne {V : Type*} [Fintype V] (w c : V → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ p : V → Bool,
      |∑ i : V, w i * c i| ≤ |∑ i : V, (if p i then 1 else -1) * c i| := by
  classical
  let p : V → Bool := fun i ↦ decide (0 ≤ c i)
  refine ⟨p, ?_⟩
  have hterm : ∀ i : V, (if p i then (1 : ℝ) else -1) * c i = |c i| := by
    intro i
    by_cases hc : 0 ≤ c i
    · simp [p, hc, abs_of_nonneg hc]
    · have hlt : c i < 0 := lt_of_not_ge hc
      simp [p, hc, abs_of_neg hlt]
  have hnn : 0 ≤ ∑ i : V, |c i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |∑ i : V, w i * c i|
      ≤ ∑ i : V, |w i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : V, |w i| * |c i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : V, 1 * |c i| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (abs_le.mpr (hw i)) (abs_nonneg _)
    _ = |∑ i : V, (if p i then 1 else -1) * c i| := by
        simp_rw [one_mul, ← hterm]
        exact (abs_of_nonneg (by simp_rw [hterm]; exact hnn)).symm

/-- **Exact `[-1, 1]` extreme-point rounding**: testing any `V × V` matrix against `[-1, 1]`-valued
vectors `u, v : V → ℝ` never exceeds the `{-1, +1}` cut norm `matrixCutNormPmOne A`. -/
theorem abs_matrixTestPairing_Icc_neg_one_one_le_matrixCutNormPmOne {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) {u v : V → ℝ} (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (-1 : ℝ) 1) :
    |matrixTestPairing A u v| ≤ matrixCutNormPmOne A := by
  let c : V → ℝ := fun i ↦ ∑ j : V, v j * A i j
  obtain ⟨p, hp⟩ := abs_sum_mul_Icc_neg_one_one_le_pmOne u c hu
  let d : V → ℝ := fun j ↦ ∑ i : V, (if p i then (1 : ℝ) else -1) * A i j
  obtain ⟨q, hq⟩ := abs_sum_mul_Icc_neg_one_one_le_pmOne v d hv
  have h1 : (∑ i : V, ∑ j : V, u i * v j * A i j) = ∑ i : V, u i * c i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : V, (if p i then (1 : ℝ) else -1) * c i) = ∑ j : V, v j * d j := by
    simp only [c, d, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : (∑ j : V, (if q j then (1 : ℝ) else -1) * d j) =
      ∑ i : V, ∑ j : V,
        (if p i then (1 : ℝ) else -1) * (if q j then (1 : ℝ) else -1) * A i j := by
    simp only [d, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnum : |∑ i : V, ∑ j : V, u i * v j * A i j| ≤
      |∑ i : V, ∑ j : V,
        (if p i then (1 : ℝ) else -1) * (if q j then (1 : ℝ) else -1) * A i j| := by
    rw [h1]
    refine hp.trans ?_
    rw [h2, ← h3]
    exact hq
  have hden : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  calc |matrixTestPairing A u v|
      = |∑ i : V, ∑ j : V, u i * v j * A i j| / (Fintype.card V : ℝ) ^ 2 := by
        rw [matrixTestPairing_def, abs_div, abs_of_nonneg hden]
    _ ≤ |∑ i : V, ∑ j : V,
          (if p i then (1 : ℝ) else -1) * (if q j then (1 : ℝ) else -1) * A i j| /
          (Fintype.card V : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum hden
    _ = |matrixTestPairing A (fun i ↦ if p i then 1 else -1)
          (fun j ↦ if q j then 1 else -1)| := by
        rw [matrixTestPairing_def, abs_div, abs_of_nonneg hden]
    _ ≤ matrixCutNormPmOne A := abs_pmOne_le_matrixCutNormPmOne A p q

end MatrixCutNorms

/-! ### 2. Grothendieck Factor-`4` Sandwich, Kernel Bridges, and `2`-Uniform Hypergraph Cut Norm -/

section SandwichAndBridges

/-- **Sharp factor-`4` sandwich for finite matrices**: for every real `V × V` matrix `A`,
`matrixCutNormRect A ≤ matrixCutNormPmOne A ≤ 4 * matrixCutNormRect A`. -/
theorem matrixCutNorm_rect_vs_pmOne_sandwich {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    matrixCutNormRect A ≤ matrixCutNormPmOne A ∧
      matrixCutNormPmOne A ≤ 4 * matrixCutNormRect A := by
  classical
  refine ⟨matrixCutNormRect_le fun S T ↦ ?_, matrixCutNormPmOne_le fun p q ↦ ?_⟩
  · rw [← matrixTestPairing_indicator]
    exact abs_matrixTestPairing_Icc_neg_one_one_le_matrixCutNormPmOne A
      (fun i ↦ by split_ifs <;> norm_num)
      (fun j ↦ by split_ifs <;> norm_num)
  · let Spos : Finset V := Finset.univ.filter fun i ↦ p i = true
    let Sneg : Finset V := Finset.univ.filter fun i ↦ p i = false
    let Tpos : Finset V := Finset.univ.filter fun j ↦ q j = true
    let Tneg : Finset V := Finset.univ.filter fun j ↦ q j = false
    have hp_split : ∀ i : V, (if p i then (1 : ℝ) else -1) =
        (if i ∈ Spos then 1 else 0) - (if i ∈ Sneg then 1 else 0) := by
      intro i
      cases hp : p i <;> simp [Spos, Sneg, hp]
    have hq_split : ∀ j : V, (if q j then (1 : ℝ) else -1) =
        (if j ∈ Tpos then 1 else 0) - (if j ∈ Tneg then 1 else 0) := by
      intro j
      cases hq : q j <;> simp [Tpos, Tneg, hq]
    have hexpand : matrixTestPairing A
          (fun i ↦ if p i then 1 else -1) (fun j ↦ if q j then 1 else -1) =
        matrixRectPairing A Spos Tpos - matrixRectPairing A Spos Tneg -
          matrixRectPairing A Sneg Tpos + matrixRectPairing A Sneg Tneg := by
      rw [← matrixTestPairing_indicator A Spos Tpos, ← matrixTestPairing_indicator A Spos Tneg,
        ← matrixTestPairing_indicator A Sneg Tpos, ← matrixTestPairing_indicator A Sneg Tneg]
      simp only [matrixTestPairing_def]
      have hsum :
          (∑ i : V, ∑ j : V,
              (if p i then (1 : ℝ) else -1) * (if q j then (1 : ℝ) else -1) * A i j) =
            (∑ i : V, ∑ j : V, (if i ∈ Spos then (1 : ℝ) else 0) *
                (if j ∈ Tpos then (1 : ℝ) else 0) * A i j) -
              (∑ i : V, ∑ j : V, (if i ∈ Spos then (1 : ℝ) else 0) *
                (if j ∈ Tneg then (1 : ℝ) else 0) * A i j) -
              (∑ i : V, ∑ j : V, (if i ∈ Sneg then (1 : ℝ) else 0) *
                (if j ∈ Tpos then (1 : ℝ) else 0) * A i j) +
              (∑ i : V, ∑ j : V, (if i ∈ Sneg then (1 : ℝ) else 0) *
                (if j ∈ Tneg then (1 : ℝ) else 0) * A i j) := by
        simp_rw [hp_split, hq_split]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      ring
    rw [hexpand]
    have h1 := abs_matrixRectPairing_le_matrixCutNormRect A Spos Tpos
    have h2 := abs_matrixRectPairing_le_matrixCutNormRect A Spos Tneg
    have h3 := abs_matrixRectPairing_le_matrixCutNormRect A Sneg Tpos
    have h4 := abs_matrixRectPairing_le_matrixCutNormRect A Sneg Tneg
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith

/-- **Sharp factor-`4` sandwich for symmetric kernels**: on any finite measure space `(Ω, μ)`,
`cutNorm μ K ≤ cutNormSigned μ K ≤ 4 * cutNorm μ K`. -/
theorem cutNorm_rect_vs_pmOne_sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    cutNorm μ K ≤ cutNormSigned μ K ∧ cutNormSigned μ K ≤ 4 * cutNorm μ K :=
  ⟨cutNorm_le_cutNormSigned μ K, cutNormSigned_le_four_mul_cutNorm μ K⟩

/-- Nonzero sharpness witness on `Fin 1` attaining the lower constant `1`:
`matrixCutNormRect A = 1 = matrixCutNormPmOne A`. -/
theorem witness_matrixCutNorm_pmOne_eq_rect :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ, A.IsSymm ∧ 0 < matrixCutNormRect A ∧
      matrixCutNormPmOne A = matrixCutNormRect A := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨A, Matrix.IsSymm.ext fun _ _ ↦ rfl, ?_, ?_⟩
  · have hge := abs_matrixRectPairing_le_matrixCutNormRect A Finset.univ Finset.univ
    have heval : matrixRectPairing A Finset.univ Finset.univ = 1 := by
      simp [A, matrixRectPairing_def]
    rw [heval, abs_one] at hge
    linarith
  · have hrect : matrixCutNormRect A = 1 := by
      refine le_antisymm (matrixCutNormRect_le fun S T ↦ ?_) ?_
      · rw [matrixRectPairing_def, Fintype.card_fin]
        have hS : S = ∅ ∨ S = {0} := by
          rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
          · exact Or.inl rfl
          · refine Or.inr (Finset.ext fun y ↦ ?_)
            simp [Subsingleton.elim y 0, Subsingleton.elim x 0 ▸ hx]
        have hT : T = ∅ ∨ T = {0} := by
          rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
          · exact Or.inl rfl
          · refine Or.inr (Finset.ext fun y ↦ ?_)
            simp [Subsingleton.elim y 0, Subsingleton.elim x 0 ▸ hx]
        rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> simp [A]
      · have hge := abs_matrixRectPairing_le_matrixCutNormRect A Finset.univ Finset.univ
        have heval : matrixRectPairing A Finset.univ Finset.univ = 1 := by
          simp [A, matrixRectPairing_def]
        rw [heval, abs_one] at hge
        exact hge
    refine le_antisymm (matrixCutNormPmOne_le fun p q ↦ ?_) ?_
    · rw [hrect, matrixTestPairing_def, Fintype.card_fin]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, A, Matrix.of_apply,
        mul_one, Nat.cast_one, one_pow, div_one, abs_mul]
      have hp : |if p 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      have hq : |if q 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [hp, hq, mul_one]
    · exact (matrixCutNorm_rect_vs_pmOne_sandwich A).1

private theorem fin_two_finset_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · refine Or.inr (Or.inr (Or.inr (Finset.ext fun x ↦ ?_)))
    fin_cases x <;> simp [h0, h1]
  · refine Or.inr (Or.inl (Finset.ext fun x ↦ ?_))
    fin_cases x <;> simp [h0, h1]
  · refine Or.inr (Or.inr (Or.inl (Finset.ext fun x ↦ ?_)))
    fin_cases x <;> simp [h0, h1]
  · refine Or.inl (Finset.ext fun x ↦ ?_)
    fin_cases x <;> simp [h0, h1]

/-- Nonzero sharpness witness on `Fin 2` attaining the upper Grothendieck factor `4`: for the
symmetric matrix `A_{i, j} = 1` (`i = j`) and `-1` (`i ≠ j`), `matrixCutNormRect A = 1 / 4` whereas
`matrixCutNormPmOne A = 1 = 4 * matrixCutNormRect A`. -/
theorem witness_matrixCutNorm_pmOne_eq_four_mul_rect :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ 0 < matrixCutNormRect A ∧
      matrixCutNormPmOne A = 4 * matrixCutNormRect A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
  have hsymm : A.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [A, eq_comm]
  have hrect : matrixCutNormRect A = 1 / 4 := by
    refine le_antisymm (matrixCutNormRect_le fun S T ↦ ?_) ?_
    · rw [matrixRectPairing_def, Fintype.card_fin]
      rcases fin_two_finset_cases S with rfl | rfl | rfl | rfl <;>
        rcases fin_two_finset_cases T with rfl | rfl | rfl | rfl <;>
        simp [A, Fin.sum_univ_two] <;> norm_num
    · have h00 := abs_matrixRectPairing_le_matrixCutNormRect A {0} {0}
      have heval : |matrixRectPairing A {0} {0}| = 1 / 4 := by
        rw [matrixRectPairing_def, Fintype.card_fin]
        simp [A]
        norm_num
      rwa [heval] at h00
  have hpm_ge : 1 ≤ matrixCutNormPmOne A := by
    let p : Fin 2 → Bool := fun i ↦ i == 0
    have hp := abs_pmOne_le_matrixCutNormPmOne A p p
    have heval : |matrixTestPairing A (fun i ↦ if p i then 1 else -1)
        (fun j ↦ if p j then 1 else -1)| = 1 := by
      rw [matrixTestPairing_def, Fintype.card_fin]
      simp [A, p, Fin.sum_univ_two]
      norm_num
    rwa [heval] at hp
  have hpm_le : matrixCutNormPmOne A ≤ 4 * matrixCutNormRect A :=
    (matrixCutNorm_rect_vs_pmOne_sandwich A).2
  refine ⟨A, hsymm, by linarith, by linarith⟩

/-- Canonical `SymmKernel` on `(V, uniformOn Set.univ)` attached to a symmetric matrix `A`. -/
def symmKernelOfMatrix {V : Type*} [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) :
    SymmKernel V (uniformOn Set.univ) where
  toFun i j := A i j
  symm' i j := hA.apply j i
  meas' := measurable_of_countable _
  bdd' := by
    cases nonempty_fintype V
    classical
    by_cases hV : Nonempty V
    · obtain ⟨i₀⟩ := hV
      exact ⟨(Finset.univ : Finset (V × V)).sup' ⟨(i₀, i₀), Finset.mem_univ _⟩
          (fun p ↦ |A p.1 p.2|),
        fun i j ↦ Finset.le_sup' (f := fun p : V × V ↦ |A p.1 p.2|) (Finset.mem_univ (i, j))⟩
    · exact ⟨0, fun i ↦ False.elim (hV ⟨i⟩)⟩

/-- Pointwise evaluation of `symmKernelOfMatrix`. -/
@[simp]
theorem symmKernelOfMatrix_apply {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (A : Matrix V V ℝ) (hA : A.IsSymm) (i j : V) :
    symmKernelOfMatrix A hA i j = A i j := by
  rfl

/-- Rectangle integrals of `symmKernelOfMatrix` on `(V, uniformOn Set.univ)` coincide with
`matrixRectPairing`. -/
theorem rectIntegral_symmKernelOfMatrix {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (A : Matrix V V ℝ) (hA : A.IsSymm) (S T : Finset V) :
    (symmKernelOfMatrix A hA).rectIntegral (uniformOn Set.univ) S T = matrixRectPairing A S T := by
  rw [SymmKernel.rectIntegral_uniformOn_univ, matrixRectPairing_def]
  rfl

/-- Bilinear test integrals of `symmKernelOfMatrix` on `(V, uniformOn Set.univ)` coincide with
`matrixTestPairing`. -/
theorem testIntegral_symmKernelOfMatrix {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (A : Matrix V V ℝ) (hA : A.IsSymm) (u v : V → ℝ) :
    (symmKernelOfMatrix A hA).testIntegral (uniformOn Set.univ) u v = matrixTestPairing A u v := by
  have hsingle : ∀ x : V, (uniformOn (Set.univ : Set V)).real {x} = (Fintype.card V : ℝ)⁻¹ :=
    fun x ↦ by simp [measureReal_def, uniformOn_univ, ENNReal.toReal_inv]
  rw [SymmKernel.testIntegral_def, integral_prod _ Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp_rw [integral_fintype Integrable.of_finite, hsingle, smul_eq_mul, symmKernelOfMatrix_apply,
    Finset.mul_sum]
  rw [matrixTestPairing_def, div_eq_mul_inv, ← inv_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- On `(V, uniformOn Set.univ)`, `cutNorm` of `symmKernelOfMatrix A hA` equals
`matrixCutNormRect A`. -/
theorem cutNorm_symmKernelOfMatrix_eq_matrixCutNormRect {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (A : Matrix V V ℝ) (hA : A.IsSymm) :
    cutNorm (uniformOn Set.univ) (symmKernelOfMatrix A hA) = matrixCutNormRect A := by
  refine le_antisymm (cutNorm_le _ fun S _ T _ ↦ ?_) (matrixCutNormRect_le fun S T ↦ ?_)
  · rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset, rectIntegral_symmKernelOfMatrix]
    exact abs_matrixRectPairing_le_matrixCutNormRect A _ _
  · rw [← rectIntegral_symmKernelOfMatrix A hA S T]
    exact abs_rectIntegral_le_cutNorm _ _ _ _

/-- On `(V, uniformOn Set.univ)`, `cutNormSigned` of `symmKernelOfMatrix A hA` equals
`matrixCutNormPmOne A`. -/
theorem cutNormSigned_symmKernelOfMatrix_eq_matrixCutNormPmOne {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (A : Matrix V V ℝ) (hA : A.IsSymm) :
    cutNormSigned (uniformOn Set.univ) (symmKernelOfMatrix A hA) = matrixCutNormPmOne A := by
  refine le_antisymm (cutNormSigned_le _ fun u v _ _ hu hv ↦ ?_)
    (matrixCutNormPmOne_le fun p q ↦ ?_)
  · rw [testIntegral_symmKernelOfMatrix]
    exact abs_matrixTestPairing_Icc_neg_one_one_le_matrixCutNormPmOne A hu hv
  · rw [← testIntegral_symmKernelOfMatrix A hA]
    exact abs_testIntegral_le_cutNormSigned _ _ (measurable_of_countable _)
      (measurable_of_countable _) (fun i ↦ by split_ifs <;> norm_num)
      (fun j ↦ by split_ifs <;> norm_num)

/-- **Graphon cut-norm ↔ adjacency-matrix cut-norm identity**: for `[NeZero n]` and
`G₁, G₂ : SimpleGraph (Fin n)`, the analytic cut norm `‖W_{G₁} - W_{G₂}‖_□` on `(I, volume)` equals
`matrixCutNormRect (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ)`. -/
theorem cutNorm_graphon_eq_matrixCutNorm {n : ℕ} [NeZero n] (G₁ G₂ : SimpleGraph (Fin n))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    cutNorm volume
        ((simpleGraphToGraphon G₁).toSymmKernel - (simpleGraphToGraphon G₂).toSymmKernel) =
      matrixCutNormRect (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ) := by
  have hsymm : (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ).IsSymm :=
    (G₁.isSymm_adjMatrix (α := ℝ)).sub (G₂.isSymm_adjMatrix (α := ℝ))
  have hker :
      (simpleGraphToGraphon G₁).toSymmKernel - (simpleGraphToGraphon G₂).toSymmKernel =
        (symmKernelOfMatrix (G₁.adjMatrix ℝ - G₂.adjMatrix ℝ) hsymm).comap
          (cellFin n) measurable_cellFin volume := by
    ext x y
    rw [simpleGraphToGraphon_eq_comap_ofMatrix G₁, simpleGraphToGraphon_eq_comap_ofMatrix G₂]
    simp
  rw [hker, cutNorm_comap measurePreserving_cellFin,
    cutNorm_symmKernelOfMatrix_eq_matrixCutNormRect]

private def finTwoEquiv (V : Type*) : (Fin 2 → V) ≃ V × V where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private theorem expect_fin_two_eq_div_sq {V : Type*} [Fintype V] (g : V → V → ℝ) :
    (𝔼 x : Fin 2 → V, g (x 0) (x 1)) =
      (∑ i : V, ∑ j : V, g i j) / (Fintype.card V : ℝ) ^ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 1
  rw [← (finTwoEquiv V).symm.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl

/-- **`2`-uniform hypergraph cut-norm ↔ matrix cut-norm identity**: the order-`1` hypergraph cut
norm `Hypergraph.cutNorm (k := 2) 1` of `(x₀, x₁) ↦ A x₀ x₁` equals `matrixCutNormRect A`. -/
theorem hypergraphCutNorm_two_one_eq_matrixCutNormRect {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) :
    Hypergraph.cutNorm (k := 2) 1 (fun x : Fin 2 → V ↦ A (x 0) (x 1)) = matrixCutNormRect A := by
  classical
  let B₀ : {B : Finset (Fin 2) // B.card = 1} := ⟨{0}, Finset.card_singleton 0⟩
  let B₁ : {B : Finset (Fin 2) // B.card = 1} := ⟨{1}, Finset.card_singleton 1⟩
  have hBne : B₀ ≠ B₁ := by
    intro h
    have h0 : (0 : Fin 2) ∈ B₀.1 := Finset.mem_singleton_self 0
    rw [h] at h0
    exact absurd (Finset.mem_singleton.mp h0) (by decide)
  have hunivB : (Finset.univ : Finset {B : Finset (Fin 2) // B.card = 1}) = {B₀, B₁} := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp B.2
    fin_cases i
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)
  refine le_antisymm ((Hypergraph.cutNorm_le_iff 1 _).mpr fun S ↦ ?_)
    (matrixCutNormRect_le fun S₀ S₁ ↦ ?_)
  · let T₀ : Finset V := Finset.univ.filter fun v ↦ (fun _ : ↥B₀.1 ↦ v) ∈ S B₀
    let T₁ : Finset V := Finset.univ.filter fun v ↦ (fun _ : ↥B₁.1 ↦ v) ∈ S B₁
    have hprod : ∀ x : Fin 2 → V,
        (∏ B : {B : Finset (Fin 2) // B.card = 1},
            if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0) =
          (if x 0 ∈ T₀ then (1 : ℝ) else 0) * (if x 1 ∈ T₁ then (1 : ℝ) else 0) := by
      intro x
      rw [hunivB, Finset.prod_pair hBne]
      have hx0 : (fun j : ↥B₀.1 ↦ x j.1) = fun _ : ↥B₀.1 ↦ x 0 := by
        ext j
        rw [Finset.mem_singleton.mp j.2]
      have hx1 : (fun j : ↥B₁.1 ↦ x j.1) = fun _ : ↥B₁.1 ↦ x 1 := by
        ext j
        rw [Finset.mem_singleton.mp j.2]
      simp [T₀, T₁, hx0, hx1]
    have hexp :
        (𝔼 x : Fin 2 → V, A (x 0) (x 1) *
            ∏ B : {B : Finset (Fin 2) // B.card = 1},
              if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0) =
          matrixRectPairing A T₀ T₁ := by
      simp_rw [hprod]
      rw [expect_fin_two_eq_div_sq (fun i j ↦
          A i j * ((if i ∈ T₀ then (1 : ℝ) else 0) * (if j ∈ T₁ then (1 : ℝ) else 0))),
        ← matrixTestPairing_indicator A T₀ T₁, matrixTestPairing_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    exact abs_matrixRectPairing_le_matrixCutNormRect A T₀ T₁
  · let S : ∀ B : {B : Finset (Fin 2) // B.card = 1}, Set (↥B.1 → V) :=
      fun B ↦ {z | ∀ j : ↥B.1, if B = B₀ then z j ∈ S₀ else z j ∈ S₁}
    have hprod : ∀ x : Fin 2 → V,
        (∏ B : {B : Finset (Fin 2) // B.card = 1},
            if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0) =
          (if x 0 ∈ S₀ then (1 : ℝ) else 0) * (if x 1 ∈ S₁ then (1 : ℝ) else 0) := by
      intro x
      rw [hunivB, Finset.prod_pair hBne]
      have h0 : ((fun j : ↥B₀.1 ↦ x j.1) ∈ S B₀) ↔ x 0 ∈ S₀ := by
        simp only [S, ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h ⟨0, Finset.mem_singleton_self 0⟩,
          fun hx ⟨j, hj⟩ ↦ (Finset.mem_singleton.mp hj).symm ▸ hx⟩
      have h1 : ((fun j : ↥B₁.1 ↦ x j.1) ∈ S B₁) ↔ x 1 ∈ S₁ := by
        simp only [S, hBne.symm, ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h ⟨1, Finset.mem_singleton_self 1⟩,
          fun hx ⟨j, hj⟩ ↦ (Finset.mem_singleton.mp hj).symm ▸ hx⟩
      simp [h0, h1]
    have hexp :
        matrixRectPairing A S₀ S₁ =
          𝔼 x : Fin 2 → V, A (x 0) (x 1) *
            ∏ B : {B : Finset (Fin 2) // B.card = 1},
              if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0 := by
      simp_rw [hprod]
      rw [expect_fin_two_eq_div_sq (fun i j ↦
          A i j * ((if i ∈ S₀ then (1 : ℝ) else 0) * (if j ∈ S₁ then (1 : ℝ) else 0))),
        ← matrixTestPairing_indicator A S₀ S₁, matrixTestPairing_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    convert Hypergraph.le_cutNorm 1 (fun x : Fin 2 → V ↦ A (x 0) (x 1)) S

/-- For any symmetric `2`-uniform tuple hypergraph `H : Hypergraph.SymUniform 2 V`, its order-`1`
discrepancy `H.discrepancy 1` coincides with `matrixCutNormRect` of its centered matrix. -/
theorem discrepancy_symUniform_two_eq_matrixCutNormRect {V : Type*} [Fintype V]
    (H : Hypergraph.SymUniform 2 V) :
    H.discrepancy 1 =
      matrixCutNormRect
        (Matrix.of fun i j ↦ H.indicator (fun t : Fin 2 ↦ if t = 0 then i else j) -
          H.edgeDensity) := by
  rw [Hypergraph.SymUniform.discrepancy_def, ← hypergraphCutNorm_two_one_eq_matrixCutNormRect]
  congr 1
  ext x
  have hx : (fun t : Fin 2 ↦ if t = 0 then x 0 else x 1) = x := by
    ext t
    fin_cases t <;> rfl
  simp [hx]

end SandwichAndBridges

end SimpleGraph.GraphonInterop

end
