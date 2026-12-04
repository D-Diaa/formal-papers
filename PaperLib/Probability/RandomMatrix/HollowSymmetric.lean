/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Probability.RandomMatrix.SymmetricEntryLaw
public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Hollow Symmetric Random Matrices and Erdős–Rényi Adjacency Ensembles

This module develops the theory of hollow symmetric random matrices—real symmetric matrices with
identically vanishing diagonal and mutually independent, identically distributed strictly
upper-triangular entries—together with their canonical product-space realization, principal
submatrix and deleted-column independence decomposition, and bridge to the Erdős–Rényi random graph
adjacency matrix ensemble.

## Main declarations

* `ProbabilityTheory.HasHollowSymmEntryLaw`, `ProbabilityTheory.hasHollowSymmEntryLaw_def`,
  `ProbabilityTheory.hasHollowSymmEntryLaw_iff`, and dot-notation projections (`.isSymm`,
  `.apply_symm`, `.apply_diag`, `.measurable_entry`, `.measurable`, `.iIndepFun_strictUpperTri`,
  `.hasLaw`, `.isProbabilityMeasure`, `.indepFun_entry`, `.comp_measurePreserving`).
* `ProbabilityTheory.hollowSymmMatrixOfStrictUpper`,
  `ProbabilityTheory.hollowSymmMatrixOfStrictUpper_def`,
  `ProbabilityTheory.hollowSymmMatrixOfStrictUpper_apply_of_lt`,
  `ProbabilityTheory.hollowSymmMatrixOfStrictUpper_apply_of_gt`,
  `ProbabilityTheory.hollowSymmMatrixOfStrictUpper_apply_diag`,
  `ProbabilityTheory.isSymm_hollowSymmMatrixOfStrictUpper`,
  `ProbabilityTheory.measurable_hollowSymmMatrixOfStrictUpper`,
  `ProbabilityTheory.hasHollowSymmEntryLaw_hollowSymmMatrixOfStrictUpper_pi`.
* `ProbabilityTheory.HasHollowSymmEntryLaw.submatrix_embedding`,
  `ProbabilityTheory.HasHollowSymmEntryLaw.submatrix_orderEmbedding`,
  `ProbabilityTheory.HasHollowSymmEntryLaw.submatrix_succAbove`,
  `ProbabilityTheory.HasHollowSymmEntryLaw.hasColEntryLaw_succAbove`,
  `ProbabilityTheory.HasHollowSymmEntryLaw.indepFun_submatrix_succAbove`,
  `ProbabilityTheory.HasHollowSymmEntryLaw.submatrix_principal`.
* `ProbabilityTheory.HasErdosRenyiAdjLaw`, `ProbabilityTheory.hasErdosRenyiAdjLaw_def`,
  `ProbabilityTheory.hasErdosRenyiAdjLaw_iff`,
  `ProbabilityTheory.HasErdosRenyiAdjLaw.hasHollowSymmEntryLaw`.
* `ProbabilityTheory.erdosRenyiAdjMatrix`, `ProbabilityTheory.erdosRenyiAdjMatrix_def`,
  `ProbabilityTheory.erdosRenyiAdjMatrix_eq_adjMatrix`,
  `ProbabilityTheory.erdosRenyiAdjMatrix_apply`,
  `ProbabilityTheory.erdosRenyiAdjMatrix_apply_of_adj`,
  `ProbabilityTheory.erdosRenyiAdjMatrix_apply_of_not_adj`,
  `ProbabilityTheory.erdosRenyiAdjMatrix_apply_diag`,
  `ProbabilityTheory.erdosRenyiAdjMatrix_isSymm`,
  `ProbabilityTheory.erdosRenyiAdjMatrix_isAdjMatrix`,
  `ProbabilityTheory.measurable_erdosRenyiAdjMatrix`,
  `ProbabilityTheory.hasErdosRenyiAdjLaw_erdosRenyiAdjMatrix`,
  `ProbabilityTheory.hasErdosRenyiAdjLaw_adjMatrix_erdosRenyiMeasure`.
* `ProbabilityTheory.exists_hasHollowSymmEntryLaw_witness`,
  `ProbabilityTheory.not_hasHollowSymmEntryLaw_one`,
  `ProbabilityTheory.exists_hasErdosRenyiAdjLaw_witness`.

## Axioms

All results in this module rely only on the standard Lean axioms.
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Hollow symmetric random matrix ensembles -/

section HollowSymmDef

/-- A random $n \times n$ real matrix $A$ satisfies `HasHollowSymmEntryLaw A μ P` if every
realization $A(\omega)$ is symmetric with zero diagonal, every entry is measurable, the strictly
upper-triangular entries $(A_{i, j})_{i < j}$ are mutually independent under $P$, and every
off-diagonal entry $A_{i, j}$ ($i \ne j$) has law $\mu$ under $P$. -/
def HasHollowSymmEntryLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) (P : Measure Ω) : Prop :=
  (∀ ω, (A ω).IsSymm) ∧ (∀ ω i, A ω i i = 0) ∧ (∀ i j, Measurable fun ω ↦ A ω i j) ∧
    iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 < ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
    ∀ i j, i ≠ j → HasLaw (fun ω ↦ A ω i j) μ P

/-- Definitional unfolding of `ProbabilityTheory.HasHollowSymmEntryLaw`. -/
theorem hasHollowSymmEntryLaw_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) (P : Measure Ω) :
    HasHollowSymmEntryLaw A μ P =
      ((∀ ω, (A ω).IsSymm) ∧ (∀ ω i, A ω i i = 0) ∧ (∀ i j, Measurable fun ω ↦ A ω i j) ∧
        iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 < ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
        ∀ i j, i ≠ j → HasLaw (fun ω ↦ A ω i j) μ P) := by rfl

/-- Characterization of `ProbabilityTheory.HasHollowSymmEntryLaw`. -/
@[simp, grind =]
theorem hasHollowSymmEntryLaw_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) (P : Measure Ω) :
    HasHollowSymmEntryLaw A μ P ↔
      (∀ ω, (A ω).IsSymm) ∧ (∀ ω i, A ω i i = 0) ∧ (∀ i j, Measurable fun ω ↦ A ω i j) ∧
        iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 < ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
        ∀ i j, i ≠ j → HasLaw (fun ω ↦ A ω i j) μ P := Iff.rfl

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}

/-- Pointwise symmetry `(A ω).IsSymm` for a hollow symmetric random matrix. -/
theorem HasHollowSymmEntryLaw.isSymm (hA : HasHollowSymmEntryLaw A μ P) (ω : Ω) :
    (A ω).IsSymm := hA.1 ω

/-- Entrywise symmetry `A ω j i = A ω i j` for a hollow symmetric random matrix. -/
theorem HasHollowSymmEntryLaw.apply_symm (hA : HasHollowSymmEntryLaw A μ P)
    (ω : Ω) (i j : Fin n) : A ω j i = A ω i j := (hA.1 ω).apply i j

/-- Zero diagonal `A ω i i = 0` for a hollow symmetric random matrix. -/
theorem HasHollowSymmEntryLaw.apply_diag (hA : HasHollowSymmEntryLaw A μ P)
    (ω : Ω) (i : Fin n) : A ω i i = 0 := hA.2.1 ω i

/-- Entrywise measurability for a hollow symmetric random matrix. -/
theorem HasHollowSymmEntryLaw.measurable_entry (hA : HasHollowSymmEntryLaw A μ P)
    (i j : Fin n) : Measurable fun ω ↦ A ω i j := hA.2.2.1 i j

/-- Matrix-valued measurability for a hollow symmetric random matrix. -/
theorem HasHollowSymmEntryLaw.measurable (hA : HasHollowSymmEntryLaw A μ P) :
    Measurable A := Matrix.measurable_iff.mpr hA.2.2.1

/-- Mutual independence of the strictly upper-triangular entries `(A_{i, j})_{i < j}`. -/
theorem HasHollowSymmEntryLaw.iIndepFun_strictUpperTri (hA : HasHollowSymmEntryLaw A μ P) :
    iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 < ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P :=
  hA.2.2.2.1

/-- Every off-diagonal entry `A ω i j` ($i \ne j$) has law `μ` under `P`. -/
theorem HasHollowSymmEntryLaw.hasLaw (hA : HasHollowSymmEntryLaw A μ P)
    (i j : Fin n) (hij : i ≠ j) : HasLaw (fun ω ↦ A ω i j) μ P :=
  hA.2.2.2.2 i j hij

/-- Every measure carrying `HasHollowSymmEntryLaw` is a probability measure. -/
theorem HasHollowSymmEntryLaw.isProbabilityMeasure (hA : HasHollowSymmEntryLaw A μ P) :
    IsProbabilityMeasure P := hA.2.2.2.1.isProbabilityMeasure

/-- Any two off-diagonal entries on distinct unordered index pairs are independent. -/
theorem HasHollowSymmEntryLaw.indepFun_entry (hA : HasHollowSymmEntryLaw A μ P)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (hne : s(i₁, j₁) ≠ s(i₂, j₂)) :
    IndepFun (fun ω ↦ A ω i₁ j₁) (fun ω ↦ A ω i₂ j₂) P := by
  let U := {ij : Fin n × Fin n // ij.1 < ij.2}
  let canon : ∀ a b : Fin n, a ≠ b → U := fun a b hab ↦
    if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt h) hab.symm⟩
  have hcanon_eq (a b : Fin n) (hab : a ≠ b) :
      (fun ω ↦ A ω a b) = fun ω ↦ A ω (canon a b hab).1.1 (canon a b hab).1.2 := by
    ext ω; dsimp only [canon]; split_ifs
    · rfl
    · exact hA.apply_symm ω b a
  have hp_ne : canon i₁ j₁ h₁ ≠ canon i₂ j₂ h₂ := by
    intro hEq
    apply hne
    dsimp only [canon] at hEq
    split_ifs at hEq with ha hb hb
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hEq); rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hEq); exact Sym2.eq_swap
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hEq); exact Sym2.eq_swap
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hEq); rfl
  rw [hcanon_eq i₁ j₁ h₁, hcanon_eq i₂ j₂ h₂]
  exact hA.iIndepFun_strictUpperTri.indepFun hp_ne

/-- Pullback of `HasHollowSymmEntryLaw` along a measure-preserving map. -/
theorem HasHollowSymmEntryLaw.comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {f : Ω' → Ω} (hA : HasHollowSymmEntryLaw A μ P)
    (hf : MeasurePreserving f Q P) :
    HasHollowSymmEntryLaw (A ∘ f) μ Q := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have h1 := hf.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    simpa [Set.preimage_univ] using h1.trans measure_univ
  refine ⟨fun ω' ↦ hA.isSymm (f ω'), fun ω' i ↦ hA.apply_diag (f ω') i,
    fun i j ↦ (hA.measurable_entry i j).comp hf.measurable, ?_, fun i j hij ↦ ?_⟩
  · refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun (p : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦
        ((hA.measurable_entry p.1.1 p.1.2).comp hf.measurable).aemeasurable)).mpr ?_
    have hmap : Q.map (fun ω' (p : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦ A (f ω') p.1.1 p.1.2) =
        P.map (fun ω (p : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦ A ω p.1.1 p.1.2) := by
      have hm : Measurable (fun ω (p : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦
          A ω p.1.1 p.1.2) := measurable_pi_iff.mpr fun p ↦ hA.measurable_entry p.1.1 p.1.2
      rw [← hf.map_eq, Measure.map_map hm hf.measurable]; rfl
    have hmarg (p : {ij : Fin n × Fin n // ij.1 < ij.2}) :
        Q.map (fun ω' ↦ A (f ω') p.1.1 p.1.2) = P.map (fun ω ↦ A ω p.1.1 p.1.2) := by
      rw [← hf.map_eq, Measure.map_map (hA.measurable_entry p.1.1 p.1.2) hf.measurable]; rfl
    have hP := (iIndepFun_iff_map_fun_eq_pi_map
      (fun (p : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦
        (hA.measurable_entry p.1.1 p.1.2).aemeasurable)).mp hA.iIndepFun_strictUpperTri
    change Q.map (fun ω' (p : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦ A (f ω') p.1.1 p.1.2) = _
    rw [hmap, hP]
    congr 1; funext p; exact (hmarg p).symm
  · refine ⟨((hA.measurable_entry i j).comp hf.measurable).aemeasurable, ?_⟩
    rw [← (hA.hasLaw i j hij).map_eq, ← hf.map_eq,
      Measure.map_map (hA.measurable_entry i j) hf.measurable]; rfl

end HollowSymmDef

/-! ### 2. Canonical product-space realization from strictly upper-triangular coordinates -/

section CanonicalConstruction

/-- Hollow symmetric $n \times n$ real matrix reconstructed from its strictly upper-triangular
coordinates `u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ`, with zero diagonal. -/
def hollowSymmMatrixOfStrictUpper {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : i < j then u ⟨(i, j), h⟩ else if h' : j < i then u ⟨(j, i), h'⟩ else 0

/-- Definitional unfolding of `ProbabilityTheory.hollowSymmMatrixOfStrictUpper`. -/
theorem hollowSymmMatrixOfStrictUpper_def {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ) :
    hollowSymmMatrixOfStrictUpper u =
      Matrix.of fun i j ↦
        if h : i < j then u ⟨(i, j), h⟩ else if h' : j < i then u ⟨(j, i), h'⟩ else 0 := by rfl

/-- Evaluation of `hollowSymmMatrixOfStrictUpper` strictly above the diagonal (`i < j`). -/
@[simp, grind =]
theorem hollowSymmMatrixOfStrictUpper_apply_of_lt {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ) {i j : Fin n} (h : i < j) :
    hollowSymmMatrixOfStrictUpper u i j = u ⟨(i, j), h⟩ := by
  rw [hollowSymmMatrixOfStrictUpper_def]; simp [h]

/-- Evaluation of `hollowSymmMatrixOfStrictUpper` strictly below the diagonal (`j < i`). -/
@[simp, grind =]
theorem hollowSymmMatrixOfStrictUpper_apply_of_gt {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ) {i j : Fin n} (h : j < i) :
    hollowSymmMatrixOfStrictUpper u i j = u ⟨(j, i), h⟩ := by
  rw [hollowSymmMatrixOfStrictUpper_def]; simp [not_lt.mpr h.le, h]

/-- Evaluation of `hollowSymmMatrixOfStrictUpper` on the diagonal (`i = j`) is zero. -/
@[simp, grind =]
theorem hollowSymmMatrixOfStrictUpper_apply_diag {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ) (i : Fin n) :
    hollowSymmMatrixOfStrictUpper u i i = 0 := by
  rw [hollowSymmMatrixOfStrictUpper_def]; simp

/-- Every `hollowSymmMatrixOfStrictUpper u` is symmetric. -/
theorem isSymm_hollowSymmMatrixOfStrictUpper {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ) :
    (hollowSymmMatrixOfStrictUpper u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hollowSymmMatrixOfStrictUpper_apply_of_gt u hij,
      hollowSymmMatrixOfStrictUpper_apply_of_lt u hij]
  · simp
  · rw [hollowSymmMatrixOfStrictUpper_apply_of_lt u hji,
      hollowSymmMatrixOfStrictUpper_apply_of_gt u hji]

/-- The map `hollowSymmMatrixOfStrictUpper` is measurable from strictly upper-triangular
coordinates into `Matrix (Fin n) (Fin n) ℝ`. -/
theorem measurable_hollowSymmMatrixOfStrictUpper (n : ℕ) :
    Measurable (hollowSymmMatrixOfStrictUpper (n := n)) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa only [hollowSymmMatrixOfStrictUpper_apply_of_lt _ hij] using
      measurable_pi_apply (⟨(i, j), hij⟩ : {ij : Fin n × Fin n // ij.1 < ij.2})
  · simpa only [hollowSymmMatrixOfStrictUpper_apply_diag] using measurable_const
  · simpa only [hollowSymmMatrixOfStrictUpper_apply_of_gt _ hji] using
      measurable_pi_apply (⟨(j, i), hji⟩ : {ij : Fin n × Fin n // ij.1 < ij.2})

/-- Canonical product-space realization of a hollow symmetric random matrix ensemble:
`hollowSymmMatrixOfStrictUpper` under `Measure.pi (fun _ ↦ μ)` satisfies
`HasHollowSymmEntryLaw`. -/
theorem hasHollowSymmEntryLaw_hollowSymmMatrixOfStrictUpper_pi (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    HasHollowSymmEntryLaw (hollowSymmMatrixOfStrictUpper (n := n)) μ
      (Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 < ij.2} ↦ μ) := by
  refine ⟨isSymm_hollowSymmMatrixOfStrictUpper, hollowSymmMatrixOfStrictUpper_apply_diag,
    fun i j ↦ (Matrix.measurable_iff.mp (measurable_hollowSymmMatrixOfStrictUpper n)) i j,
    ?_, fun i j hij ↦ ?_⟩
  · have hEq : (fun (p : {ij : Fin n × Fin n // ij.1 < ij.2}) u ↦
        hollowSymmMatrixOfStrictUpper u p.1.1 p.1.2) = fun p u ↦ u p := by
      ext p u; exact hollowSymmMatrixOfStrictUpper_apply_of_lt u p.2
    rw [hEq]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [show (fun u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ ↦
            hollowSymmMatrixOfStrictUpper u i j) = fun u ↦ u ⟨(i, j), hlt⟩ from
          funext fun u ↦ hollowSymmMatrixOfStrictUpper_apply_of_lt u hlt]
      exact (measurePreserving_eval (fun _ : {ij : Fin n × Fin n // ij.1 < ij.2} ↦ μ)
        ⟨(i, j), hlt⟩).hasLaw
    · rw [show (fun u : {ij : Fin n × Fin n // ij.1 < ij.2} → ℝ ↦
            hollowSymmMatrixOfStrictUpper u i j) = fun u ↦ u ⟨(j, i), hgt⟩ from
          funext fun u ↦ hollowSymmMatrixOfStrictUpper_apply_of_gt u hgt]
      exact (measurePreserving_eval (fun _ : {ij : Fin n × Fin n // ij.1 < ij.2} ↦ μ)
        ⟨(j, i), hgt⟩).hasLaw

end CanonicalConstruction

/-! ### 3. Principal submatrices and deleted-column independence -/

section PrincipalSubmatrix

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}

/-- Restricting a hollow symmetric random matrix along any injective index map `f : Fin k → Fin n`
preserves `HasHollowSymmEntryLaw`. -/
theorem HasHollowSymmEntryLaw.submatrix_embedding {k : ℕ} (hA : HasHollowSymmEntryLaw A μ P)
    {f : Fin k → Fin n} (hf : Function.Injective f) :
    HasHollowSymmEntryLaw (fun ω ↦ (A ω).submatrix f f) μ P := by
  refine ⟨fun ω ↦ (hA.isSymm ω).submatrix f, fun ω a ↦ hA.apply_diag ω (f a),
    fun a b ↦ hA.measurable_entry (f a) (f b), ?_,
    fun a b hab ↦ hA.hasLaw (f a) (f b) (hf.ne hab)⟩
  let U := {ij : Fin n × Fin n // ij.1 < ij.2}
  let g : {ab : Fin k × Fin k // ab.1 < ab.2} → U := fun p ↦
    if h : f p.1.1 < f p.1.2 then ⟨(f p.1.1, f p.1.2), h⟩
    else ⟨(f p.1.2, f p.1.1), lt_of_le_of_ne (le_of_not_gt h) (hf.ne p.2.ne).symm⟩
  have hg : Function.Injective g := fun p₁ p₂ hEq ↦ by
    dsimp only [g] at hEq
    split_ifs at hEq with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (congrArg Subtype.val hEq)
      exact Subtype.ext (Prod.ext (hf ha) (hf hb))
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (congrArg Subtype.val hEq)
      exact absurd ((hf ha).symm ▸ (hf hb).symm ▸ p₁.2) (not_lt.mpr p₂.2.le)
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (congrArg Subtype.val hEq)
      exact absurd ((hf ha) ▸ (hf hb) ▸ p₂.2) (not_lt.mpr p₁.2.le)
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (congrArg Subtype.val hEq)
      exact Subtype.ext (Prod.ext (hf hb) (hf ha))
  have hfun : (fun (p : {ab : Fin k × Fin k // ab.1 < ab.2}) ω ↦
      ((A ω).submatrix f f) p.1.1 p.1.2) = fun p ω ↦ A ω (g p).1.1 (g p).1.2 := by
    ext p ω
    simp only [Matrix.submatrix_apply, g]
    split_ifs
    · rfl
    · exact hA.apply_symm ω (f p.1.2) (f p.1.1)
  rw [hfun]
  exact hA.iIndepFun_strictUpperTri.precomp hg

/-- Restricting a hollow symmetric random matrix along an order embedding `e : Fin k ↪o Fin n`
preserves `HasHollowSymmEntryLaw`. -/
theorem HasHollowSymmEntryLaw.submatrix_orderEmbedding {k : ℕ} (hA : HasHollowSymmEntryLaw A μ P)
    (e : Fin k ↪o Fin n) :
    HasHollowSymmEntryLaw (fun ω ↦ (A ω).submatrix e e) μ P :=
  hA.submatrix_embedding e.injective

/-- Deleting row and column `i` via `i.succAbove` preserves `HasHollowSymmEntryLaw`. -/
theorem HasHollowSymmEntryLaw.submatrix_succAbove
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : HasHollowSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    HasHollowSymmEntryLaw (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove) μ P :=
  hA.submatrix_embedding (Fin.strictMono_succAbove i).injective

/-- The off-diagonal deleted column `(fun ω j ↦ A ω (i.succAbove j) i)` of a hollow symmetric
random matrix satisfies `HasColEntryLaw`. -/
theorem HasHollowSymmEntryLaw.hasColEntryLaw_succAbove
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : HasHollowSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    HasColEntryLaw (fun ω j ↦ A ω (i.succAbove j) i) μ P := by
  rw [hasColEntryLaw_iff]
  refine ⟨fun j ↦ hA.measurable_entry (i.succAbove j) i, ?_,
    fun j ↦ hA.hasLaw (i.succAbove j) i (Fin.succAbove_ne i j)⟩
  let UIdx := {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2}
  let g : Fin n → UIdx := fun j ↦
    if h : i.succAbove j < i then ⟨(i.succAbove j, i), h⟩
    else ⟨(i, i.succAbove j), lt_of_le_of_ne (le_of_not_gt h) (Fin.succAbove_ne i j).symm⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ hEq ↦ by
    dsimp only [g] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact (Fin.strictMono_succAbove i).injective (congrArg (fun p : UIdx ↦ p.1.1) hEq)
    · exact absurd (congrArg (fun p : UIdx ↦ p.1.1) hEq) (Fin.succAbove_ne i j₁)
    · exact absurd (congrArg (fun p : UIdx ↦ p.1.1) hEq).symm (Fin.succAbove_ne i j₂)
    · exact (Fin.strictMono_succAbove i).injective (congrArg (fun p : UIdx ↦ p.1.2) hEq)
  have hEq : (fun (j : Fin n) ω ↦ A ω (i.succAbove j) i) =
      fun j ω ↦ A ω (g j).1.1 (g j).1.2 := by
    ext j ω; dsimp only [g]; split_ifs
    · rfl
    · exact hA.apply_symm ω i (i.succAbove j)
  rw [hEq]
  exact hA.iIndepFun_strictUpperTri.precomp hg_inj

/-- Independence of the `i.succAbove` principal minor and the off-diagonal deleted column for a
hollow symmetric random matrix. -/
theorem HasHollowSymmEntryLaw.indepFun_submatrix_succAbove
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : HasHollowSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    IndepFun (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove)
      (fun ω j ↦ A ω (i.succAbove j) i) P := by
  let UIdx := {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2}
  let S_min : Finset UIdx := Finset.univ.filter fun p : UIdx ↦ p.1.1 ≠ i ∧ p.1.2 ≠ i
  let S_col : Finset UIdx := Finset.univ.filter fun p : UIdx ↦ p.1.1 = i ∨ p.1.2 = i
  have hdisj : Disjoint S_min S_col := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S_min, S_col, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.elim h1.1 h1.2
  have hind_sets := hA.iIndepFun_strictUpperTri.indepFun_finset S_min S_col hdisj
    (fun p ↦ hA.measurable_entry p.1.1 p.1.2)
  let fMin : (S_min → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u ↦ Matrix.of fun a b ↦
    if h : i.succAbove a < i.succAbove b then
      u ⟨⟨(i.succAbove a, i.succAbove b), h⟩,
        by simp [S_min, Fin.succAbove_ne i a, Fin.succAbove_ne i b]⟩
    else if h' : i.succAbove b < i.succAbove a then
      u ⟨⟨(i.succAbove b, i.succAbove a), h'⟩,
        by simp [S_min, Fin.succAbove_ne i a, Fin.succAbove_ne i b]⟩
    else 0
  let fCol : (S_col → ℝ) → (Fin n → ℝ) := fun u j ↦
    if h : i.succAbove j < i then
      u ⟨⟨(i.succAbove j, i), h⟩, by simp [S_col]⟩
    else
      u ⟨⟨(i, i.succAbove j), lt_of_le_of_ne (le_of_not_gt h) (Fin.succAbove_ne i j).symm⟩,
        by simp [S_col]⟩
  have hfMin : Measurable fMin := Matrix.measurable_iff.mpr fun a b ↦ by
    dsimp only [fMin, Matrix.of_apply]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
    · exact measurable_const
  have hfCol : Measurable fCol := measurable_pi_iff.mpr fun j ↦ by
    dsimp only [fCol]; split_ifs <;> exact measurable_pi_apply _
  have hcomp := hind_sets.comp hfMin hfCol
  have hEqMin : (fMin ∘ fun ω (p : S_min) ↦ A ω p.1.1.1 p.1.1.2) =
      fun ω ↦ (A ω).submatrix i.succAbove i.succAbove := by
    ext ω a b
    change fMin (fun p ↦ A ω p.1.1.1 p.1.1.2) a b = A ω (i.succAbove a) (i.succAbove b)
    dsimp only [fMin, Matrix.of_apply]
    split_ifs with h h'
    · rfl
    · exact hA.apply_symm ω (i.succAbove a) (i.succAbove b)
    · have hab : i.succAbove a = i.succAbove b := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
      rw [hab, hA.apply_diag ω (i.succAbove b)]
  have hEqCol : (fCol ∘ fun ω (p : S_col) ↦ A ω p.1.1.1 p.1.1.2) =
      fun ω j ↦ A ω (i.succAbove j) i := by
    ext ω j
    change fCol (fun p ↦ A ω p.1.1.1 p.1.1.2) j = A ω (i.succAbove j) i
    dsimp only [fCol]
    split_ifs
    · rfl
    · exact hA.apply_symm ω (i.succAbove j) i
  rwa [hEqMin, hEqCol] at hcomp

/-- Principal minor decomposition (`Fin.succAbove`) for a hollow symmetric random matrix:
the `i.succAbove` minor satisfies `HasHollowSymmEntryLaw`, the deleted off-diagonal column
satisfies `HasColEntryLaw`, and the minor and column are mutually independent. -/
theorem HasHollowSymmEntryLaw.submatrix_principal
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : HasHollowSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    HasHollowSymmEntryLaw (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove) μ P ∧
      HasColEntryLaw (fun ω j ↦ A ω (i.succAbove j) i) μ P ∧
      IndepFun (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove)
        (fun ω j ↦ A ω (i.succAbove j) i) P :=
  ⟨hA.submatrix_succAbove i, hA.hasColEntryLaw_succAbove i, hA.indepFun_submatrix_succAbove i⟩

end PrincipalSubmatrix

/-! ### 4. Erdős–Rényi random adjacency matrix ensemble and canonical bridge -/

section ErdosRenyiBridge

/-- A random $n \times n$ real matrix $G$ has the Erdős–Rényi adjacency matrix law with edge
probability $p$ if it satisfies `HasHollowSymmEntryLaw G (realBernoulliMeasure p) P`. -/
def HasErdosRenyiAdjLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (P : Measure Ω) : Prop :=
  HasHollowSymmEntryLaw G (realBernoulliMeasure p) P

/-- Definitional unfolding of `ProbabilityTheory.HasErdosRenyiAdjLaw`. -/
theorem hasErdosRenyiAdjLaw_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (P : Measure Ω) :
    HasErdosRenyiAdjLaw G p P = HasHollowSymmEntryLaw G (realBernoulliMeasure p) P := by rfl

/-- Characterization of `ProbabilityTheory.HasErdosRenyiAdjLaw`. -/
@[simp, grind =]
theorem hasErdosRenyiAdjLaw_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (P : Measure Ω) :
    HasErdosRenyiAdjLaw G p P ↔ HasHollowSymmEntryLaw G (realBernoulliMeasure p) P := Iff.rfl

/-- Projection from `HasErdosRenyiAdjLaw` to `HasHollowSymmEntryLaw`. -/
theorem HasErdosRenyiAdjLaw.hasHollowSymmEntryLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {p : ℝ} {P : Measure Ω}
    (hG : HasErdosRenyiAdjLaw G p P) :
    HasHollowSymmEntryLaw G (realBernoulliMeasure p) P := hG

/-- Real adjacency matrix of a simple graph on `Fin n`, using classical decidability of adjacency
so that the map `SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ` requires no `[DecidableRel]`
argument. -/
noncomputable def erdosRenyiAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  @SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _

/-- Definitional unfolding of `ProbabilityTheory.erdosRenyiAdjMatrix`. -/
theorem erdosRenyiAdjMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    erdosRenyiAdjMatrix G = @SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ := by
  rfl

/-- `erdosRenyiAdjMatrix G` agrees with `G.adjMatrix ℝ` for every `[DecidableRel G.Adj]`
instance. -/
theorem erdosRenyiAdjMatrix_eq_adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    erdosRenyiAdjMatrix G = G.adjMatrix ℝ := by
  ext i j
  rw [erdosRenyiAdjMatrix_def, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

/-- Coordinate evaluation of `erdosRenyiAdjMatrix G` under classical decidability of adjacency. -/
theorem erdosRenyiAdjMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    erdosRenyiAdjMatrix G i j =
      @ite ℝ (G.Adj i j) (Classical.propDecidable (G.Adj i j)) 1 0 := by
  rw [erdosRenyiAdjMatrix_def, SimpleGraph.adjMatrix_apply]

/-- Off-diagonal entry of `erdosRenyiAdjMatrix G` when `i` and `j` are adjacent. -/
@[simp, grind =]
theorem erdosRenyiAdjMatrix_apply_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n}
    (h : G.Adj i j) : erdosRenyiAdjMatrix G i j = 1 := by
  rw [erdosRenyiAdjMatrix_def, SimpleGraph.adjMatrix_apply]; simp [h]

/-- Entry of `erdosRenyiAdjMatrix G` when `i` and `j` are not adjacent. -/
@[simp, grind =]
theorem erdosRenyiAdjMatrix_apply_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n}
    (h : ¬ G.Adj i j) : erdosRenyiAdjMatrix G i j = 0 := by
  rw [erdosRenyiAdjMatrix_def, SimpleGraph.adjMatrix_apply]; simp [h]

/-- Every diagonal entry of `erdosRenyiAdjMatrix G` vanishes. -/
@[grind =]
theorem erdosRenyiAdjMatrix_apply_diag {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    erdosRenyiAdjMatrix G i i = 0 :=
  erdosRenyiAdjMatrix_apply_of_not_adj G (G.irrefl (v := i))

/-- Every `erdosRenyiAdjMatrix G` is symmetric. -/
theorem erdosRenyiAdjMatrix_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) :
    (erdosRenyiAdjMatrix G).IsSymm := by
  classical
  rw [erdosRenyiAdjMatrix_eq_adjMatrix G]
  exact G.isSymm_adjMatrix

/-- Every `erdosRenyiAdjMatrix G` satisfies `Matrix.IsAdjMatrix`. -/
theorem erdosRenyiAdjMatrix_isAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    (erdosRenyiAdjMatrix G).IsAdjMatrix := by
  classical
  rw [erdosRenyiAdjMatrix_eq_adjMatrix G]
  exact G.isAdjMatrix_adjMatrix (α := ℝ)

/-- `erdosRenyiAdjMatrix` is measurable on `SimpleGraph (Fin n)`. -/
theorem measurable_erdosRenyiAdjMatrix (n : ℕ) :
    Measurable (erdosRenyiAdjMatrix (n := n)) := by
  intro s _
  change MeasurableSet[inferInstance] _
  rw [SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)]
  trivial

private def boolToReal (b : Bool) : ℝ := if b then 1 else 0

private lemma measurable_boolToReal : Measurable boolToReal := measurable_of_countable _

private lemma map_boolToReal_bernoulliMeasure (p : unitInterval) :
    (bernoulliMeasure true false p).map boolToReal = realBernoulliMeasure (p : ℝ) := by
  rw [realBernoulliMeasure_coe_unitInterval]
  ext s hs
  rw [Measure.map_apply measurable_boolToReal hs]
  classical
  simp [bernoulliMeasure_def, Measure.dirac_apply' _ (measurable_boolToReal hs),
    Measure.dirac_apply' _ hs, Set.indicator_apply, boolToReal]

private lemma measurePreserving_edgeBoolMeasurableEquiv_symm (n : ℕ) (p : unitInterval) :
    MeasurePreserving (edgeBoolMeasurableEquiv (Fin n)).symm (erdosRenyiMeasure (Fin n) p)
      (bernoulliHomMeasure {e : Sym2 (Fin n) // ¬ e.IsDiag} p) := by
  refine ⟨(edgeBoolMeasurableEquiv (Fin n)).symm.measurable, ?_⟩
  rw [erdosRenyiMeasure_def]
  have hcoe : (edgeBoolEquiv (Fin n) : ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) →
      SimpleGraph (Fin n)) = edgeBoolMeasurableEquiv (Fin n) := rfl
  rw [hcoe, Measure.map_map (edgeBoolMeasurableEquiv (Fin n)).symm.measurable
    (edgeBoolMeasurableEquiv (Fin n)).measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id]

private lemma erdosRenyiAdjMatrix_edgeBoolEquiv_apply {n : ℕ}
    (ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) {i j : Fin n} (hij : i ≠ j) :
    erdosRenyiAdjMatrix (edgeBoolEquiv (Fin n) ω) i j =
      boolToReal (ω ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩) := by
  cases hval : ω ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
  · have hna : ¬ (edgeBoolEquiv (Fin n) ω).Adj i j := by
      rw [edgeBoolEquiv_adj]; rintro ⟨_, h⟩; exact absurd (hval.symm.trans h) Bool.false_ne_true
    simp [erdosRenyiAdjMatrix_apply_of_not_adj _ hna, boolToReal]
  · have ha : (edgeBoolEquiv (Fin n) ω).Adj i j := by
      rw [edgeBoolEquiv_adj]; exact ⟨hij, hval⟩
    simp [erdosRenyiAdjMatrix_apply_of_adj _ ha, boolToReal]

/-- **Canonical Erdős–Rényi bridge**: the adjacency matrix `erdosRenyiAdjMatrix` of a random graph
distributed according to `erdosRenyiMeasure (Fin n) p` satisfies `HasErdosRenyiAdjLaw` with edge
probability `(p : ℝ)`. -/
theorem hasErdosRenyiAdjLaw_erdosRenyiAdjMatrix (n : ℕ) (p : unitInterval) :
    HasErdosRenyiAdjLaw (erdosRenyiAdjMatrix (n := n)) (p : ℝ) (erdosRenyiMeasure (Fin n) p) := by
  let E := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let Q := bernoulliHomMeasure E p
  have hQ : HasHollowSymmEntryLaw (fun ω : E → Bool ↦ erdosRenyiAdjMatrix (edgeBoolEquiv (Fin n) ω))
      (realBernoulliMeasure (p : ℝ)) Q := by
    refine ⟨fun ω ↦ erdosRenyiAdjMatrix_isSymm _, fun ω i ↦ erdosRenyiAdjMatrix_apply_diag _ i,
      fun i j ↦ (Matrix.measurable_iff.mp (measurable_erdosRenyiAdjMatrix n) i j).comp
        (edgeBoolMeasurableEquiv (Fin n)).measurable, ?_, fun i j hij ↦ ?_⟩
    · let κ : {ij : Fin n × Fin n // ij.1 < ij.2} → E := fun q ↦
        ⟨s(q.1.1, q.1.2), Sym2.mk_isDiag_iff.not.mpr q.2.ne⟩
      have hκ : Function.Injective κ := fun q₁ q₂ hEq ↦ by
        have hs : s(q₁.1.1, q₁.1.2) = s(q₂.1.1, q₂.1.2) := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext h1 h2)
        · exact absurd (q₁.2.trans (h2 ▸ q₂.2)) (by rw [h1]; exact lt_irrefl _)
      have hfun : (fun (q : {ij : Fin n × Fin n // ij.1 < ij.2}) (ω : E → Bool) ↦
          erdosRenyiAdjMatrix (edgeBoolEquiv (Fin n) ω) q.1.1 q.1.2) =
          fun q ω ↦ boolToReal (ω (κ q)) := by
        ext q ω; exact erdosRenyiAdjMatrix_edgeBoolEquiv_apply ω q.2.ne
      rw [hfun]
      have hind : iIndepFun (fun q (ω : E → Bool) ↦ ω (κ q)) Q := by
        rw [show Q = bernoulliProdMeasure (fun _ : E ↦ p) from bernoulliHomMeasure_def E p]
        exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : E ↦ p)).precomp hκ
      exact hind.comp (fun _ ↦ boolToReal) (fun _ ↦ measurable_boolToReal)
    · let e : E := ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
      have hfun : (fun ω : E → Bool ↦ erdosRenyiAdjMatrix (edgeBoolEquiv (Fin n) ω) i j) =
          boolToReal ∘ fun ω : E → Bool ↦ ω e := by
        ext ω; exact erdosRenyiAdjMatrix_edgeBoolEquiv_apply ω hij
      rw [hfun]
      refine ⟨(measurable_boolToReal.comp (measurable_pi_apply e)).aemeasurable, ?_⟩
      rw [← Measure.map_map measurable_boolToReal (measurable_pi_apply e),
        show Q = bernoulliProdMeasure (fun _ : E ↦ p) from bernoulliHomMeasure_def E p,
        map_eval_bernoulliProdMeasure, map_boolToReal_bernoulliMeasure]
  have hcomp := hQ.comp_measurePreserving (measurePreserving_edgeBoolMeasurableEquiv_symm n p)
  have hEq : ((fun ω : E → Bool ↦ erdosRenyiAdjMatrix (edgeBoolEquiv (Fin n) ω)) ∘
      (edgeBoolMeasurableEquiv (Fin n)).symm) = erdosRenyiAdjMatrix (n := n) := by
    ext G i j
    change erdosRenyiAdjMatrix (edgeBoolEquiv (Fin n) ((edgeBoolEquiv (Fin n)).symm G)) i j = _
    rw [(edgeBoolEquiv (Fin n)).apply_symm_apply G]
  rw [hasErdosRenyiAdjLaw_iff]
  rwa [hEq] at hcomp

/-- Canonical Erdős–Rényi bridge stated directly in terms of `SimpleGraph.adjMatrix` with
classical adjacency decidability. -/
theorem hasErdosRenyiAdjLaw_adjMatrix_erdosRenyiMeasure (n : ℕ) (p : unitInterval) :
    HasErdosRenyiAdjLaw
      (fun G : SimpleGraph (Fin n) ↦
        @SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _)
      (p : ℝ) (erdosRenyiMeasure (Fin n) p) :=
  hasErdosRenyiAdjLaw_erdosRenyiAdjMatrix n p

end ErdosRenyiBridge

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Positive witness for `HasHollowSymmEntryLaw` on $3 \times 3$ matrices with
$\mathrm{Ber}(1/2)$ off-diagonal entries. -/
theorem exists_hasHollowSymmEntryLaw_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (A : Ω → Matrix (Fin 3) (Fin 3) ℝ),
      HasHollowSymmEntryLaw A (realBernoulliMeasure (1 / 2)) P := by
  have : IsProbabilityMeasure (realBernoulliMeasure (1 / 2)) :=
    isProbabilityMeasure_realBernoulliMeasure (by norm_num) (by norm_num)
  exact ⟨{ij : Fin 3 × Fin 3 // ij.1 < ij.2} → ℝ, inferInstance,
    Measure.pi fun _ ↦ realBernoulliMeasure (1 / 2), hollowSymmMatrixOfStrictUpper,
    hasHollowSymmEntryLaw_hollowSymmMatrixOfStrictUpper_pi 3 (realBernoulliMeasure (1 / 2))⟩

/-- Negative witness for `HasHollowSymmEntryLaw`: the constant $2 \times 2$ identity matrix fails
the zero-diagonal condition for every measure `P` and entry law `μ`. -/
theorem not_hasHollowSymmEntryLaw_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℝ) :
    ¬ HasHollowSymmEntryLaw (fun _ : Ω ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) μ P := by
  intro h
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra hemp
    have h0 : P Set.univ = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty]
    exact zero_ne_one (h0.symm.trans measure_univ)
  obtain ⟨ω, _⟩ := hne
  have h0 := h.apply_diag ω 0
  simp at h0

/-- Positive witness for `HasErdosRenyiAdjLaw` on $3$-vertex Erdős–Rényi random graphs at
edge probability $p = 1 / 2$. -/
theorem exists_hasErdosRenyiAdjLaw_witness :
    ∃ A : SimpleGraph (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ,
      HasErdosRenyiAdjLaw A (1 / 2) (erdosRenyiMeasure (Fin 3) ⟨1 / 2, by norm_num⟩) :=
  ⟨erdosRenyiAdjMatrix, hasErdosRenyiAdjLaw_erdosRenyiAdjMatrix 3 ⟨1 / 2, by norm_num⟩⟩

end Witnesses

end ProbabilityTheory
