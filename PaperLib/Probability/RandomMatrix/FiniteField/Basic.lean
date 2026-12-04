/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Random Matrices and Random Vectors over Finite Fields

This module extends the real discrete random matrix framework of
`PaperLib.Probability.DiscreteRandomMatrix.Basic` to random matrices and random vectors valued
in an arbitrary finite type / finite field `F`, providing:

- `PaperLib.ProbabilityTheory.IsIIDMatrixOver`,
  `PaperLib.ProbabilityTheory.iidMatrixMeasureOver`,
  `PaperLib.ProbabilityTheory.iidMatrixVarOver`, and
  `PaperLib.ProbabilityTheory.isIIDMatrixOver_iidMatrixMeasureOver`: independent and identically
  distributed `Matrix m n F` random matrices and their canonical product-space realizations,
  along with `uniformOn` bridges (`isIIDMatrixOver_uniformOn`), event law invariance
  (`IsIIDMatrixOver.measureReal_preimage_eq`), and row/column/submatrix extractions.
- `PaperLib.ProbabilityTheory.IsIIDVecOver`, `PaperLib.ProbabilityTheory.iidVecMeasureOver`,
  `PaperLib.ProbabilityTheory.isIIDVecOver_iidVecMeasureOver`, and
  `PaperLib.ProbabilityTheory.uniformOn_vec_eq_iidVecMeasureOver`: i.i.d. random vectors
  `Ω → n → F` and their `uniformOn` bridges.
- `PaperLib.ProbabilityTheory.IndepFun.measureReal_mem_and_mem_eq_sum`,
  `PaperLib.ProbabilityTheory.IndepFun.mul_le_measureReal_mem_and_mem`,
  `PaperLib.ProbabilityTheory.IndepFun.cond_measureReal_mem_eq`, and
  `PaperLib.ProbabilityTheory.IndepFun.integral_mul_ite_bool_le`: finite-fiber conditional
  probability and inductive exponential-weight integration estimates for independent random
  variables.
- `PaperLib.ProbabilityTheory.IsIIDVecOver.measureReal_mulVec_eq_le_maxPointMass_pow`:
  linear-algebraic anti-concentration bound
  $\mathbb{P}(M x = z) \le |\mu|_\infty^{\mathrm{rank}(M)}$ for any matrix $M \in F^{m \times n}$
  and independent $\mu$-distributed vector $x \in F^n$.
- `PaperLib.ProbabilityTheory.exists_Q_isIIDVecOver_abs_measureReal_dotProduct_sub_inv_le`:
  Fourier / random-walk convergence theorem showing that for any non-degenerate probability
  measure $\mu$ on `ZMod p` (prime $p$) and $\varepsilon > 0$, there exists $Q$ such that whenever
  $h \in (\mathrm{ZMod}\,p)^n$ has at least $Q$ nonzero entries, the dot product $h \cdot x$ is
  $\varepsilon$-almost uniform on `ZMod p`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsIIDMatrixOver`,
  `PaperLib.ProbabilityTheory.iidMatrixMeasureOver`,
  `PaperLib.ProbabilityTheory.iidMatrixVarOver`,
  `PaperLib.ProbabilityTheory.isIIDMatrixOver_uniformOn`,
  `PaperLib.ProbabilityTheory.IsIIDMatrixOver.measureReal_preimage_eq`.
- `PaperLib.ProbabilityTheory.IsIIDVecOver`, `PaperLib.ProbabilityTheory.iidVecMeasureOver`,
  `PaperLib.ProbabilityTheory.uniformOn_vec_eq_iidVecMeasureOver`,
  `PaperLib.ProbabilityTheory.isIIDVecOver_uniformOn`.
- `PaperLib.ProbabilityTheory.IndepFun.mul_le_measureReal_mem_and_mem`,
  `PaperLib.ProbabilityTheory.IndepFun.cond_measureReal_mem_eq`,
  `PaperLib.ProbabilityTheory.IndepFun.integral_mul_ite_bool_le`.
- `PaperLib.ProbabilityTheory.IsIIDVecOver.measureReal_mulVec_eq_le_maxPointMass_pow`.
- `PaperLib.ProbabilityTheory.exists_Q_isIIDVecOver_abs_measureReal_dotProduct_sub_inv_le`.

## References

* J. Fulman, *Random matrix theory over finite fields*, Bull. Amer. Math. Soc. 39 (2001), no. 1,
  51–85, `doi:10.1090/s0273-0979-01-00920-x`.
* R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511525926`.
* O. Kallenberg, *Foundations of Modern Probability*, 2nd ed., Springer, 2002,
  `doi:10.1007/978-1-4757-4015-8`.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Field i.i.d. Matrix and Vector Ensembles -/

section MatrixOver

variable {Ω m n F : Type*}

/-- An $m \times n$ random matrix $M : \Omega \to \mathrm{Matrix}\,m\,n\,F$ has independent and
identically distributed entries with distribution $\mu$ if every entry is measurable, the entries
are mutually independent under $P$, and every entry has pushforward law $\mu$. -/
def IsIIDMatrixOver [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (M : Ω → Matrix m n F) (μ : Measure F) : Prop :=
  (∀ i j, Measurable (fun ω ↦ M ω i j)) ∧
    iIndepFun (fun ij : m × n ↦ fun ω ↦ M ω ij.1 ij.2) P ∧
    ∀ i j, P.map (fun ω ↦ M ω i j) = μ

theorem isIIDMatrixOver_def [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (M : Ω → Matrix m n F) (μ : Measure F) :
    IsIIDMatrixOver P M μ =
      ((∀ i j, Measurable (fun ω ↦ M ω i j)) ∧
        iIndepFun (fun ij : m × n ↦ fun ω ↦ M ω ij.1 ij.2) P ∧
        ∀ i j, P.map (fun ω ↦ M ω i j) = μ) := by rfl

@[grind =]
theorem isIIDMatrixOver_iff [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (M : Ω → Matrix m n F) (μ : Measure F) :
    IsIIDMatrixOver P M μ ↔
      (∀ i j, Measurable (fun ω ↦ M ω i j)) ∧
        iIndepFun (fun ij : m × n ↦ fun ω ↦ M ω ij.1 ij.2) P ∧
        ∀ i j, P.map (fun ω ↦ M ω i j) = μ := Iff.rfl

lemma IsIIDMatrixOver.measurable_entry [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) (i : m) (j : n) :
    Measurable (fun ω ↦ M ω i j) := hM.1 i j

lemma IsIIDMatrixOver.aemeasurable_entry [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) (i : m) (j : n) :
    AEMeasurable (fun ω ↦ M ω i j) P := (hM.measurable_entry i j).aemeasurable

lemma IsIIDMatrixOver.indep_entries [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) :
    iIndepFun (fun ij : m × n ↦ fun ω ↦ M ω ij.1 ij.2) P := hM.2.1

lemma IsIIDMatrixOver.indepFun_entry [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) {i₁ i₂ : m} {j₁ j₂ : n}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) : IndepFun (fun ω ↦ M ω i₁ j₁) (fun ω ↦ M ω i₂ j₂) P :=
  hM.indep_entries.indepFun hne

lemma IsIIDMatrixOver.map_entry [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) (i : m) (j : n) :
    P.map (fun ω ↦ M ω i j) = μ := hM.2.2 i j

lemma IsIIDMatrixOver.maxPointMassRV_entry [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) (i : m) (j : n) :
    maxPointMassRV P (fun ω ↦ M ω i j) = maxPointMass μ := by
  rw [maxPointMassRV_def, hM.map_entry i j]

lemma IsIIDMatrixOver.submatrix {m' n' : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F}
    {μ : Measure F} (hM : IsIIDMatrixOver P M μ) {r : m' → m} {c : n' → n}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    IsIIDMatrixOver P (fun ω ↦ (M ω).submatrix r c) μ :=
  ⟨fun i j ↦ hM.measurable_entry (r i) (c j),
    hM.indep_entries.precomp (hr.prodMap hc),
    fun i j ↦ hM.map_entry (r i) (c j)⟩

lemma IsIIDMatrixOver.transpose [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) :
    IsIIDMatrixOver P (fun ω ↦ (M ω).transpose) μ :=
  ⟨fun i j ↦ hM.measurable_entry j i,
    hM.indep_entries.precomp (g := fun ji : n × m ↦ (ji.2, ji.1)) fun _ _ h ↦
      Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
    fun i j ↦ hM.map_entry j i⟩

/-- Compatibility of `IsIIDMatrixOver` with `IsIIDMatrix` on `Fin n × Fin n → ℝ`. -/
lemma isIIDMatrixOver_iff_isIIDMatrix [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) :
    IsIIDMatrixOver P M μ ↔ IsIIDMatrix P M μ := Iff.rfl

/-- Canonical product measure on `(m × n) → F` representing independent draws from `μ`. -/
noncomputable def iidMatrixMeasureOver (m n : Type*) [Fintype m] [Fintype n] {F : Type*}
    [MeasurableSpace F] (μ : Measure F) : Measure ((m × n) → F) :=
  Measure.pi (fun _ : m × n ↦ μ)

theorem iidMatrixMeasureOver_def (m n : Type*) [Fintype m] [Fintype n] {F : Type*}
    [MeasurableSpace F] (μ : Measure F) :
    iidMatrixMeasureOver m n μ = Measure.pi (fun _ : m × n ↦ μ) := by rfl

instance isProbabilityMeasure_iidMatrixMeasureOver [Fintype m] [Fintype n] [MeasurableSpace F]
    (μ : Measure F) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidMatrixMeasureOver m n μ) := by
  rw [iidMatrixMeasureOver_def]
  infer_instance

/-- Canonical coordinate matrix on `(m × n) → F`. -/
def iidMatrixVarOver (m n : Type*) {F : Type*} (ω : (m × n) → F) : Matrix m n F :=
  Matrix.of fun i j ↦ ω (i, j)

theorem iidMatrixVarOver_def (m n : Type*) {F : Type*} (ω : (m × n) → F) :
    iidMatrixVarOver m n ω = Matrix.of fun i j ↦ ω (i, j) := by rfl

@[simp, grind =]
theorem iidMatrixVarOver_apply (m n : Type*) {F : Type*} (ω : (m × n) → F) (i : m) (j : n) :
    iidMatrixVarOver m n ω i j = ω (i, j) := by rfl

lemma isIIDMatrixOver_iidMatrixMeasureOver [Fintype m] [Fintype n] [MeasurableSpace F]
    (μ : Measure F) [IsProbabilityMeasure μ] :
    IsIIDMatrixOver (iidMatrixMeasureOver m n μ) (iidMatrixVarOver m n) μ :=
  ⟨fun i j ↦ measurable_pi_apply (i, j),
    iIndepFun_pi (μ := fun _ : m × n ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
    fun i j ↦ (measurePreserving_eval (fun _ : m × n ↦ μ) (i, j)).map_eq⟩

end MatrixOver

section VecOver

variable {Ω m n F : Type*}

/-- A random vector `x : Ω → n → F` has independent and identically distributed coordinates with
distribution `μ` if every coordinate is measurable, all coordinates are mutually independent under
`P`, and every coordinate has pushforward law `μ`. -/
def IsIIDVecOver [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (x : Ω → n → F) (μ : Measure F) : Prop :=
  (∀ j : n, Measurable (fun ω ↦ x ω j)) ∧
    iIndepFun (fun j : n ↦ fun ω ↦ x ω j) P ∧
    ∀ j : n, P.map (fun ω ↦ x ω j) = μ

theorem isIIDVecOver_def [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (x : Ω → n → F) (μ : Measure F) :
    IsIIDVecOver P x μ =
      ((∀ j : n, Measurable (fun ω ↦ x ω j)) ∧
        iIndepFun (fun j : n ↦ fun ω ↦ x ω j) P ∧
        ∀ j : n, P.map (fun ω ↦ x ω j) = μ) := by rfl

@[grind =]
theorem isIIDVecOver_iff [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (x : Ω → n → F) (μ : Measure F) :
    IsIIDVecOver P x μ ↔
      (∀ j : n, Measurable (fun ω ↦ x ω j)) ∧
        iIndepFun (fun j : n ↦ fun ω ↦ x ω j) P ∧
        ∀ j : n, P.map (fun ω ↦ x ω j) = μ := Iff.rfl

lemma IsIIDVecOver.measurable_coord [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) (j : n) : Measurable (fun ω ↦ x ω j) := hx.1 j

lemma IsIIDVecOver.aemeasurable_coord [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) (j : n) : AEMeasurable (fun ω ↦ x ω j) P :=
  (hx.measurable_coord j).aemeasurable

lemma IsIIDVecOver.indep_coords [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) : iIndepFun (fun j : n ↦ fun ω ↦ x ω j) P := hx.2.1

lemma IsIIDVecOver.indepFun_coord [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) {i j : n} (hne : i ≠ j) :
    IndepFun (fun ω ↦ x ω i) (fun ω ↦ x ω j) P := hx.indep_coords.indepFun hne

lemma IsIIDVecOver.map_coord [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) (j : n) : P.map (fun ω ↦ x ω j) = μ := hx.2.2 j

lemma IsIIDVecOver.maxPointMassRV_coord [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) (j : n) :
    maxPointMassRV P (fun ω ↦ x ω j) = maxPointMass μ := by
  rw [maxPointMassRV_def, hx.map_coord j]

lemma IsIIDVecOver.comp {n' : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) {g : n' → n} (hg : Function.Injective g) :
    IsIIDVecOver P (fun ω k ↦ x ω (g k)) μ :=
  ⟨fun k ↦ hx.measurable_coord (g k), hx.indep_coords.precomp hg, fun k ↦ hx.map_coord (g k)⟩

lemma IsIIDMatrixOver.row [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) (i : m) : IsIIDVecOver P (fun ω j ↦ M ω i j) μ :=
  ⟨fun j ↦ hM.measurable_entry i j,
    hM.indep_entries.precomp (g := fun j : n ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2,
    fun j ↦ hM.map_entry i j⟩

lemma IsIIDMatrixOver.col [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) (j : n) : IsIIDVecOver P (fun ω i ↦ M ω i j) μ :=
  ⟨fun i ↦ hM.measurable_entry i j,
    hM.indep_entries.precomp (g := fun i : m ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1,
    fun i ↦ hM.map_entry i j⟩

/-- Canonical product measure on `n → F` for independent draws from `μ`. -/
noncomputable def iidVecMeasureOver (n : Type*) [Fintype n] {F : Type*} [MeasurableSpace F]
    (μ : Measure F) : Measure (n → F) :=
  Measure.pi (fun _ : n ↦ μ)

theorem iidVecMeasureOver_def (n : Type*) [Fintype n] {F : Type*} [MeasurableSpace F]
    (μ : Measure F) :
    iidVecMeasureOver n μ = Measure.pi (fun _ : n ↦ μ) := by rfl

instance isProbabilityMeasure_iidVecMeasureOver [Fintype n] [MeasurableSpace F] (μ : Measure F)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iidVecMeasureOver n μ) := by
  rw [iidVecMeasureOver_def]
  infer_instance

lemma isIIDVecOver_iidVecMeasureOver [Fintype n] [MeasurableSpace F] (μ : Measure F)
    [IsProbabilityMeasure μ] :
    IsIIDVecOver (iidVecMeasureOver n μ) (id : (n → F) → (n → F)) μ :=
  ⟨fun j ↦ measurable_pi_apply j,
    iIndepFun_pi (μ := fun _ : n ↦ μ) (X := fun _ z ↦ z) (fun _ ↦ aemeasurable_id),
    fun j ↦ (measurePreserving_eval (fun _ : n ↦ μ) j).map_eq⟩

/-- Any i.i.d. random vector `x : Ω → n → F` with marginal law `μ` pushes `P` forward to
`iidVecMeasureOver n μ`. -/
theorem IsIIDVecOver.map_eq_iidVecMeasureOver [Fintype n] [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {x : Ω → n → F} {μ : Measure F} (hx : IsIIDVecOver P x μ) :
    P.map x = iidVecMeasureOver n μ := by
  rw [iidVecMeasureOver_def]
  calc
    P.map x = Measure.pi (fun j ↦ P.map (fun ω ↦ x ω j)) :=
      hx.indep_coords.map_fun_eq_pi_map fun j ↦ hx.aemeasurable_coord j
    _ = Measure.pi (fun _ : n ↦ μ) := by
      rw [show (fun j ↦ P.map (fun ω ↦ x ω j)) = (fun _ : n ↦ μ) from
        funext fun j ↦ hx.map_coord j]

/-- Pushforward law of any injective submatrix extraction under `IsIIDMatrixOver`. -/
theorem IsIIDMatrixOver.map_submatrix_eq {m' n' : Type*} [Fintype m'] [Fintype n']
    [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F} (hM : IsIIDMatrixOver P M μ)
    {r : m' → m} {c : n' → n} (hr : Function.Injective r) (hc : Function.Injective c) :
    P.map (fun ω ↦ (M ω).submatrix r c) =
      (iidMatrixMeasureOver m' n' μ).map (iidMatrixVarOver m' n') := by
  have hsub := hM.submatrix hr hc
  let f : Ω → (m' × n') → F := fun ω ij ↦ M ω (r ij.1) (c ij.2)
  have hf_map : P.map f = iidMatrixMeasureOver m' n' μ := by
    rw [iidMatrixMeasureOver_def]
    calc
      P.map f = Measure.pi (fun ij : m' × n' ↦ P.map (fun ω ↦ f ω ij)) :=
        hsub.indep_entries.map_fun_eq_pi_map fun ij ↦ hsub.aemeasurable_entry ij.1 ij.2
      _ = Measure.pi (fun _ : m' × n' ↦ μ) := by
        rw [show (fun ij : m' × n' ↦ P.map (fun ω ↦ f ω ij)) = (fun _ : m' × n' ↦ μ) from
          funext fun ij ↦ hsub.map_entry ij.1 ij.2]
  have hcomp1 : (fun ω ↦ (M ω).submatrix r c) = iidMatrixVarOver m' n' ∘ f := by
    ext ω i j; rfl
  have hvar_meas : Measurable (iidMatrixVarOver m' n' : ((m' × n') → F) → Matrix m' n' F) :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun ij ↦ hsub.measurable_entry ij.1 ij.2
  rw [hcomp1, ← Measure.map_map hvar_meas hf_meas, hf_map]

/-- Any submatrix on a set of rows `S : Finset m` is independent of any row `i₀ ∉ S`. -/
lemma IsIIDMatrixOver.indepFun_rows_submatrix_row {m' : Type*} [Finite n]
    [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F} (hM : IsIIDMatrixOver P M μ)
    (S : Finset m) {r : m' → m} (hr : ∀ i', r i' ∈ S) {i₀ : m} (hi₀ : i₀ ∉ S) :
    IndepFun (fun ω ↦ (M ω).submatrix r id) (fun ω j ↦ M ω i₀ j) P := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let A : Finset (m × n) := S ×ˢ Finset.univ
  let B : Finset (m × n) := {i₀} ×ˢ Finset.univ
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hA hB
    simp only [A, B, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hA hB
    exact hi₀ (hB ▸ hA)
  have hind := hM.indep_entries.indepFun_finset A B hdisj fun ij ↦ hM.measurable_entry ij.1 ij.2
  let gA : (↥A → F) → Matrix m' n F := fun u ↦
    Matrix.of fun i j ↦ u ⟨(r i, j), Finset.mem_product.mpr ⟨hr i, Finset.mem_univ _⟩⟩
  let gB : (↥B → F) → (n → F) := fun u j ↦
    u ⟨(i₀, j), Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩⟩
  have hgA : Measurable gA := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply _
  have hgB : Measurable gB := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  exact hind.comp hgA hgB

lemma IsIIDMatrixOver.measurable_matrix [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F} (hM : IsIIDMatrixOver P M μ) :
    Measurable M :=
  Matrix.measurable_iff.mpr hM.measurable_entry

/-- Pushforward law of an i.i.d. random matrix `M : Ω → Matrix m n F` equals the law of the
canonical coordinate matrix `iidMatrixVarOver m n` under `iidMatrixMeasureOver m n μ`. -/
theorem IsIIDMatrixOver.map_eq [Fintype m] [Fintype n] [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F} (hM : IsIIDMatrixOver P M μ) :
    P.map M = (iidMatrixMeasureOver m n μ).map (iidMatrixVarOver m n) := by
  simpa using hM.map_submatrix_eq Function.injective_id Function.injective_id

/-- Event probabilities of an i.i.d. random matrix depend only on the entry law `μ` and coincide
with those on the canonical product space. -/
theorem IsIIDMatrixOver.measureReal_preimage_eq [Fintype m] [Fintype n] [MeasurableSpace Ω]
    [MeasurableSpace F] {P : Measure Ω} {M : Ω → Matrix m n F} {μ : Measure F}
    (hM : IsIIDMatrixOver P M μ) {S : Set (Matrix m n F)} (hS : MeasurableSet S) :
    P.real (M ⁻¹' S) = (iidMatrixMeasureOver m n μ).real (iidMatrixVarOver m n ⁻¹' S) := by
  have hvar : Measurable (iidMatrixVarOver m n : ((m × n) → F) → Matrix m n F) :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  rw [← map_measureReal_apply hM.measurable_matrix hS, hM.map_eq,
    map_measureReal_apply hvar hS]

end VecOver

/-! ### 2. Uniform Measure Bridges on Finite Product Spaces -/

section UniformBridges

variable {m n F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]

/-- On `n → F`, `uniformOn Set.univ` equals the product measure `Measure.pi` of
`uniformOn Set.univ` on each coordinate. -/
theorem uniformOn_vec_eq_iidVecMeasureOver [Fintype n] [Finite F] :
    (uniformOn (Set.univ : Set (n → F))) =
      iidVecMeasureOver n (uniformOn (Set.univ : Set F)) := by
  have huniv : (Set.univ : Set (n → F)) = Set.univ.pi (fun _ : n ↦ (Set.univ : Set F)) := by
    ext x; simp
  rw [huniv, uniformOn_pi, iidVecMeasureOver_def]

/-- The identity random vector on `(n → F, uniformOn Set.univ)` is i.i.d. with uniform
coordinate distribution `uniformOn Set.univ`. -/
theorem isIIDVecOver_uniformOn [Finite n] [Finite F] [Nonempty F] :
    IsIIDVecOver (uniformOn (Set.univ : Set (n → F))) (id : (n → F) → (n → F))
      (uniformOn (Set.univ : Set F)) := by
  classical
  have : Fintype n := Fintype.ofFinite n
  rw [uniformOn_vec_eq_iidVecMeasureOver]
  exact isIIDVecOver_iidVecMeasureOver (uniformOn (Set.univ : Set F))

/-- Under `uniformOn Set.univ` on `Matrix m n F`, all entries are measurable, mutually independent,
and uniformly distributed on `F`. -/
theorem isIIDMatrixOver_uniformOn [Finite m] [Finite n] [Finite F] [Nonempty F] :
    IsIIDMatrixOver (uniformOn (Set.univ : Set (Matrix m n F)))
      (id : Matrix m n F → Matrix m n F) (uniformOn (Set.univ : Set F)) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  have : Fintype F := Fintype.ofFinite F
  let e : Matrix m n F ≃ ((m × n) → F) :=
    { toFun := fun A ij ↦ A ij.1 ij.2
      invFun := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
      left_inv := fun A ↦ by ext i j; rfl
      right_inv := fun ω ↦ by ext ⟨i, j⟩; rfl }
  let eMeas : Matrix m n F ≃ᵐ ((m × n) → F) :=
    { toEquiv := e
      measurable_toFun := measurable_pi_iff.mpr fun ij ↦ Matrix.measurable_apply
      measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j) }
  have hpi := isIIDMatrixOver_iidMatrixMeasureOver (m := m) (n := n)
    (uniformOn (Set.univ : Set F))
  have hmap : (uniformOn (Set.univ : Set (Matrix m n F))).map eMeas =
      iidMatrixMeasureOver m n (uniformOn (Set.univ : Set F)) := by
    have huniv : (Set.univ : Set ((m × n) → F)) =
        Set.univ.pi (fun _ : m × n ↦ (Set.univ : Set F)) := by ext x; simp
    rw [iidMatrixMeasureOver_def, ← uniformOn_pi, ← huniv]
    ext s hs
    have hM_s : MeasurableSet (eMeas ⁻¹' s) := eMeas.measurable hs
    rw [Measure.map_apply eMeas.measurable hs, uniformOn_univ, uniformOn_univ]
    have hfin_M : (eMeas ⁻¹' s).Finite := Set.toFinite _
    have hfin_pi : s.Finite := Set.toFinite _
    rw [Measure.count_apply_finite' hfin_M hM_s, Measure.count_apply_finite' hfin_pi hs]
    have hcard_univ : (Fintype.card (Matrix m n F) : ENNReal) = Fintype.card ((m × n) → F) :=
      congrArg Nat.cast (Fintype.card_congr e)
    rw [hcard_univ]
    congr 2
    have hcard : hfin_M.toFinset.card = hfin_pi.toFinset.card := by
      refine Finset.card_bij (fun A _ ↦ e A) ?_ ?_ ?_
      · intro A hA
        simpa [eMeas] using hA
      · intro A₁ _ A₂ _ h
        exact e.injective h
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simpa [eMeas] using hy
    rw [hcard]
  refine ⟨fun i j ↦ Matrix.measurable_apply, ?_, fun i j ↦ ?_⟩
  · have hind := hpi.indep_entries
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro S sets hsets
    have hpi_sets : ∀ ij ∈ S,
        MeasurableSet ((fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω ij.1 ij.2) ⁻¹' sets ij) :=
      fun ij hij ↦ (hsets ij hij).preimage (hpi.measurable_entry ij.1 ij.2)
    have hcap : (⋂ ij ∈ S, (fun ω : Matrix m n F ↦ id ω ij.1 ij.2) ⁻¹' sets ij) =
        eMeas ⁻¹' (⋂ ij ∈ S,
          (fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω ij.1 ij.2) ⁻¹' sets ij) := by
      ext A; simp [eMeas, e]
    have hmeas_cap : MeasurableSet
        (⋂ ij ∈ S, (fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω ij.1 ij.2) ⁻¹' sets ij) :=
      MeasurableSet.biInter S.countable_toSet hpi_sets
    have heq_set : ∀ ij : m × n,
        (fun ω : Matrix m n F ↦ id ω ij.1 ij.2) ⁻¹' sets ij =
          eMeas ⁻¹' ((fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω ij.1 ij.2) ⁻¹' sets ij) := by
      intro ij; ext A; simp [eMeas, e]
    calc
      (uniformOn (Set.univ : Set (Matrix m n F)))
          (⋂ ij ∈ S, (fun ω : Matrix m n F ↦ id ω ij.1 ij.2) ⁻¹' sets ij)
        = (uniformOn (Set.univ : Set (Matrix m n F))).map eMeas
            (⋂ ij ∈ S, (fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω ij.1 ij.2) ⁻¹' sets ij) := by
          rw [hcap, Measure.map_apply eMeas.measurable hmeas_cap]
      _ = iidMatrixMeasureOver m n (uniformOn (Set.univ : Set F))
            (⋂ ij ∈ S, (fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω ij.1 ij.2) ⁻¹' sets ij) := by
          rw [hmap]
      _ = ∏ ij ∈ S, iidMatrixMeasureOver m n (uniformOn (Set.univ : Set F))
            ((fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω ij.1 ij.2) ⁻¹' sets ij) := by
          simpa using hind S hsets
      _ = ∏ ij ∈ S, (uniformOn (Set.univ : Set (Matrix m n F)))
            ((fun ω : Matrix m n F ↦ id ω ij.1 ij.2) ⁻¹' sets ij) := by
          refine Finset.prod_congr rfl fun ij hij ↦ ?_
          rw [← hmap, Measure.map_apply eMeas.measurable (hpi_sets ij hij), heq_set ij]
  · have hcomp : (fun ω : Matrix m n F ↦ id ω i j) =
        (fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω i j) ∘ eMeas := rfl
    have hmap_ae : AEMeasurable (fun ω : (m × n) → F ↦ iidMatrixVarOver m n ω i j)
        ((uniformOn (Set.univ : Set (Matrix m n F))).map eMeas) :=
      (hpi.measurable_entry i j).aemeasurable
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmap_ae eMeas.measurable.aemeasurable,
      hmap, hpi.map_entry i j]

/-- Under `uniformOn Set.univ` on `Matrix m n F`, any injective submatrix pushforward equals
`uniformOn Set.univ` on `Matrix m' n' F`. -/
theorem uniformOn_matrix_submatrix_map {m' n' : Type*}
    [Finite m] [Finite n] [Finite m'] [Finite n'] [Finite F] [Nonempty F]
    {r : m' → m} {c : n' → n} (hr : Function.Injective r) (hc : Function.Injective c) :
    (uniformOn (Set.univ : Set (Matrix m n F))).map (fun A ↦ A.submatrix r c) =
      uniformOn (Set.univ : Set (Matrix m' n' F)) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  have : Fintype m' := Fintype.ofFinite m'
  have : Fintype n' := Fintype.ofFinite n'
  have : Fintype F := Fintype.ofFinite F
  have h1 := (isIIDMatrixOver_uniformOn (m := m) (n := n) (F := F)).map_submatrix_eq hr hc
  have h2 := (isIIDMatrixOver_uniformOn (m := m') (n := n') (F := F)).map_submatrix_eq
    (r := id) (c := id) Function.injective_id Function.injective_id
  simpa using h1.trans h2.symm

/-- Under `uniformOn Set.univ`, the singleton probability of any point in `F` is
`(Fintype.card F)⁻¹`. -/
lemma uniformOn_univ_real_singleton [Fintype F] (a : F) :
    (uniformOn (Set.univ : Set F)).real {a} = (Fintype.card F : ℝ)⁻¹ := by
  rw [Measure.real_def, uniformOn_univ, Measure.count_singleton, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- The maximum point mass of `uniformOn Set.univ` on a nonempty finite type `F` is
`(Fintype.card F)⁻¹`. -/
@[simp]
lemma maxPointMass_uniformOn_univ [Fintype F] [Nonempty F] :
    maxPointMass (uniformOn (Set.univ : Set F)) = (Fintype.card F : ℝ)⁻¹ := by
  refine le_antisymm ?_ ?_
  · rw [maxPointMass_le_iff]
    intro a
    rw [uniformOn_univ_real_singleton]
  · obtain ⟨a⟩ := ‹Nonempty F›
    simpa [uniformOn_univ_real_singleton] using
      measureReal_singleton_le_maxPointMass (uniformOn (Set.univ : Set F)) a

/-- A probability measure on a finite type with measurable singletons has `maxPointMass μ < 1`
if and only if it gives positive mass to at least two distinct values. -/
theorem maxPointMass_lt_one_iff_exists_ne_pos [Finite F]
    (μ : Measure F) [IsProbabilityMeasure μ] :
    maxPointMass μ < 1 ↔ ∃ a b : F, a ≠ b ∧ 0 < μ {a} ∧ 0 < μ {b} := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hsum : ∑ x : F, μ.real {x} = 1 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F) : Set F)
        (fun x : F ↦ ({x} : Set F)) := fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
    have hunion : (⋃ x ∈ (Finset.univ : Finset F), ({x} : Set F)) = Set.univ := by ext; simp
    rw [← measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x), hunion,
      probReal_univ]
  constructor
  · intro hlt
    have hall_lt : ∀ x : F, μ.real {x} < 1 := fun x ↦
      (measureReal_singleton_le_maxPointMass μ x).trans_lt hlt
    have hex_a : ∃ a : F, 0 < μ.real {a} := by
      by_contra hno
      push Not at hno
      have h0 : ∀ x : F, μ.real {x} = 0 := fun x ↦ le_antisymm (hno x) measureReal_nonneg
      simp [h0] at hsum
    obtain ⟨a, ha⟩ := hex_a
    have hex_b : ∃ b : F, b ≠ a ∧ 0 < μ.real {b} := by
      by_contra hno
      push Not at hno
      have hsum_a : ∑ x : F, μ.real {x} = μ.real {a} :=
        Finset.sum_eq_single a (fun x _ hxa ↦ le_antisymm (hno x hxa) measureReal_nonneg)
          (fun h ↦ (h (Finset.mem_univ a)).elim)
      linarith [hall_lt a]
    obtain ⟨b, hba, hb⟩ := hex_b
    refine ⟨a, b, hba.symm, ?_, ?_⟩
    · exact ENNReal.toReal_pos_iff.mp ha |>.1
    · exact ENNReal.toReal_pos_iff.mp hb |>.1
  · rintro ⟨a, b, hab, ha, hb⟩
    have ha_pos : 0 < μ.real {a} := ENNReal.toReal_pos ha.ne' (measure_ne_top μ _)
    have hb_pos : 0 < μ.real {b} := ENNReal.toReal_pos hb.ne' (measure_ne_top μ _)
    have : Nonempty F := ⟨a⟩
    have hle : ∀ x : F, μ.real {x} ≤ 1 - min (μ.real {a}) (μ.real {b}) := fun x ↦ by
      by_cases hxa : x = a
      · rw [hxa]
        have hle2 : μ.real {a} + μ.real {b} ≤ 1 := by
          have hsub : μ.real {a} + μ.real {b} ≤ ∑ y : F, μ.real {y} := by
            have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ μ.real {x})
              (Finset.subset_univ ({a, b} : Finset F)) (fun _ _ _ ↦ measureReal_nonneg)
            simpa [Finset.sum_pair hab] using hle'
          linarith
        linarith [min_le_right (μ.real {a}) (μ.real {b})]
      · have hle2 : μ.real {x} + μ.real {a} ≤ 1 := by
          have hsub : μ.real {x} + μ.real {a} ≤ ∑ y : F, μ.real {y} := by
            have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ μ.real {x})
              (Finset.subset_univ ({x, a} : Finset F)) (fun _ _ _ ↦ measureReal_nonneg)
            simpa [Finset.sum_pair hxa] using hle'
          linarith
        linarith [min_le_left (μ.real {a}) (μ.real {b})]
    have hmax : maxPointMass μ ≤ 1 - min (μ.real {a}) (μ.real {b}) :=
      (maxPointMass_le_iff μ).mpr hle
    have hmin_pos : 0 < min (μ.real {a}) (μ.real {b}) := lt_min ha_pos hb_pos
    linarith

end UniformBridges

/-! ### 3. Finite-Space Fiber Conditioning -/

section FiberConditioning

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Law of total probability across finite fibers for independent random variables `X` and `Y`. -/
theorem IndepFun.measureReal_mem_and_mem_eq_sum [Fintype α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    (S : Set α) [DecidablePred (· ∈ S)] (E : α → Set β) (hE : ∀ x, MeasurableSet (E x)) :
    P.real {ω | X ω ∈ S ∧ Y ω ∈ E (X ω)} =
      ∑ x ∈ Finset.univ.filter (· ∈ S), P.real {ω | X ω = x} * P.real {ω | Y ω ∈ E x} := by
  let F : Finset α := Finset.univ.filter (· ∈ S)
  let A : α → Set Ω := fun x ↦ {ω | X ω = x} ∩ {ω | Y ω ∈ E x}
  have hunion : {ω | X ω ∈ S ∧ Y ω ∈ E (X ω)} = ⋃ x ∈ F, A x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, F, A, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hS, hY⟩ ↦ ⟨X ω, hS, rfl, hY⟩, fun ⟨_, hxS, rfl, hYx⟩ ↦ ⟨hxS, hYx⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑F : Set α) A := fun x₁ _ x₂ _ hne ↦
    Set.disjoint_left.mpr fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
  have hmeas : ∀ x ∈ F, MeasurableSet (A x) := fun x _ ↦
    (hX (measurableSet_singleton x)).inter (hY (hE x))
  rw [hunion, measureReal_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinter : A x = X ⁻¹' {x} ∩ Y ⁻¹' E x := rfl
  rw [hinter, Measure.real, hXY.measure_inter_preimage_eq_mul {x} (E x)
    (measurableSet_singleton x) (hE x), ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
  rfl

private lemma measureReal_mem_eq_sum_fibers [Fintype α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → α} (hX : Measurable X)
    (S : Set α) [DecidablePred (· ∈ S)] :
    P.real {ω | X ω ∈ S} = ∑ x ∈ Finset.univ.filter (· ∈ S), P.real {ω | X ω = x} := by
  have hunion : {ω | X ω ∈ S} = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({ω | X ω = x} : Set Ω) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hS ↦ ⟨X ω, hS, rfl⟩, fun ⟨_, hxS, rfl⟩ ↦ hxS⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∈ S)) : Set α)
      (fun x ↦ {ω | X ω = x}) := fun x₁ _ x₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hunion, measureReal_biUnion_finset hdisj fun x _ ↦ hX (measurableSet_singleton x)]

/-- Fiberwise conditional lower bound: if `q ≤ P.real {ω | Y ω ∈ E x}` for every `x ∈ S`, then
`q * P.real {ω | X ω ∈ S} ≤ P.real {ω | X ω ∈ S ∧ Y ω ∈ E (X ω)}`. -/
theorem IndepFun.mul_le_measureReal_mem_and_mem [Finite α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    (S : Set α) (E : α → Set β) (hE : ∀ x, MeasurableSet (E x))
    {q : ℝ} (hq : ∀ x ∈ S, q ≤ P.real {ω | Y ω ∈ E x}) :
    q * P.real {ω | X ω ∈ S} ≤ P.real {ω | X ω ∈ S ∧ Y ω ∈ E (X ω)} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [IndepFun.measureReal_mem_and_mem_eq_sum hXY hX hY S E hE,
    measureReal_mem_eq_sum_fibers P hX S, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_left (hq x hxS) measureReal_nonneg

/-- Fiberwise conditional upper bound: if `P.real {ω | Y ω ∈ E x} ≤ q` for every `x ∈ S`, then
`P.real {ω | X ω ∈ S ∧ Y ω ∈ E (X ω)} ≤ q * P.real {ω | X ω ∈ S}`. -/
theorem IndepFun.measureReal_mem_and_mem_le_mul [Finite α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    (S : Set α) (E : α → Set β) (hE : ∀ x, MeasurableSet (E x))
    {q : ℝ} (hq : ∀ x ∈ S, P.real {ω | Y ω ∈ E x} ≤ q) :
    P.real {ω | X ω ∈ S ∧ Y ω ∈ E (X ω)} ≤ q * P.real {ω | X ω ∈ S} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [IndepFun.measureReal_mem_and_mem_eq_sum hXY hX hY S E hE,
    measureReal_mem_eq_sum_fibers P hX S, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_left (hq x hxS) measureReal_nonneg

/-- Exact conditional probability under `X ← x` for independent measurable random variables `X`
and `Y` on a finite measure space, whenever `P (X ⁻¹' {x}) ≠ 0`. -/
theorem IndepFun.cond_measureReal_mem_eq [MeasurableSingletonClass α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : Measurable X)
    (x : α) (E : α → Set β) (hE : MeasurableSet (E x)) (hc : P (X ⁻¹' {x}) ≠ 0) :
    (P[| X ← x]).real {ω | Y ω ∈ E (X ω)} = P.real {ω | Y ω ∈ E x} := by
  have hx_meas : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hinter : X ⁻¹' {x} ∩ {ω | Y ω ∈ E (X ω)} = X ⁻¹' {x} ∩ Y ⁻¹' E x := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hX, hY⟩ ↦ ⟨hX, hX ▸ hY⟩, fun ⟨hX, hY⟩ ↦ ⟨hX, hX ▸ hY⟩⟩
  rw [Measure.real_def, cond_apply hx_meas P, hinter,
    hXY.measure_inter_preimage_eq_mul {x} (E x) (measurableSet_singleton x) hE,
    ← mul_assoc, ENNReal.inv_mul_cancel hc (measure_ne_top P _), one_mul]
  rfl

/-- Exponential-weight inductive integration step: if `X : Ω → α` and `Y : Ω → β` are independent
over a finite target `α` with `1 ≤ u` and `P {ω | isBad x (Y ω) = true} ≤ ρ` for every `x : α`,
then weighting a nonnegative function `G (X ω)` by `u` when `isBad (X ω) (Y ω)` holds multiplies
its expectation by at most `1 + ρ * (u - 1)`. -/
theorem IndepFun.integral_mul_ite_bool_le [Finite α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    (G : α → ℝ) (hG : ∀ x, 0 ≤ G x)
    (isBad : α → β → Bool) (hBad : ∀ x, MeasurableSet {y | isBad x y = true})
    {u ρ : ℝ} (hu : 1 ≤ u) (hρ : ∀ x, P.real {ω | isBad x (Y ω) = true} ≤ ρ) :
    ∫ ω, G (X ω) * (if isBad (X ω) (Y ω) then u else 1) ∂P ≤
      (1 + ρ * (u - 1)) * ∫ ω, G (X ω) ∂P := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S : α → Set Ω := fun x ↦ X ⁻¹' {x}
  let B : α → Set Ω := fun x ↦ {ω | isBad x (Y ω) = true}
  have hS_meas : ∀ x : α, MeasurableSet (S x) := fun x ↦ hX (measurableSet_singleton x)
  have hB_meas : ∀ x : α, MeasurableSet (B x) := fun x ↦ hY (hBad x)
  have hG_decomp : ∀ ω, G (X ω) =
      ∑ x : α, (S x).indicator (fun _ ↦ G x) ω := fun ω ↦ by
    have hsum : (∑ x : α, (S x).indicator (fun _ ↦ G x) ω) =
        (S (X ω)).indicator (fun _ ↦ G (X ω)) ω :=
      Finset.sum_eq_single (X ω)
        (fun x _ hx ↦ Set.indicator_of_notMem (fun hxS ↦ hx (id (hxS : X ω = x)).symm) _)
        (fun h ↦ (h (Finset.mem_univ _)).elim)
    rw [hsum, Set.indicator_of_mem (rfl : ω ∈ S (X ω))]
  let f : α → Ω → ℝ := fun x ↦
    (S x).indicator (fun _ ↦ G x) + (S x ∩ B x).indicator (fun _ ↦ G x * (u - 1))
  have hW_decomp : ∀ ω, G (X ω) * (if isBad (X ω) (Y ω) then u else 1) =
      ∑ x : α, f x ω := fun ω ↦ by
    have hsum : (∑ x : α, f x ω) = f (X ω) ω := by
      refine Finset.sum_eq_single (X ω) ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
      intro x _ hx
      have hx1 : ω ∉ S x := fun hxS ↦ hx (id (hxS : X ω = x)).symm
      have hx2 : ω ∉ S x ∩ B x := fun hxSB ↦ hx1 hxSB.1
      simp only [f, Pi.add_apply, Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2,
        add_zero]
    have hmemS : ω ∈ S (X ω) := rfl
    rw [hsum]
    simp only [f, Pi.add_apply, Set.indicator_of_mem hmemS]
    by_cases hbad : isBad (X ω) (Y ω) = true
    · have hmem : ω ∈ S (X ω) ∩ B (X ω) := ⟨hmemS, hbad⟩
      rw [Set.indicator_of_mem hmem]
      simp [hbad]; ring
    · have hnmem : ω ∉ S (X ω) ∩ B (X ω) := fun h ↦ hbad h.2
      rw [Set.indicator_of_notMem hnmem]
      simp [hbad]
  have hIntG : ∀ x : α, Integrable ((S x).indicator (fun _ ↦ G x)) P := fun x ↦
    (integrable_const (G x)).indicator (hS_meas x)
  have hIntB : ∀ x : α, Integrable ((S x ∩ B x).indicator (fun _ ↦ G x * (u - 1))) P := fun x ↦
    (integrable_const (G x * (u - 1))).indicator ((hS_meas x).inter (hB_meas x))
  have hIntG_val : ∫ ω, G (X ω) ∂P = ∑ x : α, G x * P.real (S x) := by
    simp_rw [hG_decomp]
    rw [integral_finsetSum _ fun x _ ↦ hIntG x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_indicator_const _ (hS_meas x), smul_eq_mul, mul_comm]
  have hIntW_val : ∫ ω, G (X ω) * (if isBad (X ω) (Y ω) then u else 1) ∂P =
      ∑ x : α, (G x * P.real (S x) + G x * (u - 1) * P.real (S x ∩ B x)) := by
    simp_rw [hW_decomp]
    rw [integral_finsetSum _ fun x _ ↦ (hIntG x).add (hIntB x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.add_apply]
    rw [integral_add (hIntG x) (hIntB x), integral_indicator_const _ (hS_meas x),
      integral_indicator_const _ ((hS_meas x).inter (hB_meas x)), smul_eq_mul, smul_eq_mul,
      mul_comm (P.real (S x)), mul_comm (P.real (S x ∩ B x))]
  rw [hIntW_val, hIntG_val, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hSB_meas : P.real (S x ∩ B x) = P.real (S x) * P.real (B x) := by
    have hpre : S x ∩ B x = X ⁻¹' {x} ∩ Y ⁻¹' {y | isBad x y = true} := rfl
    rw [hpre, Measure.real_def, hXY.measure_inter_preimage_eq_mul {x} {y | isBad x y = true}
      (measurableSet_singleton x) (hBad x), ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def]
    rfl
  have hGu : 0 ≤ G x * (u - 1) := mul_nonneg (hG x) (sub_nonneg.mpr hu)
  have hB_le : P.real (B x) ≤ ρ := hρ x
  rw [hSB_meas]
  nlinarith [mul_nonneg (hG x) (measureReal_nonneg (μ := P) (s := S x)),
    mul_le_mul_of_nonneg_left hB_le (mul_nonneg hGu (measureReal_nonneg (μ := P) (s := S x)))]

end FiberConditioning

/-! ### 4. Linear-Map Anticoncentration over Fields -/

section RankAnticoncentration

variable {Ω m n F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- General `iIndepFun` point-mass anticoncentration for `Fin k → F` against an independent
measurable random variable `X`. -/
lemma iIndepFun_measureReal_eq_fun_le_pow [Finite F]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Type*} [MeasurableSpace α]
    {X : Ω → α} (hX : Measurable X) {k : ℕ} {y : Ω → Fin k → F}
    (hy_meas : ∀ i, Measurable (fun ω ↦ y ω i))
    (hy_ind : iIndepFun (fun i ω ↦ y ω i) P)
    (hXy : IndepFun X y P) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ i (b : F), P.real {ω | y ω i = b} ≤ q)
    (f : α → Fin k → F) (hf : Measurable f) :
    P.real {ω | y ω = f (X ω)} ≤ q ^ k := by
  have : Countable F := Finite.to_countable
  have : MeasurableEq F := inferInstance
  induction k with
  | zero =>
    rw [pow_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  | succ k ih =>
    let y₀ : Ω → Fin k → F := fun ω i ↦ y ω i.castSucc
    let y₁ : Ω → F := fun ω ↦ y ω (Fin.last k)
    let X' : Ω → α × (Fin k → F) := fun ω ↦ (X ω, y₀ ω)
    have hy₀_meas_coord : ∀ i : Fin k, Measurable (fun ω ↦ y₀ ω i) := fun i ↦
      hy_meas i.castSucc
    have hy₀_ind : iIndepFun (fun i ω ↦ y₀ ω i) P :=
      hy_ind.precomp (Fin.castSucc_injective k)
    have hy₀_meas : Measurable y₀ := measurable_pi_iff.mpr hy₀_meas_coord
    have hy₁_meas : Measurable y₁ := hy_meas (Fin.last k)
    have hX'_meas : Measurable X' := hX.prodMk hy₀_meas
    have hy_meas_pi : Measurable y := measurable_pi_iff.mpr hy_meas
    have hy₀_indep_y₁ : IndepFun y₀ y₁ P := by
      have hind := hy_ind.indepFun_finset (Finset.univ.image Fin.castSucc)
        {Fin.last k} (Finset.disjoint_singleton_right.mpr (by simp)) hy_meas
      let e₁ : (↥(Finset.univ.image Fin.castSucc : Finset (Fin (k + 1))) → F) → (Fin k → F) :=
        fun u i ↦ u ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      let e₂ : (↥({Fin.last k} : Finset (Fin (k + 1))) → F) → F :=
        fun u ↦ u ⟨Fin.last k, Finset.mem_singleton_self _⟩
      have he₁ : Measurable e₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have he₂ : Measurable e₂ := measurable_pi_apply _
      exact hind.comp he₁ he₂
    have hX_indep_y₀ : IndepFun X y₀ P := by
      have hψ : Measurable (fun v : Fin (k + 1) → F ↦ fun i : Fin k ↦ v i.castSucc) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
      exact hXy.comp measurable_id hψ
    have hXy₀_indep_y₁ : IndepFun X' y₁ P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hX'_meas.aemeasurable hy₁_meas.aemeasurable]
      refine (Measure.prod_eq fun S T hS hT ↦ ?_).symm
      rw [Measure.map_apply (hX'_meas.prodMk hy₁_meas) (hS.prod hT),
        Measure.map_apply hX'_meas hS, Measure.map_apply hy₁_meas hT]
      let A : Set (α × (Fin (k + 1) → F)) :=
        (Prod.map id (fun v (i : Fin k) ↦ v i.castSucc)) ⁻¹' S
      let B : Set (Fin (k + 1) → F) := (fun v ↦ v (Fin.last k)) ⁻¹' T
      have hA_meas : MeasurableSet A :=
        hS.preimage (measurable_id.prodMap (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _))
      have hB_meas : MeasurableSet B := hT.preimage (measurable_pi_apply (Fin.last k))
      have hpre : (fun ω ↦ (X' ω, y₁ ω)) ⁻¹' (S ×ˢ T) =
          (fun ω ↦ (X ω, y ω)) ⁻¹' (A ∩ (Set.univ ×ˢ B)) := by
        ext ω
        simp [A, B, X', y₀, y₁]
      have hXy_map : P.map (fun ω ↦ (X ω, y ω)) = (P.map X).prod (P.map y) :=
        hXy.map_prod_eq_prod_map_map hX.aemeasurable hy_meas_pi.aemeasurable
      have hAB_meas : MeasurableSet (A ∩ (Set.univ ×ˢ B)) :=
        hA_meas.inter (MeasurableSet.univ.prod hB_meas)
      rw [hpre, ← Measure.map_apply (hX.prodMk hy_meas_pi) hAB_meas, hXy_map,
        Measure.prod_apply hAB_meas]
      have hslice : ∀ a : α, (P.map y) (Prod.mk a ⁻¹' (A ∩ (Set.univ ×ˢ B))) =
          (P.map y₀) (Prod.mk a ⁻¹' S) * P (y₁ ⁻¹' T) := fun a ↦ by
        let Sa : Set (Fin k → F) := Prod.mk a ⁻¹' S
        have hSa_meas : MeasurableSet Sa := hS.preimage measurable_prodMk_left
        have hslice_eq : Prod.mk a ⁻¹' (A ∩ (Set.univ ×ˢ B)) =
            (fun v : Fin (k + 1) → F ↦ fun i : Fin k ↦ v i.castSucc) ⁻¹' Sa ∩ B := by
          ext v; simp [A, B, Sa]
        rw [hslice_eq, Measure.map_apply hy_meas_pi
          ((hSa_meas.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)).inter hB_meas)]
        have hpre_eq : y ⁻¹' ((fun v : Fin (k + 1) → F ↦ fun i : Fin k ↦ v i.castSucc) ⁻¹' Sa ∩ B) =
            y₀ ⁻¹' Sa ∩ y₁ ⁻¹' T := rfl
        rw [hpre_eq, hy₀_indep_y₁.measure_inter_preimage_eq_mul Sa T hSa_meas hT,
          Measure.map_apply hy₀_meas hSa_meas]
      simp_rw [hslice]
      rw [lintegral_mul_const (P (y₁ ⁻¹' T)) (measurable_measure_prodMk_left hS),
        ← Measure.prod_apply hS, ← hX_indep_y₀.map_prod_eq_prod_map_map hX.aemeasurable
        hy₀_meas.aemeasurable, Measure.map_apply hX'_meas hS]
    let E : Set (α × (Fin k → F)) := {p | p.2 = fun i ↦ f p.1 i.castSucc}
    have hsub : {ω | y ω = f (X ω)} =
        {ω | X' ω ∈ E ∧
          y₁ ω = (fun p : α × (Fin k → F) ↦ f p.1 (Fin.last k)) (X' ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_succ', E, X', y₀, y₁]
    have hE : MeasurableSet E :=
      measurableSet_eq_fun measurable_snd
        ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Fin.castSucc i)).comp hf).comp
          measurable_fst)
    have hf₁ : Measurable (fun p : α × (Fin k → F) ↦ f p.1 (Fin.last k)) :=
      ((measurable_pi_apply (Fin.last k)).comp hf).comp measurable_fst
    have hbound1 := hXy₀_indep_y₁.measureReal_mem_and_eq_le hX'_meas hy₁_meas hE hf₁
      hq0 (hq (Fin.last k))
    have hbound2 := ih hy₀_meas_coord hy₀_ind hX_indep_y₀ (fun i b ↦ hq i.castSucc b)
      (fun a i ↦ f a i.castSucc)
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Fin.castSucc i)).comp hf)
    have hE_eq : {ω | X' ω ∈ E} = {ω | y₀ ω = fun i ↦ f (X ω) i.castSucc} := by
      ext ω
      simp only [Set.mem_ofPred_eq, E, X', funext_iff, eq_comm]
    rw [hsub]
    rw [hE_eq] at hbound1
    rw [pow_succ']
    exact hbound1.trans (mul_le_mul_of_nonneg_left hbound2 hq0)

/-- If `y : Ω → Fin k → F` is i.i.d. with law `μ`, then for any measurable map `X : Ω → α`
independent of `y` on a probability space and measurable `f : α → Fin k → F`,
`P.real {ω | y ω = f (X ω)} ≤ (maxPointMass μ) ^ k`. -/
lemma IsIIDVecOver.measureReal_eq_fun_le_maxPointMass_pow [Finite F]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Type*} [MeasurableSpace α]
    {X : Ω → α} (hX : Measurable X) {k : ℕ} {y : Ω → Fin k → F} {μ : Measure F}
    (hy : IsIIDVecOver P y μ) (hXy : IndepFun X y P) (f : α → Fin k → F) (hf : Measurable f) :
    P.real {ω | y ω = f (X ω)} ≤ maxPointMass μ ^ k :=
  iIndepFun_measureReal_eq_fun_le_pow hX hy.measurable_coord hy.indep_coords hXy
    (maxPointMass_nonneg μ) (fun i b ↦ by
      rw [← hy.maxPointMassRV_coord i]
      exact measureReal_eq_le_maxPointMassRV P (hy.aemeasurable_coord i) b)
    f hf

/-- For a matrix `M : Matrix m n F` over a field `F`, any i.i.d. vector `x : Ω → n → F` with
entry distribution `μ`, and any target `z : m → F`,
`P.real {ω | M.mulVec (x ω) = z} ≤ (maxPointMass μ) ^ M.rank`. -/
theorem IsIIDVecOver.measureReal_mulVec_eq_le_maxPointMass_pow [Field F] [Finite m] [Fintype n]
    [Finite F] {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → n → F} {μ : Measure F}
    (hx : IsIIDVecOver P x μ) (M : Matrix m n F) (z : m → F) :
    P.real {ω | M.mulVec (x ω) = z} ≤ maxPointMass μ ^ M.rank := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Countable F := Finite.to_countable
  have : MeasurableEq F := inferInstance
  have : DiscreteMeasurableSpace F := MeasurableSingletonClass.toDiscreteMeasurableSpace
  obtain ⟨r, c, hdet⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := M) (p := M.rank)).mp le_rfl
  let A : Matrix (Fin M.rank) (Fin M.rank) F := M.submatrix r c
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  let S : Set n := Set.range c
  let T : Set n := Sᶜ
  have hST : Disjoint T S := disjoint_compl_left
  let xT : Ω → T → F := fun ω j ↦ x ω j.1
  let y : Ω → Fin M.rank → F := fun ω k ↦ x ω (c k)
  have hy_iid : IsIIDVecOver P y μ := hx.comp c.injective
  have hxT_meas : Measurable xT := measurable_pi_iff.mpr fun j ↦ hx.measurable_coord j.1
  have hy_indep : IndepFun xT y P := by
    have hind := hx.indep_coords.indepFun_finset (Finset.univ.filter (· ∈ T))
      (Finset.univ.filter (· ∈ S))
      (Finset.disjoint_filter.mpr fun _ _ hT hS ↦ hST.notMem_of_mem_left hT hS)
      hx.measurable_coord
    let g_T : (↥(Finset.univ.filter (· ∈ T) : Finset n) → F) → (T → F) :=
      fun u j ↦ u ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
    let g_S : (↥(Finset.univ.filter (· ∈ S) : Finset n) → F) → (Fin M.rank → F) :=
      fun u k ↦ u ⟨c k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_range_self k⟩⟩
    have hg_T : Measurable g_T := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    have hg_S : Measurable g_S := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
    exact hind.comp hg_T hg_S
  let f : (T → F) → Fin M.rank → F :=
    fun xT_val ↦ A⁻¹.mulVec fun i ↦ z (r i) - ∑ j : T, M (r i) j.1 * xT_val j
  have hf_meas : Measurable f := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp only [f, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine measurable_const.mul (measurable_const.sub ?_)
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hsub : {ω | M.mulVec (x ω) = z} ⊆ {ω | y ω = f (xT ω)} := by
    intro ω hω
    have heq_row : ∀ i : Fin M.rank, (M.mulVec (x ω)) (r i) = z (r i) :=
      fun i ↦ congrFun hω (r i)
    have hAu : A.mulVec (y ω) = fun i ↦ z (r i) - ∑ j : T, M (r i) j.1 * xT ω j := by
      ext i
      have hrow_split : (M.mulVec (x ω)) (r i) =
          (∑ j ∈ Finset.univ.image c, M (r i) j * x ω j) +
            ∑ j : T, M (r i) j.1 * xT ω j := by
        rw [Matrix.mulVec, dotProduct,
          ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n) (· ∈ S)]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp [S]
        · refine Finset.sum_bij (fun (j : n) hj ↦ (⟨j, by simpa [T] using hj⟩ : T))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
      have hS_eq : ∑ j ∈ Finset.univ.image c, M (r i) j * x ω j = (A.mulVec (y ω)) i := by
        rw [Finset.sum_image (fun k₁ _ k₂ _ hk ↦ c.injective hk)]
        rfl
      have hi := heq_row i
      rw [hrow_split, hS_eq] at hi
      exact eq_sub_of_add_eq hi
    change y ω = A⁻¹.mulVec (fun i ↦ z (r i) - ∑ j : T, M (r i) j.1 * xT ω j)
    rw [← hAu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
  exact (measureReal_mono hsub).trans
    (hy_iid.measureReal_eq_fun_le_maxPointMass_pow hxT_meas hy_indep f hf_meas)

end RankAnticoncentration

/-! ### 5. Additive Almost-Uniformity over Prime Fields -/

section AdditiveUniformity

private lemma addChar_map_sum {α ι M : Type*} [AddCommMonoid α] [CommMonoid M]
    (ψ : AddChar α M) (s : Finset ι) (f : ι → α) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ψ.map_add_eq_mul, ih, Finset.prod_insert ha]

private lemma addChar_zmod_ne_of_ne {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ}
    (hψ : ψ ≠ 1) {c a b : ZMod p} (hc : c ≠ 0) (hab : a ≠ b) :
    ψ (c * a) ≠ ψ (c * b) := by
  intro heq
  let d : ZMod p := c * (a - b)
  have hd : d ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hab)
  have hψd : ψ d = 1 := by
    have hmul : ψ (c * (a - b)) * ψ (c * b) = ψ (c * a) := by
      rw [← ψ.map_add_eq_mul, ← mul_add, sub_add_cancel]
    rw [heq] at hmul
    have hinv : ψ (c * b) ≠ 0 := by
      intro h0
      have hn := ψ.norm_apply (c * b)
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    exact mul_right_cancel₀ hinv (hmul.trans (one_mul _).symm)
  have hd1 : ((d⁻¹).val : ℕ) • d = 1 := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hd]
  have hψ1 : ψ 1 = 1 := by
    rw [← hd1, AddChar.map_nsmul_eq_pow, hψd, one_pow]
  apply hψ
  ext x
  rw [← (ZMod.natCast_zmod_val x), ← nsmul_one, AddChar.map_nsmul_eq_pow, hψ1, one_pow,
    one_apply]

private lemma norm_charSum_lt_one {p : ℕ} [Fact p.Prime] (μ : Measure (ZMod p))
    [IsProbabilityMeasure μ] (hμ : maxPointMass μ < 1)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ ≠ 1) {c : ZMod p} (hc : c ≠ 0) :
    ‖∑ y : ZMod p, (μ.real {y} : ℂ) * ψ (c * y)‖ < 1 := by
  let z : ℂ := ∑ y : ZMod p, (μ.real {y} : ℂ) * ψ (c * y)
  have hsum_μ : ∑ y : ZMod p, μ.real {y} = 1 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod p)) : Set (ZMod p))
        (fun y : ZMod p ↦ ({y} : Set (ZMod p))) := fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
    have hunion : (⋃ y ∈ (Finset.univ : Finset (ZMod p)), ({y} : Set (ZMod p))) = Set.univ := by
      ext; simp
    rw [← measureReal_biUnion_finset hdisj (fun y _ ↦ measurableSet_singleton y), hunion,
      probReal_univ]
  have hsq : ‖z‖ ^ 2 = 1 - (1 / 2 : ℝ) *
      ∑ y : ZMod p, ∑ w : ZMod p, μ.real {y} * μ.real {w} * ‖ψ (c * y) - ψ (c * w)‖ ^ 2 := by
    have hzc : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hz_exp : (z * star z).re = ∑ y : ZMod p, ∑ w : ZMod p,
        μ.real {y} * μ.real {w} * (ψ (c * y) * star (ψ (c * w))).re := by
      have hzstar : star z = ∑ w : ZMod p, (μ.real {w} : ℂ) * star (ψ (c * w)) := by
        simp [z, Complex.conj_ofReal]
      rw [show z * star z = ∑ y : ZMod p, ((μ.real {y} : ℂ) * ψ (c * y)) * star z from
        Finset.sum_mul _ _ _, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hzstar, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hmul : ((μ.real {y} : ℂ) * ψ (c * y)) * ((μ.real {w} : ℂ) * star (ψ (c * w))) =
          ((μ.real {y} * μ.real {w} : ℝ) : ℂ) * (ψ (c * y) * star (ψ (c * w))) := by
        push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]
    have hre : ‖z‖ ^ 2 = (z * star z).re := by
      rw [← hzc, Complex.ofReal_re]
    have hdiff : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
        (u * star v).re = 1 - (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := fun u v hu hv ↦ by
      have hnorm : ((‖u - v‖ ^ 2 : ℝ) : ℂ) = (u - v) * star (u - v) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hu1 : (u * star u).re = 1 := by
        have h : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * star u := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hre' := congrArg Complex.re h
        simpa [hu] using hre'.symm
      have hv1 : (v * star v).re = 1 := by
        have h : ((‖v‖ ^ 2 : ℝ) : ℂ) = v * star v := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hre' := congrArg Complex.re h
        simpa [hv] using hre'.symm
      have huv : (v * star u).re = (u * star v).re := by
        simp [mul_comm]
      have hexp := congrArg Complex.re hnorm
      simp only [Complex.ofReal_re, star_sub, sub_mul, mul_sub, Complex.sub_re] at hexp
      linarith
    rw [hre, hz_exp]
    have hpt : ∀ y w : ZMod p,
        μ.real {y} * μ.real {w} * (ψ (c * y) * star (ψ (c * w))).re =
          μ.real {y} * μ.real {w} -
            (1 / 2 : ℝ) * (μ.real {y} * μ.real {w} * ‖ψ (c * y) - ψ (c * w)‖ ^ 2) :=
      fun y w ↦ by
        rw [hdiff _ _ (ψ.norm_apply _) (ψ.norm_apply _)]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_μ, mul_one]
  obtain ⟨a, b, hab, ha, hb⟩ := (maxPointMass_lt_one_iff_exists_ne_pos μ).mp hμ
  have ha_pos : 0 < μ.real {a} := ENNReal.toReal_pos ha.ne' (measure_ne_top μ _)
  have hb_pos : 0 < μ.real {b} := ENNReal.toReal_pos hb.ne' (measure_ne_top μ _)
  have hne : ψ (c * a) ≠ ψ (c * b) := addChar_zmod_ne_of_ne hψ hc hab
  have hterm_pos : 0 < μ.real {a} * μ.real {b} * ‖ψ (c * a) - ψ (c * b)‖ ^ 2 := by
    have hnorm_pos : 0 < ‖ψ (c * a) - ψ (c * b)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hdouble_pos : 0 < ∑ y : ZMod p, ∑ w : ZMod p,
      μ.real {y} * μ.real {w} * ‖ψ (c * y) - ψ (c * w)‖ ^ 2 := by
    have hle_inner : μ.real {a} * μ.real {b} * ‖ψ (c * a) - ψ (c * b)‖ ^ 2 ≤
        ∑ w : ZMod p, μ.real {a} * μ.real {w} * ‖ψ (c * a) - ψ (c * w)‖ ^ 2 :=
      Finset.single_le_sum (f := fun w ↦ μ.real {a} * μ.real {w} * ‖ψ (c * a) - ψ (c * w)‖ ^ 2)
        (fun w _ ↦ by positivity) (Finset.mem_univ b)
    have hle_outer :
        (∑ w : ZMod p, μ.real {a} * μ.real {w} * ‖ψ (c * a) - ψ (c * w)‖ ^ 2) ≤
          ∑ y : ZMod p, ∑ w : ZMod p, μ.real {y} * μ.real {w} * ‖ψ (c * y) - ψ (c * w)‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun y ↦ ∑ w : ZMod p, μ.real {y} * μ.real {w} * ‖ψ (c * y) - ψ (c * w)‖ ^ 2)
        (fun y _ ↦ Finset.sum_nonneg fun w _ ↦ by positivity) (Finset.mem_univ a)
    exact hterm_pos.trans_le (hle_inner.trans hle_outer)
  have hsq_lt : ‖z‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg z, hsq_lt]

/-- For a prime `p`, a probability measure `μ` on `ZMod p` with `maxPointMass μ < 1`, and `ε > 0`,
there exists `Q ≥ 1` such that for any finite i.i.d. vector `x : Ω → ι → ZMod p` with entry law
`μ` and any weight vector `h : ι → ZMod p` with at least `Q` nonzero entries, the dot product
`dotProduct h (x ω)` is `ε`-almost uniform on `ZMod p`. -/
theorem exists_Q_isIIDVecOver_abs_measureReal_dotProduct_sub_inv_le
    {p : ℕ} [Fact p.Prime] (μ : Measure (ZMod p)) [IsProbabilityMeasure μ]
    (hμ : maxPointMass μ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
        {x : Ω → ι → ZMod p} (_hx : IsIIDVecOver P x μ) (h : ι → ZMod p),
        Q ≤ (Finset.univ.filter fun i ↦ h i ≠ 0).card →
          ∀ z : ZMod p, |P.real {ω | dotProduct h (x ω) = z} - (p : ℝ)⁻¹| ≤ ε := by
  let φ : AddChar (ZMod p) ℂ → ZMod p → ℂ :=
    fun ψ c ↦ ∑ y : ZMod p, (μ.real {y} : ℂ) * ψ (c * y)
  have hφ_le_one : ∀ ψ c, ‖φ ψ c‖ ≤ 1 := fun ψ c ↦ by
    have hsum_μ : ∑ y : ZMod p, μ.real {y} = 1 := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod p)) : Set (ZMod p))
          (fun y : ZMod p ↦ ({y} : Set (ZMod p))) := fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
      have hunion : (⋃ y ∈ (Finset.univ : Finset (ZMod p)), ({y} : Set (ZMod p))) = Set.univ := by
        ext; simp
      rw [← measureReal_biUnion_finset hdisj (fun y _ ↦ measurableSet_singleton y), hunion,
        probReal_univ]
    calc
      ‖φ ψ c‖ ≤ ∑ y : ZMod p, ‖(μ.real {y} : ℂ) * ψ (c * y)‖ := norm_sum_le _ _
      _ = ∑ y : ZMod p, μ.real {y} := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
          ψ.norm_apply, mul_one]
      _ = 1 := hsum_μ
  let S : Finset (AddChar (ZMod p) ℂ × ZMod p) :=
    Finset.univ.filter fun vc ↦ vc.1 ≠ 1 ∧ vc.2 ≠ 0
  have hS : S.Nonempty := by
    have hp1 : (1 : ZMod p) ≠ 0 := one_ne_zero
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hp1
    have hψ1 : ψ ≠ 1 := fun h ↦ hψ (by simp [h])
    exact ⟨(ψ, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ1, hp1⟩⟩
  let θ : ℝ := S.sup' hS fun vc ↦ ‖φ vc.1 vc.2‖
  have hθ_nonneg : 0 ≤ θ := by
    obtain ⟨vc, hvc⟩ := hS
    exact (norm_nonneg (φ vc.1 vc.2)).trans (Finset.le_sup' (fun vc ↦ ‖φ vc.1 vc.2‖) hvc)
  have hθ_lt : θ < 1 := by
    refine (Finset.sup'_lt_iff hS).mpr fun vc hvc ↦ ?_
    have hvc' := (Finset.mem_filter.mp hvc).2
    exact norm_charSum_lt_one μ hμ hvc'.1 hvc'.2
  obtain ⟨Q₀, hQ₀⟩ := exists_pow_lt_of_lt_one hε hθ_lt
  refine ⟨max Q₀ 1, le_max_right _ _, ?_⟩
  intro Ω ι _ _ P _ x hx h hQ z
  classical
  let Z : Ω → ZMod p := fun ω ↦ dotProduct h (x ω)
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (hx.measurable_coord i)
  have hpt : ∀ ω : Ω,
      ({ω' : Ω | Z ω' = z}.indicator (fun _ ↦ (p : ℂ)) ω) =
        ∑ ψ : AddChar (ZMod p) ℂ, ψ (-z) * ψ (Z ω) := fun ω ↦ by
    have hsum := AddChar.sum_apply_eq_ite (Z ω - z)
    rw [ZMod.card p] at hsum
    have hsub : ∀ ψ : AddChar (ZMod p) ℂ, ψ (Z ω - z) = ψ (-z) * ψ (Z ω) := fun ψ ↦ by
      rw [sub_eq_add_neg, ψ.map_add_eq_mul, mul_comm]
    simp_rw [hsub] at hsum
    rw [hsum, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, sub_eq_zero]
  have hint_lhs : ∫ ω, ({ω' : Ω | Z ω' = z}.indicator (fun _ ↦ (p : ℂ)) ω) ∂P =
      ((P.real {ω | Z ω = z} : ℝ) : ℂ) * (p : ℂ) := by
    rw [show {ω' : Ω | Z ω' = z} = Z ⁻¹' {z} from rfl,
      integral_indicator_const (p : ℂ) (hZ_meas (measurableSet_singleton z)),
      Measure.real, Complex.real_smul]
  have hint_psi : ∀ ψ : AddChar (ZMod p) ℂ, Integrable (fun ω ↦ ψ (-z) * ψ (Z ω)) P := fun ψ ↦
    Integrable.of_bound
      ((measurable_const.mul ((measurable_of_countable _).comp hZ_meas)).aestronglyMeasurable) 1
      (ae_of_all P fun ω ↦ by rw [norm_mul, ψ.norm_apply, ψ.norm_apply, mul_one])
  have hint_rhs : ∫ ω, (∑ ψ : AddChar (ZMod p) ℂ, ψ (-z) * ψ (Z ω)) ∂P =
      ∑ ψ : AddChar (ZMod p) ℂ, ψ (-z) * ∫ ω, ψ (Z ω) ∂P := by
    rw [integral_finsetSum _ fun ψ _ ↦ hint_psi ψ]
    refine Finset.sum_congr rfl fun ψ _ ↦ integral_const_mul _ _
  have hmain_eq : ((P.real {ω | Z ω = z} : ℝ) : ℂ) * (p : ℂ) - 1 =
      ∑ ψ ∈ Finset.univ.erase (1 : AddChar (ZMod p) ℂ), ψ (-z) * ∫ ω, ψ (Z ω) ∂P := by
    have h1 : (1 : AddChar (ZMod p) ℂ) (-z) * ∫ ω, (1 : AddChar (ZMod p) ℂ) (Z ω) ∂P = 1 := by
      simp
    have heq : ((P.real {ω | Z ω = z} : ℝ) : ℂ) * (p : ℂ) =
        ∑ ψ : AddChar (ZMod p) ℂ, ψ (-z) * ∫ ω, ψ (Z ω) ∂P := by
      rw [← hint_lhs, ← hint_rhs]
      exact integral_congr_ae (ae_of_all P hpt)
    rw [heq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : AddChar (ZMod p) ℂ)), h1]
    ring
  have hprod_psi : ∀ ψ : AddChar (ZMod p) ℂ,
      ∫ ω, ψ (Z ω) ∂P = ∏ i : ι, φ ψ (h i) := fun ψ ↦ by
    have hZ_sum : ∀ ω, ψ (Z ω) = ∏ i : ι, ψ (h i * x ω i) := fun ω ↦ by
      change ψ (∑ i : ι, h i * x ω i) = _
      exact addChar_map_sum ψ Finset.univ (fun i ↦ h i * x ω i)
    simp_rw [hZ_sum]
    have hind_int := hx.indep_coords.integral_fun_prod_comp
      (f := fun i (y : ZMod p) ↦ ψ (h i * y))
      (fun i ↦ hx.aemeasurable_coord i)
      (fun i ↦ (measurable_of_countable _).aestronglyMeasurable)
    rw [hind_int]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmap := integral_map (hx.aemeasurable_coord i)
      (measurable_of_finite (fun y : ZMod p ↦ ψ (h i * y))).aestronglyMeasurable
    rw [← hmap, hx.map_coord i, integral_fintype (Integrable.of_finite)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Complex.real_smul]
  have hnorm_bound : ∀ ψ : AddChar (ZMod p) ℂ, ψ ≠ 1 →
      ‖∫ ω, ψ (Z ω) ∂P‖ ≤ θ ^ (Finset.univ.filter fun i ↦ h i ≠ 0).card := fun ψ hψ ↦ by
    rw [hprod_psi, norm_prod]
    let A := Finset.univ.filter fun i : ι ↦ h i ≠ 0
    have hle_prod : ∏ i : ι, ‖φ ψ (h i)‖ ≤ ∏ i ∈ A, ‖φ ψ (h i)‖ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ h i ≠ 0)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ h i ≠ 0), ‖φ ψ (h i)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hφ_le_one ψ (h i)
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) h1
    have hle_θ : ∏ i ∈ A, ‖φ ψ (h i)‖ ≤ θ ^ A.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_
      have hi0 : h i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hmem : (ψ, h i) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ, hi0⟩
      exact Finset.le_sup' (fun vc : AddChar (ZMod p) ℂ × ZMod p ↦ ‖φ vc.1 vc.2‖) hmem
    exact hle_prod.trans hle_θ
  have hθ_pow : θ ^ (Finset.univ.filter fun i ↦ h i ≠ 0).card ≤ θ ^ Q₀ :=
    pow_le_pow_of_le_one hθ_nonneg hθ_lt.le ((le_max_left Q₀ 1).trans hQ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hdiff_norm : (p : ℝ) * |P.real {ω | Z ω = z} - (p : ℝ)⁻¹| =
      ‖((P.real {ω | Z ω = z} : ℝ) : ℂ) * (p : ℂ) - 1‖ := by
    have heq : ((P.real {ω | Z ω = z} : ℝ) : ℂ) * (p : ℂ) - 1 =
        (((p : ℝ) * (P.real {ω | Z ω = z} - (p : ℝ)⁻¹) : ℝ) : ℂ) := by
      push_cast
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      field_simp [hp0]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp_pos]
  have hsum_bound : ‖∑ ψ ∈ Finset.univ.erase (1 : AddChar (ZMod p) ℂ), ψ (-z) * ∫ ω, ψ (Z ω) ∂P‖ ≤
      ((p : ℝ) - 1) * ε := by
    have hcard : (Finset.univ.erase (1 : AddChar (ZMod p) ℂ)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AddChar.card_eq,
        ZMod.card p]
    have hle : ‖∑ ψ ∈ Finset.univ.erase (1 : AddChar (ZMod p) ℂ), ψ (-z) * ∫ ω, ψ (Z ω) ∂P‖ ≤
        ∑ _ψ ∈ Finset.univ.erase (1 : AddChar (ZMod p) ℂ), ε := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ hψ ↦ ?_)
      have hψ1 : ψ ≠ 1 := (Finset.mem_erase.mp hψ).1
      rw [norm_mul, ψ.norm_apply, one_mul]
      exact (hnorm_bound ψ hψ1).trans (hθ_pow.trans hQ₀.le)
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    simpa [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hp1] using hle
  rw [hmain_eq] at hdiff_norm
  have hmul_le : (p : ℝ) * |P.real {ω | Z ω = z} - (p : ℝ)⁻¹| ≤ (p : ℝ) * ε := by
    linarith [hdiff_norm, hsum_bound, hε]
  exact le_of_mul_le_mul_left hmul_le hp_pos

end AdditiveUniformity

end PaperLib.ProbabilityTheory
