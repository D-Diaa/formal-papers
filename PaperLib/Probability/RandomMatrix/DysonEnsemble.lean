module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Group.Compact

import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Dyson Symmetry Indices, Matrix Ensembles, and Signed Unit-Circle Vandermonde

Foundational Dyson symmetry-class infrastructure for random matrix ensembles across the three
classical symmetry classes $\beta \in \{1, 2, 4\}$ (real orthogonal, complex unitary, and
unitary-symplectic), in Lean with standard Lean axioms:

1. **Dyson index algebra**: `ProbabilityTheory.DysonIndex` ($\beta \in \{1, 2, 4\}$),
   `.orthogonal`, `.unitary`, `.symplectic`, `.dual` ($4 / \beta$), `.gamma1`, `.gamma2`,
   `.gammaTilde`, `.realDimHerm`, and algebraic duality identities.
2. **Dyson Hermitian matrix spaces and Lebesgue volume**: `ProbabilityTheory.DysonHermMatrix`,
   `DysonHermMatrix.isHermitian`, `DysonHermMatrix.coordEquiv`, and
   `ProbabilityTheory.dysonHermVolume`.
3. **Compact Dyson unitary groups, Haar probability measure, and circular ensembles**:
   `ProbabilityTheory.DysonUnitaryGroup`, `ProbabilityTheory.dysonUnitaryHaarMeasure`, and
   `ProbabilityTheory.CircularEnsemble`.
4. **Signed unit-circle Vandermonde factorization**:
   `ProbabilityTheory.signedUnitCircleVandermonde`,
   `ProbabilityTheory.signedUnitCircleVandermonde_eq`, and
   `ProbabilityTheory.signedUnitCircleVandermonde_eq_of_mem_Icc`.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

/-! ### Section 1: Dyson Index and Algebraic Duality -/

/-- The classical Dyson index $\beta \in \{1, 2, 4\}$ indexing the orthogonal ($\beta = 1$),
unitary ($\beta = 2$), and unitary-symplectic ($\beta = 4$) symmetry classes. -/
abbrev DysonIndex : Type := {β : ℕ // β = 1 ∨ β = 2 ∨ β = 4}

namespace DysonIndex

/-- Orthogonal Dyson index $\beta = 1$. -/
@[expose] def orthogonal : DysonIndex := ⟨1, Or.inl rfl⟩

/-- Unitary Dyson index $\beta = 2$. -/
@[expose] def unitary : DysonIndex := ⟨2, Or.inr (Or.inl rfl)⟩

/-- Symplectic Dyson index $\beta = 4$. -/
@[expose] def symplectic : DysonIndex := ⟨4, Or.inr (Or.inr rfl)⟩

instance : Inhabited DysonIndex := ⟨unitary⟩

instance : DecidableEq DysonIndex :=
  inferInstanceAs (DecidableEq {β : ℕ // β = 1 ∨ β = 2 ∨ β = 4})

instance : Fintype DysonIndex :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i with | 0 => orthogonal | 1 => unitary | 2 => symplectic
      invFun := fun β ↦ match β.1 with | 1 => 0 | 2 => 1 | _ => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨β, hβ⟩ ↦ by rcases hβ with rfl | rfl | rfl <;> rfl }

@[simp] theorem orthogonal_val : (orthogonal : ℕ) = 1 := by rfl
@[simp] theorem unitary_val : (unitary : ℕ) = 2 := by rfl
@[simp] theorem symplectic_val : (symplectic : ℕ) = 4 := by rfl

/-- Exhaustive case split of a `DysonIndex` into `.orthogonal`, `.unitary`, or `.symplectic`. -/
theorem eq_cases (β : DysonIndex) : β = orthogonal ∨ β = unitary ∨ β = symplectic := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- Dual Dyson index $\tilde{\beta} = 4 / \beta$. -/
def dual (β : DysonIndex) : DysonIndex :=
  ⟨4 / β.1, by rcases β with ⟨β, rfl | rfl | rfl⟩ <;> decide⟩

theorem dual_def (β : DysonIndex) : (β.dual : ℕ) = 4 / (β : ℕ) := by rfl
@[simp] theorem dual_orthogonal : orthogonal.dual = symplectic := by rfl
@[simp] theorem dual_unitary : unitary.dual = unitary := by rfl
@[simp] theorem dual_symplectic : symplectic.dual = orthogonal := by rfl

/-- First block multiplicity $\gamma_1(\beta)$ ($2$ for $\beta = 1$, $1$ for
$\beta \in \{2, 4\}$). -/
@[expose] def gamma1 (β : DysonIndex) : ℕ := if β.1 = 1 then 2 else 1

theorem gamma1_def (β : DysonIndex) : β.gamma1 = if (β : ℕ) = 1 then 2 else 1 := by rfl
@[simp] theorem gamma1_orthogonal : orthogonal.gamma1 = 2 := by rfl
@[simp] theorem gamma1_unitary : unitary.gamma1 = 1 := by rfl
@[simp] theorem gamma1_symplectic : symplectic.gamma1 = 1 := by rfl

/-- Second block multiplicity $\gamma_2(\beta)$ ($2$ for $\beta = 4$, $1$ for
$\beta \in \{1, 2\}$). -/
@[expose] def gamma2 (β : DysonIndex) : ℕ := if β.1 = 4 then 2 else 1

theorem gamma2_def (β : DysonIndex) : β.gamma2 = if (β : ℕ) = 4 then 2 else 1 := by rfl
@[simp] theorem gamma2_orthogonal : orthogonal.gamma2 = 1 := by rfl
@[simp] theorem gamma2_unitary : unitary.gamma2 = 1 := by rfl
@[simp] theorem gamma2_symplectic : symplectic.gamma2 = 2 := by rfl

/-- Combined multiplicity $\tilde{\gamma}(\beta) = \gamma_1(\beta)\gamma_2(\beta)$. -/
def gammaTilde (β : DysonIndex) : ℕ := β.gamma1 * β.gamma2

theorem gammaTilde_def (β : DysonIndex) : β.gammaTilde = β.gamma1 * β.gamma2 := by rfl
@[simp] theorem gammaTilde_orthogonal : orthogonal.gammaTilde = 2 := by rfl
@[simp] theorem gammaTilde_unitary : unitary.gammaTilde = 1 := by rfl
@[simp] theorem gammaTilde_symplectic : symplectic.gammaTilde = 2 := by rfl

/-- Real dimension $N + \beta N(N - 1)/2$ of the space of $N \times N$ Dyson Hermitian
matrices. -/
def realDimHerm (β : DysonIndex) (N : ℕ) : ℕ := N + β.1 * (N * (N - 1) / 2)

theorem realDimHerm_def (β : DysonIndex) (N : ℕ) :
    β.realDimHerm N = N + (β : ℕ) * (N * (N - 1) / 2) := by rfl

@[simp] theorem realDimHerm_zero (β : DysonIndex) : β.realDimHerm 0 = 0 := by simp [realDimHerm]
@[simp] theorem realDimHerm_one (β : DysonIndex) : β.realDimHerm 1 = 1 := by simp [realDimHerm]

theorem pos (β : DysonIndex) : 0 < (β : ℕ) := by rcases β with ⟨β, rfl | rfl | rfl⟩ <;> decide
theorem gamma1_pos (β : DysonIndex) : 0 < β.gamma1 := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> decide
theorem gamma2_pos (β : DysonIndex) : 0 < β.gamma2 := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> decide
theorem gammaTilde_pos (β : DysonIndex) : 0 < β.gammaTilde := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> decide
theorem dvd_four (β : DysonIndex) : (β : ℕ) ∣ 4 := by rcases β with ⟨β, rfl | rfl | rfl⟩ <;> decide
@[simp] theorem dual_dual (β : DysonIndex) : β.dual.dual = β := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> rfl
@[simp] theorem gamma1_dual (β : DysonIndex) : β.dual.gamma1 = β.gamma2 := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> rfl
@[simp] theorem gamma2_dual (β : DysonIndex) : β.dual.gamma2 = β.gamma1 := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> rfl
@[simp] theorem gammaTilde_dual (β : DysonIndex) : β.dual.gammaTilde = β.gammaTilde := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> rfl
theorem beta_mul_gamma1_eq_two_mul_gamma2 (β : DysonIndex) :
    (β : ℕ) * β.gamma1 = 2 * β.gamma2 := by rcases β with ⟨β, rfl | rfl | rfl⟩ <;> rfl
theorem gamma2_mul_gamma1_dual (β : DysonIndex) :
    β.gamma2 * β.dual.gamma1 = β.gamma2 ^ 2 := by rcases β with ⟨β, rfl | rfl | rfl⟩ <;> rfl
theorem beta_mul_dual (β : DysonIndex) : (β : ℕ) * (β.dual : ℕ) = 4 := by
  rcases β with ⟨β, rfl | rfl | rfl⟩ <;> rfl

end DysonIndex

/-! ### Section 2: Canonical Dyson Hermitian Matrix Spaces and Volume Measure -/

section DysonHerm

private lemma sum_Ioi_one_eq (d : ℕ) :
    ∑ n : Fin d, (Finset.Ioi n).card = d * (d - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlast : (Finset.Ioi (Fin.last d)).card = 0 := by simp
    have hcast : ∀ n : Fin d, (Finset.Ioi n.castSucc).card = (Finset.Ioi n).card + 1 := fun n ↦ by
      rw [Fin.card_Ioi, Fin.card_Ioi, Fin.val_castSucc]; have := n.isLt; omega
    rw [Fin.sum_univ_castSucc, hlast, add_zero]
    simp_rw [hcast, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one]
    have hres : (d + 1) * (d + 1 - 1) = d * (d - 1) + 2 * d := by
      cases d with | zero => simp | succ _ => simp; ring
    rw [← Nat.add_mul_div_left (d * (d - 1)) d two_pos, hres]

/-- Equivalence between `Fin N ⊕ Fin N` and `Fin (2 * N)`. -/
def dysonSplitEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (Fin.castOrderIso (two_mul N).symm).toEquiv

theorem dysonSplitEquiv_def (N : ℕ) :
    dysonSplitEquiv N = finSumFinEquiv.trans (Fin.castOrderIso (two_mul N).symm).toEquiv := by rfl

@[simp] theorem dysonSplitEquiv_inl_val (N : ℕ) (i : Fin N) :
    (dysonSplitEquiv N (Sum.inl i)).1 = i.1 := by rfl

@[simp] theorem dysonSplitEquiv_inr_val (N : ℕ) (i : Fin N) :
    (dysonSplitEquiv N (Sum.inr i)).1 = N + i.1 := by rfl

/-- Standard $2N \times 2N$ skew-symmetric symplectic form $J_N$. -/
def dysonSymplecticJ (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.reindex (dysonSplitEquiv N) (dysonSplitEquiv N) (Matrix.J (Fin N) ℂ)

theorem dysonSymplecticJ_def (N : ℕ) :
    dysonSymplecticJ N =
      Matrix.reindex (dysonSplitEquiv N) (dysonSplitEquiv N) (Matrix.J (Fin N) ℂ) := by rfl

@[simp] theorem dysonSymplecticJ_transpose (N : ℕ) :
    (dysonSymplecticJ N)ᵀ = -dysonSymplecticJ N := by
  rw [dysonSymplecticJ_def, Matrix.transpose_reindex, Matrix.J_transpose]; ext; simp

@[simp] theorem dysonSymplecticJ_star (N : ℕ) :
    star (dysonSymplecticJ N) = -dysonSymplecticJ N := by
  rw [dysonSymplecticJ_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    ← Matrix.star_eq_conjTranspose, Matrix.star_J]; ext; simp

@[simp] theorem dysonSymplecticJ_sq (N : ℕ) : dysonSymplecticJ N * dysonSymplecticJ N = -1 := by
  have hJ : dysonSymplecticJ N =
      Matrix.reindexAlgEquiv ℂ ℂ (dysonSplitEquiv N) (Matrix.J (Fin N) ℂ) := by
    rw [dysonSymplecticJ_def, Matrix.coe_reindexAlgEquiv]
  rw [hJ, ← map_mul, Matrix.J_squared, map_neg, map_one]

theorem dysonSymplecticJ_mem_unitaryGroup (N : ℕ) :
    dysonSymplecticJ N ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, dysonSymplecticJ_star, mul_neg, dysonSymplecticJ_sq, neg_neg]

/-- Symplectic form on $M_{\gamma_2(\beta) N}(\mathbb{C})$: equal to `dysonSymplecticJ N`
when $\beta = 4$ and `1` otherwise. -/
def dysonSymplecticForm (β : DysonIndex) (N : ℕ) :
    Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ :=
  if h : (β : ℕ) = 4 then
    let e : Fin (2 * N) ≃ Fin (β.gamma2 * N) :=
      finCongr (by simp [DysonIndex.gamma2_def, h])
    Matrix.reindex e e (dysonSymplecticJ N)
  else 1

theorem dysonSymplecticForm_def (β : DysonIndex) (N : ℕ) :
    dysonSymplecticForm β N =
      if h : (β : ℕ) = 4 then
        let e : Fin (2 * N) ≃ Fin (β.gamma2 * N) :=
          finCongr (by simp [DysonIndex.gamma2_def, h])
        Matrix.reindex e e (dysonSymplecticJ N)
      else 1 := by rfl

@[simp] theorem dysonSymplecticForm_symplectic (N : ℕ) :
    dysonSymplecticForm DysonIndex.symplectic N = dysonSymplecticJ N := by
  ext i j; rw [dysonSymplecticForm_def]
  simp only [DysonIndex.symplectic_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

@[simp] theorem dysonSymplecticForm_orthogonal (N : ℕ) :
    dysonSymplecticForm DysonIndex.orthogonal N = 1 := by simp [dysonSymplecticForm_def]

@[simp] theorem dysonSymplecticForm_unitary (N : ℕ) :
    dysonSymplecticForm DysonIndex.unitary N = 1 := by simp [dysonSymplecticForm_def]

@[simp] theorem dysonSymplecticForm_transpose (β : DysonIndex) (N : ℕ) :
    (dysonSymplecticForm β N)ᵀ = if (β : ℕ) = 4 then -dysonSymplecticForm β N else 1 := by
  rw [dysonSymplecticForm_def]; split_ifs with h
  · rw [Matrix.transpose_reindex, dysonSymplecticJ_transpose]; ext; simp
  · simp

@[simp] theorem dysonSymplecticForm_sq (β : DysonIndex) (N : ℕ) :
    dysonSymplecticForm β N * dysonSymplecticForm β N = if (β : ℕ) = 4 then -1 else 1 := by
  rw [dysonSymplecticForm_def]; split_ifs with h
  · let e : Fin (2 * N) ≃ Fin (β.gamma2 * N) := finCongr (by simp [DysonIndex.gamma2_def, h])
    rw [show Matrix.reindex e e (dysonSymplecticJ N) =
      Matrix.reindexAlgEquiv ℂ ℂ e (dysonSymplecticJ N) by rw [Matrix.coe_reindexAlgEquiv],
      ← map_mul, dysonSymplecticJ_sq, map_neg, map_one]
  · simp

private def dysonSympSplitEquiv (N : ℕ) :
    Fin N ⊕ Fin N ≃ Fin (DysonIndex.symplectic.gamma2 * N) :=
  (dysonSplitEquiv N).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))

private lemma reindex_dysonSympSplitEquiv_J (N : ℕ) :
    Matrix.reindex (dysonSympSplitEquiv N) (dysonSympSplitEquiv N) (Matrix.J (Fin N) ℂ) =
      dysonSymplecticForm DysonIndex.symplectic N := by
  rw [dysonSymplecticForm_def]
  simp only [DysonIndex.symplectic_val, ↓reduceDIte, dysonSymplecticJ_def]; ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, dysonSympSplitEquiv]; rfl

/-- Dyson symmetry / quaternion self-duality condition on $M \in M_{\gamma_2 N}(\mathbb{C})$. -/
def IsDysonSelfDual (β : DysonIndex) (N : ℕ)
    (M : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) : Prop :=
  if (β : ℕ) = 1 then Mᵀ = M
  else if (β : ℕ) = 4 then
    Mᵀ = dysonSymplecticForm β N * M * (dysonSymplecticForm β N)ᵀ
  else True

theorem isDysonSelfDual_def (β : DysonIndex) (N : ℕ)
    (M : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) :
    IsDysonSelfDual β N M =
      if (β : ℕ) = 1 then Mᵀ = M
      else if (β : ℕ) = 4 then
        Mᵀ = dysonSymplecticForm β N * M * (dysonSymplecticForm β N)ᵀ
      else True := by rfl

@[simp] theorem isDysonSelfDual_orthogonal_iff {N : ℕ}
    (M : Matrix (Fin (DysonIndex.orthogonal.gamma2 * N))
      (Fin (DysonIndex.orthogonal.gamma2 * N)) ℂ) :
    IsDysonSelfDual DysonIndex.orthogonal N M ↔ Mᵀ = M := by simp [isDysonSelfDual_def]

@[simp] theorem isDysonSelfDual_unitary {N : ℕ}
    (M : Matrix (Fin (DysonIndex.unitary.gamma2 * N))
      (Fin (DysonIndex.unitary.gamma2 * N)) ℂ) :
    IsDysonSelfDual DysonIndex.unitary N M := by simp [isDysonSelfDual_def]

@[simp] theorem isDysonSelfDual_symplectic_iff {N : ℕ}
    (M : Matrix (Fin (DysonIndex.symplectic.gamma2 * N))
      (Fin (DysonIndex.symplectic.gamma2 * N)) ℂ) :
    IsDysonSelfDual DysonIndex.symplectic N M ↔
      Mᵀ = dysonSymplecticForm DysonIndex.symplectic N * M *
        (dysonSymplecticForm DysonIndex.symplectic N)ᵀ := by simp [isDysonSelfDual_def]

private lemma isDysonSelfDual_zero (β : DysonIndex) (N : ℕ) : IsDysonSelfDual β N 0 := by
  rw [isDysonSelfDual_def]; split_ifs <;> simp

private lemma isDysonSelfDual_add {β : DysonIndex} {N : ℕ}
    {M₁ M₂ : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ}
    (h₁ : IsDysonSelfDual β N M₁) (h₂ : IsDysonSelfDual β N M₂) :
    IsDysonSelfDual β N (M₁ + M₂) := by
  rw [isDysonSelfDual_def] at h₁ h₂ ⊢; split_ifs at h₁ h₂ ⊢
  · rw [Matrix.transpose_add, h₁, h₂]
  · rw [Matrix.transpose_add, h₁, h₂, Matrix.mul_add, Matrix.add_mul]

private lemma isDysonSelfDual_smul {β : DysonIndex} {N : ℕ} (c : ℝ)
    {M : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ}
    (h : IsDysonSelfDual β N M) : IsDysonSelfDual β N (c • M) := by
  rw [isDysonSelfDual_def] at h ⊢; split_ifs at h ⊢
  · rw [Matrix.transpose_smul, h]
  · rw [Matrix.transpose_smul, h, Matrix.mul_smul, Matrix.smul_mul]

/-- The real vector subspace of Dyson Hermitian matrices of index $\beta$ and size $N$. -/
def dysonHermSubmodule (β : DysonIndex) (N : ℕ) :
    Submodule ℝ (Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) where
  carrier := {H | H.IsHermitian ∧ IsDysonSelfDual β N H}
  zero_mem' := ⟨Matrix.isHermitian_zero, by exact isDysonSelfDual_zero β N⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, by exact isDysonSelfDual_add h₁.2 h₂.2⟩
  smul_mem' c _ h := ⟨h.1.smul (IsSelfAdjoint.all c), by exact isDysonSelfDual_smul c h.2⟩

theorem mem_dysonHermSubmodule_iff {β : DysonIndex} {N : ℕ}
    {H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ} :
    H ∈ dysonHermSubmodule β N ↔ H.IsHermitian ∧ IsDysonSelfDual β N H := by rfl

/-- Canonical Dyson Hermitian matrix space of Dyson index $\beta \in \{1, 2, 4\}$ and matrix
dimension $N$ inside $M_{\gamma_2 N}(\mathbb{C})$. -/
abbrev DysonHermMatrix (β : DysonIndex) (N : ℕ) : Type := ↥(dysonHermSubmodule β N)

namespace DysonHermMatrix

theorem isHermitian {β : DysonIndex} {N : ℕ} (H : DysonHermMatrix β N) :
    (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ).IsHermitian := H.2.1

theorem isDysonSelfDual {β : DysonIndex} {N : ℕ} (H : DysonHermMatrix β N) :
    IsDysonSelfDual β N H := H.2.2

@[ext] theorem ext {β : DysonIndex} {N : ℕ} {H₁ H₂ : DysonHermMatrix β N}
    (h : ∀ i j, (H₁ : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) i j =
      (H₂ : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) i j) :
    H₁ = H₂ := Subtype.ext (Matrix.ext h)

private abbrev UpperPair (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

private lemma card_upperPair (N : ℕ) : Fintype.card (UpperPair N) = N * (N - 1) / 2 := by
  let e : UpperPair N ≃ Σ n : Fin N, Finset.Ioi n :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, Finset.mem_Ioi.mpr p.2⟩⟩
      invFun := fun p ↦ ⟨(p.1, p.2.1), Finset.mem_Ioi.mp p.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp_rw [Fintype.card_coe]; exact sum_Ioi_one_eq N

private def mkHerm {N : ℕ} (d : Fin N → ℝ) (u : UpperPair N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if h1 : i = j then (d i : ℂ)
    else if h2 : i < j then u ⟨(i, j), h2⟩
    else star (u ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)⟩)

private lemma mkHerm_isHermitian {N : ℕ} (d : Fin N → ℝ) (u : UpperPair N → ℂ) :
    (mkHerm d u).IsHermitian := by
  ext i j; simp only [mkHerm, Matrix.conjTranspose_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ne_of_lt hij, ne_of_gt hij, hij, not_lt_of_gt hij]
  · simp
  · simp [ne_of_gt hji, ne_of_lt hji, hji, not_lt_of_gt hji]

private lemma eq_mkHerm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A = mkHerm (fun i ↦ (A i i).re) (fun p ↦ A p.1.1 p.1.2) := by
  ext i j; simp only [mkHerm, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ne_of_lt hij, hij]
  · simp only [↓reduceDIte]
    have hdiag : star (A i i) = A i i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) i
    exact Complex.ext rfl (by simpa [Complex.star_def, Complex.conj_eq_iff_im] using hdiag)
  · simp only [ne_of_gt hji, ↓reduceDIte, not_lt_of_gt hji]
    exact (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j :
      star (A j i) = A i j).symm

private def mkSkew {N : ℕ} (u : UpperPair N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if h1 : i = j then 0
    else if h2 : i < j then u ⟨(i, j), h2⟩
    else -(u ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)⟩)

private lemma mkSkew_transpose {N : ℕ} (u : UpperPair N → ℂ) : (mkSkew u)ᵀ = -mkSkew u := by
  ext i j; simp only [mkSkew, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ne_of_lt hij, ne_of_gt hij, hij, not_lt_of_gt hij]
  · simp
  · simp [ne_of_gt hji, ne_of_lt hji, hji, not_lt_of_gt hji]

private lemma eq_mkSkew {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : Bᵀ = -B) :
    B = mkSkew (fun p ↦ B p.1.1 p.1.2) := by
  ext i j; simp only [mkSkew, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ne_of_lt hij, hij]
  · simp only [↓reduceDIte]
    exact CharZero.eq_neg_self_iff.mp (by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB i) i)
  · simp only [ne_of_gt hji, ↓reduceDIte, not_lt_of_gt hji]
    have hji' : B j i = -B i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB i) j
    rw [hji', neg_neg]

private lemma symplectic_fromBlocks_iff {N : ℕ}
    (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (M.IsHermitian ∧ Mᵀ = Matrix.J (Fin N) ℂ * M * (Matrix.J (Fin N) ℂ)ᵀ) ↔
      (M.toBlocks₁₁.IsHermitian ∧ M.toBlocks₁₂ᵀ = -M.toBlocks₁₂ ∧
        M.toBlocks₂₁ = -M.toBlocks₁₂.map star ∧ M.toBlocks₂₂ = M.toBlocks₁₁ᵀ) := by
  have hJ : Matrix.J (Fin N) ℂ * M * (Matrix.J (Fin N) ℂ)ᵀ =
      Matrix.fromBlocks M.toBlocks₂₂ (-M.toBlocks₂₁) (-M.toBlocks₁₂) M.toBlocks₁₁ := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]
    simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hMt : Mᵀ = Matrix.fromBlocks M.toBlocks₁₁ᵀ M.toBlocks₂₁ᵀ M.toBlocks₁₂ᵀ M.toBlocks₂₂ᵀ := by
    conv_lhs => rw [← M.fromBlocks_toBlocks, Matrix.fromBlocks_transpose]
  have hMh : Mᴴ = Matrix.fromBlocks M.toBlocks₁₁ᴴ M.toBlocks₂₁ᴴ M.toBlocks₁₂ᴴ M.toBlocks₂₂ᴴ := by
    conv_lhs => rw [← M.fromBlocks_toBlocks, Matrix.fromBlocks_conjTranspose]
  constructor
  · rintro ⟨hH, hSD⟩
    obtain ⟨h11H, h21H, _, _⟩ :=
      Matrix.fromBlocks_inj.mp (hMh.symm.trans (hH.eq.trans M.fromBlocks_toBlocks.symm))
    obtain ⟨h11T, _, h12T, _⟩ := Matrix.fromBlocks_inj.mp (hMt.symm.trans (hSD.trans hJ))
    refine ⟨h11H, h12T, ?_, h11T.symm⟩; ext i j
    have h1 : star (M.toBlocks₂₁ i j) = M.toBlocks₁₂ j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h21H j) i
    have h2 : M.toBlocks₁₂ j i = -M.toBlocks₁₂ i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun h12T i) j
    simpa [Matrix.neg_apply, Matrix.map_apply] using congrArg star (h1.trans h2)
  · rintro ⟨h11H, h12T, h21, h22⟩
    have h2 : ∀ i j, M.toBlocks₁₂ j i = -M.toBlocks₁₂ i j := fun i j ↦ by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun h12T i) j
    have h21H : M.toBlocks₂₁ᴴ = M.toBlocks₁₂ := by
      ext i j; simp only [Matrix.conjTranspose_apply, h21, Matrix.neg_apply, Matrix.map_apply,
        star_neg, star_star]; rw [h2]; simp
    have h12H : M.toBlocks₁₂ᴴ = M.toBlocks₂₁ := by rw [← h21H, Matrix.conjTranspose_conjTranspose]
    have h22H : M.toBlocks₂₂ᴴ = M.toBlocks₂₂ := by
      rw [h22]; ext i j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
        congrFun (congrFun h11H.eq j) i
    have h21T : M.toBlocks₂₁ᵀ = -M.toBlocks₂₁ := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, h21, Matrix.map_apply]
      rw [h2]; simp
    refine ⟨?_, ?_⟩
    · change Mᴴ = M; rw [hMh, h11H.eq, h21H, h12H, h22H, M.fromBlocks_toBlocks]
    · rw [hMt, hJ, h12T, h21T, h22, Matrix.transpose_transpose]

private def hermToCoord1 (N : ℕ) :
    DysonHermMatrix DysonIndex.orthogonal N ≃ₗ[ℝ] (Fin N → ℝ) × (UpperPair N → ℝ) where
  toFun H :=
    let e : Fin N ≃ Fin (DysonIndex.orthogonal.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])).symm
    let A := (H : Matrix (Fin (DysonIndex.orthogonal.gamma2 * N)) _ ℂ).submatrix e e
    (fun i ↦ (A i i).re, fun p ↦ (A p.1.1 p.1.2).re)
  invFun du :=
    let e : Fin N ≃ Fin (DysonIndex.orthogonal.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])).symm
    let A := mkHerm du.1 (fun p ↦ (du.2 p : ℂ))
    ⟨Matrix.reindex e e A, by
      have hT : Aᵀ = A := by
        ext i j; simp only [A, mkHerm, Matrix.transpose_apply, Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [ne_of_lt hij, ne_of_gt hij, hij, not_lt_of_gt hij]
        · simp
        · simp [ne_of_gt hji, ne_of_lt hji, hji, not_lt_of_gt hji]
      refine ⟨?_, ?_⟩
      · change (Matrix.reindex e e A)ᴴ = Matrix.reindex e e A
        rw [Matrix.conjTranspose_reindex, (mkHerm_isHermitian _ _).eq]
      · rw [isDysonSelfDual_orthogonal_iff, Matrix.transpose_reindex, hT]⟩
  map_add' H₁ H₂ := by ext <;> simp [Submodule.coe_add]
  map_smul' c H := by ext <;> simp
  left_inv H := by
    let e : Fin N ≃ Fin (DysonIndex.orthogonal.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])).symm
    let A := (H : Matrix (Fin (DysonIndex.orthogonal.gamma2 * N)) _ ℂ).submatrix e e
    have hH : A.IsHermitian := by
      change Aᴴ = A; ext i j; simpa [A] using congrFun (congrFun H.isHermitian (e i)) (e j)
    have hT : Aᵀ = A := by
      have hSD := (isDysonSelfDual_orthogonal_iff _).mp H.isDysonSelfDual
      ext i j; simpa [A] using congrFun (congrFun hSD (e i)) (e j)
    have him : ∀ i j, (A i j).im = 0 := fun i j ↦ by
      have h1 : star (A j i) = A i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
      have h2 : A j i = A i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
      rw [h2, Complex.star_def, Complex.conj_eq_iff_im] at h1; exact h1
    have hA : mkHerm (fun i ↦ (A i i).re) (fun p ↦ ((A p.1.1 p.1.2).re : ℂ)) = A := by
      conv_rhs => rw [eq_mkHerm hH]
      congr 1; ext p; exact Complex.ext rfl (him p.1.1 p.1.2).symm
    ext i j; dsimp only; rw [hA]; simp [A]; congr 1
  right_inv du := by
    rcases du with ⟨d, u⟩; ext i <;> simp [mkHerm, ne_of_lt i.2, i.2]

private def hermToCoord2 (N : ℕ) :
    DysonHermMatrix DysonIndex.unitary N ≃ₗ[ℝ] (Fin N → ℝ) × (UpperPair N → ℂ) where
  toFun H :=
    let e : Fin N ≃ Fin (DysonIndex.unitary.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])).symm
    let A := (H : Matrix (Fin (DysonIndex.unitary.gamma2 * N)) _ ℂ).submatrix e e
    (fun i ↦ (A i i).re, fun p ↦ A p.1.1 p.1.2)
  invFun du :=
    let e : Fin N ≃ Fin (DysonIndex.unitary.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])).symm
    ⟨Matrix.reindex e e (mkHerm du.1 du.2), by
      refine ⟨?_, isDysonSelfDual_unitary _⟩
      change (Matrix.reindex e e (mkHerm du.1 du.2))ᴴ = Matrix.reindex e e (mkHerm du.1 du.2)
      rw [Matrix.conjTranspose_reindex, (mkHerm_isHermitian du.1 du.2).eq]⟩
  map_add' H₁ H₂ := by ext <;> simp [Submodule.coe_add]
  map_smul' c H := by ext <;> simp
  left_inv H := by
    let e : Fin N ≃ Fin (DysonIndex.unitary.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])).symm
    let A := (H : Matrix (Fin (DysonIndex.unitary.gamma2 * N)) _ ℂ).submatrix e e
    have hH : A.IsHermitian := by
      change Aᴴ = A; ext i j; simpa [A] using congrFun (congrFun H.isHermitian (e i)) (e j)
    ext i j; dsimp only; rw [← eq_mkHerm hH]; simp [A]; congr 1
  right_inv du := by
    rcases du with ⟨d, u⟩; ext i <;> simp [mkHerm, ne_of_lt i.2, i.2]

private def hermToCoord4 (N : ℕ) :
    DysonHermMatrix DysonIndex.symplectic N ≃ₗ[ℝ] (Fin N → ℝ) × (UpperPair N → ℂ × ℂ) where
  toFun H :=
    let M := (H : Matrix (Fin (DysonIndex.symplectic.gamma2 * N)) _ ℂ).submatrix
      (dysonSympSplitEquiv N) (dysonSympSplitEquiv N)
    (fun i ↦ (M.toBlocks₁₁ i i).re,
     fun p ↦ (M.toBlocks₁₁ p.1.1 p.1.2, M.toBlocks₁₂ p.1.1 p.1.2))
  invFun du :=
    let A := mkHerm du.1 (fun p ↦ (du.2 p).1); let B := mkSkew (fun p ↦ (du.2 p).2)
    let M := Matrix.fromBlocks A B (-B.map star) Aᵀ
    ⟨Matrix.reindex (dysonSympSplitEquiv N) (dysonSympSplitEquiv N) M, by
      have hM : M.IsHermitian ∧ Mᵀ = Matrix.J (Fin N) ℂ * M * (Matrix.J (Fin N) ℂ)ᵀ :=
        (symplectic_fromBlocks_iff M).mpr
          ⟨by change A.IsHermitian; exact mkHerm_isHermitian _ _,
           by change Bᵀ = -B; exact mkSkew_transpose _, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · change (Matrix.reindex (dysonSympSplitEquiv N) (dysonSympSplitEquiv N) M)ᴴ =
          Matrix.reindex (dysonSympSplitEquiv N) (dysonSympSplitEquiv N) M
        rw [Matrix.conjTranspose_reindex, hM.1.eq]
      · rw [isDysonSelfDual_symplectic_iff, Matrix.transpose_reindex, hM.2,
          ← reindex_dysonSympSplitEquiv_J N,
          ← Matrix.coe_reindexAlgEquiv ℂ ℂ (dysonSympSplitEquiv N),
          map_mul, map_mul, Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex]⟩
  map_add' H₁ H₂ := by ext <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Submodule.coe_add]
  map_smul' c H := by ext <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
  left_inv H := by
    let M := (H : Matrix (Fin (DysonIndex.symplectic.gamma2 * N)) _ ℂ).submatrix
      (dysonSympSplitEquiv N) (dysonSympSplitEquiv N)
    have hMh : M.IsHermitian := by
      change Mᴴ = M; ext a b
      simpa [M] using congrFun (congrFun H.isHermitian (dysonSympSplitEquiv N a))
        (dysonSympSplitEquiv N b)
    have hMsd : Mᵀ = Matrix.J (Fin N) ℂ * M * (Matrix.J (Fin N) ℂ)ᵀ := by
      have hSD := (isDysonSelfDual_symplectic_iff _).mp H.isDysonSelfDual
      have h1 := congrArg (Matrix.reindexAlgEquiv ℂ ℂ (dysonSympSplitEquiv N).symm) hSD
      simp only [map_mul, Matrix.coe_reindexAlgEquiv] at h1
      have hJM : Matrix.reindex (dysonSympSplitEquiv N).symm (dysonSympSplitEquiv N).symm
          (dysonSymplecticForm DysonIndex.symplectic N) = Matrix.J (Fin N) ℂ := by
        rw [← reindex_dysonSympSplitEquiv_J N]; ext a b; simp
      rw [← Matrix.transpose_reindex, hJM,
        show Matrix.reindex (dysonSympSplitEquiv N).symm (dysonSympSplitEquiv N).symm
          (dysonSymplecticForm DysonIndex.symplectic N)ᵀ = (Matrix.J (Fin N) ℂ)ᵀ by
          rw [← Matrix.transpose_reindex, hJM]] at h1
      simpa [M, Matrix.reindex_apply] using h1
    obtain ⟨hA, hB, h21, h22⟩ := (symplectic_fromBlocks_iff M).mp ⟨hMh, hMsd⟩
    ext i j; dsimp only; rw [← eq_mkHerm hA, ← eq_mkSkew hB, ← h21, ← h22, M.fromBlocks_toBlocks]
    simp [M]
  right_inv du := by
    rcases du with ⟨d, u⟩; ext i
    · simp [Matrix.toBlocks₁₁, mkHerm]
    · simp [Matrix.toBlocks₁₁, mkHerm, ne_of_lt i.2, i.2]
    · simp [Matrix.toBlocks₁₂, mkSkew, ne_of_lt i.2, i.2]

private def complexToFin2Equiv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  Complex.equivRealProdCLM.toLinearEquiv.trans
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c ⟨_, _⟩ ↦ by ext i; fin_cases i <;> rfl }

private def complexProdToFin4Equiv : (ℂ × ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.re, p.1.im, p.2.re, p.2.im]
  invFun v := (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; fin_cases i <;> rfl
  map_smul' := fun c ⟨_, _⟩ ↦ by ext i; fin_cases i <;> simp

private def uncurryRealEquiv (α β : Type*) : (α → β → ℝ) ≃ₗ[ℝ] (α × β → ℝ) where
  toFun f p := f p.1 p.2
  invFun g a b := g (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pairSumIndexEquiv (α : Type*) [Fintype α] {N m : ℕ}
    (hm : N + Fintype.card α = m) : Fin N ⊕ α ≃ Fin m :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, hm])

private def pairSumEquiv (α : Type*) [Fintype α] {N m : ℕ} (hm : N + Fintype.card α = m) :
    ((Fin N → ℝ) × (α → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ) :=
  let e := pairSumIndexEquiv α hm
  { toFun := fun p i ↦ Sum.elim p.1 p.2 (e.symm i)
    invFun := fun f ↦ (fun j ↦ f (e (Sum.inl j)), fun a ↦ f (e (Sum.inr a)))
    left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
    right_inv := fun f ↦ by ext i; rcases h : e.symm i with j | a <;> simp [e.symm_apply_eq.mp h]
    map_add' := fun _ _ ↦ by ext i; rcases h : e.symm i with j | a <;> simp [h]
    map_smul' := fun _ _ ↦ by ext i; rcases h : e.symm i with j | a <;> simp [h] }

private lemma pairSumEquiv_apply {α : Type*} [Fintype α] {N m : ℕ}
    (hm : N + Fintype.card α = m) (p : (Fin N → ℝ) × (α → ℝ)) (x : Fin N ⊕ α) :
    pairSumEquiv α hm p (pairSumIndexEquiv α hm x) = Sum.elim p.1 p.2 x := by
  simp [pairSumEquiv]

private lemma hm_orthogonal (N : ℕ) :
    N + Fintype.card (UpperPair N) = DysonIndex.orthogonal.realDimHerm N := by
  rw [card_upperPair]; simp [DysonIndex.realDimHerm]

private lemma hm_unitary (N : ℕ) :
    N + Fintype.card (UpperPair N × Fin 2) = DysonIndex.unitary.realDimHerm N := by
  rw [Fintype.card_prod, card_upperPair, Fintype.card_fin, mul_comm]; rfl

private lemma hm_symplectic (N : ℕ) :
    N + Fintype.card (UpperPair N × Fin 4) = DysonIndex.symplectic.realDimHerm N := by
  rw [Fintype.card_prod, card_upperPair, Fintype.card_fin, mul_comm]; rfl

/-- Canonical real linear coordinate equivalence identifying `DysonHermMatrix β N` with
`Fin (β.realDimHerm N) → ℝ` via its independent diagonal and upper-triangular real entries. -/
def coordEquiv (β : DysonIndex) (N : ℕ) :
    DysonHermMatrix β N ≃ₗ[ℝ] (Fin (β.realDimHerm N) → ℝ) :=
  match β with
  | ⟨1, _⟩ => (hermToCoord1 N).trans (pairSumEquiv (UpperPair N) (hm_orthogonal N))
  | ⟨2, _⟩ =>
    (hermToCoord2 N).trans (((LinearEquiv.refl ℝ (Fin N → ℝ)).prodCongr
      ((LinearEquiv.piCongrRight fun _ ↦ complexToFin2Equiv).trans
        (uncurryRealEquiv (UpperPair N) (Fin 2)))).trans
      (pairSumEquiv (UpperPair N × Fin 2) (hm_unitary N)))
  | ⟨4, _⟩ =>
    (hermToCoord4 N).trans (((LinearEquiv.refl ℝ (Fin N → ℝ)).prodCongr
      ((LinearEquiv.piCongrRight fun _ ↦ complexProdToFin4Equiv).trans
        (uncurryRealEquiv (UpperPair N) (Fin 4)))).trans
      (pairSumEquiv (UpperPair N × Fin 4) (hm_symplectic N)))

@[fun_prop] theorem continuous_coordEquiv (β : DysonIndex) (N : ℕ) :
    Continuous (coordEquiv β N) := (coordEquiv β N).continuous_of_finiteDimensional

@[fun_prop] theorem continuous_coordEquiv_symm (β : DysonIndex) (N : ℕ) :
    Continuous (coordEquiv β N).symm := (coordEquiv β N).symm.continuous_of_finiteDimensional

/-- Homeomorphism underlying `DysonHermMatrix.coordEquiv`. -/
def coordHomeomorph (β : DysonIndex) (N : ℕ) :
    DysonHermMatrix β N ≃ₜ (Fin (β.realDimHerm N) → ℝ) where
  toEquiv := (coordEquiv β N).toEquiv
  continuous_toFun := continuous_coordEquiv β N
  continuous_invFun := continuous_coordEquiv_symm β N

private lemma isEmpty_upperPair_one : IsEmpty (UpperPair 1) :=
  ⟨fun p ↦ by have := p.1.1.isLt; have := p.1.2.isLt; have := p.2; omega⟩

private lemma coord_1 (N : ℕ) (H : DysonHermMatrix DysonIndex.orthogonal N) :
    coordEquiv DysonIndex.orthogonal N H =
      pairSumEquiv (UpperPair N) (hm_orthogonal N) (hermToCoord1 N H) := rfl

private lemma coord_2 (N : ℕ) (H : DysonHermMatrix DysonIndex.unitary N) :
    coordEquiv DysonIndex.unitary N H =
      pairSumEquiv (UpperPair N × Fin 2) (hm_unitary N)
        (((LinearEquiv.refl ℝ (Fin N → ℝ)).prodCongr
          ((LinearEquiv.piCongrRight fun _ ↦ complexToFin2Equiv).trans
            (uncurryRealEquiv (UpperPair N) (Fin 2)))) (hermToCoord2 N H)) := rfl

private lemma coord_4 (N : ℕ) (H : DysonHermMatrix DysonIndex.symplectic N) :
    coordEquiv DysonIndex.symplectic N H =
      pairSumEquiv (UpperPair N × Fin 4) (hm_symplectic N)
        (((LinearEquiv.refl ℝ (Fin N → ℝ)).prodCongr
          ((LinearEquiv.piCongrRight fun _ ↦ complexProdToFin4Equiv).trans
            (uncurryRealEquiv (UpperPair N) (Fin 4)))) (hermToCoord4 N H)) := rfl

/-- In dimension $N = 1$, every coordinate of `coordEquiv β 1 H` equals the real part of the
$(0, 0)$ entry of `H`. -/
theorem coordEquiv_dim_one_apply (β : DysonIndex) (H : DysonHermMatrix β 1)
    (i : Fin (β.realDimHerm 1)) :
    coordEquiv β 1 H i =
      ((H : Matrix (Fin (β.gamma2 * 1)) (Fin (β.gamma2 * 1)) ℂ)
        ⟨0, Nat.mul_pos β.gamma2_pos Nat.one_pos⟩
        ⟨0, Nat.mul_pos β.gamma2_pos Nat.one_pos⟩).re := by
  have : IsEmpty (UpperPair 1) := isEmpty_upperPair_one
  rcases β.eq_cases with rfl | rfl | rfl
  · let e := pairSumIndexEquiv (UpperPair 1) (hm_orthogonal 1)
    rcases he : e.symm i with j | p
    · rw [show i = e (Sum.inl 0) by rw [← Fin.eq_zero j, ← he, Equiv.apply_symm_apply],
        coord_1]; dsimp only [e]; rw [pairSumEquiv_apply]; simp only [hermToCoord1,
        LinearEquiv.coe_mk, Sum.elim_inl, Matrix.submatrix_apply]
      exact congrArg (fun k ↦
        ((H : Matrix (Fin (DysonIndex.orthogonal.gamma2 * 1))
          (Fin (DysonIndex.orthogonal.gamma2 * 1)) ℂ) k k).re) (Fin.ext rfl)
    · exact isEmptyElim p
  · let e := pairSumIndexEquiv (UpperPair 1 × Fin 2) (hm_unitary 1)
    rcases he : e.symm i with j | p
    · rw [show i = e (Sum.inl 0) by rw [← Fin.eq_zero j, ← he, Equiv.apply_symm_apply],
        coord_2]; dsimp only [e]; rw [pairSumEquiv_apply]; simp only [hermToCoord2,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.coe_mk,
        Sum.elim_inl, Matrix.submatrix_apply]
      exact congrArg (fun k ↦
        ((H : Matrix (Fin (DysonIndex.unitary.gamma2 * 1))
          (Fin (DysonIndex.unitary.gamma2 * 1)) ℂ) k k).re) (Fin.ext rfl)
    · exact isEmptyElim p.1
  · let e := pairSumIndexEquiv (UpperPair 1 × Fin 4) (hm_symplectic 1)
    rcases he : e.symm i with j | p
    · rw [show i = e (Sum.inl 0) by rw [← Fin.eq_zero j, ← he, Equiv.apply_symm_apply],
        coord_4]; dsimp only [e]; rw [pairSumEquiv_apply]; simp only [hermToCoord4,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.coe_mk,
        Sum.elim_inl, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply]
      exact congrArg (fun k ↦
        ((H : Matrix (Fin (DysonIndex.symplectic.gamma2 * 1))
          (Fin (DysonIndex.symplectic.gamma2 * 1)) ℂ) k k).re) (Fin.ext rfl)
    · exact isEmptyElim p.1

private def upperPairSigma (N : ℕ) : UpperPair N ≃ Σ n : Fin N, Finset.Ioi n where
  toFun p := ⟨p.1.1, ⟨p.1.2, Finset.mem_Ioi.mpr p.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), Finset.mem_Ioi.mp p.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

private lemma sum_fin_mul_split {N : ℕ} (f : Fin N → Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ i : Fin N, f i i) + ∑ p : UpperPair N, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  have h1 : ∀ i j : Fin N, f i j = (if i = j then f i j else 0) +
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, f i j) =
      ∑ i : Fin N, ∑ j : Fin N, ((if i = j then f i j else 0) +
        (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
  rw [hsplit]; simp only [Finset.sum_add_distrib]
  have hd : (∑ i : Fin N, ∑ j : Fin N, if i = j then f i j else 0) = ∑ i : Fin N, f i i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite_eq Finset.univ i (f i)]; simp
  have hu : (∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0) =
      ∑ p : UpperPair N, f p.1.1 p.1.2 := by
    have hsum : (∑ p : UpperPair N, f p.1.1 p.1.2) =
        ∑ q : Σ n : Fin N, Finset.Ioi n, f q.1 q.2.1 :=
      Fintype.sum_equiv (upperPairSigma N) (fun p ↦ f p.1.1 p.1.2)
        (fun q ↦ f q.1 q.2.1) fun ⟨⟨_, _⟩, _⟩ ↦ rfl
    rw [hsum, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_coe_sort (Finset.Ioi i) (fun j ↦ f i j),
      show (∑ j : Fin N, if i < j then f i j else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), f i j from
        (Finset.sum_filter _ _).symm]
    congr 1; ext j; simp
  have hl : (∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0) =
      ∑ p : UpperPair N, f p.1.2 p.1.1 := by
    have hsum : (∑ p : UpperPair N, f p.1.2 p.1.1) =
        ∑ q : Σ n : Fin N, Finset.Ioi n, f q.2.1 q.1 :=
      Fintype.sum_equiv (upperPairSigma N) (fun p ↦ f p.1.2 p.1.1)
        (fun q ↦ f q.2.1 q.1) fun ⟨⟨_, _⟩, _⟩ ↦ rfl
    rw [Finset.sum_comm, hsum, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_coe_sort (Finset.Ioi j) (fun i ↦ f i j),
      show (∑ i : Fin N, if j < i then f i j else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j < i), f i j from
        (Finset.sum_filter _ _).symm]
    congr 1; ext i; simp
  rw [hd, hu, hl, add_assoc, ← Finset.sum_add_distrib]

private lemma trace_mkHerm_mul_mkHerm {N : ℕ} (d₁ d₂ : Fin N → ℝ) (u₁ u₂ : UpperPair N → ℂ) :
    Matrix.trace (mkHerm d₁ u₁ * mkHerm d₂ u₂) =
      ∑ i : Fin N, ((d₁ i * d₂ i : ℝ) : ℂ) +
        ∑ p : UpperPair N, (u₁ p * star (u₂ p) + star (u₁ p) * u₂ p) := by
  rw [Matrix.trace]; simp only [Matrix.diag, Matrix.mul_apply]
  rw [sum_fin_mul_split fun i j ↦ mkHerm d₁ u₁ i j * mkHerm d₂ u₂ j i]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mkHerm]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hlt := p.2; simp [mkHerm, ne_of_lt hlt, ne_of_gt hlt, hlt, not_lt_of_gt hlt]

private lemma mkSkew_map_star {N : ℕ} (v : UpperPair N → ℂ) :
    (mkSkew v).map star = mkSkew (fun p ↦ star (v p)) := by
  ext i j; simp only [Matrix.map_apply, mkSkew, Matrix.of_apply]; split_ifs <;> simp

private lemma trace_mkSkew_mul_mkSkew {N : ℕ} (u v : UpperPair N → ℂ) :
    Matrix.trace (mkSkew u * mkSkew v) = -2 * ∑ p : UpperPair N, u p * v p := by
  rw [Matrix.trace]; simp only [Matrix.diag, Matrix.mul_apply]
  rw [sum_fin_mul_split fun i j ↦ mkSkew u i j * mkSkew v j i]
  simp only [mkSkew, Matrix.of_apply, ↓reduceDIte, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlt := p.2
  simp only [ne_of_lt hlt, ↓reduceDIte, hlt, ne_of_gt hlt, not_lt_of_gt hlt]; ring

private lemma trace_mkSkew_pair_sum {N : ℕ} (v₁ v₂ : UpperPair N → ℂ) :
    -(Matrix.trace (mkSkew v₁ * (mkSkew v₂).map star) +
        Matrix.trace ((mkSkew v₁).map star * mkSkew v₂)) =
      2 * ∑ p : UpperPair N, (v₁ p * star (v₂ p) + star (v₁ p) * v₂ p) := by
  rw [mkSkew_map_star, mkSkew_map_star, trace_mkSkew_mul_mkSkew, trace_mkSkew_mul_mkSkew,
    Finset.sum_add_distrib]; ring

private lemma complex_mul_star_add_star_mul (u v : ℂ) :
    u * star v + star u * v = ((2 * (u.re * v.re + u.im * v.im) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

private lemma trace_reindex' {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (e : m ≃ n) (A : Matrix m m R) : Matrix.trace (Matrix.reindex e e A) = Matrix.trace A :=
  Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma trace_fromBlocks' {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  dsimp only [Matrix.trace, Matrix.diag]; rw [Fintype.sum_sum_type]; rfl

end DysonHermMatrix

open DysonHermMatrix in
private def dysonHermIsDiagCoord (β : DysonIndex) (N : ℕ) (i : Fin (β.realDimHerm N)) : Bool :=
  match β with
  | ⟨1, _⟩ => ((pairSumIndexEquiv _ (hm_orthogonal N)).symm i).isLeft
  | ⟨2, _⟩ => ((pairSumIndexEquiv _ (hm_unitary N)).symm i).isLeft
  | ⟨4, _⟩ => ((pairSumIndexEquiv _ (hm_symplectic N)).symm i).isLeft

open DysonHermMatrix in
private lemma isDiag_1 (N : ℕ) (i : Fin (DysonIndex.orthogonal.realDimHerm N)) :
    dysonHermIsDiagCoord DysonIndex.orthogonal N i =
      ((pairSumIndexEquiv _ (hm_orthogonal N)).symm i).isLeft := rfl

open DysonHermMatrix in
private lemma isDiag_2 (N : ℕ) (i : Fin (DysonIndex.unitary.realDimHerm N)) :
    dysonHermIsDiagCoord DysonIndex.unitary N i =
      ((pairSumIndexEquiv _ (hm_unitary N)).symm i).isLeft := rfl

open DysonHermMatrix in
private lemma isDiag_4 (N : ℕ) (i : Fin (DysonIndex.symplectic.realDimHerm N)) :
    dysonHermIsDiagCoord DysonIndex.symplectic N i =
      ((pairSumIndexEquiv _ (hm_symplectic N)).symm i).isLeft := rfl

/-- Canonical trace-pairing weight on the coordinates of `DysonHermMatrix β N`, equal to
`β.gamma2` on the $N$ diagonal coordinates and `2 * β.gamma2` on the
$\beta N(N - 1)/2$ off-diagonal real coordinates. -/
def dysonHermTraceWeight (β : DysonIndex) (N : ℕ) (i : Fin (β.realDimHerm N)) : ℝ :=
  if dysonHermIsDiagCoord β N i then (β.gamma2 : ℝ) else 2 * (β.gamma2 : ℝ)

theorem dysonHermTraceWeight_pos (β : DysonIndex) (N : ℕ) (i : Fin (β.realDimHerm N)) :
    0 < dysonHermTraceWeight β N i := by
  dsimp only [dysonHermTraceWeight]
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  split_ifs <;> positivity

private lemma prod_pairSum_weight (β : DysonIndex) (N : ℕ) {α : Type*} [Fintype α]
    (hm : N + Fintype.card α = β.realDimHerm N)
    (hcard : Fintype.card α = (β : ℕ) * (N * (N - 1) / 2))
    (hL : ∀ j : Fin N, dysonHermTraceWeight β N
      (DysonHermMatrix.pairSumIndexEquiv α hm (Sum.inl j)) = β.gamma2)
    (hR : ∀ p : α, dysonHermTraceWeight β N
      (DysonHermMatrix.pairSumIndexEquiv α hm (Sum.inr p)) = 2 * β.gamma2) :
    (∏ i : Fin (β.realDimHerm N), dysonHermTraceWeight β N i / (2 * Real.pi)) =
      ((β.gamma2 : ℝ) / (2 * Real.pi)) ^ N *
        ((β.gamma2 : ℝ) / Real.pi) ^ ((β : ℕ) * (N * (N - 1) / 2)) := by
  let e := DysonHermMatrix.pairSumIndexEquiv α hm
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  have hL' : ∀ j : Fin N, dysonHermTraceWeight β N (e (Sum.inl j)) / (2 * Real.pi) =
      (β.gamma2 : ℝ) / (2 * Real.pi) := fun j ↦ by rw [hL j]
  have hR' : ∀ p : α, dysonHermTraceWeight β N (e (Sum.inr p)) / (2 * Real.pi) =
      (β.gamma2 : ℝ) / Real.pi := fun p ↦ by rw [hR p]; field_simp [Real.pi_ne_zero]
  simp_rw [hL', hR', Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard]

/-- Product of `dysonHermTraceWeight β N i / (2 * Real.pi)` over all real coordinates of
`DysonHermMatrix β N`. -/
theorem prod_dysonHermTraceWeight_div_two_pi (β : DysonIndex) (N : ℕ) :
    (∏ i : Fin (β.realDimHerm N), dysonHermTraceWeight β N i / (2 * Real.pi)) =
      ((β.gamma2 : ℝ) / (2 * Real.pi)) ^ N *
        ((β.gamma2 : ℝ) / Real.pi) ^ ((β : ℕ) * (N * (N - 1) / 2)) := by
  rcases β.eq_cases with rfl | rfl | rfl
  · exact prod_pairSum_weight _ N (DysonHermMatrix.hm_orthogonal N)
      (by rw [DysonHermMatrix.card_upperPair, DysonIndex.orthogonal_val, one_mul])
      (fun _ ↦ by simp [dysonHermTraceWeight, isDiag_1])
      (fun _ ↦ by simp [dysonHermTraceWeight, isDiag_1])
  · exact prod_pairSum_weight _ N (DysonHermMatrix.hm_unitary N)
      (by rw [Fintype.card_prod, DysonHermMatrix.card_upperPair, Fintype.card_fin,
        DysonIndex.unitary_val, mul_comm])
      (fun _ ↦ by simp [dysonHermTraceWeight, isDiag_2])
      (fun _ ↦ by simp [dysonHermTraceWeight, isDiag_2])
  · exact prod_pairSum_weight _ N (DysonHermMatrix.hm_symplectic N)
      (by rw [Fintype.card_prod, DysonHermMatrix.card_upperPair, Fintype.card_fin,
        DysonIndex.symplectic_val, mul_comm])
      (fun _ ↦ by simp [dysonHermTraceWeight, isDiag_4])
      (fun _ ↦ by simp [dysonHermTraceWeight, isDiag_4])

namespace DysonHermMatrix

/-- Exact weighted coordinate formula for `Matrix.trace (H₁ * H₂)` on `DysonHermMatrix β N`. -/
theorem trace_mul_eq_sum_coordEquiv (β : DysonIndex) (N : ℕ)
    (H₁ H₂ : DysonHermMatrix β N) :
    Matrix.trace
        ((H₁ : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
          (H₂ : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ)) =
      ∑ i : Fin (β.realDimHerm N),
        ((dysonHermTraceWeight β N i * coordEquiv β N H₁ i * coordEquiv β N H₂ i : ℝ) : ℂ) := by
  rcases β.eq_cases with rfl | rfl | rfl
  · let e := pairSumIndexEquiv _ (hm_orthogonal N)
    let x₁ := (hermToCoord1 N) H₁; let x₂ := (hermToCoord1 N) H₂
    let eIdx : Fin N ≃ Fin (DysonIndex.orthogonal.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])).symm
    have hm1 : Matrix.trace ((H₁ : Matrix (Fin (DysonIndex.orthogonal.gamma2 * N)) _ ℂ) *
          (H₂ : Matrix _ _ ℂ)) =
        Matrix.trace (mkHerm x₁.1 (fun p ↦ (x₁.2 p : ℂ)) *
          mkHerm x₂.1 (fun p ↦ (x₂.2 p : ℂ))) := by
      have hre : ∀ H : DysonHermMatrix DysonIndex.orthogonal N,
          (H : Matrix (Fin (DysonIndex.orthogonal.gamma2 * N)) _ ℂ) = Matrix.reindex eIdx eIdx
            (mkHerm ((hermToCoord1 N H).1) (fun p ↦ ((hermToCoord1 N H).2 p : ℂ))) := fun H ↦
        (congrArg Subtype.val ((hermToCoord1 N).symm_apply_apply H)).symm
      rw [hre H₁, hre H₂, ← Matrix.coe_reindexAlgEquiv ℂ ℂ eIdx, ← map_mul,
        Matrix.coe_reindexAlgEquiv, trace_reindex']
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, hm1, trace_mkHerm_mul_mkHerm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [dysonHermTraceWeight, isDiag_1, coord_1, e, pairSumEquiv_apply, x₁, x₂]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [dysonHermTraceWeight, isDiag_1, coord_1, e, pairSumEquiv_apply, x₁, x₂]; ring
  · let e := pairSumIndexEquiv _ (hm_unitary N)
    let x₁ := (hermToCoord2 N) H₁; let x₂ := (hermToCoord2 N) H₂
    let eIdx : Fin N ≃ Fin (DysonIndex.unitary.gamma2 * N) :=
      (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])).symm
    have hm2 : Matrix.trace ((H₁ : Matrix (Fin (DysonIndex.unitary.gamma2 * N)) _ ℂ) *
          (H₂ : Matrix _ _ ℂ)) =
        Matrix.trace (mkHerm x₁.1 x₁.2 * mkHerm x₂.1 x₂.2) := by
      have hre : ∀ H : DysonHermMatrix DysonIndex.unitary N,
          (H : Matrix (Fin (DysonIndex.unitary.gamma2 * N)) _ ℂ) = Matrix.reindex eIdx eIdx
            (mkHerm ((hermToCoord2 N H).1) ((hermToCoord2 N H).2)) := fun H ↦
        (congrArg Subtype.val ((hermToCoord2 N).symm_apply_apply H)).symm
      rw [hre H₁, hre H₂, ← Matrix.coe_reindexAlgEquiv ℂ ℂ eIdx, ← map_mul,
        Matrix.coe_reindexAlgEquiv, trace_reindex']
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, hm2, trace_mkHerm_mul_mkHerm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [dysonHermTraceWeight, isDiag_2, coord_2, e, pairSumEquiv_apply, x₁, x₂]
    · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_two, complex_mul_star_add_star_mul]
      simp [dysonHermTraceWeight, isDiag_2, coord_2, e, pairSumEquiv_apply,
        complexToFin2Equiv, uncurryRealEquiv, x₁, x₂]; ring
  · let e := pairSumIndexEquiv _ (hm_symplectic N)
    let x₁ := (hermToCoord4 N) H₁; let x₂ := (hermToCoord4 N) H₂
    let A₁ := mkHerm x₁.1 (fun p ↦ (x₁.2 p).1); let B₁ := mkSkew (fun p ↦ (x₁.2 p).2)
    let A₂ := mkHerm x₂.1 (fun p ↦ (x₂.2 p).1); let B₂ := mkSkew (fun p ↦ (x₂.2 p).2)
    have hm4 : Matrix.trace ((H₁ : Matrix (Fin (DysonIndex.symplectic.gamma2 * N)) _ ℂ) *
          (H₂ : Matrix _ _ ℂ)) =
        2 * Matrix.trace (A₁ * A₂) -
          (Matrix.trace (B₁ * B₂.map star) + Matrix.trace (B₁.map star * B₂)) := by
      have hre : ∀ H : DysonHermMatrix DysonIndex.symplectic N,
          (H : Matrix (Fin (DysonIndex.symplectic.gamma2 * N)) _ ℂ) =
            Matrix.reindex (dysonSympSplitEquiv N) (dysonSympSplitEquiv N)
              (Matrix.fromBlocks (mkHerm (hermToCoord4 N H).1 (fun p ↦ ((hermToCoord4 N H).2 p).1))
                (mkSkew (fun p ↦ ((hermToCoord4 N H).2 p).2))
                (-(mkSkew (fun p ↦ ((hermToCoord4 N H).2 p).2)).map star)
                (mkHerm (hermToCoord4 N H).1 (fun p ↦ ((hermToCoord4 N H).2 p).1))ᵀ) := fun H ↦
        (congrArg Subtype.val ((hermToCoord4 N).symm_apply_apply H)).symm
      rw [hre H₁, hre H₂, ← Matrix.coe_reindexAlgEquiv ℂ ℂ (dysonSympSplitEquiv N), ← map_mul,
        Matrix.coe_reindexAlgEquiv, trace_reindex', Matrix.fromBlocks_multiply]
      change Matrix.trace (Matrix.fromBlocks (A₁ * A₂ + B₁ * (-B₂.map star)) _ _
        ((-B₁.map star) * B₂ + A₁ᵀ * A₂ᵀ)) = _
      rw [trace_fromBlocks', Matrix.trace_add, Matrix.trace_add, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg, ← Matrix.transpose_mul,
        Matrix.trace_transpose, Matrix.trace_mul_comm A₂ A₁]; ring
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, hm4, sub_eq_add_neg, trace_mkHerm_mul_mkHerm,
      trace_mkSkew_pair_sum, mul_add]
    have hdiag : (∑ j : Fin N, ((dysonHermTraceWeight DysonIndex.symplectic N (e (Sum.inl j)) *
          coordEquiv DysonIndex.symplectic N H₁ (e (Sum.inl j)) *
          coordEquiv DysonIndex.symplectic N H₂ (e (Sum.inl j)) : ℝ) : ℂ)) =
        2 * ∑ j : Fin N, ((x₁.1 j * x₂.1 j : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [dysonHermTraceWeight, isDiag_4, coord_4, e, pairSumEquiv_apply, x₁, x₂]; ring
    have hoff : (∑ q : UpperPair N × Fin 4,
          ((dysonHermTraceWeight DysonIndex.symplectic N (e (Sum.inr q)) *
            coordEquiv DysonIndex.symplectic N H₁ (e (Sum.inr q)) *
            coordEquiv DysonIndex.symplectic N H₂ (e (Sum.inr q)) : ℝ) : ℂ)) =
        2 * ∑ p : UpperPair N, ((x₁.2 p).1 * star (x₂.2 p).1 + star (x₁.2 p).1 * (x₂.2 p).1) +
          2 * ∑ p : UpperPair N, ((x₁.2 p).2 * star (x₂.2 p).2 + star (x₁.2 p).2 * (x₂.2 p).2) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_four, complex_mul_star_add_star_mul, complex_mul_star_add_star_mul]
      simp [dysonHermTraceWeight, isDiag_4, coord_4, e, pairSumEquiv_apply,
        complexProdToFin4Equiv, uncurryRealEquiv, x₁, x₂]; ring
    rw [hdiag, hoff]; ring

end DysonHermMatrix

/-- Canonical Lebesgue volume measure $d[H]$ on `DysonHermMatrix β N`. -/
def dysonHermVolume (β : DysonIndex) (N : ℕ) : Measure (DysonHermMatrix β N) :=
  Measure.map (DysonHermMatrix.coordEquiv β N).symm volume

theorem dysonHermVolume_def (β : DysonIndex) (N : ℕ) :
    dysonHermVolume β N = Measure.map (DysonHermMatrix.coordEquiv β N).symm volume := by rfl

instance instIsAddLeftInvariantDysonHermVolume (β : DysonIndex) (N : ℕ) :
    IsAddLeftInvariant (dysonHermVolume β N) := by
  constructor; intro H₀
  rw [dysonHermVolume_def, Measure.map_map (continuous_const_add H₀).measurable
    (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable]
  have hcomp : ((fun H : DysonHermMatrix β N ↦ H₀ + H) ∘ (DysonHermMatrix.coordEquiv β N).symm) =
      (DysonHermMatrix.coordEquiv β N).symm ∘
        (fun x : Fin (β.realDimHerm N) → ℝ ↦ DysonHermMatrix.coordEquiv β N H₀ + x) := by
    ext x; simp
  rw [hcomp, ← Measure.map_map (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable
    (continuous_const_add _).measurable, MeasureTheory.map_add_left_eq_self]

instance instSigmaFiniteDysonHermVolume (β : DysonIndex) (N : ℕ) :
    SigmaFinite (dysonHermVolume β N) :=
  (DysonHermMatrix.coordHomeomorph β N).symm.toMeasurableEquiv.sigmaFinite_map

instance instIsLocallyFiniteMeasureDysonHermVolume (β : DysonIndex) (N : ℕ) :
    IsLocallyFiniteMeasure (dysonHermVolume β N) := by
  refine ⟨fun H ↦ ⟨(DysonHermMatrix.coordEquiv β N) ⁻¹'
    Metric.ball (DysonHermMatrix.coordEquiv β N H) 1,
    (Metric.isOpen_ball.preimage (DysonHermMatrix.continuous_coordEquiv β N)).mem_nhds
      (Metric.mem_ball_self zero_lt_one), ?_⟩⟩
  rw [dysonHermVolume_def, Measure.map_apply
    (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable
    (Metric.isOpen_ball.preimage (DysonHermMatrix.continuous_coordEquiv β N)).measurableSet,
    show ((DysonHermMatrix.coordEquiv β N).symm ⁻¹' ((DysonHermMatrix.coordEquiv β N) ⁻¹'
      Metric.ball (DysonHermMatrix.coordEquiv β N H) 1)) =
      Metric.ball (DysonHermMatrix.coordEquiv β N H) 1 by ext x; simp]
  exact measure_ball_lt_top

/-- The unit coordinate cube in `DysonHermMatrix β N` has `dysonHermVolume` equal to `1`. -/
theorem dysonHermVolume_unitCube (β : DysonIndex) (N : ℕ) :
    dysonHermVolume β N ((DysonHermMatrix.coordEquiv β N) ⁻¹'
      Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [dysonHermVolume_def, Measure.map_apply
    (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
      (DysonHermMatrix.continuous_coordEquiv β N).measurable),
    show ((DysonHermMatrix.coordEquiv β N).symm ⁻¹' ((DysonHermMatrix.coordEquiv β N) ⁻¹'
      Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1))) =
      Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) by ext x; simp,
    MeasureTheory.volume_pi_pi]
  simp

end DysonHerm

/-! ### Section 3: Compact Dyson Unitary Groups, Haar Measure, and Circular Ensembles -/

section DysonUnitary

private def matrixEntryHomeomorph (m n : Type*) : Matrix m n ℂ ≃ₜ (m × n → ℂ) where
  toFun M p := M p.1 p.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv M := by ext; rfl
  right_inv f := by ext ⟨i, j⟩; rfl
  continuous_toFun := continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (i, j)

private lemma isCompact_of_closed_subset_unitary {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hc : IsClosed S) (hsub : S ⊆ (Matrix.unitaryGroup (Fin n) ℂ : Set _)) : IsCompact S := by
  let h := matrixEntryHomeomorph (Fin n) (Fin n)
  rw [← h.isCompact_image]
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin n × Fin n → ℂ) 1)
    (h.isClosed_image.mpr hc) ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun ⟨i, j⟩ ↦ entry_norm_bound_of_unitary (hsub hA) i j

/-- Carrier set of the canonical Dyson unitary group $U^{(\beta)}(N)$ inside
$M_{\gamma_2 N}(\mathbb{C})$. -/
def dysonUnitaryCarrier (β : DysonIndex) (N : ℕ) :
    Set (Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) :=
  {U | U ∈ Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ ∧
    if (β : ℕ) = 1 then U.map star = U
    else if (β : ℕ) = 4 then
      U * dysonSymplecticForm β N * Uᵀ = dysonSymplecticForm β N
    else True}

theorem dysonUnitaryCarrier_def (β : DysonIndex) (N : ℕ) :
    dysonUnitaryCarrier β N =
      {U | U ∈ Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ ∧
        if (β : ℕ) = 1 then U.map star = U
        else if (β : ℕ) = 4 then
          U * dysonSymplecticForm β N * Uᵀ = dysonSymplecticForm β N
        else True} := by rfl

private lemma one_mem_dysonUnitaryCarrier (β : DysonIndex) (N : ℕ) :
    (1 : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) ∈ dysonUnitaryCarrier β N := by
  rw [dysonUnitaryCarrier_def]; refine ⟨one_mem _, ?_⟩; split_ifs
  · ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp

private lemma mul_mem_dysonUnitaryCarrier {β : DysonIndex} {N : ℕ}
    {U V : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ}
    (hU : U ∈ dysonUnitaryCarrier β N) (hV : V ∈ dysonUnitaryCarrier β N) :
    U * V ∈ dysonUnitaryCarrier β N := by
  rw [dysonUnitaryCarrier_def] at hU hV ⊢; refine ⟨mul_mem hU.1 hV.1, ?_⟩
  rcases hU with ⟨_, hU2⟩; rcases hV with ⟨_, hV2⟩; split_ifs at hU2 hV2 ⊢
  · ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : star (U i k) = U i k := by simpa [Matrix.map_apply] using congrFun (congrFun hU2 i) k
    have h2 : star (V k j) = V k j := by simpa [Matrix.map_apply] using congrFun (congrFun hV2 k) j
    rw [h1, h2, mul_comm]
  · calc (U * V) * dysonSymplecticForm β N * (U * V)ᵀ
        = U * (V * dysonSymplecticForm β N * Vᵀ) * Uᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = U * dysonSymplecticForm β N * Uᵀ := by rw [hV2]
      _ = dysonSymplecticForm β N := hU2

private lemma star_mem_dysonUnitaryCarrier {β : DysonIndex} {N : ℕ}
    {U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ}
    (hU : U ∈ dysonUnitaryCarrier β N) : star U ∈ dysonUnitaryCarrier β N := by
  rw [dysonUnitaryCarrier_def] at hU ⊢; refine ⟨Unitary.star_mem hU.1, ?_⟩
  rcases hU with ⟨hU1, hU2⟩; split_ifs at hU2 ⊢
  · ext i j; simp only [Matrix.map_apply, Matrix.star_apply, star_star]
    simpa [Matrix.map_apply] using (congrFun (congrFun hU2 j) i).symm
  · have hstarU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU1
    have hUtstar : Uᵀ * (star U)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hstarU, Matrix.transpose_one]
    calc star U * dysonSymplecticForm β N * (star U)ᵀ
        = star U * (U * dysonSymplecticForm β N * Uᵀ) * (star U)ᵀ := by rw [hU2]
      _ = (star U * U) * dysonSymplecticForm β N * (Uᵀ * (star U)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = dysonSymplecticForm β N := by rw [hstarU, hUtstar, Matrix.one_mul, Matrix.mul_one]

/-- Canonical compact Dyson unitary group $U^{(\beta)}(N)$ inside $M_{\gamma_2 N}(\mathbb{C})$. -/
def DysonUnitaryGroup (β : DysonIndex) (N : ℕ) :
    Submonoid (Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) where
  carrier := dysonUnitaryCarrier β N
  one_mem' := by exact one_mem_dysonUnitaryCarrier β N
  mul_mem' := by exact mul_mem_dysonUnitaryCarrier

namespace DysonUnitaryGroup

theorem mem_carrier_iff {β : DysonIndex} {N : ℕ}
    {U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ} :
    U ∈ DysonUnitaryGroup β N ↔ U ∈ dysonUnitaryCarrier β N := by rfl

instance coeMatrix (β : DysonIndex) (N : ℕ) :
    CoeOut (DysonUnitaryGroup β N) (Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) :=
  ⟨Subtype.val⟩

@[ext] theorem ext {β : DysonIndex} {N : ℕ} {U V : DysonUnitaryGroup β N}
    (h : ∀ i j, (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) i j =
      (V : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) i j) : U = V :=
  Subtype.ext (Matrix.ext h)

instance instStarMul (β : DysonIndex) (N : ℕ) : StarMul (DysonUnitaryGroup β N) where
  star U := ⟨star U.1, by exact star_mem_dysonUnitaryCarrier (mem_carrier_iff.mp U.2)⟩
  star_mul U V := Subtype.ext (star_mul U.1 V.1)
  star_involutive U := Subtype.ext (star_involutive U.1)

@[simp, norm_cast] theorem coe_star {β : DysonIndex} {N : ℕ} (U : DysonUnitaryGroup β N) :
    ((star U : DysonUnitaryGroup β N) : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) := by rfl

instance instInv (β : DysonIndex) (N : ℕ) : Inv (DysonUnitaryGroup β N) := ⟨star⟩
theorem star_eq_inv {β : DysonIndex} {N : ℕ} (U : DysonUnitaryGroup β N) : star U = U⁻¹ := by rfl

@[simp, norm_cast] theorem coe_inv {β : DysonIndex} {N : ℕ} (U : DysonUnitaryGroup β N) :
    ((U⁻¹ : DysonUnitaryGroup β N) : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) := by rfl

@[simp, norm_cast] theorem coe_one (β : DysonIndex) (N : ℕ) :
    ((1 : DysonUnitaryGroup β N) : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) = 1 := by rfl

@[simp, norm_cast] theorem coe_mul {β : DysonIndex} {N : ℕ} (U V : DysonUnitaryGroup β N) :
    ((U * V : DysonUnitaryGroup β N) : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        (V : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) := by rfl

theorem mem_unitaryGroup {β : DysonIndex} {N : ℕ} (U : DysonUnitaryGroup β N) :
    (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) ∈
      Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ :=
  (dysonUnitaryCarrier_def β N ▸ mem_carrier_iff.mp U.2).1

instance instGroup (β : DysonIndex) (N : ℕ) : Group (DysonUnitaryGroup β N) :=
  { inv_mul_cancel := fun U ↦ Subtype.ext (Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryGroup U)) }

@[simp] theorem star_mul_self {β : DysonIndex} {N : ℕ} (U : DysonUnitaryGroup β N) :
    star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
      (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryGroup U)

@[simp] theorem mul_star_self {β : DysonIndex} {N : ℕ} (U : DysonUnitaryGroup β N) :
    (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
      star (U : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (mem_unitaryGroup U)

instance instContinuousStar (β : DysonIndex) (N : ℕ) : ContinuousStar (DysonUnitaryGroup β N) :=
  ⟨continuous_induced_rng.mpr continuous_subtype_val.star⟩
instance instContinuousInv (β : DysonIndex) (N : ℕ) : ContinuousInv (DysonUnitaryGroup β N) :=
  ⟨continuous_star⟩
instance instIsTopologicalGroup (β : DysonIndex) (N : ℕ) :
    IsTopologicalGroup (DysonUnitaryGroup β N) := {}

private lemma isClosed_dysonUnitaryCarrier (β : DysonIndex) (N : ℕ) :
    IsClosed (dysonUnitaryCarrier β N) := by
  have hU : IsClosed (Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ :
      Set (Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ)) := isClosed_unitary
  rw [dysonUnitaryCarrier_def]; by_cases h1 : (β : ℕ) = 1
  · simp only [h1, ↓reduceIte]
    exact hU.inter (isClosed_eq (continuous_id.matrix_map continuous_star) continuous_id)
  · by_cases h4 : (β : ℕ) = 4
    · simp only [h4, ↓reduceIte]
      exact hU.inter (isClosed_eq
        ((continuous_id.mul continuous_const).mul continuous_id.matrix_transpose) continuous_const)
    · simp only [h1, h4, ↓reduceIte, and_true]; exact hU

instance instCompactSpace (β : DysonIndex) (N : ℕ) : CompactSpace (DysonUnitaryGroup β N) :=
  isCompact_iff_compactSpace.mp <| isCompact_of_closed_subset_unitary
    (isClosed_dysonUnitaryCarrier β N)
    fun _ hU ↦ (dysonUnitaryCarrier_def β N ▸ mem_carrier_iff.mp hU).1

end DysonUnitaryGroup

/-- Normalized Haar probability measure $d\mu(U)$ on `DysonUnitaryGroup β N`. -/
def dysonUnitaryHaarMeasure (β : DysonIndex) (N : ℕ) : Measure (DysonUnitaryGroup β N) :=
  MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (DysonUnitaryGroup β N))

theorem dysonUnitaryHaarMeasure_def (β : DysonIndex) (N : ℕ) :
    dysonUnitaryHaarMeasure β N = MeasureTheory.Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (DysonUnitaryGroup β N)) := by rfl

instance instIsHaarMeasureDysonUnitaryHaar (β : DysonIndex) (N : ℕ) :
    (dysonUnitaryHaarMeasure β N).IsHaarMeasure :=
  dysonUnitaryHaarMeasure_def β N ▸ inferInstance

instance instIsProbabilityMeasureDysonUnitaryHaar (β : DysonIndex) (N : ℕ) :
    IsProbabilityMeasure (dysonUnitaryHaarMeasure β N) :=
  ⟨by rw [dysonUnitaryHaarMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top,
    MeasureTheory.Measure.haarMeasure_self]⟩

instance instIsMulLeftInvariantDysonUnitaryHaar (β : DysonIndex) (N : ℕ) :
    IsMulLeftInvariant (dysonUnitaryHaarMeasure β N) :=
  dysonUnitaryHaarMeasure_def β N ▸ inferInstance

instance instIsMulRightInvariantDysonUnitaryHaar (β : DysonIndex) (N : ℕ) :
    IsMulRightInvariant (dysonUnitaryHaarMeasure β N) := ⟨fun g ↦ by
  set μ := dysonUnitaryHaarMeasure β N
  have hφ : MeasurePreserving (MulAut.conj g⁻¹).toMonoidHom μ μ := MonoidHom.measurePreserving
    ((continuous_const.mul continuous_id).mul continuous_const) (MulAut.conj g⁻¹).surjective rfl
  have hleft : MeasurePreserving (fun x : DysonUnitaryGroup β N ↦ (g⁻¹)⁻¹ * x) μ μ :=
    ⟨(continuous_const.mul continuous_id :
      Continuous (fun x : DysonUnitaryGroup β N ↦ (g⁻¹)⁻¹ * x)).measurable,
      map_mul_left_eq_self μ (g⁻¹)⁻¹⟩
  rw [show (fun x : DysonUnitaryGroup β N ↦ x * g) =
    (MulAut.conj g⁻¹).toMonoidHom ∘ (fun x ↦ (g⁻¹)⁻¹ * x) by ext x; simp]
  exact (hφ.comp hleft).map_eq⟩

instance instIsInvInvariantDysonUnitaryHaar (β : DysonIndex) (N : ℕ) :
    IsInvInvariant (dysonUnitaryHaarMeasure β N) := by
  constructor; set μ := dysonUnitaryHaarMeasure β N; let ν := μ.map Inv.inv
  have hν_left : IsMulLeftInvariant ν := ⟨fun g ↦ by
    have hm1 : Measurable (fun x : DysonUnitaryGroup β N ↦ g * x) :=
      (continuous_const.mul continuous_id).measurable
    have hm2 : Measurable (fun x : DysonUnitaryGroup β N ↦ x * g⁻¹) :=
      (continuous_id.mul continuous_const).measurable
    dsimp only [ν]
    rw [Measure.map_map hm1 continuous_inv.measurable,
      show ((fun x : DysonUnitaryGroup β N ↦ g * x) ∘ Inv.inv) =
        Inv.inv ∘ (fun x : DysonUnitaryGroup β N ↦ x * g⁻¹) by ext x; simp [mul_inv_rev],
      ← Measure.map_map continuous_inv.measurable hm2, map_mul_right_eq_self μ g⁻¹]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]; rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hsmul : ν = ν.haarScalarFactor μ • μ :=
    MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have huniv : (1 : ℝ≥0∞) = (ν.haarScalarFactor μ : ℝ≥0∞) := by
    simpa [smul_apply, smul_eq_mul] using
      congrArg (fun m : Measure (DysonUnitaryGroup β N) ↦ m Set.univ) hsmul
  change ν = μ; rw [hsmul, show ν.haarScalarFactor μ = 1 by exact_mod_cast huniv.symm, one_smul]

/-- The circular ensemble $\mathrm{CU}^{(\beta)}(N)$ inside $M_{\gamma_2 N}(\mathbb{C})$. -/
def CircularEnsemble (β : DysonIndex) (N : ℕ) :
    Set (Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) :=
  {A | A ∈ Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ ∧ IsDysonSelfDual β N A}

theorem CircularEnsemble_def (β : DysonIndex) (N : ℕ) : CircularEnsemble β N =
    {A | A ∈ Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ ∧ IsDysonSelfDual β N A} := by rfl

theorem one_mem_circularEnsemble (β : DysonIndex) (N : ℕ) :
    (1 : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) ∈ CircularEnsemble β N := by
  rw [CircularEnsemble_def]; refine ⟨one_mem _, ?_⟩
  rcases β.eq_cases with rfl | rfl | rfl
  · simp [isDysonSelfDual_def]
  · simp [isDysonSelfDual_def]
  · rw [isDysonSelfDual_symplectic_iff, Matrix.transpose_one, Matrix.mul_one,
      dysonSymplecticForm_transpose, DysonIndex.symplectic_val]
    simp only [↓reduceIte, Matrix.mul_neg, dysonSymplecticForm_sq, DysonIndex.symplectic_val,
      neg_neg]

theorem isClosed_circularEnsemble (β : DysonIndex) (N : ℕ) : IsClosed (CircularEnsemble β N) := by
  have hU : IsClosed (Matrix.unitaryGroup (Fin (β.gamma2 * N)) ℂ :
      Set (Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ)) := isClosed_unitary
  rw [CircularEnsemble_def]; simp_rw [isDysonSelfDual_def]; by_cases h1 : (β : ℕ) = 1
  · simp only [h1, ↓reduceIte]
    exact hU.inter (isClosed_eq continuous_id.matrix_transpose continuous_id)
  · by_cases h4 : (β : ℕ) = 4
    · simp only [h4, ↓reduceIte]
      exact hU.inter (isClosed_eq continuous_id.matrix_transpose
        ((continuous_const.mul continuous_id).mul continuous_const))
    · simp only [h1, h4, ↓reduceIte, and_true]; exact hU

theorem isCompact_circularEnsemble (β : DysonIndex) (N : ℕ) : IsCompact (CircularEnsemble β N) :=
  isCompact_of_closed_subset_unitary (isClosed_circularEnsemble β N)
    fun _ hA ↦ (CircularEnsemble_def β N ▸ hA).1

instance instCompactSpaceCircularEnsemble (β : DysonIndex) (N : ℕ) :
    CompactSpace (CircularEnsemble β N) :=
  isCompact_iff_compactSpace.mp (isCompact_circularEnsemble β N)

end DysonUnitary

/-! ### Section 4: Signed Unit-Circle Vandermonde Factorization -/

/-- The signed unit-circle Vandermonde product
$$\prod_{1 \le n < m \le d} \bigl(\mathrm{sgn}(\varphi_n - \varphi_m)
  (e^{i\varphi_n} - e^{i\varphi_m})\bigr)^{4/\beta}.$$ -/
def signedUnitCircleVandermonde (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ) : ℂ :=
  ∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
    ((if φ m < φ n then (1 : ℂ) else -1) *
      (Complex.exp (Complex.I * φ n) - Complex.exp (Complex.I * φ m))) ^ (4 / (β : ℕ))

theorem signedUnitCircleVandermonde_def (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ) :
    signedUnitCircleVandermonde β d φ =
      ∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
        ((if φ m < φ n then (1 : ℂ) else -1) *
          (Complex.exp (Complex.I * φ n) - Complex.exp (Complex.I * φ m))) ^ (4 / (β : ℕ)) := by
  rfl

@[simp] theorem signedUnitCircleVandermonde_zero (β : DysonIndex) (φ : Fin 0 → ℝ) :
    signedUnitCircleVandermonde β 0 φ = 1 := by simp [signedUnitCircleVandermonde_def]

@[simp] theorem signedUnitCircleVandermonde_one (β : DysonIndex) (φ : Fin 1 → ℝ) :
    signedUnitCircleVandermonde β 1 φ = 1 := by simp [signedUnitCircleVandermonde_def]

private lemma exp_sub_exp_eq_two_mul_I_mul_sin (x y : ℝ) :
    Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      2 * Complex.I * Complex.exp (Complex.I * ((x + y : ℝ) / 2 : ℝ)) *
        (Real.sin ((x - y) / 2) : ℂ) := by
  have hsin : (Real.sin ((x - y) / 2) : ℂ) =
      (Complex.exp (((x - y : ℝ) / 2 : ℝ) * Complex.I) -
        Complex.exp (-(((x - y : ℝ) / 2 : ℝ) * Complex.I))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]; field_simp [Complex.I_ne_zero]; push_cast
    rw [Complex.I_sq]; ring
  have h1 : Complex.I * (x : ℂ) =
      Complex.I * (((x + y : ℝ) / 2 : ℝ) : ℂ) + (((x - y : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : Complex.I * (y : ℂ) =
      Complex.I * (((x + y : ℝ) / 2 : ℝ) : ℂ) - (((x - y : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsin, h1, h2, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
  have hne : Complex.exp ((((x - y : ℝ) / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hne, Complex.I_ne_zero]

private lemma signed_sin_eq_abs_sin {x y : ℝ} (hxy : |x - y| ≤ 2 * Real.pi) :
    (if y < x then (1 : ℂ) else -1) * (Real.sin ((x - y) / 2) : ℂ) =
      ((|Real.sin ((x - y) / 2)| : ℝ) : ℂ) := by
  rw [abs_sub_le_iff] at hxy
  split_ifs with hlt
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)), one_mul]
  · have hle : x ≤ y := le_of_not_gt hlt
    have hnn : 0 ≤ Real.sin ((y - x) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [show Real.sin ((x - y) / 2) = -Real.sin ((y - x) / 2) by
      rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg],
      abs_neg, abs_of_nonneg hnn]
    push_cast; ring

private lemma sum_Ioi_add_eq_mul_sum (d : ℕ) (φ : Fin d → ℝ) :
    ∑ n : Fin d, ∑ m ∈ Finset.Ioi n, (φ n + φ m) = ((d : ℝ) - 1) * ∑ n : Fin d, φ n := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hswap : (∑ n : Fin d, ∑ m ∈ Finset.Ioi n, φ m) =
      ∑ m : Fin d, ((Finset.Iio m).card : ℝ) * φ m := by
    have hA : (∑ n : Fin d, ∑ m ∈ Finset.Ioi n, φ m) =
        ∑ n : Fin d, ∑ m : Fin d, if n < m then φ m else 0 :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [show Finset.Ioi n = Finset.univ.filter (fun m : Fin d ↦ n < m) by ext; simp,
          Finset.sum_filter]
    have hB : (∑ m : Fin d, ∑ _n : Fin d, if _n < m then φ m else 0) =
        ∑ m : Fin d, ((Finset.Iio m).card : ℝ) * φ m :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [show ∑ _n : Fin d, (if _n < m then φ m else 0) =
            ∑ _n ∈ Finset.univ.filter (fun n : Fin d ↦ n < m), φ m from
            (Finset.sum_filter _ _).symm,
          show Finset.univ.filter (fun n : Fin d ↦ n < m) = Finset.Iio m by ext; simp,
          Finset.sum_const, nsmul_eq_mul]
    rw [hA, Finset.sum_comm, hB]
  rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fin.card_Ioi n, Fin.card_Iio n]
  have hn : (n.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast n.isLt
  have h1d : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le n.1) n.isLt)
  rw [Nat.cast_sub (by omega), Nat.cast_sub h1d, Nat.cast_one]; ring

/-- Exact trigonometric phase-modulus factorization of `signedUnitCircleVandermonde`. -/
theorem signedUnitCircleVandermonde_eq (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ)
    (hφ : ∀ n m : Fin d, |φ n - φ m| ≤ 2 * Real.pi) :
    signedUnitCircleVandermonde β d φ =
      Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) *
        Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
        ∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
          ((2 * |Real.sin ((φ n - φ m) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℕ)) := by
  rw [signedUnitCircleVandermonde_def]
  set k : ℕ := 4 / (β : ℕ)
  have hterm : ∀ n : Fin d, ∀ m ∈ Finset.Ioi n,
      ((if φ m < φ n then (1 : ℂ) else -1) *
        (Complex.exp (Complex.I * φ n) - Complex.exp (Complex.I * φ m))) ^ k =
      Complex.I ^ k * Complex.exp (Complex.I * (2 / (β : ℂ)) * ((φ n + φ m : ℝ) : ℂ)) *
        ((2 * |Real.sin ((φ n - φ m) / 2)| : ℝ) : ℂ) ^ k := by
    intro n m _
    rw [exp_sub_exp_eq_two_mul_I_mul_sin (φ n) (φ m)]
    have hre : (if φ m < φ n then (1 : ℂ) else -1) *
        (2 * Complex.I * Complex.exp (Complex.I * (((φ n + φ m : ℝ) / 2 : ℝ) : ℂ)) *
          (Real.sin ((φ n - φ m) / 2) : ℂ)) =
        Complex.I * Complex.exp (Complex.I * (((φ n + φ m : ℝ) / 2 : ℝ) : ℂ)) *
          ((2 * |Real.sin ((φ n - φ m) / 2)| : ℝ) : ℂ) := by
      have hs := signed_sin_eq_abs_sin (hφ n m)
      calc (if φ m < φ n then (1 : ℂ) else -1) *
            (2 * Complex.I * Complex.exp (Complex.I * (((φ n + φ m : ℝ) / 2 : ℝ) : ℂ)) *
              (Real.sin ((φ n - φ m) / 2) : ℂ))
          = 2 * Complex.I * Complex.exp (Complex.I * (((φ n + φ m : ℝ) / 2 : ℝ) : ℂ)) *
              ((if φ m < φ n then (1 : ℂ) else -1) * (Real.sin ((φ n - φ m) / 2) : ℂ)) := by ring
        _ = Complex.I * Complex.exp (Complex.I * (((φ n + φ m : ℝ) / 2 : ℝ) : ℂ)) *
              ((2 * |Real.sin ((φ n - φ m) / 2)| : ℝ) : ℂ) := by rw [hs]; push_cast; ring
    have hk : (k : ℂ) = 4 / (β : ℂ) := by rcases β with ⟨β, rfl | rfl | rfl⟩ <;> norm_num [k]
    rw [hre, mul_pow, mul_pow, ← Complex.exp_nat_mul]; congr 2; rw [hk]; congr 1; push_cast; ring
  have hprod_eq :
      (∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
        ((if φ m < φ n then (1 : ℂ) else -1) *
          (Complex.exp (Complex.I * φ n) - Complex.exp (Complex.I * φ m))) ^ k) =
      (∏ n : Fin d, ∏ _m ∈ Finset.Ioi n, Complex.I ^ k) *
        (∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
          Complex.exp (Complex.I * (2 / (β : ℂ)) * ((φ n + φ m : ℝ) : ℂ))) *
        (∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
          ((2 * |Real.sin ((φ n - φ m) / 2)| : ℝ) : ℂ) ^ k) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun m hm ↦ hterm n m hm
  rw [hprod_eq]; congr 2
  · have hI : (∏ n : Fin d, ∏ _m ∈ Finset.Ioi n, Complex.I ^ k) =
        Complex.I ^ (k * (d * (d - 1) / 2)) := by
      simp_rw [Finset.prod_const]; rw [Finset.prod_pow_eq_pow_sum, sum_Ioi_one_eq, ← pow_mul]
    rw [hI]; congr 1
    obtain ⟨m, hm⟩ : 2 ∣ d * (d - 1) := by
      cases d with
      | zero => simp
      | succ j => simpa [mul_comm] using (Nat.even_mul_succ_self j).two_dvd
    rw [mul_assoc 2 d (d - 1), hm]
    rcases β.eq_cases with rfl | rfl | rfl <;> simp [k] <;> omega
  · simp_rw [← Complex.exp_sum, ← Finset.mul_sum]; congr 1
    have hr := congrArg ((↑) : ℝ → ℂ) (sum_Ioi_add_eq_mul_sum d φ)
    push_cast at hr ⊢; rw [hr]; ring

/-- Specialization of `signedUnitCircleVandermonde_eq` to angles $\varphi_n \in [0, 2\pi]$. -/
theorem signedUnitCircleVandermonde_eq_of_mem_Icc (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ)
    (hφ : ∀ n : Fin d, φ n ∈ Set.Icc 0 (2 * Real.pi)) :
    signedUnitCircleVandermonde β d φ =
      Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) *
        Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
        ∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
          ((2 * |Real.sin ((φ n - φ m) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℕ)) :=
  signedUnitCircleVandermonde_eq β d φ fun n m ↦
    abs_sub_le_iff.mpr ⟨by linarith [(hφ n).2, (hφ m).1], by linarith [(hφ m).2, (hφ n).1]⟩

end ProbabilityTheory

end
