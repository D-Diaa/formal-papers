module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
# The Lorentz Group $\mathrm{SO}(n, 1)$ and Lie Algebra $\mathfrak{so}(n, 1)$

This module defines the Lorentz bilinear form $J_n = \mathrm{diag}(I_n, -1)$ on
$\mathrm{Fin}\,n \oplus \mathrm{Unit}$, the special orthogonal Lorentz group
$\mathrm{SO}(n, 1; R) \le \mathrm{SL}_{n+1}(R)$, its Lie algebra
$\mathfrak{so}(n, 1; R) = \mathfrak{so}'(\mathrm{Fin}\,n, \mathrm{Unit}; R)$, the Cartan
decomposition $\mathfrak{so}(n, 1; R) = \mathfrak{l} \oplus \mathfrak{p}$ into compact rotations
$\mathfrak{l} \simeq \mathfrak{so}(n; R)$ and Lorentz boosts $\mathfrak{p} \simeq R^n$, explicit
basis elements $Y_k$ and $\Theta_{ij}$, their commutation relations, and the exact dimension formula
$\dim_K \mathfrak{so}(n, 1; K) = n (n + 1) / 2$.

## Main definitions

- `PaperLib.LieAlgebra.lorentzForm`: the indefinite Gram matrix $J_n = \mathrm{diag}(I_n, -1)$ on
  `Fin n ⊕ Unit`, definitionally equal to
  `LieAlgebra.Orthogonal.indefiniteDiagonal (Fin n) Unit R`.
- `PaperLib.LieAlgebra.lorentzGroup`: the subgroup $\mathrm{SO}(n, 1; R) \le
  \mathrm{SL}(\mathrm{Fin}\,n \oplus \mathrm{Unit}, R)$ preserving $J_n$ via
  $g^{\mathsf{T}} J_n g = J_n$.
- `PaperLib.LieAlgebra.lorentzLieAlgebra`: the Lie subalgebra $\mathfrak{so}(n, 1; R)$ of
  `Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R`, coinciding with `LieAlgebra.Orthogonal.so'`.
- `PaperLib.LieAlgebra.lorentzCompactSubalgebra`, `PaperLib.LieAlgebra.lorentzBoostSubspace`: the
  compact subalgebra $\mathfrak{l}$ and boost subspace $\mathfrak{p}$ in the Cartan decomposition.
- `PaperLib.LieAlgebra.lorentzCompactEquivSo`: Lie algebra equivalence
  $\mathfrak{l} \simeq_{\mathrm{Lie}} \mathfrak{so}(n; R)$.
- `PaperLib.LieAlgebra.lorentzBoostEquiv`: linear equivalence $\mathfrak{p} \simeq_R R^n$.
- `PaperLib.LieAlgebra.lorentzCartanEquiv`: linear equivalence
  $\mathfrak{so}(n, 1; R) \simeq_R \mathfrak{l} \times \mathfrak{p}$ realizing the Cartan
  decomposition.
- `PaperLib.LieAlgebra.lorentzBoostGen` ($Y_k$) and `PaperLib.LieAlgebra.lorentzRotGen`
  ($\Theta_{ij}$): standard generators of $\mathfrak{so}(n, 1; R)$.
- `PaperLib.LieAlgebra.StrictUpperPair`: index structure for strictly upper-triangular pairs
  $(i, j)$ with $i < j$.
- `PaperLib.LieAlgebra.lorentzBasis`: explicit basis $\{Y_k\} \cup \{\Theta_{ij}\}_{i < j}$ of
  $\mathfrak{so}(n, 1; R)$ over a commutative ring with `Invertible (2 : R)`.

## Main results

- `PaperLib.LieAlgebra.mem_lorentzGroup_iff_inv`,
  `PaperLib.LieAlgebra.mem_lorentzLieAlgebra_iff_conj`,
  `PaperLib.LieAlgebra.mem_lorentzLieAlgebra_fromBlocks_iff`: conjugation and block-matrix
  characterizations of $\mathrm{SO}(n, 1; R)$ and $\mathfrak{so}(n, 1; R)$.
- `PaperLib.LieAlgebra.trace_eq_zero_of_mem_lorentzLieAlgebra`: every element of
  $\mathfrak{so}(n, 1; R)$ is traceless when `2` is invertible.
- `PaperLib.LieAlgebra.lie_mem_lorentzBoost_of_compact_boost`,
  `PaperLib.LieAlgebra.lie_mem_lorentzCompact_of_boost`,
  `PaperLib.LieAlgebra.isCompl_lorentzCompact_lorentzBoost`: Cartan bracket relations
  $[\mathfrak{l}, \mathfrak{p}] \subseteq \mathfrak{p}$,
  $[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{l}$, and direct-sum splitting
  $\mathfrak{so}(n, 1; R) = \mathfrak{l} \oplus \mathfrak{p}$.
- `PaperLib.LieAlgebra.lie_lorentzBoostGen`,
  `PaperLib.LieAlgebra.lie_lorentzRotGen_lorentzBoostGen`,
  `PaperLib.LieAlgebra.lie_lorentzRotGen`: explicit commutation relations for $Y_k$ and
  $\Theta_{ij}$.
- `PaperLib.LieAlgebra.finrank_lorentzLieAlgebra`: exact dimension formula
  $\dim_R \mathfrak{so}(n, 1; R) = n(n + 1)/2$ under `[StrongRankCondition R]` and
  `[Invertible (2 : R)]`.

## References

- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, Boston, 2002. ISBN: 9780817642594.
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 222, Springer, Cham, 2015. DOI: 10.1007/978-3-319-13467-3.
-/

public section

open Matrix

namespace PaperLib.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. The Lorentz bilinear form, group, and Lie algebra -/

section BasicDefs

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The Lorentz signature Gram matrix $J_n = \mathrm{diag}(I_n, -1)$ on `Fin n ⊕ Unit`. -/
@[expose]
def lorentzForm : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
  LieAlgebra.Orthogonal.indefiniteDiagonal (Fin n) Unit R

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzForm`. -/
theorem lorentzForm_def :
    lorentzForm n R = LieAlgebra.Orthogonal.indefiniteDiagonal (Fin n) Unit R :=
  rfl

@[simp, grind =]
theorem lorentzForm_apply_inl_inl (i j : Fin n) :
    lorentzForm n R (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [lorentzForm, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal]

@[simp, grind =]
theorem lorentzForm_apply_inl_inr (i : Fin n) (u : Unit) :
    lorentzForm n R (Sum.inl i) (Sum.inr u) = 0 := by
  simp [lorentzForm, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal]

@[simp, grind =]
theorem lorentzForm_apply_inr_inl (u : Unit) (j : Fin n) :
    lorentzForm n R (Sum.inr u) (Sum.inl j) = 0 := by
  simp [lorentzForm, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal]

@[simp, grind =]
theorem lorentzForm_apply_inr_inr (u v : Unit) :
    lorentzForm n R (Sum.inr u) (Sum.inr v) = -1 := by
  cases u; cases v
  simp [lorentzForm, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal]

@[simp, grind =]
theorem lorentzForm_transpose : (lorentzForm n R)ᵀ = lorentzForm n R := by
  ext x y
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [eq_comm]

@[simp, grind =]
theorem lorentzForm_mul_self : lorentzForm n R * lorentzForm n R = 1 := by
  ext x y
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]

theorem lorentzForm_eq_fromBlocks :
    lorentzForm n R = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 (-1) := by
  ext x y
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

/-- The special orthogonal Lorentz group $\mathrm{SO}(n, 1; R) \le
\mathrm{SL}(\mathrm{Fin}\,n \oplus \mathrm{Unit}, R)$ of matrices preserving the Lorentz form
$J_n = \mathrm{diag}(I_n, -1)$, equivalently $g^{\mathsf{T}} J_n g = J_n$. -/
@[expose]
def lorentzGroup : Subgroup (Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R) where
  carrier := {g | g.1ᵀ * lorentzForm n R * g.1 = lorentzForm n R}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have hg' : g.1ᵀ * lorentzForm n R * g.1 = lorentzForm n R := hg
    have hh' : h.1ᵀ * lorentzForm n R * h.1 = lorentzForm n R := hh
    change (g.1 * h.1)ᵀ * lorentzForm n R * (g.1 * h.1) = lorentzForm n R
    calc (g.1 * h.1)ᵀ * lorentzForm n R * (g.1 * h.1)
        = h.1ᵀ * (g.1ᵀ * lorentzForm n R * g.1) * h.1 := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = h.1ᵀ * lorentzForm n R * h.1 := by rw [hg']
      _ = lorentzForm n R := hh'
  inv_mem' {g} hg := by
    have hg' : g.1ᵀ * lorentzForm n R * g.1 = lorentzForm n R := hg
    change (g⁻¹).1ᵀ * lorentzForm n R * (g⁻¹).1 = lorentzForm n R
    have hmul : g.1 * (g⁻¹).1 = 1 := by
      have h := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R ↦ x.1)
        (mul_inv_cancel g)
      exact h
    have htmul : (g⁻¹).1ᵀ * g.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    calc (g⁻¹).1ᵀ * lorentzForm n R * (g⁻¹).1
        = (g⁻¹).1ᵀ * (g.1ᵀ * lorentzForm n R * g.1) * (g⁻¹).1 := by rw [hg']
      _ = ((g⁻¹).1ᵀ * g.1ᵀ) * lorentzForm n R * (g.1 * (g⁻¹).1) := by
          simp only [Matrix.mul_assoc]
      _ = lorentzForm n R := by rw [htmul, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzGroup`. -/
theorem lorentzGroup_def :
    (lorentzGroup n R : Set (Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R)) =
      {g | g.1ᵀ * lorentzForm n R * g.1 = lorentzForm n R} :=
  rfl

@[simp, grind =]
theorem mem_lorentzGroup_iff (g : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R) :
    g ∈ lorentzGroup n R ↔ g.1ᵀ * lorentzForm n R * g.1 = lorentzForm n R :=
  Iff.rfl

/-- Equivalent characterization of $\mathrm{SO}(n, 1; R)$ via $J_n g^{\mathsf{T}} J_n = g^{-1}$. -/
theorem mem_lorentzGroup_iff_inv (g : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R) :
    g ∈ lorentzGroup n R ↔ lorentzForm n R * g.1ᵀ * lorentzForm n R = (g⁻¹).1 := by
  have hmul : g.1 * (g⁻¹).1 = 1 :=
    congrArg (fun x : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R ↦ x.1) (mul_inv_cancel g)
  have hmul' : (g⁻¹).1 * g.1 = 1 :=
    congrArg (fun x : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R ↦ x.1) (inv_mul_cancel g)
  rw [mem_lorentzGroup_iff]
  constructor
  · intro hg
    calc lorentzForm n R * g.1ᵀ * lorentzForm n R
        = lorentzForm n R * g.1ᵀ * lorentzForm n R * (g.1 * (g⁻¹).1) := by
          rw [hmul, Matrix.mul_one]
      _ = lorentzForm n R * (g.1ᵀ * lorentzForm n R * g.1) * (g⁻¹).1 := by
          simp only [Matrix.mul_assoc]
      _ = (lorentzForm n R * lorentzForm n R) * (g⁻¹).1 := by rw [hg, Matrix.mul_assoc]
      _ = (g⁻¹).1 := by rw [lorentzForm_mul_self, Matrix.one_mul]
  · intro hinv
    calc g.1ᵀ * lorentzForm n R * g.1
        = (lorentzForm n R * lorentzForm n R) * (g.1ᵀ * lorentzForm n R * g.1) := by
          rw [lorentzForm_mul_self, Matrix.one_mul]
      _ = lorentzForm n R * ((lorentzForm n R * g.1ᵀ * lorentzForm n R) * g.1) := by
          simp only [Matrix.mul_assoc]
      _ = lorentzForm n R * 1 := by rw [hinv, hmul']
      _ = lorentzForm n R := Matrix.mul_one _

/-- The Lorentz Lie algebra $\mathfrak{so}(n, 1; R) = \mathfrak{so}'(\mathrm{Fin}\,n,
\mathrm{Unit}; R)$, consisting of matrices $X$ satisfying $X^{\mathsf{T}} J_n + J_n X = 0$. -/
@[expose]
def lorentzLieAlgebra : LieSubalgebra R (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) :=
  LieAlgebra.Orthogonal.so' (Fin n) Unit R

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzLieAlgebra`. -/
theorem lorentzLieAlgebra_def :
    lorentzLieAlgebra n R = LieAlgebra.Orthogonal.so' (Fin n) Unit R :=
  rfl

@[simp, grind =]
theorem mem_lorentzLieAlgebra_iff (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) :
    X ∈ lorentzLieAlgebra n R ↔ Xᵀ * lorentzForm n R + lorentzForm n R * X = 0 := by
  rw [lorentzLieAlgebra, LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    lorentzForm_def, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

/-- Equivalent characterization of $\mathfrak{so}(n, 1; R)$ via $J_n X^{\mathsf{T}} J_n = -X$. -/
theorem mem_lorentzLieAlgebra_iff_conj (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) :
    X ∈ lorentzLieAlgebra n R ↔ lorentzForm n R * Xᵀ * lorentzForm n R = -X := by
  rw [mem_lorentzLieAlgebra_iff]
  constructor
  · intro h
    have h' : lorentzForm n R * Xᵀ * lorentzForm n R + X = 0 := by
      have := congrArg (fun M ↦ lorentzForm n R * M) h
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, lorentzForm_mul_self, Matrix.one_mul,
        Matrix.mul_zero] at this
      exact this
    exact eq_neg_of_add_eq_zero_left h'
  · intro h
    have h' := congrArg (fun M ↦ lorentzForm n R * M) h
    simp only [← Matrix.mul_assoc, lorentzForm_mul_self, Matrix.one_mul, Matrix.mul_neg] at h'
    rw [h', neg_add_cancel]

/-- Entrywise characterization of membership in $\mathfrak{so}(n, 1; R)$. -/
theorem mem_lorentzLieAlgebra_iff_entries (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) :
    X ∈ lorentzLieAlgebra n R ↔
      (∀ i j : Fin n, X (Sum.inl j) (Sum.inl i) + X (Sum.inl i) (Sum.inl j) = 0) ∧
      (∀ i : Fin n, X (Sum.inr ()) (Sum.inl i) = X (Sum.inl i) (Sum.inr ())) ∧
      (X (Sum.inr ()) (Sum.inr ()) + X (Sum.inr ()) (Sum.inr ()) = 0) := by
  rw [mem_lorentzLieAlgebra_iff]
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
      simpa [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type] using hij
    · have hi := congrFun (congrFun h (Sum.inl i)) (Sum.inr ())
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
        lorentzForm_apply_inl_inr, mul_zero, Finset.sum_const_zero, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, lorentzForm_apply_inr_inr, mul_neg, mul_one,
        zero_add, lorentzForm_apply_inl_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, add_zero, Matrix.zero_apply] at hi
      exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hi)).symm
    · have hu := congrFun (congrFun h (Sum.inr ())) (Sum.inr ())
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
        lorentzForm_apply_inl_inr, mul_zero, Finset.sum_const_zero, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, lorentzForm_apply_inr_inr, mul_neg, mul_one,
        zero_add, lorentzForm_apply_inr_inl, neg_mul, one_mul, Matrix.zero_apply] at hu
      have hneg := congrArg Neg.neg hu
      simpa [neg_add, neg_neg] using hneg
  · rintro ⟨hso, hoff, hbot⟩
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · simpa [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type] using hso i j
    · simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, hoff i]
    · simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, hoff j]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
        lorentzForm_apply_inl_inr, mul_zero, Finset.sum_const_zero, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, lorentzForm_apply_inr_inr, mul_neg, mul_one,
        zero_add, lorentzForm_apply_inr_inl, neg_mul, one_mul, zero_mul, Matrix.zero_apply]
      rw [← neg_add, hbot, neg_zero]

/-- Every matrix in $\mathfrak{so}(n, 1; R)$ has zero diagonal entries when `2` is invertible. -/
theorem diag_eq_zero_of_mem_lorentzLieAlgebra [Invertible (2 : R)]
    {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R} (hX : X ∈ lorentzLieAlgebra n R)
    (x : Fin n ⊕ Unit) : X x x = 0 := by
  have h := (mem_lorentzLieAlgebra_iff_entries n R X).mp hX
  have htwo : ∀ a : R, a + a = 0 → a = 0 := fun a ha ↦ by
    have h2 : (2 : R) * a = 0 := by rw [two_mul]; exact ha
    have := congrArg (fun r ↦ (⅟(2 : R)) * r) h2
    simpa [← mul_assoc] using this
  rcases x with i | ⟨⟩
  · exact htwo _ (h.1 i i)
  · exact htwo _ h.2.2

/-- Every matrix in $\mathfrak{so}(n, 1; R)$ is traceless when `2` is invertible. -/
theorem trace_eq_zero_of_mem_lorentzLieAlgebra [Invertible (2 : R)]
    {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R} (hX : X ∈ lorentzLieAlgebra n R) :
    Matrix.trace X = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun x _ ↦ diag_eq_zero_of_mem_lorentzLieAlgebra n R hX x

/-- Block-matrix membership characterization of $\mathfrak{so}(n, 1; R)$ when `2` is invertible. -/
theorem mem_lorentzLieAlgebra_fromBlocks_iff [Invertible (2 : R)]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) Unit R)
    (C : Matrix Unit (Fin n) R) (D : Matrix Unit Unit R) :
    Matrix.fromBlocks A B C D ∈ lorentzLieAlgebra n R ↔
      A ∈ LieAlgebra.Orthogonal.so (Fin n) R ∧ C = Bᵀ ∧ D = 0 := by
  rw [mem_lorentzLieAlgebra_iff_entries, LieAlgebra.Orthogonal.mem_so]
  have htwo : ∀ a : R, a + a = 0 → a = 0 := fun a ha ↦ by
    have h2 : (2 : R) * a = 0 := by rw [two_mul]; exact ha
    have := congrArg (fun r ↦ (⅟(2 : R)) * r) h2
    simpa [← mul_assoc] using this
  constructor
  · rintro ⟨hA, hBC, hD⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      exact eq_neg_of_add_eq_zero_left (hA i j)
    · ext ⟨⟩ i
      exact hBC i
    · ext ⟨⟩ ⟨⟩
      exact htwo _ hD
  · rintro ⟨hA, rfl, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ rfl, by simp⟩
    simp only [Matrix.fromBlocks_apply₁₁]
    have := congrFun (congrFun hA i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this, neg_add_cancel]

end BasicDefs

/-! ### 2. Cartan decomposition $\mathfrak{so}(n, 1) = \mathfrak{l} \oplus \mathfrak{p}$ -/

section CartanDecomposition

variable (n : ℕ) (R : Type*) [CommRing R]

/-- Embedding of $\mathfrak{so}(n; R)$ into $\mathfrak{so}(n, 1; R)$ as the top-left $n \times n$
block. -/
@[expose]
def lorentzCompactEmbed :
    LieAlgebra.Orthogonal.so (Fin n) R →ₗ⁅R⁆ lorentzLieAlgebra n R where
  toFun A :=
    ⟨Matrix.fromBlocks (A : Matrix (Fin n) (Fin n) R) 0 0 0, by
      rw [mem_lorentzLieAlgebra_iff_entries]
      refine ⟨fun i j ↦ ?_, fun _ ↦ rfl, by simp⟩
      have hA := (LieAlgebra.Orthogonal.mem_so (Fin n) R A).mp A.2
      have hij := congrFun (congrFun hA i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
      simpa [Matrix.fromBlocks] using congrArg (· + (A : Matrix (Fin n) (Fin n) R) i j) hij⟩
  map_add' A B := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.fromBlocks]
  map_smul' r A := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.fromBlocks]
  map_lie' {A B} := by
    ext x y
    have hmul :
        (Matrix.fromBlocks (A.1 * B.1 - B.1 * A.1) (0 : Matrix (Fin n) Unit R) 0 0 :
          Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) =
        Matrix.fromBlocks A.1 0 0 0 * Matrix.fromBlocks B.1 0 0 0 -
          Matrix.fromBlocks B.1 0 0 0 * Matrix.fromBlocks A.1 0 0 0 := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext u v
      rcases u with i | ⟨⟩ <;> rcases v with j | ⟨⟩ <;> simp
    exact congrFun (congrFun hmul x) y

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzCompactEmbed`. -/
theorem lorentzCompactEmbed_def (A : LieAlgebra.Orthogonal.so (Fin n) R) :
    (lorentzCompactEmbed n R A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) =
      Matrix.fromBlocks (A : Matrix (Fin n) (Fin n) R) 0 0 0 :=
  rfl

@[simp, grind =]
theorem lorentzCompactEmbed_apply_inl_inl (A : LieAlgebra.Orthogonal.so (Fin n) R)
    (i j : Fin n) :
    (lorentzCompactEmbed n R A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inl j) =
      (A : Matrix (Fin n) (Fin n) R) i j :=
  rfl

@[simp, grind =]
theorem lorentzCompactEmbed_apply_inl_inr (A : LieAlgebra.Orthogonal.so (Fin n) R)
    (i : Fin n) (u : Unit) :
    (lorentzCompactEmbed n R A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inr u) =
      0 :=
  rfl

@[simp, grind =]
theorem lorentzCompactEmbed_apply_inr_inl (A : LieAlgebra.Orthogonal.so (Fin n) R)
    (u : Unit) (j : Fin n) :
    (lorentzCompactEmbed n R A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inl j) =
      0 :=
  rfl

@[simp, grind =]
theorem lorentzCompactEmbed_apply_inr_inr (A : LieAlgebra.Orthogonal.so (Fin n) R)
    (u v : Unit) :
    (lorentzCompactEmbed n R A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inr v) =
      0 :=
  rfl

/-- The compact subalgebra $\mathfrak{l} \le \mathfrak{so}(n, 1; R)$ consisting of block-diagonal
skew-symmetric matrices with zero boost components. -/
@[expose]
def lorentzCompactSubalgebra : LieSubalgebra R (lorentzLieAlgebra n R) :=
  (lorentzCompactEmbed n R).range

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzCompactSubalgebra`. -/
theorem lorentzCompactSubalgebra_def :
    lorentzCompactSubalgebra n R = (lorentzCompactEmbed n R).range :=
  rfl

@[grind =]
theorem mem_lorentzCompactSubalgebra_iff [Invertible (2 : R)] (X : lorentzLieAlgebra n R) :
    X ∈ lorentzCompactSubalgebra n R ↔
      ∀ i : Fin n, (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inr ()) = 0 := by
  rw [lorentzCompactSubalgebra, LieHom.mem_range]
  constructor
  · rintro ⟨A, rfl⟩ i
    rfl
  · intro h
    have hX := (mem_lorentzLieAlgebra_iff_entries n R X.1).mp X.2
    have hA : Matrix.toBlocks₁₁ X.1 ∈ LieAlgebra.Orthogonal.so (Fin n) R := by
      rw [LieAlgebra.Orthogonal.mem_so]
      ext i j
      exact eq_neg_of_add_eq_zero_left (hX.1 i j)
    refine ⟨⟨Matrix.toBlocks₁₁ X.1, hA⟩, ?_⟩
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · rfl
    · simpa using (h i).symm
    · simpa [hX.2.1 j] using (h j).symm
    · simpa using (diag_eq_zero_of_mem_lorentzLieAlgebra n R X.2 (Sum.inr ())).symm

/-- Lie algebra equivalence $\mathfrak{l} \simeq_{\mathrm{Lie}} \mathfrak{so}(n; R)$. -/
@[expose]
noncomputable def lorentzCompactEquivSo :
    lorentzCompactSubalgebra n R ≃ₗ⁅R⁆ LieAlgebra.Orthogonal.so (Fin n) R :=
  (LieEquiv.ofInjective (lorentzCompactEmbed n R) fun A B hAB ↦ by
    ext i j
    exact congrFun (congrFun (congrArg Subtype.val hAB) (Sum.inl i)) (Sum.inl j)).symm

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzCompactEquivSo` inverse. -/
theorem lorentzCompactEquivSo_symm_apply (A : LieAlgebra.Orthogonal.so (Fin n) R) :
    ((lorentzCompactEquivSo n R).symm A : lorentzLieAlgebra n R) = lorentzCompactEmbed n R A :=
  rfl

@[simp, grind =]
theorem lorentzCompactEquivSo_apply_entry (X : lorentzCompactSubalgebra n R) (i j : Fin n) :
    ((lorentzCompactEquivSo n R X : LieAlgebra.Orthogonal.so (Fin n) R) :
        Matrix (Fin n) (Fin n) R) i j =
      ((X : lorentzLieAlgebra n R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)
        (Sum.inl i) (Sum.inl j) := by
  have h := (lorentzCompactEquivSo n R).symm_apply_apply X
  exact congrFun (congrFun (congrArg (fun Y : lorentzCompactSubalgebra n R ↦
    (Y.1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)) h) (Sum.inl i)) (Sum.inl j)

/-- Linear map sending a vector $p \in R^n$ to the Lorentz boost matrix
$\begin{pmatrix} 0 & p \\ p^{\mathsf{T}} & 0 \end{pmatrix} \in \mathfrak{so}(n, 1; R)$. -/
@[expose]
def lorentzBoostMap : (Fin n → R) →ₗ[R] lorentzLieAlgebra n R where
  toFun p :=
    ⟨Matrix.fromBlocks 0 (Matrix.of fun i _ ↦ p i) (Matrix.of fun _ j ↦ p j) 0, by
      rw [mem_lorentzLieAlgebra_iff_entries]
      exact ⟨fun _ _ ↦ by simp, fun _ ↦ rfl, by simp⟩⟩
  map_add' p q := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.fromBlocks]
  map_smul' r p := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.fromBlocks]

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzBoostMap`. -/
theorem lorentzBoostMap_def (p : Fin n → R) :
    (lorentzBoostMap n R p : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) =
      Matrix.fromBlocks 0 (Matrix.of fun i _ ↦ p i) (Matrix.of fun _ j ↦ p j) 0 :=
  rfl

@[simp, grind =]
theorem lorentzBoostMap_apply_inl_inl (p : Fin n → R) (i j : Fin n) :
    (lorentzBoostMap n R p : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inl j) =
      0 :=
  rfl

@[simp, grind =]
theorem lorentzBoostMap_apply_inl_inr (p : Fin n → R) (i : Fin n) (u : Unit) :
    (lorentzBoostMap n R p : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inr u) =
      p i :=
  rfl

@[simp, grind =]
theorem lorentzBoostMap_apply_inr_inl (p : Fin n → R) (u : Unit) (j : Fin n) :
    (lorentzBoostMap n R p : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inl j) =
      p j :=
  rfl

@[simp, grind =]
theorem lorentzBoostMap_apply_inr_inr (p : Fin n → R) (u v : Unit) :
    (lorentzBoostMap n R p : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inr v) =
      0 :=
  rfl

/-- The boost subspace $\mathfrak{p} \le \mathfrak{so}(n, 1; R)$ of symmetric off-diagonal Lorentz
matrices. -/
@[expose]
def lorentzBoostSubspace : Submodule R (lorentzLieAlgebra n R) :=
  LinearMap.range (lorentzBoostMap n R)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzBoostSubspace`. -/
theorem lorentzBoostSubspace_def :
    lorentzBoostSubspace n R = LinearMap.range (lorentzBoostMap n R) :=
  rfl

@[grind =]
theorem mem_lorentzBoostSubspace_iff [Invertible (2 : R)] (X : lorentzLieAlgebra n R) :
    X ∈ lorentzBoostSubspace n R ↔
      ∀ i j : Fin n,
        (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inl j) = 0 := by
  rw [lorentzBoostSubspace, LinearMap.mem_range]
  constructor
  · rintro ⟨p, rfl⟩ i j
    rfl
  · intro h
    have hX := (mem_lorentzLieAlgebra_iff_entries n R X.1).mp X.2
    refine ⟨fun i ↦ X.1 (Sum.inl i) (Sum.inr ()), ?_⟩
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · simpa using (h i j).symm
    · rfl
    · exact (hX.2.1 j).symm
    · simpa using (diag_eq_zero_of_mem_lorentzLieAlgebra n R X.2 (Sum.inr ())).symm

/-- Linear equivalence $\mathfrak{p} \simeq_R R^n$ identifying the boost subspace with $R^n$. -/
@[expose]
noncomputable def lorentzBoostEquiv : lorentzBoostSubspace n R ≃ₗ[R] (Fin n → R) :=
  (LinearEquiv.ofInjective (lorentzBoostMap n R) fun p q hpq ↦ by
    funext i
    exact congrFun (congrFun (congrArg Subtype.val hpq) (Sum.inl i)) (Sum.inr ())).symm

@[simp, grind =]
theorem lorentzBoostEquiv_symm_apply (p : Fin n → R) :
    ((lorentzBoostEquiv n R).symm p : lorentzLieAlgebra n R) = lorentzBoostMap n R p :=
  rfl

@[simp, grind =]
theorem lorentzBoostEquiv_apply (X : lorentzBoostSubspace n R) (i : Fin n) :
    lorentzBoostEquiv n R X i =
      ((X : lorentzLieAlgebra n R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)
        (Sum.inl i) (Sum.inr ()) := by
  have h := (lorentzBoostEquiv n R).symm_apply_apply X
  exact congrFun (congrFun (congrArg (fun Y : lorentzBoostSubspace n R ↦
    (Y.1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)) h) (Sum.inl i)) (Sum.inr ())

/-- Cartan relation $[\mathfrak{l}, \mathfrak{p}] \subseteq \mathfrak{p}$: the bracket of a compact
rotation and a boost is a boost, with $[\iota(A), \beta(p)] = \beta(A p)$. -/
theorem lie_lorentzCompactEmbed_lorentzBoostMap
    (A : LieAlgebra.Orthogonal.so (Fin n) R) (p : Fin n → R) :
    ⁅lorentzCompactEmbed n R A, lorentzBoostMap n R p⁆ =
      lorentzBoostMap n R (Matrix.mulVec (A : Matrix (Fin n) (Fin n) R) p) := by
  have hA := (LieAlgebra.Orthogonal.mem_so (Fin n) R A).mp A.2
  ext x y
  change ((lorentzCompactEmbed n R A).1 * (lorentzBoostMap n R p).1 -
    (lorentzBoostMap n R p).1 * (lorentzCompactEmbed n R A).1) x y = _
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      lorentzCompactEmbed_apply_inr_inl, zero_mul, Finset.sum_const_zero, Finset.univ_unique,
      PUnit.default_eq_unit, lorentzCompactEmbed_apply_inr_inr, add_zero,
      lorentzBoostMap_apply_inr_inl, lorentzCompactEmbed_apply_inl_inl,
      lorentzBoostMap_apply_inr_inr, mul_zero, zero_sub, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj := congrFun (congrFun hA j) k
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hkj
    rw [← mul_neg, mul_comm, hkj, neg_neg]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Cartan relation $[\mathfrak{l}, \mathfrak{p}] \subseteq \mathfrak{p}$ at the subspace level. -/
theorem lie_mem_lorentzBoost_of_compact_boost {X Y : lorentzLieAlgebra n R}
    (hX : X ∈ lorentzCompactSubalgebra n R) (hY : Y ∈ lorentzBoostSubspace n R) :
    ⁅X, Y⁆ ∈ lorentzBoostSubspace n R := by
  obtain ⟨A, rfl⟩ := (LieHom.mem_range (lorentzCompactEmbed n R) X).mp hX
  obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hY
  rw [lie_lorentzCompactEmbed_lorentzBoostMap]
  exact LinearMap.mem_range_self _ _

/-- Cartan relation $[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{l}$: the bracket of two
boosts is the skew-symmetric rotation matrix $p q^{\mathsf{T}} - q p^{\mathsf{T}}$. -/
theorem lie_lorentzBoostMap (p q : Fin n → R) :
    ⁅lorentzBoostMap n R p, lorentzBoostMap n R q⁆ =
      lorentzCompactEmbed n R
        ⟨Matrix.of fun i j ↦ p i * q j - q i * p j, by
          rw [LieAlgebra.Orthogonal.mem_so]
          ext i j
          simp [Matrix.of_apply, mul_comm]⟩ := by
  ext x y
  change ((lorentzBoostMap n R p).1 * (lorentzBoostMap n R q).1 -
    (lorentzBoostMap n R q).1 * (lorentzBoostMap n R p).1) x y = _
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, mul_comm]

/-- Cartan relation $[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{l}$ at the subspace level. -/
theorem lie_mem_lorentzCompact_of_boost {X Y : lorentzLieAlgebra n R}
    (hX : X ∈ lorentzBoostSubspace n R) (hY : Y ∈ lorentzBoostSubspace n R) :
    ⁅X, Y⁆ ∈ lorentzCompactSubalgebra n R := by
  obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hX
  obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hY
  rw [lie_lorentzBoostMap]
  exact (LieHom.mem_range (lorentzCompactEmbed n R) _).mpr ⟨_, rfl⟩

/-- The Cartan decomposition $\mathfrak{so}(n, 1; R) \simeq_R \mathfrak{l} \times \mathfrak{p}$ as
an explicit linear equivalence (when `2` is invertible). -/
@[expose]
def lorentzCartanEquiv [Invertible (2 : R)] :
    lorentzLieAlgebra n R ≃ₗ[R] lorentzCompactSubalgebra n R × lorentzBoostSubspace n R where
  toFun X :=
    (⟨lorentzCompactEmbed n R
        ⟨Matrix.toBlocks₁₁ X.1, by
          rw [LieAlgebra.Orthogonal.mem_so]
          ext i j
          exact eq_neg_of_add_eq_zero_left
            (((mem_lorentzLieAlgebra_iff_entries n R X.1).mp X.2).1 i j)⟩,
      (LieHom.mem_range (lorentzCompactEmbed n R) _).mpr ⟨_, rfl⟩⟩,
     ⟨lorentzBoostMap n R (fun i ↦ X.1 (Sum.inl i) (Sum.inr ())),
      LinearMap.mem_range_self _ _⟩)
  map_add' X Y := by
    ext x y <;> rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.toBlocks₁₁]
  map_smul' r X := by
    ext x y <;> rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.toBlocks₁₁]
  invFun P := P.1.1 + P.2.1
  left_inv X := by
    have hX := (mem_lorentzLieAlgebra_iff_entries n R X.1).mp X.2
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · simp [Matrix.toBlocks₁₁]
    · simp
    · simp [hX.2.1 j]
    · simpa using (diag_eq_zero_of_mem_lorentzLieAlgebra n R X.2 (Sum.inr ())).symm
  right_inv P := by
    rcases P with ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩
    obtain ⟨A, rfl⟩ := (LieHom.mem_range (lorentzCompactEmbed n R) X).mp hX
    obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hY
    ext x y <;> rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.toBlocks₁₁]

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzCartanEquiv` inverse. -/
@[simp, grind =]
theorem lorentzCartanEquiv_symm_apply [Invertible (2 : R)]
    (P : lorentzCompactSubalgebra n R × lorentzBoostSubspace n R) :
    (lorentzCartanEquiv n R).symm P = P.1.1 + P.2.1 :=
  rfl

/-- Direct-sum decomposition `IsCompl` for the Cartan decomposition
$\mathfrak{so}(n, 1; R) = \mathfrak{l} \oplus \mathfrak{p}$. -/
theorem isCompl_lorentzCompact_lorentzBoost [Invertible (2 : R)] :
    IsCompl (lorentzCompactSubalgebra n R).toSubmodule (lorentzBoostSubspace n R) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext X
    simp only [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, Submodule.mem_bot,
      mem_lorentzCompactSubalgebra_iff, mem_lorentzBoostSubspace_iff]
    constructor
    · rintro ⟨hC, hB⟩
      have hX := (mem_lorentzLieAlgebra_iff_entries n R X.1).mp X.2
      ext x y
      rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · exact hB i j
      · exact hC i
      · rw [hX.2.1 j]; exact hC j
      · exact diag_eq_zero_of_mem_lorentzLieAlgebra n R X.2 (Sum.inr ())
    · rintro rfl
      exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    rw [Submodule.mem_sup]
    exact ⟨(lorentzCartanEquiv n R X).1.1, (lorentzCartanEquiv n R X).1.2,
      (lorentzCartanEquiv n R X).2.1, (lorentzCartanEquiv n R X).2.2,
      (lorentzCartanEquiv n R).symm_apply_apply X⟩

end CartanDecomposition

/-! ### 3. Explicit generators $Y_k$, $\Theta_{ij}$, commutation relations, and dimension -/

section BasisAndDimension

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The $k$-th standard Lorentz boost generator $Y_k = \begin{pmatrix} 0 & e_k \\
e_k^{\mathsf{T}} & 0 \end{pmatrix} \in \mathfrak{so}(n, 1; R)$. -/
@[expose]
def lorentzBoostGen (k : Fin n) : lorentzLieAlgebra n R :=
  lorentzBoostMap n R (Pi.single k 1)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzBoostGen`. -/
theorem lorentzBoostGen_def (k : Fin n) :
    lorentzBoostGen n R k = lorentzBoostMap n R (Pi.single k 1) :=
  rfl

@[simp, grind =]
theorem lorentzBoostGen_apply_inl_inl (k i j : Fin n) :
    (lorentzBoostGen n R k : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inl j) =
      0 :=
  rfl

@[simp, grind =]
theorem lorentzBoostGen_apply_inl_inr (k i : Fin n) (u : Unit) :
    (lorentzBoostGen n R k : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl i) (Sum.inr u) =
      if i = k then 1 else 0 := by
  simp [lorentzBoostGen, Pi.single_apply]

@[simp, grind =]
theorem lorentzBoostGen_apply_inr_inl (k j : Fin n) (u : Unit) :
    (lorentzBoostGen n R k : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inl j) =
      if j = k then 1 else 0 := by
  simp [lorentzBoostGen, Pi.single_apply]

@[simp, grind =]
theorem lorentzBoostGen_apply_inr_inr (k : Fin n) (u v : Unit) :
    (lorentzBoostGen n R k : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inr v) =
      0 :=
  rfl

/-- The $(i, j)$-th compact rotation generator
$\Theta_{ij} = \begin{pmatrix} E_{ji} - E_{ij} & 0 \\ 0 & 0 \end{pmatrix} \in
\mathfrak{so}(n, 1; R)$. -/
@[expose]
noncomputable def lorentzRotGen (i j : Fin n) : lorentzLieAlgebra n R :=
  lorentzCompactEmbed n R
    ⟨Matrix.single j i (1 : R) - Matrix.single i j (1 : R), by
      rw [LieAlgebra.Orthogonal.mem_so]
      ext a b
      simp [Matrix.single, and_comm]⟩

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzRotGen`. -/
theorem lorentzRotGen_def (i j : Fin n) :
    (lorentzRotGen n R i j : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) =
      Matrix.fromBlocks (Matrix.single j i (1 : R) - Matrix.single i j (1 : R)) 0 0 0 :=
  rfl

@[simp, grind =]
theorem lorentzRotGen_apply_inl_inl (i j a b : Fin n) :
    (lorentzRotGen n R i j : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl a) (Sum.inl b) =
      (if a = j ∧ b = i then 1 else 0) - (if a = i ∧ b = j then 1 else 0) := by
  simp [lorentzRotGen, Matrix.single, eq_comm]

@[simp, grind =]
theorem lorentzRotGen_apply_inl_inr (i j a : Fin n) (u : Unit) :
    (lorentzRotGen n R i j : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inl a) (Sum.inr u) =
      0 :=
  rfl

@[simp, grind =]
theorem lorentzRotGen_apply_inr_inl (i j b : Fin n) (u : Unit) :
    (lorentzRotGen n R i j : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inl b) =
      0 :=
  rfl

@[simp, grind =]
theorem lorentzRotGen_apply_inr_inr (i j : Fin n) (u v : Unit) :
    (lorentzRotGen n R i j : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (Sum.inr u) (Sum.inr v) =
      0 :=
  rfl

theorem lorentzRotGen_skew (i j : Fin n) :
    lorentzRotGen n R j i = -lorentzRotGen n R i j := by
  ext x y
  rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩ <;> simp

@[simp]
theorem lorentzRotGen_self (i : Fin n) : lorentzRotGen n R i i = 0 := by
  ext x y
  rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩ <;> simp

/-- Commutation relation $[Y_i, Y_j] = -\Theta_{ij} = \Theta_{ji}$ between boost generators. -/
theorem lie_lorentzBoostGen (i j : Fin n) :
    ⁅lorentzBoostGen n R i, lorentzBoostGen n R j⁆ = -lorentzRotGen n R i j := by
  rw [lorentzBoostGen, lorentzBoostGen, lie_lorentzBoostMap]
  ext x y
  rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
  · simp only [lorentzCompactEmbed_apply_inl_inl, NegMemClass.coe_neg, Matrix.neg_apply,
      lorentzRotGen_apply_inl_inl, Matrix.of_apply, Pi.single_apply]
    by_cases hai : a = i <;> by_cases hbj : b = j <;>
      by_cases haj : a = j <;> by_cases hbi : b = i <;>
      by_cases hij : i = j <;>
      simp [hai, hbj, haj, hbi, hij, eq_comm]
  · simp
  · simp
  · simp

/-- Commutation relation $[\Theta_{ij}, Y_k] = \delta_{ik} Y_j - \delta_{jk} Y_i$. -/
theorem lie_lorentzRotGen_lorentzBoostGen (i j k : Fin n) :
    ⁅lorentzRotGen n R i j, lorentzBoostGen n R k⁆ =
      (if k = i then lorentzBoostGen n R j else 0) -
        (if k = j then lorentzBoostGen n R i else 0) := by
  rw [lorentzRotGen, lorentzBoostGen, lie_lorentzCompactEmbed_lorentzBoostMap]
  have hvec :
      Matrix.mulVec (Matrix.single j i (1 : R) - Matrix.single i j (1 : R))
        (Pi.single k (1 : R)) =
      (if k = i then Pi.single j (1 : R) else 0) -
        (if k = j then Pi.single i (1 : R) else 0) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
      Pi.single_apply, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]
    have hsum : ∀ p q : Fin n,
        ∑ x : Fin n, (if p = a ∧ q = x then (1 : R) else 0) * (if x = k then 1 else 0) =
          if k = q then (if a = p then 1 else 0) else 0 := fun p q ↦ by
      by_cases hk : k = q <;> by_cases hap : a = p
      · subst hk; subst hap; simp [Finset.sum_ite_eq']
      · subst hk; simp [hap, Ne.symm hap]
      · subst hap; simp [hk, Ne.symm hk]
      · simp [hk, Ne.symm hap]
    rw [hsum j i, hsum i j]
    by_cases h1 : k = i <;> by_cases h2 : k = j <;>
      simp [h1, h2, apply_ite (fun f : Fin n → R ↦ f a), Pi.single_apply]
  have hmap :
      lorentzBoostMap n R ((if k = i then Pi.single j (1 : R) else 0) -
        (if k = j then Pi.single i (1 : R) else 0)) =
      (if k = i then lorentzBoostGen n R j else 0) -
        (if k = j then lorentzBoostGen n R i else 0) := by
    rw [map_sub]
    split_ifs <;> simp [lorentzBoostGen]
  rw [← hmap, ← hvec]

/-- Commutation relation between compact rotation generators $\Theta_{ij}$ and $\Theta_{kl}$. -/
theorem lie_lorentzRotGen (i j k l : Fin n) :
    ⁅lorentzRotGen n R i j, lorentzRotGen n R k l⁆ =
      (if i = l then lorentzRotGen n R k j else 0) -
      (if i = k then lorentzRotGen n R l j else 0) -
      (if j = l then lorentzRotGen n R k i else 0) +
      (if j = k then lorentzRotGen n R l i else 0) := by
  have hsingle : ∀ a b c d : Fin n,
      Matrix.single a b (1 : R) * Matrix.single c d (1 : R) =
        if b = c then Matrix.single a d (1 : R) else 0 := fun a b c d ↦ by
    ext x y
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hbc : b = c
    · subst hbc
      by_cases hxa : a = x <;> by_cases hyd : d = y
      · subst hxa; subst hyd; simp
      · subst hxa; simp [hyd]
      · subst hyd; simp [hxa]
      · simp [hxa]
    · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : b = z
      · subst h1; simp [Ne.symm hbc]
      · simp [h1]
  have hbr :
      ((Matrix.single j i (1 : R) - Matrix.single i j (1 : R)) *
        (Matrix.single l k (1 : R) - Matrix.single k l (1 : R)) -
       (Matrix.single l k (1 : R) - Matrix.single k l (1 : R)) *
        (Matrix.single j i (1 : R) - Matrix.single i j (1 : R))) =
      (if i = l then Matrix.single j k (1 : R) - Matrix.single k j (1 : R) else 0) -
      (if i = k then Matrix.single j l (1 : R) - Matrix.single l j (1 : R) else 0) -
      (if j = l then Matrix.single i k (1 : R) - Matrix.single k i (1 : R) else 0) +
      (if j = k then Matrix.single i l (1 : R) - Matrix.single l i (1 : R) else 0) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hsingle]
    by_cases hil : i = l <;> by_cases hik : i = k <;>
      by_cases hjl : j = l <;> by_cases hjk : j = k <;>
      by_cases hkl : k = l <;>
      simp [hil, hik, hjl, hjk, hkl, eq_comm] <;> abel
  let E : Fin n → Fin n → LieAlgebra.Orthogonal.so (Fin n) R := fun p q ↦
    ⟨Matrix.single q p (1 : R) - Matrix.single p q (1 : R), by
      rw [LieAlgebra.Orthogonal.mem_so]; ext a b; simp [Matrix.single, and_comm]⟩
  have hso : ⁅E i j, E k l⁆ =
      (if i = l then E k j else 0) - (if i = k then E l j else 0) -
      (if j = l then E k i else 0) + (if j = k then E l i else 0) := by
    apply Subtype.ext
    change (E i j).1 * (E k l).1 - (E k l).1 * (E i j).1 = _
    rw [show (E i j).1 * (E k l).1 - (E k l).1 * (E i j).1 =
        (Matrix.single j i (1 : R) - Matrix.single i j (1 : R)) *
          (Matrix.single l k (1 : R) - Matrix.single k l (1 : R)) -
        (Matrix.single l k (1 : R) - Matrix.single k l (1 : R)) *
          (Matrix.single j i (1 : R) - Matrix.single i j (1 : R)) from rfl, hbr]
    have hcoe_ite : ∀ (P : Prop) [Decidable P] (X : LieAlgebra.Orthogonal.so (Fin n) R),
        ((if P then X else 0 : LieAlgebra.Orthogonal.so (Fin n) R) : Matrix (Fin n) (Fin n) R) =
          if P then (X : Matrix (Fin n) (Fin n) R) else 0 := fun P _ X ↦ by
      split_ifs <;> rfl
    have hcoe_add : ∀ X Y : LieAlgebra.Orthogonal.so (Fin n) R,
        ((X + Y : LieAlgebra.Orthogonal.so (Fin n) R) : Matrix (Fin n) (Fin n) R) =
          (X : Matrix (Fin n) (Fin n) R) + (Y : Matrix (Fin n) (Fin n) R) := fun _ _ ↦ rfl
    have hcoe_sub : ∀ X Y : LieAlgebra.Orthogonal.so (Fin n) R,
        ((X - Y : LieAlgebra.Orthogonal.so (Fin n) R) : Matrix (Fin n) (Fin n) R) =
          (X : Matrix (Fin n) (Fin n) R) - (Y : Matrix (Fin n) (Fin n) R) := fun _ _ ↦ rfl
    rw [hcoe_add, hcoe_sub, hcoe_sub, hcoe_ite, hcoe_ite, hcoe_ite, hcoe_ite]
  have hmap := congrArg (lorentzCompactEmbed n R) hso
  rw [LieHom.map_lie] at hmap
  simp only [map_add, map_sub, apply_ite (lorentzCompactEmbed n R), map_zero] at hmap
  exact hmap

/-- Index structure for the strictly upper-triangular pairs $\{(i, j) : i < j\}$ indexing a basis of
$\mathfrak{so}(n; R)$. -/
@[ext]
structure StrictUpperPair (n : ℕ) where
  /-- The smaller (row) index of the pair. -/
  fst : Fin n
  /-- The larger (column) index of the pair. -/
  snd : Fin n
  /-- Proof that the first index is strictly less than the second. -/
  lt : fst < snd
  deriving DecidableEq

/-- `StrictUpperPair n` is finite via its bijection with `{p : Fin n × Fin n // p.1 < p.2}`. -/
instance instFintypeStrictUpperPair (n : ℕ) : Fintype (StrictUpperPair n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1 < p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd), p.lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Cardinality of the strict upper-triangular pair index set: $n(n - 1)/2$. -/
theorem card_strictUpperPair (n : ℕ) :
    Fintype.card (StrictUpperPair n) = n * (n - 1) / 2 := by
  induction n with
  | zero =>
    have : IsEmpty (StrictUpperPair 0) := ⟨fun p ↦ Fin.elim0 p.fst⟩
    simp
  | succ m ih =>
    have heq : StrictUpperPair (m + 1) ≃ StrictUpperPair m ⊕ Fin m :=
      { toFun := fun ⟨i, j, hij⟩ ↦
          if hj : j.1 < m then
            Sum.inl ⟨⟨i.1, lt_trans hij hj⟩, ⟨j.1, hj⟩, hij⟩
          else
            Sum.inr ⟨i.1, by have := j.isLt; have : i.1 < j.1 := hij; omega⟩
        invFun := Sum.elim
          (fun ⟨i, j, hij⟩ ↦ ⟨i.castSucc, j.castSucc, hij⟩)
          (fun i ↦ ⟨i.castSucc, Fin.last m, i.2⟩)
        left_inv := fun ⟨i, j, hij⟩ ↦ by
          dsimp; split_ifs with hj
          · rfl
          · have := j.isLt
            apply StrictUpperPair.ext
            · rfl
            · apply Fin.ext; dsimp; omega
        right_inv := fun x ↦ by
          rcases x with ⟨i, j, hij⟩ | i
          · simp [j.2]
          · simp }
    rw [Fintype.card_congr heq, Fintype.card_sum, ih, Fintype.card_fin]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      simp only [Nat.add_sub_cancel]
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma val_sum_lorentz {ι : Type*} (s : Finset ι) (f : ι → lorentzLieAlgebra n R)
    (x y : Fin n ⊕ Unit) :
    ((∑ i ∈ s, f i : lorentzLieAlgebra n R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) x y =
      ∑ i ∈ s, (f i : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ((f a + ∑ i ∈ t, f i : lorentzLieAlgebra n R) :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) =
      (f a : Matrix _ _ R) + ((∑ i ∈ t, f i : lorentzLieAlgebra n R) : Matrix _ _ R) := rfl
    rw [hadd, Matrix.add_apply, ih]

/-- Explicit linear equivalence between $\mathfrak{so}(n, 1; R)$ and the coordinate space
`R^(Fin n ⊕ StrictUpperPair n)` when `2` is invertible. -/
noncomputable def lorentzCoordEquiv [Invertible (2 : R)] :
    lorentzLieAlgebra n R ≃ₗ[R] (Fin n ⊕ StrictUpperPair n → R) where
  toFun X := Sum.elim
    (fun k ↦ X.1 (Sum.inl k) (Sum.inr ()))
    (fun p ↦ X.1 (Sum.inl p.snd) (Sum.inl p.fst))
  map_add' X Y := by
    funext idx; rcases idx with k | ⟨i, j, _⟩ <;> simp
  map_smul' r X := by
    funext idx; rcases idx with k | ⟨i, j, _⟩ <;> simp
  invFun c :=
    ∑ k : Fin n, c (Sum.inl k) • lorentzBoostGen n R k +
      ∑ p : StrictUpperPair n, c (Sum.inr p) • lorentzRotGen n R p.fst p.snd
  left_inv X := by
    have hX := (mem_lorentzLieAlgebra_iff_entries n R X.1).mp X.2
    have hdiag := diag_eq_zero_of_mem_lorentzLieAlgebra n R X.2
    ext x y
    let S₁ : lorentzLieAlgebra n R :=
      ∑ k : Fin n, X.1 (Sum.inl k) (Sum.inr ()) • lorentzBoostGen n R k
    let S₂ : lorentzLieAlgebra n R :=
      ∑ p : StrictUpperPair n, X.1 (Sum.inl p.snd) (Sum.inl p.fst) •
        lorentzRotGen n R p.fst p.snd
    change ((S₁ + S₂ : lorentzLieAlgebra n R) : Matrix _ _ R) x y = X.1 x y
    have hadd : ((S₁ + S₂ : lorentzLieAlgebra n R) : Matrix _ _ R) x y = S₁.1 x y + S₂.1 x y := rfl
    rw [hadd, val_sum_lorentz, val_sum_lorentz]
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · simp only [SetLike.val_smul, Matrix.smul_apply, lorentzBoostGen_apply_inl_inl,
        lorentzRotGen_apply_inl_inl, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hzero : ∀ p : StrictUpperPair n,
            (if a = p.snd ∧ b = p.fst then (1 : R) else 0) = 0 := fun ⟨i, j, hij⟩ ↦ by
          have hne : ¬ (a = j ∧ b = i) := by
            rintro ⟨rfl, rfl⟩; exact lt_asymm hab hij
          simp [hne]
        simp only [hzero, zero_sub, mul_neg]
        rw [Finset.sum_neg_distrib, Finset.sum_eq_single (⟨a, b, hab⟩ : StrictUpperPair n)]
        · simp only [and_self, ↓reduceIte, mul_one]
          exact (eq_neg_of_add_eq_zero_left (hX.1 b a)).symm
        · rintro ⟨i, j, hij⟩ _ hne
          have h1 : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact hne rfl
          simp [h1]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [hdiag (Sum.inl a)]
        refine Finset.sum_eq_zero fun ⟨i, j, hij⟩ _ ↦ ?_
        have h1 : ¬ (a = j ∧ a = i) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hij
        have h2 : ¬ (a = i ∧ a = j) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hij
        simp [h1, h2]
      · have hzero : ∀ p : StrictUpperPair n,
            (if a = p.fst ∧ b = p.snd then (1 : R) else 0) = 0 := fun ⟨i, j, hij⟩ ↦ by
          have hne : ¬ (a = i ∧ b = j) := by
            rintro ⟨rfl, rfl⟩; exact lt_asymm hba hij
          simp [hne]
        simp only [hzero, sub_zero]
        rw [Finset.sum_eq_single (⟨b, a, hba⟩ : StrictUpperPair n)]
        · simp
        · rintro ⟨i, j, hij⟩ _ hne
          have h1 : ¬ (a = j ∧ b = i) := by rintro ⟨rfl, rfl⟩; exact hne rfl
          simp [h1]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp
    · simp [hX.2.1 b]
    · simp [hdiag (Sum.inr ())]
  right_inv c := by
    funext idx
    let S₁ : lorentzLieAlgebra n R := ∑ l : Fin n, c (Sum.inl l) • lorentzBoostGen n R l
    let S₂ : lorentzLieAlgebra n R :=
      ∑ p : StrictUpperPair n, c (Sum.inr p) • lorentzRotGen n R p.fst p.snd
    rcases idx with k | ⟨i, j, hij⟩
    · change (S₁ + S₂).1 (Sum.inl k) (Sum.inr ()) = c (Sum.inl k)
      have hadd : (S₁ + S₂).1 (Sum.inl k) (Sum.inr ()) =
          S₁.1 (Sum.inl k) (Sum.inr ()) + S₂.1 (Sum.inl k) (Sum.inr ()) := rfl
      rw [hadd, val_sum_lorentz, val_sum_lorentz]
      simp
    · change (S₁ + S₂).1 (Sum.inl j) (Sum.inl i) = c (Sum.inr ⟨i, j, hij⟩)
      have hadd : (S₁ + S₂).1 (Sum.inl j) (Sum.inl i) =
          S₁.1 (Sum.inl j) (Sum.inl i) + S₂.1 (Sum.inl j) (Sum.inl i) := rfl
      rw [hadd, val_sum_lorentz, val_sum_lorentz]
      simp only [SetLike.val_smul, Matrix.smul_apply, lorentzBoostGen_apply_inl_inl,
        lorentzRotGen_apply_inl_inl, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (⟨i, j, hij⟩ : StrictUpperPair n)]
      · have hne : ¬ (j = i ∧ i = j) := by rintro ⟨h, _⟩; exact (ne_of_gt hij) h
        simp [hne]
      · rintro ⟨a, b, hab⟩ _ hne
        have h1 : ¬ (j = b ∧ i = a) := by rintro ⟨rfl, rfl⟩; exact hne rfl
        have h2 : ¬ (j = a ∧ i = b) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hab
        simp [h1, h2]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Explicit basis $\{Y_k\}_{k} \cup \{\Theta_{ij}\}_{i < j}$ of $\mathfrak{so}(n, 1; R)$ when `2`
is invertible. -/
@[expose]
noncomputable def lorentzBasis [Invertible (2 : R)] :
    Module.Basis (Fin n ⊕ StrictUpperPair n) R (lorentzLieAlgebra n R) :=
  Module.Basis.ofEquivFun (lorentzCoordEquiv n R)

/-- Definitional unfolding of `PaperLib.LieAlgebra.lorentzBasis`. -/
theorem lorentzBasis_def [Invertible (2 : R)] :
    lorentzBasis n R = Module.Basis.ofEquivFun (lorentzCoordEquiv n R) :=
  rfl

@[simp, grind =]
theorem lorentzBasis_apply_inl [Invertible (2 : R)] (k : Fin n) :
    lorentzBasis n R (Sum.inl k) = lorentzBoostGen n R k := by
  apply (lorentzCoordEquiv n R).injective
  rw [lorentzBasis, Module.Basis.coe_ofEquivFun]
  change (lorentzCoordEquiv n R) ((lorentzCoordEquiv n R).symm (Pi.single (Sum.inl k) 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  funext idx
  rcases idx with j | ⟨a, b, hab⟩ <;> simp [lorentzCoordEquiv, Pi.single_apply, eq_comm]

@[simp, grind =]
theorem lorentzBasis_apply_inr [Invertible (2 : R)] (p : StrictUpperPair n) :
    lorentzBasis n R (Sum.inr p) = lorentzRotGen n R p.fst p.snd := by
  apply (lorentzCoordEquiv n R).injective
  rw [lorentzBasis, Module.Basis.coe_ofEquivFun]
  change (lorentzCoordEquiv n R) ((lorentzCoordEquiv n R).symm (Pi.single (Sum.inr p) 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  funext idx
  rcases idx with j | ⟨a, b, hab⟩
  · simp [lorentzCoordEquiv]
  · simp only [lorentzCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inr, lorentzRotGen_apply_inl_inl, Pi.single_apply]
    by_cases hp : (⟨a, b, hab⟩ : StrictUpperPair n) = p
    · subst hp
      have hne : ¬ (b = a ∧ a = b) := by rintro ⟨h, _⟩; exact (ne_of_gt hab) h
      simp [hne]
    · have h1 : ¬ (b = p.snd ∧ a = p.fst) := by
        rintro ⟨hb, ha⟩; exact hp (StrictUpperPair.ext ha hb)
      have h2 : ¬ (b = p.fst ∧ a = p.snd) := by
        rintro ⟨hb, ha⟩; exact lt_asymm hab (hb ▸ ha ▸ p.lt)
      simp [hp, h1, h2]

/-- The dimension of $\mathfrak{so}(n, 1; R)$ over a commutative ring with `2` invertible and strong
rank condition (in particular over any field of characteristic $\neq 2$) is $n(n + 1)/2$. -/
theorem finrank_lorentzLieAlgebra [StrongRankCondition R] [Invertible (2 : R)] :
    Module.finrank R (lorentzLieAlgebra n R) = n * (n + 1) / 2 := by
  rw [Module.finrank_eq_card_basis (lorentzBasis n R), Fintype.card_sum, Fintype.card_fin,
    card_strictUpperPair]
  cases n with
  | zero => simp
  | succ m =>
    have heq : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + (m + 1) * m := by ring
    simp only [Nat.add_sub_cancel]
    rw [heq, Nat.mul_add_div (by decide : 0 < 2)]

/-- Non-vacuity witness: the identity belongs to $\mathrm{SO}(n, 1; R)$. -/
theorem one_mem_lorentzGroup :
    (1 : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R) ∈ lorentzGroup n R :=
  (lorentzGroup n R).one_mem

/-- Non-tautology witness: for $n \ge 1$ and any nontrivial commutative ring $R$, the elementary
unipotent matrix $I + E_{0, \star}$ lies in
$\mathrm{SL}_{n+1}(R) \setminus \mathrm{SO}(n, 1; R)$. -/
theorem exists_not_mem_lorentzGroup [Nontrivial R] (hn : 1 ≤ n) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) R, g ∉ lorentzGroup n R := by
  let i0 : Fin n := ⟨0, hn⟩
  let M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R)
      (Matrix.of fun i _ ↦ if i = i0 then 1 else 0) 0 (1 : Matrix Unit Unit R)
  have hdet : M.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  refine ⟨⟨M, hdet⟩, fun hg ↦ ?_⟩
  have h00 := congrFun (congrFun ((mem_lorentzGroup_iff n R ⟨M, hdet⟩).mp hg)
    (Sum.inr ())) (Sum.inr ())
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
    lorentzForm_apply_inl_inl, lorentzForm_apply_inl_inr, lorentzForm_apply_inr_inl,
    lorentzForm_apply_inr_inr, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    M, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
    Matrix.one_apply_eq, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h00
  simp [Finset.sum_ite_eq'] at h00

end BasisAndDimension

end PaperLib.LieAlgebra
