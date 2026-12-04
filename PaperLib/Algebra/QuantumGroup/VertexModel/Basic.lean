/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Spectral-Parameter Vertex Models and the Quantum Yang--Baxter Equation

This module develops the foundational algebraic framework for finite-state planar lattice vertex
models with spectral parameters over an arbitrary scalar carrier `K`. A `d`-state vertex model is
encoded by a system of Boltzmann weights `VertexModel.VertexWeights d K`, where
`w.weight x y i j k l` represents the weight of a vertex carrying horizontal spectral parameter
`x` (left edge `j`, right edge `l`) and vertical spectral parameter `y` (bottom edge `i`, top
edge `k`), read clockwise as `(i, j; k, l)`.

## Main declarations

* `VertexModel.VertexWeights`: structure packaging spectral-parameter-dependent Boltzmann weights
  for a `d`-state vertex model, with extensionality (`VertexWeights.ext`, `VertexWeights.ext_iff`)
  and pointwise rescaling `VertexWeights.scale`.
* `VertexModel.VertexWeights.IsConserving`: state-sum conservation ($i + j = k + l$), with
  `isConserving_iff`, `IsConserving.scale`, `IsConserving.eq_zero_of_ne`, and
  `IsConserving.add_eq_of_ne_zero`.
* `VertexModel.VertexWeights.IsSumToUnityAt`: row-stochasticity (sum-to-unity) condition at
  spectral parameters `(x, y)`.
* `VertexModel.VertexWeights.HasFrozenAt`: frozen-vertex property at a boundary state `a`, with
  extremal-state criteria `IsConserving.hasFrozenAt_zero` and `IsConserving.hasFrozenAt_last`.
* `VertexModel.VertexWeights.rMatrix`, `VertexModel.VertexWeights.rMatrixSwap`,
  `VertexModel.VertexWeights.rMatrix12`, `VertexModel.VertexWeights.rMatrix13`,
  `VertexModel.VertexWeights.rMatrix23`: the two-leg $R$-matrix $R_{12}(x, y)$, its leg-swapped
  companion $R_{21}(y, x)$, and the three-leg embeddings acting on `Fin d × Fin d × Fin d`,
  together with the Kronecker matrix-unit expansion `VertexWeights.rMatrix_eq_sum_kronecker`.
* `VertexModel.VertexWeights.SatisfiesUnitarityAt`, `VertexModel.VertexWeights.SatisfiesYBEAt`:
  entrywise unitarity and quantum Yang--Baxter equation (YBE), matrix equivalences
  `VertexWeights.satisfiesUnitarityAt_iff_rMatrix` and `VertexWeights.satisfiesYBEAt_iff_rMatrix`,
  and rescaling invariance `SatisfiesUnitarityAt.scale` and `SatisfiesYBEAt.scale`.
* `VertexModel.VertexWeights.vertexMat`: single-vertex auxiliary matrix with horizontal edges
  `(j, l)` indexed by fixed vertical edges `(i, k)`.
* `VertexModel.identityWeights`, `VertexModel.swapWeights`: canonical non-degenerate witnesses
  (the straight-through model $R = I$ and path-crossing permutation model $R = P$) satisfying
  conservation, sum-to-unity, frozen boundaries, unitarity, and the quantum YBE for every `d : ℕ`.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace VertexModel

/-! ### 1. Boltzmann weights and rescaling -/

/-- A system of spectral-parameter-dependent Boltzmann weights for a `d`-state planar vertex
model over `K`.

The entry `w.weight x y i j k l` is the Boltzmann weight of a vertex with horizontal spectral
parameter `x` (left edge state `j`, right edge state `l`) and vertical spectral parameter `y`
(bottom edge state `i`, top edge state `k`), read clockwise as `(i, j; k, l)`. -/
@[ext]
structure VertexWeights (d : ℕ) (K : Type*) where
  /-- The Boltzmann weight $W(x, y; i, j; k, l)$ of a vertex with horizontal parameter `x`,
  vertical parameter `y`, and clockwise edge states `(i, j; k, l)` (bottom `i`, left `j`,
  top `k`, right `l`). -/
  weight : K → K → Fin d → Fin d → Fin d → Fin d → K

namespace VertexWeights

section Scale

variable {d : ℕ} {K : Type*}

/-- Pointwise rescaling of vertex weights by a spectral-parameter factor `f x y`. -/
def scale [Mul K] (f : K → K → K) (w : VertexWeights d K) : VertexWeights d K where
  weight x y i j k l := f x y * w.weight x y i j k l

/-- Definitional unfolding of `VertexWeights.scale`. -/
theorem scale_def [Mul K] (f : K → K → K) (w : VertexWeights d K) :
    w.scale f = ⟨fun x y i j k l ↦ f x y * w.weight x y i j k l⟩ := by
  rfl

/-- Evaluation of rescaled vertex weights. -/
@[simp, grind =]
theorem scale_weight [Mul K] (f : K → K → K) (w : VertexWeights d K) (x y : K)
    (i j k l : Fin d) :
    (w.scale f).weight x y i j k l = f x y * w.weight x y i j k l := by
  rfl

/-- Rescaling by the constant function `1` leaves vertex weights unchanged. -/
@[simp]
theorem scale_one [Monoid K] (w : VertexWeights d K) :
    w.scale (fun _ _ ↦ (1 : K)) = w := by
  ext x y i j k l
  simp

/-- Successive rescalings compose by pointwise multiplication of their factors. -/
theorem scale_scale [Semigroup K] (f g : K → K → K) (w : VertexWeights d K) :
    (w.scale g).scale f = w.scale (fun x y ↦ f x y * g x y) := by
  ext x y i j k l
  simp [mul_assoc]

end Scale

/-! ### 2. Conservation, sum-to-unity, and frozen extremal boundaries -/

section Conservation

variable {d : ℕ} {K : Type*}

/-- State-sum conservation (ice-rule / charge-conservation property): a vertex weight vanishes
unless the sum of incoming edge states `i + j` equals the sum of outgoing edge states `k + l`. -/
def IsConserving [Zero K] (w : VertexWeights d K) : Prop :=
  ∀ x y : K, ∀ i j k l : Fin d, (i : ℕ) + (j : ℕ) ≠ (k : ℕ) + (l : ℕ) →
    w.weight x y i j k l = 0

/-- Characterization of `VertexWeights.IsConserving`. -/
@[simp, grind =]
theorem isConserving_iff [Zero K] (w : VertexWeights d K) :
    w.IsConserving ↔
      ∀ x y : K, ∀ i j k l : Fin d, (i : ℕ) + (j : ℕ) ≠ (k : ℕ) + (l : ℕ) →
        w.weight x y i j k l = 0 :=
  Iff.rfl

/-- A conserving vertex weight vanishes whenever `i + j ≠ k + l`. -/
theorem IsConserving.eq_zero_of_ne [Zero K] {w : VertexWeights d K} (hc : w.IsConserving)
    {x y : K} {i j k l : Fin d} (h : (i : ℕ) + (j : ℕ) ≠ (k : ℕ) + (l : ℕ)) :
    w.weight x y i j k l = 0 :=
  hc x y i j k l h

/-- A nonzero entry of a conserving vertex model satisfies `i + j = k + l`. -/
theorem IsConserving.add_eq_of_ne_zero [Zero K] {w : VertexWeights d K} (hc : w.IsConserving)
    {x y : K} {i j k l : Fin d} (h : w.weight x y i j k l ≠ 0) :
    (i : ℕ) + (j : ℕ) = (k : ℕ) + (l : ℕ) := by
  by_contra hne
  exact h (hc.eq_zero_of_ne hne)

/-- Conservation is preserved under pointwise rescaling of vertex weights. -/
theorem IsConserving.scale [MulZeroClass K] {w : VertexWeights d K} (hc : w.IsConserving)
    (f : K → K → K) :
    (w.scale f).IsConserving := by
  intro x y i j k l hne
  simp [hc.eq_zero_of_ne hne]

/-- Sum-to-unity (stochasticity) condition at spectral parameters `(x, y)`: for every pair of
incoming edge states `(i, j)`, the weights summed over all outgoing states `(k, l)` equal `1`. -/
def IsSumToUnityAt [AddCommMonoid K] [One K] (w : VertexWeights d K) (x y : K) : Prop :=
  ∀ i j : Fin d, ∑ k : Fin d, ∑ l : Fin d, w.weight x y i j k l = 1

/-- Characterization of `VertexWeights.IsSumToUnityAt`. -/
@[simp, grind =]
theorem isSumToUnityAt_iff [AddCommMonoid K] [One K] (w : VertexWeights d K) (x y : K) :
    w.IsSumToUnityAt x y ↔
      ∀ i j : Fin d, ∑ k : Fin d, ∑ l : Fin d, w.weight x y i j k l = 1 :=
  Iff.rfl

/-- Frozen boundary condition at state `a` and spectral parameters `(x, y)`: the all-`a` vertex
has weight `1`, while any vertex with incoming `(a, a)` and non-`(a, a)` outgoing states (or
vice versa) has weight `0`. -/
def HasFrozenAt [Zero K] [One K] (w : VertexWeights d K) (a : Fin d) (x y : K) : Prop :=
  w.weight x y a a a a = 1 ∧
    (∀ k l : Fin d, (k ≠ a ∨ l ≠ a) → w.weight x y a a k l = 0) ∧
    (∀ i j : Fin d, (i ≠ a ∨ j ≠ a) → w.weight x y i j a a = 0)

/-- Characterization of `VertexWeights.HasFrozenAt`. -/
@[simp, grind =]
theorem hasFrozenAt_iff [Zero K] [One K] (w : VertexWeights d K) (a : Fin d) (x y : K) :
    w.HasFrozenAt a x y ↔
      w.weight x y a a a a = 1 ∧
        (∀ k l : Fin d, (k ≠ a ∨ l ≠ a) → w.weight x y a a k l = 0) ∧
        (∀ i j : Fin d, (i ≠ a ∨ j ≠ a) → w.weight x y i j a a = 0) :=
  Iff.rfl

/-- In a conserving `(n + 1)`-state vertex model, normalization at the minimal state `0`
automatically forces `0` to be a frozen boundary state. -/
theorem IsConserving.hasFrozenAt_zero {n : ℕ} [Zero K] [One K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {x y : K} (h0 : w.weight x y 0 0 0 0 = 1) :
    w.HasFrozenAt 0 x y := by
  refine ⟨h0, ?_, ?_⟩
  · intro k l hkl
    apply hc.eq_zero_of_ne
    rcases hkl with hk | hl
    · have hk' : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp only [Fin.val_zero]
      omega
    · have hl' : (l : ℕ) ≠ 0 := fun h ↦ hl (Fin.ext h)
      simp only [Fin.val_zero]
      omega
  · intro i j hij
    apply hc.eq_zero_of_ne
    rcases hij with hi | hj
    · have hi' : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [Fin.val_zero]
      omega
    · have hj' : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp only [Fin.val_zero]
      omega

/-- In a conserving `(n + 1)`-state vertex model, normalization at the maximal state `Fin.last n`
automatically forces `Fin.last n` to be a frozen boundary state. -/
theorem IsConserving.hasFrozenAt_last {n : ℕ} [Zero K] [One K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {x y : K}
    (hlast : w.weight x y (Fin.last n) (Fin.last n) (Fin.last n) (Fin.last n) = 1) :
    w.HasFrozenAt (Fin.last n) x y := by
  refine ⟨hlast, ?_, ?_⟩
  · intro k l hkl
    apply hc.eq_zero_of_ne
    have hk_le : (k : ℕ) ≤ n := Fin.is_le k
    have hl_le : (l : ℕ) ≤ n := Fin.is_le l
    rcases hkl with hk | hl
    · have hk' : (k : ℕ) ≠ n := fun h ↦ hk (Fin.ext h)
      simp only [Fin.val_last]
      omega
    · have hl' : (l : ℕ) ≠ n := fun h ↦ hl (Fin.ext h)
      simp only [Fin.val_last]
      omega
  · intro i j hij
    apply hc.eq_zero_of_ne
    have hi_le : (i : ℕ) ≤ n := Fin.is_le i
    have hj_le : (j : ℕ) ≤ n := Fin.is_le j
    rcases hij with hi | hj
    · have hi' : (i : ℕ) ≠ n := fun h ↦ hi (Fin.ext h)
      simp only [Fin.val_last]
      omega
    · have hj' : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h)
      simp only [Fin.val_last]
      omega

end Conservation

/-! ### 3. Two-leg and three-leg $R$-matrix formalism -/

section RMatrix

variable {d : ℕ} {K : Type*}

/-- The two-leg $R$-matrix $R_{12}(x, y)$ associated with vertex weights `w`, acting on
`Fin d × Fin d` (leg 1 horizontal with parameter `x`, leg 2 vertical with parameter `y`).

Its `((j, i), (l, k))`-entry is `w.weight x y i j k l`. -/
def rMatrix (w : VertexWeights d K) (x y : K) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) K :=
  Matrix.of fun p q ↦ w.weight x y p.2 p.1 q.2 q.1

/-- Definitional unfolding of `VertexWeights.rMatrix`. -/
theorem rMatrix_def (w : VertexWeights d K) (x y : K) :
    w.rMatrix x y = Matrix.of fun p q ↦ w.weight x y p.2 p.1 q.2 q.1 := by
  rfl

/-- Entrywise evaluation of `VertexWeights.rMatrix`. -/
@[simp, grind =]
theorem rMatrix_apply (w : VertexWeights d K) (x y : K) (p q : Fin d × Fin d) :
    w.rMatrix x y p q = w.weight x y p.2 p.1 q.2 q.1 := by
  rfl

/-- Rescaling vertex weights scales the two-leg $R$-matrix by `f x y`. -/
theorem rMatrix_scale [Mul K] (f : K → K → K) (w : VertexWeights d K) (x y : K) :
    (w.scale f).rMatrix x y = f x y • w.rMatrix x y := by
  ext p q
  simp

/-- Expansion of the two-leg $R$-matrix in the Kronecker product basis of matrix units:
$$R_{12}(x, y) = \sum_{i, j, k, l} W(x, y; i, j; k, l)\,(E^{j, l} \otimes E^{i, k}).$$ -/
theorem rMatrix_eq_sum_kronecker [Semiring K] (w : VertexWeights d K) (x y : K) :
    w.rMatrix x y =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        w.weight x y i j k l •
          (Matrix.single j l (1 : K) ⊗ₖ Matrix.single i k (1 : K)) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [rMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p₂]
  · rw [Finset.sum_eq_single p₁]
    · rw [Finset.sum_eq_single q₂]
      · rw [Finset.sum_eq_single q₁]
        · simp
        · intro l _ hl
          simp [hl]
        · intro h
          exact absurd (Finset.mem_univ q₁) h
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro l _
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ q₂) h
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro l _
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ p₁) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ p₂) h

/-- The leg-swapped two-leg $R$-matrix $R_{21}(y, x)$ associated with vertex weights `w`,
obtained by swapping both tensor legs and the spectral parameters `(x, y)`. -/
def rMatrixSwap (w : VertexWeights d K) (x y : K) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) K :=
  Matrix.of fun p q ↦ w.weight y x p.1 p.2 q.1 q.2

/-- Definitional unfolding of `VertexWeights.rMatrixSwap`. -/
theorem rMatrixSwap_def (w : VertexWeights d K) (x y : K) :
    w.rMatrixSwap x y = Matrix.of fun p q ↦ w.weight y x p.1 p.2 q.1 q.2 := by
  rfl

/-- Entrywise evaluation of `VertexWeights.rMatrixSwap`. -/
@[simp, grind =]
theorem rMatrixSwap_apply (w : VertexWeights d K) (x y : K) (p q : Fin d × Fin d) :
    w.rMatrixSwap x y p q = w.weight y x p.1 p.2 q.1 q.2 := by
  rfl

/-- Rescaling vertex weights scales `rMatrixSwap` by `f y x`. -/
theorem rMatrixSwap_scale [Mul K] (f : K → K → K) (w : VertexWeights d K) (x y : K) :
    (w.scale f).rMatrixSwap x y = f y x • w.rMatrixSwap x y := by
  ext p q
  simp

/-- Three-leg embedding $R_{12}(x, y) = R(x, y) \otimes I$ acting on legs `1` and `2` of
`Fin d × Fin d × Fin d`, with a Kronecker delta on spectator leg `3`. -/
def rMatrix12 [Zero K] (w : VertexWeights d K) (x y : K) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) K :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then w.weight x y p.2.1 p.1 q.2.1 q.1 else 0

/-- Definitional unfolding of `VertexWeights.rMatrix12`. -/
theorem rMatrix12_def [Zero K] (w : VertexWeights d K) (x y : K) :
    w.rMatrix12 x y =
      Matrix.of fun p q ↦ if p.2.2 = q.2.2 then w.weight x y p.2.1 p.1 q.2.1 q.1 else 0 := by
  rfl

/-- Entrywise evaluation of `VertexWeights.rMatrix12`. -/
@[simp, grind =]
theorem rMatrix12_apply [Zero K] (w : VertexWeights d K) (x y : K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin d) :
    w.rMatrix12 x y (i₁, i₂, i₃) (j₁, j₂, j₃) =
      if i₃ = j₃ then w.weight x y i₂ i₁ j₂ j₁ else 0 := by
  rfl

/-- Rescaling vertex weights scales `rMatrix12` by `f x y`. -/
theorem rMatrix12_scale [MulZeroClass K] (f : K → K → K) (w : VertexWeights d K) (x y : K) :
    (w.scale f).rMatrix12 x y = f x y • w.rMatrix12 x y := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp [mul_ite]

/-- Three-leg embedding $R_{13}(x, z)$ acting on legs `1` and `3` of `Fin d × Fin d × Fin d`,
with a Kronecker delta on spectator leg `2`. -/
def rMatrix13 [Zero K] (w : VertexWeights d K) (x z : K) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) K :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then w.weight x z p.2.2 p.1 q.2.2 q.1 else 0

/-- Definitional unfolding of `VertexWeights.rMatrix13`. -/
theorem rMatrix13_def [Zero K] (w : VertexWeights d K) (x z : K) :
    w.rMatrix13 x z =
      Matrix.of fun p q ↦ if p.2.1 = q.2.1 then w.weight x z p.2.2 p.1 q.2.2 q.1 else 0 := by
  rfl

/-- Entrywise evaluation of `VertexWeights.rMatrix13`. -/
@[simp, grind =]
theorem rMatrix13_apply [Zero K] (w : VertexWeights d K) (x z : K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin d) :
    w.rMatrix13 x z (i₁, i₂, i₃) (j₁, j₂, j₃) =
      if i₂ = j₂ then w.weight x z i₃ i₁ j₃ j₁ else 0 := by
  rfl

/-- Rescaling vertex weights scales `rMatrix13` by `f x z`. -/
theorem rMatrix13_scale [MulZeroClass K] (f : K → K → K) (w : VertexWeights d K) (x z : K) :
    (w.scale f).rMatrix13 x z = f x z • w.rMatrix13 x z := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp [mul_ite]

/-- Three-leg embedding $R_{23}(y, z) = I \otimes R(y, z)$ acting on legs `2` and `3` of
`Fin d × Fin d × Fin d`, with a Kronecker delta on spectator leg `1`. -/
def rMatrix23 [Zero K] (w : VertexWeights d K) (y z : K) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) K :=
  Matrix.of fun p q ↦ if p.1 = q.1 then w.weight y z p.2.2 p.2.1 q.2.2 q.2.1 else 0

/-- Definitional unfolding of `VertexWeights.rMatrix23`. -/
theorem rMatrix23_def [Zero K] (w : VertexWeights d K) (y z : K) :
    w.rMatrix23 y z =
      Matrix.of fun p q ↦ if p.1 = q.1 then w.weight y z p.2.2 p.2.1 q.2.2 q.2.1 else 0 := by
  rfl

/-- Entrywise evaluation of `VertexWeights.rMatrix23`. -/
@[simp, grind =]
theorem rMatrix23_apply [Zero K] (w : VertexWeights d K) (y z : K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin d) :
    w.rMatrix23 y z (i₁, i₂, i₃) (j₁, j₂, j₃) =
      if i₁ = j₁ then w.weight y z i₃ i₂ j₃ j₂ else 0 := by
  rfl

/-- Rescaling vertex weights scales `rMatrix23` by `f y z`. -/
theorem rMatrix23_scale [MulZeroClass K] (f : K → K → K) (w : VertexWeights d K) (y z : K) :
    (w.scale f).rMatrix23 y z = f y z • w.rMatrix23 y z := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp [mul_ite]

end RMatrix

/-! ### 4. Unitarity and the quantum Yang--Baxter equation -/

section UnitarityAndYBE

variable {d : ℕ} {K : Type*}

/-- Entrywise unitarity condition $R_{12}(x, y) R_{21}(y, x) = I$ at spectral parameters
`(x, y)`. -/
def SatisfiesUnitarityAt [Semiring K] (w : VertexWeights d K) (x y : K) : Prop :=
  ∀ i₁ i₂ j₁ j₂ : Fin d,
    ∑ k₁ : Fin d, ∑ k₂ : Fin d,
      w.weight x y i₂ i₁ k₂ k₁ * w.weight y x k₁ k₂ j₁ j₂ =
        if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0

/-- Characterization of `VertexWeights.SatisfiesUnitarityAt`. -/
@[simp, grind =]
theorem satisfiesUnitarityAt_iff [Semiring K] (w : VertexWeights d K) (x y : K) :
    w.SatisfiesUnitarityAt x y ↔
      ∀ i₁ i₂ j₁ j₂ : Fin d,
        ∑ k₁ : Fin d, ∑ k₂ : Fin d,
          w.weight x y i₂ i₁ k₂ k₁ * w.weight y x k₁ k₂ j₁ j₂ =
            if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 := by
  rfl

/-- Equivalence between entrywise unitarity and the matrix equation
$R_{12}(x, y) R_{21}(y, x) = I$. -/
theorem satisfiesUnitarityAt_iff_rMatrix [Semiring K] (w : VertexWeights d K) (x y : K) :
    w.SatisfiesUnitarityAt x y ↔ w.rMatrix x y * w.rMatrixSwap x y = 1 := by
  constructor
  · intro h
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simpa [Matrix.one_apply, Prod.mk.injEq] using h i₁ i₂ j₁ j₂
  · intro h i₁ i₂ j₁ j₂
    have hEntry := congr_fun (congr_fun h (i₁, i₂)) (j₁, j₂)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at hEntry
    simpa [Matrix.one_apply, Prod.mk.injEq] using hEntry

/-- Entrywise quantum Yang--Baxter equation (YBE) at spectral parameters `(x, y, z)`:
$$R_{12}(x, y) R_{13}(x, z) R_{23}(y, z) = R_{23}(y, z) R_{13}(x, z) R_{12}(x, y).$$ -/
def SatisfiesYBEAt [Semiring K] (w : VertexWeights d K) (x y z : K) : Prop :=
  ∀ i₁ i₂ i₃ j₁ j₂ j₃ : Fin d,
    ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
      w.weight x y i₂ i₁ k₂ k₁ * w.weight x z i₃ k₁ k₃ j₁ * w.weight y z k₃ k₂ j₃ j₂ =
    ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
      w.weight y z i₃ i₂ k₃ k₂ * w.weight x z k₃ i₁ j₃ k₁ * w.weight x y k₂ k₁ j₂ j₁

/-- Characterization of `VertexWeights.SatisfiesYBEAt`. -/
@[simp, grind =]
theorem satisfiesYBEAt_iff [Semiring K] (w : VertexWeights d K) (x y z : K) :
    w.SatisfiesYBEAt x y z ↔
      ∀ i₁ i₂ i₃ j₁ j₂ j₃ : Fin d,
        ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
          w.weight x y i₂ i₁ k₂ k₁ * w.weight x z i₃ k₁ k₃ j₁ * w.weight y z k₃ k₂ j₃ j₂ =
        ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
          w.weight y z i₃ i₂ k₃ k₂ * w.weight x z k₃ i₁ j₃ k₁ * w.weight x y k₂ k₁ j₂ j₁ := by
  rfl

private theorem mul_rMatrix12_rMatrix13_rMatrix23_apply [Semiring K]
    (w : VertexWeights d K) (x y z : K) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin d) :
    (w.rMatrix12 x y * w.rMatrix13 x z * w.rMatrix23 y z) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        w.weight x y i₂ i₁ k₂ k₁ * w.weight x z i₃ k₁ k₃ j₁ * w.weight y z k₃ k₂ j₃ j₂ := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rMatrix12_apply, rMatrix13_apply,
    rMatrix23_apply]
  have hL :
      ∀ a b c : Fin d,
        (∑ p₁ : Fin d, ∑ p₂ : Fin d, ∑ p₃ : Fin d,
          (if i₃ = p₃ then w.weight x y i₂ i₁ p₂ p₁ else 0) *
            (if p₂ = b then w.weight x z p₃ p₁ c a else 0)) =
        ∑ k₁ : Fin d, w.weight x y i₂ i₁ b k₁ * w.weight x z i₃ k₁ c a := by
    intro a b c
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single i₃]
      · simp
      · intro p₃ _ hp₃
        simp [hp₃.symm]
      · intro h
        exact absurd (Finset.mem_univ i₃) h
    · intro p₂ _ hp₂
      apply Finset.sum_eq_zero
      intro p₃ _
      simp [hp₂]
    · intro h
      exact absurd (Finset.mem_univ b) h
  simp_rw [hL]
  rw [Finset.sum_eq_single j₁]
  · simp only [ite_true, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro c _
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ j₁) h

private theorem mul_rMatrix23_rMatrix13_rMatrix12_apply [Semiring K]
    (w : VertexWeights d K) (x y z : K) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin d) :
    (w.rMatrix23 y z * w.rMatrix13 x z * w.rMatrix12 x y) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        w.weight y z i₃ i₂ k₃ k₂ * w.weight x z k₃ i₁ j₃ k₁ * w.weight x y k₂ k₁ j₂ j₁ := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rMatrix12_apply, rMatrix13_apply,
    rMatrix23_apply]
  have hL :
      ∀ a b c : Fin d,
        (∑ p₁ : Fin d, ∑ p₂ : Fin d, ∑ p₃ : Fin d,
          (if i₁ = p₁ then w.weight y z i₃ i₂ p₃ p₂ else 0) *
            (if p₂ = b then w.weight x z p₃ p₁ c a else 0)) =
        ∑ k₃ : Fin d, w.weight y z i₃ i₂ k₃ b * w.weight x z k₃ i₁ c a := by
    intro a b c
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro p₂ _ hp₂
        apply Finset.sum_eq_zero
        intro p₃ _
        simp [hp₂]
      · intro h
        exact absurd (Finset.mem_univ b) h
    · intro p₁ _ hp₁
      apply Finset.sum_eq_zero
      intro p₂ _
      apply Finset.sum_eq_zero
      intro p₃ _
      simp [hp₁.symm]
    · intro h
      exact absurd (Finset.mem_univ i₁) h
  simp_rw [hL]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Finset.sum_eq_single j₃]
  · simp [Finset.sum_mul]
  · intro c _ hc
    simp [hc]
  · intro h
    exact absurd (Finset.mem_univ j₃) h

/-- Equivalence between the entrywise quantum Yang--Baxter equation and the matrix identity
$R_{12}(x, y) R_{13}(x, z) R_{23}(y, z) = R_{23}(y, z) R_{13}(x, z) R_{12}(x, y)$. -/
theorem satisfiesYBEAt_iff_rMatrix [Semiring K] (w : VertexWeights d K) (x y z : K) :
    w.SatisfiesYBEAt x y z ↔
      w.rMatrix12 x y * w.rMatrix13 x z * w.rMatrix23 y z =
        w.rMatrix23 y z * w.rMatrix13 x z * w.rMatrix12 x y := by
  constructor
  · intro h
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    rw [mul_rMatrix12_rMatrix13_rMatrix23_apply, mul_rMatrix23_rMatrix13_rMatrix12_apply]
    exact h i₁ i₂ i₃ j₁ j₂ j₃
  · intro h i₁ i₂ i₃ j₁ j₂ j₃
    have hEntry := congr_fun (congr_fun h (i₁, i₂, i₃)) (j₁, j₂, j₃)
    rwa [mul_rMatrix12_rMatrix13_rMatrix23_apply, mul_rMatrix23_rMatrix13_rMatrix12_apply] at hEntry

/-- Scaling invariance of the quantum Yang--Baxter equation over any commutative semiring. -/
theorem SatisfiesYBEAt.scale [CommSemiring K] {w : VertexWeights d K} {x y z : K}
    (f : K → K → K) (h : w.SatisfiesYBEAt x y z) :
    (w.scale f).SatisfiesYBEAt x y z := by
  intro i₁ i₂ i₃ j₁ j₂ j₃
  have hLHS :
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        (w.scale f).weight x y i₂ i₁ k₂ k₁ *
          (w.scale f).weight x z i₃ k₁ k₃ j₁ *
          (w.scale f).weight y z k₃ k₂ j₃ j₂ =
      (f x y * f x z * f y z) *
        ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
          w.weight x y i₂ i₁ k₂ k₁ * w.weight x z i₃ k₁ k₃ j₁ * w.weight y z k₃ k₂ j₃ j₂ := by
    simp only [scale_weight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ ?_
    ac_rfl
  have hRHS :
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        (w.scale f).weight y z i₃ i₂ k₃ k₂ *
          (w.scale f).weight x z k₃ i₁ j₃ k₁ *
          (w.scale f).weight x y k₂ k₁ j₂ j₁ =
      (f x y * f x z * f y z) *
        ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
          w.weight y z i₃ i₂ k₃ k₂ * w.weight x z k₃ i₁ j₃ k₁ * w.weight x y k₂ k₁ j₂ j₁ := by
    simp only [scale_weight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ ?_
    ac_rfl
  rw [hLHS, hRHS, h i₁ i₂ i₃ j₁ j₂ j₃]

/-- Scaling invariance of unitarity under a scale factor satisfying $f(x, y) f(y, x) = 1$. -/
theorem SatisfiesUnitarityAt.scale [CommSemiring K] {w : VertexWeights d K} {x y : K}
    (f : K → K → K) (hf : f x y * f y x = 1) (h : w.SatisfiesUnitarityAt x y) :
    (w.scale f).SatisfiesUnitarityAt x y := by
  intro i₁ i₂ j₁ j₂
  have hEq :
      ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        (w.scale f).weight x y i₂ i₁ k₂ k₁ * (w.scale f).weight y x k₁ k₂ j₁ j₂ =
      (f x y * f y x) *
        ∑ k₁ : Fin d, ∑ k₂ : Fin d,
          w.weight x y i₂ i₁ k₂ k₁ * w.weight y x k₁ k₂ j₁ j₂ := by
    simp only [scale_weight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ac_rfl
  rw [hEq, hf, one_mul, h i₁ i₂ j₁ j₂]

end UnitarityAndYBE

/-! ### 5. Single-vertex auxiliary matrix -/

section VertexMat

variable {d : ℕ} {K : Type*}

/-- The single-vertex auxiliary matrix acting on the horizontal edge space `Fin d` for fixed
vertical states `(i, k)` (bottom `i`, top `k`): its `(j, l)`-entry is `w.weight x y i j k l`. -/
def vertexMat (w : VertexWeights d K) (x y : K) (i k : Fin d) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun j l ↦ w.weight x y i j k l

/-- Definitional unfolding of `VertexWeights.vertexMat`. -/
theorem vertexMat_def (w : VertexWeights d K) (x y : K) (i k : Fin d) :
    w.vertexMat x y i k = Matrix.of fun j l ↦ w.weight x y i j k l := by
  rfl

/-- Entrywise evaluation of `VertexWeights.vertexMat`. -/
@[simp, grind =]
theorem vertexMat_apply (w : VertexWeights d K) (x y : K) (i k j l : Fin d) :
    w.vertexMat x y i k j l = w.weight x y i j k l := by
  rfl

/-- Rescaling vertex weights scales the single-vertex auxiliary matrix by `f x y`. -/
theorem vertexMat_scale [Mul K] (f : K → K → K) (w : VertexWeights d K) (x y : K)
    (i k : Fin d) :
    (w.scale f).vertexMat x y i k = f x y • w.vertexMat x y i k := by
  ext j l
  simp

/-- In a conserving vertex model, entries of `vertexMat` vanish unless `i + j = k + l`. -/
theorem vertexMat_conserving_eq_zero [Zero K] {w : VertexWeights d K} (hc : w.IsConserving)
    (x y : K) {i k j l : Fin d} (h : (i : ℕ) + (j : ℕ) ≠ (k : ℕ) + (l : ℕ)) :
    w.vertexMat x y i k j l = 0 :=
  hc.eq_zero_of_ne h

end VertexMat

end VertexWeights

/-! ### 6. Non-degenerate witnesses: straight-through and permutation models -/

section Witnesses

/-- The straight-through (identity) `d`-state vertex model with $R = I$: a vertex has weight `1`
if `i = k ∧ j = l`, and `0` otherwise. -/
def identityWeights (d : ℕ) (K : Type*) [Zero K] [One K] : VertexWeights d K where
  weight _ _ i j k l := if i = k ∧ j = l then 1 else 0

/-- Definitional unfolding of `identityWeights`. -/
theorem identityWeights_def (d : ℕ) (K : Type*) [Zero K] [One K] :
    identityWeights d K = ⟨fun _ _ i j k l ↦ if i = k ∧ j = l then 1 else 0⟩ := by
  rfl

/-- Entrywise evaluation of `identityWeights`. -/
@[simp, grind =]
theorem identityWeights_weight (d : ℕ) (K : Type*) [Zero K] [One K] (x y : K)
    (i j k l : Fin d) :
    (identityWeights d K).weight x y i j k l = if i = k ∧ j = l then 1 else 0 := by
  rfl

/-- The two-leg $R$-matrix of `identityWeights` is the identity matrix. -/
theorem identityWeights_rMatrix (d : ℕ) (K : Type*) [Zero K] [One K] (x y : K) :
    (identityWeights d K).rMatrix x y = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.one_apply, Prod.mk.injEq, and_comm]

/-- The leg-swapped $R$-matrix of `identityWeights` is the identity matrix. -/
theorem identityWeights_rMatrixSwap (d : ℕ) (K : Type*) [Zero K] [One K] (x y : K) :
    (identityWeights d K).rMatrixSwap x y = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.one_apply, Prod.mk.injEq]

/-- The straight-through vertex model is conserving. -/
theorem identityWeights_isConserving (d : ℕ) (K : Type*) [Zero K] [One K] :
    (identityWeights d K).IsConserving := by
  intro x y i j k l hne
  simp only [identityWeights_weight]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact absurd rfl hne
  · rfl

/-- The straight-through vertex model satisfies sum-to-unity at all spectral parameters. -/
theorem identityWeights_isSumToUnityAt (d : ℕ) (K : Type*) [AddCommMonoid K] [One K] (x y : K) :
    (identityWeights d K).IsSumToUnityAt x y := by
  intro i j
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Every state is a frozen boundary state for the straight-through vertex model. -/
theorem identityWeights_hasFrozenAt (d : ℕ) (K : Type*) [Zero K] [One K] (a : Fin d) (x y : K) :
    (identityWeights d K).HasFrozenAt a x y := by
  refine ⟨by simp, ?_, ?_⟩
  · intro k l hkl
    simp only [identityWeights_weight]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp at hkl
    · rfl
  · intro i j hij
    simp only [identityWeights_weight]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp at hij
    · rfl

/-- The straight-through vertex model satisfies unitarity at all spectral parameters. -/
theorem identityWeights_satisfiesUnitarityAt (d : ℕ) (K : Type*) [Semiring K] (x y : K) :
    (identityWeights d K).SatisfiesUnitarityAt x y := by
  rw [VertexWeights.satisfiesUnitarityAt_iff_rMatrix, identityWeights_rMatrix,
    identityWeights_rMatrixSwap, mul_one]

/-- The straight-through vertex model satisfies the quantum YBE at all spectral parameters. -/
theorem identityWeights_satisfiesYBEAt (d : ℕ) (K : Type*) [Semiring K] (x y z : K) :
    (identityWeights d K).SatisfiesYBEAt x y z := by
  rw [VertexWeights.satisfiesYBEAt_iff_rMatrix]
  have h12 : (identityWeights d K).rMatrix12 x y = 1 := by
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    simp only [VertexWeights.rMatrix12_apply, identityWeights_weight, Matrix.one_apply,
      Prod.mk.injEq]
    split_ifs <;> tauto
  have h13 : (identityWeights d K).rMatrix13 x z = 1 := by
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    simp only [VertexWeights.rMatrix13_apply, identityWeights_weight, Matrix.one_apply,
      Prod.mk.injEq]
    split_ifs <;> tauto
  have h23 : (identityWeights d K).rMatrix23 y z = 1 := by
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    simp only [VertexWeights.rMatrix23_apply, identityWeights_weight, Matrix.one_apply,
      Prod.mk.injEq]
    split_ifs <;> tauto
  rw [h12, h13, h23]

/-- The path-crossing (permutation) `d`-state vertex model with $R = P$: a vertex has weight `1`
if `i = l ∧ j = k`, and `0` otherwise. -/
def swapWeights (d : ℕ) (K : Type*) [Zero K] [One K] : VertexWeights d K where
  weight _ _ i j k l := if i = l ∧ j = k then 1 else 0

/-- Definitional unfolding of `swapWeights`. -/
theorem swapWeights_def (d : ℕ) (K : Type*) [Zero K] [One K] :
    swapWeights d K = ⟨fun _ _ i j k l ↦ if i = l ∧ j = k then 1 else 0⟩ := by
  rfl

/-- Entrywise evaluation of `swapWeights`. -/
@[simp, grind =]
theorem swapWeights_weight (d : ℕ) (K : Type*) [Zero K] [One K] (x y : K)
    (i j k l : Fin d) :
    (swapWeights d K).weight x y i j k l = if i = l ∧ j = k then 1 else 0 := by
  rfl

/-- The path-crossing vertex model is conserving. -/
theorem swapWeights_isConserving (d : ℕ) (K : Type*) [Zero K] [One K] :
    (swapWeights d K).IsConserving := by
  intro x y i j k l hne
  simp only [swapWeights_weight]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact absurd (Nat.add_comm _ _) hne
  · rfl

/-- The path-crossing vertex model satisfies sum-to-unity at all spectral parameters. -/
theorem swapWeights_isSumToUnityAt (d : ℕ) (K : Type*) [AddCommMonoid K] [One K] (x y : K) :
    (swapWeights d K).IsSumToUnityAt x y := by
  intro i j
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Every state is a frozen boundary state for the path-crossing vertex model. -/
theorem swapWeights_hasFrozenAt (d : ℕ) (K : Type*) [Zero K] [One K] (a : Fin d) (x y : K) :
    (swapWeights d K).HasFrozenAt a x y := by
  refine ⟨by simp, ?_, ?_⟩
  · intro k l hkl
    simp only [swapWeights_weight]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp at hkl
    · rfl
  · intro i j hij
    simp only [swapWeights_weight]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp at hij
    · rfl

/-- The path-crossing vertex model satisfies unitarity at all spectral parameters ($P^2 = I$). -/
theorem swapWeights_satisfiesUnitarityAt (d : ℕ) (K : Type*) [Semiring K] (x y : K) :
    (swapWeights d K).SatisfiesUnitarityAt x y := by
  intro i₁ i₂ j₁ j₂
  rw [Finset.sum_eq_single i₂]
  · rw [Finset.sum_eq_single i₁]
    · simp [and_comm]
    · intro k₂ _ hk₂
      simp [Ne.symm hk₂]
    · intro h
      exact absurd (Finset.mem_univ i₁) h
  · intro k₁ _ hk₁
    apply Finset.sum_eq_zero
    intro k₂ _
    simp [Ne.symm hk₁]
  · intro h
    exact absurd (Finset.mem_univ i₂) h

/-- The path-crossing vertex model satisfies the quantum YBE at all spectral parameters
($P_{12} P_{13} P_{23} = P_{23} P_{13} P_{12}$). -/
theorem swapWeights_satisfiesYBEAt (d : ℕ) (K : Type*) [Semiring K] (x y z : K) :
    (swapWeights d K).SatisfiesYBEAt x y z := by
  intro i₁ i₂ i₃ j₁ j₂ j₃
  have hLHS :
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        (swapWeights d K).weight x y i₂ i₁ k₂ k₁ *
          (swapWeights d K).weight x z i₃ k₁ k₃ j₁ *
          (swapWeights d K).weight y z k₃ k₂ j₃ j₂ =
      if i₁ = j₃ ∧ i₂ = j₂ ∧ i₃ = j₁ then (1 : K) else 0 := by
    rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single i₂]
        · simp only [swapWeights_weight, true_and, ↓reduceIte, one_mul]
          split_ifs <;> simp_all
        · intro k₃ _ hk₃
          simp [Ne.symm hk₃]
        · intro h
          exact absurd (Finset.mem_univ i₂) h
      · intro k₂ _ hk₂
        apply Finset.sum_eq_zero
        intro k₃ _
        simp [Ne.symm hk₂]
      · intro h
        exact absurd (Finset.mem_univ i₁) h
    · intro k₁ _ hk₁
      apply Finset.sum_eq_zero
      intro k₂ _
      apply Finset.sum_eq_zero
      intro k₃ _
      simp [Ne.symm hk₁]
    · intro h
      exact absurd (Finset.mem_univ i₂) h
  have hRHS :
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        (swapWeights d K).weight y z i₃ i₂ k₃ k₂ *
          (swapWeights d K).weight x z k₃ i₁ j₃ k₁ *
          (swapWeights d K).weight x y k₂ k₁ j₂ j₁ =
      if i₁ = j₃ ∧ i₂ = j₂ ∧ i₃ = j₁ then (1 : K) else 0 := by
    rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single i₃]
      · rw [Finset.sum_eq_single i₂]
        · simp only [swapWeights_weight, true_and, ↓reduceIte, one_mul]
          split_ifs <;> simp_all
        · intro k₃ _ hk₃
          simp [Ne.symm hk₃]
        · intro h
          exact absurd (Finset.mem_univ i₂) h
      · intro k₂ _ hk₂
        apply Finset.sum_eq_zero
        intro k₃ _
        simp [Ne.symm hk₂]
      · intro h
        exact absurd (Finset.mem_univ i₃) h
    · intro k₁ _ hk₁
      apply Finset.sum_eq_zero
      intro k₂ _
      apply Finset.sum_eq_zero
      intro k₃ _
      by_cases h2 : k₂ = i₃
      · subst h2
        by_cases h3 : k₃ = i₂
        · subst h3
          simp [Ne.symm hk₁]
        · simp [Ne.symm h3]
      · simp [Ne.symm h2]
    · intro h
      exact absurd (Finset.mem_univ i₂) h
  rw [hLHS, hRHS]

/-- For `2 ≤ d` over any nontrivial semiring `K`, the straight-through and path-crossing vertex
models are distinct. -/
theorem identityWeights_ne_swapWeights {d : ℕ} (hd : 2 ≤ d) (K : Type*)
    [Semiring K] [Nontrivial K] :
    identityWeights d K ≠ swapWeights d K := by
  intro h
  have hEntry :=
    congrArg (fun w ↦ w.weight 0 0 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩) h
  simp at hEntry

end Witnesses

end VertexModel
