/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HallAlgebra.EulerForm
public import PaperLib.RepresentationTheory.Quiver.OrientedPath
public import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths
public import TauCeti.RepresentationTheory.Quiver.D4.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Admissible
public import TauCeti.RepresentationTheory.Quiver.Reflection.Coxeter
public import TauCeti.RepresentationTheory.Quiver.Reflection.Source.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Simple.ExtEuler

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.TakeDrop
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Basic
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
import TauCeti.RepresentationTheory.Quiver.Acyclic.TopologicalSort
import TauCeti.RepresentationTheory.Quiver.D4.EulerForm
import TauCeti.RepresentationTheory.Quiver.D4.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.EulerForm
import TauCeti.RepresentationTheory.Quiver.FirstArrow
import TauCeti.RepresentationTheory.Quiver.LastArrow
import TauCeti.RepresentationTheory.Quiver.Reflection.Acyclic
import TauCeti.RepresentationTheory.Quiver.Reflection.Basic
import TauCeti.RepresentationTheory.Quiver.Reflection.DimensionVector
import TauCeti.RepresentationTheory.Quiver.Reflection.EulerForm
import TauCeti.RepresentationTheory.Quiver.Reflection.Iterate
import TauCeti.RepresentationTheory.Quiver.Reflection.Representation
import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Acyclic
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.EulerForm
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.ExtEuler
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Module
import TauCeti.RepresentationTheory.Quiver.Representation.Simple
import TauCeti.RepresentationTheory.Quiver.Representation.VertexSimpleModule

/-!
# Ringel–Euler Forms, Cartan Matrices, Coxeter Transformations, and BGP Reflection Dimensions

This module bridges the canonical combinatorial Euler and Tits forms (`TauCeti.eulerForm`,
`TauCeti.titsPolarForm`, `TauCeti.titsForm`) of a finite acyclic quiver `Q`, the path-algebra
Cartan matrix $C_Q$ counting paths between vertices, the Auslander–Reiten Coxeter matrix
$\Phi_Q = -C_Q^{\mathsf{T}} C_Q^{-1}$, Bernstein–Gelfand–Ponomarev reflection functors at sinks
and sources, and explicit witnesses on the Dynkin quivers
`TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)` ($A_3$) and `TauCeti.Quiver.D4` ($D_4$).

## Main definitions

* `RepresentationTheory.QuiverPathInterop.adjacencyMatrix`,
  `RepresentationTheory.QuiverPathInterop.eulerMatrix`,
  `RepresentationTheory.QuiverPathInterop.cartanMatrix`: the adjacency matrix $A_Q$, Euler matrix
  $E_Q = I - A_Q$, and path-algebra Cartan matrix $C_Q$ of a finite acyclic quiver.
* `RepresentationTheory.QuiverPathInterop.coxeterMatrix`,
  `RepresentationTheory.QuiverPathInterop.coxeterInvMatrix`,
  `RepresentationTheory.QuiverPathInterop.coxeterEquiv`: the integral Coxeter transformation
  $\Phi_Q = -C_Q^{\mathsf{T}} C_Q^{-1}$ and its inverse $\Phi_Q^{-1} = -C_Q E_Q$ as a linear
  automorphism of $\mathbb{Z}^Q$.

## Main results

* `RepresentationTheory.QuiverPathInterop.ringelEulerBilinearForm`: bridge theorem connecting
  `TauCeti.eulerForm`, `TauCeti.titsPolarForm`, `TauCeti.titsForm`, `1 - adjacencyMatrix Q`, and
  `HallAlgebra.eulerChar (HallAlgebra.quiverExtDim Q)`.
* `RepresentationTheory.QuiverPathInterop.acyclicCartanMatrix_invertible_coxeter`: invertibility of
  $C_Q$ with $C_Q^{-1} = (I - A_Q)^{\mathsf{T}}$, Serre–Auslander–Reiten duality
  $\langle e, \Phi_Q d \rangle_Q = -\langle d, e \rangle_Q$, and $\Phi_Q$-invariance of
  `TauCeti.eulerForm`, `TauCeti.titsPolarForm`, and `TauCeti.titsForm`.
* `RepresentationTheory.QuiverPathInterop.sinkReflection_dimVector_action` and
  `RepresentationTheory.QuiverPathInterop.sourceReflection_dimVector_action`: dimension-vector
  transformations of BGP reflection functors at sinks and sources.
* `RepresentationTheory.QuiverPathInterop.sinkAdmissibleList_eq_coxeter`: along any
  sink-admissible vertex ordering, the composite of BGP simple reflections equals multiplication
  by $\Phi_Q$ (and its reverse equals $\Phi_Q^{-1}$).
* `RepresentationTheory.QuiverPathInterop.dynkinA3_cartan_coxeter_witness` and
  `RepresentationTheory.QuiverPathInterop.dynkinD4_cartan_coxeter_witness`: explicit Cartan and
  Coxeter matrix witnesses on $A_3$ and $D_4$.
-/

public section

namespace RepresentationTheory.QuiverPathInterop

open _root_.Quiver CategoryTheory
open scoped BigOperators Matrix

universe u v w t

section AdjacencyEulerCartan

variable (Q : Type u) [Quiver.{v} Q]

/-- The arrow-count adjacency matrix $A_Q$ with entry $(i, j)$ equal to
$\#(i \longrightarrow j)$. -/
@[expose]
def adjacencyMatrix [∀ a b : Q, Fintype (a ⟶ b)] : Matrix Q Q ℤ :=
  Matrix.of fun i j : Q ↦ (Fintype.card (i ⟶ j) : ℤ)

/-- Entrywise evaluation of `adjacencyMatrix`. -/
@[simp]
theorem adjacencyMatrix_apply [∀ a b : Q, Fintype (a ⟶ b)] (i j : Q) :
    adjacencyMatrix Q i j = (Fintype.card (i ⟶ j) : ℤ) := rfl

/-- The Euler matrix $E_Q = I - A_Q$ of a finite quiver $Q$. -/
@[expose]
def eulerMatrix [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] : Matrix Q Q ℤ :=
  1 - adjacencyMatrix Q

/-- Entrywise evaluation of `eulerMatrix`. -/
@[simp]
theorem eulerMatrix_apply [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (i j : Q) :
    eulerMatrix Q i j = (if i = j then 1 else 0) - (Fintype.card (i ⟶ j) : ℤ) := by
  simp [eulerMatrix, Matrix.one_apply]

/-- Matrix representation of the Ringel–Euler bilinear form:
$\langle d, e \rangle_Q = d \cdot (E_Q e)$. -/
theorem ringelEulerBilinearForm_eq_dotProduct_mulVec
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (d e : Q → ℤ) :
    TauCeti.eulerForm Q d e = dotProduct d (eulerMatrix Q *ᵥ e) := by
  rw [TauCeti.eulerForm_eq_sum_card]
  simp only [dotProduct, Matrix.mulVec, eulerMatrix, Matrix.sub_apply, Matrix.one_apply,
    adjacencyMatrix_apply]
  have h1 : ∀ a : Q,
      d a * ∑ b : Q, ((if a = b then (1 : ℤ) else 0) - (Fintype.card (a ⟶ b) : ℤ)) * e b =
        d a * e a - ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (d a * e b) := by
    intro a
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp only [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_sub_distrib]

/-- Bridge theorem for the Ringel–Euler and Tits forms on a finite quiver: matrix representation
via `1 - adjacencyMatrix Q`, polar identity
`2 * TauCeti.titsForm Q d = TauCeti.titsPolarForm Q d d`, and Hall-algebra Euler characteristic
agreement on natural dimension vectors. -/
theorem ringelEulerBilinearForm
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (d e : Q → ℤ) (d₁ d₂ : Q → ℕ) :
    TauCeti.eulerForm Q d e = dotProduct d ((1 - adjacencyMatrix Q) *ᵥ e) ∧
      2 * TauCeti.titsForm Q d = TauCeti.titsPolarForm Q d d ∧
      TauCeti.eulerForm Q (fun i ↦ (d₁ i : ℤ)) (fun i ↦ (d₂ i : ℤ)) =
        HallAlgebra.eulerChar (HallAlgebra.quiverExtDim Q) d₁ d₂ := by
  refine ⟨ringelEulerBilinearForm_eq_dotProduct_mulVec Q d e, ?_, ?_⟩
  · rw [TauCeti.titsForm_def, TauCeti.titsPolarForm_def]
    ring
  · simpa only [HallAlgebra.natCastDimVecHom_def] using
      (HallAlgebra.isEulerDescent_eulerForm Q d₁ d₂)

/-- Coordinate formula for `TauCeti.eulerForm`. -/
theorem ringelEulerBilinearForm_apply
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d e : Q → ℤ) :
    TauCeti.eulerForm Q d e =
      (∑ v : Q, d v * e v) -
        ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (d a * e b) :=
  TauCeti.eulerForm_eq_sum_card Q d e

/-- Bridge from `TauCeti.eulerForm` to `HallAlgebra.quiverExtDim` and the Ext-Euler
characteristic `TauCeti.extEuler` of a vertex simple module over `kQ`. -/
theorem ringelEulerBilinearForm_eq_quiverExtEuler
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {k : Type (max u v)} [Field k]
    (i : Q) (Y : ModuleCat.{max u v} (TauCeti.pathAlgebra k Q))
    (hYi : FiniteDimensional k
      (((TauCeti.quiverRepFunctor k Q).obj Y).obj ((Paths.of Q).obj i)))
    (hY : ∀ j : Q, (i ⟶ j) → FiniteDimensional k
      (((TauCeti.quiverRepFunctor k Q).obj Y).obj ((Paths.of Q).obj j))) :
    TauCeti.eulerForm Q
        (fun j ↦ (TauCeti.dimVector
          ((TauCeti.quiverRepFunctor k Q).obj (TauCeti.vertexSimpleModule k Q i)) j : ℤ))
        (fun j ↦ (TauCeti.dimVector ((TauCeti.quiverRepFunctor k Q).obj Y) j : ℤ)) =
      HallAlgebra.eulerChar (HallAlgebra.quiverExtDim Q)
        (TauCeti.dimVector
          ((TauCeti.quiverRepFunctor k Q).obj (TauCeti.vertexSimpleModule k Q i)))
        (TauCeti.dimVector ((TauCeti.quiverRepFunctor k Q).obj Y)) ∧
      TauCeti.eulerForm Q
        (fun j ↦ (TauCeti.dimVector
          ((TauCeti.quiverRepFunctor k Q).obj (TauCeti.vertexSimpleModule k Q i)) j : ℤ))
        (fun j ↦ (TauCeti.dimVector ((TauCeti.quiverRepFunctor k Q).obj Y) j : ℤ)) =
      TauCeti.extEuler k (TauCeti.isEulerAdmissible_vertexSimpleModule k Q i Y hYi hY) := by
  refine ⟨?_, ?_⟩
  · simpa only [HallAlgebra.natCastDimVecHom_def] using
      (HallAlgebra.eulerChar_quiverExtDim_dimVector (Q := Q)
        ((TauCeti.quiverRepFunctor k Q).obj (TauCeti.vertexSimpleModule k Q i))
        ((TauCeti.quiverRepFunctor k Q).obj Y)).symm
  · exact (TauCeti.extEuler_vertexSimpleModule_eq_eulerForm k Q i Y hYi hY).symm

/-- Evaluation of `TauCeti.titsPolarForm` as the symmetrization of `TauCeti.eulerForm`. -/
theorem symmetrizedTitsForm_apply
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d e : Q → ℤ) :
    TauCeti.titsPolarForm Q d e = TauCeti.eulerForm Q d e + TauCeti.eulerForm Q e d :=
  TauCeti.titsPolarForm_def Q d e

/-- Bridge identifying `TauCeti.titsPolarForm` on natural dimension vectors with
`HallAlgebra.symmetricEulerChar` on `HallAlgebra.quiverExtDim`. -/
theorem symmetrizedTitsForm_eq_quiverExtEuler
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d₁ d₂ : Q → ℕ) :
    TauCeti.titsPolarForm Q (fun i ↦ (d₁ i : ℤ)) (fun i ↦ (d₂ i : ℤ)) =
      HallAlgebra.symmetricEulerChar (HallAlgebra.quiverExtDim Q) d₁ d₂ := by
  simpa only [HallAlgebra.natCastDimVecHom_def] using
    (HallAlgebra.symmetricEulerChar_quiverExtDim Q d₁ d₂).symm

/-- Polar identity $2 q_Q(d) = (d, d)_Q$ relating `TauCeti.titsForm` and
`TauCeti.titsPolarForm`. -/
theorem two_mul_titsQuadraticForm_eq
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℤ) :
    2 * TauCeti.titsForm Q d = TauCeti.titsPolarForm Q d d := by
  rw [TauCeti.titsForm_def, TauCeti.titsPolarForm_def]
  ring

private theorem finite_path_of_isAcyclic [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) (a b : Q) :
    Finite (Quiver.Path a b) := by
  have : Finite (Σ x y : Q, Quiver.Path x y) := TauCeti.finite_paths_of_isAcyclic hQ
  exact Finite.of_injective (fun p : Quiver.Path a b ↦ (⟨a, b, p⟩ : Σ x y : Q, Quiver.Path x y))
    fun _ _ h ↦ by simpa using h

/-- The path-algebra Cartan matrix $C_Q$ of a finite acyclic quiver $Q$, whose $(i, j)$-entry
counts paths $j \to i$ in $Q$ (guaranteed finite by acyclicity `hQ`). -/
@[expose]
noncomputable def cartanMatrix [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) : Matrix Q Q ℤ :=
  Matrix.of fun i j : Q ↦
    have _ : Finite (Σ x y : Q, Quiver.Path x y) := TauCeti.finite_paths_of_isAcyclic hQ
    have _ : Finite (Quiver.Path j i) :=
      Finite.of_injective (fun p : Quiver.Path j i ↦ (⟨j, i, p⟩ : Σ x y : Q, Quiver.Path x y))
        fun _ _ h ↦ by simpa using h
    (Nat.card (Quiver.Path j i) : ℤ)

/-- Entrywise evaluation of `cartanMatrix`. -/
@[simp]
theorem cartanMatrix_apply [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) (i j : Q) :
    cartanMatrix Q hQ i j = (Nat.card (Quiver.Path j i) : ℤ) := rfl

/-- The $j$-th column of `cartanMatrix` equals the dimension vector of the indecomposable projective
representation $P_j$. -/
theorem cartanMatrix_eq_dimVector_indecProj [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) {k : Type w} [Field k] (i j : Q) :
    cartanMatrix Q hQ i j = (TauCeti.dimVector (TauCeti.indecProjRep k Q j) i : ℤ) := by
  rw [cartanMatrix_apply, TauCeti.dimVector_indecProjRep]

/-- Homological interpretation of the Cartan matrix entries:
$(C_Q)_{i, j} = \dim_k \mathrm{Hom}(P_i, P_j)$. -/
theorem cartanMatrix_eq_finrank_hom_indecProj [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) {k : Type w} [Field k] (i j : Q) :
    cartanMatrix Q hQ i j =
      (Module.finrank k (TauCeti.indecProjRep k Q i ⟶ TauCeti.indecProjRep k Q j) : ℤ) := by
  rw [cartanMatrix_apply, TauCeti.finrank_hom_indecProjRep_indecProjRep]

/-- Right-inverse identity $C_Q E_Q^{\mathsf{T}} = I$ for a finite acyclic quiver $Q$. -/
theorem cartanMatrix_mul_transpose_eulerMatrix
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (hQ : TauCeti.Quiver.IsAcyclic Q) :
    cartanMatrix Q hQ * (eulerMatrix Q)ᵀ = 1 := by
  have : ∀ a b : Q, Finite (Quiver.Path a b) := finite_path_of_isAcyclic Q hQ
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hright := TauCeti.eulerForm_card_path_right Q (Pi.single j (1 : ℤ)) i
  rw [ringelEulerBilinearForm_eq_dotProduct_mulVec, dotProduct] at hright
  have hsingle : (∑ a : Q, (Pi.single j (1 : ℤ) : Q → ℤ) a *
      (eulerMatrix Q *ᵥ fun v ↦ (Nat.card (Quiver.Path v i) : ℤ)) a) =
      (eulerMatrix Q *ᵥ fun v ↦ (Nat.card (Quiver.Path v i) : ℤ)) j := by
    simp [Pi.single_apply, ite_mul]
  rw [hsingle] at hright
  have hsum : (∑ k : Q, cartanMatrix Q hQ i k * (eulerMatrix Q)ᵀ k j) =
      (eulerMatrix Q *ᵥ fun v ↦ (Nat.card (Quiver.Path v i) : ℤ)) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cartanMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact mul_comm _ _
  rw [hsum, hright, Pi.single_apply]

/-- Left-inverse identity $E_Q^{\mathsf{T}} C_Q = I$ for a finite acyclic quiver $Q$. -/
theorem transpose_eulerMatrix_mul_cartanMatrix
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (hQ : TauCeti.Quiver.IsAcyclic Q) :
    (eulerMatrix Q)ᵀ * cartanMatrix Q hQ = 1 := by
  have : ∀ a b : Q, Finite (Quiver.Path a b) := finite_path_of_isAcyclic Q hQ
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hleft := TauCeti.eulerForm_card_path_left Q j (Pi.single i (1 : ℤ))
  rw [ringelEulerBilinearForm_eq_dotProduct_mulVec] at hleft
  simp only [dotProduct, Matrix.mulVec] at hleft
  have hswap : (∑ a : Q, (Nat.card (Quiver.Path j a) : ℤ) *
        ∑ b : Q, eulerMatrix Q a b * (Pi.single i (1 : ℤ) : Q → ℤ) b) =
      ∑ a : Q, (eulerMatrix Q)ᵀ i a * cartanMatrix Q hQ a j := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.transpose_apply, cartanMatrix_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_comm _ _
  rw [← hswap, hleft, Pi.single_apply]
  simp only [eq_comm]

/-- Transpose identity $C_Q^{\mathsf{T}} E_Q = I$. -/
theorem transpose_cartanMatrix_mul_eulerMatrix
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (hQ : TauCeti.Quiver.IsAcyclic Q) :
    (cartanMatrix Q hQ)ᵀ * eulerMatrix Q = 1 := by
  have h := congrArg Matrix.transpose (transpose_eulerMatrix_mul_cartanMatrix Q hQ)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h

/-- Transpose identity $E_Q C_Q^{\mathsf{T}} = I$. -/
theorem eulerMatrix_mul_transpose_cartanMatrix
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (hQ : TauCeti.Quiver.IsAcyclic Q) :
    eulerMatrix Q * (cartanMatrix Q hQ)ᵀ = 1 := by
  have h := congrArg Matrix.transpose (cartanMatrix_mul_transpose_eulerMatrix Q hQ)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h

/-- The integral Cartan matrix of a finite acyclic quiver is a unit in $M_Q(\mathbb{Z})$. -/
theorem isUnit_cartanMatrix [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)] [DecidableEq Q]
    (hQ : TauCeti.Quiver.IsAcyclic Q) :
    IsUnit (cartanMatrix Q hQ) := by
  let _ : ∀ a b : Q, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  exact ⟨⟨cartanMatrix Q hQ, (eulerMatrix Q)ᵀ,
    cartanMatrix_mul_transpose_eulerMatrix Q hQ,
    transpose_eulerMatrix_mul_cartanMatrix Q hQ⟩, rfl⟩

/-- Explicit integral inverse of the Cartan matrix: $C_Q^{-1} = (I - A_Q)^{\mathsf{T}}$. -/
theorem cartanMatrix_inv_eq_transpose_eulerMatrix
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (hQ : TauCeti.Quiver.IsAcyclic Q) :
    (cartanMatrix Q hQ)⁻¹ = (1 - adjacencyMatrix Q)ᵀ :=
  Matrix.inv_eq_right_inv (cartanMatrix_mul_transpose_eulerMatrix Q hQ)

end AdjacencyEulerCartan

section CoxeterTransformation

variable (Q : Type u) [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]

/-- The Auslander–Reiten Coxeter matrix $\Phi_Q = -C_Q^{\mathsf{T}} C_Q^{-1} =
-C_Q^{\mathsf{T}} E_Q^{\mathsf{T}}$ of a finite acyclic quiver $Q$. -/
@[expose]
noncomputable def coxeterMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) : Matrix Q Q ℤ :=
  -(cartanMatrix Q hQ)ᵀ * (eulerMatrix Q)ᵀ

/-- Unapplied definitional identity for `coxeterMatrix`. -/
theorem coxeterMatrix_def (hQ : TauCeti.Quiver.IsAcyclic Q) :
    coxeterMatrix Q hQ = -(cartanMatrix Q hQ)ᵀ * (eulerMatrix Q)ᵀ := rfl

/-- Standard Auslander–Reiten formula $\Phi_Q = -C_Q^{\mathsf{T}} C_Q^{-1}$. -/
theorem coxeterMatrix_eq_neg_transpose_mul_inv (hQ : TauCeti.Quiver.IsAcyclic Q) :
    coxeterMatrix Q hQ = -(cartanMatrix Q hQ)ᵀ * (cartanMatrix Q hQ)⁻¹ := by
  rw [coxeterMatrix_def, cartanMatrix_inv_eq_transpose_eulerMatrix Q hQ]
  rfl

/-- Inverse Auslander–Reiten Coxeter matrix $\Phi_Q^{-1} = -C_Q E_Q$. -/
@[expose]
noncomputable def coxeterInvMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) : Matrix Q Q ℤ :=
  -cartanMatrix Q hQ * eulerMatrix Q

/-- Unapplied definitional identity for `coxeterInvMatrix`. -/
theorem coxeterInvMatrix_def (hQ : TauCeti.Quiver.IsAcyclic Q) :
    coxeterInvMatrix Q hQ = -cartanMatrix Q hQ * eulerMatrix Q := rfl

/-- Right-inverse relation $\Phi_Q \Phi_Q^{-1} = I$. -/
theorem coxeterMatrix_mul_coxeterInvMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    coxeterMatrix Q hQ * coxeterInvMatrix Q hQ = 1 := by
  rw [coxeterMatrix_def, coxeterInvMatrix_def, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  calc
    (cartanMatrix Q hQ)ᵀ * (eulerMatrix Q)ᵀ * (cartanMatrix Q hQ * eulerMatrix Q)
      = (cartanMatrix Q hQ)ᵀ * (((eulerMatrix Q)ᵀ * cartanMatrix Q hQ) * eulerMatrix Q) := by
          simp only [Matrix.mul_assoc]
    _ = (cartanMatrix Q hQ)ᵀ * (1 * eulerMatrix Q) := by
          rw [transpose_eulerMatrix_mul_cartanMatrix Q hQ]
    _ = (cartanMatrix Q hQ)ᵀ * eulerMatrix Q := by rw [Matrix.one_mul]
    _ = 1 := transpose_cartanMatrix_mul_eulerMatrix Q hQ

/-- Left-inverse relation $\Phi_Q^{-1} \Phi_Q = I$. -/
theorem coxeterInvMatrix_mul_coxeterMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    coxeterInvMatrix Q hQ * coxeterMatrix Q hQ = 1 := by
  rw [coxeterMatrix_def, coxeterInvMatrix_def, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  calc
    cartanMatrix Q hQ * eulerMatrix Q * ((cartanMatrix Q hQ)ᵀ * (eulerMatrix Q)ᵀ)
      = cartanMatrix Q hQ * ((eulerMatrix Q * (cartanMatrix Q hQ)ᵀ) * (eulerMatrix Q)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = cartanMatrix Q hQ * (1 * (eulerMatrix Q)ᵀ) := by
          rw [eulerMatrix_mul_transpose_cartanMatrix Q hQ]
    _ = cartanMatrix Q hQ * (eulerMatrix Q)ᵀ := by rw [Matrix.one_mul]
    _ = 1 := cartanMatrix_mul_transpose_eulerMatrix Q hQ

/-- The Coxeter transformation on the dimension-vector lattice $Q \to \mathbb{Z}$ as a
$\mathbb{Z}$-linear automorphism. -/
noncomputable def coxeterEquiv (hQ : TauCeti.Quiver.IsAcyclic Q) : (Q → ℤ) ≃ₗ[ℤ] (Q → ℤ) :=
  Matrix.toLin'OfInv (coxeterInvMatrix_mul_coxeterMatrix Q hQ)
    (coxeterMatrix_mul_coxeterInvMatrix Q hQ)

/-- Forward evaluation of `coxeterEquiv`. -/
@[simp]
theorem coxeterEquiv_apply (hQ : TauCeti.Quiver.IsAcyclic Q) (d : Q → ℤ) :
    coxeterEquiv Q hQ d = coxeterMatrix Q hQ *ᵥ d := by
  funext v
  rw [coxeterEquiv, Matrix.toLin'OfInv_apply, Matrix.toLin'_apply]

/-- Inverse evaluation of `coxeterEquiv`. -/
@[simp]
theorem coxeterEquiv_symm_apply (hQ : TauCeti.Quiver.IsAcyclic Q) (d : Q → ℤ) :
    (coxeterEquiv Q hQ).symm d = coxeterInvMatrix Q hQ *ᵥ d := by
  funext v
  rw [coxeterEquiv, Matrix.toLin'OfInv_symm_apply, Matrix.toLin'_apply]

/-- Helper identity $E_Q \Phi_Q = -E_Q^{\mathsf{T}}$ driving Serre–Auslander–Reiten duality. -/
private theorem eulerMatrix_mul_coxeterMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    eulerMatrix Q * coxeterMatrix Q hQ = -(eulerMatrix Q)ᵀ := by
  rw [coxeterMatrix_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    eulerMatrix_mul_transpose_cartanMatrix Q hQ, Matrix.one_mul]

/-- Auslander–Reiten / Serre homological duality for `TauCeti.eulerForm`:
$\langle e, \Phi_Q d \rangle_Q = -\langle d, e \rangle_Q$. -/
theorem ringelEulerBilinearForm_coxeter_right (hQ : TauCeti.Quiver.IsAcyclic Q) (d e : Q → ℤ) :
    TauCeti.eulerForm Q e (coxeterMatrix Q hQ *ᵥ d) = -TauCeti.eulerForm Q d e := by
  rw [ringelEulerBilinearForm_eq_dotProduct_mulVec, ringelEulerBilinearForm_eq_dotProduct_mulVec,
    Matrix.mulVec_mulVec, eulerMatrix_mul_coxeterMatrix Q hQ, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]

/-- $\Phi_Q$-invariance of `TauCeti.eulerForm`:
$\langle \Phi_Q d, \Phi_Q e \rangle_Q = \langle d, e \rangle_Q$. -/
theorem ringelEulerBilinearForm_coxeter_invariant (hQ : TauCeti.Quiver.IsAcyclic Q)
    (d e : Q → ℤ) :
    TauCeti.eulerForm Q (coxeterMatrix Q hQ *ᵥ d) (coxeterMatrix Q hQ *ᵥ e) =
      TauCeti.eulerForm Q d e := by
  rw [ringelEulerBilinearForm_coxeter_right Q hQ e (coxeterMatrix Q hQ *ᵥ d),
    ringelEulerBilinearForm_coxeter_right Q hQ d e, neg_neg]

/-- $\Phi_Q$-invariance of `TauCeti.titsPolarForm`. -/
theorem symmetrizedTitsForm_coxeter_invariant (hQ : TauCeti.Quiver.IsAcyclic Q) (d e : Q → ℤ) :
    TauCeti.titsPolarForm Q (coxeterMatrix Q hQ *ᵥ d) (coxeterMatrix Q hQ *ᵥ e) =
      TauCeti.titsPolarForm Q d e := by
  rw [TauCeti.titsPolarForm_def, TauCeti.titsPolarForm_def,
    ringelEulerBilinearForm_coxeter_invariant Q hQ d e,
    ringelEulerBilinearForm_coxeter_invariant Q hQ e d]

/-- $\Phi_Q$-invariance of `TauCeti.titsForm`. -/
theorem titsForm_coxeter_invariant (hQ : TauCeti.Quiver.IsAcyclic Q) (d : Q → ℤ) :
    TauCeti.titsForm Q (coxeterMatrix Q hQ *ᵥ d) = TauCeti.titsForm Q d := by
  rw [TauCeti.titsForm_def, TauCeti.titsForm_def,
    ringelEulerBilinearForm_coxeter_invariant Q hQ d d]

/-- Headline Cartan–Coxeter theorem for finite acyclic quivers: unimodular invertibility of
$C_Q$ with inverse $(I - A_Q)^{\mathsf{T}}$, the Auslander–Reiten formula
$\Phi_Q = -C_Q^{\mathsf{T}} C_Q^{-1}$, two-sided invertibility of $\Phi_Q$, Serre homological
duality $\langle e, \Phi_Q d \rangle_Q = -\langle d, e \rangle_Q$, and $\Phi_Q$-invariance of
both `TauCeti.eulerForm` and `TauCeti.titsForm`. -/
theorem acyclicCartanMatrix_invertible_coxeter (hQ : TauCeti.Quiver.IsAcyclic Q) :
    IsUnit (cartanMatrix Q hQ) ∧
      (cartanMatrix Q hQ)⁻¹ = (1 - adjacencyMatrix Q)ᵀ ∧
      coxeterMatrix Q hQ = -(cartanMatrix Q hQ)ᵀ * (cartanMatrix Q hQ)⁻¹ ∧
      coxeterMatrix Q hQ * coxeterInvMatrix Q hQ = 1 ∧
      coxeterInvMatrix Q hQ * coxeterMatrix Q hQ = 1 ∧
      (∀ d e : Q → ℤ,
        TauCeti.eulerForm Q e (coxeterMatrix Q hQ *ᵥ d) = -TauCeti.eulerForm Q d e) ∧
      (∀ d e : Q → ℤ,
        TauCeti.eulerForm Q (coxeterMatrix Q hQ *ᵥ d) (coxeterMatrix Q hQ *ᵥ e) =
          TauCeti.eulerForm Q d e) ∧
      (∀ d : Q → ℤ, TauCeti.titsForm Q (coxeterMatrix Q hQ *ᵥ d) = TauCeti.titsForm Q d) :=
  ⟨isUnit_cartanMatrix Q hQ,
    cartanMatrix_inv_eq_transpose_eulerMatrix Q hQ,
    coxeterMatrix_eq_neg_transpose_mul_inv Q hQ,
    coxeterMatrix_mul_coxeterInvMatrix Q hQ,
    coxeterInvMatrix_mul_coxeterMatrix Q hQ,
    ringelEulerBilinearForm_coxeter_right Q hQ,
    ringelEulerBilinearForm_coxeter_invariant Q hQ,
    titsForm_coxeter_invariant Q hQ⟩

end CoxeterTransformation

section ReflectionFunctorsAndCoxeterFactorization

variable {k : Type t} {Q : Type u} [Field k] [Quiver.{v} Q] [Fintype Q]
  [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]

/-- At a sink $i$, the BGP reflection functor `TauCeti.reflectRep` transforms the dimension vector
of a representation with surjective incoming sum and finite-dimensional incoming source spaces by
`TauCeti.vertexPreReflection Q i`, while annihilating the vertex simple $S_i$. -/
theorem sinkReflection_dimVector_action
    (M : TauCeti.QuiverRep k Q) {i : Q} (hi : TauCeti.Quiver.IsSink i)
    (hM : ∀ e : Σ b : Q, (b ⟶ i), FiniteDimensional k (M.obj e.1))
    (hs : Function.Surjective (TauCeti.incomingSum M i)) :
    (fun j : Q ↦ (TauCeti.dimVector (TauCeti.reflectRep M hi) j : ℤ)) =
        TauCeti.vertexPreReflection Q i (fun j ↦ (TauCeti.dimVector M j : ℤ)) ∧
      Limits.IsZero
        (TauCeti.reflectRep.{t, u, v, t}
          (TauCeti.simpleRep.{t, u, v} k Q i ⋙ ModuleCat.uliftFunctor.{max u v, t, t} k)
          hi) := by
  refine ⟨TauCeti.dimVector_reflectRep M hi hM hs, ?_⟩
  refine TauCeti.isZero_reflectRep
    (TauCeti.simpleRep.{t, u, v} k Q i ⋙ ModuleCat.uliftFunctor.{max u v, t, t} k) hi ?_
  intro a ha
  exact ModuleCat.subsingleton_of_isZero
    ((ModuleCat.uliftFunctor.{max u v, t, t} k).map_isZero
      (TauCeti.isZero_simpleRep_obj (k := k) (Q := Q) ha))

/-- At a source $i$, the dual BGP reflection functor `TauCeti.sourceReflectRep` transforms the
dimension vector of a representation with injective outgoing map and finite-dimensional outgoing
target spaces by `TauCeti.vertexPreReflection Q i`. -/
theorem sourceReflection_dimVector_action
    (M : TauCeti.QuiverRep k Q) {i : Q} (hi : TauCeti.Quiver.IsSource i)
    (hM : ∀ e : Σ b : Q, (i ⟶ b), FiniteDimensional k (M.obj e.1))
    (hinj : Function.Injective (TauCeti.outgoingMap M i)) :
    (fun j : Q ↦ (TauCeti.dimVector (TauCeti.sourceReflectRep M hi) j : ℤ)) =
      TauCeti.vertexPreReflection Q i (fun j ↦ (TauCeti.dimVector M j : ℤ)) :=
  TauCeti.dimVector_sourceReflectRep M hi hM hinj

omit [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] in
private theorem isEmpty_hom_of_mem_of_sink_in_reflectList
    (q : _root_.Quiver.{v} Q) {t : List Q} (htnd : t.Nodup) {i : Q} (hi : i ∉ t)
    (hsink : @TauCeti.Quiver.IsSink Q (TauCeti.Quiver.reflectList q t) i)
    {v : Q} (hv : v ∈ t) : IsEmpty (@_root_.Quiver.Hom Q q v i) := by
  have heq : @_root_.Quiver.Hom Q (TauCeti.Quiver.reflectList q t) i v =
      @_root_.Quiver.Hom Q q v i :=
    TauCeti.Quiver.hom_reflectList_of_not_iff q htnd (a := i) (b := v)
      (fun hiff ↦ hi (hiff.mpr hv))
  have hempty : IsEmpty (@_root_.Quiver.Hom Q (TauCeti.Quiver.reflectList q t) i v) :=
    @TauCeti.Quiver.IsSink.isEmpty_hom Q (TauCeti.Quiver.reflectList q t) i hsink v
  exact ⟨fun e ↦ hempty.false (cast heq.symm e)⟩

private theorem eulerMatrix_mulVec_apply (d : Q → ℤ) (v : Q) :
    (eulerMatrix Q *ᵥ d) v = d v - ∑ b : Q, (Fintype.card (v ⟶ b) : ℤ) * d b := by
  simp only [Matrix.mulVec, dotProduct, eulerMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem transpose_eulerMatrix_mulVec_apply (d : Q → ℤ) (v : Q) :
    ((eulerMatrix Q)ᵀ *ᵥ d) v = d v - ∑ a : Q, (Fintype.card (a ⟶ v) : ℤ) * d a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, eulerMatrix_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem eulerMatrix_mulVec_vertexPreReflectionList_snoc_aux :
    ∀ (t : List Q), t.Nodup → TauCeti.Quiver.IsSinkAdmissible (inferInstance : _root_.Quiver Q) t →
      (∀ (d : Q → ℤ) (v : Q), v ∈ t →
        (eulerMatrix Q *ᵥ TauCeti.vertexPreReflectionList Q t d) v =
          -((eulerMatrix Q)ᵀ *ᵥ d) v) := by
  intro t
  induction t using List.reverseRecOn with
  | nil => intro _ _ d v hv; simp at hv
  | append_singleton t i ih =>
    intro hnd hadm d v hv
    have hnd_split := List.nodup_append.mp hnd
    have htnd : t.Nodup := hnd_split.1
    have hit : i ∉ t := fun hc ↦ (hnd_split.2.2 i hc i (List.mem_singleton_self i)) rfl
    have hadm_split := TauCeti.Quiver.isSinkAdmissible_append.mp hadm
    have htadm : TauCeti.Quiver.IsSinkAdmissible (inferInstance : _root_.Quiver Q) t :=
      hadm_split.1
    have hsink_i : @TauCeti.Quiver.IsSink Q
        (TauCeti.Quiver.reflectList (inferInstance : _root_.Quiver Q) t) i :=
      (TauCeti.Quiver.isSinkAdmissible_cons.mp hadm_split.2).1
    have hloop_i : IsEmpty (i ⟶ i) :=
      TauCeti.Quiver.IsSinkAdmissible.isEmpty_hom_self hadm (by simp)
    let x := TauCeti.vertexPreReflectionList Q t d
    have hcomp : TauCeti.vertexPreReflectionList Q (t ++ [i]) d =
        TauCeti.vertexPreReflection Q i x := by
      rw [TauCeti.vertexPreReflectionList_append, mul_apply_eq_comp]
      simp [x]
    rw [hcomp]
    have hx_i : x i = d i := TauCeti.vertexPreReflectionList_apply_of_notMem Q hit d
    have h_v_ne_i_arrow : ∀ w ∈ t, IsEmpty (w ⟶ i) := fun w hw ↦
      isEmpty_hom_of_mem_of_sink_in_reflectList
        (inferInstance : _root_.Quiver Q) htnd hit hsink_i hw
    have h_i_out_not_mem : ∀ b : Q, b ∉ t → b ≠ i → IsEmpty (i ⟶ b) := by
      intro b hbt hbi
      have heq := TauCeti.Quiver.hom_reflectList (inferInstance : _root_.Quiver Q) htnd
        (a := i) (b := b) (iff_of_false hit hbt)
      have hempty := @TauCeti.Quiver.IsSink.isEmpty_hom Q
        (TauCeti.Quiver.reflectList (inferInstance : _root_.Quiver Q) t) i hsink_i b
      exact ⟨fun e ↦ hempty.false (cast heq.symm e)⟩
    rcases List.mem_append.mp hv with hvt | hvi
    · have hvne : v ≠ i := fun h ↦ hit (h ▸ hvt)
      have hcard_vi : Fintype.card (v ⟶ i) = 0 :=
        Fintype.card_eq_zero_iff.mpr (h_v_ne_i_arrow v hvt)
      have hih := ih htnd htadm d v hvt
      rw [eulerMatrix_mulVec_apply] at hih ⊢
      have hsum : ∑ b : Q, (Fintype.card (v ⟶ b) : ℤ) * TauCeti.vertexPreReflection Q i x b =
          ∑ b : Q, (Fintype.card (v ⟶ b) : ℤ) * x b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rcases eq_or_ne b i with rfl | hbi
        · simp [hcard_vi]
        · rw [TauCeti.vertexPreReflection_apply_of_ne Q i x hbi]
      rw [TauCeti.vertexPreReflection_apply_of_ne Q i x hvne, hsum]
      exact hih
    · obtain rfl : v = i := List.mem_singleton.mp hvi
      have hii : Fintype.card (v ⟶ v) = 0 :=
        Fintype.card_eq_zero_iff.mpr hloop_i
      have hself := TauCeti.vertexPreReflection_apply_self Q v x
      have hsplit_out : ∑ b : Q, (Fintype.card (v ⟶ b) : ℤ) * x b =
          ∑ b ∈ t.toFinset, (Fintype.card (v ⟶ b) : ℤ) * x b := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
        have hbt : b ∉ t := fun hc ↦ hb (List.mem_toFinset.mpr hc)
        rcases eq_or_ne b v with rfl | hbv
        · rw [hii]
          simp
        · have hb0 : Fintype.card (v ⟶ b) = 0 :=
            Fintype.card_eq_zero_iff.mpr (h_i_out_not_mem b hbt hbv)
          simp [hb0]
      have hsplit_out' :
          ∑ b : Q, (Fintype.card (v ⟶ b) : ℤ) * TauCeti.vertexPreReflection Q v x b =
            ∑ b ∈ t.toFinset, (Fintype.card (v ⟶ b) : ℤ) * x b := by
        rw [← Finset.sum_subset (Finset.subset_univ t.toFinset)]
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbv : b ≠ v := fun h ↦ hit (h ▸ List.mem_toFinset.mp hb)
          rw [TauCeti.vertexPreReflection_apply_of_ne Q v x hbv]
        · intro b _ hb
          have hbt : b ∉ t := fun hc ↦ hb (List.mem_toFinset.mpr hc)
          rcases eq_or_ne b v with rfl | hbv
          · rw [hii]
            simp
          · have hb0 : Fintype.card (v ⟶ b) = 0 :=
              Fintype.card_eq_zero_iff.mpr (h_i_out_not_mem b hbt hbv)
            simp [hb0]
      have hsplit_in : ∑ a : Q, (Fintype.card (a ⟶ v) : ℤ) * x a =
          ∑ a : Q, (Fintype.card (a ⟶ v) : ℤ) * d a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hat : a ∈ t
        · simp [Fintype.card_eq_zero_iff.mpr (h_v_ne_i_arrow a hat)]
        · exact congrArg ((Fintype.card (a ⟶ v) : ℤ) * ·)
            (TauCeti.vertexPreReflectionList_apply_of_notMem Q hat d)
      rw [eulerMatrix_mulVec_apply, transpose_eulerMatrix_mulVec_apply, hself, hsplit_out', hx_i]
      simp only [add_mul, Finset.sum_add_distrib]
      rw [hsplit_out, hsplit_in]
      ring

private theorem eulerMatrix_mulVec_vertexPreReflectionList_eq
    {l : List Q} (hl_nd : l.Nodup) (hl_all : ∀ v : Q, v ∈ l)
    (hl_adm : TauCeti.Quiver.IsSinkAdmissible inferInstance l) (d : Q → ℤ) :
    eulerMatrix Q *ᵥ TauCeti.vertexPreReflectionList Q l d = -(eulerMatrix Q)ᵀ *ᵥ d := by
  funext v
  have h := eulerMatrix_mulVec_vertexPreReflectionList_snoc_aux (Q := Q) l hl_nd hl_adm
    d v (hl_all v)
  simpa only [Matrix.neg_mulVec, Pi.neg_apply] using h

/-- **BGP Sink-Admissible Factorization of the Coxeter Matrix**: for every finite acyclic quiver `Q`
and any sink-admissible ordering `l : List Q` (`l.Nodup`, `∀ v : Q, v ∈ l`,
`TauCeti.Quiver.IsSinkAdmissible inferInstance l`), the composite of BGP simple reflections
along `l` equals multiplication by `coxeterMatrix Q hQ`, and the reverse list equals multiplication
by `coxeterInvMatrix Q hQ`. -/
theorem sinkAdmissibleList_eq_coxeter (hQ : TauCeti.Quiver.IsAcyclic Q)
    {l : List Q} (hl_nd : l.Nodup) (hl_all : ∀ v : Q, v ∈ l)
    (hl_adm : TauCeti.Quiver.IsSinkAdmissible inferInstance l) (d : Q → ℤ) :
    TauCeti.vertexPreReflectionList Q l d = coxeterMatrix Q hQ *ᵥ d ∧
      TauCeti.vertexPreReflectionList Q l.reverse d = coxeterInvMatrix Q hQ *ᵥ d := by
  have hfwd : TauCeti.vertexPreReflectionList Q l d = coxeterMatrix Q hQ *ᵥ d := by
    calc
      TauCeti.vertexPreReflectionList Q l d
        = (1 : Matrix Q Q ℤ) *ᵥ TauCeti.vertexPreReflectionList Q l d := (Matrix.one_mulVec _).symm
      _ = ((cartanMatrix Q hQ)ᵀ * eulerMatrix Q) *ᵥ TauCeti.vertexPreReflectionList Q l d := by
          rw [transpose_cartanMatrix_mul_eulerMatrix Q hQ]
      _ = (cartanMatrix Q hQ)ᵀ *ᵥ
            (eulerMatrix Q *ᵥ TauCeti.vertexPreReflectionList Q l d) := by
          rw [Matrix.mulVec_mulVec]
      _ = (cartanMatrix Q hQ)ᵀ *ᵥ (-(eulerMatrix Q)ᵀ *ᵥ d) := by
          rw [eulerMatrix_mulVec_vertexPreReflectionList_eq hl_nd hl_all hl_adm d]
      _ = ((cartanMatrix Q hQ)ᵀ * -(eulerMatrix Q)ᵀ) *ᵥ d := by
          rw [Matrix.mulVec_mulVec]
      _ = coxeterMatrix Q hQ *ᵥ d := by
          rw [coxeterMatrix_def, Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨hfwd, ?_⟩
  have hloop : ∀ i ∈ l, IsEmpty (i ⟶ i) := fun i _ ↦ hQ.isEmpty_hom_self i
  have hmul : TauCeti.vertexPreReflectionList Q l.reverse
      (TauCeti.vertexPreReflectionList Q l (coxeterInvMatrix Q hQ *ᵥ d)) =
      coxeterInvMatrix Q hQ *ᵥ d := by
    rw [← mul_apply_eq_comp, TauCeti.vertexPreReflectionList_reverse_mul Q hloop,
      one_apply_eq_self]
  have hfwd' : TauCeti.vertexPreReflectionList Q l (coxeterInvMatrix Q hQ *ᵥ d) = d := by
    calc
      TauCeti.vertexPreReflectionList Q l (coxeterInvMatrix Q hQ *ᵥ d)
        = (1 : Matrix Q Q ℤ) *ᵥ
            TauCeti.vertexPreReflectionList Q l (coxeterInvMatrix Q hQ *ᵥ d) :=
          (Matrix.one_mulVec _).symm
      _ = ((cartanMatrix Q hQ)ᵀ * eulerMatrix Q) *ᵥ
            TauCeti.vertexPreReflectionList Q l (coxeterInvMatrix Q hQ *ᵥ d) := by
          rw [transpose_cartanMatrix_mul_eulerMatrix Q hQ]
      _ = (cartanMatrix Q hQ)ᵀ *ᵥ
            (eulerMatrix Q *ᵥ
              TauCeti.vertexPreReflectionList Q l (coxeterInvMatrix Q hQ *ᵥ d)) := by
          rw [Matrix.mulVec_mulVec]
      _ = (cartanMatrix Q hQ)ᵀ *ᵥ (-(eulerMatrix Q)ᵀ *ᵥ (coxeterInvMatrix Q hQ *ᵥ d)) := by
          rw [eulerMatrix_mulVec_vertexPreReflectionList_eq hl_nd hl_all hl_adm _]
      _ = coxeterMatrix Q hQ *ᵥ (coxeterInvMatrix Q hQ *ᵥ d) := by
          rw [Matrix.mulVec_mulVec, coxeterMatrix_def, Matrix.mul_neg, Matrix.neg_mul]
      _ = (coxeterMatrix Q hQ * coxeterInvMatrix Q hQ) *ᵥ d := by
          rw [Matrix.mulVec_mulVec]
      _ = d := by rw [coxeterMatrix_mul_coxeterInvMatrix Q hQ, Matrix.one_mulVec]
  rw [hfwd'] at hmul
  exact hmul

end ReflectionFunctorsAndCoxeterFactorization

section ConcreteDynkinWitnesses

private theorem orientedPathA3_sum_univ {M : Type*} [AddCommMonoid M]
    (f : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true) → M) :
    ∑ v : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true), f v =
      f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [Fintype.sum_equiv TauCeti.OrientedPathQuiver.valEquiv f (fun x ↦ f ⟨x⟩) (fun _ ↦ rfl),
    Fin.sum_univ_three]

private theorem orientedPathA3_arrow_heq
    {a a' b b' : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)}
    (ha : a = a') (hb : b = b') (e₁ : a ⟶ b) (e₂ : a' ⟶ b') : HEq e₁ e₂ := by
  cases e₁ with
  | forward i hi₁ =>
    cases e₂ with
    | forward j hj₁ =>
      have hij : i = j := Fin.ext (by
        have h := congrArg (fun x : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true) ↦ (x.val : ℕ)) ha
        exact h)
      subst hij
      rfl
    | backward _ hc => cases hc
  | backward _ hc => cases hc

private theorem orientedPathA3_hom_card (u v : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) :
    Fintype.card (u ⟶ v) =
      if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) then 1 else 0 := by
  have hempty : ∀ {u' v' : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)},
      (∀ i : Fin 2, ¬(u'.val = i.castSucc ∧ v'.val = i.succ)) → Fintype.card (u' ⟶ v') = 0 := by
    intro u' v' hno
    refine Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ ?_⟩
    cases e with
    | forward i _ => exact hno i ⟨rfl, rfl⟩
    | backward i hi => cases hi
  obtain ⟨u⟩ := u
  obtain ⟨v⟩ := v
  fin_cases u <;> fin_cases v
  · exact hempty fun i h ↦ by fin_cases i <;> simp_all
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Or.inl ⟨rfl, rfl⟩)))]
    exact Fintype.card_eq_one_iff.mpr
      ⟨TauCeti.OrientedPathQuiver.forwardArrow 0 rfl,
        fun e ↦ eq_of_heq (orientedPathA3_arrow_heq rfl rfl e _)⟩
  · exact hempty fun i h ↦ by fin_cases i <;> simp_all
  · exact hempty fun i h ↦ by fin_cases i <;> simp_all
  · exact hempty fun i h ↦ by fin_cases i <;> simp_all
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Or.inr ⟨rfl, rfl⟩)))]
    exact Fintype.card_eq_one_iff.mpr
      ⟨TauCeti.OrientedPathQuiver.forwardArrow 1 rfl,
        fun e ↦ eq_of_heq (orientedPathA3_arrow_heq rfl rfl e _)⟩
  · exact hempty fun i h ↦ by fin_cases i <;> simp_all
  · exact hempty fun i h ↦ by fin_cases i <;> simp_all
  · exact hempty fun i h ↦ by fin_cases i <;> simp_all

private theorem orientedPathA3_card_path
    (a b : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) :
    Nat.card (Quiver.Path a b) = if a ≤ b then 1 else 0 := by
  have hacyc : TauCeti.Quiver.IsAcyclic (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) :=
    TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)
  have : ∀ x y : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true), Finite (Quiver.Path x y) :=
    finite_path_of_isAcyclic _ hacyc
  have h00 :
      Nat.card (Quiver.Path (⟨0⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨0⟩) = 1 :=
    hacyc.card_path_self ⟨0⟩
  have h11 :
      Nat.card (Quiver.Path (⟨1⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨1⟩) = 1 :=
    hacyc.card_path_self ⟨1⟩
  have h22 :
      Nat.card (Quiver.Path (⟨2⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨2⟩) = 1 :=
    hacyc.card_path_self ⟨2⟩
  have h20 :
      Nat.card (Quiver.Path (⟨2⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨0⟩) = 0 := by
    have h1 := TauCeti.card_path_eq_ite_add_sum_firstArrow
      (⟨2⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨0⟩
    rw [orientedPathA3_sum_univ] at h1
    simp only [Nat.card_eq_fintype_card, orientedPathA3_hom_card] at h1
    simpa using h1
  have h21 :
      Nat.card (Quiver.Path (⟨2⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨1⟩) = 0 := by
    have h1 := TauCeti.card_path_eq_ite_add_sum_firstArrow
      (⟨2⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨1⟩
    rw [orientedPathA3_sum_univ] at h1
    simp only [Nat.card_eq_fintype_card, orientedPathA3_hom_card] at h1
    simpa using h1
  have h10 :
      Nat.card (Quiver.Path (⟨1⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨0⟩) = 0 := by
    have h1 := TauCeti.card_path_eq_ite_add_sum_firstArrow
      (⟨1⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨0⟩
    rw [orientedPathA3_sum_univ] at h1
    simp only [Nat.card_eq_fintype_card, orientedPathA3_hom_card] at h1
    simpa [h20] using h1
  have h12 :
      Nat.card (Quiver.Path (⟨1⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨2⟩) = 1 := by
    have h1 := TauCeti.card_path_eq_ite_add_sum_firstArrow
      (⟨1⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨2⟩
    rw [orientedPathA3_sum_univ] at h1
    simp only [Nat.card_eq_fintype_card, orientedPathA3_hom_card] at h1
    simpa [h22] using h1
  have h01 :
      Nat.card (Quiver.Path (⟨0⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨1⟩) = 1 := by
    have h1 := TauCeti.card_path_eq_ite_add_sum_firstArrow
      (⟨0⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨1⟩
    rw [orientedPathA3_sum_univ] at h1
    simp only [Nat.card_eq_fintype_card, orientedPathA3_hom_card] at h1
    simpa [h11] using h1
  have h02 :
      Nat.card (Quiver.Path (⟨0⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨2⟩) = 1 := by
    have h1 := TauCeti.card_path_eq_ite_add_sum_firstArrow
      (⟨0⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ⟨2⟩
    rw [orientedPathA3_sum_univ] at h1
    simp only [Nat.card_eq_fintype_card, orientedPathA3_hom_card] at h1
    simpa [h12] using h1
  obtain ⟨va⟩ := a
  obtain ⟨vb⟩ := b
  fin_cases va <;> fin_cases vb <;>
    simp [TauCeti.OrientedPathQuiver.le_iff, h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Explicit Cartan matrix entries of the canonical linearly oriented $A_3$ quiver
`TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)`. -/
theorem dynkinA3_cartanMatrix :
    cartanMatrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
        (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)) =
      Matrix.of fun i j : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true) ↦
        if j ≤ i then 1 else 0 := by
  ext i j
  rw [cartanMatrix_apply, Matrix.of_apply, orientedPathA3_card_path]
  split_ifs <;> rfl

/-- Explicit Coxeter matrix entries of the canonical linearly oriented $A_3$ quiver
`TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)`. -/
theorem dynkinA3_coxeterMatrix :
    coxeterMatrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
        (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)) =
      Matrix.of fun i j : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true) ↦
        match i.val, j.val with
        | 0, 2 => -1
        | 1, 0 => 1
        | 1, 2 => -1
        | 2, 1 => 1
        | 2, 2 => -1
        | _, _ => 0 := by
  rw [coxeterMatrix_def]
  ext ⟨i⟩ ⟨j⟩
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, eulerMatrix_apply,
    orientedPathA3_sum_univ, dynkinA3_cartanMatrix, Matrix.of_apply,
    TauCeti.OrientedPathQuiver.le_iff, orientedPathA3_hom_card]
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete Dynkin $A_3$ Cartan–Coxeter witness on `TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)`:
exact Coxeter periodicity $\Phi_{A_3}^4 = I$ (with $\Phi_{A_3} \ne I$), shift action
$\Phi_{A_3} e_0 = e_1$, positive definiteness of `TauCeti.titsForm`, and preservation of
`TauCeti.titsForm`. -/
theorem dynkinA3_cartan_coxeter_witness :
    coxeterMatrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
        (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)) ^ 4 = 1 ∧
      coxeterMatrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
        (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)) ≠ 1 ∧
      coxeterMatrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
          (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)) *ᵥ
          Pi.single (⟨0⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) 1 =
        Pi.single (⟨1⟩ : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) 1 ∧
      (TauCeti.titsForm (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))).PosDef ∧
      (∀ d : TauCeti.OrientedPathQuiver 2 (fun _ ↦ true) → ℤ,
        TauCeti.titsForm (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
            (coxeterMatrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
              (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)) *ᵥ d) =
          TauCeti.titsForm (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) d) := by
  refine ⟨?_, ?_, ?_, TauCeti.OrientedPathQuiver.posDef_titsForm 2 (fun _ ↦ true),
    titsForm_coxeter_invariant (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
      (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true))⟩
  · rw [dynkinA3_coxeterMatrix]
    ext ⟨i⟩ ⟨j⟩
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, orientedPathA3_sum_univ]
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h00 : coxeterMatrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
        (TauCeti.OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)) ⟨0⟩ ⟨0⟩ =
        (1 : Matrix (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true))
          (TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)) ℤ) ⟨0⟩ ⟨0⟩ :=
      congrFun (congrFun h ⟨0⟩) ⟨0⟩
    rw [dynkinA3_coxeterMatrix] at h00
    simp at h00
  · rw [dynkinA3_coxeterMatrix]
    funext ⟨v⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, orientedPathA3_sum_univ, Pi.single_apply]
    fin_cases v <;> simp

private theorem dynkinD4_card_path (a b : TauCeti.Quiver.D4) :
    Nat.card (Quiver.Path a b) =
      match a, b with
      | .center, .center => 1
      | .center, .outer _ => 0
      | .outer _, .center => 1
      | .outer i, .outer j => if i = j then 1 else 0 := by
  rw [Nat.card_eq_fintype_card]
  cases a with
  | center =>
    cases b with
    | center => exact Fintype.card_unique
    | outer j => exact Fintype.card_eq_zero
  | outer i =>
    cases b with
    | center => exact Fintype.card_unique
    | outer j => exact TauCeti.Quiver.D4.card_path_outer_outer i j

/-- Explicit Cartan matrix entries of `TauCeti.Quiver.D4`. -/
theorem dynkinD4_cartanMatrix :
    cartanMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic =
      Matrix.of fun a b : TauCeti.Quiver.D4 ↦
        match a, b with
        | .center, .center => 1
        | .center, .outer _ => 1
        | .outer _, .center => 0
        | .outer i, .outer j => if i = j then 1 else 0 := by
  ext a b
  rw [cartanMatrix_apply, Matrix.of_apply, dynkinD4_card_path]
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · simp [eq_comm]

/-- Explicit Coxeter matrix entries of `TauCeti.Quiver.D4`. -/
theorem dynkinD4_coxeterMatrix :
    coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic =
      Matrix.of fun a b : TauCeti.Quiver.D4 ↦
        match a, b with
        | .center, .center => -1
        | .center, .outer _ => 1
        | .outer _, .center => -1
        | .outer i, .outer j => if i = j then 0 else 1 := by
  rw [coxeterMatrix_def]
  ext a b
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, eulerMatrix_apply,
    TauCeti.Quiver.D4.sum_univ, dynkinD4_cartanMatrix, Matrix.of_apply, Fin.sum_univ_three]
  cases a <;> cases b
  · simp
  · next j => fin_cases j <;> simp
  · next i => fin_cases i <;> simp
  · next i j => fin_cases i <;> fin_cases j <;> simp

/-- Concrete Dynkin $D_4$ Cartan–Coxeter witness: explicit Cartan matrix, exact Coxeter
periodicity $\Phi_{D_4}^6 = I$ (with $\Phi_{D_4}^3 = -I$ and $\Phi_{D_4} \ne I$), action on
$\alpha_{\mathrm{center}}$ and the highest root $(2, 1, 1, 1)$, positive definiteness of
`TauCeti.titsForm`, and preservation of `TauCeti.titsForm`. -/
theorem dynkinD4_cartan_coxeter_witness :
    coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic ^ 6 = 1 ∧
      coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic ^ 3 = -1 ∧
      coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic ≠ 1 ∧
      coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic *ᵥ
          Pi.single TauCeti.Quiver.D4.center 1 =
        (fun a : TauCeti.Quiver.D4 ↦ match a with | .center => -1 | .outer _ => -1) ∧
      coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic *ᵥ
          (fun a : TauCeti.Quiver.D4 ↦ match a with | .center => (2 : ℤ) | .outer _ => 1) =
        Pi.single TauCeti.Quiver.D4.center 1 ∧
      (TauCeti.titsForm TauCeti.Quiver.D4).PosDef ∧
      (∀ d : TauCeti.Quiver.D4 → ℤ,
        TauCeti.titsForm TauCeti.Quiver.D4
            (coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic *ᵥ d) =
          TauCeti.titsForm TauCeti.Quiver.D4 d) := by
  have hcube : coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic ^ 3 = -1 := by
    rw [dynkinD4_coxeterMatrix]
    ext x y
    rw [pow_three, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply, TauCeti.Quiver.D4.sum_univ,
      Fin.sum_univ_three]
    cases x <;> cases y
    · simp
    · next j => fin_cases j <;> simp
    · next i => fin_cases i <;> simp
    · next i j => fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, hcube, ?_, ?_, ?_, TauCeti.Quiver.D4.titsForm_posDef,
    titsForm_coxeter_invariant TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic⟩
  · rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hcube]
    simp
  · intro h
    have h0 : coxeterMatrix TauCeti.Quiver.D4 TauCeti.Quiver.D4.isAcyclic
        TauCeti.Quiver.D4.center TauCeti.Quiver.D4.center =
        (1 : Matrix TauCeti.Quiver.D4 TauCeti.Quiver.D4 ℤ)
          TauCeti.Quiver.D4.center TauCeti.Quiver.D4.center :=
      congrFun (congrFun h TauCeti.Quiver.D4.center) TauCeti.Quiver.D4.center
    rw [dynkinD4_coxeterMatrix] at h0
    simp at h0
  · rw [dynkinD4_coxeterMatrix]
    funext v
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, TauCeti.Quiver.D4.sum_univ,
      Fin.sum_univ_three, Pi.single_apply]
    cases v
    · simp
    · next i => fin_cases i <;> simp
  · rw [dynkinD4_coxeterMatrix]
    funext v
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, TauCeti.Quiver.D4.sum_univ,
      Fin.sum_univ_three, Pi.single_apply]
    cases v
    · simp
    · next i => fin_cases i <;> simp

end ConcreteDynkinWitnesses

end RepresentationTheory.QuiverPathInterop
