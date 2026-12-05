/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Quiver.StandardResolution
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.RepresentationTheory.Quiver.AuslanderReiten.Translation
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Correspondence
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Gabriel
public import TauCeti.RepresentationTheory.Quiver.Reflection.Admissible
public import TauCeti.RepresentationTheory.Quiver.Reflection.Source.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Translate
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
import TauCeti.Algebra.Module.AuslanderReiten.Translate
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.EulerForm
import TauCeti.RepresentationTheory.Quiver.Reflection.Basic
import TauCeti.RepresentationTheory.Quiver.Reflection.Coxeter
import TauCeti.RepresentationTheory.Quiver.Reflection.DimensionVector
import TauCeti.RepresentationTheory.Quiver.Reflection.Iterate
import TauCeti.RepresentationTheory.Quiver.Reflection.PositiveRoot
import TauCeti.RepresentationTheory.Quiver.Reflection.Representation
import TauCeti.RepresentationTheory.Quiver.Reflection.Root
import TauCeti.RepresentationTheory.Quiver.Reflection.Uniqueness
import TauCeti.RepresentationTheory.Quiver.Representation.AsModule
import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
import TauCeti.RepresentationTheory.Quiver.Representation.Indecomposable
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic
import TauCeti.RepresentationTheory.Quiver.Representation.Translate

/-!
# Auslander–Reiten Translation, Ringel–Euler Form, Coxeter Matrix, and ADE Classification

This module develops the homological Ringel–Euler bilinear form and Tits quadratic form of a
finite quiver, the path-algebra Cartan and Auslander–Reiten Coxeter matrices with their
Bernstein–Gelfand–Ponomarev sink/source reflection factorizations and `τ`-compatibility, and
Gabriel's positive-root ADE Dynkin classification. Companion TeX outline: `EulerCoxeterGabriel.tex`.
All results are proved unconditionally under standard Lean axioms.

## Main results
* `RepresentationTheory.AzumayaCartanCoxeter.eulerBilinearForm_hereditaryQuiver_dimVector`
* `RepresentationTheory.AzumayaCartanCoxeter.coxeterTransformation_bgpReflection_product`
* `RepresentationTheory.AzumayaCartanCoxeter.titsQuadraticForm_posDef_iff_adeDynkin`
-/

public section

namespace RepresentationTheory.AzumayaCartanCoxeter

open _root_.Quiver CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators Matrix
open TauCeti (dimVector IsFinDim pathAlgebra eulerForm titsForm titsPolarForm QuiverRep
  arTranslate indecProjRep quiverRepEquivalence quiverRepFunctor vertexPreReflection
  vertexPreReflectionList AuslanderReitenTranslate DynkinType)

universe u v w t

/-! ### Section 1: Ringel's Euler Form, Tits Quadratic Form, and Hereditary Interpretation -/
section EulerAndTits

variable (Q : Type v) [Quiver.{w} Q]

/-- The arrow-count adjacency matrix `A_Q` with `(i, j)`-entry `#(i ⟶ j)`. -/
@[expose] def quiverAdjacencyMatrix [∀ a b : Q, Fintype (a ⟶ b)] : Matrix Q Q ℤ :=
  Matrix.of fun i j : Q ↦ (Fintype.card (i ⟶ j) : ℤ)

theorem quiverAdjacencyMatrix_def [∀ a b : Q, Fintype (a ⟶ b)] :
    quiverAdjacencyMatrix Q = Matrix.of fun i j : Q ↦ (Fintype.card (i ⟶ j) : ℤ) := rfl

@[simp, grind =] theorem quiverAdjacencyMatrix_apply [∀ a b : Q, Fintype (a ⟶ b)] (i j : Q) :
    quiverAdjacencyMatrix Q i j = (Fintype.card (i ⟶ j) : ℤ) := rfl

/-- The Euler matrix `E_Q = I - A_Q` of a finite quiver `Q`. -/
@[expose] def eulerMatrix [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] : Matrix Q Q ℤ :=
  1 - quiverAdjacencyMatrix Q

theorem eulerMatrix_def [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] :
    eulerMatrix Q = 1 - quiverAdjacencyMatrix Q := rfl

@[simp, grind =] theorem eulerMatrix_apply [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (i j : Q) :
    eulerMatrix Q i j = (if i = j then 1 else 0) - (Fintype.card (i ⟶ j) : ℤ) := by
  simp [eulerMatrix, Matrix.one_apply]

/-- Matrix representation of the Ringel–Euler bilinear form: `⟨d, e⟩_Q = d ⬝ᵥ (E_Q *ᵥ e)`. -/
theorem ringelEulerForm_eq_dotProduct_mulVec
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] (d e : Q → ℤ) :
    eulerForm Q d e = dotProduct d (eulerMatrix Q *ᵥ e) := by
  rw [TauCeti.eulerForm_eq_sum_card]
  simp only [dotProduct, Matrix.mulVec, eulerMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Ringel–Euler Bilinear Form on Hereditary Quiver Representations**: combines the coordinate
formula, the homological `Hom`/`Ext¹` identity, hereditary vanishing `Ext^{m+2} = 0`, and the
polar Tits identity `2 q_Q(d) = (d, d)_Q`. -/
theorem eulerBilinearForm_hereditaryQuiver_dimVector [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {k : Type u} [Field k] [Small.{t} (pathAlgebra k Q)]
    {X Y : QuiverRep.{u, v, w, t} k Q}
    (hX : IsFinDim k Q X) (hY : IsFinDim k Q Y) (d : Q → ℤ) (m : ℕ) :
    eulerForm Q (fun i ↦ (dimVector X i : ℤ))
        (fun i ↦ (dimVector Y i : ℤ)) =
        (∑ i : Q, (dimVector X i : ℤ) * (dimVector Y i : ℤ)) - ∑ a : Q, ∑ b : Q, ∑ _ : a ⟶ b,
            (dimVector X a : ℤ) * (dimVector Y b : ℤ) ∧
      eulerForm Q (fun i ↦ (dimVector X i : ℤ))
        (fun i ↦ (dimVector Y i : ℤ)) =
        (Module.finrank k (X ⟶ Y) : ℤ) - (Module.finrank k (Ext X Y 1) : ℤ) ∧
      Subsingleton (Ext X Y (m + 2)) ∧ 2 * titsForm Q d = titsPolarForm Q d d :=
  ⟨TauCeti.eulerForm_def Q _ _,
    TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext_one hX hY,
    TauCeti.QuiverRep.subsingleton_ext_add_two X Y m,
    by rw [TauCeti.titsForm_def, TauCeti.titsPolarForm_def]; ring⟩

end EulerAndTits

/-! ### Section 2: Cartan and Coxeter Matrices, Serre Duality, BGP Reflections, and `τ` -/
section CoxeterAndBGP

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

variable (Q : Type v) [Quiver.{w} Q]

private lemma finite_path_of_isAcyclic [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) (a b : Q) : Finite (Quiver.Path a b) :=
  let _ : Finite (Σ x y : Q, Quiver.Path x y) := TauCeti.finite_paths_of_isAcyclic hQ
  Finite.of_injective (fun p : Quiver.Path a b ↦ (⟨a, b, p⟩ : Σ x y : Q, Quiver.Path x y))
    fun _ _ h ↦ by simpa using h

/-- The path-algebra Cartan matrix `C_Q` of a finite acyclic quiver `Q`. -/
noncomputable def quiverCartanMatrix [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) : Matrix Q Q ℤ :=
  Matrix.of fun i j : Q ↦
    (@Fintype.card (Quiver.Path j i) (@Fintype.ofFinite _ (finite_path_of_isAcyclic Q hQ j i)) : ℤ)

theorem quiverCartanMatrix_def [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCartanMatrix Q hQ = Matrix.of fun i j : Q ↦ (Nat.card (Quiver.Path j i) : ℤ) := by
  ext i j
  simp only [quiverCartanMatrix, Matrix.of_apply]
  rw [← @Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ (finite_path_of_isAcyclic Q hQ j i))]

@[simp, grind =] theorem quiverCartanMatrix_apply [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) (i j : Q) :
    quiverCartanMatrix Q hQ i j = (Nat.card (Quiver.Path j i) : ℤ) := by
  simp only [quiverCartanMatrix, Matrix.of_apply]
  rw [← @Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ (finite_path_of_isAcyclic Q hQ j i))]

section CoxeterMatrices

variable [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]

theorem transpose_quiverCartanMatrix_mul_eulerMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    (quiverCartanMatrix Q hQ)ᵀ * eulerMatrix Q = 1 := by
  have := finite_path_of_isAcyclic Q hQ; ext i j
  have h1 := TauCeti.eulerForm_card_path_left Q i (Pi.single j (1 : ℤ))
  rw [ringelEulerForm_eq_dotProduct_mulVec] at h1
  simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Pi.single_apply, eq_comm] using h1

theorem eulerMatrix_mul_transpose_quiverCartanMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    eulerMatrix Q * (quiverCartanMatrix Q hQ)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Q)).mp
    (transpose_quiverCartanMatrix_mul_eulerMatrix Q hQ)

theorem quiverCartanMatrix_mul_transpose_eulerMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCartanMatrix Q hQ * (eulerMatrix Q)ᵀ = 1 := by
  simpa [Matrix.transpose_mul] using congrArg Matrix.transpose
    (eulerMatrix_mul_transpose_quiverCartanMatrix Q hQ)

theorem transpose_eulerMatrix_mul_quiverCartanMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    (eulerMatrix Q)ᵀ * quiverCartanMatrix Q hQ = 1 := by
  simpa [Matrix.transpose_mul] using congrArg Matrix.transpose
    (transpose_quiverCartanMatrix_mul_eulerMatrix Q hQ)

/-- Explicit inverse of the Euler matrix of a finite acyclic quiver: `E_Q⁻¹ = C_Qᵀ`. -/
theorem eulerMatrix_inv_eq_transpose_cartanMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    (eulerMatrix Q)⁻¹ = (quiverCartanMatrix Q hQ)ᵀ :=
  Matrix.inv_eq_right_inv (eulerMatrix_mul_transpose_quiverCartanMatrix Q hQ)

/-- Explicit inverse of the transposed Euler matrix: `(E_Qᵀ)⁻¹ = C_Q`. -/
theorem transpose_eulerMatrix_inv_eq_cartanMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    ((eulerMatrix Q)ᵀ)⁻¹ = quiverCartanMatrix Q hQ :=
  Matrix.inv_eq_right_inv (transpose_eulerMatrix_mul_quiverCartanMatrix Q hQ)

/-- Explicit inverse of the path-algebra Cartan matrix: `C_Q⁻¹ = E_Qᵀ`. -/
theorem quiverCartanMatrix_inv_eq_transpose_eulerMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    (quiverCartanMatrix Q hQ)⁻¹ = (eulerMatrix Q)ᵀ :=
  Matrix.inv_eq_right_inv (quiverCartanMatrix_mul_transpose_eulerMatrix Q hQ)

/-- The Coxeter matrix `Φ_Q = -C_Qᵀ E_Qᵀ = -E_Q⁻¹ E_Qᵀ = -C_Qᵀ C_Q⁻¹`. -/
@[expose] noncomputable def quiverCoxeterMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) : Matrix Q Q ℤ :=
  -(quiverCartanMatrix Q hQ)ᵀ * (eulerMatrix Q)ᵀ

theorem quiverCoxeterMatrix_def (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCoxeterMatrix Q hQ = -(quiverCartanMatrix Q hQ)ᵀ * (eulerMatrix Q)ᵀ := rfl

/-- The inverse Coxeter matrix `Φ_Q⁻¹ = -C_Q E_Q`. -/
@[expose] noncomputable def quiverCoxeterInvMatrix (hQ : TauCeti.Quiver.IsAcyclic Q) :
    Matrix Q Q ℤ := -quiverCartanMatrix Q hQ * eulerMatrix Q

theorem quiverCoxeterInvMatrix_def (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCoxeterInvMatrix Q hQ = -quiverCartanMatrix Q hQ * eulerMatrix Q := rfl

theorem quiverCoxeterMatrix_eq_neg_inv_mul_transpose (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCoxeterMatrix Q hQ = -(eulerMatrix Q)⁻¹ * (eulerMatrix Q)ᵀ := by
  rw [quiverCoxeterMatrix_def, eulerMatrix_inv_eq_transpose_cartanMatrix]

theorem quiverCoxeterMatrix_eq_neg_transpose_inv_transpose_mul_transpose
    (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCoxeterMatrix Q hQ = -(((eulerMatrix Q)ᵀ)⁻¹)ᵀ * (eulerMatrix Q)ᵀ := by
  rw [quiverCoxeterMatrix_def, transpose_eulerMatrix_inv_eq_cartanMatrix]

theorem quiverCoxeterMatrix_eq_neg_transpose_cartan_mul_inv (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCoxeterMatrix Q hQ = -(quiverCartanMatrix Q hQ)ᵀ * (quiverCartanMatrix Q hQ)⁻¹ := by
  rw [quiverCoxeterMatrix_def, quiverCartanMatrix_inv_eq_transpose_eulerMatrix]

theorem quiverCoxeterMatrix_mul_inv (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCoxeterMatrix Q hQ * quiverCoxeterInvMatrix Q hQ = 1 := by
  rw [quiverCoxeterMatrix_def, quiverCoxeterInvMatrix_def]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (eulerMatrix Q)ᵀ,
    transpose_eulerMatrix_mul_quiverCartanMatrix Q hQ, Matrix.one_mul,
    transpose_quiverCartanMatrix_mul_eulerMatrix Q hQ]

theorem quiverCoxeterInvMatrix_mul (hQ : TauCeti.Quiver.IsAcyclic Q) :
    quiverCoxeterInvMatrix Q hQ * quiverCoxeterMatrix Q hQ = 1 := by
  rw [quiverCoxeterInvMatrix_def, quiverCoxeterMatrix_def]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (eulerMatrix Q),
    eulerMatrix_mul_transpose_quiverCartanMatrix Q hQ, Matrix.one_mul,
    quiverCartanMatrix_mul_transpose_eulerMatrix Q hQ]

/-- The integral Coxeter linear automorphism `Φ_Q : (Q → ℤ) ≃ₗ[ℤ] (Q → ℤ)`. -/
noncomputable def coxeterTransformation (hQ : TauCeti.Quiver.IsAcyclic Q) : (Q → ℤ) ≃ₗ[ℤ] (Q → ℤ) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (quiverCoxeterMatrix Q hQ))
    (Matrix.mulVecLin (quiverCoxeterInvMatrix Q hQ))
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, quiverCoxeterMatrix_mul_inv Q hQ])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, quiverCoxeterInvMatrix_mul Q hQ])

theorem coxeterTransformation_def (hQ : TauCeti.Quiver.IsAcyclic Q) :
    ⇑(coxeterTransformation Q hQ) = (quiverCoxeterMatrix Q hQ *ᵥ ·) := by
  funext d; unfold coxeterTransformation; rfl

@[simp, grind =] theorem coxeterTransformation_apply (hQ : TauCeti.Quiver.IsAcyclic Q)
    (d : Q → ℤ) :
    coxeterTransformation Q hQ d = quiverCoxeterMatrix Q hQ *ᵥ d := by
  unfold coxeterTransformation; rfl

@[simp, grind =] theorem coxeterTransformation_symm_apply (hQ : TauCeti.Quiver.IsAcyclic Q)
    (d : Q → ℤ) :
    (coxeterTransformation Q hQ).symm d = quiverCoxeterInvMatrix Q hQ *ᵥ d := by
  unfold coxeterTransformation; rfl

/-- **Serre duality for the Ringel–Euler form**: `⟨e, Φ_Q d⟩_Q = -⟨d, e⟩_Q`. -/
theorem eulerForm_coxeter_right (hQ : TauCeti.Quiver.IsAcyclic Q) (d e : Q → ℤ) :
    eulerForm Q e (quiverCoxeterMatrix Q hQ *ᵥ d) = -eulerForm Q d e := by
  rw [ringelEulerForm_eq_dotProduct_mulVec, ringelEulerForm_eq_dotProduct_mulVec,
    Matrix.mulVec_mulVec, quiverCoxeterMatrix_def, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (eulerMatrix Q), eulerMatrix_mul_transpose_quiverCartanMatrix Q hQ,
    Matrix.one_mul, Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

theorem eulerForm_coxeter_invariant (hQ : TauCeti.Quiver.IsAcyclic Q) (d e : Q → ℤ) :
    eulerForm Q (quiverCoxeterMatrix Q hQ *ᵥ d) (quiverCoxeterMatrix Q hQ *ᵥ e) =
      eulerForm Q d e := by rw [eulerForm_coxeter_right, eulerForm_coxeter_right, neg_neg]

theorem titsForm_coxeter_invariant (hQ : TauCeti.Quiver.IsAcyclic Q) (d : Q → ℤ) :
    titsForm Q (quiverCoxeterMatrix Q hQ *ᵥ d) = titsForm Q d := by
  rw [TauCeti.titsForm_def, TauCeti.titsForm_def, eulerForm_coxeter_invariant]

private lemma eulerMatrix_mulVec_vertexPreReflectionList_snoc_aux :
    ∀ (t : List Q), t.Nodup → TauCeti.Quiver.IsSinkAdmissible inferInstance t →
      ∀ (d : Q → ℤ) (x : Q), x ∈ t →
        (eulerMatrix Q *ᵥ vertexPreReflectionList Q t d) x = -((eulerMatrix Q)ᵀ *ᵥ d) x := by
  have hEmv (d : Q → ℤ) (x : Q) : (eulerMatrix Q *ᵥ d) x =
      d x - ∑ b : Q, (Fintype.card (x ⟶ b) : ℤ) * d b := by
    simp [Matrix.mulVec, dotProduct, eulerMatrix_apply, sub_mul, ite_mul]
  have hETmv (d : Q → ℤ) (x : Q) : ((eulerMatrix Q)ᵀ *ᵥ d) x =
      d x - ∑ a : Q, (Fintype.card (a ⟶ x) : ℤ) * d a := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, eulerMatrix_apply, sub_mul, ite_mul]
  intro t; induction t using List.reverseRecOn with
  | nil => intro _ _ _ _ hx; simp at hx
  | append_singleton t i ih =>
    intro hnd hadm d x hx; obtain ⟨htnd, _, hdisj⟩ := List.nodup_append.mp hnd
    have hit : i ∉ t := fun hc ↦ hdisj i hc i (List.mem_singleton_self i) rfl
    have hadm_s := TauCeti.Quiver.isSinkAdmissible_append.mp hadm
    have hsink_e (b : Q) := @TauCeti.Quiver.IsSink.isEmpty_hom Q
      (TauCeti.Quiver.reflectList inferInstance t) i
      (TauCeti.Quiver.isSinkAdmissible_cons.mp hadm_s.2).1 b
    let y := vertexPreReflectionList Q t d
    rw [show vertexPreReflectionList Q (t ++ [i]) d = vertexPreReflection Q i y from by
      rw [TauCeti.vertexPreReflectionList_append, mul_apply_eq_comp]; simp [y]]
    have h_in z (hz : z ∈ t) : IsEmpty (z ⟶ i) := ⟨fun e ↦ (hsink_e z).false (cast
      (TauCeti.Quiver.hom_reflectList_of_not_iff inferInstance htnd (a := i) (b := z)
        (fun h ↦ hit (h.mpr hz))).symm e)⟩
    rcases List.mem_append.mp hx with hxt | hxi
    · have hih := ih htnd hadm_s.1 d x hxt; rw [hEmv] at hih ⊢
      have hsum : ∑ b : Q, (Fintype.card (x ⟶ b) : ℤ) * vertexPreReflection Q i y b =
          ∑ b : Q, (Fintype.card (x ⟶ b) : ℤ) * y b := Finset.sum_congr rfl fun b _ ↦ by
        rcases eq_or_ne b i with rfl | hbi
        · simp [Fintype.card_eq_zero_iff.mpr (h_in x hxt)]
        · rw [TauCeti.vertexPreReflection_apply_of_ne Q i y hbi]
      rw [TauCeti.vertexPreReflection_apply_of_ne Q i y (fun h ↦ hit (h ▸ hxt)), hsum]; exact hih
    · obtain rfl : x = i := List.mem_singleton.mp hxi
      have hsplit_out (z : Q → ℤ) (hz : ∀ b ∈ t, z b = y b) :
          ∑ b : Q, (Fintype.card (x ⟶ b) : ℤ) * z b =
            ∑ b ∈ t.toFinset, (Fintype.card (x ⟶ b) : ℤ) * y b :=
        (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by
          have hemp : IsEmpty (x ⟶ b) := by
            rcases eq_or_ne b x with rfl | hbx
            · exact hadm.isEmpty_hom_self (by simp)
            · exact ⟨fun e ↦ (hsink_e b).false (cast (TauCeti.Quiver.hom_reflectList inferInstance
                htnd (a := x) (b := b) (iff_of_false hit (fun hc ↦ hb
                  (List.mem_toFinset.mpr hc)))).symm e)⟩
          rw [Fintype.card_eq_zero_iff.mpr hemp, Nat.cast_zero, zero_mul]).symm.trans
          (Finset.sum_congr rfl fun b hb ↦ by rw [hz b (List.mem_toFinset.mp hb)])
      have hsplit_in : ∑ a : Q, (Fintype.card (a ⟶ x) : ℤ) * y a =
          ∑ a : Q, (Fintype.card (a ⟶ x) : ℤ) * d a := Finset.sum_congr rfl fun a _ ↦ by
        by_cases hat : a ∈ t
        · simp [Fintype.card_eq_zero_iff.mpr (h_in a hat)]
        · exact congrArg _ (TauCeti.vertexPreReflectionList_apply_of_notMem Q hat d)
      rw [hEmv, hETmv, TauCeti.vertexPreReflection_apply_self, hsplit_out _ (fun b hb ↦
          TauCeti.vertexPreReflection_apply_of_ne Q x y fun h ↦ hit (h ▸ hb)),
        show y x = d x from TauCeti.vertexPreReflectionList_apply_of_notMem Q hit d]
      simp only [add_mul, Finset.sum_add_distrib]
      rw [hsplit_out y fun _ _ ↦ rfl, hsplit_in]; ring

/-- **BGP Sink-Admissible Factorization**: `vertexPreReflectionList Q l d = Φ_Q *ᵥ d` and
`vertexPreReflectionList Q l.reverse d = Φ_Q⁻¹ *ᵥ d`. -/
theorem sinkAdmissibleList_eq_coxeter (hQ : TauCeti.Quiver.IsAcyclic Q)
    {l : List Q} (hl_nd : l.Nodup) (hl_all : ∀ x : Q, x ∈ l)
    (hl_adm : TauCeti.Quiver.IsSinkAdmissible inferInstance l) (d : Q → ℤ) :
    vertexPreReflectionList Q l d = quiverCoxeterMatrix Q hQ *ᵥ d ∧
      vertexPreReflectionList Q l.reverse d = quiverCoxeterInvMatrix Q hQ *ᵥ d := by
  have hfwd (z : Q → ℤ) : vertexPreReflectionList Q l z = quiverCoxeterMatrix Q hQ *ᵥ z := by
    have heq : eulerMatrix Q *ᵥ vertexPreReflectionList Q l z = -(eulerMatrix Q)ᵀ *ᵥ z :=
      funext fun x ↦ by simpa only [Matrix.neg_mulVec, Pi.neg_apply] using
        eulerMatrix_mulVec_vertexPreReflectionList_snoc_aux Q l hl_nd hl_adm z x (hl_all x)
    rw [← Matrix.one_mulVec (vertexPreReflectionList Q l z),
      ← transpose_quiverCartanMatrix_mul_eulerMatrix Q hQ, ← Matrix.mulVec_mulVec, heq,
      Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, quiverCoxeterMatrix_def,
      Matrix.neg_mul, Matrix.neg_mulVec]
  refine ⟨hfwd d, ?_⟩
  have hmul := LinearMap.congr_fun (TauCeti.vertexPreReflectionList_reverse_mul Q (l := l)
    (fun i _ ↦ hQ.isEmpty_hom_self i)) (quiverCoxeterInvMatrix Q hQ *ᵥ d)
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hmul
  rwa [hfwd, Matrix.mulVec_mulVec, quiverCoxeterMatrix_mul_inv Q hQ, Matrix.one_mulVec] at hmul

/-- **BGP Source-Admissible Reverse Factorization**: `vertexPreReflectionList Q l d = Φ_Q⁻¹ *ᵥ d`
and `vertexPreReflectionList Q l.reverse d = Φ_Q *ᵥ d`. -/
theorem sourceAdmissibleList_eq_coxeterInv (hQ : TauCeti.Quiver.IsAcyclic Q)
    {l : List Q} (hl_nd : l.Nodup) (hl_all : ∀ x : Q, x ∈ l)
    (hl_adm : TauCeti.Quiver.IsSourceAdmissible inferInstance l) (d : Q → ℤ) :
    vertexPreReflectionList Q l d = quiverCoxeterInvMatrix Q hQ *ᵥ d ∧
      vertexPreReflectionList Q l.reverse d = quiverCoxeterMatrix Q hQ *ᵥ d := by
  have hrev := hl_adm.isSinkAdmissible_reverse
  rw [TauCeti.Quiver.reflectList_eq_self inferInstance hl_nd hl_all] at hrev
  have h := sinkAdmissibleList_eq_coxeter Q hQ (List.nodup_reverse.mpr hl_nd)
    (fun x ↦ List.mem_reverse.mpr (hl_all x)) hrev d
  rw [List.reverse_reverse] at h; exact ⟨h.2, h.1⟩

end CoxeterMatrices

private lemma finrank_eq_of_smul_eq {k M N : Type*} [DivisionRing k]
    [AddCommGroup M] [AddCommGroup N] {m₁ : Module k M} {m₂ : Module k N} (e : M ≃+ N)
    (hsmul : ∀ (c : k) (x : M), e (m₁.smul c x) = m₂.smul c (e x)) :
    @Module.finrank k M _ _ m₁ = @Module.finrank k N _ _ m₂ :=
  (@LinearEquiv.mk k k _ _ (RingHom.id k) (RingHom.id k) _ _ M N _ _ m₁ m₂
    { toFun := e, map_add' := e.map_add, map_smul' := hsmul } e.symm e.left_inv
    e.right_inv).finrank_eq

private lemma hom_eq_zero_of_indecomposable_not_projective {k : Type u} [Field k] [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] [Small.{t} (pathAlgebra k Q)]
    (X Pj : ModuleCat.{t} (pathAlgebra k Q))
    [Projective Pj] (hX_ind : Indecomposable X) (hX_not_proj : ¬ Projective X)
    (φ : X →ₗ[pathAlgebra k Q] Pj) : φ = 0 := by
  let A := pathAlgebra k Q
  by_contra hne
  let I_mod := ModuleCat.of A (LinearMap.range φ)
  let Q_mod := ModuleCat.of A (Pj ⧸ LinearMap.range φ)
  have hsc_I : (ShortComplex.mk (ModuleCat.ofHom (X := I_mod) (Y := Pj)
      (LinearMap.range φ).subtype)
      (ModuleCat.ofHom (X := Pj) (Y := Q_mod) (LinearMap.range φ).mkQ)
      (by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr x.2)).ShortExact :=
    ShortComplex.ShortExact.mk'
      (by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          exact (LinearMap.exact_iff.mp (LinearMap.exact_subtype_mkQ _)).symm)
      ((ModuleCat.mono_iff_injective _).mpr Subtype.val_injective)
      ((ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _))
  have hI_cat : Projective I_mod := projective_iff_hasProjectiveDimensionLT_one.2
    ((hsc_I.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).1
      (TauCeti.QuiverRep.hasProjectiveDimensionLT_two_moduleCat Q_mod))
  let fHom : X ⟶ I_mod := ModuleCat.ofHom φ.rangeRestrict
  have : Epi fHom := (ModuleCat.epi_iff_surjective _).mpr fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let secHom := Projective.factorThru (𝟙 I_mod) fHom
  have hsec : secHom ≫ fHom = 𝟙 I_mod := Projective.factorThru_comp (𝟙 I_mod) fHom
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hX_ind
      (by rw [Category.assoc, ← Category.assoc secHom, hsec, Category.id_comp]) with h0 | h1
  · rw [(cancel_epi fHom).mp (h0.trans Limits.comp_zero.symm), Limits.zero_comp] at hsec
    exact hne (LinearMap.ext fun x ↦ by
      simpa [fHom] using congrArg (fun f : I_mod ⟶ I_mod ↦ (f.hom (φ.rangeRestrict x)).1)
        hsec.symm)
  · exact hX_not_proj (Projective.of_iso ⟨secHom, fHom, hsec, h1⟩ hI_cat)

private lemma finrank_projTensorRep_hom_eq_dimVector
    {k : Type u} [Field k] (j : Q) (N : QuiverRep.{u, v, w, max u v w t} k Q) :
    Module.finrank k
      (TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k) ⟶ N) = dimVector N j := by
  let V := TauCeti.QuiverRep.vertexSpace k Q N j
  let eU : (ULift.{t, u} k →ₗ[k] V) ≃ₗ[k] V :=
    { toFun := fun f ↦ f (ULift.up 1)
      invFun := fun v ↦
        (LinearMap.toSpanSingleton k V v).comp (ULift.moduleEquiv (R := k) (M := k)).toLinearMap
      left_inv := fun f ↦ LinearMap.ext fun x ↦ by
        obtain ⟨c⟩ := x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ULift.moduleEquiv_apply,
          LinearMap.toSpanSingleton_apply]
        rw [← f.map_smul]
        exact congrArg f (ULift.ext (by simp [smul_eq_mul]))
      right_inv := fun v ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq := ((TauCeti.QuiverRep.projTensorRepHomEquiv j (ULift.{t, u} k) N).trans eU).finrank_eq
  exact heq.trans (TauCeti.dimVector_apply N j).symm

private lemma isFinDim_projTensorRep_ulift [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) {k : Type u} [Field k] (j : Q) :
    IsFinDim k Q (TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k)) :=
  TauCeti.isFinDim_iff.mpr fun x ↦ by
    have : Finite (Quiver.Path j x) := finite_path_of_isAcyclic Q hQ j x
    let e : (Quiver.Path j x →₀ ULift.{t, u} k) ≃ₗ[k] (Quiver.Path j x →₀ k) :=
      Finsupp.mapRange.linearEquiv (ULift.moduleEquiv (R := k) (M := k))
    let b : Module.Basis (Quiver.Path j x) k (Quiver.Path j x →₀ ULift.{t, u} k) :=
      Finsupp.basisSingleOne.map e.symm
    exact Module.Finite.of_basis b

private lemma dimVector_projTensorRep_ulift {k : Type u} [Field k] (j x : Q) :
    dimVector (TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k)) x =
      Nat.card (Quiver.Path j x) := by
  let e : (Quiver.Path j x →₀ ULift.{t, u} k) ≃ₗ[k] (Quiver.Path j x →₀ k) :=
    Finsupp.mapRange.linearEquiv (ULift.moduleEquiv (R := k) (M := k))
  let b : Module.Basis (Quiver.Path j x) k (Quiver.Path j x →₀ ULift.{t, u} k) :=
    Finsupp.basisSingleOne.map e.symm
  rw [TauCeti.dimVector_apply]
  exact Module.finrank_eq_nat_card_basis b

private lemma finrank_indecProj_hom_eq_dimVector [Finite Q]
    {k : Type u} [Field k] (j : Q) (Y : ModuleCat.{max u v w t} (pathAlgebra k Q)) :
    let E := quiverRepEquivalence.{u, v, w, max u v w t} k Q
    let Rj : QuiverRep.{u, v, w, max u v w t} k Q :=
      TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k)
    Module.finrank k (E.functor.obj Rj ⟶ Y) =
      dimVector ((quiverRepFunctor.{u, v, w, max u v w t} k Q).obj Y) j := by
  let E := quiverRepEquivalence.{u, v, w, max u v w t} k Q
  let F := quiverRepFunctor.{u, v, w, max u v w t} k Q
  have hEinv : E.inverse = F := TauCeti.quiverRepEquivalence_inverse k Q
  let Rj : QuiverRep.{u, v, w, max u v w t} k Q :=
    TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k)
  let Pj := E.functor.obj Rj
  have eIso : F.obj Pj ≅ Rj :=
    eqToIso (congrArg (fun G ↦ G.obj Pj) hEinv.symm) ≪≫ (E.unitIso.app Rj).symm
  rw [← finrank_projTensorRep_hom_eq_dimVector.{u, v, w, t} Q j (F.obj Y)]
  exact finrank_eq_of_smul_eq
    ({ toFun := fun f ↦ eIso.inv ≫ F.map f
       invFun := fun g ↦ F.preimage (eIso.hom ≫ g)
       left_inv := fun f ↦ by simp [F.preimage_map]
       right_inv := fun g ↦ by simp
       map_add' := fun f₁ f₂ ↦ by rw [F.map_add, Preadditive.comp_add] } :
      (Pj ⟶ Y) ≃+ (Rj ⟶ F.obj Y))
    fun c f ↦ by
      change eIso.inv ≫ F.map (c • f) = c • (eIso.inv ≫ F.map f)
      rw [F.map_smul, Linear.comp_smul]

private lemma finrank_hom_indecProj_eq_eulerForm [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) {k : Type u} [Field k]
    (P : ModuleCat.{max u v w t} (pathAlgebra k Q)) [FiniteDimensional k P]
    [Module.Projective (pathAlgebra k Q) P] (j : Q) :
    let E := quiverRepEquivalence.{u, v, w, max u v w t} k Q
    let Rj : QuiverRep.{u, v, w, max u v w t} k Q :=
      TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k)
    (Module.finrank k (P →ₗ[pathAlgebra k Q] E.functor.obj Rj) : ℤ) =
      eulerForm Q
        (fun x ↦ (dimVector ((quiverRepFunctor.{u, v, w, max u v w t} k Q).obj P) x : ℤ))
        (fun x ↦ (Nat.card (Quiver.Path j x) : ℤ)) := by
  have := finite_path_of_isAcyclic Q hQ
  have : Small.{max u v w t} (pathAlgebra k Q) := inferInstance
  let E := quiverRepEquivalence.{u, v, w, max u v w t} k Q
  let F := quiverRepFunctor.{u, v, w, max u v w t} k Q
  have hEinv : E.inverse = F := TauCeti.quiverRepEquivalence_inverse k Q
  let Rj : QuiverRep.{u, v, w, max u v w t} k Q :=
    TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k)
  let Pj := E.functor.obj Rj
  have : Projective P := ModuleCat.projective_of_categoryTheory_projective P
  have hFP_proj : Projective (F.obj P) := by rw [← hEinv]; infer_instance
  have hRj_fd : IsFinDim k Q Rj := isFinDim_projTensorRep_ulift Q hQ j
  have heuler :=
    TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext_one.{u, v, w, max u v w t}
      (TauCeti.isFinDim_quiverRepFunctor_obj k Q P inferInstance) hRj_fd
  have : Subsingleton (Ext (F.obj P) Rj 1) := by
    have h := projective_iff_subsingleton_ext_one.mp hFP_proj; exact @h Rj
  have hex0 : Module.finrank k (Ext (F.obj P) Rj 1) = 0 := Module.finrank_zero_of_subsingleton
  rw [hex0, Nat.cast_zero, sub_zero, show (fun x : Q ↦ (dimVector Rj x : ℤ)) = _ from
      funext fun x ↦ by rw [dimVector_projTensorRep_ulift]] at heuler
  rw [heuler]; congr 1
  have eIso : F.obj Pj ≅ Rj :=
    eqToIso (congrArg (fun G ↦ G.obj Pj) hEinv.symm) ≪≫ (E.unitIso.app Rj).symm
  refine finrank_eq_of_smul_eq
    ({ toFun := fun f ↦ F.map (ModuleCat.ofHom f) ≫ eIso.hom
       invFun := fun g ↦ (F.preimage (g ≫ eIso.inv)).hom
       left_inv := fun _ ↦ by simp [F.preimage_map], right_inv := fun _ ↦ by simp
       map_add' := fun f₁ f₂ ↦ by
         change F.map (ModuleCat.ofHom f₁ + ModuleCat.ofHom f₂) ≫ eIso.hom = _
         rw [F.map_add, Preadditive.add_comp] } : (P →ₗ[pathAlgebra k Q] Pj) ≃+ (F.obj P ⟶ Rj))
    fun c f ↦ by
      have hsm : ModuleCat.ofHom (c • f) = c • ModuleCat.ofHom f := ModuleCat.hom_ext <|
        LinearMap.ext fun y ↦ (algebraMap_smul (pathAlgebra k Q) c (f y)).symm
      change F.map (ModuleCat.ofHom (c • f)) ≫ eIso.hom =
        c • (F.map (ModuleCat.ofHom f) ≫ eIso.hom)
      rw [hsm, F.map_smul, Linear.smul_comp]

/-- **Auslander–Reiten Translation Dimension Formula via the Coxeter Matrix**: for any finite
acyclic quiver `Q`, field `k : Type u`, and finite-dimensional indecomposable non-projective `M`,
`dimVector (arTranslate M) = Φ_Q *ᵥ dimVector M`. -/
theorem arTranslate_dimVector_eq_coxeterMatrix_mulVec [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] (hQ : TauCeti.Quiver.IsAcyclic Q) {k : Type u} [Field k]
    (M : QuiverRep.{u, v, w, max u v w t} k Q)
    (hM : IsFinDim k Q M) (hiM : Indecomposable M) (hpM : ¬ Projective M) :
    have : Finite (TauCeti.Quiver.TotalPath Q) := TauCeti.finite_paths_of_isAcyclic hQ
    (fun j : Q ↦ (dimVector (arTranslate.{u, v, w, t} k Q M hM) j : ℤ)) =
      quiverCoxeterMatrix Q hQ *ᵥ (fun j : Q ↦ (dimVector M j : ℤ)) := by
  classical
  have : Finite (TauCeti.Quiver.TotalPath Q) := TauCeti.finite_paths_of_isAcyclic hQ
  have := finite_path_of_isAcyclic Q hQ; let A := pathAlgebra k Q
  have : Small.{max u v w t} A := inferInstance
  have : FiniteDimensional k A := TauCeti.finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
  have : IsArtinianRing A := .of_finite k A; have : IsNoetherianRing A := .of_finite k A
  let E := quiverRepEquivalence.{u, v, w, max u v w t} k Q
  let F := quiverRepFunctor.{u, v, w, max u v w t} k Q
  have hEinv : E.inverse = F := TauCeti.quiverRepEquivalence_inverse k Q; let X := E.functor.obj M
  have hX_fd := TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k Q M hM
  have : Module.Finite A X :=
    TauCeti.module_finite_pathAlgebra_quiverRepEquivalenceFunctorObj_of_isFinDim k Q M hM
  obtain ⟨P, hP⟩ := TauCeti.FiniteProjectivePresentation.exists_isMinimal (M := X)
  obtain ⟨eτ⟩ := TauCeti.nonempty_iso_arTranslate.{u, v, w, t} k Q M hM P hP
  have : FiniteDimensional k P.P₀ := Module.Finite.trans A P.P₀
  have hP₁_fd : FiniteDimensional k P.P₁ := Module.Finite.trans A P.P₁
  let scFull : ShortComplex (ModuleCat.{max u v w t} A) :=
    ShortComplex.mk (ModuleCat.ofHom P.p) (ModuleCat.ofHom P.π) (by ext x; exact hP.apply_mem_ker x)
  have hsc_full : scFull.ShortExact := by
    have : Projective (ModuleCat.of A (LinearMap.ker P.π)) :=
      projective_iff_hasProjectiveDimensionLT_one.2 (((P.π.shortExact_shortComplexKer
        hP.surjective).hasProjectiveDimensionLT_X₃_iff 0 inferInstance).1
        (TauCeti.QuiverRep.hasProjectiveDimensionLT_two_moduleCat X))
    have : Module.Projective A P.P₁ := P.projective₁
    have : Module.Projective A (LinearMap.ker P.π) :=
      LinearMap.moduleProjective_of_projective_of_surjective
        hP.isProjectiveCover_codRestrict.surjective
    exact ShortComplex.ShortExact.mk'
      (by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          exact (LinearMap.exact_iff.mp hP.exact).symm)
      ((ModuleCat.mono_iff_injective _).mpr fun _ _ hxy ↦
        (hP.isProjectiveCover_codRestrict.bijective_of_comp_eq TauCeti.isProjectiveCover_id
          (LinearMap.id_comp _)).injective (Subtype.ext hxy))
      ((ModuleCat.epi_iff_surjective _).mpr hP.surjective)
  have hdim_M : (fun x : Q ↦ (dimVector (F.obj P.P₀) x : ℤ)) -
      (fun x : Q ↦ (dimVector (F.obj P.P₁) x : ℤ)) = (fun x : Q ↦ (dimVector M x : ℤ)) := by
    have := hsc_full.mono_f; have := hsc_full.epi_g
    have hadd := TauCeti.dimVector_add_of_shortExact (hsc_full.map E.inverse)
      (TauCeti.isFinDim_iff.mp (by
        dsimp [scFull]; rw [hEinv]; exact TauCeti.isFinDim_quiverRepFunctor_obj k Q P.P₁ hP₁_fd))
      (TauCeti.isFinDim_iff.mp (by
        dsimp [scFull]; rw [hEinv]; exact TauCeti.isFinDim_quiverRepFunctor_obj k Q X hX_fd))
    funext x; have hx := congrFun hadd x
    have hx0 : dimVector (E.inverse.obj X) x = dimVector M x :=
      congrFun (TauCeti.dimVector_eq_of_iso (E.unitIso.app M).symm) x
    change dimVector (E.inverse.obj P.P₀) x =
      dimVector (E.inverse.obj P.P₁) x + dimVector (E.inverse.obj X) x at hx
    rw [hx0, hEinv] at hx; simp only [Pi.sub_apply]; omega
  have hX_ind : Indecomposable X := E.indecomposable_functor_obj hiM
  have hX_not_proj : ¬ Projective X := fun _ ↦
    hpM (Projective.of_iso (E.unitIso.app M).symm (inferInstance : Projective (E.inverse.obj X)))
  funext j; have hserre := eulerForm_coxeter_right Q hQ (fun x ↦ (dimVector M x : ℤ))
    (fun x ↦ (Nat.card (Quiver.Path j x) : ℤ))
  rw [TauCeti.eulerForm_card_path_left] at hserre
  rw [TauCeti.dimVector_eq_of_iso eτ, hserre, ← hdim_M, map_sub, LinearMap.sub_apply]
  let Rj : QuiverRep.{u, v, w, max u v w t} k Q :=
    TauCeti.QuiverRep.projTensorRep k Q j (ULift.{t, u} k)
  let Pj := E.functor.obj Rj
  have : Projective Pj := (E.map_projective_iff Rj).mpr inferInstance
  have hRj_fd : IsFinDim k Q Rj := isFinDim_projTensorRep_ulift Q hQ j
  have : FiniteDimensional k Pj :=
    TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k Q Rj hRj_fd
  have hdim_τ : (dimVector (F.obj (ModuleCat.of A (AuslanderReitenTranslate k P.p))) j : ℤ) =
      (Module.finrank k ((P.P₁ →ₗ[A] Pj) ⧸ LinearMap.range (P.p.lcomp k Pj)) : ℤ) := by
    rw [← finrank_indecProj_hom_eq_dimVector.{u, v, w, t} Q j
      (ModuleCat.of A (AuslanderReitenTranslate k P.p))]
    congr 1
    have hEq :=
      (LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (E := k) P.p (N := Pj)).finrank_eq
    refine Eq.trans ?_ (hEq.symm.trans (Subspace.dual_finrank_eq (K := k)
      (V := (P.P₁ →ₗ[A] Pj) ⧸ LinearMap.range (P.p.lcomp k Pj))))
    exact finrank_eq_of_smul_eq
      ({ toFun := fun f ↦ f.hom, invFun := fun g ↦ ModuleCat.ofHom g
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
        (Pj ⟶ ModuleCat.of A (AuslanderReitenTranslate k P.p)) ≃+
          (Pj →ₗ[A] AuslanderReitenTranslate k P.p))
      fun c f ↦ LinearMap.ext fun x ↦ algebraMap_smul A c (f.hom x)
  have : Subsingleton (X →ₗ[A] Pj) := ⟨fun φ₁ φ₂ ↦ by
    rw [hom_eq_zero_of_indecomposable_not_projective Q X Pj hX_ind hX_not_proj φ₁,
      hom_eq_zero_of_indecomposable_not_projective Q X Pj hX_ind hX_not_proj φ₂]⟩
  have hker_eq : LinearMap.ker (P.p.lcomp k Pj) = LinearMap.range (P.π.lcomp k Pj) := by
    ext g; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine ⟨fun hg ↦ ?_, ?_⟩
    · have hle : LinearMap.ker P.π ≤ LinearMap.ker g := by
        rw [LinearMap.exact_iff.mp hP.exact]; rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun hg x
      exact ⟨Submodule.liftQ _ g hle ∘ₗ
        (P.π.quotKerEquivOfSurjective hP.surjective).symm.toLinearMap, by ext x; simp⟩
    · rintro ⟨h, rfl⟩; ext x; simp [LinearMap.mem_ker.mp (hP.apply_mem_ker x)]
  have hfd_hom (N : ModuleCat.{max u v w t} A) [FiniteDimensional k N] :
      FiniteDimensional k (N →ₗ[A] Pj) := Module.Finite.of_injective
    ({ toFun := LinearMap.restrictScalars k, map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (N →ₗ[A] Pj) →ₗ[k] (N →ₗ[k] Pj))
    fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
  have : FiniteDimensional k (P.P₁ →ₗ[A] Pj) := hfd_hom P.P₁
  have : FiniteDimensional k (P.P₀ →ₗ[A] Pj) := hfd_hom P.P₀
  have hfin_coker : (Module.finrank k ((P.P₁ →ₗ[A] Pj) ⧸ LinearMap.range (P.p.lcomp k Pj)) : ℤ) =
      (Module.finrank k (P.P₁ →ₗ[A] Pj) : ℤ) - (Module.finrank k (P.P₀ →ₗ[A] Pj) : ℤ) := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (P.p.lcomp k Pj))
    have h2 := LinearMap.finrank_range_add_finrank_ker (P.p.lcomp k Pj)
    have h0 : Module.finrank k (X →ₗ[A] Pj) = 0 := Module.finrank_zero_of_subsingleton
    rw [hker_eq, ← (LinearEquiv.ofInjective (P.π.lcomp k Pj) fun _ _ hh ↦ by
        ext x; obtain ⟨y, rfl⟩ := hP.surjective x; exact LinearMap.congr_fun hh y).finrank_eq,
      h0, add_zero] at h2; dsimp only [A] at h1 h2 ⊢; omega
  rw [hdim_τ, hfin_coker, finrank_hom_indecProj_eq_eulerForm Q hQ P.P₀ j,
    finrank_hom_indecProj_eq_eulerForm Q hQ P.P₁ j]; linarith

/-- **Coxeter Transformation, Serre Duality, BGP Reflections, and Auslander–Reiten Translation**:
combines the matrix inverse identities and expressions for `Φ_Q`, Serre duality and invariance of
the Euler and Tits forms, BGP sink-admissible and source-admissible reflection factorizations with
representation dimension actions, and compatibility with `arTranslate`. -/
theorem coxeterTransformation_bgpReflection_product
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (hQ : TauCeti.Quiver.IsAcyclic Q) {k : Type u} [Field k] (d e : Q → ℤ) :
    have : Finite (TauCeti.Quiver.TotalPath Q) := TauCeti.finite_paths_of_isAcyclic hQ
    ((eulerMatrix Q)⁻¹ = (quiverCartanMatrix Q hQ)ᵀ ∧
      ((eulerMatrix Q)ᵀ)⁻¹ = quiverCartanMatrix Q hQ ∧
      (quiverCartanMatrix Q hQ)⁻¹ = (eulerMatrix Q)ᵀ ∧
      quiverCoxeterMatrix Q hQ = -(((eulerMatrix Q)ᵀ)⁻¹)ᵀ * (eulerMatrix Q)ᵀ ∧
      quiverCoxeterMatrix Q hQ = -(eulerMatrix Q)⁻¹ * (eulerMatrix Q)ᵀ ∧
      quiverCoxeterMatrix Q hQ = -(quiverCartanMatrix Q hQ)ᵀ * (quiverCartanMatrix Q hQ)⁻¹ ∧
      quiverCoxeterMatrix Q hQ * quiverCoxeterInvMatrix Q hQ = 1 ∧
      quiverCoxeterInvMatrix Q hQ * quiverCoxeterMatrix Q hQ = 1) ∧
    (eulerForm Q d e = -eulerForm Q e (quiverCoxeterMatrix Q hQ *ᵥ d) ∧
      eulerForm Q (quiverCoxeterMatrix Q hQ *ᵥ d) (quiverCoxeterMatrix Q hQ *ᵥ e) =
        eulerForm Q d e ∧
      titsForm Q (quiverCoxeterMatrix Q hQ *ᵥ d) = titsForm Q d) ∧
    ((∀ l : List Q, l.Nodup → (∀ x : Q, x ∈ l) →
        TauCeti.Quiver.IsSinkAdmissible inferInstance l →
        vertexPreReflectionList Q l d = quiverCoxeterMatrix Q hQ *ᵥ d ∧
          vertexPreReflectionList Q l.reverse d = quiverCoxeterInvMatrix Q hQ *ᵥ d) ∧
      (∀ l : List Q, l.Nodup → (∀ x : Q, x ∈ l) →
        TauCeti.Quiver.IsSourceAdmissible inferInstance l →
        vertexPreReflectionList Q l d = quiverCoxeterInvMatrix Q hQ *ᵥ d ∧
          vertexPreReflectionList Q l.reverse d = quiverCoxeterMatrix Q hQ *ᵥ d) ∧
      (∀ (M : QuiverRep.{u, v, w, max v w t} k Q) {i : Q} (hi : TauCeti.Quiver.IsSink i),
        (∀ a : Σ b : Q, (b ⟶ i), FiniteDimensional k (M.obj a.1)) →
        Function.Surjective (TauCeti.incomingSum.{u, v, w, t} M i) →
        (fun j : Q ↦ (dimVector (TauCeti.reflectRep.{u, v, w, t} M hi) j : ℤ)) =
          vertexPreReflection Q i (fun j : Q ↦ (dimVector M j : ℤ))) ∧
      (∀ (M : QuiverRep.{u, v, w, max v w t} k Q) {i : Q} (hi : TauCeti.Quiver.IsSource i),
        (∀ a : Σ b : Q, (i ⟶ b), FiniteDimensional k (M.obj a.1)) →
        Function.Injective (TauCeti.outgoingMap.{u, v, w, t} M i) →
        (fun j : Q ↦ (dimVector (TauCeti.sourceReflectRep.{u, v, w, t} M hi) j : ℤ)) =
          vertexPreReflection Q i (fun j : Q ↦ (dimVector M j : ℤ)))) ∧
    (∀ (M : QuiverRep.{u, v, w, max u v w t} k Q) (hM : IsFinDim k Q M),
      Indecomposable M → ¬ Projective M →
      (fun j : Q ↦ (dimVector (arTranslate.{u, v, w, t} k Q M hM) j : ℤ)) =
        quiverCoxeterMatrix Q hQ *ᵥ (fun j : Q ↦ (dimVector M j : ℤ))) :=
  ⟨⟨eulerMatrix_inv_eq_transpose_cartanMatrix Q hQ,
    transpose_eulerMatrix_inv_eq_cartanMatrix Q hQ,
    quiverCartanMatrix_inv_eq_transpose_eulerMatrix Q hQ,
    quiverCoxeterMatrix_eq_neg_transpose_inv_transpose_mul_transpose Q hQ,
    quiverCoxeterMatrix_eq_neg_inv_mul_transpose Q hQ,
    quiverCoxeterMatrix_eq_neg_transpose_cartan_mul_inv Q hQ,
    quiverCoxeterMatrix_mul_inv Q hQ, quiverCoxeterInvMatrix_mul Q hQ⟩,
   ⟨by rw [eulerForm_coxeter_right Q hQ d e, neg_neg],
    eulerForm_coxeter_invariant Q hQ d e, titsForm_coxeter_invariant Q hQ d⟩,
   ⟨fun _ hl_nd hl_all hl_adm ↦ sinkAdmissibleList_eq_coxeter Q hQ hl_nd hl_all hl_adm d,
    fun _ hl_nd hl_all hl_adm ↦ sourceAdmissibleList_eq_coxeterInv Q hQ hl_nd hl_all hl_adm d,
    fun M _ hi hM hsurj ↦ TauCeti.dimVector_reflectRep.{u, v, w, t} M hi hM hsurj,
    fun M _ hi hM hinj ↦ TauCeti.dimVector_sourceReflectRep.{u, v, w, t} M hi hM hinj⟩,
   fun M hM hiM hpM ↦ arTranslate_dimVector_eq_coxeterMatrix_mulVec Q hQ M hM hiM hpM⟩

end CoxeterAndBGP

/-! ### Section 3: Tits Quadratic Form Positive-Definiteness ↔ ADE Dynkin + Gabriel's Theorem -/
section ADEDynkinGabriel

/-- Explicit enumeration of valid simply-laced Dynkin types: `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`),
`E₆`, `E₇`, and `E₈`. -/
theorem dynkinType_valid_and_isSimplyLaced_iff (t : DynkinType) : t.Valid ∧ t.IsSimplyLaced ↔
      (∃ n, 1 ≤ n ∧ t = .A n) ∨ (∃ n, 4 ≤ n ∧ t = .D n) ∨ t = .E6 ∨ t = .E7 ∨ t = .E8 := by
  cases t <;> simp [TauCeti.DynkinType.valid_A, TauCeti.DynkinType.isSimplyLaced_A,
    TauCeti.DynkinType.not_isSimplyLaced_B, TauCeti.DynkinType.not_isSimplyLaced_C,
    TauCeti.DynkinType.valid_D, TauCeti.DynkinType.isSimplyLaced_D, TauCeti.DynkinType.valid_E6,
    TauCeti.DynkinType.isSimplyLaced_E6, TauCeti.DynkinType.valid_E7,
    TauCeti.DynkinType.isSimplyLaced_E7, TauCeti.DynkinType.valid_E8,
    TauCeti.DynkinType.isSimplyLaced_E8, TauCeti.DynkinType.not_isSimplyLaced_F4,
    TauCeti.DynkinType.not_isSimplyLaced_G2]

/-- **Positive-Definiteness of the Tits Form, ADE Dynkin Classification, and Gabriel's Theorem**:
equates positive-definiteness of `titsForm Q` on a connected finite quiver `Q` with the
explicit ADE Dynkin classification and `TauCeti.IsFiniteRepType k Q`, and under positive
definiteness provides the Gabriel positive-root bijection and Weyl-orbit root characterization. -/
theorem titsQuadraticForm_posDef_iff_adeDynkin
    (Q : Type v) [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (k : Type u) [Field k] (hconn : (TauCeti.Quiver.underlyingGraph Q).Connected) :
    ((titsForm Q).PosDef ↔ (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
      ∃ t : DynkinType,
        ((∃ n, 1 ≤ n ∧ t = .A n) ∨ (∃ n, 4 ≤ n ∧ t = .D n) ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) ∧
        Nonempty (TauCeti.Quiver.underlyingGraph Q ≃g TauCeti.diagramGraph t.cartanMatrix)) ∧
    ((titsForm Q).PosDef ↔ TauCeti.IsFiniteRepType.{u, v, w, u} k Q) ∧
    (∀ hpd : (titsForm Q).PosDef,
      (∀ X, (TauCeti.gabrielIndecomposableEquivPositiveRoot.{u, v, w, t} (k := k) hpd X).val =
          TauCeti.isoClassDimVector.{u, v, w, max u t} X) ∧
      (∀ d : Q → ℕ, (∃ (w : List Q) (j : Q),
          vertexPreReflectionList Q w (Pi.single j 1) = fun x ↦ (d x : ℤ)) ↔
        titsForm Q (fun x ↦ (d x : ℤ)) = 1) ∧
      (∀ d : Q → ℕ, (∃ M : QuiverRep.{u, v, w, max u v w t} k Q,
          Indecomposable M ∧ IsFinDim k Q M ∧ dimVector M = d) ↔
        titsForm Q (fun x ↦ (d x : ℤ)) = 1)) := by
  refine ⟨?_, (TauCeti.isFiniteRepType_iff_titsForm_posDef hconn).symm, fun hpd ↦ ⟨fun X ↦
      TauCeti.coe_gabrielIndecomposableEquivPositiveRoot_apply.{u, v, w, t} (k := k) hpd X,
    fun d ↦ (TauCeti.titsForm_eq_one_iff_exists_vertexPreReflectionList_single Q hpd
      (fun x ↦ Int.natCast_nonneg (d x))).symm, fun d ↦ ⟨fun ⟨M, hM, hfd, hd⟩ ↦ hd ▸
      TauCeti.titsForm_dimVector_eq_one_of_indecomposable.{u, v, w, max u t} hpd M hM hfd,
    fun hroot ↦ ?_⟩⟩⟩
  · rw [TauCeti.titsForm_posDef_iff_card_hom_add_card_hom_le_one_and_exists_dynkinType_iso hconn]
    exact ⟨fun ⟨hc, t, hv, hs, hi⟩ ↦ ⟨hc, t, (dynkinType_valid_and_isSimplyLaced_iff t).mp
        ⟨hv, hs⟩, hi⟩, fun ⟨hc, t, ha, hi⟩ ↦ let ⟨hv, hs⟩ :=
      (dynkinType_valid_and_isSimplyLaced_iff t).mpr ha; ⟨hc, t, hv, hs, hi⟩⟩
  · let Y := (CategoryTheory.fromSkeleton _).obj
      ((TauCeti.gabrielIndecomposableEquivPositiveRoot.{u, v, w, t} (k := k) hpd).symm
        ⟨fun x ↦ (d x : ℤ), fun x ↦ Int.natCast_nonneg _, hroot⟩)
    exact ⟨Y.obj, Y.property.2, Y.property.1, funext fun x ↦ Int.ofNat.inj <| by
      simpa [TauCeti.isoClassDimVector_apply] using congrFun
        (TauCeti.isoClassDimVector_gabrielIndecomposableEquivPositiveRoot_symm_apply.{u, v, w, t}
          (k := k) hpd ⟨fun x ↦ (d x : ℤ), fun x ↦ Int.natCast_nonneg _, hroot⟩) x⟩

end ADEDynkinGabriel

end RepresentationTheory.AzumayaCartanCoxeter
