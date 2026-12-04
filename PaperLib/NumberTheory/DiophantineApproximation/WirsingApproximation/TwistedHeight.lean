/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Algebra.Module.ZLattice.RationalSubspace
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic

import Mathlib.RingTheory.Polynomial.Content
import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Linearly Twisted Euclidean Subspace Heights and Schmidt's Inequality

This module develops saturated `ℤ`-basis extension properties for rational subspaces
`V : Submodule ℚ (ι → ℚ)`, the Veronese evaluation vector `PaperLib.Polynomial.veroneseVec` and
rational polynomial coefficient subspaces `PaperLib.Polynomial.polySubspaceRat`, and linearly
twisted Euclidean subspace heights `PaperLib.Submodule.twistedEuclideanHeight` together with
Schmidt's submodularity inequality under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.veroneseVec`: the Veronese evaluation vector `(1, ξ, …, ξ ^ m)`.
* `PaperLib.Polynomial.coeffVecRat`, `PaperLib.Polynomial.coeffVecReal`: truncated coefficient
  vectors of integer and real polynomials.
* `PaperLib.Polynomial.polySubspaceRat`: rational subspace spanned by polynomial coefficient
  vectors.
* `PaperLib.Submodule.twistedEuclideanHeight`: linearly twisted Euclidean subspace height of a
  rational subspace.

## Main results

* `PaperLib.Submodule.finrank_intLattice`, `PaperLib.Submodule.realSpan_eq_span_intPoints`,
  `PaperLib.Submodule.exists_basis_intLattice`,
  `PaperLib.Submodule.exists_basis_intPoints_extend`,
  `PaperLib.Submodule.exists_basis_intLattice_extend`: saturated `ℤ`-bases and basis extensions
  for rational subspaces.
* `PaperLib.Submodule.intPoints_basis_change`,
  `PaperLib.Submodule.one_le_det_sq_of_intPoints_linearIndependent`,
  `PaperLib.Submodule.exists_compatible_intPoints_bases`: unimodular `ℤ`-basis transitions,
  integer minor bounds, and compatible `ℤ`-bases for `U ⊓ W`, `U`, `W`, and `U ⊔ W`.
* `PaperLib.Polynomial.dotProduct_coeffVecReal_veroneseVec`,
  `PaperLib.Polynomial.dotProduct_ratCast_coeffVecRat_veroneseVec`,
  `PaperLib.Polynomial.linearIndependent_coeffVecRat`,
  `PaperLib.Polynomial.finrank_polySubspaceRat_range`,
  `PaperLib.Polynomial.exists_smul_eq_of_mem_intPoints_polySubspaceRat_singleton`: evaluation
  pairings, linear independence, dimension, and primitive-point characterization for polynomial
  coefficient subspaces.
* `PaperLib.Submodule.twistedEuclideanHeight_def`,
  `PaperLib.Submodule.twistedEuclideanHeight_eq_sqrt_sum_plucker_sq`,
  `PaperLib.Submodule.twistedEuclideanHeight_eq_sqrt_det_gram`,
  `PaperLib.Submodule.twistedEuclideanHeight_pos`,
  `PaperLib.Submodule.twistedEuclideanHeight_bot`,
  `PaperLib.Submodule.twistedEuclideanHeight_top`,
  `PaperLib.Submodule.twistedEuclideanHeight_refl_eq_subspaceHeight`,
  `PaperLib.Submodule.euclideanHeight_euclideanDual`,
  `PaperLib.Submodule.twistedEuclideanHeight_inf_mul_sup_le`,
  `PaperLib.Submodule.twistedEuclideanHeight_span_one_two`: basis-independence, boundary values,
  untwisted duality, Schmidt's submodularity inequality, and a concrete non-degenerate witness on
  `Fin 2 → ℚ`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge Univ. Press, 2001,
  DOI: `10.1017/cbo9780511542879`.
* H. Davenport and W. M. Schmidt, *Approximation to real numbers by algebraic integers*,
  Acta Arith. 15 (1969), DOI: `10.4064/aa-15-4-393-416`.
* W. M. Schmidt, *On heights of algebraic subspaces and Diophantine approximations*,
  Ann. of Math. 85 (1967), DOI: `10.2307/1970352`.
* W. M. Schmidt, *Norm form equations*, Ann. of Math. 96 (1972), DOI: `10.2307/1970824`.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Math., Springer, 1980,
  DOI: `10.1007/978-3-540-38645-2`.
-/

public section

open Finset Module Polynomial Set Set.powersetCard Submodule TauCeti
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Saturated `ℤ`-bases and compatible extensions for rational subspaces -/

namespace PaperLib.Submodule

section IntLatticeBasis

variable {ι : Type*}

/-- Any two `ℤ`-bases of `V.intPoints` are related over `ℝ` by a square matrix whose determinant
has square equal to `1`. -/
theorem intPoints_basis_change {V : Submodule ℚ (ι → ℚ)} {k : ℕ}
    (b₁ b₂ : Module.Basis (Fin k) ℤ V.intPoints) :
    ∃ M : Matrix (Fin k) (Fin k) ℝ, M.det ^ 2 = 1 ∧
      (fun i j ↦ ((b₁ i : ι → ℤ) j : ℝ)) =
        fun i ↦ ∑ l, M i l • (fun j ↦ ((b₂ l : ι → ℤ) j : ℝ)) := by
  let M := (b₂.toMatrix b₁).transpose
  let N := (b₁.toMatrix b₂).transpose
  have hMN : M * N = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  obtain ⟨ε, hε⟩ :=
    isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩
  refine ⟨M.map ((↑) : ℤ → ℝ), ?_, funext fun i ↦ funext fun j ↦ ?_⟩
  · rw [← Int.cast_det, ← hε]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · have hb := congrFun (congrArg Subtype.val (b₂.sum_repr (b₁ i))) j
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, zsmul_eq_mul] at hb
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, M,
      Matrix.transpose_apply, Module.Basis.toMatrix_apply]
    exact_mod_cast hb.symm

/-- If `k` integer vectors in `V.intPoints` are `ℚ`-linearly independent, their integer expansion
matrix in any `ℤ`-basis `b` of `V.intPoints` has real determinant squared at least `1`. -/
theorem one_le_det_sq_of_intPoints_linearIndependent {V : Submodule ℚ (ι → ℚ)}
    {k : ℕ} (b : Module.Basis (Fin k) ℤ V.intPoints) {p : Fin k → ι → ℤ}
    (hli : LinearIndependent ℚ (fun i j ↦ (p i j : ℚ)))
    {M : Matrix (Fin k) (Fin k) ℤ} (hM : ∀ i, p i = ∑ l, M i l • (b l : ι → ℤ)) :
    (1 : ℝ) ≤ (M.map ((↑) : ℤ → ℝ)).det ^ 2 := by
  have hne : M.det ≠ 0 := fun h0 ↦ by
    have hMQ : (M.map ((↑) : ℤ → ℚ)).det = 0 := by rw [← Int.cast_det, h0, Int.cast_zero]
    have hliM : LinearIndependent ℚ (M.map ((↑) : ℤ → ℚ)).row := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg
      refine hli g (funext fun c ↦ ?_)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hstep : ∀ i, (p i c : ℚ) = ∑ l, (M i l : ℚ) * ((b l : ι → ℤ) c : ℚ) := fun i ↦ by
        have := congrFun (hM i) c
        simp only [Finset.sum_apply, zsmul_eq_mul] at this
        exact_mod_cast this
      simp_rw [hstep, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hgl := congrFun hg l
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.map_apply,
        smul_eq_mul, Pi.zero_apply] at hgl
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hgl, zero_mul]
    exact ((M.map ((↑) : ℤ → ℚ)).isUnit_iff_isUnit_det.mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hliM)).ne_zero hMQ
  rw [← Int.cast_det]
  have h1R : (1 : ℝ) ≤ |((M.det : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  nlinarith [sq_abs ((M.det : ℤ) : ℝ)]

section FiniteIndex

variable [Finite ι]

/-- The integral lattice `V.intLattice` in `V.realSpan` has `ℤ`-rank equal to `finrank ℚ V`. -/
theorem finrank_intLattice (V : Submodule ℚ (ι → ℚ)) :
    Module.finrank ℤ V.intLattice = Module.finrank ℚ V :=
  V.intPointsEquivIntLattice.finrank_eq.symm.trans V.finrank_intPoints

/-- For any `ℤ`-basis `b` of `V.intPoints`, the real subspace `V.realSpan` is spanned over `ℝ` by
the Euclidean embeddings of the basis vectors `b i`. -/
theorem realSpan_eq_span_intPoints {V : Submodule ℚ (ι → ℚ)} {k : ℕ}
    (b : Module.Basis (Fin k) ℤ V.intPoints) :
    V.realSpan = Submodule.span ℝ (Set.range fun i ↦
      WithLp.toLp 2 (fun j ↦ ((b i : ι → ℤ) j : ℝ))) := by
  have hle : Submodule.span ℝ (Set.range fun i ↦
      WithLp.toLp 2 (fun j ↦ ((b i : ι → ℤ) j : ℝ))) ≤ V.realSpan :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      simpa [← hi] using V.toLp_mem_realSpan (Submodule.mem_intPoints.mp (b i).2)
  have hli : LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (fun j ↦ ((b i : ι → ℤ) j : ℝ))) :=
    (V.linearIndependent_intCast_basis_intPoints b ℝ).map'
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_eq_card hli, Fintype.card_fin, V.finrank_realSpan, ← V.finrank_intPoints,
    Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Every rational subspace `V` admits a `ℤ`-basis of `V.intLattice` spanning `V.realSpan`. -/
theorem exists_basis_intLattice (V : Submodule ℚ (ι → ℚ)) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ V)) ℤ V.intLattice,
      Submodule.span ℝ (Set.range fun i ↦ ((b i : V.realSpan) : EuclideanSpace ℝ ι)) =
        V.realSpan := by
  let b₀ := Module.finBasisOfFinrankEq ℤ V.intPoints V.finrank_intPoints
  exact ⟨b₀.map V.intPointsEquivIntLattice, by simpa using (realSpan_eq_span_intPoints b₀).symm⟩

/-- Any `ℤ`-basis of `U.intPoints` extends to a `ℤ`-basis of `W.intPoints` whenever `U ≤ W`. -/
theorem exists_basis_intPoints_extend {U W : Submodule ℚ (ι → ℚ)} (hUW : U ≤ W) {p : ℕ}
    (bU : Module.Basis (Fin p) ℤ U.intPoints) :
    ∃ (q : ℕ) (bW : Module.Basis (Fin (p + q)) ℤ W.intPoints),
      ∀ i : Fin p, (bW (Fin.castAdd q i) : ι → ℤ) = (bU i : ι → ℤ) := by
  classical
  let S : Submodule ℤ W.intPoints := U.intPoints.comap W.intPoints.subtype
  have : Module.IsTorsionFree ℤ (W.intPoints ⧸ S) :=
    S.isTorsionFree_quotient_of_smul_mem fun c z hc hz ↦ U.mem_intPoints_of_smul_mem hc hz
  obtain ⟨T, hST⟩ := S.exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  let eUS : U.intPoints ≃ₗ[ℤ] S :=
    { toFun := fun x ↦
        ⟨⟨x.1, Submodule.mem_intPoints.mpr (hUW (Submodule.mem_intPoints.mp x.2))⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨Module.finrank ℤ T, (((bU.map eUS).prod (Module.finBasis ℤ T)).map
    (S.prodEquivOfIsCompl T hST)).reindex finSumFinEquiv, fun i ↦ by
      simp [finSumFinEquiv_symm_apply_castAdd, eUS, Module.Basis.prod_apply]⟩

/-- Any `ℤ`-basis of `U.intLattice` extends to a `ℤ`-basis of `W.intLattice` whenever `U ≤ W`. -/
theorem exists_basis_intLattice_extend {U W : Submodule ℚ (ι → ℚ)} (hUW : U ≤ W) {p : ℕ}
    (bU : Module.Basis (Fin p) ℤ U.intLattice) :
    ∃ (q : ℕ) (bW : Module.Basis (Fin (p + q)) ℤ W.intLattice),
      ∀ i : Fin p, ((bW (Fin.castAdd q i) : W.realSpan) : EuclideanSpace ℝ ι) =
        ((bU i : U.realSpan) : EuclideanSpace ℝ ι) := by
  obtain ⟨q, bW, hbW⟩ := exists_basis_intPoints_extend hUW (bU.map U.intPointsEquivIntLattice.symm)
  exact ⟨q, bW.map W.intPointsEquivIntLattice, fun i ↦ by ext j; simp [hbW i]⟩

/-- Given two rational subspaces `U` and `W`, a `ℤ`-basis `bI` of `(U ⊓ W).intPoints` extends
simultaneously to `ℤ`-bases `bU` of `U.intPoints` and `bW` of `W.intPoints` whose combined vectors
expand in a `ℤ`-basis `bS` of `(U ⊔ W).intPoints` via a real matrix `M` with `1 ≤ M.det ^ 2`. -/
theorem exists_compatible_intPoints_bases (U W : Submodule ℚ (ι → ℚ)) :
    ∃ (p q r : ℕ) (bI : Module.Basis (Fin p) ℤ (U ⊓ W).intPoints)
      (bU : Module.Basis (Fin (p + q)) ℤ U.intPoints)
      (bW : Module.Basis (Fin (p + r)) ℤ W.intPoints)
      (bS : Module.Basis (Fin (p + (q + r))) ℤ (U ⊔ W).intPoints)
      (M : Matrix (Fin (p + (q + r))) (Fin (p + (q + r))) ℝ), (1 : ℝ) ≤ M.det ^ 2 ∧
      (∀ i : Fin p, (bU (Fin.castAdd q i) : ι → ℤ) = (bI i : ι → ℤ)) ∧
      (∀ i : Fin p, (bW (Fin.castAdd r i) : ι → ℤ) = (bI i : ι → ℤ)) ∧
      ∀ k : Fin (p + (q + r)), Fin.append (fun i j ↦ ((bI i : ι → ℤ) j : ℝ))
          (Fin.append (fun j c ↦ ((bU (Fin.natAdd p j) : ι → ℤ) c : ℝ))
            (fun l c ↦ ((bW (Fin.natAdd p l) : ι → ℤ) c : ℝ))) k =
          ∑ m, M k m • (fun c ↦ ((bS m : ι → ℤ) c : ℝ)) := by
  classical
  cases nonempty_fintype ι
  set p := Module.finrank ℤ (U ⊓ W).intPoints
  let bI : Module.Basis (Fin p) ℤ (U ⊓ W).intPoints := Module.finBasis ℤ (U ⊓ W).intPoints
  obtain ⟨q, bU, hbU⟩ := exists_basis_intPoints_extend (inf_le_left : U ⊓ W ≤ U) bI
  obtain ⟨r, bW, hbW⟩ := exists_basis_intPoints_extend (inf_le_right : U ⊓ W ≤ W) bI
  have hSdim : Module.finrank ℤ (U ⊔ W).intPoints = p + (q + r) := by
    have hI : Module.finrank ℚ ↥(U ⊓ W) = p := (U ⊓ W).finrank_intPoints.symm
    have hU : Module.finrank ℚ ↥U = p + q := by
      rw [← U.finrank_intPoints, Module.finrank_eq_card_basis bU, Fintype.card_fin]
    have hW : Module.finrank ℚ ↥W = p + r := by
      rw [← W.finrank_intPoints, Module.finrank_eq_card_basis bW, Fintype.card_fin]
    have := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [(U ⊔ W).finrank_intPoints]
    omega
  let bS := Module.finBasisOfFinrankEq ℤ (U ⊔ W).intPoints hSdim
  let uvw : Fin (p + (q + r)) → ι → ℤ := Fin.append (fun i ↦ (bI i : ι → ℤ))
    (Fin.append (fun j ↦ (bU (Fin.natAdd p j) : ι → ℤ))
      (fun l ↦ (bW (Fin.natAdd p l) : ι → ℤ)))
  have huvw_mem : ∀ k, uvw k ∈ (U ⊔ W).intPoints := fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun jk ↦ Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) jk) k
    · simpa [uvw] using Submodule.mem_intPoints.mpr
        ((inf_le_left.trans le_sup_left : U ⊓ W ≤ U ⊔ W) (Submodule.mem_intPoints.mp (bI i).2))
    · simpa [uvw] using Submodule.mem_intPoints.mpr
        ((le_sup_left : U ≤ U ⊔ W) (Submodule.mem_intPoints.mp (bU (Fin.natAdd p j)).2))
    · simpa [uvw] using Submodule.mem_intPoints.mpr
        ((le_sup_right : W ≤ U ⊔ W) (Submodule.mem_intPoints.mp (bW (Fin.natAdd p l)).2))
  let M : Matrix (Fin (p + (q + r))) (Fin (p + (q + r))) ℤ :=
    Matrix.of fun k m ↦ bS.repr ⟨uvw k, huvw_mem k⟩ m
  have hM_eq : ∀ k, uvw k = ∑ m, M k m • (bS m : ι → ℤ) := fun k ↦ by
    simpa only [Submodule.coe_sum, SetLike.val_smul, M, Matrix.of_apply] using
      (congrArg Subtype.val (bS.sum_repr ⟨uvw k, huvw_mem k⟩)).symm
  have hspan : Submodule.span ℚ (Set.range fun k j ↦ (uvw k j : ℚ)) = U ⊔ W := by
    refine le_antisymm
      (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ Submodule.mem_intPoints.mp (huvw_mem k))
      (sup_le ?_ ?_)
    · rw [← U.span_intCast_basis_intPoints bU, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Fin.addCases
        (fun i ↦ Submodule.subset_span ⟨Fin.castAdd (q + r) i, by ext; simp [uvw, hbU i]⟩)
        (fun j ↦ Submodule.subset_span ⟨Fin.natAdd p (Fin.castAdd r j), by ext; simp [uvw]⟩) a
    · rw [← W.span_intCast_basis_intPoints bW, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Fin.addCases
        (fun i ↦ Submodule.subset_span ⟨Fin.castAdd (q + r) i, by ext; simp [uvw, hbW i]⟩)
        (fun l ↦ Submodule.subset_span ⟨Fin.natAdd p (Fin.natAdd q l), by ext; simp [uvw]⟩) a
  have hli : LinearIndependent ℚ (fun k j ↦ (uvw k j : ℚ)) :=
    (linearIndependent_of_top_le_span_of_card_eq_finrank
      (b := fun k : Fin (p + (q + r)) ↦
        (⟨fun j ↦ (uvw k j : ℚ), Submodule.mem_intPoints.mp (huvw_mem k)⟩ : ↥(U ⊔ W)))
      (by rw [top_le_iff, Submodule.span_range_subtype_eq_top_iff]; exact hspan)
      (by rw [Fintype.card_fin, ← (U ⊔ W).finrank_intPoints, hSdim])).map'
      (U ⊔ W).subtype (U ⊔ W).ker_subtype
  refine ⟨p, q, r, bI, bU, bW, bS, M.map ((↑) : ℤ → ℝ),
    one_le_det_sq_of_intPoints_linearIndependent bS hli hM_eq, hbU, hbW,
    fun k ↦ funext fun c ↦ ?_⟩
  have hk : Fin.append (fun i j ↦ ((bI i : ι → ℤ) j : ℝ))
      (Fin.append (fun j c ↦ ((bU (Fin.natAdd p j) : ι → ℤ) c : ℝ))
        (fun l c ↦ ((bW (Fin.natAdd p l) : ι → ℤ) c : ℝ))) k c = (uvw k c : ℝ) :=
    Fin.addCases (fun _ ↦ by simp [uvw])
      (fun jk ↦ Fin.addCases (fun _ ↦ by simp [uvw]) (fun _ ↦ by simp [uvw]) jk) k
  rw [hk]
  have := congrFun (hM_eq k) c
  simp only [Finset.sum_apply, zsmul_eq_mul] at this
  simpa [Matrix.map_apply] using congrArg (Int.cast (R := ℝ)) this

end FiniteIndex

end IntLatticeBasis

end PaperLib.Submodule

/-! ### 2. Veronese vector, polynomial coefficient vectors, and rational polynomial subspaces -/

namespace PaperLib.Polynomial

/-- The Veronese evaluation vector `(1, ξ, …, ξ ^ m) ∈ R ^ (m + 1)`. -/
def veroneseVec {R : Type*} [Semiring R] (m : ℕ) (ξ : R) : Fin (m + 1) → R :=
  fun r ↦ ξ ^ r.val

/-- Explicit coordinate formula for `PaperLib.Polynomial.veroneseVec`. -/
theorem veroneseVec_def {R : Type*} [Semiring R] (m : ℕ) (ξ : R) :
    veroneseVec m ξ = fun r : Fin (m + 1) ↦ ξ ^ r.val := by rfl

/-- Evaluating `PaperLib.Polynomial.veroneseVec m ξ` at `r` gives `ξ ^ r.val`. -/
@[simp, grind =]
theorem veroneseVec_apply {R : Type*} [Semiring R] (m : ℕ) (ξ : R) (r : Fin (m + 1)) :
    veroneseVec m ξ r = ξ ^ r.val := by rfl

/-- The `0`-th coordinate of `PaperLib.Polynomial.veroneseVec` equals `1`. -/
theorem veroneseVec_zero_coord {R : Type*} [Semiring R] (m : ℕ) (ξ : R) :
    veroneseVec m ξ 0 = 1 := by simp

/-- Over a nontrivial semiring, the Veronese evaluation vector is nonzero because its `0`-th
coordinate equals `1`. -/
theorem veroneseVec_ne_zero {R : Type*} [Semiring R] [Nontrivial R] (m : ℕ) (ξ : R) :
    veroneseVec m ξ ≠ 0 := fun h ↦ by
  have := congrFun h 0
  simp at this

/-- The rational coefficient vector `(a_0, …, a_m) ∈ ℚ ^ (m + 1)` of an integer polynomial. -/
def coeffVecRat (m : ℕ) (P : ℤ[X]) : Fin (m + 1) → ℚ :=
  fun r ↦ (P.coeff r.val : ℚ)

/-- Explicit coordinate formula for `PaperLib.Polynomial.coeffVecRat`. -/
theorem coeffVecRat_def (m : ℕ) (P : ℤ[X]) :
    coeffVecRat m P = fun r : Fin (m + 1) ↦ (P.coeff r.val : ℚ) := by rfl

/-- Evaluating `PaperLib.Polynomial.coeffVecRat m P` at `r` gives `(P.coeff r.val : ℚ)`. -/
@[simp, grind =]
theorem coeffVecRat_apply (m : ℕ) (P : ℤ[X]) (r : Fin (m + 1)) :
    coeffVecRat m P r = (P.coeff r.val : ℚ) := by rfl

/-- The rational coefficient vector of the zero polynomial is `0`. -/
@[simp]
theorem coeffVecRat_zero (m : ℕ) : coeffVecRat m 0 = 0 := by
  ext r
  simp

/-- Taking the rational coefficient vector commutes with polynomial addition. -/
@[simp]
theorem coeffVecRat_add (m : ℕ) (P Q : ℤ[X]) :
    coeffVecRat m (P + Q) = coeffVecRat m P + coeffVecRat m Q := by
  ext r
  simp

/-- Scalar multiplication by an integer constant scales `PaperLib.Polynomial.coeffVecRat`. -/
theorem coeffVecRat_C_mul (m : ℕ) (c : ℤ) (P : ℤ[X]) :
    coeffVecRat m (C c * P) = (c : ℚ) • coeffVecRat m P := by
  ext r
  simp

/-- The real coefficient vector `(a_0, …, a_m) ∈ ℝ ^ (m + 1)` of a real polynomial. -/
def coeffVecReal (m : ℕ) (P : ℝ[X]) : Fin (m + 1) → ℝ :=
  fun r ↦ P.coeff r.val

/-- Explicit coordinate formula for `PaperLib.Polynomial.coeffVecReal`. -/
theorem coeffVecReal_def (m : ℕ) (P : ℝ[X]) :
    coeffVecReal m P = fun r : Fin (m + 1) ↦ P.coeff r.val := by rfl

/-- Evaluating `PaperLib.Polynomial.coeffVecReal m P` at `r` gives `P.coeff r.val`. -/
@[simp, grind =]
theorem coeffVecReal_apply (m : ℕ) (P : ℝ[X]) (r : Fin (m + 1)) :
    coeffVecReal m P r = P.coeff r.val := by rfl

/-- Pairing `coeffVecReal m P` with `veroneseVec m ξ` evaluates `P` at `ξ` whenever
`P.natDegree ≤ m`. -/
theorem dotProduct_coeffVecReal_veroneseVec {m : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ m)
    (ξ : ℝ) : coeffVecReal m P ⬝ᵥ veroneseVec m ξ = P.eval ξ := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), dotProduct,
    ← Fin.sum_univ_eq_sum_range]
  simp [coeffVecReal_apply, veroneseVec_apply]

/-- Pairing the real cast of `coeffVecRat m P` with `veroneseVec m ξ` evaluates `P` at `ξ`
whenever `P.natDegree ≤ m`. -/
theorem dotProduct_ratCast_coeffVecRat_veroneseVec {m : ℕ} {P : ℤ[X]}
    (hdeg : P.natDegree ≤ m) (ξ : ℝ) :
    (fun r ↦ (coeffVecRat m P r : ℝ)) ⬝ᵥ veroneseVec m ξ = Polynomial.aeval ξ P := by
  have h := dotProduct_coeffVecReal_veroneseVec
    (P := P.map (Int.castRingHom ℝ)) (Polynomial.natDegree_map_le.trans hdeg) ξ
  rw [Polynomial.eval_map, show Int.castRingHom ℝ = algebraMap ℤ ℝ from rfl,
    ← Polynomial.aeval_def] at h
  convert h using 2
  ext r
  simp

/-- Rational subspace of `ℚ ^ (m + 1)` spanned by coefficient vectors of polynomials in `S`. -/
def polySubspaceRat (m : ℕ) (S : Set ℤ[X]) : Submodule ℚ (Fin (m + 1) → ℚ) :=
  Submodule.span ℚ (coeffVecRat m '' S)

/-- Explicit span formula for `PaperLib.Polynomial.polySubspaceRat`. -/
theorem polySubspaceRat_def (m : ℕ) (S : Set ℤ[X]) :
    polySubspaceRat m S = Submodule.span ℚ (coeffVecRat m '' S) := by rfl

/-- The rational polynomial subspace generated by the empty set is `⊥`. -/
@[simp]
theorem polySubspaceRat_empty (m : ℕ) : polySubspaceRat m ∅ = ⊥ := by
  simp [polySubspaceRat_def]

/-- The rational polynomial subspace generated by a singleton `{P}` is `ℚ ∙ coeffVecRat m P`. -/
@[simp]
theorem polySubspaceRat_singleton (m : ℕ) (P : ℤ[X]) :
    polySubspaceRat m {P} = ℚ ∙ coeffVecRat m P := by
  simp [polySubspaceRat_def]

/-- `ℝ`-linearly independent integer polynomials of degree at most `m` have `ℚ`-linearly
independent rational coefficient vectors `coeffVecRat m (P i)`. -/
theorem linearIndependent_coeffVecRat {m k : ℕ} {P : Fin k → ℤ[X]}
    (hdeg : ∀ i, (P i).natDegree ≤ m)
    (hli : LinearIndependent ℝ (fun i ↦ (P i).map (Int.castRingHom ℝ))) :
    LinearIndependent ℚ (fun i ↦ coeffVecRat m (P i)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  have hpoly : ∑ j : Fin k, (g j : ℝ) • (P j).map (Int.castRingHom ℝ) = 0 := by
    ext n
    change (Polynomial.lcoeff ℝ n) (∑ j : Fin k, _) = 0
    rw [map_sum]
    simp only [LinearMap.map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_map,
      Int.coe_castRingHom, smul_eq_mul]
    by_cases hn : n < m + 1
    · have hgn := congrFun hg ⟨n, hn⟩
      simp only [Finset.sum_apply, Pi.smul_apply, coeffVecRat_apply, smul_eq_mul,
        Pi.zero_apply] at hgn
      exact_mod_cast hgn
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) (by omega))]
        simp
  exact_mod_cast hli (fun j ↦ (g j : ℝ)) hpoly i

/-- For `k` `ℝ`-linearly independent integer polynomials `P i` of degree at most `m`, the rational
subspace `polySubspaceRat m (Set.range P)` has `ℚ`-dimension `k`. -/
theorem finrank_polySubspaceRat_range {m k : ℕ} {P : Fin k → ℤ[X]}
    (hdeg : ∀ i, (P i).natDegree ≤ m)
    (hli : LinearIndependent ℝ (fun i ↦ (P i).map (Int.castRingHom ℝ))) :
    Module.finrank ℚ (polySubspaceRat m (Set.range P)) = k := by
  rw [polySubspaceRat_def, ← Set.range_comp',
    finrank_span_eq_card (linearIndependent_coeffVecRat hdeg hli), Fintype.card_fin]

/-- Every integer point in `(polySubspaceRat m {P}).intPoints` for a primitive polynomial `P` of
degree at most `m` is an integer multiple of the coefficient vector of `P`. -/
theorem exists_smul_eq_of_mem_intPoints_polySubspaceRat_singleton {m : ℕ} {P : ℤ[X]}
    (hdeg : P.natDegree ≤ m) (hprim : P.IsPrimitive)
    {z : Fin (m + 1) → ℤ} (hz : z ∈ (polySubspaceRat m {P}).intPoints) :
    ∃ c : ℤ, z = c • fun r : Fin (m + 1) ↦ P.coeff r.val := by
  rw [polySubspaceRat_singleton, Submodule.mem_intPoints, Submodule.mem_span_singleton] at hz
  obtain ⟨q, hq⟩ := hz
  have hmul : ∀ r : Fin (m + 1), (q.den : ℤ) * z r = q.num * P.coeff r.val := fun r ↦ by
    have hr := congrFun hq r
    simp only [Pi.smul_apply, coeffVecRat_apply, smul_eq_mul] at hr
    rw [← Rat.num_div_den q, div_mul_eq_mul_div, div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)] at hr
    have : (z r : ℤ) * (q.den : ℤ) = q.num * P.coeff r.val := by exact_mod_cast hr.symm
    linarith
  have hdvdC : C (q.den : ℤ) ∣ P := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    by_cases hn : n < m + 1
    · have hcop : IsCoprime (q.den : ℤ) q.num := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
        exact q.reduced
      exact hcop.dvd_of_dvd_mul_left ⟨z ⟨n, hn⟩, (hmul ⟨n, hn⟩).symm⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]
      exact dvd_zero _
  have hden1 : q.den = 1 := Nat.dvd_one.mp <| by
    have : (q.den : ℤ) ∣ 1 := by
      rw [← hprim.content_eq_one, Polynomial.dvd_content_iff_C_dvd]
      exact hdvdC
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr this
  refine ⟨q.num, ?_⟩
  ext r
  have hr := hmul r
  rw [hden1, Nat.cast_one, one_mul] at hr
  exact hr

end PaperLib.Polynomial

/-! ### 3. Linearly twisted Euclidean subspace height and Schmidt's inequality -/

namespace PaperLib.Submodule

section TwistedHeight

private lemma sum_powersetCard_zero {α : Type*} [Fintype α] (f : powersetCard α 0 → ℝ) :
    ∑ s, f s = f ⟨∅, by simp⟩ :=
  Finset.sum_eq_single ⟨∅, by simp⟩
    (fun s _ hs ↦ absurd (Subtype.ext (Finset.card_eq_zero.mp s.prop)) hs) (by simp)

private lemma sum_plucker_sq_eq_det_gram {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}
    (x : Fin p → ι → ℝ) :
    ∑ s, plucker x s ^ 2 = (Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (x i))).det := by
  simpa only [Real.norm_eq_abs, sq_abs, RCLike.re_to_real] using
    TauCeti.sum_norm_plucker_sq_eq_re_det_gram (𝕜 := ℝ) x

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The `A`-twisted Euclidean height `H_A(V) = ‖(A x_1) ∧ ⋯ ∧ (A x_k)‖_2` of a rational subspace
`V ≤ ℚ^ι`, evaluated via the Plücker coordinates of any `ℤ`-basis of `V.intPoints`. -/
noncomputable def twistedEuclideanHeight (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (V : Submodule ℚ (ι → ℚ)) : ℝ :=
  let b := Module.finBasisOfFinrankEq ℤ V.intPoints V.finrank_intPoints
  √(∑ s, plucker (fun i ↦ A (fun j ↦ ((b i : ι → ℤ) j : ℝ))) s ^ 2)

/-- Explicit defining formula for `PaperLib.Submodule.twistedEuclideanHeight`. -/
theorem twistedEuclideanHeight_def (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (V : Submodule ℚ (ι → ℚ)) :
    twistedEuclideanHeight A V =
      let b := Module.finBasisOfFinrankEq ℤ V.intPoints V.finrank_intPoints
      √(∑ s, plucker (fun i ↦ A (fun j ↦ ((b i : ι → ℤ) j : ℝ))) s ^ 2) := by rfl

/-- `twistedEuclideanHeight A V` equals the Euclidean Plücker norm of `A ∘ b` for any `ℤ`-basis
`b` of `V.intPoints`. -/
theorem twistedEuclideanHeight_eq_sqrt_sum_plucker_sq (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    {V : Submodule ℚ (ι → ℚ)} {k : ℕ} (b : Module.Basis (Fin k) ℤ V.intPoints) :
    twistedEuclideanHeight A V =
      √(∑ s, plucker (fun i ↦ A (fun j ↦ ((b i : ι → ℤ) j : ℝ))) s ^ 2) := by
  obtain rfl : k = Module.finrank ℚ V := by
    rw [← V.finrank_intPoints, Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨M, hMdet, hrow⟩ :=
    intPoints_basis_change (Module.finBasisOfFinrankEq ℤ V.intPoints V.finrank_intPoints) b
  rw [twistedEuclideanHeight]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun s _ ↦ ?_)
  have hA : (fun i ↦ A (fun j ↦
      ((Module.finBasisOfFinrankEq ℤ V.intPoints V.finrank_intPoints i : ι → ℤ) j : ℝ))) =
      fun i ↦ ∑ l, M i l • A (fun j ↦ ((b l : ι → ℤ) j : ℝ)) := by
    ext i j
    rw [congrFun hrow i, map_sum]
    simp
  rw [hA, plucker_sum_smul, mul_pow, hMdet, one_mul]

/-- `twistedEuclideanHeight A V` equals the square root of the Gram determinant of `A ∘ b` for any
`ℤ`-basis `b` of `V.intPoints`. -/
theorem twistedEuclideanHeight_eq_sqrt_det_gram (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    {V : Submodule ℚ (ι → ℚ)} {k : ℕ} (b : Module.Basis (Fin k) ℤ V.intPoints) :
    twistedEuclideanHeight A V =
      √((Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (A (fun j ↦ ((b i : ι → ℤ) j : ℝ))))).det) := by
  rw [twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A b, sum_plucker_sq_eq_det_gram]

/-- The twisted Euclidean height of every rational subspace is strictly positive. -/
theorem twistedEuclideanHeight_pos (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (V : Submodule ℚ (ι → ℚ)) :
    0 < twistedEuclideanHeight A V := by
  let b := Module.finBasisOfFinrankEq ℤ V.intPoints V.finrank_intPoints
  rw [twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A b]
  have hli : LinearIndependent ℝ (fun i ↦ A (fun j ↦ ((b i : ι → ℤ) j : ℝ))) :=
    (V.linearIndependent_intCast_basis_intPoints b ℝ).map' A.toLinearMap A.ker
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ((plucker_ne_zero_iff _).mpr hli)
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero hs)
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)))

/-- The zero subspace has twisted Euclidean height `1`. -/
@[simp]
theorem twistedEuclideanHeight_bot (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    twistedEuclideanHeight A (⊥ : Submodule ℚ (ι → ℚ)) = 1 := by
  let b : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℚ (ι → ℚ)).intPoints :=
    Module.finBasisOfFinrankEq ℤ _ (by simp [finrank_intPoints])
  rw [twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A b, sum_powersetCard_zero]
  simp [plucker_fin_zero]

/-- The full rational space has twisted Euclidean height `|det A|`. -/
@[simp]
theorem twistedEuclideanHeight_top (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    twistedEuclideanHeight A (⊤ : Submodule ℚ (ι → ℚ)) = |LinearMap.det A.toLinearMap| := by
  classical
  let sUniv : powersetCard ι (Fintype.card ι) := ⟨Finset.univ, Finset.card_univ⟩
  let f : Fin (Fintype.card ι) ↪o ι := ofFinEmbEquiv.symm sUniv
  let σ : Fin (Fintype.card ι) ≃ ι := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩)
  let eInt : (ι → ℤ) ≃ₗ[ℤ] (⊤ : Submodule ℚ (ι → ℚ)).intPoints :=
    { toFun := fun z ↦ ⟨z, Submodule.mem_intPoints.mpr trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let b := ((Pi.basisFun ℤ ι).reindex σ.symm).map eInt
  rw [twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A b,
    Finset.sum_eq_single sUniv
      (fun s _ hs ↦ absurd (Subtype.ext (Finset.eq_univ_of_card _ s.prop)) hs) (by simp),
    Real.sqrt_sq_eq_abs]
  congr 1
  rw [plucker_apply, ← LinearMap.det_toMatrix (Pi.basisFun ℝ ι) A.toLinearMap,
    ← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self σ]
  congr 1
  ext i j
  have hbi : ∀ a, (fun r ↦ ((b a : ι → ℤ) r : ℝ)) = Pi.single (σ a) (1 : ℝ) := fun a ↦ by
    ext r
    simp [b, eInt, Pi.single_apply]
  simp [hbi, σ, f, Matrix.submatrix_apply]

/-- When `A` is the identity linear equivalence, `twistedEuclideanHeight` coincides with
`Submodule.subspaceHeight`. -/
theorem twistedEuclideanHeight_refl_eq_subspaceHeight (V : Submodule ℚ (ι → ℚ)) :
    twistedEuclideanHeight (LinearEquiv.refl ℝ (ι → ℝ)) V = V.subspaceHeight := by
  let b := Module.finBasisOfFinrankEq ℤ V.intPoints V.finrank_intPoints
  rw [twistedEuclideanHeight_eq_sqrt_sum_plucker_sq _ b,
    congrArg Submodule.subspaceHeight (V.span_intCast_basis_intPoints b).symm,
    Submodule.subspaceHeight_span_range (V.linearIndependent_intCast_basis_intPoints b ℚ),
    show plucker (fun i j ↦ ((b i : ι → ℤ) j : ℚ)) =
      ((↑) : ℤ → ℚ) ∘ plucker (fun i ↦ (b i : ι → ℤ)) from
      funext (plucker_map (Int.castRingHom ℚ) _),
    TauCeti.height2_intCast_eq_sqrt_of_gcd_eq_one
      (TauCeti.gcd_plucker_eq_one (fun _ _ hc h ↦ V.mem_intPoints_of_smul_mem hc h) b)]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun s _ ↦ ?_)
  simpa using congrArg (· ^ 2) (plucker_map (Int.castRingHom ℝ) (fun i ↦ (b i : ι → ℤ)) s)

/-- Untwisted Euclidean subspace height is invariant under passing to the Euclidean orthogonal
complement: `H(V^⊥) = H(V)`. -/
theorem euclideanHeight_euclideanDual (V : Submodule ℚ (ι → ℚ)) :
    twistedEuclideanHeight (LinearEquiv.refl ℝ (ι → ℝ)) V.euclideanDual =
      twistedEuclideanHeight (LinearEquiv.refl ℝ (ι → ℝ)) V := by
  rw [twistedEuclideanHeight_refl_eq_subspaceHeight,
    twistedEuclideanHeight_refl_eq_subspaceHeight, Submodule.subspaceHeight_euclideanDual]

/-- **Twisted Schmidt Subspace Height Inequality**: for every invertible real linear map `A` and
all rational subspaces `U, W ≤ ℚ^ι`,
`H_A(U ⊓ W) * H_A(U ⊔ W) ≤ H_A(U) * H_A(W)`. -/
theorem twistedEuclideanHeight_inf_mul_sup_le (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (U W : Submodule ℚ (ι → ℚ)) :
    twistedEuclideanHeight A (U ⊓ W) * twistedEuclideanHeight A (U ⊔ W) ≤
      twistedEuclideanHeight A U * twistedEuclideanHeight A W := by
  obtain ⟨p, q, r, bI, bU, bW, bS, M, hdet, hbU, hbW, hM_eq⟩ :=
    exists_compatible_intPoints_bases U W
  let x : Fin p → ι → ℝ := fun i ↦ A (fun j ↦ ((bI i : ι → ℤ) j : ℝ))
  let y : Fin q → ι → ℝ := fun j ↦ A (fun c ↦ ((bU (Fin.natAdd p j) : ι → ℤ) c : ℝ))
  let z : Fin r → ι → ℝ := fun l ↦ A (fun c ↦ ((bW (Fin.natAdd p l) : ι → ℤ) c : ℝ))
  let sVec : Fin (p + (q + r)) → ι → ℝ := fun k ↦ A (fun c ↦ ((bS k : ι → ℤ) c : ℝ))
  have hxy : Fin.append x y = fun i ↦ A (fun c ↦ ((bU i : ι → ℤ) c : ℝ)) :=
    funext fun i ↦ funext fun _ ↦
      Fin.addCases (fun a ↦ by simp [x, hbU a]) (fun _ ↦ by simp [y]) i
  have hxz : Fin.append x z = fun i ↦ A (fun c ↦ ((bW i : ι → ℤ) c : ℝ)) :=
    funext fun i ↦ funext fun _ ↦
      Fin.addCases (fun a ↦ by simp [x, hbW a]) (fun _ ↦ by simp [z]) i
  have hxyz : Fin.append x (Fin.append y z) = fun k ↦ ∑ m, M k m • sVec m := funext fun k ↦ by
    have h0 : Fin.append x (Fin.append y z) k = A (Fin.append (fun i j ↦ ((bI i : ι → ℤ) j : ℝ))
        (Fin.append (fun j d ↦ ((bU (Fin.natAdd p j) : ι → ℤ) d : ℝ))
          (fun l d ↦ ((bW (Fin.natAdd p l) : ι → ℤ) d : ℝ))) k) :=
      Fin.addCases (fun _ ↦ by simp [x])
        (fun jk ↦ Fin.addCases (fun _ ↦ by simp [y]) (fun _ ↦ by simp [z]) jk) k
    rw [h0, hM_eq k, map_sum]
    simp [sVec]
  have hsup_le : ∑ s, plucker sVec s ^ 2 ≤ ∑ s, plucker (Fin.append x (Fin.append y z)) s ^ 2 :=
    (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hdet).trans_eq <| by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hxyz, plucker_sum_smul, mul_pow]
  have hover := TauCeti.sum_norm_plucker_sq_overlap_le (𝕜 := ℝ) x y z
  simp only [Real.norm_eq_abs, sq_abs] at hover
  rw [twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A bI,
    twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A bS,
    twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A bU,
    twistedEuclideanHeight_eq_sqrt_sum_plucker_sq A bW, ← hxy, ← hxz,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt <|
    (mul_le_mul_of_nonneg_left hsup_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hover

/-- Non-degenerate witness on `Fin 2 → ℚ`: the rational line `ℚ · (1, 2)` has untwisted Euclidean
height `√5`. -/
theorem twistedEuclideanHeight_span_one_two :
    twistedEuclideanHeight (LinearEquiv.refl ℝ (Fin 2 → ℝ))
      (Submodule.span ℚ {![(1 : ℚ), 2]}) = √5 := by
  rw [twistedEuclideanHeight_refl_eq_subspaceHeight,
    show Submodule.span ℚ {![(1 : ℚ), 2]} = ℚ ∙ ![(1 : ℚ), 2] from rfl,
    Submodule.subspaceHeight_span_singleton (by simp),
    show ![(1 : ℚ), 2] = ((↑) : ℤ → ℚ) ∘ ![1, 2] by ext i; fin_cases i <;> simp,
    TauCeti.height2_intCast_eq_sqrt_of_gcd_eq_one (by decide)]
  norm_num [Fin.sum_univ_two]

end TwistedHeight

end PaperLib.Submodule
