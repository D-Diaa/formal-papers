/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedWeilDeligne

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# Frobenius Semisimplicity & Multiplicative Jordan–Chevalley Semisimplification (`WD^{F-ss}`)

Canonical textbook Frobenius semisimplicity criteria, separable Eichler–Shimura diagonalizability,
subquotient and functorial closure of semisimplicity, multiplicative Jordan–Chevalley semisimple
part `frobSemisimplePart` and Weil–Deligne Frobenius semisimplification `frobSemisimplify`
preserving monodromy and Euler factors, and characteristic-free unramified Weil–Deligne Satake
rigidity, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SeedFrobSemisimple.IsFrobSemisimpleMatrix`: Frobenius semisimplicity of a square
  matrix `M : Matrix N N K` via `Module.End.IsSemisimple`.
* `PaperLib.SeedFrobSemisimple.IsFrobSemisimpleWD`: Frobenius semisimplicity of a `SeedWDRep`.
* `PaperLib.SeedFrobSemisimple.frobSemisimplePart`: canonical multiplicative Jordan–Chevalley
  semisimple part `M_s : GL N K` over an algebraically closed field `K`.
* `PaperLib.SeedFrobSemisimple.frobSemisimplify`: canonical Weil–Deligne Frobenius
  semisimplification `WD^{F-ss}` replacing Frobenius by `frobSemisimplePart (WD.rep frob)` while
  preserving `WD.monodromy`.

## Main results

* **Separable annihilation & functorial/subquotient closure**:
  `isFrobSemisimpleMatrix_of_squarefree_aeval_zero`,
  `isFrobSemisimpleMatrix_of_separable_aeval_zero`,
  `isFrobSemisimpleMatrix_of_distinct_satake_aeval_zero`, `isFrobSemisimpleMatrix_diagonal`,
  `isFrobSemisimpleMatrix_conj`, `isFrobSemisimpleMatrix_iff_exists_conj_diagonal`,
  `isFrobSemisimpleMatrix_smul`, `isFrobSemisimpleMatrix_transpose`, `isFrobSemisimpleMatrix_pow`,
  `isFrobSemisimpleMatrix_inv`, `isFrobSemisimpleMatrix_fromBlocks_diag`,
  `isFrobSemisimpleMatrix_subrep_and_quotient`.
* **Multiplicative Jordan–Chevalley & unramified Weil–Deligne rigidity**:
  `frobSemisimplePart_spec`, `frobSemisimplePart_isFrobSemisimple`, `frobSemisimplePart_charpoly`,
  `frobSemisimplePart_eulerPoly`, `frobSemisimplePart_eq_self_of_isFrobSemisimple`,
  `frobSemisimplePart_commute_of_commute`, `frobSemisimplePart_unipotent_quotient`,
  `frobSemisimplePart_mul_intertwine`, `frobSemisimplify_isFrobSemisimple`,
  `frobSemisimplify_charpoly_and_eulerPoly`, `frobSemisimplify_eq_self_of_isFrobSemisimple`,
  `unramified_wd_frobSemisimplify_equiv_iff_eulerPoly_eq`,
  `unramified_wd_equiv_ofDiagSatake_iff`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions $L$*, Modular Functions of
  One Variable II, Lecture Notes in Math. **349**, Springer (1973), 501--597.
* J. Tate, *Number theoretic background*, Automorphic Forms, Representations and $L$-Functions,
  Proc. Sympos. Pure Math. **33** (1979), Part 2, 3--26.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645--1741, doi:10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. **161** (2012), 2311--2413, doi:10.1215/00127094-1723706.
-/

open scoped Matrix Polynomial BigOperators

public section

noncomputable section

namespace PaperLib.SeedFrobSemisimple

open Submodule
open scoped Matrix _root_.Polynomial DirectSum
open PaperLib.GaloisLatticeReduction
open PaperLib.SeedEulerFactors PaperLib.SeedCompatibleSystem PaperLib.SeedWeilDeligne

/-! ### Section 1: Frobenius Semisimplicity & Jordan–Chevalley `frobSemisimplify` -/

section FrobeniusSemisimplicity

variable {G K N N₁ N₂ : Type*} [Group G] [Field K]
  [Fintype N] [DecidableEq N] [Fintype N₁] [DecidableEq N₁] [Fintype N₂] [DecidableEq N₂]
  {deg : G →* Multiplicative ℤ} {q : ℕ}

/-- **Frobenius Semisimplicity of a Matrix**: `M : Matrix N N K` is semisimple if its induced linear
endomorphism `Matrix.toLin' M` is semisimple (`Module.End.IsSemisimple`). -/
@[expose]
def IsFrobSemisimpleMatrix (M : Matrix N N K) : Prop :=
  Module.End.IsSemisimple (Matrix.toLin' M)

/-- **Frobenius Semisimplicity of a `SeedWDRep`**: `WD` is Frobenius-semisimple if every element
`WD.rep g` acts semisimply. -/
@[expose]
def IsFrobSemisimpleWD (WD : SeedWDRep deg q K N) : Prop :=
  ∀ g : G, IsFrobSemisimpleMatrix (WD.rep g : Matrix N N K)

private lemma matrix_toLin'_pow (M : Matrix N N K) (k : ℕ) :
    (Matrix.toLin' M) ^ k = Matrix.toLin' (M ^ k) := by
  induction k with
  | zero => exact Matrix.toLin'_one.symm
  | succ k ih => rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Matrix.toLin'_mul]

private lemma isNilpotent_toLin' {M : Matrix N N K} (h : IsNilpotent M) :
    IsNilpotent (Matrix.toLin' M) := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, by rw [matrix_toLin'_pow, hk, map_zero]⟩

private lemma commute_toLin' {A B : Matrix N N K} (h : Commute A B) :
    Commute (Matrix.toLin' A) (Matrix.toLin' B) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    ← Matrix.toLin'_mul, h.eq]

private lemma commute_aeval_of_commute {A B : Matrix N N K} (h : Commute A B) (P : K[X]) :
    Commute (Polynomial.aeval A P) B := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    exact (Commute.smul_left (Commute.one_left B) c).mul_left (h.pow_left k)

private lemma matrix_aeval_toLin' (M : Matrix N N K) (P : K[X]) :
    Polynomial.aeval (Matrix.toLin' M) P = Matrix.toLin' (Polynomial.aeval M P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_smul,
      matrix_toLin'_pow]

/-- **Separable / Squarefree Annihilation Forces Frobenius Semisimplicity**: over any field `K`,
if a squarefree (in particular, separable) polynomial `P : K[X]` annihilates `M : Matrix N N K`,
then `IsFrobSemisimpleMatrix M`. -/
theorem isFrobSemisimpleMatrix_of_squarefree_aeval_zero {M : Matrix N N K} {P : K[X]}
    (hsq : Squarefree P) (hkill : Polynomial.aeval M P = 0) :
    IsFrobSemisimpleMatrix M := by
  have hlin : Polynomial.aeval (Matrix.toLin' M) P = 0 := by
    rw [matrix_aeval_toLin', hkill, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq hlin

/-- Separable annihilation forces Frobenius semisimplicity over any field `K`. -/
theorem isFrobSemisimpleMatrix_of_separable_aeval_zero {M : Matrix N N K} {P : K[X]}
    (hsep : P.Separable) (hkill : Polynomial.aeval M P = 0) :
    IsFrobSemisimpleMatrix M :=
  isFrobSemisimpleMatrix_of_squarefree_aeval_zero hsep.squarefree hkill


/-- Diagonal matrices are always Frobenius-semisimple over any field `K`. -/
theorem isFrobSemisimpleMatrix_diagonal (d : N → K) :
    IsFrobSemisimpleMatrix (Matrix.diagonal d) := by
  classical
  let S : Finset K := Finset.univ.image d
  let P_sep : K[X] := ∏ μ : S, (Polynomial.X - Polynomial.C μ.1)
  have hsep : P_sep.Separable :=
    Polynomial.separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  let diagHom : (N → K) →ₐ[K] Matrix N N K :=
    { toFun := Matrix.diagonal
      map_one' := Matrix.diagonal_one
      map_mul' := fun a b ↦ (Matrix.diagonal_mul_diagonal a b).symm
      map_zero' := Matrix.diagonal_zero
      map_add' := fun a b ↦ (Matrix.diagonal_add a b).symm
      commutes' := fun c ↦ by
        ext i j
        simp [Matrix.algebraMap_eq_diagonal] }
  have hkill : Polynomial.aeval (Matrix.diagonal d) P_sep = 0 := by
    change Polynomial.aeval (diagHom d) P_sep = 0
    rw [Polynomial.aeval_algHom_apply]
    have hpi : Polynomial.aeval d P_sep = 0 := by
      funext i
      have hev : (Polynomial.aeval d P_sep) i = P_sep.eval (d i) := by simp
      rw [hev]
      have hd_mem : d i ∈ S := Finset.mem_image_of_mem d (Finset.mem_univ i)
      rcases Finset.dvd_prod_of_mem (fun μ : S ↦ Polynomial.X - Polynomial.C μ.1)
        (Finset.mem_univ (⟨d i, hd_mem⟩ : S)) with ⟨Q, hQ⟩
      change (∏ μ : S, (Polynomial.X - Polynomial.C μ.1)).eval (d i) = 0
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul]
    rw [hpi, map_zero]
  exact isFrobSemisimpleMatrix_of_separable_aeval_zero hsep hkill

/-- Conjugation by `P : GL N K` preserves `IsFrobSemisimpleMatrix`. -/
theorem isFrobSemisimpleMatrix_conj (P : GL N K) (M : Matrix N N K) :
    IsFrobSemisimpleMatrix
        ((P : Matrix N N K) * M * ((P⁻¹ : GL N K) : Matrix N N K)) ↔
      IsFrobSemisimpleMatrix M := by
  let eP : (N → K) ≃ₗ[K] (N → K) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (P : Matrix N N K))
      (Matrix.toLin' ((P⁻¹ : GL N K) : Matrix N N K))
      (LinearMap.ext fun v ↦ by
        change (P : Matrix N N K) *ᵥ (((P⁻¹ : GL N K) : Matrix N N K) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec])
      (LinearMap.ext fun v ↦ by
        change ((P⁻¹ : GL N K) : Matrix N N K) *ᵥ ((P : Matrix N N K) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec])
  have hconj : eP.conj (Matrix.toLin' M) =
      Matrix.toLin' ((P : Matrix N N K) * M * ((P⁻¹ : GL N K) : Matrix N N K)) :=
    LinearMap.ext fun v ↦ by
      change (P : Matrix N N K) *ᵥ (M *ᵥ (((P⁻¹ : GL N K) : Matrix N N K) *ᵥ v)) = _
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
  change Module.End.IsSemisimple
      (Matrix.toLin' ((P : Matrix N N K) * M * ((P⁻¹ : GL N K) : Matrix N N K))) ↔
    Module.End.IsSemisimple (Matrix.toLin' M)
  rw [← hconj]
  let mkConjHom : ((N → K) ≃ₗ[K] (N → K)) → (Module.End K (N → K) →ₐ[K] Module.End K (N → K)) :=
    fun e ↦
      { toFun := e.conj
        map_one' := LinearMap.ext fun v ↦ by simp
        map_mul' := fun a b ↦ LinearMap.ext fun v ↦ by simp [mul_apply_eq_comp]
        map_zero' := by simp
        map_add' := fun a b ↦ by simp
        commutes' := fun c ↦ LinearMap.ext fun v ↦ by simp }
  exact ⟨fun h ↦ by
      have hkill :
          Polynomial.aeval (Matrix.toLin' M) (minpoly K (eP.conj (Matrix.toLin' M))) = 0 := by
        have h1 : Polynomial.aeval (mkConjHom eP.symm (eP.conj (Matrix.toLin' M)))
            (minpoly K (eP.conj (Matrix.toLin' M))) = 0 := by
          rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
        have h2 : mkConjHom eP.symm (eP.conj (Matrix.toLin' M)) = Matrix.toLin' M := by
          change eP.symm.conj (eP.conj (Matrix.toLin' M)) = Matrix.toLin' M
          simp
        rwa [h2] at h1
      exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree hkill,
    fun h ↦ by
      have hkill :
          Polynomial.aeval (eP.conj (Matrix.toLin' M)) (minpoly K (Matrix.toLin' M)) = 0 := by
        have h1 : Polynomial.aeval (mkConjHom eP (Matrix.toLin' M))
            (minpoly K (Matrix.toLin' M)) = 0 := by
          rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
        exact h1
      exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree hkill⟩

/-- **Algebraically Closed Diagonalizability Equivalence**: over an algebraically closed field `K`,
`M : Matrix N N K` is semisimple if and only if `M` is conjugate in `GL N K` to a diagonal matrix.
-/
theorem isFrobSemisimpleMatrix_iff_exists_conj_diagonal [IsAlgClosed K] (M : Matrix N N K) :
    IsFrobSemisimpleMatrix M ↔
      ∃ (P : GL N K) (d : N → K),
        (P : Matrix N N K) * M * ((P⁻¹ : GL N K) : Matrix N N K) = Matrix.diagonal d := by
  classical
  constructor
  · intro hss
    let f : Module.End K (N → K) := Matrix.toLin' M
    let S : Finset K := M.charpoly.roots.toFinset
    have hsup_S : ⨆ μ : S, f.eigenspace μ.1 = ⊤ := by
      rw [eq_top_iff, ← hss.iSup_eigenspace_eq_top]
      refine iSup_le fun μ ↦ ?_
      by_cases hμ : f.eigenspace μ = ⊥
      · rw [hμ]; exact bot_le
      · have hroot : μ ∈ M.charpoly.roots := by
          have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly (f := f) (μ := μ)).mp hμ
          rw [Matrix.charpoly_toLin'] at hr
          exact (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hr
        exact le_iSup (fun ν : S ↦ f.eigenspace ν.1) ⟨μ, Multiset.mem_toFinset.mpr hroot⟩
    have hind_S : iSupIndep fun μ : S ↦ f.eigenspace μ.1 :=
      (Module.End.eigenspaces_iSupIndep f).comp Subtype.val_injective
    let bS : ∀ μ : S, Module.Basis (Fin (Module.finrank K (f.eigenspace μ.1))) K
        (f.eigenspace μ.1) := fun μ ↦ Module.finBasis K (f.eigenspace μ.1)
    let I := Σ μ : S, Fin (Module.finrank K (f.eigenspace μ.1))
    let vFam : I → (N → K) := fun p ↦ (bS p.1 p.2).1
    have hv_lin : LinearIndependent K vFam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨μ, j⟩
      let w : S → (N → K) := fun ν ↦ ∑ k, c ⟨ν, k⟩ • (bS ν k).1
      have hw_mem : ∀ ν : S, w ν ∈ f.eigenspace ν.1 := fun ν ↦
        Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (bS ν k).2
      have hsum0 : ∑ ν : S, w ν = 0 := by
        have hsig : ∑ p : I, c p • vFam p = ∑ ν : S, ∑ k, c ⟨ν, k⟩ • vFam ⟨ν, k⟩ :=
          Fintype.sum_sigma (fun p : I ↦ c p • vFam p)
        exact hsig.symm.trans hc
      have hw_neg : w μ = -∑ ν ∈ Finset.univ.erase μ, w ν := by
        have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ μ)
        rw [hsum0] at hsplit
        exact eq_neg_of_add_eq_zero_left hsplit
      have hw_in_compl : w μ ∈ ⨆ ν ∈ ({μ}ᶜ : Set S), f.eigenspace ν.1 := by
        rw [hw_neg]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun ν hν ↦ ?_)
        have hne : ν ∈ ({μ}ᶜ : Set S) := Finset.ne_of_mem_erase hν
        exact le_biSup (fun ν : S ↦ f.eigenspace ν.1) hne (hw_mem ν)
      have hdisj : Disjoint (f.eigenspace μ.1) (⨆ ν ∈ ({μ}ᶜ : Set S), f.eigenspace ν.1) :=
        hind_S.disjoint_biSup (by simp)
      have hw0 : w μ = 0 := (Submodule.disjoint_def.mp hdisj) (w μ) (hw_mem μ) hw_in_compl
      have hw0_sub : ∑ k, c ⟨μ, k⟩ • bS μ k = 0 := Subtype.ext <| by
        simpa [w, Submodule.coe_sum, SetLike.val_smul] using hw0
      exact Fintype.linearIndependent_iff.mp (bS μ).linearIndependent (fun k ↦ c ⟨μ, k⟩) hw0_sub j
    have hv_span : ⊤ ≤ Submodule.span K (Set.range vFam) := by
      rw [← hsup_S]
      refine iSup_le fun μ x hx ↦ ?_
      have hmem : (⟨x, hx⟩ : f.eigenspace μ.1) ∈ Submodule.span K (Set.range (bS μ)) := by
        rw [(bS μ).span_eq]; trivial
      have himg : x ∈ Submodule.map (f.eigenspace μ.1).subtype
          (Submodule.span K (Set.range (bS μ))) :=
        ⟨⟨x, hx⟩, hmem, rfl⟩
      rw [Submodule.map_span] at himg
      refine Submodule.span_mono ?_ himg
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨μ, j⟩, rfl⟩
    let bTot : Module.Basis I K (N → K) := Module.Basis.mk hv_lin hv_span
    have hcard : Fintype.card I = Fintype.card N := by
      rw [← Module.finrank_eq_card_basis bTot, Module.finrank_pi]
    let eIdx : I ≃ N := Fintype.equivOfCardEq hcard
    let bN : Module.Basis N K (N → K) := bTot.reindex eIdx
    let d : N → K := fun j ↦ (eIdx.symm j).1.1
    let Qmat : Matrix N N K := (Pi.basisFun K N).toMatrix bN
    let Pmat : Matrix N N K := bN.toMatrix (Pi.basisFun K N)
    let P : GL N K :=
      ⟨Pmat, Qmat, bN.toMatrix_mul_toMatrix_flip (Pi.basisFun K N),
        (Pi.basisFun K N).toMatrix_mul_toMatrix_flip bN⟩
    have hcol : ∀ j : N, M *ᵥ bN j = d j • bN j := fun j ↦ by
      have hv_eq : bN j = (bS (eIdx.symm j).1 (eIdx.symm j).2).1 := by
        rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
      have hmem : bN j ∈ f.eigenspace (d j) := by
        rw [hv_eq]; exact (bS (eIdx.symm j).1 (eIdx.symm j).2).2
      exact Module.End.mem_eigenspace_iff.mp hmem
    have hMQ : M * Qmat = Qmat * Matrix.diagonal d := by
      refine Matrix.ext fun i j ↦ ?_
      have hL : (M * Qmat) i j = (M *ᵥ bN j) i := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [Qmat]
        rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      have hR : (Qmat * Matrix.diagonal d) i j = (d j • bN j) i := by
        rw [Matrix.mul_diagonal]
        dsimp only [Qmat]
        rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hL, hR, hcol j]
    refine ⟨P, d, ?_⟩
    change Pmat * M * Qmat = Matrix.diagonal d
    rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc]
    have hPQ : Pmat * Qmat = 1 := bN.toMatrix_mul_toMatrix_flip (Pi.basisFun K N)
    rw [hPQ, Matrix.one_mul]
  · rintro ⟨P, d, hconj⟩
    rw [← isFrobSemisimpleMatrix_conj P M, hconj]
    exact isFrobSemisimpleMatrix_diagonal d

/-- Scalar multiplication preserves `IsFrobSemisimpleMatrix`. -/
theorem isFrobSemisimpleMatrix_smul (c : K) {M : Matrix N N K} (h : IsFrobSemisimpleMatrix M) :
    IsFrobSemisimpleMatrix (c • M) := by
  change Module.End.IsSemisimple (Matrix.toLin' (c • M))
  rw [map_smul]
  exact Module.End.IsSemisimple_smul c h

/-- Matrix transpose (`dualRep`) preserves `IsFrobSemisimpleMatrix`. -/
theorem isFrobSemisimpleMatrix_transpose {M : Matrix N N K} (h : IsFrobSemisimpleMatrix M) :
    IsFrobSemisimpleMatrix Mᵀ := by
  have hmin : Squarefree (minpoly K (Matrix.toLin' M)) := h.minpoly_squarefree
  have hkill : Polynomial.aeval M (minpoly K (Matrix.toLin' M)) = 0 := by
    apply Matrix.toLin'.injective
    rw [← matrix_aeval_toLin', minpoly.aeval, map_zero]
  have haevalT : ∀ P : K[X], Polynomial.aeval Mᵀ P = (Polynomial.aeval M P)ᵀ := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.transpose_add, hp, hq]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, Matrix.transpose_smul,
        Matrix.transpose_pow]
  have hkillT : Polynomial.aeval Mᵀ (minpoly K (Matrix.toLin' M)) = 0 := by
    rw [haevalT, hkill, Matrix.transpose_zero]
  exact isFrobSemisimpleMatrix_of_squarefree_aeval_zero hmin hkillT

/-- Matrix powers preserve `IsFrobSemisimpleMatrix` (for finite base change). -/
theorem isFrobSemisimpleMatrix_pow [IsAlgClosed K] {M : Matrix N N K}
    (h : IsFrobSemisimpleMatrix M) (f : ℕ) :
    IsFrobSemisimpleMatrix (M ^ f) := by
  obtain ⟨P, d, hconj⟩ := (isFrobSemisimpleMatrix_iff_exists_conj_diagonal M).mp h
  rw [isFrobSemisimpleMatrix_iff_exists_conj_diagonal]
  refine ⟨P, fun i ↦ d i ^ f, ?_⟩
  have hpow : ∀ k : ℕ, (P : Matrix N N K) * M ^ k * ((P⁻¹ : GL N K) : Matrix N N K) =
      Matrix.diagonal (fun i ↦ d i ^ k) := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        ← Matrix.diagonal_one]
      simp only [pow_zero]
    | succ k ih =>
      calc (P : Matrix N N K) * M ^ (k + 1) * ((P⁻¹ : GL N K) : Matrix N N K)
          = ((P : Matrix N N K) * M ^ k * ((P⁻¹ : GL N K) : Matrix N N K)) *
              ((P : Matrix N N K) * M * ((P⁻¹ : GL N K) : Matrix N N K)) := by
              rw [pow_succ]
              simp only [Matrix.mul_assoc]
              congr 2
              rw [← Matrix.mul_assoc ((P⁻¹ : GL N K) : Matrix N N K), ← Units.val_mul,
                inv_mul_cancel, Units.val_one, Matrix.one_mul]
        _ = Matrix.diagonal (fun i ↦ d i ^ k) * Matrix.diagonal d := by rw [ih, hconj]
        _ = Matrix.diagonal (fun i ↦ d i ^ (k + 1)) := by
              rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [pow_succ]
  exact hpow f

/-- Matrix inverses preserve `IsFrobSemisimpleMatrix`. -/
theorem isFrobSemisimpleMatrix_inv [IsAlgClosed K] {M : GL N K}
    (h : IsFrobSemisimpleMatrix (M : Matrix N N K)) :
    IsFrobSemisimpleMatrix ((M⁻¹ : GL N K) : Matrix N N K) := by
  obtain ⟨P, d, hconj⟩ := (isFrobSemisimpleMatrix_iff_exists_conj_diagonal _).mp h
  rw [isFrobSemisimpleMatrix_iff_exists_conj_diagonal]
  have hd_ne : ∀ i : N, d i ≠ 0 := fun i h0 ↦ by
    have hdet_ne : (Matrix.diagonal d).det ≠ 0 := by
      rw [← hconj, Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
        ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero)
        ((Matrix.isUnit_iff_isUnit_det _).mp P⁻¹.isUnit).ne_zero
    rw [Matrix.det_diagonal] at hdet_ne
    exact hdet_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  refine ⟨P, fun i ↦ (d i)⁻¹, ?_⟩
  have hprod : ((P : Matrix N N K) * (M : Matrix N N K) * ((P⁻¹ : GL N K) : Matrix N N K)) *
      ((P : Matrix N N K) * ((M⁻¹ : GL N K) : Matrix N N K) * ((P⁻¹ : GL N K) : Matrix N N K)) =
      1 := by
    have hu : (P * M * P⁻¹) * (P * M⁻¹ * P⁻¹) = (1 : GL N K) := by group
    have hval := congrArg Units.val hu
    simpa only [Units.val_mul, Units.val_one] using hval
  rw [hconj] at hprod
  have hlinv := congrArg (Matrix.diagonal (fun i ↦ (d i)⁻¹) * ·) hprod
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.mul_one] at hlinv
  have hid : Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; ext i; exact inv_mul_cancel₀ (hd_ne i)
  rwa [hid, Matrix.one_mul] at hlinv

/-- Block-diagonal direct sum preserves `IsFrobSemisimpleMatrix`. -/
theorem isFrobSemisimpleMatrix_fromBlocks_diag [IsAlgClosed K]
    {A : Matrix N₁ N₁ K} {D : Matrix N₂ N₂ K}
    (hA : IsFrobSemisimpleMatrix A) (hD : IsFrobSemisimpleMatrix D) :
    IsFrobSemisimpleMatrix (Matrix.fromBlocks A 0 0 D) := by
  obtain ⟨P₁, d₁, h₁⟩ := (isFrobSemisimpleMatrix_iff_exists_conj_diagonal A).mp hA
  obtain ⟨P₂, d₂, h₂⟩ := (isFrobSemisimpleMatrix_iff_exists_conj_diagonal D).mp hD
  let P : GL (N₁ ⊕ N₂) K :=
    ⟨Matrix.fromBlocks P₁.val 0 0 P₂.val, Matrix.fromBlocks P₁⁻¹.val 0 0 P₂⁻¹.val,
      by
        rw [Matrix.fromBlocks_multiply]
        simp [← Matrix.fromBlocks_one],
      by
        rw [Matrix.fromBlocks_multiply]
        simp [← Matrix.fromBlocks_one]⟩
  rw [isFrobSemisimpleMatrix_iff_exists_conj_diagonal]
  refine ⟨P, Sum.elim d₁ d₂, ?_⟩
  change Matrix.fromBlocks P₁.val 0 0 P₂.val * Matrix.fromBlocks A 0 0 D *
      Matrix.fromBlocks P₁⁻¹.val 0 0 P₂⁻¹.val = Matrix.diagonal (Sum.elim d₁ d₂)
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h₁, h₂]
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]

/-- **Subquotient Descent of Frobenius Semisimplicity**: if `M : Matrix N N K` is
Frobenius-semisimple and `W ≤ (N → K)` is `M`-invariant, then the induced endomorphisms on both
the subrepresentation `W` and the quotient `(N → K) ⧸ W` are semisimple (`Module.End.IsSemisimple`),
and every matrix realization on a basis of `W` or `(N → K) ⧸ W` satisfies
`IsFrobSemisimpleMatrix`. -/
theorem isFrobSemisimpleMatrix_subrep_and_quotient {M : Matrix N N K}
    (h : IsFrobSemisimpleMatrix M) (W : Submodule K (N → K))
    (hW : ∀ v ∈ W, M *ᵥ v ∈ W) :
    Module.End.IsSemisimple ((Matrix.toLin' M).restrict hW) ∧
      Module.End.IsSemisimple (Submodule.mapQ W W (Matrix.toLin' M) (fun v hv ↦ hW v hv)) := by
  have hmin : Squarefree (minpoly K (Matrix.toLin' M)) := h.minpoly_squarefree
  have hkill_sub : Polynomial.aeval ((Matrix.toLin' M).restrict hW)
      (minpoly K (Matrix.toLin' M)) = 0 := by
    have hcomm : ∀ (P : K[X]) (w : W),
        (Polynomial.aeval ((Matrix.toLin' M).restrict hW) P w).1 =
          Polynomial.aeval (Matrix.toLin' M) P w.1 := fun P ↦ by
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        intro w
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, AddSubmonoid.coe_add,
          hp, hq]
      | monomial k c =>
        intro w
        have hpow : ∀ n : ℕ, (((Matrix.toLin' M).restrict hW ^ n) w).1 =
            ((Matrix.toLin' M) ^ n) w.1 := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
            change (Matrix.toLin' M) (((Matrix.toLin' M).restrict hW ^ n) w).1 = _
            rw [ih]
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
          LinearMap.smul_apply, LinearMap.smul_apply, SetLike.val_smul, hpow]
    refine LinearMap.ext fun w ↦ Subtype.ext ?_
    rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, hcomm, minpoly.aeval, LinearMap.zero_apply]
  have hkill_quot : Polynomial.aeval (Submodule.mapQ W W (Matrix.toLin' M) (fun v hv ↦ hW v hv))
      (minpoly K (Matrix.toLin' M)) = 0 := by
    let qop : Module.End K ((N → K) ⧸ W) :=
      Submodule.mapQ W W (Matrix.toLin' M) (fun x hx ↦ hW x hx)
    have hcomm : ∀ (P : K[X]) (v : N → K),
        Polynomial.aeval qop P (W.mkQ v) =
          W.mkQ (Polynomial.aeval (Matrix.toLin' M) P v) := fun P ↦ by
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        intro v
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
      | monomial k c =>
        intro v
        have hpow : ∀ n : ℕ, (qop ^ n) (W.mkQ v) = W.mkQ (((Matrix.toLin' M) ^ n) v) := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
            rfl
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
          LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow]
    refine Submodule.linearMap_qext W (LinearMap.ext fun v ↦ ?_)
    change (Polynomial.aeval qop (minpoly K (Matrix.toLin' M))) (W.mkQ v) = 0
    rw [hcomm, minpoly.aeval, LinearMap.zero_apply, map_zero]
  exact ⟨Module.End.isSemisimple_of_squarefree_aeval_eq_zero hmin hkill_sub,
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hmin hkill_quot⟩

/-! #### Multiplicative Jordan–Chevalley Frobenius Semisimplification (`WD^{F-ss}`) -/

private lemma jordan_chevalley_exists [IsAlgClosed K] (M : Matrix N N K) :
    ∃ (Ms Mn : Matrix N N K),
      Ms ∈ Algebra.adjoin K ({M} : Set (Matrix N N K)) ∧
      Mn ∈ Algebra.adjoin K ({M} : Set (Matrix N N K)) ∧
      IsFrobSemisimpleMatrix Ms ∧
      IsNilpotent Mn ∧
      M = Mn + Ms := by
  have : PerfectField K := inferInstance
  obtain ⟨n, hn_mem, s, hs_mem, hn_nil, hs_ss, hsum⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := Matrix.toLin' M)
  let Ms : Matrix N N K := LinearMap.toMatrix' s
  let Mn : Matrix N N K := LinearMap.toMatrix' n
  have hmem_adjoin : ∀ f : Module.End K (N → K),
      f ∈ Algebra.adjoin K ({Matrix.toLin' M} : Set (Module.End K (N → K))) →
      LinearMap.toMatrix' f ∈ Algebra.adjoin K ({M} : Set (Matrix N N K)) := fun f hf ↦ by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hf ⊢
    rcases hf with ⟨P, rfl⟩
    refine ⟨P, ?_⟩
    change Polynomial.aeval M P = LinearMap.toMatrix' (Polynomial.aeval (Matrix.toLin' M) P)
    rw [matrix_aeval_toLin', LinearMap.toMatrix'_toLin']
  refine ⟨Ms, Mn, hmem_adjoin s hs_mem, hmem_adjoin n hn_mem, ?_, ?_, ?_⟩
  · change Module.End.IsSemisimple (Matrix.toLin' (LinearMap.toMatrix' s))
    rwa [Matrix.toLin'_toMatrix']
  · rcases hn_nil with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Matrix.toLin'.injective
    have hpow : ∀ m : ℕ, Matrix.toLin' (Mn ^ m) = n ^ m := fun m ↦ by
      induction m with
      | zero => exact Matrix.toLin'_one
      | succ m ih =>
        rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Matrix.toLin'_mul, ih,
          Matrix.toLin'_toMatrix']
    rw [hpow, hk, map_zero]
  · apply Matrix.toLin'.injective
    rw [map_add, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', hsum]

private lemma jordan_chevalley_semisimple_maxGenEigenspace [IsAlgClosed K]
    {M Ms Mn : Matrix N N K} (hMs_mem : Ms ∈ Algebra.adjoin K ({M} : Set (Matrix N N K)))
    (hMs_ss : IsFrobSemisimpleMatrix Ms) (hMn_nil : IsNilpotent Mn) (hsum : M = Mn + Ms)
    (μ : K) :
    Module.End.maxGenEigenspace (Matrix.toLin' Ms) μ =
      Module.End.maxGenEigenspace (Matrix.toLin' M) μ := by
  classical
  have hcomm : Commute (Matrix.toLin' M) (Matrix.toLin' Ms) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hMs_mem
    rcases hMs_mem with ⟨P, rfl⟩
    exact commute_toLin' (commute_aeval_of_commute (Commute.refl M) P).symm
  have hsub_nil : IsNilpotent (Matrix.toLin' M - Matrix.toLin' Ms) := by
    have hsub : Matrix.toLin' M - Matrix.toLin' Ms = Matrix.toLin' Mn := by
      rw [hsum, map_add, add_sub_cancel_right]
    rw [hsub]
    exact isNilpotent_toLin' hMn_nil
  have hle : ∀ ν : K,
      Module.End.maxGenEigenspace (Matrix.toLin' M) ν ≤
        Module.End.maxGenEigenspace (Matrix.toLin' Ms) ν :=
    fun ν v hv ↦ by
      have heq := Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hv hcomm
        hMs_ss.isFinitelySemisimple hsub_nil
      exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr heq)
  refine le_antisymm ?_ (hle μ)
  intro v hv
  have hint := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
    (fun ν : K ↦ Module.End.maxGenEigenspace (Matrix.toLin' M) ν)).mpr
    ⟨Module.End.independent_maxGenEigenspace (Matrix.toLin' M),
      Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' M)⟩
  obtain ⟨c, hc⟩ := hint.2 v
  have hv_eq : v = ∑ ν ∈ c.support, (c ν : N → K) := by
    rw [← hc]
    change DirectSum.coeAddMonoidHom _ c = _
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
  have hzero_ne : ∀ ν ∈ c.support, ν ≠ μ → (c ν : N → K) = 0 := fun ν hν hne ↦ by
    have hsplit : (c ν : N → K) = v - ∑ η ∈ c.support.erase ν, (c η : N → K) := by
      have hs := Finset.add_sum_erase c.support (fun η ↦ (c η : N → K)) hν
      rw [← hv_eq] at hs
      exact eq_sub_of_add_eq hs
    have hmem_compl : (c ν : N → K) ∈
        ⨆ η ∈ ({ν}ᶜ : Set K), Module.End.maxGenEigenspace (Matrix.toLin' Ms) η := by
      rw [hsplit]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun η hη ↦ ?_)
      · exact le_biSup (fun η : K ↦ Module.End.maxGenEigenspace (Matrix.toLin' Ms) η)
          (show μ ∈ ({ν}ᶜ : Set K) from hne.symm) hv
      · exact le_biSup (fun η : K ↦ Module.End.maxGenEigenspace (Matrix.toLin' Ms) η)
          (show η ∈ ({ν}ᶜ : Set K) from Finset.ne_of_mem_erase hη) (hle η (c η).2)
    have hdisj : Disjoint (Module.End.maxGenEigenspace (Matrix.toLin' Ms) ν)
        (⨆ η ∈ ({ν}ᶜ : Set K), Module.End.maxGenEigenspace (Matrix.toLin' Ms) η) :=
      (Module.End.independent_maxGenEigenspace (Matrix.toLin' Ms)).disjoint_biSup (by simp)
    exact (Submodule.disjoint_def.mp hdisj) (c ν : N → K) (hle ν (c ν).2) hmem_compl
  have hv_single : v = (c μ : N → K) := by
    rw [hv_eq]
    by_cases hμ_supp : μ ∈ c.support
    · rw [Finset.sum_eq_single μ (fun ν hν hne ↦ hzero_ne ν hν hne) (fun h ↦ absurd hμ_supp h)]
    · have h0 : c μ = 0 := DFinsupp.notMem_support_iff.mp hμ_supp
      rw [h0, ZeroMemClass.coe_zero]
      exact Finset.sum_eq_zero fun ν hν ↦ hzero_ne ν hν (fun heq ↦ hμ_supp (heq ▸ hν))
  rw [hv_single]; exact (c μ).2

private lemma jordan_chevalley_charpoly [IsAlgClosed K]
    {M Ms Mn : Matrix N N K} (hMs_mem : Ms ∈ Algebra.adjoin K ({M} : Set (Matrix N N K)))
    (hMs_ss : IsFrobSemisimpleMatrix Ms) (hMn_nil : IsNilpotent Mn) (hsum : M = Mn + Ms) :
    Ms.charpoly = M.charpoly := by
  classical
  have hmult : ∀ μ : K, Ms.charpoly.rootMultiplicity μ = M.charpoly.rootMultiplicity μ := fun μ ↦ by
    rw [← Matrix.charpoly_toLin' Ms, ← Matrix.charpoly_toLin' M,
      ← LinearMap.finrank_maxGenEigenspace_eq, ← LinearMap.finrank_maxGenEigenspace_eq,
      jordan_chevalley_semisimple_maxGenEigenspace hMs_mem hMs_ss hMn_nil hsum μ]
  have hroots : Ms.charpoly.roots = M.charpoly.roots :=
    Multiset.ext.mpr fun μ ↦ by
      rw [Polynomial.count_roots, Polynomial.count_roots, hmult μ]
  have h1 := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Ms.charpoly))).symm
  have h2 := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := M.charpoly))).symm
  rw [(Matrix.charpoly_monic Ms).leadingCoeff, map_one, one_mul] at h1
  rw [(Matrix.charpoly_monic M).leadingCoeff, map_one, one_mul] at h2
  rw [h1, h2, hroots]

/-- **Canonical Multiplicative Jordan–Chevalley Semisimple Part `M_s : GL N K`**: for any
invertible matrix `M : GL N K` over an algebraically closed field `K`, the unique semisimple
component `M_s ∈ GL N K` of `M = M_s * M_u = M_n + M_s`. -/
def frobSemisimplePart [IsAlgClosed K] (M : GL N K) : GL N K :=
  let h := jordan_chevalley_exists (M : Matrix N N K)
  let Ms := h.choose
  have hspec := h.choose_spec.choose_spec
  have hcp : Ms.charpoly = (M : Matrix N N K).charpoly :=
    jordan_chevalley_charpoly hspec.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
  have hdet : IsUnit Ms.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hcp, ← Matrix.det_eq_sign_charpoly_coeff]
    exact (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
  Matrix.nonsingInvUnit Ms hdet

/-- Characterization of `frobSemisimplePart M` by uniqueness of Jordan–Chevalley decomposition. -/
theorem frobSemisimplePart_spec [IsAlgClosed K] (M : GL N K) :
    (frobSemisimplePart M : Matrix N N K) ∈
        Algebra.adjoin K ({(M : Matrix N N K)} : Set (Matrix N N K)) ∧
      IsFrobSemisimpleMatrix (frobSemisimplePart M : Matrix N N K) ∧
      IsNilpotent ((M : Matrix N N K) - (frobSemisimplePart M : Matrix N N K)) ∧
      (frobSemisimplePart M : Matrix N N K).charpoly = (M : Matrix N N K).charpoly := by
  dsimp only [frobSemisimplePart]
  set h := jordan_chevalley_exists (M : Matrix N N K)
  have hspec := h.choose_spec.choose_spec
  have hsub : (M : Matrix N N K) - h.choose = h.choose_spec.choose :=
    sub_eq_of_eq_add hspec.2.2.2.2
  exact ⟨hspec.1, hspec.2.2.1, hsub ▸ hspec.2.2.2.1,
    jordan_chevalley_charpoly hspec.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2⟩

/-- `frobSemisimplePart M` is Frobenius-semisimple. -/
theorem frobSemisimplePart_isFrobSemisimple [IsAlgClosed K] (M : GL N K) :
    IsFrobSemisimpleMatrix (frobSemisimplePart M : Matrix N N K) :=
  (frobSemisimplePart_spec M).2.1

/-- `frobSemisimplePart M` has the same characteristic polynomial as `M`. -/
theorem frobSemisimplePart_charpoly [IsAlgClosed K] (M : GL N K) :
    (frobSemisimplePart M : Matrix N N K).charpoly = (M : Matrix N N K).charpoly :=
  (frobSemisimplePart_spec M).2.2.2

/-- `frobSemisimplePart M` has the same local Euler polynomial as `M`. -/
theorem frobSemisimplePart_eulerPoly [IsAlgClosed K] (M : GL N K) :
    eulerPoly (frobSemisimplePart M : Matrix N N K) = eulerPoly (M : Matrix N N K) := by
  rw [eulerPoly_eq_reflect_charpoly, eulerPoly_eq_reflect_charpoly, frobSemisimplePart_charpoly]

/-- `frobSemisimplePart` fixes every matrix that is already Frobenius-semisimple. -/
theorem frobSemisimplePart_eq_self_of_isFrobSemisimple [IsAlgClosed K] {M : GL N K}
    (hss : IsFrobSemisimpleMatrix (M : Matrix N N K)) :
    frobSemisimplePart M = M := by
  have : PerfectField K := inferInstance
  obtain ⟨hmem, hMs_ss, hnil, -⟩ := frobSemisimplePart_spec M
  have hcomm_M : Commute (M : Matrix N N K) (frobSemisimplePart M : Matrix N N K) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    rcases hmem with ⟨P, hP⟩
    rw [← hP]
    exact (commute_aeval_of_commute (Commute.refl _) P).symm
  have hcomm_sub : Commute
      (Matrix.toLin' ((M : Matrix N N K) - (frobSemisimplePart M : Matrix N N K)))
      (Matrix.toLin' (frobSemisimplePart M : Matrix N N K)) := by
    rw [map_sub]
    exact (commute_toLin' hcomm_M).sub_left (Commute.refl _)
  have hnil_lin : IsNilpotent
      (Matrix.toLin' ((M : Matrix N N K) - (frobSemisimplePart M : Matrix N N K))) :=
    isNilpotent_toLin' hnil
  have huniq := Module.End.isNilpotent_isSemisimple_unique hnil_lin hMs_ss IsNilpotent.zero hss
    hcomm_sub (Commute.zero_left _) (by rw [← map_add, sub_add_cancel, zero_add])
  exact Units.ext (Matrix.toLin'.injective huniq.2)

/-- `frobSemisimplePart M` commutes with every matrix commuting with `M`. -/
theorem frobSemisimplePart_commute_of_commute [IsAlgClosed K] {M : GL N K} {A : Matrix N N K}
    (hcomm : Commute (M : Matrix N N K) A) :
    Commute (frobSemisimplePart M : Matrix N N K) A := by
  obtain ⟨hmem, -, -, -⟩ := frobSemisimplePart_spec M
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  rcases hmem with ⟨P, hP⟩
  rw [← hP]
  exact commute_aeval_of_commute hcomm P

/-- **Multiplicative Jordan–Chevalley Factorization**: `M = M_s * M_u` where `M_s` and `M_u`
commute and `M_u - 1` is nilpotent (`M_u` is unipotent). -/
theorem frobSemisimplePart_unipotent_quotient [IsAlgClosed K] (M : GL N K) :
    let Ms := frobSemisimplePart M
    let Mu := Ms⁻¹ * M
    Ms * Mu = M ∧ Commute Ms Mu ∧ IsNilpotent ((Mu : Matrix N N K) - 1) := by
  intro Ms Mu
  obtain ⟨-, -, hnil, -⟩ := frobSemisimplePart_spec M
  have hcomm_M : Commute (Ms : Matrix N N K) (M : Matrix N N K) :=
    frobSemisimplePart_commute_of_commute (Commute.refl _)
  have hcomm_Ms_Mu : Commute Ms Mu := by
    refine Units.ext ?_
    simp only [Mu, Units.val_mul]
    calc (Ms : Matrix N N K) * (((Ms⁻¹ : GL N K) : Matrix N N K) * (M : Matrix N N K))
        = (M : Matrix N N K) := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      _ = ((Ms⁻¹ : GL N K) : Matrix N N K) * ((Ms : Matrix N N K) * (M : Matrix N N K)) := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = ((Ms⁻¹ : GL N K) : Matrix N N K) * (M : Matrix N N K) * (Ms : Matrix N N K) := by
            rw [hcomm_M.eq, Matrix.mul_assoc]
  have hsub_eq : (Mu : Matrix N N K) - 1 =
      ((Ms⁻¹ : GL N K) : Matrix N N K) * ((M : Matrix N N K) - (Ms : Matrix N N K)) := by
    change ((Ms⁻¹ : GL N K) : Matrix N N K) * (M : Matrix N N K) - 1 = _
    rw [Matrix.mul_sub, ← Units.val_mul Ms⁻¹ Ms, inv_mul_cancel, Units.val_one]
  have hcomm_inv : Commute ((Ms⁻¹ : GL N K) : Matrix N N K)
      ((M : Matrix N N K) - (Ms : Matrix N N K)) := by
    have hinv_M : Commute ((Ms⁻¹ : GL N K) : Matrix N N K) (M : Matrix N N K) := by
      have h1 := congrArg (fun X ↦ ((Ms⁻¹ : GL N K) : Matrix N N K) * X *
        ((Ms⁻¹ : GL N K) : Matrix N N K)) hcomm_M.eq
      simp only [Matrix.mul_assoc] at h1
      have hL : ((Ms⁻¹ : GL N K) : Matrix N N K) * ((Ms : Matrix N N K) * ((M : Matrix N N K) *
          ((Ms⁻¹ : GL N K) : Matrix N N K))) =
          (M : Matrix N N K) * ((Ms⁻¹ : GL N K) : Matrix N N K) := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      have hR : ((Ms⁻¹ : GL N K) : Matrix N N K) * ((M : Matrix N N K) * ((Ms : Matrix N N K) *
          ((Ms⁻¹ : GL N K) : Matrix N N K))) =
          ((Ms⁻¹ : GL N K) : Matrix N N K) * (M : Matrix N N K) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      rw [hL, hR] at h1; exact h1.symm
    exact hinv_M.sub_right (by
      rw [Commute, SemiconjBy, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel])
  refine ⟨by simp [Mu], hcomm_Ms_Mu, ?_⟩
  rw [hsub_eq]
  rcases hnil with ⟨k, hk⟩
  exact ⟨k, by rw [hcomm_inv.mul_pow, hk, mul_zero]⟩

/-- **Weil–Deligne Monodromy Intertwining of the Jordan–Chevalley Semisimple Part**: if
`M * Nop = c • (Nop * M)`, then `(frobSemisimplePart M) * Nop = c • (Nop * frobSemisimplePart M)`.
-/
theorem frobSemisimplePart_mul_intertwine [IsAlgClosed K] (M : GL N K) {Nop : Matrix N N K}
    {c : K} (hinter : (M : Matrix N N K) * Nop = c • (Nop * (M : Matrix N N K))) :
    (frobSemisimplePart M : Matrix N N K) * Nop =
      c • (Nop * (frobSemisimplePart M : Matrix N N K)) := by
  obtain ⟨_, hMs_ss, hnil, -⟩ := frobSemisimplePart_spec M
  have hcomm : Commute (Matrix.toLin' (M : Matrix N N K))
      (Matrix.toLin' (frobSemisimplePart M : Matrix N N K)) :=
    commute_toLin' (frobSemisimplePart_commute_of_commute (M := M) (Commute.refl _)).symm
  have hsub_nil : IsNilpotent (Matrix.toLin' (M : Matrix N N K) -
      Matrix.toLin' (frobSemisimplePart M : Matrix N N K)) := by
    rw [← map_sub]; exact isNilpotent_toLin' hnil
  have hshift : ∀ (μ : K) (v : N → K),
      v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (M : Matrix N N K)) μ →
      Nop *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (M : Matrix N N K)) (c * μ) :=
    fun μ v hv ↦ by
      let f : Module.End K (N → K) := Matrix.toLin' (M : Matrix N N K)
      let L : Module.End K (N → K) := Matrix.toLin' Nop
      have hfl : f ∘ₗ L = c • (L ∘ₗ f) := LinearMap.ext fun x ↦ by
        change (M : Matrix N N K) *ᵥ (Nop *ᵥ x) = c • (Nop *ᵥ ((M : Matrix N N K) *ᵥ x))
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinter, Matrix.smul_mulVec]
      have hpow_shift : ∀ k : ℕ,
          ((f - algebraMap K (Module.End K (N → K)) (c * μ)) ^ k) ∘ₗ L =
            (c ^ k) • (L ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ) ^ k) := fun k ↦ by
        induction k with
        | zero => exact LinearMap.ext fun x ↦ by simp
        | succ k ih =>
          have h1 : (f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ L =
              c • (L ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ)) := LinearMap.ext fun x ↦ by
            have hfx := LinearMap.congr_fun hfl x
            simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
              Module.algebraMap_end_apply, map_sub, map_smul] at hfx ⊢
            rw [hfx, smul_sub, smul_smul]
          calc ((f - algebraMap K (Module.End K (N → K)) (c * μ)) ^ (k + 1)) ∘ₗ L
              = (f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ
                  (((f - algebraMap K (Module.End K (N → K)) (c * μ)) ^ k) ∘ₗ L) := by
                  rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
            _ = (f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ
                  ((c ^ k) • (L ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ) ^ k)) := by rw [ih]
            _ = (c ^ k) • (((f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ L) ∘ₗ
                  (f - algebraMap K (Module.End K (N → K)) μ) ^ k) := by
                  rw [LinearMap.comp_smul, LinearMap.comp_assoc]
            _ = (c ^ k) • ((c • (L ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ))) ∘ₗ
                  (f - algebraMap K (Module.End K (N → K)) μ) ^ k) := by rw [h1]
            _ = (c ^ (k + 1)) • (L ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ) ^ (k + 1)) := by
                  rw [LinearMap.smul_comp, smul_smul, pow_succ, pow_succ', Module.End.mul_eq_comp,
                    LinearMap.comp_assoc]
      rw [Module.End.mem_maxGenEigenspace] at hv ⊢
      obtain ⟨k, hk⟩ := hv
      refine ⟨k, ?_⟩
      have hkx := LinearMap.congr_fun (hpow_shift k) v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one] at hkx
      change ((f - (c * μ) • 1) ^ k) (L v) = 0
      rw [hkx, hk, map_zero, smul_zero]
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
  have hv_sup : v ∈ ⨆ μ : K, Module.End.maxGenEigenspace (Matrix.toLin' (M : Matrix N N K)) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  have hle : (⨆ μ : K, Module.End.maxGenEigenspace (Matrix.toLin' (M : Matrix N N K)) μ) ≤
      LinearMap.eqLocus (Matrix.toLin' ((frobSemisimplePart M : Matrix N N K) * Nop))
        (Matrix.toLin' (c • (Nop * (frobSemisimplePart M : Matrix N N K)))) := by
    refine iSup_le fun μ w hw ↦ ?_
    change ((frobSemisimplePart M : Matrix N N K) * Nop) *ᵥ w =
      (c • (Nop * (frobSemisimplePart M : Matrix N N K))) *ᵥ w
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hMs_w : (frobSemisimplePart M : Matrix N N K) *ᵥ w = μ • w :=
      Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hw hcomm
        hMs_ss.isFinitelySemisimple hsub_nil
    have hMs_Nw : (frobSemisimplePart M : Matrix N N K) *ᵥ (Nop *ᵥ w) = (c * μ) • (Nop *ᵥ w) :=
      Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil (hshift μ w hw) hcomm
        hMs_ss.isFinitelySemisimple hsub_nil
    rw [hMs_Nw, hMs_w, Matrix.mulVec_smul, smul_smul]
  exact hle hv_sup

/-- **Canonical Weil–Deligne Frobenius Semisimplification `WD^{F-ss}`**: for any
unramified-on-inertia `SeedWDRep` over an algebraically closed field `K` (`(q : K) ≠ 0`) with a
geometric Frobenius lift `frob` (`deg frob = -1`), replaces `WD.rep frob` by its multiplicative
Jordan–Chevalley semisimple part `frobSemisimplePart (WD.rep frob)` while preserving `WD.monodromy`
(even when `WD.monodromy ≠ 0`, as in Steinberg representations!). -/
@[expose]
def frobSemisimplify [IsAlgClosed K] (WD : SeedWDRep deg q K N)
    (hqK : (q : K) ≠ 0) (frob : G) (hdeg : Multiplicative.toAdd (deg frob) = -1) :
    SeedWDRep deg q K N where
  rep :=
    { toFun := fun g ↦ (frobSemisimplePart (WD.rep frob)) ^ (-Multiplicative.toAdd (deg g))
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp only [map_mul, toAdd_mul, neg_add, zpow_add] }
  monodromy := WD.monodromy
  monodromy_pow_zero := WD.monodromy_pow_zero
  intertwine g := by
    let Ms : GL N K := frobSemisimplePart (WD.rep frob)
    have hbase : (Ms : Matrix N N K) * WD.monodromy =
        ((q : K) ^ (-1 : ℤ)) • (WD.monodromy * (Ms : Matrix N N K)) := by
      have hmul := WD.mul_monodromy frob
      rw [hdeg] at hmul
      exact frobSemisimplePart_mul_intertwine (WD.rep frob) hmul
    have hconj1 : (Ms : Matrix N N K) * WD.monodromy * ((Ms⁻¹ : GL N K) : Matrix N N K) =
        ((q : K)⁻¹) • WD.monodromy := by
      have h := congrArg (· * ((Ms⁻¹ : GL N K) : Matrix N N K)) hbase
      rw [Matrix.smul_mul, Matrix.mul_assoc WD.monodromy, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.mul_one, zpow_neg_one] at h
      exact h
    have hconj_inv : ((Ms⁻¹ : GL N K) : Matrix N N K) * WD.monodromy * (Ms : Matrix N N K) =
        (q : K) • WD.monodromy := by
      have h := congrArg (fun X ↦ ((Ms⁻¹ : GL N K) : Matrix N N K) * X * (Ms : Matrix N N K))
        hconj1
      rw [Matrix.mul_smul, Matrix.smul_mul] at h
      have hsimp : ((Ms⁻¹ : GL N K) : Matrix N N K) *
          ((Ms : Matrix N N K) * WD.monodromy * ((Ms⁻¹ : GL N K) : Matrix N N K)) *
          (Ms : Matrix N N K) = WD.monodromy := by
        calc _ = (((Ms⁻¹ : GL N K) : Matrix N N K) * (Ms : Matrix N N K)) * WD.monodromy *
              (((Ms⁻¹ : GL N K) : Matrix N N K) * (Ms : Matrix N N K)) := by
              simp only [Matrix.mul_assoc]
          _ = WD.monodromy := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      rw [hsimp] at h
      have hqmul := congrArg ((q : K) • ·) h.symm
      rwa [smul_smul, mul_inv_cancel₀ hqK, one_smul] at hqmul
    have hconj_zpow : ∀ k : ℤ,
        ((Ms ^ k : GL N K) : Matrix N N K) * WD.monodromy *
            (((Ms ^ k)⁻¹ : GL N K) : Matrix N N K) =
          ((q : K) ^ (-k)) • WD.monodromy := fun k ↦ by
      have hpow_nat : ∀ n : ℕ,
          ((Ms ^ n : GL N K) : Matrix N N K) * WD.monodromy *
              (((Ms ^ n)⁻¹ : GL N K) : Matrix N N K) =
            ((q : K)⁻¹ ^ n) • WD.monodromy := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ' Ms n, mul_inv_rev, Units.val_mul, Units.val_mul]
          calc (Ms : Matrix N N K) * ((Ms ^ n : GL N K) : Matrix N N K) * WD.monodromy *
                ((((Ms ^ n)⁻¹ : GL N K) : Matrix N N K) * ((Ms⁻¹ : GL N K) : Matrix N N K))
              = (Ms : Matrix N N K) *
                  (((Ms ^ n : GL N K) : Matrix N N K) * WD.monodromy *
                    (((Ms ^ n)⁻¹ : GL N K) : Matrix N N K)) *
                  ((Ms⁻¹ : GL N K) : Matrix N N K) := by simp only [Matrix.mul_assoc]
            _ = (Ms : Matrix N N K) * (((q : K)⁻¹ ^ n) • WD.monodromy) *
                  ((Ms⁻¹ : GL N K) : Matrix N N K) := by rw [ih]
            _ = ((q : K)⁻¹ ^ n) • ((Ms : Matrix N N K) * WD.monodromy *
                  ((Ms⁻¹ : GL N K) : Matrix N N K)) := by rw [Matrix.mul_smul, Matrix.smul_mul]
            _ = ((q : K)⁻¹ ^ (n + 1)) • WD.monodromy := by
                  rw [hconj1, smul_smul, pow_succ]
      have hpow_neg : ∀ n : ℕ,
          (((Ms⁻¹) ^ n : GL N K) : Matrix N N K) * WD.monodromy *
              ((((Ms⁻¹) ^ n)⁻¹ : GL N K) : Matrix N N K) =
            ((q : K) ^ n) • WD.monodromy := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ' Ms⁻¹ n, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
          calc ((Ms⁻¹ : GL N K) : Matrix N N K) * (((Ms⁻¹) ^ n : GL N K) : Matrix N N K) *
                WD.monodromy * (((((Ms⁻¹) ^ n)⁻¹ : GL N K) : Matrix N N K) * (Ms : Matrix N N K))
              = ((Ms⁻¹ : GL N K) : Matrix N N K) *
                  ((((Ms⁻¹) ^ n : GL N K) : Matrix N N K) * WD.monodromy *
                    ((((Ms⁻¹) ^ n)⁻¹ : GL N K) : Matrix N N K)) *
                  (Ms : Matrix N N K) := by simp only [Matrix.mul_assoc]
            _ = ((Ms⁻¹ : GL N K) : Matrix N N K) * (((q : K) ^ n) • WD.monodromy) *
                  (Ms : Matrix N N K) := by rw [ih]
            _ = ((q : K) ^ n) • (((Ms⁻¹ : GL N K) : Matrix N N K) * WD.monodromy *
                  (Ms : Matrix N N K)) := by rw [Matrix.mul_smul, Matrix.smul_mul]
            _ = ((q : K) ^ (n + 1)) • WD.monodromy := by
                  rw [hconj_inv, smul_smul, pow_succ]
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow (q : K) n]
        exact hpow_nat n
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, Int.neg_negSucc, zpow_natCast]
        exact hpow_neg (n + 1)
    simpa [Ms] using hconj_zpow (-Multiplicative.toAdd (deg g))

@[simp]
lemma frobSemisimplify_monodromy [IsAlgClosed K] (WD : SeedWDRep deg q K N)
    (hqK : (q : K) ≠ 0) (frob : G) (hdeg : Multiplicative.toAdd (deg frob) = -1) :
    (frobSemisimplify WD hqK frob hdeg).monodromy = WD.monodromy := rfl

@[simp]
lemma frobSemisimplify_rep_frob [IsAlgClosed K] (WD : SeedWDRep deg q K N)
    (hqK : (q : K) ≠ 0) (frob : G) (hdeg : Multiplicative.toAdd (deg frob) = -1) :
    (frobSemisimplify WD hqK frob hdeg).rep frob = frobSemisimplePart (WD.rep frob) := by
  change (frobSemisimplePart (WD.rep frob)) ^ (-Multiplicative.toAdd (deg frob)) = _
  rw [hdeg]; simp

/-- `WD.frobSemisimplify` is always Frobenius-semisimple. -/
theorem frobSemisimplify_isFrobSemisimple [IsAlgClosed K] (WD : SeedWDRep deg q K N)
    (hqK : (q : K) ≠ 0) (frob : G) (hdeg : Multiplicative.toAdd (deg frob) = -1) :
    IsFrobSemisimpleWD (frobSemisimplify WD hqK frob hdeg) := fun g ↦ by
  have hss : IsFrobSemisimpleMatrix (frobSemisimplePart (WD.rep frob) : Matrix N N K) :=
    frobSemisimplePart_isFrobSemisimple (WD.rep frob)
  change IsFrobSemisimpleMatrix
    (((frobSemisimplePart (WD.rep frob)) ^ (-Multiplicative.toAdd (deg g)) : GL N K) : Matrix N N K)
  cases (-Multiplicative.toAdd (deg g)) with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact isFrobSemisimpleMatrix_pow hss n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact isFrobSemisimpleMatrix_pow (isFrobSemisimpleMatrix_inv hss) (n + 1)

/-- `WD.frobSemisimplify` preserves the Frobenius characteristic polynomial and Euler polynomial. -/
theorem frobSemisimplify_charpoly_and_eulerPoly [IsAlgClosed K]
    (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (frob : G)
    (hdeg : Multiplicative.toAdd (deg frob) = -1) :
    ((frobSemisimplify WD hqK frob hdeg).rep frob : Matrix N N K).charpoly =
        (WD.rep frob : Matrix N N K).charpoly ∧
      eulerPoly ((frobSemisimplify WD hqK frob hdeg).rep frob : Matrix N N K) =
        eulerPoly (WD.rep frob : Matrix N N K) := by
  rw [frobSemisimplify_rep_frob WD hqK frob hdeg]
  exact ⟨frobSemisimplePart_charpoly (WD.rep frob), frobSemisimplePart_eulerPoly (WD.rep frob)⟩

/-- If `WD` is trivial on `inertiaKernel deg` and already Frobenius-semisimple at `frob`, then
`frobSemisimplify WD hqK frob hdeg = WD`. -/
theorem frobSemisimplify_eq_self_of_isFrobSemisimple [IsAlgClosed K]
    {WD : SeedWDRep deg q K N} (hqK : (q : K) ≠ 0) (frob : G)
    (hdeg : Multiplicative.toAdd (deg frob) = -1)
    (hunram : ∀ g ∈ inertiaKernel deg, WD.rep g = 1)
    (hss : IsFrobSemisimpleMatrix (WD.rep frob : Matrix N N K)) :
    frobSemisimplify WD hqK frob hdeg = WD := by
  ext g i j
  · change (((frobSemisimplePart (WD.rep frob)) ^ (-Multiplicative.toAdd (deg g)) : GL N K) :
      Matrix N N K) i j = (WD.rep g : Matrix N N K) i j
    rw [frobSemisimplePart_eq_self_of_isFrobSemisimple hss]
    have hmem : (frob ^ (-Multiplicative.toAdd (deg g)))⁻¹ * g ∈ inertiaKernel deg := by
      rw [mem_inertiaKernel_iff, map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow,
        hdeg]
      ring
    have h1 := hunram _ hmem
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at h1
    rw [h1]
  · rfl

/-- **Characteristic-Free Unramified Weil–Deligne Frobenius-Semisimple Rigidity**: over any
algebraically closed field `K` (`(q : K) ≠ 0`), two unramified Weil–Deligne representations
`WD₁, WD₂ : SeedWDRep deg q K N` with geometric Frobenius `frob` (`deg frob = -1`) have equivalent
Frobenius semisimplifications if and only if they have the same local Euler polynomial on `frob`.
-/
theorem unramified_wd_frobSemisimplify_equiv_iff_eulerPoly_eq [IsAlgClosed K]
    {WD₁ WD₂ : SeedWDRep deg q K N} (hqK : (q : K) ≠ 0) (frob : G)
    (hdeg : Multiplicative.toAdd (deg frob) = -1)
    (hu₁ : WD₁.IsUnramified) (hu₂ : WD₂.IsUnramified) :
    Nonempty (SeedWDEquiv (frobSemisimplify WD₁ hqK frob hdeg)
        (frobSemisimplify WD₂ hqK frob hdeg)) ↔
      eulerPoly (WD₁.rep frob : Matrix N N K) = eulerPoly (WD₂.rep frob : Matrix N N K) := by
  constructor
  · rintro ⟨e⟩
    have h := e.eulerPoly_eq frob
    rwa [(frobSemisimplify_charpoly_and_eulerPoly WD₁ hqK frob hdeg).2,
      (frobSemisimplify_charpoly_and_eulerPoly WD₂ hqK frob hdeg).2] at h
  · intro heul
    classical
    have hcp : (frobSemisimplePart (WD₁.rep frob) : Matrix N N K).charpoly =
        (frobSemisimplePart (WD₂.rep frob) : Matrix N N K).charpoly := by
      rw [frobSemisimplePart_charpoly, frobSemisimplePart_charpoly]
      have hr := congrArg (Polynomial.reflect (Fintype.card N)) heul
      rwa [reflect_eulerPoly, reflect_eulerPoly] at hr
    obtain ⟨P₁, d₁, h₁⟩ := (isFrobSemisimpleMatrix_iff_exists_conj_diagonal _).mp
      (frobSemisimplePart_isFrobSemisimple (WD₁.rep frob))
    obtain ⟨P₂, d₂, h₂⟩ := (isFrobSemisimpleMatrix_iff_exists_conj_diagonal _).mp
      (frobSemisimplePart_isFrobSemisimple (WD₂.rep frob))
    have hcp_diag : (Matrix.diagonal d₁).charpoly = (Matrix.diagonal d₂).charpoly := by
      rw [← h₁, ← h₂, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, hcp]
    have hroots : (Finset.univ.val.map d₁) = (Finset.univ.val.map d₂) := by
      have hr : ∀ d : N → K,
          (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := fun d ↦ by
        rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
        have hm : (Finset.univ.val.map fun i : N ↦ Polynomial.X - Polynomial.C (d i)) =
            (Finset.univ.val.map d).map (fun a : K ↦ Polynomial.X - Polynomial.C a) := by
          rw [Multiset.map_map]; rfl
        rw [hm, Polynomial.roots_multiset_prod_X_sub_C]
      rw [← hr d₁, ← hr d₂, hcp_diag]
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm N, ∀ i : N, d₁ (σ i) = d₂ i := by
      have hcard_eq : ∀ x : K,
          (Finset.univ.filter fun i : N ↦ d₁ i = x).card =
            (Finset.univ.filter fun i : N ↦ d₂ i = x).card := fun x ↦ by
        have hc := congrArg (Multiset.count x) hroots
        rw [Multiset.count_map, Multiset.count_map] at hc
        simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hc
      let eFib : ∀ x : K, {i : N // d₂ i = x} ≃ {i : N // d₁ i = x} := fun x ↦
        Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype, Fintype.card_subtype]; exact (hcard_eq x).symm)
      refine ⟨Equiv.ofBijective (fun i ↦ (eFib (d₂ i) ⟨i, rfl⟩).1) ?_,
        fun i ↦ (eFib (d₂ i) ⟨i, rfl⟩).2⟩
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j hij ↦ ?_, rfl⟩
      have hd_eq : d₂ i = d₂ j := by
        calc d₂ i = d₁ (eFib (d₂ i) ⟨i, rfl⟩).1 := (eFib (d₂ i) ⟨i, rfl⟩).2.symm
          _ = d₁ (eFib (d₂ j) ⟨j, rfl⟩).1 := congrArg d₁ hij
          _ = d₂ j := (eFib (d₂ j) ⟨j, rfl⟩).2
      have hcast : ∀ (x y : K) (hxy : x = y) (hj : d₂ j = x),
          (eFib x ⟨j, hj⟩).1 = (eFib y ⟨j, hxy ▸ hj⟩).1 := by rintro x _ rfl hj; rfl
      have hsub : (eFib (d₂ i) ⟨i, rfl⟩ : {k : N // d₁ k = d₂ i}) =
          eFib (d₂ i) ⟨j, hd_eq.symm⟩ := Subtype.ext <| by
        rw [hcast (d₂ i) (d₂ j) hd_eq hd_eq.symm]; exact hij
      exact congrArg Subtype.val ((eFib (d₂ i)).injective hsub)
    let Qperm : GL N K :=
      ⟨Matrix.of (fun i j ↦ if σ i = j then (1 : K) else 0),
       Matrix.of (fun i j ↦ if i = σ j then (1 : K) else 0),
       by
         ext i j
         simp [Matrix.mul_apply, Matrix.one_apply],
       by
         ext i j
         simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
           Matrix.one_apply]
         rw [Finset.sum_eq_single (σ.symm i)]
         · simp
         · intro b _ hb; simp [show i ≠ σ b from fun h ↦ hb (by rw [h, Equiv.symm_apply_apply])]
         · intro h; exact absurd (Finset.mem_univ _) h⟩
    have hperm_diag : (Qperm : Matrix N N K) * Matrix.diagonal d₁ *
        ((Qperm⁻¹ : GL N K) : Matrix N N K) = Matrix.diagonal d₂ := by
      ext i j
      change ∑ k : N, (∑ r : N, (if σ i = r then (1 : K) else 0) * Matrix.diagonal d₁ r k) *
          (if k = σ j then (1 : K) else 0) = Matrix.diagonal d₂ i j
      rw [Finset.sum_eq_single (σ j)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (σ i)]
        · simp [Matrix.diagonal_apply, hσ]
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    let P : GL N K := P₂⁻¹ * Qperm * P₁
    have hP_frob : P * frobSemisimplePart (WD₁.rep frob) * P⁻¹ =
        frobSemisimplePart (WD₂.rep frob) := Units.ext <| by
      calc ((P * frobSemisimplePart (WD₁.rep frob) * P⁻¹ : GL N K) : Matrix N N K)
          = (P₂⁻¹ : GL N K).val * ((Qperm : Matrix N N K) *
              ((P₁ : Matrix N N K) * (frobSemisimplePart (WD₁.rep frob) : Matrix N N K) *
                ((P₁⁻¹ : GL N K) : Matrix N N K)) *
              ((Qperm⁻¹ : GL N K) : Matrix N N K)) * (P₂ : Matrix N N K) := by
              simp only [P, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]
        _ = (P₂⁻¹ : GL N K).val * ((Qperm : Matrix N N K) * Matrix.diagonal d₁ *
              ((Qperm⁻¹ : GL N K) : Matrix N N K)) * (P₂ : Matrix N N K) := by rw [h₁]
        _ = (P₂⁻¹ : GL N K).val * Matrix.diagonal d₂ * (P₂ : Matrix N N K) := by rw [hperm_diag]
        _ = (P₂⁻¹ : GL N K).val * ((P₂ : Matrix N N K) *
              (frobSemisimplePart (WD₂.rep frob) : Matrix N N K) *
              ((P₂⁻¹ : GL N K) : Matrix N N K)) * (P₂ : Matrix N N K) := by rw [← h₂]
        _ = (frobSemisimplePart (WD₂.rep frob) : Matrix N N K) := by
              calc _ = ((P₂⁻¹ : GL N K).val * (P₂ : Matrix N N K)) *
                    (frobSemisimplePart (WD₂.rep frob) : Matrix N N K) *
                    (((P₂⁻¹ : GL N K).val * (P₂ : Matrix N N K))) := by
                    simp only [Matrix.mul_assoc]
                _ = _ := by
                    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
                      Matrix.mul_one]
    exact ⟨{
      matrix := P
      conj_rep := fun g ↦ by
        change P * (frobSemisimplePart (WD₁.rep frob)) ^ (-Multiplicative.toAdd (deg g)) * P⁻¹ =
          (frobSemisimplePart (WD₂.rep frob)) ^ (-Multiplicative.toAdd (deg g))
        rw [← conj_zpow, hP_frob]
      conj_monodromy := by
        simp [frobSemisimplify_monodromy, hu₁.2, hu₂.2] }⟩

/-- **Unramified Local-Global Satake Equivalence**: for an unramified `WD : SeedWDRep deg q K N`
over an algebraically closed field `K` (`(q : K) ≠ 0`) with geometric Frobenius `frob`
(`deg frob = -1`) and nonzero Satake tuple `α : N → Kˣ`, `WD.frobSemisimplify ≅ ofDiagSatake α`
holds if and only if `eulerPoly (WD.rep frob) = ∏ i : N, (1 - C (α i) * X)`. Moreover, if `WD` is
already Frobenius-semisimple at `frob`, then `WD ≅ ofDiagSatake α` on the nose. -/
theorem unramified_wd_equiv_ofDiagSatake_iff [IsAlgClosed K]
    {WD : SeedWDRep deg q K N} (hqK : (q : K) ≠ 0) (frob : G)
    (hdeg : Multiplicative.toAdd (deg frob) = -1) (hu : WD.IsUnramified) (α : N → Kˣ) :
    (Nonempty (SeedWDEquiv (frobSemisimplify WD hqK frob hdeg)
        (SeedWDRep.ofDiagSatake deg q α)) ↔
      eulerPoly (WD.rep frob : Matrix N N K) =
        ∏ i : N, (1 - Polynomial.C (α i : K) * Polynomial.X)) ∧
    (IsFrobSemisimpleMatrix (WD.rep frob : Matrix N N K) →
      eulerPoly (WD.rep frob : Matrix N N K) =
        ∏ i : N, (1 - Polynomial.C (α i : K) * Polynomial.X) →
      Nonempty (SeedWDEquiv WD (SeedWDRep.ofDiagSatake deg q α))) := by
  have hdiag_ss : IsFrobSemisimpleMatrix
      ((SeedWDRep.ofDiagSatake deg q α).rep frob : Matrix N N K) := by
    rw [SeedWDRep.ofDiagSatake_rep_val_of_geom deg q α hdeg]
    exact isFrobSemisimpleMatrix_diagonal (fun i ↦ (α i : K))
  have hdiag_frob : frobSemisimplify (SeedWDRep.ofDiagSatake deg q α) hqK frob hdeg =
      SeedWDRep.ofDiagSatake deg q α :=
    frobSemisimplify_eq_self_of_isFrobSemisimple hqK frob hdeg
      (SeedWDRep.isUnramified_ofDiagSatake deg q α).1 hdiag_ss
  have heul_diag : eulerPoly ((SeedWDRep.ofDiagSatake deg q α).rep frob : Matrix N N K) =
      ∏ i : N, (1 - Polynomial.C (α i : K) * Polynomial.X) := by
    rw [SeedWDRep.ofDiagSatake_rep_val_of_geom deg q α hdeg, eulerPoly_diagonal]
  have hiff := unramified_wd_frobSemisimplify_equiv_iff_eulerPoly_eq (WD₁ := WD)
    (WD₂ := SeedWDRep.ofDiagSatake deg q α) hqK frob hdeg hu
    (SeedWDRep.isUnramified_ofDiagSatake deg q α)
  rw [hdiag_frob, heul_diag] at hiff
  refine ⟨hiff, fun hss heul ↦ ?_⟩
  have hself := frobSemisimplify_eq_self_of_isFrobSemisimple hqK frob hdeg hu.1 hss
  rw [← hself]
  exact hiff.mpr heul

end FrobeniusSemisimplicity


/-! ### Section 2: Non-Degenerate Concrete Witness -/

section ConcreteWitnesses

/-- Non-semisimple Frobenius witness 2: `M = !![3, 1; 0, 3]` in `GL (Fin 2) ℂ` is NOT
Frobenius-semisimple, while its Jordan–Chevalley semisimple part `frobSemisimplePart M` equals
`3 • 1`, IS Frobenius-semisimple, and shares the exact same Euler polynomial `(1 - 3 X) ^ 2`. -/
private example :
    let M : GL (Fin 2) ℂ :=
      ⟨!![3, 1; 0, 3], !![(3 : ℂ)⁻¹, -(9 : ℂ)⁻¹; 0, (3 : ℂ)⁻¹],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
           norm_num,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
           norm_num⟩
    ¬ IsFrobSemisimpleMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsFrobSemisimpleMatrix (frobSemisimplePart M : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (frobSemisimplePart M : Matrix (Fin 2) (Fin 2) ℂ) = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      eulerPoly (frobSemisimplePart M : Matrix (Fin 2) (Fin 2) ℂ) =
        eulerPoly (M : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro M
  have hS_ss : IsFrobSemisimpleMatrix ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [show ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Matrix.diagonal ![3, 3] from by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact isFrobSemisimpleMatrix_diagonal _
  have hN_nil : IsNilpotent ((M : Matrix (Fin 2) (Fin 2) ℂ) - (3 : ℂ) • 1) := by
    refine ⟨2, ?_⟩
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hMs_eq : (frobSemisimplePart M : Matrix (Fin 2) (Fin 2) ℂ) = (3 : ℂ) • 1 := by
    obtain ⟨_, hss_s, hnil_s, -⟩ := frobSemisimplePart_spec M
    have hcomm_M : Commute (M : Matrix (Fin 2) (Fin 2) ℂ)
        (frobSemisimplePart M : Matrix (Fin 2) (Fin 2) ℂ) :=
      (frobSemisimplePart_commute_of_commute (Commute.refl _)).symm
    have huniq := Module.End.isNilpotent_isSemisimple_unique
      (isNilpotent_toLin' hnil_s) hss_s (isNilpotent_toLin' hN_nil) hS_ss
      (by rw [map_sub]; exact (commute_toLin' hcomm_M).sub_left (Commute.refl _))
      (by
        rw [map_sub, map_smul, Matrix.toLin'_one]
        exact Commute.smul_right (Commute.one_right _) 3)
      (by rw [← map_add, ← map_add, sub_add_cancel, sub_add_cancel])
    exact Matrix.toLin'.injective huniq.2
  have hnot_ss : ¬ IsFrobSemisimpleMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) := fun hss ↦ by
    have heq := frobSemisimplePart_eq_self_of_isFrobSemisimple hss
    have h01 := congrFun (congrFun (hMs_eq.symm.trans (congrArg Units.val heq)) 0) 1
    simp [M] at h01
  exact ⟨hnot_ss, frobSemisimplePart_isFrobSemisimple M, hMs_eq, frobSemisimplePart_eulerPoly M⟩

end ConcreteWitnesses


end PaperLib.SeedFrobSemisimple
