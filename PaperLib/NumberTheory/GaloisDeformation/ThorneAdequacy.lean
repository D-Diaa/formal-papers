/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.TangentCohomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Thorne's Adequacy Condition, Coprime Cohomology Vanishing, and Small-Image Witnesses

Following J. Thorne (*J. Inst. Math. Jussieu* 11 (2012), Section 2) and Clozel–Harris–Taylor
(*Publ. Math. IHÉS* 108 (2008), Section 2.5), this module develops Thorne's adequacy framework for
Galois deformation rings: split semisimple matrices, rank-one basis idempotents, involution
diagonalizability, elementary commutants, Schur's lemma, adequacy and `(H_4)` rigidity, non-dividing
characteristic trace splitting of $\mathrm{Ad}(\rho)$ and $H^1(H, \mathrm{Ad}(\rho))$, trace-pairing
eigenvalue-projection separation, Maschke–Schur coprime cohomology vanishing, rank-one and order-8
dihedral ($D_8 \le \mathrm{GL}_2(\mathbb{F}_5)$) witnesses, and sharpness counterexamples.

## Main declarations

* `IsSplitSemisimpleMatrix`, `isSplitSemisimpleMatrix_diagonal`, `isSplitSemisimpleMatrix_one`,
  `IsSplitSemisimpleMatrix.conj`, `isSplitSemisimpleMatrix_of_sq_eq_one`,
  `not_isSplitSemisimpleMatrix_unipotent`.
* `basisIdempotent`, `basisIdempotent_sq`, `sum_smul_basisIdempotent`, `sum_basisIdempotent`,
  `conj_diagonal_mul_basisIdempotent`, `trace_basisIdempotent`.
* `IsIrreducibleMatrixRep`, `semisimpleSpan`, `eq_scalar_of_commute_single`,
  `eq_scalar_of_commute_span_eq_top`, `hasScalarCentralizer_of_semisimpleSpan_eq_top`,
  `isIrreducibleMatrixRep_of_semisimpleSpan_eq_top`,
  `IsIrreducibleMatrixRep.hasScalarCentralizer_of_isAlgClosed`.
* `IsAdequateRep`, `AdequateSubgroup`, `IsAdequateRep.hasScalarCentralizer`,
  `AdequateSubgroup.hasScalarCentralizer`, `satisfiesH4_deformationFunctor_of_isAdequateRep`,
  `adjointTraceSplittingLinearEquiv`, `adjointCocycleSplittingLinearEquiv`,
  `adjointH1SplittingLinearEquiv`, `subsingleton_firstCohomology_adjointModule_iff`.
* `matrixTracePairing`, `separatingLeft_matrixTracePairing`, `separatingRight_matrixTracePairing`,
  `exists_semisimple_trace_ne_zero_of_isAdequateRep`.
* `subsingleton_firstCohomology_of_isUnit_card`, `subsingleton_addMonoidHom_of_isUnit_card`,
  `isAdequateRep_of_coprime_card_and_semisimple_span`.
* `isAdequateRep_unit_fin_one`, `unitAdequateSubgroup`, `dihedralSubgroupModFive`,
  `card_dihedralSubgroupModFive`, `isAdequateRep_dihedralSubgroupModFive`,
  `dihedralAdequateSubgroup`, `unipotentRep`, `not_isAdequateRep_unipotentRep`,
  `diagonalRepModFive`, `not_isAdequateRep_diagonalRepModFive`.

## References

* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu 11 (2012), 855–920, Section 2.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod
  $\ell$ Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181, Section 2.5.
* R. Guralnick, F. Herzig, R. Taylor, and J. Thorne, *Adequate subgroups*, J. Inst. Math. Jussieu
  11 (2012), 907–920.
-/

public section

open TauCeti.Deformation GaloisDeformation Matrix

namespace PaperLib.GaloisDeformation

/-! ### 1. Split semisimple matrices, rank-one basis idempotents, and involutions -/

private theorem matrix_fin_two_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private def matToTuple {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : R × R × R × R :=
  (M 0 0, M 0 1, M 1 0, M 1 1)

private theorem matToTuple_injective {R : Type*} :
    Function.Injective (matToTuple (R := R)) := fun _ _ h ↦ by
  have h1 := congrArg Prod.snd h
  have h2 := congrArg Prod.snd h1
  exact matrix_fin_two_ext (congrArg Prod.fst h) (congrArg Prod.fst h1)
    (congrArg Prod.fst h2) (congrArg Prod.snd h2)

private def tupleMul {R : Type*} [CommRing R] (x y : R × R × R × R) : R × R × R × R :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private theorem matToTuple_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    matToTuple (A * B) = tupleMul (matToTuple A) (matToTuple B) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [matToTuple, tupleMul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem matToTuple_one {R : Type*} [CommRing R] :
    matToTuple (1 : Matrix (Fin 2) (Fin 2) R) = (1, 0, 0, 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [matToTuple]

private theorem matToTuple_four_sum {R : Type*} [CommRing R]
    (c₁ c₂ c₃ c₄ : R) (A₁ A₂ A₃ A₄ : Matrix (Fin 2) (Fin 2) R) :
    matToTuple (c₁ • A₁ + c₂ • A₂ + c₃ • A₃ + c₄ • A₄) =
      (c₁ * (matToTuple A₁).1 + c₂ * (matToTuple A₂).1 +
          c₃ * (matToTuple A₃).1 + c₄ * (matToTuple A₄).1,
        c₁ * (matToTuple A₁).2.1 + c₂ * (matToTuple A₂).2.1 +
          c₃ * (matToTuple A₃).2.1 + c₄ * (matToTuple A₄).2.1,
        c₁ * (matToTuple A₁).2.2.1 + c₂ * (matToTuple A₂).2.2.1 +
          c₃ * (matToTuple A₃).2.2.1 + c₄ * (matToTuple A₄).2.2.1,
        c₁ * (matToTuple A₁).2.2.2 + c₂ * (matToTuple A₂).2.2.2 +
          c₃ * (matToTuple A₃).2.2.2 + c₄ * (matToTuple A₄).2.2.2) := rfl

private theorem mul_of_tupleMul_eq_one {R : Type*} [CommRing R] (a b c d a' b' c' d' : R)
    (h : tupleMul (a, b, c, d) (a', b', c', d') = (1, 0, 0, 1)) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![a', b'], ![c', d']] = 1 :=
  matToTuple_injective <| by
    rw [matToTuple_mul, matToTuple_one]
    exact h

section SplitSemisimpleField
variable {n k : Type*} [DecidableEq n] [Fintype n] [Field k]

/-- A matrix $A \in M_n(k)$ is *split semisimple* over $k$ (`\label{def:tha_split_semisimple}`) if
it is conjugate under $\mathrm{GL}_n(k)$ to a diagonal matrix $\mathrm{diag}(d)$. -/
@[expose] def IsSplitSemisimpleMatrix (A : Matrix n n k) : Prop :=
  ∃ (P : GeneralLinearGroup n k) (d : n → k), P.val * A * P⁻¹.val = Matrix.diagonal d

/-- Unfolding characterization of `IsSplitSemisimpleMatrix`. -/
@[grind =] theorem isSplitSemisimpleMatrix_iff {A : Matrix n n k} :
    IsSplitSemisimpleMatrix A ↔
      ∃ (P : GeneralLinearGroup n k) (d : n → k), P.val * A * P⁻¹.val = Matrix.diagonal d := Iff.rfl

/-- Every diagonal matrix is split semisimple (`\label{prop:tha_split_semisimple_props}`). -/
@[simp] theorem isSplitSemisimpleMatrix_diagonal (d : n → k) :
    IsSplitSemisimpleMatrix (Matrix.diagonal d) := ⟨1, d, by simp⟩

/-- The identity matrix $I_n$ is split semisimple (`\label{prop:tha_split_semisimple_props}`). -/
@[simp] theorem isSplitSemisimpleMatrix_one :
    IsSplitSemisimpleMatrix (1 : Matrix n n k) := by
  rw [← Matrix.diagonal_one]
  exact isSplitSemisimpleMatrix_diagonal (fun _ ↦ (1 : k))

/-- Split semisimplicity is conjugation-invariant (`\label{prop:tha_split_semisimple_props}`). -/
theorem IsSplitSemisimpleMatrix.conj {A : Matrix n n k}
    (hA : IsSplitSemisimpleMatrix A) (Q : GeneralLinearGroup n k) :
    IsSplitSemisimpleMatrix (Q.val * A * Q⁻¹.val) := by
  obtain ⟨P, d, hPd⟩ := hA
  refine ⟨P * Q⁻¹, d, ?_⟩
  have hmul : (P * Q⁻¹).val * (Q.val * A * Q⁻¹.val) * (P * Q⁻¹)⁻¹.val =
      P.val * (Q⁻¹.val * Q.val) * A * (Q⁻¹.val * Q.val) * P⁻¹.val := by
    rw [_root_.mul_inv_rev, inv_inv]
    simp only [Units.val_mul, Matrix.mul_assoc]
  rw [hmul, Units.inv_mul, Matrix.mul_one, Matrix.mul_one, hPd]

private theorem isSplitSemisimpleMatrix_of_basis_eigenvectors {A : Matrix n n k}
    (b : Module.Basis n k (n → k)) (d : n → k)
    (heig : ∀ j : n, A.mulVec (b j) = d j • b j) :
    IsSplitSemisimpleMatrix A := by
  let Q : Matrix n n k := (Pi.basisFun k n).toMatrix b
  let Qinv : Matrix n n k := b.toMatrix (Pi.basisFun k n)
  have hQQinv : Q * Qinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun k n) b
  have hQinvQ : Qinv * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun k n)
  have hAQ : A * Q = Q * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hcol : ∀ l : n, Q l j = b j l := fun l ↦ by
      change (Pi.basisFun k n).repr (b j) l = b j l
      simp
    have hmul_ij : (A * Q) i j = (A.mulVec (b j)) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hcol l]
    rw [hmul_ij, heig j, Pi.smul_apply, smul_eq_mul, hcol i, mul_comm]
  refine ⟨⟨Qinv, Q, hQinvQ, hQQinv⟩, d, ?_⟩
  change Qinv * A * Q = Matrix.diagonal d
  rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQinvQ, Matrix.one_mul]

/-- Over any field $k$ with $2 \neq 0$, every matrix involution $A^2 = I_n$ is split semisimple
(`\label{prop:tha_split_semisimple_props}`). -/
theorem isSplitSemisimpleMatrix_of_sq_eq_one {A : Matrix n n k}
    (hA : A ^ 2 = 1) (hchar : (2 : k) ≠ 0) :
    IsSplitSemisimpleMatrix A := by
  have hAA : A * A = 1 := sq A ▸ hA
  have hmulVec_idem : ∀ v : n → k, A.mulVec (A.mulVec v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  let Wpos : Submodule k (n → k) := LinearMap.ker (Matrix.mulVecLin A - LinearMap.id)
  let Wneg : Submodule k (n → k) := LinearMap.ker (Matrix.mulVecLin A + LinearMap.id)
  have hmem_pos : ∀ {v : n → k}, v ∈ Wpos ↔ A.mulVec v = v := fun {v} ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
      sub_eq_zero]
  have hmem_neg : ∀ {v : n → k}, v ∈ Wneg ↔ A.mulVec v = -v := fun {v} ↦ by
    rw [LinearMap.mem_ker, LinearMap.add_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg]
  let φ : (Wpos × Wneg) →ₗ[k] (n → k) := Wpos.subtype.coprod Wneg.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.coe_subtype, Submodule.coe_subtype,
      add_eq_zero_iff_eq_neg] at hxy
    have hx_neg : x.1 = -x.1 := by
      calc
        x.1 = A.mulVec x.1 := (hmem_pos.mp x.2).symm
        _ = A.mulVec (-y.1) := by rw [hxy]
        _ = -(A.mulVec y.1) := map_neg (Matrix.mulVecLin A) y.1
        _ = -(-y.1) := by rw [hmem_neg.mp y.2]
        _ = -x.1 := by rw [← hxy]
    have h2x : (2 : k) • x.1 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hx_neg
    have hx0 : x.1 = 0 := (smul_eq_zero.mp h2x).resolve_left hchar
    exact Prod.ext (Subtype.ext hx0) (Subtype.ext (neg_eq_zero.mp (hxy.symm.trans hx0)))
  have hφ_surj : Function.Surjective φ := fun v ↦ by
    let vpos : n → k := (2 : k)⁻¹ • (v + A.mulVec v)
    let vneg : n → k := (2 : k)⁻¹ • (v - A.mulVec v)
    have hvpos : vpos ∈ Wpos := by
      rw [hmem_pos]
      change A.mulVec ((2 : k)⁻¹ • (v + A.mulVec v)) = (2 : k)⁻¹ • (v + A.mulVec v)
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, hmulVec_idem, add_comm]
    have hvneg : vneg ∈ Wneg := by
      rw [hmem_neg]
      change A.mulVec ((2 : k)⁻¹ • (v - A.mulVec v)) = -((2 : k)⁻¹ • (v - A.mulVec v))
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hmulVec_idem, ← smul_neg, neg_sub]
    refine ⟨(⟨vpos, hvpos⟩, ⟨vneg, hvneg⟩), ?_⟩
    change vpos + vneg = v
    have hsum : (v + A.mulVec v) + (v - A.mulVec v) = (2 : k) • v := by
      rw [two_smul]
      abel
    rw [← smul_add, hsum, smul_smul, inv_mul_cancel₀ hchar, one_smul]
  let bpos := Module.finBasis k Wpos
  let bneg := Module.finBasis k Wneg
  let bsum := (bpos.prod bneg).map (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  have hcard : Fintype.card n =
      Fintype.card (Fin (Module.finrank k Wpos) ⊕ Fin (Module.finrank k Wneg)) := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun k n)]
    exact Module.finrank_eq_card_basis bsum
  let σ := Fintype.equivOfCardEq hcard
  let d : n → k := fun j ↦ Sum.elim (fun _ ↦ (1 : k)) (fun _ ↦ (-1 : k)) (σ j)
  refine isSplitSemisimpleMatrix_of_basis_eigenvectors (bsum.reindex σ.symm) d fun j ↦ ?_
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  rcases hσ : σ j with r | s
  · have hval : bsum (Sum.inl r) = (bpos r).1 := by
      rw [Module.Basis.map_apply]
      change φ ((bpos.prod bneg) (Sum.inl r)) = (bpos r).1
      simp [φ]
    rw [hval]
    change A.mulVec (bpos r).1 = Sum.elim (fun _ ↦ (1 : k)) (fun _ ↦ (-1 : k)) (σ j) • (bpos r).1
    rw [hσ, Sum.elim_inl, one_smul]
    exact hmem_pos.mp (bpos r).2
  · have hval : bsum (Sum.inr s) = (bneg s).1 := by
      rw [Module.Basis.map_apply]
      change φ ((bpos.prod bneg) (Sum.inr s)) = (bneg s).1
      simp [φ]
    rw [hval]
    change A.mulVec (bneg s).1 = Sum.elim (fun _ ↦ (1 : k)) (fun _ ↦ (-1 : k)) (σ j) • (bneg s).1
    rw [hσ, Sum.elim_inr, neg_one_smul]
    exact hmem_neg.mp (bneg s).2

private theorem eq_one_of_sub_one_mul_self_eq_zero {A : Matrix n n k}
    (hnilp : (A - 1) * (A - 1) = 0) (hss : IsSplitSemisimpleMatrix A) : A = 1 := by
  obtain ⟨P, d, hPd⟩ := hss
  have hdiag_sub : Matrix.diagonal d - 1 = P.val * (A - 1) * P⁻¹.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
    exact congrArg (· - 1) hPd.symm
  have hdiag_sq : (Matrix.diagonal d - 1) * (Matrix.diagonal d - 1) = 0 := by
    rw [hdiag_sub]
    have hassoc : (P.val * (A - 1) * P⁻¹.val) * (P.val * (A - 1) * P⁻¹.val) =
        P.val * ((A - 1) * (P⁻¹.val * P.val) * (A - 1)) * P⁻¹.val := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Units.inv_mul, Matrix.mul_one, hnilp, Matrix.mul_zero, Matrix.zero_mul]
  have hd_eq : Matrix.diagonal d = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hii := congrFun (congrFun hdiag_sq i) i
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.zero_apply] at hii
      rw [Fintype.sum_eq_single i fun l hli ↦ by simp [hli]] at hii
      simp only [↓reduceIte] at hii
      simp [sub_eq_zero.mp (mul_self_eq_zero.mp hii)]
    · simp [hij]
  calc
    A = 1 * A * 1 := by simp
    _ = (P⁻¹.val * P.val) * A * (P⁻¹.val * P.val) := by rw [Units.inv_mul]
    _ = P⁻¹.val * (P.val * A * P⁻¹.val) * P.val := by simp only [Matrix.mul_assoc]
    _ = P⁻¹.val * 1 * P.val := by rw [hPd, hd_eq]
    _ = 1 := by rw [Matrix.mul_one, Units.inv_mul]

end SplitSemisimpleField

/-- Over any field $k$, the unipotent matrix $\begin{psmallmatrix} 1 & 1 \\ 0 & 1 \end{psmallmatrix}
\in M_2(k)$ is not split semisimple (`\label{prop:tha_split_semisimple_props}`). -/
theorem not_isSplitSemisimpleMatrix_unipotent (k : Type*) [Field k] :
    ¬ IsSplitSemisimpleMatrix (Matrix.of ![![(1 : k), 1], ![0, 1]]) := by
  intro hss
  let U : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![(1 : k), 1], ![0, 1]]
  have hUtup : matToTuple (U - 1) = (0, 1, 0, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp [U, matToTuple]
  have hnilp : (U - 1) * (U - 1) = 0 := matToTuple_injective <| by
    rw [matToTuple_mul, hUtup]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp [tupleMul, matToTuple]
  have h01 := congrFun (congrFun (eq_one_of_sub_one_mul_self_eq_zero hnilp hss) 0) 1
  simp [U] at h01

section BasisIdempotents
variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- The $i$-th conjugated rank-one basis idempotent $e_i(P) = P^{-1} E_{ii} P \in M_n(R)$
(`\label{def:tha_split_semisimple}`). -/
@[expose] def basisIdempotent (P : GeneralLinearGroup n R) (i : n) : Matrix n n R :=
  P⁻¹.val * Matrix.single i i (1 : R) * P.val

/-- Definitional unfolding of `basisIdempotent`. -/
theorem basisIdempotent_apply (P : GeneralLinearGroup n R) (i : n) :
    basisIdempotent P i = P⁻¹.val * Matrix.single i i (1 : R) * P.val := rfl

/-- Idempotence $e_i(P)^2 = e_i(P)$ (`\label{prop:tha_split_semisimple_props}`). -/
@[simp] theorem basisIdempotent_sq (P : GeneralLinearGroup n R) (i : n) :
    basisIdempotent P i ^ 2 = basisIdempotent P i := by
  rw [sq, basisIdempotent_apply]
  have hassoc : (P⁻¹.val * Matrix.single i i (1 : R) * P.val) *
      (P⁻¹.val * Matrix.single i i (1 : R) * P.val) =
      P⁻¹.val * (Matrix.single i i (1 : R) * (P.val * P⁻¹.val) *
        Matrix.single i i (1 : R)) * P.val := by simp only [Matrix.mul_assoc]
  rw [hassoc, Units.mul_inv, Matrix.mul_one, Matrix.single_mul_single_same, mul_one]

/-- Spectral decomposition $P^{-1}\mathrm{diag}(d)P = \sum_j d_j e_j(P)$
(`\label{prop:tha_split_semisimple_props}`). -/
theorem sum_smul_basisIdempotent (P : GeneralLinearGroup n R) (d : n → R) :
    ∑ j : n, d j • basisIdempotent P j = P⁻¹.val * Matrix.diagonal d * P.val := by
  have hdiag : (∑ j : n, d j • Matrix.single j j (1 : R)) = Matrix.diagonal d := by
    ext r s
    rw [Matrix.sum_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Fintype.sum_eq_single r fun j hjr ↦ by simp [Matrix.single, hjr]]
      simp
    · rw [Matrix.diagonal_apply_ne _ hrs]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.smul_apply, Matrix.single]
      simp only [Matrix.of_apply, smul_eq_mul]
      split_ifs with h
      · exact False.elim (hrs (h.1.symm.trans h.2))
      · exact mul_zero (d j)
  calc
    (∑ j : n, d j • basisIdempotent P j) =
        ∑ j : n, P⁻¹.val * (d j • Matrix.single j j (1 : R)) * P.val :=
      Finset.sum_congr rfl fun j _ ↦ by rw [basisIdempotent_apply, Matrix.mul_smul, Matrix.smul_mul]
    _ = P⁻¹.val * (∑ j : n, d j • Matrix.single j j (1 : R)) * P.val := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = P⁻¹.val * Matrix.diagonal d * P.val := by rw [hdiag]

/-- Partition of unity $\sum_j e_j(P) = I_n$ (`\label{prop:tha_split_semisimple_props}`). -/
@[simp] theorem sum_basisIdempotent (P : GeneralLinearGroup n R) :
    ∑ j : n, basisIdempotent P j = 1 := by
  have h1 := sum_smul_basisIdempotent P (fun _ ↦ (1 : R))
  simp only [one_smul, Matrix.diagonal_one, Matrix.mul_one, Units.inv_mul] at h1
  exact h1

/-- Eigenvalue identity $(P^{-1}\mathrm{diag}(d)P)\,e_i(P) = d_i e_i(P)$
(`\label{prop:tha_split_semisimple_props}`). -/
theorem conj_diagonal_mul_basisIdempotent
    (P : GeneralLinearGroup n R) (d : n → R) (i : n) :
    (P⁻¹.val * Matrix.diagonal d * P.val) * basisIdempotent P i =
      d i • basisIdempotent P i := by
  have hdiag_single : Matrix.diagonal d * Matrix.single i i (1 : R) =
      d i • Matrix.single i i (1 : R) := by
    ext r s
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases hri : r = i
    · subst hri
      rfl
    · simp [Matrix.single, Ne.symm hri]
  rw [basisIdempotent_apply]
  have hassoc : (P⁻¹.val * Matrix.diagonal d * P.val) *
      (P⁻¹.val * Matrix.single i i (1 : R) * P.val) =
      P⁻¹.val * (Matrix.diagonal d * (P.val * P⁻¹.val) * Matrix.single i i (1 : R)) * P.val := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Units.mul_inv, Matrix.mul_one, hdiag_single, Matrix.mul_smul, Matrix.smul_mul]

/-- Each rank-one basis idempotent $e_i(P)$ has trace $1$. -/
@[simp] theorem trace_basisIdempotent (P : GeneralLinearGroup n R) (i : n) :
    (basisIdempotent P i).trace = 1 := by
  rw [basisIdempotent_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fintype.sum_eq_single i fun j hji ↦ by simp [Matrix.single, Ne.symm hji]]
  simp

/-- **Elementary-matrix commutant lemma** (`\label{lem:tha_commutant_and_schur}`): a matrix
$C \in M_n(R)$ commuting with every `Matrix.single i j 1` is scalar. -/
theorem eq_scalar_of_commute_single {C : Matrix n n R}
    (hC : ∀ i j : n, C * Matrix.single i j (1 : R) = Matrix.single i j (1 : R) * C) :
    ∃ c : R, C = Matrix.scalar n c := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    refine ⟨C i₀ i₀, ?_⟩
    ext i j
    have heq := congrFun (congrFun (hC j i₀) i) i₀
    have hL : (C * Matrix.single j i₀ (1 : R)) i i₀ = C i j := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single j fun l hlj ↦ ?_]
      · simp
      · have h0 : Matrix.single j i₀ (1 : R) l i₀ = 0 := by simp [Matrix.single, Ne.symm hlj]
        rw [h0, mul_zero]
    have hR : (Matrix.single j i₀ (1 : R) * C) i i₀ =
        (if i = j then (1 : R) else 0) * C i₀ i₀ := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single i₀ fun l hli₀ ↦ ?_]
      · by_cases hij : i = j
        · subst hij
          simp
        · have h0 : Matrix.single j i₀ (1 : R) i i₀ = 0 := by simp [Matrix.single, Ne.symm hij]
          simp [hij, h0]
      · have h0 : Matrix.single j i₀ (1 : R) i l = 0 := by simp [Matrix.single, Ne.symm hli₀]
        rw [h0, zero_mul]
    rw [hL, hR] at heq
    by_cases hij : i = j
    · subst hij
      simpa using heq
    · simp [hij] at heq
      simpa [hij] using heq
  · exact ⟨0, Matrix.ext fun i _ ↦ IsEmpty.elim (not_nonempty_iff.mp hn) i⟩

/-- Any matrix commuting with a spanning subset $S \subseteq M_n(R)$ is scalar
(`\label{lem:tha_commutant_and_schur}`). -/
theorem eq_scalar_of_commute_span_eq_top {S : Set (Matrix n n R)}
    (hspan : Submodule.span R S = ⊤) {C : Matrix n n R} (hC : ∀ M ∈ S, M * C = C * M) :
    ∃ c : R, C = Matrix.scalar n c := by
  let Z : Submodule R (Matrix n n R) :=
    { carrier := {M : Matrix n n R | M * C = C * M}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB ↦ by
        change (A + B) * C = C * (A + B)
        rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
      smul_mem' := fun r {A} hA ↦ by
        change (r • A) * C = C * (r • A)
        rw [Matrix.smul_mul, Matrix.mul_smul, hA] }
  have htop : (⊤ : Submodule R (Matrix n n R)) ≤ Z := hspan ▸ Submodule.span_le.mpr hC
  exact eq_scalar_of_commute_single fun _ _ ↦ (htop Submodule.mem_top).symm
end BasisIdempotents

/-! ### 2. Irreducibility, spanning centralizer rigidity, and Schur's lemma -/

section IrreducibilityAndCommutant
variable {H n k : Type*} [Monoid H] [DecidableEq n] [Fintype n] [Field k]

/-- A representation $\rho : H \to \mathrm{GL}_n(k)$ is *irreducible* on $n \to k$
(`\label{def:tha_split_semisimple}`) if $n$ is nonempty and $n \to k$ has no proper nonzero
$H$-invariant $k$-subspaces. -/
@[expose] def IsIrreducibleMatrixRep (ρ : H →* GeneralLinearGroup n k) : Prop :=
  Nonempty n ∧ ∀ W : Submodule k (n → k),
    (∀ (h : H) (v : n → k), v ∈ W → (ρ h).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Unfolding characterization of `IsIrreducibleMatrixRep`. -/
@[grind =] theorem isIrreducibleMatrixRep_iff {ρ : H →* GeneralLinearGroup n k} :
    IsIrreducibleMatrixRep ρ ↔
      Nonempty n ∧ ∀ W : Submodule k (n → k),
        (∀ (h : H) (v : n → k), v ∈ W → (ρ h).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

/-- Submodule of $M_n(k)$ spanned by all split-semisimple elements of $\rho(H)$
(`\label{def:tha_split_semisimple}`). -/
@[expose] def semisimpleSpan (ρ : H →* GeneralLinearGroup n k) : Submodule k (Matrix n n k) :=
  Submodule.span k {M : Matrix n n k | ∃ h : H, IsSplitSemisimpleMatrix (ρ h).val ∧ M = (ρ h).val}

/-- `semisimpleSpan ρ = ⊤` implies `HasScalarCentralizer ρ`
(`\label{lem:tha_commutant_and_schur}`). -/
theorem hasScalarCentralizer_of_semisimpleSpan_eq_top
    {ρ : H →* GeneralLinearGroup n k} (hspan : semisimpleSpan ρ = ⊤) :
    HasScalarCentralizer ρ := by
  rw [hasScalarCentralizer_iff]
  intro X hX
  refine eq_scalar_of_commute_span_eq_top hspan ?_
  rintro M ⟨h, _, rfl⟩
  exact hX h

/-- If $n$ is nonempty and `semisimpleSpan ρ = ⊤`, then $\rho$ is irreducible
(`\label{lem:tha_commutant_and_schur}`). -/
theorem isIrreducibleMatrixRep_of_semisimpleSpan_eq_top [Nonempty n]
    {ρ : H →* GeneralLinearGroup n k} (hspan : semisimpleSpan ρ = ⊤) :
    IsIrreducibleMatrixRep ρ := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · refine Or.inr (eq_top_iff.mpr fun u _ ↦ ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    have hex_j : ∃ j₀ : n, v j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨j₀, hvj₀⟩ := hex_j
    let Stab : Submodule k (Matrix n n k) :=
      { carrier := {M : Matrix n n k | ∀ w ∈ W, M.mulVec w ∈ W}
        zero_mem' := fun _ _ ↦ by simp [W.zero_mem]
        add_mem' := fun {A B} hA hB w hw ↦ by
          rw [Matrix.add_mulVec]
          exact W.add_mem (hA w hw) (hB w hw)
        smul_mem' := fun c {A} hA w hw ↦ by
          have hsmul : (c • A).mulVec w = c • A.mulVec w := by
            ext i
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          rw [hsmul]
          exact W.smul_mem c (hA w hw) }
    have hStab_top : (⊤ : Submodule k (Matrix n n k)) ≤ Stab := by
      rw [← hspan]
      refine Submodule.span_le.mpr ?_
      rintro M ⟨h, _, rfl⟩ w hw
      exact hW h w hw
    let Mu : Matrix n n k := Matrix.of fun i j ↦ if j = j₀ then u i * (v j₀)⁻¹ else 0
    have hMu_mem : Mu.mulVec v ∈ W := hStab_top Submodule.mem_top v hvW
    have hMu_eq : Mu.mulVec v = u := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j₀ fun j hjj₀ ↦ by simp [Mu, hjj₀]]
      simp [Mu, mul_assoc, inv_mul_cancel₀ hvj₀]
    rwa [hMu_eq] at hMu_mem

/-- **Schur's lemma** (`\label{lem:tha_commutant_and_schur}`): over an algebraically closed field
$k$, every irreducible representation $\rho : H \to \mathrm{GL}_n(k)$ has scalar centralizer. -/
theorem IsIrreducibleMatrixRep.hasScalarCentralizer_of_isAlgClosed [IsAlgClosed k]
    {ρ : H →* GeneralLinearGroup n k} (hρ : IsIrreducibleMatrixRep ρ) :
    HasScalarCentralizer ρ := by
  obtain ⟨hn, hirr⟩ := hρ
  rw [hasScalarCentralizer_iff]
  intro C hC
  have hdeg_pos : 0 < C.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim]
    exact Fintype.card_pos
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root C.charpoly
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos))
  have hdet : (Matrix.scalar n c - C).det = 0 := by
    rw [← Matrix.eval_charpoly C c]
    exact hc
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let W : Submodule k (n → k) := LinearMap.ker (Matrix.mulVecLin (Matrix.scalar n c - C))
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hmem : v₀ ∈ (⊥ : Submodule k (n → k)) := hbot ▸ hv₀_ker
    rw [Submodule.mem_bot] at hmem
    exact hv₀_ne hmem
  have hW_inv : ∀ (h : H) (v : n → k), v ∈ W → (ρ h).val.mulVec v ∈ W := fun h v hv ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec]
    have hcomm : (Matrix.scalar n c - C) * (ρ h).val = (ρ h).val * (Matrix.scalar n c - C) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hC h, Matrix.scalar_comm c (Commute.all _)]
    rw [hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne_bot
  refine ⟨c, (sub_eq_zero.mp ?_).symm⟩
  ext i j
  have hej : Pi.single j (1 : k) ∈ W := hW_top ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hej
  exact congrFun hej i

end IrreducibilityAndCommutant

/-! ### 3. Thorne's adequacy condition, adequate subgroups, and adjoint trace splitting -/

section AdequacyAndSplitting
variable {G H n k : Type*} [Group G] [Group H] [DecidableEq n] [Fintype n] [Field k]

/-- **Thorne's adequacy condition** (`\label{def:tha_adequate_rep}`) on a representation
$\rho : H \to \mathrm{GL}_n(k)$ (Thorne 2012, Def. 2.3; Guralnick–Herzig–Taylor–Thorne 2012). -/
structure IsAdequateRep (ρ : H →* GeneralLinearGroup n k) : Prop where
  /-- Irreducibility of $\rho$ on $n \to k$. -/
  irreducible : IsIrreducibleMatrixRep ρ
  /-- Vanishing of additive group homomorphisms $H \to k$ ($H^1(H, k) = 0$). -/
  hom_subsingleton : Subsingleton (Additive H →+ k)
  /-- Vanishing of traceless adjoint first cohomology $H^1(H, \mathrm{ad}_0(\rho)) = 0$. -/
  tracelessAdjointH1_subsingleton :
    Subsingleton (NumberTheory.FirstCohomology H (tracelessAdjointSubmodule ρ))
  /-- Spanning of $M_n(k)$ over $k$ by the split-semisimple matrices in $\rho(H)$. -/
  semisimple_span_eq_top :
    Submodule.span k
      {M : Matrix n n k | ∃ h : H, IsSplitSemisimpleMatrix (ρ h).val ∧ M = (ρ h).val} = ⊤

/-- Bundled adequate subgroup $H \le G$ for $\rho_0 : G \to \mathrm{GL}_n(k)$
(`\label{def:tha_adequate_rep}`). -/
structure AdequateSubgroup (ρ₀ : G →* GeneralLinearGroup n k) where
  /-- The subgroup $H \le G$ on which $\rho_0$ is adequate. -/
  subgroup : Subgroup G
  /-- Proof that the restriction $\rho_0|_H$ satisfies Thorne's adequacy condition. -/
  isAdequate : IsAdequateRep (ρ₀.comp subgroup.subtype)

/-- Every adequate representation has scalar centralizer (`\label{prop:tha_adjoint_splitting}`). -/
theorem IsAdequateRep.hasScalarCentralizer
    {ρ : H →* GeneralLinearGroup n k} (hρ : IsAdequateRep ρ) : HasScalarCentralizer ρ :=
  hasScalarCentralizer_of_semisimpleSpan_eq_top hρ.semisimple_span_eq_top

/-- An ambient representation admitting an `AdequateSubgroup` has scalar centralizer
(`\label{prop:tha_adjoint_splitting}`). -/
theorem AdequateSubgroup.hasScalarCentralizer
    {ρ₀ : G →* GeneralLinearGroup n k} (A : AdequateSubgroup ρ₀) : HasScalarCentralizer ρ₀ := by
  rw [hasScalarCentralizer_iff]
  intro X hX
  exact (hasScalarCentralizer_iff.mp A.isAdequate.hasScalarCentralizer) X fun h ↦ hX h.1

/-- Adequacy implies Schlessinger's `(H_4)` on `deformationFunctor`
(`\label{prop:tha_adjoint_splitting}`). -/
theorem satisfiesH4_deformationFunctor_of_isAdequateRep {Λ : Type*} [CommRing Λ] [Algebra Λ k]
    {ρ : H →* GeneralLinearGroup n k} (hρ : IsAdequateRep ρ) :
    SatisfiesH4 (deformationFunctor (Λ := Λ) ρ) :=
  satisfiesH4_deformationFunctor_of_hasScalarCentralizer hρ.hasScalarCentralizer

/-- When `(Fintype.card n : k) ≠ 0`, trace projection gives a $k$-linear isomorphism
$\mathrm{Ad}(\rho) \simeq_k k \times \mathrm{ad}_0(\rho)$ (`\label{prop:tha_adjoint_splitting}`). -/
@[expose] noncomputable def adjointTraceSplittingLinearEquiv
    (ρ : H →* GeneralLinearGroup n k) (hn : (Fintype.card n : k) ≠ 0) :
    AdjointModule ρ ≃ₗ[k] k × tracelessAdjointSubmodule ρ where
  toFun x :=
    (x.toMatrix.trace,
      ⟨⟨x.toMatrix - ((Fintype.card n : k)⁻¹ * x.toMatrix.trace) • (1 : Matrix n n k)⟩, by
        have htr1 : (1 : Matrix n n k).trace = (Fintype.card n : k) := by simp [Matrix.trace]
        rw [mem_tracelessAdjointSubmodule_iff, AdjointModule.toMatrix_ofMatrix, Matrix.trace_sub,
          Matrix.trace_smul, htr1, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hn, one_mul,
          sub_self]⟩)
  invFun p := ⟨((Fintype.card n : k)⁻¹ * p.1) • (1 : Matrix n n k) + p.2.1.toMatrix⟩
  map_add' x y := by
    refine Prod.ext (Matrix.trace_add x.toMatrix y.toMatrix) (Subtype.ext (AdjointModule.ext ?_))
    change (x + y).toMatrix - ((Fintype.card n : k)⁻¹ * (x + y).toMatrix.trace) • 1 =
      (x.toMatrix - ((Fintype.card n : k)⁻¹ * x.toMatrix.trace) • 1) +
        (y.toMatrix - ((Fintype.card n : k)⁻¹ * y.toMatrix.trace) • 1)
    rw [AdjointModule.toMatrix_add, Matrix.trace_add, mul_add, add_smul]
    abel
  map_smul' c x := by
    refine Prod.ext ?_ (Subtype.ext (AdjointModule.ext ?_))
    · change (c • x).toMatrix.trace = c • x.toMatrix.trace
      rw [AdjointModule.toMatrix_smul, Matrix.trace_smul]
    · change (c • x).toMatrix - ((Fintype.card n : k)⁻¹ * (c • x).toMatrix.trace) • 1 =
        c • (x.toMatrix - ((Fintype.card n : k)⁻¹ * x.toMatrix.trace) • 1)
      rw [AdjointModule.toMatrix_smul, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
      congr 2
      ring
  left_inv x := AdjointModule.ext <| by
    change ((Fintype.card n : k)⁻¹ * x.toMatrix.trace) • 1 +
      (x.toMatrix - ((Fintype.card n : k)⁻¹ * x.toMatrix.trace) • 1) = x.toMatrix
    abel
  right_inv p := by
    have htr1 : (1 : Matrix n n k).trace = (Fintype.card n : k) := by simp [Matrix.trace]
    have hy : p.2.1.toMatrix.trace = 0 := mem_tracelessAdjointSubmodule_iff.mp p.2.2
    have htr : (((Fintype.card n : k)⁻¹ * p.1) • (1 : Matrix n n k) + p.2.1.toMatrix).trace =
        p.1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, htr1, hy, add_zero, smul_eq_mul, mul_right_comm,
        inv_mul_cancel₀ hn, one_mul]
    refine Prod.ext htr (Subtype.ext (AdjointModule.ext ?_))
    change (((Fintype.card n : k)⁻¹ * p.1) • 1 + p.2.1.toMatrix) -
        ((Fintype.card n : k)⁻¹ *
          (((Fintype.card n : k)⁻¹ * p.1) • (1 : Matrix n n k) + p.2.1.toMatrix).trace) • 1 =
        p.2.1.toMatrix
    rw [htr]
    abel

/-- $H$-equivariance of `adjointTraceSplittingLinearEquiv`
(`\label{prop:tha_adjoint_splitting}`). -/
theorem adjointTraceSplittingLinearEquiv_smul
    (ρ : H →* GeneralLinearGroup n k) (hn : (Fintype.card n : k) ≠ 0)
    (h : H) (x : AdjointModule ρ) :
    adjointTraceSplittingLinearEquiv ρ hn (h • x) =
      ((adjointTraceSplittingLinearEquiv ρ hn x).1,
        h • (adjointTraceSplittingLinearEquiv ρ hn x).2) := by
  refine Prod.ext (AdjointModule.trace_toMatrix_smul h x) (Subtype.ext (AdjointModule.ext ?_))
  change (h • x).toMatrix - ((Fintype.card n : k)⁻¹ * (h • x).toMatrix.trace) • 1 =
    (ρ h).val * (x.toMatrix - ((Fintype.card n : k)⁻¹ * x.toMatrix.trace) • 1) * (ρ h)⁻¹.val
  rw [AdjointModule.trace_toMatrix_smul, AdjointModule.smul_toMatrix, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]

/-- Cocycle-level trace splitting `Z¹(H, Ad(ρ)) ≃ₗ[k] (Additive H →+ k) × Z¹(H, ad₀(ρ))` when
`(Fintype.card n : k) ≠ 0` (`\label{prop:tha_adjoint_splitting}`). -/
@[expose] noncomputable def adjointCocycleSplittingLinearEquiv
    (ρ : H →* GeneralLinearGroup n k) (hn : (Fintype.card n : k) ≠ 0) :
    NumberTheory.oneCocycleSubmodule k H (AdjointModule ρ) ≃ₗ[k]
      (Additive H →+ k) ×
        NumberTheory.oneCocycleSubmodule k H (tracelessAdjointSubmodule ρ) where
  toFun z :=
    ( { toFun := fun g ↦ (z.1 (Additive.toMul g)).toMatrix.trace
        map_zero' := by
          change (z.1 (1 : H)).toMatrix.trace = 0
          rw [z.2.map_one, AdjointModule.toMatrix_zero, Matrix.trace_zero]
        map_add' := fun g₁ g₂ ↦ by
          change (z.1 (Additive.toMul g₁ * Additive.toMul g₂)).toMatrix.trace = _
          rw [z.2 (Additive.toMul g₁) (Additive.toMul g₂), AdjointModule.toMatrix_add,
            Matrix.trace_add, AdjointModule.trace_toMatrix_smul] },
      ⟨fun h ↦ (adjointTraceSplittingLinearEquiv ρ hn (z.1 h)).2, fun h₁ h₂ ↦ by
        have hz := congrArg (fun x ↦ (adjointTraceSplittingLinearEquiv ρ hn x).2) (z.2 h₁ h₂)
        rwa [map_add, Prod.snd_add, adjointTraceSplittingLinearEquiv_smul] at hz⟩ )
  invFun p :=
    ⟨fun h ↦ (adjointTraceSplittingLinearEquiv ρ hn).symm (p.1 (Additive.ofMul h), p.2.1 h),
      fun h₁ h₂ ↦ AdjointModule.ext <| by
        have hφ : p.1 (Additive.ofMul (h₁ * h₂)) =
            p.1 (Additive.ofMul h₁) + p.1 (Additive.ofMul h₂) := by rw [ofMul_mul, map_add]
        have hw : (p.2.1 (h₁ * h₂)).1.toMatrix = (p.2.1 h₁).1.toMatrix +
            (ρ h₁).val * (p.2.1 h₂).1.toMatrix * (ρ h₁)⁻¹.val :=
          congrArg (fun u : tracelessAdjointSubmodule ρ ↦ u.1.toMatrix) (p.2.2 h₁ h₂)
        change ((Fintype.card n : k)⁻¹ * p.1 (Additive.ofMul (h₁ * h₂))) • 1 +
            (p.2.1 (h₁ * h₂)).1.toMatrix =
          (((Fintype.card n : k)⁻¹ * p.1 (Additive.ofMul h₁)) • 1 + (p.2.1 h₁).1.toMatrix) +
          (ρ h₁).val * (((Fintype.card n : k)⁻¹ * p.1 (Additive.ofMul h₂)) • 1 +
            (p.2.1 h₂).1.toMatrix) * (ρ h₁)⁻¹.val
        rw [hφ, hw, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Units.mul_inv, mul_add, add_smul]
        abel⟩
  map_add' z₁ z₂ := Prod.ext (AddMonoidHom.ext fun _ ↦ Matrix.trace_add _ _)
    (Subtype.ext (funext fun h ↦
      congrArg Prod.snd (map_add (adjointTraceSplittingLinearEquiv ρ hn) (z₁.1 h) (z₂.1 h))))
  map_smul' c z := Prod.ext (AddMonoidHom.ext fun _ ↦ Matrix.trace_smul c _)
    (Subtype.ext (funext fun h ↦
      congrArg Prod.snd (map_smul (adjointTraceSplittingLinearEquiv ρ hn) c (z.1 h))))
  left_inv z := Subtype.ext <| funext fun h ↦
    (adjointTraceSplittingLinearEquiv ρ hn).symm_apply_apply (z.1 h)
  right_inv p := Prod.ext
    (AddMonoidHom.ext fun g ↦ congrArg Prod.fst
      ((adjointTraceSplittingLinearEquiv ρ hn).apply_symm_apply (p.1 g, p.2.1 (Additive.toMul g))))
    (Subtype.ext (funext fun h ↦ congrArg Prod.snd
      ((adjointTraceSplittingLinearEquiv ρ hn).apply_symm_apply (p.1 (Additive.ofMul h), p.2.1 h))))

/-- When `(Fintype.card n : k) ≠ 0`, trace projection induces a $k$-linear isomorphism
$H^1(H, \mathrm{Ad}(\rho)) \simeq_k \mathrm{Hom}(H, (k, +)) \times H^1(H, \mathrm{ad}_0(\rho))$
(`\label{prop:tha_adjoint_splitting}`). -/
@[expose] noncomputable def adjointH1SplittingLinearEquiv
    (ρ : H →* GeneralLinearGroup n k) (hn : (Fintype.card n : k) ≠ 0) :
    NumberTheory.FirstCohomology H (AdjointModule ρ) ≃ₗ[k]
      (Additive H →+ k) × NumberTheory.FirstCohomology H (tracelessAdjointSubmodule ρ) := by
  let proj : NumberTheory.oneCocycleSubmodule k H (AdjointModule ρ) →ₗ[k]
      (Additive H →+ k) × NumberTheory.FirstCohomology H (tracelessAdjointSubmodule ρ) :=
    (LinearMap.id.prodMap
      (NumberTheory.firstCohomologyLinearMk k H (tracelessAdjointSubmodule ρ))).comp
      (adjointCocycleSplittingLinearEquiv ρ hn).toLinearMap
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨φ, η⟩
    obtain ⟨w, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
      (R := k) (G := H) (M := tracelessAdjointSubmodule ρ) η
    refine ⟨(adjointCocycleSplittingLinearEquiv ρ hn).symm (φ, w), ?_⟩
    simp [proj]
  have hker_eq : LinearMap.ker (NumberTheory.firstCohomologyLinearMk k H (AdjointModule ρ)) =
      LinearMap.ker proj := by
    ext z
    rw [NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
      NumberTheory.mem_oneCoboundarySubmodule_iff, LinearMap.mem_ker]
    constructor
    · rintro ⟨X, hX⟩
      refine Prod.ext (AddMonoidHom.ext fun g ↦ ?_) ?_
      · change (z.1 (Additive.toMul g)).toMatrix.trace = 0
        have hg : NumberTheory.principalOneCoboundary H X (Additive.toMul g) =
            z.1 (Additive.toMul g) := congrFun hX (Additive.toMul g)
        rw [← hg, NumberTheory.principalOneCoboundary_apply, AdjointModule.toMatrix_sub,
          Matrix.trace_sub, AdjointModule.trace_toMatrix_smul, sub_self]
      · change NumberTheory.firstCohomologyLinearMk k H (tracelessAdjointSubmodule ρ) _ = 0
        rw [← LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
          NumberTheory.mem_oneCoboundarySubmodule_iff]
        refine ⟨(adjointTraceSplittingLinearEquiv ρ hn X).2, funext fun h ↦ ?_⟩
        rw [NumberTheory.principalOneCoboundary_apply]
        have hXh : h • X - X = z.1 h := by
          rw [← NumberTheory.principalOneCoboundary_apply]
          exact congrFun hX h
        have hsplit := congrArg (fun u ↦ (adjointTraceSplittingLinearEquiv ρ hn u).2) hXh
        rwa [map_sub, Prod.snd_sub, adjointTraceSplittingLinearEquiv_smul] at hsplit
    · intro hproj0
      have hφ0 : (adjointCocycleSplittingLinearEquiv ρ hn z).1 = 0 := congrArg Prod.fst hproj0
      have hw0 : NumberTheory.firstCohomologyLinearMk k H (tracelessAdjointSubmodule ρ)
          (adjointCocycleSplittingLinearEquiv ρ hn z).2 = 0 := congrArg Prod.snd hproj0
      rw [← LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff] at hw0
      obtain ⟨Y, hY⟩ := hw0
      refine ⟨Y.1, funext fun h ↦ ?_⟩
      rw [NumberTheory.principalOneCoboundary_apply]
      have htr0 : (z.1 h).toMatrix.trace = 0 :=
        congrArg (fun ψ : Additive H →+ k ↦ ψ (Additive.ofMul h)) hφ0
      have hval : h • Y.1 - Y.1 = ((adjointTraceSplittingLinearEquiv ρ hn (z.1 h)).2).1 := by
        have hyh : NumberTheory.principalOneCoboundary H Y h =
            (adjointTraceSplittingLinearEquiv ρ hn (z.1 h)).2 := congrFun hY h
        rw [NumberTheory.principalOneCoboundary_apply] at hyh
        exact congrArg Subtype.val hyh
      rw [hval]
      apply AdjointModule.ext
      change (z.1 h).toMatrix - ((Fintype.card n : k)⁻¹ * (z.1 h).toMatrix.trace) • 1 =
        (z.1 h).toMatrix
      rw [htr0, mul_zero, zero_smul, sub_zero]
  exact
    ((NumberTheory.firstCohomologyLinearMk k H (AdjointModule ρ)).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker_eq).trans
        (proj.quotKerEquivOfSurjective hproj_surj))

/-- When `(Fintype.card n : k) ≠ 0`, $H^1(H, \mathrm{Ad}(\rho))$ vanishes iff both
$\mathrm{Hom}(H, (k, +))$ and $H^1(H, \mathrm{ad}_0(\rho))$ vanish
(`\label{prop:tha_adjoint_splitting}`). -/
theorem subsingleton_firstCohomology_adjointModule_iff
    (ρ : H →* GeneralLinearGroup n k) (hn : (Fintype.card n : k) ≠ 0) :
    Subsingleton (NumberTheory.FirstCohomology H (AdjointModule ρ)) ↔
      Subsingleton (Additive H →+ k) ∧
        Subsingleton (NumberTheory.FirstCohomology H (tracelessAdjointSubmodule ρ)) := by
  rw [(adjointH1SplittingLinearEquiv ρ hn).toEquiv.subsingleton_congr]
  constructor
  · intro hprod
    exact ⟨⟨fun φ₁ φ₂ ↦ congrArg Prod.fst (hprod.elim (φ₁, 0) (φ₂, 0))⟩,
      ⟨fun η₁ η₂ ↦ congrArg Prod.snd (hprod.elim (0, η₁) (0, η₂))⟩⟩
  · rintro ⟨_, _⟩
    infer_instance

end AdequacyAndSplitting

/-! ### 4. Matrix trace pairing nondegeneracy and Thorne's semisimple separation theorem -/

section TracePairingRing

/-- The $R$-bilinear matrix trace pairing $(X, Y) \mapsto \mathrm{tr}(X Y)$ on $M_n(R)$
(`\label{thm:tha_trace_separation}`). -/
@[expose] def matrixTracePairing (n R : Type*) [Fintype n] [CommRing R] :
    Matrix n n R →ₗ[R] Matrix n n R →ₗ[R] R where
  toFun X :=
    { toFun := fun Y ↦ (X * Y).trace
      map_add' := fun Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by
    change ((X₁ + X₂) * Y).trace = (X₁ * Y).trace + (X₂ * Y).trace
    rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' r X := LinearMap.ext fun Y ↦ by
    change ((r • X) * Y).trace = r • (X * Y).trace
    rw [Matrix.smul_mul, Matrix.trace_smul]

/-- Evaluation of `matrixTracePairing`. -/
@[simp, grind =] theorem matrixTracePairing_apply
    {n R : Type*} [Fintype n] [CommRing R] (X Y : Matrix n n R) :
    matrixTracePairing n R X Y = (X * Y).trace := rfl

/-- Trace against a left elementary matrix `Matrix.single i j c` extracts entry `Y j i`. -/
@[scoped simp] theorem trace_single_mul
    {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (i j : n) (c : R) (Y : Matrix n n R) :
    (Matrix.single i j c * Y).trace = c * Y j i := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_eq_single i fun r hri ↦ ?_, Matrix.mul_apply,
    Fintype.sum_eq_single j fun l hlj ↦ ?_]
  · simp
  · have h0 : Matrix.single i j c i l = 0 := by simp [Matrix.single, Ne.symm hlj]
    rw [h0, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 : Matrix.single i j c r l = 0 := by simp [Matrix.single, Ne.symm hri]
    rw [h0, zero_mul]

/-- Trace against a right elementary matrix `Matrix.single i j c` extracts entry `X j i`. -/
@[scoped simp] theorem trace_mul_single
    {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (X : Matrix n n R) (i j : n) (c : R) :
    (X * Matrix.single i j c).trace = X j i * c := by
  rw [Matrix.trace_mul_comm, trace_single_mul, mul_comm]

/-- Left nondegeneracy of `matrixTracePairing` (`\label{thm:tha_trace_separation}`). -/
theorem separatingLeft_matrixTracePairing (n R : Type*) [Fintype n] [CommRing R] :
    (matrixTracePairing n R).SeparatingLeft := fun X hX ↦ Matrix.ext fun i j ↦ by
  classical
  have hij := hX (Matrix.single j i (1 : R))
  rwa [matrixTracePairing_apply, trace_mul_single, mul_one] at hij

/-- Right nondegeneracy of `matrixTracePairing` (`\label{thm:tha_trace_separation}`). -/
theorem separatingRight_matrixTracePairing (n R : Type*) [Fintype n] [CommRing R] :
    (matrixTracePairing n R).SeparatingRight := fun Y hY ↦ Matrix.ext fun i j ↦ by
  classical
  have hij := hY (Matrix.single j i (1 : R))
  rwa [matrixTracePairing_apply, trace_single_mul, one_mul] at hij
end TracePairingRing

/-- **Thorne's semisimple eigenvalue-projection separation theorem** (Thorne 2012, Lemma 2.4;
Clozel–Harris–Taylor 2008, Lemma 2.5.2; `\label{thm:tha_trace_separation}`). -/
theorem exists_semisimple_trace_ne_zero_of_isAdequateRep
    {H n k : Type*} [Group H] [DecidableEq n] [Fintype n] [Field k]
    {ρ : H →* GeneralLinearGroup n k} (hρ : IsAdequateRep ρ)
    {Ψ : Matrix n n k} (hΨ : Ψ ≠ 0) :
    ∃ (h : H) (P : GeneralLinearGroup n k) (d : n → k) (i : n),
      IsSplitSemisimpleMatrix (ρ h).val ∧
      ((ρ h).val * Ψ).trace ≠ 0 ∧
      (ρ h).val = P⁻¹.val * Matrix.diagonal d * P.val ∧
      basisIdempotent P i ^ 2 = basisIdempotent P i ∧
      (∑ j : n, basisIdempotent P j) = 1 ∧
      (ρ h).val * basisIdempotent P i = d i • basisIdempotent P i ∧
      (basisIdempotent P i * Ψ).trace ≠ 0 := by
  have hex_h : ∃ h : H, IsSplitSemisimpleMatrix (ρ h).val ∧ ((ρ h).val * Ψ).trace ≠ 0 := by
    by_contra hall
    push Not at hall
    let f : Matrix n n k →ₗ[k] k := (matrixTracePairing n k).flip Ψ
    have hle : (⊤ : Submodule k (Matrix n n k)) ≤ LinearMap.ker f := by
      rw [← hρ.semisimple_span_eq_top]
      refine Submodule.span_le.mpr ?_
      rintro M ⟨h, hss, rfl⟩
      exact hall h hss
    exact hΨ (separatingRight_matrixTracePairing n k Ψ fun _ ↦ hle Submodule.mem_top)
  obtain ⟨h, ⟨P, d, hPd⟩, htr_ne⟩ := hex_h
  have hρh_eq : (ρ h).val = P⁻¹.val * Matrix.diagonal d * P.val := by
    calc
      (ρ h).val = 1 * (ρ h).val * 1 := by simp
      _ = (P⁻¹.val * P.val) * (ρ h).val * (P⁻¹.val * P.val) := by rw [Units.inv_mul]
      _ = P⁻¹.val * (P.val * (ρ h).val * P⁻¹.val) * P.val := by simp only [Matrix.mul_assoc]
      _ = P⁻¹.val * Matrix.diagonal d * P.val := by rw [hPd]
  have hsum_tr : ((ρ h).val * Ψ).trace = ∑ j : n, d j * (basisIdempotent P j * Ψ).trace := by
    rw [hρh_eq, ← sum_smul_basisIdempotent P d, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hex_i : ∃ i : n, (basisIdempotent P i * Ψ).trace ≠ 0 := by
    by_contra hall_i
    push Not at hall_i
    refine htr_ne ?_
    rw [hsum_tr]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hall_i j, mul_zero]
  obtain ⟨i, hi_ne⟩ := hex_i
  refine ⟨h, P, d, i, ⟨P, d, hPd⟩, htr_ne, hρh_eq, basisIdempotent_sq P i,
    sum_basisIdempotent P, ?_, hi_ne⟩
  rw [hρh_eq, conj_diagonal_mul_basisIdempotent]

/-! ### 5. Maschke–Schur coprime cohomology vanishing and sufficient criterion for adequacy -/

section MaschkeSchur

/-- **Maschke–Schur averaging theorem for first group cohomology**
(`\label{thm:tha_maschke_schur_criterion}`): if `IsUnit (Fintype.card H : R)`, then
`NumberTheory.FirstCohomology H M` is `Subsingleton`. -/
theorem subsingleton_firstCohomology_of_isUnit_card
    {R H M : Type*} [Ring R] [Group H] [Fintype H] [AddCommGroup M] [Module R M]
    [DistribMulAction H M] [SMulCommClass H R M] (hcard : IsUnit (Fintype.card H : R)) :
    Subsingleton (NumberTheory.FirstCohomology H M) := by
  let u : Rˣ := hcard.unit
  have hu_mul : (↑u⁻¹ : R) * (Fintype.card H : R) = 1 := by
    rw [← IsUnit.unit_spec hcard, Units.inv_mul]
  refine ⟨fun ξ₁ ξ₂ ↦ ?_⟩
  have hzero : ∀ ξ : NumberTheory.FirstCohomology H M, ξ = 0 := fun ξ ↦ by
    obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyMk_surjective (G := H) (M := M) ξ
    rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
    let m₀ : M := -((↑u⁻¹ : R) • ∑ x : H, z.1 x)
    refine ⟨m₀, fun g ↦ ?_⟩
    have hshift : (∑ x : H, z.1 (g * x)) = ∑ x : H, z.1 x :=
      Fintype.sum_equiv (Equiv.mulLeft g) (fun x ↦ z.1 (g * x)) (fun y ↦ z.1 y) (fun _ ↦ rfl)
    have hsum_diff : (∑ x : H, g • z.1 x) - (∑ x : H, z.1 x) =
        -((Fintype.card H : R) • z.1 g) := by
      have hcoc : (∑ x : H, g • z.1 x) = (∑ x : H, z.1 (g * x)) - ∑ _x : H, z.1 g := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ eq_sub_of_add_eq' (z.2 g x).symm
      rw [hcoc, hshift, sub_right_comm, sub_self, zero_sub, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul R (Fintype.card H) (z.1 g)]
    have hg_sum : g • ((↑u⁻¹ : R) • ∑ x : H, z.1 x) = (↑u⁻¹ : R) • ∑ x : H, g • z.1 x := by
      rw [smul_comm g (↑u⁻¹ : R), Finset.smul_sum]
    have hgm₀ : g • m₀ - m₀ = -((↑u⁻¹ : R) • ((∑ x : H, g • z.1 x) - ∑ x : H, z.1 x)) := by
      change g • -((↑u⁻¹ : R) • ∑ x : H, z.1 x) - -((↑u⁻¹ : R) • ∑ x : H, z.1 x) = _
      rw [smul_neg, hg_sum, smul_sub]
      abel
    rw [hgm₀, hsum_diff, smul_neg, neg_neg, smul_smul, hu_mul, one_smul]
  exact (hzero ξ₁).trans (hzero ξ₂).symm

/-- When `IsUnit (Fintype.card H : R)`, every additive homomorphism `Additive H →+ R` vanishes
(`\label{thm:tha_maschke_schur_criterion}`). -/
theorem subsingleton_addMonoidHom_of_isUnit_card
    {R H : Type*} [Ring R] [Group H] [Fintype H] (hcard : IsUnit (Fintype.card H : R)) :
    Subsingleton (Additive H →+ R) := by
  let u : Rˣ := hcard.unit
  have hu_mul : (↑u⁻¹ : R) * (Fintype.card H : R) = 1 := by
    rw [← IsUnit.unit_spec hcard, Units.inv_mul]
  refine ⟨fun φ₁ φ₂ ↦ AddMonoidHom.ext fun g ↦ ?_⟩
  have hzero : ∀ φ : Additive H →+ R, φ g = 0 := fun φ ↦ by
    have hpow : Fintype.card H • g = 0 := by
      change Additive.ofMul ((Additive.toMul g) ^ Fintype.card H) = 0
      rw [pow_card_eq_one, ofMul_one]
    have hφpow : (Fintype.card H : R) * φ g = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, hpow, map_zero]
    calc
      φ g = ((↑u⁻¹ : R) * (Fintype.card H : R)) * φ g := by rw [hu_mul, one_mul]
      _ = (↑u⁻¹ : R) * ((Fintype.card H : R) * φ g) := mul_assoc _ _ _
      _ = 0 := by rw [hφpow, mul_zero]
  exact (hzero φ₁).trans (hzero φ₂).symm

/-- **Sufficient criterion for Thorne adequacy in coprime group order**
(`\label{thm:tha_maschke_schur_criterion}`). -/
theorem isAdequateRep_of_coprime_card_and_semisimple_span
    {H n k : Type*} [Group H] [Fintype H] [DecidableEq n] [Fintype n] [Field k] [Nonempty n]
    {ρ : H →* GeneralLinearGroup n k} (hcard : IsUnit (Fintype.card H : k))
    (hspan : Submodule.span k
      {M : Matrix n n k | ∃ h : H, IsSplitSemisimpleMatrix (ρ h).val ∧ M = (ρ h).val} = ⊤) :
    IsAdequateRep ρ where
  irreducible := isIrreducibleMatrixRep_of_semisimpleSpan_eq_top hspan
  hom_subsingleton := subsingleton_addMonoidHom_of_isUnit_card (R := k) hcard
  tracelessAdjointH1_subsingleton :=
    subsingleton_firstCohomology_of_isUnit_card (R := k) (M := tracelessAdjointSubmodule ρ) hcard
  semisimple_span_eq_top := hspan

end MaschkeSchur

/-! ### 6. Concrete adequacy witnesses ($|H| = 1$ and $D_8 \le \mathrm{GL}_2(\mathbb{F}_5)$) and
sharpness counterexamples -/

section WitnessesAndSharpness

private theorem fin_one_span_eq_top {H k : Type*} [Group H] [Field k]
    (ρ : H →* GeneralLinearGroup (Fin 1) k) :
    Submodule.span k
      {M : Matrix (Fin 1) (Fin 1) k |
        ∃ h : H, IsSplitSemisimpleMatrix (ρ h).val ∧ M = (ρ h).val} = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have hM : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) k) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hM]
  refine Submodule.smul_mem _ (M 0 0) (Submodule.subset_span ⟨1, ?_, ?_⟩)
  · rw [map_one]
    exact isSplitSemisimpleMatrix_one
  · rw [map_one, Units.val_one]

/-- **Producer 1**: Over any field $k$, `1 : Unit →* GL (Fin 1) k` satisfies `IsAdequateRep`
(`\label{thm:tha_small_image_and_sharpness}`). -/
theorem isAdequateRep_unit_fin_one (k : Type*) [Field k] :
    IsAdequateRep (1 : Unit →* GeneralLinearGroup (Fin 1) k) :=
  isAdequateRep_of_coprime_card_and_semisimple_span (by simp) (fin_one_span_eq_top _)

/-- **Producer 1 (`IsIrreducibleMatrixRep`)**: `1 : Unit →* GL (Fin 1) k` is irreducible
(`\label{thm:tha_small_image_and_sharpness}`). -/
theorem isIrreducibleMatrixRep_unit_fin_one (k : Type*) [Field k] :
    IsIrreducibleMatrixRep (1 : Unit →* GeneralLinearGroup (Fin 1) k) :=
  (isAdequateRep_unit_fin_one k).irreducible

/-- Rank-one adequate subgroup witness for `AdequateSubgroup` over any field $k$
(`\label{thm:tha_small_image_and_sharpness}`). -/
@[expose] def unitAdequateSubgroup (k : Type*) [Field k] :
    AdequateSubgroup (1 : Unit →* GeneralLinearGroup (Fin 1) k) where
  subgroup := ⊤
  isAdequate := by
    let _ : Fintype (⊤ : Subgroup Unit) := Fintype.ofFinite (⊤ : Subgroup Unit)
    have hcard1 : Fintype.card (⊤ : Subgroup Unit) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨(), trivial⟩, fun ⟨u, _⟩ ↦ Subtype.ext (Subsingleton.elim u ())⟩
    have hunit : IsUnit (Fintype.card (⊤ : Subgroup Unit) : k) := by
      rw [hcard1, Nat.cast_one]
      exact isUnit_one
    exact isAdequateRep_of_coprime_card_and_semisimple_span hunit (fin_one_span_eq_top _)

/-- Primality witness `Fact (Nat.Prime 5)` for $\mathbb{F}_5 = \mathrm{ZMod}\,5$. -/
theorem factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
attribute [local instance] factPrimeFive
/-- Diagonal reflection generator $D = \mathrm{diag}(1, 4) \in \mathrm{GL}_2(\mathbb{F}_5)$. -/
@[expose] def dihedralGenD : GeneralLinearGroup (Fin 2) (ZMod 5) where
  val := Matrix.of ![![(1 : ZMod 5), 0], ![0, 4]]
  inv := Matrix.of ![![(1 : ZMod 5), 0], ![0, 4]]
  val_inv := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  inv_val := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
    rfl

/-- Coordinate swap generator $S = \begin{psmallmatrix} 0 & 1 \\ 1 & 0 \end{psmallmatrix} \in
\mathrm{GL}_2(\mathbb{F}_5)$. -/
@[expose] def dihedralGenS : GeneralLinearGroup (Fin 2) (ZMod 5) where
  val := Matrix.of ![![(0 : ZMod 5), 1], ![1, 0]]
  inv := Matrix.of ![![(0 : ZMod 5), 1], ![1, 0]]
  val_inv := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Order-$4$ generator $J = S D \in \mathrm{GL}_2(\mathbb{F}_5)$, split semisimple over
$\mathbb{F}_5$. -/
@[expose] def dihedralGenJ : GeneralLinearGroup (Fin 2) (ZMod 5) := dihedralGenS * dihedralGenD

private def dihedralEntries : Fin 8 → ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5
  | 0 => (1, 0, 0, 1)
  | 1 => (1, 0, 0, 4)
  | 2 => (0, 1, 1, 0)
  | 3 => (0, 4, 1, 0)
  | 4 => (4, 0, 0, 4)
  | 5 => (4, 0, 0, 1)
  | 6 => (0, 4, 4, 0)
  | 7 => (0, 1, 4, 0)

private def dihedralElem : Fin 8 → GeneralLinearGroup (Fin 2) (ZMod 5)
  | 0 => 1
  | 1 => dihedralGenD
  | 2 => dihedralGenS
  | 3 => dihedralGenJ
  | 4 => dihedralGenJ * dihedralGenJ
  | 5 => (dihedralGenJ * dihedralGenJ) * dihedralGenD
  | 6 => (dihedralGenJ * dihedralGenJ) * dihedralGenS
  | 7 => dihedralGenD * dihedralGenS

private theorem matToTuple_dihedralElem (i : Fin 8) :
    matToTuple (dihedralElem i).val = dihedralEntries i := by
  have hD : matToTuple dihedralGenD.val = (1, 0, 0, 4) := rfl
  have hS : matToTuple dihedralGenS.val = (0, 1, 1, 0) := rfl
  fin_cases i
  all_goals
    simp only [dihedralElem, dihedralGenJ, Units.val_one, Units.val_mul, matToTuple_one,
      matToTuple_mul, hD, hS]
  all_goals rfl

private def dihedralMulIdx : Fin 8 → Fin 8 → Fin 8
  | 0, j => j
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 7 | 1, 3 => 6
  | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 3 | 1, 7 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 5 | 3, 3 => 4
  | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 1 | 3, 7 => 0
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7
  | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 3 | 5, 3 => 2
  | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 7 | 5, 7 => 6
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5
  | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 1 | 7, 3 => 0
  | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 5 | 7, 7 => 4

private def dihedralInvIdx : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 7
  | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 3

private def dihedralEntryIdx (t : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Fin 8 :=
  match (t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.val) with
  | (1, 0, 0, 1) => 0 | (1, 0, 0, 4) => 1 | (0, 1, 1, 0) => 2 | (0, 4, 1, 0) => 3
  | (4, 0, 0, 4) => 4 | (4, 0, 0, 1) => 5 | (0, 4, 4, 0) => 6 | _ => 7

private theorem dihedralElem_injective : Function.Injective dihedralElem := fun i j h ↦ by
  have hleft : Function.LeftInverse dihedralEntryIdx dihedralEntries := fun k ↦ by
    fin_cases k <;> rfl
  exact hleft.injective (by rw [← matToTuple_dihedralElem, ← matToTuple_dihedralElem, h])

private theorem dihedralEntries_mul_closed :
    ∀ i j : Fin 8, ∃ l : Fin 8,
      tupleMul (dihedralEntries i) (dihedralEntries j) = dihedralEntries l := fun i j ↦
  ⟨dihedralMulIdx i j, by fin_cases i <;> fin_cases j <;> rfl⟩

private theorem dihedralEntries_inv_closed :
    ∀ i : Fin 8, ∃ l : Fin 8,
      tupleMul (dihedralEntries i) (dihedralEntries l) = (1, 0, 0, 1) := fun i ↦
  ⟨dihedralInvIdx i, by fin_cases i <;> rfl⟩

/-- **Thorne small-image dihedral subgroup** $D_8 = \langle D, S \rangle \le
\mathrm{GL}_2(\mathbb{F}_5)$ of order $8$ (`\label{thm:tha_small_image_and_sharpness}`). -/
@[expose] def dihedralSubgroupModFive : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 5)) :=
  Subgroup.closure {dihedralGenD, dihedralGenS}

private theorem mem_dihedralSubgroupModFive_iff (g : GeneralLinearGroup (Fin 2) (ZMod 5)) :
    g ∈ dihedralSubgroupModFive ↔ g ∈ Set.range dihedralElem := by
  let Hrange : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 5)) :=
    { carrier := Set.range dihedralElem
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        obtain ⟨l, hl⟩ := dihedralEntries_mul_closed i j
        refine ⟨l, Units.ext (matToTuple_injective ?_)⟩
        rw [matToTuple_dihedralElem, Units.val_mul, matToTuple_mul, matToTuple_dihedralElem,
          matToTuple_dihedralElem, hl.symm]
      inv_mem' := by
        rintro _ ⟨i, rfl⟩
        obtain ⟨l, hl⟩ := dihedralEntries_inv_closed i
        refine ⟨l, (inv_eq_of_mul_eq_one_right (Units.ext (matToTuple_injective ?_))).symm⟩
        rw [Units.val_mul, matToTuple_mul, matToTuple_dihedralElem, matToTuple_dihedralElem, hl,
          ← matToTuple_one]
        rfl }
  have hsub_eq : dihedralSubgroupModFive = Hrange := by
    refine le_antisymm ?_ ?_
    · rw [dihedralSubgroupModFive, Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · exact ⟨1, rfl⟩
      · rw [Set.mem_singleton_iff.mp hxS]
        exact ⟨2, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hD : dihedralGenD ∈ dihedralSubgroupModFive :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hS : dihedralGenS ∈ dihedralSubgroupModFive :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have hJ : dihedralGenJ ∈ dihedralSubgroupModFive := mul_mem hS hD
      have hJ2 : dihedralGenJ * dihedralGenJ ∈ dihedralSubgroupModFive := mul_mem hJ hJ
      fin_cases i
      · exact one_mem _
      · exact hD
      · exact hS
      · exact hJ
      · exact hJ2
      · exact mul_mem hJ2 hD
      · exact mul_mem hJ2 hS
      · exact mul_mem hD hS
  change g ∈ dihedralSubgroupModFive ↔ g ∈ Hrange
  rw [hsub_eq]

private noncomputable def dihedralSubgroupModFiveEquiv : Fin 8 ≃ dihedralSubgroupModFive :=
  (Equiv.ofInjective dihedralElem dihedralElem_injective).trans
    { toFun := fun x ↦ ⟨x.1, (mem_dihedralSubgroupModFive_iff x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_dihedralSubgroupModFive_iff x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact cardinality $|D_8| = 8$ inside $|\mathrm{GL}_2(\mathbb{F}_5)| = 480$
(`\label{thm:tha_small_image_and_sharpness}`). -/
theorem card_dihedralSubgroupModFive : Nat.card dihedralSubgroupModFive = 8 := by
  rw [← Nat.card_congr dihedralSubgroupModFiveEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem zmod5_basis_decomp :
    ∀ a b c d : ZMod 5,
      (a, b, c, d) =
        (3 * (a + d) * 1 + 3 * (a - d) * 1 + 3 * (c + b) * 0 + 3 * (c - b) * 0,
          3 * (a + d) * 0 + 3 * (a - d) * 0 + 3 * (c + b) * 1 + 3 * (c - b) * 4,
          3 * (a + d) * 0 + 3 * (a - d) * 0 + 3 * (c + b) * 1 + 3 * (c - b) * 1,
          3 * (a + d) * 1 + 3 * (a - d) * 4 + 3 * (c + b) * 0 + 3 * (c - b) * 0) :=
  fun a b c d ↦ by
    have h6 : (6 : ZMod 5) = 1 := rfl
    have h15 : (15 : ZMod 5) = 0 := rfl
    have h9 : (-9 : ZMod 5) = 1 := rfl
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · calc a = 6 * a := by rw [h6, one_mul]
        _ = _ := by ring
    · calc b = (-9) * b + 15 * c := by rw [h9, h15]; ring
        _ = _ := by ring
    · calc c = 6 * c := by rw [h6, one_mul]
        _ = _ := by ring
    · calc d = (-9) * d + 15 * a := by rw [h9, h15]; ring
        _ = _ := by ring

/-- **Producer 2**: The order-$8$ dihedral subgroup $D_8 \le \mathrm{GL}_2(\mathbb{F}_5)$ satisfies
`IsAdequateRep` (`\label{thm:tha_small_image_and_sharpness}`). -/
theorem isAdequateRep_dihedralSubgroupModFive :
    IsAdequateRep dihedralSubgroupModFive.subtype := by
  let _ : Fintype dihedralSubgroupModFive :=
    Fintype.ofEquiv (Fin 8) dihedralSubgroupModFiveEquiv
  have hcard8 : Fintype.card dihedralSubgroupModFive = 8 := by
    rw [Fintype.card_eq_nat_card, card_dihedralSubgroupModFive]
  have hcard_unit : IsUnit (Fintype.card dihedralSubgroupModFive : ZMod 5) := by
    rw [hcard8]
    exact isUnit_iff_ne_zero.mpr (fun h ↦ by cases h)
  refine isAdequateRep_of_coprime_card_and_semisimple_span hcard_unit ?_
  have hD_mem : dihedralGenD ∈ dihedralSubgroupModFive :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hS_mem : dihedralGenS ∈ dihedralSubgroupModFive :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hJ_mem : dihedralGenJ ∈ dihedralSubgroupModFive := mul_mem hS_mem hD_mem
  let PJ : GeneralLinearGroup (Fin 2) (ZMod 5) :=
    { val := Matrix.of ![![(1 : ZMod 5), 2], ![1, 3]]
      inv := Matrix.of ![![(3 : ZMod 5), 3], ![4, 1]]
      val_inv := mul_of_tupleMul_eq_one 1 2 1 3 3 3 4 1 rfl
      inv_val := mul_of_tupleMul_eq_one 3 3 4 1 1 2 1 3 rfl }
  have hD_ss : IsSplitSemisimpleMatrix dihedralGenD.val := by
    rw [show dihedralGenD.val = Matrix.diagonal ![(1 : ZMod 5), 4] from
      matrix_fin_two_ext rfl rfl rfl rfl]
    exact isSplitSemisimpleMatrix_diagonal ![(1 : ZMod 5), 4]
  have hS_ss : IsSplitSemisimpleMatrix dihedralGenS.val := by
    refine isSplitSemisimpleMatrix_of_sq_eq_one ?_
      (fun h ↦ by cases h)
    rw [sq]
    exact mul_of_tupleMul_eq_one 0 1 1 0 0 1 1 0 rfl
  have hJ_tup : matToTuple dihedralGenJ.val = (0, 4, 1, 0) := matToTuple_dihedralElem 3
  have hJ_ss : IsSplitSemisimpleMatrix dihedralGenJ.val := by
    refine ⟨PJ, ![(2 : ZMod 5), 3], matToTuple_injective ?_⟩
    have hPJ_tup : matToTuple PJ.val = (1, 2, 1, 3) := rfl
    have hPJinv_tup : matToTuple PJ⁻¹.val = (3, 3, 4, 1) := rfl
    have hdiag_tup : matToTuple (Matrix.diagonal ![(2 : ZMod 5), 3]) = (2, 0, 0, 3) := rfl
    rw [matToTuple_mul, matToTuple_mul, hPJ_tup, hJ_tup, hPJinv_tup, hdiag_tup]
    rfl
  let Sset : Set (Matrix (Fin 2) (Fin 2) (ZMod 5)) :=
    {M | ∃ h : dihedralSubgroupModFive,
      IsSplitSemisimpleMatrix (dihedralSubgroupModFive.subtype h).val ∧
      M = (dihedralSubgroupModFive.subtype h).val}
  rw [eq_top_iff]
  intro M _
  have hD_tup : matToTuple dihedralGenD.val = (1, 0, 0, 4) := rfl
  have hS_tup : matToTuple dihedralGenS.val = (0, 1, 1, 0) := rfl
  have hdecomp : M =
      ((3 : ZMod 5) * (M 0 0 + M 1 1)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) +
      ((3 : ZMod 5) * (M 0 0 - M 1 1)) • dihedralGenD.val +
      ((3 : ZMod 5) * (M 1 0 + M 0 1)) • dihedralGenS.val +
      ((3 : ZMod 5) * (M 1 0 - M 0 1)) • dihedralGenJ.val :=
    matToTuple_injective <| by
      rw [matToTuple_four_sum, matToTuple_one, hD_tup, hS_tup, hJ_tup]
      exact zmod5_basis_decomp (M 0 0) (M 0 1) (M 1 0) (M 1 1)
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _
      (Submodule.subset_span (s := Sset) ⟨1, isSplitSemisimpleMatrix_one, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (s := Sset) ⟨⟨_, hD_mem⟩, hD_ss, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (s := Sset) ⟨⟨_, hS_mem⟩, hS_ss, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (s := Sset) ⟨⟨_, hJ_mem⟩, hJ_ss, rfl⟩)

/-- **Producer 2 (`IsIrreducibleMatrixRep`)**: $D_8 \le \mathrm{GL}_2(\mathbb{F}_5)$ is irreducible
(`\label{thm:tha_small_image_and_sharpness}`). -/
theorem isIrreducibleMatrixRep_dihedralSubgroupModFive :
    IsIrreducibleMatrixRep dihedralSubgroupModFive.subtype :=
  isAdequateRep_dihedralSubgroupModFive.irreducible

/-- Small-image dihedral witness for `AdequateSubgroup` on $\mathrm{GL}_2(\mathbb{F}_5)$
(`\label{thm:tha_small_image_and_sharpness}`). -/
@[expose] def dihedralAdequateSubgroup :
    AdequateSubgroup (MonoidHom.id (GeneralLinearGroup (Fin 2) (ZMod 5))) where
  subgroup := dihedralSubgroupModFive
  isAdequate := isAdequateRep_dihedralSubgroupModFive

/-- **Sharpness counterexample 1**: Unipotent representation
$\rho_{\mathrm{unip}} : \mathbb{Z}/p\mathbb{Z} \to \mathrm{GL}_2(\mathbb{F}_p)$
(`\label{thm:tha_small_image_and_sharpness}`). -/
@[expose] def unipotentRep (p : ℕ) [Fact (Nat.Prime p)] :
    Multiplicative (ZMod p) →* GeneralLinearGroup (Fin 2) (ZMod p) where
  toFun g :=
    { val := Matrix.of ![![(1 : ZMod p), Multiplicative.toAdd g], ![0, 1]]
      inv := Matrix.of ![![(1 : ZMod p), -(Multiplicative.toAdd g)], ![0, 1]]
      val_inv := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i
        all_goals fin_cases j
        all_goals simp
      inv_val := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i
        all_goals fin_cases j
        all_goals simp }
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_mul' g₁ g₂ := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    all_goals fin_cases j
    all_goals simp [add_comm]

/-- In characteristic $p$, $\mathrm{Hom}(\mathbb{Z}/p\mathbb{Z}, \mathbb{F}_p) \neq 0$
(`\label{thm:tha_small_image_and_sharpness}`). -/
theorem not_subsingleton_hom_unipotentRep (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ Subsingleton (Additive (Multiplicative (ZMod p)) →+ ZMod p) := by
  intro hsub
  let φ : Additive (Multiplicative (ZMod p)) →+ ZMod p :=
    { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h1 := congrArg (fun ψ : Additive (Multiplicative (ZMod p)) →+ ZMod p ↦
    ψ (Additive.ofMul (Multiplicative.ofAdd 1))) (hsub.elim φ 0)
  change (1 : ZMod p) = 0 at h1
  exact one_ne_zero h1

/-- `semisimpleSpan (unipotentRep p)` is strictly smaller than $M_2(\mathbb{F}_p)$
(`\label{thm:tha_small_image_and_sharpness}`). -/
theorem semisimpleSpan_unipotentRep_ne_top (p : ℕ) [Fact (Nat.Prime p)] :
    semisimpleSpan (unipotentRep p) ≠ ⊤ := by
  intro htop
  let Sc : Submodule (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    { carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1],
        by simp [hA.2.2, hB.2.2]⟩
      smul_mem' := fun c {A} hA ↦ ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2]⟩ }
  have hle : semisimpleSpan (unipotentRep p) ≤ Sc := by
    refine Submodule.span_le.mpr ?_
    rintro M ⟨g, hss, rfl⟩
    let N : Matrix (Fin 2) (Fin 2) (ZMod p) := (unipotentRep p g).val - 1
    have hN_tup : matToTuple N = (0, Multiplicative.toAdd g, 0, 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      all_goals simp [N, matToTuple, unipotentRep]
    have hN_sq : N * N = 0 := matToTuple_injective <| by
      rw [matToTuple_mul, hN_tup]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      all_goals simp [tupleMul, matToTuple]
    rw [eq_one_of_sub_one_mul_self_eq_zero hN_sq hss]
    exact ⟨rfl, rfl, rfl⟩
  have h01 : Matrix.single (0 : Fin 2) 1 (1 : ZMod p) 0 1 = 0 :=
    (hle (htop ▸ Submodule.mem_top (x := Matrix.single (0 : Fin 2) 1 (1 : ZMod p)))).1
  rw [Matrix.single_apply_same] at h01
  exact one_ne_zero h01

/-- `unipotentRep p` is not adequate (`\label{thm:tha_small_image_and_sharpness}`). -/
theorem not_isAdequateRep_unipotentRep (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ IsAdequateRep (unipotentRep p) := fun h ↦
  semisimpleSpan_unipotentRep_ne_top p h.semisimple_span_eq_top

/-- **Sharpness counterexample 2**: Diagonal torus representation
$\rho_{\mathrm{diag}} : \mathbb{F}_5^\times \times \mathbb{F}_5^\times \to
\mathrm{GL}_2(\mathbb{F}_5)$ (`\label{thm:tha_small_image_and_sharpness}`). -/
@[expose] def diagonalRepModFive :
    (ZMod 5)ˣ × (ZMod 5)ˣ →* GeneralLinearGroup (Fin 2) (ZMod 5) where
  toFun p :=
    { val := Matrix.diagonal ![p.1.val, p.2.val]
      inv := Matrix.diagonal ![(p.1⁻¹).val, (p.2⁻¹).val]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
        fin_cases i
        · exact Units.mul_inv p.1
        · exact Units.mul_inv p.2
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
        fin_cases i
        · exact Units.inv_mul p.1
        · exact Units.inv_mul p.2 }
  map_one' := Units.ext <| by
    change Matrix.diagonal ![(1 : ZMod 5), 1] = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
    rw [← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    all_goals rfl
  map_mul' p q := Units.ext <| by
    change Matrix.diagonal ![(p.1 * q.1).val, (p.2 * q.2).val] =
      Matrix.diagonal ![p.1.val, p.2.val] * Matrix.diagonal ![q.1.val, q.2.val]
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    all_goals rfl

/-- `diagonalRepModFive` satisfies $H^1 = 0$ ($|H| = 16 \equiv 1 \pmod 5$) and consists entirely
of split-semisimple matrices (`\label{thm:tha_small_image_and_sharpness}`). -/
theorem subsingleton_h1_diagonalRepModFive :
    Subsingleton (Additive ((ZMod 5)ˣ × (ZMod 5)ˣ) →+ ZMod 5) ∧
    Subsingleton (NumberTheory.FirstCohomology ((ZMod 5)ˣ × (ZMod 5)ˣ)
      (tracelessAdjointSubmodule diagonalRepModFive)) ∧
    (∀ g : (ZMod 5)ˣ × (ZMod 5)ˣ, IsSplitSemisimpleMatrix (diagonalRepModFive g).val) := by
  have hcard_u : Fintype.card (ZMod 5)ˣ = 4 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_five]
  have hcard16 : Fintype.card ((ZMod 5)ˣ × (ZMod 5)ˣ) = 16 := by
    rw [Fintype.card_prod, hcard_u]
  have hcard : IsUnit (Fintype.card ((ZMod 5)ˣ × (ZMod 5)ˣ) : ZMod 5) := by
    rw [hcard16]
    exact isUnit_iff_ne_zero.mpr (fun h ↦ by cases h)
  exact ⟨subsingleton_addMonoidHom_of_isUnit_card (R := ZMod 5) hcard,
    subsingleton_firstCohomology_of_isUnit_card (R := ZMod 5) hcard,
    fun g ↦ isSplitSemisimpleMatrix_diagonal ![g.1.val, g.2.val]⟩

/-- `semisimpleSpan diagonalRepModFive` is strictly smaller than $M_2(\mathbb{F}_5)$ and pairs to
zero in trace against $E_{01} \neq 0$ (`\label{thm:tha_small_image_and_sharpness}`). -/
theorem semisimpleSpan_diagonalRepModFive_ne_top :
    semisimpleSpan diagonalRepModFive ≠ ⊤ ∧
      ∀ g : (ZMod 5)ˣ × (ZMod 5)ˣ,
        ((diagonalRepModFive g).val * Matrix.single (0 : Fin 2) 1 (1 : ZMod 5)).trace = 0 := by
  refine ⟨fun htop ↦ ?_, fun g ↦ ?_⟩
  · let DiagSub : Submodule (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5)) :=
      { carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
        zero_mem' := by simp
        add_mem' := fun {A B} hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
        smul_mem' := fun c {A} hA ↦ ⟨by simp [hA.1], by simp [hA.2]⟩ }
    have hle : semisimpleSpan diagonalRepModFive ≤ DiagSub := by
      refine Submodule.span_le.mpr ?_
      rintro M ⟨_, _, rfl⟩
      exact ⟨rfl, rfl⟩
    have h01 : Matrix.single (0 : Fin 2) 1 (1 : ZMod 5) 0 1 = 0 :=
      (hle (htop ▸ Submodule.mem_top (x := Matrix.single (0 : Fin 2) 1 (1 : ZMod 5)))).1
    rw [Matrix.single_apply_same] at h01
    exact one_ne_zero h01
  · rw [trace_mul_single, mul_one]
    rfl

/-- `diagonalRepModFive` is not adequate (`\label{thm:tha_small_image_and_sharpness}`). -/
theorem not_isAdequateRep_diagonalRepModFive :
    ¬ IsAdequateRep diagonalRepModFive := fun h ↦
  semisimpleSpan_diagonalRepModFive_ne_top.1 h.semisimple_span_eq_top
end WitnessesAndSharpness
end PaperLib.GaloisDeformation
