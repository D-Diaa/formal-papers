/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import TauCeti.Algebra.Star.PartialIsometry

import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Kraus Superoperators and Choi–Kraus Unitary Freedom

This module develops finite-family Kraus superoperators and Heisenberg-picture dual superoperators
between complex Hilbert spaces: algebraic properties, composition, adjoint equivariance, operator
positivity, Hilbert–Schmidt trace duality, trace-preservation characterization, density-operator
preservation, the Choi–Kraus unitary and partial-isometry freedom theorems, uniqueness for linearly
independent Kraus families, and single-qubit pinching and dephasing witnesses, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `QuantumInformation.krausSuperop`: Schrödinger-picture Kraus superoperator
  $\Phi_f(X) = \sum_{j \in \iota} f_j X f_j^\dagger$.
- `QuantumInformation.krausDualSuperop`: Heisenberg-picture dual Kraus superoperator
  $\Phi_f^*(Y) = \sum_{j \in \iota} f_j^\dagger Y f_j$.
- `QuantumInformation.qubitPinchKraus`, `QuantumInformation.qubitDephasingKraus`: single-qubit
  computational-basis pinching and Pauli-$Z$ dephasing Kraus families on `EuclideanSpace ℂ (Fin 2)`.

## Main results

- `QuantumInformation.krausSuperop_def`, `QuantumInformation.krausSuperop_apply`,
  `QuantumInformation.krausDualSuperop_def`, `QuantumInformation.krausDualSuperop_apply`,
  `QuantumInformation.krausSuperop_zero`, `QuantumInformation.krausDualSuperop_zero`,
  `QuantumInformation.krausSuperop_comp`, `QuantumInformation.krausDualSuperop_comp`,
  `QuantumInformation.adjoint_krausSuperop_apply`,
  `QuantumInformation.adjoint_krausDualSuperop_apply`,
  `QuantumInformation.inner_krausSuperop_rankOne`, `QuantumInformation.isPositive_krausSuperop`,
  `QuantumInformation.isPositive_krausDualSuperop`: evaluation, composition, adjoint equivariance,
  rank-one matrix elements, and positivity preservation.
- `QuantumInformation.trace_krausSuperop_eq`, `QuantumInformation.trace_krausSuperop_comp_eq`,
  `QuantumInformation.trace_adjoint_krausSuperop_comp_eq`,
  `QuantumInformation.forall_trace_krausSuperop_eq_iff`,
  `QuantumInformation.isDensityOperator_krausSuperop`: Hilbert–Schmidt trace duality, trace
  preservation iff $\sum_j f_j^\dagger f_j = \mathrm{id}_H$, and density-operator preservation.
- `QuantumInformation.krausSuperop_eq_of_matrix_conjTranspose_mul_self_eq_one`,
  `QuantumInformation.krausSuperop_eq_of_unitaryMatrix`,
  `QuantumInformation.krausSuperop_eq_iff_exists_unitaryMatrix`,
  `QuantumInformation.exists_partialIsometry_of_krausSuperop_eq`: isometric and unitary mixing
  invariance, Choi–Kraus unitary freedom, and partial-isometry freedom.
- `QuantumInformation.conjTranspose_mul_self_eq_one_of_krausSuperop_eq_of_linearIndependent`,
  `QuantumInformation.matrix_unitary_of_krausSuperop_eq_of_linearIndependent`,
  `QuantumInformation.linearIndependent_of_krausSuperop_eq`,
  `QuantumInformation.linearIndependent_iff_of_krausSuperop_eq`,
  `QuantumInformation.existsUnique_unitaryMatrix_of_krausSuperop_eq_of_linearIndependent`:
  forced isometry/unitarity, invariance of linear independence, and uniqueness of the unitary
  mixing matrix.
- `QuantumInformation.qubitDephasingKraus_eq_sum_hadamardMat_smul`,
  `QuantumInformation.krausSuperop_qubitDephasingKraus_eq_qubitPinchKraus`,
  `QuantumInformation.qubitDephasingKraus_ne_qubitPinchKraus`,
  `QuantumInformation.sum_adjoint_comp_qubitPinchKraus`,
  `QuantumInformation.sum_adjoint_comp_qubitDephasingKraus`,
  `QuantumInformation.linearIndependent_qubitPinchKraus`: single-qubit Hadamard non-uniqueness,
  completeness, and linear-independence witnesses.

## References

- M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra Appl. **10**
  (1975), no. 3, 285–290, `doi:10.1016/0024-3795(75)90075-0`.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  `doi:10.1017/9781316848142`, ISBN 978-1-107-18056-7.

## Tags

quantum channel, Kraus superoperator, Choi–Kraus theorem, unitary freedom, Hilbert–Schmidt duality
-/

public section

open scoped InnerProductSpace Matrix

namespace QuantumInformation

section CompleteSpace

variable {ι κ H K L : Type*} [Fintype ι] [Fintype κ]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The Schrödinger-picture Kraus superoperator $\Phi_f(X) = \sum_{j \in \iota} f_j X f_j^\dagger$
associated to a finite family $f : \iota \to (H \toL[\mathbb{C}] K)$ of bounded operators. -/
@[expose] noncomputable def krausSuperop (f : ι → (H →L[ℂ] K)) :
    (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K) where
  toFun X := ∑ j : ι, f j ∘L X ∘L (f j).adjoint
  map_add' _ _ := by
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply,
      Finset.smul_sum]

/-- Unapplied function-level expansion of `krausSuperop`. -/
theorem krausSuperop_def (f : ι → (H →L[ℂ] K)) :
    ⇑(krausSuperop f) = fun X ↦ ∑ j : ι, f j ∘L X ∘L (f j).adjoint := rfl

/-- Evaluation of `krausSuperop` on a bounded operator `X`. -/
@[simp, grind =] theorem krausSuperop_apply (f : ι → (H →L[ℂ] K)) (X : H →L[ℂ] H) :
    krausSuperop f X = ∑ j : ι, f j ∘L X ∘L (f j).adjoint := rfl

/-- The Heisenberg-picture dual Kraus superoperator
$\Phi_f^*(Y) = \sum_{j \in \iota} f_j^\dagger Y f_j$ of a finite operator family $f$. -/
@[expose] noncomputable def krausDualSuperop (f : ι → (H →L[ℂ] K)) :
    (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun Y := ∑ j : ι, (f j).adjoint ∘L Y ∘L f j
  map_add' _ _ := by
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply,
      Finset.smul_sum]

/-- Unapplied function-level expansion of `krausDualSuperop`. -/
theorem krausDualSuperop_def (f : ι → (H →L[ℂ] K)) :
    ⇑(krausDualSuperop f) = fun Y ↦ ∑ j : ι, (f j).adjoint ∘L Y ∘L f j := rfl

/-- Evaluation of `krausDualSuperop` on a bounded operator `Y`. -/
@[simp, grind =] theorem krausDualSuperop_apply (f : ι → (H →L[ℂ] K)) (Y : K →L[ℂ] K) :
    krausDualSuperop f Y = ∑ j : ι, (f j).adjoint ∘L Y ∘L f j := rfl

/-- The Kraus superoperator of the zero operator family vanishes. -/
@[simp] theorem krausSuperop_zero : krausSuperop (0 : ι → (H →L[ℂ] K)) = 0 := by ext X v; simp

/-- The Heisenberg-dual Kraus superoperator of the zero operator family vanishes. -/
@[simp] theorem krausDualSuperop_zero : krausDualSuperop (0 : ι → (H →L[ℂ] K)) = 0 := by
  ext Y v; simp

/-- Composing two Kraus superoperators indexes over $(a, b) \mapsto g_a \circ f_b$. -/
theorem krausSuperop_comp (g : κ → (K →L[ℂ] L)) (f : ι → (H →L[ℂ] K)) :
    krausSuperop g ∘ₗ krausSuperop f = krausSuperop (fun p : κ × ι ↦ g p.1 ∘L f p.2) := by
  ext X w
  simp only [LinearMap.comp_apply, krausSuperop_apply, sum_apply, ContinuousLinearMap.comp_apply,
    map_sum, ContinuousLinearMap.adjoint_comp, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Composing two Heisenberg-dual Kraus maps reverses order over $(a, b) \mapsto g_a f_b$. -/
theorem krausDualSuperop_comp (g : κ → (K →L[ℂ] L)) (f : ι → (H →L[ℂ] K)) :
    krausDualSuperop f ∘ₗ krausDualSuperop g =
      krausDualSuperop (fun p : κ × ι ↦ g p.1 ∘L f p.2) := by
  ext Y u
  simp only [LinearMap.comp_apply, krausDualSuperop_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_sum, ContinuousLinearMap.adjoint_comp,
    Fintype.sum_prod_type]

/-- Kraus superoperators commute with the Hilbert-space operator adjoint. -/
theorem adjoint_krausSuperop_apply (f : ι → (H →L[ℂ] K)) (X : H →L[ℂ] H) :
    (krausSuperop f X).adjoint = krausSuperop f X.adjoint := by
  simp only [krausSuperop_apply, map_sum, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- Heisenberg-dual Kraus superoperators commute with the Hilbert-space operator adjoint. -/
theorem adjoint_krausDualSuperop_apply (f : ι → (H →L[ℂ] K)) (Y : K →L[ℂ] K) :
    (krausDualSuperop f Y).adjoint = krausDualSuperop f Y.adjoint := by
  simp only [krausDualSuperop_apply, map_sum, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- Matrix element of `krausSuperop f` evaluated on a rank-one operator $|x\rangle\langle y|$. -/
theorem inner_krausSuperop_rankOne (f : ι → (H →L[ℂ] K)) (x y : H) (v w : K) :
    ⟪v, krausSuperop f (InnerProductSpace.rankOne ℂ x y) w⟫_ℂ =
      ∑ j : ι, star ⟪w, f j y⟫_ℂ * ⟪v, f j x⟫_ℂ := by
  simp only [krausSuperop_apply, sum_apply, inner_sum, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, map_smul, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, RCLike.star_def, inner_conj_symm]

/-- A Kraus superoperator preserves operator positivity on Hilbert spaces. -/
theorem isPositive_krausSuperop (f : ι → (H →L[ℂ] K)) {X : H →L[ℂ] H} (hX : X.IsPositive) :
    (krausSuperop f X).IsPositive :=
  krausSuperop_apply f X ▸ ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
    hX.conj_adjoint (f j)

/-- A Heisenberg-dual Kraus superoperator preserves operator positivity on Hilbert spaces. -/
theorem isPositive_krausDualSuperop (f : ι → (H →L[ℂ] K)) {Y : K →L[ℂ] K} (hY : Y.IsPositive) :
    (krausDualSuperop f Y).IsPositive :=
  krausDualSuperop_apply f Y ▸ ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
    hY.adjoint_conj (f j)

/-- Isometric linear mixing $g_j = \sum_k c_{jk} f_k$ with $c^\dagger c = I$ leaves the induced
Kraus superoperator invariant. -/
theorem krausSuperop_eq_of_matrix_conjTranspose_mul_self_eq_one [DecidableEq κ]
    {f : κ → (H →L[ℂ] K)} {g : ι → (H →L[ℂ] K)} {c : Matrix ι κ ℂ}
    (hc : cᴴ * c = 1) (hg : ∀ j, g j = ∑ k, c j k • f k) :
    krausSuperop g = krausSuperop f := by
  have hentry (k l : κ) : ∑ j : ι, c j k * star (c j l) = if l = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm]
      using congr_fun (congr_fun hc l) k
  ext X w
  calc
    krausSuperop g X w
        = ∑ j : ι, (∑ k : κ, c j k • f k) (X ((∑ l : κ, c j l • f l).adjoint w)) := by
          simp only [krausSuperop_apply, hg, sum_apply, ContinuousLinearMap.comp_apply]
    _ = ∑ j : ι, ∑ k : κ, ∑ l : κ, (c j k * star (c j l)) • f k (X ((f l).adjoint w)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_sum, map_smulₛₗ, RCLike.star_def, RingHom.id_apply, sum_apply,
            smul_apply, Finset.smul_sum, smul_smul, mul_comm _ (c j _)]
          exact Finset.sum_comm
    _ = ∑ k : κ, ∑ l : κ, (∑ j : ι, c j k * star (c j l)) • f k (X ((f l).adjoint w)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = ∑ k : κ, f k (X ((f k).adjoint w)) := by
          simp only [hentry, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
    _ = krausSuperop f X w := by
          simp only [krausSuperop_apply, sum_apply, ContinuousLinearMap.comp_apply]

/-- Unitary matrix mixing $g_j = \sum_k u_{jk} f_k$ with $u \in \mathrm{U}(\iota)$ leaves the
induced Kraus superoperator invariant. -/
theorem krausSuperop_eq_of_unitaryMatrix [DecidableEq ι]
    {f g : ι → (H →L[ℂ] K)} {u : Matrix ι ι ℂ}
    (hu : u ∈ Matrix.unitaryGroup ι ℂ) (hg : ∀ j, g j = ∑ k, u j k • f k) :
    krausSuperop g = krausSuperop f :=
  krausSuperop_eq_of_matrix_conjTranspose_mul_self_eq_one
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu) hg

end CompleteSpace

section CoeffMatrix

variable {α β ιH ιK H K : Type*} [Fintype ιH] [Fintype ιK]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private noncomputable def krausCoeffMatrix (bH : OrthonormalBasis ιH ℂ H)
    (bK : OrthonormalBasis ιK ℂ K) (f : α → (H →L[ℂ] K)) : Matrix α (ιH × ιK) ℂ :=
  fun j p ↦ ⟪bK p.2, f j (bH p.1)⟫_ℂ

private lemma conjTranspose_mul_krausCoeffMatrix [Fintype α] [CompleteSpace H] [CompleteSpace K]
    (bH : OrthonormalBasis ιH ℂ H) (bK : OrthonormalBasis ιK ℂ K)
    (f : α → (H →L[ℂ] K)) (q p : ιH × ιK) :
    ((krausCoeffMatrix bH bK f)ᴴ * krausCoeffMatrix bH bK f) q p =
      ⟪bK p.2, krausSuperop f (InnerProductSpace.rankOne ℂ (bH p.1) (bH q.1)) (bK q.2)⟫_ℂ := by
  rw [inner_krausSuperop_rankOne]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausCoeffMatrix]

private lemma conjTranspose_mul_krausCoeffMatrix_eq_of_krausSuperop_eq [Fintype α] [Fintype β]
    [CompleteSpace H] [CompleteSpace K] (bH : OrthonormalBasis ιH ℂ H)
    (bK : OrthonormalBasis ιK ℂ K) {f : α → (H →L[ℂ] K)} {g : β → (H →L[ℂ] K)}
    (h : krausSuperop f = krausSuperop g) :
    (krausCoeffMatrix bH bK f)ᴴ * krausCoeffMatrix bH bK f =
      (krausCoeffMatrix bH bK g)ᴴ * krausCoeffMatrix bH bK g := by
  ext q p; simp only [conjTranspose_mul_krausCoeffMatrix, h]

private lemma clm_eq_of_forall_inner_orthonormalBasis (bH : OrthonormalBasis ιH ℂ H)
    (bK : OrthonormalBasis ιK ℂ K) {T₁ T₂ : H →L[ℂ] K}
    (h : ∀ p : ιH × ιK, ⟪bK p.2, T₁ (bH p.1)⟫_ℂ = ⟪bK p.2, T₂ (bH p.1)⟫_ℂ) : T₁ = T₂ := by
  apply ContinuousLinearMap.coe_inj.mp
  apply bH.toBasis.ext fun a ↦ bK.repr.injective ?_
  ext c
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, bK.repr_apply_apply]
  exact h (a, c)

private lemma vecMul_krausCoeffMatrix_eq_zero_iff [Fintype α] (bH : OrthonormalBasis ιH ℂ H)
    (bK : OrthonormalBasis ιK ℂ K) {f : α → (H →L[ℂ] K)} (hf : LinearIndependent ℂ f)
    (w : α → ℂ) :
    (∀ p : ιH × ιK, ∑ k : α, w k * krausCoeffMatrix bH bK f k p = 0) ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hT : ∑ k : α, w k • f k = 0 :=
      clm_eq_of_forall_inner_orthonormalBasis bH bK fun p ↦ by
        simpa only [sum_apply, smul_apply, inner_sum, inner_smul_right, krausCoeffMatrix,
          zero_apply, inner_zero_right] using hw p
    ext k; exact Fintype.linearIndependent_iff.mp hf w hT k
  · rintro rfl _; simp

end CoeffMatrix

section FiniteDimensional

variable {ι κ H K : Type*} [Fintype ι] [Fintype κ]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Algebraic trace of a Kraus superoperator output in terms of $\sum_j f_j^\dagger f_j$. -/
theorem trace_krausSuperop_eq (f : ι → (H →L[ℂ] K)) (X : H →L[ℂ] H) :
    LinearMap.trace ℂ K (krausSuperop f X).toLinearMap =
      LinearMap.trace ℂ H ((∑ j : ι, (f j).adjoint ∘L f j) ∘L X).toLinearMap := by
  have hlhs : (krausSuperop f X).toLinearMap =
      ∑ j : ι, ((f j ∘L X).toLinearMap ∘ₗ (f j).adjoint.toLinearMap) := by
    ext w; simp [krausSuperop_apply]
  have hrhs : ((∑ j : ι, (f j).adjoint ∘L f j) ∘L X).toLinearMap =
      ∑ j : ι, ((f j).adjoint.toLinearMap ∘ₗ (f j ∘L X).toLinearMap) := by ext u; simp
  rw [hlhs, hrhs, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    LinearMap.trace_comp_comm' (f j).adjoint.toLinearMap (f j ∘L X).toLinearMap

/-- Bilinear trace duality between `krausSuperop` and `krausDualSuperop`. -/
theorem trace_krausSuperop_comp_eq (f : ι → (H →L[ℂ] K)) (X : H →L[ℂ] H) (Y : K →L[ℂ] K) :
    LinearMap.trace ℂ K ((krausSuperop f X ∘L Y).toLinearMap) =
      LinearMap.trace ℂ H ((X ∘L krausDualSuperop f Y).toLinearMap) := by
  have hlhs : (krausSuperop f X ∘L Y).toLinearMap =
      ∑ j : ι, ((f j).toLinearMap ∘ₗ (X ∘L (f j).adjoint ∘L Y).toLinearMap) := by
    ext w; simp [krausSuperop_apply]
  have hrhs : (X ∘L krausDualSuperop f Y).toLinearMap =
      ∑ j : ι, ((X ∘L (f j).adjoint ∘L Y).toLinearMap ∘ₗ (f j).toLinearMap) := by
    ext u; simp [krausDualSuperop_apply, map_sum]
  rw [hlhs, hrhs, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    LinearMap.trace_comp_comm' (X ∘L (f j).adjoint ∘L Y).toLinearMap (f j).toLinearMap

/-- Hilbert–Schmidt inner-product duality $\mathrm{Tr}(\Phi_f(X)^\dagger Y) =
\mathrm{Tr}(X^\dagger \Phi_f^*(Y))$ between `krausSuperop` and `krausDualSuperop`. -/
theorem trace_adjoint_krausSuperop_comp_eq (f : ι → (H →L[ℂ] K)) (X : H →L[ℂ] H)
    (Y : K →L[ℂ] K) :
    LinearMap.trace ℂ K (((krausSuperop f X).adjoint ∘L Y).toLinearMap) =
      LinearMap.trace ℂ H ((X.adjoint ∘L krausDualSuperop f Y).toLinearMap) := by
  rw [adjoint_krausSuperop_apply, trace_krausSuperop_comp_eq]

/-- A Kraus superoperator on finite-dimensional Hilbert spaces preserves trace on all bounded
operators if and only if its Kraus operators satisfy $\sum_j f_j^\dagger f_j = \mathrm{id}_H$. -/
theorem forall_trace_krausSuperop_eq_iff (f : ι → (H →L[ℂ] K)) :
    (∀ X : H →L[ℂ] H,
        LinearMap.trace ℂ K (krausSuperop f X).toLinearMap = LinearMap.trace ℂ H X.toLinearMap) ↔
      ∑ j : ι, (f j).adjoint ∘L f j = ContinuousLinearMap.id ℂ H := by
  refine ⟨fun htr ↦ ?_, fun hsum X ↦ ?_⟩
  · let S : H →L[ℂ] H := ∑ j : ι, (f j).adjoint ∘L f j
    let M : H →L[ℂ] H := S - ContinuousLinearMap.id ℂ H
    have hM_inner (u : H) : ⟪u, M u⟫_ℂ = 0 := by
      let P : H →L[ℂ] H := InnerProductSpace.rankOne ℂ u u
      have hsub : (M ∘L P).toLinearMap = (S ∘L P).toLinearMap - P.toLinearMap := by
        ext x; simp [M]
      have htrP : LinearMap.trace ℂ H (M ∘L P).toLinearMap = 0 := by
        rw [hsub, map_sub, ← trace_krausSuperop_eq f P, htr P, sub_self]
      exact (trace_mul_rankOne_self M.toLinearMap u).symm.trans htrP
    have hM_zero : M.toLinearMap = 0 :=
      (inner_map_self_eq_zero M.toLinearMap).mp fun u ↦ inner_eq_zero_symm.mp (hM_inner u)
    exact sub_eq_zero.mp (ContinuousLinearMap.coe_inj.mp hM_zero)
  · rw [trace_krausSuperop_eq, hsum, ContinuousLinearMap.id_comp]

/-- A trace-preserving Kraus superoperator ($\sum_j f_j^\dagger f_j = \mathrm{id}_H$) maps density
operators on $H$ to density operators on $K$. -/
theorem isDensityOperator_krausSuperop {f : ι → (H →L[ℂ] K)}
    (hf : ∑ j : ι, (f j).adjoint ∘L f j = ContinuousLinearMap.id ℂ H) {ρ : H →L[ℂ] H}
    (hρ : IsDensityOperator ρ.toLinearMap) :
    IsDensityOperator (krausSuperop f ρ).toLinearMap := by
  rw [isDensityOperator_iff] at hρ ⊢
  refine ⟨(ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (isPositive_krausSuperop f ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mp hρ.1)), ?_⟩
  rw [trace_krausSuperop_eq, hf, ContinuousLinearMap.id_comp, hρ.2]

/-- **Choi–Kraus unitary freedom theorem**: two equal-cardinality Kraus operator families between
finite-dimensional complex Hilbert spaces induce the same Kraus superoperator if and only if they
are related by a unitary mixing matrix $u \in \mathrm{U}(\iota)$. -/
theorem krausSuperop_eq_iff_exists_unitaryMatrix [DecidableEq ι]
    (f g : ι → (H →L[ℂ] K)) :
    krausSuperop f = krausSuperop g ↔
      ∃ u : Matrix ι ι ℂ, u ∈ Matrix.unitaryGroup ι ℂ ∧ ∀ j, g j = ∑ k, u j k • f k := by
  refine ⟨fun hfg ↦ ?_, fun ⟨u, hu, hg⟩ ↦ (krausSuperop_eq_of_unitaryMatrix hu hg).symm⟩
  -- Step 1: Equate Gram matrices `Mfᴴ * Mf = Mgᴴ * Mg`, yielding `‖Gop ξ‖ = ‖Fop ξ‖`.
  let bH := stdOrthonormalBasis ℂ H
  let bK := stdOrthonormalBasis ℂ K
  let Mf := krausCoeffMatrix bH bK f
  let Mg := krausCoeffMatrix bH bK g
  have hgram : Mfᴴ * Mf = Mgᴴ * Mg :=
    conjTranspose_mul_krausCoeffMatrix_eq_of_krausSuperop_eq bH bK hfg
  let Fop := Mf.toEuclideanLin.toContinuousLinearMap
  let Gop := Mg.toEuclideanLin.toContinuousLinearMap
  have hnorm (ξ : EuclideanSpace ℂ (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ K))) :
      ‖Gop ξ‖ = ‖Fop ξ‖ := by
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Mg (1 : Matrix ι ι ℂ) ξ
    have h2 := Matrix.inner_toEuclideanLin_toEuclideanLin Mf (1 : Matrix ι ι ℂ) ξ
    simp only [Matrix.mul_one, Matrix.toLpLin_one, LinearMap.id_apply] at h1 h2
    have hinner : ⟪Gop ξ, Gop ξ⟫_ℂ = ⟪Fop ξ, Fop ξ⟫_ℂ := by
      rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap', h1, h2,
        hgram]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  -- Step 2: Factor `Gop` through `Fop` on `Fop.range.topologicalClosure` and extend to `u ∈ U(ι)`.
  let W := Gop.factorThru Fop
  let S := Fop.range.topologicalClosure
  let L : S →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    { toLinearMap := W.toLinearMap ∘ₗ S.subtype
      norm_map' := fun y ↦ ContinuousLinearMap.norm_factorThru_apply hnorm y.2 }
  obtain ⟨u, hu⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective
    (L.extend.toLinearIsometryEquiv rfl)
  -- Step 3: Evaluate on basis vectors `EuclideanSpace.single p 1` to recover
  -- `g j = ∑ k, u j k • f k`.
  refine ⟨(u : Matrix ι ι ℂ), u.2, fun j ↦ ?_⟩
  refine clm_eq_of_forall_inner_orthonormalBasis bH bK fun p ↦ ?_
  let ξp : EuclideanSpace ℂ (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ K)) :=
    EuclideanSpace.single p 1
  have hUξ : L.extend.toLinearIsometryEquiv rfl (Fop ξp) = Gop ξp :=
    (L.extend_apply ⟨Fop ξp, subset_closure ⟨ξp, rfl⟩⟩).trans
      (ContinuousLinearMap.factorThru_apply_apply ⟨1, fun x ↦ by simp [hnorm x]⟩ ξp)
  have hcoord : (Matrix.UnitaryGroup.toLinearIsometryEquiv u (Fop ξp)).ofLp j =
      (Gop ξp).ofLp j := by rw [hu, hUξ]
  have hξp : ξp.ofLp = Pi.single p (1 : ℂ) := by
    ext q; simp [ξp, PiLp.single_apply, Pi.single_apply]
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Fop, Gop,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, hξp, Matrix.mulVec_single_one,
    Matrix.mulVec, dotProduct, Matrix.col_apply, Mf, Mg, krausCoeffMatrix] at hcoord
  simpa only [sum_apply, smul_apply, inner_sum, inner_smul_right] using hcoord.symm

/-- Equal-cardinality Kraus representations of the same quantum channel are related by a square
partial-isometry matrix $c \in \mathrm{Mat}_{\iota \times \iota}(\mathbb{C})$. -/
theorem exists_partialIsometry_of_krausSuperop_eq
    {f g : ι → (H →L[ℂ] K)} (h : krausSuperop f = krausSuperop g) :
    ∃ c : Matrix ι ι ℂ, TauCeti.IsPartialIsometry c ∧ ∀ j, g j = ∑ k, c j k • f k := by
  classical
  obtain ⟨u, hu, hg⟩ := (krausSuperop_eq_iff_exists_unitaryMatrix f g).mp h
  exact ⟨u, TauCeti.IsPartialIsometry.of_mem_unitary hu, hg⟩

/-- If $f$ is linearly independent and $g_j = \sum_k c_{jk} f_k$ induces the same Kraus
superoperator, then the mixing matrix $c$ is necessarily an isometry ($c^\dagger c = I$). -/
theorem conjTranspose_mul_self_eq_one_of_krausSuperop_eq_of_linearIndependent [DecidableEq κ]
    {f : κ → (H →L[ℂ] K)} {g : ι → (H →L[ℂ] K)} {c : Matrix ι κ ℂ}
    (hfg : krausSuperop f = krausSuperop g) (hf : LinearIndependent ℂ f)
    (hc : ∀ j, g j = ∑ k, c j k • f k) :
    cᴴ * c = 1 := by
  -- Step 1: Translate `g j = ∑ k, c j k • f k` to `Mg = c * Mf` and derive
  -- `Mfᴴ * (cᴴ * c - 1) * Mf = 0`.
  let bH := stdOrthonormalBasis ℂ H
  let bK := stdOrthonormalBasis ℂ K
  let Mf := krausCoeffMatrix bH bK f
  let Mg := krausCoeffMatrix bH bK g
  have hMg : Mg = c * Mf := by
    ext j p
    simp only [Mg, Mf, krausCoeffMatrix, hc, sum_apply, smul_apply, inner_sum, inner_smul_right,
      Matrix.mul_apply]
  have hgram : Mfᴴ * Mf = Mgᴴ * Mg :=
    conjTranspose_mul_krausCoeffMatrix_eq_of_krausSuperop_eq bH bK hfg
  rw [hMg, Matrix.conjTranspose_mul, Matrix.mul_assoc] at hgram
  let D : Matrix κ κ ℂ := cᴴ * c - 1
  let B : Matrix κ (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ K)) ℂ := D * Mf
  have hMfB : Mfᴴ * B = 0 := by
    have hexp : Mfᴴ * B = Mfᴴ * (cᴴ * (c * Mf)) - Mfᴴ * Mf := by
      simp only [B, D, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    exact hexp.trans (sub_eq_zero.mpr hgram.symm)
  -- Step 2: Cancel `Mfᴴ` on the left using row linear independence of `Mf`.
  have hB : B = 0 := by
    ext k q
    have hw : (fun m : κ ↦ star (B m q)) = 0 :=
      (vecMul_krausCoeffMatrix_eq_zero_iff bH bK hf _).mp fun p ↦ by
        have hconj := congr_arg star (show (Mfᴴ * B) p q = 0 by simp [hMfB])
        simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
          Mf, mul_comm (krausCoeffMatrix bH bK f _ p), star_zero] using hconj
    exact star_eq_zero.mp (congr_fun hw k)
  -- Step 3: Cancel `Mf` on the right using row linear independence to deduce `cᴴ * c = 1`.
  have hD : D = 0 := by
    ext l k
    have hw : (fun m : κ ↦ D l m) = 0 :=
      (vecMul_krausCoeffMatrix_eq_zero_iff bH bK hf _).mp fun p ↦ by
        simpa only [B, Matrix.mul_apply, Matrix.zero_apply] using congr_fun (congr_fun hB l) p
    exact congr_fun hw k
  exact sub_eq_zero.mp hD

/-- If $f, g : \iota \to (H \toL[\mathbb{C}] K)$ induce the same Kraus superoperator with $f$
linearly independent, then any square mixing matrix $c$ satisfying $g_j = \sum_k c_{jk} f_k$ is
unitary ($c \in \mathrm{U}(\iota)$). -/
theorem matrix_unitary_of_krausSuperop_eq_of_linearIndependent [DecidableEq ι]
    {f g : ι → (H →L[ℂ] K)} {c : Matrix ι ι ℂ}
    (hfg : krausSuperop f = krausSuperop g) (hf : LinearIndependent ℂ f)
    (hc : ∀ j, g j = ∑ k, c j k • f k) :
    c ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact conjTranspose_mul_self_eq_one_of_krausSuperop_eq_of_linearIndependent hfg hf hc

/-- Linear independence of equal-cardinality Kraus families is preserved under equality of the
induced Kraus superoperators. -/
theorem linearIndependent_of_krausSuperop_eq
    {f g : ι → (H →L[ℂ] K)} (hfg : krausSuperop f = krausSuperop g)
    (hf : LinearIndependent ℂ f) :
    LinearIndependent ℂ g := by
  classical
  -- Step 1: Write `g` as a unitary mixing `g i = ∑ k, u i k • f k` and invert via `u * uᴴ = 1`.
  obtain ⟨u, hu, hg⟩ := (krausSuperop_eq_iff_exists_unitaryMatrix f g).mp hfg
  have hu_mul : u * uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu
  rw [Fintype.linearIndependent_iff]
  intro α hα j
  have hsum : ∑ k : ι, (∑ i : ι, α i * u i k) • f k = 0 := by
    calc
      ∑ k : ι, (∑ i : ι, α i * u i k) • f k
          = ∑ i : ι, α i • ∑ k : ι, u i k • f k := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
      _ = ∑ i : ι, α i • g i := by simp only [hg]
      _ = 0 := hα
  -- Step 2: Recover `α j = 0` from `∑ i, α i * u i k = 0` by right-multiplying by `uᴴ`.
  have hcoeff (k : ι) : ∑ i : ι, α i * u i k = 0 :=
    Fintype.linearIndependent_iff.mp hf _ hsum k
  calc
    α j = ∑ i : ι, α i * (1 : Matrix ι ι ℂ) i j := by simp [Matrix.one_apply]
    _ = ∑ i : ι, α i * (u * uᴴ) i j := by rw [hu_mul]
    _ = ∑ k : ι, (∑ i : ι, α i * u i k) * uᴴ k j := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [hcoeff]

/-- Two equal-cardinality Kraus families with the same Kraus superoperator are simultaneously
linearly independent or linearly dependent. -/
theorem linearIndependent_iff_of_krausSuperop_eq
    {f g : ι → (H →L[ℂ] K)} (hfg : krausSuperop f = krausSuperop g) :
    LinearIndependent ℂ f ↔ LinearIndependent ℂ g :=
  ⟨linearIndependent_of_krausSuperop_eq hfg, linearIndependent_of_krausSuperop_eq hfg.symm⟩

/-- For linearly independent Kraus representations of the same channel, the unitary mixing matrix
$u \in \mathrm{U}(\iota)$ satisfying $g_j = \sum_k u_{jk} f_k$ exists and is unique. -/
theorem existsUnique_unitaryMatrix_of_krausSuperop_eq_of_linearIndependent [DecidableEq ι]
    {f g : ι → (H →L[ℂ] K)} (hfg : krausSuperop f = krausSuperop g)
    (hf : LinearIndependent ℂ f) :
    ∃! u : Matrix ι ι ℂ, u ∈ Matrix.unitaryGroup ι ℂ ∧ ∀ j, g j = ∑ k, u j k • f k := by
  obtain ⟨u, hu, hg⟩ := (krausSuperop_eq_iff_exists_unitaryMatrix f g).mp hfg
  refine ⟨u, ⟨hu, hg⟩, fun v ⟨_, hv⟩ ↦ ?_⟩
  ext j k
  exact Fintype.linearIndependent_iffₛ.mp hf (v j) (u j) ((hv j).symm.trans (hg j)) k

end FiniteDimensional

section QubitWitness

/-- The computational-basis pinching Kraus family on `EuclideanSpace ℂ (Fin 2)`, sending
$0 \mapsto |0\rangle\langle 0|$ and $1 \mapsto |1\rangle\langle 1|$. -/
@[expose] noncomputable def qubitPinchKraus :
    Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  fun i ↦ InnerProductSpace.rankOne ℂ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- Definitional expansion of `qubitPinchKraus`. -/
theorem qubitPinchKraus_def :
    qubitPinchKraus = fun i : Fin 2 ↦
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := rfl

/-- Evaluation of `qubitPinchKraus` at an index `i : Fin 2`. -/
@[simp, grind =] theorem qubitPinchKraus_apply (i : Fin 2) :
    qubitPinchKraus i =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := rfl

/-- The Pauli-$Z$ dephasing Kraus family on `EuclideanSpace ℂ (Fin 2)`, sending
$0 \mapsto \frac{1}{\sqrt{2}}(|0\rangle\langle 0| + |1\rangle\langle 1|)$ and
$1 \mapsto \frac{1}{\sqrt{2}}(|0\rangle\langle 0| - |1\rangle\langle 1|)$. -/
@[expose] noncomputable def qubitDephasingKraus :
    Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  | 0 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (qubitPinchKraus 0 + qubitPinchKraus 1)
  | 1 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (qubitPinchKraus 0 - qubitPinchKraus 1)

/-- Definitional expansion of `qubitDephasingKraus`. -/
theorem qubitDephasingKraus_def :
    qubitDephasingKraus = fun j : Fin 2 ↦
      if j = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (qubitPinchKraus 0 + qubitPinchKraus 1)
      else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (qubitPinchKraus 0 - qubitPinchKraus 1) := by
  ext j v i; fin_cases j <;> rfl

/-- Evaluation of `qubitDephasingKraus` at an index `j : Fin 2`. -/
@[simp, grind =] theorem qubitDephasingKraus_apply (j : Fin 2) :
    qubitDephasingKraus j =
      if j = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (qubitPinchKraus 0 + qubitPinchKraus 1)
      else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (qubitPinchKraus 0 - qubitPinchKraus 1) := by
  fin_cases j <;> rfl

/-- The Pauli-$Z$ dephasing Kraus family is obtained from `qubitPinchKraus` by unitary mixing with
the single-qubit Hadamard matrix `hadamardMat`. -/
theorem qubitDephasingKraus_eq_sum_hadamardMat_smul (j : Fin 2) :
    qubitDephasingKraus j = ∑ k : Fin 2, hadamardMat j k • qubitPinchKraus k := by
  ext v i
  fin_cases j
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- The Pauli-$Z$ dephasing and computational-basis pinching Kraus families induce the exact same
Kraus superoperator on `EuclideanSpace ℂ (Fin 2)`. -/
theorem krausSuperop_qubitDephasingKraus_eq_qubitPinchKraus :
    krausSuperop qubitDephasingKraus = krausSuperop qubitPinchKraus :=
  krausSuperop_eq_of_unitaryMatrix hadamardMat_mem_unitaryGroup
    qubitDephasingKraus_eq_sum_hadamardMat_smul

/-- Despite inducing the same quantum channel, `qubitDephasingKraus` and `qubitPinchKraus` are
distinct operator families. -/
theorem qubitDephasingKraus_ne_qubitPinchKraus :
    qubitDephasingKraus ≠ qubitPinchKraus := by
  intro h
  have h01 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (T (EuclideanSpace.single 1 1)) 1) (congr_fun h 0)
  simp only [qubitDephasingKraus_apply, ↓reduceIte, qubitPinchKraus_apply, smul_apply, add_apply,
    InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left, PiLp.single_apply,
    map_one, one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h01
  norm_num at h01

/-- The computational-basis pinching Kraus family satisfies
$\sum_j K_j^\dagger K_j = \mathrm{id}$. -/
theorem sum_adjoint_comp_qubitPinchKraus :
    ∑ j : Fin 2, (qubitPinchKraus j).adjoint ∘L qubitPinchKraus j =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext v i
  simp only [Fin.sum_univ_two, qubitPinchKraus_apply, InnerProductSpace.adjoint_rankOne,
    add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left, PiLp.single_apply,
    map_one, one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp

/-- The Pauli-$Z$ dephasing Kraus family satisfies $\sum_j K_j^\dagger K_j = \mathrm{id}$. -/
theorem sum_adjoint_comp_qubitDephasingKraus :
    ∑ j : Fin 2, (qubitDephasingKraus j).adjoint ∘L qubitDephasingKraus j =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [← forall_trace_krausSuperop_eq_iff, krausSuperop_qubitDephasingKraus_eq_qubitPinchKraus,
    forall_trace_krausSuperop_eq_iff]
  exact sum_adjoint_comp_qubitPinchKraus

/-- The computational-basis pinching Kraus family is linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_qubitPinchKraus :
    LinearIndependent ℂ qubitPinchKraus := by
  rw [Fintype.linearIndependent_iff]
  intro α hα i
  have hi := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (T (EuclideanSpace.single i 1)) i) hα
  fin_cases i <;>
    simpa [Fin.sum_univ_two, qubitPinchKraus_apply, InnerProductSpace.rankOne_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply] using hi

end QubitWitness

end QuantumInformation
