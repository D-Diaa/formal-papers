/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Qudit Tensor Spaces, Quantum Fourier Transform, and GHZ States

This module develops multi-qudit Hilbert space tensor bridges, diagonal phase unitaries, the
single-qudit Quantum Fourier Transform on $\ell^2(\mathbb{Z}/d\mathbb{Z}, \mathbb{C})$, and
$n$-qudit Greenberger–Horne–Zeilinger (GHZ) states:

- Tensor product bridges between indexed tensor products
  $\bigotimes_{i \in \iota} \ell^2(X_i, \mathbb{C})$ and multi-qudit Hilbert spaces
  $\ell^2(\prod_{i \in \iota} X_i, \mathbb{C})$, together with tensor products of unitary operators.
- Complex $d$-th roots of unity, diagonal phase unitaries on
  $\ell^2(\mathbb{Z}/d\mathbb{Z}, \mathbb{C})$, and the single-qudit Quantum Fourier Transform.
- $n$-qudit Greenberger–Horne–Zeilinger (GHZ) states in coordinate and tensor-product form.

## Main definitions

- `QuantumInformation.quditTensorEquiv`: canonical $\mathbb{C}$-linear equivalence between
  $\bigotimes_{i \in \iota} \ell^2(X_i, \mathbb{C})$ and
  $\ell^2(\prod_{i \in \iota} X_i, \mathbb{C})$.
- `QuantumInformation.tensorLinearIsometryEquiv`: tensor product of factorwise unitary operators
  (`LinearIsometryEquiv`) on multi-qudit Hilbert spaces.
- `QuantumInformation.rootOfUnityPow`: continuous complex $d$-th root-of-unity exponential
  $\exp(2\pi i r / d)$.
- `QuantumInformation.diagPhaseUnitaryZMod`: diagonal phase gate on
  $\ell^2(\mathbb{Z}/d\mathbb{Z}, \mathbb{C})$ acting by $\exp(2\pi i \theta(k) / d)$.
- `QuantumInformation.qftUnitary`: single-qudit Quantum Fourier Transform unitary on
  $\ell^2(\mathbb{Z}/d\mathbb{Z}, \mathbb{C})$.
- `QuantumInformation.quditGHZ`, `QuantumInformation.quditGHZTensor`: $n$-qudit GHZ state in
  coordinate and indexed tensor-product form.

## Main results

- `QuantumInformation.quditTensorEquiv_def`, `QuantumInformation.quditTensorEquiv_tprod_apply`,
  `QuantumInformation.quditTensorEquiv_symm_single`,
  `QuantumInformation.quditTensorEquiv_tprod_single`,
  `QuantumInformation.inner_quditTensorEquiv_tprod`: coordinate, basis, and inner-product
  factorization laws for `quditTensorEquiv`.
- `QuantumInformation.tensorLinearIsometryEquiv_eq_piTensorProduct_map`,
  `QuantumInformation.tensorLinearIsometryEquiv_tprod_apply`,
  `QuantumInformation.tensorLinearIsometryEquiv_single_apply`: compatibility of
  `tensorLinearIsometryEquiv` with `PiTensorProduct.map`, pure tensors, and computational basis
  vectors.
- `QuantumInformation.rootOfUnityPow_def`, `QuantumInformation.rootOfUnityPow_zero`,
  `QuantumInformation.rootOfUnityPow_add`, `QuantumInformation.rootOfUnityPow_neg`,
  `QuantumInformation.rootOfUnityPow_natCast_mul_self`,
  `QuantumInformation.rootOfUnityPow_zmod_val`, `QuantumInformation.rootOfUnityPow_intCast`,
  `QuantumInformation.norm_rootOfUnityPow`, `QuantumInformation.star_rootOfUnityPow`: algebraic,
  periodicity, unit-modulus, conjugation, and `ZMod.stdAddChar` bridge properties of
  `rootOfUnityPow`.
- `QuantumInformation.diagPhaseUnitaryZMod_apply`, `QuantumInformation.diagPhaseUnitaryZMod_single`,
  `QuantumInformation.qftUnitary_apply`, `QuantumInformation.qftUnitary_single`: coordinate and
  computational-basis action of `diagPhaseUnitaryZMod` and `qftUnitary`.
- `QuantumInformation.quditGHZ_def`, `QuantumInformation.quditGHZTensor_def`,
  `QuantumInformation.quditTensorEquiv_quditGHZTensor`,
  `QuantumInformation.isNormalizedState_quditGHZ`: tensor-bridge identification and unit-norm
  proof for $n$-qudit GHZ states.

## References

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  `doi:10.1017/9781316848142`, ISBN 978-1-107-18056-7.
- R. Cleve and J. Watrous, *Fast parallel circuits for the quantum Fourier transform*, Proc. 41st
  Annual Symposium on Foundations of Computer Science (FOCS), 2000, pp. 526–536,
  `doi:10.1109/sfcs.2000.892140`.
- A. Barenco, A. K. Ekert, K.-A. Suominen, and P. Törmä, *Approximate quantum Fourier transform and
  decoherence*, Phys. Rev. A **54** (1996), no. 1, 139–146, `doi:10.1103/physreva.54.139`.

## Tags

quantum information, qudit, quantum Fourier transform, GHZ state, tensor product
-/

public section

open scoped BigOperators InnerProductSpace TensorProduct

namespace QuantumInformation

/-! ### Indexed tensor product bridge and tensor products of unitaries -/

section TensorBridge

/-- Canonical $\mathbb{C}$-linear equivalence identifying the indexed tensor product
$\bigotimes_{i \in \iota} \ell^2(X_i, \mathbb{C})$ with
$\ell^2(\prod_{i \in \iota} X_i, \mathbb{C})$ on finite index types and finite fibers. -/
@[expose]
noncomputable def quditTensorEquiv {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] :
    (⨂[ℂ] i, EuclideanSpace ℂ (X i)) ≃ₗ[ℂ] EuclideanSpace ℂ (∀ i, X i) :=
  (PiTensorProduct.congr fun i ↦ WithLp.linearEquiv 2 ℂ (X i → ℂ)) ≪≫ₗ
    PiTensorProduct.piFunEquiv (R := ℂ) X ≪≫ₗ
      (WithLp.linearEquiv 2 ℂ ((∀ i, X i) → ℂ)).symm

/-- Unfolding identity for `QuantumInformation.quditTensorEquiv`. -/
theorem quditTensorEquiv_def {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] :
    quditTensorEquiv X =
      (PiTensorProduct.congr fun i ↦ WithLp.linearEquiv 2 ℂ (X i → ℂ)) ≪≫ₗ
        PiTensorProduct.piFunEquiv (R := ℂ) X ≪≫ₗ
          (WithLp.linearEquiv 2 ℂ ((∀ i, X i) → ℂ)).symm :=
  rfl

/-- Coordinate evaluation of `QuantumInformation.quditTensorEquiv` on a pure tensor
$\bigotimes_{i \in \iota} f_i$ at tuple $x \in \prod_{i \in \iota} X_i$. -/
@[simp, grind =]
theorem quditTensorEquiv_tprod_apply {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, Fintype (X i)]
    (f : ∀ i, EuclideanSpace ℂ (X i)) (x : ∀ i, X i) :
    (quditTensorEquiv X (⨂ₜ[ℂ] i, f i)).ofLp x = ∏ i, (f i).ofLp (x i) := by
  simp [quditTensorEquiv]

/-- Inverse image of a standard basis vector $|x\rangle$ under
`QuantumInformation.quditTensorEquiv` is the pure tensor $\bigotimes_{i \in \iota} |x_i\rangle$. -/
@[simp, grind =]
theorem quditTensorEquiv_symm_single {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (x : ∀ i, X i) :
    (quditTensorEquiv X).symm (EuclideanSpace.single x (1 : ℂ)) =
      ⨂ₜ[ℂ] i, EuclideanSpace.single (x i) (1 : ℂ) := by
  classical
  simp [quditTensorEquiv]

/-- Forward image of $\bigotimes_{i \in \iota} |x_i\rangle$ under
`QuantumInformation.quditTensorEquiv` is $|x\rangle$. -/
theorem quditTensorEquiv_tprod_single {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (x : ∀ i, X i) :
    quditTensorEquiv X (⨂ₜ[ℂ] i, EuclideanSpace.single (x i) (1 : ℂ)) =
      EuclideanSpace.single x (1 : ℂ) := by
  rw [← quditTensorEquiv_symm_single, LinearEquiv.apply_symm_apply]

/-- Inner product of two pure tensors mapped into $\ell^2(\prod_i X_i, \mathbb{C})$ factors as
the product of the factorwise inner products. -/
theorem inner_quditTensorEquiv_tprod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Type*) [∀ i, Fintype (X i)]
    (f g : ∀ i, EuclideanSpace ℂ (X i)) :
    ⟪quditTensorEquiv X (⨂ₜ[ℂ] i, f i), quditTensorEquiv X (⨂ₜ[ℂ] i, g i)⟫_ℂ =
      ∏ i, ⟪f i, g i⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, quditTensorEquiv_tprod_apply,
    map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i xi ↦ (g i).ofLp xi * starRingEnd ℂ ((f i).ofLp xi)).symm

private lemma inner_tensorLinearEquiv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (U : ∀ i, EuclideanSpace ℂ (X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y i))
    (ψ φ : EuclideanSpace ℂ (∀ i, X i)) :
    let e := (quditTensorEquiv X).symm ≪≫ₗ
      (PiTensorProduct.congr fun i ↦ (U i).toLinearEquiv) ≪≫ₗ quditTensorEquiv Y
    ⟪e ψ, e φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  classical
  intro e
  have he_single : ∀ x : ∀ i, X i,
      e (EuclideanSpace.single x (1 : ℂ)) =
        quditTensorEquiv Y (⨂ₜ[ℂ] i, U i (EuclideanSpace.single (x i) (1 : ℂ))) :=
    fun x ↦ by simp [e]
  have hon : Orthonormal ℂ (fun x : ∀ i, X i ↦ e (EuclideanSpace.single x (1 : ℂ))) := by
    rw [orthonormal_iff_ite]
    intro x x'
    rw [he_single x, he_single x', inner_quditTensorEquiv_tprod]
    have hfac : ∀ i : ι,
        ⟪U i (EuclideanSpace.single (x i) (1 : ℂ)),
          U i (EuclideanSpace.single (x' i) (1 : ℂ))⟫_ℂ =
          if x i = x' i then (1 : ℂ) else 0 := fun i ↦ by
      rw [(U i).inner_map_map, EuclideanSpace.inner_single_left, map_one, one_mul,
        PiLp.single_apply, eq_comm]
    simp_rw [hfac]
    by_cases hxx' : x = x'
    · subst hxx'
      simp
    · simp only [hxx', ite_false]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxx'
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hψ : ψ = ∑ x : ∀ i, X i, ψ.ofLp x • EuclideanSpace.single x (1 : ℂ) := by
    simpa using ((EuclideanSpace.basisFun (∀ i, X i) ℂ).sum_repr ψ).symm
  have hφ : φ = ∑ x : ∀ i, X i, φ.ofLp x • EuclideanSpace.single x (1 : ℂ) := by
    simpa using ((EuclideanSpace.basisFun (∀ i, X i) ℂ).sum_repr φ).symm
  conv_lhs => rw [hψ, hφ]
  simp only [map_sum, map_smul]
  rw [hon.inner_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Tensor product of a family of unitary operators
`U i : EuclideanSpace ℂ (X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y i)` as a unitary operator
`EuclideanSpace ℂ (∀ i, X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ i, Y i)`. -/
@[expose]
noncomputable def tensorLinearIsometryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (U : ∀ i, EuclideanSpace ℂ (X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y i)) :
    EuclideanSpace ℂ (∀ i, X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ i, Y i) :=
  LinearEquiv.isometryOfInner
    ((quditTensorEquiv X).symm ≪≫ₗ
      (PiTensorProduct.congr fun i ↦ (U i).toLinearEquiv) ≪≫ₗ
        quditTensorEquiv Y)
    (by exact inner_tensorLinearEquiv_eq U)

/-- Compatibility between `QuantumInformation.tensorLinearIsometryEquiv` and
`PiTensorProduct.map` under `QuantumInformation.quditTensorEquiv`. -/
theorem tensorLinearIsometryEquiv_eq_piTensorProduct_map
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (U : ∀ i, EuclideanSpace ℂ (X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y i)) :
    (tensorLinearIsometryEquiv U).toLinearMap =
      (quditTensorEquiv Y).toLinearMap ∘ₗ
        PiTensorProduct.map (fun i ↦ (U i).toLinearMap) ∘ₗ
          (quditTensorEquiv X).symm.toLinearMap :=
  rfl

/-- Action of `QuantumInformation.tensorLinearIsometryEquiv` on an embedded pure tensor
`quditTensorEquiv X (⨂ₜ[ℂ] i, f i)`. -/
@[simp, grind =]
theorem tensorLinearIsometryEquiv_tprod_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (U : ∀ i, EuclideanSpace ℂ (X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y i))
    (f : ∀ i, EuclideanSpace ℂ (X i)) :
    tensorLinearIsometryEquiv U (quditTensorEquiv X (⨂ₜ[ℂ] i, f i)) =
      quditTensorEquiv Y (⨂ₜ[ℂ] i, U i (f i)) := by
  simp [tensorLinearIsometryEquiv]

/-- Action of `QuantumInformation.tensorLinearIsometryEquiv` on a standard computational basis
vector `EuclideanSpace.single x 1`. -/
theorem tensorLinearIsometryEquiv_single_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
    (U : ∀ i, EuclideanSpace ℂ (X i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y i))
    (x : ∀ i, X i) :
    tensorLinearIsometryEquiv U (EuclideanSpace.single x (1 : ℂ)) =
      quditTensorEquiv Y (⨂ₜ[ℂ] i, U i (EuclideanSpace.single (x i) (1 : ℂ))) := by
  rw [← quditTensorEquiv_tprod_single X x, tensorLinearIsometryEquiv_tprod_apply]

end TensorBridge

/-! ### Complex roots of unity and diagonal phase unitaries -/

section RootsOfUnityAndPhase

/-- Continuous complex $d$-th root-of-unity exponential $\exp(2\pi i r / d)$ for $d : \mathbb{N}$
and $r : \mathbb{R}$. -/
@[expose]
noncomputable def rootOfUnityPow (d : ℕ) (r : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r / d)

/-- Unfolding identity for `QuantumInformation.rootOfUnityPow`. -/
lemma rootOfUnityPow_def (d : ℕ) (r : ℝ) :
    rootOfUnityPow d r = Complex.exp (2 * Real.pi * Complex.I * r / d) :=
  rfl

/-- At $r = 0$, `rootOfUnityPow d 0` equals $1$. -/
@[simp]
lemma rootOfUnityPow_zero (d : ℕ) : rootOfUnityPow d 0 = 1 := by
  simp [rootOfUnityPow_def]

/-- Additive exponential law
`rootOfUnityPow d (r + s) = rootOfUnityPow d r * rootOfUnityPow d s`. -/
lemma rootOfUnityPow_add (d : ℕ) (r s : ℝ) :
    rootOfUnityPow d (r + s) = rootOfUnityPow d r * rootOfUnityPow d s := by
  rw [rootOfUnityPow_def, rootOfUnityPow_def, rootOfUnityPow_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Negation law `rootOfUnityPow d (-r) = (rootOfUnityPow d r)⁻¹`. -/
lemma rootOfUnityPow_neg (d : ℕ) (r : ℝ) :
    rootOfUnityPow d (-r) = (rootOfUnityPow d r)⁻¹ := by
  rw [rootOfUnityPow_def, rootOfUnityPow_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Periodicity of `rootOfUnityPow d` under integer multiples of $d$:
$\exp(2\pi i (k d) / d) = 1$. -/
lemma rootOfUnityPow_natCast_mul_self (d k : ℕ) :
    rootOfUnityPow d ((k : ℝ) * d) = 1 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [rootOfUnityPow_def, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (d : ℂ)) / (d : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hdC]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]

/-- Bridge identifying `rootOfUnityPow d j.val` with `ZMod.stdAddChar j` for $j \in
\mathbb{Z}/d\mathbb{Z}$. -/
lemma rootOfUnityPow_zmod_val {d : ℕ} [NeZero d] (j : ZMod d) :
    rootOfUnityPow d j.val = ZMod.stdAddChar j := by
  rw [rootOfUnityPow_def, ZMod.stdAddChar_apply, ZMod.toCircle_apply, Complex.ofReal_natCast]

/-- Bridge identifying `rootOfUnityPow d j` for $j : \mathbb{Z}$ with
`ZMod.stdAddChar (j : ZMod d)`. -/
lemma rootOfUnityPow_intCast (d : ℕ) [NeZero d] (j : ℤ) :
    rootOfUnityPow d j = ZMod.stdAddChar (j : ZMod d) := by
  rw [rootOfUnityPow_def, ZMod.stdAddChar_coe]
  push_cast
  rfl

/-- Every `rootOfUnityPow d r` lies on the complex unit circle. -/
@[simp]
lemma norm_rootOfUnityPow (d : ℕ) (r : ℝ) : ‖rootOfUnityPow d r‖ = 1 := by
  rw [rootOfUnityPow_def, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ)).re = 0 := by
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ) =
        ((2 * Real.pi * r / d : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- Complex conjugation inverts the phase of `rootOfUnityPow d r`:
`star (rootOfUnityPow d r) = rootOfUnityPow d (-r)`. -/
lemma star_rootOfUnityPow (d : ℕ) (r : ℝ) :
    star (rootOfUnityPow d r) = rootOfUnityPow d (-r) := by
  rw [rootOfUnityPow_def, rootOfUnityPow_def, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Diagonal phase gate on $\ell^2(\mathbb{Z}/d\mathbb{Z}, \mathbb{C})$ multiplying the
$|k\rangle$ amplitude by $\exp(2\pi i \theta(k) / d)$. -/
@[expose]
noncomputable def diagPhaseUnitaryZMod {d : ℕ} [NeZero d] (θ : ZMod d → ℝ) :
    EuclideanSpace ℂ (ZMod d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun ψ := WithLp.toLp 2 (fun k ↦ rootOfUnityPow d (θ k) * ψ.ofLp k)
  map_add' ψ φ := by
    ext k
    simp [mul_add]
  map_smul' c ψ := by
    ext k
    simp [mul_left_comm]
  invFun ψ := WithLp.toLp 2 (fun k ↦ rootOfUnityPow d (-θ k) * ψ.ofLp k)
  left_inv ψ := by
    ext k
    simp only [← mul_assoc, ← rootOfUnityPow_add, neg_add_cancel, rootOfUnityPow_zero, one_mul]
  right_inv ψ := by
    ext k
    simp only [← mul_assoc, ← rootOfUnityPow_add, add_neg_cancel, rootOfUnityPow_zero, one_mul]
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [norm_rootOfUnityPow]

/-- Coordinate evaluation of `QuantumInformation.diagPhaseUnitaryZMod`. -/
@[simp, grind =]
lemma diagPhaseUnitaryZMod_apply {d : ℕ} [NeZero d] (θ : ZMod d → ℝ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (k : ZMod d) :
    (diagPhaseUnitaryZMod θ ψ).ofLp k = rootOfUnityPow d (θ k) * ψ.ofLp k :=
  rfl

/-- Action of `QuantumInformation.diagPhaseUnitaryZMod` on a standard computational basis vector
`EuclideanSpace.single k 1`. -/
@[simp, grind =]
lemma diagPhaseUnitaryZMod_single {d : ℕ} [NeZero d] (θ : ZMod d → ℝ) (k : ZMod d) :
    diagPhaseUnitaryZMod θ (EuclideanSpace.single k (1 : ℂ)) =
      rootOfUnityPow d (θ k) • EuclideanSpace.single k (1 : ℂ) := by
  ext j
  by_cases h : j = k <;> simp [h]

end RootsOfUnityAndPhase

/-! ### Single-qudit Quantum Fourier Transform -/

section QFT

private lemma sum_stdAddChar_mul {d : ℕ} [NeZero d] (t : ZMod d) :
    ∑ k : ZMod d, ZMod.stdAddChar (t * k) = if t = 0 then (d : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d ht)

private lemma star_stdAddChar {d : ℕ} [NeZero d] (a : ZMod d) :
    starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [← rootOfUnityPow_zmod_val, ← RCLike.star_def, star_rootOfUnityPow,
    ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, rootOfUnityPow_intCast, Int.cast_neg,
    Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma inv_sqrt_mul_inv_sqrt_eq_inv {d : ℕ} [NeZero d] :
    (1 / Real.sqrt d : ℂ) * (1 / Real.sqrt d : ℂ) = (d : ℂ)⁻¹ := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, one_div, ← mul_inv,
    Real.mul_self_sqrt hdpos.le, Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma star_inv_sqrt_eq_self (d : ℕ) :
    starRingEnd ℂ (1 / Real.sqrt d : ℂ) = (1 / Real.sqrt d : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.conj_ofReal]

private lemma sum_stdAddChar_mul_conj_sum {d : ℕ} [NeZero d] (a : ZMod d) (f : ZMod d → ℂ) :
    ∑ k : ZMod d, ZMod.stdAddChar (a * k) *
        ∑ i : ZMod d, ZMod.stdAddChar (-(i * k)) * f i = (d : ℂ) * f a := by
  have hterm : ∀ k : ZMod d,
      ZMod.stdAddChar (a * k) * ∑ i : ZMod d, ZMod.stdAddChar (-(i * k)) * f i =
        ∑ i : ZMod d, ZMod.stdAddChar ((a - i) * k) * f i := fun k ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hchar : ZMod.stdAddChar (a * k) * ZMod.stdAddChar (-(i * k)) =
        ZMod.stdAddChar ((a - i) * k) := by
      rw [← ZMod.stdAddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination f i * hchar
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ i : ZMod d,
      ∑ k : ZMod d, ZMod.stdAddChar ((a - i) * k) * f i =
        if i = a then (d : ℂ) * f i else 0 := fun i ↦ by
    rw [← Finset.sum_mul]
    simp_rw [sum_stdAddChar_mul, sub_eq_zero, eq_comm]
    split_ifs <;> simp
  simp [hinner]

private lemma sum_stdAddChar_conj_mul_sum {d : ℕ} [NeZero d] (a : ZMod d) (f : ZMod d → ℂ) :
    ∑ k : ZMod d, ZMod.stdAddChar (-(a * k)) *
        ∑ i : ZMod d, ZMod.stdAddChar (i * k) * f i = (d : ℂ) * f a := by
  rw [← Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun _ ↦ rfl]
  simpa [mul_neg, neg_mul, neg_neg] using sum_stdAddChar_mul_conj_sum a f

/-- The single-qudit Quantum Fourier Transform unitary on $\ell^2(\mathbb{Z}/d\mathbb{Z},
\mathbb{C})$, sending $\psi$ to $\frac{1}{\sqrt{d}} \sum_{k \in \mathbb{Z}/d\mathbb{Z}}
\bigl(\sum_{j \in \mathbb{Z}/d\mathbb{Z}} \omega_d^{j k} \psi(j)\bigr) |k\rangle$. -/
@[expose]
noncomputable def qftUnitary (d : ℕ) [NeZero d] :
    EuclideanSpace ℂ (ZMod d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun ψ := (1 / Real.sqrt d : ℂ) • WithLp.toLp 2
    (fun k : ZMod d ↦ ∑ j : ZMod d, ZMod.stdAddChar (j * k) * ψ.ofLp j)
  map_add' ψ φ := by
    ext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext k
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  invFun φ := (1 / Real.sqrt d : ℂ) • WithLp.toLp 2
    (fun j : ZMod d ↦ ∑ k : ZMod d, ZMod.stdAddChar (-(j * k)) * φ.ofLp k)
  left_inv ψ := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ (1 / Real.sqrt d : ℂ), ← Finset.mul_sum]
    rw [← mul_assoc, inv_sqrt_mul_inv_sqrt_eq_inv, sum_stdAddChar_conj_mul_sum, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_mul]
  right_inv φ := by
    ext k
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ (1 / Real.sqrt d : ℂ), ← Finset.mul_sum]
    rw [← mul_assoc, inv_sqrt_mul_inv_sqrt_eq_inv]
    have hsum : (∑ j : ZMod d, ZMod.stdAddChar (j * k) *
        ∑ i : ZMod d, ZMod.stdAddChar (-(j * i)) * φ.ofLp i) = (d : ℂ) * φ.ofLp k := by
      simpa [mul_comm] using sum_stdAddChar_mul_conj_sum k φ.ofLp
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_mul]
  norm_map' ψ := by
    change ‖(1 / Real.sqrt d : ℂ) • WithLp.toLp 2
      (fun k : ZMod d ↦ ∑ j : ZMod d, ZMod.stdAddChar (j * k) * ψ.ofLp j)‖ = ‖ψ‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
    have hL : ((‖(1 / Real.sqrt d : ℂ) • WithLp.toLp 2
        (fun k : ZMod d ↦ ∑ j : ZMod d, ZMod.stdAddChar (j * k) * ψ.ofLp j)‖ ^ 2 : ℝ) : ℂ) =
        ⟪(1 / Real.sqrt d : ℂ) • WithLp.toLp 2
          (fun k : ZMod d ↦ ∑ j : ZMod d, ZMod.stdAddChar (j * k) * ψ.ofLp j),
         (1 / Real.sqrt d : ℂ) • WithLp.toLp 2
          (fun k : ZMod d ↦ ∑ j : ZMod d, ZMod.stdAddChar (j * k) * ψ.ofLp j)⟫_ℂ := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    have hR : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rw [hL, hR]
    simp only [PiLp.inner_apply, RCLike.inner_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      map_mul, map_sum, star_stdAddChar, star_inv_sqrt_eq_self]
    have hfactor : ∀ k : ZMod d,
        ((1 / Real.sqrt d : ℂ) * ∑ i : ZMod d, ZMod.stdAddChar (i * k) * ψ.ofLp i) *
        ((1 / Real.sqrt d : ℂ) *
          ∑ j : ZMod d, ZMod.stdAddChar (-(j * k)) * starRingEnd ℂ (ψ.ofLp j)) =
        (d : ℂ)⁻¹ * ((∑ i : ZMod d, ZMod.stdAddChar (i * k) * ψ.ofLp i) *
          ∑ j : ZMod d, ZMod.stdAddChar (-(j * k)) * starRingEnd ℂ (ψ.ofLp j)) := fun k ↦ by
      rw [mul_mul_mul_comm, inv_sqrt_mul_inv_sqrt_eq_inv]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hsum : (∑ k : ZMod d,
        (∑ i : ZMod d, ZMod.stdAddChar (i * k) * ψ.ofLp i) *
        ∑ j : ZMod d, ZMod.stdAddChar (-(j * k)) * starRingEnd ℂ (ψ.ofLp j)) =
        ∑ i : ZMod d, ψ.ofLp i *
          (∑ k : ZMod d, ZMod.stdAddChar (i * k) *
            ∑ j : ZMod d, ZMod.stdAddChar (-(j * k)) * starRingEnd ℂ (ψ.ofLp j)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    simp_rw [sum_stdAddChar_mul_conj_sum _ (fun j ↦ starRingEnd ℂ (ψ.ofLp j))]
    have hcollapse : (∑ i : ZMod d, ψ.ofLp i * ((d : ℂ) * starRingEnd ℂ (ψ.ofLp i))) =
        (d : ℂ) * ∑ i : ZMod d, ψ.ofLp i * starRingEnd ℂ (ψ.ofLp i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcollapse, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_mul]

/-- Coordinate evaluation of `QuantumInformation.qftUnitary`. -/
@[simp, grind =]
lemma qftUnitary_apply (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d)) (k : ZMod d) :
    (qftUnitary d ψ).ofLp k =
      (1 / Real.sqrt d : ℂ) * ∑ j : ZMod d, ZMod.stdAddChar (j * k) * ψ.ofLp j :=
  rfl

/-- Action of `QuantumInformation.qftUnitary` on a standard computational basis vector
`EuclideanSpace.single j 1`:
$\mathrm{QFT}_d |j\rangle = \frac{1}{\sqrt{d}} \sum_{k \in \mathbb{Z}/d\mathbb{Z}}
\omega_d^{jk} |k\rangle$. -/
@[simp, grind =]
lemma qftUnitary_single (d : ℕ) [NeZero d] (j : ZMod d) :
    qftUnitary d (EuclideanSpace.single j (1 : ℂ)) =
      (1 / Real.sqrt d : ℂ) •
        ∑ k : ZMod d, ZMod.stdAddChar (j * k) • EuclideanSpace.single k (1 : ℂ) := by
  ext m
  simp only [qftUnitary_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, WithLp.ofLp_smul,
    WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

end QFT

/-! ### Multi-qudit GHZ states -/

section GHZStates

/-- The $n$-qudit Greenberger–Horne–Zeilinger (GHZ) state
$\frac{1}{\sqrt{d}} \sum_{k \in \mathbb{Z}/d\mathbb{Z}} |k\rangle^{\otimes n}$ in
$\ell^2(\mathrm{Fin}\,n \to \mathbb{Z}/d\mathbb{Z}, \mathbb{C})$. -/
@[expose]
noncomputable def quditGHZ (n d : ℕ) [NeZero d] : EuclideanSpace ℂ (Fin n → ZMod d) :=
  (1 / Real.sqrt d : ℂ) • ∑ k : ZMod d, EuclideanSpace.single (fun _ : Fin n ↦ k) (1 : ℂ)

/-- Unfolding identity for `QuantumInformation.quditGHZ`. -/
lemma quditGHZ_def (n d : ℕ) [NeZero d] :
    quditGHZ n d =
      (1 / Real.sqrt d : ℂ) • ∑ k : ZMod d, EuclideanSpace.single (fun _ : Fin n ↦ k) (1 : ℂ) :=
  rfl

/-- The $n$-qudit GHZ state inside the indexed tensor product $\bigotimes_{p : \mathrm{Fin}\,n}
\ell^2(\mathbb{Z}/d\mathbb{Z}, \mathbb{C})$. -/
@[expose]
noncomputable def quditGHZTensor (n d : ℕ) [NeZero d] :
    ⨂[ℂ] _ : Fin n, EuclideanSpace ℂ (ZMod d) :=
  (1 / Real.sqrt d : ℂ) •
    ∑ k : ZMod d, PiTensorProduct.tprodConst ℂ (Fin n) (EuclideanSpace.single k (1 : ℂ))

/-- Unfolding identity for `QuantumInformation.quditGHZTensor`. -/
lemma quditGHZTensor_def (n d : ℕ) [NeZero d] :
    quditGHZTensor n d =
      (1 / Real.sqrt d : ℂ) •
        ∑ k : ZMod d, PiTensorProduct.tprodConst ℂ (Fin n) (EuclideanSpace.single k (1 : ℂ)) :=
  rfl

/-- `QuantumInformation.quditTensorEquiv` maps `quditGHZTensor n d` to `quditGHZ n d`. -/
theorem quditTensorEquiv_quditGHZTensor (n d : ℕ) [NeZero d] :
    quditTensorEquiv (fun _ : Fin n ↦ ZMod d) (quditGHZTensor n d) = quditGHZ n d := by
  rw [quditGHZTensor_def, quditGHZ_def, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [PiTensorProduct.tprodConst_def]
  exact quditTensorEquiv_tprod_single (fun _ : Fin n ↦ ZMod d) (fun _ : Fin n ↦ k)

private lemma orthonormal_const_single (n d : ℕ) [NeZero n] [NeZero d] :
    Orthonormal ℂ (fun k : ZMod d ↦ EuclideanSpace.single (fun _ : Fin n ↦ k) (1 : ℂ)) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply, eq_comm]
  have hinj : (fun _ : Fin n ↦ j) = (fun _ : Fin n ↦ k) ↔ j = k :=
    ⟨fun h ↦ congrFun h ⟨0, NeZero.pos n⟩, fun h ↦ by subst h; rfl⟩
  simp [hinj]

/-- For every $n \ge 1$ and $d \ge 1$, `quditGHZ n d` is a normalized quantum state. -/
theorem isNormalizedState_quditGHZ (n d : ℕ) [NeZero n] [NeZero d] :
    IsNormalizedState (quditGHZ n d) := by
  rw [isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.ofReal_inj]
  have hnorm : ((‖quditGHZ n d‖ ^ 2 : ℝ) : ℂ) = ⟪quditGHZ n d, quditGHZ n d⟫_ℂ := by
    simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
  rw [hnorm, quditGHZ_def]
  let v : ZMod d → EuclideanSpace ℂ (Fin n → ZMod d) :=
    fun k ↦ EuclideanSpace.single (fun _ : Fin n ↦ k) (1 : ℂ)
  have hon : Orthonormal ℂ v := orthonormal_const_single n d
  change ⟪(1 / Real.sqrt d : ℂ) • ∑ k : ZMod d, v k,
    (1 / Real.sqrt d : ℂ) • ∑ k : ZMod d, v k⟫_ℂ = 1
  rw [inner_smul_left, inner_smul_right]
  have hsum_inner : ⟪∑ k : ZMod d, v k, ∑ k : ZMod d, v k⟫_ℂ = (d : ℂ) := by
    simp_rw [sum_inner, inner_sum, orthonormal_iff_ite.mp hon, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, ZMod.card d, nsmul_eq_mul,
      mul_one]
  rw [hsum_inner, star_inv_sqrt_eq_self, ← mul_assoc, inv_sqrt_mul_inv_sqrt_eq_inv,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

end GHZStates

end QuantumInformation
