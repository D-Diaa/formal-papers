/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Hilbert–Schmidt Duality, Connes Inner Product, and the Petz Recovery Map

This module develops finite-dimensional Hilbert–Schmidt inner products, linear and antilinear
superoperator adjoints, two-sided sandwich maps, the Connes (KMS) symmetric sandwich and inner
product, the Connes superoperator adjoint, and the Petz recovery map on complex Hilbert spaces
under standard Lean axioms.

## Main definitions

* `PaperLib.QuantumInformation.sandwichMap`: two-sided operator sandwich superoperator
  `X ↦ A ∘L X ∘L B`.
* `PaperLib.QuantumInformation.hsInner`: Hilbert–Schmidt inner product
  `⟨Y, X⟩_HS = Tr(Y† X)` for bounded linear operators.
* `PaperLib.QuantumInformation.hsAdjoint`: Hilbert–Schmidt adjoint of a complex-linear
  superoperator.
* `PaperLib.QuantumInformation.hsAntilinearAdjoint`: Hilbert–Schmidt adjoint of a
  conjugate-linear superoperator.
* `PaperLib.QuantumInformation.kmsSandwich`, `PaperLib.QuantumInformation.kmsSandwichInv`:
  symmetric KMS sandwich `X ↦ ρ^{1/2} X ρ^{1/2}` and its pseudoinverse counterpart
  `X ↦ ρ^{-1/2} X ρ^{-1/2}`.
* `PaperLib.QuantumInformation.connesInner`, `PaperLib.QuantumInformation.connesAdjoint`:
  Connes (KMS) inner product weighted by `ρ` and the Connes superoperator adjoint.
* `PaperLib.QuantumInformation.petzRecovery`: the Petz recovery superoperator
  `R_{ρ, F} = ((F*)^{\dagger_{ρ, F(ρ)}})*`.

## Main results

* `PaperLib.QuantumInformation.hsInner_hsAdjoint_right`,
  `PaperLib.QuantumInformation.eq_hsAdjoint_iff`,
  `PaperLib.QuantumInformation.hsAdjoint_comp`, `PaperLib.QuantumInformation.isPositive_hsAdjoint`:
  uniqueness, involutivity, contravariance, and positivity preservation of the Hilbert–Schmidt
  adjoint, together with antilinear mixed chain rules.
* `PaperLib.QuantumInformation.connesInner_connesAdjoint_right`,
  `PaperLib.QuantumInformation.eq_connesAdjoint_iff`,
  `PaperLib.QuantumInformation.connesAdjoint_comp`,
  `PaperLib.QuantumInformation.connesAdjoint_connesAdjoint`: non-degeneracy of the Connes inner
  product and characterization, contravariance, and involutivity of the Connes adjoint.
* `PaperLib.QuantumInformation.petzRecovery_eq_kmsSandwich`,
  `PaperLib.QuantumInformation.petzRecovery_comp`,
  `PaperLib.QuantumInformation.petzRecovery_pow`,
  `PaperLib.QuantumInformation.petzRecovery_apply_self`,
  `PaperLib.QuantumInformation.isPositive_petzRecovery`,
  `PaperLib.QuantumInformation.trace_petzRecovery`,
  `PaperLib.QuantumInformation.isDensityOperator_petzRecovery`: explicit KMS factorization,
  contravariant composition and steady-state power chain rules, exact state recovery, and
  positivity/trace/density preservation of the Petz recovery map.

## References

* D. Petz, *Sufficient subalgebras and the relative entropy of states of a von Neumann algebra*,
  Comm. Math. Phys. 105 (1986), no. 1, 123–131, doi:10.1007/bf01212345.
* D. Petz, *Sufficiency of channels over von Neumann algebras*, Quart. J. Math. Oxford Ser. (2) 39
  (1988), no. 1, 97–108, doi:10.1093/qmath/39.1.97.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, Cambridge, 2018,
  doi:10.1017/9781316848142, ISBN 978-1-107-18056-7.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, Cambridge, 2010, ISBN 978-1-107-00217-3.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexOrder
open QuantumInformation (IsDensityOperator isDensityOperator_iff
  re_trace_mul_nonneg_of_isPositive im_trace_mul_eq_zero_of_isPositive)

namespace PaperLib.QuantumInformation

section HilbertSchmidt

section SandwichMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two-sided operator sandwich superoperator $X \mapsto A X B$ on $H \to L[\mathbb{C}] H$. -/
def sandwichMap (A B : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun X := A ∘L X ∘L B
  map_add' _ _ := by simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' _ _ := by simp [ContinuousLinearMap.smul_comp]

/-- Evaluation of the two-sided sandwich map `sandwichMap A B X = A ∘L X ∘L B`. -/
@[simp] theorem sandwichMap_apply (A B X : H →L[ℂ] H) : sandwichMap A B X = A ∘L X ∘L B := by rfl

/-- Sandwiching by the identity operators on both sides is the identity superoperator. -/
@[simp] theorem sandwichMap_one_one :
    sandwichMap (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) = LinearMap.id := by ext X; simp

/-- Composition law for two-sided sandwich superoperators:
`(sandwichMap A₁ B₁) ∘ (sandwichMap A₂ B₂) = sandwichMap (A₁ ∘L A₂) (B₂ ∘L B₁)`. -/
theorem sandwichMap_comp (A₁ B₁ A₂ B₂ : H →L[ℂ] H) :
    sandwichMap A₁ B₁ ∘ₗ sandwichMap A₂ B₂ = sandwichMap (A₁ ∘L A₂) (B₂ ∘L B₁) := by
  ext X; simp [ContinuousLinearMap.comp_assoc]

end SandwichMap

section CompleteHSInner

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The Hilbert–Schmidt inner product $\langle Y, X \rangle_{\mathrm{HS}} =
\mathrm{Tr}(Y^\dagger X)$ of bounded linear operators $Y, X : H \to L[\mathbb{C}] K$. -/
def hsInner (Y X : H →L[ℂ] K) : ℂ := LinearMap.trace ℂ H ((Y.adjoint ∘L X).toLinearMap)

/-- Definitional trace formula for `hsInner`. -/
theorem hsInner_def (Y X : H →L[ℂ] K) :
    hsInner Y X = LinearMap.trace ℂ H ((Y.adjoint ∘L X).toLinearMap) := by rfl

/-- Hilbert–Schmidt inner product vanishes when the left operator is `0`. -/
@[simp] theorem hsInner_zero_left (X : H →L[ℂ] K) : hsInner 0 X = 0 := by simp [hsInner_def]

/-- Hilbert–Schmidt inner product vanishes when the right operator is `0`. -/
@[simp] theorem hsInner_zero_right (Y : H →L[ℂ] K) : hsInner Y 0 = 0 := by simp [hsInner_def]

/-- Additivity of the Hilbert–Schmidt inner product in the first argument. -/
theorem hsInner_add_left (Y₁ Y₂ X : H →L[ℂ] K) :
    hsInner (Y₁ + Y₂) X = hsInner Y₁ X + hsInner Y₂ X := by simp [hsInner_def]

/-- Additivity of the Hilbert–Schmidt inner product in the second argument. -/
theorem hsInner_add_right (Y X₁ X₂ : H →L[ℂ] K) :
    hsInner Y (X₁ + X₂) = hsInner Y X₁ + hsInner Y X₂ := by
  simp [hsInner_def, ContinuousLinearMap.comp_add]

/-- Conjugate-linearity of the Hilbert–Schmidt inner product in the first argument. -/
theorem hsInner_smul_left (c : ℂ) (Y X : H →L[ℂ] K) :
    hsInner (c • Y) X = star c * hsInner Y X := by
  rw [hsInner_def, hsInner_def, ContinuousLinearMap.adjoint.map_smulₛₗ,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    RCLike.star_def]

/-- Linearity of the Hilbert–Schmidt inner product in the second argument. -/
theorem hsInner_smul_right (c : ℂ) (Y X : H →L[ℂ] K) : hsInner Y (c • X) = c * hsInner Y X := by
  rw [hsInner_def, hsInner_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

private lemma hsInner_sub_left (Y₁ Y₂ X : H →L[ℂ] K) :
    hsInner (Y₁ - Y₂) X = hsInner Y₁ X - hsInner Y₂ X := by
  rw [sub_eq_add_neg, hsInner_add_left, ← neg_one_smul ℂ Y₂, hsInner_smul_left, star_neg, star_one,
    neg_mul, one_mul, ← sub_eq_add_neg]

private lemma hsInner_sub_right (Y X₁ X₂ : H →L[ℂ] K) :
    hsInner Y (X₁ - X₂) = hsInner Y X₁ - hsInner Y X₂ := by
  rw [sub_eq_add_neg, hsInner_add_right, ← neg_one_smul ℂ X₂, hsInner_smul_right, neg_mul,
    one_mul, ← sub_eq_add_neg]

private lemma hsInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] K) (X : H →L[ℂ] K) :
    hsInner (∑ i ∈ s, f i) X = ∑ i ∈ s, hsInner (f i) X := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    simp only [Finset.sum_insert ha, hsInner_add_left, ih]

private lemma hsInner_sum_right {ι : Type*} (s : Finset ι) (Y : H →L[ℂ] K) (f : ι → H →L[ℂ] K) :
    hsInner Y (∑ i ∈ s, f i) = ∑ i ∈ s, hsInner Y (f i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    simp only [Finset.sum_insert ha, hsInner_add_right, ih]

/-- Pairing with the identity operator on the left yields the trace. -/
@[simp] theorem hsInner_one_left (X : H →L[ℂ] H) :
    hsInner (1 : H →L[ℂ] H) X = LinearMap.trace ℂ H X.toLinearMap := by
  rw [hsInner_def, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp]

end CompleteHSInner

section FiniteDimH

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private abbrev stdUnit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (i j : Fin (Module.finrank ℂ E)) : E →L[ℂ] E :=
  InnerProductSpace.rankOne ℂ (stdOrthonormalBasis ℂ E i) (stdOrthonormalBasis ℂ E j)

/-- The Hilbert–Schmidt linear adjoint $M^*$ of a complex-linear superoperator $M$. -/
def hsAdjoint (M : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun X := ∑ i, ∑ j, hsInner (M (stdUnit H i j)) X • stdUnit H i j
  map_add' _ _ := by simp only [hsInner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [hsInner_smul_right, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- Explicit matrix-unit expansion of the Hilbert–Schmidt linear adjoint `hsAdjoint`. -/
theorem hsAdjoint_def (M : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) (X : K →L[ℂ] K) : hsAdjoint M X =
    ∑ i, ∑ j, hsInner (M (InnerProductSpace.rankOne ℂ
      (stdOrthonormalBasis ℂ H i) (stdOrthonormalBasis ℂ H j))) X •
    InnerProductSpace.rankOne ℂ (stdOrthonormalBasis ℂ H i) (stdOrthonormalBasis ℂ H j) := by rfl

/-- The Hilbert–Schmidt antilinear adjoint $A^*$ of a conjugate-linear superoperator $A$. -/
def hsAntilinearAdjoint (A : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K)) :
    (K →L[ℂ] K) →ₗ⋆[ℂ] (H →L[ℂ] H) where
  toFun X := ∑ i, ∑ j, hsInner X (A (stdUnit H i j)) • stdUnit H i j
  map_add' _ _ := by simp only [hsInner_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [hsInner_smul_left, mul_smul, RCLike.star_def, Finset.smul_sum]

/-- Explicit matrix-unit expansion of the Hilbert–Schmidt antilinear adjoint
`hsAntilinearAdjoint`. -/
theorem hsAntilinearAdjoint_def (A : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K)) (X : K →L[ℂ] K) :
    hsAntilinearAdjoint A X = ∑ i, ∑ j, hsInner X (A (InnerProductSpace.rankOne ℂ
      (stdOrthonormalBasis ℂ H i) (stdOrthonormalBasis ℂ H j))) •
    InnerProductSpace.rankOne ℂ (stdOrthonormalBasis ℂ H i) (stdOrthonormalBasis ℂ H j) := by rfl

/-- Conjugate symmetry of the Hilbert–Schmidt inner product. -/
theorem hsInner_symm (X Y : H →L[ℂ] K) : hsInner X Y = star (hsInner Y X) := by
  rw [hsInner_def, hsInner_def, RCLike.star_def, ← ContinuousLinearMap.trace_adjoint]; simp

/-- Hilbert–Schmidt pairing with a rank-one operator `rankOne ℂ u v` on the left evaluates to
`⟪u, Z v⟫_ℂ`. -/
@[simp] theorem hsInner_rankOne_left (u : K) (v : H) (Z : H →L[ℂ] K) :
    hsInner (InnerProductSpace.rankOne ℂ u v) Z = ⟪u, Z v⟫_ℂ := by
  have hc : (InnerProductSpace.rankOne ℂ v u : K →L[ℂ] H) ∘L Z =
      InnerProductSpace.rankOne ℂ v (Z.adjoint u) := by
    ext w; simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hsInner_def, InnerProductSpace.adjoint_rankOne, hc, InnerProductSpace.trace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

private lemma hsInner_self_eq_sum_norm_sq (X : H →L[ℂ] K) :
    hsInner X X = ∑ i, Complex.ofReal (‖X (stdOrthonormalBasis ℂ H i)‖ ^ 2) := by
  rw [hsInner_def, ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _
    (stdOrthonormalBasis ℂ H)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]

/-- Nonnegativity of the real part of `hsInner X X`. -/
theorem hsInner_self_re_nonneg (X : H →L[ℂ] K) : 0 ≤ (hsInner X X).re := by
  rw [hsInner_self_eq_sum_norm_sq, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [Complex.ofReal_re]; exact sq_nonneg _

/-- Vanishing of the imaginary part of `hsInner X X`. -/
@[simp] theorem hsInner_self_im_eq_zero (X : H →L[ℂ] K) : (hsInner X X).im = 0 := by
  rw [hsInner_self_eq_sum_norm_sq, Complex.im_sum]
  exact Finset.sum_eq_zero fun _ _ ↦ Complex.ofReal_im _

/-- Positive definiteness of the Hilbert–Schmidt inner product: `hsInner X X = 0 ↔ X = 0`. -/
@[simp] theorem hsInner_self_eq_zero_iff (X : H →L[ℂ] K) : hsInner X X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre : ∑ i, ‖X (stdOrthonormalBasis ℂ H i)‖ ^ 2 = 0 := by
    have := congrArg Complex.re h
    rwa [hsInner_self_eq_sum_norm_sq, Complex.re_sum, Complex.zero_re,
      Finset.sum_congr rfl (fun _ _ ↦ Complex.ofReal_re _)] at this
  have hb : ∀ i, X (stdOrthonormalBasis ℂ H i) = 0 := fun i ↦ norm_eq_zero.mp <|
    sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre i
      (Finset.mem_univ i)
  exact ContinuousLinearMap.ext fun v ↦ by
    rw [← (stdOrthonormalBasis ℂ H).sum_repr' v, map_sum]; simp [hb]

/-- Left non-degeneracy of the Hilbert–Schmidt inner product. -/
theorem ext_of_forall_hsInner_left {X Y : H →L[ℂ] K}
    (h : ∀ Z : H →L[ℂ] K, hsInner Z X = hsInner Z Y) : X = Y := by
  rw [← sub_eq_zero, ← hsInner_self_eq_zero_iff, hsInner_sub_right, h (X - Y), sub_self]

/-- Right non-degeneracy of the Hilbert–Schmidt inner product. -/
theorem ext_of_forall_hsInner_right {X Y : H →L[ℂ] K}
    (h : ∀ Z : H →L[ℂ] K, hsInner X Z = hsInner Y Z) : X = Y := by
  rw [← sub_eq_zero, ← hsInner_self_eq_zero_iff, hsInner_sub_left, h (X - Y), sub_self]

/-- Non-degeneracy of the trace pairing `(Z, X) ↦ Tr(Z ∘L X)` on endomorphisms. -/
theorem ext_of_forall_trace_comp_left {X Y : H →L[ℂ] H}
    (h : ∀ Z : H →L[ℂ] H, LinearMap.trace ℂ H ((Z ∘L X).toLinearMap) =
      LinearMap.trace ℂ H ((Z ∘L Y).toLinearMap)) : X = Y :=
  ext_of_forall_hsInner_left fun Z ↦ h Z.adjoint

private lemma eq_sum_rankOne_stdOrthonormalBasis (Y : H →L[ℂ] H) :
    Y = ∑ i, ∑ j, hsInner (stdUnit H i j) Y • stdUnit H i j := by
  let b := stdOrthonormalBasis ℂ H
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [_root_.sum_apply, smul_apply, stdUnit, hsInner_rankOne_left,
    InnerProductSpace.rankOne_apply, smul_smul]
  conv_lhs => rw [← b.sum_repr' (Y w)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  conv_lhs => rw [← b.sum_repr' w]
  rw [map_sum, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, inner_smul_right, mul_comm]

/-- Adjoint identity for `hsAdjoint`: `⟨Y, hsAdjoint M X⟩_HS = ⟨M Y, X⟩_HS`. -/
@[simp] theorem hsInner_hsAdjoint_right (M : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (Y : H →L[ℂ] H) (X : K →L[ℂ] K) : hsInner Y (hsAdjoint M X) = hsInner (M Y) X := by
  conv_rhs => rw [eq_sum_rankOne_stdOrthonormalBasis Y]
  simp only [hsAdjoint_def, stdUnit, map_sum, map_smul, hsInner_sum_right, hsInner_sum_left,
    hsInner_smul_right, hsInner_smul_left]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← hsInner_symm, mul_comm]

/-- Characterization of the Hilbert–Schmidt linear adjoint by the inner-product identity. -/
theorem eq_hsAdjoint_iff {M : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)}
    {N : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H)} :
    N = hsAdjoint M ↔ ∀ (X : K →L[ℂ] K) (Y : H →L[ℂ] H), hsInner (M Y) X = hsInner Y (N X) :=
  ⟨fun h X Y ↦ by simp [h], fun h ↦ LinearMap.ext fun X ↦
    ext_of_forall_hsInner_left fun Y ↦ by rw [hsInner_hsAdjoint_right, h X Y]⟩

/-- The Hilbert–Schmidt adjoint of the identity superoperator is the identity superoperator. -/
@[simp] theorem hsAdjoint_id :
    hsAdjoint (LinearMap.id : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) = LinearMap.id :=
  (eq_hsAdjoint_iff.mpr fun _ _ ↦ rfl).symm

/-- Power rule for the Hilbert–Schmidt adjoint: `hsAdjoint (M ^ n) = (hsAdjoint M) ^ n`. -/
theorem hsAdjoint_pow (M : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    hsAdjoint (M ^ n) = (hsAdjoint M) ^ n := by
  have hc : ∀ A B : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H),
      hsAdjoint (A ∘ₗ B) = hsAdjoint B ∘ₗ hsAdjoint A := fun _ _ ↦
    (eq_hsAdjoint_iff.mpr fun _ _ ↦ by simp).symm
  induction n with
  | zero => exact hsAdjoint_id
  | succ n ih =>
    rw [pow_succ, Module.End.mul_eq_comp, hc, ih, ← Module.End.mul_eq_comp, ← pow_succ']

/-- Adjoint identity for `hsAntilinearAdjoint`:
`⟨Y, hsAntilinearAdjoint A X⟩_HS = ⟨X, A Y⟩_HS`. -/
@[simp] theorem hsInner_hsAntilinearAdjoint_right (A : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K))
    (Y : H →L[ℂ] H) (X : K →L[ℂ] K) : hsInner Y (hsAntilinearAdjoint A X) = hsInner X (A Y) := by
  conv_rhs => rw [eq_sum_rankOne_stdOrthonormalBasis Y]
  simp only [hsAntilinearAdjoint_def, stdUnit, map_sum, LinearMap.map_smulₛₗ, hsInner_sum_right,
    hsInner_smul_right]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← RCLike.star_def, ← hsInner_symm, mul_comm]

/-- Characterization of the Hilbert–Schmidt antilinear adjoint. -/
theorem eq_hsAntilinearAdjoint_iff {A : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K)}
    {B : (K →L[ℂ] K) →ₗ⋆[ℂ] (H →L[ℂ] H)} : B = hsAntilinearAdjoint A ↔
      ∀ (X : K →L[ℂ] K) (Y : H →L[ℂ] H), hsInner X (A Y) = hsInner Y (B X) :=
  ⟨fun h X Y ↦ by simp [h], fun h ↦ LinearMap.ext fun X ↦
    ext_of_forall_hsInner_left fun Y ↦ by rw [hsInner_hsAntilinearAdjoint_right, h X Y]⟩

/-- The Hilbert–Schmidt adjoint of `sandwichMap A B` is `sandwichMap A.adjoint B.adjoint`. -/
@[simp] theorem hsAdjoint_sandwichMap (A B : H →L[ℂ] H) :
    hsAdjoint (sandwichMap A B) = sandwichMap A.adjoint B.adjoint := by
  symm; refine eq_hsAdjoint_iff.mpr fun X Y ↦ ?_
  simp only [sandwichMap_apply, hsInner_def, ContinuousLinearMap.adjoint_comp]
  have h1 : (((B.adjoint ∘L Y.adjoint) ∘L A.adjoint) ∘L X).toLinearMap =
      B.adjoint.toLinearMap * (Y.adjoint ∘L A.adjoint ∘L X).toLinearMap := by ext; rfl
  have h2 : (Y.adjoint ∘L A.adjoint ∘L X ∘L B.adjoint).toLinearMap =
      (Y.adjoint ∘L A.adjoint ∘L X).toLinearMap * B.adjoint.toLinearMap := by ext; rfl
  rw [h1, h2, LinearMap.trace_mul_comm]

end FiniteDimH

section FiniteDimHK

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Left-slot adjoint identity: `⟨hsAdjoint M X, Y⟩_HS = ⟨X, M Y⟩_HS`. -/
@[simp] theorem hsInner_hsAdjoint_left (M : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (X : K →L[ℂ] K) (Y : H →L[ℂ] H) : hsInner (hsAdjoint M X) Y = hsInner X (M Y) := by
  rw [hsInner_symm, hsInner_hsAdjoint_right, ← hsInner_symm]

/-- Involutivity of the Hilbert–Schmidt linear adjoint: `hsAdjoint (hsAdjoint M) = M`. -/
@[simp] theorem hsAdjoint_hsAdjoint (M : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) :
    hsAdjoint (hsAdjoint M) = M :=
  (eq_hsAdjoint_iff.mpr fun X Y ↦ hsInner_hsAdjoint_left M Y X).symm

/-- Contravariance of the Hilbert–Schmidt linear adjoint under composition. -/
theorem hsAdjoint_comp (M₂ : (K →L[ℂ] K) →ₗ[ℂ] (L →L[ℂ] L))
    (M₁ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) :
    hsAdjoint (M₂ ∘ₗ M₁) = hsAdjoint M₁ ∘ₗ hsAdjoint M₂ :=
  (eq_hsAdjoint_iff.mpr fun _ _ ↦ by simp).symm

/-- A linear superoperator is trace-preserving if and only if its Hilbert–Schmidt adjoint is
unital (`hsAdjoint F 1 = 1`). -/
theorem hsAdjoint_one_eq_one_iff (F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) :
    hsAdjoint F 1 = 1 ↔ ∀ X : H →L[ℂ] H,
      LinearMap.trace ℂ K (F X).toLinearMap = LinearMap.trace ℂ H X.toLinearMap :=
  ⟨fun h X ↦ by rw [← hsInner_one_left (F X), ← hsInner_hsAdjoint_left, h, hsInner_one_left],
    fun h ↦ ext_of_forall_hsInner_right fun X ↦ by
      rw [hsInner_hsAdjoint_left, hsInner_one_left, hsInner_one_left, h X]⟩

/-- Unitality of the Hilbert–Schmidt adjoint of a trace-preserving superoperator. -/
theorem hsAdjoint_one_of_trace_preserving {F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)}
    (hTP : ∀ X : H →L[ℂ] H,
      LinearMap.trace ℂ K (F X).toLinearMap = LinearMap.trace ℂ H X.toLinearMap) :
    hsAdjoint F 1 = 1 := (hsAdjoint_one_eq_one_iff F).mpr hTP

/-- The Hilbert–Schmidt adjoint of a positivity-preserving linear superoperator preserves
positivity. -/
theorem isPositive_hsAdjoint {F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)}
    (hF : ∀ X : H →L[ℂ] H, X.IsPositive → (F X).IsPositive)
    {Z : K →L[ℂ] K} (hZ : Z.IsPositive) : (hsAdjoint F Z).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro x
  let Rx := InnerProductSpace.rankOne ℂ x x
  have hFx := hF Rx (InnerProductSpace.isPositive_rankOne_self x)
  have htr : ⟪x, hsAdjoint F Z x⟫_ℂ =
      LinearMap.trace ℂ K ((F Rx).toLinearMap * Z.toLinearMap) := by
    rw [← hsInner_rankOne_left, hsInner_hsAdjoint_right, hsInner_def,
      hFx.isSelfAdjoint.adjoint_eq, ← ContinuousLinearMap.mul_def,
      ContinuousLinearMap.toLinearMap_mul]
  have him : (⟪x, hsAdjoint F Z x⟫_ℂ).im = 0 :=
    htr ▸ im_trace_mul_eq_zero_of_isPositive hFx.toLinearMap hZ.toLinearMap
  have hre : 0 ≤ (⟪x, hsAdjoint F Z x⟫_ℂ).re :=
    htr ▸ re_trace_mul_nonneg_of_isPositive hFx.toLinearMap hZ.toLinearMap
  have hsymm : ⟪hsAdjoint F Z x, x⟫_ℂ = ⟪x, hsAdjoint F Z x⟫_ℂ := by
    rw [← inner_conj_symm, Complex.conj_eq_iff_im.mpr him]
  exact hsymm ▸ ⟨Complex.ext rfl him.symm, hre⟩

/-- Left-slot adjoint identity for `hsAntilinearAdjoint`:
`⟨hsAntilinearAdjoint A X, Y⟩_HS = ⟨A Y, X⟩_HS`. -/
@[simp] theorem hsInner_hsAntilinearAdjoint_left (A : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K))
    (X : K →L[ℂ] K) (Y : H →L[ℂ] H) : hsInner (hsAntilinearAdjoint A X) Y = hsInner (A Y) X := by
  rw [hsInner_symm, hsInner_hsAntilinearAdjoint_right, ← hsInner_symm]

/-- Involutivity of the Hilbert–Schmidt antilinear adjoint. -/
@[simp] theorem hsAntilinearAdjoint_hsAntilinearAdjoint (A : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K)) :
    hsAntilinearAdjoint (hsAntilinearAdjoint A) = A :=
  (eq_hsAntilinearAdjoint_iff.mpr fun X Y ↦ hsInner_hsAntilinearAdjoint_right A X Y).symm

/-- Contravariant mixed chain rule for an antilinear superoperator precomposed with a linear
one. -/
theorem hsAntilinearAdjoint_comp_linear (A : (K →L[ℂ] K) →ₗ⋆[ℂ] (L →L[ℂ] L))
    (M : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) :
    hsAntilinearAdjoint (A ∘ₛₗ M) = hsAdjoint M ∘ₛₗ hsAntilinearAdjoint A :=
  (eq_hsAntilinearAdjoint_iff.mpr fun _ _ ↦ by simp).symm

end FiniteDimHK

section FiniteDimHKL

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [FiniteDimensional ℂ L]

/-- Contravariant chain rule for the linear composition of two antilinear superoperators. -/
theorem hsAdjoint_comp_antilinear (A₂ : (K →L[ℂ] K) →ₗ⋆[ℂ] (L →L[ℂ] L))
    (A₁ : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K)) :
    hsAdjoint (A₂ ∘ₛₗ A₁) = hsAntilinearAdjoint A₁ ∘ₛₗ hsAntilinearAdjoint A₂ := by
  symm; refine eq_hsAdjoint_iff.mpr fun X Y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hsInner_hsAntilinearAdjoint_right,
    hsInner_symm, hsInner_hsAntilinearAdjoint_left, ← hsInner_symm]

/-- Contravariant mixed chain rule for a linear superoperator postcomposing an antilinear one. -/
theorem hsAntilinearAdjoint_linear_comp (M : (K →L[ℂ] K) →ₗ[ℂ] (L →L[ℂ] L))
    (A : (H →L[ℂ] H) →ₗ⋆[ℂ] (K →L[ℂ] K)) :
    hsAntilinearAdjoint (M ∘ₛₗ A) = hsAntilinearAdjoint A ∘ₛₗ hsAdjoint M :=
  (eq_hsAntilinearAdjoint_iff.mpr fun _ _ ↦ by simp).symm

end FiniteDimHKL

end HilbertSchmidt

section ConnesAndPetz

section CompleteConnes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The symmetric KMS sandwich superoperator $\Omega_\rho(X) = \rho^{1/2} X \rho^{1/2}$. -/
def kmsSandwich (ρ : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
  sandwichMap (CFC.sqrt ρ) (CFC.sqrt ρ)

/-- Definitional expansion of `kmsSandwich`. -/
theorem kmsSandwich_def (ρ : H →L[ℂ] H) :
    kmsSandwich ρ = sandwichMap (CFC.sqrt ρ) (CFC.sqrt ρ) := by rfl

/-- Evaluation of the symmetric KMS sandwich: `kmsSandwich ρ X = CFC.sqrt ρ ∘L X ∘L CFC.sqrt ρ`. -/
@[simp] theorem kmsSandwich_apply (ρ X : H →L[ℂ] H) :
    kmsSandwich ρ X = CFC.sqrt ρ ∘L X ∘L CFC.sqrt ρ := by rfl

/-- The inverse KMS sandwich superoperator $\Omega_\rho^{-1}(X) = \rho^{-1/2} X \rho^{-1/2}$. -/
def kmsSandwichInv (ρ : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
  sandwichMap ρ.invSqrt ρ.invSqrt

/-- Definitional expansion of `kmsSandwichInv`. -/
theorem kmsSandwichInv_def (ρ : H →L[ℂ] H) :
    kmsSandwichInv ρ = sandwichMap ρ.invSqrt ρ.invSqrt := by rfl

/-- Evaluation of the inverse KMS sandwich:
`kmsSandwichInv ρ X = ρ.invSqrt ∘L X ∘L ρ.invSqrt`. -/
@[simp] theorem kmsSandwichInv_apply (ρ X : H →L[ℂ] H) :
    kmsSandwichInv ρ X = ρ.invSqrt ∘L X ∘L ρ.invSqrt := by rfl

/-- Right invertibility of `kmsSandwichInv` by `kmsSandwich` for strictly positive `ρ`. -/
theorem kmsSandwich_comp_kmsSandwichInv {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ) :
    kmsSandwich ρ ∘ₗ kmsSandwichInv ρ = LinearMap.id := by
  rw [kmsSandwich_def, kmsSandwichInv_def, sandwichMap_comp,
    ContinuousLinearMap.cfcSqrt_comp_invSqrt hρ, ContinuousLinearMap.invSqrt_comp_cfcSqrt hρ,
    sandwichMap_one_one]

/-- Left invertibility of `kmsSandwich` by `kmsSandwichInv` for strictly positive `ρ`. -/
theorem kmsSandwichInv_comp_kmsSandwich {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ) :
    kmsSandwichInv ρ ∘ₗ kmsSandwich ρ = LinearMap.id := by
  rw [kmsSandwichInv_def, kmsSandwich_def, sandwichMap_comp,
    ContinuousLinearMap.invSqrt_comp_cfcSqrt hρ, ContinuousLinearMap.cfcSqrt_comp_invSqrt hρ,
    sandwichMap_one_one]

/-- Pointwise cancellation `kmsSandwich ρ (kmsSandwichInv ρ X) = X` for strictly positive `ρ`. -/
theorem kmsSandwich_kmsSandwichInv_apply {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ)
    (X : H →L[ℂ] H) : kmsSandwich ρ (kmsSandwichInv ρ X) = X :=
  DFunLike.congr_fun (kmsSandwich_comp_kmsSandwichInv hρ) X

/-- Pointwise cancellation `kmsSandwichInv ρ (kmsSandwich ρ X) = X` for strictly positive `ρ`. -/
theorem kmsSandwichInv_kmsSandwich_apply {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ)
    (X : H →L[ℂ] H) : kmsSandwichInv ρ (kmsSandwich ρ X) = X :=
  DFunLike.congr_fun (kmsSandwichInv_comp_kmsSandwich hρ) X

/-- Evaluating the inverse KMS sandwich at `ρ` gives the identity operator for strictly positive
`ρ`. -/
theorem kmsSandwichInv_apply_self {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ) :
    kmsSandwichInv ρ ρ = 1 := by
  rw [kmsSandwichInv_apply, ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hρ]

/-- Evaluating the KMS sandwich at the identity operator recovers `ρ` when `0 ≤ ρ`. -/
theorem kmsSandwich_one {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) : kmsSandwich ρ 1 = ρ := by
  rw [kmsSandwich_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hρ]

/-- The Connes (KMS) inner product $\langle Y, X \rangle_\rho =
\langle Y, \rho^{1/2} X \rho^{1/2} \rangle_{\mathrm{HS}}$ weighted by $\rho$. -/
def connesInner (ρ Y X : H →L[ℂ] H) : ℂ := hsInner Y (kmsSandwich ρ X)

/-- Definitional formula for `connesInner` in terms of `hsInner` and `kmsSandwich`. -/
theorem connesInner_def (ρ Y X : H →L[ℂ] H) :
    connesInner ρ Y X = hsInner Y (kmsSandwich ρ X) := by rfl

/-- Explicit trace formula for `connesInner`. -/
theorem connesInner_apply (ρ Y X : H →L[ℂ] H) : connesInner ρ Y X =
    LinearMap.trace ℂ H ((Y.adjoint ∘L (CFC.sqrt ρ ∘L X ∘L CFC.sqrt ρ)).toLinearMap) := by rfl

/-- The Connes inner product vanishes when the left operator is `0`. -/
@[simp] theorem connesInner_zero_left (ρ X : H →L[ℂ] H) : connesInner ρ 0 X = 0 := by
  simp [connesInner_def]

/-- The Connes inner product vanishes when the right operator is `0`. -/
@[simp] theorem connesInner_zero_right (ρ Y : H →L[ℂ] H) : connesInner ρ Y 0 = 0 := by
  simp [connesInner_def]

/-- Additivity of the Connes inner product in the first operator argument. -/
theorem connesInner_add_left (ρ Y₁ Y₂ X : H →L[ℂ] H) :
    connesInner ρ (Y₁ + Y₂) X = connesInner ρ Y₁ X + connesInner ρ Y₂ X := by
  simp [connesInner_def, hsInner_add_left]

/-- Additivity of the Connes inner product in the second operator argument. -/
theorem connesInner_add_right (ρ Y X₁ X₂ : H →L[ℂ] H) :
    connesInner ρ Y (X₁ + X₂) = connesInner ρ Y X₁ + connesInner ρ Y X₂ := by
  rw [connesInner_def, map_add, hsInner_add_right]; rfl

/-- Conjugate-linearity of the Connes inner product in the first operator argument. -/
theorem connesInner_smul_left (ρ : H →L[ℂ] H) (c : ℂ) (Y X : H →L[ℂ] H) :
    connesInner ρ (c • Y) X = star c * connesInner ρ Y X := by
  simp [connesInner_def, hsInner_smul_left]

/-- Linearity of the Connes inner product in the second operator argument. -/
theorem connesInner_smul_right (ρ : H →L[ℂ] H) (c : ℂ) (Y X : H →L[ℂ] H) :
    connesInner ρ Y (c • X) = c * connesInner ρ Y X := by
  rw [connesInner_def, map_smul, hsInner_smul_right]; rfl

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The Connes (KMS) adjoint $M^{\dagger_{\rho, \tau}} = \Omega_\tau^{-1} \circ M^* \circ
\Omega_\rho$ of a linear superoperator $M$. -/
def connesAdjoint (ρ : H →L[ℂ] H) (τ : K →L[ℂ] K)
    (M : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H)) : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K) :=
  kmsSandwichInv τ ∘ₗ hsAdjoint M ∘ₗ kmsSandwich ρ

/-- Definitional factorization of `connesAdjoint`. -/
theorem connesAdjoint_def (ρ : H →L[ℂ] H) (τ : K →L[ℂ] K) (M : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H)) :
    connesAdjoint ρ τ M = kmsSandwichInv τ ∘ₗ hsAdjoint M ∘ₗ kmsSandwich ρ := by rfl

/-- Pointwise evaluation formula for `connesAdjoint`. -/
@[simp] theorem connesAdjoint_apply (ρ : H →L[ℂ] H) (τ : K →L[ℂ] K)
    (M : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H)) (X : H →L[ℂ] H) : connesAdjoint ρ τ M X =
      τ.invSqrt ∘L hsAdjoint M (CFC.sqrt ρ ∘L X ∘L CFC.sqrt ρ) ∘L τ.invSqrt := by rfl

/-- Right-slot adjoint identity for the Connes adjoint when `τ` is strictly positive. -/
theorem connesInner_connesAdjoint_right (ρ : H →L[ℂ] H) {τ : K →L[ℂ] K}
    (hτ : IsStrictlyPositive τ) (M : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H))
    (X : H →L[ℂ] H) (Y : K →L[ℂ] K) :
    connesInner τ Y (connesAdjoint ρ τ M X) = connesInner ρ (M Y) X := by
  rw [connesInner_def, connesAdjoint_def, LinearMap.comp_apply, LinearMap.comp_apply,
    kmsSandwich_kmsSandwichInv_apply hτ, hsInner_hsAdjoint_right, ← connesInner_def]

end CompleteConnes

section ConnesFiniteDimH

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Self-adjointness of `kmsSandwich ρ` with respect to the Hilbert–Schmidt inner product. -/
@[simp] theorem hsAdjoint_kmsSandwich (ρ : H →L[ℂ] H) :
    hsAdjoint (kmsSandwich ρ) = kmsSandwich ρ := by
  rw [kmsSandwich_def, hsAdjoint_sandwichMap, ContinuousLinearMap.adjoint_cfcSqrt]

/-- Self-adjointness of `kmsSandwichInv ρ` with respect to the Hilbert–Schmidt inner product. -/
@[simp] theorem hsAdjoint_kmsSandwichInv (ρ : H →L[ℂ] H) :
    hsAdjoint (kmsSandwichInv ρ) = kmsSandwichInv ρ := by
  rw [kmsSandwichInv_def, hsAdjoint_sandwichMap, ContinuousLinearMap.adjoint_invSqrt]

private lemma hsInner_kmsSandwich_self_eq_hsInner_sqrt (ρ X : H →L[ℂ] H) :
    hsInner X (kmsSandwich ρ X) =
      hsInner (kmsSandwich (CFC.sqrt ρ) X) (kmsSandwich (CFC.sqrt ρ) X) := by
  have hsq : kmsSandwich ρ = kmsSandwich (CFC.sqrt ρ) ∘ₗ kmsSandwich (CFC.sqrt ρ) := by
    rw [kmsSandwich_def, kmsSandwich_def, sandwichMap_comp,
      ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (CFC.sqrt_nonneg ρ)]
  rw [hsq, LinearMap.comp_apply, ← hsInner_hsAdjoint_right (kmsSandwich (CFC.sqrt ρ)),
    hsAdjoint_kmsSandwich]

/-- Nonnegativity of the real part of `hsInner X (kmsSandwich ρ X)`. -/
theorem hsInner_kmsSandwich_self_re_nonneg (ρ X : H →L[ℂ] H) :
    0 ≤ (hsInner X (kmsSandwich ρ X)).re := by
  rw [hsInner_kmsSandwich_self_eq_hsInner_sqrt]; exact hsInner_self_re_nonneg _

/-- Vanishing of the imaginary part of `hsInner X (kmsSandwich ρ X)`. -/
theorem hsInner_kmsSandwich_self_im_eq_zero (ρ X : H →L[ℂ] H) :
    (hsInner X (kmsSandwich ρ X)).im = 0 := by
  rw [hsInner_kmsSandwich_self_eq_hsInner_sqrt]; exact hsInner_self_im_eq_zero _

/-- Positive definiteness of `hsInner X (kmsSandwich ρ X)` for strictly positive `ρ`. -/
theorem hsInner_kmsSandwich_self_eq_zero_iff {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ)
    (X : H →L[ℂ] H) : hsInner X (kmsSandwich ρ X) = 0 ↔ X = 0 := by
  rw [hsInner_kmsSandwich_self_eq_hsInner_sqrt, hsInner_self_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← kmsSandwichInv_kmsSandwich_apply (ContinuousLinearMap.isStrictlyPositive_cfcSqrt hρ) X,
    h, map_zero]

/-- Conjugate symmetry of the Connes inner product. -/
theorem connesInner_symm (ρ X Y : H →L[ℂ] H) : connesInner ρ X Y = star (connesInner ρ Y X) := by
  rw [connesInner_def, connesInner_def, ← hsInner_symm, ← hsAdjoint_kmsSandwich ρ,
    hsInner_hsAdjoint_left, hsAdjoint_kmsSandwich]

/-- Pairing with the identity operator on the left in `connesInner` yields `Tr(ρ ∘L X)` when
`0 ≤ ρ`. -/
theorem connesInner_one_left {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) (X : H →L[ℂ] H) :
    connesInner ρ 1 X = LinearMap.trace ℂ H ((ρ ∘L X).toLinearMap) := by
  rw [connesInner_def, ← hsAdjoint_kmsSandwich ρ, hsInner_hsAdjoint_right, kmsSandwich_one hρ,
    hsInner_def, hρ.isSelfAdjoint.adjoint_eq]

/-- Nonnegativity of the real part of `connesInner ρ X X`. -/
theorem connesInner_self_re_nonneg (ρ X : H →L[ℂ] H) : 0 ≤ (connesInner ρ X X).re :=
  hsInner_kmsSandwich_self_re_nonneg ρ X

/-- Vanishing of the imaginary part of `connesInner ρ X X`. -/
@[simp] theorem connesInner_self_im_eq_zero (ρ X : H →L[ℂ] H) : (connesInner ρ X X).im = 0 :=
  hsInner_kmsSandwich_self_im_eq_zero ρ X

/-- Positive definiteness of the Connes inner product for strictly positive `ρ`. -/
theorem connesInner_self_eq_zero_iff {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ)
    (X : H →L[ℂ] H) : connesInner ρ X X = 0 ↔ X = 0 := hsInner_kmsSandwich_self_eq_zero_iff hρ X

/-- Left non-degeneracy of the Connes inner product for strictly positive `ρ`. -/
theorem ext_of_forall_connesInner_left {ρ X Y : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ)
    (h : ∀ Z : H →L[ℂ] H, connesInner ρ Z X = connesInner ρ Z Y) : X = Y := by
  rw [← sub_eq_zero, ← connesInner_self_eq_zero_iff hρ, connesInner_def, map_sub,
    hsInner_sub_right, ← connesInner_def, ← connesInner_def, h (X - Y), sub_self]

/-- Right non-degeneracy of the Connes inner product for strictly positive `ρ`. -/
theorem ext_of_forall_connesInner_right {ρ X Y : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ)
    (h : ∀ Z : H →L[ℂ] H, connesInner ρ X Z = connesInner ρ Y Z) : X = Y := by
  rw [← sub_eq_zero, ← connesInner_self_eq_zero_iff hρ, connesInner_def, hsInner_sub_left,
    ← connesInner_def, ← connesInner_def, h (X - Y), sub_self]

/-- The Connes adjoint of the identity superoperator at a strictly positive state is the identity
superoperator. -/
theorem connesAdjoint_id {ρ : H →L[ℂ] H} (hρ : IsStrictlyPositive ρ) :
    connesAdjoint ρ ρ LinearMap.id = LinearMap.id := by
  rw [connesAdjoint_def, hsAdjoint_id, LinearMap.id_comp, kmsSandwichInv_comp_kmsSandwich hρ]

end ConnesFiniteDimH

section ConnesGeneralH

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Characterization of the Connes adjoint via the weighted inner-product identity when `τ` is
strictly positive. -/
theorem eq_connesAdjoint_iff (ρ : H →L[ℂ] H) {τ : K →L[ℂ] K} (hτ : IsStrictlyPositive τ)
    {M : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H)} {N : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)} :
    N = connesAdjoint ρ τ M ↔
      ∀ (X : H →L[ℂ] H) (Y : K →L[ℂ] K), connesInner ρ (M Y) X = connesInner τ Y (N X) :=
  ⟨fun h X Y ↦ by rw [h, connesInner_connesAdjoint_right ρ hτ],
    fun h ↦ LinearMap.ext fun X ↦ ext_of_forall_connesInner_left hτ fun Y ↦ by
      rw [connesInner_connesAdjoint_right ρ hτ, h X Y]⟩

/-- Contravariant chain rule for the Connes adjoint when the intermediate operator `τ` is strictly
positive. -/
theorem connesAdjoint_comp {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [FiniteDimensional ℂ L]
    (ρ : H →L[ℂ] H) {τ : K →L[ℂ] K} (hτ : IsStrictlyPositive τ)
    (ω : L →L[ℂ] L) (M₂ : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H))
    (M₁ : (L →L[ℂ] L) →ₗ[ℂ] (K →L[ℂ] K)) :
    connesAdjoint ρ ω (M₂ ∘ₗ M₁) = connesAdjoint τ ω M₁ ∘ₗ connesAdjoint ρ τ M₂ := by
  calc connesAdjoint ρ ω (M₂ ∘ₗ M₁)
      = kmsSandwichInv ω ∘ₗ (hsAdjoint M₁ ∘ₗ hsAdjoint M₂) ∘ₗ kmsSandwich ρ := by
          rw [connesAdjoint_def, hsAdjoint_comp]
    _ = kmsSandwichInv ω ∘ₗ hsAdjoint M₁ ∘ₗ (kmsSandwich τ ∘ₗ kmsSandwichInv τ) ∘ₗ
          hsAdjoint M₂ ∘ₗ kmsSandwich ρ := by
          rw [kmsSandwich_comp_kmsSandwichInv hτ, LinearMap.id_comp, LinearMap.comp_assoc]
    _ = connesAdjoint τ ω M₁ ∘ₗ connesAdjoint ρ τ M₂ := by
          simp only [connesAdjoint_def, LinearMap.comp_assoc]

end ConnesGeneralH

section ConnesPetzFiniteDim

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Left-slot adjoint identity for the Connes adjoint when `τ` is strictly positive. -/
theorem connesInner_connesAdjoint_left (ρ : H →L[ℂ] H) {τ : K →L[ℂ] K}
    (hτ : IsStrictlyPositive τ) (M : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H))
    (X : H →L[ℂ] H) (Y : K →L[ℂ] K) :
    connesInner τ (connesAdjoint ρ τ M X) Y = connesInner ρ X (M Y) := by
  rw [connesInner_symm, connesInner_connesAdjoint_right ρ hτ, ← connesInner_symm]

/-- Involutivity of the Connes adjoint when both `ρ` and `τ` are strictly positive. -/
theorem connesAdjoint_connesAdjoint {ρ : H →L[ℂ] H} {τ : K →L[ℂ] K}
    (hρ : IsStrictlyPositive ρ) (hτ : IsStrictlyPositive τ)
    (M : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H)) : connesAdjoint τ ρ (connesAdjoint ρ τ M) = M := by
  rw [connesAdjoint_def, connesAdjoint_def, hsAdjoint_comp, hsAdjoint_comp,
    hsAdjoint_kmsSandwichInv, hsAdjoint_kmsSandwich, hsAdjoint_hsAdjoint]
  simp only [LinearMap.comp_assoc, kmsSandwichInv_comp_kmsSandwich hτ, LinearMap.comp_id]
  rw [← LinearMap.comp_assoc, kmsSandwichInv_comp_kmsSandwich hρ, LinearMap.id_comp]

/-- The Petz recovery map $\mathcal{R}_{\rho, F} = ((F^*)^{\dagger_{\rho, F(\rho)}})^*$
associated with a reference operator $\rho$ and a linear superoperator $F$. -/
def petzRecovery (ρ : H →L[ℂ] H)
    (F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H) :=
  hsAdjoint (connesAdjoint ρ (F ρ) (hsAdjoint F))

/-- Definitional formula for `petzRecovery`. -/
theorem petzRecovery_def (ρ : H →L[ℂ] H) (F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) :
    petzRecovery ρ F = hsAdjoint (connesAdjoint ρ (F ρ) (hsAdjoint F)) := by rfl

/-- Explicit KMS factorization `petzRecovery ρ F = kmsSandwich ρ ∘ₗ hsAdjoint F ∘ₗ
kmsSandwichInv (F ρ)`. -/
theorem petzRecovery_eq_kmsSandwich (ρ : H →L[ℂ] H) (F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)) :
    petzRecovery ρ F = kmsSandwich ρ ∘ₗ hsAdjoint F ∘ₗ kmsSandwichInv (F ρ) := by
  rw [petzRecovery_def, connesAdjoint_def, hsAdjoint_hsAdjoint, hsAdjoint_comp, hsAdjoint_comp,
    hsAdjoint_kmsSandwich, hsAdjoint_kmsSandwichInv, LinearMap.comp_assoc]

/-- Pointwise evaluation formula for the Petz recovery map. -/
@[simp] theorem petzRecovery_apply (ρ : H →L[ℂ] H) (F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (X : K →L[ℂ] K) : petzRecovery ρ F X =
      CFC.sqrt ρ ∘L hsAdjoint F ((F ρ).invSqrt ∘L X ∘L (F ρ).invSqrt) ∘L CFC.sqrt ρ :=
  DFunLike.congr_fun (petzRecovery_eq_kmsSandwich ρ F) X

/-- The Petz recovery map of the identity superoperator at a strictly positive operator is the
identity superoperator. -/
theorem petzRecovery_id {σ : H →L[ℂ] H} (hσ : IsStrictlyPositive σ) :
    petzRecovery σ (LinearMap.id : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) = LinearMap.id := by
  rw [petzRecovery_eq_kmsSandwich, hsAdjoint_id, LinearMap.id_apply, LinearMap.id_comp,
    kmsSandwich_comp_kmsSandwichInv hσ]

/-- Contravariant composition chain rule for the Petz recovery map when `F₁ ρ` is strictly
positive. -/
theorem petzRecovery_comp {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [FiniteDimensional ℂ L]
    (ρ : H →L[ℂ] H) (F₂ : (K →L[ℂ] K) →ₗ[ℂ] (L →L[ℂ] L)) (F₁ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (hF₁ρ : IsStrictlyPositive (F₁ ρ)) :
    petzRecovery ρ (F₂ ∘ₗ F₁) = petzRecovery ρ F₁ ∘ₗ petzRecovery (F₁ ρ) F₂ := by
  rw [petzRecovery_def, LinearMap.comp_apply, hsAdjoint_comp,
    connesAdjoint_comp ρ hF₁ρ (F₂ (F₁ ρ)) (hsAdjoint F₁) (hsAdjoint F₂), hsAdjoint_comp,
    ← petzRecovery_def, ← petzRecovery_def]

/-- Power chain rule for the Petz recovery map at a strictly positive steady state `F σ = σ`. -/
theorem petzRecovery_pow {σ : H →L[ℂ] H} (hσ : IsStrictlyPositive σ)
    {F : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hsteady : F σ = σ) (n : ℕ) :
    petzRecovery σ (F ^ n) = (petzRecovery σ F) ^ n := by
  induction n with
  | zero => exact petzRecovery_id hσ
  | succ n ih =>
    rw [pow_succ, Module.End.mul_eq_comp, petzRecovery_comp σ (F ^ n) F (hsteady.symm ▸ hσ),
      hsteady, ih, ← Module.End.mul_eq_comp, ← pow_succ']

/-- Exact reference-state recovery: `petzRecovery ρ F (F ρ) = ρ` when `0 ≤ ρ`, `F ρ` is
strictly positive, and `F` is trace-preserving. -/
theorem petzRecovery_apply_self {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ)
    {F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)} (hFρ : IsStrictlyPositive (F ρ))
    (hTP : ∀ X : H →L[ℂ] H,
      LinearMap.trace ℂ K (F X).toLinearMap = LinearMap.trace ℂ H X.toLinearMap) :
    petzRecovery ρ F (F ρ) = ρ := by
  rw [DFunLike.congr_fun (petzRecovery_eq_kmsSandwich ρ F) (F ρ), LinearMap.comp_apply,
    LinearMap.comp_apply, kmsSandwichInv_apply_self hFρ, hsAdjoint_one_of_trace_preserving hTP,
    kmsSandwich_one hρ]

/-- Fixed-point property at a strictly positive steady state of a trace-preserving superoperator. -/
theorem petzRecovery_apply_steady {σ : H →L[ℂ] H} (hσ : IsStrictlyPositive σ)
    {F : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hsteady : F σ = σ)
    (hTP : ∀ X : H →L[ℂ] H,
      LinearMap.trace ℂ H (F X).toLinearMap = LinearMap.trace ℂ H X.toLinearMap) :
    petzRecovery σ F σ = σ :=
  calc petzRecovery σ F σ = petzRecovery σ F (F σ) := by rw [hsteady]
    _ = σ := petzRecovery_apply_self hσ.nonneg (hsteady.symm ▸ hσ) hTP

/-- The Petz recovery map of a positivity-preserving superoperator preserves positive operators. -/
theorem isPositive_petzRecovery (ρ : H →L[ℂ] H) {F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)}
    (hF : ∀ X : H →L[ℂ] H, X.IsPositive → (F X).IsPositive)
    {Y : K →L[ℂ] K} (hY : Y.IsPositive) : (petzRecovery ρ F Y).IsPositive := by
  rw [petzRecovery_apply]
  have h1 : ((F ρ).invSqrt ∘L Y ∘L (F ρ).invSqrt).IsPositive := by
    simpa [ContinuousLinearMap.adjoint_invSqrt] using hY.conj_adjoint (F ρ).invSqrt
  simpa [ContinuousLinearMap.adjoint_cfcSqrt] using
    (isPositive_hsAdjoint hF h1).conj_adjoint (CFC.sqrt ρ)

/-- Trace preservation of the Petz recovery map when `0 ≤ ρ` and `F ρ` is strictly positive. -/
theorem trace_petzRecovery {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ)
    {F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)} (hFρ : IsStrictlyPositive (F ρ)) (Y : K →L[ℂ] K) :
    LinearMap.trace ℂ H (petzRecovery ρ F Y).toLinearMap = LinearMap.trace ℂ K Y.toLinearMap := by
  rw [← hsInner_one_left (petzRecovery ρ F Y),
    DFunLike.congr_fun (petzRecovery_eq_kmsSandwich ρ F) Y, LinearMap.comp_apply,
    LinearMap.comp_apply, ← hsAdjoint_kmsSandwich ρ, hsInner_hsAdjoint_right, kmsSandwich_one hρ,
    hsInner_hsAdjoint_right, ← hsAdjoint_kmsSandwichInv (F ρ), hsInner_hsAdjoint_right,
    kmsSandwichInv_apply_self hFρ, hsInner_one_left]

/-- Density-operator preservation of the Petz recovery map for positive superoperators with `0 ≤ ρ`
and strictly positive `F ρ`. -/
theorem isDensityOperator_petzRecovery {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ)
    {F : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)} (hFρ : IsStrictlyPositive (F ρ))
    (hF : ∀ X : H →L[ℂ] H, X.IsPositive → (F X).IsPositive)
    {ω : K →L[ℂ] K} (hω : IsDensityOperator ω.toLinearMap) :
    IsDensityOperator (petzRecovery ρ F ω).toLinearMap := by
  rw [isDensityOperator_iff] at hω ⊢
  exact ⟨(ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (isPositive_petzRecovery ρ hF
        ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mp hω.1)),
    by rw [trace_petzRecovery hρ hFρ, hω.2]⟩

end ConnesPetzFiniteDim

end ConnesAndPetz

section QubitWitness

private abbrev Qubit := EuclideanSpace ℂ (Fin 2)

private def qubitBasis : OrthonormalBasis (Fin 2) ℂ Qubit := EuclideanSpace.basisFun (Fin 2) ℂ

private def qubitProj (i : Fin 2) : Qubit →L[ℂ] Qubit :=
  InnerProductSpace.rankOne ℂ (qubitBasis i) (qubitBasis i)

private lemma inner_qubitBasis (i j : Fin 2) :
    ⟪qubitBasis i, qubitBasis j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp qubitBasis.orthonormal i j

private lemma qubitProj_comp (i j : Fin 2) :
    qubitProj i ∘L qubitProj j = if i = j then qubitProj i else 0 := by
  rw [qubitProj, qubitProj, InnerProductSpace.rankOne_comp_rankOne, inner_qubitBasis]
  split_ifs with h <;> simp [h]

private lemma qubitProj_zero_add_one : qubitProj 0 + qubitProj 1 = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hrepr := qubitBasis.sum_repr' v; rw [Fin.sum_univ_two] at hrepr
  simpa [qubitProj, add_apply, InnerProductSpace.rankOne_apply] using hrepr

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ r :=
  (RCLike.ofReal_nonneg (K := ℂ)).mpr hr

-- Non-scalar full-rank qubit reference density operator `ρ = (9 / 25) P₀ + (16 / 25) P₁`.
private def qubitRefState : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((9 / 25 : ℝ) : ℂ) • qubitProj 0 + ((16 / 25 : ℝ) : ℂ) • qubitProj 1

-- Basis dephasing (pinching) channel `D(X) = P₀ X P₀ + P₁ X P₁`.
private def qubitDephasing :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  sandwichMap (qubitProj 0) (qubitProj 0) + sandwichMap (qubitProj 1) (qubitProj 1)

-- Non-scalar qubit witness verifying strict positivity, unit trace, non-scalarity, steady-state
-- invariance, and exact Petz recovery on `EuclideanSpace ℂ (Fin 2)`.
private theorem qubitRefState_petzRecovery_example :
    IsDensityOperator qubitRefState.toLinearMap ∧ IsStrictlyPositive qubitRefState ∧
    (∀ c : ℂ, qubitRefState ≠ c • 1) ∧ qubitDephasing ≠ LinearMap.id ∧
    qubitDephasing qubitRefState = qubitRefState ∧
    petzRecovery qubitRefState qubitDephasing qubitRefState = qubitRefState ∧
    (∀ n : ℕ, petzRecovery qubitRefState (qubitDephasing ^ n) =
      (petzRecovery qubitRefState qubitDephasing) ^ n) := by
  -- Step 1: Verify positivity, unit trace, and strict positivity of `qubitRefState`.
  have hPi : ∀ i, (qubitProj i).IsPositive := fun _ ↦ InnerProductSpace.isPositive_rankOne_self _
  have hρ_pos : qubitRefState.IsPositive :=
    ((hPi 0).smul_of_nonneg (ofReal_nonneg_complex (by norm_num))).add
      ((hPi 1).smul_of_nonneg (ofReal_nonneg_complex (by norm_num)))
  have htr_P : ∀ i, LinearMap.trace ℂ Qubit (qubitProj i).toLinearMap = 1 := fun i ↦ by
    rw [qubitProj, InnerProductSpace.trace_rankOne, inner_qubitBasis]; simp
  have hρ_dens : IsDensityOperator qubitRefState.toLinearMap := by
    rw [isDensityOperator_iff]; refine ⟨hρ_pos.toLinearMap, ?_⟩
    simp only [qubitRefState, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, htr_P, smul_eq_mul]; norm_num
  have hlo : (9 / 25 : ℝ) • (1 : Qubit →L[ℂ] Qubit) ≤ qubitRefState := by
    have hdiff : qubitRefState - (9 / 25 : ℝ) • (1 : Qubit →L[ℂ] Qubit) =
        ((7 / 25 : ℝ) : ℂ) • qubitProj 1 := by
      rw [qubitRefState, ← qubitProj_zero_add_one]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [sub_apply, add_apply, smul_apply]
      rw [← algebraMap_smul ℂ (9 / 25 : ℝ), RCLike.algebraMap_eq_ofReal]
      module
    rw [ContinuousLinearMap.le_def, hdiff]
    exact (hPi 1).smul_of_nonneg (ofReal_nonneg_complex (by norm_num))
  have hρ_strict : IsStrictlyPositive qubitRefState :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hρ_pos.isSelfAdjoint (by norm_num) hlo
  -- Step 2: Show `qubitRefState` is non-scalar and `qubitDephasing` is non-trivial.
  have hnonscalar : ∀ c : ℂ, qubitRefState ≠ c • 1 := fun c hc ↦ by
    have h0 := congrArg (fun T : Qubit →L[ℂ] Qubit ↦ ⟪qubitBasis 0, T (qubitBasis 0)⟫_ℂ) hc
    have h1 := congrArg (fun T : Qubit →L[ℂ] Qubit ↦ ⟪qubitBasis 1, T (qubitBasis 1)⟫_ℂ) hc
    simp only [qubitRefState, qubitProj, add_apply, smul_apply, one_apply_eq_self,
      InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
      inner_qubitBasis] at h0 h1
    norm_num at h0 h1; linarith [congrArg Complex.re (h0.trans h1.symm)]
  have hD_ne : qubitDephasing ≠ LinearMap.id := fun hD ↦ by
    let E01 : Qubit →L[ℂ] Qubit := InnerProductSpace.rankOne ℂ (qubitBasis 0) (qubitBasis 1)
    have happ := congrArg (fun T : Qubit →L[ℂ] Qubit ↦ ⟪qubitBasis 0, T (qubitBasis 1)⟫_ℂ)
      (DFunLike.congr_fun hD E01)
    simp only [qubitDephasing, LinearMap.add_apply, LinearMap.id_apply, sandwichMap_apply,
      qubitProj, E01, add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
      map_smul, inner_add_right, inner_smul_right, inner_qubitBasis] at happ
    norm_num at happ
  -- Step 3: Verify steady-state invariance, trace preservation, and exact Petz recovery.
  have hD_steady : qubitDephasing qubitRefState = qubitRefState := by
    simp only [qubitDephasing, qubitRefState, LinearMap.add_apply, map_add, map_smul,
      sandwichMap_apply]
    have hc : ∀ i j : Fin 2, qubitProj i ∘L qubitProj j ∘L qubitProj i =
        if i = j then qubitProj i else 0 := fun i j ↦ by
      rw [← ContinuousLinearMap.comp_assoc, qubitProj_comp]
      split_ifs with h <;> simp [h, qubitProj_comp]
    simp [hc]
  have hP_adj : ∀ i, (qubitProj i).adjoint = qubitProj i := fun _ ↦
    InnerProductSpace.adjoint_rankOne _ _
  have hD_tp : ∀ X : Qubit →L[ℂ] Qubit,
      LinearMap.trace ℂ Qubit (qubitDephasing X).toLinearMap =
        LinearMap.trace ℂ Qubit X.toLinearMap := fun X ↦ by
    rw [← hsInner_one_left, ← hsInner_one_left X, qubitDephasing, LinearMap.add_apply,
      hsInner_add_right, ← hsInner_hsAdjoint_left, ← hsInner_hsAdjoint_left,
      hsAdjoint_sandwichMap, hsAdjoint_sandwichMap, hP_adj, hP_adj, sandwichMap_apply,
      sandwichMap_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.id_comp, ← ContinuousLinearMap.one_def, qubitProj_comp, qubitProj_comp]
    simp [← hsInner_add_left, qubitProj_zero_add_one]
  exact ⟨hρ_dens, hρ_strict, hnonscalar, hD_ne, hD_steady,
    petzRecovery_apply_steady hρ_strict hD_steady hD_tp, petzRecovery_pow hρ_strict hD_steady⟩

example :
    IsDensityOperator qubitRefState.toLinearMap ∧ IsStrictlyPositive qubitRefState ∧
    (∀ c : ℂ, qubitRefState ≠ c • 1) ∧ qubitDephasing ≠ LinearMap.id ∧
    qubitDephasing qubitRefState = qubitRefState ∧
    petzRecovery qubitRefState qubitDephasing qubitRefState = qubitRefState ∧
    (∀ n : ℕ, petzRecovery qubitRefState (qubitDephasing ^ n) =
      (petzRecovery qubitRefState qubitDephasing) ^ n) :=
  qubitRefState_petzRecovery_example

end QubitWitness

end PaperLib.QuantumInformation
