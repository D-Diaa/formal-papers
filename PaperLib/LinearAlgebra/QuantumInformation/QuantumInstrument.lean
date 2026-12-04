/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.LinearAlgebra.QuantumInformation.POVM

/-!
# Quantum Channels, Dual Maps, Depolarizing Channels, and Quantum Instruments

This module develops finite-dimensional quantum channels (completely positive trace-preserving
linear maps), Hilbert–Schmidt dual superoperators in the Heisenberg picture, Kraus-form
superoperators, the depolarizing channel, quantum instruments, POVM compatibility, and Lüders'
measurement instrument, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Block-operator positivity (`LinearMap.blockOp`), complete positivity of superoperators
   (`QuantumInformation.IsCompletelyPositiveSuperop`), positivity preservation, and Kraus
   superoperators (`QuantumInformation.krausLinearSuperop`).
2. Hilbert–Schmidt dual superoperators (`QuantumInformation.superopDual`), trace-preserving maps
   (`QuantumInformation.IsTracePreservingSuperop`), quantum channels
   (`QuantumInformation.IsOperatorChannel`), and pullback of POVMs under dual channels
   (`QuantumInformation.IsOperatorPOVM.superopDual`).
3. The depolarizing channel (`QuantumInformation.operatorDepolarizingChannel`), complete positivity
   and trace preservation for $t \in [0, 1]$ (and $t \in [-\frac{1}{3}, 1]$ in dimension $2$), and
   its Heisenberg dual action.
4. Quantum instruments (`QuantumInformation.IsOperatorInstrument`), POVM-compatible instruments
   (`QuantumInformation.IsCompatibleOperatorInstrument`), Lüders' instrument
   (`QuantumInformation.ludersInstrument`), and concrete non-vacuity and separation witnesses.

## Main definitions

* `LinearMap.blockOp`: the block linear operator on $\ell^2(\mathrm{Fin}\,k; H)$ associated with a
  $k \times k$ family of endomorphisms.
* `QuantumInformation.IsCompletelyPositiveSuperop`, `QuantumInformation.krausLinearSuperop`:
  complete positivity of linear superoperators and Kraus-form superoperators.
* `QuantumInformation.superopDual`, `QuantumInformation.IsTracePreservingSuperop`,
  `QuantumInformation.IsOperatorChannel`: Heisenberg-picture Hilbert–Schmidt dual superoperators,
  trace preservation, and quantum channels.
* `QuantumInformation.operatorDepolarizingChannel`: the depolarizing superoperator $\Gamma^t_H$.
* `QuantumInformation.IsOperatorInstrument`, `QuantumInformation.IsCompatibleOperatorInstrument`,
  `QuantumInformation.ludersInstrument`: finite-outcome quantum instruments, POVM compatibility,
  and Lüders' measurement instrument.

## Main results

* `QuantumInformation.IsCompletelyPositiveSuperop.isPositive`,
  `QuantumInformation.isCompletelyPositiveSuperop_krausLinearSuperop`: positivity preservation and
  complete positivity of Kraus-form superoperators.
* `QuantumInformation.trace_mul_superopDual`,
  `QuantumInformation.isTracePreservingSuperop_iff_superopDual_one`,
  `QuantumInformation.IsCompletelyPositiveSuperop.superopDual`,
  `QuantumInformation.IsOperatorPOVM.superopDual`: Hilbert–Schmidt duality, trace-preservation
  characterization via unitality of the dual, positivity of duals, and POVM pullback.
* `QuantumInformation.superopDual_depolarizingChannel`,
  `QuantumInformation.isOperatorChannel_operatorDepolarizingChannel`,
  `QuantumInformation.isQuantumChannel_depolarizingChannel_qubit`: self-duality and channel
  validity of the depolarizing map in arbitrary finite dimension ($t \in [0, 1]$) and in the qubit
  regime ($t \in [-1/3, 1]$).
* `QuantumInformation.IsOperatorInstrument.sum_isQuantumChannel`,
  `QuantumInformation.isOperatorInstrument_ludersInstrument`,
  `QuantumInformation.isCompatibleInstrument_ludersInstrument`: marginal channel law and
  POVM compatibility of Lüders' instrument.

## References

* J. Watrous, *The Theory of Quantum Information* (2018), Cambridge University Press,
  DOI: 10.1017/9781316848142, ISBN 978-1-107-18056-7.
* K. Kraus, *States, Effects, and Operations: Fundamental Notions of Quantum Theory* (1983),
  Lecture Notes in Physics 190, Springer-Verlag, Berlin, ISBN 3-540-12732-1.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010),
  10th anniversary ed., Cambridge University Press, ISBN 978-1-107-00217-3.
* E. B. Davies and J. T. Lewis, *An operational approach to quantum probability*,
  Comm. Math. Phys. 17 (1970), no. 3, 239–260, DOI: 10.1007/bf01647093.
* M.-D. Choi, *Completely positive linear maps on complex matrices*,
  Linear Algebra Appl. 10 (1975), no. 3, 285–290, DOI: 10.1016/0024-3795(75)90075-0.

## Tags

quantum channel, completely positive map, Kraus representation, Heisenberg dual,
depolarizing channel, quantum instrument, Lüders instrument, POVM
-/

public section

section BlockOperator

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The block linear operator on $\ell^2(\mathrm{Fin}\,k; H)$ induced by a $k \times k$ family of
endomorphisms $M : \mathrm{Fin}\,k \to \mathrm{Fin}\,k \to (H \to_{\mathbb{K}} H)$. -/
@[expose] def blockOp {k : ℕ} (M : Fin k → Fin k → (H →ₗ[𝕜] H)) :
    PiLp 2 (fun _ : Fin k ↦ H) →ₗ[𝕜] PiLp 2 (fun _ : Fin k ↦ H) where
  toFun x := WithLp.toLp 2 fun i ↦ ∑ j, M i j (x j)
  map_add' x y := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.smul_sum]

/-- Coordinate evaluation of `LinearMap.blockOp`. -/
@[simp, grind =]
lemma blockOp_apply {k : ℕ} (M : Fin k → Fin k → (H →ₗ[𝕜] H))
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (i : Fin k) :
    blockOp M x i = ∑ j, M i j (x j) :=
  rfl

end LinearMap

end BlockOperator

section QuantumChannels

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

private lemma rankOne_mul_rankOne_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u₁ v₁ u₂ v₂ : H) :
    (InnerProductSpace.rankOne ℂ u₁ v₁ : H →ₗ[ℂ] H) *
      (InnerProductSpace.rankOne ℂ u₂ v₂ : H →ₗ[ℂ] H) =
      ⟪v₁, u₂⟫_ℂ • (InnerProductSpace.rankOne ℂ u₁ v₂ : H →ₗ[ℂ] H) := by
  ext x
  simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    LinearMap.smul_apply, inner_smul_right, smul_smul]
  rw [mul_comm]

private lemma rankOne_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (u v : H) :
    (InnerProductSpace.rankOne ℂ u v : H →ₗ[ℂ] H).adjoint =
      (InnerProductSpace.rankOne ℂ v u : H →ₗ[ℂ] H) := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private lemma adjoint_smul_eq {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (c : ℂ) (T : H →ₗ[ℂ] K) :
    (c • T).adjoint = star c • T.adjoint :=
  LinearMap.adjoint.map_smulₛₗ c T

private lemma sum_inner_smul_basis {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) (x : H) :
    (∑ i : ι, ⟪b i, x⟫_ℂ • b i) = x := by
  simpa only [b.repr_apply_apply] using b.sum_repr x

private lemma linearMap_eq_sum_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →ₗ[ℂ] H) :
    T = ∑ i, ∑ j, ⟪stdOrthonormalBasis ℂ H i, T (stdOrthonormalBasis ℂ H j)⟫_ℂ •
      (InnerProductSpace.rankOne ℂ (stdOrthonormalBasis ℂ H i)
        (stdOrthonormalBasis ℂ H j) : H →ₗ[ℂ] H) := by
  set b := stdOrthonormalBasis ℂ H
  refine b.toBasis.ext fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
  have hk : ∀ j, (∑ i, ⟪b i, T (b j)⟫_ℂ • (⟪b j, b k⟫_ℂ • b i)) =
      ⟪b j, b k⟫_ℂ • T (b j) := fun j ↦ by
    have hcomm : ∀ i, ⟪b i, T (b j)⟫_ℂ • (⟪b j, b k⟫_ℂ • b i) =
        ⟪b j, b k⟫_ℂ • (⟪b i, T (b j)⟫_ℂ • b i) := fun i ↦ smul_comm _ _ _
    simp_rw [hcomm, ← Finset.smul_sum, sum_inner_smul_basis b (T (b j))]
  rw [Finset.sum_comm]
  simp_rw [hk]
  rw [Finset.sum_eq_single k]
  · simp [b.orthonormal.1 k]
  · intro j _ hjk
    simp [b.orthonormal.2 hjk]
  · intro hk'
    exact absurd (Finset.mem_univ k) hk'

private lemma trace_rankOne_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (u v : H) :
    LinearMap.trace ℂ H (InnerProductSpace.rankOne ℂ u v : H →ₗ[ℂ] H) = ⟪v, u⟫_ℂ := by
  simpa using InnerProductSpace.trace_rankOne u v

private lemma trace_rankOne_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (v u : H) (T : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H ((InnerProductSpace.rankOne ℂ v u : H →ₗ[ℂ] H) * T) = ⟪u, T v⟫_ℂ := by
  have hcomp :
      (InnerProductSpace.rankOne ℂ v u : H →ₗ[ℂ] H) * T =
        (InnerProductSpace.rankOne ℂ v (T.adjoint u) : H →ₗ[ℂ] H) := by
    ext x
    simp [LinearMap.adjoint_inner_left]
  rw [hcomp, trace_rankOne_eq_inner, LinearMap.adjoint_inner_left]

private lemma rankOne_unit_smul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℂ) (hc : star c * c = 1) (w : H) :
    (InnerProductSpace.rankOne ℂ (c • w) (c • w) : H →ₗ[ℂ] H) =
      (InnerProductSpace.rankOne ℂ w w : H →ₗ[ℂ] H) := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right]
  calc
    (starRingEnd ℂ) c * ⟪w, x⟫_ℂ * (c * ⟪y, w⟫_ℂ)
        = (star c * c) * (⟪w, x⟫_ℂ * ⟪y, w⟫_ℂ) := by
          simp only [RCLike.star_def]
          ring
    _ = ⟪w, x⟫_ℂ * ⟪y, w⟫_ℂ := by rw [hc, one_mul]

private lemma four_smul_rankOne_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v u : H) :
    (4 : ℂ) • (InnerProductSpace.rankOne ℂ v u : H →ₗ[ℂ] H) =
      (InnerProductSpace.rankOne ℂ (v + u) (v + u) : H →ₗ[ℂ] H) -
        (InnerProductSpace.rankOne ℂ (v - u) (v - u) : H →ₗ[ℂ] H) +
        Complex.I • (InnerProductSpace.rankOne ℂ (v + Complex.I • u)
          (v + Complex.I • u) : H →ₗ[ℂ] H) -
        Complex.I • (InnerProductSpace.rankOne ℂ (v - Complex.I • u)
          (v - Complex.I • u) : H →ₗ[ℂ] H) := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun w ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_add_left,
    inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right,
    Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma star_trace_eq_trace_adjoint {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] K) :
    star (LinearMap.trace ℂ K T) = LinearMap.trace ℂ K T.adjoint := by
  let bK := stdOrthonormalBasis ℂ K
  rw [LinearMap.trace_eq_sum_inner T bK, LinearMap.trace_eq_sum_inner T.adjoint bK, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.adjoint_inner_right, ← starRingEnd_apply, inner_conj_symm]

/-- A $\mathbb{C}$-linear superoperator $\Phi : \mathrm{End}_{\mathbb{C}}(H) \to
\mathrm{End}_{\mathbb{C}}(K)$ is completely positive if for every $k \in \mathbb{N}$ and every
positive block operator $M = [M_{ij}]_{i,j < k}$, the block operator $[\Phi(M_{ij})]_{i,j < k}$
is positive. -/
@[expose] def IsCompletelyPositiveSuperop {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) : Prop :=
  ∀ (k : ℕ) (M : Fin k → Fin k → (H →ₗ[ℂ] H)),
    (LinearMap.blockOp M).IsPositive →
      (LinearMap.blockOp fun i j ↦ Φ (M i j)).IsPositive

/-- Unfolding characterization of `IsCompletelyPositiveSuperop`. -/
@[simp, grind =]
lemma isCompletelyPositiveSuperop_iff {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) :
    IsCompletelyPositiveSuperop Φ ↔
      ∀ (k : ℕ) (M : Fin k → Fin k → (H →ₗ[ℂ] H)),
        (LinearMap.blockOp M).IsPositive →
          (LinearMap.blockOp fun i j ↦ Φ (M i j)).IsPositive :=
  Iff.rfl

/-- Every completely positive superoperator maps positive operators to positive operators. -/
theorem IsCompletelyPositiveSuperop.isPositive {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)} (hΦ : IsCompletelyPositiveSuperop Φ)
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) : (Φ ρ).IsPositive := by
  let M : Fin 1 → Fin 1 → (H →ₗ[ℂ] H) := fun _ _ ↦ ρ
  have hM : (LinearMap.blockOp M).IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [PiLp.inner_apply, Fin.sum_univ_one, LinearMap.blockOp_apply, M]
      exact hρ.isSymmetric (x 0) (y 0)
    · simp only [PiLp.inner_apply, Fin.sum_univ_one, LinearMap.blockOp_apply, M]
      exact hρ.re_inner_nonneg_left (x 0)
  have hN := hΦ 1 M hM
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have hsym := hN.isSymmetric (WithLp.toLp 2 fun _ ↦ u) (WithLp.toLp 2 fun _ ↦ v)
    simpa only [PiLp.inner_apply, Fin.sum_univ_one, LinearMap.blockOp_apply,
      WithLp.ofLp_toLp, M] using hsym
  · have hpos := hN.re_inner_nonneg_left (WithLp.toLp 2 fun _ ↦ u)
    simpa only [PiLp.inner_apply, Fin.sum_univ_one, LinearMap.blockOp_apply,
      WithLp.ofLp_toLp, M] using hpos

/-- The sum of two completely positive superoperators is completely positive. -/
theorem IsCompletelyPositiveSuperop.add {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Φ Ψ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)} (hΦ : IsCompletelyPositiveSuperop Φ)
    (hΨ : IsCompletelyPositiveSuperop Ψ) : IsCompletelyPositiveSuperop (Φ + Ψ) := by
  intro k M hM
  have hblock :
      LinearMap.blockOp (fun i j ↦ (Φ + Ψ) (M i j)) =
        LinearMap.blockOp (fun i j ↦ Φ (M i j)) + LinearMap.blockOp (fun i j ↦ Ψ (M i j)) := by
    ext x i
    simp [Finset.sum_add_distrib]
  rw [hblock]
  exact (hΦ k M hM).add (hΨ k M hM)

/-- Scaling a completely positive superoperator by a nonnegative real scalar preserves complete
positivity. -/
theorem IsCompletelyPositiveSuperop.smul {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)} (hΦ : IsCompletelyPositiveSuperop Φ)
    {c : ℝ} (hc : 0 ≤ c) : IsCompletelyPositiveSuperop ((c : ℂ) • Φ) := by
  intro k M hM
  have hblock :
      LinearMap.blockOp (fun i j ↦ ((c : ℂ) • Φ) (M i j)) =
        (c : ℂ) • LinearMap.blockOp (fun i j ↦ Φ (M i j)) := by
    ext x i
    simp [Finset.smul_sum]
  rw [hblock]
  have hc' : (0 : ℂ) ≤ (c : ℂ) := Complex.nonneg_iff.mpr ⟨hc, rfl⟩
  exact (hΦ k M hM).smul_of_nonneg hc'

/-- The identity superoperator is completely positive. -/
theorem isCompletelyPositiveSuperop_id (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    IsCompletelyPositiveSuperop (LinearMap.id : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :=
  fun _ _ hM ↦ hM

/-- The composition of two completely positive superoperators is completely positive. -/
theorem isCompletelyPositiveSuperop_comp {H K L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {Ψ : (K →ₗ[ℂ] K) →ₗ[ℂ] (L →ₗ[ℂ] L)} {Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)}
    (hΨ : IsCompletelyPositiveSuperop Ψ) (hΦ : IsCompletelyPositiveSuperop Φ) :
    IsCompletelyPositiveSuperop (Ψ ∘ₗ Φ) :=
  fun k M hM ↦ hΨ k (fun i j ↦ Φ (M i j)) (hΦ k M hM)

/-- The Kraus-form superoperator $\rho \mapsto \sum_s L_s \rho L_s^\dagger$ induced by a finite
family of Kraus operators $L : \iota \to (H \to_{\mathbb{C}} K)$. -/
@[expose] noncomputable def krausLinearSuperop {ι H K : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (L : ι → (H →ₗ[ℂ] K)) : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K) where
  toFun ρ := ∑ s, L s ∘ₗ ρ ∘ₗ (L s).adjoint
  map_add' ρ₁ ρ₂ := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext x
    simp [Finset.smul_sum]

/-- Definitional expansion of `krausLinearSuperop`. -/
lemma krausLinearSuperop_def {ι H K : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (L : ι → (H →ₗ[ℂ] K)) :
    krausLinearSuperop L =
      { toFun := fun ρ ↦ ∑ s, L s ∘ₗ ρ ∘ₗ (L s).adjoint
        map_add' := fun ρ₁ ρ₂ ↦ by ext x; simp [Finset.sum_add_distrib]
        map_smul' := fun c ρ ↦ by ext x; simp [Finset.smul_sum] } :=
  rfl

/-- Evaluation of `krausLinearSuperop` on an operator $\rho : H \to_{\mathbb{C}} H$. -/
@[simp, grind =]
lemma krausLinearSuperop_apply {ι H K : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (L : ι → (H →ₗ[ℂ] K)) (ρ : H →ₗ[ℂ] H) :
    krausLinearSuperop L ρ = ∑ s, L s ∘ₗ ρ ∘ₗ (L s).adjoint :=
  rfl

/-- Every Kraus-form superoperator $\rho \mapsto \sum_s L_s \rho L_s^\dagger$ is completely
positive. -/
theorem isCompletelyPositiveSuperop_krausLinearSuperop {ι H K : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (L : ι → (H →ₗ[ℂ] K)) :
    IsCompletelyPositiveSuperop (krausLinearSuperop L) := by
  intro k M hM
  have hinner :
      ∀ x y : PiLp 2 (fun _ : Fin k ↦ K),
        ⟪LinearMap.blockOp (fun i j ↦ krausLinearSuperop L (M i j)) x, y⟫_ℂ =
          ∑ s : ι,
            ⟪LinearMap.blockOp M (WithLp.toLp 2 fun j ↦ (L s).adjoint (x j)),
              WithLp.toLp 2 fun i ↦ (L s).adjoint (y i)⟫_ℂ := by
    intro x y
    calc
      ⟪LinearMap.blockOp (fun i j ↦ krausLinearSuperop L (M i j)) x, y⟫_ℂ
          = ∑ i : Fin k, ∑ j : Fin k, ∑ s : ι,
              ⟪L s (M i j ((L s).adjoint (x j))), y i⟫_ℂ := by
            simp only [PiLp.inner_apply, LinearMap.blockOp_apply, krausLinearSuperop_apply,
              LinearMap.sum_apply, LinearMap.comp_apply, sum_inner]
      _ = ∑ i : Fin k, ∑ s : ι, ∑ j : Fin k,
              ⟪M i j ((L s).adjoint (x j)), (L s).adjoint (y i)⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            exact (LinearMap.adjoint_inner_right (L s) (M i j ((L s).adjoint (x j))) (y i)).symm
      _ = ∑ s : ι, ∑ i : Fin k, ∑ j : Fin k,
              ⟪M i j ((L s).adjoint (x j)), (L s).adjoint (y i)⟫_ℂ := Finset.sum_comm
      _ = ∑ s : ι,
            ⟪LinearMap.blockOp M (WithLp.toLp 2 fun j ↦ (L s).adjoint (x j)),
              WithLp.toLp 2 fun i ↦ (L s).adjoint (y i)⟫_ℂ := by
            simp only [PiLp.inner_apply, LinearMap.blockOp_apply, sum_inner]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hinner x y, ← inner_conj_symm x (LinearMap.blockOp _ y), hinner y x,
      starRingEnd_apply, star_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← starRingEnd_apply, inner_conj_symm]
    exact hM.isSymmetric _ _
  · rw [hinner x x]
    change 0 ≤ Complex.reAddGroupHom (∑ s : ι, _)
    rw [map_sum]
    exact Finset.sum_nonneg fun s _ ↦ hM.re_inner_nonneg_left _

/-- The Hilbert–Schmidt dual superoperator $\Phi^* : \mathrm{End}_{\mathbb{C}}(K) \to
\mathrm{End}_{\mathbb{C}}(H)$ of a linear superoperator $\Phi : \mathrm{End}_{\mathbb{C}}(H) \to
\mathrm{End}_{\mathbb{C}}(K)$ on finite-dimensional complex inner product spaces. -/
@[expose] noncomputable def superopDual {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) :
    (K →ₗ[ℂ] K) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun X :=
    let b := stdOrthonormalBasis ℂ H
    ∑ i, ∑ j,
      LinearMap.trace ℂ K (Φ (InnerProductSpace.rankOne ℂ (b j) (b i)) * X) •
        (InnerProductSpace.rankOne ℂ (b i) (b j) : H →ₗ[ℂ] H)
  map_add' X Y := by
    dsimp only
    simp_rw [mul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_smul_comm, map_smul,
      RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_smul, ← Finset.smul_sum]

/-- Hilbert–Schmidt duality identity: $\mathrm{Tr}(\Phi(\rho) X) = \mathrm{Tr}(\rho\,\Phi^*(X))$
for all $\rho \in \mathrm{End}_{\mathbb{C}}(H)$ and $X \in \mathrm{End}_{\mathbb{C}}(K)$. -/
theorem trace_mul_superopDual {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) (ρ : H →ₗ[ℂ] H) (X : K →ₗ[ℂ] K) :
    LinearMap.trace ℂ K (Φ ρ * X) = LinearMap.trace ℂ H (ρ * superopDual Φ X) := by
  set b := stdOrthonormalBasis ℂ H with hb
  have hbasis : ∀ p q,
      LinearMap.trace ℂ K (Φ (InnerProductSpace.rankOne ℂ (b p) (b q)) * X) =
        LinearMap.trace ℂ H
          ((InnerProductSpace.rankOne ℂ (b p) (b q) : H →ₗ[ℂ] H) * superopDual Φ X) := by
    intro p q
    dsimp only [superopDual, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [← hb, Finset.mul_sum, mul_smul_comm, rankOne_mul_rankOne_eq, map_sum, map_smul,
      trace_rankOne_eq_inner]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp [b.orthonormal.1 p, b.orthonormal.1 q]
      · intro j _ hjp
        simp [b.orthonormal.2 hjp]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    · intro i _ hiq
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [b.orthonormal.2 hiq.symm]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  conv_lhs => rw [linearMap_eq_sum_rankOne ρ]
  conv_rhs => rw [linearMap_eq_sum_rankOne ρ]
  simp only [← hb, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hbasis]

private lemma inner_superopDual_eq_trace {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K))
    (X : K →ₗ[ℂ] K) (u v : H) :
    ⟪u, superopDual Φ X v⟫_ℂ =
      LinearMap.trace ℂ K (Φ (InnerProductSpace.rankOne ℂ v u) * X) := by
  rw [← trace_rankOne_mul v u (superopDual Φ X), ← trace_mul_superopDual]

private lemma adjoint_map_rankOne_of_cp {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)}
    (hΦ : IsCompletelyPositiveSuperop Φ) (v u : H) :
    (Φ (InnerProductSpace.rankOne ℂ v u)).adjoint = Φ (InnerProductSpace.rankOne ℂ u v) := by
  have hpos_sym : ∀ w : H,
      (Φ (InnerProductSpace.rankOne ℂ w w)).adjoint =
        Φ (InnerProductSpace.rankOne ℂ w w) := fun w ↦
    (hΦ.isPositive ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self w))).adjoint_eq
  have h4vu := congr_arg Φ (four_smul_rankOne_eq v u)
  have h4uv := congr_arg Φ (four_smul_rankOne_eq u v)
  simp only [LinearMap.map_sub, LinearMap.map_add, LinearMap.map_smul] at h4vu h4uv
  have hneg : v - u = (-1 : ℂ) • (u - v) := by
    simp only [neg_smul, one_smul, neg_sub]
  have hi1_vec : v + Complex.I • u = Complex.I • (u - Complex.I • v) := by
    simp only [smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add, add_comm]
  have hi2_vec : v - Complex.I • u = (-Complex.I) • (u + Complex.I • v) := by
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, add_comm,
      sub_eq_add_neg]
  have hrank_neg :
      (InnerProductSpace.rankOne ℂ (v - u) (v - u) : H →ₗ[ℂ] H) =
        (InnerProductSpace.rankOne ℂ (u - v) (u - v) : H →ₗ[ℂ] H) := by
    rw [hneg]
    exact rankOne_unit_smul_self (-1) (by simp) (u - v)
  have hi1 :
      (InnerProductSpace.rankOne ℂ (v + Complex.I • u) (v + Complex.I • u) : H →ₗ[ℂ] H) =
        (InnerProductSpace.rankOne ℂ (u - Complex.I • v) (u - Complex.I • v) : H →ₗ[ℂ] H) := by
    rw [hi1_vec]
    exact rankOne_unit_smul_self Complex.I (by simp [RCLike.star_def, Complex.conj_I]) _
  have hi2 :
      (InnerProductSpace.rankOne ℂ (v - Complex.I • u) (v - Complex.I • u) : H →ₗ[ℂ] H) =
        (InnerProductSpace.rankOne ℂ (u + Complex.I • v) (u + Complex.I • v) : H →ₗ[ℂ] H) := by
    rw [hi2_vec]
    exact rankOne_unit_smul_self (-Complex.I) (by simp [RCLike.star_def, Complex.conj_I]) _
  have heq4 :
      (4 : ℂ) • (Φ (InnerProductSpace.rankOne ℂ v u)).adjoint =
        (4 : ℂ) • Φ (InnerProductSpace.rankOne ℂ u v) := by
    calc
      (4 : ℂ) • (Φ (InnerProductSpace.rankOne ℂ v u)).adjoint
          = ((4 : ℂ) • Φ (InnerProductSpace.rankOne ℂ v u)).adjoint := by
        rw [adjoint_smul_eq]
        norm_num
      _ = Φ (InnerProductSpace.rankOne ℂ (v + u) (v + u)) -
            Φ (InnerProductSpace.rankOne ℂ (v - u) (v - u)) -
            Complex.I • Φ (InnerProductSpace.rankOne ℂ (v + Complex.I • u)
              (v + Complex.I • u)) +
            Complex.I • Φ (InnerProductSpace.rankOne ℂ (v - Complex.I • u)
              (v - Complex.I • u)) := by
        rw [h4vu, map_sub LinearMap.adjoint, map_add LinearMap.adjoint,
          map_sub LinearMap.adjoint, adjoint_smul_eq, adjoint_smul_eq,
          hpos_sym, hpos_sym, hpos_sym, hpos_sym]
        simp only [RCLike.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
        abel
      _ = Φ (InnerProductSpace.rankOne ℂ (u + v) (u + v)) -
            Φ (InnerProductSpace.rankOne ℂ (u - v) (u - v)) -
            Complex.I • Φ (InnerProductSpace.rankOne ℂ (u - Complex.I • v)
              (u - Complex.I • v)) +
            Complex.I • Φ (InnerProductSpace.rankOne ℂ (u + Complex.I • v)
              (u + Complex.I • v)) := by
        rw [add_comm v u, hrank_neg, hi1, hi2]
      _ = (4 : ℂ) • Φ (InnerProductSpace.rankOne ℂ u v) := by
        rw [h4uv]
        abel
  exact smul_right_injective (K →ₗ[ℂ] K) (by norm_num : (4 : ℂ) ≠ 0) heq4

/-- A linear superoperator $\Phi : \mathrm{End}_{\mathbb{C}}(H) \to
\mathrm{End}_{\mathbb{C}}(K)$ is trace-preserving if $\mathrm{Tr}(\Phi(\rho)) = \mathrm{Tr}(\rho)$
for every $\rho \in \mathrm{End}_{\mathbb{C}}(H)$. -/
@[expose] def IsTracePreservingSuperop {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) : Prop :=
  ∀ ρ : H →ₗ[ℂ] H, LinearMap.trace ℂ K (Φ ρ) = LinearMap.trace ℂ H ρ

/-- Unfolding characterization of `IsTracePreservingSuperop`. -/
@[simp, grind =]
lemma isTracePreservingSuperop_iff {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) :
    IsTracePreservingSuperop Φ ↔
      ∀ ρ : H →ₗ[ℂ] H, LinearMap.trace ℂ K (Φ ρ) = LinearMap.trace ℂ H ρ :=
  Iff.rfl

/-- A superoperator $\Phi$ is trace-preserving if and only if its Heisenberg dual is unital:
$\Phi^*(1) = 1$. -/
theorem isTracePreservingSuperop_iff_superopDual_one {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) :
    IsTracePreservingSuperop Φ ↔ superopDual Φ 1 = 1 := by
  constructor
  · intro hΦ
    refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    change ⟪u, superopDual Φ 1 v⟫_ℂ = ⟪u, v⟫_ℂ
    rw [inner_superopDual_eq_trace, mul_one, hΦ, trace_rankOne_eq_inner]
  · intro h1 ρ
    have h := trace_mul_superopDual Φ ρ 1
    rwa [mul_one, h1, mul_one] at h

/-- The Heisenberg dual of a completely positive superoperator preserves positivity. -/
theorem IsCompletelyPositiveSuperop.superopDual {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    {Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)} (hΦ : IsCompletelyPositiveSuperop Φ)
    {X : K →ₗ[ℂ] K} (hX : X.IsPositive) :
    (QuantumInformation.superopDual Φ X).IsPositive := by
  refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · rw [← inner_conj_symm (QuantumInformation.superopDual Φ X u) v,
      inner_superopDual_eq_trace, inner_superopDual_eq_trace, starRingEnd_apply,
      star_trace_eq_trace_adjoint]
    have hadj_mul :
        (Φ (InnerProductSpace.rankOne ℂ u v) * X).adjoint =
          X.adjoint * (Φ (InnerProductSpace.rankOne ℂ u v)).adjoint := by
      refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
      simp [mul_apply_eq_comp, LinearMap.adjoint_inner_right]
    rw [hadj_mul, hX.adjoint_eq, adjoint_map_rankOne_of_cp hΦ u v, LinearMap.trace_mul_comm]
  · rw [inner_re_symm, inner_superopDual_eq_trace]
    have hposv : (Φ (InnerProductSpace.rankOne ℂ v v)).IsPositive :=
      hΦ.isPositive ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
        (InnerProductSpace.isPositive_rankOne_self v))
    exact re_trace_mul_nonneg_of_isPositive hposv hX

/-- A quantum channel is a completely positive, trace-preserving linear superoperator between
operator spaces. -/
@[expose] def IsOperatorChannel {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) : Prop :=
  IsCompletelyPositiveSuperop Φ ∧ IsTracePreservingSuperop Φ

/-- Unfolding characterization of `IsOperatorChannel`. -/
@[simp, grind =]
lemma isOperatorChannel_iff {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) :
    IsOperatorChannel Φ ↔ IsCompletelyPositiveSuperop Φ ∧ IsTracePreservingSuperop Φ :=
  Iff.rfl

/-- Pulling back a POVM on $K$ along the Heisenberg dual $\Phi^*$ of a quantum channel $\Phi$ yields
a POVM on $H$. -/
theorem IsOperatorPOVM.superopDual {ι H K : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    {Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)} (hΦ : IsOperatorChannel Φ)
    {A : ι → (K →ₗ[ℂ] K)} (hA : IsOperatorPOVM A) :
    IsOperatorPOVM (fun i ↦ superopDual Φ (A i)) := by
  refine ⟨fun i ↦ hΦ.1.superopDual (hA.isPositive i), ?_⟩
  rw [← map_sum, hA.sum_eq_one, (isTracePreservingSuperop_iff_superopDual_one Φ).mp hΦ.2]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The depolarizing superoperator $\Gamma^t_H(\rho) = t\,\rho + (1 - t)\,\mathrm{Tr}(\rho)\,
\frac{1}{d}\mathrm{id}_H$ on $\mathrm{End}_{\mathbb{C}}(H)$. -/
@[expose] noncomputable def operatorDepolarizingChannel (t : ℝ) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun ρ := (t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • (LinearMap.trace ℂ H ρ • maximallyMixedState H)
  map_add' ρ₁ ρ₂ := by
    simp only [map_add, add_smul, smul_add]
    abel
  map_smul' c ρ := by
    ext x
    simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
      RingHom.id_apply, smul_eq_mul]
    congr 1 <;> congr 1 <;> ring

/-- Definitional expansion of `operatorDepolarizingChannel`. -/
lemma operatorDepolarizingChannel_def (t : ℝ) :
    operatorDepolarizingChannel H t =
      { toFun := fun ρ ↦
          (t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • (LinearMap.trace ℂ H ρ • maximallyMixedState H)
        map_add' := fun ρ₁ ρ₂ ↦ by
          simp only [map_add, add_smul, smul_add]
          abel
        map_smul' := fun c ρ ↦ by
          ext x
          simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
            RingHom.id_apply, smul_eq_mul]
          congr 1 <;> congr 1 <;> ring } :=
  rfl

/-- Evaluation of `operatorDepolarizingChannel H t` on an operator $\rho$. -/
@[simp, grind =]
lemma operatorDepolarizingChannel_apply (t : ℝ) (ρ : H →ₗ[ℂ] H) :
    operatorDepolarizingChannel H t ρ =
      (t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • (LinearMap.trace ℂ H ρ • maximallyMixedState H) :=
  rfl

variable {H} [FiniteDimensional ℂ H]

/-- The Heisenberg dual of `operatorDepolarizingChannel H t` is
$(\Gamma^t_H)^*(X) = t\,X + (1 - t)\,\mathrm{Tr}(X)\,\frac{1}{d}\mathrm{id}_H$. -/
theorem superopDual_depolarizingChannel (t : ℝ) (X : H →ₗ[ℂ] H) :
    superopDual (operatorDepolarizingChannel H t) X =
      (t : ℂ) • X + ((1 - t : ℝ) : ℂ) • (LinearMap.trace ℂ H X • maximallyMixedState H) := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [inner_superopDual_eq_trace, operatorDepolarizingChannel_apply, add_mul, smul_mul_assoc,
    maximallyMixedState_def, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, map_add,
    LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    trace_rankOne_mul, trace_rankOne_eq_inner]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    inner_add_right, inner_smul_right, smul_eq_mul]
  ring

/-- On any nontrivial finite-dimensional Hilbert space $H$, `operatorDepolarizingChannel H t` is a
quantum channel for every $t \in [0, 1]$. -/
theorem isOperatorChannel_operatorDepolarizingChannel [Nontrivial H] {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    IsOperatorChannel (operatorDepolarizingChannel H t) := by
  let d := Module.finrank ℂ H
  let b := stdOrthonormalBasis ℂ H
  let K : Fin d × Fin d → (H →ₗ[ℂ] H) := fun p ↦
    ((1 / Real.sqrt d : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ (b p.1) (b p.2) : H →ₗ[ℂ] H)
  have hK : ∀ ρ : H →ₗ[ℂ] H, krausLinearSuperop K ρ =
      LinearMap.trace ℂ H ρ • maximallyMixedState H := by
    intro ρ
    ext v
    have hadjK : ∀ p : Fin d × Fin d,
        (K p).adjoint =
          ((1 / Real.sqrt d : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ (b p.2) (b p.1) : H →ₗ[ℂ] H) := fun p ↦ by
      simp only [K, adjoint_smul_eq, rankOne_adjoint_eq, RCLike.star_def, Complex.conj_ofReal]
    simp_rw [krausLinearSuperop_apply, hadjK]
    simp only [K, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, maximallyMixedState_apply]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
    have hsq : ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) = ((d : ℂ)⁻¹) := by
      have hsq_real : (1 / Real.sqrt d : ℝ) * (1 / Real.sqrt d : ℝ) = (d : ℝ)⁻¹ := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le, one_div]
      rw [← Complex.ofReal_mul, hsq_real, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (x y : Fin d),
        ((1 / Real.sqrt d : ℝ) : ℂ) •
          (⟪b y, ρ (((1 / Real.sqrt d : ℝ) : ℂ) • (⟪b x, v⟫_ℂ • b y))⟫_ℂ • b x) =
          ⟪b y, ρ (b y)⟫_ℂ • (((d : ℂ)⁻¹ * ⟪b x, v⟫_ℂ) • b x) := fun x y ↦ by
      simp only [map_smul, inner_smul_right, smul_smul]
      congr 1
      calc
        ((1 / Real.sqrt d : ℝ) : ℂ) *
            (((1 / Real.sqrt d : ℝ) : ℂ) * ⟪b x, v⟫_ℂ * ⟪b y, ρ (b y)⟫_ℂ)
            = (((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
                ⟪b x, v⟫_ℂ * ⟪b y, ρ (b y)⟫_ℂ := by ring
        _ = ⟪b y, ρ (b y)⟫_ℂ * ((d : ℂ)⁻¹ * ⟪b x, v⟫_ℂ) := by
              rw [hsq]
              ring
    simp_rw [hterm, ← Finset.sum_smul]
    have htr : (∑ y : Fin d, ⟪b y, ρ (b y)⟫_ℂ) = LinearMap.trace ℂ H ρ :=
      (LinearMap.trace_eq_sum_inner ρ b).symm
    have hv : (∑ x : Fin d, ((d : ℂ)⁻¹ * ⟪b x, v⟫_ℂ) • b x) = (d : ℂ)⁻¹ • v := by
      simp_rw [mul_smul, ← Finset.smul_sum]
      rw [sum_inner_smul_basis b v]
    rw [htr, ← Finset.smul_sum, hv, smul_smul, mul_comm, ← smul_smul]
  have hdep_eq :
      operatorDepolarizingChannel H t =
        (t : ℂ) • (LinearMap.id : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) +
          ((1 - t : ℝ) : ℂ) • krausLinearSuperop K := by
    ext ρ x
    simp [hK ρ]
  refine ⟨?_, fun ρ ↦ ?_⟩
  · rw [hdep_eq]
    exact (isCompletelyPositiveSuperop_id H).smul ht0 |>.add
      ((isCompletelyPositiveSuperop_krausLinearSuperop K).smul (sub_nonneg.mpr ht1))
  · simp only [operatorDepolarizingChannel_apply, map_add, map_smul, smul_eq_mul,
      maximallyMixedState_def, LinearMap.trace_one]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    calc
      (t : ℂ) * LinearMap.trace ℂ H ρ +
          ((1 - t : ℝ) : ℂ) * (LinearMap.trace ℂ H ρ * ((d : ℂ)⁻¹ * (d : ℂ)))
          = (t : ℂ) * LinearMap.trace ℂ H ρ +
              ((1 - t : ℝ) : ℂ) * (LinearMap.trace ℂ H ρ * 1) := by
            rw [inv_mul_cancel₀ hd_ne]
      _ = LinearMap.trace ℂ H ρ := by
            push_cast
            ring

/-- On a $2$-dimensional (qubit) Hilbert space $H$, `operatorDepolarizingChannel H t` is a
quantum channel for every $t \in [-\frac{1}{3}, 1]$. -/
theorem isQuantumChannel_depolarizingChannel_qubit (hd : Module.finrank ℂ H = 2) {t : ℝ}
    (ht0 : -1 / 3 ≤ t) (ht1 : t ≤ 1) :
    IsOperatorChannel (operatorDepolarizingChannel H t) := by
  let b : OrthonormalBasis (Fin 2) ℂ H := (stdOrthonormalBasis ℂ H).reindex (finCongr hd)
  let P0 : H →ₗ[ℂ] H := 1
  let P1 : H →ₗ[ℂ] H :=
    (InnerProductSpace.rankOne ℂ (b 0) (b 1) : H →ₗ[ℂ] H) +
      (InnerProductSpace.rankOne ℂ (b 1) (b 0) : H →ₗ[ℂ] H)
  let P2 : H →ₗ[ℂ] H :=
    (-Complex.I) • (InnerProductSpace.rankOne ℂ (b 0) (b 1) : H →ₗ[ℂ] H) +
      Complex.I • (InnerProductSpace.rankOne ℂ (b 1) (b 0) : H →ₗ[ℂ] H)
  let P3 : H →ₗ[ℂ] H :=
    (InnerProductSpace.rankOne ℂ (b 0) (b 0) : H →ₗ[ℂ] H) -
      (InnerProductSpace.rankOne ℂ (b 1) (b 1) : H →ₗ[ℂ] H)
  have hP0_adj : P0.adjoint = P0 := LinearMap.adjoint_id
  have hP1_adj : P1.adjoint = P1 := by
    simp only [P1, map_add, rankOne_adjoint_eq, add_comm]
  have hP2_adj : P2.adjoint = P2 := by
    simp only [P2, map_add, adjoint_smul_eq, rankOne_adjoint_eq, star_neg, RCLike.star_def,
      Complex.conj_I, neg_neg]
    exact add_comm _ _
  have hP3_adj : P3.adjoint = P3 := by
    simp only [P3, map_sub, rankOne_adjoint_eq]
  have htwirl : ∀ ρ : H →ₗ[ℂ] H,
      P0 ∘ₗ ρ ∘ₗ P0 + P1 ∘ₗ ρ ∘ₗ P1 + P2 ∘ₗ ρ ∘ₗ P2 + P3 ∘ₗ ρ ∘ₗ P3 =
        (2 : ℂ) • (LinearMap.trace ℂ H ρ • (1 : H →ₗ[ℂ] H)) := by
    intro ρ
    refine b.toBasis.ext fun k ↦ b.repr.injective (PiLp.ext fun m ↦ ?_)
    simp only [b.repr_apply_apply]
    have htr : LinearMap.trace ℂ H ρ = ⟪b 0, ρ (b 0)⟫_ℂ + ⟪b 1, ρ (b 1)⟫_ℂ := by
      rw [LinearMap.trace_eq_sum_inner ρ b, Fin.sum_univ_two]
    have hb01 : ⟪b 0, b 1⟫_ℂ = 0 := b.orthonormal.2 (by decide)
    have hb10 : ⟪b 1, b 0⟫_ℂ = 0 := b.orthonormal.2 (by decide)
    fin_cases k <;> fin_cases m <;>
      simp [P0, P1, P2, P3, htr, InnerProductSpace.rankOne_apply, inner_add_right,
        inner_sub_right, inner_smul_right, hb01, hb10] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  let c0 : ℝ := Real.sqrt ((1 + 3 * t) / 4)
  let c1 : ℝ := Real.sqrt ((1 - t) / 4)
  let L : Fin 4 → (H →ₗ[ℂ] H) :=
    ![(c0 : ℂ) • P0, (c1 : ℂ) • P1, (c1 : ℂ) • P2, (c1 : ℂ) • P3]
  have hc0_sq : c0 * c0 = (1 + 3 * t) / 4 := Real.mul_self_sqrt (by linarith)
  have hc1_sq : c1 * c1 = (1 - t) / 4 := Real.mul_self_sqrt (by linarith)
  have hL_term : ∀ (ρ P : H →ₗ[ℂ] H) (c r : ℝ), P.adjoint = P → c * c = r →
      ((c : ℂ) • P) ∘ₗ ρ ∘ₗ ((c : ℂ) • P).adjoint = (r : ℂ) • (P ∘ₗ ρ ∘ₗ P) := by
    intro ρ P c r hP hcr
    rw [adjoint_smul_eq, hP, RCLike.star_def, Complex.conj_ofReal]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
      ← Complex.ofReal_mul, hcr]
  have hdep_kraus : operatorDepolarizingChannel H t = krausLinearSuperop L := by
    ext ρ v
    rw [krausLinearSuperop_apply, Fin.sum_univ_four]
    change _ = ((((c0 : ℂ) • P0) ∘ₗ ρ ∘ₗ ((c0 : ℂ) • P0).adjoint +
        ((c1 : ℂ) • P1) ∘ₗ ρ ∘ₗ ((c1 : ℂ) • P1).adjoint +
        ((c1 : ℂ) • P2) ∘ₗ ρ ∘ₗ ((c1 : ℂ) • P2).adjoint +
        ((c1 : ℂ) • P3) ∘ₗ ρ ∘ₗ ((c1 : ℂ) • P3).adjoint) v)
    rw [hL_term ρ P0 c0 _ hP0_adj hc0_sq, hL_term ρ P1 c1 _ hP1_adj hc1_sq,
      hL_term ρ P2 c1 _ hP2_adj hc1_sq, hL_term ρ P3 c1 _ hP3_adj hc1_sq]
    have hdecomp :
        (((1 + 3 * t) / 4 : ℝ) : ℂ) • (P0 ∘ₗ ρ ∘ₗ P0) +
            (((1 - t) / 4 : ℝ) : ℂ) • (P1 ∘ₗ ρ ∘ₗ P1) +
            (((1 - t) / 4 : ℝ) : ℂ) • (P2 ∘ₗ ρ ∘ₗ P2) +
            (((1 - t) / 4 : ℝ) : ℂ) • (P3 ∘ₗ ρ ∘ₗ P3) =
          (t : ℂ) • ρ +
            (((1 - t) / 4 : ℝ) : ℂ) •
              (P0 ∘ₗ ρ ∘ₗ P0 + P1 ∘ₗ ρ ∘ₗ P1 + P2 ∘ₗ ρ ∘ₗ P2 + P3 ∘ₗ ρ ∘ₗ P3) := by
      have hP0_rho : P0 ∘ₗ ρ ∘ₗ P0 = ρ := by ext x; simp [P0]
      ext x
      simp only [hP0_rho, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
      have ht_coeff :
          (((1 + 3 * t) / 4 : ℝ) : ℂ) = (t : ℂ) + (((1 - t) / 4 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [ht_coeff, add_smul]
      abel
    have hsum4 :
        (((1 + 3 * t) / 4 : ℝ) : ℂ) • (P0 ∘ₗ ρ ∘ₗ P0) +
          (((1 - t) / 4 : ℝ) : ℂ) • (P1 ∘ₗ ρ ∘ₗ P1) +
          (((1 - t) / 4 : ℝ) : ℂ) • (P2 ∘ₗ ρ ∘ₗ P2) +
          (((1 - t) / 4 : ℝ) : ℂ) • (P3 ∘ₗ ρ ∘ₗ P3) =
          operatorDepolarizingChannel H t ρ := by
      rw [hdecomp, htwirl ρ, operatorDepolarizingChannel_apply, maximallyMixedState_def, hd]
      ext x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, smul_smul]
      congr 1
      congr 1
      push_cast
      ring
    exact congr_arg (fun T : H →ₗ[ℂ] H ↦ T v) hsum4.symm
  refine ⟨?_, fun ρ ↦ ?_⟩
  · rw [hdep_kraus]
    exact isCompletelyPositiveSuperop_krausLinearSuperop L
  · simp only [operatorDepolarizingChannel_apply, map_add, map_smul, smul_eq_mul,
      maximallyMixedState_def, LinearMap.trace_one, hd]
    push_cast
    ring

end QuantumInformation

end QuantumChannels

section QuantumInstruments

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

variable {ι H K : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A finite-outcome quantum instrument is a family $\mathcal{I} = \{\Phi_i\}_{i \in \iota}$ of
completely positive superoperators whose sum $\sum_i \Phi_i$ is trace-preserving (hence a quantum
channel). -/
@[expose] def IsOperatorInstrument (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) : Prop :=
  (∀ i, IsCompletelyPositiveSuperop (I i)) ∧ IsTracePreservingSuperop (∑ i, I i)

/-- Unfolding characterization of `IsOperatorInstrument`. -/
@[simp, grind =]
lemma isOperatorInstrument_iff (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)) :
    IsOperatorInstrument I ↔
      (∀ i, IsCompletelyPositiveSuperop (I i)) ∧ IsTracePreservingSuperop (∑ i, I i) :=
  Iff.rfl

/-- Every component superoperator of a quantum instrument is completely positive. -/
lemma IsOperatorInstrument.isCompletelyPositive {I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)}
    (hI : IsOperatorInstrument I) (i : ι) : IsCompletelyPositiveSuperop (I i) :=
  hI.1 i

/-- The total superoperator $\sum_i \Phi_i$ of a quantum instrument is a quantum channel. -/
theorem IsOperatorInstrument.sum_isQuantumChannel {I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)}
    (hI : IsOperatorInstrument I) : IsOperatorChannel (∑ i, I i) := by
  refine ⟨Finset.sum_induction I IsCompletelyPositiveSuperop (fun _ _ h₁ h₂ ↦ h₁.add h₂) ?_
      (fun i _ ↦ hI.1 i), hI.2⟩
  intro k M _
  have h0 : LinearMap.blockOp (fun (_ _ : Fin k) ↦ (0 : K →ₗ[ℂ] K)) = 0 := by
    ext x i
    simp
  simp only [LinearMap.zero_apply, h0]
  exact LinearMap.isPositive_zero

/-- A quantum instrument $\mathcal{I} = \{\Phi_i\}_{i \in \iota}$ is compatible with a POVM
$A : \iota \to \mathrm{End}_{\mathbb{C}}(H)$ if $\mathrm{Tr}(\Phi_i(\rho)) = \mathrm{Tr}(\rho A_i)$
for every outcome $i \in \iota$ and every operator $\rho \in \mathrm{End}_{\mathbb{C}}(H)$. -/
@[expose] def IsCompatibleOperatorInstrument (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K))
    (A : ι → (H →ₗ[ℂ] H)) : Prop :=
  IsOperatorInstrument I ∧ ∀ i (ρ : H →ₗ[ℂ] H), LinearMap.trace ℂ K (I i ρ) =
    LinearMap.trace ℂ H (ρ * A i)

/-- Unfolding characterization of `IsCompatibleOperatorInstrument`. -/
@[simp, grind =]
lemma isCompatibleOperatorInstrument_iff (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K))
    (A : ι → (H →ₗ[ℂ] H)) :
    IsCompatibleOperatorInstrument I A ↔
      IsOperatorInstrument I ∧ ∀ i (ρ : H →ₗ[ℂ] H), LinearMap.trace ℂ K (I i ρ) =
        LinearMap.trace ℂ H (ρ * A i) :=
  Iff.rfl

/-- Every compatible instrument is a quantum instrument. -/
lemma IsCompatibleOperatorInstrument.isOperatorInstrument {I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)}
    {A : ι → (H →ₗ[ℂ] H)} (hI : IsCompatibleOperatorInstrument I A) : IsOperatorInstrument I :=
  hI.1

/-- Outcome-trace compatibility identity $\mathrm{Tr}(\Phi_i(\rho)) = \mathrm{Tr}(\rho A_i)$. -/
lemma IsCompatibleOperatorInstrument.trace_apply {I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K)}
    {A : ι → (H →ₗ[ℂ] H)} (hI : IsCompatibleOperatorInstrument I A) (i : ι) (ρ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ K (I i ρ) = LinearMap.trace ℂ H (ρ * A i) :=
  hI.2 i ρ

variable [FiniteDimensional ℂ H]

/-- Lüders' instrument $\mathcal{I}^L_{\mathcal{A}} = \{\Phi^L_{A_i}\}_{i \in \iota}$ associated
with a POVM $A$, defined by $\Phi^L_{A_i}(\rho) = \sqrt{A_i}\,\rho\,\sqrt{A_i}$. -/
@[expose] noncomputable def ludersInstrument {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
  fun i ↦ krausLinearSuperop (fun _ : Fin 1 ↦ (hA.isPositive i).sqrt)

/-- Definitional expansion of `ludersInstrument`. -/
lemma ludersInstrument_def {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersInstrument hA =
      fun i ↦ krausLinearSuperop (fun _ : Fin 1 ↦ (hA.isPositive i).sqrt) :=
  rfl

/-- Evaluation of Lüders' instrument: $\Phi^L_{A_i}(\rho) = \sqrt{A_i}\,\rho\,\sqrt{A_i}$. -/
@[simp, grind =]
lemma ludersInstrument_apply {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (i : ι) (ρ : H →ₗ[ℂ] H) :
    ludersInstrument hA i ρ = (hA.isPositive i).sqrt * ρ * (hA.isPositive i).sqrt := by
  simp [ludersInstrument_def, (hA.isPositive i).sqrt_isPositive.adjoint_eq, Module.End.mul_eq_comp,
    LinearMap.comp_assoc]

private lemma trace_ludersInstrument_apply {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (i : ι) (ρ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (ludersInstrument hA i ρ) = LinearMap.trace ℂ H (ρ * A i) := by
  have hsq : (hA.isPositive i).sqrt * (hA.isPositive i).sqrt = A i := (hA.isPositive i).sqrt_sq
  rw [ludersInstrument_apply,
    LinearMap.trace_mul_comm ℂ ((hA.isPositive i).sqrt * ρ) (hA.isPositive i).sqrt,
    ← mul_assoc, hsq, LinearMap.trace_mul_comm ℂ (A i) ρ]

/-- Lüders' instrument associated with a POVM is a quantum instrument. -/
theorem isOperatorInstrument_ludersInstrument {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    IsOperatorInstrument (ludersInstrument hA) := by
  refine ⟨fun i ↦ isCompletelyPositiveSuperop_krausLinearSuperop _, fun ρ ↦ ?_⟩
  simp only [LinearMap.sum_apply, map_sum, trace_ludersInstrument_apply]
  rw [← map_sum, ← Finset.mul_sum, hA.sum_eq_one, mul_one]

/-- Lüders' instrument associated with a POVM $A$ is $A$-compatible. -/
theorem isCompatibleInstrument_ludersInstrument {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    IsCompatibleOperatorInstrument (ludersInstrument hA) A :=
  ⟨isOperatorInstrument_ludersInstrument hA, fun i ρ ↦ trace_ludersInstrument_apply hA i ρ⟩

end QuantumInformation

end QuantumInstruments

section InstrumentWitnesses

open scoped InnerProductSpace

namespace QuantumInformation

/-- Non-vacuity witness: on $\mathbb{C}^2$, the identity superoperator is a quantum channel. -/
theorem exists_isQuantumChannel :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)), IsOperatorChannel Φ :=
  ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    LinearMap.id, ⟨isCompletelyPositiveSuperop_id _, fun _ ↦ rfl⟩⟩

/-- Non-tautology witness: on $\mathbb{C}^2$, the zero superoperator is not a quantum channel. -/
theorem exists_not_isQuantumChannel :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)), ¬ IsOperatorChannel Φ := by
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    0, fun h ↦ ?_⟩
  have h1 := h.2 1
  simp at h1

/-- Non-vacuity witness: on $\mathbb{C}^2$, the uniform binary observable admits a compatible
quantum instrument (its Lüders instrument). -/
theorem exists_isCompatibleInstrument :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (A : Fin 2 → (H →ₗ[ℂ] H))
      (I : Fin 2 → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)),
      IsOperatorPOVM A ∧ IsCompatibleOperatorInstrument I A := by
  let H := EuclideanSpace ℂ (Fin 2)
  have hA : IsOperatorPOVM (uniformPOVM H 2) := isPOVM_uniformPOVM (by norm_num)
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
    uniformPOVM H 2, ludersInstrument hA, hA, isCompatibleInstrument_ludersInstrument hA⟩

end QuantumInformation

end InstrumentWitnesses
