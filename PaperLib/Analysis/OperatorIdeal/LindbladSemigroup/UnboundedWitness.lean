/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.UnboundedCPTP
public import PaperLib.Analysis.UnboundedOperator.StrongResolvent

import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Infinite-Dimensional Unbounded GKSL Witnesses and Hypothesis Sharpness on `ℓ²(ℕ, ℂ)`

This module establishes non-vacuity, non-triviality, and hypothesis sharpness of the unbounded
GKSL semigroup framework on `PaperLib.QuantumDynamics.L2Nat` (`ℓ²(ℕ, ℂ)`):
1. Private positive witness (`exists_unbounded_lindblad_semigroup_l2Nat_witness`) using the
   unbounded self-adjoint number operator `PaperLib.QuantumDynamics.natNumDiag` and the countable
   family of nonzero damped annihilation jump operators
   `PaperLib.QuantumDynamics.dampedAnnihilationJump n = 2⁻ⁿ |e₀⟩⟨e_{n+1}|`, verifying CPTP
   dynamics, stationarity of `|e₀⟩⟨e₀|`, and exponential trace-norm decay of `|e₀⟩⟨e₁|`.
2. Sharpness counterexamples refuting unconditional summability when operator-norm convergence of
   `∑_{j < N} W_j† W_j` is relaxed to uniform partial-sum boundedness
   (`PaperLib.QuantumDynamics.not_summable_jumpDissipatorCLM_undampedAnnihilationJump`),
   establishing strict properness of the generator domain
   (`PaperLib.QuantumDynamics.unboundedLindbladian_natNumDiag_domain_ne_top`), and ruling out
   CPTP backward-time inverses for `t > 0`
   (`PaperLib.QuantumDynamics.not_exists_isTraceClassCPTP_comp_unboundedLindbladSemigroup_eq_id`).

## Main declarations

- `PaperLib.QuantumDynamics.L2Nat`, `PaperLib.QuantumDynamics.eNat`,
  `PaperLib.QuantumDynamics.norm_eNat`, `PaperLib.QuantumDynamics.inner_eNat_self`: sequence
  Hilbert space `ℓ²(ℕ, ℂ)` and standard orthonormal basis vectors.
- `PaperLib.QuantumDynamics.natNumDiag`, `PaperLib.QuantumDynamics.natNumDiag_domain`,
  `PaperLib.QuantumDynamics.isSelfAdjoint_natNumDiag`,
  `PaperLib.QuantumDynamics.natNumDiag_domain_ne_top`,
  `PaperLib.QuantumDynamics.single_mem_natNumDiag_domain`,
  `PaperLib.QuantumDynamics.natNumDiag_single`: unbounded self-adjoint number operator Hamiltonian
  `N eₙ = n eₙ`.
- `PaperLib.QuantumDynamics.dampedAnnihilationJump`,
  `PaperLib.QuantumDynamics.dampedAnnihilationJump_apply`,
  `PaperLib.QuantumDynamics.dampedAnnihilationJump_ne_zero`,
  `PaperLib.QuantumDynamics.exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump`: norm-summable
  nonzero damped annihilation jump operators.
- `PaperLib.QuantumDynamics.undampedAnnihilationJump`,
  `PaperLib.QuantumDynamics.undampedAnnihilationJump_apply`,
  `PaperLib.QuantumDynamics.norm_sum_adjoint_mul_undampedAnnihilationJump_le_one`,
  `PaperLib.QuantumDynamics.not_exists_tendsto_sum_adjoint_mul_undampedAnnihilationJump`,
  `PaperLib.QuantumDynamics.not_summable_jumpDissipatorCLM_undampedAnnihilationJump`,
  `PaperLib.QuantumDynamics.unboundedLindbladian_natNumDiag_domain_ne_top`,
  `PaperLib.QuantumDynamics.not_exists_isTraceClassCPTP_comp_unboundedLindbladSemigroup_eq_id`:
  hypothesis-sharpness counterexamples on `ℓ²(ℕ, ℂ)`.
-/

public section
noncomputable section

open ContinuousLinearMap (adjoint)
open Filter InnerProductSpace PaperLib.OperatorIdeal TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.QuantumDynamics

section InfiniteDimensionalWitness

/-- Standard Hilbert space `ℓ²(ℕ, ℂ)` used for infinite-dimensional open quantum witnesses. -/
abbrev L2Nat := lp (fun _ : ℕ ↦ ℂ) 2

/-- Standard basis vector `eₙ` of `ℓ²(ℕ, ℂ)`. -/
def eNat (n : ℕ) : L2Nat := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1

/-- Every standard basis vector `eₙ` of `ℓ²(ℕ, ℂ)` has unit norm. -/
@[simp]
theorem norm_eNat (n : ℕ) : ‖eNat n‖ = 1 := by simp [eNat, lp.norm_single]

/-- Every standard basis vector `eₙ` of `ℓ²(ℕ, ℂ)` has inner product `1` with itself. -/
theorem inner_eNat_self (n : ℕ) : ⟪eNat n, eNat n⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_eNat]
  simp

private lemma inner_eNat_ne {m n : ℕ} (hmn : m ≠ n) : ⟪eNat m, eNat n⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  have hzero (k : ℕ) : ⟪eNat m k, eNat n k⟫_ℂ = 0 := by
    by_cases hkm : k = m
    · subst hkm; simp [eNat, lp.single_apply, hmn.symm]
    · simp [eNat, lp.single_apply, hkm]
  simp_rw [hzero]
  exact tsum_zero

/-- Unbounded number-operator Hamiltonian `N eₙ = n eₙ` on `ℓ²(ℕ, ℂ)`. -/
def natNumDiag : L2Nat →ₗ.[ℂ] L2Nat :=
  LinearPMap.natShiftDiag + ((-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat).toPMap ⊤)

/-- Explicit domain of `PaperLib.QuantumDynamics.natNumDiag`. -/
theorem natNumDiag_domain : natNumDiag.domain = LinearPMap.natShiftDiag.domain := by
  rw [natNumDiag, LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq]

/-- `PaperLib.QuantumDynamics.natNumDiag` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_natNumDiag : IsSelfAdjoint natNumDiag := by
  have hV : ((-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat).toPMap ⊤).IsFormalAdjoint
      ((-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat).toPMap ⊤) := fun x y ↦ by
    change ⟪(-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat) x.1, y.1⟫_ℂ =
      ⟪x.1, (-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat) y.1⟫_ℂ
    simp [inner_neg_left, inner_neg_right]
  have hAV : ((-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat).toPMap ⊤).IsRelativelyBounded
      LinearPMap.natShiftDiag 1 0 := ⟨fun _ _ ↦ trivial, fun x ↦ by
    change ‖(-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat) x.1‖ ≤ 1 * ‖x.1‖ + 0 * ‖LinearPMap.natShiftDiag x‖
    simp⟩
  exact LinearPMap.isSelfAdjoint_natShiftDiag.add_of_isRelativelyBounded hV hAV zero_lt_one

/-- `PaperLib.QuantumDynamics.natNumDiag` is strictly unbounded: `natNumDiag.domain ≠ ⊤`. -/
theorem natNumDiag_domain_ne_top : natNumDiag.domain ≠ ⊤ := by
  obtain ⟨x, hx⟩ := LinearPMap.not_mem_natShiftDiag_domain_witness
  intro htop
  exact hx (by rw [← natNumDiag_domain, htop]; trivial)

/-- Every standard basis vector `eₙ` lies in `natNumDiag.domain`. -/
theorem single_mem_natNumDiag_domain (n : ℕ) : eNat n ∈ natNumDiag.domain :=
  ⟨LinearPMap.single_mem_natShiftDiag_domain n, trivial⟩

/-- Every standard basis vector `eₙ` is an eigenvector of `natNumDiag` with eigenvalue `n`. -/
theorem natNumDiag_single (n : ℕ) :
    natNumDiag ⟨eNat n, single_mem_natNumDiag_domain n⟩ = (n : ℂ) • eNat n := by
  have h1 : LinearPMap.natShiftDiag ⟨eNat n, LinearPMap.single_mem_natShiftDiag_domain n⟩ =
      ((n + 1 : ℕ) : ℂ) • eNat n := LinearPMap.natShiftDiag_single n
  change LinearPMap.natShiftDiag ⟨eNat n, LinearPMap.single_mem_natShiftDiag_domain n⟩ +
      (-LinearMap.id : L2Nat →ₗ[ℂ] L2Nat) (eNat n) = (n : ℂ) • eNat n
  rw [h1]
  simp [Nat.cast_add, add_smul]

/-- Countable family of damped annihilation jump operators `W n = 2⁻ⁿ |e₀⟩⟨e_{n+1}|`. -/
def dampedAnnihilationJump (n : ℕ) : L2Nat →L[ℂ] L2Nat :=
  (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) • rankOne ℂ (eNat 0) (eNat (n + 1))

/-- Pointwise evaluation of `PaperLib.QuantumDynamics.dampedAnnihilationJump`. -/
@[grind =]
theorem dampedAnnihilationJump_apply (n : ℕ) (x : L2Nat) :
    dampedAnnihilationJump n x = (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) • ⟪eNat (n + 1), x⟫_ℂ • eNat 0 := by
  simp [dampedAnnihilationJump, rankOne_apply]

/-- Every jump operator `dampedAnnihilationJump n` is nonzero. -/
theorem dampedAnnihilationJump_ne_zero (n : ℕ) : dampedAnnihilationJump n ≠ 0 := by
  intro hzero
  have happ := congrArg (fun T : L2Nat →L[ℂ] L2Nat ↦ ‖T (eNat (n + 1))‖) hzero
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
  simp only [dampedAnnihilationJump, smul_apply, rankOne_apply, inner_eNat_self, one_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_eNat, mul_one, zero_apply,
    norm_zero] at happ
  exact hpos.ne' happ

private lemma adjoint_mul_dampedAnnihilationJump (n : ℕ) :
    adjoint (dampedAnnihilationJump n) * dampedAnnihilationJump n =
      (((4⁻¹ : ℝ) ^ n : ℝ) : ℂ) • rankOne ℂ (eNat (n + 1)) (eNat (n + 1)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hadj : adjoint (dampedAnnihilationJump n) =
      (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) • rankOne ℂ (eNat (n + 1)) (eNat 0) := by
    rw [dampedAnnihilationJump, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne]
  change adjoint (dampedAnnihilationJump n) (dampedAnnihilationJump n x) = _
  rw [hadj]
  simp only [dampedAnnihilationJump, smul_apply, rankOne_apply, inner_smul_right,
    inner_eNat_self, mul_one, smul_smul]
  congr 1
  push_cast
  have h24 : (2⁻¹ : ℂ) ^ n * (2⁻¹ : ℂ) ^ n = (4⁻¹ : ℂ) ^ n := by rw [← mul_pow]; norm_num
  rw [mul_left_comm, ← mul_assoc, h24, mul_comm]

/-- The partial sums `∑ j ∈ Finset.range N, (W j)† * W j` for `dampedAnnihilationJump`
converge in operator norm on `ℓ²(ℕ, ℂ)`. -/
theorem exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump :
    ∃ S : L2Nat →L[ℂ] L2Nat, Tendsto (fun N ↦ ∑ j ∈ Finset.range N,
      adjoint (dampedAnnihilationJump j) * dampedAnnihilationJump j) atTop (𝓝 S) := by
  have hnorm (n : ℕ) :
      ‖adjoint (dampedAnnihilationJump n) * dampedAnnihilationJump n‖ ≤ (4⁻¹ : ℝ) ^ n := by
    rw [adjoint_mul_dampedAnnihilationJump]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [smul_apply, rankOne_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_smul, norm_eNat, mul_one]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by rw [norm_eNat, one_mul]))
      (by positivity)
  exact ⟨_, (Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) (by norm_num))
    hnorm).hasSum.tendsto_sum_nat⟩

private lemma natNumDiag_rankOne_apply (m n : ℕ) (x : L2Nat) (hx : x ∈ natNumDiag.domain) :
    natNumDiag ⟨⟪eNat n, x⟫_ℂ • eNat m,
        natNumDiag.domain.smul_mem ⟪eNat n, x⟫_ℂ (single_mem_natNumDiag_domain m)⟩ -
      (traceClassRankOne (eNat m) (eNat n)).toContinuousLinearMap (natNumDiag ⟨x, hx⟩) =
    (((m : ℂ) - (n : ℂ)) • traceClassRankOne (eNat m) (eNat n)).toContinuousLinearMap x := by
  simp only [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
    toContinuousLinearMap_traceClassRankOne, rankOne_apply]
  have hact : natNumDiag ⟨⟪eNat n, x⟫_ℂ • eNat m,
      natNumDiag.domain.smul_mem ⟪eNat n, x⟫_ℂ (single_mem_natNumDiag_domain m)⟩ =
      (m : ℂ) • (⟪eNat n, x⟫_ℂ • eNat m) := by
    change natNumDiag (⟪eNat n, x⟫_ℂ • ⟨eNat m, single_mem_natNumDiag_domain m⟩) = _
    rw [natNumDiag.map_smul, natNumDiag_single m, smul_comm]
  have hsym := isSelfAdjoint_natNumDiag.isFormalAdjoint
    ⟨eNat n, single_mem_natNumDiag_domain n⟩ ⟨x, hx⟩
  rw [hact, ← hsym, natNumDiag_single n, inner_smul_left]
  simp only [Complex.conj_natCast]
  module

private lemma hdom_rankOne_eNat (m n : ℕ) :
    ∀ x ∈ natNumDiag.domain,
      (traceClassRankOne (eNat m) (eNat n)).toContinuousLinearMap x ∈ natNumDiag.domain :=
  fun x _ ↦ by
    rw [toContinuousLinearMap_traceClassRankOne, rankOne_apply]
    exact natNumDiag.domain.smul_mem _ (single_mem_natNumDiag_domain m)

private lemma rankOne_eNat_mem_domain (m n : ℕ) :
    traceClassRankOne (eNat m) (eNat n) ∈ unboundedHamiltonianLiouvillianDomain natNumDiag :=
  (mem_unboundedHamiltonianLiouvillianDomain_iff _ _).2
    ⟨hdom_rankOne_eNat m n, ((m : ℂ) - (n : ℂ)) • traceClassRankOne (eNat m) (eNat n),
      fun x hx ↦ by
        have hrk : (⟨(traceClassRankOne (eNat m) (eNat n)).toContinuousLinearMap x,
            hdom_rankOne_eNat m n x hx⟩ : natNumDiag.domain) =
            ⟨⟪eNat n, x⟫_ℂ • eNat m,
              natNumDiag.domain.smul_mem ⟪eNat n, x⟫_ℂ (single_mem_natNumDiag_domain m)⟩ :=
          Subtype.ext (by dsimp only; rw [toContinuousLinearMap_traceClassRankOne, rankOne_apply])
        rw [hrk]
        exact (natNumDiag_rankOne_apply m n x hx).symm⟩

private lemma rankOne_eNat_mem_liouvillian_domain (m n : ℕ) :
    traceClassRankOne (eNat m) (eNat n) ∈
      (unboundedHamiltonianLiouvillian natNumDiag isSelfAdjoint_natNumDiag).domain :=
  (mem_unboundedHamiltonianLiouvillian_domain _ _ _).2 (rankOne_eNat_mem_domain m n)

private lemma rankOne_eNat_mem_lindbladian_domain (m n : ℕ) :
    traceClassRankOne (eNat m) (eNat n) ∈
      (unboundedLindbladian natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump
        exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump).domain :=
  (mem_unboundedLindbladian_domain _ _ _ _ _).2 (rankOne_eNat_mem_domain m n)

private lemma unboundedHamiltonianLiouvillian_rankOne_eNat (m n : ℕ) :
    unboundedHamiltonianLiouvillian natNumDiag isSelfAdjoint_natNumDiag
      ⟨traceClassRankOne (eNat m) (eNat n), rankOne_eNat_mem_liouvillian_domain m n⟩ =
      (-Complex.I * ((m : ℂ) - (n : ℂ))) • traceClassRankOne (eNat m) (eNat n) := by
  rw [unboundedHamiltonianLiouvillian_eq_iff]
  refine ⟨hdom_rankOne_eNat m n, fun x hx ↦ ?_⟩
  rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply]
  have hspec := natNumDiag_rankOne_apply m n x hx
  have hrk : (⟨(traceClassRankOne (eNat m) (eNat n)).toContinuousLinearMap x,
      hdom_rankOne_eNat m n x hx⟩ : natNumDiag.domain) =
      ⟨⟪eNat n, x⟫_ℂ • eNat m,
        natNumDiag.domain.smul_mem ⟪eNat n, x⟫_ℂ (single_mem_natNumDiag_domain m)⟩ :=
    Subtype.ext (by dsimp only; rw [toContinuousLinearMap_traceClassRankOne, rankOne_apply])
  rw [hrk, hspec, OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, smul_smul]

private lemma jumpDissipatorSeriesCLM_rankOne_eNat_zero_zero :
    jumpDissipatorSeriesCLM dampedAnnihilationJump
      exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump
      (traceClassRankOne (eNat 0) (eNat 0)) = 0 := by
  have hterm (j : ℕ) :
      jumpDissipatorCLM (dampedAnnihilationJump j) (traceClassRankOne (eNat 0) (eNat 0)) = 0 := by
    apply OperatorGauge.Carrier.ext
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [OperatorGauge.Carrier.toContinuousLinearMap_zero, toContinuousLinearMap_jumpDissipatorCLM,
      adjoint_mul_dampedAnnihilationJump]
    simp [dampedAnnihilationJump_apply, rankOne_apply, inner_eNat_ne (Nat.succ_ne_zero j),
      inner_eNat_ne (Nat.succ_ne_zero j).symm, ContinuousLinearMap.adjoint_inner_right]
  rw [jumpDissipatorSeriesCLM_apply, tsum_congr hterm]
  exact tsum_zero

private lemma jumpDissipatorSeriesCLM_rankOne_eNat_zero_one :
    jumpDissipatorSeriesCLM dampedAnnihilationJump
      exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump (traceClassRankOne (eNat 0) (eNat 1)) =
      -(2⁻¹ : ℂ) • traceClassRankOne (eNat 0) (eNat 1) := by
  have hsingle : (∑' j : ℕ, jumpDissipatorCLM (dampedAnnihilationJump j)
      (traceClassRankOne (eNat 0) (eNat 1))) =
      jumpDissipatorCLM (dampedAnnihilationJump 0) (traceClassRankOne (eNat 0) (eNat 1)) :=
    tsum_eq_single 0 fun j hj ↦ by
      apply OperatorGauge.Carrier.ext
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hj1 : j + 1 ≠ 1 := fun h ↦ hj (Nat.succ.inj h)
      rw [OperatorGauge.Carrier.toContinuousLinearMap_zero, toContinuousLinearMap_jumpDissipatorCLM,
        adjoint_mul_dampedAnnihilationJump]
      simp [dampedAnnihilationJump_apply, rankOne_apply, inner_eNat_ne (Nat.succ_ne_zero j),
        inner_eNat_ne hj1.symm, ContinuousLinearMap.adjoint_inner_right]
  rw [jumpDissipatorSeriesCLM_apply, hsingle]
  apply OperatorGauge.Carrier.ext
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [toContinuousLinearMap_jumpDissipatorCLM, adjoint_mul_dampedAnnihilationJump]
  simp [dampedAnnihilationJump_apply, OperatorGauge.Carrier.toContinuousLinearMap_neg,
    OperatorGauge.Carrier.toContinuousLinearMap_smul, rankOne_apply,
    inner_eNat_ne (Nat.succ_ne_zero 0), ContinuousLinearMap.adjoint_inner_right]

private lemma unboundedLindbladSemigroup_damped_rankOne_zero_one {t : ℝ} (ht : 0 ≤ t) :
    unboundedLindbladSemigroup natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump
      exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump t
      (traceClassRankOne (eNat 0) (eNat 1)) =
      Complex.exp ((t : ℂ) * (Complex.I - (2⁻¹ : ℂ))) • traceClassRankOne (eNat 0) (eNat 1) := by
  have hW := exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump
  set S_semi := unboundedLindbladStronglyContinuousSemigroup
    natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump hW
  have hgen := generator_unboundedLindbladStronglyContinuousSemigroup
    natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump hW
  set ρ₀₁ : TraceClassEnd L2Nat := traceClassRankOne (eNat 0) (eNat 1)
  have hρ₀₁_dom : ρ₀₁ ∈ S_semi.generator.domain := by
    rw [hgen, LinearPMap.mem_restrictScalars_domain, unboundedLindbladian_domain]
    exact rankOne_eNat_mem_domain 0 1
  have hρ₀₁_gen : S_semi.generator ⟨ρ₀₁, hρ₀₁_dom⟩ = (Complex.I - (2⁻¹ : ℂ)) • ρ₀₁ := by
    rw [LinearPMap.congr_fun_restrictScalars ℝ hgen _ (rankOne_eNat_mem_lindbladian_domain 0 1),
      unboundedLindbladian_apply, jumpDissipatorSeriesCLM_rankOne_eNat_zero_one,
      show (⟨ρ₀₁, _⟩ : (unboundedHamiltonianLiouvillian natNumDiag isSelfAdjoint_natNumDiag).domain)
        = ⟨ρ₀₁, rankOne_eNat_mem_liouvillian_domain 0 1⟩ from rfl,
      unboundedHamiltonianLiouvillian_rankOne_eNat 0 1]
    simp only [Nat.cast_zero, Nat.cast_one, zero_sub, mul_neg, mul_one, neg_neg, ρ₀₁]
    rw [← add_smul, add_comm]
    rfl
  set μ : ℂ := Complex.I - (2⁻¹ : ℂ)
  let u : ℝ → TraceClassEnd L2Nat := fun s ↦ Complex.exp ((s : ℂ) * μ) • ρ₀₁
  let u' : ℝ → TraceClassEnd L2Nat := fun s ↦ (Complex.exp ((s : ℂ) * μ) * μ) • ρ₀₁
  rw [unboundedLindbladSemigroup_def,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    ← TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  have hsol : TauCeti.Semigroups.IsClassicalSolution S_semi.generator ρ₀₁ u :=
    TauCeti.Semigroups.isClassicalSolution_iff.2
      ⟨by simp [u], u',
      (((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const).smul continuous_const).continuousOn, fun s _ ↦ by
        have hu_L : u s ∈ (unboundedLindbladian natNumDiag isSelfAdjoint_natNumDiag
            dampedAnnihilationJump hW).domain :=
          (unboundedLindbladian natNumDiag isSelfAdjoint_natNumDiag
            dampedAnnihilationJump hW).domain.smul_mem _ (rankOne_eNat_mem_lindbladian_domain 0 1)
        have hus_dom : u s ∈ S_semi.generator.domain := by
          rw [hgen, LinearPMap.mem_restrictScalars_domain]
          exact hu_L
        refine ⟨hus_dom, ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const μ :
          HasDerivAt (fun r : ℝ ↦ (r : ℂ) * μ) μ s).cexp.smul_const ρ₀₁).hasDerivWithinAt, ?_⟩
        rw [LinearPMap.congr_fun_restrictScalars ℝ hgen hus_dom hu_L]
        change u' s = (unboundedLindbladian natNumDiag isSelfAdjoint_natNumDiag
          dampedAnnihilationJump hW) (Complex.exp ((s : ℂ) * μ) •
            ⟨ρ₀₁, rankOne_eNat_mem_lindbladian_domain 0 1⟩)
        rw [(unboundedLindbladian natNumDiag isSelfAdjoint_natNumDiag
          dampedAnnihilationJump hW).map_smul,
          ← LinearPMap.congr_fun_restrictScalars ℝ hgen hρ₀₁_dom
            (rankOne_eNat_mem_lindbladian_domain 0 1),
          hρ₀₁_gen, smul_smul]⟩
  exact (hsol.eq_realOperator ht).symm

/-- **Genuine infinite-dimensional witness on `ℓ²(ℕ, ℂ)`.** With the unbounded number-operator
Hamiltonian `natNumDiag` and the countable family of nonzero damped annihilation jump operators
`dampedAnnihilationJump n = 2⁻ⁿ |e₀⟩⟨e_{n+1}|`:
1. `natNumDiag` is unbounded (`natNumDiag.domain ≠ ⊤`),
2. every jump operator `dampedAnnihilationJump n` is nonzero,
3. the partial sums `∑ j ∈ Finset.range N, (W j)† * W j` converge in operator norm,
4. `unboundedLindbladSemigroup natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump hW t`
   is CPTP for all `0 ≤ t`, and
5. the ground state `|e₀⟩⟨e₀|` is stationary while `|e₀⟩⟨e₁|` decays exponentially in trace norm
   (`S(t)(|e₀⟩⟨e₁|) ≠ |e₀⟩⟨e₁|` for every `t > 0`). -/
private theorem exists_unbounded_lindblad_semigroup_l2Nat_witness :
    ∃ (H₀ : L2Nat →ₗ.[ℂ] L2Nat) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → L2Nat →L[ℂ] L2Nat)
      (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
      (ρ₀ ρ₀₁ : TraceClassEnd L2Nat),
      H₀.domain ≠ ⊤ ∧ (∀ n : ℕ, W n ≠ 0) ∧
      (∀ {t : ℝ}, 0 ≤ t → IsTraceClassCPTP (unboundedLindbladSemigroup H₀ hH₀ W hW t)) ∧
      (∀ {t : ℝ}, 0 ≤ t → unboundedLindbladSemigroup H₀ hH₀ W hW t ρ₀ = ρ₀) ∧
      (∀ {t : ℝ}, 0 < t → unboundedLindbladSemigroup H₀ hH₀ W hW t ρ₀₁ ≠ ρ₀₁) := by
  have hW := exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump
  set S_semi := unboundedLindbladStronglyContinuousSemigroup
    natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump hW
  have hgen := generator_unboundedLindbladStronglyContinuousSemigroup
    natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump hW
  set ρ₀ : TraceClassEnd L2Nat := traceClassRankOne (eNat 0) (eNat 0)
  set ρ₀₁ : TraceClassEnd L2Nat := traceClassRankOne (eNat 0) (eNat 1)
  have hρ₀_dom : ρ₀ ∈ S_semi.generator.domain := by
    rw [hgen, LinearPMap.mem_restrictScalars_domain, unboundedLindbladian_domain]
    exact rankOne_eNat_mem_domain 0 0
  have hρ₀_gen : S_semi.generator ⟨ρ₀, hρ₀_dom⟩ = 0 := by
    rw [LinearPMap.congr_fun_restrictScalars ℝ hgen _ (rankOne_eNat_mem_lindbladian_domain 0 0),
      unboundedLindbladian_apply, jumpDissipatorSeriesCLM_rankOne_eNat_zero_zero,
      show (⟨ρ₀, _⟩ : (unboundedHamiltonianLiouvillian natNumDiag isSelfAdjoint_natNumDiag).domain)
        = ⟨ρ₀, rankOne_eNat_mem_liouvillian_domain 0 0⟩ from rfl,
      unboundedHamiltonianLiouvillian_rankOne_eNat 0 0]
    simp
  refine ⟨natNumDiag, isSelfAdjoint_natNumDiag, dampedAnnihilationJump, hW, ρ₀, ρ₀₁,
    natNumDiag_domain_ne_top, dampedAnnihilationJump_ne_zero,
    fun ht ↦ isTraceClassCPTP_unboundedLindbladSemigroup
      natNumDiag isSelfAdjoint_natNumDiag dampedAnnihilationJump hW ht,
    fun {t} ht ↦ ?_, fun {t} ht heq ↦ ?_⟩
  · rw [unboundedLindbladSemigroup_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
      ← TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    exact (TauCeti.Semigroups.isClassicalSolution_iff.2 ⟨rfl, fun _ ↦ 0, continuousOn_const,
      fun s _ ↦ ⟨hρ₀_dom, hasDerivWithinAt_const s (Set.Ici 0) ρ₀, hρ₀_gen.symm⟩⟩).eq_realOperator
        ht |>.symm
  · rw [unboundedLindbladSemigroup_damped_rankOne_zero_one ht.le] at heq
    have hnorm_eq := congrArg norm heq
    rw [norm_smul, show ‖ρ₀₁‖ = 1 by simp [ρ₀₁, norm_traceClassRankOne, norm_eNat], mul_one,
      Complex.norm_exp,
      show ((t : ℂ) * (Complex.I - (2⁻¹ : ℂ))).re = -t / 2 by simp; ring] at hnorm_eq
    exact (Real.exp_lt_one_iff.2 (by linarith)).ne hnorm_eq

/-- Countable family of undamped unit-norm annihilation jump operators `V n = |e₀⟩⟨e_{n+1}|`
used to establish sharpness of operator-norm quadratic convergence. -/
def undampedAnnihilationJump (n : ℕ) : L2Nat →L[ℂ] L2Nat :=
  rankOne ℂ (eNat 0) (eNat (n + 1))

/-- Pointwise evaluation of `PaperLib.QuantumDynamics.undampedAnnihilationJump`. -/
@[grind =]
theorem undampedAnnihilationJump_apply (n : ℕ) (x : L2Nat) :
    undampedAnnihilationJump n x = ⟪eNat (n + 1), x⟫_ℂ • eNat 0 := by
  simp [undampedAnnihilationJump, rankOne_apply]

private lemma adjoint_mul_undampedAnnihilationJump (n : ℕ) :
    adjoint (undampedAnnihilationJump n) * undampedAnnihilationJump n =
      rankOne ℂ (eNat (n + 1)) (eNat (n + 1)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hadj : adjoint (undampedAnnihilationJump n) = rankOne ℂ (eNat (n + 1)) (eNat 0) := by
    rw [undampedAnnihilationJump, adjoint_rankOne]
  change adjoint (undampedAnnihilationJump n) (undampedAnnihilationJump n x) = _
  rw [hadj]
  simp [undampedAnnihilationJump, rankOne_apply]

/-- Uniform operator-norm bound `≤ 1` for all finite partial sums of `(V j)† * V j` with
`V = undampedAnnihilationJump`. -/
theorem norm_sum_adjoint_mul_undampedAnnihilationJump_le_one (N : ℕ) :
    ‖∑ j ∈ Finset.range N,
      adjoint (undampedAnnihilationJump j) * undampedAnnihilationJump j‖ ≤ 1 := by
  set P : L2Nat →L[ℂ] L2Nat :=
    ∑ j ∈ Finset.range N, rankOne ℂ (eNat (j + 1)) (eNat (j + 1))
  have hP_eq : (∑ j ∈ Finset.range N,
      adjoint (undampedAnnihilationJump j) * undampedAnnihilationJump j) = P :=
    Finset.sum_congr rfl fun j _ ↦ adjoint_mul_undampedAnnihilationJump j
  have hP_adj : adjoint P = P := by
    simp only [P, map_sum, adjoint_rankOne]
  have hP_idem : ∀ x : L2Nat, P (P x) = P x := fun x ↦ by
    have hPx (y : L2Nat) :
        P y = ∑ j ∈ Finset.range N, ⟪eNat (j + 1), y⟫_ℂ • eNat (j + 1) := by
      simp [P, rankOne_apply]
    rw [hPx (P x), hPx x]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hk1 : j + 1 ≠ k + 1 := fun h ↦ hkj (Nat.succ.inj h).symm
      simp [inner_eNat_ne hk1]
    · intro hj'
      exact absurd hj hj'
  rw [hP_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  by_cases hPx : ‖P x‖ = 0
  · rw [hPx]
    exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPx)
    have hsq : ‖P x‖ * ‖P x‖ ≤ ‖x‖ * ‖P x‖ := by
      calc ‖P x‖ * ‖P x‖
          = RCLike.re ⟪P x, P x⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K, sq, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        _ = RCLike.re ⟪x, P x⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right, hP_adj, hP_idem]
        _ ≤ ‖⟪x, P x⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖P x‖ := norm_inner_le_norm x (P x)
    exact le_of_mul_le_mul_right hsq hpos

/-- The partial sums `∑ j ∈ Finset.range N, (V j)† * V j` for `undampedAnnihilationJump` fail to
converge in operator norm on `ℓ²(ℕ, ℂ)` despite being uniformly bounded by `1`. -/
theorem not_exists_tendsto_sum_adjoint_mul_undampedAnnihilationJump :
    ¬ ∃ S : L2Nat →L[ℂ] L2Nat, Tendsto (fun N ↦ ∑ j ∈ Finset.range N,
      adjoint (undampedAnnihilationJump j) * undampedAnnihilationJump j) atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 hS.cauchySeq (2⁻¹ : ℝ) (by positivity)
  have hlt := hN₀ (N₀ + 1) (Nat.le_succ N₀) N₀ le_rfl
  rw [dist_eq_norm, Finset.sum_range_succ, add_sub_cancel_left,
    adjoint_mul_undampedAnnihilationJump] at hlt
  have hge : (1 : ℝ) ≤ ‖rankOne ℂ (eNat (N₀ + 1)) (eNat (N₀ + 1))‖ := by simp
  linarith

/-- **Sharpness of operator-norm quadratic convergence (`summable_jumpDissipatorCLM`).** Even
though the partial sums of `(V j)† * V j` for `V = undampedAnnihilationJump` are uniformly bounded
in operator norm by `1`, the jump dissipator series `j ↦ jumpDissipatorCLM (V j)` is not summable
in superoperator norm on `TraceClassEnd L2Nat`. -/
theorem not_summable_jumpDissipatorCLM_undampedAnnihilationJump :
    ¬ Summable (fun j : ℕ ↦ jumpDissipatorCLM (undampedAnnihilationJump j)) := by
  intro hs
  obtain ⟨F, hF⟩ := (summable_iff_vanishing_norm.1 hs) (2⁻¹ : ℝ) (by positivity)
  let j : ℕ := F.sup id + 1
  have hjF : Disjoint ({j} : Finset ℕ) F := Finset.disjoint_singleton_left.2 fun hj ↦
    Nat.lt_irrefl _ (lt_of_lt_of_le (Nat.lt_succ_self _)
      (show j ≤ F.sup id from Finset.le_sup (f := id) hj))
  have hlt : ‖jumpDissipatorCLM (undampedAnnihilationJump j)‖ < (2⁻¹ : ℝ) := by
    simpa using hF {j} hjF
  set ρ_j : TraceClassEnd L2Nat := traceClassRankOne (eNat (j + 1)) (eNat (j + 1))
  have hρ_norm : ‖ρ_j‖ = 1 := by simp [ρ_j, norm_traceClassRankOne, norm_eNat]
  have heval : (jumpDissipatorCLM (undampedAnnihilationJump j) ρ_j).toContinuousLinearMap
      (eNat 0) = eNat 0 := by
    rw [toContinuousLinearMap_jumpDissipatorCLM, adjoint_mul_undampedAnnihilationJump]
    simp [ρ_j, undampedAnnihilationJump_apply, rankOne_apply, inner_eNat_ne (Nat.succ_ne_zero j),
      ContinuousLinearMap.adjoint_inner_right]
  have hge : (1 : ℝ) ≤ ‖jumpDissipatorCLM (undampedAnnihilationJump j)‖ := by
    calc (1 : ℝ)
        = ‖(jumpDissipatorCLM (undampedAnnihilationJump j) ρ_j).toContinuousLinearMap (eNat 0)‖ :=
            by rw [heval, norm_eNat]
      _ ≤ ‖(jumpDissipatorCLM (undampedAnnihilationJump j) ρ_j).toContinuousLinearMap‖ *
            ‖eNat 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖jumpDissipatorCLM (undampedAnnihilationJump j) ρ_j‖ * 1 := by
            rw [norm_eNat]
            exact mul_le_mul_of_nonneg_right
              (OperatorGauge.Carrier.norm_toContinuousLinearMap_le _) zero_le_one
      _ ≤ ‖jumpDissipatorCLM (undampedAnnihilationJump j)‖ * ‖ρ_j‖ := by
            rw [mul_one]
            exact (jumpDissipatorCLM (undampedAnnihilationJump j)).le_opNorm ρ_j
      _ = ‖jumpDissipatorCLM (undampedAnnihilationJump j)‖ := by rw [hρ_norm, mul_one]
  linarith

/-- **Sharpness of the generator domain hypothesis.** For any operator-norm-summable jump family
`(W, hW)` on `ℓ²(ℕ, ℂ)`, `(unboundedLindbladian natNumDiag isSelfAdjoint_natNumDiag W hW).domain`
is a strictly proper submodule of `TraceClassEnd L2Nat`. -/
theorem unboundedLindbladian_natNumDiag_domain_ne_top
    (W : ℕ → L2Nat →L[ℂ] L2Nat)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    (unboundedLindbladian natNumDiag isSelfAdjoint_natNumDiag W hW).domain ≠ ⊤ := by
  obtain ⟨v, hv⟩ := LinearPMap.not_mem_natShiftDiag_domain_witness
  have hv' : v ∉ natNumDiag.domain := by rwa [natNumDiag_domain]
  intro htop
  have hmem : traceClassRankOne v (eNat 0) ∈ unboundedHamiltonianLiouvillianDomain natNumDiag := by
    rw [← unboundedLindbladian_domain natNumDiag isSelfAdjoint_natNumDiag W hW, htop]
    trivial
  obtain ⟨hdom, -⟩ := (mem_unboundedHamiltonianLiouvillianDomain_iff _ _).1 hmem
  have hv_in := hdom (eNat 0) (single_mem_natNumDiag_domain 0)
  rw [toContinuousLinearMap_traceClassRankOne, rankOne_apply, inner_eNat_self, one_smul] at hv_in
  exact hv' hv_in

/-- **Sharpness of forward-time irreversibility (`0 ≤ t`).** For every `t > 0`, the dissipative
unbounded GKSL semigroup generated by `natNumDiag` and `dampedAnnihilationJump` admits no CPTP
left inverse on `TraceClassEnd L2Nat`. -/
theorem not_exists_isTraceClassCPTP_comp_unboundedLindbladSemigroup_eq_id {t : ℝ} (ht : 0 < t) :
    ¬ ∃ Φ : TraceClassEnd L2Nat →L[ℂ] TraceClassEnd L2Nat, IsTraceClassCPTP Φ ∧
      Φ.comp (unboundedLindbladSemigroup natNumDiag isSelfAdjoint_natNumDiag
        dampedAnnihilationJump exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump t) =
        ContinuousLinearMap.id ℂ (TraceClassEnd L2Nat) := by
  rintro ⟨Φ, hΦ, hcomp⟩
  set ρ₀₁ : TraceClassEnd L2Nat := traceClassRankOne (eNat 0) (eNat 1)
  have hρ_norm : ‖ρ₀₁‖ = 1 := by simp [ρ₀₁, norm_traceClassRankOne, norm_eNat]
  have happ := congrArg (fun Ψ : TraceClassEnd L2Nat →L[ℂ] TraceClassEnd L2Nat ↦ ‖Ψ ρ₀₁‖) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hρ_norm] at happ
  have hle : ‖Φ (unboundedLindbladSemigroup natNumDiag isSelfAdjoint_natNumDiag
      dampedAnnihilationJump exists_tendsto_sum_adjoint_mul_dampedAnnihilationJump t ρ₀₁)‖ ≤
      Real.exp (-t / 2) := by
    refine (hΦ.norm_apply_le _).trans_eq ?_
    rw [unboundedLindbladSemigroup_damped_rankOne_zero_one ht.le, norm_smul, hρ_norm, mul_one,
      Complex.norm_exp, show ((t : ℂ) * (Complex.I - (2⁻¹ : ℂ))).re = -t / 2 by simp; ring]
  have hlt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

end InfiniteDimensionalWitness

end PaperLib.QuantumDynamics
