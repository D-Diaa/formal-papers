module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.InformationTheory.QuantumChannel.HetGaussianChannel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Projective Unitary Symmetries, Quantum Channels, and Bosonic Weyl Representations

This module bridges infinite-dimensional Hilbert-space quantum mechanics with finite-mode
symplectic phase-space Gaussian quantum information:

1. `PaperLib.QuantumInformation.ProjectiveUnitaryRep`: projective unitary group representations
   $U(g_2) U(g_1) = \omega(g_1, g_2) U(g_2 g_1)$ on complete complex Hilbert spaces, proving
   phase cancellation on Schrödinger trace-class conjugation $\mathcal{U}_g(\rho) = U(g)\rho
   U(g)^\dagger$ and Heisenberg observable conjugation $\mathcal{U}_g^\dagger(K) = U(g)^\dagger K
   U(g)$.
2. `PaperLib.QuantumInformation.TraceClassChannel`: heterogeneous completely positive,
   trace-preserving (CPTP) bounded linear maps between
   `PaperLib.OperatorIdeal.TraceClassEnd HA` and `PaperLib.OperatorIdeal.TraceClassEnd HB`,
   proving singular-value rank-one density/extensionality on `TraceClassEnd`, Riesz construction
   of the Heisenberg dual $\mathcal{E}^\dagger : \mathcal{B}(H_B) \to \mathcal{B}(H_A)$, full
   Schrödinger–Heisenberg trace duality, unitality, functoriality, and symmetry covariance
   equivalences.
3. `PaperLib.QuantumInformation.BosonicWeylRep`: canonical commutation relations in Weyl
   displacement form on an arbitrary complete complex Hilbert space $H$, coherent states,
   Hilbert-space Gaussian states, homogeneous and inhomogeneous Gaussian unitaries, symplectic
   phase-space homomorphism induced by projective Gaussian symmetry representations, and
   Hilbert-space bosonic Gaussian channels.
4. `PaperLib.QuantumInformation.schrodingerWeylRep`: concrete constructive realization of
   `BosonicWeylRep` on $L^2(\mathbb{R}^\mu)$ for every finite mode index set `μ`.

## Main declarations

* `PaperLib.QuantumInformation.ProjectiveUnitaryRep`, `ProjectiveUnitaryRep.actTraceClass`,
  `ProjectiveUnitaryRep.actTraceClass_one`, `ProjectiveUnitaryRep.actTraceClass_mul`.
* `PaperLib.QuantumInformation.traceClassEnd_ext_of_rankOne`,
  `PaperLib.QuantumInformation.TraceClassChannel`, `TraceClassChannel.dualOp`,
  `TraceClassChannel.trace_mulLeft_apply`, `TraceClassChannel.IsCovariant`,
  `TraceClassChannel.isCovariant_iff_conj_eq`, `TraceClassChannel.isCovariant_iff_dualOp`.
* `PaperLib.QuantumInformation.BosonicWeylRep`, `BosonicWeylRep.disp_injective`,
  `BosonicWeylRep.IsGaussianState`, `BosonicWeylRep.IsSymplecticGaussianUnitary`,
  `BosonicWeylRep.symplecticPhaseRepOfProjective`,
  `PaperLib.QuantumInformation.IsBosonicGaussianChannel`.
* `PaperLib.QuantumInformation.SchrodingerSpace`, `PaperLib.QuantumInformation.schrodingerWeylRep`,
  `PaperLib.QuantumInformation.exists_bosonicWeylRep`.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory PaperLib.OperatorIdeal QuantumInformation
  TauCeti Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace PaperLib.QuantumInformation

universe u v w

/-! ### 1. Unit-Modulus Phase Helpers and Projective Unitary Representations -/

section ProjectiveUnitary

private lemma mul_star_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : c * star c = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]

private lemma star_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [mul_comm, mul_star_of_norm_eq_one hc]

private lemma mul_conj_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : c * conj c = 1 := by
  rw [← RCLike.star_def, mul_star_of_norm_eq_one hc]

private lemma conj_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : conj c * c = 1 := by
  rw [mul_comm, mul_conj_of_norm_eq_one hc]

lemma adjoint_mul_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (A * B) =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A := star_mul A B

lemma adjoint_one_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := star_one (H →L[ℂ] H)

/-- Every `ℂ`-linear isometric equivalence `U : H ≃ₗᵢ[ℂ] H` induces a unitary bounded operator in
`unitary (H →L[ℂ] H)` whose Hilbert-space adjoint is `U.symm`. -/
theorem linearIsometryEquiv_adjoint_eq_symm {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    ContinuousLinearMap.adjoint U.toLinearIsometry.toContinuousLinearMap =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro y; refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ
  rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]

theorem linearIsometryEquiv_mem_unitary {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    U.toLinearIsometry.toContinuousLinearMap ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint U.toLinearIsometry.toContinuousLinearMap *
      U.toLinearIsometry.toContinuousLinearMap = 1 ∧
    U.toLinearIsometry.toContinuousLinearMap *
      ContinuousLinearMap.adjoint U.toLinearIsometry.toContinuousLinearMap = 1
  rw [linearIsometryEquiv_adjoint_eq_symm]; refine ⟨?_, ?_⟩ <;> ext x <;> simp

/-- A projective unitary representation of a group `G` on a complete complex Hilbert space `H`,
satisfying $U(g_2) U(g_1) = \omega(g_1, g_2) U(g_2 g_1)$ for unit-modulus cocycle phases
$|\omega(g_1, g_2)| = 1$. -/
structure ProjectiveUnitaryRep (G : Type*) [Group G] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Unitary operator $U(g) \in \mathrm{U}(H)$ assigned to $g \in G$. -/
  op : G → (H →L[ℂ] H)
  /-- Projective multiplier cocycle $\omega : G \times G \to \mathrm{U}(1) \subset \mathbb{C}$. -/
  cocycle : G → G → ℂ
  /-- Every $U(g)$ is unitary. -/
  op_mem_unitary : ∀ g : G, op g ∈ unitary (H →L[ℂ] H)
  /-- Every cocycle value has unit modulus $|\omega(g_1, g_2)| = 1$. -/
  norm_cocycle : ∀ g₁ g₂ : G, ‖cocycle g₁ g₂‖ = 1
  /-- Projective multiplication law $U(g_2) U(g_1) = \omega(g_1, g_2) U(g_2 g_1)$. -/
  op_mul : ∀ g₂ g₁ : G, op g₂ * op g₁ = cocycle g₁ g₂ • op (g₂ * g₁)

namespace ProjectiveUnitaryRep

variable {G : Type*} [Group G] {H : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Identity operator relation $U(1) = \omega(1, 1) I_H$. -/
theorem op_one_eq_smul_one (U : ProjectiveUnitaryRep G H) :
    U.op 1 = U.cocycle 1 1 • (1 : H →L[ℂ] H) := by
  have hunit := (Unitary.mem_iff.1 (U.op_mem_unitary 1)).2
  have hsq : U.op 1 * U.op 1 = U.cocycle 1 1 • U.op 1 := by
    simpa using U.op_mul 1 1
  calc U.op 1
      = U.op 1 * (U.op 1 * star (U.op 1)) := by rw [hunit, mul_one]
    _ = (U.op 1 * U.op 1) * star (U.op 1) := (mul_assoc _ _ _).symm
    _ = (U.cocycle 1 1 • U.op 1) * star (U.op 1) := by rw [hsq]
    _ = U.cocycle 1 1 • (1 : H →L[ℂ] H) := by rw [smul_mul_assoc, hunit]

/-- Trivial projective unitary representation $g \mapsto I_K$ with $\omega \equiv 1$. -/
def trivial (Γ : Type*) [Group Γ] (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    ProjectiveUnitaryRep Γ K where
  op _ := 1
  cocycle _ _ := 1
  op_mem_unitary _ := Submonoid.one_mem _
  norm_cocycle _ _ := norm_one
  op_mul _ _ := by simp

/-- Upgrade an ordinary unitary group representation $G \to \mathrm{U}(H)$ to a projective unitary
representation with trivial cocycle $\omega \equiv 1$. -/
def ofMonoidHom (π : G →* unitary (H →L[ℂ] H)) : ProjectiveUnitaryRep G H where
  op g := (π g : H →L[ℂ] H)
  cocycle _ _ := 1
  op_mem_unitary g := (π g).2
  norm_cocycle _ _ := norm_one
  op_mul g₂ g₁ := by
    rw [one_smul, map_mul]
    rfl

/-- Induced Schrödinger conjugation superoperator $\mathcal{U}_g(\rho) = U(g)\rho U(g)^\dagger$
on `PaperLib.OperatorIdeal.TraceClassEnd H`. -/
@[expose] def actTraceClass (U : ProjectiveUnitaryRep G H) (g : G) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  unitaryConjCLM (U.op g)

theorem actTraceClass_def (U : ProjectiveUnitaryRep G H) (g : G) :
    U.actTraceClass g = unitaryConjCLM (U.op g) :=
  rfl

/-- Every symmetry superoperator $\mathcal{U}_g$ is CPTP on `TraceClassEnd H`. -/
theorem isTraceClassCPTP_actTraceClass (U : ProjectiveUnitaryRep G H) (g : G) :
    IsTraceClassCPTP (U.actTraceClass g) :=
  isTraceClassCPTP_unitaryConjCLM (U.op_mem_unitary g)

/-- Exact identity law $\mathcal{U}_1 = \mathrm{id}$ (cocycle phase $\omega(1,1)$ cancels). -/
@[simp]
theorem actTraceClass_one (U : ProjectiveUnitaryRep G H) :
    U.actTraceClass 1 = ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  ext ρ x
  simp only [actTraceClass_def, toContinuousLinearMap_unitaryConjCLM,
    ← ContinuousLinearMap.mul_def]
  rw [U.op_one_eq_smul_one, map_smulₛₗ, adjoint_one_eq, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul, mul_conj_of_norm_eq_one (U.norm_cocycle 1 1), one_smul,
    ContinuousLinearMap.id_apply]

/-- Exact group homomorphism law $\mathcal{U}_{g_2 g_1} = \mathcal{U}_{g_2} \circ \mathcal{U}_{g_1}$
on trace-class states (cocycle phase $\omega(g_1, g_2)$ cancels). -/
theorem actTraceClass_mul (U : ProjectiveUnitaryRep G H) (g₂ g₁ : G) :
    U.actTraceClass (g₂ * g₁) = (U.actTraceClass g₂).comp (U.actTraceClass g₁) := by
  ext ρ x
  have hmul := U.op_mul g₂ g₁
  have hadj : ContinuousLinearMap.adjoint (U.op g₁) * ContinuousLinearMap.adjoint (U.op g₂) =
      conj (U.cocycle g₁ g₂) • ContinuousLinearMap.adjoint (U.op (g₂ * g₁)) := by
    rw [← adjoint_mul_eq, hmul, map_smulₛₗ]
  rw [ContinuousLinearMap.comp_apply]
  simp only [actTraceClass_def, toContinuousLinearMap_unitaryConjCLM,
    ← ContinuousLinearMap.mul_def]
  symm
  calc (U.op g₂ * (U.op g₁ * (ρ.toContinuousLinearMap * ContinuousLinearMap.adjoint (U.op g₁)) *
          ContinuousLinearMap.adjoint (U.op g₂))) x
      = ((U.op g₂ * U.op g₁) * ρ.toContinuousLinearMap *
          (ContinuousLinearMap.adjoint (U.op g₁) * ContinuousLinearMap.adjoint (U.op g₂))) x := by
          simp only [mul_assoc]
    _ = (U.op (g₂ * g₁) * (ρ.toContinuousLinearMap *
          ContinuousLinearMap.adjoint (U.op (g₂ * g₁)))) x := by
          rw [hmul, hadj, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
            conj_mul_of_norm_eq_one (U.norm_cocycle g₁ g₂), one_smul, mul_assoc]

@[simp]
theorem actTraceClass_inv_comp (U : ProjectiveUnitaryRep G H) (g : G) :
    (U.actTraceClass g⁻¹).comp (U.actTraceClass g) =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  rw [← U.actTraceClass_mul, inv_mul_cancel, U.actTraceClass_one]

@[simp]
theorem actTraceClass_comp_inv (U : ProjectiveUnitaryRep G H) (g : G) :
    (U.actTraceClass g).comp (U.actTraceClass g⁻¹) =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  rw [← U.actTraceClass_mul, mul_inv_cancel, U.actTraceClass_one]

/-- Heisenberg observable action $\mathcal{U}_g^\dagger(K) = U(g)^\dagger K U(g)$ on bounded
operators $K \in \mathcal{B}(H)$. -/
@[expose] def actObs (U : ProjectiveUnitaryRep G H) (g : G) (K : H →L[ℂ] H) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint (U.op g) * K * U.op g

@[simp]
theorem actObs_one (U : ProjectiveUnitaryRep G H) (K : H →L[ℂ] H) :
    U.actObs 1 K = K := by
  rw [actObs, U.op_one_eq_smul_one, map_smulₛₗ, adjoint_one_eq, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul, mul_conj_of_norm_eq_one (U.norm_cocycle 1 1), one_smul]

theorem actObs_mul (U : ProjectiveUnitaryRep G H) (g₂ g₁ : G) (K : H →L[ℂ] H) :
    U.actObs (g₂ * g₁) K = U.actObs g₁ (U.actObs g₂ K) := by
  have hmul := U.op_mul g₂ g₁
  have hadj : ContinuousLinearMap.adjoint (U.op g₁) * ContinuousLinearMap.adjoint (U.op g₂) =
      conj (U.cocycle g₁ g₂) • ContinuousLinearMap.adjoint (U.op (g₂ * g₁)) := by
    rw [← adjoint_mul_eq, hmul, map_smulₛₗ]
  calc U.actObs (g₂ * g₁) K
      = (U.cocycle g₁ g₂ * conj (U.cocycle g₁ g₂)) • U.actObs (g₂ * g₁) K := by
          rw [mul_conj_of_norm_eq_one (U.norm_cocycle g₁ g₂), one_smul]
    _ = (conj (U.cocycle g₁ g₂) • ContinuousLinearMap.adjoint (U.op (g₂ * g₁))) * K *
          (U.cocycle g₁ g₂ • U.op (g₂ * g₁)) := by
          rw [actObs, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    _ = (ContinuousLinearMap.adjoint (U.op g₁) * ContinuousLinearMap.adjoint (U.op g₂)) * K *
          (U.op g₂ * U.op g₁) := by rw [← hadj, ← hmul]
    _ = U.actObs g₁ (U.actObs g₂ K) := by simp only [actObs, mul_assoc]

/-- Schrödinger–Heisenberg trace duality for projective unitary actions:
$\mathrm{tr}(K\,\mathcal{U}_g(\rho)) = \mathrm{tr}(\mathcal{U}_g^\dagger(K)\,\rho)$. -/
theorem trace_mulLeft_actTraceClass (U : ProjectiveUnitaryRep G H) (g : G)
    (K : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM K (U.actTraceClass g ρ)) =
      TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (U.actObs g K) ρ) := by
  have h1 : mulLeftCLM K (U.actTraceClass g ρ) =
      sandwichCLM (K * U.op g) (ContinuousLinearMap.adjoint (U.op g)) ρ := by
    ext x
    simp [actTraceClass_def, toContinuousLinearMap_unitaryConjCLM,
      toContinuousLinearMap_sandwichCLM]
  rw [h1, traceClassTraceCLM_sandwichCLM]
  rfl

end ProjectiveUnitaryRep

end ProjectiveUnitary

/-! ### 2. Heterogeneous Trace-Class Quantum Channels and Heisenberg Duality -/

section TraceClassChannels

section RankOneDensity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Singular-value series expansion of any trace-class operator as a trace-norm convergent sum of
rank-one trace-class operators. -/
theorem exists_hasSum_traceClassRankOne (ρ : TraceClassEnd H) :
    ∃ (ι : Type u) (e f : ι → H) (σ : ι → ℝ),
      HasSum (fun i ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i)) ρ := by
  set T : H →L[ℂ] H := ρ.toContinuousLinearMap
  have hfin : T.nuclearENorm ≠ ∞ := by
    simpa [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using ρ.mem_finiteSubmodule
  have hTc : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_zero, hT_sum, hsing⟩ :=
    hTc.exists_orthonormal_hasSum_rankOne
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff (fun i ↦ (hσ_pos i).le) hσ_zero).1 <|
      (NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hfin)).congr hsing
  have hterm_sum : Summable (fun i ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i)) :=
    .of_norm_bounded hσ_sum fun i ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le,
        norm_traceClassRankOne, hf.1 i, he.1 i, mul_one, mul_one]
  refine ⟨ι, e, f, σ, ?_⟩
  have hhas := hterm_sum.hasSum
  suffices h_eq : (∑' i, (σ i : ℂ) • traceClassRankOne (f i) (e i)) = ρ by rwa [← h_eq]
  apply OperatorGauge.Carrier.ext
  have hL' : HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i))
      (∑' i, (σ i : ℂ) • traceClassRankOne (f i) (e i)).toContinuousLinearMap := by
    simpa using (OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum hhas
  exact hL'.unique hT_sum

/-- Two continuous `ℂ`-linear maps out of `TraceClassEnd H` coincide if and only if they
agree on all rank-one operators `|v⟩⟨u|`. -/
theorem traceClassEnd_ext_of_rankOne {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L₁ L₂ : TraceClassEnd H →L[ℂ] E}
    (h : ∀ v u : H, L₁ (traceClassRankOne v u) = L₂ (traceClassRankOne v u)) :
    L₁ = L₂ := by
  ext ρ
  obtain ⟨ι, e, f, σ, hsum⟩ := exists_hasSum_traceClassRankOne ρ
  exact (L₁.hasSum hsum).unique ((L₂.hasSum hsum).congr_fun fun i ↦ by rw [map_smul, map_smul, h])

/-- Continuous `ℂ`-linear map `v ↦ |v⟩⟨u|` into `TraceClassEnd H` for fixed `u : H`. -/
def traceClassRankOneKetCLM (u : H) : H →L[ℂ] TraceClassEnd H :=
  LinearMap.mkContinuous
    { toFun v := traceClassRankOne v u
      map_add' v₁ v₂ := by ext x; simp [rankOne_apply]
      map_smul' c v := by ext x; simp [rankOne_apply, smul_smul] }
    ‖u‖ fun v ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, norm_traceClassRankOne, mul_comm]

@[simp]
theorem traceClassRankOneKetCLM_apply (u v : H) :
    traceClassRankOneKetCLM u v = traceClassRankOne v u := by
  simp [traceClassRankOneKetCLM]

theorem norm_traceClassRankOneKetCLM_le (u : H) : ‖traceClassRankOneKetCLM u‖ ≤ ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

/-- Bounded sesquilinear functional `(u, v) ↦ ℓ(|v⟩⟨u|)` associated to `ℓ`. -/
def sesquilinearOfTraceFunctional (ℓ : TraceClassEnd H →L[ℂ] ℂ) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun u := ℓ.comp (traceClassRankOneKetCLM u)
      map_add' u₁ u₂ := by
        ext v
        have h : traceClassRankOne v (u₁ + u₂) =
            traceClassRankOne v u₁ + traceClassRankOne v u₂ := by
          ext x; simp [rankOne_apply]
        simp [h]
      map_smul' c u := by
        ext v
        have h : traceClassRankOne v (c • u) =
            star c • traceClassRankOne v u := by
          ext x; simp [rankOne_apply]
        simp [h, RCLike.star_def] }
    ‖ℓ‖ fun u ↦ (ContinuousLinearMap.opNorm_comp_le ℓ (traceClassRankOneKetCLM u)).trans
      (mul_le_mul_of_nonneg_left (norm_traceClassRankOneKetCLM_le u) (norm_nonneg ℓ))

@[simp]
theorem sesquilinearOfTraceFunctional_apply (ℓ : TraceClassEnd H →L[ℂ] ℂ) (u v : H) :
    sesquilinearOfTraceFunctional ℓ u v = ℓ (traceClassRankOne v u) := by
  simp [sesquilinearOfTraceFunctional]

end RankOneDensity

/-- Complete positivity of a bounded superoperator between potentially distinct trace-class spaces
`TraceClassEnd HA` and `TraceClassEnd HB`. -/
@[expose] def IsHetTraceClassCP {HA : Type u} {HB : Type v}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    (Φ : TraceClassEnd HA →L[ℂ] TraceClassEnd HB) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (TraceClassEnd HA)),
    0 ≤ M.map OperatorGauge.Carrier.toContinuousLinearMap →
      0 ≤ (M.map Φ).map OperatorGauge.Carrier.toContinuousLinearMap

/-- Trace preservation of a bounded superoperator between `TraceClassEnd HA` and
`TraceClassEnd HB`. -/
@[expose] def IsHetTracePreserving {HA : Type u} {HB : Type v}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    (Φ : TraceClassEnd HA →L[ℂ] TraceClassEnd HB) : Prop :=
  ∀ ρ : TraceClassEnd HA,
    TauCeti.traceClassTraceCLM ℂ HB (Φ ρ) = TauCeti.traceClassTraceCLM ℂ HA ρ

theorem IsHetTraceClassCP.map_isTraceClassPositive {HA : Type u} {HB : Type v}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    {Φ : TraceClassEnd HA →L[ℂ] TraceClassEnd HB}
    (hΦ : IsHetTraceClassCP Φ) {ρ : TraceClassEnd HA}
    (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (Φ ρ) := by
  rw [isTraceClassPositive_iff] at hρ ⊢
  let M : CStarMatrix (Fin 1) (Fin 1) (TraceClassEnd HA) :=
    CStarMatrix.ofMatrix fun _ _ ↦ ρ
  have hM : 0 ≤ M.map OperatorGauge.Carrier.toContinuousLinearMap := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro B
    simp only [Fin.sum_univ_one, CStarMatrix.map_apply, M]
    exact ContinuousLinearMap.nonneg_iff_isPositive.2 (hρ.adjoint_conj (B 0))
  have hΦM := (CStarMatrix.nonneg_iff_forall_sum_nonneg.1 (hΦ 1 M hM)) fun _ ↦ 1
  simp only [Fin.sum_univ_one, CStarMatrix.map_apply, M, star_one, one_mul, mul_one] at hΦM
  exact ContinuousLinearMap.nonneg_iff_isPositive.1 hΦM

/-- A Schrödinger-picture quantum channel (CPTP bounded linear superoperator) from
`TraceClassEnd HA` to `TraceClassEnd HB`. -/
@[ext]
structure TraceClassChannel (HA : Type u) (HB : Type v)
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB] where
  /-- Underlying bounded linear map between trace-class spaces. -/
  toCLM : TraceClassEnd HA →L[ℂ] TraceClassEnd HB
  /-- Complete positivity. -/
  isCP : IsHetTraceClassCP toCLM
  /-- Trace preservation. -/
  isTP : IsHetTracePreserving toCLM

namespace TraceClassChannel

variable {HA : Type u} {HB : Type v} {HC : Type w}
  [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
  [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
  [NormedAddCommGroup HC] [InnerProductSpace ℂ HC] [CompleteSpace HC]

instance instCoeFun :
    CoeFun (TraceClassChannel HA HB)
      (fun _ ↦ TraceClassEnd HA → TraceClassEnd HB) :=
  ⟨fun E ρ ↦ E.toCLM ρ⟩

/-- Every `TraceClassChannel` maps density states on `HA` to density states on `HB`. -/
theorem map_isDensityState (E : TraceClassChannel HA HB)
    {ρ : TraceClassEnd HA} (hρ : IsDensityState ρ) :
    IsDensityState (E ρ) := by
  rw [isDensityState_iff] at hρ ⊢
  exact ⟨E.isCP.map_isTraceClassPositive hρ.1, (E.isTP ρ).trans hρ.2⟩

/-- Identity quantum channel on `K`. -/
@[expose] def id (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    TraceClassChannel K K where
  toCLM := ContinuousLinearMap.id ℂ (TraceClassEnd K)
  isCP := isTraceClassCP_iff.mp isTraceClassCP_id
  isTP := isTracePreserving_iff.mp isTracePreserving_id

/-- Composition `F.comp E` of trace-class quantum channels `HA → HB → HC`. -/
@[expose] def comp (F : TraceClassChannel HB HC) (E : TraceClassChannel HA HB) :
    TraceClassChannel HA HC where
  toCLM := F.toCLM.comp E.toCLM
  isCP := by
    intro k M hM
    rw [show M.map (F.toCLM.comp E.toCLM) = (M.map E.toCLM).map F.toCLM by ext i j; rfl]
    exact F.isCP k (M.map E.toCLM) (E.isCP k M hM)
  isTP := fun ρ ↦ (F.isTP (E ρ)).trans (E.isTP ρ)

@[simp]
theorem comp_toCLM (F : TraceClassChannel HB HC) (E : TraceClassChannel HA HB) :
    (F.comp E).toCLM = F.toCLM.comp E.toCLM := rfl

@[simp]
theorem comp_apply (F : TraceClassChannel HB HC) (E : TraceClassChannel HA HB)
    (ρ : TraceClassEnd HA) :
    (F.comp E) ρ = F (E ρ) :=
  ContinuousLinearMap.comp_apply F.toCLM E.toCLM ρ

/-- Unitary conjugation channel `ρ ↦ U ρ U†` associated to a unitary operator
`U ∈ unitary (HA →L[ℂ] HA)`. -/
@[expose] def ofUnitary {U : HA →L[ℂ] HA} (hU : U ∈ unitary (HA →L[ℂ] HA)) :
    TraceClassChannel HA HA where
  toCLM := unitaryConjCLM U
  isCP := isTraceClassCP_iff.mp
    (isTraceClassCPTP_iff.mp (isTraceClassCPTP_unitaryConjCLM hU)).1
  isTP := isTracePreserving_iff.mp
    (isTraceClassCPTP_iff.mp (isTraceClassCPTP_unitaryConjCLM hU)).2

/-- Symmetry conjugation channel `ρ ↦ U_g ρ U_g†` induced by a `ProjectiveUnitaryRep`. -/
@[expose] def ofProjectiveRep {G : Type*} [Group G] (U : ProjectiveUnitaryRep G HA) (g : G) :
    TraceClassChannel HA HA where
  toCLM := U.actTraceClass g
  isCP := isTraceClassCP_iff.mp
    (isTraceClassCPTP_iff.mp (U.isTraceClassCPTP_actTraceClass g)).1
  isTP := isTracePreserving_iff.mp
    (isTraceClassCPTP_iff.mp (U.isTraceClassCPTP_actTraceClass g)).2

/-- Heisenberg-picture dual map $\mathcal{E}^\dagger : \mathcal{B}(H_B) \to \mathcal{B}(H_A)$
uniquely characterized by $\langle u, \mathcal{E}^\dagger(K) v \rangle =
\mathrm{tr}(K\,\mathcal{E}(|v\rangle\langle u|))$. -/
def dualOp (E : TraceClassChannel HA HB) (K : HB →L[ℂ] HB) : HA →L[ℂ] HA :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin
    (sesquilinearOfTraceFunctional
      ((TauCeti.traceClassTraceCLM ℂ HB).comp ((mulLeftCLM K).comp E.toCLM))))

/-- Inner-product evaluation of the Heisenberg dual on rank-one transitions. -/
theorem inner_dualOp (E : TraceClassChannel HA HB) (K : HB →L[ℂ] HB) (u v : HA) :
    ⟪u, E.dualOp K v⟫_ℂ =
      TauCeti.traceClassTraceCLM ℂ HB
        (mulLeftCLM K (E (traceClassRankOne v u))) := by
  rw [dualOp, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply, sesquilinearOfTraceFunctional_apply]
  rfl

theorem dualOp_smul (E : TraceClassChannel HA HB) (c : ℂ) (K : HB →L[ℂ] HB) :
    E.dualOp (c • K) = c • E.dualOp K := by
  apply ContinuousLinearMap.ext; intro v; refine ext_inner_left ℂ fun u ↦ ?_
  have hmul : mulLeftCLM (c • K) (E (traceClassRankOne v u)) =
      c • mulLeftCLM K (E (traceClassRankOne v u)) := by
    ext x
    simp only [toContinuousLinearMap_mulLeftCLM, ContinuousLinearMap.smul_comp,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply]
  rw [E.inner_dualOp, hmul, map_smul, smul_eq_mul, smul_apply, inner_smul_right, E.inner_dualOp]

/-- Full Schrödinger–Heisenberg trace duality:
$\mathrm{tr}_{H_B}(K\,\mathcal{E}(\rho)) = \mathrm{tr}_{H_A}(\mathcal{E}^\dagger(K)\,\rho)$ for
every bounded observable $K \in \mathcal{B}(H_B)$ and trace-class operator $\rho$ on $H_A$. -/
theorem trace_mulLeft_apply (E : TraceClassChannel HA HB) (K : HB →L[ℂ] HB)
    (ρ : TraceClassEnd HA) :
    TauCeti.traceClassTraceCLM ℂ HB (mulLeftCLM K (E ρ)) =
      TauCeti.traceClassTraceCLM ℂ HA (mulLeftCLM (E.dualOp K) ρ) := by
  let L₁ : TraceClassEnd HA →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ HB).comp ((mulLeftCLM K).comp E.toCLM)
  let L₂ : TraceClassEnd HA →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ HA).comp (mulLeftCLM (E.dualOp K))
  suffices hL : L₁ = L₂ from DFunLike.congr_fun hL ρ
  refine traceClassEnd_ext_of_rankOne fun v u ↦ ?_
  change TauCeti.traceClassTraceCLM ℂ HB
      (mulLeftCLM K (E (traceClassRankOne v u))) =
    TauCeti.traceClassTraceCLM ℂ HA
      (mulLeftCLM (E.dualOp K) (traceClassRankOne v u))
  have hrk : mulLeftCLM (E.dualOp K) (traceClassRankOne v u) =
      traceClassRankOne (E.dualOp K v) u := by
    ext x; simp [rankOne_apply]
  rw [hrk, traceClassTraceCLM_traceClassRankOne, E.inner_dualOp]

/-- Unitality of the Heisenberg dual: $\mathcal{E}^\dagger(I_{H_B}) = I_{H_A}$. -/
@[simp]
theorem dualOp_one (E : TraceClassChannel HA HB) : E.dualOp 1 = 1 := by
  apply ContinuousLinearMap.ext; intro v; refine ext_inner_left ℂ fun u ↦ ?_
  rw [E.inner_dualOp, mulLeftCLM_one, ContinuousLinearMap.id_apply, E.isTP,
    traceClassTraceCLM_traceClassRankOne]; rfl

/-- Contravariant functoriality of the Heisenberg dual:
$(\mathcal{F} \circ \mathcal{E})^\dagger(L) = \mathcal{E}^\dagger(\mathcal{F}^\dagger(L))$. -/
theorem comp_dualOp (F : TraceClassChannel HB HC) (E : TraceClassChannel HA HB)
    (L : HC →L[ℂ] HC) : (F.comp E).dualOp L = E.dualOp (F.dualOp L) := by
  apply ContinuousLinearMap.ext; intro v; refine ext_inner_left ℂ fun u ↦ ?_
  rw [(F.comp E).inner_dualOp, comp_apply, F.trace_mulLeft_apply, E.inner_dualOp]

@[simp]
theorem ofUnitary_dualOp {U : HA →L[ℂ] HA} (hU : U ∈ unitary (HA →L[ℂ] HA)) (K : HA →L[ℂ] HA) :
    (ofUnitary hU).dualOp K = ContinuousLinearMap.adjoint U * K * U := by
  apply ContinuousLinearMap.ext; intro v; refine ext_inner_left ℂ fun u ↦ ?_
  rw [(ofUnitary hU).inner_dualOp]
  change TauCeti.traceClassTraceCLM ℂ HA
      (mulLeftCLM K (unitaryConjCLM U (traceClassRankOne v u))) =
    ⟪u, (ContinuousLinearMap.adjoint U * K * U) v⟫_ℂ
  have h1 : mulLeftCLM K (unitaryConjCLM U (traceClassRankOne v u)) =
      sandwichCLM (K * U) (ContinuousLinearMap.adjoint U)
        (traceClassRankOne v u) := by
    ext x
    simp [toContinuousLinearMap_unitaryConjCLM, toContinuousLinearMap_sandwichCLM]
  have h2 : mulLeftCLM (ContinuousLinearMap.adjoint U ∘L (K * U))
      (traceClassRankOne v u) =
      traceClassRankOne ((ContinuousLinearMap.adjoint U * K * U) v) u := by
    ext x; simp [rankOne_apply, mul_assoc]
  rw [h1, traceClassTraceCLM_sandwichCLM, h2, traceClassTraceCLM_traceClassRankOne]

/-- Symmetry transformation $\mathcal{U}_{B,g} \circ \mathcal{E} \circ \mathcal{U}_{A,g^{-1}}$ of a
quantum channel under projective unitary symmetry representations `UA, UB`. -/
@[expose] def symmConj {G : Type*} [Group G]
    (UA : ProjectiveUnitaryRep G HA) (UB : ProjectiveUnitaryRep G HB)
    (g : G) (E : TraceClassChannel HA HB) : TraceClassChannel HA HB :=
  ((ofProjectiveRep UB g).comp E).comp (ofProjectiveRep UA g⁻¹)

@[simp]
theorem symmConj_toCLM {G : Type*} [Group G] (UA : ProjectiveUnitaryRep G HA)
    (UB : ProjectiveUnitaryRep G HB) (g : G) (E : TraceClassChannel HA HB) :
    (E.symmConj UA UB g).toCLM = ((UB.actTraceClass g).comp E.toCLM).comp (UA.actTraceClass g⁻¹) :=
  rfl

/-- $(U_A, U_B)$-covariance of a quantum channel $\mathcal{E}$:
$\mathcal{E} \circ \mathcal{U}_{A,g} = \mathcal{U}_{B,g} \circ \mathcal{E}$ for all $g \in G$. -/
def IsCovariant {G : Type*} [Group G]
    (UA : ProjectiveUnitaryRep G HA) (UB : ProjectiveUnitaryRep G HB)
    (E : TraceClassChannel HA HB) : Prop :=
  ∀ g : G, E.toCLM.comp (UA.actTraceClass g) = (UB.actTraceClass g).comp E.toCLM

/-- Equivalence between intertwining $\mathcal{E} \circ \mathcal{U}_{A,g} = \mathcal{U}_{B,g} \circ
\mathcal{E}$ and conjugation invariance $\mathcal{U}_{B,g} \circ \mathcal{E} \circ
\mathcal{U}_{A,g^{-1}} = \mathcal{E}$. -/
theorem isCovariant_iff_conj_eq {G : Type*} [Group G]
    (UA : ProjectiveUnitaryRep G HA) (UB : ProjectiveUnitaryRep G HB)
    (E : TraceClassChannel HA HB) :
    E.IsCovariant UA UB ↔
      ∀ g : G, ((UB.actTraceClass g).comp E.toCLM).comp (UA.actTraceClass g⁻¹) = E.toCLM := by
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · rw [← h g, ContinuousLinearMap.comp_assoc, UA.actTraceClass_comp_inv,
      ContinuousLinearMap.comp_id]
  · calc E.toCLM.comp (UA.actTraceClass g)
        = (((UB.actTraceClass g).comp E.toCLM).comp (UA.actTraceClass g⁻¹)).comp
            (UA.actTraceClass g) := by rw [h g]
      _ = (UB.actTraceClass g).comp E.toCLM := by
            rw [ContinuousLinearMap.comp_assoc, UA.actTraceClass_inv_comp,
              ContinuousLinearMap.comp_id]

/-- Equivalence between Schrödinger covariance and Heisenberg observable covariance
$\mathcal{E}^\dagger(U_B(g)^\dagger K U_B(g)) = U_A(g)^\dagger \mathcal{E}^\dagger(K) U_A(g)$. -/
theorem isCovariant_iff_dualOp {G : Type*} [Group G]
    (UA : ProjectiveUnitaryRep G HA) (UB : ProjectiveUnitaryRep G HB)
    (E : TraceClassChannel HA HB) :
    E.IsCovariant UA UB ↔
      ∀ (g : G) (K : HB →L[ℂ] HB), E.dualOp (UB.actObs g K) = UA.actObs g (E.dualOp K) := by
  constructor
  · intro hcov g K
    apply ContinuousLinearMap.ext
    intro v
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [E.inner_dualOp, ← UB.trace_mulLeft_actTraceClass]
    have hg := DFunLike.congr_fun (hcov g) (traceClassRankOne v u)
    change TauCeti.traceClassTraceCLM ℂ HB
        (mulLeftCLM K ((UB.actTraceClass g).comp E.toCLM (traceClassRankOne v u))) =
      ⟪u, UA.actObs g (E.dualOp K) v⟫_ℂ
    rw [← hg, ContinuousLinearMap.comp_apply, E.trace_mulLeft_apply, UA.trace_mulLeft_actTraceClass]
    have hrk : mulLeftCLM (UA.actObs g (E.dualOp K)) (traceClassRankOne v u) =
        traceClassRankOne (UA.actObs g (E.dualOp K) v) u := by
      ext x; simp [rankOne_apply]
    rw [hrk, traceClassTraceCLM_traceClassRankOne]
  · intro hdual g
    refine traceClassEnd_ext_of_rankOne fun v u ↦ ?_
    apply OperatorGauge.Carrier.ext; apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℂ fun y ↦ ?_
    have htr : ∀ σ : TraceClassEnd HB,
        TauCeti.traceClassTraceCLM ℂ HB (mulLeftCLM (rankOne ℂ x y) σ) =
          ⟪y, σ.toContinuousLinearMap x⟫_ℂ := by
      intro σ
      rw [traceClassTraceCLM_mulLeft_eq_mulRight]
      have h1 : mulRightCLM (rankOne ℂ x y) σ =
          traceClassRankOne (σ.toContinuousLinearMap x) y := by
        ext z; simp [rankOne_apply]
      rw [h1, traceClassTraceCLM_traceClassRankOne]
    have hK := hdual g (rankOne ℂ x y)
    have hLHS : ⟪y, ((E.toCLM.comp (UA.actTraceClass g))
          (traceClassRankOne v u)).toContinuousLinearMap x⟫_ℂ =
        TauCeti.traceClassTraceCLM ℂ HA
          (mulLeftCLM (UA.actObs g (E.dualOp (rankOne ℂ x y)))
            (traceClassRankOne v u)) := by
      rw [← htr, ContinuousLinearMap.comp_apply, E.trace_mulLeft_apply,
        UA.trace_mulLeft_actTraceClass]
    have hRHS : ⟪y, (((UB.actTraceClass g).comp E.toCLM)
          (traceClassRankOne v u)).toContinuousLinearMap x⟫_ℂ =
        TauCeti.traceClassTraceCLM ℂ HA
          (mulLeftCLM (E.dualOp (UB.actObs g (rankOne ℂ x y)))
            (traceClassRankOne v u)) := by
      rw [← htr, ContinuousLinearMap.comp_apply, UB.trace_mulLeft_actTraceClass,
        E.trace_mulLeft_apply]
    rw [hLHS, hRHS, hK]

end TraceClassChannel

end TraceClassChannels

/-! ### 3. Bosonic Weyl Representations and Hilbert-Space Gaussian Theory -/

section BosonicWeyl

/-- Canonical commutation relations in Weyl displacement form on a complete complex Hilbert space
`H` over finite mode index set `μ`, equipped with normalized vacuum vector `vacuum` and
antiunitary time-reversal involution `timeRevOp`. -/
structure BosonicWeylRep (μ : Type*) [Fintype μ] [DecidableEq μ]
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Unitary displacement operator $D(\boldsymbol{\xi}) = \exp(i\hat{\mathbf{r}}^{\mathrm{T}}
  \Omega_\mu \boldsymbol{\xi})$. -/
  disp : (μ × Fin 2 → ℝ) → (H →L[ℂ] H)
  /-- Unitarity $D(\boldsymbol{\xi}) \in \mathrm{U}(H)$. -/
  disp_mem_unitary : ∀ ξ : μ × Fin 2 → ℝ, disp ξ ∈ unitary (H →L[ℂ] H)
  /-- Weyl CCR multiplier relation $D(\boldsymbol{\xi}_1) D(\boldsymbol{\xi}_2) =
  \exp(-\frac{i}{2}\boldsymbol{\xi}_1^{\mathrm{T}}\Omega_\mu \boldsymbol{\xi}_2)
  D(\boldsymbol{\xi}_1 + \boldsymbol{\xi}_2)$. -/
  disp_mul : ∀ ξ₁ ξ₂ : μ × Fin 2 → ℝ,
    disp ξ₁ * disp ξ₂ =
      Complex.exp (-((ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂ : ℝ) : ℂ) * Complex.I / 2) • disp (ξ₁ + ξ₂)
  /-- Normalized Fock vacuum vector $|0\rangle \in H$. -/
  vacuum : H
  /-- Normalization $\||0\rangle\| = 1$. -/
  norm_vacuum : ‖vacuum‖ = 1
  /-- Vacuum characteristic function $\langle 0 | D(-\Omega_\mu \mathbf{z}) | 0 \rangle =
  \exp(-\frac{1}{4}\mathbf{z}^{\mathrm{T}}\mathbf{z})$. -/
  vacuum_charFun : ∀ z : μ × Fin 2 → ℝ,
    ⟪vacuum, disp (-sympForm μ *ᵥ z) vacuum⟫_ℂ = gaussianCharFun 1 0 z
  /-- Antiunitary time-reversal (complex-conjugation) involution $\mathcal{C} : H \to H$. -/
  timeRevOp : H ≃ₗᵢ⋆[ℂ] H
  /-- Involutivity $\mathcal{C}^2 = \mathrm{id}_H$. -/
  timeRevOp_involutive : ∀ ψ : H, timeRevOp (timeRevOp ψ) = ψ
  /-- Vacuum invariance $\mathcal{C}|0\rangle = |0\rangle$. -/
  timeRevOp_vacuum : timeRevOp vacuum = vacuum
  /-- Phase-space time-reversal covariance $\mathcal{C} D(\boldsymbol{\xi}) \mathcal{C}^{-1} =
  D(\Sigma_\mu \boldsymbol{\xi})$. -/
  timeRevOp_disp : ∀ (ξ : μ × Fin 2 → ℝ) (ψ : H),
    timeRevOp (disp ξ (timeRevOp ψ)) = disp (timeRev μ *ᵥ ξ) ψ

namespace BosonicWeylRep

variable {μ : Type*} [Fintype μ] [DecidableEq μ]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Characteristic-function Weyl operator $W(\mathbf{z}) = D(-\Omega_\mu \mathbf{z}) =
\exp(i\hat{\mathbf{r}}^{\mathrm{T}}\mathbf{z})$. -/
@[expose] def weylOp (W : BosonicWeylRep μ H) (z : μ × Fin 2 → ℝ) : H →L[ℂ] H :=
  W.disp (-sympForm μ *ᵥ z)

theorem weylOp_def (W : BosonicWeylRep μ H) (z : μ × Fin 2 → ℝ) :
    W.weylOp z = W.disp (-sympForm μ *ᵥ z) := rfl

theorem weylOp_mem_unitary (W : BosonicWeylRep μ H) (z : μ × Fin 2 → ℝ) :
    W.weylOp z ∈ unitary (H →L[ℂ] H) := W.disp_mem_unitary _

/-- Zero displacement is the identity operator: $D(\mathbf{0}) = I_H$. -/
@[simp]
theorem disp_zero (W : BosonicWeylRep μ H) : W.disp 0 = 1 := by
  have hunit := (Unitary.mem_iff.1 (W.disp_mem_unitary 0)).2
  have hsq : W.disp 0 * W.disp 0 = W.disp 0 := by simpa using W.disp_mul 0 0
  calc W.disp 0 = W.disp 0 * (W.disp 0 * star (W.disp 0)) := by rw [hunit, mul_one]
    _ = (W.disp 0 * W.disp 0) * star (W.disp 0) := (mul_assoc _ _ _).symm
    _ = 1 := by rw [hsq, hunit]

@[simp]
theorem weylOp_zero (W : BosonicWeylRep μ H) : W.weylOp 0 = 1 := by simp [weylOp_def]

/-- Inverse/adjoint displacement law: $D(-\boldsymbol{\xi}) = D(\boldsymbol{\xi})^\dagger$. -/
theorem disp_neg (W : BosonicWeylRep μ H) (ξ : μ × Fin 2 → ℝ) :
    W.disp (-ξ) = ContinuousLinearMap.adjoint (W.disp ξ) := by
  have hunit : W.disp ξ * ContinuousLinearMap.adjoint (W.disp ξ) = 1 :=
    (Unitary.mem_iff.1 (W.disp_mem_unitary ξ)).2
  have hskew : (-ξ) ⬝ᵥ sympForm μ *ᵥ ξ = 0 := by
    rw [neg_dotProduct, dotProduct_mulVec_skew_self (sympForm_transpose μ), neg_zero]
  have hmul : W.disp (-ξ) * W.disp ξ = 1 := by rw [W.disp_mul, hskew]; simp
  calc W.disp (-ξ) = W.disp (-ξ) * (W.disp ξ * ContinuousLinearMap.adjoint (W.disp ξ)) := by
          rw [hunit, mul_one]
    _ = (W.disp (-ξ) * W.disp ξ) * ContinuousLinearMap.adjoint (W.disp ξ) := (mul_assoc _ _ _).symm
    _ = ContinuousLinearMap.adjoint (W.disp ξ) := by rw [hmul, one_mul]

private lemma mulVec_dotProduct_phase {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Displacement conjugation of Weyl operators:
$D(\boldsymbol{\xi})^\dagger W(\mathbf{z}) D(\boldsymbol{\xi}) =
\exp(i\boldsymbol{\xi}^{\mathrm{T}}\mathbf{z})\, W(\mathbf{z})$. -/
theorem adjoint_disp_mul_weylOp_mul_disp (W : BosonicWeylRep μ H)
    (ξ z : μ × Fin 2 → ℝ) :
    ContinuousLinearMap.adjoint (W.disp ξ) * W.weylOp z * W.disp ξ =
      Complex.exp (((ξ ⬝ᵥ z : ℝ) : ℂ) * Complex.I) • W.weylOp z := by
  rw [← W.disp_neg, weylOp_def, W.disp_mul, smul_mul_assoc, W.disp_mul, smul_smul,
    ← Complex.exp_add]
  have hvec : -ξ + -sympForm μ *ᵥ z + ξ = -sympForm μ *ᵥ z := by abel
  rw [hvec]; congr 2
  have h1 : (-ξ) ⬝ᵥ sympForm μ *ᵥ (-sympForm μ *ᵥ z) = -(ξ ⬝ᵥ z) := by
    have hmul : sympForm μ *ᵥ (-sympForm μ *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_neg, sympForm_mul_self, neg_neg, Matrix.one_mulVec]
    rw [hmul, neg_dotProduct]
  have h2 : (-ξ + -sympForm μ *ᵥ z) ⬝ᵥ sympForm μ *ᵥ ξ = -(ξ ⬝ᵥ z) := by
    rw [add_dotProduct, neg_dotProduct, dotProduct_mulVec_skew_self (sympForm_transpose μ),
      neg_zero, zero_add, mulVec_dotProduct_phase (-sympForm μ) z (sympForm μ *ᵥ ξ),
      Matrix.transpose_neg, sympForm_transpose, neg_neg, Matrix.mulVec_mulVec, sympForm_mul_self,
      Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_comm z ξ]
  rw [h1, h2]; push_cast; ring

/-- Injectivity of the Weyl displacement map $\boldsymbol{\xi} \mapsto D(\boldsymbol{\xi})$. -/
theorem disp_injective (W : BosonicWeylRep μ H) : Function.Injective W.disp := by
  intro ξ₁ ξ₂ h; set δ : μ × Fin 2 → ℝ := ξ₁ - ξ₂
  have hmul : W.disp ξ₁ * W.disp (-ξ₂) = 1 := by
    rw [h, W.disp_neg]; exact (Unitary.mem_iff.1 (W.disp_mem_unitary ξ₂)).2
  set θ : ℝ := -(ξ₁ ⬝ᵥ sympForm μ *ᵥ (-ξ₂)) / 2
  have hexp : W.disp ξ₁ * W.disp (-ξ₂) = Complex.exp ((θ : ℂ) * Complex.I) • W.disp δ := by
    rw [W.disp_mul]
    have hθ : -((ξ₁ ⬝ᵥ sympForm μ *ᵥ (-ξ₂) : ℝ) : ℂ) * Complex.I / 2 = (θ : ℂ) * Complex.I := by
      simp [θ]; ring
    rw [hθ, ← sub_eq_add_neg]
  rw [hmul] at hexp
  have hd : W.disp δ = Complex.exp (-(θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H) := by
    simpa [smul_smul, ← Complex.exp_add] using
      congrArg (Complex.exp (-(θ : ℂ) * Complex.I) • ·) hexp.symm
  let z : μ × Fin 2 → ℝ := sympForm μ *ᵥ δ
  have hz_eq : -sympForm μ *ᵥ z = δ := by simp [z, Matrix.mulVec_mulVec, sympForm_mul_self]
  have hv1 := W.vacuum_charFun z; rw [hz_eq, hd] at hv1
  have hinner_lhs :
      ‖⟪W.vacuum, (Complex.exp (-(θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) W.vacuum⟫_ℂ‖ = 1 := by
    have h1 : ⟪W.vacuum, (Complex.exp (-(θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) W.vacuum⟫_ℂ =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      simp [inner_self_eq_norm_sq_to_K, W.norm_vacuum]
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  have hinner_rhs : ‖gaussianCharFun 1 0 z‖ = Real.exp (-(1 / 4 : ℝ) * (z ⬝ᵥ z)) := by
    rw [gaussianCharFun_def, Complex.norm_exp]; simp [Complex.mul_re]
  have hexp_eq : Real.exp (-(1 / 4 : ℝ) * (z ⬝ᵥ z)) = 1 := by
    rw [← hinner_rhs, ← hv1, hinner_lhs]
  have hzz : z ⬝ᵥ z = 0 := by
    have h0 := Real.exp_injective (hexp_eq.trans Real.exp_zero.symm); linarith
  have hz0 : z = 0 := by
    ext p
    have hle : z p * z p ≤ z ⬝ᵥ z :=
      Finset.single_le_sum (fun q _ ↦ mul_self_nonneg (z q)) (Finset.mem_univ p)
    exact mul_self_eq_zero.mp (le_antisymm (hzz ▸ hle) (mul_self_nonneg (z p)))
  have hδ0 : δ = 0 := by rw [← hz_eq, hz0, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hδ0

/-- Coherent-state vector $|\boldsymbol{\xi}\rangle = D(\boldsymbol{\xi})|0\rangle$. -/
@[expose] def coherentVec (W : BosonicWeylRep μ H) (ξ : μ × Fin 2 → ℝ) : H := W.disp ξ W.vacuum

theorem norm_coherentVec (W : BosonicWeylRep μ H) (ξ : μ × Fin 2 → ℝ) :
    ‖W.coherentVec ξ‖ = 1 := by
  have hunit : ContinuousLinearMap.adjoint (W.disp ξ) * W.disp ξ = 1 :=
    (Unitary.mem_iff.1 (W.disp_mem_unitary ξ)).1
  have hsq : ‖W.coherentVec ξ‖ ^ 2 = 1 := by
    have h1 : ⟪W.coherentVec ξ, W.coherentVec ξ⟫_ℂ = 1 := by
      calc ⟪W.disp ξ W.vacuum, W.disp ξ W.vacuum⟫_ℂ
          = ⟪W.vacuum, (ContinuousLinearMap.adjoint (W.disp ξ) * W.disp ξ) W.vacuum⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right]; rfl
        _ = 1 := by rw [hunit]; simp [inner_self_eq_norm_sq_to_K, W.norm_vacuum]
    have h2 : ((‖W.coherentVec ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      simpa [inner_self_eq_norm_sq_to_K] using h1
    exact_mod_cast h2
  nlinarith [norm_nonneg (W.coherentVec ξ)]

/-- Coherent density state $|\boldsymbol{\xi}\rangle\langle\boldsymbol{\xi}| \in
\mathrm{TraceClassEnd}(H)$. -/
@[expose] def coherentState (W : BosonicWeylRep μ H) (ξ : μ × Fin 2 → ℝ) : TraceClassEnd H :=
  traceClassRankOne (W.coherentVec ξ) (W.coherentVec ξ)

/-- Vacuum density state $|0\rangle\langle 0| \in \mathrm{TraceClassEnd}(H)$. -/
@[expose] def vacuumState (W : BosonicWeylRep μ H) : TraceClassEnd H := W.coherentState 0

/-- Characteristic function $\chi_\rho(\mathbf{z}) = \mathrm{tr}(W(\mathbf{z})\rho)$ of a
trace-class operator $\rho$ on $H$. -/
@[expose] def stateCharFun (W : BosonicWeylRep μ H) (ρ : TraceClassEnd H) (z : μ × Fin 2 → ℝ) : ℂ :=
  TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (W.weylOp z) ρ)

/-- A trace-class operator $\rho$ on $H$ is a **Gaussian density state** with phase-space
parameters `ρ_ps : GaussianState μ` if $\rho$ is a density state whose Hilbert-space characteristic
function agrees everywhere with `ρ_ps.charFun`. -/
def IsGaussianState (W : BosonicWeylRep μ H) (ρ : TraceClassEnd H)
    (ρ_ps : GaussianState μ) : Prop :=
  IsDensityState ρ ∧ ∀ z : μ × Fin 2 → ℝ, W.stateCharFun ρ z = ρ_ps.charFun z

/-- Phase-space parameters of any Hilbert-space Gaussian state are uniquely determined. -/
theorem IsGaussianState.unique {W : BosonicWeylRep μ H} {ρ : TraceClassEnd H}
    {ρ₁ ρ₂ : GaussianState μ} (h₁ : W.IsGaussianState ρ ρ₁) (h₂ : W.IsGaussianState ρ ρ₂) :
    ρ₁ = ρ₂ := GaussianState.ext_charFun.mp fun z ↦ (h₁.2 z).symm.trans (h₂.2 z)

/-- Every coherent state $|\boldsymbol{\xi}\rangle\langle\boldsymbol{\xi}|$ is a Gaussian density
state with covariance $I$ and mean $+\boldsymbol{\xi}$ (`GaussianState.displacedVacuum μ ξ`). -/
theorem isGaussianState_coherentState (W : BosonicWeylRep μ H) (ξ : μ × Fin 2 → ℝ) :
    W.IsGaussianState (W.coherentState ξ) (GaussianState.displacedVacuum μ ξ) := by
  refine ⟨isDensityState_traceClassRankOne (W.norm_coherentVec ξ), fun z ↦ ?_⟩
  rw [stateCharFun, coherentState]
  have hrk : mulLeftCLM (W.weylOp z)
      (traceClassRankOne (W.coherentVec ξ) (W.coherentVec ξ)) =
      traceClassRankOne (W.weylOp z (W.coherentVec ξ)) (W.coherentVec ξ) := by
    ext x; simp [rankOne_apply]
  rw [hrk, traceClassTraceCLM_traceClassRankOne]
  have hadj : ⟪W.disp ξ W.vacuum, W.weylOp z (W.disp ξ W.vacuum)⟫_ℂ =
      ⟪W.vacuum, (ContinuousLinearMap.adjoint (W.disp ξ) * W.weylOp z * W.disp ξ) W.vacuum⟫_ℂ := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [coherentVec, hadj, W.adjoint_disp_mul_weylOp_mul_disp, smul_apply,
    inner_smul_right, weylOp_def, W.vacuum_charFun, GaussianState.charFun_def,
    GaussianState.displacedVacuum_cov, GaussianState.displacedVacuum_mean,
    gaussianCharFun_def, gaussianCharFun_def, ← Complex.exp_add]
  congr 1
  simp [add_comm]

theorem isGaussianState_vacuumState (W : BosonicWeylRep μ H) :
    W.IsGaussianState W.vacuumState (GaussianState.vacuum μ) := by
  simpa [vacuumState, coherentState, coherentVec, GaussianState.vacuum_def] using
    W.isGaussianState_coherentState 0

/-- A unitary operator $V_{\mathrm{op}} \in \mathrm{U}(H)$ is a **homogeneous symplectic Gaussian
unitary** with phase-space matrix $V$ if
$V_{\mathrm{op}} D(\boldsymbol{\xi}) V_{\mathrm{op}}^\dagger = D(V\boldsymbol{\xi})$ for all
$\boldsymbol{\xi}$. -/
def IsSymplecticGaussianUnitary (W : BosonicWeylRep μ H) (V_op : H →L[ℂ] H)
    (V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) : Prop :=
  V_op ∈ unitary (H →L[ℂ] H) ∧
    ∀ ξ : μ × Fin 2 → ℝ, V_op * W.disp ξ * ContinuousLinearMap.adjoint V_op = W.disp (V *ᵥ ξ)

/-- Phase-space matrix uniqueness for a homogeneous symplectic Gaussian unitary. -/
theorem IsSymplecticGaussianUnitary.unique {W : BosonicWeylRep μ H} {V_op : H →L[ℂ] H}
    {V₁ V₂ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (h₁ : W.IsSymplecticGaussianUnitary V_op V₁) (h₂ : W.IsSymplecticGaussianUnitary V_op V₂) :
    V₁ = V₂ := by
  ext p q
  have hξ := W.disp_injective ((h₁.2 (Pi.single q 1)).symm.trans (h₂.2 (Pi.single q 1)))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hξ p

/-- Every homogeneous symplectic Gaussian unitary necessarily induces a symplectic phase-space
matrix $V \in \mathrm{Sp}(\mu, \mathbb{R})$. -/
theorem IsSymplecticGaussianUnitary.isSymplecticMat {W : BosonicWeylRep μ H}
    {V_op : H →L[ℂ] H} {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hV : W.IsSymplecticGaussianUnitary V_op V) :
    IsSymplecticMat μ V := by
  rw [isSymplecticMat_iff_transpose]
  have hunit_left : ContinuousLinearMap.adjoint V_op * V_op = 1 :=
    (Unitary.mem_iff.1 hV.1).1
  have hexp_eq : ∀ ξ₁ ξ₂ : μ × Fin 2 → ℝ,
      Complex.exp (-(((V *ᵥ ξ₁) ⬝ᵥ sympForm μ *ᵥ (V *ᵥ ξ₂) : ℝ) : ℂ) * Complex.I / 2) =
        Complex.exp (-((ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂ : ℝ) : ℂ) * Complex.I / 2) := by
    intro ξ₁ ξ₂
    have hprod : W.disp (V *ᵥ ξ₁) * W.disp (V *ᵥ ξ₂) =
        V_op * (W.disp ξ₁ * W.disp ξ₂) * ContinuousLinearMap.adjoint V_op := by
      rw [← hV.2 ξ₁, ← hV.2 ξ₂]
      calc (V_op * W.disp ξ₁ * ContinuousLinearMap.adjoint V_op) *
            (V_op * W.disp ξ₂ * ContinuousLinearMap.adjoint V_op)
          = V_op * W.disp ξ₁ * (ContinuousLinearMap.adjoint V_op * V_op) *
              W.disp ξ₂ * ContinuousLinearMap.adjoint V_op := by simp only [mul_assoc]
        _ = V_op * (W.disp ξ₁ * W.disp ξ₂) * ContinuousLinearMap.adjoint V_op := by
              rw [hunit_left, mul_one]; simp only [mul_assoc]
    rw [W.disp_mul, W.disp_mul, mul_smul_comm, smul_mul_assoc, ← Matrix.mulVec_add,
      hV.2 (ξ₁ + ξ₂)] at hprod
    have hne : W.disp (V *ᵥ (ξ₁ + ξ₂)) W.vacuum ≠ 0 := by
      intro h0
      have hn := W.norm_coherentVec (V *ᵥ (ξ₁ + ξ₂))
      rw [coherentVec, h0, norm_zero] at hn
      norm_num at hn
    have hv := congrArg (· W.vacuum) hprod
    simp only [smul_apply] at hv
    exact smul_left_injective ℂ hne hv
  have hbilin : ∀ ξ₁ ξ₂ : μ × Fin 2 → ℝ,
      (V *ᵥ ξ₁) ⬝ᵥ sympForm μ *ᵥ (V *ᵥ ξ₂) = ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂ := by
    intro ξ₁ ξ₂
    by_contra hne
    set δ : ℝ := (V *ᵥ ξ₁) ⬝ᵥ sympForm μ *ᵥ (V *ᵥ ξ₂) - ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    set t : ℝ := 1 / (|δ| + 1)
    have ht_pos : 0 < t := by positivity
    have ht := hexp_eq (t • ξ₁) ξ₂
    have hlin1 : (V *ᵥ (t • ξ₁)) ⬝ᵥ sympForm μ *ᵥ (V *ᵥ ξ₂) =
        t * ((V *ᵥ ξ₁) ⬝ᵥ sympForm μ *ᵥ (V *ᵥ ξ₂)) := by
      rw [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    have hlin2 : (t • ξ₁) ⬝ᵥ sympForm μ *ᵥ ξ₂ = t * (ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂) := by
      rw [smul_dotProduct, smul_eq_mul]
    rw [hlin1, hlin2] at ht
    have hquot : Complex.exp (((-(t * δ / 2) : ℝ) : ℂ) * Complex.I) = 1 := by
      have hsub := congrArg (· / Complex.exp (-((t * (ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂) : ℝ) : ℂ) *
        Complex.I / 2)) ht
      rw [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub] at hsub
      convert hsub using 2
      simp only [δ]; push_cast; ring
    rw [Complex.exp_ofReal_mul_I] at hquot
    have him := congrArg Complex.im hquot
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.one_im, mul_one, mul_zero, add_zero, zero_add, Real.sin_neg, Complex.ofReal_neg,
      Complex.neg_re, Complex.ofReal_re, neg_eq_zero] at him
    have habs_lt : |t * δ / 2| < Real.pi := by
      have h1 : |t * δ| < 1 := by
        rw [abs_mul, abs_of_pos ht_pos, one_div_mul_eq_div, div_lt_one (by positivity)]
        linarith
      have h2 : |t * δ / 2| < 1 := by rw [abs_div, Nat.abs_ofNat]; linarith
      linarith [Real.two_le_pi]
    have habs_pos : 0 < |t * δ / 2| :=
      abs_pos.mpr (div_ne_zero (mul_ne_zero (ne_of_gt ht_pos) hδ) two_ne_zero)
    have hsin_abs : Real.sin |t * δ / 2| = 0 := by
      rcases abs_choice (t * δ / 2) with ha | ha
      · rw [ha, him]
      · rw [ha, Real.sin_neg, him, neg_zero]
    exact absurd hsin_abs (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi habs_pos habs_lt))
  ext p q
  have h1 := hbilin (Pi.single p 1) (Pi.single q 1)
  rw [mulVec_dotProduct_phase V, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact h1

/-- Any projective unitary symmetry representation whose operators are homogeneous symplectic
Gaussian unitaries induces a strict phase-space group homomorphism
$S : G \to \mathrm{Sp}(\mu, \mathbb{R})$ independent of the projective cocycle. -/
def symplecticPhaseRepOfProjective {G : Type*} [Group G]
    (W : BosonicWeylRep μ H) (U : ProjectiveUnitaryRep G H)
    (hG : ∀ g : G, ∃ V, W.IsSymplecticGaussianUnitary (U.op g) V) :
    SymplecticPhaseRep G μ where
  toFun g := Classical.choose (hG g)
  map_one' := by
    have h1 := Classical.choose_spec (hG 1)
    have hId : W.IsSymplecticGaussianUnitary (U.op 1) 1 := by
      refine ⟨U.op_mem_unitary 1, fun ξ ↦ ?_⟩
      rw [U.op_one_eq_smul_one, map_smulₛₗ, adjoint_one_eq, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, smul_smul, conj_mul_of_norm_eq_one (U.norm_cocycle 1 1), one_smul,
        Matrix.one_mulVec]
    exact h1.unique hId
  map_mul' g₂ g₁ := by
    have h12 := Classical.choose_spec (hG (g₂ * g₁))
    have h2 := Classical.choose_spec (hG g₂)
    have h1 := Classical.choose_spec (hG g₁)
    refine h12.unique ⟨U.op_mem_unitary (g₂ * g₁), fun ξ ↦ ?_⟩
    have hmul := U.op_mul g₂ g₁
    have hadj : ContinuousLinearMap.adjoint (U.op g₁) * ContinuousLinearMap.adjoint (U.op g₂) =
        conj (U.cocycle g₁ g₂) • ContinuousLinearMap.adjoint (U.op (g₂ * g₁)) := by
      rw [← adjoint_mul_eq, hmul, map_smulₛₗ]
    calc U.op (g₂ * g₁) * W.disp ξ * ContinuousLinearMap.adjoint (U.op (g₂ * g₁))
        = (conj (U.cocycle g₁ g₂) * U.cocycle g₁ g₂) •
            (U.op (g₂ * g₁) * W.disp ξ * ContinuousLinearMap.adjoint (U.op (g₂ * g₁))) := by
            rw [conj_mul_of_norm_eq_one (U.norm_cocycle g₁ g₂), one_smul]
      _ = (U.cocycle g₁ g₂ • U.op (g₂ * g₁)) * W.disp ξ *
            (conj (U.cocycle g₁ g₂) • ContinuousLinearMap.adjoint (U.op (g₂ * g₁))) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
      _ = U.op g₂ * (U.op g₁ * W.disp ξ * ContinuousLinearMap.adjoint (U.op g₁)) *
            ContinuousLinearMap.adjoint (U.op g₂) := by
            rw [← hmul, ← hadj]; simp only [mul_assoc]
      _ = W.disp ((Classical.choose (hG g₂) * Classical.choose (hG g₁)) *ᵥ ξ) := by
            rw [h1.2 ξ, h2.2, Matrix.mulVec_mulVec]
  isSymplectic g := (Classical.choose_spec (hG g)).isSymplecticMat

theorem symplecticPhaseRepOfProjective_unique {G : Type*} [Group G]
    (W : BosonicWeylRep μ H) (U : ProjectiveUnitaryRep G H)
    (hG : ∀ g : G, ∃ V, W.IsSymplecticGaussianUnitary (U.op g) V) (g : G)
    (V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    W.IsSymplecticGaussianUnitary (U.op g) V ↔
      V = W.symplecticPhaseRepOfProjective U hG g :=
  ⟨fun hV ↦ hV.unique (Classical.choose_spec (hG g)),
    fun h ↦ h ▸ Classical.choose_spec (hG g)⟩

/-- General (possibly displaced) Gaussian unitary $U_{\mathrm{op}} = D(\boldsymbol{\xi})
V_{\mathrm{op}}$ with symplectic matrix $V$ and displacement $\boldsymbol{\xi}$. -/
def IsGaussianUnitary (W : BosonicWeylRep μ H) (U_op : H →L[ℂ] H)
    (V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (ξ : μ × Fin 2 → ℝ) : Prop :=
  ∃ V_op : H →L[ℂ] H, W.IsSymplecticGaussianUnitary V_op V ∧ U_op = W.disp ξ * V_op

end BosonicWeylRep

section BosonicChannels

variable {μ ν κ : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  [Fintype κ] [DecidableEq κ] {HA : Type u} {HB : Type v} {HC : Type w}
  [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
  [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
  [NormedAddCommGroup HC] [InnerProductSpace ℂ HC] [CompleteSpace HC]

/-- A `TraceClassChannel HA HB` is a **bosonic Gaussian channel** with phase-space parameters
`φ : HetGaussianChannel μ ν` relative to Weyl representations `WA, WB` if its Heisenberg dual acts
by $\mathcal{E}^\dagger(W_B(\mathbf{z})) = \chi_{(Y, \boldsymbol{\xi})}(\mathbf{z})
W_A(X^{\mathrm{T}}\mathbf{z})$. -/
def IsBosonicGaussianChannel (WA : BosonicWeylRep μ HA) (WB : BosonicWeylRep ν HB)
    (E : TraceClassChannel HA HB) (φ : HetGaussianChannel μ ν) : Prop :=
  ∀ z : ν × Fin 2 → ℝ,
    E.dualOp (WB.weylOp z) = gaussianCharFun φ.noise φ.disp z • WA.weylOp (φ.linᵀ *ᵥ z)

/-- Every Hilbert-space bosonic Gaussian channel maps Gaussian density states with parameters
`ρ_ps` to Gaussian density states with parameters `φ.apply ρ_ps`. -/
theorem IsBosonicGaussianChannel.map_isGaussianState
    {WA : BosonicWeylRep μ HA} {WB : BosonicWeylRep ν HB}
    {E : TraceClassChannel HA HB} {φ : HetGaussianChannel μ ν}
    (hE : IsBosonicGaussianChannel WA WB E φ)
    {ρ : TraceClassEnd HA} {ρ_ps : GaussianState μ}
    (hρ : WA.IsGaussianState ρ ρ_ps) :
    WB.IsGaussianState (E ρ) (φ.apply ρ_ps) := by
  refine ⟨E.map_isDensityState hρ.1, fun z ↦ ?_⟩
  rw [BosonicWeylRep.stateCharFun, E.trace_mulLeft_apply, hE z]
  have hsmul : mulLeftCLM (gaussianCharFun φ.noise φ.disp z • WA.weylOp (φ.linᵀ *ᵥ z)) ρ =
      gaussianCharFun φ.noise φ.disp z • mulLeftCLM (WA.weylOp (φ.linᵀ *ᵥ z)) ρ := by
    ext x; simp
  rw [hsmul, map_smul, smul_eq_mul, ← BosonicWeylRep.stateCharFun, hρ.2 (φ.linᵀ *ᵥ z),
    φ.charFun_apply, mul_comm]

/-- Phase-space triple `φ` of a Hilbert-space bosonic Gaussian channel is uniquely determined. -/
theorem IsBosonicGaussianChannel.unique
    {WA : BosonicWeylRep μ HA} {WB : BosonicWeylRep ν HB}
    {E : TraceClassChannel HA HB} {φ₁ φ₂ : HetGaussianChannel μ ν}
    (h₁ : IsBosonicGaussianChannel WA WB E φ₁) (h₂ : IsBosonicGaussianChannel WA WB E φ₂) :
    φ₁ = φ₂ := by
  have hcoh : ∀ ξ : μ × Fin 2 → ℝ,
      φ₁.apply (GaussianState.displacedVacuum μ ξ) =
        φ₂.apply (GaussianState.displacedVacuum μ ξ) := fun ξ ↦
    (h₁.map_isGaussianState (WA.isGaussianState_coherentState ξ)).unique
      (h₂.map_isGaussianState (WA.isGaussianState_coherentState ξ))
  have hvac := hcoh 0
  rw [← GaussianState.vacuum_def] at hvac
  have hdisp : φ₁.disp = φ₂.disp := by
    simpa [HetGaussianChannel.apply_mean] using congrArg GaussianState.mean hvac
  have hlin : φ₁.lin = φ₂.lin := by
    ext p q
    have hm := congrArg (fun σ ↦ σ.mean p) (hcoh (Pi.single q 1))
    simpa [HetGaussianChannel.apply_mean, hdisp, Matrix.mulVec, dotProduct, Pi.single_apply]
      using hm
  have hnoise : φ₁.noise = φ₂.noise := by
    have hc := congrArg GaussianState.cov hvac
    simp only [HetGaussianChannel.apply_cov, GaussianState.vacuum_cov, hlin, Matrix.mul_one] at hc
    exact add_left_cancel hc
  exact HetGaussianChannel.ext hlin hnoise hdisp

/-- Bosonic Gaussian channels are closed under composition. -/
theorem IsBosonicGaussianChannel.comp
    {WA : BosonicWeylRep μ HA} {WB : BosonicWeylRep ν HB} {WC : BosonicWeylRep κ HC}
    {F : TraceClassChannel HB HC} {ψ : HetGaussianChannel ν κ}
    {E : TraceClassChannel HA HB} {φ : HetGaussianChannel μ ν}
    (hF : IsBosonicGaussianChannel WB WC F ψ) (hE : IsBosonicGaussianChannel WA WB E φ) :
    IsBosonicGaussianChannel WA WC (F.comp E) (ψ.comp φ) := by
  intro z
  rw [TraceClassChannel.comp_dualOp, hF z, E.dualOp_smul, hE (ψ.linᵀ *ᵥ z), smul_smul]
  have hlinT : φ.linᵀ *ᵥ (ψ.linᵀ *ᵥ z) = (ψ.comp φ).linᵀ *ᵥ z := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]; rfl
  have hchar : gaussianCharFun ψ.noise ψ.disp z *
      gaussianCharFun φ.noise φ.disp (ψ.linᵀ *ᵥ z) =
      gaussianCharFun (ψ.comp φ).noise (ψ.comp φ).disp z := by
    have h1 := (ψ.comp φ).charFun_apply (GaussianState.vacuum μ) z
    rw [HetGaussianChannel.comp_apply, ψ.charFun_apply, φ.charFun_apply, mul_assoc, hlinT] at h1
    have hvac_ne : (GaussianState.vacuum μ).charFun ((ψ.comp φ).linᵀ *ᵥ z) ≠ 0 := by
      rw [GaussianState.charFun_def, gaussianCharFun_def]; exact Complex.exp_ne_zero _
    exact (mul_comm _ _).trans (mul_left_cancel₀ hvac_ne h1)
  rw [hchar, hlinT]

end BosonicChannels

end BosonicWeyl

/-! ### 4. Constructive Schrödinger Realization on $L^2(\mathbb{R}^\mu)$ -/

section SchrodingerRealization

/-- Position-space Hilbert space $L^2(\mathbb{R}^\mu, \mathrm{d}x)$ of a finite mode set `μ`. -/
abbrev SchrodingerSpace (μ : Type*) [Fintype μ] :=
  Lp ℂ 2 (volume : Measure (μ → ℝ))

/-- Right-translation unitary equivalence $(T_a \psi)(x) = \psi(x - a)$ on `SchrodingerSpace μ`. -/
def schrodingerTranslateLIE {μ : Type*} [Fintype μ] (a : μ → ℝ) :
    SchrodingerSpace μ ≃ₗᵢ[ℂ] SchrodingerSpace μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume a)
    (measurePreserving_sub_right volume (-a)) (.of_eq (funext fun x ↦ by simp))

theorem coeFn_schrodingerTranslateLIE {μ : Type*} [Fintype μ] (a : μ → ℝ)
    (ψ : SchrodingerSpace μ) :
    (⇑(schrodingerTranslateLIE a ψ) : (μ → ℝ) → ℂ) =ᵐ[volume] fun x ↦ ψ (x - a) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume a)
    (measurePreserving_sub_right volume (-a)) (.of_eq (funext fun x ↦ by simp)) ψ

/-- Bounded $L^\infty(\mathbb{R}^\mu)$ function $\exp(i\theta(x))$ for continuous real phase
$\theta$. -/
def phaseTopLp {μ : Type*} [Fintype μ] {θ : (μ → ℝ) → ℝ} (hθ : Continuous θ) :
    Lp ℂ ∞ (volume : Measure (μ → ℝ)) :=
  (memLp_top_of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
    rw [Complex.norm_exp_ofReal_mul_I])).toLp (fun x ↦ Complex.exp ((θ x : ℂ) * Complex.I))

theorem coeFn_phaseTopLp {μ : Type*} [Fintype μ] {θ : (μ → ℝ) → ℝ} (hθ : Continuous θ) :
    (⇑(phaseTopLp hθ) : (μ → ℝ) → ℂ) =ᵐ[volume] fun x ↦ Complex.exp ((θ x : ℂ) * Complex.I) :=
  MemLp.coeFn_toLp _

lemma norm_schrodingerPhase {μ : Type*} [Fintype μ] {θ : (μ → ℝ) → ℝ}
    (hθ : Continuous θ) (ψ : SchrodingerSpace μ) :
    ‖(ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 (phaseTopLp hθ) ψ‖ = ‖ψ‖ := by
  set g := (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 (phaseTopLp hθ) ψ
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]; congr 2
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  have hg := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (phaseTopLp hθ) ψ
  filter_upwards [hg, coeFn_phaseTopLp hθ] with x hx hp
  have hgx : g x = Complex.exp ((θ x : ℂ) * Complex.I) * ψ x := by simpa [g, hp] using hx
  rw [hgx, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Pointwise multiplication by $\exp(i\theta(x))$ as a linear isometric equivalence on
`SchrodingerSpace μ`. -/
def schrodingerPhaseLIE {μ : Type*} [Fintype μ] {θ : (μ → ℝ) → ℝ} (hθ : Continuous θ) :
    SchrodingerSpace μ ≃ₗᵢ[ℂ] SchrodingerSpace μ where
  toFun ψ := (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 (phaseTopLp hθ) ψ
  invFun ψ := (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 (phaseTopLp hθ.neg) ψ
  map_add' ψ₁ ψ₂ := map_add _ ψ₁ ψ₂
  map_smul' c ψ := map_smul _ c ψ
  left_inv ψ := by
    apply Lp.ext
    have h1 := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (phaseTopLp hθ.neg)
      ((ContinuousLinearMap.lsmul ℂ ℂ).holder 2 (phaseTopLp hθ) ψ)
    have h2 := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (phaseTopLp hθ) ψ
    filter_upwards [h1, h2, coeFn_phaseTopLp hθ.neg, coeFn_phaseTopLp hθ] with x hx1 hx2 hp1 hp2
    simp only [ContinuousLinearMap.holderL_apply_apply]
    rw [hx1, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hx2, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, hp1, hp2, Pi.neg_apply, Complex.ofReal_neg, neg_mul, ← mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv ψ := by
    apply Lp.ext
    have h1 := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (phaseTopLp hθ)
      ((ContinuousLinearMap.lsmul ℂ ℂ).holder 2 (phaseTopLp hθ.neg) ψ)
    have h2 := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (phaseTopLp hθ.neg) ψ
    filter_upwards [h1, h2, coeFn_phaseTopLp hθ, coeFn_phaseTopLp hθ.neg] with x hx1 hx2 hp1 hp2
    simp only [ContinuousLinearMap.holderL_apply_apply]
    rw [hx1, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hx2, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, hp1, hp2, Pi.neg_apply, Complex.ofReal_neg, neg_mul, ← mul_assoc,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  norm_map' := norm_schrodingerPhase hθ

theorem coeFn_schrodingerPhaseLIE {μ : Type*} [Fintype μ] {θ : (μ → ℝ) → ℝ}
    (hθ : Continuous θ) (ψ : SchrodingerSpace μ) :
    (⇑(schrodingerPhaseLIE hθ ψ) : (μ → ℝ) → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp ((θ x : ℂ) * Complex.I) * ψ x := by
  have hg := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (phaseTopLp hθ) ψ
  filter_upwards [hg, coeFn_phaseTopLp hθ] with x hx hp; simpa [schrodingerPhaseLIE, hp] using hx

/-- Phase function $\theta_{\boldsymbol{\xi}}(x) = \sum_{k \in \mu} (\xi_{k,1} x_k - \frac{1}{2}
\xi_{k,0}\xi_{k,1})$ of the Schrödinger Weyl displacement operator. -/
def schrodingerPhaseFun {μ : Type*} [Fintype μ] (ξ : μ × Fin 2 → ℝ) (x : μ → ℝ) : ℝ :=
  ∑ k : μ, (ξ (k, 1) * x k - ξ (k, 0) * ξ (k, 1) / 2)

theorem continuous_schrodingerPhaseFun {μ : Type*} [Fintype μ] (ξ : μ × Fin 2 → ℝ) :
    Continuous (schrodingerPhaseFun ξ) := by unfold schrodingerPhaseFun; fun_prop

/-- Unitary Schrödinger displacement equivalence $(D(\boldsymbol{\xi})\psi)(x) =
\exp(i\theta_{\boldsymbol{\xi}}(x))\,\psi(x - \xi_{\cdot,0})$ on `SchrodingerSpace μ`. -/
def schrodingerDispLIE {μ : Type*} [Fintype μ] (ξ : μ × Fin 2 → ℝ) :
    SchrodingerSpace μ ≃ₗᵢ[ℂ] SchrodingerSpace μ :=
  (schrodingerTranslateLIE fun k ↦ ξ (k, 0)).trans
    (schrodingerPhaseLIE (continuous_schrodingerPhaseFun ξ))

theorem coeFn_schrodingerDispLIE {μ : Type*} [Fintype μ] (ξ : μ × Fin 2 → ℝ)
    (ψ : SchrodingerSpace μ) :
    (⇑(schrodingerDispLIE ξ ψ) : (μ → ℝ) → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp ((schrodingerPhaseFun ξ x : ℂ) * Complex.I) *
        ψ (x - fun k ↦ ξ (k, 0)) := by
  have h1 := coeFn_schrodingerPhaseLIE (continuous_schrodingerPhaseFun ξ)
    (schrodingerTranslateLIE (fun k ↦ ξ (k, 0)) ψ)
  have h2 := coeFn_schrodingerTranslateLIE (fun k ↦ ξ (k, 0)) ψ
  filter_upwards [h1, h2] with x hx1 hx2; simpa [schrodingerDispLIE, hx2] using hx1

/-- Real ground-state Gaussian wavefunction $\psi_0(x) = \pi^{-|\mu|/4}
\exp(-\frac{1}{2}\sum_{k \in \mu} x_k^2)$. -/
def schrodingerVacuumFun (μ : Type*) [Fintype μ] (x : μ → ℝ) : ℂ :=
  ((Real.pi ^ (-(Fintype.card μ : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * ∑ k : μ, x k ^ 2) : ℝ) : ℂ)

theorem memLp_schrodingerVacuumFun (μ : Type*) [Fintype μ] :
    MemLp (schrodingerVacuumFun μ) 2 (volume : Measure (μ → ℝ)) := by
  have hmeas : AEStronglyMeasurable (schrodingerVacuumFun μ) volume :=
    Continuous.aestronglyMeasurable (by unfold schrodingerVacuumFun; fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint_c := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := μ) (b := 1)
    (by simp) (fun _ ↦ 0)
  have hint_re : Integrable (fun x : μ → ℝ ↦ Real.exp (-∑ k : μ, x k ^ 2)) volume := by
    refine hint_c.re.congr (.of_forall fun x ↦ ?_); dsimp only
    have hexp : (-1 * ∑ i : μ, (x i : ℂ) ^ 2 + ∑ i : μ, 0 * (x i : ℂ)) =
        ((-∑ i : μ, x i ^ 2 : ℝ) : ℂ) := by simp
    rw [hexp, ← Complex.ofReal_exp]; rfl
  refine (hint_re.const_mul ((Real.pi ^ (-(Fintype.card μ : ℝ) / 4)) ^ 2)).congr
    (.of_forall fun x ↦ ?_)
  dsimp only [schrodingerVacuumFun]
  rw [Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le), mul_pow,
    ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- Normalized ground-state vacuum vector $\psi_0 \in L^2(\mathbb{R}^\mu)$. -/
def schrodingerVacuum (μ : Type*) [Fintype μ] : SchrodingerSpace μ :=
  (memLp_schrodingerVacuumFun μ).toLp (schrodingerVacuumFun μ)

lemma norm_star_schrodinger {μ : Type*} [Fintype μ] (ψ : SchrodingerSpace μ) :
    ‖(star ψ : SchrodingerSpace μ)‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]; congr 2
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star ψ] with x hx
  rw [hx, Pi.star_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_star]

/-- Antiunitary pointwise complex-conjugation involution $(\mathcal{C}\psi)(x) = \overline{\psi(x)}$
on `SchrodingerSpace μ`. -/
@[expose] def schrodingerTimeRevOp (μ : Type*) [Fintype μ] :
    SchrodingerSpace μ ≃ₗᵢ⋆[ℂ] SchrodingerSpace μ where
  toFun := star
  invFun := star
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (ψ₁ + ψ₂), Lp.coeFn_add ψ₁ ψ₂,
      Lp.coeFn_add (star ψ₁) (star ψ₂), Lp.coeFn_star ψ₁, Lp.coeFn_star ψ₂] with x h1 h2 h3 h4 h5
    rw [h1, Pi.star_apply, h2, Pi.add_apply, star_add, h3, Pi.add_apply, h4, h5]; rfl
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (c • ψ), Lp.coeFn_smul c ψ,
      Lp.coeFn_smul (starRingEnd ℂ c) (star ψ), Lp.coeFn_star ψ] with x h1 h2 h3 h4
    rw [h1, Pi.star_apply, h2, Pi.smul_apply, star_smul, h3, Pi.smul_apply, h4, Pi.star_apply]; rfl
  left_inv ψ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (star ψ), Lp.coeFn_star ψ] with x h1 h2
    rw [h1, Pi.star_apply, h2, Pi.star_apply, star_star]
  right_inv ψ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (star ψ), Lp.coeFn_star ψ] with x h1 h2
    rw [h1, Pi.star_apply, h2, Pi.star_apply, star_star]
  norm_map' := norm_star_schrodinger

@[simp]
theorem schrodingerTimeRevOp_apply {μ : Type*} [Fintype μ] (ψ : SchrodingerSpace μ) :
    schrodingerTimeRevOp μ ψ = star ψ := rfl

theorem schrodingerDispLIE_mul {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ξ₁ ξ₂ : μ × Fin 2 → ℝ) (ψ : SchrodingerSpace μ) :
    schrodingerDispLIE ξ₁ (schrodingerDispLIE ξ₂ ψ) =
      Complex.exp (-((ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂ : ℝ) : ℂ) * Complex.I / 2) •
        schrodingerDispLIE (ξ₁ + ξ₂) ψ := by
  set c : ℂ := Complex.exp (-((ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂ : ℝ) : ℂ) * Complex.I / 2)
  apply Lp.ext
  have h1 := coeFn_schrodingerDispLIE ξ₁ (schrodingerDispLIE ξ₂ ψ)
  have h2 := (measurePreserving_sub_right (volume : Measure (μ → ℝ))
    (fun k ↦ ξ₁ (k, 0))).quasiMeasurePreserving.ae_eq_comp (coeFn_schrodingerDispLIE ξ₂ ψ)
  have h3 := Lp.coeFn_smul c (schrodingerDispLIE (ξ₁ + ξ₂) ψ)
  have h4 := coeFn_schrodingerDispLIE (ξ₁ + ξ₂) ψ
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 hx4 ⊢
  rw [hx1, hx2, hx3, hx4]
  have hshift : (x - fun k ↦ ξ₁ (k, 0)) - (fun k ↦ ξ₂ (k, 0)) =
      x - fun k ↦ (ξ₁ + ξ₂) (k, 0) := by ext k; simp [sub_sub]
  rw [hshift, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  have hsymp : ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂ =
      ∑ k : μ, (ξ₁ (k, 0) * ξ₂ (k, 1) - ξ₁ (k, 1) * ξ₂ (k, 0)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, sympForm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
    · simp [omegaBlock_apply]; ring
    · intro j _ hj; simp [Ne.symm hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hj; simp [Ne.symm hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hphase : (schrodingerPhaseFun ξ₁ x : ℂ) * Complex.I +
      (schrodingerPhaseFun ξ₂ (x - fun k ↦ ξ₁ (k, 0)) : ℂ) * Complex.I =
      -((ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂ : ℝ) : ℂ) * Complex.I / 2 +
        (schrodingerPhaseFun (ξ₁ + ξ₂) x : ℂ) * Complex.I := by
    have hreal : schrodingerPhaseFun ξ₁ x + schrodingerPhaseFun ξ₂ (x - fun k ↦ ξ₁ (k, 0)) =
        -(ξ₁ ⬝ᵥ sympForm μ *ᵥ ξ₂) / 2 + schrodingerPhaseFun (ξ₁ + ξ₂) x := by
      simp only [schrodingerPhaseFun, hsymp, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hc_eq := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
    simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat, add_mul, div_mul_eq_mul_div, neg_mul] using hc_eq
  rw [hphase, Complex.exp_add]

theorem schrodinger_vacuum_disp_inner {μ : Type*} [Fintype μ] (ξ : μ × Fin 2 → ℝ) :
    ⟪schrodingerVacuum μ, schrodingerDispLIE ξ (schrodingerVacuum μ)⟫_ℂ =
      Complex.exp (-(1 / 4 : ℂ) * ∑ k : μ, ((ξ (k, 0) : ℂ) ^ 2 + (ξ (k, 1) : ℂ) ^ 2)) := by
  rw [L2.inner_def]
  set c_pi : ℝ := Real.pi ^ (-(Fintype.card μ : ℝ) / 4)
  set quad : (μ → ℝ) → ℂ := fun x ↦ ∑ k : μ,
    (-(1 / 2 : ℂ) * (x k : ℂ) ^ 2 - (1 / 2 : ℂ) * ((x k : ℂ) - (ξ (k, 0) : ℂ)) ^ 2 +
      Complex.I * ((ξ (k, 1) : ℂ) * (x k : ℂ) - (ξ (k, 0) : ℂ) * (ξ (k, 1) : ℂ) / 2))
  have hvac := (memLp_schrodingerVacuumFun μ).coeFn_toLp
  have hdisp := coeFn_schrodingerDispLIE ξ (schrodingerVacuum μ)
  have hvac_tr := (measurePreserving_sub_right (volume : Measure (μ → ℝ))
    (fun k ↦ ξ (k, 0))).quasiMeasurePreserving.ae_eq_comp hvac
  have hint_eq : (∫ x : μ → ℝ, ⟪schrodingerVacuum μ x,
        schrodingerDispLIE ξ (schrodingerVacuum μ) x⟫_ℂ) =
      (c_pi ^ 2 : ℂ) * ∫ x : μ → ℝ, Complex.exp (quad x) := by
    rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hvac, hdisp, hvac_tr] with x hv hd hvt
    dsimp only [schrodingerVacuum, Function.comp_apply] at hv hd hvt ⊢
    rw [hv, hd, hvt, RCLike.inner_apply]
    dsimp only [schrodingerVacuumFun]
    rw [Complex.conj_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, schrodingerPhaseFun, Pi.sub_apply]
    have hexp_sum : (-(1 / 2 : ℝ) * ∑ k : μ, x k ^ 2 : ℂ) +
        (((∑ k : μ, (ξ (k, 1) * x k - ξ (k, 0) * ξ (k, 1) / 2) : ℝ) : ℂ) * Complex.I +
          (-(1 / 2 : ℝ) * ∑ k : μ, (x k - ξ (k, 0)) ^ 2 : ℂ)) = quad x := by
      simp only [quad]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    refine Eq.trans (b := (c_pi ^ 2 : ℂ) * (Complex.exp (-(1 / 2 : ℝ) * ∑ k : μ, x k ^ 2 : ℂ) *
      (Complex.exp (((∑ k : μ, (ξ (k, 1) * x k - ξ (k, 0) * ξ (k, 1) / 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(1 / 2 : ℝ) * ∑ k : μ, (x k - ξ (k, 0)) ^ 2 : ℂ)))) ?_ ?_
    · simp only [c_pi]; push_cast; ring
    · rw [← Complex.exp_add, ← Complex.exp_add, hexp_sum]
  rw [hint_eq, ← MeasureTheory.integral_add_right_eq_self _ (fun k : μ ↦ ξ (k, 0) / 2)]
  have hshift_integrand : (fun u : μ → ℝ ↦ Complex.exp (quad (u + fun k ↦ ξ (k, 0) / 2))) =
      fun u : μ → ℝ ↦ Complex.exp (-(1 / 4 : ℂ) * ∑ k : μ, (ξ (k, 0) : ℂ) ^ 2) *
        Complex.exp (-1 * ∑ k : μ, (u k : ℂ) ^ 2 +
          ∑ k : μ, (Complex.I * (ξ (k, 1) : ℂ)) * (u k : ℂ)) := by
    ext u; rw [← Complex.exp_add]; congr 1
    simp only [quad, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hshift_integrand, MeasureTheory.integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sum_add (b := 1) (by simp)
      (fun k ↦ Complex.I * (ξ (k, 1) : ℂ))]
  have hpi_pow : ((Real.pi : ℂ) / 1) ^ ((Fintype.card μ : ℂ) / 2) =
      ((Real.pi ^ ((Fintype.card μ : ℝ) / 2) : ℝ) : ℂ) := by
    rw [div_one]
    have hcast : ((Fintype.card μ : ℂ) / 2) = (((Fintype.card μ : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, ← Complex.ofReal_cpow Real.pi_pos.le]
  have hpi_cancel : c_pi ^ 2 * Real.pi ^ ((Fintype.card μ : ℝ) / 2) = 1 := by
    simp only [c_pi, sq, ← Real.rpow_add Real.pi_pos]
    have h0 : -(Fintype.card μ : ℝ) / 4 + -(Fintype.card μ : ℝ) / 4 +
        (Fintype.card μ : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  rw [hpi_pow]
  calc (c_pi ^ 2 : ℂ) * (Complex.exp (-(1 / 4 : ℂ) * ∑ k : μ, (ξ (k, 0) : ℂ) ^ 2) *
          (((Real.pi ^ ((Fintype.card μ : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp ((∑ k : μ, (Complex.I * (ξ (k, 1) : ℂ)) ^ 2) / (4 * 1))))
      = ((c_pi ^ 2 * Real.pi ^ ((Fintype.card μ : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-(1 / 4 : ℂ) * ∑ k : μ, (ξ (k, 0) : ℂ) ^ 2) *
            Complex.exp ((∑ k : μ, (Complex.I * (ξ (k, 1) : ℂ)) ^ 2) / (4 * 1))) := by
          push_cast; ring
    _ = Complex.exp (-(1 / 4 : ℂ) * ∑ k : μ, ((ξ (k, 0) : ℂ) ^ 2 + (ξ (k, 1) : ℂ) ^ 2)) := by
          rw [hpi_cancel, Complex.ofReal_one, one_mul, ← Complex.exp_add]; congr 1
          simp only [mul_pow, Complex.I_sq, Finset.mul_sum, Finset.sum_div,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Canonical concrete `BosonicWeylRep` on $L^2(\mathbb{R}^\mu)$ for any finite mode set `μ`. -/
def schrodingerWeylRep (μ : Type*) [Fintype μ] [DecidableEq μ] :
    BosonicWeylRep μ (SchrodingerSpace μ) where
  disp ξ := (schrodingerDispLIE ξ).toLinearIsometry.toContinuousLinearMap
  disp_mem_unitary ξ := linearIsometryEquiv_mem_unitary (schrodingerDispLIE ξ)
  disp_mul ξ₁ ξ₂ := ContinuousLinearMap.ext fun ψ ↦ schrodingerDispLIE_mul ξ₁ ξ₂ ψ
  vacuum := schrodingerVacuum μ
  norm_vacuum := by
    have h0 : schrodingerDispLIE (0 : μ × Fin 2 → ℝ) (schrodingerVacuum μ) =
        schrodingerVacuum μ := by
      apply Lp.ext
      filter_upwards [coeFn_schrodingerDispLIE (0 : μ × Fin 2 → ℝ) (schrodingerVacuum μ)] with x hx
      have hsub : (x - fun _ : μ ↦ (0 : ℝ)) = x := by ext k; simp
      simpa [schrodingerPhaseFun, hsub] using hx
    have hinner := schrodinger_vacuum_disp_inner (0 : μ × Fin 2 → ℝ)
    rw [h0] at hinner
    simp only [Pi.zero_apply, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Finset.sum_const_zero, mul_zero, Complex.exp_zero] at hinner
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner, RCLike.one_re, Real.sqrt_one]
  vacuum_charFun z := by
    change ⟪schrodingerVacuum μ, schrodingerDispLIE (-sympForm μ *ᵥ z) (schrodingerVacuum μ)⟫_ℂ =
      gaussianCharFun 1 0 z
    rw [schrodinger_vacuum_disp_inner, gaussianCharFun_def, Matrix.one_mulVec, zero_dotProduct]
    congr 1
    have hvec0 : ∀ k : μ, (-sympForm μ *ᵥ z) (k, 0) = -z (k, 1) := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [Finset.sum_eq_single k]
      · simp [omegaBlock_apply]
      · intro j _ hj; simp [Ne.symm hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hvec1 : ∀ k : μ, (-sympForm μ *ᵥ z) (k, 1) = z (k, 0) := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [Finset.sum_eq_single k]
      · simp [omegaBlock_apply]
      · intro j _ hj; simp [Ne.symm hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp only [hvec0, hvec1, Complex.ofReal_zero, zero_mul, add_zero, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    push_cast; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  timeRevOp := schrodingerTimeRevOp μ
  timeRevOp_involutive ψ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (star ψ), Lp.coeFn_star ψ] with x h1 h2
    simp only [schrodingerTimeRevOp_apply]; rw [h1, Pi.star_apply, h2, Pi.star_apply, star_star]
  timeRevOp_vacuum := by
    apply Lp.ext
    have hvac := (memLp_schrodingerVacuumFun μ).coeFn_toLp
    filter_upwards [Lp.coeFn_star (schrodingerVacuum μ), hvac] with x hs hv
    simp only [schrodingerTimeRevOp_apply]
    dsimp only [schrodingerVacuum] at hs hv ⊢
    rw [hs, Pi.star_apply, hv, schrodingerVacuumFun, RCLike.star_def, Complex.conj_ofReal]
  timeRevOp_disp ξ ψ := by
    apply Lp.ext
    have hs1 := Lp.coeFn_star (schrodingerDispLIE ξ (star ψ))
    have hd1 := coeFn_schrodingerDispLIE ξ (star ψ)
    have hs2 := (measurePreserving_sub_right (volume : Measure (μ → ℝ))
      (fun k ↦ ξ (k, 0))).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star ψ)
    have hd2 := coeFn_schrodingerDispLIE (timeRev μ *ᵥ ξ) ψ
    filter_upwards [hs1, hd1, hs2, hd2] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply, Pi.star_apply] at hx3
    change (star (schrodingerDispLIE ξ (star ψ)) : SchrodingerSpace μ) x =
      (schrodingerDispLIE (timeRev μ *ᵥ ξ) ψ) x
    rw [hx1, Pi.star_apply, hx2, RCLike.star_def, map_mul, ← RCLike.star_def, hx3, star_star, hx4,
      RCLike.star_def]
    have ht0 : (fun k : μ ↦ (timeRev μ *ᵥ ξ) (k, 0)) = fun k ↦ ξ (k, 0) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, timeRev_apply]
      rw [Finset.sum_eq_single k]
      · simp [sigmaBlock_apply]
      · intro j _ hj; simp [Ne.symm hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have ht0_k : ∀ k : μ, (timeRev μ *ᵥ ξ) (k, 0) = ξ (k, 0) := congr_fun ht0
    have ht1 : ∀ k : μ, (timeRev μ *ᵥ ξ) (k, 1) = -ξ (k, 1) := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, timeRev_apply]
      rw [Finset.sum_eq_single k]
      · simp [sigmaBlock_apply]
      · intro j _ hj; simp [Ne.symm hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hph : schrodingerPhaseFun (timeRev μ *ᵥ ξ) x = -schrodingerPhaseFun ξ x := by
      simp only [schrodingerPhaseFun, ht1, ht0_k, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [ht0, hph, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]

/-- Every finite mode set `μ` admits a complete complex Hilbert space carrying a faithful bosonic
Weyl representation. -/
theorem exists_bosonicWeylRep (μ : Type*) [Fintype μ] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (BosonicWeylRep (μ := Fin (Fintype.card μ)) H) :=
  ⟨SchrodingerSpace (Fin (Fintype.card μ)), inferInstance, inferInstance, inferInstance,
    ⟨schrodingerWeylRep (Fin (Fintype.card μ))⟩⟩

end SchrodingerRealization

end PaperLib.QuantumInformation
