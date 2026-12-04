/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive

/-!
# Bounded GKSL Generators and Non-Autonomous CPTP Propagators

Bounded Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generators, autonomous quantum Markov
semigroups, and non-autonomous two-parameter Dyson propagators on
`PaperLib.OperatorIdeal.TraceClassEnd H` over an arbitrary complete complex Hilbert space `H`.

## Main declarations

- `PaperLib.OperatorIdeal.hamiltonianLiouvillianCLM`, `PaperLib.OperatorIdeal.jumpDissipatorCLM`,
  `PaperLib.OperatorIdeal.lindbladianCLM`, `PaperLib.OperatorIdeal.lindbladPropagator`: bounded
  GKSL generators and non-autonomous propagator.
- `PaperLib.OperatorIdeal.traceClassTraceCLM_lindbladianCLM`,
  `PaperLib.OperatorIdeal.lindbladianCLM_adjoint`: trace-annihilation and adjoint-commutation
  symmetries (with component lemmas).
- `PaperLib.OperatorIdeal.lindbladPropagator_self`,
  `PaperLib.OperatorIdeal.lindbladPropagator_mul_lindbladPropagator`,
  `PaperLib.OperatorIdeal.continuous_lindbladPropagator`,
  `PaperLib.OperatorIdeal.hasDerivAt_lindbladPropagator_left`,
  `PaperLib.OperatorIdeal.hasDerivAt_lindbladPropagator_right`,
  `PaperLib.OperatorIdeal.lindbladPropagator_zero_eq_unitaryConjCLM`: cocycle, ODEs, and
  zero-jump unitary limit.
- `PaperLib.OperatorIdeal.isTraceClassCP_lindbladPropagator`,
  `PaperLib.OperatorIdeal.isTraceClassCPTP_lindbladPropagator`,
  `PaperLib.OperatorIdeal.norm_lindbladPropagator_le_one`,
  `PaperLib.OperatorIdeal.norm_lindbladPropagator_eq_one`,
  `PaperLib.OperatorIdeal.isTraceClassCPTP_exp_smul_lindbladianCLM`,
  `PaperLib.OperatorIdeal.norm_exp_smul_lindbladianCLM_le_one`,
  `PaperLib.OperatorIdeal.norm_exp_smul_lindbladianCLM_eq_one`: CPTP and contraction.

## References

* V. Gorini, A. Kossakowski, and E. C. G. Sudarshan, "Completely positive dynamical semigroups of
  N-level systems", *J. Math. Phys.* **17** (1976), 821–825.
* G. Lindblad, "On the generators of quantum dynamical semigroups", *Comm. Math. Phys.* **48**
  (1976), 119–130.
* E. B. Davies, *Quantum Theory of Open Systems*, Academic Press, 1976.
-/

public section
noncomputable section

open ContinuousLinearMap (adjoint)
open Finset InnerProductSpace MeasureTheory Set intervalIntegral
open scoped ComplexOrder InnerProductSpace Nat

namespace PaperLib.OperatorIdeal

universe u

section LindbladGenerators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def mulLeftCLML : (H →L[ℂ] H) →L[ℂ] (TraceClassEnd H →L[ℂ] TraceClassEnd H) :=
  LinearMap.mkContinuous
    { toFun := mulLeftCLM, map_add' := fun _ _ ↦ by ext ρ x; simp
      map_smul' := fun _ _ ↦ by ext ρ x; simp } 1 fun A ↦ by simpa using norm_mulLeftCLM_le A

private def mulRightCLML : (H →L[ℂ] H) →L[ℂ] (TraceClassEnd H →L[ℂ] TraceClassEnd H) :=
  LinearMap.mkContinuous
    { toFun := mulRightCLM, map_add' := fun _ _ ↦ by ext ρ x; simp
      map_smul' := fun _ _ ↦ by ext ρ x; simp } 1 fun A ↦ by simpa using norm_mulRightCLM_le A

private def adjointCLMReal : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := adjoint, map_add' := map_add adjoint
      map_smul' := fun r A ↦ by
        change adjoint ((r : ℂ) • A) = (r : ℂ) • adjoint A
        rw [map_smulₛₗ, Complex.conj_ofReal] } 1 fun A ↦ by simp

private theorem continuous_sandwichCLM_adjoint :
    Continuous (fun K : H →L[ℂ] H ↦ sandwichCLM K (adjoint K)) := by
  rw [show (fun K : H →L[ℂ] H ↦ sandwichCLM K (adjoint K)) =
      fun K ↦ mulLeftCLM K * mulRightCLM (adjoint K) from
    funext fun K ↦ by rw [sandwichCLM_def]; rfl]
  exact mulLeftCLML.continuous.mul (mulRightCLML.continuous.comp adjointCLMReal.continuous)

/-- Hamiltonian Liouvillian commutator `ρ ↦ -i (H₀ ρ - ρ H₀)` on `TraceClassEnd H`. -/
def hamiltonianLiouvillianCLM (H₀ : H →L[ℂ] H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  (-Complex.I) • (mulLeftCLM H₀ - mulRightCLM H₀)

/-- Definitional characterization of `PaperLib.OperatorIdeal.hamiltonianLiouvillianCLM`. -/
theorem hamiltonianLiouvillianCLM_def (H₀ : H →L[ℂ] H) :
    hamiltonianLiouvillianCLM H₀ = (-Complex.I) • (mulLeftCLM H₀ - mulRightCLM H₀) := (rfl)

/-- Underlying bounded operator formula for `hamiltonianLiouvillianCLM H₀ ρ`. -/
@[simp, grind =] theorem toContinuousLinearMap_hamiltonianLiouvillianCLM (H₀ : H →L[ℂ] H)
    (ρ : TraceClassEnd H) : (hamiltonianLiouvillianCLM H₀ ρ).toContinuousLinearMap =
      (-Complex.I) • (H₀ ∘L ρ.toContinuousLinearMap - ρ.toContinuousLinearMap ∘L H₀) := by
  simp [hamiltonianLiouvillianCLM_def]

/-- Superoperator norm bound `‖hamiltonianLiouvillianCLM H₀‖ ≤ 2 * ‖H₀‖`. -/
theorem norm_hamiltonianLiouvillianCLM_le (H₀ : H →L[ℂ] H) :
    ‖hamiltonianLiouvillianCLM H₀‖ ≤ 2 * ‖H₀‖ := by
  rw [hamiltonianLiouvillianCLM_def, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (norm_sub_le _ _).trans <|
    (add_le_add (norm_mulLeftCLM_le H₀) (norm_mulRightCLM_le H₀)).trans_eq (by ring)

/-- Elementary GKSL jump dissipator `ρ ↦ Γ ρ Γ† - (1 / 2) (Γ† Γ ρ + ρ Γ† Γ)`. -/
def jumpDissipatorCLM (Γ : H →L[ℂ] H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  sandwichCLM Γ (adjoint Γ) -
    (2⁻¹ : ℂ) • (mulLeftCLM (adjoint Γ * Γ) + mulRightCLM (adjoint Γ * Γ))

/-- Definitional characterization of `PaperLib.OperatorIdeal.jumpDissipatorCLM`. -/
theorem jumpDissipatorCLM_def (Γ : H →L[ℂ] H) : jumpDissipatorCLM Γ =
    sandwichCLM Γ (adjoint Γ) -
      (2⁻¹ : ℂ) • (mulLeftCLM (adjoint Γ * Γ) + mulRightCLM (adjoint Γ * Γ)) :=
  (rfl)

/-- Underlying bounded operator formula for `jumpDissipatorCLM Γ ρ`. -/
@[simp, grind =] theorem toContinuousLinearMap_jumpDissipatorCLM (Γ : H →L[ℂ] H)
    (ρ : TraceClassEnd H) : (jumpDissipatorCLM Γ ρ).toContinuousLinearMap =
      Γ ∘L ρ.toContinuousLinearMap ∘L adjoint Γ - (2⁻¹ : ℂ) •
        ((adjoint Γ * Γ) ∘L ρ.toContinuousLinearMap +
          ρ.toContinuousLinearMap ∘L (adjoint Γ * Γ)) := by
  simp [jumpDissipatorCLM_def]

/-- At `Γ = 0`, `jumpDissipatorCLM 0 = 0`. -/
@[simp] theorem jumpDissipatorCLM_zero :
    jumpDissipatorCLM (0 : H →L[ℂ] H) = 0 := by
  ext ρ x; simp

/-- Scaling a jump operator by `c : ℂ` scales `jumpDissipatorCLM` by `‖c‖ ^ 2`. -/
theorem jumpDissipatorCLM_smul (c : ℂ) (Γ : H →L[ℂ] H) :
    jumpDissipatorCLM (c • Γ) = ((‖c‖ ^ 2 : ℝ) : ℂ) • jumpDissipatorCLM Γ := by
  ext ρ x
  rw [smul_apply, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_jumpDissipatorCLM, toContinuousLinearMap_jumpDissipatorCLM]
  have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hmul : adjoint (c • Γ) * (c • Γ) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (adjoint Γ * Γ) := by
    ext y
    simp only [map_smulₛₗ, mul_apply_eq_comp, smul_apply, smul_smul, RingHom.id_apply]
    rw [mul_comm, ← RCLike.star_def, hc]
  rw [hmul]
  simp only [map_smulₛₗ, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_smul]
  rw [← RCLike.star_def, hc]
  module

/-- Nonnegative coupling absorption:
`(r : ℂ) • jumpDissipatorCLM Γ = jumpDissipatorCLM ((Real.sqrt r : ℂ) • Γ)`. -/
theorem smul_jumpDissipatorCLM_of_nonneg {r : ℝ} (hr : 0 ≤ r) (Γ : H →L[ℂ] H) :
    (r : ℂ) • jumpDissipatorCLM Γ = jumpDissipatorCLM ((Real.sqrt r : ℂ) • Γ) := by
  rw [jumpDissipatorCLM_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    Real.sq_sqrt hr]

/-- Superoperator norm bound `‖jumpDissipatorCLM Γ‖ ≤ 2 * ‖Γ‖ ^ 2`. -/
theorem norm_jumpDissipatorCLM_le (Γ : H →L[ℂ] H) : ‖jumpDissipatorCLM Γ‖ ≤ 2 * ‖Γ‖ ^ 2 := by
  rw [jumpDissipatorCLM_def]
  have h1 : ‖sandwichCLM Γ (adjoint Γ)‖ ≤ ‖Γ‖ ^ 2 :=
    (norm_sandwichCLM_le _ _).trans_eq (by rw [adjoint.norm_map, sq])
  have h2 : ‖adjoint Γ * Γ‖ ≤ ‖Γ‖ ^ 2 :=
    (norm_mul_le _ _).trans_eq (by rw [adjoint.norm_map, sq])
  have h3 : ‖(2⁻¹ : ℂ) • (mulLeftCLM (adjoint Γ * Γ) + mulRightCLM (adjoint Γ * Γ))‖ ≤
      ‖Γ‖ ^ 2 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have hadd : ‖mulLeftCLM (adjoint Γ * Γ) + mulRightCLM (adjoint Γ * Γ)‖ ≤ 2 * ‖Γ‖ ^ 2 :=
      (norm_add_le _ _).trans <|
        (add_le_add (norm_mulLeftCLM_le _) (norm_mulRightCLM_le _)).trans (by linarith)
    linarith
  exact (norm_sub_le _ _).trans (by linarith)

/-- Bounded GKSL generator
`hamiltonianLiouvillianCLM H₀ + ∑ l, jumpDissipatorCLM (Γ l)`. -/
def lindbladianCLM {ι : Type*} [Fintype ι] (H₀ : H →L[ℂ] H) (Γ : ι → H →L[ℂ] H) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  hamiltonianLiouvillianCLM H₀ + ∑ l, jumpDissipatorCLM (Γ l)

/-- Definitional characterization of `PaperLib.OperatorIdeal.lindbladianCLM`. -/
theorem lindbladianCLM_def {ι : Type*} [Fintype ι] (H₀ : H →L[ℂ] H)
    (Γ : ι → H →L[ℂ] H) : lindbladianCLM H₀ Γ =
      hamiltonianLiouvillianCLM H₀ + ∑ l, jumpDissipatorCLM (Γ l) := (rfl)

/-- When all jump operators vanish, `lindbladianCLM H₀ 0` reduces to
`hamiltonianLiouvillianCLM H₀`. -/
@[simp] theorem lindbladianCLM_zero {ι : Type*} [Fintype ι] (H₀ : H →L[ℂ] H) :
    lindbladianCLM H₀ (0 : ι → H →L[ℂ] H) = hamiltonianLiouvillianCLM H₀ := by
  simp [lindbladianCLM_def]

/-- Over an empty jump index type, `lindbladianCLM H₀ Γ` reduces to
`hamiltonianLiouvillianCLM H₀`. -/
@[simp] theorem lindbladianCLM_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (H₀ : H →L[ℂ] H)
    (Γ : ι → H →L[ℂ] H) : lindbladianCLM H₀ Γ = hamiltonianLiouvillianCLM H₀ := by
  simp [lindbladianCLM_def]

/-- Underlying bounded operator formula for `lindbladianCLM H₀ Γ ρ`. -/
@[simp, grind =] theorem toContinuousLinearMap_lindbladianCLM {ι : Type*} [Fintype ι]
    (H₀ : H →L[ℂ] H) (Γ : ι → H →L[ℂ] H) (ρ : TraceClassEnd H) :
    (lindbladianCLM H₀ Γ ρ).toContinuousLinearMap =
      (-Complex.I) • (H₀ ∘L ρ.toContinuousLinearMap - ρ.toContinuousLinearMap ∘L H₀) +
        ∑ l, (Γ l ∘L ρ.toContinuousLinearMap ∘L adjoint (Γ l) -
          (2⁻¹ : ℂ) • ((adjoint (Γ l) * Γ l) ∘L ρ.toContinuousLinearMap +
            ρ.toContinuousLinearMap ∘L (adjoint (Γ l) * Γ l))) := by
  have hsum : (∑ l, jumpDissipatorCLM (Γ l) ρ).toContinuousLinearMap =
      ∑ l, (jumpDissipatorCLM (Γ l) ρ).toContinuousLinearMap := by
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
        (fun l ↦ jumpDissipatorCLM (Γ l) ρ) Finset.univ
  rw [lindbladianCLM_def, add_apply, sum_apply,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    toContinuousLinearMap_hamiltonianLiouvillianCLM, hsum]
  simp only [toContinuousLinearMap_jumpDissipatorCLM]

/-- Superoperator norm bound `‖lindbladianCLM H₀ Γ‖ ≤ 2 * ‖H₀‖ + 2 * ∑ l, ‖Γ l‖ ^ 2`. -/
theorem norm_lindbladianCLM_le {ι : Type*} [Fintype ι] (H₀ : H →L[ℂ] H)
    (Γ : ι → H →L[ℂ] H) :
    ‖lindbladianCLM H₀ Γ‖ ≤ 2 * ‖H₀‖ + 2 * ∑ l, ‖Γ l‖ ^ 2 := by
  rw [lindbladianCLM_def]
  have hsum : ‖∑ l, jumpDissipatorCLM (Γ l)‖ ≤ 2 * ∑ l, ‖Γ l‖ ^ 2 :=
    (norm_sum_le Finset.univ _).trans <|
      (Finset.sum_le_sum fun l _ ↦ norm_jumpDissipatorCLM_le (Γ l)).trans_eq
        (Finset.mul_sum Finset.univ (fun l ↦ ‖Γ l‖ ^ 2) 2).symm
  exact (norm_add_le _ _).trans (add_le_add (norm_hamiltonianLiouvillianCLM_le H₀) hsum)

/-- Non-autonomous two-parameter Lindblad propagator of the time-dependent GKSL generator path
`u ↦ lindbladianCLM (H₀ u) (fun l ↦ Γ l u)`. -/
def lindbladPropagator {ι : Type*} [Fintype ι]
    (H₀ : ℝ → H →L[ℂ] H) (Γ : ι → ℝ → H →L[ℂ] H) (t s : ℝ) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  TauCeti.linearPropagator (fun u ↦ lindbladianCLM (H₀ u) (fun l ↦ Γ l u)) t s

/-- Definitional characterization of `PaperLib.OperatorIdeal.lindbladPropagator`. -/
theorem lindbladPropagator_def {ι : Type*} [Fintype ι]
    (H₀ : ℝ → H →L[ℂ] H) (Γ : ι → ℝ → H →L[ℂ] H) (t s : ℝ) :
    lindbladPropagator H₀ Γ t s =
      TauCeti.linearPropagator (fun u ↦ lindbladianCLM (H₀ u) (fun l ↦ Γ l u)) t s := (rfl)

/-! ### Algebraic Generator Symmetries -/

/-- The Hamiltonian Liouvillian annihilates the canonical trace on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_hamiltonianLiouvillianCLM (H₀ : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    TauCeti.traceClassTraceCLM ℂ H (hamiltonianLiouvillianCLM H₀ ρ) = 0 := by
  rw [hamiltonianLiouvillianCLM_def, smul_apply, sub_apply, map_smul, map_sub,
    traceClassTraceCLM_mulLeft_eq_mulRight, sub_self, smul_zero]

/-- Every elementary GKSL jump dissipator annihilates the canonical trace on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_jumpDissipatorCLM (Γ : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    TauCeti.traceClassTraceCLM ℂ H (jumpDissipatorCLM Γ ρ) = 0 := by
  rw [jumpDissipatorCLM_def, sub_apply, smul_apply, add_apply, map_sub, map_smul, map_add,
    traceClassTraceCLM_sandwichCLM, ← traceClassTraceCLM_mulLeft_eq_mulRight]
  set z := TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (adjoint Γ * Γ) ρ)
  change z - (2⁻¹ : ℂ) • (z + z) = 0; rw [smul_eq_mul]; ring

/-- Every bounded GKSL Lindbladian annihilates the canonical trace on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_lindbladianCLM {ι : Type*} [Fintype ι] (H₀ : H →L[ℂ] H)
    (Γ : ι → H →L[ℂ] H) (ρ : TraceClassEnd H) :
    TauCeti.traceClassTraceCLM ℂ H (lindbladianCLM H₀ Γ ρ) = 0 := by
  rw [lindbladianCLM_def, add_apply, sum_apply, map_add, map_sum,
    traceClassTraceCLM_hamiltonianLiouvillianCLM]
  simp only [traceClassTraceCLM_jumpDissipatorCLM, Finset.sum_const_zero, add_zero]

/-- For self-adjoint `H₀`, `hamiltonianLiouvillianCLM H₀` commutes with
`traceClassAdjointLIE`. -/
theorem hamiltonianLiouvillianCLM_adjoint {H₀ : H →L[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (ρ : TraceClassEnd H) :
    traceClassAdjointLIE (hamiltonianLiouvillianCLM H₀ ρ) =
      hamiltonianLiouvillianCLM H₀ (traceClassAdjointLIE ρ) := by
  apply TauCeti.OperatorGauge.Carrier.ext; have hH₀' : adjoint H₀ = H₀ := hH₀
  rw [toContinuousLinearMap_traceClassAdjointLIE, toContinuousLinearMap_hamiltonianLiouvillianCLM,
    toContinuousLinearMap_hamiltonianLiouvillianCLM, toContinuousLinearMap_traceClassAdjointLIE,
    map_smulₛₗ, map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hH₀', map_neg, Complex.conj_I, neg_neg]
  ext x; simp only [smul_apply, sub_apply]; module

/-- Every elementary GKSL jump dissipator commutes with `traceClassAdjointLIE`. -/
theorem jumpDissipatorCLM_adjoint (Γ : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    traceClassAdjointLIE (jumpDissipatorCLM Γ ρ) =
      jumpDissipatorCLM Γ (traceClassAdjointLIE ρ) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  have h2 : adjoint (adjoint Γ * Γ) = adjoint Γ * Γ := by
    change adjoint (adjoint Γ ∘L Γ) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]; rfl
  rw [toContinuousLinearMap_traceClassAdjointLIE, toContinuousLinearMap_jumpDissipatorCLM,
    toContinuousLinearMap_jumpDissipatorCLM, toContinuousLinearMap_traceClassAdjointLIE, map_sub,
    map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc, h2, map_inv₀,
    Complex.conj_ofNat, add_comm]

/-- For self-adjoint `H₀`, `lindbladianCLM H₀ Γ` commutes with `traceClassAdjointLIE`. -/
theorem lindbladianCLM_adjoint {ι : Type*} [Fintype ι] {H₀ : H →L[ℂ] H}
    (hH₀ : IsSelfAdjoint H₀) (Γ : ι → H →L[ℂ] H) (ρ : TraceClassEnd H) :
    traceClassAdjointLIE (lindbladianCLM H₀ Γ ρ) =
      lindbladianCLM H₀ Γ (traceClassAdjointLIE ρ) := by
  rw [lindbladianCLM_def, add_apply, sum_apply, add_apply, sum_apply,
    map_add, map_sum, hamiltonianLiouvillianCLM_adjoint hH₀]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ jumpDissipatorCLM_adjoint (Γ l) ρ

/-! ### Non-Autonomous Propagator Cocycle, ODEs, and Unitary Limit -/

private theorem continuous_lindbladianCLM_path {ι : Type*} [Fintype ι]
    {H₀ : ℝ → H →L[ℂ] H} {Γ : ι → ℝ → H →L[ℂ] H} (hH₀ : Continuous H₀)
    (hΓ : ∀ l, Continuous (Γ l)) :
    Continuous (fun u ↦ lindbladianCLM (H₀ u) (fun l ↦ Γ l u)) := by
  have hcH : Continuous (hamiltonianLiouvillianCLM (H := H)) :=
    (mulLeftCLML.continuous.sub mulRightCLML.continuous).const_smul (-Complex.I)
  have hcD : Continuous (jumpDissipatorCLM (H := H)) := continuous_sandwichCLM_adjoint.sub
    (((mulLeftCLML.continuous.comp (adjointCLMReal.continuous.mul continuous_id)).add
      (mulRightCLML.continuous.comp (adjointCLMReal.continuous.mul continuous_id))).const_smul
      (2⁻¹ : ℂ))
  exact (hcH.comp hH₀).add (continuous_finsetSum Finset.univ fun l _ ↦ hcD.comp (hΓ l))

section PropagatorCocycle

variable {ι : Type*} [Fintype ι] {H₀ : ℝ → H →L[ℂ] H} {Γ : ι → ℝ → H →L[ℂ] H}
  (hH₀ : Continuous H₀) (hΓ : ∀ l, Continuous (Γ l))
include hH₀ hΓ

/-- At coinciding times `t = s`, `lindbladPropagator` is the identity superoperator `1`. -/
theorem lindbladPropagator_self (t : ℝ) : lindbladPropagator H₀ Γ t t = 1 :=
  TauCeti.linearPropagator_self (continuous_lindbladianCLM_path hH₀ hΓ) t

/-- **Chapman–Kolmogorov cocycle identity** for `lindbladPropagator`. -/
theorem lindbladPropagator_mul_lindbladPropagator (t r s : ℝ) :
    lindbladPropagator H₀ Γ t r * lindbladPropagator H₀ Γ r s =
      lindbladPropagator H₀ Γ t s :=
  TauCeti.linearPropagator_mul_linearPropagator (continuous_lindbladianCLM_path hH₀ hΓ) t r s

/-- Swapping time arguments inverts `lindbladPropagator`. -/
theorem lindbladPropagator_mul_swap (t s : ℝ) :
    lindbladPropagator H₀ Γ t s * lindbladPropagator H₀ Γ s t = 1 :=
  TauCeti.linearPropagator_mul_swap (continuous_lindbladianCLM_path hH₀ hΓ) t s

/-- Joint continuity of `(t, s) ↦ lindbladPropagator H₀ Γ t s` on `ℝ × ℝ`. -/
theorem continuous_lindbladPropagator :
    Continuous (fun q : ℝ × ℝ ↦ lindbladPropagator H₀ Γ q.1 q.2) :=
  TauCeti.continuous_linearPropagator (continuous_lindbladianCLM_path hH₀ hΓ)

/-- **Forward differential equation for `lindbladPropagator`** at `t, s : ℝ`. -/
theorem hasDerivAt_lindbladPropagator_left (t s : ℝ) :
    HasDerivAt (fun τ ↦ lindbladPropagator H₀ Γ τ s)
      (lindbladianCLM (H₀ t) (fun l ↦ Γ l t) * lindbladPropagator H₀ Γ t s) t :=
  TauCeti.hasDerivAt_linearPropagator_left (continuous_lindbladianCLM_path hH₀ hΓ) t s

/-- **Backward differential equation for `lindbladPropagator`** in its initial time. -/
theorem hasDerivAt_lindbladPropagator_right (t s : ℝ) :
    HasDerivAt (fun σ ↦ lindbladPropagator H₀ Γ t σ)
      (-(lindbladPropagator H₀ Γ t s * lindbladianCLM (H₀ s) (fun l ↦ Γ l s))) s :=
  TauCeti.hasDerivAt_linearPropagator_right (continuous_lindbladianCLM_path hH₀ hΓ) t s

/-- For all `t, s : ℝ`, `lindbladPropagator` is trace-preserving on `TraceClassEnd H`. -/
theorem isTracePreserving_lindbladPropagator (t s : ℝ) :
    IsTracePreserving (lindbladPropagator H₀ Γ t s) := by
  rw [isTracePreserving_iff]; intro ρ
  set L := fun u ↦ lindbladianCLM (H₀ u) (fun l ↦ Γ l u)
  have hL : Continuous L := continuous_lindbladianCLM_path hH₀ hΓ
  let ev := ((TauCeti.traceClassTraceCLM ℂ H).comp
    (ContinuousLinearMap.apply ℂ (TraceClassEnd H) ρ)).restrictScalars ℝ
  have hd (τ : ℝ) :
      HasDerivAt (fun u ↦ TauCeti.traceClassTraceCLM ℂ H (TauCeti.linearPropagator L u s ρ)) 0 τ :=
    (ev.hasFDerivAt.comp_hasDerivAt τ
      (TauCeti.hasDerivAt_linearPropagator_left hL τ s)).congr_deriv <| by
        change TauCeti.traceClassTraceCLM ℂ H ((L τ * TauCeti.linearPropagator L τ s) ρ) = 0
        rw [mul_apply_eq_comp]
        exact traceClassTraceCLM_lindbladianCLM (H₀ τ) (fun l ↦ Γ l τ) _
  simpa only [lindbladPropagator_def, TauCeti.linearPropagator_self hL s, one_apply_eq_self] using
    is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t s

end PropagatorCocycle

private theorem linearPropagator_mulLeft_add_mulRight_adjoint {G : ℝ → H →L[ℂ] H}
    (hG : Continuous G) (t s : ℝ) :
    TauCeti.linearPropagator (fun τ ↦ mulLeftCLM (G τ) + mulRightCLM (adjoint (G τ))) t s =
      sandwichCLM (TauCeti.linearPropagator G t s) (adjoint (TauCeti.linearPropagator G t s)) := by
  set M := fun τ ↦ mulLeftCLM (G τ) + mulRightCLM (adjoint (G τ))
  have hM : Continuous M := (mulLeftCLML.continuous.comp hG).add
    (mulRightCLML.continuous.comp (adjointCLMReal.continuous.comp hG))
  have hderiv (τ : ℝ) :
      HasDerivAt (fun u ↦
        sandwichCLM (TauCeti.linearPropagator G u s) (adjoint (TauCeti.linearPropagator G u s)))
        (M τ *
          sandwichCLM (TauCeti.linearPropagator G τ s) (adjoint (TauCeti.linearPropagator G τ s)))
        τ := by
    have hY := TauCeti.hasDerivAt_linearPropagator_left hG τ s
    have hL := ((mulLeftCLML (H := H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hY
    have hR := (((mulRightCLML (H := H)).restrictScalars ℝ).comp
      adjointCLMReal).hasFDerivAt.comp_hasDerivAt τ hY
    rw [show (fun u ↦
        sandwichCLM (TauCeti.linearPropagator G u s) (adjoint (TauCeti.linearPropagator G u s))) =
      fun u ↦
        mulLeftCLM (TauCeti.linearPropagator G u s) *
          mulRightCLM (adjoint (TauCeti.linearPropagator G u s)) from
      funext fun u ↦ by rw [sandwichCLM_def]; rfl]
    refine (hL.mul hR).congr_deriv ?_; ext ρ x
    simp only [M, Function.comp_apply, add_apply, mul_apply_eq_comp,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_mulRightCLM, toContinuousLinearMap_sandwichCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', mulLeftCLML,
      mulRightCLML, adjointCLMReal, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, show adjoint (G τ * TauCeti.linearPropagator G τ s) =
        adjoint (TauCeti.linearPropagator G τ s) ∘L adjoint (G τ) from
          ContinuousLinearMap.adjoint_comp _ _]
  have hinit :
      sandwichCLM (TauCeti.linearPropagator G s s) (adjoint (TauCeti.linearPropagator G s s)) = 1 :=
    by rw [TauCeti.linearPropagator_self hG s, ContinuousLinearMap.adjoint_one, sandwichCLM_one_one]
       rfl
  simpa only [hinit, mul_one] using (TauCeti.eq_linearPropagator_mul hM hderiv t s).symm

/-- When all jump operators vanish and `H₀` is self-adjoint, `lindbladPropagator` equals
conjugation `unitaryConjCLM (U_H t s)` by the Schrödinger propagator `U_H` of
`u ↦ (-i) • H₀ u`. -/
theorem lindbladPropagator_zero_eq_unitaryConjCLM {ι : Type*} [Fintype ι]
    {H₀ : ℝ → H →L[ℂ] H} (hH₀ : Continuous H₀) (hH₀_sa : ∀ u, IsSelfAdjoint (H₀ u))
    {Γ : ι → ℝ → H →L[ℂ] H} (hΓ : ∀ l u, Γ l u = 0) (t s : ℝ) :
    lindbladPropagator H₀ Γ t s =
      unitaryConjCLM (TauCeti.linearPropagator (fun u ↦ (-Complex.I) • H₀ u) t s) := by
  set G := fun u ↦ (-Complex.I) • H₀ u
  have hG : Continuous G := hH₀.const_smul (-Complex.I)
  have hgen : (fun u ↦ lindbladianCLM (H₀ u) (fun l ↦ Γ l u)) =
      fun τ ↦ mulLeftCLM (G τ) + mulRightCLM (adjoint (G τ)) := by
    ext τ ρ x
    have hadj : adjoint (G τ) = Complex.I • H₀ τ := by
      have hsa : adjoint (H₀ τ) = H₀ τ := hH₀_sa τ
      rw [show G τ = (-Complex.I) • H₀ τ from rfl, map_smulₛₗ, hsa, map_neg, Complex.conj_I,
        neg_neg]
    have hΓτ : (fun l ↦ Γ l τ) = 0 := funext fun l ↦ hΓ l τ
    rw [hΓτ, lindbladianCLM_zero, add_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_mulRightCLM, hadj, show G τ = (-Complex.I) • H₀ τ from rfl,
      toContinuousLinearMap_hamiltonianLiouvillianCLM]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_smul]; module
  rw [lindbladPropagator_def, hgen, unitaryConjCLM_def]
  exact linearPropagator_mulLeft_add_mulRight_adjoint hG t s

/-! ### Non-Autonomous CPTP Propagation and Trace-Norm Contraction -/

private theorem lindbladianCLM_eq_decomp {ι : Type*} [Fintype ι] {H₀ : H →L[ℂ] H}
    (hH₀ : IsSelfAdjoint H₀) (Γ : ι → H →L[ℂ] H) :
    let G := (-Complex.I) • H₀ - (2⁻¹ : ℂ) • ∑ l, adjoint (Γ l) * Γ l
    lindbladianCLM H₀ Γ =
      (mulLeftCLM G + mulRightCLM (adjoint G)) + krausSumCLM Γ := by
  intro G
  have hsum_adj : adjoint (∑ l, adjoint (Γ l) * Γ l) = ∑ l, adjoint (Γ l) * Γ l := by
    rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    change adjoint (adjoint (Γ l) ∘L Γ l) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]; rfl
  have hG_adj : adjoint G = Complex.I • H₀ - (2⁻¹ : ℂ) • ∑ l, adjoint (Γ l) * Γ l := by
    have hsa : adjoint H₀ = H₀ := hH₀
    rw [show G = (-Complex.I) • H₀ - (2⁻¹ : ℂ) • ∑ l, adjoint (Γ l) * Γ l from rfl,
      map_sub, map_smulₛₗ, map_smulₛₗ, hsa, hsum_adj, map_neg, Complex.conj_I, neg_neg,
      map_inv₀, Complex.conj_ofNat]
  ext ρ x
  rw [add_apply, add_apply, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    toContinuousLinearMap_lindbladianCLM, toContinuousLinearMap_krausSumCLM,
    toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_mulRightCLM, hG_adj]
  simp only [G, add_apply, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    map_sub, map_smul, map_sum, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib]
  module

private theorem isTraceClassCP_linearPropagator_add_cp {G : ℝ → H →L[ℂ] H} (hG : Continuous G)
    {J : ℝ → TraceClassEnd H →L[ℂ] TraceClassEnd H} (hJ : Continuous J)
    (hJ_CP : ∀ τ, IsTraceClassCP (J τ)) {t s : ℝ} (hst : s ≤ t) :
    IsTraceClassCP (TauCeti.linearPropagator
      (fun τ ↦ (mulLeftCLM (G τ) + mulRightCLM (adjoint (G τ))) + J τ) t s) := by
  let M := fun τ ↦ mulLeftCLM (G τ) + mulRightCLM (adjoint (G τ))
  have hM : Continuous M := (mulLeftCLML.continuous.comp hG).add
    (mulRightCLML.continuous.comp (adjointCLMReal.continuous.comp hG))
  let L := fun τ ↦ M τ + J τ; have hL : Continuous L := hM.add hJ
  let W := TauCeti.linearPropagator M
  have hW_CP (τ σ : ℝ) : IsTraceClassCP (W τ σ) := by
    change IsTraceClassCP (TauCeti.linearPropagator _ τ σ)
    rw [linearPropagator_mulLeft_add_mulRight_adjoint hG τ σ, ← unitaryConjCLM_def]
    exact isTraceClassCP_unitaryConjCLM _
  let sh : ℝ → ℝ := (s + ·); have hsh : Continuous sh := continuous_const.add continuous_id
  let Q := fun θ ↦ W s (sh θ) * J (sh θ) * W (sh θ) s
  have hQ : Continuous Q :=
    (((TauCeti.continuous_linearPropagator hM).comp (continuous_const.prodMk hsh)).mul
      (hJ.comp hsh)).mul
      ((TauCeti.continuous_linearPropagator hM).comp (hsh.prodMk continuous_const))
  have hV_deriv (θ : ℝ) : HasDerivAt (fun u ↦ W s (sh u) * TauCeti.linearPropagator L (sh u) s)
      (Q θ * (W s (sh θ) * TauCeti.linearPropagator L (sh θ) s)) θ := by
    have hW' : HasDerivAt (fun u ↦ W s (sh u)) (-(W s (sh θ) * M (sh θ))) θ :=
      ((TauCeti.hasDerivAt_linearPropagator_right hM s (sh θ)).scomp θ
        ((hasDerivAt_id θ).const_add s)).congr_deriv (by simp [W])
    have hU' : HasDerivAt (fun u ↦ TauCeti.linearPropagator L (sh u) s)
        (L (sh θ) * TauCeti.linearPropagator L (sh θ) s) θ :=
      ((TauCeti.hasDerivAt_linearPropagator_left hL (sh θ) s).scomp θ
        ((hasDerivAt_id θ).const_add s)).congr_deriv (by simp)
    refine (hW'.mul hU').congr_deriv ?_
    have hcancel : W (sh θ) s * W s (sh θ) = 1 := TauCeti.linearPropagator_mul_swap hM (sh θ) s
    calc -(W s (sh θ) * M (sh θ)) * TauCeti.linearPropagator L (sh θ) s +
            W s (sh θ) * ((M (sh θ) + J (sh θ)) * TauCeti.linearPropagator L (sh θ) s)
        = W s (sh θ) * J (sh θ) * (W (sh θ) s * W s (sh θ)) *
            TauCeti.linearPropagator L (sh θ) s := by
          rw [hcancel]; noncomm_ring
      _ = Q θ * (W s (sh θ) * TauCeti.linearPropagator L (sh θ) s) := by
          simp only [Q]; noncomm_ring
  have hU_eq : TauCeti.linearPropagator L t s = W t s * TauCeti.dysonSeriesLeft Q (t - s) := by
    have hV : W s t * TauCeti.linearPropagator L t s = TauCeti.dysonSeriesLeft Q (t - s) := by
      simpa only [W, sh, add_sub_cancel, add_zero, TauCeti.linearPropagator_self hM s,
        TauCeti.linearPropagator_self hL s, mul_one] using
        TauCeti.eq_dysonSeriesLeft_mul hQ hV_deriv (t - s)
    rw [← hV, ← mul_assoc, TauCeti.linearPropagator_mul_swap hM t s, one_mul]
  let eop := (MulOpposite.opContinuousLinearEquiv ℝ
    (M := TraceClassEnd H →L[ℂ] TraceClassEnd H)).symm.toContinuousLinearMap
  let mulL := ContinuousLinearMap.mul ℝ (TraceClassEnd H →L[ℂ] TraceClassEnd H)
  let Qop := MulOpposite.op ∘ Q; have hQop : Continuous Qop := MulOpposite.continuous_op.comp hQ
  let Ω := fun n θ ↦ MulOpposite.unop (TauCeti.dysonTerm Qop n θ)
  have hΩ_cont (n : ℕ) : Continuous (Ω n) :=
    MulOpposite.continuous_unop.comp (TauCeti.continuous_dysonTerm hQop n)
  have hΩ_succ (n : ℕ) (θ : ℝ) : Ω (n + 1) θ = ∫ u in (0 : ℝ)..θ, Q u * Ω n u := by
    have hint : IntervalIntegrable (fun u ↦ TauCeti.dysonTerm Qop n u * Qop u) volume 0 θ :=
      ((TauCeti.continuous_dysonTerm hQop n).mul hQop).intervalIntegrable 0 θ
    simpa only [Ω, Qop, Function.comp_apply, eop, TauCeti.dysonTerm_succ,
      ContinuousLinearEquiv.coe_coe, MulOpposite.opContinuousLinearEquiv_symm_apply,
      MulOpposite.unop_mul, MulOpposite.unop_op] using (eop.intervalIntegral_comp_comm hint).symm
  have hΩ_sum : HasSum (fun n ↦ Ω n (t - s)) (TauCeti.dysonSeriesLeft Q (t - s)) := by
    simpa only [Ω, eop, ContinuousLinearEquiv.coe_coe,
      MulOpposite.opContinuousLinearEquiv_symm_apply,
      show MulOpposite.unop (TauCeti.dysonSeries Qop (t - s)) =
          TauCeti.dysonSeriesLeft Q (t - s) by
        rw [show Qop = fun u ↦ MulOpposite.op (Q u) from rfl,
          ← TauCeti.op_dysonSeriesLeft Q (t - s), MulOpposite.unop_op]] using
      eop.hasSum (TauCeti.hasSum_dysonSeries hQop (t - s))
  let Ξ := fun n τ ↦ W τ s * Ω n (τ - s)
  have hΞ_CP (n : ℕ) : ∀ τ, s ≤ τ → IsTraceClassCP (Ξ n τ) := by
    induction n with
    | zero =>
      intro τ _
      simpa only [Ξ, Ω, TauCeti.dysonTerm_zero, MulOpposite.unop_one, mul_one] using hW_CP τ s
    | succ n ih =>
      intro τ hτ
      have h1 : W τ s * ∫ u in (0 : ℝ)..(τ - s), Q u * Ω n u =
          ∫ u in (0 : ℝ)..(τ - s), W τ s * (Q u * Ω n u) :=
        ((mulL (W τ s)).intervalIntegral_comp_comm
          ((hQ.mul (hΩ_cont n)).intervalIntegrable (μ := volume) 0 (τ - s))).symm
      rw [show Ξ (n + 1) τ = ∫ u in (0 : ℝ)..(τ - s), W τ (sh u) * J (sh u) * Ξ n (sh u) by
        rw [show Ξ (n + 1) τ = W τ s * Ω (n + 1) (τ - s) from rfl, hΩ_succ, h1]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp only [Q, Ξ, sh, add_sub_cancel_left]
        rw [← mul_assoc (W τ s), ← mul_assoc (W τ s), ← mul_assoc (W τ s),
          TauCeti.linearPropagator_mul_linearPropagator hM τ s (s + u), mul_assoc, mul_assoc]]
      exact isTraceClassCP_intervalIntegral (sub_nonneg.2 hτ)
        ((((TauCeti.continuous_linearPropagator hM).comp (continuous_const.prodMk hsh)).mul
          (hJ.comp hsh)).mul (((TauCeti.continuous_linearPropagator hM).comp
            (hsh.prodMk continuous_const)).mul
              ((hΩ_cont n).comp (hsh.sub continuous_const)))).continuousOn
        fun u hu ↦ ((hW_CP τ (sh u)).mul (hJ_CP (sh u))).mul (ih (sh u) (by linarith [hu.1]))
  exact isTraceClassCP_of_hasSum (fun n ↦ hΞ_CP n t hst) (hU_eq ▸ (mulL (W t s)).hasSum hΩ_sum)

section PropagatorCPTP

variable {ι : Type*} [Fintype ι] {H₀ : ℝ → H →L[ℂ] H} {Γ : ι → ℝ → H →L[ℂ] H}
  (hH₀ : Continuous H₀) (hH₀_sa : ∀ u, IsSelfAdjoint (H₀ u)) (hΓ : ∀ l, Continuous (Γ l))
include hH₀ hH₀_sa hΓ

/-- **Non-autonomous complete positivity.** For continuous self-adjoint `H₀` and continuous `Γ`,
`lindbladPropagator H₀ Γ t s` is CP for `s ≤ t`. -/
theorem isTraceClassCP_lindbladPropagator {t s : ℝ} (hst : s ≤ t) :
    IsTraceClassCP (lindbladPropagator H₀ Γ t s) := by
  let G : ℝ → H →L[ℂ] H := fun τ ↦ (-Complex.I) • H₀ τ - (2⁻¹ : ℂ) • ∑ l, adjoint (Γ l τ) * Γ l τ
  have hG : Continuous G := (hH₀.const_smul (-Complex.I)).sub <|
    (continuous_finsetSum (Finset.univ : Finset ι) fun l _ ↦
      (adjointCLMReal.continuous.comp (hΓ l)).mul (hΓ l)).const_smul (2⁻¹ : ℂ)
  let J := fun τ ↦ krausSumCLM (fun l ↦ Γ l τ)
  have hJ : Continuous J := by
    rw [show J = fun τ ↦ ∑ l, sandwichCLM (Γ l τ) (adjoint (Γ l τ)) from
      funext fun τ ↦ by simp only [J, krausSumCLM_def, unitaryConjCLM_def]]
    exact continuous_finsetSum (Finset.univ : Finset ι)
      fun l _ ↦ continuous_sandwichCLM_adjoint.comp (hΓ l)
  have hL_eq : (fun u ↦ lindbladianCLM (H₀ u) (fun l ↦ Γ l u)) =
      fun τ ↦ (mulLeftCLM (G τ) + mulRightCLM (adjoint (G τ))) + J τ := by
    funext τ; exact lindbladianCLM_eq_decomp (hH₀_sa τ) (fun l ↦ Γ l τ)
  rw [lindbladPropagator_def, hL_eq]
  exact isTraceClassCP_linearPropagator_add_cp hG hJ (fun τ ↦ isTraceClassCP_krausSumCLM _) hst

/-- **Non-autonomous CPTP theorem.** For continuous self-adjoint `H₀` and continuous `Γ`,
`lindbladPropagator H₀ Γ t s` is CPTP for `s ≤ t`. -/
theorem isTraceClassCPTP_lindbladPropagator {t s : ℝ} (hst : s ≤ t) :
    IsTraceClassCPTP (lindbladPropagator H₀ Γ t s) :=
  isTraceClassCPTP_iff.2 ⟨isTraceClassCP_lindbladPropagator hH₀ hH₀_sa hΓ hst,
    isTracePreserving_lindbladPropagator hH₀ hΓ t s⟩

/-- Trace-norm contraction `‖lindbladPropagator H₀ Γ t s‖ ≤ 1` for `s ≤ t`. -/
theorem norm_lindbladPropagator_le_one {t s : ℝ} (hst : s ≤ t) :
    ‖lindbladPropagator H₀ Γ t s‖ ≤ 1 :=
  (isTraceClassCPTP_lindbladPropagator hH₀ hH₀_sa hΓ hst).norm_le_one

/-- Exact norm `‖lindbladPropagator H₀ Γ t s‖ = 1` for `s ≤ t` when `H` is nontrivial. -/
theorem norm_lindbladPropagator_eq_one [Nontrivial H] {t s : ℝ} (hst : s ≤ t) :
    ‖lindbladPropagator H₀ Γ t s‖ = 1 :=
  (isTraceClassCPTP_lindbladPropagator hH₀ hH₀_sa hΓ hst).norm_eq_one

end PropagatorCPTP

/-! ### Autonomous Quantum Markov Semigroup -/

section AutonomousSemigroup

variable {ι : Type*} [Fintype ι] {H₀ : H →L[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
  (Γ : ι → H →L[ℂ] H) {s : ℝ} (hs : 0 ≤ s)
include hH₀ hs

/-- **Autonomous quantum Markov semigroup CPTP theorem.** For self-adjoint `H₀` and `0 ≤ s`,
`NormedSpace.exp (s • lindbladianCLM H₀ Γ)` is CPTP on `TraceClassEnd H`. -/
theorem isTraceClassCPTP_exp_smul_lindbladianCLM :
    IsTraceClassCPTP (NormedSpace.exp (s • lindbladianCLM H₀ Γ)) := by
  have hprop : lindbladPropagator (fun _ ↦ H₀) (fun l _ ↦ Γ l) s 0 =
      NormedSpace.exp (s • lindbladianCLM H₀ Γ) := by
    rw [lindbladPropagator_def, TauCeti.linearPropagator_const, sub_zero]
  rw [← hprop]
  exact isTraceClassCPTP_lindbladPropagator continuous_const (fun _ ↦ hH₀)
    (fun _ ↦ continuous_const) hs

/-- Autonomous semigroup contraction `‖NormedSpace.exp (s • L)‖ ≤ 1` for `0 ≤ s`. -/
theorem norm_exp_smul_lindbladianCLM_le_one :
    ‖NormedSpace.exp (s • lindbladianCLM H₀ Γ)‖ ≤ 1 :=
  (isTraceClassCPTP_exp_smul_lindbladianCLM hH₀ Γ hs).norm_le_one

/-- Exact norm `‖NormedSpace.exp (s • L)‖ = 1` for `0 ≤ s` on nontrivial `H`. -/
theorem norm_exp_smul_lindbladianCLM_eq_one [Nontrivial H] :
    ‖NormedSpace.exp (s • lindbladianCLM H₀ Γ)‖ = 1 :=
  (isTraceClassCPTP_exp_smul_lindbladianCLM hH₀ Γ hs).norm_eq_one

end AutonomousSemigroup

end LindbladGenerators

end PaperLib.OperatorIdeal
