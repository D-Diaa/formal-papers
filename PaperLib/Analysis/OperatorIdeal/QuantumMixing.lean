module

public import PaperLib.Analysis.OperatorIdeal.GibbsState
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtAlgebra
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import Mathlib.Data.EReal.Operations
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten
public import TauCeti.Analysis.Semigroups.Basic
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PolarSpectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantum Markov Semigroups, KMS Symmetry, Mixing Times, and Sandwiched Rényi Divergence

This module develops operator-ideal foundations for trace-class quantum Markov semigroups (QMS),
Kubo–Martin–Schwinger (KMS) symmetric semigroups with spectral-gap exponential convergence in
trace norm, uniform mixing times, symmetric noncommutative weighted `L^p` norms, and sandwiched
Rényi divergences on a complete complex Hilbert space `H`.

## Main declarations

* `PaperLib.OperatorIdeal.IsQuantumMarkovSemigroup`: a strongly continuous semigroup on `𝒯₁(H)`
  whose time slices are real restrictions of complex-linear CPTP channels, together with
  contractivity and invariance of positive operators and density states.
* `PaperLib.OperatorIdeal.IsKMSSymmetricSemigroup`: a trace-class semigroup `Φ` intertwined via
  the KMS embedding `ι₂(x) = ω^{1/4} x ω^{1/4}` with a symmetric Hilbert–Schmidt contraction
  semigroup `S` leaving `ω` invariant, together with Hilbert–Schmidt-to-trace-norm convergence and
  exponential spectral-gap decay.
* `PaperLib.OperatorIdeal.mixingTime`: uniform `ε`-mixing time of a trace-class semigroup toward a
  target state over a set of initial states, with monotonicity and logarithmic decay bounds.
* `PaperLib.OperatorIdeal.noncommLpNorm`: the symmetric noncommutative weighted `L^p` norm
  `‖X‖_{p, ω} = ‖ω^{1/(2p)} X ω^{1/(2p)}‖_p` for `1 ≤ p`.
* `PaperLib.OperatorIdeal.sandwichedRenyiDivergence`: the sandwiched Rényi divergence `D̂_p(ρ ‖ σ)`
  for `p > 1`, with uniqueness of the Schatten factorization and vanishing on faithful states.

## References

* S. Beigi, *Sandwiched Rényi divergence satisfies data processing inequality*, J. Math. Phys.
  (2013), doi:10.1063/1.4838855.
* M. M. Wilde, A. Winter, and D. Yang, *Strong converse for the classical capacity of
  entanglement-breaking and Hadamard channels via a sandwiched Rényi relative entropy*, Comm. Math.
  Phys. (2014), doi:10.1007/s00220-014-2122-x.
* F. Fagnola and R. Rebolledo, *Transience and recurrence of quantum Markov semigroups*, Probab.
  Theory Related Fields (2003), doi:10.1007/s00440-003-0268-0.
* F. G. S. L. Brandão and M. Horodecki, *Exponential decay of correlations implies area law*,
  Comm. Math. Phys. (2014), doi:10.1007/s00220-014-2213-8.
* B. Simon, *Trace Ideals and Their Applications*, Amer. Math. Soc. (2010),
  doi:10.1090/surv/120.
* R. Bhatia, *Matrix Analysis*, Springer (1997), doi:10.1007/978-1-4612-0653-8.

All results are proved under standard Lean axioms.
-/

open scoped InnerProductSpace ENNReal NNReal
open PaperLib.OperatorIdeal (HilbertSchmidtOp)
open TauCeti (traceClassTraceCLM OperatorGauge)
open TauCeti.OperatorIdealFamily (schatten traceClass operatorGauge_apply schatten_one)

namespace PaperLib.OperatorIdeal

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Quantum Markov Semigroups -/

/-- A strongly continuous semigroup `Φ` on `𝒯₁(H)` is a **quantum Markov semigroup (QMS)** if
every `Φ t` is the real restriction of a complex-linear CPTP channel on `𝒯₁(H)`. -/
def IsQuantumMarkovSemigroup
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)) : Prop :=
  ∀ t : ℝ≥0, ∃ Φc : TraceClassEnd H →L[ℂ] TraceClassEnd H,
    Φc.restrictScalars ℝ = Φ t ∧ IsTraceClassCPTP Φc

/-- Unfolding identity for `IsQuantumMarkovSemigroup`. -/
theorem isQuantumMarkovSemigroup_def
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)) :
    IsQuantumMarkovSemigroup Φ ↔
      ∀ t : ℝ≥0, ∃ Φc : TraceClassEnd H →L[ℂ] TraceClassEnd H,
        Φc.restrictScalars ℝ = Φ t ∧ IsTraceClassCPTP Φc := by rfl

/-- Characterization of `IsQuantumMarkovSemigroup`. -/
@[grind =]
theorem isQuantumMarkovSemigroup_iff
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)} :
    IsQuantumMarkovSemigroup Φ ↔
      ∀ t : ℝ≥0, ∃ Φc : TraceClassEnd H →L[ℂ] TraceClassEnd H,
        Φc.restrictScalars ℝ = Φ t ∧ IsTraceClassCPTP Φc := by rfl

/-- Every operator in a quantum Markov semigroup is a contraction on `𝒯₁(H)`. -/
theorem IsQuantumMarkovSemigroup.norm_le_one
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    (hΦ : IsQuantumMarkovSemigroup Φ) (t : ℝ≥0) : ‖Φ t‖ ≤ 1 := by
  obtain ⟨Φc, hΦc, hCPTP⟩ := hΦ t
  rw [← hΦc]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ ↦ ?_
  simpa using hCPTP.norm_apply_le ρ

/-- A quantum Markov semigroup preserves density states. -/
theorem IsQuantumMarkovSemigroup.map_isDensityState
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    (hΦ : IsQuantumMarkovSemigroup Φ) (t : ℝ≥0) {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) :
    IsDensityState (Φ t ρ) := by
  obtain ⟨Φc, hΦc, hCPTP⟩ := hΦ t
  rw [← hΦc]
  exact hCPTP.map_isDensityState hρ

/-- A quantum Markov semigroup preserves positive trace-class operators. -/
theorem IsQuantumMarkovSemigroup.map_isTraceClassPositive
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    (hΦ : IsQuantumMarkovSemigroup Φ) (t : ℝ≥0) {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) : IsTraceClassPositive (Φ t ρ) := by
  obtain ⟨Φc, hΦc, hCPTP⟩ := hΦ t
  rw [← hΦc]
  exact (isTraceClassCPTP_iff.1 hCPTP).1.map_isTraceClassPositive hρ

/-! ### 2. KMS-Symmetric Semigroups and Spectral-Gap Decay -/

/-- A pair `(Φ, S)` consisting of a trace-class semigroup `Φ` and a Hilbert–Schmidt contraction
semigroup `S` is **KMS-symmetric** relative to `ω` if `ω` is stationary for `Φ`, `Φ` intertwines
with `S` under the KMS embedding `ι₂(x) = ω^{1/4} x ω^{1/4}`, and each `S t` is symmetric on
`𝒯₂(H)`. -/
def IsKMSSymmetricSemigroup (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H))
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) : Prop :=
  (∀ t : ℝ≥0, Φ t ω = ω) ∧
    (∀ (t : ℝ≥0) (x : HilbertSchmidtOp ℂ H H),
      Φ t (kmsEmbedding ω hω x) = kmsEmbedding ω hω (S t x)) ∧
    (∀ (t : ℝ≥0) (x y : HilbertSchmidtOp ℂ H H), ⟪x, S t y⟫_ℂ = ⟪S t x, y⟫_ℂ)

/-- Unfolding identity for `IsKMSSymmetricSemigroup`. -/
theorem isKMSSymmetricSemigroup_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H))
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) :
    IsKMSSymmetricSemigroup ω hω Φ S ↔
      (∀ t : ℝ≥0, Φ t ω = ω) ∧
        (∀ (t : ℝ≥0) (x : HilbertSchmidtOp ℂ H H),
          Φ t (kmsEmbedding ω hω x) = kmsEmbedding ω hω (S t x)) ∧
        (∀ (t : ℝ≥0) (x y : HilbertSchmidtOp ℂ H H), ⟪x, S t y⟫_ℂ = ⟪S t x, y⟫_ℂ) := by rfl

/-- Characterization of `IsKMSSymmetricSemigroup`. -/
@[grind =]
theorem isKMSSymmetricSemigroup_iff {ω : TraceClassEnd H} {hω : IsTraceClassPositive ω}
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    {S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)} :
    IsKMSSymmetricSemigroup ω hω Φ S ↔
      (∀ t : ℝ≥0, Φ t ω = ω) ∧
        (∀ (t : ℝ≥0) (x : HilbertSchmidtOp ℂ H H),
          Φ t (kmsEmbedding ω hω x) = kmsEmbedding ω hω (S t x)) ∧
        (∀ (t : ℝ≥0) (x y : HilbertSchmidtOp ℂ H H), ⟪x, S t y⟫_ℂ = ⟪S t x, y⟫_ℂ) := by rfl

/-- Trace-norm convergence bound from Hilbert–Schmidt convergence via the contractive KMS
embedding: `‖Φ_t(ι₂(x)) - ω‖₁ ≤ ‖S_t x - ω^{1/2}‖₂`. -/
theorem IsKMSSymmetricSemigroup.traceNorm_sub_le_hsNorm {ω : TraceClassEnd H}
    (hωd : IsDensityState ω)
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    {S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)}
    (hKMS : IsKMSSymmetricSemigroup ω (isDensityState_iff.1 hωd).1 Φ S)
    (t : ℝ≥0) (x : HilbertSchmidtOp ℂ H H) :
    ‖Φ t (kmsEmbedding ω (isDensityState_iff.1 hωd).1 x) - ω‖ ≤
      ‖S t x - stateSqrtHS ω (isDensityState_iff.1 hωd).1‖ := by
  let hω := (isDensityState_iff.1 hωd).1
  have hsub : Φ t (kmsEmbedding ω hω x) - ω =
      kmsEmbedding ω hω (S t x - stateSqrtHS ω hω) := by
    rw [map_sub, hKMS.2.1 t x, kmsEmbedding_stateSqrtHS ω hω]
  rw [hsub]
  exact norm_kmsEmbedding_apply_le_of_isDensityState hωd _

/-- Orthogonality `⟪ω^{1/2}, x - ω^{1/2}⟫₂ = 0` whenever `ω` and `ι₂(x)` are density states. -/
theorem inner_stateSqrtHS_sub_eq_zero {ω : TraceClassEnd H} (hωd : IsDensityState ω)
    {x : HilbertSchmidtOp ℂ H H}
    (hx : IsDensityState (kmsEmbedding ω (isDensityState_iff.1 hωd).1 x)) :
    ⟪stateSqrtHS ω (isDensityState_iff.1 hωd).1,
      x - stateSqrtHS ω (isDensityState_iff.1 hωd).1⟫_ℂ = 0 := by
  let hω := (isDensityState_iff.1 hωd).1
  rw [inner_sub_right, ← traceClassTraceCLM_kmsEmbedding ω hω x,
    (isDensityState_iff.1 hx).2, inner_self_eq_norm_sq_to_K,
    norm_stateSqrtHS_of_isDensityState hωd]
  simp

/-- Pythagorean identity `‖x - ω^{1/2}‖₂² + 1 = ‖x‖₂²` whenever `ω` and `ι₂(x)` are density
states. -/
theorem norm_sq_sub_stateSqrtHS_add_one {ω : TraceClassEnd H} (hωd : IsDensityState ω)
    {x : HilbertSchmidtOp ℂ H H}
    (hx : IsDensityState (kmsEmbedding ω (isDensityState_iff.1 hωd).1 x)) :
    ‖x - stateSqrtHS ω (isDensityState_iff.1 hωd).1‖ ^ 2 + 1 = ‖x‖ ^ 2 := by
  let hω := (isDensityState_iff.1 hωd).1
  have horth : ⟪x - stateSqrtHS ω hω, stateSqrtHS ω hω⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_stateSqrtHS_sub_eq_zero hωd hx, map_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (x - stateSqrtHS ω hω) (stateSqrtHS ω hω) horth
  rw [sub_add_cancel, norm_stateSqrtHS_of_isDensityState hωd] at hpyth
  rw [sq, sq]
  linarith

/-- Exponential trace-norm convergence from spectral-gap decay in `𝒯₂(H)` for a KMS-symmetric
semigroup: orthogonality, the Pythagorean identity, and both trace-norm decay bounds. -/
theorem IsKMSSymmetricSemigroup.traceNorm_sub_le_exp_decay {ω : TraceClassEnd H}
    (hωd : IsDensityState ω)
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    {S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)}
    (hKMS : IsKMSSymmetricSemigroup ω (isDensityState_iff.1 hωd).1 Φ S)
    {lam : ℝ} (t : ℝ≥0) {x : HilbertSchmidtOp ℂ H H}
    (hfix : S t (stateSqrtHS ω (isDensityState_iff.1 hωd).1) =
      stateSqrtHS ω (isDensityState_iff.1 hωd).1)
    (hdecay : ‖S t (x - stateSqrtHS ω (isDensityState_iff.1 hωd).1)‖ ≤
      Real.exp (-lam * t) * ‖x - stateSqrtHS ω (isDensityState_iff.1 hωd).1‖)
    (hx : IsDensityState (kmsEmbedding ω (isDensityState_iff.1 hωd).1 x)) :
    ⟪stateSqrtHS ω (isDensityState_iff.1 hωd).1,
      x - stateSqrtHS ω (isDensityState_iff.1 hωd).1⟫_ℂ = 0 ∧
    ‖x - stateSqrtHS ω (isDensityState_iff.1 hωd).1‖ ^ 2 + 1 = ‖x‖ ^ 2 ∧
    ‖Φ t (kmsEmbedding ω (isDensityState_iff.1 hωd).1 x) - ω‖ ≤
      Real.exp (-lam * t) * ‖x - stateSqrtHS ω (isDensityState_iff.1 hωd).1‖ ∧
    ‖Φ t (kmsEmbedding ω (isDensityState_iff.1 hωd).1 x) - ω‖ ≤
      Real.exp (-lam * t) * ‖x‖ := by
  let hω := (isDensityState_iff.1 hωd).1
  have horth := inner_stateSqrtHS_sub_eq_zero hωd hx
  have hpyth := norm_sq_sub_stateSqrtHS_add_one hωd hx
  have hnorm_le : ‖x - stateSqrtHS ω hω‖ ≤ ‖x‖ := by
    nlinarith [norm_nonneg (x - stateSqrtHS ω hω), norm_nonneg x]
  have h1 : ‖Φ t (kmsEmbedding ω hω x) - ω‖ ≤
      Real.exp (-lam * t) * ‖x - stateSqrtHS ω hω‖ := by
    calc ‖Φ t (kmsEmbedding ω hω x) - ω‖
        ≤ ‖S t x - stateSqrtHS ω hω‖ := hKMS.traceNorm_sub_le_hsNorm hωd t x
      _ = ‖S t (x - stateSqrtHS ω hω)‖ := by rw [map_sub, hfix]
      _ ≤ Real.exp (-lam * t) * ‖x - stateSqrtHS ω hω‖ := hdecay
  exact ⟨horth, hpyth, h1, h1.trans (mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le)⟩

/-! ### 3. Mixing Time -/

/-- The `ε`-mixing time of a trace-class semigroup `Φ` toward a state `σ` uniformly over a set
`S` of initial states. -/
noncomputable def mixingTime
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H))
    (σ : TraceClassEnd H) (S : Set (TraceClassEnd H)) (ε : ℝ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ r : ℝ≥0, t = (r : ℝ≥0∞) ∧ ∀ ρ ∈ S, ‖Φ r ρ - σ‖ ≤ ε}

/-- Unfolding identity for `mixingTime`. -/
theorem mixingTime_def
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H))
    (σ : TraceClassEnd H) (S : Set (TraceClassEnd H)) (ε : ℝ) :
    mixingTime Φ σ S ε =
      sInf {t : ℝ≥0∞ | ∃ r : ℝ≥0, t = (r : ℝ≥0∞) ∧ ∀ ρ ∈ S, ‖Φ r ρ - σ‖ ≤ ε} := by rfl

/-- Upper bound on the mixing time from a single certifying time `r`. -/
theorem mixingTime_le_of_forall
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    {σ : TraceClassEnd H} {S : Set (TraceClassEnd H)} {ε : ℝ} {r : ℝ≥0}
    (hr : ∀ ρ ∈ S, ‖Φ r ρ - σ‖ ≤ ε) : mixingTime Φ σ S ε ≤ (r : ℝ≥0∞) :=
  sInf_le ⟨r, rfl, hr⟩

/-- The mixing time vanishes when every initial state in `S` already lies within `ε` of `σ`. -/
theorem mixingTime_eq_zero_of_forall
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    {σ : TraceClassEnd H} {S : Set (TraceClassEnd H)} {ε : ℝ}
    (h0 : ∀ ρ ∈ S, ‖ρ - σ‖ ≤ ε) : mixingTime Φ σ S ε = 0 := by
  refine le_zero_iff.mp (mixingTime_le_of_forall (r := 0) fun ρ hρ ↦ ?_)
  simpa [Φ.map_zero] using h0 ρ hρ

/-- The mixing time is antitone in the tolerance `ε`. -/
theorem mixingTime_antitone_eps
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H))
    (σ : TraceClassEnd H) (S : Set (TraceClassEnd H)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    mixingTime Φ σ S ε₂ ≤ mixingTime Φ σ S ε₁ :=
  sInf_le_sInf fun _ ⟨r, hr, hbound⟩ ↦ ⟨r, hr, fun ρ hρ ↦ (hbound ρ hρ).trans hε⟩

/-- The mixing time is monotone in the set `S` of initial states. -/
theorem mixingTime_mono_set
    (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H))
    (σ : TraceClassEnd H) {S₁ S₂ : Set (TraceClassEnd H)} (hS : S₁ ⊆ S₂) (ε : ℝ) :
    mixingTime Φ σ S₁ ε ≤ mixingTime Φ σ S₂ ε :=
  sInf_le_sInf fun _ ⟨r, hr, hbound⟩ ↦ ⟨r, hr, fun ρ hρ ↦ hbound ρ (hS hρ)⟩

/-- Logarithmic mixing-time upper bound from uniform exponential trace-norm decay. -/
theorem mixingTime_le_log_div
    {Φ : TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H)}
    {σ : TraceClassEnd H} {S : Set (TraceClassEnd H)} {M lam ε : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hM : 0 < M)
    (hdecay : ∀ ρ ∈ S, ∀ t : ℝ≥0, ‖Φ t ρ - σ‖ ≤ M * Real.exp (-lam * t)) :
    mixingTime Φ σ S ε ≤ ENNReal.ofReal (max 0 (Real.log (M / ε) / lam)) := by
  let r : ℝ≥0 := ⟨max 0 (Real.log (M / ε) / lam), le_max_left _ _⟩
  have hcoe : ENNReal.ofReal (max 0 (Real.log (M / ε) / lam)) = (r : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (le_max_left _ _)
  rw [hcoe]
  refine mixingTime_le_of_forall fun ρ hρ ↦ (hdecay ρ hρ r).trans ?_
  have hr_ge : Real.log (M / ε) / lam ≤ (r : ℝ) := le_max_right _ _
  have hexp_arg : -lam * (r : ℝ) ≤ -Real.log (M / ε) := by
    have hmul := mul_le_mul_of_nonneg_left hr_ge hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at hmul
    linarith
  have hexp_le : Real.exp (-lam * (r : ℝ)) ≤ ε / M := by
    calc Real.exp (-lam * (r : ℝ))
        ≤ Real.exp (-Real.log (M / ε)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (Real.log (M / ε)))⁻¹ := Real.exp_neg _
      _ = (M / ε)⁻¹ := by rw [Real.exp_log (div_pos hM hε)]
      _ = ε / M := inv_div M ε
  calc M * Real.exp (-lam * (r : ℝ)) ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hexp_le hM.le
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-! ### 4. Symmetric Noncommutative Weighted `L^p` Norm -/

/-- The symmetric noncommutative weighted `L^p` norm
`‖X‖_{p, ω} := ‖ω^{1/(2p)} X ω^{1/(2p)}‖_p` for `1 ≤ p`. -/
noncomputable def noncommLpNorm (ω : TraceClassEnd H) (p : ℝ) (hp : 1 ≤ p)
    (X : H →L[ℂ] H) : ℝ≥0∞ :=
  (schatten ℂ p hp).gauge (stateRpow ω (1 / (2 * p)) ∘L X ∘L stateRpow ω (1 / (2 * p)))

/-- Unfolding identity for `noncommLpNorm`. -/
theorem noncommLpNorm_def (ω : TraceClassEnd H) (p : ℝ) (hp : 1 ≤ p) (X : H →L[ℂ] H) :
    noncommLpNorm ω p hp X =
      (schatten ℂ p hp).gauge
        (stateRpow ω (1 / (2 * p)) ∘L X ∘L stateRpow ω (1 / (2 * p))) := by rfl

/-- The noncommutative `L^p` norm vanishes at `0`. -/
@[simp]
theorem noncommLpNorm_zero (ω : TraceClassEnd H) (p : ℝ) (hp : 1 ≤ p) :
    noncommLpNorm ω p hp 0 = 0 := by
  rw [noncommLpNorm_def, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    TauCeti.OperatorIdealFamily.gauge_zero]

/-- Positive homogeneity of the noncommutative `L^p` norm. -/
theorem noncommLpNorm_smul (ω : TraceClassEnd H) (p : ℝ) (hp : 1 ≤ p)
    (c : ℂ) (X : H →L[ℂ] H) :
    noncommLpNorm ω p hp (c • X) = ‖c‖ₑ * noncommLpNorm ω p hp X := by
  rw [noncommLpNorm_def, noncommLpNorm_def]
  have h : stateRpow ω (1 / (2 * p)) ∘L (c • X) ∘L stateRpow ω (1 / (2 * p)) =
      c • (stateRpow ω (1 / (2 * p)) ∘L X ∘L stateRpow ω (1 / (2 * p))) := by
    simp [ContinuousLinearMap.smul_comp]
  rw [h, (schatten ℂ p hp).gauge_smul]

/-- Triangle inequality for the noncommutative `L^p` norm. -/
theorem noncommLpNorm_add_le (ω : TraceClassEnd H) (p : ℝ) (hp : 1 ≤ p)
    (X Y : H →L[ℂ] H) :
    noncommLpNorm ω p hp (X + Y) ≤ noncommLpNorm ω p hp X + noncommLpNorm ω p hp Y := by
  rw [noncommLpNorm_def, noncommLpNorm_def, noncommLpNorm_def]
  have h : stateRpow ω (1 / (2 * p)) ∘L (X + Y) ∘L stateRpow ω (1 / (2 * p)) =
      (stateRpow ω (1 / (2 * p)) ∘L X ∘L stateRpow ω (1 / (2 * p))) +
        (stateRpow ω (1 / (2 * p)) ∘L Y ∘L stateRpow ω (1 / (2 * p))) := by
    simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [h]
  exact (schatten ℂ p hp).gauge_add_le _ _

/-- At `p = 1`, `noncommLpNorm` agrees with the trace-class gauge of `ω^{1/2} X ω^{1/2}`. -/
theorem noncommLpNorm_one_eq_traceNorm (ω : TraceClassEnd H) (X : H →L[ℂ] H) :
    noncommLpNorm ω 1 le_rfl X =
      (traceClass ℂ).gauge (stateRpow ω (1 / 2) ∘L X ∘L stateRpow ω (1 / 2)) := by
  rw [noncommLpNorm_def, schatten_one, mul_one]

/-- At `p = 1`, the identity operator has weighted `L^1` norm equal to `1` for any density state
`ω`. -/
theorem noncommLpNorm_one_id_of_isDensityState {ω : TraceClassEnd H} (hωd : IsDensityState ω) :
    noncommLpNorm ω 1 le_rfl (ContinuousLinearMap.id ℂ H) = 1 := by
  rw [noncommLpNorm_one_eq_traceNorm, ContinuousLinearMap.id_comp,
    stateRpow_half_mul_self (isDensityState_iff.1 hωd).1, ← operatorGauge_apply,
    ← OperatorGauge.Carrier.enorm_eq_gauge, ← ofReal_norm, hωd.norm_eq_one,
    ENNReal.ofReal_one]

/-! ### 5. Sandwiched Rényi Divergence -/

/-- The sandwiched Rényi divergence `D̂_p(ρ ‖ σ) = (p / (p - 1)) log ‖x‖_p` for `p > 1`, where
`ρ = σ^{(p - 1) / (2p)} x σ^{(p - 1) / (2p)}` with `x` in the Schatten `p`-class, taking `⊥`
when `‖x‖_p = 0` and `⊤` when no such factorization exists. -/
noncomputable def sandwichedRenyiDivergence (p : ℝ) (hp : 1 < p)
    (ρ σ : TraceClassEnd H) : EReal :=
  sInf {r : EReal | ∃ x : H →L[ℂ] H,
    ρ.toContinuousLinearMap =
      stateRpow σ ((p - 1) / (2 * p)) ∘L x ∘L stateRpow σ ((p - 1) / (2 * p)) ∧
    (schatten ℂ p hp.le).gauge x < ⊤ ∧
    r = if (schatten ℂ p hp.le).gauge x = 0 then (⊥ : EReal)
      else (((p / (p - 1)) * Real.log ((schatten ℂ p hp.le).gauge x).toReal : ℝ) : EReal)}

/-- Unfolding identity for `sandwichedRenyiDivergence`. -/
theorem sandwichedRenyiDivergence_def (p : ℝ) (hp : 1 < p) (ρ σ : TraceClassEnd H) :
    sandwichedRenyiDivergence p hp ρ σ =
      sInf {r : EReal | ∃ x : H →L[ℂ] H,
        ρ.toContinuousLinearMap =
          stateRpow σ ((p - 1) / (2 * p)) ∘L x ∘L stateRpow σ ((p - 1) / (2 * p)) ∧
        (schatten ℂ p hp.le).gauge x < ⊤ ∧
        r = if (schatten ℂ p hp.le).gauge x = 0 then (⊥ : EReal)
          else (((p / (p - 1)) *
            Real.log ((schatten ℂ p hp.le).gauge x).toReal : ℝ) : EReal)} := by rfl

/-- When the first argument is zero, the sandwiched Rényi divergence is `⊥` (`-∞`). -/
theorem sandwichedRenyiDivergence_zero_left {p : ℝ} (hp : 1 < p) (σ : TraceClassEnd H) :
    sandwichedRenyiDivergence p hp 0 σ = ⊥ := by
  rw [sandwichedRenyiDivergence_def, eq_bot_iff]
  refine sInf_le ⟨0, ?_, ?_, ?_⟩
  · simp
  · rw [TauCeti.OperatorIdealFamily.gauge_zero]; exact ENNReal.zero_lt_top
  · rw [TauCeti.OperatorIdealFamily.gauge_zero]; simp

private theorem stateRpow_injective_of_pos_lt_one {σ : TraceClassEnd H}
    (hσ : IsFaithfulDensityState σ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Function.Injective (stateRpow σ s) := by
  intro u v huv
  apply hσ.injective
  have h1 : (1 - s) + s = 1 := by ring
  have hcomp : stateRpow σ (1 - s) ∘L stateRpow σ s = σ.toContinuousLinearMap := by
    rw [← stateRpow_add hσ.isTraceClassPositive (sub_pos.mpr hs1) hs0, h1, stateRpow_def,
      CFC.rpow_one _ (isTraceClassPositive_iff_nonneg.1 hσ.isTraceClassPositive)]
  rw [← hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv]

private theorem stateRpow_denseRange_of_pos_lt_one {σ : TraceClassEnd H}
    (hσ : IsFaithfulDensityState σ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    DenseRange (stateRpow σ s) := by
  have hsa : IsSelfAdjoint (stateRpow σ s) :=
    isSelfAdjoint_stateRpow hσ.isTraceClassPositive hs0.le
  have hinj := stateRpow_injective_of_pos_lt_one hσ hs0 hs1
  have horth : (LinearMap.range (stateRpow σ s).toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hAy : stateRpow σ s y = 0 := by
      refine ext_inner_left ℂ fun x ↦ ?_
      rw [inner_zero_right]
      rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hsa
      calc ⟪x, stateRpow σ s y⟫_ℂ
          = ⟪x, ContinuousLinearMap.adjoint (stateRpow σ s) y⟫_ℂ := by rw [hsa]
        _ = ⟪stateRpow σ s x, y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ x y
        _ = 0 := hy (stateRpow σ s x) ⟨x, rfl⟩
    exact hinj (hAy.trans (map_zero _).symm)
  have horth_cl : (LinearMap.range (stateRpow σ s).toLinearMap).topologicalClosureᗮ = ⊥ :=
    le_bot_iff.mp ((Submodule.orthogonal_le (Submodule.le_topologicalClosure _)).trans horth.le)
  have hcl : (LinearMap.range (stateRpow σ s).toLinearMap).topologicalClosure = ⊤ := by
    have h1 := Submodule.orthogonal_orthogonal
      (LinearMap.range (stateRpow σ s).toLinearMap).topologicalClosure
    rw [horth_cl, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  intro x
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range, ← Submodule.topologicalClosure_coe, hcl]
  exact Submodule.mem_top

/-- When `σ` is a faithful density state and `ρ = σ^{(p-1)/(2p)} x σ^{(p-1)/(2p)}` with `x`
nonzero in the Schatten `p`-class (`‖x‖_p ≠ 0`), the sandwiched Rényi divergence evaluates uniquely
to `(p / (p - 1)) * log ‖x‖_p`. -/
theorem sandwichedRenyiDivergence_eq_of_eq {p : ℝ} (hp : 1 < p) {ρ σ : TraceClassEnd H}
    (hσ : IsFaithfulDensityState σ) {x : H →L[ℂ] H}
    (hfac : ρ.toContinuousLinearMap =
      stateRpow σ ((p - 1) / (2 * p)) ∘L x ∘L stateRpow σ ((p - 1) / (2 * p)))
    (hx : (schatten ℂ p hp.le).gauge x < ⊤)
    (hx0 : (schatten ℂ p hp.le).gauge x ≠ 0) :
    sandwichedRenyiDivergence p hp ρ σ =
      (((p / (p - 1)) * Real.log ((schatten ℂ p hp.le).gauge x).toReal : ℝ) : EReal) := by
  have hs0 : 0 < (p - 1) / (2 * p) := div_pos (sub_pos.mpr hp) (by linarith)
  have hs1 : (p - 1) / (2 * p) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hinj := stateRpow_injective_of_pos_lt_one hσ hs0 hs1
  have hdense := stateRpow_denseRange_of_pos_lt_one hσ hs0 hs1
  have hset : {r : EReal | ∃ y : H →L[ℂ] H,
      ρ.toContinuousLinearMap =
        stateRpow σ ((p - 1) / (2 * p)) ∘L y ∘L stateRpow σ ((p - 1) / (2 * p)) ∧
      (schatten ℂ p hp.le).gauge y < ⊤ ∧
      r = if (schatten ℂ p hp.le).gauge y = 0 then (⊥ : EReal)
        else (((p / (p - 1)) * Real.log ((schatten ℂ p hp.le).gauge y).toReal : ℝ) : EReal)} =
      {(((p / (p - 1)) * Real.log ((schatten ℂ p hp.le).gauge x).toReal : ℝ) : EReal)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy_fac, _, rfl⟩
      have hxy : y = x := by
        have hcomp : y ∘L stateRpow σ ((p - 1) / (2 * p)) =
            x ∘L stateRpow σ ((p - 1) / (2 * p)) := by
          ext v
          apply hinj
          have h := congrArg (fun f : H →L[ℂ] H ↦ f v) (hy_fac.symm.trans hfac)
          simpa [ContinuousLinearMap.comp_apply] using h
        exact DFunLike.coe_injective <| hdense.equalizer y.continuous x.continuous
          (funext fun v ↦ congrArg (fun f : H →L[ℂ] H ↦ f v) hcomp)
      rw [hxy]
      split_ifs with h0
      · exact absurd h0 hx0
      · rfl
    · rintro rfl
      refine ⟨x, hfac, hx, ?_⟩
      split_ifs with h0
      · exact absurd h0 hx0
      · rfl
  rw [sandwichedRenyiDivergence_def, hset, csInf_singleton]

/-- The sandwiched Rényi divergence of a faithful density state with itself vanishes. -/
theorem sandwichedRenyiDivergence_self {p : ℝ} (hp : 1 < p) {σ : TraceClassEnd H}
    (hσ : IsFaithfulDensityState σ) : sandwichedRenyiDivergence p hp σ σ = 0 := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < (p - 1) / (2 * p) := div_pos (sub_pos.mpr hp) (by linarith)
  have hq0 : 0 < 1 / p := div_pos one_pos hp0
  have hfac : σ.toContinuousLinearMap =
      stateRpow σ ((p - 1) / (2 * p)) ∘L stateRpow σ (1 / p) ∘L
        stateRpow σ ((p - 1) / (2 * p)) := by
    rw [← stateRpow_add hσ.isTraceClassPositive hq0 hs0,
      ← stateRpow_add hσ.isTraceClassPositive hs0 (add_pos hq0 hs0)]
    have hexp : (p - 1) / (2 * p) + (1 / p + (p - 1) / (2 * p)) = 1 := by
      field_simp; ring
    rw [hexp, stateRpow_def,
      CFC.rpow_one _ (isTraceClassPositive_iff_nonneg.1 hσ.isTraceClassPositive)]
  have hcompact : IsCompactOperator σ.toContinuousLinearMap := by
    refine σ.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top ?_
    simpa [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using σ.mem_finiteSubmodule
  have hgauge : (schatten ℂ p hp.le).gauge (stateRpow σ (1 / p)) = 1 := by
    have hnonneg : 0 ≤ σ.toContinuousLinearMap :=
      isTraceClassPositive_iff_nonneg.1 hσ.isTraceClassPositive
    rw [stateRpow_def, ContinuousLinearMap.gauge_schatten_rpow_of_isCompact_nonneg
      hnonneg hcompact (r := 1 / p) (s := p) hq0 hp.le (by field_simp; exact le_rfl)]
    have hmul : (1 / p) * p = 1 := by field_simp
    have hsch : schatten.{0, u, u} ℂ ((1 / p) * p) (by rw [hmul]) = traceClass.{0, u, u} ℂ := by
      rw [← schatten_one]
      congr 1
    rw [hsch, ← operatorGauge_apply, ← OperatorGauge.Carrier.enorm_eq_gauge]
    have hnorm1 : ‖σ‖ₑ = 1 := by
      rw [← ofReal_norm, hσ.isDensityState.norm_eq_one, ENNReal.ofReal_one]
    rw [hnorm1, ENNReal.one_rpow]
  rw [sandwichedRenyiDivergence_eq_of_eq hp hσ hfac (by rw [hgauge]; exact ENNReal.one_lt_top)
    (by rw [hgauge]; exact one_ne_zero), hgauge]
  simp

/-! ### 6. Non-Degenerate Witness on `EuclideanSpace ℂ (Fin 2)` -/

private def idContractionSemigroup (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TauCeti.Semigroups.ContractionSemigroup E where
  toFun _ := ContinuousLinearMap.id ℝ E
  map_zero' := rfl
  map_add' _ _ := rfl
  continuousAt_zero' _ := continuousAt_const
  contracting _ := ContinuousLinearMap.norm_id_le

/-- Non-degenerate joint witness on `EuclideanSpace ℂ (Fin 2)` showing that faithful density
states, quantum Markov semigroups, KMS-symmetric semigroups, mixing times, noncommutative
weighted `L^p` norms, and sandwiched Rényi divergences are jointly inhabited. -/
private theorem exists_quantumMixing_euclidFinTwo_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
    ∃ (ω : TraceClassEnd (EuclideanSpace ℂ (Fin 2)))
      (hω : IsFaithfulDensityState ω)
      (Φ : TauCeti.Semigroups.StronglyContinuousSemigroup
        (TraceClassEnd (EuclideanSpace ℂ (Fin 2))))
      (S : TauCeti.Semigroups.ContractionSemigroup
        (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))),
      IsQuantumMarkovSemigroup Φ ∧
      IsKMSSymmetricSemigroup ω hω.isTraceClassPositive Φ S ∧
      mixingTime Φ ω {ω} 0 = 0 ∧
      noncommLpNorm ω 1 le_rfl (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) = 1 ∧
      sandwichedRenyiDivergence 2 one_lt_two ω ω = 0 := by
  obtain ⟨hnt, _, _, _, _, ω, hω, _⟩ :=
    exists_isGibbsTraceClass_and_isFaithfulDensityState
  let S := idContractionSemigroup (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2)))
  let Φc := idContractionSemigroup (TraceClassEnd (EuclideanSpace ℂ (Fin 2)))
  let Φ := Φc.toStronglyContinuousSemigroup
  have hQMS : IsQuantumMarkovSemigroup Φ :=
    fun _ ↦ ⟨ContinuousLinearMap.id ℂ _, rfl, isTraceClassCPTP_id⟩
  have hKMS : IsKMSSymmetricSemigroup ω hω.isTraceClassPositive Φ S :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hmix : mixingTime Φ ω {ω} 0 = 0 :=
    mixingTime_eq_zero_of_forall fun ρ hρ ↦ by
      rw [Set.mem_singleton_iff.mp hρ, sub_self, norm_zero]
  have hlp : noncommLpNorm ω 1 le_rfl (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) = 1 :=
    noncommLpNorm_one_id_of_isDensityState hω.isDensityState
  have hrenyi : sandwichedRenyiDivergence 2 one_lt_two ω ω = 0 :=
    sandwichedRenyiDivergence_self one_lt_two hω
  exact ⟨hnt, ω, hω, Φ, S, hQMS, hKMS, hmix, hlp, hrenyi⟩

end

end PaperLib.OperatorIdeal
