module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Classical-Quantum Channels, Donald's Identity, Holevo Capacity, Quantum KKT, and Minimax

Foundations of classical-quantum (CQ) channel capacity (Holevo–Schumacher–Westmoreland single-letter
formula `InformationTheory.cqChannelCapacity`) over finite-dimensional matrix algebras
`Matrix d d 𝕜` (`[RCLike 𝕜]`):

1. **Entropy continuity and CQ ensemble geometry**: continuity of `Matrix.vonNeumannEntropy` on
   Hermitian and density matrices via `TauCeti.continuousOn_matrix_cfc`, ensemble output
   `InformationTheory.cqChannelOutput`, density-matrix closure, and kernel inclusion
   `InformationTheory.ker_cqChannelOutput_le_iff`.
2. **Holevo information and Donald's identity**: `InformationTheory.holevoInfo`, upper bounds by
   output von Neumann entropy and input Shannon entropy, Donald's identity
   (`InformationTheory.holevoInfo_add_relativeEntropy_eq` and `EReal` form), relative-entropy sum
   representation `InformationTheory.holevoInfo_eq_sum_relativeEntropy`, quantum Jensen–Shannon
   concavity defect, and zero-Holevo characterization.
3. **Holevo capacity, output uniqueness, quantum KKT, minimax radius, and witnesses**:
   `InformationTheory.cqChannelCapacity`, attainment via simplex compactness and entropy continuity,
   uniqueness of the optimal output density matrix across maximizers, quantum KKT characterization
   `InformationTheory.holevoInfo_isMax_iff_kkt` via support compression and
   `Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn`, quantum minimax duality
   `InformationTheory.cqChannelCapacity_eq_iInf_iSup_relativeEntropy`, and explicit qubit witnesses
   `exists_noncommuting_cqChannel_capacity_witness`,
   `exists_cqChannel_kkt_kernel_violation_witness`, and
   `exists_cqChannel_boundary_support_witness`.

## Main declarations

- `InformationTheory.continuousOn_vonNeumannEntropy_isHermitian`,
  `InformationTheory.continuousOn_vonNeumannEntropy_isDensityMatrix`,
  `InformationTheory.cqChannelOutput`, `InformationTheory.isDensityMatrix_cqChannelOutput`,
  `InformationTheory.ker_cqChannelOutput_le_iff`.
- `InformationTheory.holevoInfo`, `InformationTheory.holevoInfo_nonneg`,
  `InformationTheory.holevoInfo_le_vonNeumannEntropy`,
  `InformationTheory.holevoInfo_le_pmfShannonEntropyReal`,
  `InformationTheory.holevoInfo_add_relativeEntropy_eq`,
  `InformationTheory.coe_holevoInfo_add_relativeEntropy_eq`,
  `InformationTheory.holevoInfo_eq_sum_relativeEntropy`,
  `InformationTheory.holevoInfo_mix_sub_eq`, `InformationTheory.add_mul_holevoInfo_le_mix`,
  `InformationTheory.holevoInfo_eq_zero_iff`.
- `InformationTheory.cqChannelCapacity`, `InformationTheory.exists_isMax_holevoInfo`,
  `InformationTheory.cqChannelOutput_eq_of_isMax_holevoInfo`,
  `InformationTheory.holevoInfo_isMax_iff_kkt`,
  `InformationTheory.cqChannelCapacity_eq_iInf_iSup_relativeEntropy`,
  `InformationTheory.eq_cqChannelOutput_of_iSup_relativeEntropy_le`,
  `InformationTheory.exists_noncommuting_cqChannel_capacity_witness`,
  `InformationTheory.exists_cqChannel_kkt_kernel_violation_witness`,
  `InformationTheory.exists_cqChannel_boundary_support_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace InformationTheory

section ContinuityAndKer

variable {𝕜 d X : Type*} [RCLike 𝕜]

/-- The von Neumann entropy `Matrix.vonNeumannEntropy` is continuous on the set of Hermitian
matrices `{A : Matrix d d 𝕜 | A.IsHermitian}` under the entrywise matrix topology. -/
theorem continuousOn_vonNeumannEntropy_isHermitian [Fintype d] [DecidableEq d] :
    ContinuousOn (Matrix.vonNeumannEntropy (𝕜 := 𝕜) (n := d))
      {A : Matrix d d 𝕜 | A.IsHermitian} := by
  have htrace : Continuous (fun M : Matrix d d 𝕜 ↦ RCLike.re M.trace) :=
    RCLike.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp (continuous_apply i))
  have hcfc := TauCeti.continuousOn_matrix_cfc (𝕜 := 𝕜) (n := d) Real.continuous_negMulLog
  simpa only [Function.comp_def, ← Matrix.vonNeumannEntropy_def] using
    htrace.comp_continuousOn hcfc

/-- The von Neumann entropy `Matrix.vonNeumannEntropy` is continuous on the set of density
matrices `{ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix}`. -/
theorem continuousOn_vonNeumannEntropy_isDensityMatrix [Fintype d] [DecidableEq d] :
    ContinuousOn (Matrix.vonNeumannEntropy (𝕜 := 𝕜) (n := d))
      {ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix} :=
  continuousOn_vonNeumannEntropy_isHermitian.mono fun _ h ↦ h.isHermitian

/-- Ensemble average output state `∑ x, p(x) • ρ(x)` of a classical-quantum channel
`ρ : X → Matrix d d 𝕜` driven by real weights `p : X → ℝ`. -/
def cqChannelOutput [Fintype X] (p : X → ℝ) (ρ : X → Matrix d d 𝕜) : Matrix d d 𝕜 :=
  ∑ x : X, p x • ρ x

/-- Definitional unfolding of `cqChannelOutput`. -/
theorem cqChannelOutput_def [Fintype X] (p : X → ℝ) (ρ : X → Matrix d d 𝕜) :
    cqChannelOutput p ρ = ∑ x : X, p x • ρ x := by rfl

/-- Linearity of `cqChannelOutput · ρ` under affine combinations `a • p + b • q`. -/
theorem cqChannelOutput_smul_add_smul [Fintype X] (a b : ℝ) (p q : X → ℝ)
    (ρ : X → Matrix d d 𝕜) :
    cqChannelOutput (a • p + b • q) ρ = a • cqChannelOutput p ρ + b • cqChannelOutput q ρ := by
  simp only [cqChannelOutput_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

/-- Evaluation of `cqChannelOutput` on a Dirac point mass `Pi.single x₀ 1`. -/
@[simp]
theorem cqChannelOutput_pi_single [Fintype X] [DecidableEq X] (x₀ : X)
    (ρ : X → Matrix d d 𝕜) : cqChannelOutput (Pi.single x₀ (1 : ℝ)) ρ = ρ x₀ := by
  rw [cqChannelOutput_def, Finset.sum_eq_single x₀]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact (h (Finset.mem_univ x₀)).elim

/-- A convex combination of positive semidefinite matrices under nonnegative weights `p` is
positive semidefinite. -/
theorem posSemidef_cqChannelOutput [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) :
    (cqChannelOutput p ρ).PosSemidef :=
  posSemidef_sum Finset.univ fun x _ ↦ (hρ x).smul (hp x)

/-- Trace of `cqChannelOutput p ρ` when each `ρ x` has unit trace. -/
theorem trace_cqChannelOutput [Fintype d] [Fintype X] (p : X → ℝ) {ρ : X → Matrix d d 𝕜}
    (htr : ∀ x, (ρ x).trace = 1) :
    (cqChannelOutput p ρ).trace = ((∑ x : X, p x : ℝ) : 𝕜) := by
  rw [cqChannelOutput_def, trace_sum]
  simp only [trace_smul, htr, RCLike.real_smul_eq_coe_mul, mul_one, map_sum]

/-- The ensemble average `cqChannelOutput p ρ` of density matrices under a probability
distribution `p` is a density matrix. -/
theorem isDensityMatrix_cqChannelOutput [Fintype d] [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqChannelOutput p ρ).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨posSemidef_cqChannelOutput hp.nonneg fun x ↦ (hρ x).posSemidef, ?_⟩
  rw [trace_cqChannelOutput p fun x ↦ (hρ x).trace, hp.sum_eq_one, RCLike.ofReal_one]

private lemma ker_le_of_smul_sub_posSemidef [Fintype d] {σ A B : Matrix d d 𝕜} {c : ℝ}
    (hc : 0 < c) (hA : A.PosSemidef) (hB : B.PosSemidef) (hσ : σ = c • A + B) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker A.mulVecLin := fun v hv ↦ by
  have h0 := PosSemidef.mulVec_eq_zero_of_posSemidef_sub (hA.smul hc.le)
    (by rw [hσ, add_sub_cancel_left]; exact hB) (LinearMap.mem_ker.mp hv)
  rw [smul_mulVec, smul_eq_zero] at h0
  exact LinearMap.mem_ker.mpr (by rw [mulVecLin_apply]; exact h0.resolve_left hc.ne')

/-- Kernel characterization of `cqChannelOutput p ρ`: a vector `v` lies in
`ker (cqChannelOutput p ρ)` iff it lies in `ker (ρ x)` for every active `x` (`p x ≠ 0`). -/
theorem mem_ker_cqChannelOutput_iff [Fintype d] [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) (v : d → 𝕜) :
    v ∈ LinearMap.ker (cqChannelOutput p ρ).mulVecLin ↔
      ∀ x : X, p x ≠ 0 → v ∈ LinearMap.ker (ρ x).mulVecLin := by
  classical
  refine ⟨fun hv x hx ↦ ?_, fun hall ↦ ?_⟩
  · refine ker_le_of_smul_sub_posSemidef (lt_of_le_of_ne (hp x) (Ne.symm hx)) (hρ x)
      (posSemidef_sum (Finset.univ.erase x) fun y _ ↦ (hρ y).smul (hp y)) ?_ hv
    rw [cqChannelOutput_def, ← Finset.add_sum_erase Finset.univ (fun y ↦ p y • ρ y)
      (Finset.mem_univ x)]
  · rw [LinearMap.mem_ker, mulVecLin_apply, cqChannelOutput_def, sum_mulVec]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hvx := LinearMap.mem_ker.mp (hall x hpx)
      rw [mulVecLin_apply] at hvx
      rw [smul_mulVec]
      simp [hvx]

/-- Kernel inclusion at the ensemble output: every active state `ρ x` (`p x ≠ 0`) has
`ker (cqChannelOutput p ρ) ≤ ker (ρ x)`. -/
theorem ker_cqChannelOutput_le_of_ne_zero [Fintype d] [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) {x : X} (hx : p x ≠ 0) :
    LinearMap.ker (cqChannelOutput p ρ).mulVecLin ≤ LinearMap.ker (ρ x).mulVecLin :=
  fun v hv ↦ (mem_ker_cqChannelOutput_iff hp hρ v).1 hv x hx

/-- Kernel inclusion equivalence for a reference matrix `σ`: `ker σ ≤ ker (cqChannelOutput p ρ)` iff
`ker σ ≤ ker (ρ x)` for all active symbols `x` with `p x ≠ 0`. -/
theorem ker_cqChannelOutput_le_iff [Fintype d] [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) (σ : Matrix d d 𝕜) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (cqChannelOutput p ρ).mulVecLin ↔
      ∀ x : X, p x ≠ 0 → LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (ρ x).mulVecLin := by
  refine ⟨fun h x hx ↦ h.trans (ker_cqChannelOutput_le_of_ne_zero hp hρ hx), fun hall v hv ↦ ?_⟩
  exact (mem_ker_cqChannelOutput_iff hp hρ v).2 fun x hx ↦ hall x hx hv

end ContinuityAndKer

section HolevoAndDonald

variable {𝕜 d X : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Holevo information `χ(p, ρ) = S(∑ x, p(x) ρ(x)) - ∑ x, p(x) S(ρ(x))` of an ensemble
`(p, ρ)`. -/
def holevoInfo [Fintype X] (p : X → ℝ) (ρ : X → Matrix d d 𝕜) : ℝ :=
  (cqChannelOutput p ρ).vonNeumannEntropy - ∑ x : X, p x * (ρ x).vonNeumannEntropy

/-- Definitional unfolding of `holevoInfo`. -/
theorem holevoInfo_def [Fintype X] (p : X → ℝ) (ρ : X → Matrix d d 𝕜) :
    holevoInfo p ρ =
      (cqChannelOutput p ρ).vonNeumannEntropy - ∑ x : X, p x * (ρ x).vonNeumannEntropy := by rfl

/-- Holevo information is nonnegative for any probability distribution `p` and positive
semidefinite signal states `ρ x`. -/
theorem holevoInfo_nonneg [Fintype X] {p : X → ℝ} (hp : IsProbDist p) {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).PosSemidef) : 0 ≤ holevoInfo p ρ := by
  rw [holevoInfo_def, sub_nonneg, cqChannelOutput_def]
  exact sum_mul_vonNeumannEntropy_le Finset.univ (fun x _ ↦ hp.nonneg x) hp.sum_eq_one
    (fun x _ ↦ hρ x)

/-- Holevo information vanishes on any Dirac point mass `Pi.single x₀ 1`. -/
@[simp]
theorem holevoInfo_pi_single [Fintype X] [DecidableEq X] (x₀ : X) (ρ : X → Matrix d d 𝕜) :
    holevoInfo (Pi.single x₀ (1 : ℝ)) ρ = 0 := by
  rw [holevoInfo_def, cqChannelOutput_pi_single, Finset.sum_eq_single x₀]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact (h (Finset.mem_univ x₀)).elim

/-- Holevo information is bounded above by the output von Neumann entropy `S(∑ x, p(x) ρ(x))`. -/
theorem holevoInfo_le_vonNeumannEntropy [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoInfo p ρ ≤ (cqChannelOutput p ρ).vonNeumannEntropy := by
  rw [holevoInfo_def]
  have hnn : 0 ≤ ∑ x : X, p x * (ρ x).vonNeumannEntropy :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hρ x).vonNeumannEntropy_nonneg
  linarith

/-- Holevo information is bounded above by the input Shannon entropy
`∑ x, Real.negMulLog (p x)`. -/
theorem holevoInfo_le_sum_negMulLog [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoInfo p ρ ≤ ∑ x : X, Real.negMulLog (p x) := by
  rw [holevoInfo_def, cqChannelOutput_def]
  have hup := vonNeumannEntropy_sum_smul_le Finset.univ (fun x _ ↦ hp.nonneg x)
    (fun x _ ↦ (hρ x).posSemidef) (ρ := ρ)
  have hsum : (∑ x : X, (p x * (ρ x).vonNeumannEntropy +
      Real.negMulLog (p x) * RCLike.re (ρ x).trace)) =
      (∑ x : X, p x * (ρ x).vonNeumannEntropy) + ∑ x : X, Real.negMulLog (p x) := by
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(hρ x).re_trace, mul_one]
  linarith

/-- Holevo information is bounded above by the input PMF Shannon entropy
`pmfShannonEntropyReal hp.toPMF`. -/
theorem holevoInfo_le_pmfShannonEntropyReal [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoInfo p ρ ≤ pmfShannonEntropyReal hp.toPMF := by
  refine (holevoInfo_le_sum_negMulLog hp hρ).trans_eq ?_
  rw [pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp.toReal_toPMF_apply]

/-- Holevo information is bounded above by `Real.log (Fintype.card d)`. -/
theorem holevoInfo_le_log_card [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoInfo p ρ ≤ Real.log (Fintype.card d) :=
  (holevoInfo_le_vonNeumannEntropy hp hρ).trans
    (isDensityMatrix_cqChannelOutput hp hρ).vonNeumannEntropy_le_log_card

/-- Holevo information is bounded above by `Real.log (Fintype.card X)`. -/
theorem holevoInfo_le_log_card_input [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoInfo p ρ ≤ Real.log (Fintype.card X) :=
  (holevoInfo_le_pmfShannonEntropyReal hp hρ).trans (pmfShannonEntropyReal_le_log_card _)

/-- **Donald's identity (finite support-domination form)**: when `ker σ ≤ ker (cqChannelOutput p ρ)`
and `σ` is Hermitian,
`χ(p, ρ) + D(p̄ ‖ σ) = ∑ x, p(x) D(ρ(x) ‖ σ)` in `ℝ`. -/
theorem holevoInfo_add_relativeEntropy_eq [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) {σ : Matrix d d 𝕜}
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (cqChannelOutput p ρ).mulVecLin) :
    ((holevoInfo p ρ : ℝ) : EReal) + relativeEntropy (cqChannelOutput p ρ) σ =
      ∑ x : X, (p x : EReal) * relativeEntropy (ρ x) σ := by
  have hker_x := (ker_cqChannelOutput_le_iff hp hρ σ).1 hker
  have hbar_psd : (cqChannelOutput p ρ).PosSemidef := posSemidef_cqChannelOutput hp hρ
  rw [hbar_psd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker]
  have hterm : ∀ x : X, (p x : EReal) * relativeEntropy (ρ x) σ =
      ((p x * (-(ρ x).vonNeumannEntropy - RCLike.re (ρ x * cfc Real.log σ).trace) : ℝ) :
        EReal) := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx]
    · rw [(hρ x).1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hker_x x hpx),
        ← EReal.coe_mul]
  simp_rw [hterm]
  rw [← EReal.coe_add, ← EReal.coe_finsetSum, EReal.coe_eq_coe_iff]
  have hlog : RCLike.re (cqChannelOutput p ρ * cfc Real.log σ).trace =
      ∑ x : X, p x * RCLike.re (ρ x * cfc Real.log σ).trace := by
    rw [cqChannelOutput_def, Finset.sum_mul, trace_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_mul_assoc, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  rw [hlog, holevoInfo_def]
  simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

private lemma relativeEntropy_ne_bot_of_posSemidef {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : relativeEntropy A B ≠ ⊥ := by
  have hklein := hA.re_trace_sub_trace_le_relativeEntropy hB
  intro hbot
  rw [hbot] at hklein
  exact EReal.coe_ne_bot _ (le_antisymm hklein bot_le)

/-- **Donald's identity (unconditional `EReal` form)**: for any nonnegative weights `p`, positive
semidefinite states `ρ x`, and positive semidefinite reference `σ`,
`(χ(p, ρ) : EReal) + D(p̄ ‖ σ) = ∑ x, p(x) D(ρ(x) ‖ σ)`. -/
theorem coe_holevoInfo_add_relativeEntropy_eq [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) {σ : Matrix d d 𝕜}
    (hσ : σ.PosSemidef) :
    ((holevoInfo p ρ : ℝ) : EReal) + relativeEntropy (cqChannelOutput p ρ) σ =
      ∑ x : X, (p x : EReal) * relativeEntropy (ρ x) σ := by
  classical
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (cqChannelOutput p ρ).mulVecLin
  · exact holevoInfo_add_relativeEntropy_eq hp hρ hker
  · rw [relativeEntropy_of_not_ker_le hker, EReal.coe_add_top]
    have hnot : ¬ ∀ x : X, p x ≠ 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (ρ x).mulVecLin := by
      rwa [← ker_cqChannelOutput_le_iff hp hρ σ]
    push Not at hnot
    obtain ⟨x₀, hx₀, hx₀_not⟩ := hnot
    have hx₀_top : (p x₀ : EReal) * relativeEntropy (ρ x₀) σ = ⊤ := by
      rw [relativeEntropy_of_not_ker_le hx₀_not,
        EReal.coe_mul_top_of_pos (lt_of_le_of_ne (hp x₀) (Ne.symm hx₀))]
    have hnot_bot : ∀ x : X, (p x : EReal) * relativeEntropy (ρ x) σ ≠ ⊥ := fun x ↦ by
      by_cases hpx : p x = 0
      · simp [hpx]
      · rw [EReal.mul_ne_bot]
        exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (relativeEntropy_ne_bot_of_posSemidef (hρ x) hσ),
          Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (hp x))⟩
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), hx₀_top]
    exact EReal.top_add_of_ne_bot <| Finset.sum_induction _ (· ≠ ⊥)
      (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp) fun x _ ↦ hnot_bot x

/-- **Relative-entropy sum formula for Holevo information**:
`(χ(p, ρ) : EReal) = ∑ x, p(x) D(ρ(x) ‖ p̄)` and `χ(p, ρ) = ∑ x, p(x) (D(ρ(x) ‖ p̄)).toReal`. -/
theorem holevoInfo_eq_sum_relativeEntropy [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) :
    ((holevoInfo p ρ : ℝ) : EReal) =
      ∑ x : X, (p x : EReal) * relativeEntropy (ρ x) (cqChannelOutput p ρ) := by
  simpa only [relativeEntropy_self, add_zero] using
    holevoInfo_add_relativeEntropy_eq hp hρ (σ := cqChannelOutput p ρ) le_rfl

/-- Real-valued relative-entropy sum formula for Holevo information. -/
theorem holevoInfo_eq_sum_toReal_relativeEntropy [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) :
    holevoInfo p ρ = ∑ x : X, p x * (relativeEntropy (ρ x) (cqChannelOutput p ρ)).toReal := by
  have h := holevoInfo_eq_sum_relativeEntropy hp hρ
  have hcoe : (∑ x : X, (p x : EReal) * relativeEntropy (ρ x) (cqChannelOutput p ρ)) =
      ((∑ x : X, p x * (relativeEntropy (ρ x) (cqChannelOutput p ρ)).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hne_top : relativeEntropy (ρ x) (cqChannelOutput p ρ) ≠ ⊤ := by
        rw [ne_eq, relativeEntropy_eq_top_iff, not_not]
        exact ker_cqChannelOutput_le_of_ne_zero hp hρ hpx
      have hrx := EReal.coe_toReal hne_top
        (relativeEntropy_ne_bot_of_posSemidef (hρ x) (posSemidef_cqChannelOutput hp hρ))
      conv_lhs => rw [← hrx, ← EReal.coe_mul]
  exact EReal.coe_eq_coe_iff.1 (h.trans hcoe)

/-- **Quantum Jensen–Shannon concavity defect identity** for Holevo information: for `a, b > 0`
and `pₘ = a • p₁ + b • p₂` (`p₁, p₂ ≥ 0`),
`χ(pₘ, ρ) - (a χ(p₁, ρ) + b χ(p₂, ρ)) = a D(p₁ρ ‖ pₘρ) + b D(p₂ρ ‖ pₘρ)`. -/
theorem holevoInfo_mix_sub_eq [Fintype X] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p₁ p₂ : X → ℝ} (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x) {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).PosSemidef) :
    holevoInfo (a • p₁ + b • p₂) ρ - (a * holevoInfo p₁ ρ + b * holevoInfo p₂ ρ) =
      a * (relativeEntropy (cqChannelOutput p₁ ρ)
        (cqChannelOutput (a • p₁ + b • p₂) ρ)).toReal +
      b * (relativeEntropy (cqChannelOutput p₂ ρ)
        (cqChannelOutput (a • p₁ + b • p₂) ρ)).toReal := by
  set pm := a • p₁ + b • p₂; set σ := cqChannelOutput pm ρ
  have hpm_nn : ∀ x, 0 ≤ pm x := fun x ↦
    add_nonneg (mul_nonneg ha.le (hp₁ x)) (mul_nonneg hb.le (hp₂ x))
  have hσ_psd : σ.PosSemidef := posSemidef_cqChannelOutput hpm_nn hρ
  have hker₁ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (cqChannelOutput p₁ ρ).mulVecLin :=
    ker_le_of_smul_sub_posSemidef ha (posSemidef_cqChannelOutput hp₁ hρ)
      ((posSemidef_cqChannelOutput hp₂ hρ).smul hb.le)
      (by dsimp only [σ, pm]; rw [cqChannelOutput_smul_add_smul])
  have hker₂ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (cqChannelOutput p₂ ρ).mulVecLin :=
    ker_le_of_smul_sub_posSemidef hb (posSemidef_cqChannelOutput hp₂ hρ)
      ((posSemidef_cqChannelOutput hp₁ hρ).smul ha.le)
      (by dsimp only [σ, pm]; rw [cqChannelOutput_smul_add_smul, add_comm])
  have hcomb : (a : EReal) * (((holevoInfo p₁ ρ : ℝ) : EReal) +
        relativeEntropy (cqChannelOutput p₁ ρ) σ) +
      (b : EReal) * (((holevoInfo p₂ ρ : ℝ) : EReal) +
        relativeEntropy (cqChannelOutput p₂ ρ) σ) = ((holevoInfo pm ρ : ℝ) : EReal) := by
    rw [holevoInfo_add_relativeEntropy_eq hp₁ hρ hker₁,
      holevoInfo_add_relativeEntropy_eq hp₂ hρ hker₂, holevoInfo_eq_sum_relativeEntropy hpm_nn hρ,
      EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha.le) (EReal.coe_ne_top _),
      EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hb.le) (EReal.coe_ne_top _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hrx_top : relativeEntropy (ρ x) σ = ⊤
    · have hpm0 : pm x = 0 := by
        by_contra hne
        exact relativeEntropy_eq_top_iff.1 hrx_top (ker_cqChannelOutput_le_of_ne_zero hpm_nn hρ hne)
      have hp₁0 : p₁ x = 0 := by nlinarith [hp₁ x, hp₂ x, show pm x = a * p₁ x + b * p₂ x from rfl]
      have hp₂0 : p₂ x = 0 := by nlinarith [hp₁ x, hp₂ x, show pm x = a * p₁ x + b * p₂ x from rfl]
      simp [hpm0, hp₁0, hp₂0]
    · rw [← EReal.coe_toReal hrx_top (relativeEntropy_ne_bot_of_posSemidef (hρ x) hσ_psd),
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      dsimp only [pm]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hne₁_top : relativeEntropy (cqChannelOutput p₁ ρ) σ ≠ ⊤ := by
    rw [ne_eq, relativeEntropy_eq_top_iff, not_not]; exact hker₁
  have hne₂_top : relativeEntropy (cqChannelOutput p₂ ρ) σ ≠ ⊤ := by
    rw [ne_eq, relativeEntropy_eq_top_iff, not_not]; exact hker₂
  rw [← EReal.coe_toReal hne₁_top
      (relativeEntropy_ne_bot_of_posSemidef (posSemidef_cqChannelOutput hp₁ hρ) hσ_psd),
    ← EReal.coe_toReal hne₂_top
      (relativeEntropy_ne_bot_of_posSemidef (posSemidef_cqChannelOutput hp₂ hρ) hσ_psd),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hcomb
  linarith

/-- **Concavity of Holevo information** in the input probability distribution `p`. -/
theorem add_mul_holevoInfo_le_mix [Fintype X] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {p₁ p₂ : X → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    a * holevoInfo p₁ ρ + b * holevoInfo p₂ ρ ≤ holevoInfo (a • p₁ + b • p₂) ρ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hgap := holevoInfo_mix_sub_eq ha_pos hb_pos hp₁.nonneg hp₂.nonneg fun x ↦ (hρ x).posSemidef
  have hpm : IsProbDist (a • p₁ + b • p₂) := isProbDist_iff.2
    ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp₁.nonneg x)) (mul_nonneg hb (hp₂.nonneg x)),
     by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp₁.sum_eq_one, hp₂.sum_eq_one, hab]⟩
  have hdm_m := isDensityMatrix_cqChannelOutput hpm hρ
  have hnn₁ :=
    EReal.toReal_nonneg ((isDensityMatrix_cqChannelOutput hp₁ hρ).relativeEntropy_nonneg hdm_m)
  have hnn₂ :=
    EReal.toReal_nonneg ((isDensityMatrix_cqChannelOutput hp₂ hρ).relativeEntropy_nonneg hdm_m)
  nlinarith

/-- Holevo information `χ(p, ρ)` vanishes if and only if every active signal state
`ρ x` (`p x ≠ 0`) equals the ensemble output `cqChannelOutput p ρ`. -/
theorem holevoInfo_eq_zero_iff [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoInfo p ρ = 0 ↔ ∀ x : X, p x ≠ 0 → ρ x = cqChannelOutput p ρ := by
  have hsum := holevoInfo_eq_sum_toReal_relativeEntropy hp.nonneg fun x ↦ (hρ x).posSemidef
  have hdm_out := isDensityMatrix_cqChannelOutput hp hρ
  have hnn : ∀ x : X, 0 ≤ p x * (relativeEntropy (ρ x) (cqChannelOutput p ρ)).toReal := fun x ↦
    mul_nonneg (hp.nonneg x) (EReal.toReal_nonneg ((hρ x).relativeEntropy_nonneg hdm_out))
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hnn x]
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · have htr0 := (mul_eq_zero.mp (h x (Finset.mem_univ x))).resolve_left hx
    have hne_top : relativeEntropy (ρ x) (cqChannelOutput p ρ) ≠ ⊤ := by
      rw [ne_eq, relativeEntropy_eq_top_iff, not_not]
      exact ker_cqChannelOutput_le_of_ne_zero hp.nonneg (fun y ↦ (hρ y).posSemidef) hx
    have hrel0 : relativeEntropy (ρ x) (cqChannelOutput p ρ) = 0 := by
      rw [← EReal.coe_toReal hne_top
        (relativeEntropy_ne_bot_of_posSemidef (hρ x).posSemidef hdm_out.posSemidef),
        htr0, EReal.coe_zero]
    exact ((hρ x).relativeEntropy_eq_zero_iff hdm_out).1 hrel0
  · by_cases hpx : p x = 0
    · simp [hpx]
    · rw [h x hpx, relativeEntropy_self]; simp

end HolevoAndDonald

section HolevoCapacityKKTMinimax

variable {𝕜 d X : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Holevo–Schumacher–Westmoreland single-letter classical-quantum channel capacity
`χ*(ρ) = sup_{p : IsProbDist} χ(p, ρ)`. -/
def cqChannelCapacity [Fintype X] (ρ : X → Matrix d d 𝕜) : ℝ :=
  ⨆ p : {p : X → ℝ // IsProbDist p}, holevoInfo p.1 ρ

/-- Definitional unfolding of `cqChannelCapacity`. -/
theorem cqChannelCapacity_def [Fintype X] (ρ : X → Matrix d d 𝕜) :
    cqChannelCapacity ρ = ⨆ p : {p : X → ℝ // IsProbDist p}, holevoInfo p.1 ρ := by rfl

/-- The range of `p ↦ holevoInfo p.1 ρ` is bounded above by `Real.log (Fintype.card d)`. -/
theorem bddAbove_range_holevoInfo [Fintype X] {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    BddAbove (Set.range fun p : {p : X → ℝ // IsProbDist p} ↦ holevoInfo p.1 ρ) :=
  ⟨Real.log (Fintype.card d), by rintro _ ⟨p, rfl⟩; exact holevoInfo_le_log_card p.2 hρ⟩

/-- Every probability distribution `p` satisfies `χ(p, ρ) ≤ χ*(ρ)`. -/
theorem holevoInfo_le_cqChannelCapacity [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoInfo p ρ ≤ cqChannelCapacity ρ :=
  le_ciSup (bddAbove_range_holevoInfo hρ) ⟨p, hp⟩

private lemma cqChannelCapacity_of_isEmpty [Fintype X] (h : IsEmpty X) (ρ : X → Matrix d d 𝕜) :
    cqChannelCapacity ρ = 0 := by
  have _ : IsEmpty {p : X → ℝ // IsProbDist p} := ⟨fun p ↦ h.elim p.2.nonempty.some⟩
  rw [cqChannelCapacity_def, iSup_of_empty']; simp

/-- Classical-quantum channel capacity is nonnegative. -/
theorem cqChannelCapacity_nonneg [Fintype X] {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) : 0 ≤ cqChannelCapacity ρ := by
  classical
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    exact (holevoInfo_nonneg (isProbDist_pi_single x₀) fun x ↦ (hρ x).posSemidef).trans
      (holevoInfo_le_cqChannelCapacity (isProbDist_pi_single x₀) hρ)
  · rw [cqChannelCapacity_of_isEmpty (not_nonempty_iff.mp hne)]

/-- Classical-quantum channel capacity is bounded above by `Real.log (Fintype.card d)`. -/
theorem cqChannelCapacity_le_log_card [Fintype X] {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    cqChannelCapacity ρ ≤ Real.log (Fintype.card d) := by
  classical
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have _ : Nonempty {p : X → ℝ // IsProbDist p} := ⟨⟨Pi.single x₀ 1, isProbDist_pi_single x₀⟩⟩
    exact ciSup_le fun p ↦ holevoInfo_le_log_card p.2 hρ
  · rw [cqChannelCapacity_of_isEmpty (not_nonempty_iff.mp hne)]
    rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- Classical-quantum channel capacity is bounded above by `Real.log (Fintype.card X)`. -/
theorem cqChannelCapacity_le_log_card_input [Fintype X] {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    cqChannelCapacity ρ ≤ Real.log (Fintype.card X) := by
  classical
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have _ : Nonempty {p : X → ℝ // IsProbDist p} := ⟨⟨Pi.single x₀ 1, isProbDist_pi_single x₀⟩⟩
    exact ciSup_le fun p ↦ holevoInfo_le_log_card_input p.2 hρ
  · rw [cqChannelCapacity_of_isEmpty (not_nonempty_iff.mp hne),
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]; simp

/-- Continuity of `p ↦ holevoInfo p ρ` on `X → ℝ` when each `ρ x` is Hermitian. -/
theorem continuous_holevoInfo [Fintype X] {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).IsHermitian) : Continuous (fun p : X → ℝ ↦ holevoInfo p ρ) := by
  have hout_cont : Continuous (fun p : X → ℝ ↦ cqChannelOutput p ρ) :=
    continuous_finsetSum Finset.univ fun x _ ↦ (continuous_apply x).smul continuous_const
  have hout_herm : ∀ p : X → ℝ, (cqChannelOutput p ρ).IsHermitian := fun p ↦
    Finset.sum_induction (fun x ↦ p x • ρ x) (fun M : Matrix d d 𝕜 ↦ M.IsHermitian)
      (fun _ _ ha hb ↦ ha.add hb) isHermitian_zero
      fun x _ ↦ (hρ x).smul (IsSelfAdjoint.all (p x))
  exact (continuousOn_vonNeumannEntropy_isHermitian.comp_continuous hout_cont hout_herm).sub
    (continuous_finsetSum Finset.univ fun x _ ↦ (continuous_apply x).mul continuous_const)

/-- Attainment of Holevo capacity: for any finite nonempty `X` and density-matrix channel
`ρ : X → Matrix d d 𝕜`, there exists an optimal input distribution `p*` achieving
`cqChannelCapacity ρ`. -/
theorem exists_isMax_holevoInfo [Fintype X] [Nonempty X] {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    ∃ p : X → ℝ, IsProbDist p ∧ holevoInfo p ρ = cqChannelCapacity ρ ∧
      ∀ q : X → ℝ, IsProbDist q → holevoInfo q ρ ≤ holevoInfo p ρ := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcomp : IsCompact {p : X → ℝ | IsProbDist p} := by
    rw [show {p : X → ℝ | IsProbDist p} =
        Set.range (fun t : Convexity.StdSimplex ℝ X ↦ ⇑t.weights) by
      ext p; exact isProbDist_iff_mem_stdSimplex]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous
  obtain ⟨p, hp_mem, hp_max⟩ := hcomp.exists_isMaxOn ⟨_, isProbDist_ite_eq x₀⟩
    (continuous_holevoInfo fun x ↦ (hρ x).isHermitian).continuousOn
  have hp : IsProbDist p := hp_mem
  have _ : Nonempty {q : X → ℝ // IsProbDist q} := ⟨⟨p, hp⟩⟩
  exact ⟨p, hp, le_antisymm (holevoInfo_le_cqChannelCapacity hp hρ) (ciSup_le fun q ↦ hp_max q.2),
    fun q hq ↦ hp_max hq⟩

/-- **Uniqueness of the optimal output density matrix** for CQ channels: any two maximizers
`p` and `q` produce the exact same ensemble output `cqChannelOutput p ρ = cqChannelOutput q ρ`. -/
theorem cqChannelOutput_eq_of_isMax_holevoInfo [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {ρ : X → Matrix d d 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix)
    (hp_max : ∀ r : X → ℝ, IsProbDist r → holevoInfo r ρ ≤ holevoInfo p ρ)
    (hq_max : ∀ r : X → ℝ, IsProbDist r → holevoInfo r ρ ≤ holevoInfo q ρ) :
    cqChannelOutput p ρ = cqChannelOutput q ρ := by
  let pm := (2⁻¹ : ℝ) • p + (2⁻¹ : ℝ) • q
  have hpm : IsProbDist pm := isProbDist_iff.2
    ⟨fun x ↦ add_nonneg (mul_nonneg (by norm_num) (hp.nonneg x))
      (mul_nonneg (by norm_num) (hq.nonneg x)),
     by simp [pm, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one]; norm_num⟩
  have hgap := holevoInfo_mix_sub_eq (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
    hp.nonneg hq.nonneg (fun x ↦ (hρ x).posSemidef)
  have hle_p := hp_max pm hpm; have hle_q := hq_max pm hpm
  have hdm_p := isDensityMatrix_cqChannelOutput hp hρ
  have hdm_q := isDensityMatrix_cqChannelOutput hq hρ
  have hdm_m := isDensityMatrix_cqChannelOutput hpm hρ
  have hnn_p := EReal.toReal_nonneg (hdm_p.relativeEntropy_nonneg hdm_m)
  have hnn_q := EReal.toReal_nonneg (hdm_q.relativeEntropy_nonneg hdm_m)
  have htr_p : (relativeEntropy (cqChannelOutput p ρ) (cqChannelOutput pm ρ)).toReal = 0 := by
    dsimp only [pm] at hle_p hle_q hnn_p hnn_q ⊢; nlinarith
  have htr_q : (relativeEntropy (cqChannelOutput q ρ) (cqChannelOutput pm ρ)).toReal = 0 := by
    dsimp only [pm] at hle_p hle_q hnn_p hnn_q ⊢; nlinarith
  have hker_p : LinearMap.ker (cqChannelOutput pm ρ).mulVecLin ≤
      LinearMap.ker (cqChannelOutput p ρ).mulVecLin :=
    ker_le_of_smul_sub_posSemidef (c := 2⁻¹) (by norm_num) hdm_p.posSemidef
      (hdm_q.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      (by dsimp only [pm]; rw [cqChannelOutput_smul_add_smul])
  have hker_q : LinearMap.ker (cqChannelOutput pm ρ).mulVecLin ≤
      LinearMap.ker (cqChannelOutput q ρ).mulVecLin :=
    ker_le_of_smul_sub_posSemidef (c := 2⁻¹) (by norm_num) hdm_q.posSemidef
      (hdm_p.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      (by dsimp only [pm]; rw [cqChannelOutput_smul_add_smul, add_comm])
  have hne_p_top : relativeEntropy (cqChannelOutput p ρ) (cqChannelOutput pm ρ) ≠ ⊤ := by
    rw [ne_eq, relativeEntropy_eq_top_iff, not_not]; exact hker_p
  have hne_q_top : relativeEntropy (cqChannelOutput q ρ) (cqChannelOutput pm ρ) ≠ ⊤ := by
    rw [ne_eq, relativeEntropy_eq_top_iff, not_not]; exact hker_q
  have hp_eq : cqChannelOutput p ρ = cqChannelOutput pm ρ :=
    (hdm_p.relativeEntropy_eq_zero_iff hdm_m).1 (by
      rw [← EReal.coe_toReal hne_p_top
        (relativeEntropy_ne_bot_of_posSemidef hdm_p.posSemidef hdm_m.posSemidef),
        htr_p, EReal.coe_zero])
  have hq_eq : cqChannelOutput q ρ = cqChannelOutput pm ρ :=
    (hdm_q.relativeEntropy_eq_zero_iff hdm_m).1 (by
      rw [← EReal.coe_toReal hne_q_top
        (relativeEntropy_ne_bot_of_posSemidef hdm_q.posSemidef hdm_m.posSemidef),
        htr_q, EReal.coe_zero])
  exact hp_eq.trans hq_eq.symm

private lemma eigenvalues_le_one_of_isDensityMatrix {σ : Matrix d d 𝕜}
    (hσ : σ.IsDensityMatrix) (j : d) : hσ.isHermitian.eigenvalues j ≤ 1 := by
  have htr : ∑ k : d, hσ.isHermitian.eigenvalues k = 1 := by
    have h := hσ.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ.trace] at h
    exact_mod_cast (RCLike.ofReal_injective (K := 𝕜) (by
      simpa only [map_sum, RCLike.ofReal_one] using h)).symm
  rw [← htr]
  exact Finset.single_le_sum (fun k _ ↦ hσ.posSemidef.eigenvalues_nonneg k) (Finset.mem_univ j)

private lemma parseval_small_eigenvalues_ge {σt A : Matrix d d 𝕜} {t : ℝ}
    (hσt : σt.IsDensityMatrix) (hA : A.IsDensityMatrix) {v₀ : EuclideanSpace 𝕜 d}
    (hv₀_norm : ‖v₀‖ = 1) (hv₀_σt : RCLike.re ⟪v₀, σt.toEuclideanLin v₀⟫_𝕜 ≤ t)
    (ht_pos : 0 < t) {i₀ : d} {δ : ℝ} (hδ_eq : δ = ‖⟪v₀, hA.isHermitian.eigenvectorBasis i₀⟫_𝕜‖)
    (ht_delta : t ≤ (δ / 2) ^ 4) (hδ_pos : 0 < δ) :
    δ ^ 2 / 4 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ hσt.isHermitian.eigenvalues j < Real.sqrt t),
      ‖⟪hσt.isHermitian.eigenvectorBasis j, hA.isHermitian.eigenvectorBasis i₀⟫_𝕜‖ ^ 2 := by
  let wB := hσt.isHermitian.eigenvectorBasis; let b := hσt.isHermitian.eigenvalues
  let u := hA.isHermitian.eigenvectorBasis i₀
  let Jlarge : Finset d := Finset.univ.filter fun j ↦ Real.sqrt t ≤ b j
  let Jsmall : Finset d := Finset.univ.filter fun j ↦ b j < Real.sqrt t
  have hσtv₀_eq : RCLike.re ⟪v₀, σt.toEuclideanLin v₀⟫_𝕜 = ∑ j : d, b j * ‖⟪wB j, v₀⟫_𝕜‖ ^ 2 := by
    dsimp only [wB, b]
    conv_lhs =>
      rw [(hσt.isHermitian.eigenvectorBasis.sum_repr' v₀).symm,
        hσt.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    simp [map_sum]
  have hJlarge_le : ∑ j ∈ Jlarge, ‖⟪wB j, v₀⟫_𝕜‖ ^ 2 ≤ Real.sqrt t := by
    have hsum_le : Real.sqrt t * ∑ j ∈ Jlarge, ‖⟪wB j, v₀⟫_𝕜‖ ^ 2 ≤ t := by
      calc Real.sqrt t * ∑ j ∈ Jlarge, ‖⟪wB j, v₀⟫_𝕜‖ ^ 2
          = ∑ j ∈ Jlarge, Real.sqrt t * ‖⟪wB j, v₀⟫_𝕜‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Jlarge, b j * ‖⟪wB j, v₀⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2 (sq_nonneg _)
        _ ≤ ∑ j : d, b j * ‖⟪wB j, v₀⟫_𝕜‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
            fun j _ _ ↦ mul_nonneg (hσt.posSemidef.eigenvalues_nonneg j) (sq_nonneg _)
        _ ≤ t := hσtv₀_eq ▸ hv₀_σt
    conv_rhs at hsum_le => rw [← Real.mul_self_sqrt ht_pos.le]
    exact le_of_mul_le_mul_left hsum_le (Real.sqrt_pos.mpr ht_pos)
  have hparseval : δ ≤ ∑ j ∈ Jsmall, ‖⟪v₀, wB j⟫_𝕜‖ * ‖⟪wB j, u⟫_𝕜‖ +
      ∑ j ∈ Jlarge, ‖⟪v₀, wB j⟫_𝕜‖ * ‖⟪wB j, u⟫_𝕜‖ := by
    have hnorm : δ ≤ ∑ j : d, ‖⟪v₀, wB j⟫_𝕜‖ * ‖⟪wB j, u⟫_𝕜‖ := by
      rw [hδ_eq, (wB.sum_inner_mul_inner v₀ u).symm]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    have hcov : Jsmall ∪ Jlarge = Finset.univ := by
      ext j; simp only [Jsmall, Jlarge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact lt_or_ge _ _
    rw [← hcov, Finset.sum_union (Finset.disjoint_filter.2 fun j _ h1 h2 ↦ not_lt.2 h2 h1)]
      at hnorm
    exact hnorm
  have hsub_sum : ∀ (J : Finset d) (v : EuclideanSpace 𝕜 d), ‖v‖ = 1 →
      ∑ j ∈ J, ‖⟪wB j, v⟫_𝕜‖ ^ 2 ≤ 1 := fun J v hv ↦ by
    calc ∑ j ∈ J, ‖⟪wB j, v⟫_𝕜‖ ^ 2
        ≤ ∑ j : d, ‖⟪wB j, v⟫_𝕜‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = 1 := by rw [wB.sum_sq_norm_inner_right v, hv, one_pow]
  have hconj : ∀ (J : Finset d),
      ∑ j ∈ J, ‖⟪v₀, wB j⟫_𝕜‖ ^ 2 = ∑ j ∈ J, ‖⟪wB j, v₀⟫_𝕜‖ ^ 2 := fun J ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [← inner_conj_symm, RCLike.norm_conj]
  have hcs_small : ∑ j ∈ Jsmall, ‖⟪v₀, wB j⟫_𝕜‖ * ‖⟪wB j, u⟫_𝕜‖ ≤
      Real.sqrt (∑ j ∈ Jsmall, ‖⟪wB j, u⟫_𝕜‖ ^ 2) := by
    have h1 : ∑ j ∈ Jsmall, ‖⟪v₀, wB j⟫_𝕜‖ ^ 2 ≤ 1 :=
      (hconj Jsmall).symm ▸ hsub_sum Jsmall v₀ hv₀_norm
    calc ∑ j ∈ Jsmall, ‖⟪v₀, wB j⟫_𝕜‖ * ‖⟪wB j, u⟫_𝕜‖
        ≤ Real.sqrt (∑ j ∈ Jsmall, ‖⟪v₀, wB j⟫_𝕜‖ ^ 2) *
            Real.sqrt (∑ j ∈ Jsmall, ‖⟪wB j, u⟫_𝕜‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Jsmall (fun j ↦ ‖⟪v₀, wB j⟫_𝕜‖) (fun j ↦ ‖⟪wB j, u⟫_𝕜‖)
      _ ≤ 1 * Real.sqrt (∑ j ∈ Jsmall, ‖⟪wB j, u⟫_𝕜‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by simpa using Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)
      _ = Real.sqrt (∑ j ∈ Jsmall, ‖⟪wB j, u⟫_𝕜‖ ^ 2) := one_mul _
  have hcs_large : ∑ j ∈ Jlarge, ‖⟪v₀, wB j⟫_𝕜‖ * ‖⟪wB j, u⟫_𝕜‖ ≤ Real.sqrt (Real.sqrt t) := by
    have h1 : ∑ j ∈ Jlarge, ‖⟪v₀, wB j⟫_𝕜‖ ^ 2 ≤ Real.sqrt t := (hconj Jlarge).symm ▸ hJlarge_le
    have h2 : ∑ j ∈ Jlarge, ‖⟪wB j, u⟫_𝕜‖ ^ 2 ≤ 1 :=
      hsub_sum Jlarge u (hA.isHermitian.eigenvectorBasis.norm_eq_one i₀)
    calc ∑ j ∈ Jlarge, ‖⟪v₀, wB j⟫_𝕜‖ * ‖⟪wB j, u⟫_𝕜‖
        ≤ Real.sqrt (∑ j ∈ Jlarge, ‖⟪v₀, wB j⟫_𝕜‖ ^ 2) *
            Real.sqrt (∑ j ∈ Jlarge, ‖⟪wB j, u⟫_𝕜‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Jlarge (fun j ↦ ‖⟪v₀, wB j⟫_𝕜‖) (fun j ↦ ‖⟪wB j, u⟫_𝕜‖)
      _ ≤ Real.sqrt (Real.sqrt t) * 1 :=
          mul_le_mul (Real.sqrt_le_sqrt h1) (by simpa using Real.sqrt_le_sqrt h2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (Real.sqrt t) := mul_one _
  have hsqrt4_le : Real.sqrt (Real.sqrt t) ≤ δ / 2 := by
    have h1 : Real.sqrt t ≤ (δ / 2) ^ 2 := (Real.sqrt_le_sqrt ht_delta).trans_eq
      (by rw [show (δ / 2) ^ 4 = ((δ / 2) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hsq := pow_le_pow_left₀ (by positivity)
    (by linarith : δ / 2 ≤ Real.sqrt (∑ j ∈ Jsmall, ‖⟪wB j, u⟫_𝕜‖ ^ 2)) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  linarith [show (δ / 2) ^ 2 = δ ^ 2 / 4 by ring]

private lemma ker_cqChannelOutput_le_of_isMax [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix)
    (hp_max : ∀ q : X → ℝ, IsProbDist q → holevoInfo q ρ ≤ holevoInfo p ρ) (x₀ : X) :
    LinearMap.ker (cqChannelOutput p ρ).mulVecLin ≤ LinearMap.ker (ρ x₀).mulVecLin := by
  classical
  by_contra hnot
  obtain ⟨v, hv_σ, hv_ρ⟩ := Set.not_subset.1 hnot
  rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hv_σ hv_ρ
  set σ := cqChannelOutput p ρ; set A := ρ x₀
  have hσ_dm : σ.IsDensityMatrix := isDensityMatrix_cqChannelOutput hp hρ
  have hA_dm : A.IsDensityMatrix := hρ x₀
  set w₀ : EuclideanSpace 𝕜 d := WithLp.toLp 2 v
  have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h ↦
    hv_ρ (by have hv0 : v = 0 := congrArg WithLp.ofLp h; simp [hv0])
  set v₀ : EuclideanSpace 𝕜 d := (‖w₀‖⁻¹ : 𝕜) • w₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw₀_norm_pos,
      inv_mul_cancel₀ hw₀_norm_pos.ne']
  have hv₀_σ : σ.toEuclideanLin v₀ = 0 := by
    have hwσ : σ.toEuclideanLin w₀ = 0 := by ext i; simp [w₀, toLpLin_apply, hv_σ]
    rw [map_smul, hwσ, smul_zero]
  have hv₀_A_ne : A.toEuclideanLin v₀ ≠ 0 := fun h0 ↦ hv_ρ <| by
    have hwA : A.toEuclideanLin w₀ = 0 := by
      have h1 : (‖w₀‖ : 𝕜) • (A.toEuclideanLin v₀) = 0 := by simp [h0]
      rwa [← map_smul, smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hw₀_norm_pos.ne'),
        one_smul] at h1
    ext i; simpa [w₀, toLpLin_apply] using congrArg (fun u : EuclideanSpace 𝕜 d ↦ u.ofLp i) hwA
  let uB := hA_dm.isHermitian.eigenvectorBasis; let a := hA_dm.isHermitian.eigenvalues
  have hex_i₀ : ∃ i₀ : d, a i₀ ≠ 0 ∧ ⟪uB i₀, v₀⟫_𝕜 ≠ 0 := by
    by_contra! hall; apply hv₀_A_ne
    conv_lhs => rw [(uB.sum_repr' v₀).symm, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, hA_dm.isHermitian.toEuclideanLin_eigenvectorBasis]
    by_cases hai : a i = 0
    · dsimp only [a] at hai; simp [hai]
    · dsimp only [uB]; rw [hall i hai, zero_smul]
  obtain ⟨i₀, ha_ne, hinner_ne⟩ := hex_i₀
  have ha_pos : 0 < a i₀ := lt_of_le_of_ne (hA_dm.posSemidef.eigenvalues_nonneg i₀) (Ne.symm ha_ne)
  set δ : ℝ := ‖⟪v₀, uB i₀⟫_𝕜‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr fun h ↦ hinner_ne (by rw [← inner_conj_symm, h, map_zero])
  set C : ℝ := (a i₀ * δ ^ 2) / 8; have hC_pos : 0 < C := by positivity
  set M : ℝ := (holevoInfo p ρ + A.vonNeumannEntropy + 1) / C
  set t : ℝ := min (min (2⁻¹ : ℝ) ((δ / 2) ^ 4)) (Real.exp (-M))
  have ht_pos : 0 < t := lt_min (lt_min (by norm_num) (by positivity)) (Real.exp_pos (-M))
  have ht_lt1 : t < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have ht_delta : t ≤ (δ / 2) ^ 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hlog_t : M ≤ -Real.log t := by
    have h := Real.log_le_log ht_pos (min_le_right _ _); rw [Real.log_exp] at h; linarith
  set pt : X → ℝ := (1 - t) • p + t • (Pi.single x₀ (1 : ℝ) : X → ℝ)
  have hpt_dist : IsProbDist pt := isProbDist_iff.2
    ⟨fun x ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht_lt1.le) (hp.nonneg x))
      (mul_nonneg ht_pos.le ((isProbDist_pi_single x₀).nonneg x)), by
      simp [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one,
        (isProbDist_pi_single x₀).sum_eq_one]⟩
  set σt : Matrix d d 𝕜 := cqChannelOutput pt ρ
  have hσt_dm : σt.IsDensityMatrix := isDensityMatrix_cqChannelOutput hpt_dist hρ
  have hσt_eq : σt = (1 - t) • σ + t • A := by
    dsimp only [σt, pt, σ, A]; rw [cqChannelOutput_smul_add_smul, cqChannelOutput_pi_single]
  let wB := hσt_dm.isHermitian.eigenvectorBasis; let b := hσt_dm.isHermitian.eigenvalues
  have hb_nn : ∀ j : d, 0 ≤ b j := fun j ↦ hσt_dm.posSemidef.eigenvalues_nonneg j
  have hb_le1 : ∀ j : d, b j ≤ 1 := fun j ↦ eigenvalues_le_one_of_isDensityMatrix hσt_dm j
  have hAv₀_le : RCLike.re ⟪v₀, A.toEuclideanLin v₀⟫_𝕜 ≤ 1 := by
    have hquad : RCLike.re ⟪v₀, A.toEuclideanLin v₀⟫_𝕜 = ∑ i : d, a i * ‖⟪uB i, v₀⟫_𝕜‖ ^ 2 := by
      dsimp only [uB, a]
      conv_lhs =>
        rw [(hA_dm.isHermitian.eigenvectorBasis.sum_repr' v₀).symm,
          hA_dm.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
      simp [map_sum]
    rw [hquad]
    calc ∑ i : d, a i * ‖⟪uB i, v₀⟫_𝕜‖ ^ 2
        ≤ ∑ i : d, 1 * ‖⟪uB i, v₀⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (eigenvalues_le_one_of_isDensityMatrix hA_dm i) (sq_nonneg _)
      _ = 1 := by simp [uB.sum_sq_norm_inner_right v₀, hv₀_norm]
  have hσtv₀_le : RCLike.re ⟪v₀, σt.toEuclideanLin v₀⟫_𝕜 ≤ t := by
    have hlin : σt.toEuclideanLin v₀ =
        (1 - t : 𝕜) • σ.toEuclideanLin v₀ + (t : 𝕜) • A.toEuclideanLin v₀ := by
      ext i
      simpa [toLpLin_apply, add_mulVec, smul_mulVec, RCLike.real_smul_eq_coe_mul] using
        congrArg (fun M : Matrix d d 𝕜 ↦ (M *ᵥ v₀.ofLp) i) hσt_eq
    rw [hlin, hv₀_σ, smul_zero, zero_add, inner_smul_right, RCLike.re_ofReal_mul]
    exact mul_le_of_le_one_right ht_pos.le hAv₀_le
  have hsmall_ge := parseval_small_eigenvalues_ge hσt_dm hA_dm hv₀_norm hσtv₀_le ht_pos rfl
    ht_delta hδ_pos
  have hker_t : LinearMap.ker σt.mulVecLin ≤ LinearMap.ker A.mulVecLin :=
    ker_le_of_smul_sub_posSemidef (c := t) ht_pos hA_dm.posSemidef
      (hσ_dm.posSemidef.smul (sub_nonneg.mpr ht_lt1.le)) (by rw [hσt_eq, add_comm])
  have hrel_t : relativeEntropy A σt =
      ((-A.vonNeumannEntropy + ∑ i : d, ∑ j : d,
        a i * (-Real.log (b j)) * ‖⟪uB i, wB j⟫_𝕜‖ ^ 2 : ℝ) : EReal) := by
    rw [hA_dm.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_t]
    have hcfc : RCLike.re (A * cfc Real.log σt).trace =
        ∑ i : d, ∑ j : d, a i * Real.log (b j) * ‖⟪uB i, wB j⟫_𝕜‖ ^ 2 := by
      conv_lhs =>
        rw [← cfc_id' ℝ A hA_dm.isHermitian.isSelfAdjoint,
          hA_dm.isHermitian.re_trace_cfc_mul_cfc hσt_dm.isHermitian (fun x ↦ x) Real.log]
    rw [hcfc]; congr 1; simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]; abel
  let Jsmall : Finset d := Finset.univ.filter fun j ↦ b j < Real.sqrt t
  have hterm_nn : ∀ i j : d, 0 ≤ a i * (-Real.log (b j)) * ‖⟪uB i, wB j⟫_𝕜‖ ^ 2 := fun i j ↦
    mul_nonneg (mul_nonneg (hA_dm.posSemidef.eigenvalues_nonneg i)
      (neg_nonneg.mpr (Real.log_nonpos (hb_nn j) (hb_le1 j)))) (sq_nonneg _)
  have hsum_lower : C * (-Real.log t) ≤
      ∑ i : d, ∑ j : d, a i * (-Real.log (b j)) * ‖⟪uB i, wB j⟫_𝕜‖ ^ 2 := by
    calc C * (-Real.log t) = a i₀ * ((-Real.log t) / 2) * (δ ^ 2 / 4) := by dsimp only [C]; ring
      _ ≤ a i₀ * ((-Real.log t) / 2) * ∑ j ∈ Jsmall, ‖⟪wB j, uB i₀⟫_𝕜‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsmall_ge (mul_nonneg ha_pos.le (div_nonneg
            (neg_nonneg.mpr (Real.log_nonpos ht_pos.le ht_lt1.le)) (by norm_num)))
      _ = ∑ j ∈ Jsmall, a i₀ * ((-Real.log t) / 2) * ‖⟪uB i₀, wB j⟫_𝕜‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← inner_conj_symm, RCLike.norm_conj]
      _ ≤ ∑ j ∈ Jsmall, a i₀ * (-Real.log (b j)) * ‖⟪uB i₀, wB j⟫_𝕜‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hbj_lt : b j < Real.sqrt t := (Finset.mem_filter.mp hj).2
          rcases (hb_nn j).eq_or_lt with hbj0 | hbj_pos
          · have hinner0 : ⟪uB i₀, wB j⟫_𝕜 = 0 := by
              by_contra hne
              exact ha_pos.ne' (hA_dm.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero
                hσt_dm.isHermitian hker_t hne hbj0.symm)
            simp [hinner0]
          · have hle := Real.log_le_log hbj_pos hbj_lt.le
            rw [Real.log_sqrt ht_pos.le] at hle
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) ha_pos.le) (sq_nonneg _)
      _ ≤ ∑ j : d, a i₀ * (-Real.log (b j)) * ‖⟪uB i₀, wB j⟫_𝕜‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ hterm_nn i₀ j
      _ ≤ ∑ i : d, ∑ j : d, a i * (-Real.log (b j)) * ‖⟪uB i, wB j⟫_𝕜‖ ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
            (Finset.mem_univ i₀)
  have hrel_lower : holevoInfo p ρ + 1 ≤ (relativeEntropy A σt).toReal := by
    rw [hrel_t, EReal.toReal_coe]
    have hprod : holevoInfo p ρ + A.vonNeumannEntropy + 1 ≤ C * (-Real.log t) := by
      have h := mul_le_mul_of_nonneg_left hlog_t hC_pos.le
      rwa [show C * M = holevoInfo p ρ + A.vonNeumannEntropy + 1 by
        dsimp only [M]; field_simp [hC_pos.ne']] at h
    linarith
  have hp_gold : holevoInfo p ρ ≤ ∑ x : X, p x * (relativeEntropy (ρ x) σt).toReal := by
    have hle := coe_holevoInfo_add_relativeEntropy_eq hp.nonneg (fun x ↦ (hρ x).posSemidef)
      hσt_dm.posSemidef
    have hsum_eq : ∑ x : X, (p x : EReal) * relativeEntropy (ρ x) σt =
        ((∑ x : X, p x * (relativeEntropy (ρ x) σt).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hker_x : LinearMap.ker σt.mulVecLin ≤ LinearMap.ker (ρ x).mulVecLin := by
          have hptx : pt x ≠ 0 := fun hzero ↦ by
            have h1 : (1 - t) * p x ≤ 0 := by
              linarith [show pt x = (1 - t) * p x + t * (Pi.single x₀ (1 : ℝ) : X → ℝ) x from rfl,
                mul_nonneg ht_pos.le ((isProbDist_pi_single x₀).nonneg x)]
            have h2 := le_antisymm h1 (mul_nonneg (sub_nonneg.mpr ht_lt1.le) (hp.nonneg x))
            exact hpx ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ht_lt1.ne'))
          exact ker_cqChannelOutput_le_of_ne_zero hpt_dist.nonneg (fun y ↦ (hρ y).posSemidef) hptx
        have hne_top : relativeEntropy (ρ x) σt ≠ ⊤ := by
          rw [ne_eq, relativeEntropy_eq_top_iff, not_not]; exact hker_x
        have hrx := EReal.coe_toReal hne_top
          (relativeEntropy_ne_bot_of_posSemidef (hρ x).posSemidef hσt_dm.posSemidef)
        conv_lhs => rw [← hrx, ← EReal.coe_mul]
    have hnn_d : ((holevoInfo p ρ : ℝ) : EReal) ≤
        ((holevoInfo p ρ : ℝ) : EReal) + relativeEntropy (cqChannelOutput p ρ) σt :=
      le_add_of_nonneg_right (hσ_dm.relativeEntropy_nonneg hσt_dm)
    exact EReal.coe_le_coe_iff.1 ((hnn_d.trans_eq hle).trans_eq hsum_eq)
  have hpt_expand : holevoInfo pt ρ =
      (1 - t) * (∑ x : X, p x * (relativeEntropy (ρ x) σt).toReal) +
        t * (relativeEntropy A σt).toReal := by
    rw [holevoInfo_eq_sum_toReal_relativeEntropy hpt_dist.nonneg fun x ↦ (hρ x).posSemidef]
    change ∑ x : X, pt x * (relativeEntropy (ρ x) σt).toReal = _
    have hterm : ∀ x : X, pt x * (relativeEntropy (ρ x) σt).toReal =
        (1 - t) * (p x * (relativeEntropy (ρ x) σt).toReal) +
          t * ((Pi.single x₀ (1 : ℝ) : X → ℝ) x * (relativeEntropy (ρ x) σt).toReal) :=
        fun x ↦ by
      dsimp only [pt]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_eq_single x₀]
    · simp [A]
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact (h (Finset.mem_univ x₀)).elim
  have hgt : holevoInfo p ρ < holevoInfo pt ρ := by
    have h1 := mul_le_mul_of_nonneg_left hp_gold (sub_nonneg.mpr ht_lt1.le)
    have h2 := mul_le_mul_of_nonneg_left hrel_lower ht_pos.le
    linarith
  exact not_lt_of_ge (hp_max pt hpt_dist) hgt

private lemma support_compression_eq {σ M : Matrix d d 𝕜} (hσ : σ.IsDensityMatrix)
    (hM : M.IsHermitian) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    let S := {k : d // 0 < hσ.isHermitian.eigenvalues k}
    let W : Matrix d S 𝕜 := fun i k ↦ (hσ.isHermitian.eigenvectorUnitary : Matrix d d 𝕜) i k.1
    W * (Wᴴ * M * W) * Wᴴ = M := by
  classical
  intro S W
  let U : Matrix d d 𝕜 := hσ.isHermitian.eigenvectorUnitary
  have hcol : ∀ k : d, ¬ 0 < hσ.isHermitian.eigenvalues k → ∀ r : d, (M * U) r k = 0 :=
      fun k hk r ↦ by
    have hk0 : hσ.isHermitian.eigenvalues k = 0 :=
      le_antisymm (not_lt.1 hk) (hσ.posSemidef.eigenvalues_nonneg k)
    have hv_ker : (hσ.isHermitian.eigenvectorBasis k : d → 𝕜) ∈ LinearMap.ker σ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, hσ.isHermitian.mulVec_eigenvectorBasis, hk0,
        zero_smul]
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, show ∀ x : d,
      (hσ.isHermitian.eigenvectorBasis k : d → 𝕜) x = U x k from fun _ ↦ rfl] using
      congrArg (fun v : d → 𝕜 ↦ v r) (LinearMap.mem_ker.mp (hker hv_ker))
  have hU_mul : Uᴴ * M * U = Matrix.of fun i j ↦
      if 0 < hσ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then (Uᴴ * M * U) i j
      else 0 := by
    ext i j
    by_cases hj : 0 < hσ.isHermitian.eigenvalues j
    · by_cases hi : 0 < hσ.isHermitian.eigenvalues i
      · simp [hi, hj]
      · simp only [Matrix.of_apply, hi, hj, false_and, ↓reduceIte]
        have hstar := congrArg (fun Z : Matrix d d 𝕜 ↦ star (Z j i))
          (show (Uᴴ * M * U)ᴴ = Uᴴ * M * U by
            simp [Matrix.conjTranspose_mul, hM.eq, Matrix.mul_assoc])
        have hji : (Uᴴ * M * U) j i = 0 := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun r _ ↦ by rw [hcol i hi r, mul_zero]
        simpa [hji] using hstar
    · simp only [Matrix.of_apply, hj, and_false, ↓reduceIte]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hcol j hj r, mul_zero]
  let P : Matrix d d 𝕜 :=
    diagonal fun k : d ↦ if 0 < hσ.isHermitian.eigenvalues k then (1 : 𝕜) else 0
  have hWW : W * Wᴴ = U * P * Uᴴ := by
    ext a b
    have hUPU : (U * P * Uᴴ) a b =
        ∑ x : d, if 0 < hσ.isHermitian.eigenvalues x then U a x * star (U b x) else 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, P, diagonal_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x (fun i _ hi ↦ by simp [hi])
        (fun h ↦ (h (Finset.mem_univ x)).elim)]
      by_cases hx : 0 < hσ.isHermitian.eigenvalues x <;> simp [hx]
    rw [hUPU, ← Finset.sum_filter, Matrix.mul_apply]
    exact (Finset.sum_subtype (Finset.univ.filter fun k : d ↦ 0 < hσ.isHermitian.eigenvalues k)
      (fun k ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k)))
      (fun k ↦ U a k * star (U b k))).symm
  have hP_proj : P * (Uᴴ * M * U) * P = Uᴴ * M * U := by
    ext i j
    simp only [P, Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    rw [← Matrix.mul_assoc, hU_mul]
    by_cases hi : 0 < hσ.isHermitian.eigenvalues i <;>
      by_cases hj : 0 < hσ.isHermitian.eigenvalues j <;> simp [hi, hj]
  have hU_unit : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hσ.isHermitian.eigenvectorUnitary
  calc W * (Wᴴ * M * W) * Wᴴ = (W * Wᴴ) * M * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = U * (P * (Uᴴ * M * U) * P) * Uᴴ := by rw [hWW]; simp only [Matrix.mul_assoc]
    _ = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hP_proj]; simp only [Matrix.mul_assoc]
    _ = M := by rw [hU_unit, one_mul, mul_one]

private lemma hasDerivAt_vonNeumannEntropy_negMulLog {S : Type*} [Fintype S] [DecidableEq S]
    {σhat Ahat : Matrix S S 𝕜} (hσhat : σhat.IsDensityMatrix) (hσhat_pd : σhat.PosDef)
    (hAhat : Ahat.IsDensityMatrix) :
    let X₀ : selfAdjoint (Matrix S S 𝕜) :=
      ⟨σhat, isHermitian_iff_isSelfAdjoint.mp hσhat.isHermitian⟩
    let H₀ : selfAdjoint (Matrix S S 𝕜) :=
      ⟨Ahat - σhat, isHermitian_iff_isSelfAdjoint.mp (hAhat.isHermitian.sub hσhat.isHermitian)⟩
    HasDerivAt (fun t : ℝ ↦ ((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) :
        Matrix S S 𝕜).vonNeumannEntropy)
      ((relativeEntropy Ahat σhat).toReal + Ahat.vonNeumannEntropy - σhat.vonNeumannEntropy) 0 := by
  intro X₀ H₀
  have hspec : spectrum ℝ (X₀ : Matrix S S 𝕜) ⊆ Set.Ioi 0 := fun μ hμ ↦ by
    rw [hσhat.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨k, rfl⟩ := hμ
    exact hσhat_pd.eigenvalues_pos k
  have hneg_c1 : ContDiffOn ℝ 1 Real.negMulLog (Set.Ioi 0) := by
    rw [show Real.negMulLog = fun u ↦ -(u * Real.log u) from funext fun u ↦ by
      simp [Real.negMulLog]]
    exact (contDiffOn_id.mul (Real.contDiffOn_log.mono fun z hz ↦ (Set.mem_Ioi.mp hz).ne')).neg
  have hderiv_at0 : HasDerivAt (fun t : ℝ ↦ ((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) :
        Matrix S S 𝕜).vonNeumannEntropy)
      (RCLike.re (cfc (deriv Real.negMulLog) σhat * (Ahat - σhat)).trace) 0 := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix S S 𝕜) := Matrix.l2OpNormedAlgebraReal
    have hre_at := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp X₀
      (hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hneg_c1 hspec (A := X₀))
    let L : ℝ →L[ℝ] selfAdjoint (Matrix S S 𝕜) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H₀
    have hre : HasFDerivAt (⇑(RCLike.reCLM (K := 𝕜)) ∘ traceSpectralFun Real.negMulLog)
        ((RCLike.reCLM (K := 𝕜)).comp (traceSpectralGradCLM Real.negMulLog X₀)) (X₀ + L 0) := by
      simpa [L] using hre_at
    simpa only [Function.comp_def, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
      traceSpectralFun_def, ← Matrix.vonNeumannEntropy_def, RCLike.reCLM_apply,
      traceSpectralGradCLM_apply, X₀, H₀, add_zero, zero_smul] using
      (hre.comp 0 ((L.hasFDerivAt).const_add X₀)).hasDerivAt
  have hcfc_eq : cfc (deriv Real.negMulLog) σhat = -cfc Real.log σhat - 1 := by
    have h1 : cfc (deriv Real.negMulLog) σhat = cfc (fun x ↦ -Real.log x - 1) σhat :=
      cfc_congr fun x hx ↦ Real.deriv_negMulLog (Set.mem_Ioi.mp (hspec hx)).ne'
    rw [h1, cfc_sub (fun x ↦ -Real.log x) (fun _ ↦ 1) σhat
        ((Real.continuousOn_log.mono fun x hx ↦ (Set.mem_Ioi.mp (hspec hx)).ne').neg)
        continuousOn_const,
      cfc_neg Real.log σhat, cfc_const_one ℝ σhat hσhat.isHermitian.isSelfAdjoint]
  have hgrad_val : RCLike.re (cfc (deriv Real.negMulLog) σhat * (Ahat - σhat)).trace =
      (relativeEntropy Ahat σhat).toReal + Ahat.vonNeumannEntropy - σhat.vonNeumannEntropy := by
    rw [hcfc_eq, sub_mul, neg_mul, one_mul, trace_sub, trace_neg, map_sub, map_neg,
      trace_sub, hAhat.trace, hσhat.trace, sub_self, map_zero, sub_zero]
    have hσ_log : RCLike.re (σhat * cfc Real.log σhat).trace = -σhat.vonNeumannEntropy := by
      rw [hσhat.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
    have hA_rel : (relativeEntropy Ahat σhat).toReal =
        -Ahat.vonNeumannEntropy - RCLike.re (Ahat * cfc Real.log σhat).trace := by
      rw [hAhat.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
        (by rw [LinearMap.ker_eq_bot.mpr hσhat_pd.mulVec_injective]; exact bot_le),
        EReal.toReal_coe]
    rw [mul_sub, trace_sub, map_sub, trace_mul_comm (cfc Real.log σhat) Ahat,
      trace_mul_comm (cfc Real.log σhat) σhat, hσ_log]
    linarith
  exact hgrad_val ▸ hderiv_at0

/-- **Quantum Gallager–KKT optimality characterization** for Holevo capacity: `p` maximizes
`q ↦ χ(q, ρ)` over `IsProbDist` iff `D(ρ(x) ‖ cqChannelOutput p ρ) ≤ χ(p, ρ)` for all `x : X`.
-/
theorem holevoInfo_isMax_iff_kkt [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (∀ q : X → ℝ, IsProbDist q → holevoInfo q ρ ≤ holevoInfo p ρ) ↔
      ∀ x : X, relativeEntropy (ρ x) (cqChannelOutput p ρ) ≤ ((holevoInfo p ρ : ℝ) : EReal) := by
  classical
  have hdm_out : (cqChannelOutput p ρ).IsDensityMatrix := isDensityMatrix_cqChannelOutput hp hρ
  refine ⟨fun hp_max x₀ ↦ ?_, fun hkkt q hq ↦ ?_⟩
  · have hker : LinearMap.ker (cqChannelOutput p ρ).mulVecLin ≤ LinearMap.ker (ρ x₀).mulVecLin :=
      ker_cqChannelOutput_le_of_isMax hp hρ hp_max x₀
    set σ := cqChannelOutput p ρ; set A := ρ x₀
    have hne_top : relativeEntropy A σ ≠ ⊤ := by
      rw [ne_eq, relativeEntropy_eq_top_iff, not_not]; exact hker
    have hne_bot : relativeEntropy A σ ≠ ⊥ :=
      relativeEntropy_ne_bot_of_posSemidef (hρ x₀).posSemidef hdm_out.posSemidef
    rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
    let S := {k : d // 0 < hdm_out.isHermitian.eigenvalues k}
    let U : Matrix d d 𝕜 := hdm_out.isHermitian.eigenvectorUnitary
    let W : Matrix d S 𝕜 := fun i k ↦ U i k.1
    have hW : Wᴴ * W = 1 := by
      ext k₁ k₂
      have hUU : Uᴴ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hdm_out.isHermitian.eigenvectorUnitary
      have hk := congrArg (fun M : Matrix d d 𝕜 ↦ M k₁.1 k₂.1) hUU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hk ⊢
      by_cases hk12 : k₁ = k₂
      · subst hk12; simpa [W] using hk
      · simp only [W, hk12, Subtype.ext_iff.not.mp hk12, ↓reduceIte] at hk ⊢; exact hk
    have hcompσ : W * (Wᴴ * σ * W) * Wᴴ = σ :=
      support_compression_eq hdm_out hdm_out.isHermitian le_rfl
    have hcompA : W * (Wᴴ * A * W) * Wᴴ = A :=
      support_compression_eq hdm_out (hρ x₀).isHermitian hker
    set σhat : Matrix S S 𝕜 := Wᴴ * σ * W; set Ahat : Matrix S S 𝕜 := Wᴴ * A * W
    have hσhat_eq_diag :
        σhat = diagonal (fun k : S ↦ (hdm_out.isHermitian.eigenvalues k.1 : 𝕜)) := by
      have hspec :
          Uᴴ * σ * U = diagonal (fun k : d ↦ (hdm_out.isHermitian.eigenvalues k : 𝕜)) := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
          using hdm_out.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      ext k₁ k₂
      have hk := congrArg (fun M : Matrix d d 𝕜 ↦ M k₁.1 k₂.1) hspec
      rw [show σhat k₁ k₂ = (Wᴴ * σ * W) k₁ k₂ from rfl]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hk ⊢
      by_cases hk12 : k₁ = k₂
      · subst hk12; simpa [W] using hk
      · simp only [W, hk12, Subtype.ext_iff.not.mp hk12, ↓reduceIte] at hk ⊢; exact hk
    have hσhat_pd : σhat.PosDef := by
      rw [hσhat_eq_diag, posDef_diagonal_iff]; exact fun k ↦ by exact_mod_cast k.2
    have hσhat_dm : σhat.IsDensityMatrix :=
      (isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW).1 (hcompσ.symm ▸ hdm_out)
    have hAhat_dm : Ahat.IsDensityMatrix :=
      (isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW).1 (hcompA.symm ▸ hρ x₀)
    have hSA : Ahat.vonNeumannEntropy = A.vonNeumannEntropy := by
      conv_rhs => rw [← hcompA]
      exact (vonNeumannEntropy_conj_of_conjTranspose_mul_self hW Ahat).symm
    have hSσ : σhat.vonNeumannEntropy = σ.vonNeumannEntropy := by
      conv_rhs => rw [← hcompσ]
      exact (vonNeumannEntropy_conj_of_conjTranspose_mul_self hW σhat).symm
    have hrel_hat : relativeEntropy Ahat σhat = relativeEntropy A σ := by
      have hlog_eq : cfc Real.log σ = W * cfc Real.log σhat * Wᴴ := by
        conv_lhs => rw [← hcompσ]; exact cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σhat
      have htr_log : RCLike.re (A * cfc Real.log σ).trace =
          RCLike.re (Ahat * cfc Real.log σhat).trace := by
        conv_lhs =>
          rw [← hcompA, hlog_eq,
            show W * Ahat * Wᴴ * (W * cfc Real.log σhat * Wᴴ) =
              W * (Ahat * (Wᴴ * W) * cfc Real.log σhat) * Wᴴ by simp only [Matrix.mul_assoc],
            hW, Matrix.mul_one, Matrix.mul_assoc W, trace_mul_comm W]
          simp only [Matrix.mul_assoc]
          rw [hW, Matrix.mul_one]
      rw [hAhat_dm.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
          (by rw [LinearMap.ker_eq_bot.mpr hσhat_pd.mulVec_injective]; exact bot_le),
        (hρ x₀).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hSA, htr_log]
    let X₀ : selfAdjoint (Matrix S S 𝕜) :=
      ⟨σhat, isHermitian_iff_isSelfAdjoint.mp hσhat_dm.isHermitian⟩
    let H₀ : selfAdjoint (Matrix S S 𝕜) :=
      ⟨Ahat - σhat,
        isHermitian_iff_isSelfAdjoint.mp (hAhat_dm.isHermitian.sub hσhat_dm.isHermitian)⟩
    have hderiv_at0 := hasDerivAt_vonNeumannEntropy_negMulLog hσhat_dm hσhat_pd hAhat_dm
    have hcurve_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) : Matrix S S 𝕜).vonNeumannEntropy -
          ((1 - t) * (∑ x : X, p x * (ρ x).vonNeumannEntropy) + t * A.vonNeumannEntropy)) ≤
        holevoInfo p ρ := fun t ht ↦ by
      set pt : X → ℝ := (1 - t) • p + t • (Pi.single x₀ (1 : ℝ) : X → ℝ)
      have hpt : IsProbDist pt := isProbDist_iff.2
        ⟨fun x ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp.nonneg x))
          (mul_nonneg ht.1 ((isProbDist_pi_single x₀).nonneg x)), by
          simp [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one,
            (isProbDist_pi_single x₀).sum_eq_one]⟩
      have hmat_eq : W * ((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) : Matrix S S 𝕜) * Wᴴ =
          cqChannelOutput pt ρ := by
        have h1 : ((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) : Matrix S S 𝕜) =
            (1 - t) • σhat + t • Ahat := by simp [X₀, H₀, sub_smul, smul_sub]; abel
        rw [h1]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hcompσ, hcompA]
        dsimp only [pt, σ, A]; rw [cqChannelOutput_smul_add_smul, cqChannelOutput_pi_single]
      have hS_eq : ((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) : Matrix S S 𝕜).vonNeumannEntropy =
          (cqChannelOutput pt ρ).vonNeumannEntropy := by
        rw [← hmat_eq, vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]
      have hsum_eq : ∑ x : X, pt x * (ρ x).vonNeumannEntropy =
          (1 - t) * (∑ x : X, p x * (ρ x).vonNeumannEntropy) + t * A.vonNeumannEntropy := by
        have hterm : ∀ x : X, pt x * (ρ x).vonNeumannEntropy =
            (1 - t) * (p x * (ρ x).vonNeumannEntropy) +
              t * ((Pi.single x₀ (1 : ℝ) : X → ℝ) x * (ρ x).vonNeumannEntropy) := fun x ↦ by
          dsimp only [pt]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2; rw [Finset.sum_eq_single x₀]
        · simp [A]
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact (h (Finset.mem_univ x₀)).elim
      rw [hS_eq, ← hsum_eq, ← holevoInfo_def]; exact hp_max pt hpt
    have hderiv_phi : HasDerivAt
        (fun t : ℝ ↦ ((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) : Matrix S S 𝕜).vonNeumannEntropy -
          ((1 - t) * (∑ x : X, p x * (ρ x).vonNeumannEntropy) + t * A.vonNeumannEntropy))
        ((relativeEntropy A σ).toReal - holevoInfo p ρ) 0 := by
      have hlin : HasDerivAt
          (fun t : ℝ ↦ (1 - t) * (∑ x : X, p x * (ρ x).vonNeumannEntropy) +
            t * A.vonNeumannEntropy)
          (-(∑ x : X, p x * (ρ x).vonNeumannEntropy) + A.vonNeumannEntropy) 0 :=
        ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))).mul_const
            (∑ x : X, p x * (ρ x).vonNeumannEntropy)).fun_add
          ((hasDerivAt_id' (0 : ℝ)).mul_const A.vonNeumannEntropy)).congr_deriv (by ring)
      convert hderiv_at0.fun_sub hlin using 1; rw [hrel_hat, hSA, hSσ, holevoInfo_def]; ring
    have hnonpos : (relativeEntropy A σ).toReal - holevoInfo p ρ ≤ 0 := by
      have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t⁻¹ * (((X₀ + t • H₀ : selfAdjoint (Matrix S S 𝕜)) : Matrix S S 𝕜).vonNeumannEntropy -
            ((1 - t) * (∑ x : X, p x * (ρ x).vonNeumannEntropy) + t * A.vonNeumannEntropy) -
            holevoInfo p ρ) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
        exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht.1).le
          (sub_nonpos.mpr (hcurve_le t ⟨ht.1.le, ht.2.le⟩))
      have hval0' : (X₀ : Matrix S S 𝕜).vonNeumannEntropy -
          ∑ x : X, p x * (ρ x).vonNeumannEntropy = holevoInfo p ρ := by
        rw [holevoInfo_def]
        simpa [X₀] using congrArg (· - ∑ x : X, p x * (ρ x).vonNeumannEntropy) hSσ
      have htend := hasDerivWithinAt_iff_tendsto_slope.1
        (hderiv_phi.hasDerivWithinAt (s := Set.Ioi 0))
      rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] at htend
      refine le_of_tendsto (htend.congr' ?_) hslope_le
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne0 : t ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
      simp [slope_def_field, sub_zero, div_eq_inv_mul, hval0']
    linarith
  · have hle := coe_holevoInfo_add_relativeEntropy_eq hq.nonneg (fun x ↦ (hρ x).posSemidef)
      hdm_out.posSemidef
    have hsum_le : ∑ x : X, (q x : EReal) * relativeEntropy (ρ x) (cqChannelOutput p ρ) ≤
        ((holevoInfo p ρ : ℝ) : EReal) := by
      calc ∑ x : X, (q x : EReal) * relativeEntropy (ρ x) (cqChannelOutput p ρ)
          ≤ ∑ x : X, (q x : EReal) * ((holevoInfo p ρ : ℝ) : EReal) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hkkt x) (EReal.coe_nonneg.2 (hq.nonneg x))
        _ = ((holevoInfo p ρ : ℝ) : EReal) := by
            simp_rw [← EReal.coe_mul, ← EReal.coe_finsetSum, ← Finset.sum_mul, hq.sum_eq_one,
              one_mul]
    have hnn_d : ((holevoInfo q ρ : ℝ) : EReal) ≤
        ((holevoInfo q ρ : ℝ) : EReal) +
          relativeEntropy (cqChannelOutput q ρ) (cqChannelOutput p ρ) :=
      le_add_of_nonneg_right
        ((isDensityMatrix_cqChannelOutput hq hρ).relativeEntropy_nonneg hdm_out)
    exact EReal.coe_le_coe_iff.1 ((hnn_d.trans_eq hle).trans hsum_le)

/-- **Weak duality for Holevo capacity**:
`(cqChannelCapacity ρ : EReal) ≤ ⨅ σ : {σ // σ.IsDensityMatrix}, ⨆ x, D(ρ(x) ‖ σ)`. -/
theorem cqChannelCapacity_le_iInf_iSup_relativeEntropy [Fintype X] [Nonempty X]
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqChannelCapacity ρ : EReal) ≤
      ⨅ σ : {σ : Matrix d d 𝕜 // σ.IsDensityMatrix}, ⨆ x : X, relativeEntropy (ρ x) σ.1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have _ : Nonempty {p : X → ℝ // IsProbDist p} := ⟨⟨Pi.single x₀ 1, isProbDist_pi_single x₀⟩⟩
  refine le_iInf fun σ ↦ ?_
  have hbdd := bddAbove_range_holevoInfo hρ
  rw [cqChannelCapacity_def]
  have hsup : ∀ p : {p : X → ℝ // IsProbDist p},
      (holevoInfo p.1 ρ : EReal) ≤ ⨆ x : X, relativeEntropy (ρ x) σ.1 := fun p ↦ by
    have hle := coe_holevoInfo_add_relativeEntropy_eq p.2.nonneg (fun x ↦ (hρ x).posSemidef)
      σ.2.posSemidef
    have hnn : (holevoInfo p.1 ρ : EReal) ≤
        (holevoInfo p.1 ρ : EReal) + relativeEntropy (cqChannelOutput p.1 ρ) σ.1 :=
      le_add_of_nonneg_right ((isDensityMatrix_cqChannelOutput p.2 hρ).relativeEntropy_nonneg σ.2)
    refine (hnn.trans_eq hle).trans ?_
    calc ∑ x : X, (p.1 x : EReal) * relativeEntropy (ρ x) σ.1
        ≤ ∑ x : X, (p.1 x : EReal) * (⨆ x' : X, relativeEntropy (ρ x') σ.1) :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (le_iSup (fun x' ↦ relativeEntropy (ρ x') σ.1) x)
              (EReal.coe_nonneg.2 (p.2.nonneg x))
      _ = (∑ x : X, (p.1 x : EReal)) * (⨆ x' : X, relativeEntropy (ρ x') σ.1) := by
          rw [← EReal.sum_mul_of_nonneg fun x _ ↦ EReal.coe_nonneg.2 (p.2.nonneg x)]
      _ = ⨆ x' : X, relativeEntropy (ρ x') σ.1 := by
          rw [← EReal.coe_finsetSum, p.2.sum_eq_one, EReal.coe_one, one_mul]
  by_contra! hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨p, hp⟩ := (lt_ciSup_iff hbdd).1 (EReal.coe_lt_coe_iff.1 hr2)
  exact not_lt_of_ge (hsup p) (hr1.trans (EReal.coe_lt_coe_iff.2 hp))

/-- **Quantum minimax / information-radius theorem for Holevo capacity**:
`(cqChannelCapacity ρ : EReal) = ⨅ σ : {σ // σ.IsDensityMatrix}, ⨆ x, D(ρ(x) ‖ σ)`. -/
theorem cqChannelCapacity_eq_iInf_iSup_relativeEntropy [Fintype X] [Nonempty X]
    {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqChannelCapacity ρ : EReal) =
      ⨅ σ : {σ : Matrix d d 𝕜 // σ.IsDensityMatrix}, ⨆ x : X, relativeEntropy (ρ x) σ.1 := by
  obtain ⟨p, hp, hp_cap, hp_max⟩ := exists_isMax_holevoInfo hρ
  refine le_antisymm (cqChannelCapacity_le_iInf_iSup_relativeEntropy hρ) ?_
  have hσ_dm : (cqChannelOutput p ρ).IsDensityMatrix := isDensityMatrix_cqChannelOutput hp hρ
  refine (iInf_le (fun σ : {σ : Matrix d d 𝕜 // σ.IsDensityMatrix} ↦
    ⨆ x : X, relativeEntropy (ρ x) σ.1) ⟨cqChannelOutput p ρ, hσ_dm⟩).trans ?_
  rw [← hp_cap]
  exact iSup_le ((holevoInfo_isMax_iff_kkt hp hρ).1 hp_max)

/-- **Uniqueness of the minimizing quantum minimax density matrix**: any density matrix `σ` with
`⨆ x, D(ρ(x) ‖ σ) ≤ cqChannelCapacity ρ` equals the unique optimal output `cqChannelOutput p ρ`
of any capacity-achieving input `p`. -/
theorem eq_cqChannelOutput_of_iSup_relativeEntropy_le [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) {ρ : X → Matrix d d 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix)
    (hp_cap : holevoInfo p ρ = cqChannelCapacity ρ) {σ : Matrix d d 𝕜}
    (hσ : σ.IsDensityMatrix) (hle : (⨆ x : X, relativeEntropy (ρ x) σ) ≤ cqChannelCapacity ρ) :
    σ = cqChannelOutput p ρ := by
  have hdon := coe_holevoInfo_add_relativeEntropy_eq hp.nonneg (fun x ↦ (hρ x).posSemidef)
    hσ.posSemidef
  have hsum_le : ∑ x : X, (p x : EReal) * relativeEntropy (ρ x) σ ≤
      (cqChannelCapacity ρ : EReal) := by
    calc ∑ x : X, (p x : EReal) * relativeEntropy (ρ x) σ
        ≤ ∑ x : X, (p x : EReal) * (⨆ x' : X, relativeEntropy (ρ x') σ) :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (le_iSup (fun x' ↦ relativeEntropy (ρ x') σ) x)
              (EReal.coe_nonneg.2 (hp.nonneg x))
      _ = (∑ x : X, (p x : EReal)) * (⨆ x' : X, relativeEntropy (ρ x') σ) := by
          rw [← EReal.sum_mul_of_nonneg fun x _ ↦ EReal.coe_nonneg.2 (hp.nonneg x)]
      _ = ⨆ x' : X, relativeEntropy (ρ x') σ := by
          rw [← EReal.coe_finsetSum, hp.sum_eq_one, EReal.coe_one, one_mul]
      _ ≤ (cqChannelCapacity ρ : EReal) := hle
  rw [← hdon, hp_cap] at hsum_le
  have hrel_le : relativeEntropy (cqChannelOutput p ρ) σ ≤ 0 := by
    by_contra! hpos
    have hgt : (cqChannelCapacity ρ : EReal) <
        (cqChannelCapacity ρ : EReal) + relativeEntropy (cqChannelOutput p ρ) σ := by
      have hlt := EReal.add_lt_add_left_coe hpos (cqChannelCapacity ρ)
      rwa [add_zero] at hlt
    exact not_lt_of_ge hsum_le hgt
  have hdm_out : (cqChannelOutput p ρ).IsDensityMatrix := isDensityMatrix_cqChannelOutput hp hρ
  exact ((hdm_out.relativeEntropy_eq_zero_iff hσ).1
    (le_antisymm hrel_le (hdm_out.relativeEntropy_nonneg hσ))).symm

end HolevoCapacityKKTMinimax

section Witnesses

private def fin2DiagProj (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i : Fin 2 ↦ if i = k then (1 : ℂ) else 0

private lemma fin2DiagProj_isDensityMatrix (k : Fin 2) : (fin2DiagProj k).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> fin_cases k <;> norm_num, ?_⟩
  fin_cases k <;> simp [fin2DiagProj, trace_diagonal]

private lemma fin2DiagProj_vonNeumannEntropy (k : Fin 2) :
    (fin2DiagProj k).vonNeumannEntropy = 0 := by
  have hk := (fin2DiagProj_isDensityMatrix k).isHermitian
  have hzero_one : ∀ i : Fin 2, hk.eigenvalues i = 0 ∨ hk.eigenvalues i = 1 := fun i ↦ by
    have hidem : fin2DiagProj k * fin2DiagProj k = fin2DiagProj k := by
      ext a b; fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [fin2DiagProj, Matrix.mul_apply]
    have hmul : (hk.eigenvalues i * hk.eigenvalues i : ℝ) •
          (hk.eigenvectorBasis i : Fin 2 → ℂ) =
        hk.eigenvalues i • (hk.eigenvectorBasis i : Fin 2 → ℂ) := by
      have hv := hk.mulVec_eigenvectorBasis i
      calc (hk.eigenvalues i * hk.eigenvalues i : ℝ) •
            (hk.eigenvectorBasis i : Fin 2 → ℂ)
          = hk.eigenvalues i • (fin2DiagProj k *ᵥ (hk.eigenvectorBasis i : Fin 2 → ℂ)) := by
            rw [mul_smul, ← hv]
        _ = fin2DiagProj k *ᵥ (fin2DiagProj k *ᵥ hk.eigenvectorBasis i) := by
            rw [← Matrix.mulVec_smul, ← hv]
        _ = hk.eigenvalues i • (hk.eigenvectorBasis i : Fin 2 → ℂ) := by
            rw [Matrix.mulVec_mulVec, hidem, hv]
    have hne : (hk.eigenvectorBasis i : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by
      have hnorm := hk.eigenvectorBasis.norm_eq_one i
      have hzero : hk.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
      simp [hzero] at hnorm
    have heqR : hk.eigenvalues i * hk.eigenvalues i = hk.eigenvalues i :=
      smul_left_injective ℝ hne hmul
    rcases mul_eq_zero.mp (by linarith : hk.eigenvalues i * (hk.eigenvalues i - 1) = 0) with
      h | h <;> [exact Or.inl h; exact Or.inr (sub_eq_zero.mp h)]
  rw [hk.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hzero_one i with hi | hi <;> simp [hi]

private def fin2PlusProj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)

private lemma fin2PlusProj_isDensityMatrix : fin2PlusProj.IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [fin2PlusProj]) fun x ↦ ?_,
    by simp [fin2PlusProj, trace]⟩
  have hmul : (star x) ⬝ᵥ (fin2PlusProj *ᵥ x) =
      ((2⁻¹ : ℝ) : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) := by
    simp [fin2PlusProj, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hmul]
  exact mul_nonneg (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹)) (star_mul_self_nonneg _)

private lemma fin2PlusProj_vonNeumannEntropy : fin2PlusProj.vonNeumannEntropy = 0 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -(Real.sqrt 2 : ℂ)⁻¹ else (Real.sqrt 2 : ℂ)⁻¹
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num [← Complex.ofReal_inv, ← Complex.ofReal_mul] <;>
      ring_nf <;> norm_num [Real.sq_sqrt]
  have hconj : fin2PlusProj = U * fin2DiagProj 0 * Uᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, fin2DiagProj, fin2PlusProj, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num [← Complex.ofReal_inv, ← Complex.ofReal_mul] <;>
      field_simp <;> norm_num [Real.sq_sqrt]
  rw [hconj, vonNeumannEntropy_conj_of_conjTranspose_mul_self hU, fin2DiagProj_vonNeumannEntropy 0]

/-- **Non-commuting CQ qubit witness**: the pure-state channel sending `false ↦ |0⟩⟨0|` and
`true ↦ |+⟩⟨+|` has `S(ρ false) = S(ρ true) = 0`, non-commuting signal states, and
`0 < χ*(ρ) < Real.log 2`. -/
theorem exists_noncommuting_cqChannel_capacity_witness :
    ∃ ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x, (ρ x).IsDensityMatrix) ∧
      (ρ false).vonNeumannEntropy = 0 ∧ (ρ true).vonNeumannEntropy = 0 ∧
      ρ false * ρ true ≠ ρ true * ρ false ∧
      0 < cqChannelCapacity ρ ∧ cqChannelCapacity ρ < Real.log 2 := by
  let ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b ↦ if b then fin2PlusProj else fin2DiagProj 0
  have hρ_dm : ∀ b : Bool, (ρ b).IsDensityMatrix := fun b ↦ by
    cases b <;> simp [ρ, fin2DiagProj_isDensityMatrix 0, fin2PlusProj_isDensityMatrix]
  have hρ0_ent : (ρ false).vonNeumannEntropy = 0 := by
    simpa [ρ] using fin2DiagProj_vonNeumannEntropy 0
  have hρ1_ent : (ρ true).vonNeumannEntropy = 0 := by
    simpa [ρ] using fin2PlusProj_vonNeumannEntropy
  have hnc : ρ false * ρ true ≠ ρ true * ρ false := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [ρ, fin2DiagProj, fin2PlusProj, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hpos : 0 < cqChannelCapacity ρ := by
    let u : Bool → ℝ := fun _ ↦ 2⁻¹
    have hu : IsProbDist u := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [u]⟩
    refine lt_of_lt_of_le ?_ (holevoInfo_le_cqChannelCapacity hu hρ_dm)
    refine lt_of_le_of_ne (holevoInfo_nonneg hu fun b ↦ (hρ_dm b).posSemidef) fun h0 ↦ ?_
    have hall := (holevoInfo_eq_zero_iff hu hρ_dm).1 h0.symm
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      ((hall false (by simp [u])).trans (hall true (by simp [u])).symm)
    simp [ρ, fin2DiagProj, fin2PlusProj] at h01
  have hlt : cqChannelCapacity ρ < Real.log 2 := by
    obtain ⟨p, hp, hp_cap, _⟩ := exists_isMax_holevoInfo hρ_dm
    refine lt_of_le_of_ne (by simpa using cqChannelCapacity_le_log_card hρ_dm) fun heq ↦ ?_
    set σ := cqChannelOutput p ρ
    have hσ_dm : σ.IsDensityMatrix := isDensityMatrix_cqChannelOutput hp hρ_dm
    have hS_le : σ.vonNeumannEntropy ≤ Real.log 2 := by
      simpa using hσ_dm.vonNeumannEntropy_le_log_card
    have hS_ge : Real.log 2 ≤ σ.vonNeumannEntropy := by
      have hnn : 0 ≤ ∑ b : Bool, p b * (ρ b).vonNeumannEntropy :=
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp.nonneg b) (hρ_dm b).vonNeumannEntropy_nonneg
      have hchi := holevoInfo_def p ρ
      linarith
    let σ0 : Matrix (Fin 2) (Fin 2) ℂ :=
      ((Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    have hrel0 : relativeEntropy σ σ0 = 0 := by
      rw [hσ_dm.isHermitian.relativeEntropy_smul_one (by simp), hσ_dm.re_trace, mul_one,
        Fintype.card_fin, Nat.cast_ofNat, Real.log_inv, le_antisymm hS_le hS_ge]; simp
    have hσ_eq : σ = σ0 :=
      (hσ_dm.relativeEntropy_eq_zero_iff isDensityMatrix_inv_card_smul_one).1 hrel0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Complex.re (M 0 1)) hσ_eq
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Complex.re (M 1 1)) hσ_eq
    simp only [σ, cqChannelOutput_def, Fintype.sum_bool, ρ, fin2DiagProj, fin2PlusProj, σ0,
      Fintype.card_fin, Nat.cast_ofNat] at h01 h11
    norm_num at h01 h11; linarith
  exact ⟨ρ, hρ_dm, hρ0_ent, hρ1_ent, hnc, hpos, hlt⟩

/-- **Boundary-support KKT violation witness**: on `X := Bool` and `d := Fin 2` over `ℂ`, taking
`ρ⊥(false) = |0⟩⟨0|` and `ρ⊥(true) = |1⟩⟨1|` gives `χ*(ρ⊥) = log 2`, while the boundary Dirac
input `Pi.single false 1` fails kernel inclusion (`D(ρ⊥(true) ‖ cqChannelOutput p ρ⊥) = ⊤`)
and yields `χ(Pi.single false 1, ρ⊥) = 0 < log 2`. -/
theorem exists_cqChannel_kkt_kernel_violation_witness :
    ∃ ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x, (ρ x).IsDensityMatrix) ∧
      cqChannelCapacity ρ = Real.log 2 ∧
      ¬ LinearMap.ker (cqChannelOutput (Pi.single false (1 : ℝ)) ρ).mulVecLin ≤
        LinearMap.ker (ρ true).mulVecLin ∧
      relativeEntropy (ρ true) (cqChannelOutput (Pi.single false (1 : ℝ)) ρ) = ⊤ ∧
      holevoInfo (Pi.single false (1 : ℝ)) ρ = 0 := by
  let ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b ↦ if b then fin2DiagProj 1 else fin2DiagProj 0
  have hρ_dm : ∀ b : Bool, (ρ b).IsDensityMatrix := fun b ↦ by
    cases b <;> simp [ρ, fin2DiagProj_isDensityMatrix]
  let u : Bool → ℝ := fun _ ↦ 2⁻¹
  have hu : IsProbDist u := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [u]⟩
  have hu_out : cqChannelOutput u ρ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cqChannelOutput_def, u, ρ, fin2DiagProj]
  have hu_chi : holevoInfo u ρ = Real.log 2 := by
    rw [holevoInfo_def, hu_out, Fintype.sum_bool]
    have hmax : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).vonNeumannEntropy = Real.log 2 := by
      simpa using (vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
    simp [u, ρ, fin2DiagProj_vonNeumannEntropy, hmax]
  have hcap : cqChannelCapacity ρ = Real.log 2 :=
    le_antisymm (by simpa using cqChannelCapacity_le_log_card hρ_dm)
      (hu_chi ▸ holevoInfo_le_cqChannelCapacity hu hρ_dm)
  have hnot_ker : ¬ LinearMap.ker (cqChannelOutput (Pi.single false (1 : ℝ)) ρ).mulVecLin ≤
      LinearMap.ker (ρ true).mulVecLin := fun hsub ↦ by
    have hmem : Pi.single (1 : Fin 2) (1 : ℂ) ∈
        LinearMap.ker (cqChannelOutput (Pi.single false (1 : ℝ)) ρ).mulVecLin := by
      rw [cqChannelOutput_pi_single, LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i <;> simp [ρ, fin2DiagProj, mulVec]
    have h1_eval := congrArg (fun v : Fin 2 → ℂ ↦ v 1) (LinearMap.mem_ker.mp (hsub hmem))
    simp [ρ, fin2DiagProj, mulVec] at h1_eval
  exact ⟨ρ, hρ_dm, hcap, hnot_ker, relativeEntropy_of_not_ker_le hnot_ker,
    holevoInfo_pi_single false ρ⟩

/-- **Boundary-support quantum KKT equality witness**: on `X := Fin 3` and `d := Fin 2` over `ℂ`,
the boundary distribution `(1/2, 1/2, 0)` achieves `χ*(ρ) = log 2`, and the zero-weight symbol `2`
satisfies `D(ρ 2 ‖ cqChannelOutput p ρ) = log 2 = χ*(ρ)`. -/
theorem exists_cqChannel_boundary_support_witness :
    ∃ (ρ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 3 → ℝ),
      (∀ x, (ρ x).IsDensityMatrix) ∧ IsProbDist p ∧ p 2 = 0 ∧
      holevoInfo p ρ = cqChannelCapacity ρ ∧ cqChannelCapacity ρ = Real.log 2 ∧
      relativeEntropy (ρ 2) (cqChannelOutput p ρ) = ((cqChannelCapacity ρ : ℝ) : EReal) := by
  let ρ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![fin2DiagProj 0, fin2DiagProj 1, fin2PlusProj]
  let p : Fin 3 → ℝ := ![2⁻¹, 2⁻¹, 0]
  have hρ_dm : ∀ x : Fin 3, (ρ x).IsDensityMatrix := fun x ↦ by
    fin_cases x <;> simp [ρ, fin2DiagProj_isDensityMatrix, fin2PlusProj_isDensityMatrix]
  have hp_dist : IsProbDist p := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ by fin_cases x <;> norm_num [p], by norm_num [p]⟩
  have hσ_eq : cqChannelOutput p ρ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cqChannelOutput_def, Fin.sum_univ_three, p, ρ, fin2DiagProj, fin2PlusProj]
  have hchi : holevoInfo p ρ = Real.log 2 := by
    rw [holevoInfo_def, hσ_eq, Fin.sum_univ_three]
    have hmax : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).vonNeumannEntropy = Real.log 2 := by
      simpa using (vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
    simp [p, ρ, fin2DiagProj_vonNeumannEntropy, fin2PlusProj_vonNeumannEntropy, hmax]
  have hcap : cqChannelCapacity ρ = Real.log 2 :=
    le_antisymm (by simpa using cqChannelCapacity_le_log_card hρ_dm)
      (hchi ▸ holevoInfo_le_cqChannelCapacity hp_dist hρ_dm)
  have hrel2 :
      relativeEntropy (ρ 2) (cqChannelOutput p ρ) = ((cqChannelCapacity ρ : ℝ) : EReal) := by
    rw [hσ_eq, hcap, (hρ_dm 2).isHermitian.relativeEntropy_smul_one (by norm_num),
      (hρ_dm 2).re_trace, mul_one, Real.log_inv]
    simp [ρ, fin2PlusProj_vonNeumannEntropy]
  exact ⟨ρ, p, hρ_dm, hp_dist, by simp [p], hchi.trans hcap.symm, hcap, hrel2⟩

end Witnesses

end InformationTheory
