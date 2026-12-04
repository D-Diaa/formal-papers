module

public import PaperLib.Optimization.FirstOrder.LeaveOneOut

import PaperLib.Statistics.HighDimensional.ComplexWignerTail
import PaperLib.Statistics.HighDimensional.PhaseSyncContraction
import PaperLib.Statistics.HighDimensional.PhaseSyncSpectral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Near-Optimal Phase Synchronization via Generalized Power Method and SDP Tightness

Unconditional proofs under standard Lean axioms of the Zhong–Boumal (2018) near-optimal recovery
theorems for complex phase synchronization via the Generalized Power Method (GPM) and semidefinite
programming (SDP) relaxation, together with canonical spectral/SDP predicates, convergence and
MLE-uniqueness corollaries, the noiseless (`σ = 0`) base case, and a signal-loss sharpness
counterexample.

## Main declarations

- `Optimization.IsPrincipalUnitEigenvector`, `Optimization.exists_isPrincipalUnitEigenvector`:
  Rayleigh-quotient characterization and compactness existence of principal unit eigenvectors.
- `Optimization.phaseSyncSDPFeasible`, `Optimization.outerSelf_mem_phaseSyncSDPFeasible`,
  `Optimization.IsPhaseSyncSDPSolution`, `Optimization.trace_mul_outerSelf`: canonical Hermitian
  semidefinite relaxation for complex phase synchronization on `complexUnitTorus n`.
- `Optimization.zhong_boumal_phaseSync_gpm`: linear convergence of GPM from `z_ppal` and
  `torusProj z_ppal` (Zhong & Boumal 2018, Theorems 3.1 & 4.2).
- `Optimization.zhong_boumal_phaseSync_sdp_exact`: rank-one exactness of the phase-synchronization
  SDP (Zhong & Boumal 2018, Theorem 4.1).
- `Optimization.zhong_boumal_gpm_tendsto`, `Optimization.zhong_boumal_mle_unique_up_to_phase`,
  `Optimization.zhong_boumal_sdp_exact_pos_prob`: corollaries for asymptotic GPM convergence,
  uniqueness of the MLE up to global phase, and positive probability in large dimension.
- `Optimization.noiseless_phaseSync_gpm_and_sdp_exact`,
  `Optimization.noiseless_phaseSync_gpm_torusProj`, `Optimization.noiseless_phaseSync_prob_one`:
  unconditional noiseless (`σ = 0`) base cases under standard Lean axioms.
- `Optimization.phaseSync_sdp_nonunique_zero_cost`: signal-loss (`C = 0`, `n = 2`) sharpness
  counterexample under standard Lean axioms exhibiting both rank-2 (`1`) and rank-1 SDP solutions.

## References

- Yiqiao Zhong and Nicolas Boumal, *Near-optimal bounds for phase synchronization*, SIAM Journal on
  Optimization, 28(2):989–1016, 2018.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric PaperLib.Optimization Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Optimization

/-! ### 1. Principal Unit Eigenvectors and Phase Synchronization SDP Relaxation -/

section PrincipalEigenvectorAndSDP

/-- `z_ppal` is a principal unit eigenvector of `C : Matrix (Fin n) (Fin n) ℂ` in the variational
sense: `‖z_ppal‖ = 1` (or `n = 0`) and `z_ppal` maximizes the real Rayleigh form
`w ↦ Re(w^* C w)` over the unit sphere `{w | ‖w‖ = 1}`. -/
def IsPrincipalUnitEigenvector {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (z_ppal : EuclideanSpace ℂ (Fin n)) : Prop :=
  (‖z_ppal‖ = 1 ∨ n = 0) ∧
    ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z_ppal.ofLp ⬝ᵥ (C *ᵥ z_ppal.ofLp)).re

/-- Definitional expansion of `Optimization.IsPrincipalUnitEigenvector`. -/
theorem isPrincipalUnitEigenvector_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (z_ppal : EuclideanSpace ℂ (Fin n)) :
    IsPrincipalUnitEigenvector C z_ppal ↔
      (‖z_ppal‖ = 1 ∨ n = 0) ∧
        ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
          (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z_ppal.ofLp ⬝ᵥ (C *ᵥ z_ppal.ofLp)).re :=
  Iff.rfl

@[simp, grind =]
theorem isPrincipalUnitEigenvector_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    {z_ppal : EuclideanSpace ℂ (Fin n)} :
    IsPrincipalUnitEigenvector C z_ppal ↔
      (‖z_ppal‖ = 1 ∨ n = 0) ∧
        ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
          (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z_ppal.ofLp ⬝ᵥ (C *ᵥ z_ppal.ofLp)).re :=
  Iff.rfl

/-- For `1 ≤ n`, every principal unit eigenvector has unit Euclidean norm. -/
theorem IsPrincipalUnitEigenvector.norm_eq_one {n : ℕ} (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℂ} {z_ppal : EuclideanSpace ℂ (Fin n)}
    (hz : IsPrincipalUnitEigenvector C z_ppal) : ‖z_ppal‖ = 1 :=
  hz.1.resolve_right (by omega)

/-- Existence of a principal unit eigenvector for every `C : Matrix (Fin n) (Fin n) ℂ`, proved by
compactness of the unit sphere `Metric.sphere 0 1`. -/
theorem exists_isPrincipalUnitEigenvector (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z_ppal : EuclideanSpace ℂ (Fin n), IsPrincipalUnitEigenvector C z_ppal := by
  by_cases hn : n = 0
  · refine ⟨0, Or.inr hn, fun w hw ↦ ?_⟩
    subst hn
    have hw0 : w = 0 := Subsingleton.elim w 0
    simp [hw0] at hw
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hpos⟩ (1 : ℂ), ?_⟩
      simp
    have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
        (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) := by
      simp only [dotProduct, mulVec]; fun_prop
    obtain ⟨z_ppal, hz_mem, hz_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn hne hcont.continuousOn
    refine ⟨z_ppal, Or.inl (mem_sphere_zero_iff_norm.mp hz_mem), fun w hw ↦ ?_⟩
    exact hz_max (mem_sphere_zero_iff_norm.mpr hw)

/-- Feasible set of the Hermitian semidefinite relaxation for complex phase synchronization:
positive semidefinite matrices with unit diagonal. -/
def phaseSyncSDPFeasible (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {U | U.PosSemidef ∧ ∀ k : Fin n, U k k = 1}

/-- Definitional expansion of `Optimization.phaseSyncSDPFeasible`. -/
theorem phaseSyncSDPFeasible_def (n : ℕ) :
    phaseSyncSDPFeasible n = {U | U.PosSemidef ∧ ∀ k : Fin n, U k k = 1} := rfl

@[simp, grind =]
theorem mem_phaseSyncSDPFeasible_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} :
    U ∈ phaseSyncSDPFeasible n ↔ U.PosSemidef ∧ ∀ k : Fin n, U k k = 1 := Iff.rfl

/-- The identity matrix belongs to `phaseSyncSDPFeasible n`. -/
theorem one_mem_phaseSyncSDPFeasible (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ phaseSyncSDPFeasible n :=
  ⟨Matrix.PosSemidef.one, fun _ ↦ by simp⟩

/-- Every rank-one lift `z z^*` of a vector `z ∈ complexUnitTorus n` belongs to
`phaseSyncSDPFeasible n`. -/
theorem outerSelf_mem_phaseSyncSDPFeasible {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ complexUnitTorus n) :
    Matrix.vecMulVec z.ofLp (star z.ofLp) ∈ phaseSyncSDPFeasible n := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star z.ofLp, fun k ↦ ?_⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hz k, one_pow, Complex.ofReal_one]

/-- Trace-quadratic identity `(C * (z z^*)).trace = z^* C z`. -/
theorem trace_mul_outerSelf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (C * Matrix.vecMulVec z.ofLp (star z.ofLp)).trace = star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Equality of rank-one lifts `z₁ z₁^* = z₂ z₂^*` on `complexUnitTorus n` implies
`phaseSyncDist z₁ z₂ = 0` (i.e. `z₁` and `z₂` agree up to a global phase). -/
theorem phaseSyncDist_eq_zero_of_outerSelf_eq {n : ℕ} (hn : 1 ≤ n)
    {z₁ z₂ : EuclideanSpace ℂ (Fin n)} (hz₁ : z₁ ∈ complexUnitTorus n)
    (hz₂ : z₂ ∈ complexUnitTorus n)
    (heq : Matrix.vecMulVec z₁.ofLp (star z₁.ofLp) =
      Matrix.vecMulVec z₂.ofLp (star z₂.ofLp)) :
    phaseSyncDist z₁ z₂ = 0 := by
  let k₀ : Fin n := ⟨0, by omega⟩
  let w : ℂ := z₁ k₀ * star (z₂ k₀)
  have hw_norm : ‖w‖ = 1 := by simp [w, hz₁ k₀, hz₂ k₀]
  have hz_eq : z₁ = w • z₂ := by
    ext k
    have hkl := congr_fun (congr_fun heq k) k₀
    simp only [Matrix.vecMulVec_apply, Pi.star_apply] at hkl
    have hunit : star (z₁ k₀) * z₁ k₀ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hz₁ k₀]; norm_num
    change z₁ k = w * z₂ k
    calc z₁ k = z₁ k * (star (z₁ k₀) * z₁ k₀) := by rw [hunit, mul_one]
      _ = (z₁ k * star (z₁ k₀)) * z₁ k₀ := by ring
      _ = (z₂ k * star (z₂ k₀)) * z₁ k₀ := by rw [hkl]
      _ = w * z₂ k := by simp only [w]; ring
  have hle : phaseSyncDist z₁ z₂ ≤ 0 :=
    (phaseSyncDist_le_norm_sub_smul z₁ z₂ hw_norm).trans_eq (by rw [hz_eq, sub_self, norm_zero])
  exact le_antisymm hle (phaseSyncDist_nonneg z₁ z₂)

/-- `U` is a global minimizer of the phase-synchronization semidefinite program
$\min \{-\mathrm{Re}\,\mathrm{tr}(C U) : U \succeq 0,\; \forall k,\, U_{k,k} = 1\}$. -/
def IsPhaseSyncSDPSolution {n : ℕ} (C U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U ∈ phaseSyncSDPFeasible n ∧
    ∀ V ∈ phaseSyncSDPFeasible n, (-(C * U).trace.re) ≤ (-(C * V).trace.re)

/-- Definitional expansion of `Optimization.IsPhaseSyncSDPSolution`. -/
theorem isPhaseSyncSDPSolution_def {n : ℕ} (C U : Matrix (Fin n) (Fin n) ℂ) :
    IsPhaseSyncSDPSolution C U ↔
      U ∈ phaseSyncSDPFeasible n ∧
        ∀ V ∈ phaseSyncSDPFeasible n, (-(C * U).trace.re) ≤ (-(C * V).trace.re) :=
  Iff.rfl

@[simp, grind =]
theorem isPhaseSyncSDPSolution_iff {n : ℕ} {C U : Matrix (Fin n) (Fin n) ℂ} :
    IsPhaseSyncSDPSolution C U ↔
      U ∈ phaseSyncSDPFeasible n ∧
        ∀ V ∈ phaseSyncSDPFeasible n, (-(C * U).trace.re) ≤ (-(C * V).trace.re) :=
  Iff.rfl

/-- Whenever a rank-one lift `z z^*` (`z ∈ complexUnitTorus n`) solves the SDP, `z` is a global
maximizer of `w ↦ Re(w^* C w)` over `complexUnitTorus n`. -/
theorem isMaxOn_quadForm_of_isPhaseSyncSDPSolution_outerSelf {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hsdp : IsPhaseSyncSDPSolution C (Matrix.vecMulVec z.ofLp (star z.ofLp))) :
    IsMaxOn (fun w : EuclideanSpace ℂ (Fin n) ↦ (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re)
      (complexUnitTorus n) z := by
  intro w hw
  have hle := hsdp.2 (Matrix.vecMulVec w.ofLp (star w.ofLp)) (outerSelf_mem_phaseSyncSDPFeasible hw)
  rw [trace_mul_outerSelf, trace_mul_outerSelf] at hle
  change (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re
  linarith

end PrincipalEigenvectorAndSDP

/-! ### 2. Unconditional Noiseless Base Case and Signal-Loss Sharpness Counterexample -/

section BaseAndSharpness

private lemma re_mul_entry_le_one_of_mem_phaseSyncSDPFeasible {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ phaseSyncSDPFeasible n)
    (l k : Fin n) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (star a * U l k * b).re ≤ 1 := by
  let x : Fin n → ℂ := Pi.single l a
  let y : Fin n → ℂ := Pi.single k b
  let v : Fin n → ℂ := x - y
  have hnonneg : 0 ≤ (star v ⬝ᵥ (U *ᵥ v)).re := by
    have hle := (Complex.le_def.mp (hU.1.dotProduct_mulVec_nonneg v)).1
    simpa using hle
  have hbilin (p q : Fin n) (c d : ℂ) :
      star (Pi.single p c : Fin n → ℂ) ⬝ᵥ (U *ᵥ Pi.single q d) = star c * U p q * d := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_eq_single p
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hi]) (by simp),
      Finset.sum_eq_single q
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp [mul_assoc]
  have hexpand : star v ⬝ᵥ (U *ᵥ v) =
      star a * U l l * a + star b * U k k * b -
        star a * U l k * b - star b * U k l * a := by
    have hmul : U *ᵥ v = U *ᵥ x - U *ᵥ y := by simp [v, mulVec_sub]
    rw [hmul, show star v = star x - star y from star_sub x y, sub_dotProduct, dotProduct_sub,
      dotProduct_sub]
    simp only [x, y, hbilin]
    ring
  have ha_sq : star a * U l l * a = 1 := by
    rw [hU.2 l, mul_one, Complex.star_def, Complex.conj_mul', ha]; norm_num
  have hb_sq : star b * U k k * b = 1 := by
    rw [hU.2 k, mul_one, Complex.star_def, Complex.conj_mul', hb]; norm_num
  have hconj : star b * U k l * a = star (star a * U l k * b) := by
    have hUkl : U k l = star (U l k) := (hU.1.isHermitian.apply k l).symm
    rw [hUkl, star_mul, star_mul, star_star]; ring
  rw [hexpand, ha_sq, hb_sq, hconj] at hnonneg
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.star_def,
    Complex.conj_re] at hnonneg
  simp only [Complex.star_def]
  linarith

private lemma norm_entry_le_one_of_mem_phaseSyncSDPFeasible {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ phaseSyncSDPFeasible n) (l k : Fin n) :
    ‖U l k‖ ≤ 1 := by
  by_cases h0 : U l k = 0
  · simp [h0]
  · let b : ℂ := ((‖U l k‖⁻¹ : ℝ) : ℂ) * star (U l k)
    have hb : ‖b‖ = 1 := by
      simp [b, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have hle := re_mul_entry_le_one_of_mem_phaseSyncSDPFeasible hU l k norm_one hb
    have hval : star (1 : ℂ) * U l k * b = (‖U l k‖ : ℂ) := by
      simp only [star_one, one_mul, b]
      calc U l k * (((‖U l k‖⁻¹ : ℝ) : ℂ) * star (U l k))
          = ((‖U l k‖⁻¹ : ℝ) : ℂ) * (U l k * star (U l k)) := by ring
        _ = ((‖U l k‖⁻¹ : ℝ) : ℂ) * ((‖U l k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = (‖U l k‖ : ℂ) := by
            rw [← Complex.ofReal_mul, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h0)]
    rwa [hval, Complex.ofReal_re] at hle

/-- Unconditional noiseless SDP tightness (`σ = 0`): for `C = z_s z_s^*`
(`z_s ∈ complexUnitTorus n`), the rank-one matrix `C` is the unique global minimizer of the
phase-synchronization SDP. -/
theorem noiseless_phaseSync_sdp_exact {n : ℕ} {z_s : EuclideanSpace ℂ (Fin n)}
    (hz_s : z_s ∈ complexUnitTorus n) (U : Matrix (Fin n) (Fin n) ℂ) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)
    IsPhaseSyncSDPSolution C U ↔ U = C := by
  intro C
  have htrace_expand (V : Matrix (Fin n) (Fin n) ℂ) :
      (C * V).trace.re = ∑ l : Fin n, ∑ k : Fin n, (star (z_s l) * V l k * z_s k).re := by
    simp only [C, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ring
  have htrace_le (V : Matrix (Fin n) (Fin n) ℂ) (hV : V ∈ phaseSyncSDPFeasible n) :
      (C * V).trace.re ≤ (n : ℝ) ^ 2 := by
    rw [htrace_expand V]
    calc ∑ l : Fin n, ∑ k : Fin n, (star (z_s l) * V l k * z_s k).re
        ≤ ∑ _l : Fin n, ∑ _k : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦
            re_mul_entry_le_one_of_mem_phaseSyncSDPFeasible hV l k (hz_s l) (hz_s k)
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have htrace_C : (C * C).trace.re = (n : ℝ) ^ 2 := by
    rw [htrace_expand C]
    have hterm (l k : Fin n) : (star (z_s l) * C l k * z_s k).re = 1 := by
      have hl : star (z_s l) * z_s l = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hz_s l]; norm_num
      have hk : star (z_s k) * z_s k = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hz_s k]; norm_num
      have hprod : star (z_s l) * C l k * z_s k = 1 := by
        simp only [C, Matrix.vecMulVec_apply, Pi.star_apply]
        calc star (z_s l) * (z_s l * star (z_s k)) * z_s k
            = (star (z_s l) * z_s l) * (star (z_s k) * z_s k) := by ring
          _ = 1 := by rw [hl, hk, mul_one]
      rw [hprod, Complex.one_re]
    simp_rw [hterm]
    simp [sq]
  constructor
  · intro hsol
    have hge : (n : ℝ) ^ 2 ≤ (C * U).trace.re := by
      have hle := hsol.2 C (outerSelf_mem_phaseSyncSDPFeasible hz_s)
      linarith [htrace_C]
    have hsum_eq :
        ∑ l : Fin n, ∑ k : Fin n, (star (z_s l) * U l k * z_s k).re =
          ∑ _l : Fin n, ∑ _k : Fin n, (1 : ℝ) := by
      have heq_n2 : (C * U).trace.re = (n : ℝ) ^ 2 :=
        le_antisymm (htrace_le U hsol.1) hge
      rw [← htrace_expand U, heq_n2]; simp [sq]
    have hrow_eq : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        ∑ k : Fin n, (star (z_s l) * U l k * z_s k).re = ∑ _k : Fin n, (1 : ℝ) :=
      (Finset.sum_eq_sum_iff_of_le fun l _ ↦ Finset.sum_le_sum fun k _ ↦
        re_mul_entry_le_one_of_mem_phaseSyncSDPFeasible hsol.1 l k (hz_s l) (hz_s k)).mp hsum_eq
    ext l k
    have hre : (star (z_s l) * U l k * z_s k).re = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦
        re_mul_entry_le_one_of_mem_phaseSyncSDPFeasible hsol.1 l j (hz_s l) (hz_s j)).mp
        (hrow_eq l (Finset.mem_univ l)) k (Finset.mem_univ k)
    set w : ℂ := star (z_s l) * U l k * z_s k
    have hw_norm : ‖w‖ ≤ 1 := by
      simp only [w, norm_mul, norm_star, hz_s l, hz_s k, one_mul, mul_one]
      exact norm_entry_le_one_of_mem_phaseSyncSDPFeasible hsol.1 l k
    have hw_im : w.im = 0 := by
      have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        have h1 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have h2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        linarith
      rw [hre] at hsq
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w.im])
    have hw_eq : w = 1 := Complex.ext hre hw_im
    have hl : z_s l * star (z_s l) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hz_s l]; norm_num
    have hk : z_s k * star (z_s k) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hz_s k]; norm_num
    simp only [C, Matrix.vecMulVec_apply, Pi.star_apply]
    calc U l k = (z_s l * star (z_s l)) * U l k * (z_s k * star (z_s k)) := by
          rw [hl, hk, one_mul, mul_one]
      _ = z_s l * w * star (z_s k) := by simp only [w]; ring
      _ = z_s l * star (z_s k) := by rw [hw_eq, mul_one]
  · rintro rfl
    refine ⟨outerSelf_mem_phaseSyncSDPFeasible hz_s, fun V hV ↦ ?_⟩
    linarith [htrace_C, htrace_le V hV]

private lemma bessel_sub_smul_unitTorus {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    (w : EuclideanSpace ℂ (Fin n)) :
    let s : ℂ := star z_s.ofLp ⬝ᵥ w.ofLp
    ‖w - ((((n : ℝ)⁻¹ : ℝ) : ℂ) * s) • z_s‖ ^ 2 = ‖w‖ ^ 2 - ‖s‖ ^ 2 / (n : ℝ) := by
  intro s
  let a : ℂ := (((n : ℝ)⁻¹ : ℝ) : ℂ) * s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpoint (k : Fin n) :
      ‖w k - a * z_s k‖ ^ 2 =
        ‖w k‖ ^ 2 + ‖a‖ ^ 2 - 2 * (star a * (star (z_s k) * w k)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq (a * z_s k), norm_mul, hz_s k, mul_one]
    have hmul : w k * (starRingEnd ℂ) (a * z_s k) = star a * (star (z_s k) * w k) := by
      rw [map_mul]; simp only [Complex.star_def]; ring
    rw [hmul]
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ k : Fin n, ‖w k - a * z_s k‖ ^ 2) = ‖w‖ ^ 2 - ‖s‖ ^ 2 / (n : ℝ)
  simp_rw [hpoint, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  have hw_sq : ∑ k : Fin n, ‖w k‖ ^ 2 = ‖w‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  have ha_sum : ∑ _k : Fin n, ‖a‖ ^ 2 = ‖s‖ ^ 2 / (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    field_simp [hn_pos.ne']
  have hcross : ∑ k : Fin n, (star a * (star (z_s k) * w k)).re = ‖s‖ ^ 2 / (n : ℝ) := by
    rw [← Complex.re_sum, ← Finset.mul_sum]
    have hdot : ∑ k : Fin n, star (z_s k) * w k = s := rfl
    rw [hdot]
    have hval : star a * s = ((‖s‖ ^ 2 / (n : ℝ) : ℝ) : ℂ) := by
      simp only [a, star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [mul_right_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        div_eq_mul_inv]
    rw [hval, Complex.ofReal_re]
  rw [hw_sq, ha_sum, hcross]
  ring

private lemma noiseless_quadForm_eq {n : ℕ} (z_s w : EuclideanSpace ℂ (Fin n)) :
    (star w.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ w.ofLp)).re =
      ‖star z_s.ofLp ⬝ᵥ w.ofLp‖ ^ 2 := by
  have hmul : Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ w.ofLp =
      (star z_s.ofLp ⬝ᵥ w.ofLp) • z_s.ofLp := by
    ext k
    simp [Matrix.vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul]
  have hconj : star w.ofLp ⬝ᵥ z_s.ofLp = star (star z_s.ofLp ⬝ᵥ w.ofLp) := by
    simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma noiseless_isPrincipalUnitEigenvector_eq_smul {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {z_ppal : EuclideanSpace ℂ (Fin n)}
    (hz_ppal : IsPrincipalUnitEigenvector (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)) z_ppal) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ z_ppal = ((Real.sqrt n)⁻¹ : ℝ) • (u • z_s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hunit_ppal : ‖z_ppal‖ = 1 := hz_ppal.norm_eq_one hn
  let w₀ : EuclideanSpace ℂ (Fin n) := ((Real.sqrt n)⁻¹ : ℝ) • z_s
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      norm_eq_sqrt_of_mem_unitTorus hz_s, inv_mul_cancel₀ hsqrt_pos.ne']
  have hw₀_dot : star z_s.ofLp ⬝ᵥ w₀.ofLp = (Real.sqrt n : ℂ) := by
    have hsum : star z_s.ofLp ⬝ᵥ z_s.ofLp = (n : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      have hterm (k : Fin n) : star (z_s k) * z_s k = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hz_s k]; norm_num
      simp_rw [hterm]
      simp
    change star z_s.ofLp ⬝ᵥ (((Real.sqrt n)⁻¹ : ℝ) • z_s.ofLp) = (Real.sqrt n : ℂ)
    rw [dotProduct_smul, hsum, Complex.real_smul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul]
    congr 1
    calc (Real.sqrt n)⁻¹ * (n : ℝ)
        = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n := inv_mul_cancel_left₀ hsqrt_pos.ne' _
  have hmax := hz_ppal.2 w₀ hw₀_norm
  rw [noiseless_quadForm_eq, noiseless_quadForm_eq, hw₀_dot, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_pos.le, Real.sq_sqrt hn_pos.le] at hmax
  set s : ℂ := star z_s.ofLp ⬝ᵥ z_ppal.ofLp
  have hbessel := bessel_sub_smul_unitTorus hn hz_s z_ppal
  rw [hunit_ppal, one_pow] at hbessel
  have hdiv_ge : 1 ≤ ‖s‖ ^ 2 / (n : ℝ) := (one_le_div hn_pos).mpr hmax
  have hnorm_zero : ‖z_ppal - ((((n : ℝ)⁻¹ : ℝ) : ℂ) * s) • z_s‖ = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖z_ppal - ((((n : ℝ)⁻¹ : ℝ) : ℂ) * s) • z_s‖])
  have hs_norm : ‖s‖ = Real.sqrt n := by
    have hs_sq : ‖s‖ ^ 2 = (n : ℝ) := by
      have hle1 : ‖s‖ ^ 2 / (n : ℝ) ≤ 1 := by
        linarith [sq_nonneg ‖z_ppal - ((((n : ℝ)⁻¹ : ℝ) : ℂ) * s) • z_s‖]
      exact le_antisymm ((div_le_one hn_pos).mp hle1) hmax
    rw [← Real.sqrt_sq (norm_nonneg s), hs_sq]
  let u : ℂ := (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * s
  refine ⟨u, ?_, ?_⟩
  · simp [u, hs_norm, abs_of_pos hsqrt_pos, inv_mul_cancel₀ hsqrt_pos.ne']
  · have hsub0 : z_ppal = ((((n : ℝ)⁻¹ : ℝ) : ℂ) * s) • z_s :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    rw [hsub0]
    ext k
    change ((((n : ℝ)⁻¹ : ℝ) : ℂ) * s) * z_s k = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (u * z_s k)
    simp only [u]
    have hinv : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) =
        (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn_pos.le]
    rw [← mul_assoc, ← mul_assoc, hinv]

private lemma noiseless_gpmStep_smul_eq {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {c : ℝ} (hc : 0 < c) {u : ℂ} (hu : ‖u‖ = 1) :
    gpmStep (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)) (c • (u • z_s)) = u • z_s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmul : Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ (c • (u • z_s)).ofLp =
      (c * (n : ℝ)) • (u • z_s).ofLp := by
    have hdot : star z_s.ofLp ⬝ᵥ (c • (u • z_s)).ofLp = ((c * (n : ℝ) : ℝ) : ℂ) * u := by
      simp only [dotProduct, Pi.star_apply]
      have hterm (k : Fin n) : star (z_s k) * ((c • (u • z_s)).ofLp k) = (c : ℂ) * u := by
        change star (z_s k) * ((c : ℂ) * (u * z_s k)) = (c : ℂ) * u
        have hzk : star (z_s k) * z_s k = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hz_s k]; norm_num
        calc star (z_s k) * ((c : ℂ) * (u * z_s k))
            = (c : ℂ) * u * (star (z_s k) * z_s k) := by ring
          _ = (c : ℂ) * u := by rw [hzk, mul_one]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    ext k
    have hmv : (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ (c • (u • z_s)).ofLp) k =
        (star z_s.ofLp ⬝ᵥ (c • (u • z_s)).ofLp) * z_s k := by
      simp [Matrix.vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [hmv, hdot]
    change (((c * (n : ℝ) : ℝ) : ℂ) * u) * z_s k = ((c * (n : ℝ) : ℝ) : ℂ) * (u * z_s k)
    ring
  rw [gpmStep_def, hmul]
  have htoLp : WithLp.toLp 2 ((c * (n : ℝ)) • (u • z_s).ofLp) = (c * (n : ℝ)) • (u • z_s) := rfl
  rw [htoLp, torusProj_smul_pos (mul_pos hc hn_pos),
    torusProj_eq_self_of_mem_unitTorus (smul_mem_unitTorus hu hz_s)]

/-- Unconditional noiseless base case (`σ = 0`): for every `n ≥ 1` and
`z_s ∈ complexUnitTorus n`, at `C = z_s z_s^*`, the SDP uniquely recovers `C`, and GPM initialized
at any principal unit eigenvector `z_ppal` satisfies
`phaseSyncDist (gpmIter C z_ppal 0) z_s / ‖z_s‖ ≤ 1` and reaches the exact phase orbit
(`phaseSyncDist = 0`) for every `t ≥ 1`. -/
theorem noiseless_phaseSync_gpm_and_sdp_exact {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)
    (∀ U : Matrix (Fin n) (Fin n) ℂ, IsPhaseSyncSDPSolution C U ↔ U = C) ∧
      ∀ z_ppal : EuclideanSpace ℂ (Fin n),
        IsPrincipalUnitEigenvector C z_ppal →
        phaseSyncDist (gpmIter C z_ppal 0) z_s / ‖z_s‖ ≤ 1 ∧
          ∀ t : ℕ, 1 ≤ t → phaseSyncDist (gpmIter C z_ppal t) z_s = 0 := by
  intro C
  refine ⟨fun U ↦ noiseless_phaseSync_sdp_exact hz_s U, fun z_ppal hz_ppal ↦ ?_⟩
  obtain ⟨u, hu, hppal⟩ := noiseless_isPrincipalUnitEigenvector_eq_smul hn hz_s hz_ppal
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  have hz_norm : ‖z_s‖ = Real.sqrt n := norm_eq_sqrt_of_mem_unitTorus hz_s
  refine ⟨?_, ?_⟩
  · rw [gpmIter_zero, hppal]
    have hdist_le : phaseSyncDist (((Real.sqrt n)⁻¹ : ℝ) • (u • z_s)) z_s ≤
        ‖((Real.sqrt n)⁻¹ : ℝ) • (u • z_s) - u • z_s‖ :=
      phaseSyncDist_le_norm_sub_smul _ _ hu
    have hsub_eq : ((Real.sqrt n)⁻¹ : ℝ) • (u • z_s) - u • z_s =
        ((Real.sqrt n)⁻¹ - 1 : ℝ) • (u • z_s) := by
      rw [sub_smul, one_smul]
    have hinv_le : (Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
    have hnorm_sub : ‖((Real.sqrt n)⁻¹ : ℝ) • (u • z_s) - u • z_s‖ =
        (1 - (Real.sqrt n)⁻¹) * ‖z_s‖ := by
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, norm_smul,
        hu, one_mul]
    have hle_norm : phaseSyncDist (((Real.sqrt n)⁻¹ : ℝ) • (u • z_s)) z_s ≤ ‖z_s‖ := by
      calc phaseSyncDist (((Real.sqrt n)⁻¹ : ℝ) • (u • z_s)) z_s
          ≤ (1 - (Real.sqrt n)⁻¹) * ‖z_s‖ := hnorm_sub ▸ hdist_le
        _ ≤ 1 * ‖z_s‖ := by
            have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.mpr hsqrt_pos
            nlinarith [norm_nonneg z_s]
        _ = ‖z_s‖ := one_mul _
    exact (div_le_one (hz_norm ▸ hsqrt_pos)).mpr hle_norm
  · intro t ht
    have hiter : ∀ k : ℕ, gpmIter C z_ppal (k + 1) = u • z_s := by
      intro k
      induction k with
      | zero =>
        rw [gpmIter_succ, gpmIter_zero, hppal]
        exact noiseless_gpmStep_smul_eq hn hz_s (inv_pos.mpr hsqrt_pos) hu
      | succ k ih =>
        rw [gpmIter_succ, ih]
        simpa only [one_smul] using noiseless_gpmStep_smul_eq hn hz_s zero_lt_one hu
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [hiter k]
    have hle := phaseSyncDist_le_norm_sub_smul (u • z_s) z_s hu
    rw [sub_self, norm_zero] at hle
    exact le_antisymm hle (phaseSyncDist_nonneg _ _)

/-- Unconditional noiseless base case for torus-projected initialization `torusProj z_ppal`:
for every `t : ℕ`, `phaseSyncDist (gpmIter C (torusProj z_ppal) t) z_s = 0`. -/
theorem noiseless_phaseSync_gpm_torusProj {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {z_ppal : EuclideanSpace ℂ (Fin n)}
    (hz_ppal : IsPrincipalUnitEigenvector (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)) z_ppal)
    (t : ℕ) :
    phaseSyncDist
      (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)) (torusProj z_ppal) t) z_s = 0 := by
  obtain ⟨u, hu, hppal⟩ := noiseless_isPrincipalUnitEigenvector_eq_smul hn hz_s hz_ppal
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hproj : torusProj z_ppal = u • z_s := by
    rw [hppal, torusProj_smul_pos (inv_pos.mpr hsqrt_pos),
      torusProj_eq_self_of_mem_unitTorus (smul_mem_unitTorus hu hz_s)]
  have hiter : ∀ k : ℕ,
      gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)) (torusProj z_ppal) k = u • z_s := by
    intro k
    induction k with
    | zero => rw [gpmIter_zero, hproj]
    | succ k ih =>
      rw [gpmIter_succ, ih]
      simpa only [one_smul] using noiseless_gpmStep_smul_eq hn hz_s zero_lt_one hu
  rw [hiter t]
  have hle := phaseSyncDist_le_norm_sub_smul (u • z_s) z_s hu
  rw [sub_self, norm_zero] at hle
  exact le_antisymm hle (phaseSyncDist_nonneg _ _)

/-- Unconditional noiseless (`σ = 0`) probabilistic verification under standard Lean axioms:
both the GPM geometric contraction event (for any `ρ ∈ (0, 1)`) and the SDP exactness event have
probability `1` under `properComplexWignerMeasure n 0 = Measure.dirac 0`. -/
theorem noiseless_phaseSync_prob_one {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (properComplexWignerMeasure n 0).real
      {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
        (∀ z_ppal : EuclideanSpace ℂ (Fin n),
          IsPrincipalUnitEigenvector C z_ppal →
          ∀ z_obj ∈ complexUnitTorus n,
            IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
              (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
            ∀ t : ℕ,
              phaseSyncDist (gpmIter C z_ppal t) z_obj / ‖z_obj‖ ≤ ρ ^ t ∧
                phaseSyncDist (gpmIter C (torusProj z_ppal) t) z_obj / ‖z_obj‖ ≤ ρ ^ t) ∧
          (∀ z_obj ∈ complexUnitTorus n,
            IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
              (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
            ∀ U : Matrix (Fin n) (Fin n) ℂ,
              IsPhaseSyncSDPSolution C U ↔
                U = Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp))} = 1 := by
  let S : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
      (∀ z_ppal : EuclideanSpace ℂ (Fin n),
        IsPrincipalUnitEigenvector C z_ppal →
        ∀ z_obj ∈ complexUnitTorus n,
          IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
            (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
          ∀ t : ℕ,
            phaseSyncDist (gpmIter C z_ppal t) z_obj / ‖z_obj‖ ≤ ρ ^ t ∧
              phaseSyncDist (gpmIter C (torusProj z_ppal) t) z_obj / ‖z_obj‖ ≤ ρ ^ t) ∧
        (∀ z_obj ∈ complexUnitTorus n,
          IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
            (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
          ∀ U : Matrix (Fin n) (Fin n) ℂ,
            IsPhaseSyncSDPSolution C U ↔
              U = Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp))}
  have hmem0 : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ S := by
    dsimp only [S, mem_ofPred_eq]
    rw [add_zero]
    set C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)
    have hobj_phase : ∀ z_obj ∈ complexUnitTorus n,
        IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re)
          (complexUnitTorus n) z_obj →
        phaseSyncDist z_obj z_s = 0 ∧ Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp) = C := by
      intro z_obj hz_obj hmax
      have hsdp_obj : IsPhaseSyncSDPSolution C (Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp)) := by
        refine ⟨outerSelf_mem_phaseSyncSDPFeasible hz_obj, fun V hV ↦ ?_⟩
        have hle := (noiseless_phaseSync_sdp_exact hz_s C).mpr rfl |>.2 V hV
        have hmax_s : (star z_s.ofLp ⬝ᵥ (C *ᵥ z_s.ofLp)).re ≤
            (star z_obj.ofLp ⬝ᵥ (C *ᵥ z_obj.ofLp)).re := hmax hz_s
        rw [← trace_mul_outerSelf C z_s, ← trace_mul_outerSelf C z_obj] at hmax_s
        linarith
      have houter : Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp) = C :=
        (noiseless_phaseSync_sdp_exact hz_s _).mp hsdp_obj
      exact ⟨phaseSyncDist_eq_zero_of_outerSelf_eq hn hz_obj hz_s houter, houter⟩
    obtain ⟨hsdp_C, hgpm_C⟩ := noiseless_phaseSync_gpm_and_sdp_exact hn hz_s
    refine ⟨fun z_ppal hz_ppal z_obj hz_obj hmax t ↦ ?_, fun z_obj hz_obj hmax U ↦ ?_⟩
    · obtain ⟨hdist0, _⟩ := hobj_phase z_obj hz_obj hmax
      have hnorm_eq : ‖z_obj‖ = ‖z_s‖ := by
        rw [norm_eq_sqrt_of_mem_unitTorus hz_obj, norm_eq_sqrt_of_mem_unitTorus hz_s]
      have hdist_eq (v : EuclideanSpace ℂ (Fin n)) :
          phaseSyncDist v z_obj = phaseSyncDist v z_s := by
        have h1 : phaseSyncDist v z_obj ≤ phaseSyncDist v z_s + phaseSyncDist z_s z_obj :=
          phaseSyncDist_triangle v z_s z_obj
        have h2 : phaseSyncDist v z_s ≤ phaseSyncDist v z_obj + phaseSyncDist z_obj z_s :=
          phaseSyncDist_triangle v z_obj z_s
        rw [phaseSyncDist_symm z_s z_obj, hdist0] at h1
        rw [hdist0] at h2
        linarith
      obtain ⟨ht0, htge⟩ := hgpm_C z_ppal hz_ppal
      have htorus := noiseless_phaseSync_gpm_torusProj hn hz_s hz_ppal t
      constructor
      · rw [hdist_eq, hnorm_eq]
        rcases t with _ | t
        · simpa using ht0
        · rw [htge (t + 1) (by omega), zero_div]; positivity
      · rw [hdist_eq, htorus, zero_div]; positivity
    · rw [(hobj_phase z_obj hz_obj hmax).2]
      exact hsdp_C U
  change (properComplexWignerMeasure n 0).real S = 1
  rw [properComplexWignerMeasure_zero]
  have hsing : (Measure.dirac (0 : Matrix (Fin n) (Fin n) ℂ)).real {0} = 1 := by
    simp [measureReal_def]
  exact le_antisymm measureReal_le_one
    (hsing.ge.trans (measureReal_mono (Set.singleton_subset_iff.mpr hmem0)))

/-- Hypothesis-sharpness counterexample (dropping signal dominance / low-noise rank-one structure):
for `n = 2` and `C = 0` (complete signal loss), both the identity `1` (`rank = 2`) and the
rank-one all-ones matrix `vecMulVec (1, 1) (1, 1)` (`rank = 1`) are feasible and solve the SDP,
refuting rank-one SDP uniqueness without signal dominance. -/
theorem phaseSync_sdp_nonunique_zero_cost :
    let U₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let z₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let U₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec z₁.ofLp (star z₁.ofLp)
    U₁ ∈ phaseSyncSDPFeasible 2 ∧ U₂ ∈ phaseSyncSDPFeasible 2 ∧ U₁ ≠ U₂ ∧
      U₁.rank = 2 ∧ U₂.rank = 1 ∧
      IsPhaseSyncSDPSolution (0 : Matrix (Fin 2) (Fin 2) ℂ) U₁ ∧
      IsPhaseSyncSDPSolution (0 : Matrix (Fin 2) (Fin 2) ℂ) U₂ := by
  intro U₁ z₁ U₂
  have hU₁_feas : U₁ ∈ phaseSyncSDPFeasible 2 := one_mem_phaseSyncSDPFeasible 2
  have hz₁ : z₁ ∈ complexUnitTorus 2 := fun _ ↦ norm_one
  have hU₂_feas : U₂ ∈ phaseSyncSDPFeasible 2 := outerSelf_mem_phaseSyncSDPFeasible hz₁
  have hne : U₁ ≠ U₂ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [U₁, U₂, z₁, Matrix.vecMulVec_apply] at h01
  have hrank₁ : U₁.rank = 2 := by simp [U₁, Matrix.rank_one]
  have hrank₂ : U₂.rank = 1 := by
    have hle : U₂.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hne0 : U₂.rank ≠ 0 := fun hr0 ↦ by
      have h0 : Matrix.toEuclideanLin U₂ = Matrix.toEuclideanLin 0 :=
        (LinearMap.range_eq_bot.mp <| Submodule.finrank_eq_zero.mp
          (U₂.rank_eq_finrank_range_toEuclideanLin ▸ hr0)).trans (map_zero _).symm
      have hval := congr_fun (congr_fun (Matrix.toEuclideanLin.injective h0) 0) 0
      simp [U₂, z₁, Matrix.vecMulVec_apply] at hval
    omega
  refine ⟨hU₁_feas, hU₂_feas, hne, hrank₁, hrank₂,
    ⟨hU₁_feas, fun V _ ↦ by simp⟩, ⟨hU₂_feas, fun V _ ↦ by simp⟩⟩

end BaseAndSharpness

/-! ### 3. Zhong & Boumal (2018): Near-Optimal GPM Contraction and SDP Tightness -/

section ZhongBoumal

private lemma measurable_torusProj {n : ℕ} :
    Measurable (torusProj (n := n)) := by
  have hcomp : ∀ k : Fin n,
      Measurable (fun z : EuclideanSpace ℂ (Fin n) ↦ torusProj z k) := fun k ↦ by
    have hk : Measurable (fun z : EuclideanSpace ℂ (Fin n) ↦ z k) :=
      (EuclideanSpace.proj k).continuous.measurable
    simp_rw [torusProj_apply]
    refine Measurable.ite (measurableSet_eq_fun hk measurable_const) measurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp hk.norm.inv).mul hk
  exact (WithLp.measurable_toLp 2 (Fin n → ℂ)).comp (measurable_pi_iff.mpr hcomp)

private def looGpmIter {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n)) (t : ℕ)
    (M : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n) :=
  gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + M)
    (torusProj (canonicalPrincipalEigenvector z_s M)) t

private lemma measurable_looGpmIter {n : ℕ} {z_s : EuclideanSpace ℂ (Fin n)}
    (hz_s : z_s ∈ complexUnitTorus n) (t : ℕ) :
    Measurable (looGpmIter z_s t) := by
  induction t with
  | zero =>
    have h0 : looGpmIter z_s 0 = torusProj ∘ canonicalPrincipalEigenvector z_s :=
      funext fun M ↦ by simp [looGpmIter, gpmIter_zero]
    rw [h0]
    exact measurable_torusProj.comp (measurable_canonicalPrincipalEigenvector hz_s)
  | succ t ih =>
    have hstep : looGpmIter z_s (t + 1) = fun M : Matrix (Fin n) (Fin n) ℂ ↦
        torusProj (WithLp.toLp 2
          ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + M) *ᵥ (looGpmIter z_s t M).ofLp)) :=
      funext fun M ↦ by simp only [looGpmIter, gpmIter_succ, gpmStep_def]
    rw [hstep]
    refine measurable_torusProj.comp ((WithLp.measurable_toLp 2 (Fin n → ℂ)).comp ?_)
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hMij : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦
        (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + M) i j) := by
      have hcoord : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) :=
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact measurable_const.add hcoord
    have hvj : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ looGpmIter z_s t M j) :=
      (EuclideanSpace.proj j).continuous.measurable.comp ih
    exact hMij.mul hvj

private lemma norm_looGpmIter_le {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n)) (t : ℕ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖looGpmIter z_s t M‖ ≤ Real.sqrt n := by
  have hmem : looGpmIter z_s t M ∈ complexUnitTorus n := by
    induction t with
    | zero => simpa [looGpmIter, gpmIter_zero] using torusProj_mem_unitTorus _
    | succ t _ => simpa [looGpmIter, gpmIter_succ] using gpmStep_mem_unitTorus _ _
  exact (norm_eq_sqrt_of_mem_unitTorus hmem).le

private lemma sq_le_four_pow_sub_one {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : (4 : ℝ) ^ (4 + (m + 1) - 1) = 4 * (4 : ℝ) ^ (4 + m - 1) := by
      rw [show 4 + (m + 1) - 1 = (4 + m - 1) + 1 by omega, pow_succ']
    have hstep : ((4 + (m + 1) : ℕ) : ℝ) ^ 2 ≤ 4 * ((4 + m : ℕ) : ℝ) ^ 2 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast; nlinarith
    have hmul : 4 * ((4 + m : ℕ) : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ (4 + m - 1) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    linarith [hpow]

private lemma phaseSyncDist_smul_left_local {n : ℕ} {w : ℂ} (hw : ‖w‖ = 1)
    (u v : EuclideanSpace ℂ (Fin n)) : phaseSyncDist (w • u) v = phaseSyncDist u v := by
  have hle : ∀ {c : ℂ}, ‖c‖ = 1 → ∀ x y : EuclideanSpace ℂ (Fin n),
      phaseSyncDist (c • x) y ≤ phaseSyncDist x y := by
    intro c hc x y
    obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist x y
    let e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hce : ‖c * e‖ = 1 := by rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc phaseSyncDist (c • x) y ≤ ‖c • x - (c * e) • y‖ :=
          phaseSyncDist_le_norm_sub_smul _ _ hce
      _ = ‖c • (x - e • y)‖ := by rw [smul_sub, mul_smul]
      _ = phaseSyncDist x y := by rw [norm_smul, hc, one_mul, hα]
  have hw_inv : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have hne : w ≠ 0 := fun h ↦ by simp [h] at hw
  refine le_antisymm (hle hw u v) ?_
  have h := hle hw_inv (w • u) v
  rwa [inv_smul_smul₀ hne] at h

private lemma phaseSyncDist_z_ppal_z_obj_div_le_one {n : ℕ} (hn : 16 ≤ n)
    {z_s z_ppal z_obj : EuclideanSpace ℂ (Fin n)}
    (hz_obj : z_obj ∈ complexUnitTorus n) (hz_ppal_norm : ‖z_ppal‖ = 1)
    (hinner_lb : (n : ℝ) / 2 ≤ ‖⟪z_s, z_ppal⟫_ℂ‖ ^ 2)
    (hobj_dist : phaseSyncDist z_obj z_s ≤ (1 / 4 : ℝ) * Real.sqrt n) :
    phaseSyncDist z_ppal z_obj / ‖z_obj‖ ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt n := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hz_obj_norm : ‖z_obj‖ = Real.sqrt n := norm_eq_sqrt_of_mem_unitTorus hz_obj
  obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist z_obj z_s
  let v : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hv : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hzs_inner : Real.sqrt ((n : ℝ) / 2) ≤ ‖⟪z_ppal, z_s⟫_ℂ‖ := by
    have hsym : ‖⟪z_ppal, z_s⟫_ℂ‖ = ‖⟪z_s, z_ppal⟫_ℂ‖ := by
      rw [← inner_conj_symm, Complex.norm_conj]
    rw [hsym]
    exact (Real.sqrt_le_sqrt hinner_lb).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hinner_ge1 : (1 : ℝ) ≤ ‖⟪z_ppal, z_obj⟫_ℂ‖ := by
    have hsplit : ⟪z_ppal, z_obj⟫_ℂ = ⟪z_ppal, v • z_s⟫_ℂ + ⟪z_ppal, z_obj - v • z_s⟫_ℂ := by
      rw [← inner_add_right, add_sub_cancel]
    have htri := norm_sub_le (⟪z_ppal, z_obj⟫_ℂ) (⟪z_ppal, z_obj - v • z_s⟫_ℂ)
    have hsub : ⟪z_ppal, z_obj⟫_ℂ - ⟪z_ppal, z_obj - v • z_s⟫_ℂ = ⟪z_ppal, v • z_s⟫_ℂ := by
      rw [hsplit]; ring
    rw [hsub, inner_smul_right, norm_mul, hv, one_mul] at htri
    have herr : ‖⟪z_ppal, z_obj - v • z_s⟫_ℂ‖ ≤ (1 / 4 : ℝ) * Real.sqrt n := by
      calc ‖⟪z_ppal, z_obj - v • z_s⟫_ℂ‖ ≤ ‖z_ppal‖ * ‖z_obj - v • z_s‖ := norm_inner_le_norm _ _
        _ = phaseSyncDist z_obj z_s := by rw [hz_ppal_norm, one_mul, hα]
        _ ≤ (1 / 4 : ℝ) * Real.sqrt n := hobj_dist
    have hhalf : (1 / 2 : ℝ) * Real.sqrt n ≤ Real.sqrt ((n : ℝ) / 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.sqrt n)]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith
    linarith
  set s : ℂ := ⟪z_ppal, z_obj⟫_ℂ
  have hs_ne : s ≠ 0 := norm_pos_iff.1 (by linarith)
  let a : ℂ := ((‖s‖⁻¹ : ℝ) : ℂ) * star s
  have ha : ‖a‖ = 1 := by
    simp [a, inv_mul_cancel₀ (norm_ne_zero_iff.2 hs_ne)]
  have hre_inner : RCLike.re ⟪z_ppal, a • z_obj⟫_ℂ = ‖s‖ := by
    rw [inner_smul_right]
    have hprod : a * s = (‖s‖ : ℂ) := by
      simp only [a, mul_assoc, Complex.star_def, Complex.conj_mul']
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hs_ne)]
    rw [hprod]; simp
  have hnorm_sq : ‖z_ppal - a • z_obj‖ ^ 2 ≤ ‖z_obj‖ ^ 2 := by
    have hexp : ‖z_ppal - a • z_obj‖ ^ 2 =
        ‖z_ppal‖ ^ 2 - 2 * RCLike.re ⟪z_ppal, a • z_obj⟫_ℂ + ‖a • z_obj‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) z_ppal (a • z_obj)
    rw [hexp, hz_ppal_norm, hre_inner, norm_smul, ha, one_mul]
    linarith
  have hdist_le : phaseSyncDist z_ppal z_obj ≤ ‖z_obj‖ := by
    have hle := (Real.sqrt_le_sqrt hnorm_sq).trans_eq (Real.sqrt_sq (norm_nonneg _))
    rw [Real.sqrt_sq (norm_nonneg _)] at hle
    exact (phaseSyncDist_le_norm_sub_smul z_ppal z_obj ha).trans hle
  exact (div_le_one (hz_obj_norm ▸ hsqrt_pos)).2 hdist_le

private lemma zhong_boumal_joint_high_prob {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσle : σ ≤ (1 / 100000 : ℝ) * Real.sqrt ((n : ℝ) / Real.log n))
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n) :
    1 - (256 : ℝ) / (n : ℝ) ^ 2 ≤
      (properComplexWignerMeasure n σ).real
        {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
          (∀ z_ppal : EuclideanSpace ℂ (Fin n),
            IsPrincipalUnitEigenvector C z_ppal →
            ∀ z_obj ∈ complexUnitTorus n,
              IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
              ∀ t : ℕ,
                phaseSyncDist (gpmIter C z_ppal t) z_obj / ‖z_obj‖ ≤ (1 / 2 : ℝ) ^ t ∧
                  phaseSyncDist (gpmIter C (torusProj z_ppal) t) z_obj / ‖z_obj‖ ≤
                    (1 / 2 : ℝ) ^ t) ∧
            (∀ z_obj ∈ complexUnitTorus n,
              IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
              ∀ U : Matrix (Fin n) (Fin n) ℂ,
                IsPhaseSyncSDPSolution C U ↔
                  U = Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp))} := by
  by_cases hn16 : n < 16
  · have hnsq : (n : ℝ) ^ 2 ≤ 256 := by
      have h15 : (n : ℝ) ≤ 15 := by exact_mod_cast (show n ≤ 15 by omega)
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hn)
    have hdiv : (1 : ℝ) ≤ (256 : ℝ) / (n : ℝ) ^ 2 := (one_le_div hn_pos).2 hnsq
    exact (by linarith : 1 - (256 : ℝ) / (n : ℝ) ^ 2 ≤ 0).trans measureReal_nonneg
  push Not at hn16
  by_cases hσ_eq : σ = 0
  · subst hσ_eq
    rw [noiseless_phaseSync_prob_one hn hz_s (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (0 : ℝ) ≤ (256 : ℝ) / (n : ℝ) ^ 2 := by positivity
    linarith
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ_eq)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hn16_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt n := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log n := by linarith
  have hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log n) := by
    simpa using Real.sqrt_le_sqrt hlog_ge1
  have hσ_sqrt_log : σ * Real.sqrt (Real.log n) ≤ (1 / 100000 : ℝ) * Real.sqrt n := by
    have h1 := mul_le_mul_of_nonneg_right hσle (Real.sqrt_nonneg (Real.log n))
    rw [Real.sqrt_div hn_pos.le, mul_assoc,
      div_mul_cancel₀ _ (Real.sqrt_pos.2 hlog_pos).ne'] at h1
    exact h1
  have hσ_sqrt_n : σ * Real.sqrt n ≤ (1 / 100000 : ℝ) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hσ_sqrt_log hsqrt_pos.le
    rw [mul_assoc (1 / 100000 : ℝ), Real.mul_self_sqrt hn_pos.le] at h1
    have h2 : σ * Real.sqrt n ≤ σ * Real.sqrt (Real.log n) * Real.sqrt n := by
      have : Real.sqrt n ≤ Real.sqrt (Real.log n) * Real.sqrt n := by nlinarith
      calc σ * Real.sqrt n ≤ σ * (Real.sqrt (Real.log n) * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left this hσ_pos.le
        _ = σ * Real.sqrt (Real.log n) * Real.sqrt n := by ring
    linarith
  have hσ_sqrt_nlog : σ * Real.sqrt ((n : ℝ) * Real.log n) ≤ (1 / 100000 : ℝ) * (n : ℝ) := by
    rw [Real.sqrt_mul hn_pos.le]
    have h1 := mul_le_mul_of_nonneg_right hσ_sqrt_log hsqrt_pos.le
    rw [mul_assoc (1 / 100000 : ℝ), Real.mul_self_sqrt hn_pos.le] at h1
    linarith
  set μ := properComplexWignerMeasure n σ
  set b_eig : ℝ := 4 * σ * Real.sqrt (Real.log n)
  set b_loo : ℝ := 4 * σ * Real.sqrt ((n : ℝ) * Real.log n)
  let B₁ : Set (Matrix (Fin n) (Fin n) ℂ) := {W | ¬ W.IsHermitian}
  let B₂ : Set (Matrix (Fin n) (Fin n) ℂ) := {W | ¬ ∀ k : Fin n, W k k = 0}
  let B₃ : Set (Matrix (Fin n) (Fin n) ℂ) := {W | 12 * σ * Real.sqrt n < ‖W‖}
  let B₄ : Set (Matrix (Fin n) (Fin n) ℂ) :=
    ⋃ k : Fin n, {W | b_eig < ‖∑ l : Fin n, star (W l k) *
      canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖}
  let B₅ : Set (Matrix (Fin n) (Fin n) ℂ) :=
    ⋃ k : Fin n, ⋃ t : Fin (n + 1), {W | b_loo < ‖∑ l : Fin n, star (W l k) *
      looGpmIter z_s t.1 (zeroRowCol W k) l‖}
  let B : Set (Matrix (Fin n) (Fin n) ℂ) := B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅
  have hexp8 : Real.exp (-8 * Real.log n) = 1 / (n : ℝ) ^ 8 := by
    rw [show -8 * Real.log n = Real.log (((n : ℝ) ^ 8)⁻¹) by
      rw [Real.log_inv, Real.log_pow]; ring]
    rw [Real.exp_log (by positivity), one_div]
  have hB₁ : μ.real B₁ = 0 := by
    have h0 : μ B₁ = 0 := ae_iff.mp (ae_isHermitian_properComplexWignerMeasure n σ)
    simp [measureReal_def, h0]
  have hB₂ : μ.real B₂ = 0 := by
    have h0 : μ B₂ = 0 := ae_iff.mp (ae_diag_eq_zero_properComplexWignerMeasure n σ)
    simp [measureReal_def, h0]
  have hB₃ : μ.real B₃ ≤ 2 / (n : ℝ) ^ 2 :=
    measureReal_properComplexWignerMeasure_opNorm_gt_twelve_le hn16 hσ_pos
  have hB₄ : μ.real B₄ ≤ 4 / (n : ℝ) ^ 2 := by
    have hterm (k : Fin n) :
        μ.real {W | b_eig < ‖∑ l : Fin n, star (W l k) *
          canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖} ≤ 4 / (n : ℝ) ^ 8 := by
      have h1 := measureReal_properComplexWignerMeasure_indep_col_inner_gt_le hσ_pos zero_lt_one
        (by positivity : 0 ≤ b_eig) k (measurable_canonicalPrincipalEigenvector hz_s)
        (norm_canonicalPrincipalEigenvector_le_one hz_s)
      have harg : -(b_eig ^ 2) / (2 * σ ^ 2 * 1 ^ 2) = -8 * Real.log n := by
        simp only [b_eig]; rw [mul_pow, Real.sq_sqrt hlog_pos.le]; field_simp [hσ_pos.ne']; ring
      rw [harg, hexp8] at h1
      exact h1.trans_eq (mul_one_div _ _)
    have hunion : μ.real B₄ ≤ ∑ k : Fin n, μ.real {W | b_eig < ‖∑ l : Fin n, star (W l k) *
        canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖} :=
      measureReal_iUnion_fintype_le _
    have hsum : ∑ k : Fin n, μ.real {W | b_eig < ‖∑ l : Fin n, star (W l k) *
        canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖} ≤
        (n : ℝ) * (4 / (n : ℝ) ^ 8) := by
      calc _ ≤ ∑ _k : Fin n, (4 / (n : ℝ) ^ 8) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (n : ℝ) * (4 / (n : ℝ) ^ 8) := by simp
    have hpow : (n : ℝ) * (4 / (n : ℝ) ^ 8) ≤ 4 / (n : ℝ) ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 8 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith
    exact hunion.trans (hsum.trans hpow)
  have hB₅ : μ.real B₅ ≤ 8 / (n : ℝ) ^ 2 := by
    have hterm (k : Fin n) (t : Fin (n + 1)) :
        μ.real {W | b_loo < ‖∑ l : Fin n, star (W l k) *
          looGpmIter z_s t.1 (zeroRowCol W k) l‖} ≤ 4 / (n : ℝ) ^ 8 := by
      have h1 := measureReal_properComplexWignerMeasure_indep_col_inner_gt_le hσ_pos hsqrt_pos
        (by positivity : 0 ≤ b_loo) k (measurable_looGpmIter hz_s t.1)
        (norm_looGpmIter_le z_s t.1)
      have harg : -(b_loo ^ 2) / (2 * σ ^ 2 * (Real.sqrt n) ^ 2) = -8 * Real.log n := by
        simp only [b_loo]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
        field_simp [hσ_pos.ne', hn_pos.ne']; ring
      rw [harg, hexp8] at h1
      exact h1.trans_eq (mul_one_div _ _)
    have hunion : μ.real B₅ ≤ ∑ k : Fin n, ∑ t : Fin (n + 1),
        μ.real {W | b_loo < ‖∑ l : Fin n, star (W l k) *
          looGpmIter z_s t.1 (zeroRowCol W k) l‖} :=
      (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun k _ ↦ measureReal_iUnion_fintype_le _)
    have hsum : ∑ k : Fin n, ∑ t : Fin (n + 1),
        μ.real {W | b_loo < ‖∑ l : Fin n, star (W l k) *
          looGpmIter z_s t.1 (zeroRowCol W k) l‖} ≤
        (n : ℝ) * ((n : ℝ) + 1) * (4 / (n : ℝ) ^ 8) := by
      calc _ ≤ ∑ _k : Fin n, ∑ _t : Fin (n + 1), (4 / (n : ℝ) ^ 8) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t _ ↦ hterm k t
        _ = (n : ℝ) * ((n : ℝ) + 1) * (4 / (n : ℝ) ^ 8) := by simp [mul_assoc]
    have hpow : (n : ℝ) * ((n : ℝ) + 1) * (4 / (n : ℝ) ^ 8) ≤ 8 / (n : ℝ) ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
      have h2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      calc (n : ℝ) * ((n : ℝ) + 1) * 4 * (n : ℝ) ^ 2
            ≤ (n : ℝ) * (2 * (n : ℝ)) * 4 * (n : ℝ) ^ 2 := by gcongr
        _ = 8 * (n : ℝ) ^ 4 := by ring
        _ ≤ 8 * (n : ℝ) ^ 8 := by linarith
    exact hunion.trans (hsum.trans hpow)
  have hB_le : μ.real B ≤ (256 : ℝ) / (n : ℝ) ^ 2 := by
    have h1 := measureReal_union_le (μ := μ) (B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅
    have h2 := measureReal_union_le (μ := μ) (B₁ ∪ B₂ ∪ B₃) B₄
    have h3 := measureReal_union_le (μ := μ) (B₁ ∪ B₂) B₃
    have h4 := measureReal_union_le (μ := μ) B₁ B₂
    have hsum14 : (2 : ℝ) / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 + 8 / (n : ℝ) ^ 2 =
        14 / (n : ℝ) ^ 2 := by ring
    have h14 : (14 : ℝ) / (n : ℝ) ^ 2 ≤ (256 : ℝ) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    dsimp only [B]; linarith
  have hcompl : 1 - (256 : ℝ) / (n : ℝ) ^ 2 ≤ μ.real Bᶜ := by
    have huniv : μ.real (B ∪ Bᶜ) = 1 := by
      rw [Set.union_compl_self, measureReal_def]; simp [μ]
    have hle := measureReal_union_le (μ := μ) B Bᶜ
    linarith
  refine hcompl.trans (measureReal_mono fun W hW_good ↦ ?_)
  dsimp only [mem_ofPred_eq]
  have hnotB₁ : W ∉ B₁ := fun h ↦ hW_good (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hnotB₂ : W ∉ B₂ := fun h ↦ hW_good (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hnotB₃ : W ∉ B₃ := fun h ↦ hW_good (Or.inl (Or.inl (Or.inr h)))
  have hnotB₄ : W ∉ B₄ := fun h ↦ hW_good (Or.inl (Or.inr h))
  have hnotB₅ : W ∉ B₅ := fun h ↦ hW_good (Or.inr h)
  have hW : W.IsHermitian := not_not.mp hnotB₁
  have hW_diag : ∀ k : Fin n, W k k = 0 := not_not.mp hnotB₂
  have hW_op_sig : ‖W‖ ≤ 12 * σ * Real.sqrt n := not_lt.mp hnotB₃
  have hW_op : ‖W‖ ≤ (n : ℝ) / 100 := by linarith
  have hW_lt4 : ‖W‖ < (n : ℝ) / 4 := by linarith
  have hloo_eig : ∀ k : Fin n,
      ‖∑ l : Fin n, star (W l k) * canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖ ≤
        b_eig := fun k ↦ not_lt.mp fun hlt ↦ hnotB₄ (mem_iUnion.2 ⟨k, hlt⟩)
  have hloo_iter : ∀ k : Fin n, ∀ t : ℕ, t ≤ n →
      ‖∑ l : Fin n, star (W l k) *
        gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + zeroRowCol W k)
          (torusProj (canonicalPrincipalEigenvector z_s (zeroRowCol W k))) t l‖ ≤ b_loo := by
    intro k t ht
    exact not_lt.mp fun hlt ↦ hnotB₅ (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨⟨t, Nat.lt_succ_of_le ht⟩,
      hlt⟩⟩)
  set C : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
  set u := canonicalPrincipalEigenvector z_s W
  obtain ⟨hu_entry, hu_dist, hu_loo⟩ := principalEigenvector_entrywise_and_loo_bounds hn16 hz_s hW
    hW_diag hW_op (by positivity : 0 ≤ b_eig) (by linarith) hloo_eig
  set γ : ℝ := 124 * (b_loo / (n : ℝ)) + 100 * (‖W‖ / (n : ℝ))
  have hb_ratio : b_eig / Real.sqrt n = b_loo / (n : ℝ) := by
    simp only [b_eig, b_loo]
    rw [Real.sqrt_mul hn_pos.le, div_eq_div_iff hsqrt_pos.ne' hn_pos.ne']
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc 4 * σ * Real.sqrt (Real.log n) * (n : ℝ)
          = 4 * σ * Real.sqrt (Real.log n) * (Real.sqrt n * Real.sqrt n) := by rw [hsq]
      _ = 4 * σ * (Real.sqrt n * Real.sqrt (Real.log n)) * Real.sqrt n := by ring
  have hγ_nonneg : 0 ≤ γ := by positivity
  have hstep_γ : (1 / 4 : ℝ) * γ + (4 / (n : ℝ)) * (b_loo + ‖W‖) ≤ γ := by
    have h1 : (4 / (n : ℝ)) * (b_loo + ‖W‖) =
        4 * (b_loo / (n : ℝ)) + 4 * (‖W‖ / (n : ℝ)) := by ring
    have h2 : (0 : ℝ) ≤ b_loo / (n : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ ‖W‖ / (n : ℝ) := by positivity
    rw [h1]; dsimp only [γ]; linarith
  have hγ_small : γ ≤ (1 / 50 : ℝ) := by
    have hb_div : b_loo / (n : ℝ) ≤ 4 / 100000 := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hw_div : ‖W‖ / (n : ℝ) ≤ 12 / 100000 := by
      rw [div_le_iff₀ hn_pos]; linarith
    dsimp only [γ]; linarith
  have hinc_close : b_loo + 2 * ‖W‖ * γ + ‖W‖ ≤ (n : ℝ) / 16 := by
    have h1 : 2 * ‖W‖ * γ ≤ 2 * ((n : ℝ) / 100) * (1 / 50 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW_op (by norm_num)) hγ_small hγ_nonneg (by positivity)
    linarith
  have hγ_rad : γ ≤ (1 / 8 : ℝ) * Real.sqrt n := by linarith
  have hT_pow : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n - 1) := sq_le_four_pow_sub_one (by omega)
  have hu_dist8 : phaseSyncDist (torusProj u) z_s ≤ (1 / 8 : ℝ) * Real.sqrt n := by
    have h1 : 12 * ‖W‖ / Real.sqrt n ≤ (12 / 100 : ℝ) * Real.sqrt n := by
      rw [div_le_iff₀ hsqrt_pos]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc 12 * ‖W‖ ≤ 12 * ((n : ℝ) / 100) := by linarith
        _ = (12 / 100 : ℝ) * (Real.sqrt n * Real.sqrt n) := by rw [hsq]; ring
        _ = (12 / 100 : ℝ) * Real.sqrt n * Real.sqrt n := by ring
    linarith
  have hu_init_loo : ∀ k : Fin n,
      phaseSyncDist (torusProj u)
        (torusProj (canonicalPrincipalEigenvector z_s (zeroRowCol W k))) ≤ γ := fun k ↦ by
    have hk := hu_loo k
    rw [hb_ratio] at hk
    have h1 : 0 ≤ b_loo / (n : ℝ) := by positivity
    have h2 : 0 ≤ ‖W‖ / (n : ℝ) := by positivity
    dsimp only [γ]; linarith
  obtain ⟨z_hat, hz_hat_torus, hz_hat_dist, hz_hat_inc, hz_hat_fix, _⟩ :=
    gpm_loo_induction_and_fixedPoint hn16 hz_s hW hW_op (torusProj_mem_unitTorus u) hu_dist8
      (fun k ↦ torusProj_mem_unitTorus _) hγ_nonneg hu_init_loo hstep_γ hinc_close hγ_rad hn
      hT_pow hloo_iter
  have hsdp_hat : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      IsPhaseSyncSDPSolution C U ↔ U = Matrix.vecMulVec z_hat.ofLp (star z_hat.ofLp) := fun U ↦
    sdp_unique_of_gpm_fixedPoint_in_basin hn hz_s hW (by linarith) hz_hat_torus hz_hat_dist
      hz_hat_inc hz_hat_fix U
  have hobj_eq_hat : ∀ z_obj ∈ complexUnitTorus n,
      IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re)
        (complexUnitTorus n) z_obj →
      Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp) =
        Matrix.vecMulVec z_hat.ofLp (star z_hat.ofLp) := by
    intro z_obj hz_obj hmax
    have hsdp_obj : IsPhaseSyncSDPSolution C (Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp)) := by
      refine ⟨outerSelf_mem_phaseSyncSDPFeasible hz_obj, fun V hV ↦ ?_⟩
      have hhat_opt := ((hsdp_hat _).2 rfl).2 V hV
      have hmax_hat : (star z_hat.ofLp ⬝ᵥ (C *ᵥ z_hat.ofLp)).re ≤
          (star z_obj.ofLp ⬝ᵥ (C *ᵥ z_obj.ofLp)).re := hmax hz_hat_torus
      rw [← trace_mul_outerSelf C z_hat, ← trace_mul_outerSelf C z_obj] at hmax_hat
      linarith
    exact (hsdp_hat _).1 hsdp_obj
  refine ⟨?_, ?_⟩
  · intro z_ppal hz_ppal z_obj hz_obj hmax
    have hppal_norm : ‖z_ppal‖ = 1 := hz_ppal.norm_eq_one hn
    obtain ⟨w, hw, hz_ppal_eq⟩ :=
      canonicalPrincipalEigenvector_phase_eq hn hz_s hW hW_lt4 hppal_norm hz_ppal.2
    have hu_ne : ∀ k : Fin n, u k ≠ 0 := fun k h0 ↦ by
      have hlb := (hu_entry k).1
      rw [h0, mul_zero, norm_zero] at hlb; norm_num at hlb
    have htorus_eq : torusProj z_ppal = w • torusProj u := by
      rw [hz_ppal_eq]; exact torusProj_phase_equiv hw hu_ne
    have htorus_dist8 : phaseSyncDist (torusProj z_ppal) z_s ≤ (1 / 8 : ℝ) * Real.sqrt n := by
      rw [htorus_eq, phaseSyncDist_smul_left_local hw]; exact hu_dist8
    have htorus_init_loo : ∀ k : Fin n,
        phaseSyncDist (torusProj z_ppal)
          (torusProj (canonicalPrincipalEigenvector z_s (zeroRowCol W k))) ≤ γ := fun k ↦ by
      rw [htorus_eq, phaseSyncDist_smul_left_local hw]; exact hu_init_loo k
    obtain ⟨z_hat', hz_hat'_torus, hz_hat'_dist, hz_hat'_inc, hz_hat'_fix, hconv'⟩ :=
      gpm_loo_induction_and_fixedPoint hn16 hz_s hW hW_op (torusProj_mem_unitTorus z_ppal)
        htorus_dist8 (fun k ↦ torusProj_mem_unitTorus _) hγ_nonneg htorus_init_loo hstep_γ
        hinc_close hγ_rad hn hT_pow hloo_iter
    have houter_obj : Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp) =
        Matrix.vecMulVec z_hat'.ofLp (star z_hat'.ofLp) := by
      have hsdp_hat' : IsPhaseSyncSDPSolution C
          (Matrix.vecMulVec z_hat'.ofLp (star z_hat'.ofLp)) :=
        (sdp_unique_of_gpm_fixedPoint_in_basin hn hz_s hW (by linarith) hz_hat'_torus
          hz_hat'_dist hz_hat'_inc hz_hat'_fix _).2 rfl
      have hhat'_eq_hat : Matrix.vecMulVec z_hat'.ofLp (star z_hat'.ofLp) =
          Matrix.vecMulVec z_hat.ofLp (star z_hat.ofLp) := (hsdp_hat _).1 hsdp_hat'
      exact (hobj_eq_hat z_obj hz_obj hmax).trans hhat'_eq_hat.symm
    have hdist0 : phaseSyncDist z_obj z_hat' = 0 :=
      phaseSyncDist_eq_zero_of_outerSelf_eq hn hz_obj hz_hat'_torus houter_obj
    have hdist_eq (v : EuclideanSpace ℂ (Fin n)) :
        phaseSyncDist v z_obj = phaseSyncDist v z_hat' := by
      have h1 := phaseSyncDist_triangle v z_hat' z_obj
      have h2 := phaseSyncDist_triangle v z_obj z_hat'
      rw [phaseSyncDist_symm z_hat' z_obj, hdist0] at h1
      rw [hdist0] at h2; linarith
    have hz_obj_norm : ‖z_obj‖ = Real.sqrt n := norm_eq_sqrt_of_mem_unitTorus hz_obj
    have htorus_rate (k : ℕ) :
        phaseSyncDist (gpmIter C (torusProj z_ppal) k) z_obj / ‖z_obj‖ ≤
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [hdist_eq, hz_obj_norm, div_le_iff₀ hsqrt_pos]
      exact hconv' k
    have hC_herm : C.IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star z_s.ofLp).isHermitian.add hW
    obtain ⟨hlam_lb, -, -, hinner_sq, -⟩ :=
      spiked_principalEigenvector_properties hn hz_s hW hW_lt4 hppal_norm hz_ppal.2
    have hstep_ppal : gpmStep C z_ppal = torusProj z_ppal := by
      have hmul := mulVec_eq_rayleigh_smul_of_isMax_rayleigh hC_herm hppal_norm hz_ppal.2
      have hlam_pos : 0 < (star z_ppal.ofLp ⬝ᵥ (C *ᵥ z_ppal.ofLp)).re := by linarith
      rw [gpmStep_def, hmul]
      have htoLp : WithLp.toLp 2
          (((star z_ppal.ofLp ⬝ᵥ (C *ᵥ z_ppal.ofLp)).re : ℂ) • z_ppal.ofLp) =
          (star z_ppal.ofLp ⬝ᵥ (C *ᵥ z_ppal.ofLp)).re • z_ppal := by
        ext i; simp [Complex.real_smul]
      rw [htoLp]; exact torusProj_smul_pos hlam_pos z_ppal
    have hiter_ppal (k : ℕ) : gpmIter C z_ppal (k + 1) = gpmIter C (torusProj z_ppal) k := by
      induction k with
      | zero => rw [gpmIter_succ, gpmIter_zero, gpmIter_zero, hstep_ppal]
      | succ k ih => rw [gpmIter_succ, ih, gpmIter_succ]
    have hobj_dist_zs : phaseSyncDist z_obj z_s ≤ (1 / 4 : ℝ) * Real.sqrt n := by
      have h1 := phaseSyncDist_triangle z_obj z_hat' z_s
      rw [hdist0, zero_add] at h1; exact h1.trans hz_hat'_dist
    intro t
    have hpow_nn (m : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ m := pow_nonneg (by norm_num) m
    refine ⟨?_, (htorus_rate t).trans (mul_le_of_le_one_left (hpow_nn t) (by norm_num))⟩
    rcases t with _ | k
    · rw [gpmIter_zero, pow_zero]
      exact phaseSyncDist_z_ppal_z_obj_div_le_one hn16 hz_obj hppal_norm hinner_sq hobj_dist_zs
    · rw [hiter_ppal k, pow_succ']
      exact (htorus_rate k).trans (mul_le_mul_of_nonneg_right (by norm_num) (hpow_nn k))
  · intro z_obj hz_obj hmax U
    rw [hobj_eq_hat z_obj hz_obj hmax]
    exact hsdp_hat U

/-- **Near-Optimal Phase Synchronization via Generalized Power Method** (Yiqiao Zhong and Nicolas
Boumal, *Near-optimal bounds for phase synchronization*, SIAM Journal on Optimization,
28(2):989–1016, 2018, Theorems 3.1 and 4.2): there exist universal constants $\delta > 0$,
$\rho \in (0, 1)$, and $C_{\mathrm{prob}} > 0$ such that for all integers $n \ge 1$, every noise
level $0 \le \sigma \le \delta \sqrt{n / \log n}$, and every ground-truth phase vector
$z^s \in \mathbb{T}^n$, with probability at least $1 - C_{\mathrm{prob}} / n^2$ under
$W \sim \mathcal{W}_{\mathbb{C}}(n, \sigma)$ and $C = z^s (z^s)^* + W$, for every principal unit
eigenvector $z^{\mathrm{ppal}}$ of $C$ and every maximum-likelihood maximizer
$z^{\mathrm{obj}} \in \mathbb{T}^n$, the generalized power method iterates initialized at either
$z^{\mathrm{ppal}}$ or $\mathcal{P}(z^{\mathrm{ppal}})$ contract geometrically to
$z^{\mathrm{obj}}$ at rate $\rho^t$. -/
theorem zhong_boumal_phaseSync_gpm :
    ∃ δ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_prob > 0,
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ δ * Real.sqrt ((n : ℝ) / Real.log n) →
          ∀ {z_s : EuclideanSpace ℂ (Fin n)}, z_s ∈ complexUnitTorus n →
            1 - C_prob / (n : ℝ) ^ 2 ≤
              (properComplexWignerMeasure n σ).real
                {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
                  ∀ z_ppal : EuclideanSpace ℂ (Fin n),
                    IsPrincipalUnitEigenvector C z_ppal →
                    ∀ z_obj ∈ complexUnitTorus n,
                      IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                        (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
                      ∀ t : ℕ,
                        phaseSyncDist (gpmIter C z_ppal t) z_obj / ‖z_obj‖ ≤ ρ ^ t ∧
                          phaseSyncDist (gpmIter C (torusProj z_ppal) t) z_obj / ‖z_obj‖ ≤ ρ ^ t} :=
  ⟨1 / 100000, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, 256, by norm_num,
    fun {_n} hn {_σ} hσ0 hσle {_z_s} hz_s ↦
      (zhong_boumal_joint_high_prob hn hσ0 hσle hz_s).trans
        (measureReal_mono fun _ hW ↦ hW.1)⟩

/-- **Near-Optimal Phase Synchronization SDP Tightness** (Yiqiao Zhong and Nicolas Boumal,
*Near-optimal bounds for phase synchronization*, SIAM Journal on Optimization,
28(2):989–1016, 2018, Theorem 4.1): there exist universal constants $\delta > 0$ and
$C_{\mathrm{prob}} > 0$ such that for all integers $n \ge 1$, every noise level
$0 \le \sigma \le \delta \sqrt{n / \log n}$, and every ground-truth phase vector
$z^s \in \mathbb{T}^n$, with probability at least $1 - C_{\mathrm{prob}} / n^2$ under
$W \sim \mathcal{W}_{\mathbb{C}}(n, \sigma)$ and $C = z^s (z^s)^* + W$, for every
maximum-likelihood maximizer $z^{\mathrm{obj}} \in \mathbb{T}^n$, the rank-one lift
$z^{\mathrm{obj}} (z^{\mathrm{obj}})^*$ is the unique global minimizer of the phase
synchronization semidefinite relaxation. -/
theorem zhong_boumal_phaseSync_sdp_exact :
    ∃ δ > 0, ∃ C_prob > 0,
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ δ * Real.sqrt ((n : ℝ) / Real.log n) →
          ∀ {z_s : EuclideanSpace ℂ (Fin n)}, z_s ∈ complexUnitTorus n →
            1 - C_prob / (n : ℝ) ^ 2 ≤
              (properComplexWignerMeasure n σ).real
                {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
                  ∀ z_obj ∈ complexUnitTorus n,
                    IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                      (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
                    ∀ U : Matrix (Fin n) (Fin n) ℂ,
                      IsPhaseSyncSDPSolution C U ↔
                        U = Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp)} :=
  ⟨1 / 100000, by norm_num, 256, by norm_num,
    fun {_n} hn {_σ} hσ0 hσle {_z_s} hz_s ↦
      (zhong_boumal_joint_high_prob hn hσ0 hσle hz_s).trans
        (measureReal_mono fun _ hW ↦ hW.2)⟩

/-! ### 4. Standard Corollaries of Zhong & Boumal (2018) -/

/-- Asymptotic convergence of the generalized power method to the MLE phase orbit on the
Zhong–Boumal high-probability event, starting from either `z_ppal` or `torusProj z_ppal`. -/
theorem zhong_boumal_gpm_tendsto :
    ∃ δ > 0, ∃ C_prob > 0,
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ δ * Real.sqrt ((n : ℝ) / Real.log n) →
          ∀ {z_s : EuclideanSpace ℂ (Fin n)}, z_s ∈ complexUnitTorus n →
            1 - C_prob / (n : ℝ) ^ 2 ≤
              (properComplexWignerMeasure n σ).real
                {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
                  ∀ z_ppal : EuclideanSpace ℂ (Fin n),
                    IsPrincipalUnitEigenvector C z_ppal →
                    ∀ z_obj ∈ complexUnitTorus n,
                      IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                        (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
                      Filter.Tendsto (fun t ↦ phaseSyncDist (gpmIter C z_ppal t) z_obj)
                        Filter.atTop (nhds 0) ∧
                        Filter.Tendsto
                          (fun t ↦ phaseSyncDist (gpmIter C (torusProj z_ppal) t) z_obj)
                          Filter.atTop (nhds 0)} := by
  obtain ⟨δ, hδ, ρ, hρ, C_prob, hC, hgpm⟩ := zhong_boumal_phaseSync_gpm
  refine ⟨δ, hδ, C_prob, hC, fun {n} hn {σ} hσ0 hσle {z_s} hz_s ↦ ?_⟩
  refine (hgpm hn hσ0 hσle hz_s).trans (measureReal_mono ?_)
  intro W hW
  dsimp only [mem_ofPred_eq] at hW ⊢
  intro z_ppal hz_ppal z_obj hz_obj hmax
  have hnorm_pos : 0 < ‖z_obj‖ := by
    rw [norm_eq_sqrt_of_mem_unitTorus hz_obj]
    exact Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have htend_geom : Filter.Tendsto (fun t : ℕ ↦ ‖z_obj‖ * ρ ^ t) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul ‖z_obj‖
  refine ⟨squeeze_zero (fun t ↦ phaseSyncDist_nonneg _ _) (fun t ↦ ?_) htend_geom,
    squeeze_zero (fun t ↦ phaseSyncDist_nonneg _ _) (fun t ↦ ?_) htend_geom⟩
  · have ht := (hW z_ppal hz_ppal z_obj hz_obj hmax t).1
    exact (div_le_iff₀ hnorm_pos).mp ht |>.trans_eq (mul_comm _ _)
  · have ht := (hW z_ppal hz_ppal z_obj hz_obj hmax t).2
    exact (div_le_iff₀ hnorm_pos).mp ht |>.trans_eq (mul_comm _ _)

/-- Uniqueness of the maximum-likelihood phase vector up to global phase (`phaseSyncDist z₁ z₂ = 0`)
on the Zhong–Boumal SDP exactness event. -/
theorem zhong_boumal_mle_unique_up_to_phase :
    ∃ δ > 0, ∃ C_prob > 0,
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ δ * Real.sqrt ((n : ℝ) / Real.log n) →
          ∀ {z_s : EuclideanSpace ℂ (Fin n)}, z_s ∈ complexUnitTorus n →
            1 - C_prob / (n : ℝ) ^ 2 ≤
              (properComplexWignerMeasure n σ).real
                {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
                  ∀ z₁ ∈ complexUnitTorus n,
                    IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                      (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z₁ →
                    ∀ z₂ ∈ complexUnitTorus n,
                      IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                        (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z₂ →
                      phaseSyncDist z₁ z₂ = 0} := by
  obtain ⟨δ, hδ, C_prob, hC, hsdp⟩ := zhong_boumal_phaseSync_sdp_exact
  refine ⟨δ, hδ, C_prob, hC, fun {n} hn {σ} hσ0 hσle {z_s} hz_s ↦ ?_⟩
  refine (hsdp hn hσ0 hσle hz_s).trans (measureReal_mono ?_)
  intro W hW
  dsimp only [mem_ofPred_eq] at hW ⊢
  intro z₁ hz₁ hmax₁ z₂ hz₂ hmax₂
  have hsol₁ : IsPhaseSyncSDPSolution (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W)
      (Matrix.vecMulVec z₁.ofLp (star z₁.ofLp)) :=
    (hW z₁ hz₁ hmax₁ _).mpr rfl
  have houter : Matrix.vecMulVec z₁.ofLp (star z₁.ofLp) =
      Matrix.vecMulVec z₂.ofLp (star z₂.ofLp) :=
    (hW z₂ hz₂ hmax₂ _).mp hsol₁
  exact phaseSyncDist_eq_zero_of_outerSelf_eq hn hz₁ hz₂ houter

/-- For sufficiently large dimension $n \ge N_0$, the Zhong–Boumal SDP exactness event has
probability strictly greater than $1 / 2$. -/
theorem zhong_boumal_sdp_exact_pos_prob :
    ∃ δ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, 1 ≤ n → N₀ ≤ n →
        ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ δ * Real.sqrt ((n : ℝ) / Real.log n) →
          ∀ {z_s : EuclideanSpace ℂ (Fin n)}, z_s ∈ complexUnitTorus n →
            1 / 2 <
              (properComplexWignerMeasure n σ).real
                {W | let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
                  ∀ z_obj ∈ complexUnitTorus n,
                    IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
                      (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj →
                    ∀ U : Matrix (Fin n) (Fin n) ℂ,
                      IsPhaseSyncSDPSolution C U ↔
                        U = Matrix.vecMulVec z_obj.ofLp (star z_obj.ofLp)} := by
  obtain ⟨δ, hδ, C_prob, hC, hsdp⟩ := zhong_boumal_phaseSync_sdp_exact
  refine ⟨δ, hδ, Nat.ceil (Real.sqrt (2 * C_prob)) + 1,
    fun {n} hn hN {σ} hσ0 hσle {z_s} hz_s ↦ ?_⟩
  have hbase := hsdp hn hσ0 hσle hz_s
  have hlt_n : Real.sqrt (2 * C_prob) < (n : ℝ) := by
    have hceil : Real.sqrt (2 * C_prob) ≤ (Nat.ceil (Real.sqrt (2 * C_prob)) : ℝ) := Nat.le_ceil _
    have hnat : (Nat.ceil (Real.sqrt (2 * C_prob)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN
    linarith
  have hsq : 2 * C_prob < (n : ℝ) ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * C_prob)]) hlt_n
    rwa [Real.sq_sqrt (by linarith)] at h1
  have hdiv : C_prob / (n : ℝ) ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hn)) (by norm_num)]
    linarith
  linarith

end ZhongBoumal

end Optimization
