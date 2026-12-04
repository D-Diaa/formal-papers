module

public import PaperLib.Analysis.Matrix.SchattenLipschitz.SymmetricProjector
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic

import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Fubini–Study Probability Measure, Projective Moment Operators, Welch Bound, and Matrix Reshuffling

Canonical Fubini–Study measure and projective `t`-moment operators on
`TauCeti.ComplexProjectiveSpace n`, Schur–Weyl formula for the Haar average over pure states
`fubiniStudyMomentOperator`, finite-ensemble frame potentials and the Welch bound, operator-norm
control via the Welch gap, and the bipartite matrix reshuffling involution `Matrix.reshuffle`, all
proved under standard Lean axioms.

## Main declarations

- `Matrix.pureDensityMatrix`, `Matrix.isDensityMatrix_pureDensityMatrix`,
  `Matrix.pureDensityMatrix_smul`, `Matrix.projOverlap`:
  rank-one pure-state density matrix `|ψ⟩⟨ψ|` and projective overlap modulus `|⟨φ|ψ⟩|`.
- `Matrix.fubiniStudyMeasure`, `Matrix.isProbabilityMeasure_fubiniStudyMeasure`:
  unitarily invariant Fubini–Study probability measure on `TauCeti.ComplexProjectiveSpace n`,
  realized as the pushforward of normalized Haar probability on `U(n + 1)`.
- `Matrix.momentOperator`, `Matrix.weightedMomentOperator`, `Matrix.discreteMomentOperator`:
  general, discrete weighted, and uniform `t`-copy projective moment operators.
- `Matrix.eq_smul_symProjector_of_commute_unitaryGroup`,
  `Matrix.haarTensorTwirl_of_symProjector_support`, `Matrix.fubiniStudyMomentOperator_eq`:
  Schur–Weyl identity identifying `momentOperator t (fubiniStudyMeasure n)` with
  `((n + t).choose t : ℂ)⁻¹ • symProjector ℂ (Fin (n + 1)) t`.
- `Matrix.framePotential`, `Matrix.uniformFramePotential`, `Matrix.welchBound_le_framePotential`,
  `Matrix.welchSqGap`, `Matrix.l2_opNorm_sq_le_of_symProjector_mul_trace_zero`,
  `Matrix.l2_opNorm_momentOperator_sub_le_welchSqGap`,
  `Matrix.schattenNorm_momentOperator_sub_le_welchBound`:
  frame potential representation of `‖T_{ν,t}‖₂²`, Hilbert–Schmidt decomposition against the
  uniform projective average, the Welch inequality, and `L²`/Schatten-`∞` Welch-gap bounds.
- `Matrix.reshuffle`, `Matrix.reshuffle_reshuffle`, `Matrix.reshuffle_kronecker`,
  `Matrix.schattenNorm_two_reshuffle`:
  bipartite matrix reshuffling involution preserving Hilbert–Schmidt norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Kronecker Matrix.Norms.L2Operator InnerProductSpace TensorProduct
open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Pure-state projectors and Fubini–Study probability measure -/

section PureState

/-- Borel measurable space on `TauCeti.ComplexProjectiveSpace n`, scoped locally to avoid orphan
global instances on an upstream carrier. -/
local instance instMeasurableSpaceCP (n : ℕ) :
    MeasurableSpace (TauCeti.ComplexProjectiveSpace n) :=
  borel _

/-- Scoped Borel space compatibility on `TauCeti.ComplexProjectiveSpace n`. -/
local instance instBorelSpaceCP (n : ℕ) :
    BorelSpace (TauCeti.ComplexProjectiveSpace n) :=
  ⟨rfl⟩

/-- Second-countability of `TauCeti.ComplexProjectiveSpace n` induced from its Fubini–Study
metric homeomorphism. -/
local instance instSecondCountableCP (n : ℕ) :
    SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) :=
  (TauCeti.ComplexProjectiveSpace.withFubiniStudyHomeomorph n).isEmbedding.secondCountableTopology

/-- Pure-state density matrix `|ψ⟩⟨ψ|` associated with a projective point
`p : TauCeti.ComplexProjectiveSpace n`. -/
def pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  TauCeti.ComplexProjectiveSpace.lift n
    (fun v ↦ of fun i j ↦
      (v : EuclideanSpace ℂ (Fin (n + 1))) i *
        star ((v : EuclideanSpace ℂ (Fin (n + 1))) j))
    (fun c v ↦ by
      ext i j
      have hc : c.1 * star c.1 = 1 := by
        have h : ‖c.1‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
        simp
      simp only [TauCeti.Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul, star_mul, of_apply]
      calc c.1 * v.1 i * (star (v.1 j) * star c.1)
          = (c.1 * star c.1) * (v.1 i * star (v.1 j)) := by ring
        _ = v.1 i * star (v.1 j) := by rw [hc, one_mul])
    p

/-- Definitional expansion of `Matrix.pureDensityMatrix`. -/
theorem pureDensityMatrix_def {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    pureDensityMatrix p =
      TauCeti.ComplexProjectiveSpace.lift n
        (fun v ↦ of fun i j ↦
          (v : EuclideanSpace ℂ (Fin (n + 1))) i *
            star ((v : EuclideanSpace ℂ (Fin (n + 1))) j))
        (fun c v ↦ by
          ext i j
          have hc : c.1 * star c.1 = 1 := by
            have h : ‖c.1‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
            simp
          simp only [TauCeti.Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul, star_mul,
            of_apply]
          calc c.1 * v.1 i * (star (v.1 j) * star c.1)
              = (c.1 * star c.1) * (v.1 i * star (v.1 j)) := by ring
            _ = v.1 i * star (v.1 j) := by rw [hc, one_mul])
        p := rfl

@[simp, grind =]
theorem pureDensityMatrix_mk {n : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    pureDensityMatrix (TauCeti.ComplexProjectiveSpace.mk n v) =
      of fun i j ↦ (v : EuclideanSpace ℂ (Fin (n + 1))) i *
        star ((v : EuclideanSpace ℂ (Fin (n + 1))) j) :=
  TauCeti.ComplexProjectiveSpace.lift_mk n _ _ v

@[simp]
theorem pureDensityMatrix_conjTranspose {n : ℕ}
    (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p)ᴴ = pureDensityMatrix p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    ext i j
    simp [conjTranspose_apply, star_mul]

/-- Every pure-state projector `pureDensityMatrix p` is Hermitian. -/
theorem isHermitian_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).IsHermitian :=
  pureDensityMatrix_conjTranspose p

/-- Every pure-state projector `pureDensityMatrix p` has unit trace. -/
theorem trace_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).trace = 1 := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [pureDensityMatrix_mk, trace]
    have hv : ‖(v : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp v.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hv
    have hterm (i : Fin (n + 1)) :
        (v : EuclideanSpace ℂ (Fin (n + 1))) i *
          star ((v : EuclideanSpace ℂ (Fin (n + 1))) i) =
          ((‖(v : EuclideanSpace ℂ (Fin (n + 1))) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [diag_apply, of_apply, hterm, ← Complex.ofReal_sum, hv, Complex.ofReal_one]

/-- Every pure-state projector `pureDensityMatrix p` is positive semidefinite. -/
theorem posSemidef_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).PosSemidef := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_pureDensityMatrix _) fun x ↦ ?_
    have hdot : star x ⬝ᵥ (pureDensityMatrix (TauCeti.ComplexProjectiveSpace.mk n v) *ᵥ x) =
        (∑ i : Fin (n + 1), star (x i) * v.1 i) *
          star (∑ i : Fin (n + 1), star (x i) * v.1 i) := by
      simp only [dotProduct, mulVec, pureDensityMatrix_mk, of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, Complex.star_def, Complex.mul_conj]
    exact Complex.nonneg_iff.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩

/-- Every pure-state matrix `pureDensityMatrix p` is a density matrix (`PosSemidef` with trace
`1`). -/
theorem isDensityMatrix_pureDensityMatrix {n : ℕ}
    (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_pureDensityMatrix p, trace_pureDensityMatrix p⟩

@[simp]
theorem pureDensityMatrix_mul_self {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    pureDensityMatrix p * pureDensityMatrix p = pureDensityMatrix p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    have htr := trace_pureDensityMatrix (TauCeti.ComplexProjectiveSpace.mk n v)
    rw [pureDensityMatrix_mk, trace] at htr
    simp only [diag_apply, of_apply] at htr
    rw [pureDensityMatrix_mk]
    ext i j
    simp only [Matrix.mul_apply, of_apply]
    calc ∑ k : Fin (n + 1), (v.1 i * star (v.1 k)) * (v.1 k * star (v.1 j))
        = (v.1 i * star (v.1 j)) * ∑ k : Fin (n + 1), v.1 k * star (v.1 k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = (v.1 i * star (v.1 j)) * 1 := by rw [htr]
      _ = v.1 i * star (v.1 j) := mul_one _

/-- Unitary covariance: `pureDensityMatrix (U • p) = U * pureDensityMatrix p * Uᴴ`. -/
@[simp]
theorem pureDensityMatrix_smul {n : ℕ} (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p : TauCeti.ComplexProjectiveSpace n) :
    pureDensityMatrix (U • p) =
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * pureDensityMatrix p *
        (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [TauCeti.ComplexProjectiveSpace.smul_mk, pureDensityMatrix_mk, pureDensityMatrix_mk]
    ext i j
    have hval (k : Fin (n + 1)) :
        ((UnitaryGroup.toLinearIsometryEquiv U • v :
          Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
            EuclideanSpace ℂ (Fin (n + 1))) k =
          ∑ a : Fin (n + 1), (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k a * v.1 a := by
      rw [LinearIsometryEquiv.coe_smul_unitSphere, UnitaryGroup.toLinearIsometryEquiv_apply]
      simp [Matrix.mulVec, dotProduct]
    simp only [of_apply, Matrix.mul_apply, conjTranspose_apply, hval, star_sum, star_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring

/-- Continuity of `pureDensityMatrix` on `TauCeti.ComplexProjectiveSpace n`. -/
theorem continuous_pureDensityMatrix {n : ℕ} :
    Continuous (pureDensityMatrix (n := n)) := by
  rw [(TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  have heq : (pureDensityMatrix (n := n) ∘ TauCeti.ComplexProjectiveSpace.mk n) =
      fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        of fun i j ↦ v.1 i * star (v.1 j) := by
    ext v i j
    simp
  rw [heq]
  refine continuous_matrix fun i j ↦ ?_
  fun_prop

/-- Projective overlap modulus `|⟨φ|ψ⟩|` between two points of `ComplexProjectiveSpace n`. -/
def projOverlap {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  TauCeti.ComplexProjectiveSpace.innerNorm p q

/-- Definitional expansion of `Matrix.projOverlap`. -/
theorem projOverlap_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    projOverlap p q = TauCeti.ComplexProjectiveSpace.innerNorm p q := rfl

@[simp, grind =]
theorem projOverlap_mk {n : ℕ}
    (v w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    projOverlap (TauCeti.ComplexProjectiveSpace.mk n v)
        (TauCeti.ComplexProjectiveSpace.mk n w) =
      ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (w : EuclideanSpace ℂ (Fin (n + 1)))‖ := by
  rw [projOverlap_def, TauCeti.ComplexProjectiveSpace.innerNorm_mk]

/-- Overlap-trace identity `|⟨φ|ψ⟩|² = Re Tr(|φ⟩⟨φ| * |ψ⟩⟨ψ|)` (with imaginary part zero). -/
theorem projOverlap_sq_eq_re_trace_mul {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    projOverlap p q ^ 2 = RCLike.re (pureDensityMatrix p * pureDensityMatrix q).trace := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [projOverlap_mk, pureDensityMatrix_mk, pureDensityMatrix_mk]
  have htr : (of (fun i j ↦ v.1 i * star (v.1 j)) *
      of (fun i j ↦ w.1 i * star (w.1 j))).trace =
      (inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (w : EuclideanSpace ℂ (Fin (n + 1)))) *
        star (inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
          (w : EuclideanSpace ℂ (Fin (n + 1)))) := by
    have hinner : inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (w : EuclideanSpace ℂ (Fin (n + 1))) = ∑ i : Fin (n + 1), star (v.1 i) * w.1 i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, of_apply, hinner, star_sum, star_mul,
      star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    Complex.ofReal_re]

private lemma trace_pureDensityMatrix_mul {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p * pureDensityMatrix q).trace = ((projOverlap p q ^ 2 : ℝ) : ℂ) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [projOverlap_mk, pureDensityMatrix_mk, pureDensityMatrix_mk]
  have hinner : inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
      (w : EuclideanSpace ℂ (Fin (n + 1))) = ∑ i : Fin (n + 1), star (v.1 i) * w.1 i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]
  have htr : (of (fun i j ↦ v.1 i * star (v.1 j)) *
      of (fun i j ↦ w.1 i * star (w.1 j))).trace =
      (inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (w : EuclideanSpace ℂ (Fin (n + 1)))) *
        star (inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
          (w : EuclideanSpace ℂ (Fin (n + 1)))) := by
    simp only [trace, diag_apply, Matrix.mul_apply, of_apply, hinner, star_sum, star_mul,
      star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Fubini–Study probability measure on `TauCeti.ComplexProjectiveSpace n`, defined as the
pushforward of normalized Haar probability on `U(n + 1)` along `U ↦ U • basePoint n`. -/
def fubiniStudyMeasure (n : ℕ) : Measure (TauCeti.ComplexProjectiveSpace n) :=
  Measure.map (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
    U • TauCeti.ComplexProjectiveSpace.basePoint n)
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ))

/-- Definitional expansion of `Matrix.fubiniStudyMeasure`. -/
theorem fubiniStudyMeasure_def (n : ℕ) :
    fubiniStudyMeasure n =
      Measure.map (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
        U • TauCeti.ComplexProjectiveSpace.basePoint n)
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ)) := rfl

/-- `fubiniStudyMeasure n` is a probability measure on `TauCeti.ComplexProjectiveSpace n`. -/
theorem isProbabilityMeasure_fubiniStudyMeasure (n : ℕ) :
    IsProbabilityMeasure (fubiniStudyMeasure n) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
      U • TauCeti.ComplexProjectiveSpace.basePoint n) :=
    continuous_id.smul continuous_const
  exact Measure.isProbabilityMeasure_map_iff hcont.aemeasurable |>.mpr inferInstance

/-- Integration against `fubiniStudyMeasure n` pulls back to normalized Haar integration on
`U(n + 1)`. -/
theorem integral_fubiniStudyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : C(TauCeti.ComplexProjectiveSpace n, E)) :
    (∫ p, f p ∂fubiniStudyMeasure n) =
      ∫ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
        f (U • TauCeti.ComplexProjectiveSpace.basePoint n)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
      U • TauCeti.ComplexProjectiveSpace.basePoint n) :=
    continuous_id.smul continuous_const
  exact integral_map hcont.aemeasurable f.continuous.aestronglyMeasurable

/-- Unitary invariance of integration against `fubiniStudyMeasure n`. -/
theorem integral_fubiniStudyMeasure_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : C(TauCeti.ComplexProjectiveSpace n, E))
    (V : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    (∫ p, f (V • p) ∂fubiniStudyMeasure n) = ∫ p, f p ∂fubiniStudyMeasure n := by
  have hact : Continuous (fun p : TauCeti.ComplexProjectiveSpace n ↦ V • p) :=
    (continuous_const (y := V)).smul continuous_id
  let g : C(TauCeti.ComplexProjectiveSpace n, E) := f.comp ⟨fun p ↦ V • p, hact⟩
  change (∫ p, g p ∂fubiniStudyMeasure n) = _
  rw [integral_fubiniStudyMeasure n g, integral_fubiniStudyMeasure n f]
  have hfun : (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
      g (U • TauCeti.ComplexProjectiveSpace.basePoint n)) =
      fun U ↦ f ((V * U) • TauCeti.ComplexProjectiveSpace.basePoint n) := by
    funext U
    simp [g, mul_smul]
  rw [hfun]
  exact integral_unitaryGroup_mul_left
    (fun U ↦ f (U • TauCeti.ComplexProjectiveSpace.basePoint n)) V

end PureState

/-! ### 2. Projective moment operators and Schur–Weyl evaluation -/

section MomentOperators

/-- Borel measurable space on `TauCeti.ComplexProjectiveSpace n`. -/
local instance instMeasurableSpaceCP' (n : ℕ) :
    MeasurableSpace (TauCeti.ComplexProjectiveSpace n) :=
  borel _

/-- Scoped Borel space compatibility on `TauCeti.ComplexProjectiveSpace n`. -/
local instance instBorelSpaceCP' (n : ℕ) :
    BorelSpace (TauCeti.ComplexProjectiveSpace n) :=
  ⟨rfl⟩

/-- Second-countability of `TauCeti.ComplexProjectiveSpace n`. -/
local instance instSecondCountableCP' (n : ℕ) :
    SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) :=
  (TauCeti.ComplexProjectiveSpace.withFubiniStudyHomeomorph n).isEmbedding.secondCountableTopology

/-- General `t`-copy moment operator `T_{μ, t} = ∫ (|ψ⟩⟨ψ|)^{⊗t} dμ(ψ)` of a Borel measure `μ`
on `TauCeti.ComplexProjectiveSpace n`. -/
def momentOperator {n : ℕ} (t : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) :
    Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
  ∫ p, piKronecker (fun _ : Fin t ↦ pureDensityMatrix p) ∂μ

/-- Definitional expansion of `Matrix.momentOperator`. -/
theorem momentOperator_def {n : ℕ} (t : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) :
    momentOperator t μ =
      ∫ p, piKronecker (fun _ : Fin t ↦ pureDensityMatrix p) ∂μ := rfl

/-- Weighted finite-ensemble `t`-copy moment operator `∑ i, w i • (|ψ_i⟩⟨ψ_i|)^{⊗t}`. -/
def weightedMomentOperator {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
  ∑ i : ι, (w i : ℂ) • piKronecker (fun _ : Fin t ↦ pureDensityMatrix (p i))

/-- Definitional expansion of `Matrix.weightedMomentOperator`. -/
theorem weightedMomentOperator_def {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    weightedMomentOperator t w p =
      ∑ i : ι, (w i : ℂ) • piKronecker (fun _ : Fin t ↦ pureDensityMatrix (p i)) := rfl

/-- Uniform discrete `t`-copy moment operator `(card ι)⁻¹ • ∑ i, (|ψ_i⟩⟨ψ_i|)^{⊗t}`. -/
def discreteMomentOperator {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (p : ι → TauCeti.ComplexProjectiveSpace n) :
    Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
  weightedMomentOperator t (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) p

/-- Definitional expansion of `Matrix.discreteMomentOperator`. -/
theorem discreteMomentOperator_def {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (p : ι → TauCeti.ComplexProjectiveSpace n) :
    discreteMomentOperator t p =
      ((Fintype.card ι : ℂ)⁻¹) •
        ∑ i : ι, piKronecker (fun _ : Fin t ↦ pureDensityMatrix (p i)) := by
  simp [discreteMomentOperator, weightedMomentOperator_def, Finset.smul_sum]

/-- Uniform `t`-copy Fubini–Study moment operator `momentOperator t (fubiniStudyMeasure n)`. -/
def fubiniStudyMomentOperator (n t : ℕ) :
    Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
  momentOperator t (fubiniStudyMeasure n)

/-- Definitional expansion of `Matrix.fubiniStudyMomentOperator`. -/
theorem fubiniStudyMomentOperator_def (n t : ℕ) :
    fubiniStudyMomentOperator n t = momentOperator t (fubiniStudyMeasure n) := rfl

private lemma continuous_piKronecker_pureDensityMatrix {n : ℕ} (t : ℕ) :
    Continuous (fun p : TauCeti.ComplexProjectiveSpace n ↦
      piKronecker (fun _ : Fin t ↦ pureDensityMatrix p)) := by
  refine continuous_matrix fun σ τ ↦ ?_
  simp only [piKronecker_apply]
  exact continuous_finsetProd _ fun r _ ↦
    continuous_pureDensityMatrix.matrix_elem (σ r) (τ r)

private lemma integrable_piKronecker_pureDensityMatrix {n : ℕ} (t : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) [IsFiniteMeasure μ] :
    Integrable (fun p : TauCeti.ComplexProjectiveSpace n ↦
      piKronecker (fun _ : Fin t ↦ pureDensityMatrix p)) μ :=
  (continuous_piKronecker_pureDensityMatrix t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Left support of any projective moment operator on the symmetric subspace. -/
theorem symProjector_mul_momentOperator {n : ℕ} (t : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) [IsFiniteMeasure μ] :
    symProjector ℂ (Fin (n + 1)) t * momentOperator t μ = momentOperator t μ := by
  have hint := integrable_piKronecker_pureDensityMatrix t μ
  let L : Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ →L[ℂ]
      Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ symProjector ℂ (Fin (n + 1)) t * X
        map_add' := fun X Y ↦ mul_add _ X Y
        map_smul' := fun c X ↦ by simp }
      ‖symProjector ℂ (Fin (n + 1)) t‖ fun X ↦ l2_opNorm_mul _ X
  have hcomm : L (momentOperator t μ) =
      ∫ p, symProjector ℂ (Fin (n + 1)) t *
        piKronecker (fun _ : Fin t ↦ pureDensityMatrix p) ∂μ :=
    (L.integral_comp_comm hint).symm
  change L (momentOperator t μ) = momentOperator t μ
  rw [hcomm, momentOperator_def]
  congr 1
  funext p
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [pureDensityMatrix_mk]
    exact symProjector_mul_piKronecker_rankOne t v.1

/-- Right support of any projective moment operator on the symmetric subspace. -/
theorem momentOperator_mul_symProjector {n : ℕ} (t : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) [IsFiniteMeasure μ] :
    momentOperator t μ * symProjector ℂ (Fin (n + 1)) t = momentOperator t μ := by
  have hint := integrable_piKronecker_pureDensityMatrix t μ
  let R : Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ →L[ℂ]
      Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ X * symProjector ℂ (Fin (n + 1)) t
        map_add' := fun X Y ↦ add_mul X Y _
        map_smul' := fun c X ↦ by simp }
      ‖symProjector ℂ (Fin (n + 1)) t‖ fun X ↦ by
        calc ‖X * symProjector ℂ (Fin (n + 1)) t‖
            ≤ ‖X‖ * ‖symProjector ℂ (Fin (n + 1)) t‖ := l2_opNorm_mul X _
          _ = ‖symProjector ℂ (Fin (n + 1)) t‖ * ‖X‖ := mul_comm _ _
  have hcomm : R (momentOperator t μ) =
      ∫ p, piKronecker (fun _ : Fin t ↦ pureDensityMatrix p) *
        symProjector ℂ (Fin (n + 1)) t ∂μ :=
    (R.integral_comp_comm hint).symm
  change R (momentOperator t μ) = momentOperator t μ
  rw [hcomm, momentOperator_def]
  congr 1
  funext p
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [pureDensityMatrix_mk]
    exact piKronecker_rankOne_mul_symProjector t v.1

/-- Left support of any weighted discrete moment operator on the symmetric subspace. -/
theorem symProjector_mul_weightedMomentOperator {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    symProjector ℂ (Fin (n + 1)) t * weightedMomentOperator t w p =
      weightedMomentOperator t w p := by
  rw [weightedMomentOperator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul]
  congr 1
  induction (p i) using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [pureDensityMatrix_mk]
    exact symProjector_mul_piKronecker_rankOne t v.1

/-- Right support of any weighted discrete moment operator on the symmetric subspace. -/
theorem weightedMomentOperator_mul_symProjector {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    weightedMomentOperator t w p * symProjector ℂ (Fin (n + 1)) t =
      weightedMomentOperator t w p := by
  rw [weightedMomentOperator_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul]
  congr 1
  induction (p i) using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [pureDensityMatrix_mk]
    exact piKronecker_rankOne_mul_symProjector t v.1

/-- Every real-weighted discrete moment operator is Hermitian. -/
theorem isHermitian_weightedMomentOperator {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    (weightedMomentOperator t w p).IsHermitian := by
  rw [Matrix.IsHermitian, weightedMomentOperator_def, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, piKronecker_conjTranspose]
  congr 2
  funext r
  exact pureDensityMatrix_conjTranspose (p i)

/-- Every finite-measure moment operator is Hermitian. -/
theorem isHermitian_momentOperator {n : ℕ} (t : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) [IsFiniteMeasure μ] :
    (momentOperator t μ).IsHermitian := by
  have hint := integrable_piKronecker_pureDensityMatrix t μ
  let ctCLM : Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ →L[ℝ]
      Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
    LinearMap.mkContinuous
      { toFun := conjTranspose
        map_add' := conjTranspose_add
        map_smul' := fun r X ↦ by simp }
      1 fun X ↦ by change ‖Xᴴ‖ ≤ 1 * ‖X‖; rw [one_mul, l2_opNorm_conjTranspose]
  rw [Matrix.IsHermitian, momentOperator_def]
  change ctCLM (∫ p, piKronecker (fun _ : Fin t ↦ pureDensityMatrix p) ∂μ) = _
  rw [← ctCLM.integral_comp_comm hint]
  congr 1
  funext p
  change (piKronecker (fun _ : Fin t ↦ pureDensityMatrix p))ᴴ = _
  rw [piKronecker_conjTranspose]
  congr 1
  funext r
  exact pureDensityMatrix_conjTranspose p

/-- Trace of `momentOperator t μ` for a probability measure `μ` equals `1`. -/
theorem trace_momentOperator {n : ℕ} (t : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) [IsProbabilityMeasure μ] :
    (momentOperator t μ).trace = 1 := by
  have hint := integrable_piKronecker_pureDensityMatrix t μ
  let trCLM : Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      (traceLinearMap (Fin t → Fin (n + 1)) ℂ ℂ)
      (Fintype.card (Fin t → Fin (n + 1)))
      norm_trace_le_card_mul_l2_opNorm
  rw [momentOperator_def]
  change trCLM (∫ p, piKronecker (fun _ : Fin t ↦ pureDensityMatrix p) ∂μ) = 1
  rw [← trCLM.integral_comp_comm hint]
  have hfun : (fun p : TauCeti.ComplexProjectiveSpace n ↦
      trCLM (piKronecker fun _ : Fin t ↦ pureDensityMatrix p)) = fun _ ↦ (1 : ℂ) := by
    funext p
    change (piKronecker fun _ : Fin t ↦ pureDensityMatrix p).trace = 1
    rw [trace_piKronecker]
    simp [trace_pureDensityMatrix]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- Trace of `weightedMomentOperator t w p` equals `∑ i, (w i : ℂ)`. -/
theorem trace_weightedMomentOperator {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    (weightedMomentOperator t w p).trace = ∑ i : ι, (w i : ℂ) := by
  rw [weightedMomentOperator_def, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_smul, trace_piKronecker]
  simp [trace_pureDensityMatrix]

private lemma commute_kroneckerPower_of_commute_unitaryGroup {N t : ℕ}
    (O : Matrix (Fin t → Fin N) (Fin t → Fin N) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
      piKronecker (fun _ : Fin t ↦ (U : Matrix (Fin N) (Fin N) ℂ)) * O *
        (piKronecker (fun _ : Fin t ↦ (U : Matrix (Fin N) (Fin N) ℂ)))ᴴ = O)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Commute O (A.kroneckerPower (Fin t)) := by
  have hU_comm (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
      U.kroneckerPower (Fin t) * O = O * U.kroneckerPower (Fin t) := by
    have hpi : piKronecker (fun _ : Fin t ↦ U) = U.kroneckerPower (Fin t) := by
      ext f g
      rw [piKronecker_apply, kroneckerPower_apply]
    have hinv : (piKronecker (fun _ : Fin t ↦ U))ᴴ * piKronecker (fun _ : Fin t ↦ U) = 1 := by
      rw [piKronecker_conjTranspose, piKronecker_mul]
      have h1 : (fun _ : Fin t ↦ Uᴴ * U) = fun _ : Fin t ↦ (1 : Matrix (Fin N) (Fin N) ℂ) := by
        funext _
        rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU]
      rw [h1, piKronecker_one]
    have hc := hcomm ⟨U, hU⟩
    calc U.kroneckerPower (Fin t) * O
        = piKronecker (fun _ : Fin t ↦ U) * O * 1 := by rw [hpi, Matrix.mul_one]
      _ = piKronecker (fun _ : Fin t ↦ U) * O *
            ((piKronecker (fun _ : Fin t ↦ U))ᴴ * piKronecker (fun _ : Fin t ↦ U)) := by
          rw [hinv]
      _ = (piKronecker (fun _ : Fin t ↦ U) * O * (piKronecker (fun _ : Fin t ↦ U))ᴴ) *
            piKronecker (fun _ : Fin t ↦ U) := by simp only [Matrix.mul_assoc]
      _ = O * U.kroneckerPower (Fin t) := by rw [hc, hpi]
  ext f g
  let PL : MvPolynomial (Fin N × Fin N) ℂ :=
    ∑ h : Fin t → Fin N, MvPolynomial.C (O f h) * ∏ r : Fin t, MvPolynomial.X (h r, g r)
  let PR : MvPolynomial (Fin N × Fin N) ℂ :=
    ∑ h : Fin t → Fin N, MvPolynomial.C (O h g) * ∏ r : Fin t, MvPolynomial.X (f r, h r)
  have hevalL (B : Matrix (Fin N) (Fin N) ℂ) :
      MvPolynomial.eval (fun ij : Fin N × Fin N ↦ B ij.1 ij.2) PL =
        (O * B.kroneckerPower (Fin t)) f g := by
    simp [PL, Matrix.mul_apply, kroneckerPower_apply]
  have hevalR (B : Matrix (Fin N) (Fin N) ℂ) :
      MvPolynomial.eval (fun ij : Fin N × Fin N ↦ B ij.1 ij.2) PR =
        (B.kroneckerPower (Fin t) * O) f g := by
    simp only [PR, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
      Matrix.mul_apply, kroneckerPower_apply]
    exact Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
  have hP_eq : PL = PR := by
    refine MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ ?_
    rw [hevalL, hevalR, hU_comm U hU]
  have hA := congrArg (MvPolynomial.eval (fun ij : Fin N × Fin N ↦ A ij.1 ij.2)) hP_eq
  rwa [hevalL, hevalR] at hA

private lemma permTensorAction_toMatrix {N t : ℕ} (σ : Equiv.Perm (Fin t)) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ N t) (TauCeti.tensorPowerBasis ℂ N t)
        (TauCeti.permTensorAction ℂ N t σ) =
      permTensorMatrix (𝕜 := ℂ) (I := Fin N) t σ := by
  ext f g
  rw [LinearMap.toMatrix_apply, TauCeti.permTensorAction_tensorPowerBasis]
  simp only [Module.Basis.repr_self, Finsupp.single_apply, permTensorMatrix_apply]
  have hiff : (fun i ↦ g (σ.symm i)) = f ↔ f ∘ ⇑σ = g := by
    constructor
    · rintro rfl; ext i; simp
    · rintro rfl; ext i; simp
  simp [hiff]

private lemma eq_smul_symProjector_fin {N t : ℕ}
    (O : Matrix (Fin t → Fin N) (Fin t → Fin N) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
      piKronecker (fun _ : Fin t ↦ (U : Matrix (Fin N) (Fin N) ℂ)) * O *
        (piKronecker (fun _ : Fin t ↦ (U : Matrix (Fin N) (Fin N) ℂ)))ᴴ = O)
    (hsupp : symProjector ℂ (Fin N) t * O = O) :
    ∃ c : ℂ, O = c • symProjector ℂ (Fin N) t := by
  let B := TauCeti.tensorPowerBasis ℂ N t
  let e := LinearMap.toMatrixAlgEquiv B
  have hfact : NeZero (Nat.factorial t : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'⟩
  have hmem : e.symm O ∈ (TauCeti.permTensorActionAlgHom ℂ N t).range := by
    rw [TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep]
    intro g
    apply e.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    have hg : e (TauCeti.tensorPowerRep ℂ N t g) =
        ((g : Matrix (Fin N) (Fin N) ℂ)).kroneckerPower (Fin t) := by
      change LinearMap.toMatrix B B (TauCeti.tensorPowerRep ℂ N t g) = _
      rw [TauCeti.tensorPowerRep, Representation.tensorPower_apply]
      have hstd : TauCeti.stdRep ℂ N g = ((g : Matrix (Fin N) (Fin N) ℂ)).mulVecLin := by
        ext v i
        simp [TauCeti.stdRep_apply]
      rw [hstd]
      exact Matrix.toMatrix_piTensorProductMap_tensorPowerBasis (g : Matrix (Fin N) (Fin N) ℂ)
    rw [hg]
    exact commute_kroneckerPower_of_commute_unitaryGroup O hcomm (g : Matrix (Fin N) (Fin N) ℂ)
  obtain ⟨a, ha⟩ := hmem
  have hO_sum : O = ∑ σ : Equiv.Perm (Fin t),
      a.coeff σ • permTensorMatrix (𝕜 := ℂ) (I := Fin N) t σ := by
    calc O = e (e.symm O) := (e.apply_symm_apply O).symm
      _ = e (TauCeti.permTensorActionAlgHom ℂ N t a) := congrArg e ha.symm
      _ = e (∑ σ : Equiv.Perm (Fin t), a.coeff σ • TauCeti.permTensorAction ℂ N t σ) := by
            rw [TauCeti.permTensorActionAlgHom_eq_sum]
      _ = ∑ σ : Equiv.Perm (Fin t), a.coeff σ • e (TauCeti.permTensorAction ℂ N t σ) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun σ _ ↦ map_smul e _ _
      _ = ∑ σ : Equiv.Perm (Fin t),
            a.coeff σ • permTensorMatrix (𝕜 := ℂ) (I := Fin N) t σ := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [← permTensorAction_toMatrix σ]
            rfl
  refine ⟨∑ σ : Equiv.Perm (Fin t), a.coeff σ, ?_⟩
  calc O = symProjector ℂ (Fin N) t * O := hsupp.symm
    _ = symProjector ℂ (Fin N) t *
          ∑ σ : Equiv.Perm (Fin t),
            a.coeff σ • permTensorMatrix (𝕜 := ℂ) (I := Fin N) t σ := by rw [hO_sum]
    _ = ∑ σ : Equiv.Perm (Fin t),
          a.coeff σ • (symProjector ℂ (Fin N) t *
            permTensorMatrix (𝕜 := ℂ) (I := Fin N) t σ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ Matrix.mul_smul _ _ _
    _ = ∑ σ : Equiv.Perm (Fin t), a.coeff σ • symProjector ℂ (Fin N) t := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [symProjector_mul_permTensorMatrix]
    _ = (∑ σ : Equiv.Perm (Fin t), a.coeff σ) • symProjector ℂ (Fin N) t := by
          rw [Finset.sum_smul]

/-- **Schur's lemma on the symmetric tensor subspace:** any `t`-copy operator `O` supported on the
symmetric subspace (`symProjector ℂ d t * O = O`) and invariant under diagonal `U(d)` conjugation
is a scalar multiple of `symProjector ℂ d t`. -/
theorem eq_smul_symProjector_of_commute_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d]
    (t : ℕ) (O : Matrix (Fin t → d) (Fin t → d) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup d ℂ,
      piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)))ᴴ = O)
    (hsupp : symProjector ℂ d t * O = O) :
    ∃ c : ℂ, O = c • symProjector ℂ d t := by
  let e : d ≃ Fin (Fintype.card d) := Fintype.equivFin d
  let ef : (Fin t → d) ≃ (Fin t → Fin (Fintype.card d)) := Equiv.piCongrRight fun _ ↦ e
  let O' : Matrix (Fin t → Fin (Fintype.card d)) (Fin t → Fin (Fintype.card d)) ℂ :=
    O.submatrix ef.symm ef.symm
  have hsym : (symProjector ℂ d t).submatrix ef.symm ef.symm =
      symProjector ℂ (Fin (Fintype.card d)) t := by
    ext f g
    simp only [submatrix_apply, symProjector_def, Matrix.smul_apply, Matrix.sum_apply,
      permTensorMatrix_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hiff : ef.symm f ∘ ⇑σ = ef.symm g ↔ f ∘ ⇑σ = g := by
      simp [ef, funext_iff]
    simp [hiff]
  have hsupp' : symProjector ℂ (Fin (Fintype.card d)) t * O' = O' := by
    rw [← hsym]
    dsimp only [O']
    rw [submatrix_mul_equiv, hsupp]
  have hcomm' : ∀ U : Matrix.unitaryGroup (Fin (Fintype.card d)) ℂ,
      piKronecker (fun _ : Fin t ↦ (U : Matrix _ _ ℂ)) * O' *
        (piKronecker (fun _ : Fin t ↦ (U : Matrix _ _ ℂ)))ᴴ = O' := by
    intro U
    let Ud : Matrix.unitaryGroup d ℂ :=
      ⟨(U : Matrix _ _ ℂ).submatrix e e, Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩
    have hpi : piKronecker (fun _ : Fin t ↦ (U : Matrix _ _ ℂ)) =
        (piKronecker (fun _ : Fin t ↦ (Ud : Matrix d d ℂ))).submatrix ef.symm ef.symm := by
      ext f g
      simp [Ud, ef, piKronecker_apply]
    have hpi_ct : (piKronecker (fun _ : Fin t ↦ (U : Matrix _ _ ℂ)))ᴴ =
        (piKronecker (fun _ : Fin t ↦ (Ud : Matrix d d ℂ)))ᴴ.submatrix ef.symm ef.symm := by
      ext f g
      simp [Ud, ef, piKronecker_apply]
    rw [hpi_ct, hpi]
    dsimp only [O']
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hcomm Ud]
  obtain ⟨c, hc⟩ := eq_smul_symProjector_fin O' hcomm' hsupp'
  refine ⟨c, ?_⟩
  have hsub : O.submatrix ef.symm ef.symm = (c • symProjector ℂ d t).submatrix ef.symm ef.symm := by
    calc O.submatrix ef.symm ef.symm
        = c • symProjector ℂ (Fin (Fintype.card d)) t := hc
      _ = c • ((symProjector ℂ d t).submatrix ef.symm ef.symm) := by rw [← hsym]
      _ = (c • symProjector ℂ d t).submatrix ef.symm ef.symm := by ext; simp
  exact submatrix_injective ef.symm.surjective ef.symm.surjective hsub

/-- **Haar tensor twirl on the symmetric subspace:** if `O : Matrix (Fin t → d) (Fin t → d) ℂ`
satisfies `symProjector ℂ d t * O = O` on a nonempty finite index set `d`, then
`haarTensorTwirl t O = (O.trace / ((card d + t - 1).choose t : ℂ)) • symProjector ℂ d t`. -/
theorem haarTensorTwirl_of_symProjector_support {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (t : ℕ) (O : Matrix (Fin t → d) (Fin t → d) ℂ)
    (hsupp : symProjector ℂ d t * O = O) :
    haarTensorTwirl t O =
      (O.trace / (((Fintype.card d + t - 1).choose t : ℕ) : ℂ)) • symProjector ℂ d t := by
  have htwirl_supp : symProjector ℂ d t * haarTensorTwirl t O = haarTensorTwirl t O := by
    let L : Matrix (Fin t → d) (Fin t → d) ℂ →L[ℂ] Matrix (Fin t → d) (Fin t → d) ℂ :=
      LinearMap.mkContinuous
        { toFun := fun X ↦ symProjector ℂ d t * X
          map_add' := fun X Y ↦ mul_add _ X Y
          map_smul' := fun c X ↦ by simp }
        ‖symProjector ℂ d t‖ fun X ↦ l2_opNorm_mul _ X
    change L (haarTensorTwirl t O) = haarTensorTwirl t O
    rw [haarTensorTwirl_def, ← L.integral_comp_comm (integrable_unitaryGroup_piKronecker_conj t O)]
    congr 1
    funext U
    change symProjector ℂ d t *
      (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)))ᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (commute_symProjector_piKronecker t (U : Matrix d d ℂ)).eq,
      Matrix.mul_assoc (piKronecker _), hsupp]
  obtain ⟨c, hc⟩ := eq_smul_symProjector_of_commute_unitaryGroup t (haarTensorTwirl t O)
    (fun U ↦ unitary_piKronecker_conj_haarTensorTwirl t O U) htwirl_supp
  have htr_twirl : (haarTensorTwirl t O).trace = O.trace := by
    let trCLM : Matrix (Fin t → d) (Fin t → d) ℂ →L[ℂ] ℂ :=
      LinearMap.mkContinuous (traceLinearMap (Fin t → d) ℂ ℂ) (Fintype.card (Fin t → d))
        norm_trace_le_card_mul_l2_opNorm
    rw [haarTensorTwirl_def]
    change trCLM (∫ U : Matrix.unitaryGroup d ℂ, _ ∂_) = O.trace
    rw [← trCLM.integral_comp_comm (integrable_unitaryGroup_piKronecker_conj t O)]
    have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
        trCLM (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)))ᴴ)) = fun _ ↦ O.trace := by
      funext U
      change (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)))ᴴ).trace = O.trace
      rw [trace_mul_cycle, piKronecker_conjTranspose, piKronecker_mul]
      have h1 : (fun _ : Fin t ↦ (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) =
          fun _ : Fin t ↦ (1 : Matrix d d ℂ) := by
        funext _
        rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self]
      rw [h1, piKronecker_one, Matrix.one_mul]
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hD_pos : 0 < (Fintype.card d + t - 1).choose t := by
    have hd : 1 ≤ Fintype.card d := Fintype.card_pos
    exact Nat.choose_pos (by omega)
  have hD_ne : (((Fintype.card d + t - 1).choose t : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hD_pos.ne'
  have hc_eq : c = O.trace / (((Fintype.card d + t - 1).choose t : ℕ) : ℂ) := by
    have htr := congrArg Matrix.trace hc
    rw [htr_twirl, trace_smul, trace_symProjector, smul_eq_mul] at htr
    exact eq_div_of_mul_eq hD_ne htr.symm
  rw [hc, hc_eq]

/-- **Schur–Weyl evaluation of the Fubini–Study `t`-moment operator:**
`fubiniStudyMomentOperator n t = ((n + t).choose t : ℂ)⁻¹ • symProjector ℂ (Fin (n + 1)) t`. -/
theorem fubiniStudyMomentOperator_eq (n t : ℕ) :
    fubiniStudyMomentOperator n t =
      (((n + t).choose t : ℕ) : ℂ)⁻¹ • symProjector ℂ (Fin (n + 1)) t := by
  let p₀ := TauCeti.ComplexProjectiveSpace.basePoint n
  let O₀ : Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ :=
    piKronecker fun _ : Fin t ↦ pureDensityMatrix p₀
  have htwirl : fubiniStudyMomentOperator n t = haarTensorTwirl t O₀ := by
    rw [fubiniStudyMomentOperator_def, momentOperator_def]
    let f : C(TauCeti.ComplexProjectiveSpace n,
        Matrix (Fin t → Fin (n + 1)) (Fin t → Fin (n + 1)) ℂ) :=
      ⟨fun p ↦ piKronecker fun _ : Fin t ↦ pureDensityMatrix p,
        continuous_piKronecker_pureDensityMatrix t⟩
    change (∫ p, f p ∂fubiniStudyMeasure n) = _
    rw [integral_fubiniStudyMeasure n f, haarTensorTwirl_def]
    congr 1
    funext U
    change piKronecker (fun _ : Fin t ↦ pureDensityMatrix (U • p₀)) = _
    simp_rw [pureDensityMatrix_smul]
    rw [piKronecker_conjTranspose, ← piKronecker_mul, ← piKronecker_mul]
  have hsupp : symProjector ℂ (Fin (n + 1)) t * O₀ = O₀ := by
    dsimp only [O₀, p₀]
    rw [TauCeti.ComplexProjectiveSpace.basePoint_def, pureDensityMatrix_mk]
    exact symProjector_mul_piKronecker_rankOne t _
  have htr : O₀.trace = 1 := by
    dsimp only [O₀]
    rw [trace_piKronecker]
    simp [trace_pureDensityMatrix]
  rw [htwirl, haarTensorTwirl_of_symProjector_support t O₀ hsupp, htr, Fintype.card_fin]
  have hcard : n + 1 + t - 1 = n + t := by omega
  rw [hcard, one_div]

end MomentOperators

/-! ### 3. Frame potentials, the Welch bound, and spectral Welch-gap inequalities -/

section WelchBound

/-- Borel measurable space on `TauCeti.ComplexProjectiveSpace n`. -/
local instance instMeasurableSpaceCP'' (n : ℕ) :
    MeasurableSpace (TauCeti.ComplexProjectiveSpace n) :=
  borel _

/-- Scoped Borel space compatibility on `TauCeti.ComplexProjectiveSpace n`. -/
local instance instBorelSpaceCP'' (n : ℕ) :
    BorelSpace (TauCeti.ComplexProjectiveSpace n) :=
  ⟨rfl⟩

/-- Second-countability of `TauCeti.ComplexProjectiveSpace n`. -/
local instance instSecondCountableCP'' (n : ℕ) :
    SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) :=
  (TauCeti.ComplexProjectiveSpace.withFubiniStudyHomeomorph n).isEmbedding.secondCountableTopology

/-- Weighted `t`-frame potential `∑ i, ∑ j, w i * w j * |⟨p i | p j⟩| ^ (2 * t)` of a finite
projective ensemble. -/
def framePotential {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) : ℝ :=
  ∑ i : ι, ∑ j : ι, w i * w j * projOverlap (p i) (p j) ^ (2 * t)

/-- Definitional expansion of `Matrix.framePotential`. -/
theorem framePotential_def {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    framePotential t w p =
      ∑ i : ι, ∑ j : ι, w i * w j * projOverlap (p i) (p j) ^ (2 * t) := rfl

/-- Uniform `t`-frame potential `(card ι)⁻² * ∑ i, ∑ j, |⟨p i | p j⟩| ^ (2 * t)`. -/
def uniformFramePotential {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (p : ι → TauCeti.ComplexProjectiveSpace n) : ℝ :=
  framePotential t (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) p

/-- Definitional expansion of `Matrix.uniformFramePotential`. -/
theorem uniformFramePotential_def {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (p : ι → TauCeti.ComplexProjectiveSpace n) :
    uniformFramePotential t p =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ i : ι, ∑ j : ι, projOverlap (p i) (p j) ^ (2 * t) := by
  rw [uniformFramePotential, framePotential_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma schattenNorm_two_weightedMomentOperator_sq {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    schattenNorm 2 (weightedMomentOperator t w p) ^ 2 = framePotential t w p := by
  have hH := isHermitian_weightedMomentOperator t w p
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hH.eq]
  have htr : (weightedMomentOperator t w p * weightedMomentOperator t w p).trace =
      ((framePotential t w p : ℝ) : ℂ) := by
    rw [weightedMomentOperator_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, piKronecker_mul]
    rw [trace_sum, framePotential_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trace_smul, trace_piKronecker]
    simp_rw [trace_pureDensityMatrix_mul]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow,
      ← pow_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [htr, RCLike.re_to_complex, Complex.ofReal_re]

/-- Hilbert–Schmidt norm square identity for the difference between `fubiniStudyMomentOperator n t`
and a normalized real-weighted ensemble (`∑ i, w i = 1`):
`‖T_{FS, t} - T_{w, t}‖₂² = framePotential t w p - ((n + t).choose t : ℝ)⁻¹`. -/
theorem schattenNorm_two_momentOperator_sub_sq {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) {w : ι → ℝ} (hw : ∑ i : ι, w i = 1)
    (p : ι → TauCeti.ComplexProjectiveSpace n) :
    schattenNorm 2 (fubiniStudyMomentOperator n t - weightedMomentOperator t w p) ^ 2 =
      framePotential t w p - (((n + t).choose t : ℕ) : ℝ)⁻¹ := by
  let A := fubiniStudyMomentOperator n t
  let B := weightedMomentOperator t w p
  let D : ℕ := (n + t).choose t
  have hD_pos : 0 < D := Nat.choose_pos (Nat.le_add_left t n)
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD_real_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hA_eq : A = (D : ℂ)⁻¹ • symProjector ℂ (Fin (n + 1)) t :=
    fubiniStudyMomentOperator_eq n t
  have hAH : A.IsHermitian := by
    rw [hA_eq, Matrix.IsHermitian, conjTranspose_smul, symProjector_conjTranspose]
    simp
  have hBH : B.IsHermitian := isHermitian_weightedMomentOperator t w p
  have hsubH : (A - B).IsHermitian := hAH.sub hBH
  have hAB : (A * B).trace = (D : ℂ)⁻¹ := by
    rw [hA_eq, Matrix.smul_mul, symProjector_mul_weightedMomentOperator, trace_smul,
      trace_weightedMomentOperator, ← Complex.ofReal_sum, hw, Complex.ofReal_one, smul_eq_mul,
      mul_one]
  have hBA : (B * A).trace = (D : ℂ)⁻¹ := by
    rw [hA_eq, Matrix.mul_smul, weightedMomentOperator_mul_symProjector, trace_smul,
      trace_weightedMomentOperator, ← Complex.ofReal_sum, hw, Complex.ofReal_one, smul_eq_mul,
      mul_one]
  have hAA : (A * A).trace = (D : ℂ)⁻¹ := by
    rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, symProjector_mul_self,
      trace_smul, trace_symProjector, Fintype.card_fin]
    have hcard : n + 1 + t - 1 = n + t := by omega
    rw [hcard, smul_eq_mul]
    change (D : ℂ)⁻¹ * (D : ℂ)⁻¹ * (D : ℂ) = (D : ℂ)⁻¹
    rw [mul_assoc, inv_mul_cancel₀ hD_ne, mul_one]
  have hBB_re : RCLike.re (B * B).trace = framePotential t w p := by
    have h1 := schattenNorm_two_weightedMomentOperator_sq t w p
    rwa [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hBH.eq] at h1
  change schattenNorm 2 (A - B) ^ 2 = framePotential t w p - (D : ℝ)⁻¹
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hsubH.eq]
  have hexp : (A - B) * (A - B) = A * A - A * B - B * A + B * B := by noncomm_ring
  have hD_inv_re : RCLike.re ((D : ℂ)⁻¹) = (D : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, RCLike.re_to_complex, Complex.ofReal_re]
  rw [hexp, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub,
    hAA, hAB, hBA, hD_inv_re, hBB_re]
  ring

/-- **Welch bound:** for any normalized real weights `w` (`∑ i, w i = 1`) and projective points
`p : ι → ComplexProjectiveSpace n`,
`((n + t).choose t : ℝ)⁻¹ ≤ framePotential t w p`. -/
theorem welchBound_le_framePotential {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) {w : ι → ℝ} (hw : ∑ i : ι, w i = 1)
    (p : ι → TauCeti.ComplexProjectiveSpace n) :
    (((n + t).choose t : ℕ) : ℝ)⁻¹ ≤ framePotential t w p := by
  have h := schattenNorm_two_momentOperator_sub_sq t hw p
  have hnn :
      0 ≤ schattenNorm 2 (fubiniStudyMomentOperator n t - weightedMomentOperator t w p) ^ 2 :=
    sq_nonneg _
  linarith

/-- Saturation of the Welch bound: for normalized real weights `∑ i, w i = 1`,
`framePotential t w p = ((n + t).choose t : ℝ)⁻¹` if and only if
`weightedMomentOperator t w p = fubiniStudyMomentOperator n t`. -/
theorem framePotential_eq_welchBound_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) {w : ι → ℝ} (hw : ∑ i : ι, w i = 1)
    (p : ι → TauCeti.ComplexProjectiveSpace n) :
    framePotential t w p = (((n + t).choose t : ℕ) : ℝ)⁻¹ ↔
      weightedMomentOperator t w p = fubiniStudyMomentOperator n t := by
  have h := schattenNorm_two_momentOperator_sub_sq t hw p
  constructor
  · intro heq
    rw [heq, sub_self] at h
    have h0 : schattenNorm 2 (fubiniStudyMomentOperator n t - weightedMomentOperator t w p) = 0 :=
      sq_eq_zero_iff.mp h
    exact (sub_eq_zero.mp ((schattenNorm_eq_zero_iff two_pos).mp h0)).symm
  · intro heq
    rw [heq, sub_self, schattenNorm_zero two_pos, zero_pow two_ne_zero] at h
    linarith

/-- Sharp spectral-to-Frobenius bound for traceless Hermitian operators supported on an orthogonal
projector `P` of trace `D = Re Tr(P)`:
`D * ‖M‖² ≤ (D - 1) * ‖M‖₂²`. -/
theorem l2_opNorm_sq_le_of_isHermitian_idem_mul_trace_zero {N : Type*} [Fintype N] [DecidableEq N]
    {P M : Matrix N N ℂ} (hPH : P.IsHermitian) (hPId : P * P = P)
    (hMH : M.IsHermitian) (hPM : P * M = M) (htr0 : M.trace = 0) :
    RCLike.re P.trace * ‖M‖ ^ 2 ≤ (RCLike.re P.trace - 1) * schattenNorm 2 M ^ 2 := by
  rcases isEmpty_or_nonempty N with hN | hN
  · have hM0 : M = 0 := Subsingleton.elim M 0
    simp [hM0]
  let ev := hMH.eigenvalues
  let b := hMH.eigenvectorBasis
  have hM_ev (i : N) : M.toEuclideanLin (b i) = (ev i : ℂ) • b i :=
    hMH.toEuclideanLin_eigenvectorBasis i
  have hP_fix (i : N) (hi : ev i ≠ 0) : P.toEuclideanLin (b i) = b i := by
    have hPM_lin : P.toEuclideanLin (M.toEuclideanLin (b i)) = M.toEuclideanLin (b i) := by
      have hmul : (P * M).toEuclideanLin = P.toEuclideanLin ∘ₗ M.toEuclideanLin := by
        simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) P M
      rw [← LinearMap.comp_apply, ← hmul, hPM]
    rw [hM_ev i, map_smul] at hPM_lin
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hi) hPM_lin
  let S : Finset N := Finset.univ.filter fun i : N ↦ ev i ≠ 0
  have hpsdP : P.PosSemidef := by
    have h1 : P = Pᴴ * P := by rw [hPH.eq, hPId]
    rw [h1]
    exact posSemidef_conjTranspose_mul_self P
  have hcard_le : (S.card : ℝ) ≤ RCLike.re P.trace := by
    have htr_P : P.trace = ∑ i : N, ⟪b i, P.toEuclideanLin (b i)⟫_ℂ := by
      let U : Matrix N N ℂ := (hMH.eigenvectorUnitary : Matrix N N ℂ)
      have hUb (i a : N) : U a i = b i a := hMH.eigenvectorUnitary_apply a i
      have hUPU : (Uᴴ * P * U).trace = P.trace := by
        rw [trace_mul_cycle]
        have hUU : U * Uᴴ = 1 := by
          dsimp only [U]
          rw [← star_eq_conjTranspose]
          exact Unitary.mul_star_self_of_mem hMH.eigenvectorUnitary.2
        rw [hUU, Matrix.one_mul]
      rw [← hUPU, trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, hUb,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, toLpLin_apply, mulVec]
      simp_rw [Finset.sum_mul, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    have hterm_nonneg (i : N) : 0 ≤ RCLike.re ⟪b i, P.toEuclideanLin (b i)⟫_ℂ := by
      have h := hpsdP.dotProduct_mulVec_nonneg (b i).ofLp
      have heq : ⟪b i, P.toEuclideanLin (b i)⟫_ℂ = star (b i).ofLp ⬝ᵥ (P *ᵥ (b i).ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, toLpLin_apply, mul_comm]
      rw [heq]
      exact (Complex.nonneg_iff.mp h).1
    have hterm_one (i : N) (hi : i ∈ S) : RCLike.re ⟪b i, P.toEuclideanLin (b i)⟫_ℂ = 1 := by
      rw [Finset.mem_filter] at hi
      rw [hP_fix i hi.2, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    rw [htr_P, map_sum]
    calc (S.card : ℝ)
        = ∑ i ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, RCLike.re ⟪b i, P.toEuclideanLin (b i)⟫_ℂ :=
          Finset.sum_congr rfl fun i hi ↦ (hterm_one i hi).symm
      _ ≤ ∑ i : N, RCLike.re ⟪b i, P.toEuclideanLin (b i)⟫_ℂ :=
          Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
  have hsum_ev : ∑ i ∈ S, ev i = 0 := by
    have htr_M : M.trace = ∑ i : N, (ev i : ℂ) := by
      have h1 := hMH.trace_cfc (fun x : ℝ ↦ x)
      rwa [cfc_id' ℝ M hMH.isSelfAdjoint] at h1
    have hre : ∑ i : N, ev i = 0 := by
      have h1 := congrArg RCLike.re htr_M
      rw [htr0, map_zero, map_sum] at h1
      simpa using h1.symm
    rw [← hre]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hnorm_sq_sum : schattenNorm 2 M ^ 2 = ∑ i ∈ S, ev i ^ 2 := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hMH.eq]
    have hsq_tr : (M * M).trace = ∑ i : N, ((ev i ^ 2 : ℝ) : ℂ) := by
      have h1 := hMH.trace_cfc (fun x : ℝ ↦ x ^ 2)
      have hcfc_sq : cfc (· ^ 2 : ℝ → ℝ) M = M * M := by
        rw [cfc_pow_id (R := ℝ) M 2 hMH.isSelfAdjoint, sq]
      rwa [hcfc_sq] at h1
    rw [hsq_tr, map_sum]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hi0 : ev i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hi0]
  have hop_le : ∃ i₀ : N, ‖M‖ ^ 2 ≤ ev i₀ ^ 2 := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : N ↦ |ev i|)
      Finset.univ_nonempty
    refine ⟨i₀, ?_⟩
    have hbound : ‖M‖ ≤ |ev i₀| := by
      rw [hMH.l2_opNorm_eq_norm_eigenvalues]
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
        rw [Real.norm_eq_abs]
        exact hi₀ i (Finset.mem_univ i)
    calc ‖M‖ ^ 2 ≤ |ev i₀| ^ 2 := pow_le_pow_left₀ (norm_nonneg M) hbound 2
      _ = ev i₀ ^ 2 := sq_abs _
  obtain ⟨i₀, hi₀⟩ := hop_le
  rcases eq_or_ne (ev i₀) 0 with h0 | hne
  · have hM0 : ‖M‖ ^ 2 = 0 := le_antisymm (by simpa [h0] using hi₀) (sq_nonneg _)
    rw [hM0, mul_zero]
    rcases eq_or_lt_of_le (schattenNorm_nonneg 2 M) with hS0 | hSpos
    · rw [← hS0]; simp
    · exfalso
      have hM_zero : ‖M‖ = 0 := sq_eq_zero_iff.mp hM0
      have hle := schattenNorm_le_card_rpow_mul_l2_opNorm two_pos M
      rw [hM_zero, mul_zero] at hle
      linarith
  · have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩
    have hcs : ((S.erase i₀).sum fun j ↦ ev j) ^ 2 ≤
        ((S.erase i₀).card : ℝ) * ∑ j ∈ S.erase i₀, ev j ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (S.erase i₀) (fun _ ↦ (1 : ℝ)) ev
    have herase_sum : (S.erase i₀).sum ev = -ev i₀ := by
      have hadd := Finset.add_sum_erase S ev hi₀_mem
      linarith
    have herase_sq : ev i₀ ^ 2 + ∑ j ∈ S.erase i₀, ev j ^ 2 = schattenNorm 2 M ^ 2 := by
      rw [hnorm_sq_sum, ← Finset.add_sum_erase S (fun j ↦ ev j ^ 2) hi₀_mem]
    have herase_card : ((S.erase i₀).card : ℝ) = (S.card : ℝ) - 1 := by
      have hc : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i₀, hi₀_mem⟩
      rw [Finset.card_erase_of_mem hi₀_mem, Nat.cast_sub hc, Nat.cast_one]
    rw [herase_sum, neg_sq, herase_card] at hcs
    have hS_bound : (S.card : ℝ) * ev i₀ ^ 2 ≤ ((S.card : ℝ) - 1) * schattenNorm 2 M ^ 2 := by
      calc (S.card : ℝ) * ev i₀ ^ 2
          = ev i₀ ^ 2 + ((S.card : ℝ) - 1) * ev i₀ ^ 2 := by ring
        _ ≤ ((S.card : ℝ) - 1) * (∑ j ∈ S.erase i₀, ev j ^ 2) +
              ((S.card : ℝ) - 1) * ev i₀ ^ 2 := by gcongr
        _ = ((S.card : ℝ) - 1) * (ev i₀ ^ 2 + ∑ j ∈ S.erase i₀, ev j ^ 2) := by ring
        _ = ((S.card : ℝ) - 1) * schattenNorm 2 M ^ 2 := by rw [herase_sq]
    have hdiff_le : ev i₀ ^ 2 ≤ schattenNorm 2 M ^ 2 := by
      have hpos_rest : 0 ≤ ∑ j ∈ S.erase i₀, ev j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    calc RCLike.re P.trace * ‖M‖ ^ 2
        ≤ RCLike.re P.trace * ev i₀ ^ 2 := by
          have hP_nonneg : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_left hi₀ (hP_nonneg.trans hcard_le)
      _ = (S.card : ℝ) * ev i₀ ^ 2 + (RCLike.re P.trace - (S.card : ℝ)) * ev i₀ ^ 2 := by ring
      _ ≤ ((S.card : ℝ) - 1) * schattenNorm 2 M ^ 2 +
            (RCLike.re P.trace - (S.card : ℝ)) * schattenNorm 2 M ^ 2 := by
          refine add_le_add hS_bound ?_
          exact mul_le_mul_of_nonneg_left hdiff_le (sub_nonneg.mpr hcard_le)
      _ = (RCLike.re P.trace - 1) * schattenNorm 2 M ^ 2 := by ring

/-- Specialization of `l2_opNorm_sq_le_of_isHermitian_idem_mul_trace_zero` to `symProjector`:
if `M` is Hermitian, traceless, and supported on `symProjector ℂ I t`, then
`D * ‖M‖² ≤ (D - 1) * ‖M‖₂²` where `D = ((card I + t - 1).choose t : ℝ)`. -/
theorem l2_opNorm_sq_le_of_symProjector_mul_trace_zero {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) {M : Matrix (Fin t → I) (Fin t → I) ℂ}
    (hMH : M.IsHermitian) (hPM : symProjector ℂ I t * M = M) (htr0 : M.trace = 0) :
    (((Fintype.card I + t - 1).choose t : ℕ) : ℝ) * ‖M‖ ^ 2 ≤
      ((((Fintype.card I + t - 1).choose t : ℕ) : ℝ) - 1) * schattenNorm 2 M ^ 2 := by
  have h := l2_opNorm_sq_le_of_isHermitian_idem_mul_trace_zero
    (isHermitian_symProjector t) (symProjector_mul_self t) hMH hPM htr0
  rwa [trace_symProjector, ← Complex.ofReal_natCast, RCLike.re_to_complex, Complex.ofReal_re] at h

/-- Squared Welch-gap quantity `((D - 1) / D) * (framePotential t w p - D⁻¹)` with
`D = (n + t).choose t`. -/
def welchSqGap {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) : ℝ :=
  let D : ℝ := (((n + t).choose t : ℕ) : ℝ)
  (D - 1) / D * (framePotential t w p - D⁻¹)

/-- Definitional expansion of `Matrix.welchSqGap`. -/
theorem welchSqGap_def {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (w : ι → ℝ) (p : ι → TauCeti.ComplexProjectiveSpace n) :
    welchSqGap t w p =
      ((((n + t).choose t : ℕ) : ℝ) - 1) / (((n + t).choose t : ℕ) : ℝ) *
        (framePotential t w p - (((n + t).choose t : ℕ) : ℝ)⁻¹) := rfl

/-- Spectral operator-norm Welch-gap bound (`p = ∞`): for normalized real weights `∑ i, w i = 1`,
`‖fubiniStudyMomentOperator n t - weightedMomentOperator t w p‖ ≤ √(welchSqGap t w p)`. -/
theorem l2_opNorm_momentOperator_sub_le_welchSqGap {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) {w : ι → ℝ} (hw : ∑ i : ι, w i = 1)
    (p : ι → TauCeti.ComplexProjectiveSpace n) :
    ‖fubiniStudyMomentOperator n t - weightedMomentOperator t w p‖ ≤
      Real.sqrt (welchSqGap t w p) := by
  let M := fubiniStudyMomentOperator n t - weightedMomentOperator t w p
  let D : ℝ := (((n + t).choose t : ℕ) : ℝ)
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left t n)
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left t n)
  have hMH : M.IsHermitian := by
    dsimp only [M, fubiniStudyMomentOperator]
    have : IsProbabilityMeasure (fubiniStudyMeasure n) :=
      isProbabilityMeasure_fubiniStudyMeasure n
    exact (isHermitian_momentOperator t (fubiniStudyMeasure n)).sub
      (isHermitian_weightedMomentOperator t w p)
  have hPM : symProjector ℂ (Fin (n + 1)) t * M = M := by
    dsimp only [M, fubiniStudyMomentOperator]
    have : IsProbabilityMeasure (fubiniStudyMeasure n) :=
      isProbabilityMeasure_fubiniStudyMeasure n
    rw [mul_sub, symProjector_mul_momentOperator, symProjector_mul_weightedMomentOperator]
  have htr0 : M.trace = 0 := by
    dsimp only [M, fubiniStudyMomentOperator]
    have : IsProbabilityMeasure (fubiniStudyMeasure n) :=
      isProbabilityMeasure_fubiniStudyMeasure n
    rw [trace_sub, trace_momentOperator, trace_weightedMomentOperator, ← Complex.ofReal_sum, hw,
      Complex.ofReal_one, sub_self]
  have hsq := l2_opNorm_sq_le_of_symProjector_mul_trace_zero t hMH hPM htr0
  rw [Fintype.card_fin] at hsq
  have hcard : n + 1 + t - 1 = n + t := by omega
  rw [hcard, schattenNorm_two_momentOperator_sub_sq t hw p] at hsq
  have hsq_div : ‖M‖ ^ 2 ≤ welchSqGap t w p := by
    rw [welchSqGap_def]
    change ‖M‖ ^ 2 ≤ (D - 1) / D * (framePotential t w p - D⁻¹)
    rw [div_mul_eq_mul_div, le_div_iff₀ hD_pos, mul_comm (‖M‖ ^ 2)]
    exact hsq
  exact Real.le_sqrt_of_sq_le hsq_div

/-- Schatten `p`-norm Welch-gap bound (`1 ≤ p < ∞`): for normalized real weights `∑ i, w i = 1`,
`‖T_{FS, t} - T_{w, t}‖_p ≤ D^(1 / p) * √(welchSqGap t w p)` where `D = (n + t).choose t`. -/
theorem schattenNorm_momentOperator_sub_le_welchBound {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℕ) {p : ℝ} (hp : 1 ≤ p) {w : ι → ℝ} (hw : ∑ i : ι, w i = 1)
    (pts : ι → TauCeti.ComplexProjectiveSpace n) :
    schattenNorm p (fubiniStudyMomentOperator n t - weightedMomentOperator t w pts) ≤
      (((n + t).choose t : ℕ) : ℝ) ^ (1 / p) * Real.sqrt (welchSqGap t w pts) := by
  let M := fubiniStudyMomentOperator n t - weightedMomentOperator t w pts
  have hPM : symProjector ℂ (Fin (n + 1)) t * M = M := by
    dsimp only [M, fubiniStudyMomentOperator]
    have : IsProbabilityMeasure (fubiniStudyMeasure n) :=
      isProbabilityMeasure_fubiniStudyMeasure n
    rw [mul_sub, symProjector_mul_momentOperator, symProjector_mul_weightedMomentOperator]
  have hle := schattenNorm_le_choose_rpow_mul_l2_opNorm_of_symProjector t hp hPM
  rw [Fintype.card_fin] at hle
  have hcard : n + 1 + t - 1 = n + t := by omega
  rw [hcard] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    (l2_opNorm_momentOperator_sub_le_welchSqGap t hw pts)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end WelchBound

/-! ### 4. Bipartite matrix reshuffling involution -/

section Reshuffle

/-- Bipartite matrix reshuffling map `M^R_{(i₁, i₂), (j₁, j₂)} = M_{(i₁, j₁), (i₂, j₂)}`
interchanging the second row index with the first column index. -/
def reshuffle {m n : Type*} (M : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × m) (n × n) ℂ :=
  of fun ii jj ↦ M (ii.1, jj.1) (ii.2, jj.2)

/-- Definitional expansion of `Matrix.reshuffle`. -/
theorem reshuffle_def {m n : Type*} (M : Matrix (m × n) (m × n) ℂ) :
    reshuffle M = of fun ii jj ↦ M (ii.1, jj.1) (ii.2, jj.2) := rfl

@[simp, grind =]
theorem reshuffle_apply {m n : Type*} (M : Matrix (m × n) (m × n) ℂ)
    (ii : m × m) (jj : n × n) :
    reshuffle M ii jj = M (ii.1, jj.1) (ii.2, jj.2) := rfl

@[simp]
theorem reshuffle_zero {m n : Type*} :
    reshuffle (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext; simp

@[simp]
theorem reshuffle_add {m n : Type*} (M₁ M₂ : Matrix (m × n) (m × n) ℂ) :
    reshuffle (M₁ + M₂) = reshuffle M₁ + reshuffle M₂ := by
  ext; simp

@[simp]
theorem reshuffle_sub {m n : Type*} (M₁ M₂ : Matrix (m × n) (m × n) ℂ) :
    reshuffle (M₁ - M₂) = reshuffle M₁ - reshuffle M₂ := by
  ext; simp

@[simp]
theorem reshuffle_smul {m n : Type*} (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    reshuffle (c • M) = c • reshuffle M := by
  ext; simp

/-- Involution property of reshuffling on square-factor bipartite matrices:
`reshuffle (reshuffle M) = M`. -/
@[simp]
theorem reshuffle_reshuffle {m : Type*} (M : Matrix (m × m) (m × m) ℂ) :
    reshuffle (reshuffle M) = M := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- Reshuffling turns a Kronecker product `A ⊗ₖ B` into the outer product of vectorized matrices:
`reshuffle (A ⊗ₖ B) (i₁, i₂) (j₁, j₂) = A i₁ i₂ * B j₁ j₂`. -/
theorem reshuffle_kronecker {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    reshuffle (A ⊗ₖ B) = of fun ii jj ↦ A ii.1 ii.2 * B jj.1 jj.2 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- Reshuffling `U ⊗ₖ U^*` (entrywise complex conjugate `U.map star`) produces the rank-one outer
product `(i, j) ↦ U i * star (U j)` on `m × m`. -/
theorem reshuffle_kronecker_map_star {m : Type*} (U : Matrix m m ℂ) :
    reshuffle (U ⊗ₖ U.map star) =
      of fun p q : m × m ↦ U p.1 p.2 * star (U q.1 q.2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- Reshuffling preserves the Hilbert–Schmidt (`p = 2`) Schatten norm on square-factor bipartite
matrices. -/
theorem schattenNorm_two_reshuffle {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix (m × m) (m × m) ℂ) :
    schattenNorm 2 (reshuffle M) = schattenNorm 2 M := by
  have hsq : schattenNorm 2 (reshuffle M) ^ 2 = schattenNorm 2 M ^ 2 := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
    have htr : ((reshuffle M)ᴴ * reshuffle M).trace = (Mᴴ * M).trace := by
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, reshuffle_apply,
        ← Fintype.sum_prod_type']
      let sw : (m × m) × (m × m) ≃ (m × m) × (m × m) :=
        { toFun := fun x ↦ ((x.2.2, x.1.2), (x.2.1, x.1.1))
          invFun := fun x ↦ ((x.2.2, x.1.2), (x.2.1, x.1.1))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv sw _ _ fun _ ↦ rfl
    rw [htr]
  exact (sq_eq_sq₀ (schattenNorm_nonneg 2 _) (schattenNorm_nonneg 2 _)).mp hsq

end Reshuffle

end Matrix
