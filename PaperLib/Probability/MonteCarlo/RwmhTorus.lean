module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.GibbsWeighted
public import PaperLib.Analysis.Matrix.LoewnerElliptic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Position-Dependent Random Walk Metropolis–Hastings on the Unit Flat Torus

This module develops the core constructions and elementary properties of position-dependent
Random Walk Metropolis–Hastings (RWMH) on the $d$-dimensional unit flat torus
$\mathbb{T}^d = (\mathbb{R} / \mathbb{Z})^d$.

Given a potential $V : \mathbb{T}^d \to \mathbb{R}$, a matrix-valued diffusion field
$\mathcal{D} : \mathbb{T}^d \to \mathbb{R}^{d \times d}$, and a time step $\Delta t > 0$:
- `ProbabilityTheory.rwmhProposalDisp` defines the Gaussian proposal displacement
  $\sqrt{2 \Delta t}\, \mathcal{D}^{1/2}(q) G$, using the continuous functional calculus square
  root `CFC.sqrt`.
- `ProbabilityTheory.rwmhProposal` defines the proposed torus state
  $\widetilde{q} = q + \pi(\sqrt{2 \Delta t}\, \mathcal{D}^{1/2}(q) G)$.
- `ProbabilityTheory.rwmhReverseGaussian` defines the reverse Gaussian vector
  $\widetilde{G} = \mathcal{D}^{-1/2}(\widetilde{q})\, \mathcal{D}^{1/2}(q) G$.
- `ProbabilityTheory.rwmhAcceptRatio` defines the Metropolis–Hastings acceptance ratio
  $R_{\Delta t}(q, G)$ for the Gibbs density proportional to $e^{-V(q)}$ with state-dependent
  proposal covariance $2 \Delta t\, \mathcal{D}(q)$.
- `ProbabilityTheory.rwmhStepDisp`, `ProbabilityTheory.rwmhTorusStep`,
  `ProbabilityTheory.rwmhChain`, and `ProbabilityTheory.rwmhInterpPath` define the one-step
  accepted displacement, one-step transition map, discrete-time Markov chain, and linearly
  interpolated continuous-time trajectory in $C(\mathbb{R}_{\ge 0}, \mathbb{T}^d)$.
- `ProbabilityTheory.rwmhStepNoiseMeasure`, `ProbabilityTheory.rwmhOneStepExpectation`, and
  `ProbabilityTheory.rwmhDiscreteGenerator` define the driving noise distribution
  $\mathcal{N}(0, I_d) \otimes \mathrm{Unif}([0, 1])$, the one-step transition expectation, and
  the discrete generator $(\mathbb{E}^q[\varphi(q_{\Delta t}^1)] - \varphi(q)) / \Delta t$.

All proofs in this module rely solely on standard Lean axioms.
-/

open scoped MatrixOrder NNReal
open Matrix MeasureTheory

namespace ProbabilityTheory

noncomputable section

public section

/-! ### Auxiliary Lemmas -/

private theorem torusProj_zero (d : ℕ) :
    UnitAddTorus.torusProj d 0 = 0 := by
  ext i
  rw [UnitAddTorus.torusProj_apply]
  simp

private theorem cfc_sqrt_one_matrix (d : ℕ) :
    CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 :=
  CFC.sqrt_one

/-! ### Proposal Displacement, Torus Proposal, and Reverse Gaussian -/

/-- Gaussian proposal displacement $\sqrt{2 \Delta t}\, \mathcal{D}^{1/2}(q) G$ in
$\mathbb{R}^d$ for position-dependent RWMH on $\mathbb{T}^d$. -/
def rwmhProposalDisp {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (2 * dt) • WithLp.toLp 2 (CFC.sqrt (D q) *ᵥ G.ofLp)

/-- Unfolding identity for `rwmhProposalDisp`. -/
theorem rwmhProposalDisp_def {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhProposalDisp D dt q G =
      Real.sqrt (2 * dt) • WithLp.toLp 2 (CFC.sqrt (D q) *ᵥ G.ofLp) := by
  rfl

/-- At zero step size, the proposal displacement vanishes. -/
@[simp]
theorem rwmhProposalDisp_zero_dt {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhProposalDisp D 0 q G = 0 := by
  rw [rwmhProposalDisp_def]
  simp

/-- At zero Gaussian noise, the proposal displacement vanishes. -/
@[simp]
theorem rwmhProposalDisp_zero_G {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) :
    rwmhProposalDisp D dt q 0 = 0 := by
  rw [rwmhProposalDisp_def]
  simp

/-- Proposed state $\widetilde{q} = q + \pi(\sqrt{2 \Delta t}\, \mathcal{D}^{1/2}(q) G)$ on the
unit flat torus $\mathbb{T}^d$. -/
def rwmhProposal {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus (Fin d) :=
  q + UnitAddTorus.torusProj d (rwmhProposalDisp D dt q G)

/-- Unfolding identity for `rwmhProposal`. -/
theorem rwmhProposal_def {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhProposal D dt q G = q + UnitAddTorus.torusProj d (rwmhProposalDisp D dt q G) := by
  rfl

/-- At zero step size, the proposal coincides with the current state. -/
@[simp]
theorem rwmhProposal_zero_dt {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhProposal D 0 q G = q := by
  rw [rwmhProposal_def, rwmhProposalDisp_zero_dt, torusProj_zero, add_zero]

/-- At zero Gaussian noise, the proposal coincides with the current state. -/
@[simp]
theorem rwmhProposal_zero_G {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) :
    rwmhProposal D dt q 0 = q := by
  rw [rwmhProposal_def, rwmhProposalDisp_zero_G, torusProj_zero, add_zero]

/-- Reverse Gaussian vector $\widetilde{G} = \mathcal{D}^{-1/2}(\widetilde{q})\,
\mathcal{D}^{1/2}(q) G$ appearing in the Metropolis–Hastings proposal ratio. -/
def rwmhReverseGaussian {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((CFC.sqrt (D (rwmhProposal D dt q G)))⁻¹ *ᵥ (CFC.sqrt (D q) *ᵥ G.ofLp))

/-- Unfolding identity for `rwmhReverseGaussian`. -/
theorem rwmhReverseGaussian_def {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhReverseGaussian D dt q G =
      WithLp.toLp 2 ((CFC.sqrt (D (rwmhProposal D dt q G)))⁻¹ *ᵥ (CFC.sqrt (D q) *ᵥ G.ofLp)) := by
  rfl

/-- At zero Gaussian noise, the reverse Gaussian vector vanishes. -/
@[simp]
theorem rwmhReverseGaussian_zero_G {d : ℕ}
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) :
    rwmhReverseGaussian D dt q 0 = 0 := by
  rw [rwmhReverseGaussian_def]
  simp

/-- For constant identity diffusion $\mathcal{D} \equiv I_d$, the reverse Gaussian vector equals
$G$. -/
@[simp]
theorem rwmhReverseGaussian_const_one {d : ℕ}
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhReverseGaussian (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) dt q G = G := by
  rw [rwmhReverseGaussian_def, cfc_sqrt_one_matrix, inv_one,
    Matrix.one_mulVec, Matrix.one_mulVec]

/-! ### Metropolis–Hastings Acceptance Ratio -/

/-- Position-dependent Metropolis–Hastings acceptance ratio $R_{\Delta t}(q, G)$ for the Gibbs
density $\propto e^{-V(q)}$ and proposal covariance $2 \Delta t\, \mathcal{D}(q)$. -/
def rwmhAcceptRatio {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1
    (Real.sqrt ((D q).det / (D (rwmhProposal D dt q G)).det) *
      Real.exp (-(V (rwmhProposal D dt q G) - V q) -
        (‖rwmhReverseGaussian D dt q G‖ ^ 2 - ‖G‖ ^ 2) / 2))

/-- Unfolding identity for `rwmhAcceptRatio`. -/
theorem rwmhAcceptRatio_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhAcceptRatio V D dt q G =
      min 1
        (Real.sqrt ((D q).det / (D (rwmhProposal D dt q G)).det) *
          Real.exp (-(V (rwmhProposal D dt q G) - V q) -
            (‖rwmhReverseGaussian D dt q G‖ ^ 2 - ‖G‖ ^ 2) / 2)) := by
  rfl

/-- The RWMH acceptance ratio is always nonnegative. -/
theorem rwmhAcceptRatio_nonneg {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rwmhAcceptRatio V D dt q G := by
  rw [rwmhAcceptRatio_def]
  exact le_min zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))

/-- The RWMH acceptance ratio is always at most $1$. -/
theorem rwmhAcceptRatio_le_one {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhAcceptRatio V D dt q G ≤ 1 := by
  rw [rwmhAcceptRatio_def]
  exact min_le_left _ _

/-- For constant identity diffusion $\mathcal{D} \equiv I_d$, the acceptance ratio reduces to the
symmetric Metropolis ratio $\min(1, e^{-(V(\widetilde{q}) - V(q))})$. -/
theorem rwmhAcceptRatio_const_one_diffusion {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhAcceptRatio V (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) dt q G =
      min 1 (Real.exp
        (-(V (rwmhProposal (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) dt q G) - V q))) := by
  rw [rwmhAcceptRatio_def, rwmhReverseGaussian_const_one]
  simp

/-- For zero potential $V \equiv 0$ and identity diffusion $\mathcal{D} \equiv I_d$, every
proposal is accepted with ratio $1$. -/
@[simp]
theorem rwmhAcceptRatio_const_zero_potential_const_one_diffusion {d : ℕ}
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhAcceptRatio (fun _ ↦ (0 : ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) dt q G = 1 := by
  rw [rwmhAcceptRatio_const_one_diffusion]
  simp

/-- If the diffusion matrices at the current state $q$ and the proposed state $\widetilde{q}$
are both positive definite, then the acceptance ratio is strictly positive. -/
theorem rwmhAcceptRatio_pos_of_posDef {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d))
    (hq : (D q).PosDef) (hq' : (D (rwmhProposal D dt q G)).PosDef) :
    0 < rwmhAcceptRatio V D dt q G := by
  rw [rwmhAcceptRatio_def]
  have hdet : 0 < (D q).det / (D (rwmhProposal D dt q G)).det :=
    div_pos hq.det_pos hq'.det_pos
  exact lt_min zero_lt_one (mul_pos (Real.sqrt_pos.mpr hdet) (Real.exp_pos _))

/-- Under a uniform positive lower Loewner bound $\mathcal{D}(q) \in \mathcal{E}_d(a, b)$ with
$a > 0$, the acceptance ratio is strictly positive everywhere. -/
theorem rwmhAcceptRatio_pos_of_elliptic {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    {D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (ha : 0 < a)
    (hD : ∀ p, D p ∈ Matrix.EllipticMatrixSet (Fin d) a b)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    0 < rwmhAcceptRatio V D dt q G :=
  rwmhAcceptRatio_pos_of_posDef V D dt q G
    (Matrix.EllipticMatrixSet.posDef_of_pos ha (hD q))
    (Matrix.EllipticMatrixSet.posDef_of_pos ha (hD (rwmhProposal D dt q G)))

/-- For a continuous potential $V$ and identity diffusion $\mathcal{D} \equiv I_d$, the
acceptance ratio equals $\min(1, \rho_V(\widetilde{q}) / \rho_V(q))$ in terms of the normalized
Gibbs density `UnitAddTorus.gibbsDensity`. -/
theorem rwmhAcceptRatio_const_one_diffusion_eq_gibbsDensity_div {d : ℕ}
    {V : UnitAddTorus (Fin d) → ℝ} (hV : Continuous V)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhAcceptRatio V (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) dt q G =
      min 1
        (UnitAddTorus.gibbsDensity V
            (rwmhProposal (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) dt q G) /
          UnitAddTorus.gibbsDensity V q) := by
  rw [rwmhAcceptRatio_const_one_diffusion, UnitAddTorus.gibbsDensity_apply,
    UnitAddTorus.gibbsDensity_apply]
  have hZ : (UnitAddTorus.gibbsPartitionFunc V)⁻¹ ≠ 0 :=
    inv_ne_zero (UnitAddTorus.gibbsPartitionFunc_pos hV).ne'
  rw [mul_div_mul_left _ _ hZ, ← Real.exp_sub]
  congr 2
  ring

/-! ### One-Step Transition, Discrete Chain, and Continuous-Time Interpolation -/

/-- One-step RWMH displacement in $\mathbb{R}^d$, equal to the proposal displacement upon
acceptance ($U \le R_{\Delta t}(q, G)$) and $0$ upon rejection. -/
def rwmhStepDisp {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) (U : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if U ≤ rwmhAcceptRatio V D dt q G then rwmhProposalDisp D dt q G else 0

/-- Unfolding identity for `rwmhStepDisp`. -/
theorem rwmhStepDisp_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) (U : ℝ) :
    rwmhStepDisp V D dt q G U =
      if U ≤ rwmhAcceptRatio V D dt q G then rwmhProposalDisp D dt q G else 0 := by
  rfl

/-- One-step RWMH transition map on the unit flat torus $\mathbb{T}^d$. -/
def rwmhTorusStep {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) (U : ℝ) :
    UnitAddTorus (Fin d) :=
  q + UnitAddTorus.torusProj d (rwmhStepDisp V D dt q G U)

/-- Unfolding identity for `rwmhTorusStep`. -/
theorem rwmhTorusStep_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) (U : ℝ) :
    rwmhTorusStep V D dt q G U = q + UnitAddTorus.torusProj d (rwmhStepDisp V D dt q G U) := by
  rfl

/-- Branching characterization of `rwmhTorusStep`: it returns the proposal upon acceptance and
the current state upon rejection. -/
theorem rwmhTorusStep_eq_ite {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) (U : ℝ) :
    rwmhTorusStep V D dt q G U =
      if U ≤ rwmhAcceptRatio V D dt q G then rwmhProposal D dt q G else q := by
  rw [rwmhTorusStep_def, rwmhStepDisp_def]
  split_ifs with h
  · rw [rwmhProposal_def]
  · rw [torusProj_zero, add_zero]

/-- Discrete-time RWMH Markov chain $(q_{\Delta t}^i)_{i \ge 0}$ on $\mathbb{T}^d$ driven by
Gaussian proposals `Gseq` and uniform thresholds `Useq`. -/
def rwmhChain {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) :
    ℕ → UnitAddTorus (Fin d) :=
  Nat.rec q₀ (fun i q ↦ rwmhTorusStep V D dt q (Gseq i) (Useq i))

/-- Unfolding identity for `rwmhChain`. -/
theorem rwmhChain_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) (i : ℕ) :
    rwmhChain V D dt q₀ Gseq Useq i =
      Nat.rec q₀ (fun k q ↦ rwmhTorusStep V D dt q (Gseq k) (Useq k)) i := by
  rfl

/-- Initial state of the discrete-time RWMH chain. -/
@[simp]
theorem rwmhChain_zero {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) :
    rwmhChain V D dt q₀ Gseq Useq 0 = q₀ := by
  rfl

/-- Inductive transition relation for the discrete-time RWMH chain. -/
@[simp]
theorem rwmhChain_succ {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) (i : ℕ) :
    rwmhChain V D dt q₀ Gseq Useq (i + 1) =
      rwmhTorusStep V D dt (rwmhChain V D dt q₀ Gseq Useq i) (Gseq i) (Useq i) := by
  rfl

/-- Linearly interpolated continuous-time trajectory $Q^{\Delta t}_t$ on $\mathbb{T}^d$,
interpolating along the lifted Euclidean displacement on each grid interval
$[k \Delta t, (k + 1) \Delta t]$. -/
def rwmhInterpPath {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ)
    (t : ℝ≥0) : UnitAddTorus (Fin d) :=
  let k := ⌊(t : ℝ) / dt⌋₊
  let θ := (t : ℝ) / dt - (k : ℝ)
  rwmhChain V D dt q₀ Gseq Useq k +
    UnitAddTorus.torusProj d
      (θ • rwmhStepDisp V D dt (rwmhChain V D dt q₀ Gseq Useq k) (Gseq k) (Useq k))

/-- Unfolding identity for `rwmhInterpPath`. -/
theorem rwmhInterpPath_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ)
    (t : ℝ≥0) :
    rwmhInterpPath V D dt q₀ Gseq Useq t =
      let k := ⌊(t : ℝ) / dt⌋₊
      let θ := (t : ℝ) / dt - (k : ℝ)
      rwmhChain V D dt q₀ Gseq Useq k +
        UnitAddTorus.torusProj d
          (θ • rwmhStepDisp V D dt (rwmhChain V D dt q₀ Gseq Useq k) (Gseq k) (Useq k)) := by
  rfl

/-- At grid times $t = k \Delta t$ with $\Delta t > 0$, the interpolated path coincides with the
$k$-th step of the discrete chain. -/
theorem rwmhInterpPath_nat_mul {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) (k : ℕ) :
    rwmhInterpPath V D dt q₀ Gseq Useq
        (NNReal.mk ((k : ℝ) * dt) (mul_nonneg (Nat.cast_nonneg k) hdt.le)) =
      rwmhChain V D dt q₀ Gseq Useq k := by
  rw [rwmhInterpPath_def]
  have hdiv : ((k : ℝ) * dt) / dt = (k : ℝ) := mul_div_cancel_right₀ (k : ℝ) hdt.ne'
  simp only [NNReal.coe_mk, hdiv, Nat.floor_natCast, sub_self, zero_smul, torusProj_zero, add_zero]

/-- Any nonnegative time $t$ whose real coercion equals $k \Delta t$ ($\Delta t > 0$) evaluates
the interpolated path to the $k$-th step of the discrete chain. -/
theorem rwmhInterpPath_eq_chain_of_coe_eq {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ)
    {k : ℕ} {t : ℝ≥0} (ht : (t : ℝ) = (k : ℝ) * dt) :
    rwmhInterpPath V D dt q₀ Gseq Useq t = rwmhChain V D dt q₀ Gseq Useq k := by
  have hmk : t = NNReal.mk ((k : ℝ) * dt) (mul_nonneg (Nat.cast_nonneg k) hdt.le) := by
    ext
    exact ht
  rw [hmk]
  exact rwmhInterpPath_nat_mul V D hdt q₀ Gseq Useq k

/-- At $t = 0$ with $\Delta t > 0$, the interpolated path starts at $q_0$. -/
theorem rwmhInterpPath_zero {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) :
    rwmhInterpPath V D dt q₀ Gseq Useq 0 = q₀ := by
  have h := rwmhInterpPath_nat_mul V D hdt q₀ Gseq Useq 0
  have h0 : NNReal.mk (((0 : ℕ) : ℝ) * dt) (mul_nonneg (Nat.cast_nonneg 0) hdt.le) = 0 := by
    ext
    simp
  rw [h0, rwmhChain_zero] at h
  exact h

private def rwmhSegment {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ)
    (k : ℕ) (t : ℝ≥0) : UnitAddTorus (Fin d) :=
  rwmhChain V D dt q₀ Gseq Useq k +
    UnitAddTorus.torusProj d
      (((t : ℝ) / dt - (k : ℝ)) •
        rwmhStepDisp V D dt (rwmhChain V D dt q₀ Gseq Useq k) (Gseq k) (Useq k))

private theorem continuous_rwmhSegment {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) (k : ℕ) :
    Continuous (rwmhSegment V D dt q₀ Gseq Useq k) := by
  unfold rwmhSegment
  have hθ : Continuous (fun t : ℝ≥0 ↦ (t : ℝ) / dt - (k : ℝ)) :=
    (NNReal.continuous_coe.div_const dt).sub continuous_const
  exact continuous_const.add
    ((UnitAddTorus.continuous_torusProj d).comp (hθ.smul continuous_const))

private theorem rwmhInterpPath_eq_segment_of_mem_Icc {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) (k : ℕ) {t : ℝ≥0}
    (hlo : (k : ℝ) * dt ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * dt) :
    rwmhInterpPath V D dt q₀ Gseq Useq t = rwmhSegment V D dt q₀ Gseq Useq k t := by
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have h1 : (k : ℝ) ≤ (t : ℝ) / dt := (le_div_iff₀ hdt).mpr hlo
    have h2 : (t : ℝ) / dt < (k : ℝ) + 1 := by
      have h2' : (t : ℝ) / dt < ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀ hdt).mpr hlt
      simpa [Nat.cast_add, Nat.cast_one] using h2'
    have hfl : ⌊(t : ℝ) / dt⌋₊ = k := (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩
    rw [rwmhInterpPath_def]
    simp only [hfl]
    rfl
  · have ht : t = NNReal.mk (((k + 1 : ℕ) : ℝ) * dt)
        (mul_nonneg (Nat.cast_nonneg (k + 1)) hdt.le) := by
      ext
      exact heq
    rw [ht, rwmhInterpPath_nat_mul V D hdt q₀ Gseq Useq (k + 1), rwmhChain_succ,
      rwmhTorusStep_def]
    unfold rwmhSegment
    have hdiv : (((k + 1 : ℕ) : ℝ) * dt) / dt = (k : ℝ) + 1 := by
      rw [mul_div_cancel_right₀ _ hdt.ne']
      push_cast
      rfl
    simp only [NNReal.coe_mk, hdiv, add_sub_cancel_left, one_smul]

/-- For every $\Delta t > 0$, the linearly interpolated RWMH trajectory
$Q^{\Delta t} : \mathbb{R}_{\ge 0} \to \mathbb{T}^d$ is continuous. -/
theorem continuous_rwmhInterpPath {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) :
    Continuous (rwmhInterpPath V D dt q₀ Gseq Useq) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hk_le : ((⌊(t : ℝ) / dt⌋₊ : ℕ) : ℝ) * dt ≤ (t : ℝ) :=
    (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg t.coe_nonneg hdt.le))
  have hk_lt : (t : ℝ) < ((⌊(t : ℝ) / dt⌋₊ + 1 : ℕ) : ℝ) * dt := by
    have h := Nat.lt_floor_add_one ((t : ℝ) / dt)
    have h' : (t : ℝ) / dt < ((⌊(t : ℝ) / dt⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    exact (div_lt_iff₀ hdt).mp h'
  generalize ⌊(t : ℝ) / dt⌋₊ = k at hk_le hk_lt
  have hright : ContinuousWithinAt (rwmhInterpPath V D dt q₀ Gseq Useq) (Set.Ici t) t := by
    have hseg : ContinuousWithinAt (rwmhSegment V D dt q₀ Gseq Useq k) (Set.Ici t) t :=
      (continuous_rwmhSegment V D dt q₀ Gseq Useq k).continuousWithinAt
    have hmem : Set.Iio (NNReal.mk (((k + 1 : ℕ) : ℝ) * dt)
        (mul_nonneg (Nat.cast_nonneg (k + 1)) hdt.le)) ∈ nhds t :=
      Iio_mem_nhds (by exact_mod_cast hk_lt)
    have hev : rwmhInterpPath V D dt q₀ Gseq Useq =ᶠ[nhdsWithin t (Set.Ici t)]
        rwmhSegment V D dt q₀ Gseq Useq k := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_lt hs_ge
      have hge : (k : ℝ) * dt ≤ (s : ℝ) := hk_le.trans (by exact_mod_cast hs_ge)
      have hle : (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * dt := le_of_lt (by exact_mod_cast hs_lt)
      exact rwmhInterpPath_eq_segment_of_mem_Icc V D hdt q₀ Gseq Useq k hge hle
    exact hseg.congr_of_eventuallyEq hev
      (rwmhInterpPath_eq_segment_of_mem_Icc V D hdt q₀ Gseq Useq k hk_le hk_lt.le)
  have hleft : ContinuousWithinAt (rwmhInterpPath V D dt q₀ Gseq Useq) (Set.Iic t) t := by
    rcases lt_or_eq_of_le hk_le with hgt | heq
    · have hseg : ContinuousWithinAt (rwmhSegment V D dt q₀ Gseq Useq k) (Set.Iic t) t :=
        (continuous_rwmhSegment V D dt q₀ Gseq Useq k).continuousWithinAt
      have hmem : Set.Ioi (NNReal.mk ((k : ℝ) * dt)
          (mul_nonneg (Nat.cast_nonneg k) hdt.le)) ∈ nhds t :=
        Ioi_mem_nhds (by exact_mod_cast hgt)
      have hev : rwmhInterpPath V D dt q₀ Gseq Useq =ᶠ[nhdsWithin t (Set.Iic t)]
          rwmhSegment V D dt q₀ Gseq Useq k := by
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_gt hs_le
        have hge : (k : ℝ) * dt ≤ (s : ℝ) := le_of_lt (by exact_mod_cast hs_gt)
        have hle : (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * dt :=
          (by exact_mod_cast hs_le : (s : ℝ) ≤ (t : ℝ)).trans hk_lt.le
        exact rwmhInterpPath_eq_segment_of_mem_Icc V D hdt q₀ Gseq Useq k hge hle
      exact hseg.congr_of_eventuallyEq hev
        (rwmhInterpPath_eq_segment_of_mem_Icc V D hdt q₀ Gseq Useq k hk_le hk_lt.le)
    · cases k with
      | zero =>
        have ht0 : t = 0 := by
          ext
          simpa using heq.symm
        subst ht0
        have hIic : Set.Iic (0 : ℝ≥0) = {0} := Set.Iic_bot
        rw [hIic]
        exact continuousWithinAt_singleton
      | succ m =>
        have hseg : ContinuousWithinAt (rwmhSegment V D dt q₀ Gseq Useq m) (Set.Iic t) t :=
          (continuous_rwmhSegment V D dt q₀ Gseq Useq m).continuousWithinAt
        have hm_lt : (m : ℝ) * dt < (t : ℝ) := by
          rw [← heq]
          have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by
            push_cast
            linarith
          exact mul_lt_mul_of_pos_right hlt hdt
        have hmem : Set.Ioi (NNReal.mk ((m : ℝ) * dt)
            (mul_nonneg (Nat.cast_nonneg m) hdt.le)) ∈ nhds t :=
          Ioi_mem_nhds (by exact_mod_cast hm_lt)
        have hev : rwmhInterpPath V D dt q₀ Gseq Useq =ᶠ[nhdsWithin t (Set.Iic t)]
            rwmhSegment V D dt q₀ Gseq Useq m := by
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_gt hs_le
          have hge : (m : ℝ) * dt ≤ (s : ℝ) := le_of_lt (by exact_mod_cast hs_gt)
          have hle : (s : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * dt :=
            (by exact_mod_cast hs_le : (s : ℝ) ≤ (t : ℝ)).trans heq.symm.le
          exact rwmhInterpPath_eq_segment_of_mem_Icc V D hdt q₀ Gseq Useq m hge hle
        exact hseg.congr_of_eventuallyEq hev
          (rwmhInterpPath_eq_segment_of_mem_Icc V D hdt q₀ Gseq Useq m hm_lt.le heq.symm.le)
  have hunion : ContinuousWithinAt (rwmhInterpPath V D dt q₀ Gseq Useq)
      (Set.Iic t ∪ Set.Ici t) t :=
    hleft.union hright
  rw [Set.Iic_union_Ici] at hunion
  exact hunion.continuousAt Filter.univ_mem

/-- Bundled continuous map $Q^{\Delta t} \in C(\mathbb{R}_{\ge 0}, \mathbb{T}^d)$ for
$\Delta t > 0$. -/
def rwmhInterpContinuousMap {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) :
    C(ℝ≥0, UnitAddTorus (Fin d)) :=
  ⟨rwmhInterpPath V D dt q₀ Gseq Useq,
    continuous_rwmhInterpPath V D hdt q₀ Gseq Useq⟩

/-- Unfolding identity for `rwmhInterpContinuousMap`. -/
theorem rwmhInterpContinuousMap_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) :
    rwmhInterpContinuousMap V D hdt q₀ Gseq Useq =
      ⟨rwmhInterpPath V D dt q₀ Gseq Useq,
        continuous_rwmhInterpPath V D hdt q₀ Gseq Useq⟩ := by
  rfl

/-- Evaluation of `rwmhInterpContinuousMap` recovers `rwmhInterpPath`. -/
@[simp]
theorem rwmhInterpContinuousMap_apply {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {dt : ℝ} (hdt : 0 < dt) (q₀ : UnitAddTorus (Fin d))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin d)) (Useq : ℕ → ℝ) (t : ℝ≥0) :
    rwmhInterpContinuousMap V D hdt q₀ Gseq Useq t =
      rwmhInterpPath V D dt q₀ Gseq Useq t := by
  rfl

/-! ### One-Step Transition Expectation and Discrete Generator -/

/-- Joint driving noise measure $\mathcal{N}(0, I_d) \otimes \mathrm{Unif}([0, 1])$ on
$\mathbb{R}^d \times \mathbb{R}$ for one RWMH transition step. -/
def rwmhStepNoiseMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Unfolding identity for `rwmhStepNoiseMeasure`. -/
theorem rwmhStepNoiseMeasure_def (d : ℕ) :
    rwmhStepNoiseMeasure d =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rfl

/-- The one-step RWMH driving noise measure is a probability measure. -/
instance isProbabilityMeasure_rwmhStepNoiseMeasure (d : ℕ) :
    IsProbabilityMeasure (rwmhStepNoiseMeasure d) := by
  rw [rwmhStepNoiseMeasure_def]
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  infer_instance

/-- One-step RWMH transition expectation $\mathbb{E}^q[\varphi(q_{\Delta t}^1)]$. -/
def rwmhOneStepExpectation {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) : ℝ :=
  ∫ p, φ (rwmhTorusStep V D dt q p.1 p.2) ∂(rwmhStepNoiseMeasure d)

/-- Unfolding identity for `rwmhOneStepExpectation`. -/
theorem rwmhOneStepExpectation_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    rwmhOneStepExpectation V D dt φ q =
      ∫ p, φ (rwmhTorusStep V D dt q p.1 p.2) ∂(rwmhStepNoiseMeasure d) := by
  rfl

/-- The one-step transition expectation preserves constant observables. -/
@[simp]
theorem rwmhOneStepExpectation_const {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (c : ℝ) (q : UnitAddTorus (Fin d)) :
    rwmhOneStepExpectation V D dt (fun _ ↦ c) q = c := by
  rw [rwmhOneStepExpectation_def, integral_const, probReal_univ, one_smul]

/-- Discrete RWMH generator $(\mathbb{E}^q[\varphi(q_{\Delta t}^1)] - \varphi(q)) / \Delta t$. -/
def rwmhDiscreteGenerator {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) : ℝ :=
  (rwmhOneStepExpectation V D dt φ q - φ q) / dt

/-- Unfolding identity for `rwmhDiscreteGenerator`. -/
theorem rwmhDiscreteGenerator_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (φ : UnitAddTorus (Fin d) → ℝ) (q : UnitAddTorus (Fin d)) :
    rwmhDiscreteGenerator V D dt φ q =
      (rwmhOneStepExpectation V D dt φ q - φ q) / dt := by
  rfl

/-- The discrete RWMH generator vanishes on constant observables. -/
@[simp]
theorem rwmhDiscreteGenerator_const {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (c : ℝ) (q : UnitAddTorus (Fin d)) :
    rwmhDiscreteGenerator V D dt (fun _ ↦ c) q = 0 := by
  rw [rwmhDiscreteGenerator_def, rwmhOneStepExpectation_const, sub_self, zero_div]

/-! ### Elementary Special Cases -/

/-- On $\mathbb{T}^1$ with $V \equiv 0$, $\mathcal{D} \equiv 1$, $\Delta t = 1 / 2$, and
$U = 1 / 2$, the acceptance ratio is $1$, the step accepts the proposal, and the interpolated
trajectory is continuous. -/
theorem rwmh_pos_witness_fin_one (q : UnitAddTorus (Fin 1)) (G : EuclideanSpace ℝ (Fin 1))
    (Gseq : ℕ → EuclideanSpace ℝ (Fin 1)) (Useq : ℕ → ℝ) :
    rwmhAcceptRatio (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) q G = 1 ∧
      rwmhTorusStep (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 / 2) q G (1 / 2) =
        rwmhProposal (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) q G ∧
      Continuous (rwmhInterpPath (fun _ ↦ (0 : ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) q Gseq Useq) := by
  refine ⟨?_, ?_, ?_⟩
  · exact rwmhAcceptRatio_const_zero_potential_const_one_diffusion (1 / 2) q G
  · rw [rwmhTorusStep_eq_ite, rwmhAcceptRatio_const_zero_potential_const_one_diffusion]
    exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))
  · exact continuous_rwmhInterpPath _ _ (by norm_num) q Gseq Useq

/-- For threshold $U = 2 > 1$, every RWMH proposal is rejected regardless of potential,
diffusion field, step size, state, or Gaussian draw. -/
theorem rwmh_neg_witness_reject_two {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (D : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (q : UnitAddTorus (Fin d)) (G : EuclideanSpace ℝ (Fin d)) :
    rwmhTorusStep V D dt q G 2 = q ∧ rwmhStepDisp V D dt q G 2 = 0 := by
  have hgt : ¬ (2 : ℝ) ≤ rwmhAcceptRatio V D dt q G := by
    linarith [rwmhAcceptRatio_le_one V D dt q G]
  refine ⟨?_, ?_⟩
  · rw [rwmhTorusStep_eq_ite]
    exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))
  · rw [rwmhStepDisp_def]
    exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))

end

end

end ProbabilityTheory
