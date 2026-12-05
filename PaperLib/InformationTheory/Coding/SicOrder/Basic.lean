/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Diagonal

/-!
# Successive Interference Cancellation Orders, STAR-RIS Surfaces, and Uplink Channel Carriers

This module defines the foundational mathematical structures and algebraic identities for two-user
successive interference cancellation (SIC) decoding orders, energy-splitting simultaneously
transmitting and reflecting reconfigurable intelligent surfaces (STAR-RIS), uniform $q$-bit phase
and amplitude quantization grids, multi-antenna baseband uplink channels (including Rician fading
and distance-dependent large-scale path loss), and unit-norm receive beamformers, proved under
standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.SicOrder`, `PaperLib.InformationTheory.SicOrder.uI`,
  `PaperLib.InformationTheory.SicOrder.uO`, `PaperLib.InformationTheory.SicOrder.swap`:
  binary two-user SIC decoding order and complementary $\{0, 1\}$-valued indicator weights.
* `PaperLib.InformationTheory.StarRisSurface`,
  `PaperLib.InformationTheory.StarRisSurface.vecT`,
  `PaperLib.InformationTheory.StarRisSurface.vecR`,
  `PaperLib.InformationTheory.StarRisSurface.matT`,
  `PaperLib.InformationTheory.StarRisSurface.matR`:
  energy-splitting STAR-RIS configuration and diagonal transmission/reflection matrices.
* `PaperLib.InformationTheory.quantizedPhaseSet`,
  `PaperLib.InformationTheory.quantizedAmplitudeSet`:
  uniform $q$-bit phase and amplitude quantization grids.
* `PaperLib.InformationTheory.StarRisChannel`, `PaperLib.InformationTheory.ricianChannel`,
  `PaperLib.InformationTheory.largeScalePathLoss`,
  `PaperLib.InformationTheory.ReceiveBeamformer`:
  baseband uplink channel state, Rician LoS/NLoS fading matrix, large-scale path loss, and
  unit-norm receive beamformer.

## Main results

* `PaperLib.InformationTheory.SicOrder.uI_add_uO`,
  `PaperLib.InformationTheory.SicOrder.uI_mul_uO`,
  `PaperLib.InformationTheory.SicOrder.uI_sq`, `PaperLib.InformationTheory.SicOrder.uO_sq`,
  `PaperLib.InformationTheory.SicOrder.swap_swap`:
  complementary indicator weight algebra and swap involution.
* `PaperLib.InformationTheory.StarRisSurface.normSq_vecT`,
  `PaperLib.InformationTheory.StarRisSurface.normSq_vecR`,
  `PaperLib.InformationTheory.StarRisSurface.norm_vecT_le_one`,
  `PaperLib.InformationTheory.StarRisSurface.norm_vecR_le_one`,
  `PaperLib.InformationTheory.StarRisSurface.normSq_vecT_add_normSq_vecR_le_one`,
  `PaperLib.InformationTheory.exists_starRisSurface`:
  STAR-RIS elementwise modulus bounds, energy conservation, and non-vacuity.
* `PaperLib.InformationTheory.exists_Ioc_two_pi_exp_eq`,
  `PaperLib.InformationTheory.quantizedPhaseSet_subset_Icc`,
  `PaperLib.InformationTheory.quantizedAmplitudeSet_subset_Icc`:
  $(0, 2\pi]$ phase equivalence and quantization grid interval containment.
* `PaperLib.InformationTheory.rician_los_sq_add_nlos_sq`,
  `PaperLib.InformationTheory.largeScalePathLoss_pos`,
  `PaperLib.InformationTheory.ReceiveBeamformer.pos_antennas`,
  `PaperLib.InformationTheory.ReceiveBeamformer.norm_vec_le_one`,
  `PaperLib.InformationTheory.exists_receiveBeamformer`:
  Rician power conservation, path-loss positivity, and beamformer bounds/non-vacuity.

## References

* D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University Press,
  2005, ISBN `0-521-84527-0`, `doi:10.1017/cbo9780511807213`.
* Y. Liu, X. Mu, J. Xu, R. Schober, Y. Hao, H. V. Poor, and L. Hanzo, *STAR: Simultaneous
  Transmission and Reflection for 360° Coverage by Intelligent Surfaces*, IEEE Wireless Commun.
  **28** (2021), 102–109, `doi:10.1109/mwc.001.2100191`, `arXiv:2103.09104`.
* J. Zuo, Y. Liu, Z. Ding, L. Song, and H. V. Poor, *Joint Design for Simultaneously
  Transmitting and Reflecting (STAR) RIS Assisted NOMA Systems*, IEEE Trans. Wireless Commun.
  **22** (2022), 611–626, `doi:10.1109/twc.2022.3197079`, `arXiv:2106.03001`.

## Tags

information theory, successive interference cancellation, NOMA, STAR-RIS, Rician fading,
beamforming
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace PaperLib.InformationTheory

/-! ### 1. Successive interference cancellation (SIC) decoding order -/

/-- Successive interference cancellation (SIC) decoding order at a receiver for two users,
distinguishing whether the indoor user (IU) or the outdoor user (OU) is decoded first. -/
inductive SicOrder where
  /-- Decode the indoor user signal first ($u_{\mathrm{I}} = 1, u_{\mathrm{O}} = 0$). -/
  | indoorFirst
  /-- Decode the outdoor user signal first ($u_{\mathrm{I}} = 0, u_{\mathrm{O}} = 1$). -/
  | outdoorFirst
  deriving DecidableEq, Repr

namespace SicOrder

/-- Binary SIC indicator weight $u_{\mathrm{I}} \in \{0, 1\}$ for the indoor user. -/
def uI : SicOrder → ℝ
  | .indoorFirst => 1
  | .outdoorFirst => 0

/-- Binary SIC indicator weight $u_{\mathrm{O}} \in \{0, 1\}$ for the outdoor user. -/
def uO : SicOrder → ℝ
  | .indoorFirst => 0
  | .outdoorFirst => 1

/-- Swap the SIC decoding order between the two users. -/
def swap : SicOrder → SicOrder
  | .indoorFirst => .outdoorFirst
  | .outdoorFirst => .indoorFirst

/-- Definitional unfolding of `PaperLib.InformationTheory.SicOrder.uI`. -/
theorem uI_def (order : SicOrder) :
    order.uI = match order with | .indoorFirst => 1 | .outdoorFirst => 0 := by
  cases order <;> rfl

/-- Definitional unfolding of `PaperLib.InformationTheory.SicOrder.uO`. -/
theorem uO_def (order : SicOrder) :
    order.uO = match order with | .indoorFirst => 0 | .outdoorFirst => 1 := by
  cases order <;> rfl

/-- Definitional unfolding of `PaperLib.InformationTheory.SicOrder.swap`. -/
theorem swap_def (order : SicOrder) :
    order.swap =
      match order with | .indoorFirst => .outdoorFirst | .outdoorFirst => .indoorFirst := by
  cases order <;> rfl

@[simp] theorem uI_indoorFirst : uI .indoorFirst = 1 := by rfl

@[simp] theorem uI_outdoorFirst : uI .outdoorFirst = 0 := by rfl

@[simp] theorem uO_indoorFirst : uO .indoorFirst = 0 := by rfl

@[simp] theorem uO_outdoorFirst : uO .outdoorFirst = 1 := by rfl

@[simp] theorem swap_indoorFirst : swap .indoorFirst = .outdoorFirst := by rfl

@[simp] theorem swap_outdoorFirst : swap .outdoorFirst = .indoorFirst := by rfl

/-- The two SIC indicator weights sum to $1$: $u_{\mathrm{I}} + u_{\mathrm{O}} = 1$. -/
@[simp] theorem uI_add_uO (order : SicOrder) : order.uI + order.uO = 1 := by
  cases order <;> simp

/-- The product of the two SIC indicator weights vanishes: $u_{\mathrm{I}} u_{\mathrm{O}} = 0$. -/
@[simp] theorem uI_mul_uO (order : SicOrder) : order.uI * order.uO = 0 := by
  cases order <;> simp

/-- The commuted product of the SIC indicator weights vanishes:
$u_{\mathrm{O}} u_{\mathrm{I}} = 0$. -/
@[simp] theorem uO_mul_uI (order : SicOrder) : order.uO * order.uI = 0 := by
  cases order <;> simp

/-- The indoor SIC indicator weight belongs to $\{0, 1\}$. -/
@[simp] theorem uI_mem_zero_one (order : SicOrder) : order.uI = 0 ∨ order.uI = 1 := by
  cases order <;> simp

/-- The outdoor SIC indicator weight belongs to $\{0, 1\}$. -/
@[simp] theorem uO_mem_zero_one (order : SicOrder) : order.uO = 0 ∨ order.uO = 1 := by
  cases order <;> simp

/-- Swapping the SIC decoding order twice returns the original order. -/
@[simp] theorem swap_swap (order : SicOrder) : order.swap.swap = order := by
  cases order <;> simp

/-- Indoor indicator weight after swapping equals the outdoor indicator weight. -/
@[simp] theorem uI_swap (order : SicOrder) : order.swap.uI = order.uO := by
  cases order <;> simp

/-- Outdoor indicator weight after swapping equals the indoor indicator weight. -/
@[simp] theorem uO_swap (order : SicOrder) : order.swap.uO = order.uI := by
  cases order <;> simp

/-- Nonnegativity of $u_{\mathrm{I}}$. -/
theorem uI_nonneg (order : SicOrder) : 0 ≤ order.uI := by cases order <;> simp

/-- Nonnegativity of $u_{\mathrm{O}}$. -/
theorem uO_nonneg (order : SicOrder) : 0 ≤ order.uO := by cases order <;> simp

/-- Upper bound $u_{\mathrm{I}} \le 1$. -/
theorem uI_le_one (order : SicOrder) : order.uI ≤ 1 := by cases order <;> simp

/-- Upper bound $u_{\mathrm{O}} \le 1$. -/
theorem uO_le_one (order : SicOrder) : order.uO ≤ 1 := by cases order <;> simp

/-- Idempotence of $u_{\mathrm{I}}$: $u_{\mathrm{I}}^2 = u_{\mathrm{I}}$. -/
theorem uI_sq (order : SicOrder) : order.uI ^ 2 = order.uI := by cases order <;> simp

/-- Idempotence of $u_{\mathrm{O}}$: $u_{\mathrm{O}}^2 = u_{\mathrm{O}}$. -/
theorem uO_sq (order : SicOrder) : order.uO ^ 2 = order.uO := by cases order <;> simp

/-- Complementary expression $u_{\mathrm{I}} = 1 - u_{\mathrm{O}}$. -/
theorem uI_eq_one_sub_uO (order : SicOrder) : order.uI = 1 - order.uO := by cases order <;> simp

/-- Complementary expression $u_{\mathrm{O}} = 1 - u_{\mathrm{I}}$. -/
theorem uO_eq_one_sub_uI (order : SicOrder) : order.uO = 1 - order.uI := by cases order <;> simp

end SicOrder

/-! ### 2. Energy-splitting STAR-RIS surface -/

/-- Energy-splitting STAR-RIS configuration with $N$ elements, specifying transmission and
reflection power-splitting coefficients $\beta^{\mathrm{t}}_n, \beta^{\mathrm{r}}_n \ge 0$
satisfying $\beta^{\mathrm{t}}_n + \beta^{\mathrm{r}}_n \le 1$ and phase shifts
$\theta^{\mathrm{t}}_n, \theta^{\mathrm{r}}_n \in [0, 2\pi]$. -/
@[ext]
structure StarRisSurface (N : ℕ) where
  /-- Transmission power-splitting ratios $\beta^{\mathrm{t}}_n$. -/
  betaT : Fin N → ℝ
  /-- Reflection power-splitting ratios $\beta^{\mathrm{r}}_n$. -/
  betaR : Fin N → ℝ
  /-- Transmission phase shifts $\theta^{\mathrm{t}}_n \in [0, 2\pi]$. -/
  thetaT : Fin N → ℝ
  /-- Reflection phase shifts $\theta^{\mathrm{r}}_n \in [0, 2\pi]$. -/
  thetaR : Fin N → ℝ
  /-- Nonnegativity of transmission amplitude coefficients. -/
  betaT_nonneg : ∀ n, 0 ≤ betaT n
  /-- Nonnegativity of reflection amplitude coefficients. -/
  betaR_nonneg : ∀ n, 0 ≤ betaR n
  /-- Energy conservation constraint $\beta^{\mathrm{t}}_n + \beta^{\mathrm{r}}_n \le 1$. -/
  energy_conservation : ∀ n, betaT n + betaR n ≤ 1
  /-- Lower phase bound $0 \le \theta^{\mathrm{t}}_n$. -/
  thetaT_nonneg : ∀ n, 0 ≤ thetaT n
  /-- Upper phase bound $\theta^{\mathrm{t}}_n \le 2\pi$. -/
  thetaT_le_two_pi : ∀ n, thetaT n ≤ 2 * Real.pi
  /-- Lower phase bound $0 \le \theta^{\mathrm{r}}_n$. -/
  thetaR_nonneg : ∀ n, 0 ≤ thetaR n
  /-- Upper phase bound $\theta^{\mathrm{r}}_n \le 2\pi$. -/
  thetaR_le_two_pi : ∀ n, thetaR n ≤ 2 * Real.pi

namespace StarRisSurface

private lemma normSq_sqrt_mul_exp_I {β θ : ℝ} (hβ : 0 ≤ β) :
    ‖(Real.sqrt β : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = β := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  rw [hexp, mul_one, Real.sq_sqrt hβ]

/-- Complex transmission coefficient vector
$n \mapsto \sqrt{\beta^{\mathrm{t}}_n} e^{j \theta^{\mathrm{t}}_n}$. -/
def vecT {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ℂ :=
  (Real.sqrt (S.betaT n) : ℂ) * Complex.exp (Complex.I * (S.thetaT n : ℂ))

/-- Definitional unfolding of `PaperLib.InformationTheory.StarRisSurface.vecT`. -/
theorem vecT_def {N : ℕ} (S : StarRisSurface N) : S.vecT =
    fun n ↦ (Real.sqrt (S.betaT n) : ℂ) * Complex.exp (Complex.I * (S.thetaT n : ℂ)) := by rfl

/-- Coordinate evaluation of `PaperLib.InformationTheory.StarRisSurface.vecT`. -/
theorem vecT_apply {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    S.vecT n = (Real.sqrt (S.betaT n) : ℂ) * Complex.exp (Complex.I * (S.thetaT n : ℂ)) := by rfl

/-- Complex reflection coefficient vector
$n \mapsto \sqrt{\beta^{\mathrm{r}}_n} e^{j \theta^{\mathrm{r}}_n}$. -/
def vecR {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ℂ :=
  (Real.sqrt (S.betaR n) : ℂ) * Complex.exp (Complex.I * (S.thetaR n : ℂ))

/-- Definitional unfolding of `PaperLib.InformationTheory.StarRisSurface.vecR`. -/
theorem vecR_def {N : ℕ} (S : StarRisSurface N) : S.vecR =
    fun n ↦ (Real.sqrt (S.betaR n) : ℂ) * Complex.exp (Complex.I * (S.thetaR n : ℂ)) := by rfl

/-- Coordinate evaluation of `PaperLib.InformationTheory.StarRisSurface.vecR`. -/
theorem vecR_apply {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    S.vecR n = (Real.sqrt (S.betaR n) : ℂ) * Complex.exp (Complex.I * (S.thetaR n : ℂ)) := by rfl

/-- Diagonal STAR-RIS transmission matrix
$\bm{\Theta}^{\mathrm{t}} = \mathrm{diag}(\mathrm{vecT})$. -/
def matT {N : ℕ} (S : StarRisSurface N) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal S.vecT

/-- Definitional unfolding of `PaperLib.InformationTheory.StarRisSurface.matT`. -/
theorem matT_def {N : ℕ} (S : StarRisSurface N) : S.matT = Matrix.diagonal S.vecT := by rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.StarRisSurface.matT`. -/
@[simp] theorem matT_apply {N : ℕ} (S : StarRisSurface N) (i j : Fin N) :
    S.matT i j = if i = j then S.vecT i else 0 := Matrix.diagonal_apply S.vecT i j

/-- Matrix-vector action of `PaperLib.InformationTheory.StarRisSurface.matT`. -/
theorem matT_mulVec {N : ℕ} (S : StarRisSurface N) (v : Fin N → ℂ) (n : Fin N) :
    (S.matT *ᵥ v) n = S.vecT n * v n := Matrix.mulVec_diagonal S.vecT v n

/-- Diagonal STAR-RIS reflection matrix
$\bm{\Theta}^{\mathrm{r}} = \mathrm{diag}(\mathrm{vecR})$. -/
def matR {N : ℕ} (S : StarRisSurface N) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal S.vecR

/-- Definitional unfolding of `PaperLib.InformationTheory.StarRisSurface.matR`. -/
theorem matR_def {N : ℕ} (S : StarRisSurface N) : S.matR = Matrix.diagonal S.vecR := by rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.StarRisSurface.matR`. -/
@[simp] theorem matR_apply {N : ℕ} (S : StarRisSurface N) (i j : Fin N) :
    S.matR i j = if i = j then S.vecR i else 0 := Matrix.diagonal_apply S.vecR i j

/-- Matrix-vector action of `PaperLib.InformationTheory.StarRisSurface.matR`. -/
theorem matR_mulVec {N : ℕ} (S : StarRisSurface N) (v : Fin N → ℂ) (n : Fin N) :
    (S.matR *ᵥ v) n = S.vecR n * v n := Matrix.mulVec_diagonal S.vecR v n

/-- Squared modulus of each transmission coefficient equals $\beta^{\mathrm{t}}_n$. -/
@[simp] theorem normSq_vecT {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    ‖S.vecT n‖ ^ 2 = S.betaT n := by
  rw [vecT_apply]
  exact normSq_sqrt_mul_exp_I (S.betaT_nonneg n)

/-- Squared modulus of each reflection coefficient equals $\beta^{\mathrm{r}}_n$. -/
@[simp] theorem normSq_vecR {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    ‖S.vecR n‖ ^ 2 = S.betaR n := by
  rw [vecR_apply]
  exact normSq_sqrt_mul_exp_I (S.betaR_nonneg n)

/-- Upper bound $\beta^{\mathrm{t}}_n \le 1$ implied by energy conservation. -/
@[simp] theorem betaT_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : S.betaT n ≤ 1 := by
  linarith [S.betaR_nonneg n, S.energy_conservation n]

/-- Upper bound $\beta^{\mathrm{r}}_n \le 1$ implied by energy conservation. -/
@[simp] theorem betaR_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : S.betaR n ≤ 1 := by
  linarith [S.betaT_nonneg n, S.energy_conservation n]

/-- Modulus bound $\|\mathrm{vecT}_n\| \le 1$ for every STAR-RIS element. -/
theorem norm_vecT_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ‖S.vecT n‖ ≤ 1 := by
  nlinarith [S.normSq_vecT n, S.betaT_le_one n, norm_nonneg (S.vecT n)]

/-- Modulus bound $\|\mathrm{vecR}_n\| \le 1$ for every STAR-RIS element. -/
theorem norm_vecR_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) : ‖S.vecR n‖ ≤ 1 := by
  nlinarith [S.normSq_vecR n, S.betaR_le_one n, norm_nonneg (S.vecR n)]

/-- Elementwise energy conservation in terms of squared complex moduli:
$\|\mathrm{vecT}_n\|^2 + \|\mathrm{vecR}_n\|^2 \le 1$. -/
theorem normSq_vecT_add_normSq_vecR_le_one {N : ℕ} (S : StarRisSurface N) (n : Fin N) :
    ‖S.vecT n‖ ^ 2 + ‖S.vecR n‖ ^ 2 ≤ 1 := by
  simpa only [S.normSq_vecT n, S.normSq_vecR n] using S.energy_conservation n

end StarRisSurface

/-- Non-vacuity witness: for every element count $N \in \mathbb{N}$, the configuration space
`PaperLib.InformationTheory.StarRisSurface N` is nonempty. -/
theorem exists_starRisSurface (N : ℕ) : Nonempty (StarRisSurface N) :=
  ⟨{ betaT := fun _ ↦ 1 / 2
     betaR := fun _ ↦ 1 / 2
     thetaT := fun _ ↦ 0
     thetaR := fun _ ↦ 0
     betaT_nonneg := fun _ ↦ by norm_num
     betaR_nonneg := fun _ ↦ by norm_num
     energy_conservation := fun _ ↦ by norm_num
     thetaT_nonneg := fun _ ↦ le_rfl
     thetaT_le_two_pi := fun _ ↦ Real.two_pi_pos.le
     thetaR_nonneg := fun _ ↦ le_rfl
     thetaR_le_two_pi := fun _ ↦ Real.two_pi_pos.le }⟩

/-! ### 3. Phase equivalence and uniform quantization grids -/

/-- Every closed-interval phase $\theta \in [0, 2\pi]$ has an equivalent half-open phase
$\theta' \in (0, 2\pi]$ with $e^{j \theta'} = e^{j \theta}$. -/
theorem exists_Ioc_two_pi_exp_eq {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    ∃ θ' ∈ Set.Ioc 0 (2 * Real.pi),
      Complex.exp (Complex.I * (θ' : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hpos
  · refine ⟨2 * Real.pi, ⟨Real.two_pi_pos, le_rfl⟩, ?_⟩
    simp [mul_comm Complex.I]
  · exact ⟨θ, ⟨hpos, hθ.2⟩, rfl⟩

/-- Uniform $q$-bit phase quantization grid
$\{ 2\pi k / 2^q \mid 0 \le k < 2^q \} \subseteq [0, 2\pi]$. -/
def quantizedPhaseSet (q : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ q)).image (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / ((2 : ℝ) ^ q))

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizedPhaseSet`. -/
theorem quantizedPhaseSet_def (q : ℕ) : quantizedPhaseSet q =
    (Finset.range (2 ^ q)).image (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / ((2 : ℝ) ^ q)) := by rfl

/-- Every $q$-bit quantized phase lies in $[0, 2\pi]$. -/
theorem quantizedPhaseSet_subset_Icc (q : ℕ) :
    (quantizedPhaseSet q : Set ℝ) ⊆ Set.Icc 0 (2 * Real.pi) := by
  intro θ hθ
  rw [quantizedPhaseSet_def] at hθ
  rcases Finset.mem_image.mp hθ with ⟨k, hk, rfl⟩
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ q := by
    exact_mod_cast Finset.mem_range.mp hk
  have hpow : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hpow]
  nlinarith [Real.pi_pos, hk_lt]

/-- Zero phase belongs to `PaperLib.InformationTheory.quantizedPhaseSet q` for every
$q \in \mathbb{N}$. -/
theorem zero_mem_quantizedPhaseSet (q : ℕ) : (0 : ℝ) ∈ quantizedPhaseSet q := by
  rw [quantizedPhaseSet_def]
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos q), ?_⟩
  simp

/-- The $q$-bit phase quantization grid `PaperLib.InformationTheory.quantizedPhaseSet q` is
nonempty for every $q \in \mathbb{N}$. -/
theorem quantizedPhaseSet_nonempty (q : ℕ) : (quantizedPhaseSet q).Nonempty :=
  ⟨0, zero_mem_quantizedPhaseSet q⟩

/-- Uniform $q$-bit amplitude quantization grid
$\{ k / (2^q - 1) \mid 0 \le k \le 2^q - 1 \} \subseteq [0, 1]$ for $q \ge 1$. -/
def quantizedAmplitudeSet (q : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ q)).image (fun k : ℕ ↦ (k : ℝ) / (((2 : ℝ) ^ q) - 1))

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizedAmplitudeSet`. -/
theorem quantizedAmplitudeSet_def (q : ℕ) : quantizedAmplitudeSet q =
    (Finset.range (2 ^ q)).image (fun k : ℕ ↦ (k : ℝ) / (((2 : ℝ) ^ q) - 1)) := by rfl

private lemma two_le_two_pow {q : ℕ} (hq : 1 ≤ q) : 2 ≤ 2 ^ q := by
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq

/-- Every $q$-bit quantized amplitude ($q \ge 1$) lies in $[0, 1]$. -/
theorem quantizedAmplitudeSet_subset_Icc {q : ℕ} (hq : 1 ≤ q) :
    (quantizedAmplitudeSet q : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro β hβ
  rw [quantizedAmplitudeSet_def] at hβ
  rcases Finset.mem_image.mp hβ with ⟨k, hk, rfl⟩
  have hk_le : k ≤ 2 ^ q - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  have htwo : 2 ≤ 2 ^ q := two_le_two_pow hq
  have hden : (0 : ℝ) < (2 : ℝ) ^ q - 1 := by
    have hcast : (2 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast htwo
    linarith
  have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ q - 1 := by
    have h1 : (1 : ℕ) ≤ 2 ^ q := by omega
    exact_mod_cast hk_le
  exact ⟨div_nonneg (Nat.cast_nonneg k) hden.le, (div_le_one hden).mpr hk_real⟩

/-- Zero amplitude belongs to `PaperLib.InformationTheory.quantizedAmplitudeSet q` for every
$q \ge 1$. -/
theorem zero_mem_quantizedAmplitudeSet {q : ℕ} (hq : 1 ≤ q) :
    (0 : ℝ) ∈ quantizedAmplitudeSet q := by
  rw [quantizedAmplitudeSet_def]
  have htwo : 2 ≤ 2 ^ q := two_le_two_pow hq
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  simp

/-- Unit amplitude belongs to `PaperLib.InformationTheory.quantizedAmplitudeSet q` for every
$q \ge 1$. -/
theorem one_mem_quantizedAmplitudeSet {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℝ) ∈ quantizedAmplitudeSet q := by
  rw [quantizedAmplitudeSet_def]
  have htwo : 2 ≤ 2 ^ q := two_le_two_pow hq
  have hlt : 2 ^ q - 1 < 2 ^ q := Nat.sub_lt (by omega) Nat.one_pos
  refine Finset.mem_image.mpr ⟨2 ^ q - 1, Finset.mem_range.mpr hlt, ?_⟩
  have hden : (2 : ℝ) ^ q - 1 ≠ 0 := by
    have hcast : (2 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast htwo
    linarith
  have h1 : (1 : ℕ) ≤ 2 ^ q := by omega
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_self hden]

/-- The $q$-bit amplitude quantization grid `PaperLib.InformationTheory.quantizedAmplitudeSet q` is
nonempty for every $q \ge 1$. -/
theorem quantizedAmplitudeSet_nonempty {q : ℕ} (hq : 1 ≤ q) :
    (quantizedAmplitudeSet q).Nonempty :=
  ⟨0, zero_mem_quantizedAmplitudeSet hq⟩

/-! ### 4. Baseband channel, Rician fading, path loss, and receive beamformer -/

/-- Instantaneous baseband channel state of a STAR-RIS assisted two-user wiretap uplink
system with an $M$-antenna receiver and an $N$-element STAR-RIS. -/
@[ext]
structure StarRisChannel (M N : ℕ) where
  /-- Baseband channel matrix $\mathbf{G} \in \mathbb{C}^{N \times M}$ from STAR-RIS to BS. -/
  G : Matrix (Fin N) (Fin M) ℂ
  /-- Baseband channel vector $\mathbf{h}_{\mathrm{I},\mathrm{S}} \in \mathbb{C}^N$ for IU. -/
  hI : Fin N → ℂ
  /-- Baseband channel vector $\mathbf{h}_{\mathrm{O},\mathrm{S}} \in \mathbb{C}^N$ for OU. -/
  hO : Fin N → ℂ
  /-- Baseband channel vector $\mathbf{h}_{\mathrm{E},\mathrm{S}} \in \mathbb{C}^N$ for E. -/
  hE : Fin N → ℂ
  /-- Additive white Gaussian noise variance $\sigma^2 > 0$. -/
  noiseVar : ℝ
  /-- Strict positivity of the receiver noise variance $\sigma^2 > 0$. -/
  noiseVar_pos : 0 < noiseVar

namespace StarRisChannel

/-- Nonnegativity of the receiver noise variance $\sigma^2$. -/
theorem noiseVar_nonneg {M N : ℕ} (C : StarRisChannel M N) : 0 ≤ C.noiseVar := C.noiseVar_pos.le

/-- Nonvanishing of the receiver noise variance $\sigma^2$. -/
theorem noiseVar_ne_zero {M N : ℕ} (C : StarRisChannel M N) : C.noiseVar ≠ 0 := C.noiseVar_pos.ne'

end StarRisChannel

/-- Rician fading channel matrix
$\mathbf{G} = \sqrt{\frac{\kappa}{1 + \kappa}} \hat{\mathbf{G}} +
\sqrt{\frac{1}{1 + \kappa}} \tilde{\mathbf{G}}$ with Rician factor $\kappa$, line-of-sight
component $\hat{\mathbf{G}}$, and non-line-of-sight component $\tilde{\mathbf{G}}$. -/
def ricianChannel {m n : Type*} (κ : ℝ) (G_los G_nlos : Matrix n m ℂ) : Matrix n m ℂ :=
  (Real.sqrt (κ / (1 + κ)) : ℂ) • G_los + (Real.sqrt (1 / (1 + κ)) : ℂ) • G_nlos

/-- Definitional unfolding of `PaperLib.InformationTheory.ricianChannel`. -/
theorem ricianChannel_def {m n : Type*} (κ : ℝ) (G_los G_nlos : Matrix n m ℂ) :
    ricianChannel κ G_los G_nlos =
      (Real.sqrt (κ / (1 + κ)) : ℂ) • G_los + (Real.sqrt (1 / (1 + κ)) : ℂ) • G_nlos := by rfl

/-- At Rician factor $\kappa = 0$, the Rician channel reduces to the non-line-of-sight Rayleigh
component $\tilde{\mathbf{G}}$. -/
@[simp] theorem ricianChannel_zero {m n : Type*} (G_los G_nlos : Matrix n m ℂ) :
    ricianChannel 0 G_los G_nlos = G_nlos := by simp [ricianChannel_def]

/-- Power-conservation identity for Rician fading weights: for every $\kappa \ge 0$,
$(\sqrt{\kappa / (1 + \kappa)})^2 + (\sqrt{1 / (1 + \kappa)})^2 = 1$. -/
theorem rician_los_sq_add_nlos_sq {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.sqrt (κ / (1 + κ)) ^ 2 + Real.sqrt (1 / (1 + κ)) ^ 2 = 1 := by
  have h1 : 0 ≤ κ / (1 + κ) := by positivity
  have h2 : 0 ≤ 1 / (1 + κ) := by positivity
  have hne : 1 + κ ≠ 0 := by linarith
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2, ← add_div, add_comm κ 1, div_self hne]

/-- Distance-dependent large-scale path-loss factor $L = L_0 d^{-\alpha}$. -/
def largeScalePathLoss (L₀ d α : ℝ) : ℝ := L₀ * d ^ (-α)

/-- Definitional unfolding of `PaperLib.InformationTheory.largeScalePathLoss`. -/
theorem largeScalePathLoss_def (L₀ d α : ℝ) : largeScalePathLoss L₀ d α = L₀ * d ^ (-α) := by rfl

/-- Strict positivity of `PaperLib.InformationTheory.largeScalePathLoss` for positive reference
gain $L_0 > 0$ and distance $d > 0$. -/
theorem largeScalePathLoss_pos {L₀ d : ℝ} (hL₀ : 0 < L₀) (hd : 0 < d) (α : ℝ) :
    0 < largeScalePathLoss L₀ d α := by
  rw [largeScalePathLoss_def]
  exact mul_pos hL₀ (Real.rpow_pos_of_pos hd (-α))

/-- At unit reference distance $d = 1$, `PaperLib.InformationTheory.largeScalePathLoss L₀ 1 α = L₀`.
-/
theorem largeScalePathLoss_one_dist (L₀ α : ℝ) : largeScalePathLoss L₀ 1 α = L₀ := by
  simp [largeScalePathLoss_def]

/-- Unit-norm receive beamforming vector $\mathbf{w} \in \mathbb{C}^M$ at a multi-antenna
receiver, satisfying $\|\mathbf{w}\|^2 = \sum_{m=1}^M |w_m|^2 = 1$. -/
@[ext]
structure ReceiveBeamformer (M : ℕ) where
  /-- Complex receive beamforming weights $\mathbf{w} \in \mathbb{C}^M$. -/
  vec : Fin M → ℂ
  /-- Unit-norm normalization constraint $\|\mathbf{w}\|^2 = 1$. -/
  normSq_eq_one : (∑ m : Fin M, ‖vec m‖ ^ 2) = 1

namespace ReceiveBeamformer

/-- Simplification of the squared Euclidean norm of a normalized receive beamformer. -/
@[simp] theorem sum_normSq_vec {M : ℕ} (w : ReceiveBeamformer M) :
    (∑ m : Fin M, ‖w.vec m‖ ^ 2) = 1 := w.normSq_eq_one

/-- Existence of a normalized receive beamformer implies at least one antenna ($0 < M$). -/
theorem pos_antennas {M : ℕ} (w : ReceiveBeamformer M) : 0 < M := by
  by_contra h
  have hM : M = 0 := Nat.eq_zero_of_not_pos h
  subst hM
  have hsum := w.normSq_eq_one
  simp at hsum

/-- Each coordinate of a unit-norm receive beamformer has modulus at most $1$. -/
theorem norm_vec_le_one {M : ℕ} (w : ReceiveBeamformer M) (m : Fin M) : ‖w.vec m‖ ≤ 1 := by
  have hsq : ‖w.vec m‖ ^ 2 ≤ 1 := by
    rw [← w.normSq_eq_one]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w.vec i‖) (Finset.mem_univ m)
  nlinarith [norm_nonneg (w.vec m)]

end ReceiveBeamformer

/-- Non-vacuity witness: for every positive antenna count $M > 0$, the unit-norm receive
beamformer space `PaperLib.InformationTheory.ReceiveBeamformer M` is nonempty. -/
theorem exists_receiveBeamformer {M : ℕ} (hM : 0 < M) : Nonempty (ReceiveBeamformer M) := by
  refine ⟨{ vec := fun m ↦ if m.val = 0 then 1 else 0, normSq_eq_one := ?_ }⟩
  have h0 : (⟨0, hM⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, hM⟩]
  · simp
  · intro m _ hm
    have hne : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
    simp [hne]
  · intro hmem
    exact (hmem h0).elim

end PaperLib.InformationTheory

end
