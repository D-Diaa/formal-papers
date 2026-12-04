/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeJetBundle
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SerreTateMetric
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallPolydisc

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Ball Polydisc Pullback and Bergman–Jet Operator Norms

Links the standard signature-`(1, d)` Hermitian matrix and `U(d, 1)` ball polydisc embeddings
(`UnitaryBallPolydisc`) with Petersson–Bergman metric comparison (`HodgeMetricComparison`),
Serre–Tate Bergman $L^2$ jet spaces (`SerreTateMetric`), and non-endomorphic Arakelov
evaluation homomorphisms (`HodgeJetBundle`), proved unconditionally under standard Lean axioms:

1. **Signature-`(1, d)` Hermitian Form and CM-Point Polydisc Pullback Compatibility**:
   `stdSigOneHerm` and `pelBall_polydisc_cm_pullback_compat`, establishing strict unit-ball
   inclusion, the `U(d, 1)` Petersson–Bergman log-ratio transformation law and curvature upper
   bound, and exact identification of `polydiscBergmanL2Pair` with `serreTateJetInner`.
2. **Hypothesis-Free Bergman, Petersson, and Hardy CLM Operator Norms & Archimedean Bounds**:
   `jetCoeffsOfBergmanVec`, `serreTateJetNormSq_jetCoeffsOfBergmanVec`,
   `bergmanWeightedEvalCLM`, `peterssonWeightedEvalCLM`, `bergmanTaylorCoeffCLM`,
   `jetCoeffsOfHardyVec`, `hardyTaylorTailCLM`, exact operator norms, Stirling derivative bounds,
   and CLM-driven `refArchLogNorm_le_of_peterssonWeightedEvalCLM`.
3. **Sharpness and Private Non-Vacuity Witness**:
   boundary Bergman blowup and positive-weight Petersson contrast
   (`sharpness_bergman_boundary_blowup_and_weight_decay`), plus a rank-`2` CLM archimedean bound
   `private example` witness.

## Main definitions

* `stdSigOneHerm`: standard signature-`(1, d)` diagonal Hermitian matrix `diag(1, -1, ..., -1)`.
* `jetCoeffsOfBergmanVec`, `bergmanWeightedEvalCLM`, `peterssonWeightedEvalCLM`,
  `bergmanTaylorCoeffCLM`: Bergman-orthonormalized jet coefficient recovery and
  evaluation/coefficient continuous linear operators.
* `jetCoeffsOfHardyVec`, `hardyTaylorTailCLM`: Hardy-orthonormalized jet coefficient recovery and
  order-`≥ m` Taylor-tail continuous linear operator.

## Main results

* `pelBall_polydisc_cm_pullback_compat`: CM-point polydisc pullback into the unit ball, `U(d, 1)`
  Petersson–Bergman log-ratio law, and Bergman `L^2`-vs-Serre–Tate pairing identity.
* `serreTateJetNormSq_jetCoeffsOfBergmanVec`, `opNorm_bergman_and_petersson_evalCLM`,
  `opNorm_bergmanTaylorCoeffCLM_eq`, `opNorm_hardyTaylorTailCLM_le`,
  `log_peterssonEval_and_stirling_taylorCoeff_bounds`: Parseval isometry, exact/sharp CLM operator
  norms, and logarithmic Stirling bounds.
* `refArchLogNorm_le_of_peterssonWeightedEvalCLM`: CLM-driven archimedean Frobenius and metrized
  operator-norm bounds for injective `ArakelovEvalHom`s.
* `sharpness_bergman_boundary_blowup_and_weight_decay`: boundary Bergman blowup and
  positive-weight Petersson contraction sharpness.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–221. MR1863738.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

unitary Shimura variety, signature (1, d) Hermitian matrix, Petersson metric, Bergman kernel,
Serre-Tate polydisc, Taylor jet, operator norm, Arakelov norm
-/

public noncomputable section

open Matrix
open PaperLib.SerreTateMetric
open PaperLib.SpecialDivisorGreen PaperLib.UnitaryBallPolydisc
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeJetBundle
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison
open scoped BigOperators

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.IntegralHodgeBundle

/-! ### 1. Signature-`(1, d)` Hermitian Form and CM-Point Polydisc Pullback Compatibility -/

section BallPolydiscPullback

/-- Standard signature-`(1, d)` Hermitian matrix `diag(1, -1, ..., -1)` on `Fin (d + 1) → ℂ`,
putting coordinate `0` on the positive line and coordinates `Fin d` on the negative-definite
hyperplane. -/
@[expose]
def stdSigOneHerm (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal fun i : Fin (d + 1) ↦ if i = 0 then (1 : ℂ) else (-1 : ℂ)


/-- **CM-Point Polydisc Pullback and Serre–Tate Metric Compatibility**:
for any `U(d, 1)` chart `g ∈ IsUnitarySig d` centering `z_CM = unitaryBallAct g 0 ∈ 𝔹^d`,
polydisc radii `rad : Fin d → ℝ` (`0 ≤ rad i`, `∑ rad i ^ 2 ≤ ρ^2 < 1`), and any point
`u ∈ Δ_1^d` (`‖u i‖ < 1`):
1. The Serre–Tate polydisc chart `z := polydiscEmbedAt g rad u` lies strictly inside `InUnitBall`;
2. Its Petersson–Bergman log-ratio satisfies the exact `U(d, 1)` pullback identity and is bounded
   above by `(w / 2) * (bergmanLogWeight ρ - 1) + w * log ‖j(g, rad · u)‖`;
3. On the Serre–Tate jet space, the `L^2` Bergman inner product `polydiscBergmanL2Pair K rad`
   agrees identically with `serreTateJetInner K rad 1`. -/
theorem pelBall_polydisc_cm_pullback_compat {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {rad : Fin d → ℝ} {ρ : ℝ} (hrad_nn : ∀ i, 0 ≤ rad i) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ ρ ^ 2)
    {u : Fin d → ℂ} (hu : InPolydisc (fun _ ↦ 1) u) (w K : ℕ)
    (c₁ c₂ : (Fin d → ℕ) → ℂ) :
    let z₀ : Fin d → ℂ := polydiscEmbedOrigin rad u
    let z : Fin d → ℂ := polydiscEmbedAt g rad u
    InUnitBall z ∧
      peterssonBergmanLogRatio (w : ℝ) z =
        peterssonBergmanLogRatio (w : ℝ) z₀ +
          (w : ℝ) * Real.log ‖unitaryAutomorphyFactor g z₀‖ ∧
      peterssonBergmanLogRatio (w : ℝ) z ≤
        ((w : ℝ) / 2) * (bergmanLogWeight ρ - 1) +
          (w : ℝ) * Real.log ‖unitaryAutomorphyFactor g z₀‖ ∧
      polydiscBergmanL2Pair K rad c₁ c₂ = serreTateJetInner K rad (fun _ ↦ 1) c₁ c₂ := by
  dsimp only
  set z₀ : Fin d → ℂ := polydiscEmbedOrigin rad u
  set z : Fin d → ℂ := polydiscEmbedAt g rad u
  have hz₀_closed : InClosedPolydisc rad z₀ := fun i ↦ by
    dsimp only [z₀]; rw [polydiscEmbedOrigin_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hrad_nn i)]; nlinarith [(hu i).le, hrad_nn i]
  have hcomp := polydisc_to_ball_curvature_comparison hρ0 hρ1 hrad_sum hz₀_closed
  have hlog_eq : peterssonBergmanLogRatio (w : ℝ) z =
      peterssonBergmanLogRatio (w : ℝ) z₀ +
        (w : ℝ) * Real.log ‖unitaryAutomorphyFactor g z₀‖ := by
    rw [peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
      peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
      show bergmanBallPotential z = bergmanBallPotential z₀ +
        2 * Real.log ‖unitaryAutomorphyFactor g z₀‖ from
        ballBergmanPotential_unitaryBallAct hg hcomp.1]; ring
  have hpot_le : bergmanBallPotential z₀ ≤ bergmanLogWeight ρ := hcomp.2.2
  have hz₀_le : peterssonBergmanLogRatio (w : ℝ) z₀ ≤
      ((w : ℝ) / 2) * (bergmanLogWeight ρ - 1) := by
    rw [peterssonBergmanLogRatio_eq_half_mul_potential_sub_one]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨unitaryBallAct_mem_unitBall hg hcomp.1, hlog_eq, by linarith,
    polydiscBergmanL2Pair_eq_serreTateJetInner K rad c₁ c₂⟩

end BallPolydiscPullback

/-! ### 2. Hypothesis-Free Bergman/Petersson-to-Polydisc Taylor Jet Operator Norms &
CLM-Driven Archimedean Bounds -/

section BergmanJetOperatorNorms

/-- Unweighted Taylor jet coefficient vector recovered from an orthonormalized Bergman $L^2$ jet
vector `u : EuclideanSpace ℂ (jetIndexSet (Fin d) K)` on `Δ(rad)`:
`c_α = u_α / √(bergmanMonomialWeight rad 1 α)` inside `jetIndexSet (Fin d) K`, `0` outside. -/
@[expose]
def jetCoeffsOfBergmanVec (d K : ℕ) (rad : Fin d → ℝ)
    (u : EuclideanSpace ℂ (jetIndexSet (Fin d) K)) : (Fin d → ℕ) → ℂ :=
  fun α ↦ if h : α ∈ jetIndexSet (Fin d) K then
    u.ofLp ⟨α, h⟩ / ((Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α) : ℝ) : ℂ)
  else 0

/-- Exact Parseval isometry: for `rad i > 0`, the Serre–Tate Bergman $L^2$ squared norm of
`jetCoeffsOfBergmanVec d K rad u` equals the Euclidean Hilbert squared norm `‖u‖ ^ 2`. -/
theorem serreTateJetNormSq_jetCoeffsOfBergmanVec (d K : ℕ) {rad : Fin d → ℝ}
    (hrad : ∀ i, 0 < rad i) (u : EuclideanSpace ℂ (jetIndexSet (Fin d) K)) :
    serreTateJetNormSq K rad (fun _ ↦ 1) (jetCoeffsOfBergmanVec d K rad u) = ‖u‖ ^ 2 := by
  rw [serreTateJetNormSq_def, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_coe_sort (jetIndexSet (Fin d) K)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hw_pos : 0 < bergmanMonomialWeight rad (fun _ ↦ 1) α.1 :=
    bergmanMonomialWeight_pos hrad (fun _ ↦ zero_lt_one) α.1
  have hsq_pos : 0 < Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1) :=
    Real.sqrt_pos.mpr hw_pos
  simp only [jetCoeffsOfBergmanVec, α.2, ↓reduceDIte, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hsq_pos.le, div_pow, Real.sq_sqrt hw_pos.le]
  field_simp [hw_pos.ne']

/-- Concrete finite-dimensional bounded linear pointwise evaluation operator
`T_{z} : EuclideanSpace ℂ (jetIndexSet (Fin d) K) →L[ℂ] ℂ` sending a Bergman-orthonormalized
holomorphic jet `u` on `Δ(rad)` to its value `evalJet K (jetCoeffsOfBergmanVec d K rad u) z`. -/
@[expose]
def bergmanWeightedEvalCLM (d K : ℕ) (rad : Fin d → ℝ) (z : Fin d → ℂ) :
    EuclideanSpace ℂ (jetIndexSet (Fin d) K) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ evalJet K (jetCoeffsOfBergmanVec d K rad u) z
      map_add' := fun u v ↦ by
        simp only [evalJet_def, jetCoeffsOfBergmanVec]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ hα ↦ by
          simp only [hα, ↓reduceDIte, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        simp only [evalJet_def, jetCoeffsOfBergmanVec, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ hα ↦ by
          simp only [hα, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]; ring }

/-- Petersson-weighted pointwise evaluation operator at weight `w` on `𝔹^d`:
`u ↦ (1 - ‖z‖²)^(w / 2) · evalJet K (jetCoeffsOfBergmanVec d K rad u) z`. -/
@[expose]
def peterssonWeightedEvalCLM (d K : ℕ) (w : ℝ) (rad : Fin d → ℝ) (z : Fin d → ℂ) :
    EuclideanSpace ℂ (jetIndexSet (Fin d) K) →L[ℂ] ℂ :=
  ((peterssonBallWeight w z : ℝ) : ℂ) • bergmanWeightedEvalCLM d K rad z

/-- At weight `w = 0`, `peterssonWeightedEvalCLM` agrees with `bergmanWeightedEvalCLM`. -/
@[simp]
theorem peterssonWeightedEvalCLM_weight_zero (d K : ℕ) (rad : Fin d → ℝ) (z : Fin d → ℂ) :
    peterssonWeightedEvalCLM d K 0 rad z = bergmanWeightedEvalCLM d K rad z := by
  simp [peterssonWeightedEvalCLM]

/-- At the ball origin `z = 0`, `peterssonWeightedEvalCLM` agrees with `bergmanWeightedEvalCLM`. -/
@[simp] theorem peterssonWeightedEvalCLM_zero_point (d K : ℕ) (w : ℝ) (rad : Fin d → ℝ) :
    peterssonWeightedEvalCLM d K w rad 0 = bergmanWeightedEvalCLM d K rad 0 := by
  simp [peterssonWeightedEvalCLM]

private lemma euclideanSpace_single_norm_sq {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (c : ℂ) : ‖EuclideanSpace.single a c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single a]
  · simp [EuclideanSpace.single]
  · intro _ _ hb; simp [EuclideanSpace.single, hb]
  · exact fun h ↦ absurd (Finset.mem_univ a) h

/-- Evaluation of `bergmanWeightedEvalCLM` on a single Bergman orthonormal basis vector
`EuclideanSpace.single α c` equals `(c / √w_α) * polydiscMonomial α.1 z`. -/
theorem bergmanWeightedEvalCLM_single (d K : ℕ) (rad : Fin d → ℝ) (z : Fin d → ℂ)
    (α : jetIndexSet (Fin d) K) (c : ℂ) :
    bergmanWeightedEvalCLM d K rad z (EuclideanSpace.single α c) =
      c / ((Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1) : ℝ) : ℂ) *
        polydiscMonomial α.1 z := by
  change evalJet K (jetCoeffsOfBergmanVec d K rad (EuclideanSpace.single α c)) z = _
  rw [evalJet_def, Finset.sum_eq_single α.1]
  · simp [jetCoeffsOfBergmanVec, α.2, EuclideanSpace.single]
  · intro β hβ hne
    have h0 : (EuclideanSpace.single α c).ofLp ⟨β, hβ⟩ = 0 := by
      simp [EuclideanSpace.single, show (⟨β, hβ⟩ : jetIndexSet (Fin d) K) ≠ α from
        fun h ↦ hne (congrArg Subtype.val h)]
    simp only [jetCoeffsOfBergmanVec, hβ, ↓reduceDIte, h0, zero_div, zero_mul]
  · intro hnot; exact absurd α.2 hnot

/-- **Genuine Hypothesis-Free Bergman & Petersson Evaluation Operator-Norm Theorem**:
for every `rad i > 0` and every point `z` in the open polydisc `‖z i‖ < rad i`:
1. `‖bergmanWeightedEvalCLM d K rad z‖ ≤ √(bergmanKernelDiag rad z)`;
2. when `1 ≤ K` and `z = 0`, `‖bergmanWeightedEvalCLM d K rad 0‖ = (∏ i, rad i)⁻¹`;
3. when `z ∈ InUnitBall`, `‖peterssonWeightedEvalCLM d K w rad z‖ ≤
   peterssonBallWeight w z * √(bergmanKernelDiag rad z)`. -/
theorem opNorm_bergman_and_petersson_evalCLM (d K : ℕ) (w : ℝ) {rad : Fin d → ℝ}
    (hrad : ∀ i, 0 < rad i) {z : Fin d → ℂ} (hz : ∀ i, ‖z i‖ < rad i) :
    ‖bergmanWeightedEvalCLM d K rad z‖ ≤ Real.sqrt (bergmanKernelDiag rad z) ∧
      (1 ≤ K → ‖bergmanWeightedEvalCLM d K rad 0‖ = (∏ i : Fin d, rad i)⁻¹) ∧
      (InUnitBall z →
        ‖peterssonWeightedEvalCLM d K w rad z‖ ≤
          peterssonBallWeight w z * Real.sqrt (bergmanKernelDiag rad z)) := by
  have hle_any : ∀ {y : Fin d → ℂ}, (∀ i, ‖y i‖ < rad i) →
      ‖bergmanWeightedEvalCLM d K rad y‖ ≤ Real.sqrt (bergmanKernelDiag rad y) :=
    fun {y} hy ↦ by
      have hker_nn : 0 ≤ bergmanKernelDiag rad y := by
        rw [bergmanKernelDiag_def]
        exact Finset.prod_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
      have hsq := norm_evalJet_sq_le_bergmanKernelDiag K hrad hy
        (jetCoeffsOfBergmanVec d K rad u)
      rw [serreTateJetNormSq_jetCoeffsOfBergmanVec d K hrad u] at hsq
      change ‖evalJet K (jetCoeffsOfBergmanVec d K rad u) y‖ ≤ _
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hker_nn] using
        Real.sqrt_le_sqrt hsq
  have hle := hle_any hz
  refine ⟨hle, fun hK ↦ ?_, fun hball ↦ ?_⟩
  · have hker0 : bergmanKernelDiag rad (0 : Fin d → ℂ) =
        ((∏ i : Fin d, rad i)⁻¹) ^ 2 := by
      rw [bergmanKernelDiag_def, inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero]; field_simp [(hrad i).ne']
    have hprod_pos : 0 < ∏ i : Fin d, rad i := Finset.prod_pos fun i _ ↦ hrad i
    have hup : ‖bergmanWeightedEvalCLM d K rad 0‖ ≤ (∏ i : Fin d, rad i)⁻¹ := by
      have h0 := hle_any (y := 0) (fun i ↦ by simp [hrad i])
      rwa [hker0, Real.sqrt_sq (inv_nonneg.mpr hprod_pos.le)] at h0
    have hmem0 : (0 : Fin d → ℕ) ∈ jetIndexSet (Fin d) K := by
      rw [mem_jetIndexSet_iff]; simpa using (by omega : 0 < K)
    let e₀ : EuclideanSpace ℂ (jetIndexSet (Fin d) K) :=
      EuclideanSpace.single ⟨0, hmem0⟩ (1 : ℂ)
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq := euclideanSpace_single_norm_sq (⟨0, hmem0⟩ : jetIndexSet (Fin d) K) (1 : ℂ)
      rw [norm_one, one_pow] at hsq; nlinarith [norm_nonneg e₀]
    have hwt0 : bergmanMonomialWeight rad (fun _ ↦ 1) (0 : Fin d → ℕ) =
        (∏ i : Fin d, rad i) ^ 2 := by
      rw [bergmanMonomialWeight_def, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    have heval0 : ‖bergmanWeightedEvalCLM d K rad 0 e₀‖ = (∏ i : Fin d, rad i)⁻¹ := by
      rw [bergmanWeightedEvalCLM_single, hwt0, Real.sqrt_sq hprod_pos.le, polydiscMonomial_def]
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_div, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hprod_pos.le]
    exact le_antisymm hup (by have h := (bergmanWeightedEvalCLM d K rad 0).le_opNorm e₀
                              rwa [heval0, he₀_norm, mul_one] at h)
  · have hpet_pos : 0 < peterssonBallWeight w z :=
      (ball_petersson_bergman_pos_and_bounds w (one_sub_ballNormSq_pos hball)).2.1
    rw [peterssonWeightedEvalCLM, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpet_pos.le]
    exact mul_le_mul_of_nonneg_left hle hpet_pos.le

/-- Concrete bounded linear Taylor-coefficient extraction operator `u ↦ c_α` on the
Bergman-orthonormalized jet Hilbert space `EuclideanSpace ℂ (jetIndexSet (Fin d) K)`. -/
@[expose] def bergmanTaylorCoeffCLM (d K : ℕ) (rad : Fin d → ℝ) (α : jetIndexSet (Fin d) K) :
    EuclideanSpace ℂ (jetIndexSet (Fin d) K) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ jetCoeffsOfBergmanVec d K rad u α.1
      map_add' := fun u v ↦ by
        simp only [jetCoeffsOfBergmanVec, α.2, ↓reduceDIte, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        simp only [jetCoeffsOfBergmanVec, α.2, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }

/-- **Exact Bergman-to-Taylor-Coefficient Operator-Norm Formula**: for `rad i > 0` and
`α ∈ jetIndexSet (Fin d) K` (`w_α := bergmanMonomialWeight rad 1 α`), `‖bergmanTaylorCoeffCLM‖ =
1 / √w_α` and `‖α! • bergmanTaylorCoeffCLM‖ = α! / √w_α`. -/
theorem opNorm_bergmanTaylorCoeffCLM_eq (d K : ℕ) {rad : Fin d → ℝ} (hrad : ∀ i, 0 < rad i)
    (α : jetIndexSet (Fin d) K) :
    ‖bergmanTaylorCoeffCLM d K rad α‖ =
        (Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1))⁻¹ ∧
      ‖((multiFactorial α.1 : ℕ) : ℂ) • bergmanTaylorCoeffCLM d K rad α‖ =
        (multiFactorial α.1 : ℝ) / Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1) := by
  have hw_pos := bergmanMonomialWeight_pos hrad (fun _ ↦ zero_lt_one) α.1
  have hsq_pos : 0 < Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1) :=
    Real.sqrt_pos.mpr hw_pos
  have hup : ‖bergmanTaylorCoeffCLM d K rad α‖ ≤
      (Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hsq_pos.le) fun u ↦ ?_
    change ‖jetCoeffsOfBergmanVec d K rad u α.1‖ ≤ _
    simp only [jetCoeffsOfBergmanVec, α.2, ↓reduceDIte]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsq_pos.le)
    have hsq : ‖u.ofLp α‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun i ↦ ‖u.ofLp i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  let eα : EuclideanSpace ℂ (jetIndexSet (Fin d) K) := EuclideanSpace.single α (1 : ℂ)
  have heα_norm : ‖eα‖ = 1 := by
    have hsq := euclideanSpace_single_norm_sq α (1 : ℂ)
    rw [norm_one, one_pow] at hsq; nlinarith [norm_nonneg eα]
  have heval : ‖bergmanTaylorCoeffCLM d K rad α eα‖ =
      (Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1))⁻¹ := by
    change ‖jetCoeffsOfBergmanVec d K rad eα α.1‖ = _
    have hval : eα.ofLp α = 1 := by simp [eα, EuclideanSpace.single]
    simp only [jetCoeffsOfBergmanVec, α.2, ↓reduceDIte, hval, one_div, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
  have heq : ‖bergmanTaylorCoeffCLM d K rad α‖ =
      (Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1))⁻¹ :=
    le_antisymm hup (by have h := (bergmanTaylorCoeffCLM d K rad α).le_opNorm eα
                        rwa [heval, heα_norm, mul_one] at h)
  exact ⟨heq, by rw [norm_smul, Complex.norm_natCast, heq, div_eq_mul_inv]⟩

/-- Taylor jet coefficient vector recovered from an orthonormalized Hardy $H^2$ polydisc
vector `u : EuclideanSpace ℂ (jetIndexSet (Fin d) K)`: `c_α = u_α / ∏_i rad_i^{α_i}`. -/
@[expose] def jetCoeffsOfHardyVec (d K : ℕ) (rad : Fin d → ℝ)
    (u : EuclideanSpace ℂ (jetIndexSet (Fin d) K)) : (Fin d → ℕ) → ℂ :=
  fun α ↦ if h : α ∈ jetIndexSet (Fin d) K then
    u.ofLp ⟨α, h⟩ / ((∏ i : Fin d, rad i ^ α i : ℝ) : ℂ) else 0

/-- Bounded linear order-`≥ m` Taylor tail evaluation operator on the Hardy $H^2$ polydisc
Hilbert space `EuclideanSpace ℂ (jetIndexSet (Fin d) K)`. -/
@[expose] def hardyTaylorTailCLM (d m K : ℕ) (rad : Fin d → ℝ) (z : Fin d → ℂ) :
    EuclideanSpace ℂ (jetIndexSet (Fin d) K) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ taylorJetTail d m K (jetCoeffsOfHardyVec d K rad u) z
      map_add' := fun u v ↦ by
        simp only [taylorJetTail_def, jetCoeffsOfHardyVec]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ hα ↦ by
          have hmem : _ ∈ jetIndexSet (Fin d) K :=
            mem_jetIndexSet_iff.mpr (mem_ballMultiIndices_iff.mp (Finset.mem_filter.mp hα).1)
          simp only [hmem, ↓reduceDIte, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        simp only [taylorJetTail_def, jetCoeffsOfHardyVec, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ hα ↦ by
          have hmem : _ ∈ jetIndexSet (Fin d) K :=
            mem_jetIndexSet_iff.mpr (mem_ballMultiIndices_iff.mp (Finset.mem_filter.mp hα).1)
          simp only [hmem, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]; ring }

/-- **Genuine Hypothesis-Free Hardy-to-Polydisc Taylor-Tail Operator-Norm Contraction Theorem**:
for `rad i > 0`, `θ ∈ [0, 1]`, `η ∈ [0, 1)`, and `z` in the closed polydisc of radii
`θ * (η * rad i)`, `‖hardyTaylorTailCLM d m K rad z‖` is at most
`θ ^ m * √(polydiscSzegoDiag rad (fun i ↦ η * rad i))`. -/
theorem opNorm_hardyTaylorTailCLM_le (d m K : ℕ) {θ η : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) {rad : Fin d → ℝ} (hrad : ∀ i, 0 < rad i)
    {z : Fin d → ℂ} (hz : InClosedPolydisc (fun i ↦ θ * (η * rad i)) z) :
    ‖hardyTaylorTailCLM d m K rad z‖ ≤
      θ ^ m * Real.sqrt (polydiscSzegoDiag rad (fun i ↦ η * rad i)) := by
  have hsz_nn : 0 ≤ polydiscSzegoDiag rad (fun i ↦ η * rad i) := by
    rw [polydiscSzegoDiag_def]
    refine Finset.prod_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) ?_
    have hlt : η * rad i < rad i := mul_lt_of_lt_one_left (hrad i) hη1
    nlinarith [hrad i, mul_nonneg hη0 (hrad i).le]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have htail := norm_taylorJetTail_le d m K hθ0 hθ1 (fun i ↦ mul_nonneg hη0 (hrad i).le) hz
    (jetCoeffsOfHardyVec d K rad u)
  have hsz := taylorJetSupBound_sq_le_szego_mul_l2 d K (rad := rad) (ρ := fun i ↦ η * rad i)
    (fun i ↦ mul_nonneg hη0 (hrad i).le) (fun i ↦ by nlinarith [hrad i])
    (jetCoeffsOfHardyVec d K rad u)
  have hl2 : taylorJetL2NormSq d K rad (jetCoeffsOfHardyVec d K rad u) = ‖u‖ ^ 2 := by
    rw [taylorJetL2NormSq_def, PiLp.norm_sq_eq_of_L2]
    have hset : ballMultiIndices d K = jetIndexSet (Fin d) K := by
      ext α; rw [mem_ballMultiIndices_iff, mem_jetIndexSet_iff]
    rw [hset, ← Finset.sum_coe_sort (jetIndexSet (Fin d) K)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hp_pos : 0 < ∏ i : Fin d, rad i ^ α.1 i :=
      Finset.prod_pos fun i _ ↦ pow_pos (hrad i) _
    have hpow2 : ∏ i : Fin d, rad i ^ (2 * α.1 i) = (∏ i : Fin d, rad i ^ α.1 i) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
    simp only [jetCoeffsOfHardyVec, α.2, ↓reduceDIte, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hp_pos.le, div_pow, hpow2]; field_simp [hp_pos.ne']
  rw [hl2] at hsz
  have hsup_le : taylorJetSupBound d K (fun i ↦ η * rad i) (jetCoeffsOfHardyVec d K rad u) ≤
      Real.sqrt (polydiscSzegoDiag rad (fun i ↦ η * rad i)) * ‖u‖ := by
    have hnn := taylorJetSupBound_nonneg d K (fun i ↦ mul_nonneg hη0 (hrad i).le)
      (jetCoeffsOfHardyVec d K rad u)
    simpa only [Real.sqrt_sq hnn, Real.sqrt_mul hsz_nn, Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt hsz
  exact htail.trans (by nlinarith [mul_le_mul_of_nonneg_left hsup_le (pow_nonneg hθ0 m)])

/-- **Hypothesis-Free Logarithmic Petersson–Bergman Evaluation and Stirling Taylor-Derivative
Bounds**: directly from `opNorm_bergman_and_petersson_evalCLM`, `opNorm_bergmanTaylorCoeffCLM_eq`,
and `log_multiFactorial_stirling_bounds` (with zero assumed norm inequalities!). -/
theorem log_peterssonEval_and_stirling_taylorCoeff_bounds (d K : ℕ) (w : ℝ)
    {rad : Fin d → ℝ} (hrad : ∀ i, 0 < rad i) {z : Fin d → ℂ}
    (hz : ∀ i, ‖z i‖ < rad i) (hball : InUnitBall z) :
    (∀ u : EuclideanSpace ℂ (jetIndexSet (Fin d) K),
      peterssonWeightedEvalCLM d K w rad z u ≠ 0 → u ≠ 0 →
      Real.log (‖peterssonWeightedEvalCLM d K w rad z u‖ / ‖u‖) ≤
        -peterssonBergmanLogRatio w z + Real.log (bergmanKernelDiag rad z) / 2) ∧
    (∀ (α : jetIndexSet (Fin d) K) (u : EuclideanSpace ℂ (jetIndexSet (Fin d) K)),
      bergmanTaylorCoeffCLM d K rad α u ≠ 0 → u ≠ 0 →
      Real.log (‖((multiFactorial α.1 : ℕ) : ℂ) *
          bergmanTaylorCoeffCLM d K rad α u‖ / ‖u‖) ≤
        ∑ i : Fin d, (((α.1 i : ℝ) * Real.log (α.1 i : ℝ) - (α.1 i : ℝ)) +
          2 * (1 + Real.log (1 + (α.1 i : ℝ))) +
          Real.log ((α.1 i : ℝ) + 1) / 2 - ((α.1 i : ℝ) + 1) * Real.log (rad i))) := by
  have hgap_pos : 0 < ballBoundaryGap z := one_sub_ballNormSq_pos hball
  have hpet_pos : 0 < peterssonBallWeight w z :=
    (ball_petersson_bergman_pos_and_bounds w hgap_pos).2.1
  have hker_pos : 0 < bergmanKernelDiag rad z := by
    rw [bergmanKernelDiag_def]
    refine Finset.prod_pos fun i _ ↦ div_pos (sq_pos_of_pos (hrad i)) (sq_pos_of_pos ?_)
    nlinarith [hz i, norm_nonneg (z i), hrad i]
  have hop_pet := (opNorm_bergman_and_petersson_evalCLM d K w hrad hz).2.2 hball
  refine ⟨fun u hTu hu ↦ ?_, fun α u hcu hu ↦ ?_⟩
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hdiv_le : ‖peterssonWeightedEvalCLM d K w rad z u‖ / ‖u‖ ≤
        peterssonBallWeight w z * Real.sqrt (bergmanKernelDiag rad z) := by
      rw [div_le_iff₀ hu_pos]
      exact ((peterssonWeightedEvalCLM d K w rad z).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hop_pet hu_pos.le)
    have hlg := Real.log_le_log (div_pos (norm_pos_iff.mpr hTu) hu_pos) hdiv_le
    rw [Real.log_mul hpet_pos.ne' (Real.sqrt_pos.mpr hker_pos).ne',
      Real.log_sqrt hker_pos.le] at hlg
    have hlog_pet : Real.log (peterssonBallWeight w z) = -peterssonBergmanLogRatio w z := by
      change Real.log (ballBoundaryGap z ^ (w / 2)) = -(-(w / 2) * Real.log (ballBoundaryGap z))
      rw [Real.log_rpow hgap_pos]; ring
    linarith
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmf_pos : (0 : ℝ) < (multiFactorial α.1 : ℝ) :=
      Nat.cast_pos.mpr (multiFactorial_pos α.1)
    have hnum_pos : 0 <
        ‖((multiFactorial α.1 : ℕ) : ℂ) * bergmanTaylorCoeffCLM d K rad α u‖ :=
      norm_pos_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (multiFactorial_pos α.1).ne') hcu)
    have hw_pos : 0 < bergmanMonomialWeight rad (fun _ ↦ 1) α.1 :=
      bergmanMonomialWeight_pos hrad (fun _ ↦ zero_lt_one) α.1
    have hsq_pos : 0 < Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1) :=
      Real.sqrt_pos.mpr hw_pos
    have hdiv_le : ‖((multiFactorial α.1 : ℕ) : ℂ) *
          bergmanTaylorCoeffCLM d K rad α u‖ / ‖u‖ ≤
        (multiFactorial α.1 : ℝ) / Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α.1) := by
      rw [div_le_iff₀ hu_pos, ← (opNorm_bergmanTaylorCoeffCLM_eq d K hrad α).2]
      exact (((multiFactorial α.1 : ℕ) : ℂ) • bergmanTaylorCoeffCLM d K rad α).le_opNorm u
    have hlg := Real.log_le_log (div_pos hnum_pos hu_pos) hdiv_le
    rw [Real.log_div hmf_pos.ne' hsq_pos.ne', Real.log_sqrt hw_pos.le] at hlg
    have hlog_wt : Real.log (bergmanMonomialWeight rad (fun _ ↦ 1) α.1) =
        ∑ i : Fin d, (2 * ((α.1 i : ℝ) + 1) * Real.log (rad i) -
          Real.log ((α.1 i : ℝ) + 1)) := by
      rw [bergmanMonomialWeight_def, Real.log_prod fun i _ ↦
        (div_pos (by simpa using pow_pos (hrad i) (2 * α.1 i + 2)) (by positivity)).ne']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow_pos : (0 : ℝ) < rad i ^ (2 * α.1 i + 2) := pow_pos (hrad i) _
      rw [Real.log_div hpow_pos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hstir := (log_multiFactorial_stirling_bounds α.1).2
    rw [hlog_wt, Finset.sum_div] at hlg
    have hdiff : ∑ i : Fin d, (((α.1 i : ℝ) * Real.log (α.1 i : ℝ) - (α.1 i : ℝ)) +
          2 * (1 + Real.log (1 + (α.1 i : ℝ)))) -
        ∑ i : Fin d, (2 * ((α.1 i : ℝ) + 1) * Real.log (rad i) -
          Real.log ((α.1 i : ℝ) + 1)) / 2 =
        ∑ i : Fin d, (((α.1 i : ℝ) * Real.log (α.1 i : ℝ) - (α.1 i : ℝ)) +
          2 * (1 + Real.log (1 + (α.1 i : ℝ))) +
          Real.log ((α.1 i : ℝ) + 1) / 2 - ((α.1 i : ℝ) + 1) * Real.log (rad i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

/-- **Hypothesis-Free CLM-Driven Archimedean Frobenius & Metrized Operator-Norm Bound**:
for any number field `K`, rank `1 ≤ d_sec`, finite nonempty target `ι_tgt`, and injective
`Φ : ArakelovEvalHom K (Fin d_sec) ι_tgt` whose frame matrix at every infinite place `v` of `K` is
realized by `peterssonWeightedEvalCLM d_ball K_jet w rad (z j) (u v i)` at interior ball points
`z j ∈ InUnitBall` inside the polydisc `‖z j a‖ < rad a` (`rad a > 0`):
1. Every logarithmic argument is strictly positive: `0 < ∑ j, w_Pet(w, z j)^2 * K_Berg(rad, z j)`
   and `∀ v, 0 < ∑ i, ‖u v i‖ ^ 2`;
2. `Φ.refArchLogNorm` (and therefore `Φ.finValuation` by the product formula) is bounded above
   without any assumed archimedean bound by
   `([K : ℚ] / 2) * log (∑ j, w_Pet(w, z j)^2 * K_Berg(rad, z j)) +
     ∑ v, (v.mult / 2) * log (∑ i, ‖u v i‖ ^ 2)`;
3. `Φ.metrizedArchLogNorm` satisfies the same bound shifted by `Φ.src.topSlope - Φ.tgt.topSlope`.
-/
theorem refArchLogNorm_le_of_peterssonWeightedEvalCLM {K ι_tgt : Type*} [Field K] [NumberField K]
    [Fintype ι_tgt] [LinearOrder ι_tgt] [Nonempty ι_tgt] {d_sec d_ball K_jet : ℕ}
    (hd : 1 ≤ d_sec) (w : ℝ) {rad : Fin d_ball → ℝ} (hrad : ∀ a, 0 < rad a)
    {z : ι_tgt → Fin d_ball → ℂ} (hz_poly : ∀ j a, ‖z j a‖ < rad a)
    (hz_ball : ∀ j, InUnitBall (z j))
    (Φ : ArakelovEvalHom K (Fin d_sec) ι_tgt) (hinj : Function.Injective Φ.toLinearMap)
    (u : NumberField.InfinitePlace K → Fin d_sec →
      EuclideanSpace ℂ (jetIndexSet (Fin d_ball) K_jet))
    (hrep : ∀ (v : NumberField.InfinitePlace K) (j : ι_tgt) (i : Fin d_sec),
      v.embedding (Φ.frameMatrix j i) =
        peterssonWeightedEvalCLM d_ball K_jet w rad (z j) (u v i)) :
    let _ : Nonempty (Fin d_sec) := ⟨⟨0, hd⟩⟩
    let kerSum : ℝ :=
      ∑ j : ι_tgt, peterssonBallWeight w (z j) ^ 2 * bergmanKernelDiag rad (z j)
    let archBound : ℝ :=
      ((Module.finrank ℚ K : ℝ) / 2) * Real.log kerSum +
        ∑ v : NumberField.InfinitePlace K,
          ((v.mult : ℝ) / 2) * Real.log (∑ i : Fin d_sec, ‖u v i‖ ^ 2)
    (0 < kerSum ∧ ∀ v : NumberField.InfinitePlace K, 0 < ∑ i : Fin d_sec, ‖u v i‖ ^ 2) ∧
      Φ.refArchLogNorm ≤ archBound ∧
      Φ.metrizedArchLogNorm ≤ archBound + Φ.src.topSlope - Φ.tgt.topSlope ∧
      Φ.finValuation ≤ archBound := by
  dsimp only; let _ : Nonempty (Fin d_sec) := ⟨⟨0, hd⟩⟩
  set kerSum : ℝ := ∑ j : ι_tgt, peterssonBallWeight w (z j) ^ 2 * bergmanKernelDiag rad (z j)
  have hkerSum_pos : 0 < kerSum := Finset.sum_pos (fun j _ ↦ mul_pos
      (sq_pos_of_pos
        (ball_petersson_bergman_pos_and_bounds w (one_sub_ballNormSq_pos (hz_ball j))).2.1)
      (by rw [bergmanKernelDiag_def]; exact Finset.prod_pos fun a _ ↦ div_pos
            (sq_pos_of_pos (hrad a))
            (sq_pos_of_pos (by nlinarith [hz_poly j a, norm_nonneg (z j a), hrad a]))))
    Finset.univ_nonempty
  have hne_mat := Φ.frameMatrix_ne_zero_of_injective hinj
  have hmat_pos : ∀ v : NumberField.InfinitePlace K,
      0 < ∑ q : ι_tgt × Fin d_sec,
        ‖v.embedding (Φ.frameMatrix q.1 q.2)‖ ^ 2 := fun v ↦ by
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hne_mat
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (by
      rwa [ne_eq, map_eq_zero_iff _ v.embedding.injective])))
      (Finset.single_le_sum (f := fun q : ι_tgt × Fin d_sec ↦
        ‖v.embedding (Φ.frameMatrix q.1 q.2)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q₀))
  have hmat_le : ∀ v : NumberField.InfinitePlace K,
      ∑ q : ι_tgt × Fin d_sec, ‖v.embedding (Φ.frameMatrix q.1 q.2)‖ ^ 2 ≤
        kerSum * ∑ i : Fin d_sec, ‖u v i‖ ^ 2 := fun v ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hop :=
      (opNorm_bergman_and_petersson_evalCLM d_ball K_jet w hrad (hz_poly j)).2.2 (hz_ball j)
    have hker_nn : 0 ≤ bergmanKernelDiag rad (z j) := by
      rw [bergmanKernelDiag_def]
      exact Finset.prod_nonneg fun a _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnorm_le : ‖v.embedding (Φ.frameMatrix j i)‖ ≤
        peterssonBallWeight w (z j) * Real.sqrt (bergmanKernelDiag rad (z j)) * ‖u v i‖ := by
      rw [hrep v j i]
      exact ((peterssonWeightedEvalCLM d_ball K_jet w rad (z j)).le_opNorm (u v i)).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    simpa only [mul_pow, Real.sq_sqrt hker_nn] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hu_pos : ∀ v : NumberField.InfinitePlace K,
      0 < ∑ i : Fin d_sec, ‖u v i‖ ^ 2 := fun v ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hkerSum_pos.le hle)
      (lt_of_lt_of_le (hmat_pos v) (hmat_le v))
  have href_eq : Φ.refArchLogNorm = ∑ v : NumberField.InfinitePlace K, ((v.mult : ℝ) / 2) *
      Real.log (∑ q : ι_tgt × Fin d_sec, ‖v.embedding (Φ.frameMatrix q.1 q.2)‖ ^ 2) := by
    change ∑ v : NumberField.InfinitePlace K, ((v.mult : ℝ) / 2) *
        Real.log (@Finset.sum (ι_tgt × Fin d_sec) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
          (fun q ↦ ‖v.embedding (Φ.frameMatrix q.1 q.2)‖ ^ 2)) = _
    congr 1; ext v; congr 2
    rw [Subsingleton.elim (Fintype.ofFinite (ι_tgt × Fin d_sec)) inferInstance]
  have href_le : Φ.refArchLogNorm ≤ ((Module.finrank ℚ K : ℝ) / 2) * Real.log kerSum +
      ∑ v : NumberField.InfinitePlace K,
        ((v.mult : ℝ) / 2) * Real.log (∑ i : Fin d_sec, ‖u v i‖ ^ 2) := by
    rw [href_eq]
    calc _ ≤ ∑ v : NumberField.InfinitePlace K,
            ((v.mult : ℝ) / 2) * Real.log (kerSum * ∑ i : Fin d_sec, ‖u v i‖ ^ 2) :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (Real.log_le_log (hmat_pos v) (hmat_le v)) (by positivity)
      _ = ∑ v : NumberField.InfinitePlace K, (((v.mult : ℝ) / 2) * Real.log kerSum +
            ((v.mult : ℝ) / 2) * Real.log (∑ i : Fin d_sec, ‖u v i‖ ^ 2)) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Real.log_mul hkerSum_pos.ne' (hu_pos v).ne', mul_add]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
            NumberField.InfinitePlace.sum_mult_eq]
  have hsplit := Φ.refArakelovLogHeight_eq_refArchLogNorm_sub_finValuation hne_mat
  have hcov := Φ.finValuation_sub_metrizedArchLogNorm_eq hne_mat
  have hslope : Φ.slopeDiff = Φ.tgt.topSlope - Φ.src.topSlope := rfl
  have hnn := Φ.refArakelovLogHeight_nonneg
  exact ⟨⟨hkerSum_pos, hu_pos⟩, href_le, by linarith, by linarith⟩


end BergmanJetOperatorNorms

/-! ### 3. Drop-One-Hypothesis Sharpness and Private Non-Vacuity Witness -/

section SharpnessAndWitness

/-- **Sharpness (Boundary Bergman Blowup and Positive-Weight Petersson Decay)**:
1. For any `R > 0` and `M : ℝ`, there exists `z : Fin 1 → ℂ` with `‖z 0‖ < R` and
   `M < bergmanKernelDiag (fun _ ↦ R) z`;
2. On `0 < ‖z 0‖ < 1`, `0 < w` gives `peterssonBallWeight w z < 1`, while `w = 0` gives `1`. -/
theorem sharpness_bergman_boundary_blowup_and_weight_decay {R : ℝ} (hR : 0 < R) (M : ℝ) :
    (∃ z : Fin 1 → ℂ, ‖z 0‖ < R ∧ M < bergmanKernelDiag (fun _ ↦ R) z) ∧
      (∀ {w : ℝ} {z : Fin 1 → ℂ}, 0 < w → 0 < ‖z 0‖ → ‖z 0‖ < 1 →
        peterssonBallWeight w z < 1 ∧ peterssonBallWeight 0 z = 1) := by
  refine ⟨?_, fun {w z} hw h0 h1 ↦ ?_⟩
  · set B : ℝ := max 1 (|M| + 1)
    have hB1 : 1 ≤ B := le_max_left _ _; have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    set ε : ℝ := min (R / 2) (1 / (2 * B))
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    set r : ℝ := R - ε
    have hr_pos : 0 < r := sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨fun _ ↦ (r : ℂ),
      by simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, show r < R by linarith], ?_⟩
    rw [bergmanKernelDiag_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hdiff_pos : 0 < R ^ 2 - r ^ 2 := by nlinarith
    have hdiff_le : R ^ 2 - r ^ 2 ≤ R / B := by
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right (R / 2) (1 / (2 * B))) (by positivity : 0 ≤ 2 * R)
      have h2 : 2 * R * (1 / (2 * B)) = R / B := by field_simp [hB_pos.ne']
      nlinarith
    have hBsq_le : B ^ 2 ≤ R ^ 2 / (R ^ 2 - r ^ 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hdiff_pos)]
      have hsq : (R ^ 2 - r ^ 2) ^ 2 ≤ R ^ 2 / B ^ 2 := by
        simpa only [div_pow] using pow_le_pow_left₀ hdiff_pos.le hdiff_le 2
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg B)
      have h2 : B ^ 2 * (R ^ 2 / B ^ 2) = R ^ 2 := by field_simp [hB_pos.ne']
      linarith
    have hMB : M < B := lt_of_le_of_lt (le_abs_self M)
      (lt_of_lt_of_le (by linarith : |M| < |M| + 1) (le_max_right _ _))
    nlinarith
  · exact ⟨Real.rpow_lt_one (by change 0 ≤ 1 - ∑ i : Fin 1, ‖z i‖ ^ 2; simp; nlinarith)
      (by change 1 - ∑ i : Fin 1, ‖z i‖ ^ 2 < 1; simp; nlinarith) (by positivity),
      peterssonBallWeight_weight_zero z⟩

/-- Private `0`-binder witness: exact Bergman, Petersson, Taylor-coefficient, and Hardy-tail
CLM operator norms at `(d, K, w, rad) = (2, 3, 2, (1/2, 1/2))`, plus direct invocation of
`refArchLogNorm_le_of_peterssonWeightedEvalCLM` on `![![1, 0], ![1, 1]]` at `0` and `(1/4, 0)`. -/
private example :
    let rad : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let α₁ : jetIndexSet (Fin 2) 3 := ⟨![1, 0], by rw [mem_jetIndexSet_iff]; decide⟩
    let z₁ : Fin 2 → ℂ := ![((1 / 8 : ℝ) : ℂ), 0]
    let M : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![1, 1]]
    let Φ : ArakelovEvalHom ℚ (Fin 2) (Fin 2) :=
      ArakelovEvalHom.mk (HermitianArakelovBundle.trivial ℚ (Fin 2))
        (HermitianArakelovBundle.trivial ℚ (Fin 2)) (Matrix.toLin' M)
    ‖bergmanWeightedEvalCLM 2 3 rad 0‖ = 4 ∧
      ‖peterssonWeightedEvalCLM 2 3 2 rad 0‖ ≤ 4 ∧
      ‖bergmanTaylorCoeffCLM 2 3 rad α₁‖ = 8 * Real.sqrt 2 ∧
      ‖hardyTaylorTailCLM 2 2 3 rad z₁‖ ≤ 1 / 3 ∧
      Φ.refArchLogNorm ≤
        (1 / 2 : ℝ) * Real.log (16 + 256 / 9) + (1 / 2 : ℝ) * Real.log (3 / 16) := by
  intro rad α₁ z₁ M Φ
  have hrad : ∀ i : Fin 2, 0 < rad i := fun _ ↦ by norm_num [rad]
  have hop0 := opNorm_bergman_and_petersson_evalCLM 2 3 2 hrad (z := 0) (by simpa using hrad)
  have hker0 : bergmanKernelDiag rad 0 = 16 := by
    rw [bergmanKernelDiag_def, Fin.prod_univ_two]; norm_num [rad]
  have hwt1 : bergmanMonomialWeight rad (fun _ ↦ 1) α₁.1 = 1 / 128 := by
    rw [bergmanMonomialWeight_def, Fin.prod_univ_two]; simp [α₁, rad]; norm_num
  have hmem0 : (0 : Fin 2 → ℕ) ∈ jetIndexSet (Fin 2) 3 := by rw [mem_jetIndexSet_iff]; decide
  let u₀ := EuclideanSpace.single (𝕜 := ℂ) (⟨0, hmem0⟩ : jetIndexSet (Fin 2) 3) ((1 / 4 : ℝ) : ℂ)
  let u₁ := EuclideanSpace.single (𝕜 := ℂ) α₁ ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)
  let z_pts : Fin 2 → Fin 2 → ℂ := ![0, ![((1 / 4 : ℝ) : ℂ), 0]]
  have hfr : (HermitianArakelovBundle.trivial ℚ (Fin 2)).frame = LinearEquiv.refl ℚ _ := rfl
  have hmat : ∀ j i : Fin 2, Φ.frameMatrix j i = M j i := fun j i ↦ by
    have hmv := congrFun (Φ.frameMatrix_mulVec (Pi.single i (1 : ℚ))) j
    simpa [Φ, hfr, Matrix.mulVec_single_one] using hmv
  have hinj : Function.Injective Φ.toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro x hx; have hx' : M *ᵥ x = 0 := hx
    have h0 : x 0 = 0 := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx' 0
    have h1 : x 0 + x 1 = 0 := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx' 1
    ext i; fin_cases i <;> [exact h0; (dsimp; linarith)]
  have heval_u0 : ∀ z : Fin 2 → ℂ, bergmanWeightedEvalCLM 2 3 rad z u₀ = 1 := fun z ↦ by
    rw [bergmanWeightedEvalCLM_single,
      show bergmanMonomialWeight rad (fun _ ↦ 1) 0 = (1 / 4 : ℝ) ^ 2 by
        rw [bergmanMonomialWeight_def, Fin.prod_univ_two]; norm_num [rad],
      Real.sqrt_sq (by norm_num)]; simp [polydiscMonomial_def]
  have heval_u1 : ∀ z : Fin 2 → ℂ, bergmanWeightedEvalCLM 2 3 rad z u₁ = 4 * z 0 :=
    fun z ↦ by
      rw [bergmanWeightedEvalCLM_single,
        show Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α₁.1) = 1 / (8 * Real.sqrt 2) by
          rw [hwt1, Real.sqrt_div zero_le_one, Real.sqrt_one,
            show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)],
        ← Complex.ofReal_div,
        show (1 / (2 * Real.sqrt 2) : ℝ) / (1 / (8 * Real.sqrt 2)) = 4 by
          have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          field_simp [hs]; norm_num]
      simp [polydiscMonomial_def, Fin.prod_univ_two, α₁]
  have hclm := (refArchLogNorm_le_of_peterssonWeightedEvalCLM (K := ℚ) (d_sec := 2) (d_ball := 2)
    (K_jet := 3) (by decide) 0 hrad (z := z_pts)
    (fun j a ↦ by fin_cases j <;> fin_cases a <;> simp [z_pts, rad]; norm_num)
    (fun j ↦ by
      fin_cases j
      · exact inUnitBall_zero 2
      · change ballNormSq ![((1 / 4 : ℝ) : ℂ), 0] < 1
        rw [ballNormSq_def, Fin.sum_univ_two]; simp; norm_num)
    Φ hinj (fun _ i ↦ if i = 0 then u₀ else u₁) (fun v j i ↦ by
      rw [hmat j i, peterssonWeightedEvalCLM_weight_zero]
      fin_cases j <;> fin_cases i <;> simp [M, z_pts, heval_u0, heval_u1])).2.1
  have hkerSum : ∑ j : Fin 2, peterssonBallWeight 0 (z_pts j) ^ 2 *
      bergmanKernelDiag rad (z_pts j) = 16 + 256 / 9 := by
    rw [Fin.sum_univ_two]
    simp only [z_pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      peterssonBallWeight_weight_zero, hker0, one_pow, one_mul]
    rw [show bergmanKernelDiag rad ![((1 / 4 : ℝ) : ℂ), 0] = 256 / 9 by
      rw [bergmanKernelDiag_def, Fin.prod_univ_two]; simp [rad]; norm_num]
  have hu_norm : ∑ i : Fin 2, ‖if i = (0 : Fin 2) then u₀ else u₁‖ ^ 2 = 3 / 16 := by
    rw [Fin.sum_univ_two]; change ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 3 / 16
    rw [show ‖u₀‖ ^ 2 = 1 / 16 by
        rw [euclideanSpace_single_norm_sq, Complex.norm_real]; norm_num,
      show ‖u₁‖ ^ 2 = 1 / 8 by
        rw [euclideanSpace_single_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          one_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num]
    norm_num
  have hsum_v : ∑ v : NumberField.InfinitePlace ℚ, ((v.mult : ℝ) / 2) *
      Real.log (∑ i : Fin 2, ‖if i = (0 : Fin 2) then u₀ else u₁‖ ^ 2) =
      (1 / 2 : ℝ) * Real.log (3 / 16) := by
    simp_rw [hu_norm, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
      NumberField.InfinitePlace.sum_mult_eq, Module.finrank_self ℚ]; norm_num
  rw [hkerSum, hsum_v, Module.finrank_self ℚ, Nat.cast_one] at hclm
  refine ⟨(hop0.2.1 (by omega)).trans (by rw [Fin.prod_univ_two]; norm_num [rad]),
    by have hle := hop0.2.2 (inUnitBall_zero 2)
       rwa [peterssonBallWeight_zero, one_mul, hker0, show (16 : ℝ) = 4 ^ 2 by norm_num,
         Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at hle,
    by rw [(opNorm_bergmanTaylorCoeffCLM_eq 2 3 hrad α₁).1, hwt1, Real.sqrt_div zero_le_one,
         Real.sqrt_one, one_div, inv_inv, show (128 : ℝ) = 8 ^ 2 * 2 by norm_num,
         Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)],
    ?_, hclm⟩
  have htail := opNorm_hardyTaylorTailCLM_le 2 2 3 (θ := 1 / 2) (η := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrad (z := z₁)
    (fun i ↦ by fin_cases i <;> simp [z₁, rad]; norm_num)
  rw [show polydiscSzegoDiag rad (fun i ↦ (1 / 2 : ℝ) * rad i) = (4 / 3 : ℝ) ^ 2 by
    rw [polydiscSzegoDiag_def, Fin.prod_univ_two]; norm_num [rad],
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)] at htail; linarith

end SharpnessAndWitness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.IntegralHodgeBundle
