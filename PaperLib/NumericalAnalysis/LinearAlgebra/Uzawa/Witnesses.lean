module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Uzawa.Exact
public import PaperLib.NumericalAnalysis.LinearAlgebra.Uzawa.Inexact

import PaperLib.NumericalAnalysis.LinearAlgebra.Uzawa.BlockGradient

/-!
# Uzawa and Double Ritz Non-Vacuity and Sharpness Witnesses

Domain-authentic positive and negative witnesses for minimal-residual mixed saddle-point systems
and the exact, doubly-inexact, and one-step block-gradient Double Ritz iterative methods:

1. **Coupled non-symmetric Petrov–Galerkin witness**: `coupledInfSupWitness` on
   `EuclideanSpace ℝ (Fin 2)` given by `(x, y) ↦ x 0 * y 0 + x 0 * y 1 + 2 * (x 1 * y 1)`,
   with explicit asymmetry (`coupledInfSupWitness_not_symm`), two-sided bounds `m = 1 / 2 < 3 = M`
   (`coupledInfSupWitness_isInfSupBounded`), adjoint nondegeneracy
   (`coupledInfSupWitness_isAdjointNondegenerate`), and joint non-vacuity convergence theorems
   showing `exactUzawaSeq`, `inexactUzawa`, and `blockGradientUzawa` converge to a nonzero
   solution `uStar`.
2. **Non-surjective mixed-residual witness (`rStar ≠ 0`)**: `nonSurjectiveInfSupWitness` on
   `U = ℝ`, `V = EuclideanSpace ℝ (Fin 2)` given by `(u, v) ↦ u * v 0` with `ℓ v = v 1`
   (pairing with `exists_isMixedResidualSaddlePoint_fst_ne_zero`), positive convergence of exact
   Uzawa and one-step block-gradient Double Ritz to `(rStar, uStar) = (e₁, 0)` with `rStar ≠ 0`,
   and the sharp negative witness `exists_not_tendsto_inexactUzawa_of_unshifted_residual_bound`
   showing that replacing `‖rExact k - rStar‖` by `‖rExact k‖` in doubly-inexact Uzawa fails
   when `rStar ≠ 0` (`uApprox k = 1 / 8 ≠ 0` for `k ≥ 1` despite `‖b.uzawaErrorOp 1‖ = 0` and
   `δ + ε * (1 + δ) = 9 / 16 < 1`).
3. **Boundary step-size sharpness witness at `τ = 2 / M ^ 2`**: on `diagInfSupWitness`
   (`m = 1`, `M = 2`, `τ = 2 / M ^ 2 = 1 / 2`, `ℓ = 0`, `u₀ = e₁`), closed-form oscillation
   `diagInfSupWitness.exactUzawaSeq 0 (1 / 2) e₁ k = ((-1 : ℝ) ^ k) • e₁`, constant unit error
   norm `1`, and non-convergence `¬ Filter.Tendsto ... (nhds 0)`.

## Main definitions

- `PaperLib.ContinuousLinearMap.coupledInfSupWitness`,
  `PaperLib.ContinuousLinearMap.nonSurjectiveInfSupWitness`.

## Main results

- `PaperLib.ContinuousLinearMap.coupledInfSupWitness_def`,
  `PaperLib.ContinuousLinearMap.coupledInfSupWitness_apply`,
  `PaperLib.ContinuousLinearMap.coupledInfSupWitness_not_symm`,
  `PaperLib.ContinuousLinearMap.coupledInfSupWitness_isInfSupBounded`,
  `PaperLib.ContinuousLinearMap.coupledInfSupWitness_isAdjointNondegenerate`,
  `PaperLib.ContinuousLinearMap.exactUzawa_coupledInfSupWitness_conv`,
  `PaperLib.ContinuousLinearMap.exists_inexactUzawa_coupledInfSupWitness`,
  `PaperLib.ContinuousLinearMap.exists_blockGradientUzawa_coupledInfSupWitness`,
  `PaperLib.ContinuousLinearMap.exists_coupledInfSupWitness_joint_conv`.
- `PaperLib.ContinuousLinearMap.nonSurjectiveInfSupWitness_def`,
  `PaperLib.ContinuousLinearMap.nonSurjectiveInfSupWitness_apply`,
  `PaperLib.ContinuousLinearMap.nonSurjectiveInfSupWitness_isInfSupBounded`,
  `PaperLib.ContinuousLinearMap.nonSurjectiveInfSupWitness_not_isAdjointNondegenerate`,
  `PaperLib.ContinuousLinearMap.exactUzawa_nonSurjectiveInfSupWitness_conv`,
  `PaperLib.ContinuousLinearMap.exists_blockGradientUzawa_nonSurjectiveInfSupWitness`,
  `PaperLib.ContinuousLinearMap.exists_not_tendsto_inexactUzawa_of_unshifted_residual_bound`.
- `PaperLib.ContinuousLinearMap.diagInfSupWitness_exactUzawaSeq_two_div_sq`,
  `PaperLib.ContinuousLinearMap.norm_diagInfSupWitness_exactUzawaSeq_two_div_sq_sub_zero`,
  `PaperLib.ContinuousLinearMap.not_tendsto_diagInfSupWitness_exactUzawaSeq_two_div_sq`.

## References

- J. H. Bramble, J. E. Pasciak, and A. T. Vassilev, *Analysis of the inexact Uzawa algorithm for
  saddle point problems*, SIAM J. Numer. Anal. 34 (1997), 1072--1092,
  `doi:10.1137/s0036142994273343`.
- H. C. Elman and G. H. Golub, *Inexact and preconditioned Uzawa algorithms for saddle point
  problems*, SIAM J. Numer. Anal. 31 (1994), 1645--1661, `doi:10.1137/0731085`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
- A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997,
  `doi:10.1137/1.9781611970937`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

private lemma e2_single_norm (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    fin_cases i <;> simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
    sq_nonneg (‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ - 1)]

private lemma e2_single_ne_zero (i : Fin 2) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) h0
  simp at h1

private lemma e2_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma e2_toDual_symm_eq_of_inner {φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))}
    {r : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ y : EuclideanSpace ℝ (Fin 2), r 0 * y 0 + r 1 * y 1 = φ y) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm φ = r := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, e2_inner_eq]
  exact (h y).symm

private lemma exists_inexactUzawa_seq_of_zero_res
    {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (u₀ : U) :
    ∃ (uApprox uMid : ℕ → U) (rExact rApprox : ℕ → V),
      uApprox 0 = u₀ ∧
      (∀ k, rExact k = (InnerProductSpace.toDual ℝ V).symm (ℓ - b (uApprox k))) ∧
      (∀ k, uMid k = uApprox k + τ • uzawaAdjoint b (rApprox k)) ∧
      (∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k‖) ∧
      (∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖) := by
  let rE : U → V := fun u ↦ (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)
  let rA : U → V := fun u ↦ (1 + δ) • rE u
  let uM : U → U := fun u ↦ u + τ • uzawaAdjoint b (rA u)
  let uStep : U → U := fun u ↦ uM u + ε • (u - uM u)
  let uApprox : ℕ → U := Nat.rec u₀ (fun _ u ↦ uStep u)
  let rExact : ℕ → V := fun k ↦ rE (uApprox k)
  let rApprox : ℕ → V := fun k ↦ rA (uApprox k)
  let uMid : ℕ → U := fun k ↦ uM (uApprox k)
  refine ⟨uApprox, uMid, rExact, rApprox, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hsub : rApprox k - rExact k = δ • rExact k := by
      dsimp [rApprox, rExact, rA]
      rw [add_smul, one_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ]
  · have hsub : uApprox (k + 1) - uMid k = ε • (uApprox k - uMid k) := by
      change uStep (uApprox k) - uM (uApprox k) = ε • (uApprox k - uM (uApprox k))
      dsimp [uStep]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hε]

/-! ### 1. Coupled Non-Symmetric Petrov–Galerkin Witness -/

section CoupledWitness

/-- Non-symmetric coupled bilinear form `(x, y) ↦ x 0 * y 0 + x 0 * y 1 + 2 * (x 1 * y 1)` on
`EuclideanSpace ℝ (Fin 2)` satisfying two-sided bounds `m = 1 / 2 < 3 = M` and adjoint
nondegeneracy. -/
def coupledInfSupWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.coupledInfSupWitness`. -/
lemma coupledInfSupWitness_def :
    coupledInfSupWitness =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by rfl

/-- Coordinate formula for `PaperLib.ContinuousLinearMap.coupledInfSupWitness`. -/
@[simp, grind =]
lemma coupledInfSupWitness_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    coupledInfSupWitness x y = x 0 * y 0 + x 0 * y 1 + 2 * (x 1 * y 1) := by
  simp [coupledInfSupWitness_def]

/-- Explicit asymmetry witness for `coupledInfSupWitness`:
`coupledInfSupWitness e₀ e₁ = 1 ≠ 0 = coupledInfSupWitness e₁ e₀`. -/
theorem coupledInfSupWitness_not_symm :
    ¬ ∀ x y : EuclideanSpace ℝ (Fin 2), coupledInfSupWitness x y = coupledInfSupWitness y x := by
  intro hsym
  have h := hsym (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  simp at h

private lemma norm_coupledInfSupWitness_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖coupledInfSupWitness x‖ ^ 2 = 2 * x 0 ^ 2 + 4 * x 0 * x 1 + 4 * x 1 ^ 2 := by
  let v : EuclideanSpace ℝ (Fin 2) :=
    x 0 • EuclideanSpace.single 0 1 + (x 0 + 2 * x 1) • EuclideanSpace.single 1 1
  have hv_dual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) v =
      coupledInfSupWitness x := by
    ext y
    change ⟪v, y⟫_ℝ = coupledInfSupWitness x y
    rw [e2_inner_eq, coupledInfSupWitness_apply]
    have hv0 : v 0 = x 0 := by simp [v]
    have hv1 : v 1 = x 0 + 2 * x 1 := by simp [v]
    rw [hv0, hv1]
    ring
  have hnorm : ‖coupledInfSupWitness x‖ = ‖v‖ := by
    rw [← hv_dual, LinearIsometryEquiv.norm_map]
  rw [hnorm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = _
  have hv0 : v 0 = x 0 := by simp [v]
  have hv1 : v 1 = x 0 + 2 * x 1 := by simp [v]
  rw [hv0, hv1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Positive witness: `coupledInfSupWitness` satisfies `IsInfSupBounded (1 / 2) 3` (`m < M`) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem coupledInfSupWitness_isInfSupBounded :
    IsInfSupBounded coupledInfSupWitness (1 / 2) 3 := by
  rw [isInfSupBounded_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ⟨?_, ?_⟩⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, norm_coupledInfSupWitness_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change (1 / 2 : ℝ) ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤
      2 * x 0 ^ 2 + 4 * x 0 * x 1 + 4 * x 1 ^ 2
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (7 * x 0 + 8 * x 1), sq_nonneg (x 1)]
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg x))
    rw [mul_pow, norm_coupledInfSupWitness_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change 2 * x 0 ^ 2 + 4 * x 0 * x 1 + 4 * x 1 ^ 2 ≤ 3 ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Positive witness: `coupledInfSupWitness` is adjoint-nondegenerate on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem coupledInfSupWitness_isAdjointNondegenerate :
    coupledInfSupWitness.IsAdjointNondegenerate :=
  coupledInfSupWitness.isAdjointNondegenerate_of_finrank_eq
    coupledInfSupWitness_isInfSupBounded.toSatisfiesInfSupWith rfl

private lemma coupledInfSupWitness_saddle_point_ones :
    let uStar : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := coupledInfSupWitness uStar
    uStar ≠ 0 ∧ IsMixedResidualSaddlePoint coupledInfSupWitness ℓ 0 uStar := by
  intro uStar ℓ
  have hu_ne : uStar ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [uStar] at h1
  refine ⟨hu_ne, ?_⟩
  rw [isMixedResidualSaddlePoint_iff]
  refine ⟨fun v ↦ ?_, fun w ↦ by simp⟩
  simp [ℓ]

/-- Positive non-vacuity witness for `exactUzawaSeq` on the non-symmetric coupled form
`coupledInfSupWitness` (`m = 1 / 2 < 3 = M`, `τ = 1 / 9 < 2 / 9`): for any nonzero `ℓ`, the
exact Uzawa iterates converge geometrically (rate `√(35 / 36)`) to a nonzero `uStar` with
vanishing residual. -/
theorem exactUzawa_coupledInfSupWitness_conv
    {ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ uStar : EuclideanSpace ℝ (Fin 2),
      uStar ≠ 0 ∧
      IsMixedResidualSaddlePoint coupledInfSupWitness ℓ 0 uStar ∧
      (∀ k : ℕ, ‖exactUzawaSeq coupledInfSupWitness ℓ (1 / 9 : ℝ) u₀ k - uStar‖ ≤
        (Real.sqrt (35 / 36 : ℝ)) ^ k * ‖u₀ - uStar‖) ∧
      Filter.Tendsto (exactUzawaSeq coupledInfSupWitness ℓ (1 / 9 : ℝ) u₀)
        Filter.atTop (nhds uStar) ∧
      Filter.Tendsto (fun k ↦ exactUzawaResidual coupledInfSupWitness ℓ
        (exactUzawaSeq coupledInfSupWitness ℓ (1 / 9 : ℝ) u₀ k))
        Filter.atTop (nhds 0) := by
  obtain ⟨⟨rStar, uStar⟩, hs, _⟩ :=
    existsUnique_isMixedResidualSaddlePoint coupledInfSupWitness
      coupledInfSupWitness_isInfSupBounded ℓ
  have hr0 : rStar = 0 :=
    isMixedResidualSaddlePoint_fst_eq_zero_of_isAdjointNondegenerate
      coupledInfSupWitness_isAdjointNondegenerate hs
  have hs0 : IsMixedResidualSaddlePoint coupledInfSupWitness ℓ 0 uStar := hr0 ▸ hs
  have hbu : coupledInfSupWitness uStar = ℓ :=
    isMixedResidualSaddlePoint_apply_eq_of_isAdjointNondegenerate
      coupledInfSupWitness_isAdjointNondegenerate hs0
  have hu_ne : uStar ≠ 0 := by
    intro h0
    apply hℓ
    rw [← hbu, h0, map_zero]
  have hτ0 : (0 : ℝ) < 1 / 9 := by norm_num
  have hτM : (1 / 9 : ℝ) < 2 / (3 : ℝ) ^ 2 := by norm_num
  have hdecay :=
    norm_exactUzawaSeq_sub_le coupledInfSupWitness_isInfSupBounded ℓ hτ0 hτM hs0 u₀
  have hconv :=
    tendsto_exactUzawaSeq coupledInfSupWitness_isInfSupBounded ℓ hτ0 hτM hs0 u₀
  refine ⟨uStar, hu_ne, hs0, fun k ↦ ?_, hconv.1, hconv.2⟩
  have hid : (1 - (2 * (1 / 9 : ℝ) - (1 / 9 : ℝ) ^ 2 * (3 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 : ℝ) =
      35 / 36 := by
    norm_num
  rw [← hid]
  exact hdecay k

/-- Joint non-vacuity witness for doubly-inexact Uzawa on `coupledInfSupWitness`
(`m = 1 / 2 < 3 = M`, `τ = 1 / 9`, `δ = ε = 1 / 100`): iterates initialized at `uApprox 0 = 0`
converge to the nonzero solution `uStar = e₀ + e₁`. -/
theorem exists_inexactUzawa_coupledInfSupWitness :
    ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (uStar : EuclideanSpace ℝ (Fin 2))
      (uApprox uMid : ℕ → EuclideanSpace ℝ (Fin 2))
      (rExact rApprox : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsInfSupBounded coupledInfSupWitness (1 / 2) 3 ∧
        coupledInfSupWitness.IsAdjointNondegenerate ∧
        IsMixedResidualSaddlePoint coupledInfSupWitness ℓ 0 uStar ∧
        uStar ≠ 0 ∧ uApprox 0 ≠ uStar ∧
        max |1 - (1 / 9 : ℝ) * (1 / 2 : ℝ) ^ 2| |1 - (1 / 9 : ℝ) * 3 ^ 2| < 1 ∧
        (1 / 100 : ℝ) + (1 / 100 : ℝ) * (1 + 1 / 100) <
          (1 - max |1 - (1 / 9 : ℝ) * (1 / 2 : ℝ) ^ 2| |1 - (1 / 9 : ℝ) * 3 ^ 2|) /
            ((1 / 9 : ℝ) * 3 ^ 2) ∧
        (∀ k, rExact k =
          (InnerProductSpace.toDual ℝ _).symm (ℓ - coupledInfSupWitness (uApprox k))) ∧
        (∀ k, uMid k = uApprox k + (1 / 9 : ℝ) • uzawaAdjoint coupledInfSupWitness (rApprox k)) ∧
        (∀ k, ‖rApprox k - rExact k‖ ≤ (1 / 100 : ℝ) * ‖rExact k‖) ∧
        (∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ (1 / 100 : ℝ) * ‖uApprox k - uMid k‖) ∧
        Filter.Tendsto uApprox Filter.atTop (nhds uStar) ∧
        Filter.Tendsto rApprox Filter.atTop (nhds 0) := by
  let uStar : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := coupledInfSupWitness uStar
  obtain ⟨hu_ne, hs⟩ := coupledInfSupWitness_saddle_point_ones
  have hmax : max |1 - (1 / 9 : ℝ) * (1 / 2 : ℝ) ^ 2| |1 - (1 / 9 : ℝ) * 3 ^ 2| < 1 := by
    norm_num
  have htol : (1 / 100 : ℝ) + (1 / 100 : ℝ) * (1 + 1 / 100) <
      (1 - max |1 - (1 / 9 : ℝ) * (1 / 2 : ℝ) ^ 2| |1 - (1 / 9 : ℝ) * 3 ^ 2|) /
        ((1 / 9 : ℝ) * 3 ^ 2) := by
    norm_num
  obtain ⟨uApprox, uMid, rExact, rApprox, hu0, hrExact, huMid, hrApprox, huApprox⟩ :=
    exists_inexactUzawa_seq_of_zero_res coupledInfSupWitness ℓ (1 / 9)
      (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 100) 0
  have htend := tendsto_of_inexactUzawa_of_stepSize
    coupledInfSupWitness_isInfSupBounded hs hmax (by norm_num) (by norm_num)
    hrExact huMid (fun k ↦ by simpa only [sub_zero] using hrApprox k) huApprox htol
  exact ⟨ℓ, uStar, uApprox, uMid, rExact, rApprox,
    coupledInfSupWitness_isInfSupBounded, coupledInfSupWitness_isAdjointNondegenerate, hs,
    hu_ne, hu0.symm ▸ hu_ne.symm, hmax, htol, hrExact, huMid, hrApprox, huApprox,
    htend.1, htend.2⟩

/-- Joint non-vacuity witness for one-step block-gradient Double Ritz on `coupledInfSupWitness`
(`m = 1 / 2 < 3 = M`, `α = 1 / 2`, `ω = 1 / 2`, `τ = 1 / 9`): from nonzero initial errors, the
coupled recurrence converges to `(0, uStar)` with nonzero `uStar = e₀ + e₁`. -/
theorem exists_blockGradientUzawa_coupledInfSupWitness :
    ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (uStar : EuclideanSpace ℝ (Fin 2))
      (r u : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsMixedResidualSaddlePoint coupledInfSupWitness ℓ 0 uStar ∧
      uStar ≠ 0 ∧ r 0 ≠ 0 ∧ u 1 ≠ uStar ∧
      (∀ k : ℕ, 1 ≤ k →
        r k = r (k - 1) - (1 / 2 : ℝ) •
          (r (k - 1) - (InnerProductSpace.toDual ℝ _).symm (ℓ - coupledInfSupWitness (u k))) ∧
        u (k + 1) = u k - (1 / 2 : ℝ) •
          (u (k + 1) - u k - (1 / 9 : ℝ) • uzawaAdjoint coupledInfSupWitness (r k))) ∧
      Filter.Tendsto r Filter.atTop (nhds 0) ∧
      Filter.Tendsto u Filter.atTop (nhds uStar) := by
  let uStar : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := coupledInfSupWitness uStar
  obtain ⟨hu_ne, hs⟩ := coupledInfSupWitness_saddle_point_ones
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := e2_single_ne_zero 0
  obtain ⟨r, u, hr0, _, hu1, hrec⟩ :=
    exists_blockGradientUzawa_seq coupledInfSupWitness ℓ (1 / 2) (1 / 2) (1 / 9) (by norm_num)
      e₀ 0 (uStar + e₀)
  have hu_err : u 1 ≠ uStar := by
    rw [hu1]
    intro h
    exact he₀ (add_eq_left.mp h)
  obtain ⟨hr_tend, hu_tend⟩ := tendsto_of_blockGradientUzawa coupledInfSupWitness_isInfSupBounded
    hs (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 9)
    (by norm_num : (1 / 9 : ℝ) < 2 / (3 : ℝ) ^ 2) hrec
  exact ⟨ℓ, uStar, r, u, hs, hu_ne, hr0.symm ▸ he₀, hu_err, hrec, hr_tend, hu_tend⟩

/-- Combined non-vacuity witness on `coupledInfSupWitness` (`m = 1 / 2 < 3 = M`, non-symmetric):
for the common nonzero solution `uStar = e₀ + e₁` and `ℓ = coupledInfSupWitness uStar`, all three
methods — exact Uzawa, doubly-inexact Uzawa (`δ = ε = 1 / 100`), and one-step block-gradient
Double Ritz — converge to `uStar ≠ 0`. -/
theorem exists_coupledInfSupWitness_joint_conv :
    ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (uStar : EuclideanSpace ℝ (Fin 2))
      (uApprox uMid : ℕ → EuclideanSpace ℝ (Fin 2))
      (rExact rApprox rBG uBG : ℕ → EuclideanSpace ℝ (Fin 2)),
      uStar ≠ 0 ∧
      IsMixedResidualSaddlePoint coupledInfSupWitness ℓ 0 uStar ∧
      Filter.Tendsto (exactUzawaSeq coupledInfSupWitness ℓ (1 / 9 : ℝ) 0)
        Filter.atTop (nhds uStar) ∧
      (∀ k, rExact k = (InnerProductSpace.toDual ℝ _).symm (ℓ - coupledInfSupWitness (uApprox k))) ∧
      (∀ k, uMid k = uApprox k + (1 / 9 : ℝ) • uzawaAdjoint coupledInfSupWitness (rApprox k)) ∧
      (∀ k, ‖rApprox k - rExact k‖ ≤ (1 / 100 : ℝ) * ‖rExact k‖) ∧
      (∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ (1 / 100 : ℝ) * ‖uApprox k - uMid k‖) ∧
      Filter.Tendsto uApprox Filter.atTop (nhds uStar) ∧
      Filter.Tendsto rApprox Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        rBG k = rBG (k - 1) - (1 / 2 : ℝ) •
          (rBG (k - 1) - (InnerProductSpace.toDual ℝ _).symm (ℓ - coupledInfSupWitness (uBG k))) ∧
        uBG (k + 1) = uBG k - (1 / 2 : ℝ) •
          (uBG (k + 1) - uBG k - (1 / 9 : ℝ) • uzawaAdjoint coupledInfSupWitness (rBG k))) ∧
      Filter.Tendsto rBG Filter.atTop (nhds 0) ∧
      Filter.Tendsto uBG Filter.atTop (nhds uStar) := by
  obtain ⟨ℓ₁, uStar₁, uApprox, uMid, rExact, rApprox, -, -, hs₁, hu_ne, -, -, -,
    hrExact, huMid, hrApprox, huApprox, hu_inexact, hr_inexact⟩ :=
    exists_inexactUzawa_coupledInfSupWitness
  have hu_exact : Filter.Tendsto (exactUzawaSeq coupledInfSupWitness ℓ₁ (1 / 9 : ℝ) 0)
      Filter.atTop (nhds uStar₁) :=
    (tendsto_exactUzawaSeq coupledInfSupWitness_isInfSupBounded ℓ₁
      (by norm_num) (by norm_num : (1 / 9 : ℝ) < 2 / (3 : ℝ) ^ 2) hs₁ 0).1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  obtain ⟨rBG, uBG, -, -, -, hrec⟩ :=
    exists_blockGradientUzawa_seq coupledInfSupWitness ℓ₁ (1 / 2) (1 / 2) (1 / 9) (by norm_num)
      e₀ 0 (uStar₁ + e₀)
  obtain ⟨hr_bg, hu_bg⟩ := tendsto_of_blockGradientUzawa coupledInfSupWitness_isInfSupBounded
    hs₁ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 9)
    (by norm_num : (1 / 9 : ℝ) < 2 / (3 : ℝ) ^ 2) hrec
  exact ⟨ℓ₁, uStar₁, uApprox, uMid, rExact, rApprox, rBG, uBG, hu_ne, hs₁, hu_exact,
    hrExact, huMid, hrApprox, huApprox, hu_inexact, hr_inexact, hrec, hr_bg, hu_bg⟩

end CoupledWitness

/-! ### 2. Non-Surjective Mixed-Residual Witness (`rStar ≠ 0`) -/

section NonSurjectiveWitness

/-- Non-surjective two-sided bounded bilinear form `(u, v) ↦ u * v 0` from `ℝ` to
`EuclideanSpace ℝ (Fin 2)`, satisfying `IsInfSupBounded 1 1` while failing
`IsAdjointNondegenerate`. -/
def nonSurjectiveInfSupWitness :
    ℝ →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (_root_.ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.nonSurjectiveInfSupWitness`. -/
lemma nonSurjectiveInfSupWitness_def :
    nonSurjectiveInfSupWitness =
      (_root_.ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.nonSurjectiveInfSupWitness`. -/
@[simp, grind =]
lemma nonSurjectiveInfSupWitness_apply (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    nonSurjectiveInfSupWitness x y = x * y 0 := by
  simp [nonSurjectiveInfSupWitness_def]

/-- Exact two-sided bounds `m = 1`, `M = 1` for `nonSurjectiveInfSupWitness`. -/
theorem nonSurjectiveInfSupWitness_isInfSupBounded :
    IsInfSupBounded nonSurjectiveInfSupWitness 1 1 := by
  rw [isInfSupBounded_iff]
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    calc ‖x‖ = |x * e₀ 0| := by simp [e₀, Real.norm_eq_abs]
      _ = ‖nonSurjectiveInfSupWitness x e₀‖ := by
          rw [nonSurjectiveInfSupWitness_apply, Real.norm_eq_abs]
      _ ≤ ‖nonSurjectiveInfSupWitness x‖ * ‖e₀‖ := (nonSurjectiveInfSupWitness x).le_opNorm e₀
      _ = ‖nonSurjectiveInfSupWitness x‖ := by rw [e2_single_norm 0, mul_one]
  · rw [one_mul]
    refine (nonSurjectiveInfSupWitness x).opNorm_le_bound (norm_nonneg x) fun y ↦ ?_
    have hy0 : |y 0| ≤ ‖y‖ := by
      have hsq : |y 0| ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change |y 0| ^ 2 ≤ ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (y 1)]
      exact le_of_sq_le_sq hsq (norm_nonneg y)
    rw [nonSurjectiveInfSupWitness_apply, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs x]
    exact mul_le_mul_of_nonneg_left hy0 (norm_nonneg x)

/-- `nonSurjectiveInfSupWitness` fails `IsAdjointNondegenerate` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonSurjectiveInfSupWitness_not_isAdjointNondegenerate :
    ¬ nonSurjectiveInfSupWitness.IsAdjointNondegenerate := by
  intro hnd
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁ : e₁ = 0 := isAdjointNondegenerate_iff.mp hnd e₁ fun w ↦ by
    rw [nonSurjectiveInfSupWitness_apply]
    simp [e₁]
  exact e2_single_ne_zero 1 he₁

private lemma uzawaForward_nonSurjectiveInfSupWitness (u : ℝ) :
    uzawaForward nonSurjectiveInfSupWitness u = u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  refine (uzawaForward_apply_eq_iff nonSurjectiveInfSupWitness u _).mpr fun v ↦ ?_
  rw [inner_smul_left, conj_trivial, e2_inner_eq, nonSurjectiveInfSupWitness_apply]
  simp

private lemma uzawaAdjoint_nonSurjectiveInfSupWitness (v : EuclideanSpace ℝ (Fin 2)) :
    uzawaAdjoint nonSurjectiveInfSupWitness v = v 0 := by
  have h := inner_uzawaAdjoint_left nonSurjectiveInfSupWitness v (1 : ℝ)
  rw [nonSurjectiveInfSupWitness_apply, one_mul] at h
  simpa only [RCLike.inner_apply, conj_trivial, one_mul] using h

private lemma uzawaGram_nonSurjectiveInfSupWitness (u : ℝ) :
    uzawaGram nonSurjectiveInfSupWitness u = u := by
  rw [uzawaGram_apply, uzawaForward_nonSurjectiveInfSupWitness,
    uzawaAdjoint_nonSurjectiveInfSupWitness]
  simp

private lemma uzawaErrorOp_one_nonSurjectiveInfSupWitness :
    uzawaErrorOp nonSurjectiveInfSupWitness 1 = 0 := by
  ext
  rw [uzawaErrorOp_apply, uzawaGram_nonSurjectiveInfSupWitness, one_smul, sub_self, zero_apply]

private lemma nonSurjectiveInfSupWitness_isMixedResidualSaddlePoint :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (InnerProductSpace.toDual ℝ _) e₁
    e₁ ≠ 0 ∧ IsMixedResidualSaddlePoint nonSurjectiveInfSupWitness ℓ e₁ 0 := by
  intro e₁ ℓ
  refine ⟨e2_single_ne_zero 1, ?_⟩
  rw [isMixedResidualSaddlePoint_iff]
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [nonSurjectiveInfSupWitness_apply, zero_mul, add_zero]
    rfl
  · rw [nonSurjectiveInfSupWitness_apply]
    simp [e₁]

/-- Positive non-vacuity witness for `exactUzawaSeq` on `nonSurjectiveInfSupWitness` with
`ℓ v = v 1`: exact Uzawa converges for any `0 < τ < 2` and any initial `u₀ : ℝ` to the unique
mixed residual saddle point `(rStar, uStar) = (e₁, 0)` with `rStar ≠ 0`. -/
theorem exactUzawa_nonSurjectiveInfSupWitness_conv (u₀ : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτM : τ < 2) :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (InnerProductSpace.toDual ℝ _) e₁
    e₁ ≠ 0 ∧
      IsMixedResidualSaddlePoint nonSurjectiveInfSupWitness ℓ e₁ 0 ∧
      Filter.Tendsto (exactUzawaSeq nonSurjectiveInfSupWitness ℓ τ u₀)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ exactUzawaResidual nonSurjectiveInfSupWitness ℓ
          (exactUzawaSeq nonSurjectiveInfSupWitness ℓ τ u₀ k))
        Filter.atTop (nhds e₁) := by
  intro e₁ ℓ
  obtain ⟨he₁, hs⟩ := nonSurjectiveInfSupWitness_isMixedResidualSaddlePoint
  have hτ2 : τ < 2 / (1 : ℝ) ^ 2 := by simpa using hτM
  have hconv := tendsto_exactUzawaSeq nonSurjectiveInfSupWitness_isInfSupBounded ℓ hτ0 hτ2 hs u₀
  exact ⟨he₁, hs, hconv.1, hconv.2⟩

/-- Positive non-vacuity witness for one-step block-gradient Double Ritz on
`nonSurjectiveInfSupWitness` with `ℓ v = v 1` (`α = 1 / 2`, `ω = 1 / 2`, `τ = 1 / 2`):
iterates initialized away from `(e₁, 0)` converge to `(rStar, uStar) = (e₁, 0)` with
`rStar ≠ 0`. -/
theorem exists_blockGradientUzawa_nonSurjectiveInfSupWitness :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (InnerProductSpace.toDual ℝ _) e₁
    ∃ r : ℕ → EuclideanSpace ℝ (Fin 2), ∃ u : ℕ → ℝ,
      e₁ ≠ 0 ∧
      IsMixedResidualSaddlePoint nonSurjectiveInfSupWitness ℓ e₁ 0 ∧
      r 0 ≠ e₁ ∧ u 1 ≠ 0 ∧
      (∀ k : ℕ, 1 ≤ k →
        r k = r (k - 1) - (1 / 2 : ℝ) •
          (r (k - 1) -
            (InnerProductSpace.toDual ℝ _).symm (ℓ - nonSurjectiveInfSupWitness (u k))) ∧
        u (k + 1) = u k - (1 / 2 : ℝ) •
          (u (k + 1) - u k - (1 / 2 : ℝ) • uzawaAdjoint nonSurjectiveInfSupWitness (r k))) ∧
      Filter.Tendsto r Filter.atTop (nhds e₁) ∧
      Filter.Tendsto u Filter.atTop (nhds 0) := by
  intro e₁ ℓ
  obtain ⟨he₁, hs⟩ := nonSurjectiveInfSupWitness_isMixedResidualSaddlePoint
  obtain ⟨r, u, hr0, _, hu1, hrec⟩ :=
    exists_blockGradientUzawa_seq nonSurjectiveInfSupWitness ℓ (1 / 2) (1 / 2) (1 / 2)
      (by norm_num) 0 1 1
  have hr_ne : r 0 ≠ e₁ := by
    rw [hr0]
    exact he₁.symm
  have hu_ne : u 1 ≠ 0 := by
    rw [hu1]
    exact one_ne_zero
  obtain ⟨hr_tend, hu_tend⟩ := tendsto_of_blockGradientUzawa
    nonSurjectiveInfSupWitness_isInfSupBounded hs (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2 / (1 : ℝ) ^ 2) hrec
  exact ⟨r, u, he₁, hs, hr_ne, hu_ne, hrec, hr_tend, hu_tend⟩

/-- **Sharpness of `rStar = 0` in the unshifted doubly-inexact Uzawa residual bound:**
on `nonSurjectiveInfSupWitness` (`m = M = 1`, `rStar = e₁ ≠ 0`, `uStar = 0`), with optimal step
size `τ = 1` (`‖uzawaErrorOp b 1‖ = 0 = max |1 - 1 * 1 ^ 2| |1 - 1 * 1 ^ 2| < 1`) and
tolerances `δ = 1 / 4 > 0`, `ε = 1 / 4 > 0` (`δ + ε * (1 + δ) = 9 / 16 < 1`), there exist
explicit iterates satisfying the unshifted residual bound `‖rApprox k - rExact k‖ ≤ δ * ‖rExact k‖`
and `‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖` that get stuck at
`uApprox k = 1 / 8 ≠ 0` for all `k ≥ 1` and therefore fail to converge to `uStar = 0`. -/
theorem exists_not_tendsto_inexactUzawa_of_unshifted_residual_bound :
    ∃ (b : ℝ →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (rStar : EuclideanSpace ℝ (Fin 2)) (uStar : ℝ)
      (uApprox uMid : ℕ → ℝ)
      (rExact rApprox : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsInfSupBounded b 1 1 ∧
        ¬ b.IsAdjointNondegenerate ∧
        IsMixedResidualSaddlePoint b ℓ rStar uStar ∧
        uStar = 0 ∧
        rStar ≠ 0 ∧
        ‖uzawaErrorOp b 1‖ = 0 ∧
        max |1 - (1 : ℝ) * 1 ^ 2| |1 - (1 : ℝ) * 1 ^ 2| < 1 ∧
        (1 / 4 : ℝ) + (1 / 4 : ℝ) * (1 + (1 / 4 : ℝ)) <
          (1 - ‖uzawaErrorOp b 1‖) / ((1 : ℝ) * 1 ^ 2) ∧
        (∀ k, rExact k = (InnerProductSpace.toDual ℝ _).symm (ℓ - b (uApprox k))) ∧
        (∀ k, uMid k = uApprox k + (1 : ℝ) • uzawaAdjoint b (rApprox k)) ∧
        (∀ k, ‖rApprox k - rExact k‖ ≤ (1 / 4 : ℝ) * ‖rExact k‖) ∧
        (∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ (1 / 4 : ℝ) * ‖uApprox k - uMid k‖) ∧
        (∀ k, 1 ≤ k → uApprox k = 1 / 8) ∧
        ¬ Filter.Tendsto uApprox Filter.atTop (nhds uStar) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let b := nonSurjectiveInfSupWitness
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (InnerProductSpace.toDual ℝ _) e₁
  obtain ⟨he₁, hs⟩ := nonSurjectiveInfSupWitness_isMixedResidualSaddlePoint
  let uApprox : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (1 / 8 : ℝ)
  let uMid : ℕ → ℝ := fun _ ↦ (1 / 8 : ℝ)
  let rExact : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k = 0 then e₁ else e₁ - (1 / 8 : ℝ) • e₀
  let rApprox : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k = 0 then e₁ + (1 / 8 : ℝ) • e₀ else e₁
  have hop_norm : ‖uzawaErrorOp b 1‖ = 0 := by
    rw [uzawaErrorOp_one_nonSurjectiveInfSupWitness, norm_zero]
  have hmax : max |1 - (1 : ℝ) * 1 ^ 2| |1 - (1 : ℝ) * 1 ^ 2| < 1 := by norm_num
  have htol : (1 / 4 : ℝ) + (1 / 4 : ℝ) * (1 + (1 / 4 : ℝ)) <
      (1 - ‖uzawaErrorOp b 1‖) / ((1 : ℝ) * 1 ^ 2) := by
    rw [hop_norm]
    norm_num
  have hrExact_eq : ∀ k, rExact k = (InnerProductSpace.toDual ℝ _).symm (ℓ - b (uApprox k)) := by
    intro k
    symm
    refine e2_toDual_symm_eq_of_inner fun y ↦ ?_
    rw [sub_apply]
    change (rExact k) 0 * y 0 + (rExact k) 1 * y 1 = ⟪e₁, y⟫_ℝ - b (uApprox k) y
    rw [e2_inner_eq, nonSurjectiveInfSupWitness_apply]
    cases k with
    | zero => simp [rExact, uApprox, e₁]
    | succ k =>
      simp only [rExact, uApprox, Nat.succ_ne_zero, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, e₀, e₁, PiLp.single_eq_same, PiLp.single_eq_of_ne, Fin.isValue, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true]
      ring
  have huMid_eq : ∀ k, uMid k = uApprox k + (1 : ℝ) • uzawaAdjoint b (rApprox k) := by
    intro k
    rw [one_smul, uzawaAdjoint_nonSurjectiveInfSupWitness]
    cases k with
    | zero => simp [uMid, uApprox, rApprox, e₀, e₁]
    | succ k => simp [uMid, uApprox, rApprox, e₁]
  have hrApprox_le : ∀ k, ‖rApprox k - rExact k‖ ≤ (1 / 4 : ℝ) * ‖rExact k‖ := by
    intro k
    have hdiff : rApprox k - rExact k = (1 / 8 : ℝ) • e₀ := by
      cases k with
      | zero => simp [rApprox, rExact]
      | succ k =>
        simp only [rApprox, rExact, Nat.succ_ne_zero, ↓reduceIte]
        abel
    have hlhs : ‖rApprox k - rExact k‖ = 1 / 8 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), e2_single_norm 0, mul_one]
    have hrExact_ge : 1 ≤ ‖rExact k‖ := by
      have hsq : 1 ≤ ‖rExact k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change 1 ≤ ‖(rExact k) 0‖ ^ 2 + ‖(rExact k) 1‖ ^ 2
        have h1 : (rExact k) 1 = 1 := by
          cases k with
          | zero => simp [rExact, e₁]
          | succ k => simp [rExact, e₀, e₁]
        rw [h1]
        simp only [Real.norm_eq_abs, sq_abs, one_pow]
        nlinarith [sq_nonneg ((rExact k) 0)]
      nlinarith [norm_nonneg (rExact k), sq_nonneg (‖rExact k‖ - 1)]
    linarith
  have huApprox_le : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ (1 / 4 : ℝ) * ‖uApprox k - uMid k‖ := by
    intro k
    have hzero : uApprox (k + 1) - uMid k = 0 := by
      simp [uApprox, uMid]
    rw [hzero, norm_zero]
    positivity
  have hstuck : ∀ k, 1 ≤ k → uApprox k = 1 / 8 := by
    intro k hk
    have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
    simp [uApprox, hk0]
  have hnot_tend : ¬ Filter.Tendsto uApprox Filter.atTop (nhds 0) := by
    intro ht
    have hshift : Filter.Tendsto (fun k ↦ uApprox (k + 1)) Filter.atTop (nhds 0) :=
      ht.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst : (fun k ↦ uApprox (k + 1)) = fun _ ↦ (1 / 8 : ℝ) := by
      ext k
      exact hstuck (k + 1) (Nat.succ_pos k)
    rw [hconst] at hshift
    have heq : (0 : ℝ) = 1 / 8 := tendsto_nhds_unique hshift (tendsto_const_nhds (x := (1 / 8 : ℝ)))
    norm_num at heq
  exact ⟨b, ℓ, e₁, 0, uApprox, uMid, rExact, rApprox,
    nonSurjectiveInfSupWitness_isInfSupBounded,
    nonSurjectiveInfSupWitness_not_isAdjointNondegenerate, hs, rfl, he₁,
    hop_norm, hmax, htol, hrExact_eq, huMid_eq, hrApprox_le, huApprox_le, hstuck, hnot_tend⟩

end NonSurjectiveWitness

/-! ### 3. Boundary Step-Size Sharpness Witness at `τ = 2 / M ^ 2` -/

section BoundarySharpnessWitness

private lemma diagInfSupWitness_exactUzawaResidual_smul_e1 (c : ℝ) :
    exactUzawaResidual diagInfSupWitness 0 (c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (-2 * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  symm
  refine (exactUzawaResidual_iff_variational diagInfSupWitness 0 (c • e₁) ((-2 * c) • e₁)).mpr
    fun v ↦ ?_
  rw [inner_smul_left, conj_trivial, e2_inner_eq, zero_apply, zero_sub, diagInfSupWitness_apply]
  simp only [e₁, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, PiLp.single_eq_of_ne,
    Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true]
  ring

private lemma diagInfSupWitness_uzawaAdjoint_e1 :
    uzawaAdjoint diagInfSupWitness (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_uzawaAdjoint_left diagInfSupWitness e₁ w, diagInfSupWitness_apply,
    inner_smul_left, conj_trivial, e2_inner_eq]
  simp [e₁]

private lemma diagInfSupWitness_exactUzawaPrimal_two_div_sq_smul_e1 (c : ℝ) :
    exactUzawaPrimal diagInfSupWitness 0 (1 / 2 : ℝ)
        (c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (-c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rw [exactUzawaPrimal_apply, diagInfSupWitness_exactUzawaResidual_smul_e1, map_smul,
    diagInfSupWitness_uzawaAdjoint_e1]
  module

/-- Closed-form oscillation of `exactUzawaSeq diagInfSupWitness` at the boundary step size
`τ = 2 / M ^ 2 = 1 / 2` (`m = 1`, `M = 2`) with `ℓ = 0` and `u₀ = e₁`:
`u_k = (-1) ^ k • e₁` for all `k : ℕ`. -/
theorem diagInfSupWitness_exactUzawaSeq_two_div_sq (k : ℕ) :
    exactUzawaSeq diagInfSupWitness 0 (1 / 2 : ℝ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) k =
      ((-1 : ℝ) ^ k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  induction k with
  | zero => rw [exactUzawaSeq_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [exactUzawaSeq_succ, ih, diagInfSupWitness_exactUzawaPrimal_two_div_sq_smul_e1, pow_succ]
    module

/-- Constant unit error `‖u_k - 0‖ = 1` along `exactUzawaSeq diagInfSupWitness` at the boundary
step size `τ = 2 / M ^ 2 = 1 / 2` (`m = 1`, `M = 2`, `ℓ = 0`, `u₀ = e₁`). -/
theorem norm_diagInfSupWitness_exactUzawaSeq_two_div_sq_sub_zero (k : ℕ) :
    ‖exactUzawaSeq diagInfSupWitness 0 (1 / 2 : ℝ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) k - 0‖ = 1 := by
  rw [sub_zero, diagInfSupWitness_exactUzawaSeq_two_div_sq, norm_smul, Real.norm_eq_abs,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, e2_single_norm 1]

/-- **Sharpness witness for `τ < 2 / M ^ 2`:** on `diagInfSupWitness` (`m = 1`, `M = 2`,
`2 / M ^ 2 = 1 / 2`) with `ℓ = 0` (`IsMixedResidualSaddlePoint diagInfSupWitness 0 0 0`) and
`u₀ = e₁`, the exact Uzawa iterates at `τ = 1 / 2` fail to converge to `uStar = 0`. -/
theorem not_tendsto_diagInfSupWitness_exactUzawaSeq_two_div_sq :
    IsMixedResidualSaddlePoint diagInfSupWitness 0 0 (0 : EuclideanSpace ℝ (Fin 2)) ∧
      ¬ Filter.Tendsto
          (exactUzawaSeq diagInfSupWitness 0 (1 / 2 : ℝ)
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
          Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_⟩
  · rw [isMixedResidualSaddlePoint_iff]
    exact ⟨fun v ↦ by simp, fun w ↦ by simp⟩
  · intro ht
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp ht
    have hconst : (fun k ↦ ‖exactUzawaSeq diagInfSupWitness 0 (1 / 2 : ℝ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) k - 0‖) = fun _ ↦ (1 : ℝ) := by
      ext k
      exact norm_diagInfSupWitness_exactUzawaSeq_two_div_sq_sub_zero k
    rw [hconst] at hnorm
    have h10 : (0 : ℝ) = 1 := tendsto_nhds_unique hnorm (tendsto_const_nhds (x := (1 : ℝ)))
    exact zero_ne_one h10

end BoundarySharpnessWitness

end PaperLib.ContinuousLinearMap

end
