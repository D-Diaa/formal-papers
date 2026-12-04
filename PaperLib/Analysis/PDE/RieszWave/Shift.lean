module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.PDE.RieszWave.Kernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional Riesz Kernel Differences and Radial Ball Integrals

This module establishes spatial difference, seminorm, and radial Riesz kernel integral
infrastructure under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for
stochastic wave equations with Riesz-modulated spatial covariance densities on Euclidean space and
general real seminormed spaces.

## Main definitions

* `PaperLib.MeasureTheory.spatialDiffOp`: translation difference operator
  `Dg(x, y) = g(x + y) - g(x)` on any additive type with subtraction.
* `PaperLib.MeasureTheory.covFactorSup`: supremum seminorm
  `‖φ‖_∞ = sSup (Set.range (fun x ↦ |φ x|))` on any type `E`.
* `PaperLib.MeasureTheory.covFactorLipschitz`: gradient Lipschitz seminorm
  `L_φ = sSup (Set.range (fun x ↦ ‖fderiv ℝ φ x‖))` on any real seminormed vector space `E`.

## Main results

* Evaluation and seminorm bounds for `covFactorSup` and `covFactorLipschitz`
  (`spatialDiffOp_apply`, `spatialDiffOp_zero`, `covFactorSup_apply`, `covFactorSup_nonneg`,
  `abs_le_covFactorSup_of_bddAbove`, `covFactorSup_le`, `covFactorLipschitz_apply`,
  `covFactorLipschitz_nonneg`, `norm_fderiv_le_covFactorLipschitz_of_bddAbove`,
  `abs_sub_le_covFactorLipschitz_of_bddAbove`), specializations to `IsAdmissibleCovFactor`
  (`bddAbove_abs_range`, `abs_le_covFactorSup`, `covFactorSup_pos`,
  `bddAbove_norm_fderiv_range`, `norm_fderiv_le_covFactorLipschitz`,
  `abs_sub_le_covFactorLipschitz`), and exact dimension-free Gaussian evaluation
  (`covFactorSup_gaussianCovFactor`).
* Pointwise covariance difference and general radial-rescaling bounds
  (`abs_spatialCovDensity_sub_le`, `abs_sub_rescaled_le_mul`,
  `abs_spatialCovDensity_rescaled_sub_le_of_bound`), outer-region Riesz kernel estimates on
  `2 * ‖y‖ ≤ ‖w‖` (`norm_add_smul_ge_norm_sub`, `norm_add_smul_ge_half_norm`,
  `rieszKernel_add_smul_le`, `abs_spatialDiffOp_rieszKernel_outer_le`), and the fractional Riesz
  difference inequality (`abs_spatialDiffOp_rieszKernel_le_rpow_mul`).
* General-dimension, arbitrary-radius, and three-dimensional radial ball and exterior Riesz
  integral identities (`intervalIntegrable_radial_rieszKernel_ball`,
  `integral_radial_rieszKernel_ball_eq`, `integral_radial_rieszKernel_ball`,
  `intervalIntegrable_radial_rieszKernel_ball_fin_three`,
  `integral_radial_rieszKernel_ball_fin_three`, `integrableOn_radial_rieszKernel_compl_closedBall`,
  `integral_radial_rieszKernel_compl_closedBall_eq`, `integral_radial_rieszKernel_compl_closedBall`,
  `integrableOn_radial_rieszKernel_compl_closedBall_fin_three`,
  `integral_radial_rieszKernel_compl_closedBall_fin_three`), together with power comparison
  (`rpow_le_rpow_sub_mul_rpow_of_le`).

## References

* R. C. Dalang, *Extending the martingale measure stochastic integral with applications to
  spatially homogeneous S.P.D.E.'s*, Electron. J. Probab. **4** (1999), 1–29,
  DOI `10.1214/ejp.v4-43`.
* R. C. Dalang and M. Sanz-Solé, *Hölder-Sobolev regularity of the solution to the stochastic wave
  equation in dimension three*, Mem. Amer. Math. Soc. **199** (2009), no. 931,
  DOI `10.1090/memo/0931`.
* G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, Cambridge University
  Press, 2014, DOI `10.1017/cbo9781107295513`.
* Y. Hu, J. Huang, and D. Nualart, *On Hölder continuity of the solution of stochastic wave
  equations in dimension three*, Stoch. Partial Differ. Equ. Anal. Comput. **2** (2014), no. 3,
  353–407, DOI `10.1007/s40072-014-0035-5`.
* F. J. Delgado-Vences and M. Sanz-Solé, *Approximation of a stochastic wave equation in dimension
  three, with application to a support theorem in Hölder norm*, Bernoulli **20** (2014), no. 4,
  2169–2216, DOI `10.3150/13-bej554`.
* F. Masiero and E. Priola, *Well-posedness of semilinear stochastic wave equations with Hölder
  continuous coefficients*, J. Differential Equations **263** (2017), no. 3, 1773–1812,
  DOI `10.1016/j.jde.2017.03.031`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set intervalIntegral

namespace PaperLib.MeasureTheory

/-! ### 1. Spatial Difference Operator, Seminorms, and Rescaled Bounds -/

section SpatialDiffAndCovSup

/-- Spatial translation difference operator `Dg(x, y) = g(x + y) - g(x)`. -/
def spatialDiffOp {G E : Type*} [Add G] [Sub E] (g : G → E) (x y : G) : E :=
  g (x + y) - g x

/-- Evaluation formula for `PaperLib.MeasureTheory.spatialDiffOp`. -/
@[grind =] theorem spatialDiffOp_apply {G E : Type*} [Add G] [Sub E] (g : G → E)
    (x y : G) :
    spatialDiffOp g x y = g (x + y) - g x := by
  rw [spatialDiffOp]

/-- Evaluating `PaperLib.MeasureTheory.spatialDiffOp` at zero increment `y = 0` gives `0`. -/
theorem spatialDiffOp_zero {G E : Type*} [AddZeroClass G] [AddGroup E]
    (g : G → E) (x : G) :
    spatialDiffOp g x 0 = 0 := by
  simp [spatialDiffOp_apply]

/-- Supremum norm `‖φ‖_∞ = sSup (Set.range (fun x ↦ |φ x|))` of a real-valued function on `E`. -/
def covFactorSup {E : Type*} (φ : E → ℝ) : ℝ :=
  sSup (Set.range (fun x ↦ |φ x|))

/-- Evaluation formula for `PaperLib.MeasureTheory.covFactorSup`. -/
@[grind =] theorem covFactorSup_apply {E : Type*} (φ : E → ℝ) :
    covFactorSup φ = sSup (Set.range (fun x ↦ |φ x|)) := by
  rw [covFactorSup]

/-- The supremum seminorm `covFactorSup φ` is always nonnegative. -/
theorem covFactorSup_nonneg {E : Type*} (φ : E → ℝ) :
    0 ≤ covFactorSup φ := by
  rw [covFactorSup_apply]
  exact Real.sSup_nonneg (fun _ ⟨x, hx⟩ ↦ hx ▸ abs_nonneg (φ x))

/-- Pointwise bound `|φ x| ≤ covFactorSup φ` when `x ↦ |φ x|` has bounded range. -/
theorem abs_le_covFactorSup_of_bddAbove {E : Type*} {φ : E → ℝ}
    (hφ : BddAbove (Set.range (fun x ↦ |φ x|))) (x : E) :
    |φ x| ≤ covFactorSup φ := by
  rw [covFactorSup_apply]
  exact le_csSup hφ ⟨x, rfl⟩

/-- Upper bound `covFactorSup φ ≤ M` on any nonempty domain when `∀ x, |φ x| ≤ M`. -/
theorem covFactorSup_le {E : Type*} [Nonempty E] {φ : E → ℝ} {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) :
    covFactorSup φ ≤ M := by
  rw [covFactorSup_apply]
  exact csSup_le (Set.range_nonempty _) (fun _ ⟨x, hx⟩ ↦ hx ▸ hM x)

/-- Gradient Lipschitz seminorm `L_φ = sSup (Set.range (fun x ↦ ‖fderiv ℝ φ x‖))` of a real-valued
function on a real seminormed space `E`. -/
def covFactorLipschitz {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) : ℝ :=
  sSup (Set.range (fun x ↦ ‖fderiv ℝ φ x‖))

/-- Evaluation formula for `PaperLib.MeasureTheory.covFactorLipschitz`. -/
@[grind =] theorem covFactorLipschitz_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E → ℝ) :
    covFactorLipschitz φ = sSup (Set.range (fun x ↦ ‖fderiv ℝ φ x‖)) := by
  rw [covFactorLipschitz]

/-- The gradient Lipschitz seminorm `covFactorLipschitz φ` is always nonnegative. -/
theorem covFactorLipschitz_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) :
    0 ≤ covFactorLipschitz φ := by
  rw [covFactorLipschitz_apply]
  exact Real.sSup_nonneg (fun _ ⟨x, hx⟩ ↦ hx ▸ norm_nonneg (fderiv ℝ φ x))

/-- Pointwise derivative norm bound `‖fderiv ℝ φ x‖ ≤ covFactorLipschitz φ` when
`x ↦ ‖fderiv ℝ φ x‖` has bounded range. -/
theorem norm_fderiv_le_covFactorLipschitz_of_bddAbove {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ}
    (hφ : BddAbove (Set.range (fun x ↦ ‖fderiv ℝ φ x‖))) (x : E) :
    ‖fderiv ℝ φ x‖ ≤ covFactorLipschitz φ := by
  rw [covFactorLipschitz_apply]
  exact le_csSup hφ ⟨x, rfl⟩

/-- Global Lipschitz estimate `|φ x - φ y| ≤ covFactorLipschitz φ * ‖x - y‖` for any globally
Fréchet differentiable `φ : E → ℝ` with bounded derivative range on a real seminormed space. -/
theorem abs_sub_le_covFactorLipschitz_of_bddAbove {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hdiff : Differentiable ℝ φ)
    (hφ : BddAbove (Set.range (fun x ↦ ‖fderiv ℝ φ x‖))) (x y : E) :
    |φ x - φ y| ≤ covFactorLipschitz φ * ‖x - y‖ := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (φ ∘ γ) ((fderiv ℝ φ (γ t)) (x - y)) (Set.Icc 0 1) t := by
    intro t _
    have hL : HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) := (hdiff (γ t)).hasFDerivAt
    have ho1 := hL.isLittleO.comp_tendsto (hγ_cont.tendsto t)
    have hsub : ∀ s : ℝ, γ s - γ t = (s - t) • (x - y) := fun s ↦ by
      simp [γ, sub_smul]
    have hO : (fun s : ℝ ↦ γ s - γ t) =O[nhds t] (fun s : ℝ ↦ s - t) := by
      refine Asymptotics.IsBigO.of_bound ‖x - y‖ (Eventually.of_forall fun s ↦ ?_)
      rw [hsub s, norm_smul, Real.norm_eq_abs]
      exact (mul_comm _ _).le
    have ho2 := ho1.trans_isBigO hO
    have hlin : ∀ s : ℝ, (fderiv ℝ φ (γ t)) (γ s - γ t) =
        (s - t) • (fderiv ℝ φ (γ t)) (x - y) := fun s ↦ by
      rw [hsub s, map_smul]
    have ho3 :
        (fun s : ℝ ↦ (φ ∘ γ) s - (φ ∘ γ) t - (s - t) • (fderiv ℝ φ (γ t)) (x - y)) =o[nhds t]
          (fun s : ℝ ↦ s - t) := by
      dsimp only [Function.comp_def] at ho2 ⊢
      simpa only [hlin] using ho2
    rw [hasDerivWithinAt_iff_isLittleO]
    exact ho3.mono nhdsWithin_le_nhds
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(fderiv ℝ φ (γ t)) (x - y)‖ ≤ covFactorLipschitz φ * ‖x - y‖ := fun t _ ↦
    ((fderiv ℝ φ (γ t)).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_covFactorLipschitz_of_bddAbove hφ (γ t))
        (norm_nonneg _))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [γ, Real.norm_eq_abs] using hmvt

section AdmissibleSeminorms

variable {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {δ : ℝ}

/-- For an admissible covariance factor `φ`, the range of `x ↦ |φ x|` is bounded above. -/
theorem bddAbove_abs_range (hφ : IsAdmissibleCovFactor φ δ) :
    BddAbove (Set.range (fun x ↦ |φ x|)) := by
  obtain ⟨M, _, hM⟩ := hφ.exists_bound
  exact ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hM x⟩

/-- Every admissible covariance factor `φ` satisfies `|φ x| ≤ covFactorSup φ`. -/
theorem abs_le_covFactorSup (hφ : IsAdmissibleCovFactor φ δ) (x : EuclideanSpace ℝ (Fin 3)) :
    |φ x| ≤ covFactorSup φ :=
  abs_le_covFactorSup_of_bddAbove (bddAbove_abs_range hφ) x

/-- Every admissible covariance factor `φ` has strictly positive supremum norm
`0 < covFactorSup φ`. -/
theorem covFactorSup_pos (hφ : IsAdmissibleCovFactor φ δ) :
    0 < covFactorSup φ :=
  lt_of_lt_of_le (hφ.pos 0) ((le_abs_self (φ 0)).trans (abs_le_covFactorSup hφ 0))

/-- For an admissible covariance factor `φ`, the range of `x ↦ ‖fderiv ℝ φ x‖` is bounded
above. -/
theorem bddAbove_norm_fderiv_range (hφ : IsAdmissibleCovFactor φ δ) :
    BddAbove (Set.range (fun x ↦ ‖fderiv ℝ φ x‖)) := by
  obtain ⟨M₁, _, hM₁⟩ := hφ.exists_fderiv_bound
  exact ⟨M₁, fun _ ⟨x, hx⟩ ↦ hx ▸ hM₁ x⟩

/-- Every admissible covariance factor `φ` satisfies `‖fderiv ℝ φ x‖ ≤ covFactorLipschitz φ`. -/
theorem norm_fderiv_le_covFactorLipschitz (hφ : IsAdmissibleCovFactor φ δ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ φ x‖ ≤ covFactorLipschitz φ :=
  norm_fderiv_le_covFactorLipschitz_of_bddAbove (bddAbove_norm_fderiv_range hφ) x

/-- Global Lipschitz estimate with sharp constant `covFactorLipschitz φ`:
`|φ x - φ y| ≤ covFactorLipschitz φ * ‖x - y‖`. -/
theorem abs_sub_le_covFactorLipschitz (hφ : IsAdmissibleCovFactor φ δ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    |φ x - φ y| ≤ covFactorLipschitz φ * ‖x - y‖ :=
  abs_sub_le_covFactorLipschitz_of_bddAbove hφ.differentiable (bddAbove_norm_fderiv_range hφ) x y

end AdmissibleSeminorms

/-- Exact evaluation witness in arbitrary dimension `d : ℕ`: for every `σ : ℝ`,
`covFactorSup (gaussianCovFactor (d := d) σ) = 1`. -/
theorem covFactorSup_gaussianCovFactor {d : ℕ} (σ : ℝ) :
    covFactorSup (gaussianCovFactor (d := d) σ) = 1 := by
  have hle : ∀ x : EuclideanSpace ℝ (Fin d), |gaussianCovFactor σ x| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (gaussianCovFactor_pos σ x)]
    exact gaussianCovFactor_le_one σ x
  refine le_antisymm (covFactorSup_le hle) ?_
  have hbdd :
      BddAbove (Set.range (fun x : EuclideanSpace ℝ (Fin d) ↦ |gaussianCovFactor σ x|)) :=
    ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ hle x⟩
  have h0 : |gaussianCovFactor σ (0 : EuclideanSpace ℝ (Fin d))| = 1 := by
    simp [gaussianCovFactor_apply]
  simpa only [h0] using abs_le_covFactorSup_of_bddAbove hbdd (0 : EuclideanSpace ℝ (Fin d))

/-- Pointwise covariance difference inequality on `EuclideanSpace ℝ (Fin d)`:
`|f_{φ, β}(x) - f_{φ, β}(y)| ≤ |φ(x) - φ(y)| k_β(y) + |φ(x)| |k_β(x) - k_β(y)|`. -/
theorem abs_spatialCovDensity_sub_le {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |spatialCovDensity φ β x - spatialCovDensity φ β y| ≤
      |φ x - φ y| * rieszKernel β y + |φ x| * |rieszKernel β x - rieszKernel β y| := by
  have hsplit : spatialCovDensity φ β x - spatialCovDensity φ β y =
      (φ x - φ y) * rieszKernel β y + φ x * (rieszKernel β x - rieszKernel β y) := by
    rw [spatialCovDensity_apply, spatialCovDensity_apply]
    ring
  calc
    |spatialCovDensity φ β x - spatialCovDensity φ β y|
        ≤ |(φ x - φ y) * rieszKernel β y| + |φ x * (rieszKernel β x - rieszKernel β y)| := by
      rw [hsplit]; exact abs_add_le _ _
    _ = |φ x - φ y| * rieszKernel β y + |φ x| * |rieszKernel β x - rieszKernel β y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (rieszKernel_nonneg β y)]

/-- General radial-rescaling Lipschitz bound on a real seminormed space:
`|φ (a • η - ξ) - φ (η - ξ)| ≤ L * (|a - 1| * ‖η‖)` whenever `φ` is `L`-Lipschitz. -/
theorem abs_sub_rescaled_le_mul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {L : ℝ} (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (a : ℝ) (ξ η : E) :
    |φ (a • η - ξ) - φ (η - ξ)| ≤ L * (|a - 1| * ‖η‖) := by
  have hsub : (a • η - ξ) - (η - ξ) = (a - 1) • η := by
    rw [sub_sub_sub_cancel_right, sub_smul, one_smul]
  have hnorm : ‖(a • η - ξ) - (η - ξ)‖ = |a - 1| * ‖η‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs]
  exact hnorm ▸ hL (a • η - ξ) (η - ξ)

/-- Combined pointwise radial-rescaling covariance bound on `EuclideanSpace ℝ (Fin d)` for
globally `L`-Lipschitz and `M`-bounded `φ`. -/
theorem abs_spatialCovDensity_rescaled_sub_le_of_bound {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L M β : ℝ}
    (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hM : ∀ x, |φ x| ≤ M)
    (a : ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) :
    |spatialCovDensity φ β (a • η - ξ) - spatialCovDensity φ β (η - ξ)| ≤
      L * (|a - 1| * ‖η‖) * rieszKernel β (η - ξ) +
        M * |rieszKernel β (a • η - ξ) - rieszKernel β (η - ξ)| := by
  have h1 := abs_spatialCovDensity_sub_le φ β (a • η - ξ) (η - ξ)
  have h2 := abs_sub_rescaled_le_mul hL a ξ η
  have h3 := hM (a • η - ξ)
  have hk := rieszKernel_nonneg (d := d) β (η - ξ)
  have habs : 0 ≤ |rieszKernel β (a • η - ξ) - rieszKernel β (η - ξ)| := abs_nonneg _
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right h2 hk)
    (mul_le_mul_of_nonneg_right h3 habs))

end SpatialDiffAndCovSup

/-! ### 2. Outer-Region Riesz Bounds, Fractional Difference Lemma, and Radial Integrals -/

section FractionalDiffAndBallIntegrals

/-- Reverse triangle lower bound on segments `[0, 1]`: `‖w‖ - ‖y‖ ≤ ‖w + s • y‖` for
`s ∈ [0, 1]`. -/
theorem norm_add_smul_ge_norm_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {w y : E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖w‖ - ‖y‖ ≤ ‖w + s • y‖ := by
  have hsy : ‖s • y‖ ≤ ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (norm_nonneg y) hs1
  have htri : ‖w‖ ≤ ‖w + s • y‖ + ‖s • y‖ := by
    simpa [add_comm, add_sub_cancel_right] using norm_le_norm_add_norm_sub' w (-(s • y))
  linarith

/-- Outer-region norm domination: when `2 * ‖y‖ ≤ ‖w‖` and `s ∈ [0, 1]`,
`‖w‖ / 2 ≤ ‖w + s • y‖`. -/
theorem norm_add_smul_ge_half_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {w y : E} {s : ℝ} (hw : 2 * ‖y‖ ≤ ‖w‖) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖w‖ / 2 ≤ ‖w + s • y‖ := by
  have hsub := norm_add_smul_ge_norm_sub (w := w) (y := y) hs0 hs1
  linarith

/-- Outer-region Riesz kernel domination: for `β ≥ 0`, `2 * ‖y‖ ≤ ‖w‖`, and `s ∈ [0, 1]`,
`k_β(w + s • y) ≤ 2 ^ β * k_β(w)`. -/
theorem rieszKernel_add_smul_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {w y : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hw : 2 * ‖y‖ ≤ ‖w‖) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    rieszKernel β (w + s • y) ≤ 2 ^ β * rieszKernel β w := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [norm_zero] at hw
    have hy0 : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg y])
    subst hy0
    rw [smul_zero, add_zero]
    exact le_mul_of_one_le_left (rieszKernel_nonneg _ _) (Real.one_le_rpow one_le_two hβ)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hhalf : ‖w‖ / 2 ≤ ‖w + s • y‖ := norm_add_smul_ge_half_norm hw hs0 hs1
    have hhalf_pos : 0 < ‖w‖ / 2 := half_pos hw_pos
    have hpow : ‖w + s • y‖ ^ (-β) ≤ (‖w‖ / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hhalf (neg_nonpos.mpr hβ)
    have hscale : (‖w‖ / 2) ^ (-β) = 2 ^ β * ‖w‖ ^ (-β) := by
      rw [div_eq_mul_inv, Real.mul_rpow hw_pos.le (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    rw [rieszKernel_apply, rieszKernel_apply]
    exact hpow.trans_eq hscale

/-- Outer-region difference bound for `k_β` when `β ≥ 0` and `2 * ‖y‖ ≤ ‖w‖`:
`|Dk_β(w, y)| ≤ β * 2 ^ (β + 1) * k_{β + 1}(w) * ‖y‖`. -/
theorem abs_spatialDiffOp_rieszKernel_outer_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {w y : EuclideanSpace ℝ (Fin d)} (hw : 2 * ‖y‖ ≤ ‖w‖) :
    |spatialDiffOp (rieszKernel β) w y| ≤ β * 2 ^ (β + 1) * rieszKernel (β + 1) w * ‖y‖ := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [norm_zero] at hw
    have hy0 : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg y])
    subst hy0
    simp [spatialDiffOp_apply]
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [spatialDiffOp_apply, rieszKernel_apply]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let c : ℝ := ‖w‖ / 2
  have hc_pos : 0 < c := half_pos hw_pos
  have hnorm_half : c ≤ ‖w + y‖ := by
    simpa only [one_smul, c] using norm_add_smul_ge_half_norm hw zero_le_one le_rfl
  have hw_mem : ‖w‖ ∈ Set.Ici c := by change c ≤ ‖w‖; dsimp only [c]; linarith
  have hwy_mem : ‖w + y‖ ∈ Set.Ici c := hnorm_half
  have hderiv : ∀ s ∈ Set.Ici c,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ (-β)) ((-β) * s ^ (-β - 1)) (Set.Ici c) s :=
    fun s hs ↦ (Real.hasDerivAt_rpow_const (Or.inl (hc_pos.trans_le hs).ne')).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ici c,
      ‖(-β) * s ^ (-β - 1)‖ ≤ β * 2 ^ (β + 1) * ‖w‖ ^ (-β - 1) := by
    intro s hs
    have hpow : s ^ (-β - 1) ≤ c ^ (-β - 1) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hs (by linarith)
    have hc_eq : c ^ (-β - 1) = 2 ^ (β + 1) * ‖w‖ ^ (-β - 1) := by
      dsimp only [c]
      rw [div_eq_mul_inv, Real.mul_rpow hw_pos.le (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
      congr 2; ring
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hβ_pos,
      abs_of_nonneg (Real.rpow_nonneg (hc_pos.trans_le hs).le _)]
    calc
      β * s ^ (-β - 1) ≤ β * c ^ (-β - 1) := mul_le_mul_of_nonneg_left hpow hβ_pos.le
      _ = β * 2 ^ (β + 1) * ‖w‖ ^ (-β - 1) := by rw [hc_eq]; ring
  have hmvt := (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    hw_mem hwy_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdiff : |‖w + y‖ - ‖w‖| ≤ ‖y‖ := by
    simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (w + y) w
  have hexp : -β - 1 = -(β + 1) := by ring
  calc
    |spatialDiffOp (rieszKernel β) w y|
        ≤ β * 2 ^ (β + 1) * ‖w‖ ^ (-β - 1) * |‖w + y‖ - ‖w‖| := by
      simpa only [spatialDiffOp_apply, rieszKernel_apply] using hmvt
    _ ≤ β * 2 ^ (β + 1) * rieszKernel (β + 1) w * ‖y‖ := by
      rw [rieszKernel_apply, ← hexp]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)

/-- Dalang–Sanz-Solé Lemma 2.6(a): fractional Riesz kernel difference inequality on
`EuclideanSpace ℝ (Fin d)` for all `β > 0`, `αtilde ∈ [0, 1]`, and `u, z`. -/
theorem abs_spatialDiffOp_rieszKernel_le_rpow_mul {d : ℕ} {β αtilde : ℝ}
    (hβ : 0 < β) (hα0 : 0 ≤ αtilde) (hα1 : αtilde ≤ 1) (u z : EuclideanSpace ℝ (Fin d)) :
    |spatialDiffOp (rieszKernel β) u z| ≤
      (3 ^ αtilde + max (2 ^ αtilde) (β * 2 ^ (β + 1))) * ‖z‖ ^ αtilde *
        (rieszKernel (αtilde + β) (u + z) + rieszKernel (αtilde + β) u) := by
  let C : ℝ := 3 ^ αtilde + max (2 ^ αtilde) (β * 2 ^ (β + 1))
  have h3_ge : (1 : ℝ) ≤ 3 ^ αtilde := Real.one_le_rpow (by norm_num) hα0
  have hC_ge : 3 ^ αtilde ≤ C := le_add_of_nonneg_right (by positivity)
  have hC_mvt : β * 2 ^ (β + 1) ≤ C :=
    (le_max_right _ _).trans (le_add_of_nonneg_left (by positivity))
  have hC_pos : 0 ≤ C := by positivity
  by_cases hz : z = 0
  · subst hz
    simp only [spatialDiffOp_apply, add_zero, sub_self, abs_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC_pos (Real.rpow_nonneg le_rfl _))
      (add_nonneg (rieszKernel_nonneg _ _) (rieszKernel_nonneg _ _))
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hu : u = 0
  · subst hu
    rw [spatialDiffOp_apply, zero_add, rieszKernel_zero hβ.ne', sub_zero,
      abs_of_nonneg (rieszKernel_nonneg _ _)]
    have hsplit : rieszKernel β z = ‖z‖ ^ αtilde * rieszKernel (αtilde + β) z := by
      rw [rieszKernel_apply, rieszKernel_apply, ← Real.rpow_add hz_pos]
      congr 1; ring
    calc
      rieszKernel β z = 1 * ‖z‖ ^ αtilde * rieszKernel (αtilde + β) z := by
        rw [one_mul, hsplit]
      _ ≤ C * ‖z‖ ^ αtilde * (rieszKernel (αtilde + β) z + rieszKernel (αtilde + β) 0) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (h3_ge.trans hC_ge) (Real.rpow_nonneg hz_pos.le _))
          (le_add_of_nonneg_right (rieszKernel_nonneg _ _)) (rieszKernel_nonneg _ _)
          (by positivity)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_cases huz : u + z = 0
  · have hu_eq : u = -z := eq_neg_of_add_eq_zero_left huz
    rw [spatialDiffOp_apply, huz, rieszKernel_zero hβ.ne', zero_sub, abs_neg,
      abs_of_nonneg (rieszKernel_nonneg _ _)]
    have hsplit : rieszKernel β u = ‖z‖ ^ αtilde * rieszKernel (αtilde + β) u := by
      rw [rieszKernel_apply, rieszKernel_apply, hu_eq, norm_neg, ← Real.rpow_add hz_pos]
      congr 1; ring
    calc
      rieszKernel β u = 1 * ‖z‖ ^ αtilde * rieszKernel (αtilde + β) u := by
        rw [one_mul, hsplit]
      _ ≤ C * ‖z‖ ^ αtilde * (rieszKernel (αtilde + β) 0 + rieszKernel (αtilde + β) u) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (h3_ge.trans hC_ge) (Real.rpow_nonneg hz_pos.le _))
          (le_add_of_nonneg_left (rieszKernel_nonneg _ _)) (rieszKernel_nonneg _ _)
          (by positivity)
  have huz_pos : 0 < ‖u + z‖ := norm_pos_iff.mpr huz
  rcases le_or_gt ‖u‖ (2 * ‖z‖) with hle | hgt
  · have huz_le : ‖u + z‖ ≤ 3 * ‖z‖ := (norm_add_le u z).trans (by linarith)
    have hpow1 : ‖u + z‖ ^ αtilde ≤ 3 ^ αtilde * ‖z‖ ^ αtilde := by
      simpa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hz_pos.le] using
        Real.rpow_le_rpow (norm_nonneg _) huz_le hα0
    have hpow2 : ‖u‖ ^ αtilde ≤ 3 ^ αtilde * ‖z‖ ^ αtilde := by
      have h2le3 : ‖u‖ ≤ 3 * ‖z‖ := hle.trans (by linarith)
      simpa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hz_pos.le] using
        Real.rpow_le_rpow (norm_nonneg _) h2le3 hα0
    have hk1 : rieszKernel β (u + z) = ‖u + z‖ ^ αtilde * rieszKernel (αtilde + β) (u + z) := by
      rw [rieszKernel_apply, rieszKernel_apply, ← Real.rpow_add huz_pos]
      congr 1; ring
    have hk2 : rieszKernel β u = ‖u‖ ^ αtilde * rieszKernel (αtilde + β) u := by
      rw [rieszKernel_apply, rieszKernel_apply, ← Real.rpow_add hu_pos]
      congr 1; ring
    calc
      |spatialDiffOp (rieszKernel β) u z|
          ≤ rieszKernel β (u + z) + rieszKernel β u := by
        rw [spatialDiffOp_apply]
        exact (abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (rieszKernel_nonneg _ _)))
          (le_of_eq (abs_of_nonneg (rieszKernel_nonneg _ _))))
      _ = ‖u + z‖ ^ αtilde * rieszKernel (αtilde + β) (u + z) +
            ‖u‖ ^ αtilde * rieszKernel (αtilde + β) u := by rw [hk1, hk2]
      _ ≤ (3 ^ αtilde * ‖z‖ ^ αtilde) * rieszKernel (αtilde + β) (u + z) +
            (3 ^ αtilde * ‖z‖ ^ αtilde) * rieszKernel (αtilde + β) u :=
        add_le_add
          (mul_le_mul_of_nonneg_right hpow1 (rieszKernel_nonneg _ _))
          (mul_le_mul_of_nonneg_right hpow2 (rieszKernel_nonneg _ _))
      _ = 3 ^ αtilde * ‖z‖ ^ αtilde *
            (rieszKernel (αtilde + β) (u + z) + rieszKernel (αtilde + β) u) := by ring
      _ ≤ C * ‖z‖ ^ αtilde * (rieszKernel (αtilde + β) (u + z) + rieszKernel (αtilde + β) u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hz_pos.le _))
          (add_nonneg (rieszKernel_nonneg _ _) (rieszKernel_nonneg _ _))
  · have houter := abs_spatialDiffOp_rieszKernel_outer_le hβ.le hgt.le
    have hratio_le : ‖z‖ / ‖u‖ ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
    have hratio_rpow : ‖z‖ / ‖u‖ ≤ (‖z‖ / ‖u‖) ^ αtilde := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hz_pos hu_pos) hratio_le hα1
    have hratio_mul : rieszKernel (β + 1) u * ‖z‖ ≤ ‖z‖ ^ αtilde * rieszKernel (αtilde + β) u := by
      have h1 : rieszKernel (β + 1) u * ‖z‖ = (‖z‖ / ‖u‖) * ‖u‖ ^ (-β) := by
        rw [rieszKernel_apply]
        have hexp : -(β + 1) = (-1 : ℝ) + (-β) := by ring
        rw [hexp, Real.rpow_add hu_pos, Real.rpow_neg_one, div_eq_mul_inv]
        ring
      have h2 : (‖z‖ / ‖u‖) ^ αtilde * ‖u‖ ^ (-β) =
          ‖z‖ ^ αtilde * rieszKernel (αtilde + β) u := by
        rw [Real.div_rpow hz_pos.le hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le,
          rieszKernel_apply, mul_assoc, ← Real.rpow_add hu_pos]
        congr 2; ring
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_right hratio_rpow (Real.rpow_nonneg hu_pos.le _)
    calc
      |spatialDiffOp (rieszKernel β) u z|
          ≤ β * 2 ^ (β + 1) * (rieszKernel (β + 1) u * ‖z‖) := by
        simpa only [mul_assoc] using houter
      _ ≤ C * (‖z‖ ^ αtilde * rieszKernel (αtilde + β) u) :=
        mul_le_mul hC_mvt hratio_mul (mul_nonneg (rieszKernel_nonneg _ _) (norm_nonneg _)) hC_pos
      _ ≤ C * ‖z‖ ^ αtilde * (rieszKernel (αtilde + β) (u + z) + rieszKernel (αtilde + β) u) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (rieszKernel_nonneg _ _)) (Real.rpow_nonneg hz_pos.le _)) hC_pos

private lemma radial_rpow_mul_eq {d : ℕ} [NeZero d] {β ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (d - 1) * ρ ^ (-β) = ρ ^ ((d : ℝ) - 1 - β) := by
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  rw [← Real.rpow_natCast ρ (d - 1), Nat.cast_sub hd_pos, Nat.cast_one, ← Real.rpow_add hρ]
  ring_nf

/-- Interval integrability of the `d`-dimensional radial Riesz integrand on `[0, R]` for
`d ≠ 0`, `β < d`, and `0 ≤ R`. -/
theorem intervalIntegrable_radial_rieszKernel_ball {d : ℕ} [NeZero d] {β R : ℝ}
    (hβ : β < d) (hR : 0 ≤ R) :
    IntervalIntegrable
      (fun ρ : ℝ ↦ (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ρ ^ (d - 1) * ρ ^ (-β))
      volume 0 R := by
  let c : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hint : IntervalIntegrable (fun ρ : ℝ ↦ c * ρ ^ ((d : ℝ) - 1 - β)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c
  refine hint.congr fun ρ hρ ↦ ?_
  rw [uIoc_of_le hR] at hρ
  dsimp only [c]
  rw [← radial_rpow_mul_eq (d := d) hρ.1]
  ring

/-- Exact 1D radial Riesz ball integral on `[0, R]` for `d ≠ 0`, `β < d`, and `0 ≤ R`. -/
theorem integral_radial_rieszKernel_ball_eq {d : ℕ} [NeZero d] {β R : ℝ}
    (hβ : β < d) (hR : 0 ≤ R) :
    ∫ ρ in (0 : ℝ)..R,
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ρ ^ (d - 1) * ρ ^ (-β) =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ ((d : ℝ) - β) / ((d : ℝ) - β)) := by
  let c : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hcongr :
      ∫ ρ in (0 : ℝ)..R, c * ρ ^ (d - 1) * ρ ^ (-β) =
        ∫ ρ in (0 : ℝ)..R, c * ρ ^ ((d : ℝ) - 1 - β) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hR]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    rw [mul_assoc, radial_rpow_mul_eq (d := d) hρ.1]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : (d : ℝ) - 1 - β + 1 ≠ 0), sub_zero]
  have hexp : (d : ℝ) - 1 - β + 1 = (d : ℝ) - β := by ring
  rw [hexp]

/-- Exact correspondence between the 1D radial integral on `[0, R]` and the `d`-dimensional ball
integral `∫ w in ball 0 R, k_β(w)` for `d ≠ 0`, `β < d`, and `0 ≤ R`. -/
theorem integral_radial_rieszKernel_ball {d : ℕ} [NeZero d] {β R : ℝ}
    (hβ : β < d) (hR : 0 ≤ R) :
    ∫ ρ in (0 : ℝ)..R,
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ρ ^ (d - 1) * ρ ^ (-β) =
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, rieszKernel β w := by
  rw [integral_radial_rieszKernel_ball_eq hβ hR, integral_rieszKernel_ball hβ hR]

/-- Interval integrability of the 3D radial density `4π ρ^2 ρ^(-β)` on `[0, R]` for `β < 3` and
`0 ≤ R`. -/
theorem intervalIntegrable_radial_rieszKernel_ball_fin_three {β R : ℝ}
    (hβ : β < 3) (hR : 0 ≤ R) :
    IntervalIntegrable (fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ 2 * ρ ^ (-β)) volume 0 R := by
  have h := intervalIntegrable_radial_rieszKernel_ball (d := 3) (by norm_num; exact hβ) hR
  simpa only [Nat.cast_ofNat, three_mul_volumeReal_unitBall_fin_three] using h

/-- Exact correspondence between the 1D radial integral on `[0, R]` and the 3D ball integral
`∫ w in ball 0 R, k_β(w)` for `β < 3` and `0 ≤ R`. -/
theorem integral_radial_rieszKernel_ball_fin_three {β R : ℝ}
    (hβ : β < 3) (hR : 0 ≤ R) :
    ∫ ρ in (0 : ℝ)..R, 4 * Real.pi * ρ ^ 2 * ρ ^ (-β) =
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, rieszKernel β w := by
  have h := integral_radial_rieszKernel_ball (d := 3) (by norm_num; exact hβ) hR
  simpa only [Nat.cast_ofNat, three_mul_volumeReal_unitBall_fin_three] using h

/-- Exterior integrability of the `d`-dimensional radial Riesz integrand on `(R, ∞)` for `d ≠ 0`,
`d < β`, and `0 < R`. -/
theorem integrableOn_radial_rieszKernel_compl_closedBall {d : ℕ} [NeZero d] {β R : ℝ}
    (hβ : (d : ℝ) < β) (hR : 0 < R) :
    IntegrableOn
      (fun ρ : ℝ ↦ (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ρ ^ (d - 1) * ρ ^ (-β))
      (Set.Ioi R) := by
  let c : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hint : IntegrableOn (fun ρ : ℝ ↦ c * ρ ^ ((d : ℝ) - 1 - β)) (Set.Ioi R) :=
    ((integrableOn_Ioi_rpow_iff hR (s := (d : ℝ) - 1 - β)).mpr (by linarith)).const_mul c
  refine hint.congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioi
  dsimp only [c]
  rw [← radial_rpow_mul_eq (d := d) (hR.trans hρ)]
  ring

/-- Exact 1D radial exterior Riesz integral on `(R, ∞)` for `d ≠ 0`, `d < β`, and `0 < R`. -/
theorem integral_radial_rieszKernel_compl_closedBall_eq {d : ℕ} [NeZero d] {β R : ℝ}
    (hβ : (d : ℝ) < β) (hR : 0 < R) :
    ∫ ρ in Set.Ioi R,
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ρ ^ (d - 1) * ρ ^ (-β) =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ ((d : ℝ) - β) / (β - (d : ℝ))) := by
  let c : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hcongr :
      ∫ ρ in Set.Ioi R, c * ρ ^ (d - 1) * ρ ^ (-β) =
        ∫ ρ in Set.Ioi R, c * ρ ^ ((d : ℝ) - 1 - β) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    rw [mul_assoc, radial_rpow_mul_eq (d := d) (hR.trans hρ)]
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : (d : ℝ) - 1 - β < -1) hR]
  have hexp : (d : ℝ) - 1 - β + 1 = (d : ℝ) - β := by ring
  have hden : (d : ℝ) - β = -(β - (d : ℝ)) := by ring
  rw [hexp, neg_div, hden, div_neg, neg_neg]

/-- Exact correspondence between the 1D radial exterior integral on `(R, ∞)` and the
`d`-dimensional exterior integral `∫ w in (closedBall 0 R)ᶜ, k_β(w)` for `d ≠ 0`, `d < β`, and
`0 < R`. -/
theorem integral_radial_rieszKernel_compl_closedBall {d : ℕ} [NeZero d] {β R : ℝ}
    (hβ : (d : ℝ) < β) (hR : 0 < R) :
    ∫ ρ in Set.Ioi R,
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ρ ^ (d - 1) * ρ ^ (-β) =
      ∫ w in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, rieszKernel β w := by
  rw [integral_radial_rieszKernel_compl_closedBall_eq hβ hR,
    integral_rieszKernel_compl_closedBall hβ hR]

/-- Exterior integrability of the 3D radial density `4π ρ^2 ρ^(-β)` on `(R, ∞)` for `3 < β` and
`0 < R`. -/
theorem integrableOn_radial_rieszKernel_compl_closedBall_fin_three {β R : ℝ}
    (hβ : 3 < β) (hR : 0 < R) :
    IntegrableOn (fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ 2 * ρ ^ (-β)) (Set.Ioi R) := by
  have h := integrableOn_radial_rieszKernel_compl_closedBall (d := 3) (by norm_num; exact hβ) hR
  simpa only [Nat.cast_ofNat, three_mul_volumeReal_unitBall_fin_three] using h

/-- Exact correspondence between the 1D radial exterior integral on `(R, ∞)` and the 3D exterior
integral `∫ w in (closedBall 0 R)ᶜ, k_β(w)` for `3 < β` and `0 < R`. -/
theorem integral_radial_rieszKernel_compl_closedBall_fin_three {β R : ℝ}
    (hβ : 3 < β) (hR : 0 < R) :
    ∫ ρ in Set.Ioi R, 4 * Real.pi * ρ ^ 2 * ρ ^ (-β) =
      ∫ w in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, rieszKernel β w := by
  have h := integral_radial_rieszKernel_compl_closedBall (d := 3) (by norm_num; exact hβ) hR
  simpa only [Nat.cast_ofNat, three_mul_volumeReal_unitBall_fin_three] using h

/-- Monotonicity of real powers on `[0, M]`: for `0 ≤ x ≤ M` and `0 < γ₁ ≤ γ₂`,
`x ^ γ₂ ≤ M ^ (γ₂ - γ₁) * x ^ γ₁`. -/
theorem rpow_le_rpow_sub_mul_rpow_of_le {x M γ₁ γ₂ : ℝ}
    (hx0 : 0 ≤ x) (hxM : x ≤ M) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    x ^ γ₂ ≤ M ^ (γ₂ - γ₁) * x ^ γ₁ := by
  by_cases hx : x = 0
  · have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ
    rw [hx, Real.zero_rpow hγ₂.ne', Real.zero_rpow hγ₁.ne', mul_zero]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hsplit : x ^ γ₂ = x ^ (γ₂ - γ₁) * x ^ γ₁ := by
      rw [← Real.rpow_add hx_pos]
      ring_nf
    have hle : x ^ (γ₂ - γ₁) ≤ M ^ (γ₂ - γ₁) :=
      Real.rpow_le_rpow hx0 hxM (sub_nonneg.mpr hγ)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx0 γ₁)

end FractionalDiffAndBallIntegrals

end PaperLib.MeasureTheory
