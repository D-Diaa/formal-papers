module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.Defs

import PaperLib.Probability.Diffusion.SquaredBesselCIR.Uniqueness
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticDifferentialEquation.GlobalLipschitzPicard
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Global Strong Existence and Pathwise Uniqueness for CIR Diffusions

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) global strong existence and pathwise uniqueness for the Cox–Ingersoll–Ross
($\mathrm{CIR}$) stochastic differential equation
$$\mathrm{d}X_t = (a + b X_t)\,\mathrm{d}t + c\sqrt{X_t}\,\mathrm{d}W_t$$
for all $a \ge 0$, $b, c \in \mathbb{R}$, and every $\mathcal{F}_0$-strongly measurable almost
surely nonnegative initial datum $\xi$, on an arbitrary filtered probability space
$(\Omega, \mathcal{A}, (\mathcal{F}_t)_{t \ge 0}, P)$ without right-continuity or completeness
assumptions on the filtration.

## Main declarations

* `PaperLib.ProbabilityTheory.existsUnique_isCIRProcess`: global strong existence and pathwise
  uniqueness of nonnegative solutions to the CIR SDE for all $a \ge 0$, $b, c \in \mathbb{R}$,
  and every $\mathcal{F}_0$-strongly measurable almost surely nonnegative initial datum $\xi$.

##
* `\label{thm:diffusion-cir-existence}`: `PaperLib.ProbabilityTheory.existsUnique_isCIRProcess`.

## References

* J. C. Cox, J. E. Ingersoll, Jr., and S. A. Ross, *A Theory of the Term Structure of Interest
  Rates*, Econometrica **53** (1985), no. 2, 385–407. DOI: `10.2307/1911242`.
* T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*,
  Journal of Mathematics of Kyoto University **11** (1971), no. 1, 155–167.
  DOI: `10.1215/kjm/1250523691`.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der
  mathematischen Wissenschaften **293**, Springer, Berlin, 1999, Chapter IX, §3, Theorem 3.5.
  DOI: `10.1007/978-3-662-06400-9`.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library **24**, North-Holland, Amsterdam, 1989, Chapter IV,
  Theorem 3.2. ISBN: `978-0-444-87378-1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Regularized Lipschitz Approximations and Pathwise Nonnegativity -/

section RegularizedApproximations

private def cirSigmaReg (c δ x : ℝ) : ℝ := c * (Real.sqrt (max x 0 + δ) - Real.sqrt δ)

private lemma cirSigmaReg_eq_zero_of_nonpos {c δ x : ℝ} (hx : x ≤ 0) :
    cirSigmaReg c δ x = 0 := by
  simp [cirSigmaReg, max_eq_right hx]

private lemma cirSigmaReg_lip {c δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |cirSigmaReg c δ x - cirSigmaReg c δ y| ≤ (|c| / (2 * Real.sqrt δ)) * |x - y| := by
  dsimp only [cirSigmaReg]
  rw [← mul_sub, abs_mul, sub_sub_sub_cancel_right]
  have h1 := Real.sqrt_le_sqrt (by linarith [le_max_right x 0] : δ ≤ max x 0 + δ)
  have h2 := Real.sqrt_le_sqrt (by linarith [le_max_right y 0] : δ ≤ max y 0 + δ)
  have hden_pos : 0 < Real.sqrt (max x 0 + δ) + Real.sqrt (max y 0 + δ) := by
    linarith [Real.sqrt_pos.mpr hδ]
  have hrat : |Real.sqrt (max x 0 + δ) - Real.sqrt (max y 0 + δ)| =
      |max x 0 - max y 0| / (Real.sqrt (max x 0 + δ) + Real.sqrt (max y 0 + δ)) := by
    rw [eq_div_iff hden_pos.ne', ← abs_of_pos hden_pos, ← abs_mul]; congr 1
    nlinarith [Real.sq_sqrt (by linarith [le_max_right x 0] : 0 ≤ max x 0 + δ),
      Real.sq_sqrt (by linarith [le_max_right y 0] : 0 ≤ max y 0 + δ)]
  have hmax : |max x 0 - max y 0| ≤ |x - y| := by
    rw [abs_le]; constructor
    · linarith [max_le (by linarith [le_max_left x 0, neg_le_abs (x - y)] : y ≤ max x 0 + |x - y|)
        (by linarith [le_max_right x 0, abs_nonneg (x - y)] : 0 ≤ max x 0 + |x - y|)]
    · linarith [max_le (by linarith [le_max_left y 0, le_abs_self (x - y)] : x ≤ max y 0 + |x - y|)
        (by linarith [le_max_right y 0, abs_nonneg (x - y)] : 0 ≤ max y 0 + |x - y|)]
  have hstep : |Real.sqrt (max x 0 + δ) - Real.sqrt (max y 0 + δ)| ≤
      |x - y| / (2 * Real.sqrt δ) := by
    rw [hrat]
    exact (div_le_div_of_nonneg_right hmax hden_pos.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))
  calc |c| * |Real.sqrt (max x 0 + δ) - Real.sqrt (max y 0 + δ)|
      ≤ |c| * (|x - y| / (2 * Real.sqrt δ)) := mul_le_mul_of_nonneg_left hstep (abs_nonneg c)
    _ = (|c| / (2 * Real.sqrt δ)) * |x - y| := by ring

private lemma cirSigmaReg_sub_sq_le {c δ δ' x y : ℝ}
    (hδ' : 0 < δ') (hδ : δ' ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (cirSigmaReg c δ x - cirSigmaReg c δ' y) ^ 2 ≤ 2 * c ^ 2 * |x - y| + 2 * c ^ 2 * δ := by
  dsimp only [cirSigmaReg]
  rw [max_eq_left hx, max_eq_left hy, ← mul_sub, mul_pow,
    show (Real.sqrt (x + δ) - Real.sqrt δ) - (Real.sqrt (y + δ') - Real.sqrt δ') =
      (Real.sqrt (x + δ) - Real.sqrt (y + δ)) +
        ((Real.sqrt (y + δ) - Real.sqrt (y + δ')) - (Real.sqrt δ - Real.sqrt δ')) by ring]
  have hA : (Real.sqrt (x + δ) - Real.sqrt (y + δ)) ^ 2 ≤ |x - y| := by
    simpa [add_sub_add_right_eq_sub] using
      sqrt_sub_sq_le_abs (add_nonneg hx (hδ'.le.trans hδ)) (add_nonneg hy (hδ'.le.trans hδ))
  have hB1 : 0 ≤ Real.sqrt (y + δ) - Real.sqrt (y + δ') :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hB2 : Real.sqrt (y + δ) - Real.sqrt (y + δ') ≤ Real.sqrt δ - Real.sqrt δ' := by
    have hd1 : 0 < Real.sqrt (y + δ) + Real.sqrt (y + δ') := by positivity
    have hd2 : 0 < Real.sqrt δ + Real.sqrt δ' :=
      add_pos (Real.sqrt_pos.mpr (hδ'.trans_le hδ)) (Real.sqrt_pos.mpr hδ')
    have hnum : Real.sqrt (y + δ) - Real.sqrt (y + δ') =
        (δ - δ') / (Real.sqrt (y + δ) + Real.sqrt (y + δ')) := (eq_div_iff hd1.ne').mpr <| by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y + δ), Real.sq_sqrt (by linarith : 0 ≤ y + δ')]
    have hnum2 : Real.sqrt δ - Real.sqrt δ' = (δ - δ') / (Real.sqrt δ + Real.sqrt δ') :=
      (eq_div_iff hd2.ne').mpr <| by
        nlinarith [Real.sq_sqrt (hδ'.le.trans hδ), Real.sq_sqrt hδ'.le]
    rw [hnum, hnum2]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hδ) hd2
      (add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith)))
  have hB3 : Real.sqrt δ - Real.sqrt δ' ≤ Real.sqrt δ := by linarith [Real.sqrt_nonneg δ']
  have hBsq :
      ((Real.sqrt (y + δ) - Real.sqrt (y + δ')) - (Real.sqrt δ - Real.sqrt δ')) ^ 2 ≤ δ := by
    have habs : |(Real.sqrt (y + δ) - Real.sqrt (y + δ')) - (Real.sqrt δ - Real.sqrt δ')| ≤
        Real.sqrt δ := by rw [abs_le]; constructor <;> linarith
    calc _ = |(Real.sqrt (y + δ) - Real.sqrt (y + δ')) - (Real.sqrt δ - Real.sqrt δ')| ^ 2 :=
            (sq_abs _).symm
      _ ≤ (Real.sqrt δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = δ := Real.sq_sqrt (hδ'.le.trans hδ)
  nlinarith [sq_nonneg c, sq_nonneg ((Real.sqrt (x + δ) - Real.sqrt (y + δ)) -
    ((Real.sqrt (y + δ) - Real.sqrt (y + δ')) - (Real.sqrt δ - Real.sqrt δ')))]

private lemma cirSigmaReg_sub_sqrt_sq_le {c δ x y : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (cirSigmaReg c δ x - c * Real.sqrt y) ^ 2 ≤ 2 * c ^ 2 * |x - y| + 2 * c ^ 2 * δ := by
  dsimp only [cirSigmaReg]
  rw [max_eq_left hx, ← mul_sub, mul_pow,
    show (Real.sqrt (x + δ) - Real.sqrt δ) - Real.sqrt y =
      (Real.sqrt x - Real.sqrt y) + ((Real.sqrt (x + δ) - Real.sqrt x) - Real.sqrt δ) by ring]
  have hA := sqrt_sub_sq_le_abs hx hy
  have h1 : 0 ≤ Real.sqrt (x + δ) - Real.sqrt x := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have h2 : Real.sqrt (x + δ) - Real.sqrt x ≤ Real.sqrt δ := by
    have hsq : Real.sqrt (x + δ) ≤ Real.sqrt x + Real.sqrt δ := by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg δ))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hδ.le]
      linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg δ)]
    linarith
  have hBsq : ((Real.sqrt (x + δ) - Real.sqrt x) - Real.sqrt δ) ^ 2 ≤ δ := by
    have habs : |(Real.sqrt (x + δ) - Real.sqrt x) - Real.sqrt δ| ≤ Real.sqrt δ := by
      rw [abs_le]; constructor <;> linarith
    calc _ = |(Real.sqrt (x + δ) - Real.sqrt x) - Real.sqrt δ| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = δ := Real.sq_sqrt hδ.le
  nlinarith [sq_nonneg c,
    sq_nonneg ((Real.sqrt x - Real.sqrt y) - ((Real.sqrt (x + δ) - Real.sqrt x) - Real.sqrt δ))]

private def negCube (z : ℝ) : ℝ := (max (-z) 0) ^ 3

private lemma hasDerivAt_negSq (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -3 * (max (-x) 0) ^ 2) (6 * max (-z) 0) z := by
  by_cases hneg : z < 0
  · have hd : HasDerivAt (fun x : ℝ ↦ -3 * (-x) ^ 2) (6 * (-z)) z := by
      have h1 := ((hasDerivAt_neg z).pow 2).const_mul (-3); convert h1 using 1; ring
    rw [max_eq_left (neg_nonneg.mpr hneg.le)]
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun x hx ↦ by
      have hx' : x < 0 := Set.mem_Iio.mp hx; dsimp only; rw [max_eq_left (by linarith)])
  · by_cases hpos : 0 < z
    · rw [max_eq_right (by linarith), mul_zero]
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun x hx ↦ by
          have hx' : 0 < x := Set.mem_Ioi.mp hx
          dsimp only; rw [max_eq_right (by linarith)]; norm_num)
    · have hz0 : z = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hz0
      rw [neg_zero, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have htend : Tendsto (fun t : ℝ ↦ 3 * |t|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul 3
      refine squeeze_zero_norm (fun t ↦ ?_) (htend.mono_left nhdsWithin_le_nhds)
      by_cases ht : t = 0
      · simp [ht]
      · have hle : max (-t) 0 ≤ |t| := max_le (neg_le_abs t) (abs_nonneg t)
        simp only [smul_eq_mul, zero_add, neg_zero, max_self, zero_pow two_ne_zero, mul_zero,
          sub_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_of_nonneg (le_max_right (-t) 0)]
        calc |t|⁻¹ * (3 * max (-t) 0 ^ 2)
            ≤ |t|⁻¹ * (3 * |t| ^ 2) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hle 2)
                  (by norm_num)) (inv_nonneg.mpr (abs_nonneg t))
          _ = 3 * |t| := by field_simp [abs_ne_zero.mpr ht]

private lemma hasDerivAt_negCube (z : ℝ) :
    HasDerivAt negCube (-3 * (max (-z) 0) ^ 2) z := by
  by_cases hneg : z < 0
  · have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ 3) (-3 * (-z) ^ 2) z := by
      have h1 := (hasDerivAt_neg z).pow 3; convert h1 using 1; ring
    rw [max_eq_left (neg_nonneg.mpr hneg.le)]
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun x hx ↦ by
      have hx' : x < 0 := Set.mem_Iio.mp hx
      simp only [negCube, max_eq_left (by linarith : 0 ≤ -x)])
  · by_cases hpos : 0 < z
    · rw [max_eq_right (by linarith), zero_pow two_ne_zero, mul_zero]
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun x hx ↦ by
          have hx' : 0 < x := Set.mem_Ioi.mp hx
          dsimp only [negCube]; rw [max_eq_right (by linarith)]; norm_num)
    · have hz0 : z = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hz0
      rw [neg_zero, max_self, zero_pow two_ne_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have htend : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      refine squeeze_zero_norm (fun t ↦ ?_) (htend.mono_left nhdsWithin_le_nhds)
      by_cases ht : t = 0
      · simp [ht, negCube]
      · have hle : max (-t) 0 ≤ |t| := max_le (neg_le_abs t) (abs_nonneg t)
        simp only [smul_eq_mul, zero_add, negCube, neg_zero, max_self,
          zero_pow (by norm_num : 3 ≠ 0), sub_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
          abs_of_nonneg (le_max_right (-t) 0)]
        calc |t|⁻¹ * max (-t) 0 ^ 3
            ≤ |t|⁻¹ * |t| ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hle 3)
                (inv_nonneg.mpr (abs_nonneg t))
          _ = t ^ 2 := by rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht]

private lemma contDiff_negCube : ContDiff ℝ 2 negCube := by
  have h1 : ContDiff ℝ 1 (fun z : ℝ ↦ -3 * (max (-z) 0) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_negSq z).differentiableAt, ?_⟩
    rw [show deriv (fun z : ℝ ↦ -3 * (max (-z) 0) ^ 2) = fun z ↦ 6 * max (-z) 0 from
      funext fun z ↦ (hasDerivAt_negSq z).deriv]
    exact continuous_const.mul (continuous_neg.max continuous_const)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_negCube z).differentiableAt, by simp, ?_⟩
  rwa [show deriv negCube = fun z ↦ -3 * (max (-z) 0) ^ 2 from
    funext fun z ↦ (hasDerivAt_negCube z).deriv]

private lemma exists_regCIR_solution.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b c δ M : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_bdd : ∀ ω, 0 ≤ ξ ω ∧ ξ ω ≤ M) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      IsItoProcess ℱ W P X (fun t ω ↦ a + b * X t ω) (fun t ω ↦ cirSigmaReg c δ (X t ω)) ∧
      BrownianIntegrable ℱ P (fun t ω ↦ cirSigmaReg c δ (X t ω)) ∧
      (∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) ∧ X 0 =ᵐ[P] ξ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let toE (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
  have htoE_cont : Continuous toE :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
  have hnormE (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
    have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq_eq_abs]
  have hnorm_toE (r : ℝ) : ‖toE r‖ = |r| := by simp [hnormE, toE]
  let bV : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ x ↦ toE (a + b * x.ofLp 0)
  let σV : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ x ↦ toE (cirSigmaReg c δ (x.ofLp 0))
  let X₀V : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ toE (ξ ω)
  have hX₀_meas : StronglyMeasurable[ℱ 0] X₀V := htoE_cont.comp_stronglyMeasurable hξ_meas
  have hX₀_lp : MemLp X₀V 2 P :=
    MemLp.of_bound (hX₀_meas.mono (ℱ.le 0)).aestronglyMeasurable (max M 0)
      (.of_forall fun ω ↦ by
        rw [hnorm_toE, abs_of_nonneg (hξ_bdd ω).1]; exact (hξ_bdd ω).2.trans (le_max_left M 0))
  obtain ⟨Xv, hXv, -⟩ := existsUnique_solvesItoSDE_of_lipschitz (b := bV) (σ := σV) hW hWc (A := 0)
    hX₀_meas hX₀_lp (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ ↦ continuous_const)
    (fun T ↦ by
      rw [show (fun ω : Ω ↦ sSup ((fun s ↦ ‖(0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) s ω‖) ''
          Set.Icc 0 T)) = fun _ ↦ (0 : ℝ) by
        ext ω; simp [Set.Nonempty.image_const (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T))]]
      exact memLp_const 0)
    (fun _ ↦ by let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact stronglyMeasurable_const)
    (fun _ ↦ by let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact stronglyMeasurable_const)
    (abs_nonneg b) (by positivity : 0 ≤ |c| / (2 * Real.sqrt δ))
    (fun t ω x y ↦ by
      rw [show bV t ω x - bV t ω y = toE (b * (x.ofLp 0 - y.ofLp 0)) by
        ext i; fin_cases i; simp [bV, toE]; ring, hnorm_toE, abs_mul, hnormE]; rfl)
    (fun t ω x y ↦ by
      rw [show σV t ω x - σV t ω y =
        toE (cirSigmaReg c δ (x.ofLp 0) - cirSigmaReg c δ (y.ofLp 0))
        by ext i; fin_cases i; simp [σV, toE], hnorm_toE, hnormE]
      exact cirSigmaReg_lip hδ (x.ofLp 0) (y.ofLp 0))
    (fun T ↦ by
      rw [show (fun p : ℝ≥0 × Ω ↦ ‖bV p.1 p.2 0‖) = fun _ ↦ |a| by ext p; simp [bV, hnorm_toE]]
      exact memLp_const _)
    (fun T ↦ by
      rw [show (fun p : ℝ≥0 × Ω ↦ ‖σV p.1 p.2 0‖) = fun _ ↦ (0 : ℝ) by
        ext p; simp [σV, cirSigmaReg_eq_zero_of_nonpos le_rfl, hnorm_toE]]
      exact memLp_const _)
  rcases solvesItoSDE_iff.mp hXv with ⟨hXv_sa, hXv_cont, hXv_sup, hXv_bi, _, hXv_eq⟩
  let Xraw : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Xv t ω).ofLp 0
  have hXraw_sa : StronglyAdapted ℱ Xraw :=
    fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_stronglyMeasurable (hXv_sa t)
  have hXraw_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Xraw t ω) :=
    hXv_cont.mono fun _ hc ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp hc
  obtain ⟨X, hX_pred, hX_ind⟩ :=
    hXraw_sa.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hXraw_cont.mono fun _ hc ↦ hc.isLeftContinuous)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hXraw_cont, hX_ind] with ω hc hind
    rwa [show (fun t ↦ X t ω) = fun t ↦ Xraw t ω from funext fun t ↦ hind t]
  have hσ_cont : Continuous (cirSigmaReg c δ) := by
    unfold cirSigmaReg
    exact continuous_const.mul
      ((Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub
        continuous_const)
  let σraw : ℝ≥0 → Ω → ℝ := fun t ω ↦ cirSigmaReg c δ (Xraw t ω)
  let σX : ℝ≥0 → Ω → ℝ := fun t ω ↦ cirSigmaReg c δ (X t ω)
  have hraw_bi : BrownianIntegrable ℱ P σraw := by
    rw [brownianIntegrableVec_def] at hXv_bi
    simpa [σV, toE, Xraw, σraw] using hXv_bi 0
  have hX_bi : BrownianIntegrable ℱ P σX := by
    have hpred : IsStronglyPredictable ℱ σX := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hσ_cont.comp_stronglyMeasurable hX_pred
    refine ⟨hpred, fun T ↦ (hraw_bi.2 T).ae_eq ?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hX_ind] with z hz
    dsimp only [Function.uncurry, σraw, σX]; rw [hz z.1]
  have hX_sup (T : ℝ≥0) : MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) 2 P := by
    refine (hXv_sup T).ae_eq ?_
    filter_upwards [hX_ind] with ω hω
    congr 1; ext r; simp only [Set.mem_image]
    constructor <;> rintro ⟨s, hs, rfl⟩
    · exact ⟨s, hs, by rw [hnormE]; exact congrArg abs (hω s)⟩
    · exact ⟨s, hs, by rw [hnormE]; exact congrArg abs (hω s).symm⟩
  have hX0_eq : X 0 =ᵐ[P] ξ := by
    filter_upwards [hXv_eq, hX_ind, hW.itoIntegral_zero_ae_eq hWc hraw_bi] with ω hveq hind hmi0
    have h0v := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hveq 0)
    simp only [Pi.add_apply, Pi.zero_apply, sub_self, add_zero, NNReal.coe_zero,
      intervalIntegral.integral_same, WithLp.ofLp_add, X₀V, toE, itoIntegralVec_def, σV] at h0v
    change X 0 ω = ξ ω; rw [hind 0]; simpa [Xraw, σraw, hmi0] using h0v
  have hX_ito : IsItoProcess ℱ W P X (fun t ω ↦ a + b * X t ω) σX := by
    have hito_eq : hW.itoIntegral σraw ≡ᵐ[P] hW.itoIntegral σX := by
      have h0 : ∀ t : ℝ≥0, ∫ ω, (hW.itoIntegral (σraw - σX) t ω) ^ 2 ∂P = 0 := fun t ↦ by
        rw [hW.integral_sq_itoIntegral hWc (hraw_bi.sub hX_bi) t]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hX_ind] with z hz
        simp [σraw, σX, hz z.1]
      have hsub_ind := hW.itoIntegral_sub_indist hWc hraw_bi hX_bi
      have hzero_at (t : ℝ≥0) : hW.itoIntegral σraw t =ᵐ[P] hW.itoIntegral σX t := by
        have hm := (hW.memLp_itoIntegral hWc (hraw_bi.sub hX_bi) t).integrable_sq
        have hae0 :=
          (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hm).mp (h0 t)
        filter_upwards [hae0, hsub_ind.ae_eq_eval t] with ω h1 h2
        simp only [Pi.sub_apply] at h2; linarith [sq_eq_zero_iff.mp h1]
      filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ hzero_at (Real.toNNReal q),
        hW.ae_continuous_itoIntegral hWc hraw_bi, hW.ae_continuous_itoIntegral hWc hX_bi]
        with ω hq hc1 hc2 t
      exact congrFun (Continuous.ext_on dense_rat_toNNReal hc1 hc2 fun s ⟨q, hq'⟩ ↦ by
        rw [← hq']; exact hq q) t
    refine ⟨hW, hWc, hX_pred, hX_cont,
      stronglyMeasurable_const.add (hX_pred.const_mul b),
      hX_cont.mono fun ω hc T ↦
        ((continuous_const.add (continuous_const.mul hc)).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self,
      hX_bi.locallyBrownianIntegrable, ?_⟩
    filter_upwards [hXv_eq, hX_ind, hXraw_cont, hito_eq, hX0_eq,
      hW.localItoIntegral_eq_itoIntegral_indist hWc hX_bi] with ω hveq hind hcraw hito h0ω hloc t
    have htv := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (hveq t)
    have hdrift_cont : Continuous (fun s : ℝ ↦ bV s.toNNReal ω (Xv s.toNNReal ω)) :=
      htoE_cont.comp
        (continuous_const.add (continuous_const.mul (hcraw.comp continuous_real_toNNReal)))
    have hdrift_int : IntegrableOn (fun s : ℝ ↦ bV s.toNNReal ω (Xv s.toNNReal ω))
        (Set.Ioc (0 : ℝ) (t : ℝ)) volume :=
      (hdrift_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hdrift_eq :
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (∫ s in (0 : ℝ)..(t : ℝ), bV s.toNNReal ω (Xv s.toNNReal ω)) =
        ∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg,
        ← (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hdrift_int]
      have hsub : (fun s : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (bV s.toNNReal ω (Xv s.toNNReal ω))) = fun s : ℝ ↦ a + b * Xraw s.toNNReal ω := by
        ext s; simp [bV, toE, Xraw]
      have hasm : AEStronglyMeasurable (fun s : ℝ ↦ a + b * Xraw s.toNNReal ω)
          (Measure.map NNReal.toReal (nnvolume.restrict (Set.Ioc 0 t))) :=
        (continuous_const.add (continuous_const.mul
          (hcraw.comp continuous_real_toNNReal))).aestronglyMeasurable
      rw [hsub, ← map_coe_nnvolume_Ioc_eq t, integral_map NNReal.continuous_coe.aemeasurable hasm]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        simp only [Real.toNNReal_coe, ← hind s]
    simp only [Pi.zero_apply, sub_self, add_zero, map_add] at htv
    rw [hdrift_eq] at htv
    have hproj_lhs : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (Xv t ω) = X t ω :=
      (hind t).symm
    have hproj_x0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (X₀V ω) = X 0 ω := h0ω.symm
    have hproj_ito : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (itoIntegralVec hW (fun s ω' ↦ σV s ω' (Xv s ω')) t ω) =
        hW.localItoIntegral σX t ω := by
      rw [itoIntegralVec_def]
      change hW.itoIntegral (fun s ω' ↦ (σV s ω' (Xv s ω')).ofLp 0) t ω = hW.localItoIntegral σX t ω
      have heq_σ : (fun s ω' ↦ (σV s ω' (Xv s ω')).ofLp 0) = σraw := by
        ext s ω'; simp [σV, toE, σraw, Xraw]
      rw [heq_σ, hito t, ← hloc t]
    rw [hproj_lhs, hproj_x0, hproj_ito] at htv
    exact htv
  have hX_nonneg : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := by
    have hNC := hX_ito.comp_contDiff contDiff_negCube
    have hexp_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-3 * |b| * r)) :=
      (contDiff_const.mul contDiff_id).exp
    have hE := IsItoProcess.of_contDiff_time hW hWc hexp_c1
    have hN := hE.mul hNC
    have hdiff0 : (fun (t : ℝ≥0) ω ↦ Real.exp (-3 * |b| * (t : ℝ)) *
        (deriv negCube (X t ω) * σX t ω) + negCube (X t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω) = 0 := by
      ext t ω
      simp only [Pi.zero_apply, mul_zero, add_zero, (hasDerivAt_negCube (X t ω)).deriv]
      by_cases hx : X t ω ≤ 0
      · rw [show σX t ω = 0 from cirSigmaReg_eq_zero_of_nonpos hx, mul_zero, mul_zero]
      · rw [max_eq_right (by linarith), zero_pow two_ne_zero, mul_zero, zero_mul, mul_zero]
    filter_upwards [hN.eq_indist, hX0_eq, hW.localItoIntegral_zero_indist hWc]
      with ω hNω h0ω hloc0 t
    have hN0 : Real.exp (-3 * |b| * ((0 : ℝ≥0) : ℝ)) * negCube (X 0 ω) = 0 := by
      rw [h0ω, negCube, max_eq_right (by linarith [(hξ_bdd ω).1]), zero_pow (by norm_num : 3 ≠ 0),
        mul_zero]
    have hlocN : hW.localItoIntegral (fun (t : ℝ≥0) ω ↦
        Real.exp (-3 * |b| * (t : ℝ)) * (deriv negCube (X t ω) * σX t ω) +
        negCube (X t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω) t ω = 0 := by
      rw [hdiff0]; exact hloc0 t
    have hdrift_le : (∫ s in Set.Ioc 0 t,
        (Real.exp (-3 * |b| * (s : ℝ)) * (deriv negCube (X s ω) * (a + b * X s ω) +
          (1 / 2) * deriv (deriv negCube) (X s ω) * (σX s ω) ^ 2) +
          negCube (X s ω) * deriv (fun r : ℝ ↦ Real.exp (-3 * |b| * r)) (s : ℝ) +
          (0 : ℝ≥0 → Ω → ℝ) s ω * (deriv negCube (X s ω) * σX s ω)) ∂nnvolume) ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioc fun s _ ↦ ?_
      have hd_exp : deriv (fun r : ℝ ↦ Real.exp (-3 * |b| * r)) (s : ℝ) =
          -3 * |b| * Real.exp (-3 * |b| * (s : ℝ)) := by
        rw [(((hasDerivAt_id' (s : ℝ)).const_mul (-3 * |b|)).exp).deriv]; ring
      have hd1 : deriv negCube (X s ω) = -3 * (max (-X s ω) 0) ^ 2 :=
        (hasDerivAt_negCube (X s ω)).deriv
      have hd2 : deriv (deriv negCube) (X s ω) = 6 * max (-X s ω) 0 := by
        rw [show deriv negCube = fun z ↦ -3 * (max (-z) 0) ^ 2 from
          funext fun z ↦ (hasDerivAt_negCube z).deriv]
        exact (hasDerivAt_negSq (X s ω)).deriv
      rw [hd_exp, hd1, hd2]
      simp only [Pi.zero_apply, zero_mul, add_zero]
      have hterm2 : (1 / 2) * (6 * max (-X s ω) 0) * (σX s ω) ^ 2 = 0 := by
        by_cases hx : X s ω ≤ 0
        · rw [show σX s ω = 0 from cirSigmaReg_eq_zero_of_nonpos hx]; ring
        · rw [max_eq_right (by linarith)]; ring
      rw [hterm2, add_zero,
        show Real.exp (-3 * |b| * (s : ℝ)) * (-3 * max (-X s ω) 0 ^ 2 * (a + b * X s ω)) +
          negCube (X s ω) * (-3 * |b| * Real.exp (-3 * |b| * (s : ℝ))) =
          Real.exp (-3 * |b| * (s : ℝ)) *
            (-3 * a * max (-X s ω) 0 ^ 2 - 3 * (|b| * max (-X s ω) 0 ^ 3 +
              b * X s ω * max (-X s ω) 0 ^ 2)) by dsimp only [negCube]; ring]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      by_cases hx : X s ω ≤ 0
      · rw [max_eq_left (by linarith : 0 ≤ -X s ω)]
        have h1 : 0 ≤ (|b| - b) * (-X s ω) ^ 3 :=
          mul_nonneg (sub_nonneg.mpr (le_abs_self b)) (pow_nonneg (by linarith) 3)
        have h2 : 0 ≤ a * (-X s ω) ^ 2 := mul_nonneg ha (sq_nonneg _)
        nlinarith
      · rw [max_eq_right (by linarith : -X s ω ≤ 0)]; ring_nf; exact le_rfl
    have hNt := hNω t
    rw [hN0, zero_add, hlocN, add_zero] at hNt
    have hNC_nn : 0 ≤ Real.exp (-3 * |b| * (t : ℝ)) * negCube (X t ω) :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_max_right _ _) 3)
    have hNC_zero : negCube (X t ω) = 0 :=
      (mul_eq_zero.mp (le_antisymm (by linarith) hNC_nn)).resolve_left (Real.exp_pos _).ne'
    have hmax0 : max (-X t ω) 0 = 0 := by simpa [negCube] using hNC_zero
    linarith [le_max_left (-X t ω) 0]
  exact ⟨X, hX_ito, hX_bi, hX_sup, hX_nonneg, hX0_eq⟩

end RegularizedApproximations

/-! ### 2. Yamada–Watanabe $L^1$ and Doob $L^2$-Maximal Cauchy Estimates -/

section CauchyAndLimit

private lemma regCIR_cauchy_sup_bound.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b c δ δ' : ℝ} (hδ' : 0 < δ') (hδ : δ' ≤ δ)
    {X Y : ℝ≥0 → Ω → ℝ}
    (hX_ito : IsItoProcess ℱ W P X (fun t ω ↦ a + b * X t ω) (fun t ω ↦ cirSigmaReg c δ (X t ω)))
    (hY_ito : IsItoProcess ℱ W P Y (fun t ω ↦ a + b * Y t ω) (fun t ω ↦ cirSigmaReg c δ' (Y t ω)))
    (hX_bi : BrownianIntegrable ℱ P (fun t ω ↦ cirSigmaReg c δ (X t ω)))
    (hY_bi : BrownianIntegrable ℱ P (fun t ω ↦ cirSigmaReg c δ' (Y t ω)))
    (hX_sup : ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) 2 P)
    (hY_sup : ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T)) 2 P)
    (hX_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) (hY_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Y t ω)
    (h0 : X 0 =ᵐ[P] Y 0) (T : ℝ≥0) (k : ℕ) (hk : 1 ≤ k) :
    let ak := Real.exp (-(k * (k + 1) : ℝ))
    let ak1 := Real.exp (-((k - 1 : ℕ) * ((k - 1 : ℕ) + 1) : ℝ))
    let η := (ak1 + c ^ 2 * (T : ℝ) / (k : ℝ) +
      c ^ 2 * (T : ℝ) * δ / ((k : ℝ) * ak)) * Real.exp (|b| * (T : ℝ))
    Integrable (fun ω ↦ sSup ((fun t ↦ |X t ω - Y t ω|) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦ |X t ω - Y t ω|) '' Set.Icc 0 T) ∂P ≤
        |b| * (T : ℝ) * η + Real.sqrt (8 * c ^ 2 * (T : ℝ) * (η + δ)) := by
  intro ak ak1 η
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hak_pos : 0 < ak := Real.exp_pos _
  let Z : ℝ≥0 → Ω → ℝ := X - Y
  let Δσ : ℝ≥0 → Ω → ℝ := fun t ω ↦ cirSigmaReg c δ (X t ω) - cirSigmaReg c δ' (Y t ω)
  have hZ_ito : IsItoProcess ℱ W P Z (fun t ω ↦ b * Z t ω) Δσ := by
    convert hX_ito.sub hY_ito using 1; ext t ω; simp only [Pi.sub_apply, Z]; ring
  have hΔσ_bi : BrownianIntegrable ℱ P Δσ := hX_bi.sub hY_bi
  let B : Ω → ℝ := fun ω ↦
    sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T) + sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T)
  have hB_int : Integrable B P := ((hX_sup T).add (hY_sup T)).integrable one_le_two
  have hZ_bdd : ∀ᵐ ω ∂P, ∀ t ≤ T, |Z t ω| ≤ B ω := by
    filter_upwards [hX_ito.ae_continuous_X, hY_ito.ae_continuous_X] with ω hcX hcY t ht
    have h1 : |X t ω| ≤ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T) :=
      le_csSup (isCompact_Icc.image hcX.abs).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩
    have h2 : |Y t ω| ≤ sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T) :=
      le_csSup (isCompact_Icc.image hcY.abs).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩
    exact (abs_sub (X t ω) (Y t ω)).trans (add_le_add h1 h2)
  have hZ_sup_int : Integrable (fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)) P := by
    refine hB_int.mono'
      (aestronglyMeasurable_sSup_abs_Icc hZ_ito.isStronglyPredictable_X.stronglyAdapted
        hZ_ito.ae_continuous_X T) ?_
    filter_upwards [hZ_bdd, hZ_ito.ae_continuous_X] with ω hbd hcZ
    have hnn : 0 ≤ sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T) :=
      (abs_nonneg (Z 0 ω)).trans
        (le_csSup (isCompact_Icc.image hcZ.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    rw [Real.norm_of_nonneg hnn]
    exact csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr zero_le)) fun _ ⟨t, ht, h⟩ ↦
      h ▸ hbd t ht.2
  have hZ_int (t : ℝ≥0) (ht : t ≤ T) : Integrable (fun ω ↦ |Z t ω|) P :=
    hB_int.mono'
      ((hZ_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).norm.aestronglyMeasurable
      (hZ_bdd.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hω t ht)
  have hZ_prod_int (t : ℝ≥0) (ht : t ≤ T) :
      Integrable (Function.uncurry fun s ω ↦ |Z s ω|) ((timeMeasure t).prod P) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hB_int).mono'
      (hZ_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).norm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hZ_bdd,
      ae_fst_le_timeMeasure (P := P) t] with z hbd hs
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (abs_nonneg _), one_mul]
    exact hbd z.1 (hs.trans ht)
  obtain ⟨φ, hφ_c2, hφ0, hφ_abs, hφ_d1, hφ_d2_nn, hφ_d2_mul, hφ_d2_bd⟩ :=
    exists_yamadaWatanabe_smoothing hk
  have hΦ := hZ_ito.comp_contDiff hφ_c2
  let Hk : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv φ (Z s ω) * Δσ s ω
  have hHk_bi : BrownianIntegrable ℱ P Hk := by
    refine ⟨hΦ.locallyBrownianIntegrable_diff.isStronglyPredictable, fun S ↦ ?_⟩
    exact (hΔσ_bi.2 S).mono
      (hΦ.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
        ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφ_d1 (Z z.1 z.2)) (abs_nonneg _))
  let g (r : ℝ) : ℝ := ∫ ω, |Z (min r.toNNReal T) ω| ∂P
  have hg_cont : Continuous g :=
    MeasureTheory.continuous_of_dominated
      (F := fun (r : ℝ) ω ↦ |Z (min r.toNNReal T) ω|) (bound := B)
      (fun r ↦ (hZ_int _ (min_le_right _ _)).aestronglyMeasurable)
      (fun r ↦ hZ_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hω _ (min_le_right _ _))
      hB_int
      (hZ_ito.ae_continuous_X.mono fun ω hc ↦
        (hc.abs).comp (continuous_real_toNNReal.min continuous_const))
  let C : ℝ := c ^ 2 / (k : ℝ) + c ^ 2 * δ / ((k : ℝ) * ak)
  have hδ_pos : 0 < δ := hδ'.trans_le hδ
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      g r ≤ (ak1 + (T : ℝ) * C) + |b| * ∫ s in (0 : ℝ)..r, g s := by
    intro r hr
    let t : ℝ≥0 := r.toNNReal
    have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hmin_t : min t T = t := min_eq_left htT
    have hpw : ∀ᵐ ω ∂P, |Z t ω| ≤ ak1 + (T : ℝ) * C +
        hW.itoIntegral Hk t ω + |b| * ∫ s in Set.Ioc 0 t, |Z s ω| ∂nnvolume := by
      filter_upwards [hΦ.eq_indist, hΦ.ae_integrableOn_drift,
        hW.localItoIntegral_eq_itoIntegral_indist hWc hHk_bi,
        h0, hX_nn, hY_nn, hZ_ito.ae_continuous_X] with ω hΦω hdi hmi h0ω hXnn hYnn hcZ
      have h0Z : Z 0 ω = 0 := sub_eq_zero.mpr h0ω
      have hΦ0 : φ (Z 0 ω) = 0 := by rw [h0Z, hφ0]
      have hI : (∫ s in Set.Ioc 0 t,
          (deriv φ (Z s ω) * (b * Z s ω) +
            (1 / 2) * deriv (deriv φ) (Z s ω) * (Δσ s ω) ^ 2) ∂nnvolume) ≤
          (T : ℝ) * C + |b| * ∫ s in Set.Ioc 0 t, |Z s ω| ∂nnvolume := by
        have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ C) (Set.Ioc 0 t) nnvolume :=
          integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.ofReal_ne_top)
        have hterm_int : IntegrableOn (fun s : ℝ≥0 ↦ |b| * |Z s ω|) (Set.Ioc 0 t) nnvolume :=
          ((continuous_const.mul hcZ.abs).continuousOn.integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hmono := setIntegral_mono_on (hdi t) (hconst_int.add hterm_int) measurableSet_Ioc
          fun s _ ↦ ?_
        · simp only [Pi.add_apply] at hmono
          rw [integral_add hconst_int hterm_int, setIntegral_const, smul_eq_mul,
            Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
            integral_const_mul] at hmono
          have ht_le : (t : ℝ) * C ≤ (T : ℝ) * C :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr htT) hC_nn
          linarith
        · dsimp only [Pi.add_apply]
          have hterm1 : deriv φ (Z s ω) * (b * Z s ω) ≤ |b| * |Z s ω| := by
            have h := mul_le_mul_of_nonneg_right (hφ_d1 (Z s ω)) (by positivity : 0 ≤ |b| * |Z s ω|)
            rw [one_mul, ← abs_mul b (Z s ω), ← abs_mul] at h
            exact (le_abs_self _).trans (by simpa [abs_mul] using h)
          have hterm2 : (1 / 2) * deriv (deriv φ) (Z s ω) * (Δσ s ω) ^ 2 ≤ C := by
            have h1 := mul_le_mul_of_nonneg_left
              (cirSigmaReg_sub_sq_le (c := c) hδ' hδ (hXnn s) (hYnn s))
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hφ_d2_nn (Z s ω)))
            have hsplit : (1 / 2) * deriv (deriv φ) (Z s ω) *
                (2 * c ^ 2 * |X s ω - Y s ω| + 2 * c ^ 2 * δ) =
                c ^ 2 * (deriv (deriv φ) (Z s ω) * |Z s ω|) +
                  c ^ 2 * δ * deriv (deriv φ) (Z s ω) := by
              change (1 / 2) * deriv (deriv φ) (Z s ω) *
                (2 * c ^ 2 * |Z s ω| + 2 * c ^ 2 * δ) = _; ring
            have hb1 : c ^ 2 * (deriv (deriv φ) (Z s ω) * |Z s ω|) ≤ c ^ 2 / (k : ℝ) := by
              simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hφ_d2_mul _) (sq_nonneg c)
            have hb2 : c ^ 2 * δ * deriv (deriv φ) (Z s ω) ≤ c ^ 2 * δ / ((k : ℝ) * ak) := by
              simpa [div_eq_mul_inv] using
                mul_le_mul_of_nonneg_left (hφ_d2_bd _) (by positivity : 0 ≤ c ^ 2 * δ)
            dsimp only [C, Δσ] at *; linarith
          linarith
      have hΦt := hΦω t
      rw [hΦ0, zero_add, hmi t] at hΦt
      linarith [hφ_abs (Z t ω)]
    have hint_c : Integrable (fun _ : Ω ↦ ak1 + (T : ℝ) * C) P := integrable_const _
    have hint_m : Integrable (hW.itoIntegral Hk t) P :=
      (hW.martingale_itoIntegral hWc hHk_bi).integrable t
    have hint_iter : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |Z s ω| ∂nnvolume) P := by
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
        (hZ_prod_int t htT).integral_prod_right
    have hE := integral_mono_ae (hZ_int t htT)
      ((hint_c.add hint_m).add (hint_iter.const_mul |b|)) hpw
    have hfub : ∫ ω, (∫ s in Set.Ioc 0 t, |Z s ω| ∂nnvolume) ∂P = ∫ s in (0 : ℝ)..r, g s := by
      have h1 : ∫ ω, (∫ s in Set.Ioc 0 t, |Z s ω| ∂nnvolume) ∂P =
          ∫ s in Set.Ioc 0 t, (∫ ω, |Z s ω| ∂P) ∂nnvolume := by
        simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
          (integral_integral_swap (hZ_prod_int t htT)).symm
      rw [h1, show r = (t : ℝ) from (Real.coe_toNNReal r hr.1).symm,
        intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_nnvolume_Ioc_eq t,
        integral_map NNReal.continuous_coe.aemeasurable hg_cont.aestronglyMeasurable]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [g, Real.toNNReal_coe, min_eq_left (hs.2.trans htT)]
    have hint12 : Integrable (fun ω ↦ (ak1 + (T : ℝ) * C) + hW.itoIntegral Hk t ω) P :=
      hint_c.add hint_m
    simp only [Pi.add_apply] at hE
    rw [integral_add hint12 (hint_iter.const_mul |b|), integral_add hint_c hint_m,
      integral_const, probReal_univ, one_smul, hW.integral_itoIntegral_eq_zero hWc hHk_bi t,
      add_zero, integral_const_mul, hfub] at hE
    dsimp only [g]; rw [hmin_t]; exact hE
  have hG := gronwall_integral_le T.coe_nonneg (abs_nonneg b)
    hg_cont.continuousOn.integrableOn_Icc
    (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hgron
  have hZ_L1 (t : ℝ≥0) (ht : t ≤ T) : ∫ ω, |Z t ω| ∂P ≤ η := by
    have hGt := hG (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    simp only [g, Real.toNNReal_coe, min_eq_left ht] at hGt
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg b))
    have hCeq : ak1 + (T : ℝ) * C = ak1 + c ^ 2 * (T : ℝ) / (k : ℝ) +
        c ^ 2 * (T : ℝ) * δ / ((k : ℝ) * ak) := by dsimp only [C]; ring
    have hnn : 0 ≤ ak1 + (T : ℝ) * C := by
      have : 0 < ak1 := Real.exp_pos _
      have : 0 < δ := hδ'.trans_le hδ
      dsimp only [C]; positivity
    exact hGt.trans (by dsimp only [η]; rw [← hCeq]; exact mul_le_mul_of_nonneg_left hexp hnn)
  have hZ_time_L1 : ∫ p, |Z p.1 p.2| ∂((timeMeasure T).prod P) ≤ (T : ℝ) * η := by
    have hswap : ∫ p, |Z p.1 p.2| ∂((timeMeasure T).prod P) =
        ∫ s in Set.Ioc 0 T, (∫ ω, |Z s ω| ∂P) ∂nnvolume := by
      simpa only [timeMeasure_def, ← nnvolume_def] using
        integral_prod (fun p : ℝ≥0 × Ω ↦ |Z p.1 p.2|) (hZ_prod_int T le_rfl)
    rw [hswap]
    have h1_int : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, |Z s ω| ∂P) (Set.Ioc 0 T) nnvolume := by
      rw [IntegrableOn, nnvolume_def, ← timeMeasure_def]
      exact (hZ_prod_int T le_rfl).integral_prod_left
    have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ η) (Set.Ioc 0 T) nnvolume :=
      integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.ofReal_ne_top)
    calc ∫ s in Set.Ioc 0 T, (∫ ω, |Z s ω| ∂P) ∂nnvolume
        ≤ ∫ _s in Set.Ioc 0 T, η ∂nnvolume :=
          setIntegral_mono_on h1_int hconst_int measurableSet_Ioc fun s hs ↦ hZ_L1 s hs.2
      _ = (T : ℝ) * η := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal]
  -- Doob L²-maximal + Cauchy-Schwarz bound for the supremum of |Z| on [0, T]
  let S_M : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |hW.itoIntegral Δσ s ω|) '' Set.Icc 0 T)
  have hSM_lp : MemLp S_M 2 P := hW.memLp_sSup_abs_itoIntegral hWc hΔσ_bi T
  have hSM_nn : ∀ᵐ ω ∂P, 0 ≤ S_M ω :=
    (hW.ae_continuous_itoIntegral hWc hΔσ_bi).mono fun ω hc ↦
      (abs_nonneg _).trans
        (le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hSM_sq : ∫ ω, (S_M ω) ^ 2 ∂P ≤ 8 * c ^ 2 * (T : ℝ) * (η + δ) := by
    have hdoob := hW.integral_sq_sSup_abs_itoIntegral_le hWc hΔσ_bi T
    have hΔ_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (Δσ p.1 p.2) ^ 2) ((timeMeasure T).prod P) := by
      have h2 := hΔσ_bi.2 T
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h2
      exact h2.integrable_sq
    have hprod_mul : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * c ^ 2 * |Z p.1 p.2|)
        ((timeMeasure T).prod P) := (hZ_prod_int T le_rfl).const_mul (2 * c ^ 2)
    have hbound_int : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * c ^ 2 * |Z p.1 p.2| + 2 * c ^ 2 * δ)
        ((timeMeasure T).prod P) := hprod_mul.add (integrable_const _)
    have hΔ_le : ∫ p, (Δσ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤
        2 * c ^ 2 * ((T : ℝ) * η) + 2 * c ^ 2 * δ * (T : ℝ) := by
      have hm := integral_mono_ae hΔ_sq_int hbound_int (by
        filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hX_nn,
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hY_nn] with p hXp hYp
        exact cirSigmaReg_sub_sq_le hδ' hδ (hXp p.1) (hYp p.1))
      have hvol : ((timeMeasure T).prod P).real Set.univ = (T : ℝ) := by
        rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_def, ← nnvolume_def,
          Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, measure_univ, mul_one,
          ENNReal.coe_toReal]
      rw [integral_add hprod_mul (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul, hvol] at hm
      have h1 : 2 * c ^ 2 * ∫ p, |Z p.1 p.2| ∂((timeMeasure T).prod P) ≤
          2 * c ^ 2 * ((T : ℝ) * η) :=
        mul_le_mul_of_nonneg_left hZ_time_L1 (by positivity)
      have hcomm : (T : ℝ) * (2 * c ^ 2 * δ) = 2 * c ^ 2 * δ * (T : ℝ) := by ring
      linarith
    have hrhs : 4 * (2 * c ^ 2 * ((T : ℝ) * η) + 2 * c ^ 2 * δ * (T : ℝ)) =
        8 * c ^ 2 * (T : ℝ) * (η + δ) := by ring
    dsimp only [S_M]; linarith
  have hSM_L1 : ∫ ω, S_M ω ∂P ≤ Real.sqrt (8 * c ^ 2 * (T : ℝ) * (η + δ)) :=
    (integral_le_sqrt_integral_sq hSM_lp hSM_nn).trans (Real.sqrt_le_sqrt hSM_sq)
  have hpw_sup : ∀ᵐ ω ∂P, sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T) ≤
      |b| * (∫ s in Set.Ioc 0 T, |Z s ω| ∂nnvolume) + S_M ω := by
    filter_upwards [hZ_ito.eq_indist, hZ_ito.ae_continuous_X, h0,
      hW.localItoIntegral_eq_itoIntegral_indist hWc hΔσ_bi,
      hW.ae_continuous_itoIntegral hWc hΔσ_bi] with ω hZω hcZ h0ω hloc hcM
    refine csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr zero_le)) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hZt := hZω t
    rw [show Z 0 ω = 0 from sub_eq_zero.mpr h0ω, zero_add, hloc t] at hZt
    have hdrift : |∫ s in Set.Ioc 0 t, b * Z s ω ∂nnvolume| ≤
        |b| * ∫ s in Set.Ioc 0 T, |Z s ω| ∂nnvolume := by
      have hintT : IntegrableOn (fun s ↦ |Z s ω|) (Set.Ioc 0 T) nnvolume :=
        (hcZ.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [integral_const_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
        (setIntegral_mono_set hintT (.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioc_right ht.2 hx))) (abs_nonneg b)
    have hmart : |hW.itoIntegral Δσ t ω| ≤ S_M ω :=
      le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨t, ht, rfl⟩
    dsimp only; rw [hZt]
    exact (abs_add_le _ _).trans (add_le_add hdrift hmart)
  have hint_iter : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, |Z s ω| ∂nnvolume) P := by
    simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
      (hZ_prod_int T le_rfl).integral_prod_right
  have hiter_mul : Integrable (fun ω ↦ |b| * ∫ s in Set.Ioc 0 T, |Z s ω| ∂nnvolume) P :=
    hint_iter.const_mul |b|
  refine ⟨hZ_sup_int, ?_⟩
  have hE := integral_mono_ae hZ_sup_int (hiter_mul.add (hSM_lp.integrable one_le_two)) hpw_sup
  simp only [Pi.add_apply] at hE
  rw [integral_add hiter_mul (hSM_lp.integrable one_le_two), integral_const_mul] at hE
  have hiter_eq : ∫ ω, (∫ s in Set.Ioc 0 T, |Z s ω| ∂nnvolume) ∂P =
      ∫ p, |Z p.1 p.2| ∂((timeMeasure T).prod P) := by
    simpa only [timeMeasure_def, ← nnvolume_def] using
      (integral_prod_symm (fun p : ℝ≥0 × Ω ↦ |Z p.1 p.2|) (hZ_prod_int T le_rfl)).symm
  rw [hiter_eq] at hE
  have h1 : |b| * ∫ p, |Z p.1 p.2| ∂((timeMeasure T).prod P) ≤ |b| * (T : ℝ) * η := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZ_time_L1 (abs_nonneg b)
  dsimp only [Z, Pi.sub_apply] at hE h1
  linarith

private lemma exists_small_k_delta (b c : ℝ) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (δ : ℝ), 1 ≤ k ∧ 0 < δ ∧ δ ≤ 1 / ((T : ℝ) + 1) ∧
      let ak := Real.exp (-(k * (k + 1) : ℝ))
      let ak1 := Real.exp (-((k - 1 : ℕ) * ((k - 1 : ℕ) + 1) : ℝ))
      let η := (ak1 + c ^ 2 * (T : ℝ) / (k : ℝ) +
        c ^ 2 * (T : ℝ) * δ / ((k : ℝ) * ak)) * Real.exp (|b| * (T : ℝ))
      |b| * (T : ℝ) * η + Real.sqrt (8 * c ^ 2 * (T : ℝ) * (η + δ)) ≤ ε := by
  let A : ℝ := |b| * (T : ℝ) + 1
  let B : ℝ := 8 * c ^ 2 * (T : ℝ) + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  let η0 : ℝ := min (ε / (2 * A)) ((ε / 2) ^ 2 / (2 * B))
  have hη0 : 0 < η0 := lt_min (by positivity) (by positivity)
  have hE_pos : 0 < Real.exp (|b| * (T : ℝ)) := Real.exp_pos _
  let r : ℝ := η0 / (3 * Real.exp (|b| * (T : ℝ)))
  have hr : 0 < r := by positivity
  have hquad : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ((n : ℝ) + 1))) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ ↦ by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith) tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun k : ℕ ↦ Real.exp (-((k - 1 : ℕ) * ((k - 1 : ℕ) + 1) : ℝ)))
      atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr hquad)).comp
      (tendsto_sub_atTop_nat 1)
  have hev1 := hlim1.eventually (gt_mem_nhds hr)
  have hev2 := (tendsto_const_nhds (x := c ^ 2 * (T : ℝ)).div_atTop
    tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hr)
  obtain ⟨k, hk1, hk2, hk3⟩ := ((Filter.eventually_ge_atTop 1).and (hev1.and hev2)).exists
  let ak : ℝ := Real.exp (-(k * (k + 1) : ℝ))
  have hak : 0 < ak := Real.exp_pos _
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let δ : ℝ := min (min (1 / ((T : ℝ) + 1)) η0) (r * ((k : ℝ) * ak) / (c ^ 2 * (T : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) hη0) (by positivity)
  refine ⟨k, δ, hk1, hδ_pos, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  have hδ_le_η0 : δ ≤ η0 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_term : c ^ 2 * (T : ℝ) * δ / ((k : ℝ) * ak) ≤ r := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have h1 : c ^ 2 * (T : ℝ) * δ ≤ (c ^ 2 * (T : ℝ) + 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    exact h1.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity)))
  set η := (Real.exp (-((k - 1 : ℕ) * ((k - 1 : ℕ) + 1) : ℝ)) +
    c ^ 2 * (T : ℝ) / (k : ℝ) +
    c ^ 2 * (T : ℝ) * δ / ((k : ℝ) * ak)) * Real.exp (|b| * (T : ℝ))
  have hη_le : η ≤ η0 :=
    (mul_le_mul_of_nonneg_right (by linarith : _ ≤ 3 * r) hE_pos.le).trans_eq
      (by dsimp only [r]; field_simp [hE_pos.ne'])
  have hη_nn : 0 ≤ η := by
    have : 0 < Real.exp (-((k - 1 : ℕ) * ((k - 1 : ℕ) + 1) : ℝ)) := Real.exp_pos _
    dsimp only [η]; positivity
  have hterm1 : |b| * (T : ℝ) * η ≤ ε / 2 :=
    ((mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) hη_nn).trans
      ((mul_le_mul_of_nonneg_left (hη_le.trans (min_le_left _ _)) hA.le))).trans_eq
      (by field_simp [hA.ne'])
  have hterm2 : Real.sqrt (8 * c ^ 2 * (T : ℝ) * (η + δ)) ≤ ε / 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]
    refine Real.sqrt_le_sqrt ?_
    exact ((mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_left ((by linarith : η + δ ≤ 2 * η0).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) hB.le)).trans_eq
      (by field_simp [hB.ne'])
  dsimp only; linarith

private lemma exists_isCIRProcess_of_bounded.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b c M : ℝ} (ha : 0 ≤ a)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_bdd : ∀ ω, 0 ≤ ξ ω ∧ ξ ω ≤ M) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsCIRProcess ℱ W P a b c X ∧ X 0 =ᵐ[P] ξ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hchoose (n : ℕ) :=
    exists_small_k_delta b c ((n + 1 : ℕ) : ℝ≥0) ((1 / 2 : ℝ) ^ n) (by positivity)
  let kn : ℕ → ℕ := fun n ↦ (hchoose n).choose
  let δraw : ℕ → ℝ := fun n ↦ (hchoose n).choose_spec.choose
  have hkn_ge (n : ℕ) : 1 ≤ kn n := (hchoose n).choose_spec.choose_spec.1
  have hδraw_pos (n : ℕ) : 0 < δraw n := (hchoose n).choose_spec.choose_spec.2.1
  have hδraw_le (n : ℕ) : δraw n ≤ 1 / ((((n + 1 : ℕ) : ℝ≥0) : ℝ) + 1) :=
    (hchoose n).choose_spec.choose_spec.2.2.1
  have hδraw_bd (n : ℕ) :
      let T : ℝ≥0 := (n + 1 : ℕ)
      let ak := Real.exp (-(kn n * (kn n + 1) : ℝ))
      let ak1 := Real.exp (-((kn n - 1 : ℕ) * ((kn n - 1 : ℕ) + 1) : ℝ))
      let η := (ak1 + c ^ 2 * (T : ℝ) / (kn n : ℝ) +
        c ^ 2 * (T : ℝ) * δraw n / ((kn n : ℝ) * ak)) * Real.exp (|b| * (T : ℝ))
      |b| * (T : ℝ) * η + Real.sqrt (8 * c ^ 2 * (T : ℝ) * (η + δraw n)) ≤ (1 / 2 : ℝ) ^ n :=
    (hchoose n).choose_spec.choose_spec.2.2.2
  let δseq : ℕ → ℝ := Nat.rec (δraw 0) (fun n acc ↦ min acc (δraw (n + 1)))
  have hδseq_pos : ∀ n, 0 < δseq n := by
    intro n; induction n with
    | zero => exact hδraw_pos 0
    | succ n ih => exact lt_min ih (hδraw_pos (n + 1))
  have hδseq_anti : ∀ n, δseq (n + 1) ≤ δseq n := fun _ ↦ min_le_left _ _
  have hδseq_le_raw : ∀ n, δseq n ≤ δraw n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _
  have hδseq_tendsto : Tendsto δseq atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hδseq_pos n).le)
      (fun n ↦ (hδseq_le_raw n).trans (hδraw_le n)) ?_
    have hd : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0) : ℝ) + 1)) atTop atTop := by
      have : (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0) : ℝ) + 1)) = fun n ↦ ((n + 1 : ℕ) : ℝ) + 1 := by
        ext n; simp
      rw [this]
      exact (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hd
  have hsol (n : ℕ) :=
    exists_regCIR_solution (b := b) (c := c) hW hWc ha (hδseq_pos n) hξ_meas hξ_bdd
  let Xn : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ (hsol n).choose
  have hXn_ito (n : ℕ) := (hsol n).choose_spec.1
  have hXn_bi (n : ℕ) := (hsol n).choose_spec.2.1
  have hXn_sup (n : ℕ) := (hsol n).choose_spec.2.2.1
  have hXn_nn (n : ℕ) := (hsol n).choose_spec.2.2.2.1
  have hXn_0 (n : ℕ) := (hsol n).choose_spec.2.2.2.2
  have hadj (n : ℕ) :
      Integrable (fun ω ↦ sSup ((fun t ↦ |Xn n t ω - Xn (n + 1) t ω|) ''
        Set.Icc 0 ((n + 1 : ℕ) : ℝ≥0))) P ∧
      ∫ ω, sSup ((fun t ↦ |Xn n t ω - Xn (n + 1) t ω|) ''
        Set.Icc 0 ((n + 1 : ℕ) : ℝ≥0)) ∂P ≤ (1 / 2 : ℝ) ^ n := by
    let T : ℝ≥0 := (n + 1 : ℕ)
    let ak := Real.exp (-(kn n * (kn n + 1) : ℝ))
    let ak1 := Real.exp (-((kn n - 1 : ℕ) * ((kn n - 1 : ℕ) + 1) : ℝ))
    let ηs := (ak1 + c ^ 2 * (T : ℝ) / (kn n : ℝ) +
      c ^ 2 * (T : ℝ) * δseq n / ((kn n : ℝ) * ak)) * Real.exp (|b| * (T : ℝ))
    let ηr := (ak1 + c ^ 2 * (T : ℝ) / (kn n : ℝ) +
      c ^ 2 * (T : ℝ) * δraw n / ((kn n : ℝ) * ak)) * Real.exp (|b| * (T : ℝ))
    have hcb := regCIR_cauchy_sup_bound hW hWc (hδseq_pos (n + 1)) (hδseq_anti n)
      (hXn_ito n) (hXn_ito (n + 1)) (hXn_bi n) (hXn_bi (n + 1))
      (hXn_sup n) (hXn_sup (n + 1)) (hXn_nn n) (hXn_nn (n + 1))
      ((hXn_0 n).trans (hXn_0 (n + 1)).symm) T (kn n) (hkn_ge n)
    refine ⟨hcb.1, hcb.2.trans ?_⟩
    have hη_mono : ηs ≤ ηr := by
      have hkp : (0 : ℝ) < (kn n : ℝ) := by exact_mod_cast hkn_ge n
      have hak : 0 < ak := Real.exp_pos _
      have hle := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hδseq_le_raw n) (by positivity : 0 ≤ c ^ 2 * (T : ℝ)))
        (by positivity : 0 ≤ (kn n : ℝ) * ak)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hη_mono (by positivity : 0 ≤ |b| * (T : ℝ))
    have h2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (add_le_add hη_mono (hδseq_le_raw n)) (by positivity : 0 ≤ 8 * c ^ 2 * (T : ℝ)))
    exact (add_le_add h1 h2).trans (hδraw_bd n)
  let dAdj (n : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun t ↦ |Xn n t ω - Xn (n + 1) t ω|) '' Set.Icc 0 ((n + 1 : ℕ) : ℝ≥0))
  have hdAdj_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ dAdj n ω := by
    filter_upwards [(hXn_ito n).ae_continuous_X, (hXn_ito (n + 1)).ae_continuous_X] with ω hc1 hc2
    exact (abs_nonneg _).trans
      (le_csSup (isCompact_Icc.image (hc1.sub hc2).abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have htsum_lt_top (N : ℕ) :
      ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (dAdj (j + N) ω)) ∂P < ⊤ := by
    rw [lintegral_tsum fun j ↦ (hadj (j + N)).1.aemeasurable.ennreal_ofReal]
    calc ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (dAdj (j + N) ω) ∂P
        ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + N)) := by
          refine tsum_le_tsum fun j ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hadj (j + N)).1 (hdAdj_nn (j + N))]
          exact ENNReal.ofReal_le_ofReal (hadj (j + N)).2
      _ < ⊤ := by
          have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + N)) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
              (add_left_injective N)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
          exact ENNReal.ofReal_lt_top
  have hae_summable : ∀ᵐ ω ∂P, Summable (fun n : ℕ ↦ dAdj n ω) := by
    have hlt0 : ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (dAdj j ω)) ∂P ≠ ⊤ := by
      simpa using (htsum_lt_top 0).ne
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦
        (hadj j).1.aemeasurable.ennreal_ofReal) hlt0,
      ae_all_iff.mpr hdAdj_nn] with ω hlt hnn
    exact ENNReal.summable_toReal hlt.ne |>.congr fun n ↦ ENNReal.toReal_ofReal (hnn n)
  obtain ⟨X, hX_pred, hX_lim⟩ :=
    isStronglyPredictable_lim_of_seq_real Xn (fun n ↦ (hXn_ito n).isStronglyPredictable_X)
  have hae_unif : ∀ᵐ ω ∂P, (∀ N : ℕ, ∀ t ≤ (N : ℝ≥0), ∀ n ≥ N,
        |Xn n t ω - X t ω| ≤ ∑' j : ℕ, dAdj (j + n) ω) ∧
      Continuous (fun t ↦ X t ω) ∧ (∀ t : ℝ≥0, 0 ≤ X t ω) ∧ X 0 ω = ξ ω := by
    filter_upwards [hae_summable, ae_all_iff.mpr fun n ↦ (hXn_ito n).ae_continuous_X,
      ae_all_iff.mpr hXn_nn, ae_all_iff.mpr hXn_0, ae_all_iff.mpr hdAdj_nn]
      with ω hsum hc hnn h0 hdnn
    have hstep (k : ℕ) (t : ℝ≥0) (ht : t ≤ ((k + 1 : ℕ) : ℝ≥0)) :
        |Xn k t ω - Xn (k + 1) t ω| ≤ dAdj k ω :=
      le_csSup (isCompact_Icc.image ((hc k).sub (hc (k + 1))).abs).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩
    have htele (N n m : ℕ) (hNn : N ≤ n) (hnm : n ≤ m) (t : ℝ≥0) (ht : t ≤ (N : ℝ≥0)) :
        |Xn n t ω - Xn m t ω| ≤ ∑' j : ℕ, dAdj (j + n) ω := by
      have hfin : |Xn n t ω - Xn m t ω| ≤ ∑ j ∈ Finset.range (m - n), dAdj (j + n) ω := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
        clear hnm
        rw [Nat.add_sub_cancel_left]
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ]
          have hlast : |Xn (n + d) t ω - Xn (n + d + 1) t ω| ≤ dAdj (d + n) ω := by
            have hle : t ≤ ((d + n + 1 : ℕ) : ℝ≥0) :=
              ht.trans (by exact_mod_cast (by omega : N ≤ d + n + 1))
            simpa [Nat.add_comm] using hstep (d + n) t hle
          calc |Xn n t ω - Xn (n + (d + 1)) t ω|
              = |(Xn n t ω - Xn (n + d) t ω) + (Xn (n + d) t ω - Xn (n + d + 1) t ω)| := by
                congr 1; ring
            _ ≤ |Xn n t ω - Xn (n + d) t ω| + |Xn (n + d) t ω - Xn (n + d + 1) t ω| :=
                abs_add_le _ _
            _ ≤ (∑ j ∈ Finset.range d, dAdj (j + n) ω) + dAdj (d + n) ω :=
                add_le_add ih hlast
      exact hfin.trans ((hsum.comp_injective (add_left_injective n)).sum_le_tsum
        (Finset.range (m - n)) fun j _ ↦ hdnn (j + n))
    have htail : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, dAdj (j + n) ω) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ∑' j : ℕ, dAdj (j + n) ω) =
          fun n : ℕ ↦ (∑' j : ℕ, dAdj j ω) - ∑ j ∈ Finset.range n, dAdj j ω := by
        ext n
        have hsp := hsum.sum_add_tsum_nat_add n
        have : ∑' j : ℕ, dAdj (n + j) ω = ∑' j : ℕ, dAdj (j + n) ω := by
          congr 1; ext j; rw [Nat.add_comm]
        linarith
      rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' j : ℕ, dAdj j ω)).sub hsum.hasSum.tendsto_sum_nat
    have hcauchy_pt (t : ℝ≥0) : CauchySeq (fun n ↦ Xn n t ω) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast hN
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := (htail.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      refine ⟨max N K, fun a ha b hb ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total a b with hab | hba
      · exact (htele N a b ((le_max_left N K).trans ha) hab t htN).trans_lt
          (hK a ((le_max_right N K).trans ha))
      · rw [abs_sub_comm]
        exact (htele N b a ((le_max_left N K).trans hb) hba t htN).trans_lt
          (hK b ((le_max_right N K).trans hb))
    have hconv (t : ℝ≥0) : Tendsto (fun n ↦ Xn n t ω) atTop (𝓝 (X t ω)) := by
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy_pt t)
      rwa [hX_lim t ω L hL]
    have htail_bd (N : ℕ) (t : ℝ≥0) (ht : t ≤ (N : ℝ≥0)) (n : ℕ) (hn : N ≤ n) :
        |Xn n t ω - X t ω| ≤ ∑' j : ℕ, dAdj (j + n) ω :=
      le_of_tendsto ((tendsto_const_nhds.sub (hconv t)).abs)
        (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ htele N n m hn hm t ht⟩)
    have hcontX : Continuous (fun t ↦ X t ω) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      obtain ⟨N, hN⟩ := exists_nat_ge ((t₀ : ℝ) + 1)
      have ht₀_lt : t₀ < (N : ℝ≥0) := by
        have : (t₀ : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast this
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨K, hK⟩ :=
        (htail.eventually (gt_mem_nhds (by linarith : 0 < ε / 3))).exists_forall_of_atTop
      let n : ℕ := max N K
      have hnt : ∑' j : ℕ, dAdj (j + n) ω < ε / 3 := hK n (le_max_right N K)
      obtain ⟨δ, hδ, hcn⟩ := Metric.continuous_iff.mp (hc n) t₀ (ε / 3) (by linarith)
      refine ⟨min δ ((N : ℝ) - (t₀ : ℝ)), lt_min hδ (by linarith [NNReal.coe_lt_coe.mpr ht₀_lt]),
        fun t ht ↦ ?_⟩
      have htN : t ≤ (N : ℝ≥0) := by
        rw [NNReal.dist_eq] at ht
        have hlt : |((t : ℝ) - (t₀ : ℝ))| < (N : ℝ) - (t₀ : ℝ) := ht.trans_le (min_le_right _ _)
        exact_mod_cast (by linarith [(abs_lt.mp hlt).2] : (t : ℝ) ≤ (N : ℝ))
      have h1 := htail_bd N t htN n (le_max_left N K)
      have h2 := htail_bd N t₀ ht₀_lt.le n (le_max_left N K)
      have h3 : |Xn n t ω - Xn n t₀ ω| < ε / 3 := by
        simpa [Real.dist_eq] using hcn t (ht.trans_le (min_le_left _ _))
      rw [Real.dist_eq]
      calc |X t ω - X t₀ ω|
          = |(X t ω - Xn n t ω) + (Xn n t ω - Xn n t₀ ω) + (Xn n t₀ ω - X t₀ ω)| := by
            congr 1; ring
        _ ≤ |X t ω - Xn n t ω| + |Xn n t ω - Xn n t₀ ω| + |Xn n t₀ ω - X t₀ ω| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ < ε / 3 + ε / 3 + ε / 3 := by
            rw [abs_sub_comm (X t ω) (Xn n t ω)]; linarith
        _ = ε := by ring
    refine ⟨htail_bd, hcontX, fun t ↦ ge_of_tendsto (hconv t) (.of_forall fun n ↦ hnn n t), ?_⟩
    exact tendsto_nhds_unique (hconv 0) (tendsto_const_nhds.congr fun n ↦ (h0 n).symm)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hae_unif.mono fun _ h ↦ h.2.1
  have hX_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := hae_unif.mono fun _ h ↦ h.2.2.1
  have hX_0 : X 0 =ᵐ[P] ξ := hae_unif.mono fun _ h ↦ h.2.2.2
  let tailSum (n : ℕ) (ω : Ω) : ℝ := ∑' j : ℕ, dAdj (j + n) ω
  have htail_int (n : ℕ) : Integrable (tailSum n) P ∧
      ∫ ω, tailSum n ω ∂P ≤ 2 * (1 / 2 : ℝ) ^ n := by
    have hnn : ∀ᵐ ω ∂P, 0 ≤ tailSum n ω :=
      (ae_all_iff.mpr hdAdj_nn).mono fun ω h ↦ tsum_nonneg fun j ↦ h (j + n)
    have hmeas : AEStronglyMeasurable (tailSum n) P :=
      (AEMeasurable.tsum fun j ↦
        (hadj (j + n)).1.aemeasurable.ennreal_ofReal).ennreal_toReal.aestronglyMeasurable.congr (by
          filter_upwards [hae_summable, ae_all_iff.mpr hdAdj_nn] with ω hs hd
          have hs' : Summable (fun j : ℕ ↦ dAdj (j + n) ω) :=
            hs.comp_injective (add_left_injective n)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hd (j + n)) hs',
            ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ hd (j + n))])
    have hlint : ∫⁻ ω, ENNReal.ofReal (tailSum n ω) ∂P ≤
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
      have heq : (fun ω ↦ ENNReal.ofReal (tailSum n ω)) =ᵐ[P]
          fun ω ↦ ∑' j : ℕ, ENNReal.ofReal (dAdj (j + n) ω) := by
        filter_upwards [hae_summable, ae_all_iff.mpr hdAdj_nn] with ω hs hd
        exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hd (j + n))
          (hs.comp_injective (add_left_injective n))
      rw [lintegral_congr_ae heq,
        lintegral_tsum fun j ↦ (hadj (j + n)).1.aemeasurable.ennreal_ofReal]
      have hgeom : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + n) = 2 * (1 / 2 : ℝ) ^ n := by
        have h1 : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + n)) =
            fun j ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ j := by ext j; rw [pow_add, mul_comm]
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + n)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (add_left_injective n)
      calc ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (dAdj (j + n) ω) ∂P
          ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + n)) := by
            refine tsum_le_tsum fun j ↦ ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (hadj (j + n)).1 (hdAdj_nn (j + n))]
            exact ENNReal.ofReal_le_ofReal (hadj (j + n)).2
        _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs, hgeom]
    have hint : Integrable (tailSum n) P := by
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun ω ↦ ‖tailSum n ω‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal (tailSum n ω) :=
        hnn.mono fun ω h ↦ by dsimp only; rw [Real.eNorm_eq_ofReal h]
      rw [lintegral_congr_ae heq]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact hlint
  have hσX_pred : IsStronglyPredictable ℱ (fun t ω ↦ c * Real.sqrt (X t ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (continuous_const.mul Real.continuous_sqrt).comp_stronglyMeasurable hX_pred
  have hσX_bi : BrownianIntegrable ℱ P (fun t ω ↦ c * Real.sqrt (X t ω)) := by
    refine ⟨hσX_pred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
    have hTN : T ≤ (N : ℝ≥0) := by exact_mod_cast hN
    have hdom_int : Integrable
        (fun p : ℝ≥0 × Ω ↦ c ^ 2 * (sSup ((fun s ↦ |Xn N s p.2|) '' Set.Icc 0 T) + tailSum N p.2))
        ((timeMeasure T).prod P) := by
      have hP : Integrable (fun ω ↦ c ^ 2 *
          (sSup ((fun s ↦ |Xn N s ω|) '' Set.Icc 0 T) + tailSum N ω)) P :=
        (((hXn_sup N T).integrable one_le_two).add (htail_int N).1).const_mul (c ^ 2)
      simpa using (integrable_const (1 : ℝ)).mul_prod hP
    rw [memLp_two_iff_integrable_sq
      (hσX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable]
    refine hdom_int.mono'
      (((hσX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable).pow 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_unif,
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hXn_ito N).ae_continuous_X,
      ae_fst_le_timeMeasure (P := P) T] with p hp hcN hs
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (sq_nonneg _), mul_pow,
      Real.sq_sqrt (hp.2.2.1 p.1)]
    have h1 : |Xn N p.1 p.2| ≤ sSup ((fun s ↦ |Xn N s p.2|) '' Set.Icc 0 T) :=
      le_csSup (isCompact_Icc.image hcN.abs).bddAbove ⟨p.1, ⟨zero_le, hs⟩, rfl⟩
    have h2 : |Xn N p.1 p.2 - X p.1 p.2| ≤ tailSum N p.2 := hp.1 N p.1 (hs.trans hTN) N le_rfl
    have h3 : X p.1 p.2 ≤ sSup ((fun s ↦ |Xn N s p.2|) '' Set.Icc 0 T) + tailSum N p.2 := by
      have : |X p.1 p.2| ≤ |Xn N p.1 p.2| + |Xn N p.1 p.2 - X p.1 p.2| := by
        have htri := abs_add_le (Xn N p.1 p.2) (X p.1 p.2 - Xn N p.1 p.2)
        rw [add_sub_cancel, abs_sub_comm] at htri; exact htri
      linarith [le_abs_self (X p.1 p.2)]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  have heq_at (t : ℝ≥0) : ∀ᵐ ω ∂P,
      X t ω = X 0 ω + ∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume +
        hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω := by
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast hN
    let R : Ω → ℝ := fun ω ↦
      X t ω - (X 0 ω + ∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume +
        hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω)
    have hdiff_int (n : ℕ) (hn : N ≤ n) :
        Integrable (fun ω ↦ |Xn n t ω - X t ω|) P ∧
        ∫ ω, |Xn n t ω - X t ω| ∂P ≤ 2 * (1 / 2 : ℝ) ^ n := by
      have hint : Integrable (fun ω ↦ |Xn n t ω - X t ω|) P :=
        (htail_int n).1.mono'
          ((((hXn_ito n).isStronglyPredictable_X.stronglyAdapted t).sub
            (hX_pred.stronglyAdapted t)).mono (ℱ.le t)).norm.aestronglyMeasurable
          (hae_unif.mono fun ω h ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact h.1 N t htN n hn)
      refine ⟨hint, (integral_mono_ae hint (htail_int n).1
        (hae_unif.mono fun ω h ↦ h.1 N t htN n hn)).trans (htail_int n).2⟩
    have hprod_int (n : ℕ) (hn : N ≤ n) :
        Integrable (Function.uncurry fun s ω ↦ |Xn n s ω - X s ω|) ((timeMeasure t).prod P) := by
      refine ((integrable_const (1 : ℝ)).mul_prod (htail_int n).1).mono'
        ((((hXn_ito n).isStronglyPredictable_X.sub hX_pred).mono
          ℱ.predictable_le_prod).norm.aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_unif,
        ae_fst_le_timeMeasure (P := P) t] with p hp hs
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (abs_nonneg _), one_mul]
      exact hp.1 N p.1 (hs.trans htN) n hn
    have hdrift_L1 (n : ℕ) (hn : N ≤ n) :
        Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume) P ∧
        ∫ ω, (∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume) ∂P ≤
          (t : ℝ) * (2 * (1 / 2 : ℝ) ^ n) := by
      have hint : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume) P := by
        simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
          (hprod_int n hn).integral_prod_right
      refine ⟨hint, ?_⟩
      have hbd : ∀ᵐ ω ∂P, ∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume ≤
          (t : ℝ) * tailSum n ω := by
        filter_upwards [hae_unif, (hXn_ito n).ae_continuous_X, hX_cont] with ω hp hc1 hc2
        have hint1 : IntegrableOn (fun s ↦ |Xn n s ω - X s ω|) (Set.Ioc 0 t) nnvolume :=
          ((hc1.sub hc2).abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        have hint2 : IntegrableOn (fun _ : ℝ≥0 ↦ tailSum n ω) (Set.Ioc 0 t) nnvolume :=
          integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.ofReal_ne_top)
        calc ∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume
            ≤ ∫ _s in Set.Ioc 0 t, tailSum n ω ∂nnvolume :=
              setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun s hs ↦
                hp.1 N s (hs.2.trans htN) n hn
          _ = (t : ℝ) * tailSum n ω := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal]
      calc ∫ ω, (∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume) ∂P
          ≤ ∫ ω, (t : ℝ) * tailSum n ω ∂P :=
            integral_mono_ae hint ((htail_int n).1.const_mul (t : ℝ)) hbd
        _ = (t : ℝ) * ∫ ω, tailSum n ω ∂P := integral_const_mul _ _
        _ ≤ (t : ℝ) * (2 * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (htail_int n).2 t.coe_nonneg
    have hmart_L1 (n : ℕ) (hn : N ≤ n) :
        Integrable (fun ω ↦ |hW.itoIntegral (fun s ω' ↦ cirSigmaReg c (δseq n) (Xn n s ω')) t ω -
          hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω|) P ∧
        ∫ ω, |hW.itoIntegral (fun s ω' ↦ cirSigmaReg c (δseq n) (Xn n s ω')) t ω -
          hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω| ∂P ≤
          Real.sqrt (2 * c ^ 2 * ((t : ℝ) * (2 * (1 / 2 : ℝ) ^ n)) +
            2 * c ^ 2 * δseq n * (t : ℝ)) := by
      let Δn : ℝ≥0 → Ω → ℝ := fun s ω ↦ cirSigmaReg c (δseq n) (Xn n s ω) - c * Real.sqrt (X s ω)
      have hΔn_bi : BrownianIntegrable ℱ P Δn := (hXn_bi n).sub hσX_bi
      have hlp : MemLp (fun ω ↦ |hW.itoIntegral Δn t ω|) 2 P :=
        (hW.memLp_itoIntegral hWc hΔn_bi t).norm
      have hae_sub := (hW.itoIntegral_sub_indist hWc (hXn_bi n) hσX_bi).ae_eq_eval t
      have hlp' : MemLp (fun ω ↦
          |hW.itoIntegral (fun s ω' ↦ cirSigmaReg c (δseq n) (Xn n s ω')) t ω -
            hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω|) 2 P :=
        hlp.ae_eq (hae_sub.mono fun ω h ↦ by
          dsimp only; change |hW.itoIntegral ((fun s ω ↦ cirSigmaReg c (δseq n) (Xn n s ω)) -
            (fun s ω ↦ c * Real.sqrt (X s ω))) t ω| = _
          simp only [Pi.sub_apply] at h; rw [h])
      refine ⟨hlp'.integrable one_le_two,
        (integral_le_sqrt_integral_sq hlp' (.of_forall fun _ ↦ abs_nonneg _)).trans
          (Real.sqrt_le_sqrt ?_)⟩
      have hsq_eq : ∫ ω, |hW.itoIntegral (fun s ω' ↦ cirSigmaReg c (δseq n) (Xn n s ω')) t ω -
          hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω| ^ 2 ∂P =
          ∫ p, (Δn p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        rw [← hW.integral_sq_itoIntegral hWc hΔn_bi t]
        refine integral_congr_ae (hae_sub.mono fun ω h ↦ ?_)
        dsimp only; simp only [Pi.sub_apply] at h; rw [sq_abs]
        change _ = (hW.itoIntegral ((fun s ω ↦ cirSigmaReg c (δseq n) (Xn n s ω)) -
          (fun s ω ↦ c * Real.sqrt (X s ω))) t ω) ^ 2
        rw [h]
      rw [hsq_eq]
      have hΔsq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (Δn p.1 p.2) ^ 2) ((timeMeasure t).prod P) := by
        have h2 := hΔn_bi.2 t
        rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h2
        exact h2.integrable_sq
      have hprod_mul : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * c ^ 2 * |Xn n p.1 p.2 - X p.1 p.2|)
          ((timeMeasure t).prod P) := (hprod_int n hn).const_mul (2 * c ^ 2)
      have hm := integral_mono_ae hΔsq_int
        (hprod_mul.add (integrable_const (2 * c ^ 2 * δseq n))) (by
          filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hXn_nn n),
            Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hX_nn] with p h1 h2
          exact cirSigmaReg_sub_sqrt_sq_le (hδseq_pos n) (h1 p.1) (h2 p.1))
      have hvol : ((timeMeasure t).prod P).real Set.univ = (t : ℝ) := by
        rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_def, ← nnvolume_def,
          Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, measure_univ, mul_one,
          ENNReal.coe_toReal]
      simp only [Pi.add_apply] at hm
      rw [integral_add hprod_mul (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul, hvol] at hm
      have hswap : ∫ p, |Xn n p.1 p.2 - X p.1 p.2| ∂((timeMeasure t).prod P) =
          ∫ ω, (∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume) ∂P := by
        simpa only [timeMeasure_def, ← nnvolume_def] using
          integral_prod_symm (fun p : ℝ≥0 × Ω ↦ |Xn n p.1 p.2 - X p.1 p.2|) (hprod_int n hn)
      rw [hswap] at hm
      have h1 := mul_le_mul_of_nonneg_left (hdrift_L1 n hn).2 (by positivity : 0 ≤ 2 * c ^ 2)
      have hcomm : (t : ℝ) * (2 * c ^ 2 * δseq n) = 2 * c ^ 2 * δseq n * (t : ℝ) := by ring
      linarith
    have hR_le (n : ℕ) (hn : N ≤ n) : ∀ᵐ ω ∂P, |R ω| ≤
        |Xn n t ω - X t ω| + |b| * (∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume) +
        |hW.itoIntegral (fun s ω' ↦ cirSigmaReg c (δseq n) (Xn n s ω')) t ω -
          hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω| := by
      filter_upwards [(hXn_ito n).eq_indist, hXn_0 n, hX_0,
        hW.localItoIntegral_eq_itoIntegral_indist hWc (hXn_bi n),
        (hXn_ito n).ae_continuous_X, hX_cont] with ω heq hn0 h0 hloc hc1 hc2
      have heqt := heq t
      rw [hloc t] at heqt
      have h1 : IntegrableOn (fun s ↦ a + b * Xn n s ω) (Set.Ioc 0 t) nnvolume :=
        ((continuous_const.add (continuous_const.mul hc1)).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun s ↦ a + b * X s ω) (Set.Ioc 0 t) nnvolume :=
        ((continuous_const.add (continuous_const.mul hc2)).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hsub_int : (∫ s in Set.Ioc 0 t, (a + b * Xn n s ω) ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume) =
          b * ∫ s in Set.Ioc 0 t, (Xn n s ω - X s ω) ∂nnvolume := by
        rw [← integral_sub h1 h2, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
      let u := X t ω - Xn n t ω
      let v := b * ∫ s in Set.Ioc 0 t, (Xn n s ω - X s ω) ∂nnvolume
      let w := hW.itoIntegral (fun s ω' ↦ cirSigmaReg c (δseq n) (Xn n s ω')) t ω -
        hW.itoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω
      have hR_eq : R ω = u + v + w := by dsimp only [R, u, v, w]; linarith
      rw [hR_eq]
      have htri1 : |u + v + w| ≤ |u| + |v| + |w| :=
        (abs_add_le (u + v) w).trans (add_le_add (abs_add_le u v) le_rfl)
      have hu : |u| = |Xn n t ω - X t ω| := abs_sub_comm _ _
      have hv : |v| ≤ |b| * ∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume := by
        rw [show |v| = |b| * |∫ s in Set.Ioc 0 t, (Xn n s ω - X s ω) ∂nnvolume| from abs_mul _ _]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_integral_abs (f := fun s ↦ Xn n s ω - X s ω)) (abs_nonneg b)
      linarith
    have hR_asm : AEStronglyMeasurable (fun ω ↦ |R ω|) P := by
      have hmX : AEStronglyMeasurable (X t) P :=
        ((hX_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      have hm0 : AEStronglyMeasurable (X 0) P :=
        ((hX_pred.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
      have hmd : AEStronglyMeasurable
          (fun ω ↦ ∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume) P := by
        have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦ a + b * X s ω) :=
          (stronglyMeasurable_const.add (hX_pred.const_mul b)).mono ℱ.predictable_le_prod
        simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
          (hsm.integral_prod_left' (μ := timeMeasure t)).aestronglyMeasurable
      exact (hmX.sub ((hm0.add hmd).add
        (hW.memLp_itoIntegral hWc hσX_bi t).aestronglyMeasurable)).norm
    have hR_int : Integrable (fun ω ↦ |R ω|) P :=
      (((hdiff_int N le_rfl).1.add ((hdrift_L1 N le_rfl).1.const_mul |b|)).add
        (hmart_L1 N le_rfl).1).mono' hR_asm
        ((hR_le N le_rfl).mono fun ω h ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact h)
    have hR_bound (n : ℕ) (hn : N ≤ n) :
        ∫ ω, |R ω| ∂P ≤ (2 * (1 / 2 : ℝ) ^ n) + |b| * ((t : ℝ) * (2 * (1 / 2 : ℝ) ^ n)) +
          Real.sqrt (2 * c ^ 2 * ((t : ℝ) * (2 * (1 / 2 : ℝ) ^ n)) +
            2 * c ^ 2 * δseq n * (t : ℝ)) := by
      have h12 : Integrable (fun ω ↦ |Xn n t ω - X t ω| +
          |b| * ∫ s in Set.Ioc 0 t, |Xn n s ω - X s ω| ∂nnvolume) P :=
        (hdiff_int n hn).1.add ((hdrift_L1 n hn).1.const_mul |b|)
      have hE := integral_mono_ae hR_int (h12.add (hmart_L1 n hn).1) (hR_le n hn)
      simp only [Pi.add_apply] at hE
      rw [integral_add h12 (hmart_L1 n hn).1,
        integral_add (hdiff_int n hn).1 ((hdrift_L1 n hn).1.const_mul |b|),
        integral_const_mul] at hE
      have h2 := mul_le_mul_of_nonneg_left (hdrift_L1 n hn).2 (abs_nonneg b)
      linarith [(hdiff_int n hn).2, (hmart_L1 n hn).2]
    have hR_zero : ∫ ω, |R ω| ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
      have hpow : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      have h2 : Tendsto (fun n : ℕ ↦ 2 * c ^ 2 * ((t : ℝ) * (2 * (1 / 2 : ℝ) ^ n)) +
          2 * c ^ 2 * δseq n * (t : ℝ)) atTop (𝓝 0) := by
        simpa using ((hpow.const_mul (t : ℝ)).const_mul (2 * c ^ 2)).add
          ((hδseq_tendsto.const_mul (2 * c ^ 2)).mul_const (t : ℝ))
      have hlim : Tendsto (fun n : ℕ ↦ (2 * (1 / 2 : ℝ) ^ n) +
          |b| * ((t : ℝ) * (2 * (1 / 2 : ℝ) ^ n)) +
          Real.sqrt (2 * c ^ 2 * ((t : ℝ) * (2 * (1 / 2 : ℝ) ^ n)) +
            2 * c ^ 2 * δseq n * (t : ℝ))) atTop (𝓝 0) := by
        simpa [Real.sqrt_zero] using (hpow.add ((hpow.const_mul (t : ℝ)).const_mul |b|)).add
          (Real.continuous_sqrt.continuousAt.tendsto.comp h2)
      exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, hR_bound⟩)
    exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
      hR_int).mp hR_zero).mono fun ω h ↦ sub_eq_zero.mp (abs_eq_zero.mp h)
  have hX_eq_indist : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + ∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume +
        hW.localItoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω := by
    filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ heq_at (Real.toNNReal q),
      hX_cont, hW.ae_continuous_itoIntegral hWc hσX_bi,
      hW.localItoIntegral_eq_itoIntegral_indist hWc hσX_bi] with ω hq hcX hcM hloc t
    have hc_int : Continuous (fun s : ℝ≥0 ↦ ∫ u in Set.Ioc 0 s, (a + b * X u ω) ∂nnvolume) := by
      have hcf : Continuous (fun u : ℝ ↦ a + b * X u.toNNReal ω) :=
        continuous_const.add (continuous_const.mul (hcX.comp continuous_real_toNNReal))
      have heq : (fun s : ℝ≥0 ↦ ∫ u in Set.Ioc 0 s, (a + b * X u ω) ∂nnvolume) =
          fun s : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(s : ℝ), (a + b * X u.toNNReal ω) := by
        ext s
        rw [intervalIntegral.integral_of_le s.coe_nonneg, ← map_coe_nnvolume_Ioc_eq s,
          integral_map NNReal.continuous_coe.aemeasurable hcf.aestronglyMeasurable]
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp only [Real.toNNReal_coe]
      rw [heq]
      exact (intervalIntegral.continuous_primitive (fun x y ↦ hcf.intervalIntegrable x y) 0).comp
        NNReal.continuous_coe
    have hfun := Continuous.ext_on dense_rat_toNNReal hcX
      ((continuous_const.add hc_int).add hcM) fun s ⟨q, hq'⟩ ↦ by rw [← hq']; exact hq q
    rw [hloc t]; exact congrFun hfun t
  refine ⟨X, ⟨⟨hW, hWc, hX_pred, hX_cont,
    stronglyMeasurable_const.add (hX_pred.const_mul b),
    hX_cont.mono fun ω hc T ↦
      ((continuous_const.add (continuous_const.mul hc)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self,
    hσX_bi.locallyBrownianIntegrable, hX_eq_indist⟩, hX_nn⟩, hX_0⟩

end CauchyAndLimit

/-! ### 3. Extension to General $\mathcal{F}_0$-Measurable Initial Data -/

section MainTheorem

/-- **Global strong existence and pathwise uniqueness for Cox–Ingersoll–Ross diffusions**
(Cox–Ingersoll–Ross 1985; Yamada–Watanabe 1971; Revuz–Yor 1999, Chapter IX, Theorem 3.5;
Ikeda–Watanabe 1989, Chapter IV, Theorem 3.2): on an arbitrary filtered probability space
carrying an almost surely continuous filtered pre-Brownian motion $W$, for all $a \ge 0$,
$b, c \in \mathbb{R}$, and every $\mathcal{F}_0$-strongly measurable almost surely nonnegative
initial datum $\xi$, there exists a `P`-unique Cox–Ingersoll–Ross process $X$ with parameters
$(a, b, c)$ and $X_0 = \xi$ almost surely. No right-continuity or completeness assumption on the
filtration is required. -/
theorem existsUnique_isCIRProcess.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b c : ℝ} (ha : 0 ≤ a)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_nonneg : 0 ≤ᵐ[P] ξ) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      IsCIRProcess ℱ W P a b c X ∧ X 0 =ᵐ[P] ξ ∧
        ∀ Y : ℝ≥0 → Ω → ℝ, IsCIRProcess ℱ W P a b c Y → Y 0 =ᵐ[P] ξ → X ≡ᵐ[P] Y := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let E (m : ℕ) : Set Ω := {ω : Ω | (m : ℝ) ≤ ξ ω ∧ ξ ω < (m : ℝ) + 1}
  have hE_meas (m : ℕ) : MeasurableSet[ℱ 0] (E m) :=
    (measurableSet_le measurable_const hξ_meas.measurable).inter
      (measurableSet_lt hξ_meas.measurable measurable_const)
  have hE_pred (m : ℕ) : MeasurableSet[ℱ.predictable] (Set.univ ×ˢ E m) := by
    have hunion : (Set.univ : Set ℝ≥0) ×ˢ E m =
        ({(0 : ℝ≥0)} ×ˢ E m) ∪ (Set.Ioi (0 : ℝ≥0) ×ˢ E m) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_Ioi]
      exact ⟨fun h ↦ if ht : t = 0 then Or.inl ⟨ht, h⟩ else Or.inr ⟨pos_iff_ne_zero.mpr ht, h⟩,
        fun h ↦ h.elim And.right And.right⟩
    rw [hunion]
    exact (measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) (hE_meas m)).union
      (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := 0) (hE_meas m))
  let ξm (m : ℕ) : Ω → ℝ := (E m).indicator ξ
  have hξm_meas (m : ℕ) : StronglyMeasurable[ℱ 0] (ξm m) := hξ_meas.indicator (hE_meas m)
  have hξm_bdd (m : ℕ) (ω : Ω) : 0 ≤ ξm m ω ∧ ξm m ω ≤ (m : ℝ) + 1 := by
    by_cases hω : ω ∈ E m
    · simp only [ξm, Set.indicator_of_mem hω]; exact ⟨(Nat.cast_nonneg m).trans hω.1, hω.2.le⟩
    · simp only [ξm, Set.indicator_of_notMem hω]; exact ⟨le_rfl, by positivity⟩
  have hbm (m : ℕ) :=
    exists_isCIRProcess_of_bounded (b := b) (c := c) hW hWc ha (hξm_meas m) (hξm_bdd m)
  let Xm : ℕ → ℝ≥0 → Ω → ℝ := fun m ↦ (hbm m).choose
  have hXm_cir (m : ℕ) : IsCIRProcess ℱ W P a b c (Xm m) := (hbm m).choose_spec.1
  have hXm_0 (m : ℕ) : Xm m 0 =ᵐ[P] ξm m := (hbm m).choose_spec.2
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ if 0 ≤ ξ ω then Xm ⌊ξ ω⌋₊ t ω else 0
  have hX_on_E (m : ℕ) {ω : Ω} (hω : ω ∈ E m) (t : ℝ≥0) : X t ω = Xm m t ω := by
    have hnn : 0 ≤ ξ ω := (Nat.cast_nonneg m).trans hω.1
    have hfl : ⌊ξ ω⌋₊ = m := Nat.floor_eq_iff hnn |>.mpr ⟨hω.1, hω.2⟩
    simp only [X, ite_eq_left hnn, hfl]
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    let S (N : ℕ) (p : ℝ≥0 × Ω) : ℝ :=
      ∑ m ∈ Finset.range N, (Set.univ ×ˢ E m).indicator (Function.uncurry (Xm m)) p
    have hS_sm (N : ℕ) : StronglyMeasurable (S N) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range N) fun m _ ↦
        (hXm_cir m).1.isStronglyPredictable_X.indicator (hE_pred m)
    refine stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ ?_)
    by_cases hnn : 0 ≤ ξ ω
    · let m₀ : ℕ := ⌊ξ ω⌋₊
      have hm₀ : ω ∈ E m₀ := ⟨Nat.floor_le hnn, Nat.lt_floor_add_one (ξ ω)⟩
      refine tendsto_atTop_of_eventually_const (i₀ := m₀ + 1) fun N hN ↦ ?_
      have huniq : ∀ m ∈ Finset.range N, m ≠ m₀ →
          (Set.univ ×ˢ E m).indicator (Function.uncurry (Xm m)) (t, ω) = 0 := fun m _ hne ↦
        Set.indicator_of_notMem (s := Set.univ ×ˢ E m) (fun hmem ↦ hne
          ((Nat.floor_eq_iff hnn).mpr ⟨hmem.2.1, hmem.2.2⟩).symm) _
      rw [show S N (t, ω) = (Set.univ ×ˢ E m₀).indicator (Function.uncurry (Xm m₀)) (t, ω) from
        Finset.sum_eq_single_of_mem m₀ (Finset.mem_range.mpr hN) huniq,
        Set.indicator_of_mem (s := Set.univ ×ˢ E m₀) ⟨Set.mem_univ t, hm₀⟩]
      exact (hX_on_E m₀ hm₀ t).symm
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      have hzero : ∀ m ∈ Finset.range N,
          (Set.univ ×ˢ E m).indicator (Function.uncurry (Xm m)) (t, ω) = 0 := fun m _ ↦
        Set.indicator_of_notMem (s := Set.univ ×ˢ E m)
          (fun hmem ↦ hnn ((Nat.cast_nonneg m).trans hmem.2.1)) _
      rw [show S N (t, ω) = 0 from Finset.sum_eq_zero hzero]
      simp [X, hnn]
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hξ_nonneg, ae_all_iff.mpr fun m ↦ (hXm_cir m).1.ae_continuous_X] with ω hnn hc
    change 0 ≤ ξ ω at hnn
    have hfl : ω ∈ E ⌊ξ ω⌋₊ := ⟨Nat.floor_le hnn, Nat.lt_floor_add_one (ξ ω)⟩
    rw [show (fun t ↦ X t ω) = fun t ↦ Xm ⌊ξ ω⌋₊ t ω from funext fun t ↦ hX_on_E _ hfl t]
    exact hc ⌊ξ ω⌋₊
  have hX_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := by
    filter_upwards [hξ_nonneg, ae_all_iff.mpr fun m ↦ (hXm_cir m).2] with ω hnn hmn t
    change 0 ≤ ξ ω at hnn
    have hfl : ω ∈ E ⌊ξ ω⌋₊ := ⟨Nat.floor_le hnn, Nat.lt_floor_add_one (ξ ω)⟩
    rw [hX_on_E _ hfl t]; exact hmn ⌊ξ ω⌋₊ t
  have hX_0 : X 0 =ᵐ[P] ξ := by
    filter_upwards [hξ_nonneg, ae_all_iff.mpr hXm_0] with ω hnn h0
    change 0 ≤ ξ ω at hnn
    have hfl : ω ∈ E ⌊ξ ω⌋₊ := ⟨Nat.floor_le hnn, Nat.lt_floor_add_one (ξ ω)⟩
    change X 0 ω = ξ ω
    rw [hX_on_E _ hfl 0, h0 ⌊ξ ω⌋₊]; dsimp only [ξm]; rw [Set.indicator_of_mem hfl]
  have hσX_pred : IsStronglyPredictable ℱ (fun t ω ↦ c * Real.sqrt (X t ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (continuous_const.mul Real.continuous_sqrt).comp_stronglyMeasurable hX_pred
  have hσX_loc : LocallyBrownianIntegrable ℱ P (fun t ω ↦ c * Real.sqrt (X t ω)) :=
    ⟨hσX_pred, by
      filter_upwards [hξ_nonneg, ae_all_iff.mpr fun m ↦
        (hXm_cir m).1.locallyBrownianIntegrable_diff.ae_memLp] with ω hnn hm T
      change 0 ≤ ξ ω at hnn
      have hfl : ω ∈ E ⌊ξ ω⌋₊ := ⟨Nat.floor_le hnn, Nat.lt_floor_add_one (ξ ω)⟩
      exact (hm ⌊ξ ω⌋₊ T).ae_eq (.of_forall fun s ↦ by dsimp only; rw [hX_on_E _ hfl s])⟩
  have hloc_on_E (m : ℕ) : ∀ᵐ ω ∂P, ω ∈ E m → ∀ t : ℝ≥0,
      hW.localItoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω =
        hW.localItoIntegral (fun s ω' ↦ c * Real.sqrt (Xm m s ω')) t ω := by
    have hloc_m := (hXm_cir m).1.locallyBrownianIntegrable_diff
    have hat (t : ℝ≥0) : ∀ᵐ ω ∂P, ω ∈ E m →
        hW.localItoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω =
          hW.localItoIntegral (fun s ω' ↦ c * Real.sqrt (Xm m s ω')) t ω := by
      filter_upwards [hW.localItoIntegral_eq_zero_on_event_ae hWc (hσX_loc.sub hloc_m) t,
        (hW.localItoIntegral_sub_indist hWc hσX_loc hloc_m).ae_eq_eval t] with ω hzero hsub hω
      have hvan : ∀ s ∈ Set.Ioc 0 t,
          (c * Real.sqrt (X s ω) - c * Real.sqrt (Xm m s ω)) = 0 := fun s _ ↦ by
        rw [hX_on_E m hω s, sub_self]
      have hz := hzero hvan
      rw [hz] at hsub
      simp only [Pi.sub_apply] at hsub
      linarith
    filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ hat (Real.toNNReal q),
      hW.ae_continuous_localItoIntegral hWc hσX_loc,
      hW.ae_continuous_localItoIntegral hWc hloc_m] with ω hq hc1 hc2 hω t
    exact congrFun (Continuous.ext_on dense_rat_toNNReal hc1 hc2 fun s ⟨q, hq'⟩ ↦ by
      rw [← hq']; exact hq q hω) t
  have hX_eq_indist : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + ∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume +
        hW.localItoIntegral (fun s ω' ↦ c * Real.sqrt (X s ω')) t ω := by
    filter_upwards [hξ_nonneg, ae_all_iff.mpr fun m ↦ (hXm_cir m).1.eq_indist,
      ae_all_iff.mpr hloc_on_E] with ω hnn heqm hlocm t
    change 0 ≤ ξ ω at hnn
    let m : ℕ := ⌊ξ ω⌋₊
    have hm : ω ∈ E m := ⟨Nat.floor_le hnn, Nat.lt_floor_add_one (ξ ω)⟩
    rw [hX_on_E m hm t, hX_on_E m hm 0, hlocm m hm t]
    have hdrift : ∫ s in Set.Ioc 0 t, (a + b * X s ω) ∂nnvolume =
        ∫ s in Set.Ioc 0 t, (a + b * Xm m s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hX_on_E m hm s]
    rw [hdrift]
    exact heqm m t
  have hX_cir : IsCIRProcess ℱ W P a b c X :=
    ⟨⟨hW, hWc, hX_pred, hX_cont,
      stronglyMeasurable_const.add (hX_pred.const_mul b),
      hX_cont.mono fun ω hc T ↦
        ((continuous_const.add (continuous_const.mul hc)).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self,
      hσX_loc, hX_eq_indist⟩, hX_nn⟩
  exact ⟨X, hX_cir, hX_0, fun Y hY hY0 ↦ indist_of_isCIRProcess hX_cir hY (hX_0.trans hY0.symm)⟩

end MainTheorem

end PaperLib.ProbabilityTheory

end

end
