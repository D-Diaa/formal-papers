module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Tight Inexact Gradient Descent and Catalyst Proximal-Point Acceleration

Coordinate-free convergence on real inner product spaces for inexact gradient descent on strongly
convex `L`-smooth potentials and Catalyst inexact proximal-point acceleration.

## Main declarations
- `PaperLib.Optimization.isMinOn_univ_iff_grad_eq_zero`, `PaperLib.Optimization.inexactGdStep`,
  `PaperLib.Optimization.inexactGdIter`, `PaperLib.Optimization.inexactGdErrorCoeff`,
  `PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad`,
  `PaperLib.Optimization.two_mul_sub_le_norm_grad_sq_of_strongConvexOn`,
  `PaperLib.Optimization.apply_inexactGdStep_le`, `PaperLib.Optimization.inexactGdStep_sub_le`,
  `PaperLib.Optimization.inexactGdIter_sub_le`,
  `PaperLib.Optimization.hasLipschitzGrad_sub_half_norm_sub_sq`,
  `PaperLib.Optimization.exactGdStep_sub_le_sq`,
  `PaperLib.Optimization.inexactGdStep_sub_le_strong`,
  `PaperLib.Optimization.one_sub_mul_one_sub_half_le_exp`,
  `PaperLib.Optimization.inexactGdIter_sub_le_eps`.
- `PaperLib.Optimization.catalystSurrogate`,
  `PaperLib.Optimization.strongConvexOn_catalystSurrogate`,
  `PaperLib.Optimization.catalystSurrogate_le`,
  `PaperLib.Optimization.hasLipschitzGrad_catalystSurrogate`,
  `PaperLib.Optimization.existsUnique_isMinOn_catalystSurrogate`,
  `PaperLib.Optimization.catalystQ`,
  `PaperLib.Optimization.catalystSurrogate_condNum_eq_and_lt_two`,
  `PaperLib.Optimization.catalystBeta`, `PaperLib.Optimization.catalystAlpha_fixedPoint_iff`,
  `PaperLib.Optimization.catalystBeta_eq_mul_div`, `PaperLib.Optimization.catalystCenter`,
  `PaperLib.Optimization.catalyst_sub_opt_le`, `PaperLib.Optimization.catalystGeomEps`,
  `PaperLib.Optimization.catalyst_warmStart_sub_le_one`,
  `PaperLib.Optimization.catalyst_warmStart_sub_le_of_two_le`,
  `PaperLib.Optimization.catalyst_sub_opt_le_of_geomEps`,
  `PaperLib.Optimization.catalyst_sub_opt_le_eps_of_geomEps`,
  `PaperLib.Optimization.catalyst_warmStart_le_geomEps`,
  `PaperLib.Optimization.not_strongConvexOn_half_mul_norm_sq_add_norm_sub`.
-/

public section
noncomputable section
open Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization
private lemma two_mul_le_young {γ : ℝ} (hγ : 0 < γ) (a b : ℝ) :
    2 * (a * b) ≤ γ * a ^ 2 + (1 / γ) * b ^ 2 := by
  have hγ0 := hγ.ne'
  have hm := mul_le_mul_of_nonneg_left (sq_nonneg (γ * a - b)) (one_div_nonneg.2 hγ.le)
  linarith [show 1 / γ * (γ * a - b) ^ 2 = γ * a ^ 2 + (1 / γ) * b ^ 2 - 2 * (a * b) by
    field_simp; ring]

/-! ### Part 1: Tight Inexact Gradient Descent on Strongly Convex Smooth Potentials -/

/-- State-independent squared-norm gradient error coefficient `μ ^ 3 / (3 * L ^ 2)`. -/
def inexactGdErrorCoeff (μ L : ℝ) : ℝ := μ ^ 3 / (3 * L ^ 2)

/-- Defining formula for `PaperLib.Optimization.inexactGdErrorCoeff`. -/
theorem inexactGdErrorCoeff_def (μ L : ℝ) :
    inexactGdErrorCoeff μ L = μ ^ 3 / (3 * L ^ 2) := by
  rw [inexactGdErrorCoeff]

@[simp, grind =] theorem inexactGdErrorCoeff_zero_left (L : ℝ) : inexactGdErrorCoeff 0 L = 0 := by
  simp [inexactGdErrorCoeff_def]

/-- Strict positivity `0 < inexactGdErrorCoeff μ L` whenever `0 < μ ≤ L`. -/
theorem inexactGdErrorCoeff_pos {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 < inexactGdErrorCoeff μ L := by
  have := hμ.trans_le hμL; rw [inexactGdErrorCoeff_def]; positivity

/-- Exponential upper bound `(1 - q) * (1 - q / 2) ≤ exp (-3 * q / 2)` valid for all `q ≤ 1`. -/
theorem one_sub_mul_one_sub_half_le_exp {q : ℝ} (hq1 : q ≤ 1) :
    (1 - q) * (1 - q / 2) ≤ Real.exp (-3 * q / 2) := by
  have hm := mul_le_mul (by linarith [Real.add_one_le_exp (-q)] : 1 - q ≤ Real.exp (-q))
    (by linarith [Real.add_one_le_exp (-q / 2)] : 1 - q / 2 ≤ Real.exp (-q / 2))
    (by linarith) (Real.exp_pos (-q)).le
  rw [← Real.exp_add] at hm; convert hm using 2; ring
section InexactGdIterDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Single inexact gradient-descent step `x - (1 / L) • gHat` with step size `1 / L`. -/
def inexactGdStep (L : ℝ) (gHat x : E) : E := x - (1 / L) • gHat

/-- Defining formula for `PaperLib.Optimization.inexactGdStep`. -/
theorem inexactGdStep_def (L : ℝ) (gHat x : E) :
    inexactGdStep L gHat x = x - (1 / L) • gHat := by
  rw [inexactGdStep]

@[simp, grind =] theorem inexactGdStep_zero_grad (L : ℝ) (x : E) :
    inexactGdStep L 0 x = x := by simp [inexactGdStep_def]

@[simp, grind =] theorem inexactGdStep_zero_lip (gHat x : E) :
    inexactGdStep 0 gHat x = x := by simp [inexactGdStep_def]

/-- Iterate sequence of inexact gradient descent starting at `x₀` with step size `1 / L`. -/
def inexactGdIter (L : ℝ) (gOracle : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      inexactGdStep L (gOracle k (inexactGdIter L gOracle x₀ k)) (inexactGdIter L gOracle x₀ k)

/-- Unfolding formula for `PaperLib.Optimization.inexactGdIter` at any step `k : ℕ`. -/
theorem inexactGdIter_def (L : ℝ) (gOracle : ℕ → E → E) (x₀ : E) (k : ℕ) :
    inexactGdIter L gOracle x₀ k = if k = 0 then x₀ else
      inexactGdStep L (gOracle (k - 1) (inexactGdIter L gOracle x₀ (k - 1)))
        (inexactGdIter L gOracle x₀ (k - 1)) := by cases k <;> rfl

@[simp, grind =] theorem inexactGdIter_zero (L : ℝ) (gOracle : ℕ → E → E) (x₀ : E) :
    inexactGdIter L gOracle x₀ 0 = x₀ := by
  rw [inexactGdIter]

@[simp, grind =] theorem inexactGdIter_succ (L : ℝ) (gOracle : ℕ → E → E) (x₀ : E) (k : ℕ) :
    inexactGdIter L gOracle x₀ (k + 1) =
      inexactGdStep L (gOracle k (inexactGdIter L gOracle x₀ k))
        (inexactGdIter L gOracle x₀ k) := by
  rw [inexactGdIter]
end InexactGdIterDefs
section InexactGradientDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma hasFDerivAt_half_mul_norm_sub_sq (c : ℝ) (z u : E) :
    HasFDerivAt (fun w : E ↦ c / 2 * ‖w - z‖ ^ 2) (innerSL ℝ (c • (u - z))) u := by
  have hnsq : HasFDerivAt (fun w : E ↦ ‖w - z‖ ^ 2) (2 • innerSL ℝ (u - z)) u := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      ((hasStrictFDerivAt_norm_sq (u - z)).hasFDerivAt).comp u ((hasFDerivAt_id u).sub_const z)
  have hq : HasFDerivAt (fun w : E ↦ c / 2 * ‖w - z‖ ^ 2)
      ((c / 2) • (2 • innerSL ℝ (u - z))) u := by convert hnsq.const_smul (c / 2) using 1
  exact hq.congr_fderiv (by ext w; simp [nsmul_eq_mul]; ring)

private lemma exactGdStep_eq_of_eq {μ : ℝ} {F : E → ℝ} {g : E → E} {xStar : E} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad μ F g)
    (hmin : IsMinOn F univ xStar) (x : E) : x - (1 / μ) • g x = xStar := by
  have hst := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad hμ hμ hconv
    hsmooth (by positivity : 0 ≤ 1 / μ) (by rw [div_le_div_iff₀ hμ (add_pos hμ hμ)]; linarith)
    (by rw [mul_one_div_cancel hμ.ne']) x xStar
  rwa [hsmooth.grad_eq_zero_of_isMin hmin, smul_zero, sub_zero, mul_one_div_cancel hμ.ne',
    sub_self, zero_mul, norm_le_zero_iff, sub_eq_zero] at hst

/-- First-order optimality characterization on `Set.univ` for convex `L`-smooth potentials. -/
theorem isMinOn_univ_iff_grad_eq_zero {L : ℝ} {F : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) {xStar : E} : IsMinOn F univ xStar ↔ g xStar = 0 :=
  ⟨hsmooth.grad_eq_zero_of_isMin, fun hg y _ ↦ by
    simpa [hg] using hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) y⟩

/-- Global minimizer existence and uniqueness (`0 < μ ≤ L`) via Banach fixed-point contraction. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad [CompleteSpace E] {μ L : ℝ}
    {F : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) : ∃! xStar : E, IsMinOn F univ xStar := by
  have hL : 0 < L := hμ.trans_le hμL
  have hα : 1 / L ≤ 2 / (μ + L) := by rw [div_le_div_iff₀ hL (add_pos hμ hL)]; linarith
  have hmα : μ * (1 / L) ≤ 1 := by rw [mul_one_div, div_le_one hL]; exact hμL
  obtain ⟨xStar, hfp, -, -⟩ := ContractingWith.exists_fixedPoint ⟨by
      rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.2 hmα)]
      linarith [show 0 < μ * (1 / L) by positivity],
    TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad hμ hL hconv hsmooth
      (by positivity) hα hmα⟩ (0 : E) (edist_ne_top _ _)
  have hsmul0 : (1 / L) • g xStar = 0 := by
    simpa using congrArg (xStar - ·) (hfp : xStar - (1 / L) • g xStar = xStar)
  have hg0 : g xStar = 0 := (smul_eq_zero.1 hsmul0).resolve_left (one_div_ne_zero hL.ne')
  have hmin : IsMinOn F univ xStar := fun y _ ↦ by
    change F xStar ≤ F y; have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt
      (hsmooth.hasFDerivAt xStar) y
    rw [hg0, inner_zero_left, add_zero] at hlow
    linarith [show 0 ≤ μ / 2 * ‖y - xStar‖ ^ 2 by positivity]
  refine ⟨xStar, hmin, fun y hy ↦ sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm ?_
    (sq_nonneg _))))⟩
  have hgrow := hconv.half_mul_norm_sub_sq_le_of_isMin hmin y
  have hle0 : F y - F xStar ≤ 0 := sub_nonpos.2 (hy (mem_univ xStar))
  nlinarith

/-- Polyak–Łojasiewicz gradient dominance `2 * μ * (F x - F y) ≤ ‖g x‖ ^ 2` (`0 < μ`). -/
theorem two_mul_sub_le_norm_grad_sq_of_strongConvexOn {μ : ℝ} {F : E → ℝ} {g : E → E} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ F) (hd : ∀ z : E, HasFDerivAt F (innerSL ℝ (g z)) z) (x y : E) :
    2 * μ * (F x - F y) ≤ ‖g x‖ ^ 2 := by
  have hsq : 0 ≤ ‖g x + μ • (y - x)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right, mul_pow] at hsq
  linarith [mul_le_mul_of_nonneg_left (hconv.add_inner_add_half_le_of_hasFDerivAt (hd x) y)
    (show 0 ≤ 2 * μ by positivity)]

/-- Quadratic descent upper bound for one inexact gradient step on an `L`-smooth potential. -/
theorem apply_inexactGdStep_le {L : ℝ} {F : E → ℝ} {g : E → E} (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (gHat x : E) : F (inexactGdStep L gHat x) ≤
      F x - 1 / (2 * L) * ‖g x‖ ^ 2 + 1 / (2 * L) * ‖gHat - g x‖ ^ 2 := by
  set e : E := gHat - g x; have hL0 : L ≠ 0 := hL.ne'
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (inexactGdStep L gHat x)
  rw [show inexactGdStep L gHat x - x = -((1 / L) • (g x + e)) by
      rw [inexactGdStep_def]; dsimp only [e]; module, inner_neg_right, real_inner_smul_right,
    inner_add_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow, norm_add_sq_real] at hdesc
  linarith [show -(1 / L * (‖g x‖ ^ 2 + ⟪g x, e⟫)) +
    L / 2 * ((1 / L) ^ 2 * (‖g x‖ ^ 2 + 2 * ⟪g x, e⟫ + ‖e‖ ^ 2)) =
    -(1 / (2 * L) * ‖g x‖ ^ 2) + 1 / (2 * L) * ‖e‖ ^ 2 by field_simp; ring]

/-- Standard one-step Polyak–Łojasiewicz contraction for inexact gradient descent. -/
theorem inexactGdStep_sub_le {μ L : ℝ} {F : E → ℝ} {g : E → E} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (xStar gHat x : E) : F (inexactGdStep L gHat x) - F xStar ≤
      (1 - μ / L) * (F x - F xStar) + 1 / (2 * L) * ‖gHat - g x‖ ^ 2 := by
  have hL0 : L ≠ 0 := hL.ne'
  linarith [apply_inexactGdStep_le hL hsmooth gHat x, mul_le_mul_of_nonneg_left
    (two_mul_sub_le_norm_grad_sq_of_strongConvexOn hμ hconv hsmooth.hasFDerivAt x xStar)
    (show 0 ≤ 1 / (2 * L) by positivity),
    show 1 / (2 * L) * (2 * μ * (F x - F xStar)) = μ / L * (F x - F xStar) by field_simp]

/-- Unrolled `K`-step Polyak–Łojasiewicz bound under uniform gradient error `δ_err`. -/
theorem inexactGdIter_sub_le {μ L δ_err : ℝ} {F : E → ℝ} {g : E → E} {gOracle : ℕ → E → E}
    {x₀ xStar : E} {K : ℕ} (hμ : 0 < μ) (hμL : μ ≤ L) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (herr : ∀ k < K,
      ‖gOracle k (inexactGdIter L gOracle x₀ k) - g (inexactGdIter L gOracle x₀ k)‖ ≤ δ_err) :
    F (inexactGdIter L gOracle x₀ K) - F xStar ≤
      (1 - μ / L) ^ K * (F x₀ - F xStar) + δ_err ^ 2 / (2 * μ) := by
  have hL : 0 < L := hμ.trans_le hμL
  have h1q : 0 ≤ 1 - μ / L := sub_nonneg.2 ((div_le_one hL).2 hμL)
  suffices htight : F (inexactGdIter L gOracle x₀ K) - F xStar ≤
      (1 - μ / L) ^ K * (F x₀ - F xStar) + (1 - (1 - μ / L) ^ K) * (δ_err ^ 2 / (2 * μ)) by
    nlinarith [pow_nonneg h1q K, show 0 ≤ δ_err ^ 2 / (2 * μ) by positivity]
  induction K with
  | zero => simp
  | succ k ih =>
    have hk_err := herr k (Nat.lt_succ_self k)
    have hsq : ‖gOracle k (inexactGdIter L gOracle x₀ k) -
        g (inexactGdIter L gOracle x₀ k)‖ ^ 2 ≤ δ_err ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hk_err)).2 hk_err
    have hμ0 : μ ≠ 0 := hμ.ne'; have hL0 : L ≠ 0 := hL.ne'
    rw [inexactGdIter_succ]
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * L)),
      mul_le_mul_of_nonneg_left (ih fun j hj ↦ herr j (Nat.lt_succ_of_lt hj)) h1q,
      inexactGdStep_sub_le hμ hL hconv hsmooth xStar
        (gOracle k (inexactGdIter L gOracle x₀ k)) (inexactGdIter L gOracle x₀ k),
      show 1 / (2 * L) * δ_err ^ 2 = (μ / L) * (δ_err ^ 2 / (2 * μ)) by field_simp,
      show (1 - μ / L) * ((1 - μ / L) ^ k * (F x₀ - F xStar) +
        (1 - (1 - μ / L) ^ k) * (δ_err ^ 2 / (2 * μ))) + (μ / L) * (δ_err ^ 2 / (2 * μ)) =
        (1 - μ / L) ^ (k + 1) * (F x₀ - F xStar) +
          (1 - (1 - μ / L) ^ (k + 1)) * (δ_err ^ 2 / (2 * μ)) by ring]

/-- Convexity and `(L - μ)`-smoothness of `u ↦ F u - μ / 2 * ‖u - xStar‖ ^ 2` (`0 < μ ≤ L`). -/
theorem hasLipschitzGrad_sub_half_norm_sub_sq {μ L : ℝ} {F : E → ℝ} {g : E → E} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (xStar : E) : ConvexOn ℝ univ (fun u ↦ F u - μ / 2 * ‖u - xStar‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad (L - μ) (fun u ↦ F u - μ / 2 * ‖u - xStar‖ ^ 2)
        (fun u ↦ g u - μ • (u - xStar)) := by
  have hL : 0 < L := hμ.trans_le hμL
  refine ⟨?_, TauCeti.hasLipschitzGrad_iff.2 ⟨sub_nonneg.2 hμL, fun u ↦ ?_, fun u v ↦ ?_⟩⟩
  · have hlin : ConvexOn ℝ univ (fun u : E ↦ (μ • innerSL ℝ xStar) u + (-μ / 2 * ‖xStar‖ ^ 2)) :=
      (LinearMap.convexOn (μ • innerSL ℝ xStar).toLinearMap convex_univ).add_const _
    refine ((TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hconv).add hlin).congr fun u _ ↦ ?_
    dsimp only [Pi.add_apply]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      norm_sub_sq_real, real_inner_comm xStar u]; ring
  · exact ((hsmooth.hasFDerivAt u).sub (hasFDerivAt_half_mul_norm_sub_sq μ xStar u)).congr_fderiv
      (by ext w; simp only [sub_apply, innerSL_apply_apply, inner_sub_left])
  · have hsum : 0 < μ + L := add_pos hμ hL; have hne : μ + L ≠ 0 := hsum.ne'
    have hm := mul_le_mul_of_nonneg_left
      (TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ hL hconv hsmooth u v)
      hsum.le
    rw [show (μ + L) * (μ * L / (μ + L) * ‖u - v‖ ^ 2 + 1 / (μ + L) * ‖g u - g v‖ ^ 2) =
      μ * L * ‖u - v‖ ^ 2 + ‖g u - g v‖ ^ 2 by field_simp] at hm
    have hlip_sq : ‖g u - g v‖ ^ 2 ≤ L ^ 2 * ‖u - v‖ ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).2
        (hsmooth.lipschitz u v)).trans_eq (mul_pow L ‖u - v‖ 2)
    have hmul : (μ + L) * ‖(g u - μ • (u - xStar)) - (g v - μ • (v - xStar))‖ ^ 2 ≤
        (μ + L) * (((L - μ) * ‖u - v‖) ^ 2) := by
      rw [show (g u - μ • (u - xStar)) - (g v - μ • (v - xStar)) = (g u - g v) - μ • (u - v) by
        module, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right,
        mul_pow, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * μ by positivity),
        mul_le_mul_of_nonneg_left hlip_sq (sub_nonneg.2 hμL)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.2 hμL) (norm_nonneg _))).1
      (le_of_mul_le_mul_left hmul hsum)

/-- Exact `(1 - μ / L) ^ 2` suboptimality contraction of an exact gradient step (`0 < μ ≤ L`). -/
theorem exactGdStep_sub_le_sq {μ L : ℝ} {F : E → ℝ} {g : E → E} {xStar : E} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hmin : IsMinOn F univ xStar) (x : E) :
    F (x - (1 / L) • g x) - F xStar ≤ (1 - μ / L) ^ 2 * (F x - F xStar) := by
  have hL : 0 < L := hμ.trans_le hμL; have hgStar := hsmooth.grad_eq_zero_of_isMin hmin
  rcases hμL.eq_or_lt with rfl | hlt
  · rw [exactGdStep_eq_of_eq hμ hconv hsmooth hmin x, sub_self, div_self hμ.ne']; simp
  · obtain ⟨hconv_t, hsmooth_t⟩ := hasLipschitzGrad_sub_half_norm_sub_sq hμ hμL hconv hsmooth xStar
    set fT : E → ℝ := fun u ↦ F u - μ / 2 * ‖u - xStar‖ ^ 2
    set gT : E → E := fun u ↦ g u - μ • (u - xStar)
    set x₁ : E := x - (1 / L) • g x; set q : ℝ := μ / L
    have hL' : 0 < L - μ := sub_pos.2 hlt; have hq_pos : 0 < q := div_pos hμ hL
    have h1q_pos : 0 < 1 - q := sub_pos.2 ((div_lt_one hL).2 hlt)
    have hL0 : L ≠ 0 := hL.ne'; have hL'0 : L - μ ≠ 0 := hL'.ne'
    have hw1 := mul_le_mul_of_nonneg_left (TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL'
      hconv_t hsmooth_t.hasFDerivAt hsmooth_t.apply_le_add_inner_add_div_norm_sq x₁ x) h1q_pos.le
    have hw2 := mul_le_mul_of_nonneg_left (TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL'
      hconv_t hsmooth_t.hasFDerivAt hsmooth_t.apply_le_add_inner_add_div_norm_sq x xStar)
      (mul_pos hq_pos h1q_pos).le
    have hw3 := mul_le_mul_of_nonneg_left (TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL'
      hconv_t hsmooth_t.hasFDerivAt hsmooth_t.apply_le_add_inner_add_div_norm_sq x₁ xStar) hq_pos.le
    have hgT_star : gT xStar = 0 := by simp [gT, hgStar]
    have hnorm_x₁ : μ / 2 * ‖x₁ - xStar‖ ^ 2 = μ / 2 * (1 - q) ^ 2 * ‖x - xStar‖ ^ 2 -
        q * (1 - q) * ⟪gT x, x - xStar⟫ + q / (2 * L) * ‖gT x‖ ^ 2 := by
      rw [show x₁ - xStar = (1 - q) • (x - xStar) - (1 / L) • gT x by
        dsimp only [x₁, gT, q]; match_scalars <;> field_simp <;> ring, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg h1q_pos.le, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le),
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (x - xStar) (gT x), mul_pow,
        mul_pow]; dsimp only [q]; field_simp
    have hin13 : (1 - q) * ⟪gT x₁, x - x₁⟫ + q * ⟪gT x₁, xStar - x₁⟫ = 1 / L * ⟪gT x₁, gT x⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
        show (1 - q) • (x - x₁) + q • (xStar - x₁) = (1 / L) • gT x by
          dsimp only [x₁, gT, q]; match_scalars <;> field_simp <;> ring, real_inner_smul_right]
    rw [show (1 - q) * (1 / (2 * (L - μ)) * ‖gT x - gT x₁‖ ^ 2) =
      1 / (2 * L) * ‖gT x‖ ^ 2 - 1 / L * ⟪gT x₁, gT x⟫ + 1 / (2 * L) * ‖gT x₁‖ ^ 2 by
        rw [norm_sub_sq_real (gT x) (gT x₁), real_inner_comm (gT x) (gT x₁)]
        dsimp only [q]; field_simp] at hw1
    rw [show q * (1 - q) * (1 / (2 * (L - μ)) * ‖gT xStar - gT x‖ ^ 2) = q / (2 * L) * ‖gT x‖ ^ 2 by
        rw [hgT_star, zero_sub, norm_neg]; dsimp only [q]; field_simp,
      show fT xStar = F xStar by simp [fT], show ⟪gT x, xStar - x⟫ = -⟪gT x, x - xStar⟫ by
        rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]] at hw2
    rw [show q * (1 / (2 * (L - μ)) * ‖gT xStar - gT x₁‖ ^ 2) =
      q / (2 * (L - μ)) * ‖gT x₁‖ ^ 2 by rw [hgT_star, zero_sub, norm_neg]; ring,
      show fT xStar = F xStar by simp [fT]] at hw3
    have hrhs_eq : (1 - q) * (fT x - fT x₁ - ⟪gT x₁, x - x₁⟫) +
        q * (1 - q) * (F xStar - fT x - -⟪gT x, x - xStar⟫) +
        q * (F xStar - fT x₁ - ⟪gT x₁, xStar - x₁⟫) =
        (1 - q) ^ 2 * (F x - F xStar) - (F x₁ - F xStar) -
          μ / 2 * (1 - q) ^ 2 * ‖x - xStar‖ ^ 2 + μ / 2 * ‖x₁ - xStar‖ ^ 2 +
          q * (1 - q) * ⟪gT x, x - xStar⟫ -
          ((1 - q) * ⟪gT x₁, x - x₁⟫ + q * ⟪gT x₁, xStar - x₁⟫) := by dsimp only [fT]; ring
    linarith [show 0 ≤ 1 / (2 * L) * ‖gT x‖ ^ 2 by positivity,
      show 0 ≤ 1 / (2 * L) * ‖gT x₁‖ ^ 2 + q / (2 * (L - μ)) * ‖gT x₁‖ ^ 2 by positivity]

/-- Strengthened `(1 - μ / L) * (1 - μ / (2 * L))` contraction for inexact GD (`0 < μ ≤ L`). -/
theorem inexactGdStep_sub_le_strong {μ L : ℝ} {F : E → ℝ} {g : E → E} {xStar : E} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hmin : IsMinOn F univ xStar) (gHat x : E) : F (inexactGdStep L gHat x) - F xStar ≤
      (1 - μ / L) * (1 - μ / (2 * L)) * (F x - F xStar) + (1 / μ) * ‖gHat - g x‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL; set x₁ : E := x - (1 / L) • g x; set e : E := gHat - g x
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x₁ (inexactGdStep L gHat x)
  rw [show inexactGdStep L gHat x - x₁ = -((1 / L) • e) by
      dsimp only [inexactGdStep, x₁, e]; module,
    inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow, ← mul_assoc] at hdesc
  have hexact := exactGdStep_sub_le_sq hμ hμL hconv hsmooth hmin x
  rcases hμL.eq_or_lt with rfl | hlt
  · have hμ0 : μ ≠ 0 := hμ.ne'
    rw [show x₁ = xStar from exactGdStep_eq_of_eq hμ hconv hsmooth hmin x,
      hsmooth.grad_eq_zero_of_isMin hmin, inner_zero_left, mul_zero,
      show μ / 2 * (1 / μ) ^ 2 * ‖e‖ ^ 2 = 1 / (2 * μ) * ‖e‖ ^ 2 by field_simp] at hdesc
    rw [div_self hμ.ne', sub_self, zero_mul, zero_mul, zero_add]
    linarith [mul_le_mul_of_nonneg_right
      (by rw [div_le_div_iff₀ (by positivity) hμ]; linarith : 1 / (2 * μ) ≤ 1 / μ) (sq_nonneg ‖e‖)]
  · set q : ℝ := μ / L; have hq_pos : 0 < q := div_pos hμ hL
    have h1q_pos : 0 < 1 - q := sub_pos.2 ((div_lt_one hL).2 hlt)
    set γ : ℝ := q / (2 * (1 - q)); have hγ_pos : 0 < γ := by positivity
    have hL0 : L ≠ 0 := hL.ne'; have hμ0 : μ ≠ 0 := hμ.ne'
    have h1q0 : 1 - μ / L ≠ 0 := h1q_pos.ne'; have hγ0 : γ ≠ 0 := hγ_pos.ne'
    have hcs : -(1 / L * ⟪g x₁, e⟫) ≤ 1 / (2 * L) * (2 * (‖g x₁‖ * ‖e‖)) := by
      have hm := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm (g x₁) e))
        (one_div_nonneg.2 hL.le)
      linarith [show 1 / (2 * L) * (2 * (‖g x₁‖ * ‖e‖)) = 1 / L * (‖g x₁‖ * ‖e‖) by ring]
    have hyoung := mul_le_mul_of_nonneg_left (two_mul_le_young hγ_pos ‖g x₁‖ ‖e‖)
      (show 0 ≤ 1 / (2 * L) by positivity)
    rw [mul_add, show 1 / (2 * L) * (γ * ‖g x₁‖ ^ 2) = γ / (2 * L) * ‖g x₁‖ ^ 2 by ring,
      show 1 / (2 * L) * (1 / γ * ‖e‖ ^ 2) = 1 / (2 * L * γ) * ‖e‖ ^ 2 by ring] at hyoung
    have hgrad_term : γ / (2 * L) * ‖g x₁‖ ^ 2 ≤ γ * (F x₁ - F xStar) := by
      have hm := mul_le_mul_of_nonneg_left (hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x₁)
        (show 0 ≤ γ / (2 * L) by positivity)
      rwa [show γ / (2 * L) * (2 * L * (F x₁ - F xStar)) = γ * (F x₁ - F xStar) by field_simp] at hm
    have hc_e : 1 / (2 * L * γ) * ‖e‖ ^ 2 + L / 2 * (1 / L) ^ 2 * ‖e‖ ^ 2 =
        (2 - q) / (2 * μ) * ‖e‖ ^ 2 := by dsimp only [γ, q]; field_simp; ring
    have hmul_ex := mul_le_mul_of_nonneg_left hexact (show 0 ≤ 1 + γ by positivity)
    rw [show (1 + γ) * ((1 - q) ^ 2 * (F x - F xStar)) =
      (1 - q) * (1 - μ / (2 * L)) * (F x - F xStar) by dsimp only [γ, q]; field_simp; ring]
      at hmul_ex
    linarith [mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) hμ]; nlinarith :
      (2 - q) / (2 * μ) ≤ 1 / μ) (sq_nonneg ‖e‖)]

/-- Iteration complexity of inexact GD under tolerance `inexactGdErrorCoeff μ L * ε`. -/
theorem inexactGdIter_sub_le_eps {μ L C₀ ε : ℝ} {F : E → ℝ} {g : E → E} {gOracle : ℕ → E → E}
    {x₀ xStar : E} (hμ : 0 < μ) (hμL : μ ≤ L) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hmin : IsMinOn F univ xStar) (hC₀ : 0 < C₀)
    (hε : 0 < ε) (herr : ∀ k < Nat.ceil ((L / μ) * Real.log ((F x₀ - F xStar + C₀) / ε)),
      ‖gOracle k (inexactGdIter L gOracle x₀ k) - g (inexactGdIter L gOracle x₀ k)‖ ^ 2 ≤
        inexactGdErrorCoeff μ L * ε) : F (inexactGdIter L gOracle x₀
      (Nat.ceil ((L / μ) * Real.log ((F x₀ - F xStar + C₀) / ε)))) - F xStar ≤ ε := by
  have hL : 0 < L := hμ.trans_le hμL; set q : ℝ := μ / L; set Δ₀ : ℝ := F x₀ - F xStar
  set K : ℕ := Nat.ceil ((L / μ) * Real.log ((Δ₀ + C₀) / ε))
  have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.2 (hmin (mem_univ x₀))
  have hq_pos : 0 < q := div_pos hμ hL; have hq_le : q ≤ 1 := (div_le_one hL).2 hμL
  have harg_pos : 0 < (Δ₀ + C₀) / ε := div_pos (add_pos_of_nonneg_of_pos hΔ₀ hC₀) hε
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have hexp := Real.exp_le_exp.2 (nonpos_of_mul_nonpos_right (Nat.ceil_eq_zero.1 hK0)
      (div_pos hL hμ))
    rw [Real.exp_log harg_pos, Real.exp_zero, div_le_one hε] at hexp
    rw [hK0, inexactGdIter_zero]; linarith
  · set r : ℝ := (1 - q) * (1 - q / 2)
    have hr_nonneg : 0 ≤ r := mul_nonneg (sub_nonneg.2 hq_le) (by linarith)
    have h1r_ge : q ≤ 1 - r := by dsimp only [r]; nlinarith
    have hμ0 : μ ≠ 0 := hμ.ne'; have hL0 : L ≠ 0 := hL.ne'
    have hunroll : ∀ j ≤ K, F (inexactGdIter L gOracle x₀ j) - F xStar ≤
        r ^ j * Δ₀ + (1 - r ^ j) * (q / 3 * ε) := by
      intro j hj; induction j with
      | zero => simp [Δ₀]
      | succ m ih =>
        have hmK : m < K := Nat.lt_of_succ_le hj
        have hmul_ih := mul_le_mul_of_nonneg_left (ih hmK.le) hr_nonneg
        have hstep := inexactGdStep_sub_le_strong hμ hμL hconv hsmooth hmin
          (gOracle m (inexactGdIter L gOracle x₀ m)) (inexactGdIter L gOracle x₀ m)
        have hm1 := mul_le_mul_of_nonneg_left (herr m hmK) (one_div_nonneg.2 hμ.le)
        rw [inexactGdErrorCoeff_def, show (1 / μ) * (μ ^ 3 / (3 * L ^ 2) * ε) = q ^ 2 / 3 * ε by
          dsimp only [q]; field_simp] at hm1
        have hm2 := mul_le_mul_of_nonneg_right h1r_ge (show 0 ≤ q / 3 * ε by positivity)
        rw [inexactGdIter_succ]
        rw [show (1 - μ / L) * (1 - μ / (2 * L)) = r by dsimp only [r, q]; ring] at hstep
        linarith [show q * (q / 3 * ε) = q ^ 2 / 3 * ε by ring,
          show r * (r ^ m * Δ₀ + (1 - r ^ m) * (q / 3 * ε)) + (1 - r) * (q / 3 * ε) =
            r ^ (m + 1) * Δ₀ + (1 - r ^ (m + 1)) * (q / 3 * ε) by ring]
    have hr_exp : r ^ K ≤ Real.exp (-3 * q * K / 2) :=
      (pow_le_pow_left₀ hr_nonneg (one_sub_mul_one_sub_half_le_exp hq_le) K).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hlog_qK : Real.log ((Δ₀ + C₀) / ε) ≤ q * K := by
      have hm := mul_le_mul_of_nonneg_left
        (Nat.le_ceil ((L / μ) * Real.log ((Δ₀ + C₀) / ε))) hq_pos.le
      rwa [show q * ((L / μ) * Real.log ((Δ₀ + C₀) / ε)) = Real.log ((Δ₀ + C₀) / ε) by
        dsimp only [q]; field_simp] at hm
    have hexp_qK := Real.exp_le_exp.2 hlog_qK
    rw [Real.exp_log harg_pos, div_le_iff₀ hε] at hexp_qK
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hKpos
    have hrK_Δ₀ : r ^ K * Δ₀ ≤ Real.exp (-q / 2) * ε :=
      (mul_le_mul hr_exp (by linarith : Δ₀ ≤ ε * Real.exp (q * K)) hΔ₀ (Real.exp_pos _).le).trans <|
        (by rw [mul_comm ε _, ← mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring :
          Real.exp (-3 * q * K / 2) * (ε * Real.exp (q * K)) = Real.exp (-q * K / 2) * ε).trans_le
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) hε.le)
    have hexp_alg : Real.exp (-q / 2) ≤ 1 - q / 3 := by
      have h1 : 1 + q / 2 ≤ Real.exp (q / 2) := by linarith [Real.add_one_le_exp (q / 2)]
      have hm := mul_le_mul_of_nonneg_right ((by nlinarith : 1 ≤ (1 - q / 3) * (1 + q / 2)).trans
        (mul_le_mul_of_nonneg_left h1 (by linarith))) (Real.exp_pos (-q / 2)).le
      rwa [one_mul, mul_assoc, ← Real.exp_add, show q / 2 + -q / 2 = 0 by ring, Real.exp_zero,
        mul_one] at hm
    linarith [hunroll K le_rfl, hrK_Δ₀.trans (mul_le_mul_of_nonneg_right hexp_alg hε.le),
      mul_le_of_le_one_left (by positivity : 0 ≤ q / 3 * ε)
        (sub_le_self 1 (pow_nonneg hr_nonneg K))]
end InexactGradientDescent
/-! ### Part 2: Catalyst Inexact Proximal-Point Acceleration -/
/-- Inverse surrogate conditioning parameter `catalystQ μ κ = μ / (μ + κ)`. -/
def catalystQ (μ κ : ℝ) : ℝ := μ / (μ + κ)

/-- Defining formula for `PaperLib.Optimization.catalystQ`. -/
theorem catalystQ_def (μ κ : ℝ) : catalystQ μ κ = μ / (μ + κ) := by rw [catalystQ]

@[simp, grind =] theorem catalystQ_zero_left (κ : ℝ) : catalystQ 0 κ = 0 := by simp [catalystQ_def]

/-- When `κ = 0` and `μ ≠ 0`, `catalystQ μ 0 = 1`. -/
theorem catalystQ_zero_right {μ : ℝ} (hμ : μ ≠ 0) :
    catalystQ μ 0 = 1 := by rw [catalystQ_def, add_zero, div_self hμ]

/-- Strict positivity `0 < catalystQ μ κ` for `0 < μ` and `0 ≤ κ`. -/
theorem catalystQ_pos {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ) : 0 < catalystQ μ κ :=
  div_pos hμ (add_pos_of_pos_of_nonneg hμ hκ)

/-- Upper bound `catalystQ μ κ ≤ 1` for `0 < μ` and `0 ≤ κ`. -/
theorem catalystQ_le_one {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ) : catalystQ μ κ ≤ 1 := by
  rw [catalystQ_def, div_le_one (add_pos_of_pos_of_nonneg hμ hκ)]; linarith

/-- For `0 < q ≤ 1`, `α = √q` uniquely solves `α ^ 2 = (1 - α) * (√q) ^ 2 + q * α` in `Ioc 0 1`. -/
theorem catalystAlpha_fixedPoint_iff {q α : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (α ∈ Ioc 0 1 ∧ α ^ 2 = (1 - α) * Real.sqrt q ^ 2 + q * α) ↔ α = Real.sqrt q := by
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  refine ⟨fun ⟨⟨hα0, _⟩, heq⟩ ↦ ?_, ?_⟩
  · rw [hsq] at heq; rw [← (by linear_combination heq : α ^ 2 = q), Real.sqrt_sq hα0.le]
  · rintro rfl; exact ⟨⟨Real.sqrt_pos.2 hq, Real.sqrt_le_one.2 hq1⟩, by rw [hsq]; ring⟩

/-- Constant Catalyst extrapolation momentum `(1 - √q) / (1 + √q)`. -/
def catalystBeta (q : ℝ) : ℝ := (1 - Real.sqrt q) / (1 + Real.sqrt q)

/-- Defining formula for `PaperLib.Optimization.catalystBeta`. -/
theorem catalystBeta_def (q : ℝ) :
    catalystBeta q = (1 - Real.sqrt q) / (1 + Real.sqrt q) := by
  rw [catalystBeta]

@[simp, grind =] theorem catalystBeta_zero : catalystBeta 0 = 1 := by simp [catalystBeta_def]

@[simp, grind =] theorem catalystBeta_one : catalystBeta 1 = 0 := by simp [catalystBeta_def]

/-- Equivalence of `catalystBeta q` with `√q * (1 - √q) / (q + √q)` for `0 < q`. -/
theorem catalystBeta_eq_mul_div {q : ℝ} (hq : 0 < q) :
    catalystBeta q = Real.sqrt q * (1 - Real.sqrt q) / (q + Real.sqrt q) := by
  rw [catalystBeta_def, div_eq_div_iff (by linarith [Real.sqrt_pos.2 hq]) (by positivity)]
  linear_combination -(1 - Real.sqrt q) * (Real.sq_sqrt hq.le)

/-- Nonnegativity `0 ≤ catalystBeta q` for `q ≤ 1`. -/
theorem catalystBeta_nonneg {q : ℝ} (hq1 : q ≤ 1) : 0 ≤ catalystBeta q :=
  div_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2 hq1)) (by linarith [Real.sqrt_nonneg q])

/-- Upper bound `catalystBeta q ≤ 1` for every `q : ℝ`. -/
theorem catalystBeta_le_one (q : ℝ) : catalystBeta q ≤ 1 :=
  (div_le_one (by linarith [Real.sqrt_nonneg q])).2 (by linarith [Real.sqrt_nonneg q])

/-- Surrogate condition number identity and `< 2` bound at `κ = L₁ - μ` (`0 < μ ≤ L₁`). -/
theorem catalystSurrogate_condNum_eq_and_lt_two {μ L₁ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L₁) :
    (L₁ + (L₁ - μ)) / (μ + (L₁ - μ)) = (2 * L₁ - μ) / L₁ ∧ (2 * L₁ - μ) / L₁ < 2 :=
  ⟨by ring, by rw [div_lt_iff₀ (hμ.trans_le hμL)]; linarith⟩

/-- Geometric Catalyst inner accuracy schedule `(1 / 9) * (1 - √q / 3) ^ j * Δ₀`. -/
def catalystGeomEps (q Δ₀ : ℝ) (j : ℕ) : ℝ := (1 / 9) * (1 - Real.sqrt q / 3) ^ j * Δ₀

/-- Defining formula for `PaperLib.Optimization.catalystGeomEps`. -/
theorem catalystGeomEps_def (q Δ₀ : ℝ) (j : ℕ) :
    catalystGeomEps q Δ₀ j = (1 / 9) * (1 - Real.sqrt q / 3) ^ j * Δ₀ := by
  rw [catalystGeomEps]

@[simp, grind =] theorem catalystGeomEps_zero_step (q Δ₀ : ℝ) :
    catalystGeomEps q Δ₀ 0 = (1 / 9) * Δ₀ := by simp [catalystGeomEps_def]

@[simp, grind =] theorem catalystGeomEps_zero_gap (q : ℝ) (j : ℕ) :
    catalystGeomEps q 0 j = 0 := by simp [catalystGeomEps_def]

/-- Nonnegativity `0 ≤ catalystGeomEps q Δ₀ j` for `q ≤ 1` and `0 ≤ Δ₀`. -/
theorem catalystGeomEps_nonneg {q Δ₀ : ℝ} (hq1 : q ≤ 1) (hΔ₀ : 0 ≤ Δ₀) (j : ℕ) :
    0 ≤ catalystGeomEps q Δ₀ j := by
  rw [catalystGeomEps_def]; exact mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (by linarith [Real.sqrt_le_one.2 hq1]) j)) hΔ₀
section CatalystSurrogateNorm
variable {E : Type*} [NormedAddCommGroup E]
/-- Quadratically regularized Catalyst proximal-point surrogate `F θ + κ / 2 * ‖θ - z‖ ^ 2`. -/
def catalystSurrogate (κ : ℝ) (z : E) (F : E → ℝ) (θ : E) : ℝ := F θ + κ / 2 * ‖θ - z‖ ^ 2

/-- Defining formula for `PaperLib.Optimization.catalystSurrogate`. -/
theorem catalystSurrogate_def (κ : ℝ) (z : E) (F : E → ℝ) (θ : E) :
    catalystSurrogate κ z F θ = F θ + κ / 2 * ‖θ - z‖ ^ 2 := by
  rw [catalystSurrogate]

@[simp, grind =] theorem catalystSurrogate_zero_reg (z : E) (F : E → ℝ) (θ : E) :
    catalystSurrogate 0 z F θ = F θ := by simp [catalystSurrogate_def]

@[simp, grind =] theorem catalystSurrogate_self (κ : ℝ) (z : E) (F : E → ℝ) :
    catalystSurrogate κ z F z = F z := by simp [catalystSurrogate_def]

/-- Catalyst property `(ℋ₂)`: `catalystSurrogate κ z F θ ≤ F θ + κ / 2 * ‖θ - z‖ ^ 2`. -/
theorem catalystSurrogate_le (κ : ℝ) (z : E) (F : E → ℝ) (θ : E) :
    catalystSurrogate κ z F θ ≤ F θ + κ / 2 * ‖θ - z‖ ^ 2 := le_rfl

/-- Lower bound `F θ ≤ catalystSurrogate κ z F θ` when `0 ≤ κ`. -/
theorem le_catalystSurrogate {κ : ℝ} (hκ : 0 ≤ κ) (z : E) (F : E → ℝ) (θ : E) :
    F θ ≤ catalystSurrogate κ z F θ := by
  rw [catalystSurrogate_def]; linarith [show 0 ≤ κ / 2 * ‖θ - z‖ ^ 2 by positivity]
end CatalystSurrogateNorm
section CatalystCenterModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Catalyst extrapolated proximal-center sequence associated to an iterate sequence `θ`. -/
def catalystCenter (q : ℝ) (θ : ℕ → E) : ℕ → E
  | 0 => θ 0
  | k + 1 => θ (k + 1) + catalystBeta q • (θ (k + 1) - θ k)

/-- Unfolding formula for `PaperLib.Optimization.catalystCenter` at any step `k : ℕ`. -/
theorem catalystCenter_def (q : ℝ) (θ : ℕ → E) (k : ℕ) : catalystCenter q θ k =
    if k = 0 then θ 0 else θ k + catalystBeta q • (θ k - θ (k - 1)) := by cases k <;> rfl

@[simp, grind =] theorem catalystCenter_zero (q : ℝ) (θ : ℕ → E) :
    catalystCenter q θ 0 = θ 0 := by
  rw [catalystCenter]

@[simp, grind =] theorem catalystCenter_succ (q : ℝ) (θ : ℕ → E) (k : ℕ) :
    catalystCenter q θ (k + 1) = θ (k + 1) + catalystBeta q • (θ (k + 1) - θ k) := by
  rw [catalystCenter]

private def catalystAuxSeq (q : ℝ) (θ : ℕ → E) : ℕ → E
  | 0 => θ 0
  | j + 1 => θ j + (1 / Real.sqrt q) • (θ (j + 1) - θ j)

private lemma catalystCenter_eq_conv_auxSeq {q : ℝ} (hq : 0 < q) (θ : ℕ → E) (j : ℕ) :
    catalystCenter q θ j = (1 / (1 + Real.sqrt q)) • θ j +
      (Real.sqrt q / (1 + Real.sqrt q)) • catalystAuxSeq q θ j := by
  have hα : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hα0 : Real.sqrt q ≠ 0 := hα.ne'; have h1α : 1 + Real.sqrt q ≠ 0 := by linarith
  cases j with
  | zero =>
    rw [catalystCenter_zero]; dsimp only [catalystAuxSeq]; match_scalars; field_simp
  | succ m =>
    rw [catalystCenter_succ, catalystBeta_def]; dsimp only [catalystAuxSeq]
    match_scalars <;> field_simp <;> ring
end CatalystCenterModule
section CatalystWarmStartOne
variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
/-- Warm-start surrogate suboptimality bound at the first Catalyst outer iteration (`j = 1`). -/
theorem catalyst_warmStart_sub_le_one {κ : ℝ} (q : ℝ) {F : E → ℝ} (θ : ℕ → E) {θStar : E}
    (hκ : 0 ≤ κ) (hmin : IsMinOn F univ θStar) (θStar_1 : E) :
    catalystSurrogate κ (catalystCenter q θ 0) F (θ 0) -
      catalystSurrogate κ (catalystCenter q θ 0) F θStar_1 ≤ F (θ 0) - F θStar := by
  rw [catalystCenter_zero, catalystSurrogate_self]
  linarith [show F θStar ≤ F θStar_1 from hmin (mem_univ θStar_1),
    le_catalystSurrogate hκ (θ 0) F θStar_1]
end CatalystWarmStartOne
section CatalystInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Catalyst property `(ℋ₁)`: `(μ + κ)`-strong convexity of `catalystSurrogate κ z F`. -/
theorem strongConvexOn_catalystSurrogate {μ : ℝ} {F : E → ℝ} (hconv : StrongConvexOn univ μ F)
    (κ : ℝ) (z : E) : StrongConvexOn univ (μ + κ) (catalystSurrogate κ z F) := by
  rw [strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ univ (fun θ : E ↦ (-κ • innerSL ℝ z) θ + (κ / 2 * ‖z‖ ^ 2)) :=
    (LinearMap.convexOn (-κ • innerSL ℝ z).toLinearMap convex_univ).add_const _
  refine ((strongConvexOn_iff_convex.1 hconv).add hlin).congr fun θ _ ↦ ?_
  dsimp only [Pi.add_apply, catalystSurrogate]; simp only [neg_smul, neg_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, norm_sub_sq_real, real_inner_comm z θ]; ring

/-- `(L₁ + κ)`-smoothness of `catalystSurrogate κ z F` when `0 ≤ κ` and `F` is `L₁`-smooth. -/
theorem hasLipschitzGrad_catalystSurrogate {L₁ κ : ℝ} {F : E → ℝ} {g : E → E}
    (hκ : 0 ≤ κ) (hsmooth : TauCeti.HasLipschitzGrad L₁ F g) (z : E) :
    TauCeti.HasLipschitzGrad (L₁ + κ) (catalystSurrogate κ z F) (fun θ ↦ g θ + κ • (θ - z)) := by
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨add_nonneg hsmooth.nonneg hκ, fun θ ↦ ?_, fun x y ↦ ?_⟩
  · exact ((hsmooth.hasFDerivAt θ).add (hasFDerivAt_half_mul_norm_sub_sq κ z θ)).congr_fderiv
      (by ext w; simp only [add_apply, innerSL_apply_apply, inner_add_left])
  · rw [show (g x + κ • (x - z)) - (g y + κ • (y - z)) = (g x - g y) + κ • (x - y) by module]
    have hnorm := norm_add_le (g x - g y) (κ • (x - y))
    rw [norm_smul, Real.norm_of_nonneg hκ] at hnorm; linarith [hsmooth.lipschitz x y]

/-- Existence and uniqueness of the global minimizer of `catalystSurrogate κ z F` (`0 < μ ≤ L₁`). -/
theorem existsUnique_isMinOn_catalystSurrogate [CompleteSpace E] {μ L₁ κ : ℝ} {F : E → ℝ}
    {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L₁) (hκ : 0 ≤ κ) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L₁ F g) (z : E) :
    ∃! θStar_z : E, IsMinOn (catalystSurrogate κ z F) univ θStar_z :=
  existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad (add_pos_of_pos_of_nonneg hμ hκ)
    (by linarith) (strongConvexOn_catalystSurrogate hconv κ z)
    (hasLipschitzGrad_catalystSurrogate hκ hsmooth z)

private def catalystLyapunov (μ q : ℝ) (F : E → ℝ) (θ : ℕ → E) (θStar : E) (m : ℕ) : ℝ :=
  F (θ m) - F θStar + (1 - Real.sqrt q) / (1 - Real.sqrt q / 2) * (μ / 2) *
    ‖catalystAuxSeq q θ m - θStar‖ ^ 2

private lemma catalystLyapunov_succ_le {μ κ ε : ℝ} {F : E → ℝ} {θ : ℕ → E} {θStar θStar_next : E}
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hconv : StrongConvexOn univ μ F) (hmin : IsMinOn F univ θStar)
    (hε : 0 ≤ ε) (m : ℕ)
    (hmin_h : IsMinOn (catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ m) F) univ θStar_next)
    (hgap_h : catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ m) F (θ (m + 1)) -
      catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ m) F θStar_next ≤ ε) :
    catalystLyapunov μ (catalystQ μ κ) F θ θStar (m + 1) ≤
      (1 - Real.sqrt (catalystQ μ κ) / 2) * catalystLyapunov μ (catalystQ μ κ) F θ θStar m +
        4 * (ε + ε / Real.sqrt (catalystQ μ κ)) := by
  set q := catalystQ μ κ; set α := Real.sqrt q; set ρ := 1 - α / 2
  have hμκ : 0 < μ + κ := add_pos_of_pos_of_nonneg hμ hκ
  have hq_pos : 0 < q := catalystQ_pos hμ hκ; have hq_le : q ≤ 1 := catalystQ_le_one hμ hκ
  have hα_pos : 0 < α := Real.sqrt_pos.2 hq_pos; have hα_le : α ≤ 1 := Real.sqrt_le_one.2 hq_le
  have hα_sq : α ^ 2 = q := Real.sq_sqrt hq_pos.le; have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hα0 : α ≠ 0 := hα_pos.ne'; have hq0 : q ≠ 0 := hq_pos.ne'; have hμκ0 : μ + κ ≠ 0 := hμκ.ne'
  set z : E := catalystCenter q θ m; set h : E → ℝ := catalystSurrogate κ z F
  set θTilde : E := (1 - α) • θ m + α • θStar; set vStar : E := θ m + (1 / α) • (θStar_next - θ m)
  have hsc_h : StrongConvexOn univ (μ + κ) h := strongConvexOn_catalystSurrogate hconv κ z
  have hnorm_vStar : (μ + κ) / 2 * ‖θTilde - θStar_next‖ ^ 2 = μ / 2 * ‖vStar - θStar‖ ^ 2 := by
    rw [show θTilde - θStar_next = α • (θStar - vStar) by
      dsimp only [θTilde, vStar]; (match_scalars <;> field_simp); ring,
      norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow, norm_sub_rev, hα_sq]
    dsimp only [q]; rw [catalystQ_def]; field_simp
  have hv_err : μ / 2 * ‖catalystAuxSeq q θ (m + 1) - vStar‖ ^ 2 ≤ ε := by
    rw [show catalystAuxSeq q θ (m + 1) - vStar = (1 / α) • (θ (m + 1) - θStar_next) by
      dsimp only [catalystAuxSeq, vStar, α]; module, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.2 hα_pos.le), mul_pow]
    linarith [hsc_h.half_mul_norm_sub_sq_le_of_isMin hmin_h (θ (m + 1)),
      show μ / 2 * ((1 / α) ^ 2 * ‖θ (m + 1) - θStar_next‖ ^ 2) =
        (μ + κ) / 2 * ‖θ (m + 1) - θStar_next‖ ^ 2 by
          rw [one_div_pow, hα_sq]; dsimp only [q]; rw [catalystQ_def]; field_simp]
  have hF_tilde : F θTilde - F θStar ≤
      (1 - α) * (F (θ m) - F θStar) - μ / 2 * α * (1 - α) * ‖θ m - θStar‖ ^ 2 := by
    have hsc_F := hconv.2 (mem_univ (θ m)) (mem_univ θStar) (sub_nonneg.2 hα_le) hα_pos.le
      (sub_add_cancel 1 α)
    simp only [smul_eq_mul] at hsc_F; dsimp only [θTilde]; linarith
  set a : E := θ m - θStar; set b : E := catalystAuxSeq q θ m - θStar
  have h1α_ne : 1 + α ≠ 0 := by linarith
  have hquad_ident : κ / 2 * ‖θTilde - z‖ ^ 2 - μ / 2 * α * (1 - α) * ‖a‖ ^ 2 =
      (1 - α) * (μ / 2) * ‖b‖ ^ 2 - κ * q * α / (2 * (1 + α) ^ 2) * ‖a - b‖ ^ 2 := by
    rw [show θTilde - z = -((α / (1 + α)) • (α • a + b)) by
      change θTilde - catalystCenter q θ m = _; rw [catalystCenter_eq_conv_auxSeq hq_pos θ m]
      dsimp only [θTilde, a, b, α]; match_scalars <;> field_simp <;> ring,
      norm_neg, norm_smul, Real.norm_of_nonneg (div_pos hα_pos (by linarith)).le, mul_pow,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow, real_inner_smul_left,
      norm_sub_sq_real a b, show κ = μ * (1 - α ^ 2) / q by
        rw [hα_sq]; dsimp only [q]; rw [catalystQ_def]; field_simp; ring, ← hα_sq]
    field_simp; ring
  have hcore : F (θ (m + 1)) - F θStar + μ / 2 * ‖vStar - θStar‖ ^ 2 ≤
      (1 - α) * (F (θ m) - F θStar + μ / 2 * ‖catalystAuxSeq q θ m - θStar‖ ^ 2) + ε := by
    have hdrop : 0 ≤ κ * q * α / (2 * (1 + α) ^ 2) * ‖a - b‖ ^ 2 := by positivity
    have hF_le_h : F (θ (m + 1)) ≤ h (θ (m + 1)) := le_catalystSurrogate hκ z F (θ (m + 1))
    have hlow_t := hsc_h.half_mul_norm_sub_sq_le_of_isMin hmin_h θTilde
    have hh_t : h θTilde = F θTilde + κ / 2 * ‖θTilde - z‖ ^ 2 := rfl
    dsimp only [a, b] at hquad_ident hdrop; linarith
  have hFm_nn : 0 ≤ F (θ m) - F θStar := sub_nonneg.2 (hmin (mem_univ (θ m)))
  have hρ0 : ρ ≠ 0 := hρ_pos.ne'; have h2α0 : 2 - α ≠ 0 := by linarith
  have hρ_Lpot : (1 - α) * (F (θ m) - F θStar + μ / 2 * ‖catalystAuxSeq q θ m - θStar‖ ^ 2) ≤
      ρ * catalystLyapunov μ q F θ θStar m := by
    rw [show ρ * catalystLyapunov μ q F θ θStar m =
      ρ * (F (θ m) - F θStar) + (1 - α) * (μ / 2) * ‖catalystAuxSeq q θ m - θStar‖ ^ 2 by
        dsimp only [catalystLyapunov]; change ρ * (F (θ m) - F θStar +
          (1 - α) / ρ * (μ / 2) * ‖catalystAuxSeq q θ m - θStar‖ ^ 2) = _; field_simp]
    dsimp only [ρ]; nlinarith
  rcases hα_le.eq_or_lt with hα1 | hα_lt
  · have hL1 : ∀ i, catalystLyapunov μ q F θ θStar i = F (θ i) - F θStar := fun i ↦ by
      dsimp only [catalystLyapunov]; change _ + (1 - α) / ρ * _ * _ = _
      rw [hα1, sub_self, zero_div, zero_mul, zero_mul, add_zero]
    rw [hL1, hL1]; linarith [mul_nonneg hρ_pos.le hFm_nn, hL1 m ▸ hρ_Lpot,
      show 0 ≤ μ / 2 * ‖vStar - θStar‖ ^ 2 by positivity, div_nonneg hε hα_pos.le]
  · have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt; have h1α0 : 1 - α ≠ 0 := h1α_pos.ne'
    set γ : ℝ := α / (2 * (1 - α)); have hγ_pos : 0 < γ := by positivity
    have hγ0 : γ ≠ 0 := hγ_pos.ne'
    have hyoung_v : ‖catalystAuxSeq q θ (m + 1) - θStar‖ ^ 2 ≤ (1 + γ) * ‖vStar - θStar‖ ^ 2 +
        (1 + 1 / γ) * ‖catalystAuxSeq q θ (m + 1) - vStar‖ ^ 2 := by
      rw [show catalystAuxSeq q θ (m + 1) - θStar =
        (vStar - θStar) + (catalystAuxSeq q θ (m + 1) - vStar) by abel, norm_add_sq_real]
      linarith [real_inner_le_norm (vStar - θStar) (catalystAuxSeq q θ (m + 1) - vStar),
        two_mul_le_young hγ_pos ‖vStar - θStar‖ ‖catalystAuxSeq q θ (m + 1) - vStar‖]
    have hscale_v := mul_le_mul_of_nonneg_left hyoung_v (by positivity : 0 ≤ (1 - α) / ρ * (μ / 2))
    rw [mul_add, show (1 - α) / ρ * (μ / 2) * ((1 + γ) * ‖vStar - θStar‖ ^ 2) =
        μ / 2 * ‖vStar - θStar‖ ^ 2 by dsimp only [γ, ρ]; field_simp; ring,
      show (1 - α) / ρ * (μ / 2) * ((1 + 1 / γ) * ‖catalystAuxSeq q θ (m + 1) - vStar‖ ^ 2) =
        2 * (1 - α) / α * (μ / 2 * ‖catalystAuxSeq q θ (m + 1) - vStar‖ ^ 2) by
        dsimp only [γ, ρ]; field_simp; ring] at hscale_v
    change F (θ (m + 1)) - F θStar +
      (1 - α) / ρ * (μ / 2) * ‖catalystAuxSeq q θ (m + 1) - θStar‖ ^ 2 ≤ _
    linarith [mul_le_mul_of_nonneg_left hv_err (show 0 ≤ 2 * (1 - α) / α by positivity),
      show 4 * (ε + ε / α) - (ε + 2 * (1 - α) / α * ε) = 5 * ε + 2 * (ε / α) by field_simp; ring,
      div_nonneg hε hα_pos.le]

/-- Kulunchakov–Mairal outer suboptimality bound for Catalyst acceleration (`0 < μ`, `0 ≤ κ`). -/
theorem catalyst_sub_opt_le {μ κ : ℝ} {F : E → ℝ} {θ : ℕ → E} {θStar : E} {εSeq : ℕ → ℝ} {k : ℕ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hconv : StrongConvexOn univ μ F) (hmin : IsMinOn F univ θStar)
    (hε_nonneg : ∀ j ∈ Finset.Icc 1 k, 0 ≤ εSeq j) (hstep : ∀ j ∈ Finset.Icc 1 k, ∃ θStar_j : E,
      IsMinOn (catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F) univ θStar_j ∧
      catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F (θ j) -
        catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F θStar_j ≤ εSeq j) :
    F (θ k) - F θStar ≤ (1 - Real.sqrt (catalystQ μ κ) / 2) ^ k *
      (2 * (F (θ 0) - F θStar) + 4 * ∑ j ∈ Finset.Icc 1 k,
        (1 - Real.sqrt (catalystQ μ κ) / 2) ^ (-(j : ℤ)) *
          (εSeq j + εSeq j / Real.sqrt (catalystQ μ κ))) := by
  set q := catalystQ μ κ; set α := Real.sqrt q; set ρ := 1 - α / 2
  have hα_nn := Real.sqrt_nonneg q; have hα_le := Real.sqrt_le_one.2 (catalystQ_le_one hμ hκ)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.2 hα_le
  let S : ℕ → ℝ := fun n ↦
    2 * (F (θ 0) - F θStar) + 4 * ∑ j ∈ Finset.Icc 1 n, ρ ^ (-(j : ℤ)) * (εSeq j + εSeq j / α)
  have hind : ∀ n ≤ k, catalystLyapunov μ q F θ θStar n ≤ ρ ^ n * S n := by
    intro n hnk; induction n with
    | zero =>
      dsimp only [catalystLyapunov, S, catalystAuxSeq]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero, pow_zero, one_mul]
      have hm := mul_le_mul (by rw [div_le_one hρ_pos]; dsimp only [ρ]; linarith : (1 - α) / ρ ≤ 1)
        (hconv.half_mul_norm_sub_sq_le_of_isMin hmin (θ 0)) (by positivity) zero_le_one
      change F (θ 0) - F θStar + (1 - α) / ρ * (μ / 2) * ‖θ 0 - θStar‖ ^ 2 ≤ _
      linarith [show (1 - α) / ρ * (μ / 2 * ‖θ 0 - θStar‖ ^ 2) =
        (1 - α) / ρ * (μ / 2) * ‖θ 0 - θStar‖ ^ 2 by ring]
    | succ m ih =>
      have hmem : m + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨Nat.le_add_left 1 m, hnk⟩
      obtain ⟨θStar_next, hmin_h, hgap_h⟩ := hstep (m + 1) hmem
      simp only [Nat.add_sub_cancel] at hmin_h hgap_h
      have hst := catalystLyapunov_succ_le hμ hκ hconv hmin (hε_nonneg (m + 1) hmem) m
        hmin_h hgap_h
      have hmul_ih := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hnk)) hρ_pos.le
      have hrhs_alg : ρ ^ (m + 1) * S (m + 1) =
          ρ * (ρ ^ m * S m) + 4 * (εSeq (m + 1) + εSeq (m + 1) / α) := by
        rw [show S (m + 1) = S m +
          4 * (ρ ^ (-((m + 1 : ℕ) : ℤ)) * (εSeq (m + 1) + εSeq (m + 1) / α)) by
            dsimp only [S]; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, add_assoc],
          show ρ ^ (m + 1) * (S m +
            4 * (ρ ^ (-((m + 1 : ℕ) : ℤ)) * (εSeq (m + 1) + εSeq (m + 1) / α))) =
            ρ * (ρ ^ m * S m) + 4 * ((ρ ^ (m + 1) * ρ ^ (-((m + 1 : ℕ) : ℤ))) *
              (εSeq (m + 1) + εSeq (m + 1) / α)) by ring,
          zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero (m + 1) hρ_pos.ne'), one_mul]
      change catalystLyapunov μ q F θ θStar (m + 1) ≤ ρ * catalystLyapunov μ q F θ θStar m +
        4 * (εSeq (m + 1) + εSeq (m + 1) / α) at hst
      linarith
  refine (?_ : F (θ k) - F θStar ≤ catalystLyapunov μ q F θ θStar k).trans (hind k le_rfl)
  dsimp only [catalystLyapunov]
  change _ ≤ _ + (1 - α) / ρ * (μ / 2) * ‖catalystAuxSeq q θ k - θStar‖ ^ 2
  linarith [show 0 ≤ (1 - α) / ρ * (μ / 2) * ‖catalystAuxSeq q θ k - θStar‖ ^ 2 by positivity]

/-- Warm-start surrogate suboptimality bound at Catalyst outer iteration `j ≥ 2`. -/
theorem catalyst_warmStart_sub_le_of_two_le {μ κ q : ℝ} {F : E → ℝ} (θ : ℕ → E) {θStar : E} {j : ℕ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hq1 : q ≤ 1) (hconv : StrongConvexOn univ μ F)
    (hmin : IsMinOn F univ θStar) (hj : 2 ≤ j) (θStar_j : E) :
    catalystSurrogate κ (catalystCenter q θ (j - 1)) F (θ (j - 1)) -
      catalystSurrogate κ (catalystCenter q θ (j - 1)) F θStar_j ≤
      (1 + 2 * κ / μ) * (F (θ (j - 1)) - F θStar) + (2 * κ / μ) * (F (θ (j - 2)) - F θStar) := by
  have hβ_nn := catalystBeta_nonneg hq1; have hβ_le := catalystBeta_le_one q; have hμ0 := hμ.ne'
  have hnorm_z : ‖θ (j - 1) - catalystCenter q θ (j - 1)‖ ^ 2 ≤ ‖θ (j - 1) - θ (j - 2)‖ ^ 2 := by
    rw [show θ (j - 1) - catalystCenter q θ (j - 1) =
      -(catalystBeta q • (θ (j - 1) - θ (j - 2))) by
        have hj1 : j - 1 = (j - 2) + 1 := by omega
        conv_lhs => rw [hj1, catalystCenter_succ, ← hj1]
        abel, norm_neg, norm_smul, Real.norm_of_nonneg hβ_nn, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hpar : ‖θ (j - 1) - θ (j - 2)‖ ^ 2 ≤
      2 * ‖θ (j - 1) - θStar‖ ^ 2 + 2 * ‖θ (j - 2) - θStar‖ ^ 2 := by
    have hsum_nn := sq_nonneg ‖(θ (j - 1) - θStar) + (θ (j - 2) - θStar)‖
    rw [norm_add_sq_real] at hsum_nn
    rw [show θ (j - 1) - θ (j - 2) = (θ (j - 1) - θStar) - (θ (j - 2) - θStar) by abel,
      norm_sub_sq_real]; linarith
  have hgrow : ∀ x : E, ‖x - θStar‖ ^ 2 ≤ 2 / μ * (F x - F θStar) := fun x ↦ by
    have hm := mul_le_mul_of_nonneg_left (hconv.half_mul_norm_sub_sq_le_of_isMin hmin x)
      (show 0 ≤ 2 / μ by positivity)
    rwa [show 2 / μ * (μ / 2 * ‖x - θStar‖ ^ 2) = ‖x - θStar‖ ^ 2 by field_simp] at hm
  rw [catalystSurrogate_def κ (catalystCenter q θ (j - 1)) F (θ (j - 1))]
  linarith [mul_le_mul_of_nonneg_left (hnorm_z.trans hpar) (by positivity : 0 ≤ κ / 2),
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hgrow (θ (j - 1))) zero_le_two)
      (mul_le_mul_of_nonneg_left (hgrow (θ (j - 2))) zero_le_two)) (by positivity : 0 ≤ κ / 2),
    (hmin (mem_univ θStar_j)).trans
      (le_catalystSurrogate hκ (catalystCenter q θ (j - 1)) F θStar_j),
    show κ / 2 * (2 * (2 / μ * (F (θ (j - 1)) - F θStar)) +
      2 * (2 / μ * (F (θ (j - 2)) - F θStar))) =
      (2 * κ / μ) * (F (θ (j - 1)) - F θStar) + (2 * κ / μ) * (F (θ (j - 2)) - F θStar) by ring]

/-- Outer linear convergence rate of Catalyst under the geometric inner tolerance schedule. -/
theorem catalyst_sub_opt_le_of_geomEps {μ κ : ℝ} {F : E → ℝ} {θ : ℕ → E} {θStar : E} {k : ℕ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hconv : StrongConvexOn univ μ F) (hmin : IsMinOn F univ θStar)
    (hstep : ∀ j ∈ Finset.Icc 1 k, ∃ θStar_j : E,
      IsMinOn (catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F) univ θStar_j ∧
      catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F (θ j) -
        catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F θStar_j ≤
          catalystGeomEps (catalystQ μ κ) (F (θ 0) - F θStar) j) :
    F (θ k) - F θStar ≤
      (8 / catalystQ μ κ) * (1 - Real.sqrt (catalystQ μ κ) / 3) ^ k * (F (θ 0) - F θStar) := by
  set q := catalystQ μ κ; set α := Real.sqrt q; set ρ₂ := 1 - α / 2; set ρ₃ := 1 - α / 3
  set Δ₀ := F (θ 0) - F θStar; have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.2 (hmin (mem_univ (θ 0)))
  have hq_pos : 0 < q := catalystQ_pos hμ hκ; have hq_le : q ≤ 1 := catalystQ_le_one hμ hκ
  have hα_pos : 0 < α := Real.sqrt_pos.2 hq_pos; have hα_le : α ≤ 1 := Real.sqrt_le_one.2 hq_le
  have hα_sq := Real.sq_sqrt hq_pos.le; have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ₃_pos : 0 < ρ₃ := by dsimp [ρ₃]; linarith
  have hα0 : α ≠ 0 := hα_pos.ne'; have hρ₂0 : ρ₂ ≠ 0 := hρ₂_pos.ne'; have hq0 : q ≠ 0 := hq_pos.ne'
  have hkm := catalyst_sub_opt_le hμ hκ hconv hmin
    (fun j _ ↦ catalystGeomEps_nonneg hq_le hΔ₀ j) hstep
  have hgeom_sum : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, ρ₂ ^ (-(j : ℤ)) * ρ₃ ^ j =
      (6 * ρ₃ / α) * ((ρ₃ / ρ₂) ^ n - 1) := by
    intro n; induction n with
    | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, pow_zero, sub_self, mul_zero]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, zpow_neg, zpow_natCast,
        inv_mul_eq_div, ← div_pow]
      have hstep_alg : 6 * ρ₃ / α * (ρ₃ / ρ₂ - 1) = ρ₃ / ρ₂ := by
        rw [show ρ₃ / ρ₂ - 1 = (ρ₃ - ρ₂) / ρ₂ by field_simp,
          show ρ₃ - ρ₂ = α / 6 by dsimp only [ρ₂, ρ₃]; ring]; field_simp
      linear_combination (ρ₃ / ρ₂) ^ m * hstep_alg.symm
  have hsum_eq : ∑ j ∈ Finset.Icc 1 k,
      ρ₂ ^ (-(j : ℤ)) * (catalystGeomEps q Δ₀ j + catalystGeomEps q Δ₀ j / α) =
      (1 / 9) * (1 + 1 / α) * Δ₀ * ((6 * ρ₃ / α) * ((ρ₃ / ρ₂) ^ k - 1)) := by
    rw [← hgeom_sum k, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [catalystGeomEps_def]
    change ρ₂ ^ (-(j : ℤ)) * (1 / 9 * ρ₃ ^ j * Δ₀ + 1 / 9 * ρ₃ ^ j * Δ₀ / α) = _; field_simp
  change F (θ k) - F θStar ≤ 8 / q * ρ₃ ^ k * Δ₀; change F (θ k) - F θStar ≤
    ρ₂ ^ k * (2 * Δ₀ + 4 * ∑ j ∈ Finset.Icc 1 k,
      ρ₂ ^ (-(j : ℤ)) * (catalystGeomEps q Δ₀ j + catalystGeomEps q Δ₀ j / α)) at hkm
  have hpow_diff : ρ₂ ^ k * ((ρ₃ / ρ₂) ^ k - 1) = ρ₃ ^ k - ρ₂ ^ k := by
    rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero k hρ₂0)]
  rw [hsum_eq, show ρ₂ ^ k * (2 * Δ₀ +
      4 * (1 / 9 * (1 + 1 / α) * Δ₀ * (6 * ρ₃ / α * ((ρ₃ / ρ₂) ^ k - 1)))) =
      (2 * ρ₂ ^ k + 8 / 3 * ((1 + α) * ρ₃ / q) * (ρ₃ ^ k - ρ₂ ^ k)) * Δ₀ by
    rw [show ρ₂ ^ k * (2 * Δ₀ +
      4 * (1 / 9 * (1 + 1 / α) * Δ₀ * (6 * ρ₃ / α * ((ρ₃ / ρ₂) ^ k - 1)))) =
      (2 * ρ₂ ^ k + 4 * (1 / 9) * (1 + 1 / α) * (6 * ρ₃ / α) *
        (ρ₂ ^ k * ((ρ₃ / ρ₂) ^ k - 1))) * Δ₀ by ring, hpow_diff]
    congr 1; rw [← hα_sq]; field_simp; ring] at hkm
  refine hkm.trans (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left (a := q) ?_ hq_pos) hΔ₀)
  have hpow_le : ρ₂ ^ k ≤ ρ₃ ^ k := pow_le_pow_left₀ hρ₂_pos.le (by dsimp [ρ₂, ρ₃]; linarith) k
  have hnum : (1 + α) * ρ₃ ≤ 2 := by dsimp only [ρ₃]; nlinarith
  rw [mul_add, show q * (8 / 3 * ((1 + α) * ρ₃ / q) * (ρ₃ ^ k - ρ₂ ^ k)) =
    8 / 3 * ((1 + α) * ρ₃) * (ρ₃ ^ k - ρ₂ ^ k) by field_simp,
    show q * (8 / q * ρ₃ ^ k) = 8 * ρ₃ ^ k by field_simp]
  nlinarith [pow_nonneg hρ₂_pos.le k, pow_nonneg hρ₃_pos.le k, sub_nonneg.2 hpow_le]

/-- Outer iteration complexity of Catalyst under the geometric tolerance schedule (`0 < ε`). -/
theorem catalyst_sub_opt_le_eps_of_geomEps {μ κ ε : ℝ} {F : E → ℝ} {θ : ℕ → E} {θStar : E} {K : ℕ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hconv : StrongConvexOn univ μ F) (hmin : IsMinOn F univ θStar)
    (hε : 0 < ε) (hK : (3 / Real.sqrt (catalystQ μ κ)) *
      Real.log (8 * (F (θ 0) - F θStar) / (catalystQ μ κ * ε)) ≤ (K : ℝ))
    (hstep : ∀ j ∈ Finset.Icc 1 K, ∃ θStar_j : E,
      IsMinOn (catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F) univ θStar_j ∧
      catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F (θ j) -
        catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F θStar_j ≤
          catalystGeomEps (catalystQ μ κ) (F (θ 0) - F θStar) j) : F (θ K) - F θStar ≤ ε := by
  have hrate := catalyst_sub_opt_le_of_geomEps hμ hκ hconv hmin hstep
  set q := catalystQ μ κ; set α := Real.sqrt q; set Δ₀ := F (θ 0) - F θStar
  have hq_pos : 0 < q := catalystQ_pos hμ hκ; have hα_pos : 0 < α := Real.sqrt_pos.2 hq_pos
  have hα_le : α ≤ 1 := Real.sqrt_le_one.2 (catalystQ_le_one hμ hκ)
  have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.2 (hmin (mem_univ (θ 0))); rcases hΔ₀.eq_or_lt with hΔ0 | hΔ_pos
  · change F (θ K) - F θStar ≤ (8 / q) * (1 - α / 3) ^ K * Δ₀ at hrate
    rw [← hΔ0, mul_zero] at hrate; exact hrate.trans hε.le
  · set X : ℝ := 8 * Δ₀ / (q * ε); have hα0 : α ≠ 0 := hα_pos.ne'
    have hlog_le : Real.log X ≤ α / 3 * K := by
      have hm := mul_le_mul_of_nonneg_left hK (show 0 ≤ α / 3 by positivity)
      rwa [show α / 3 * (3 / α * Real.log X) = Real.log X by field_simp] at hm
    have hpow_exp : (1 - α / 3) ^ K ≤ X⁻¹ :=
      (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(α / 3))]) K).trans <|
        (by rw [← Real.exp_nat_mul]; congr 1; ring :
          Real.exp (-(α / 3)) ^ K = Real.exp (-(α / 3 * K))).trans_le <|
          (Real.exp_le_exp.2 (neg_le_neg hlog_le)).trans_eq
            (by rw [← Real.log_inv, Real.exp_log (inv_pos.2 (by positivity))])
    have hm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ 8 / q by positivity)) hΔ₀
    have hq0 : q ≠ 0 := hq_pos.ne'; have hΔ0 : Δ₀ ≠ 0 := hΔ_pos.ne'; have hε0 : ε ≠ 0 := hε.ne'
    rw [show 8 / q * X⁻¹ * Δ₀ = ε by dsimp only [X]; field_simp] at hm2; exact hrate.trans hm2

/-- Uniform `(540 / q ^ 2)` warm-start gap ratio under the geometric Catalyst schedule. -/
theorem catalyst_warmStart_le_geomEps {μ κ : ℝ} {F : E → ℝ} {θ : ℕ → E} {θStar : E} {K j : ℕ}
    (hμ : 0 < μ) (hκ : 0 ≤ κ) (hconv : StrongConvexOn univ μ F) (hmin : IsMinOn F univ θStar)
    (hstep : ∀ i ∈ Finset.Icc 1 K, ∃ θStar_i : E,
      IsMinOn (catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (i - 1)) F) univ θStar_i ∧
      catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (i - 1)) F (θ i) -
        catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (i - 1)) F θStar_i ≤
          catalystGeomEps (catalystQ μ κ) (F (θ 0) - F θStar) i)
    (hj : j ∈ Finset.Icc 1 K) (θStar_j : E) :
    catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F (θ (j - 1)) -
      catalystSurrogate κ (catalystCenter (catalystQ μ κ) θ (j - 1)) F θStar_j ≤
      (540 / catalystQ μ κ ^ 2) * catalystGeomEps (catalystQ μ κ) (F (θ 0) - F θStar) j := by
  set q := catalystQ μ κ; set α := Real.sqrt q; set ρ₃ := 1 - α / 3; set Δ₀ := F (θ 0) - F θStar
  have hq_pos : 0 < q := catalystQ_pos hμ hκ; have hq_le : q ≤ 1 := catalystQ_le_one hμ hκ
  have hα_le := Real.sqrt_le_one.2 hq_le; obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj
  have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.2 (hmin (mem_univ (θ 0)))
  have hρ₃_ge : 2 / 3 ≤ ρ₃ := by dsimp [ρ₃]; linarith
  have hrate_sub : ∀ m ≤ K, F (θ m) - F θStar ≤ (8 / q) * ρ₃ ^ m * Δ₀ := fun m hmK ↦
    catalyst_sub_opt_le_of_geomEps hμ hκ hconv hmin fun i hi ↦
      hstep i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, (Finset.mem_Icc.1 hi).2.trans hmK⟩)
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [Nat.sub_self]; have hw1 := catalyst_warmStart_sub_le_one q θ hκ hmin θStar_j
    rw [catalystGeomEps_def, pow_one]
    change catalystSurrogate κ (catalystCenter q θ 0) F (θ 0) -
      catalystSurrogate κ (catalystCenter q θ 0) F θStar_j ≤ 540 / q ^ 2 * (1 / 9 * ρ₃ * Δ₀)
    have hm := mul_le_mul ((one_le_div (sq_pos_of_pos hq_pos)).2 (by nlinarith : q ^ 2 ≤ 1))
      hρ₃_ge (by norm_num) (by positivity)
    have hcoeff_ge : 1 ≤ 540 / q ^ 2 * (1 / 9 * ρ₃) := by
      linarith [show 1 / q ^ 2 * ρ₃ * 60 = 540 / q ^ 2 * (1 / 9 * ρ₃) by ring]
    linarith [mul_le_mul_of_nonneg_right hcoeff_ge hΔ₀]
  · have hw := catalyst_warmStart_sub_le_of_two_le θ hμ hκ hq_le hconv hmin hj2 θStar_j
    have hμ0 := hμ.ne'; have hq0 := hq_pos.ne'; have hμκ := (add_pos_of_pos_of_nonneg hμ hκ).ne'
    have hκ_div_μ : κ / μ = (1 - q) / q := by dsimp only [q]; rw [catalystQ_def]; field_simp; ring
    have hc1 : 1 + 2 * κ / μ ≤ 2 / q := by
      rw [show 2 * κ / μ = 2 * (κ / μ) by ring, hκ_div_μ, le_div_iff₀ hq_pos]
      linarith [show (1 + 2 * ((1 - q) / q)) * q = 2 - q by field_simp; ring]
    have hc2 : 2 * κ / μ ≤ 2 / q := by
      rw [show 2 * κ / μ = 2 * (κ / μ) by ring, hκ_div_μ, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
    have hpow1 : ρ₃ ^ (j - 1) ≤ (3 / 2) * ρ₃ ^ j := by
      conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg (by linarith : 0 ≤ ρ₃) (j - 1)]
    have hpow2 : ρ₃ ^ (j - 2) ≤ (9 / 4) * ρ₃ ^ j := by
      conv_rhs => rw [show j = (j - 2) + 2 by omega, pow_add, sq]
      have hm := mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ 9 / 4 * (ρ₃ * ρ₃))
        (pow_nonneg (by linarith : 0 ≤ ρ₃) (j - 2))
      linarith [show ρ₃ ^ (j - 2) * (9 / 4 * (ρ₃ * ρ₃)) =
        9 / 4 * (ρ₃ ^ (j - 2) * (ρ₃ * ρ₃)) by ring]
    have ht1 := (mul_le_mul hc1 (hrate_sub (j - 1) (by omega)) (sub_nonneg.2 (hmin (mem_univ _)))
      (by positivity)).trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hΔ₀) (by positivity)).trans_eq
          (by ring : 2 / q * (8 / q * (3 / 2 * ρ₃ ^ j) * Δ₀) = 24 / q ^ 2 * ρ₃ ^ j * Δ₀)
    have ht2 := (mul_le_mul hc2 (hrate_sub (j - 2) (by omega)) (sub_nonneg.2 (hmin (mem_univ _)))
      (by positivity)).trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hΔ₀) (by positivity)).trans_eq
          (by ring : 2 / q * (8 / q * (9 / 4 * ρ₃ ^ j) * Δ₀) = 36 / q ^ 2 * ρ₃ ^ j * Δ₀)
    rw [catalystGeomEps_def]
    change catalystSurrogate κ (catalystCenter q θ (j - 1)) F (θ (j - 1)) -
      catalystSurrogate κ (catalystCenter q θ (j - 1)) F θStar_j ≤
      540 / q ^ 2 * (1 / 9 * ρ₃ ^ j * Δ₀)
    linarith [show 24 / q ^ 2 * ρ₃ ^ j * Δ₀ + 36 / q ^ 2 * ρ₃ ^ j * Δ₀ =
      540 / q ^ 2 * (1 / 9 * ρ₃ ^ j * Δ₀) by ring]

/-- Sharpness witness: for `0 < κ`, the unsquared-norm variant fails `(μ + κ)`-strong convexity. -/
theorem not_strongConvexOn_half_mul_norm_sq_add_norm_sub [Nontrivial E] (μ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (z₀ : E) : ¬ StrongConvexOn univ (μ + κ) (fun θ : E ↦ μ / 2 * ‖θ‖ ^ 2 + κ / 2 * ‖θ - z₀‖) := by
  intro hsc; have hconv := strongConvexOn_iff_convex.1 hsc
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t : ℝ := 2 / ‖v‖; have ht_pos : 0 < t := div_pos zero_lt_two hvn
  have htv := div_mul_cancel₀ 2 hvn.ne'; set x : E := z₀ + t • v; set y : E := z₀ - t • v
  have hmid := hconv.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = z₀ by dsimp only [x, y]; module] at hmid
  simp only [smul_eq_mul] at hmid
  have hsimp : ∀ u : E, μ / 2 * ‖u‖ ^ 2 + κ / 2 * ‖u - z₀‖ - (μ + κ) / 2 * ‖u‖ ^ 2 =
      κ / 2 * ‖u - z₀‖ - κ / 2 * ‖u‖ ^ 2 := fun _ ↦ by ring
  rw [hsimp z₀, hsimp x, hsimp y, sub_self, norm_zero,
    show ‖x - z₀‖ = 2 by
      dsimp only [x]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, htv],
    show ‖y - z₀‖ = 2 by dsimp only [y]; rw [sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le, htv]] at hmid
  have hpar : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 2 * ‖z₀‖ ^ 2 + 8 := by
    dsimp only [x, y]; rw [norm_add_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow, ← mul_pow t ‖v‖ 2, htv]; ring
  linarith [congrArg (κ / 4 * ·) hpar]
end CatalystInnerProduct
end PaperLib.Optimization
end
