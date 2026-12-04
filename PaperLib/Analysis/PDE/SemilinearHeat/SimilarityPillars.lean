/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.GaussianIBP
public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ShiftedGaussianNorm
public import PaperLib.Analysis.PDE.SemilinearHeat.OuterProfilePositivity
public import PaperLib.Analysis.PDE.SemilinearHeat.SimilarityCarriers
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import PaperLib.Analysis.PDE.SemilinearHeat.ShiftedGaussianEstimates

/-!
# Similarity Blow-Up Pillars for Subcritical Perturbed Semilinear Heat Equations

Canonical literature pillars and unconditional companion theorems governing Type-I blow-up rates,
self-similar profile convergence, Ornstein–Uhlenbeck center-manifold asymptotics, shifted Gaussian
parabolic smoothing, and higher-order flat blow-up profiles for subcritical perturbed semilinear
heat equations
$$\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$$
on $\mathbb{R}^n \times (0, T)$:

* **Spectral blow-up modes** (proved under standard Lean axioms): the rank-$l$ neutral quadratic
  Ornstein–Uhlenbeck mode `quadraticNeutralMode` ($-\frac{1}{8 c_0 s} (\sum_{j < l} (R y)_j^2 -
  2 l)$, spanning the kernel of $\mathcal{L} = \Delta - \frac{1}{2} y \cdot \nabla + 1$) and the
  degree-$m$ decaying Hermite mode `higherHermiteMode` ($-e^{(1 - m / 2) s} \sum_{|\alpha| = m}
  c_\alpha \widetilde{H}_\alpha(y)$, solving $\partial_s H = \mathcal{L} H$).
* **Homogeneous polynomial positivity and evenness** (proved under standard Lean axioms):
  `even_of_nonneg_homogeneous_mvPoly` shows that any nontrivial homogeneous polynomial
  $\sum_{|\alpha| = m} c_\alpha \xi^\alpha$ that is everywhere nonnegative on $\mathbb{R}^n$ has
  even total degree $m$.
* **Shifted-Gaussian parabolic delayed integral and smoothing estimates** (proved under standard
  Lean axioms): `velazquez_shiftedGaussian_parabolic_estimates` proves Velázquez (1992) and Nguyen
  (2015)'s delayed quadratic Volterra inequality and parabolic $L^\infty \leftarrow L^{2, r}_\rho$
  smoothing bound in shifted Gaussian norms $L^{2, r(s)}_\rho$ for decaying potentials
  $\alpha(y, s) \le C_1 / s^{a'}$.
* **Unconditional base case and hypothesis-sharpness theorems** (proved under standard Lean
  axioms): `homogeneousKappaBlowUp_satisfies_rate_and_limit`,
  `homogeneousKappaBlowUp_satisfies_variableT_bounds`, `not_blowUp_limit_zero_solution`, and
  `oddHermiteAnsatz_unbounded_and_not_nonneg`, together with internal `private` multidimensional
  Sobolev-subcritical ($n = 3$, $p = 3$), degree-$4$ Hermite, nonzero $C^1$ perturbation
  ($g(z) = z / (1 + z^2)$), and decaying-potential parabolic witnesses.
* **Four atomic peer-reviewed published external pillars (`megatheorem`) and corollaries
  (`@[megatheorem_corollary]`)**:
  1. `gigaMatsuiSasayama_similarity_blowUp_rate` — Giga–Matsui–Sasayama (2004), Giga–Kohn (1987),
     and Nguyen (2015) uniform Type-I similarity bound from variable-terminal-time uniform Gaussian
     dissipation and $L^{p + 1}_\rho$–$H^1_\rho$ bounds across $T' \in [T_0, T]$;
  2. `gigaKohn_similarity_blowUp_limit` (with
     `gigaKohn_similarity_blowUp_limit_shiftedGaussianNorm`) — Giga–Kohn (1987, 1989) and Nguyen
     (2015) rigidity and blow-up nondegeneracy $w_{b_0}(\cdot, s) \to \pm\kappa(p)$ in $L^2_\rho$
     and locally uniformly;
  3. `filippasKohnMerleZaag_ou_quadratic_trichotomy` — Filippas–Kohn (1992), Filippas–Liu (1993),
     Velázquez (1993), Merle–Zaag (1997), and Nguyen (2015) non-autonomous center-manifold
     trichotomy and interior parabolic smoothness for
     $\partial_s V = \mathcal{L} V + \bar{F}(s, V)$;
  4. `velazquez_higherOrder_profile_extension` (with
     `velazquez_higherOrder_profile_even_and_extension`) — Velázquez (1992, 1993) and Nguyen (2015)
     nonnegativity of the leading degree-$m$ form and outer $|y| \sim e^{(1/2 - 1/m) s}$ profile
     convergence for Sobolev-subcritical signed perturbed solutions with integrable linearized
     potential $\omega(s) = O(s^{-(1 + \delta)})$.

## Main definitions

* `PaperLib.SemilinearHeat.quadraticNeutralMode`, `PaperLib.SemilinearHeat.higherHermiteMode`,
  `PaperLib.SemilinearHeat.shiftedGaussianParabolicRadius`.

## Main results

* `PaperLib.SemilinearHeat.contDiff_quadraticNeutralMode`,
  `PaperLib.SemilinearHeat.ornsteinUhlenbeckShiftOp_quadraticNeutralMode`,
  `PaperLib.SemilinearHeat.contDiff_higherHermiteMode`,
  `PaperLib.SemilinearHeat.ornsteinUhlenbeckShiftOp_higherHermiteMode`,
  `PaperLib.SemilinearHeat.deriv_higherHermiteMode_eq_ornsteinUhlenbeckShiftOp`.
* `PaperLib.SemilinearHeat.even_of_nonneg_homogeneous_mvPoly`,
  `PaperLib.SemilinearHeat.homogeneousKappaBlowUp_satisfies_rate_and_limit`,
  `PaperLib.SemilinearHeat.homogeneousKappaBlowUp_satisfies_variableT_bounds`,
  `PaperLib.SemilinearHeat.not_blowUp_limit_zero_solution`,
  `PaperLib.SemilinearHeat.oddHermiteAnsatz_unbounded_and_not_nonneg`.
* `PaperLib.SemilinearHeat.gigaMatsuiSasayama_similarity_blowUp_rate`,
  `PaperLib.SemilinearHeat.gigaKohn_similarity_blowUp_limit`,
  `PaperLib.SemilinearHeat.gigaKohn_similarity_blowUp_limit_shiftedGaussianNorm`,
  `PaperLib.SemilinearHeat.filippasKohnMerleZaag_ou_quadratic_trichotomy`,
  `PaperLib.SemilinearHeat.velazquez_shiftedGaussian_parabolic_estimates`,
  `PaperLib.SemilinearHeat.velazquez_higherOrder_profile_extension`,
  `PaperLib.SemilinearHeat.velazquez_higherOrder_profile_even_and_extension`.

## References

* Y. Giga and R. V. Kohn, *Characterizing blowup using similarity variables*, Indiana Univ. Math.
  J. 36 (1987), no. 1, 1–40.
* Y. Giga and R. V. Kohn, *Nondegeneracy of blowup for semilinear heat equations*, Comm. Pure
  Appl. Math. 42 (1989), no. 6, 845–884.
* S. Filippas and R. V. Kohn, *Refined asymptotics for the blowup of $u_t - \Delta u = u^p$*,
  Comm. Pure Appl. Math. 45 (1992), no. 7, 821–869.
* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*, Comm.
  Partial Differential Equations 17 (1992), no. 9–10, 1567–1596.
* S. Filippas and W. X. Liu, *On the blowup of multidimensional semilinear heat equations*, Ann.
  Inst. H. Poincaré Anal. Non Linéaire 10 (1993), no. 3, 313–344.
* J. J. L. Velázquez, *Classification of singularities for blowing up solutions in higher
  dimensions*, Trans. Amer. Math. Soc. 338 (1993), no. 1, 441–464.
* F. Merle and H. Zaag, *Stability of the blow-up profile for equations of the type
  $u_t = \Delta u + |u|^{p - 1} u$*, Duke Math. J. 86 (1997), no. 1, 143–195.
* Y. Giga, S. Matsui, and S. Sasayama, *Blow up rate for semilinear heat equations with
  subcritical nonlinearity*, Indiana Univ. Math. J. 53 (2004), no. 2, 483–514.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626
  (doi:10.3934/dcds.2015.35.3585, arXiv:1401.3519).
-/

public section

open _root_.SemilinearHeat Laplacian MeasureTheory
open PaperLib.MeasureTheory (shiftedGaussianNorm shiftedGaussianNorm_const)
open scoped ContDiff Gradient Topology

namespace PaperLib.SemilinearHeat

/-! ### Part 1: Neutral Quadratic Mode and Higher-Order Hermite Mode -/

/-- Neutral quadratic Ornstein–Uhlenbeck blow-up mode of rank $l$ along an orthogonal frame $R$:
$$Q_{l, R, c_0}(y, s) = -\frac{1}{8 c_0 s} \Bigl(\sum_{j < l} (R y)_j^2 - 2 l\Bigr).$$ -/
noncomputable def quadraticNeutralMode {n : ℕ} (l : ℕ)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (c₀ s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / (8 * c₀ * s)) * ((∑ j : Fin n with j.1 < l, (R y j) ^ 2) - 2 * (l : ℝ))

/-- Unapplied defining equation for `quadraticNeutralMode`. -/
theorem quadraticNeutralMode_def {n : ℕ} (l : ℕ)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (c₀ s : ℝ) :
    quadraticNeutralMode l R c₀ s = fun y ↦
      -(1 / (8 * c₀ * s)) * ((∑ j : Fin n with j.1 < l, (R y j) ^ 2) - 2 * (l : ℝ)) := by rfl

@[simp]
theorem quadraticNeutralMode_apply {n : ℕ} (l : ℕ)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (c₀ s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    quadraticNeutralMode l R c₀ s y =
      -(1 / (8 * c₀ * s)) * ((∑ j : Fin n with j.1 < l, (R y j) ^ 2) - 2 * (l : ℝ)) := by rfl

/-- Spatial smoothness of `quadraticNeutralMode` of arbitrary order $k$. -/
theorem contDiff_quadraticNeutralMode {n : ℕ} (l : ℕ)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (c₀ s : ℝ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (quadraticNeutralMode l R c₀ s) := by
  rw [quadraticNeutralMode_def]
  refine contDiff_const.mul ((ContDiff.sum fun j _ ↦ ?_).sub contDiff_const)
  exact (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
    R.toContinuousLinearEquiv.contDiff).pow 2)

private lemma card_filter_fin_lt_eq {n l : ℕ} (hl : l ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 < l)).card = l := by
  conv_rhs => rw [← Fintype.card_fin l]
  refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter _) ↦
      (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin l))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ ↦ ⟨⟨k.1, k.2.trans_le hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
      Fin.ext rfl⟩)

private lemma mvRescaledHermite_update_two {n : ℕ} (j : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    mvRescaledHermite (Function.update 0 j 2) z = (z j) ^ 2 - 2 := by
  rw [mvRescaledHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : rescaledHermite (Function.update (0 : Fin n → ℕ) j 2 j) (z j) = (z j) ^ 2 - 2 := by
    rw [Function.update_self, rescaledHermite_two]
  have hrest : (∏ i ∈ Finset.univ.erase j,
      rescaledHermite (Function.update (0 : Fin n → ℕ) j 2 i) (z i)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Pi.zero_apply, rescaledHermite_zero]
  rw [hj, hrest, mul_one]

private lemma ornsteinUhlenbeckShiftOp_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ S, ContDiff ℝ 2 (f i)) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp (fun z ↦ ∑ i ∈ S, f i z) y =
      ∑ i ∈ S, ornsteinUhlenbeckShiftOp (f i) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [ornsteinUhlenbeckShiftOp_apply]
  | @insert a s ha ih =>
      have hsum_c2 : ContDiff ℝ 2 (fun z ↦ ∑ i ∈ s, f i z) :=
        ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_c2 : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
      have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + (fun z ↦ ∑ i ∈ s, f i z) := by
        funext z; simp [Finset.sum_insert ha]
      rw [heq, ornsteinUhlenbeckShiftOp_add ha_c2.contDiffAt hsum_c2.contDiffAt,
        Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- For $l \le n$, `quadraticNeutralMode l R c₀ s` lies in the kernel of the shifted
Ornstein–Uhlenbeck operator $\mathcal{L} = \Delta - \frac{1}{2} y \cdot \nabla + 1$. -/
theorem ornsteinUhlenbeckShiftOp_quadraticNeutralMode {n l : ℕ} (hl : l ≤ n)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (c₀ s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp (quadraticNeutralMode l R c₀ s) y = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < l)
  let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j z ↦ mvRescaledHermite (Function.update 0 j 2) (R z)
  have hrew : quadraticNeutralMode l R c₀ s =
      fun z ↦ -(1 / (8 * c₀ * s)) * ∑ j ∈ S, g j z := by
    funext z
    rw [quadraticNeutralMode_apply]
    congr 1
    have hsum_g : (∑ j ∈ S, g j z) = (∑ j ∈ S, (R z j) ^ 2) - 2 * (l : ℝ) := by
      dsimp only [g]
      simp_rw [mvRescaledHermite_update_two]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_fin_lt_eq hl]
      ring
    rw [hsum_g]
  rw [hrew, ornsteinUhlenbeckShiftOp_const_mul,
    ornsteinUhlenbeckShiftOp_finset_sum S (f := g) (fun j _ ↦
      (contDiff_mvRescaledHermite (Function.update 0 j 2)).comp
        R.toContinuousLinearEquiv.contDiff)]
  have hterm : ∀ j ∈ S, ornsteinUhlenbeckShiftOp (g j) y = 0 := by
    intro j _
    change ornsteinUhlenbeckShiftOp (mvRescaledHermite (Function.update 0 j 2) ∘ R) y = 0
    rw [ornsteinUhlenbeckShiftOp_comp_linearIsometryEquiv,
      ornsteinUhlenbeckShiftOp_mvRescaledHermite]
    have hsum2 : (∑ i : Fin n, (Function.update (0 : Fin n → ℕ) j 2 i : ℝ)) = 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum2]; ring
  rw [Finset.sum_eq_zero hterm, mul_zero]

/-- Higher-order exponentially decaying Ornstein–Uhlenbeck Hermite mode of degree $m$:
$$H_{m, c}(y, s) = -e^{(1 - m / 2) s} \sum_{|\alpha| = m} c_\alpha \widetilde{H}_\alpha(y).$$ -/
noncomputable def higherHermiteMode {n : ℕ} (m : ℕ)
    (c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.exp ((1 - (m : ℝ) / 2) * s) *
    ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * mvRescaledHermite α.1 y

/-- Unapplied defining equation for `higherHermiteMode`. -/
theorem higherHermiteMode_def {n : ℕ} (m : ℕ)
    (c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ) (s : ℝ) :
    higherHermiteMode m c s = fun y ↦
      -Real.exp ((1 - (m : ℝ) / 2) * s) *
        ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * mvRescaledHermite α.1 y := by rfl

@[simp]
theorem higherHermiteMode_apply {n : ℕ} (m : ℕ)
    (c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    higherHermiteMode m c s y =
      -Real.exp ((1 - (m : ℝ) / 2) * s) *
        ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * mvRescaledHermite α.1 y := by rfl

/-- Spatial smoothness of `higherHermiteMode` of arbitrary order $k$. -/
theorem contDiff_higherHermiteMode {n : ℕ} (m : ℕ)
    (c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ) (s : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (higherHermiteMode m c s) := by
  rw [higherHermiteMode_def]
  exact contDiff_const.mul
    (ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_mvRescaledHermite α.1))

/-- Eigenfunction identity $\mathcal{L}(H_{m, c}(\cdot, s))(y) = (1 - m / 2) H_{m, c}(y, s)$ for
`higherHermiteMode`. -/
theorem ornsteinUhlenbeckShiftOp_higherHermiteMode {n : ℕ} (m : ℕ)
    (c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckShiftOp (higherHermiteMode m c s) y =
      (1 - (m : ℝ) / 2) * higherHermiteMode m c s y := by
  rw [higherHermiteMode_def, ornsteinUhlenbeckShiftOp_const_mul,
    ornsteinUhlenbeckShiftOp_finset_sum Finset.univ
      (fun α _ ↦ contDiff_const.mul (contDiff_mvRescaledHermite α.1))]
  have hterm : ∀ α : {α : Fin n → ℕ // ∑ i, α i = m},
      ornsteinUhlenbeckShiftOp (fun z ↦ c α * mvRescaledHermite α.1 z) y =
        (1 - (m : ℝ) / 2) * (c α * mvRescaledHermite α.1 y) := by
    intro α
    have hα_sum : (∑ i : Fin n, (α.1 i : ℝ)) = (m : ℝ) := by exact_mod_cast α.2
    rw [ornsteinUhlenbeckShiftOp_const_mul, ornsteinUhlenbeckShiftOp_mvRescaledHermite, hα_sum]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

/-- `higherHermiteMode m c` solves the linear shifted Ornstein–Uhlenbeck heat equation
$\partial_s H_{m, c}(y, s) = \mathcal{L}(H_{m, c}(\cdot, s))(y)$ on $\mathbb{R}^n \times
\mathbb{R}$. -/
theorem deriv_higherHermiteMode_eq_ornsteinUhlenbeckShiftOp {n : ℕ} (m : ℕ)
    (c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ ↦ higherHermiteMode m c τ y) s =
      ornsteinUhlenbeckShiftOp (higherHermiteMode m c s) y := by
  let S : ℝ := ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * mvRescaledHermite α.1 y
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp ((1 - (m : ℝ) / 2) * τ))
      (Real.exp ((1 - (m : ℝ) / 2) * s) * (1 - (m : ℝ) / 2)) s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (1 - (m : ℝ) / 2) * τ) (1 - (m : ℝ) / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (1 - (m : ℝ) / 2)
    exact (Real.hasDerivAt_exp ((1 - (m : ℝ) / 2) * s)).comp s hlin
  have hd : HasDerivAt (fun τ ↦ higherHermiteMode m c τ y)
      ((1 - (m : ℝ) / 2) * higherHermiteMode m c s y) s := by
    refine ((hexp.neg.mul_const S).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · rw [higherHermiteMode_apply]; rfl
    · rw [higherHermiteMode_apply]; dsimp only [S]; ring
  rw [hd.deriv, ornsteinUhlenbeckShiftOp_higherHermiteMode]

/-! ### Part 2: Evenness of Nonnegative Homogeneous Polynomials and Unconditional Witnesses -/

/-- Any nontrivial homogeneous multivariate polynomial $\sum_{|\alpha| = m} c_\alpha \xi^\alpha$ on
$\mathbb{R}^n$ that is nonnegative everywhere has even total degree $m$. -/
theorem even_of_nonneg_homogeneous_mvPoly {n m : ℕ}
    {c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ} (hc : ∃ α, c α ≠ 0)
    (hnonneg : ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)) :
    Even m := by
  by_contra hnot_even
  have hodd : Odd m := Nat.not_even_iff_odd.mp hnot_even
  have hzero_eval : ∀ x : Fin n → ℝ,
      (∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, x i ^ (α.1 i)) = 0 := by
    intro x
    let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hpos := hnonneg ξ
    have hneg := hnonneg (-ξ)
    have hneg_eq : (∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, (-ξ) i ^ (α.1 i)) =
        -(∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hprod : (∏ i : Fin n, (-ξ) i ^ (α.1 i)) = -(∏ i : Fin n, ξ i ^ (α.1 i)) := by
        have hstep : ∀ i : Fin n, (-ξ) i ^ (α.1 i) = (-1 : ℝ) ^ (α.1 i) * ξ i ^ (α.1 i) :=
          fun i ↦ by rw [PiLp.neg_apply, neg_eq_neg_one_mul, mul_pow]
        simp_rw [hstep, Finset.prod_mul_distrib]
        rw [Finset.prod_pow_eq_pow_sum, α.2, hodd.neg_one_pow]
        ring
      rw [hprod]; ring
    rw [hneg_eq] at hneg
    have h0 : (∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)) = 0 := by
      linarith
    simpa [ξ] using h0
  classical
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ α : {α : Fin n → ℕ // ∑ i, α i = m},
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (c α)
  have hP_eval : ∀ x : Fin n → ℝ, MvPolynomial.eval x P = MvPolynomial.eval x 0 := by
    intro x
    rw [map_zero, ← hzero_eval x]
    simp only [P, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero (x i))]
    rfl
  have hP0 : P = 0 := MvPolynomial.funext hP_eval
  rcases hc with ⟨α₀, hα₀⟩
  have hcoeff := congrArg (MvPolynomial.lcoeff ℝ (Finsupp.equivFunOnFinite.symm α₀.1)) hP0
  rw [map_zero] at hcoeff
  simp only [P, map_sum, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single α₀] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    exact hα₀ hcoeff
  · intro α _ hne
    exact ite_eq_right_iff.mpr fun heq ↦
      absurd (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq)) hne
  · intro hmem
    exact absurd (Finset.mem_univ α₀) hmem

/-- **Unconditional ODE blow-up base case (`g = 0`).** For $p > 1$ and $T > 0$, the spatially
homogeneous blow-up solution `homogeneousKappaBlowUp p T` satisfies
`IsClassicalPerturbedHeatSolution p 0 T`, undergoes finite-time blow-up with every
$b \in \mathbb{R}^n$ as a blow-up point, has exact similarity amplitude
$|w_b(y, s)| = \kappa(p)$, zero Gaussian time dissipation, and converges to $+\kappa(p)$ in
$L^2_\rho(\mathbb{R}^n)$ and uniformly on every compact subset $K \subseteq \mathbb{R}^n$. -/
theorem homogeneousKappaBlowUp_satisfies_rate_and_limit {n : ℕ} {p T : ℝ}
    (hp : 1 < p) (hT : 0 < T) :
    IsClassicalPerturbedHeatSolution (n := n) p 0 T (homogeneousKappaBlowUp p T) ∧
      IsFiniteTimeBlowUp (n := n) T (homogeneousKappaBlowUp p T) ∧
      (∀ b : EuclideanSpace ℝ (Fin n), IsBlowUpPoint T (homogeneousKappaBlowUp p T) b) ∧
      (∀ b y : EuclideanSpace ℝ (Fin n), ∀ s : ℝ,
        |similarityProfile p T (homogeneousKappaBlowUp p T) b y s| ≤ blowUpKappa p) ∧
      (∀ b : EuclideanSpace ℝ (Fin n), ∀ s₀ s₂ : ℝ,
        ∫ s in s₀..s₂, ∫ y,
          (deriv (similarityProfile p T (homogeneousKappaBlowUp p T) b y) s) ^ 2 *
            TauCeti.heatKernel 1 y = 0) ∧
      (∀ b : EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (fun s ↦ ∫ y,
          (similarityProfile p T (homogeneousKappaBlowUp p T) b y s - blowUpKappa p) ^ 2 *
            TauCeti.heatKernel 1 y) Filter.atTop (𝓝 0) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
          TendstoUniformlyOn (fun s y ↦
            similarityProfile p T (homogeneousKappaBlowUp p T) b y s)
            (fun _ ↦ blowUpKappa p) Filter.atTop K) := by
  refine ⟨isClassicalPerturbedHeatSolution_homogeneousKappaBlowUp hp hT,
    isFiniteTimeBlowUp_homogeneousKappaBlowUp hp hT,
    isBlowUpPoint_homogeneousKappaBlowUp hp hT, ?_, ?_, ?_⟩
  · intro b y s
    rw [similarityProfile_homogeneousKappaBlowUp, abs_of_pos (blowUpKappa_pos hp)]
  · intro b s₀ s₂
    have hconst : ∀ y : EuclideanSpace ℝ (Fin n),
        similarityProfile p T (homogeneousKappaBlowUp p T) b y = fun _ ↦ blowUpKappa p :=
      fun y ↦ funext (similarityProfile_homogeneousKappaBlowUp p T b y)
    simp_rw [hconst, deriv_const]
    simp
  · intro b
    refine ⟨?_, ?_⟩
    · simp_rw [similarityProfile_homogeneousKappaBlowUp, sub_self]
      simp
    · intro K _
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine Filter.Eventually.of_forall fun s y _ ↦ ?_
      rw [Real.dist_eq, similarityProfile_homogeneousKappaBlowUp, sub_self, abs_zero]
      exact hε

/-- **Unconditional non-degenerate variable-$T'$ witness for
`gigaMatsuiSasayama_similarity_blowUp_rate`.** For every dimension $n \ge 1$, every
Sobolev-subcritical exponent $p$, every blow-up time $T > 0$, and every $s_0 > -\log(T / 2)$,
the blowing-up spatially homogeneous solution $u_\kappa(x, t) = \kappa(p) (T - t)^{-1 / (p - 1)}$
(with $g = 0$) jointly satisfies all hypotheses of `gigaMatsuiSasayama_similarity_blowUp_rate` on
the non-degenerate terminal-time interval $T' \in [T / 2, T]$, including uniform Gaussian time
dissipation and $L^{p + 1}_\rho$–$H^1_\rho$ bounds across all $T' \in [T / 2, T]$ and all
spatial centers $b \in \mathbb{R}^n$. -/
theorem homogeneousKappaBlowUp_satisfies_variableT_bounds {n : ℕ} (hn : 1 ≤ n)
    {p T s₀ : ℝ} (hp : IsSobolevSubcritical n p) (hT : 0 < T)
    (hs₀ : -Real.log (T / 2) < s₀) :
    ∃ B ≥ (0 : ℝ),
      1 ≤ n ∧
      IsSubpowerPerturbation p 0 ∧
      IsClassicalPerturbedHeatSolution (n := n) p 0 T (homogeneousKappaBlowUp p T) ∧
      IsFiniteTimeBlowUp (n := n) T (homogeneousKappaBlowUp p T) ∧
      0 < T / 2 ∧ T / 2 < T ∧ -Real.log (T / 2) < s₀ ∧
      (∀ T' ∈ Set.Icc (T / 2) T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s₂ ≥ s₀,
        ∫ s in s₀..s₂, ∫ y,
          (deriv (similarityProfile p T' (homogeneousKappaBlowUp p T) b y) s) ^ 2 *
            TauCeti.heatKernel 1 y ≤ B) ∧
      (∀ T' ∈ Set.Icc (T / 2) T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀,
        ∫ y, |similarityProfile p T' (homogeneousKappaBlowUp p T) b y s| ^ (p + 1) *
            TauCeti.heatKernel 1 y ≤
          B + B * ∫ y,
            (deriv (similarityProfile p T' (homogeneousKappaBlowUp p T) b y) s) ^ 2 *
              TauCeti.heatKernel 1 y) ∧
      (∀ T' ∈ Set.Icc (T / 2) T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀,
        (∫ y, ‖∇ (fun z ↦ similarityProfile p T' (homogeneousKappaBlowUp p T) b z s) y‖ ^ 2 *
            TauCeti.heatKernel 1 y) +
          (∫ y, (similarityProfile p T' (homogeneousKappaBlowUp p T) b y s) ^ 2 *
            TauCeti.heatKernel 1 y) ≤
          B + B * ∫ y,
            |similarityProfile p T' (homogeneousKappaBlowUp p T) b y s| ^ (p + 1) *
              TauCeti.heatKernel 1 y) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.one_lt
  have hκ_pos : 0 < blowUpKappa p := blowUpKappa_pos hp.one_lt
  let φ (c s : ℝ) : ℝ := blowUpKappa p * (1 + c * Real.exp s) ^ (-(1 / (p - 1)))
  let φ' (c s : ℝ) : ℝ := -(1 / (p - 1)) * φ c s * (c * Real.exp s / (1 + c * Real.exp s))
  have h1_ge {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : 1 ≤ 1 + c * Real.exp s := by
    linarith [mul_nonneg hc (Real.exp_pos s).le]
  have h1_pos {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : 0 < 1 + c * Real.exp s :=
    lt_of_lt_of_le zero_lt_one (h1_ge hc s)
  have hφ_pos {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : 0 < φ c s :=
    mul_pos hκ_pos (Real.rpow_pos_of_pos (h1_pos hc s) _)
  have hφ_le {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : φ c s ≤ blowUpKappa p := by
    have hr : (1 + c * Real.exp s) ^ (-(1 / (p - 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (h1_ge hc s) (neg_nonpos.mpr (by positivity))
    simpa [φ] using mul_le_mul_of_nonneg_left hr hκ_pos.le
  have hprof {T' : ℝ} (hT' : T' ∈ Set.Icc (T / 2) T) (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
      similarityProfile p T' (homogeneousKappaBlowUp p T) b y s = φ (T - T') s := by
    have hc : 0 ≤ T - T' := sub_nonneg.mpr hT'.2
    have ht_lt : T' - Real.exp (-s) < T := by linarith [hT'.2, Real.exp_pos (-s)]
    have hfac : T - (T' - Real.exp (-s)) = Real.exp (-s) * (1 + (T - T') * Real.exp s) := by
      rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    have hexp_cancel : Real.exp (-s / (p - 1)) * Real.exp (-s * -(1 / (p - 1))) = 1 := by
      rw [← Real.exp_add, show -s / (p - 1) + -s * -(1 / (p - 1)) = 0 by ring, Real.exp_zero]
    rw [similarityProfile_apply, homogeneousKappaBlowUp_of_lt p ht_lt, hfac,
      Real.mul_rpow (Real.exp_pos (-s)).le (h1_pos hc s).le, ← Real.exp_mul,
      mul_left_comm (Real.exp (-s / (p - 1))) (blowUpKappa p),
      ← mul_assoc (Real.exp (-s / (p - 1))), hexp_cancel, one_mul]
  let B : ℝ := max (blowUpKappa p ^ 2 / (p - 1))
    (max (blowUpKappa p ^ (p + 1)) (blowUpKappa p ^ 2)) + 1
  have hB_nn : 0 ≤ B :=
    ((div_nonneg (sq_nonneg _) hp1.le).trans (le_max_left _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hnn_int {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ y, 0 ≤ f y) :
      0 ≤ B * ∫ y, f y * TauCeti.heatKernel 1 y :=
    mul_nonneg hB_nn
      (integral_nonneg fun y ↦ mul_nonneg (hf y) (TauCeti.heatKernel_pos one_pos y).le)
  refine ⟨B, hB_nn, hn, isSubpowerPerturbation_zero p,
    isClassicalPerturbedHeatSolution_homogeneousKappaBlowUp hp.one_lt hT,
    isFiniteTimeBlowUp_homogeneousKappaBlowUp hp.one_lt hT,
    by linarith only [hT], by linarith only [hT], hs₀, ?_, ?_, ?_⟩
  · intro T' hT' b s₂ hs₂
    let c : ℝ := T - T'
    have hc : 0 ≤ c := sub_nonneg.mpr hT'.2
    have hdφ (s : ℝ) : HasDerivAt (φ c) (φ' c s) s := by
      have hbase : HasDerivAt (fun τ ↦ 1 + c * Real.exp τ) (c * Real.exp s) s := by
        simpa using ((Real.hasDerivAt_exp s).const_mul c).const_add 1
      refine ((hbase.rpow_const (p := -(1 / (p - 1))) (Or.inl (h1_pos hc s).ne')).const_mul
        (blowUpKappa p)).congr_deriv ?_
      rw [Real.rpow_sub (h1_pos hc s), Real.rpow_one]; dsimp only [φ, φ']; ring
    have hprof_eq (y) : similarityProfile p T' (homogeneousKappaBlowUp p T) b y = φ c :=
      funext (hprof hT' b y)
    have hinner (s : ℝ) :
        (∫ y, (deriv (similarityProfile p T' (homogeneousKappaBlowUp p T) b y) s) ^ 2 *
          TauCeti.heatKernel 1 y) = (φ' c s) ^ 2 := by
      simp_rw [hprof_eq, (hdφ s).deriv]
      rw [integral_const_mul, TauCeti.integral_heatKernel one_pos, mul_one]
    simp_rw [hinner]
    have h1c : Continuous (fun s : ℝ ↦ 1 + c * Real.exp s) := by fun_prop
    have hcont_φ' : Continuous (φ' c) :=
      (continuous_const.mul (continuous_const.mul
        (h1c.rpow_const fun s ↦ Or.inl (h1_pos hc s).ne'))).mul
        ((continuous_const.mul Real.continuous_exp).div h1c fun s ↦ (h1_pos hc s).ne')
    have hpt : ∀ s ∈ Set.Icc s₀ s₂, (φ' c s) ^ 2 ≤ (blowUpKappa p / (p - 1)) * (-φ' c s) := by
      intro s _
      have hfrac_nn : 0 ≤ c * Real.exp s / (1 + c * Real.exp s) :=
        div_nonneg (mul_nonneg hc (Real.exp_pos s).le) (h1_pos hc s).le
      have hneg_eq :
          -φ' c s = (1 / (p - 1)) * φ c s * (c * Real.exp s / (1 + c * Real.exp s)) := by
        dsimp only [φ']; ring
      have hneg_nn : 0 ≤ -φ' c s := by
        rw [hneg_eq]; exact mul_nonneg (mul_nonneg (by positivity) (hφ_pos hc s).le) hfrac_nn
      have hneg_le : -φ' c s ≤ blowUpKappa p / (p - 1) := by
        rw [hneg_eq]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_le hc s) (by positivity))
          ((div_le_one (h1_pos hc s)).mpr (le_add_of_nonneg_left zero_le_one))
          hfrac_nn (by positivity)).trans_eq (by ring)
      rw [show (φ' c s) ^ 2 = (-φ' c s) * (-φ' c s) by ring]
      exact mul_le_mul_of_nonneg_right hneg_le hneg_nn
    have hmono : ∫ s in s₀..s₂, (φ' c s) ^ 2 ≤
        ∫ s in s₀..s₂, (blowUpKappa p / (p - 1)) * (-φ' c s) :=
      intervalIntegral.integral_mono_on (μ := volume) hs₂
        ((hcont_φ'.pow 2).intervalIntegrable s₀ s₂)
        ((hcont_φ'.neg.const_mul _).intervalIntegrable s₀ s₂) hpt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -φ c s)
      (f' := fun s ↦ -φ' c s) (fun s _ ↦ (hdφ s).neg) (hcont_φ'.neg.intervalIntegrable s₀ s₂)
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    have hdiff : -φ c s₂ - -φ c s₀ ≤ blowUpKappa p := by linarith only [hφ_le hc s₀, hφ_pos hc s₂]
    have hbound :
        (blowUpKappa p / (p - 1)) * (-φ c s₂ - -φ c s₀) ≤ blowUpKappa p ^ 2 / (p - 1) :=
      (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
    exact (hmono.trans hbound).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  · intro T' hT' b s _
    have hc : 0 ≤ T - T' := sub_nonneg.mpr hT'.2
    have hw_val (y) := hprof hT' b y s
    simp_rw [hw_val, abs_of_pos (hφ_pos hc s)]
    rw [integral_const_mul, TauCeti.integral_heatKernel one_pos, mul_one]
    have hpow : φ (T - T') s ^ (p + 1) ≤ blowUpKappa p ^ (p + 1) :=
      Real.rpow_le_rpow (hφ_pos hc s).le (hφ_le hc s) (by linarith only [hp.one_lt])
    have hnn := hnn_int (f := fun y ↦
      (deriv (similarityProfile p T' (homogeneousKappaBlowUp p T) b y) s) ^ 2)
      fun _ ↦ sq_nonneg _
    have hleB : blowUpKappa p ^ (p + 1) ≤ B :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    linarith only [hpow, hleB, hnn]
  · intro T' hT' b s _
    have hc : 0 ≤ T - T' := sub_nonneg.mpr hT'.2
    have hw_val : (fun z : EuclideanSpace ℝ (Fin n) ↦
          similarityProfile p T' (homogeneousKappaBlowUp p T) b z s) = fun _ ↦ φ (T - T') s :=
      funext (hprof hT' b · s)
    have hgrad0 (y) : ‖∇ (fun z ↦ similarityProfile p T' (homogeneousKappaBlowUp p T) b z s) y‖ =
        0 := by rw [hw_val, gradient_fun_const, norm_zero]
    simp_rw [hgrad0, zero_pow two_ne_zero, zero_mul, integral_zero, zero_add, congrFun hw_val]
    rw [integral_const_mul, TauCeti.integral_heatKernel one_pos, mul_one]
    have hsq := pow_le_pow_left₀ (hφ_pos hc s).le (hφ_le hc s) 2
    have hnn := hnn_int (f := fun _ ↦ |φ (T - T') s| ^ (p + 1))
      fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hleB : blowUpKappa p ^ 2 ≤ B :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    linarith only [hsq, hleB, hnn]

private lemma isClassicalPerturbedHeatSolution_zero {n : ℕ} (p : ℝ) {T : ℝ} (hT : 0 < T) :
    IsClassicalPerturbedHeatSolution (n := n) p 0 T 0 where
  T_pos := hT
  continuousOn_slab := by
    have hfn : Function.uncurry (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) = fun _ ↦ 0 := rfl
    rw [hfn]; exact continuousOn_const
  contDiff_space _ _ := contDiff_const
  differentiableAt_time _ _ _ := differentiableAt_const 0
  bdd_on_subintervals _ _ := ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
  bdd_derivs_on_compact_time _ _ _ _ _ := by
    refine ⟨0, le_rfl, fun t _ x ↦ ?_⟩
    have h0fn : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) z t) = fun _ ↦ 0 := rfl
    have hf1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 := by
      ext y v; simp
    have hgrad : ‖∇ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x‖ = 0 := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]; change ‖fderiv ℝ _ x‖ = 0; rw [hf1]; simp
    have hf2 : ‖fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))) x‖ = 0 := by
      rw [hf1, fderiv_zero]; simp
    rw [h0fn]
    exact ⟨by rw [hgrad], by rw [hf2], by simp⟩
  pde_eq x t _ := by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) t =
      Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x +
        |(0 : ℝ)| ^ (p - 1) * 0 + (0 : ℝ → ℝ) 0
    simp [InnerProductSpace.laplacian_const]

/-- **Sharpness of `IsBlowUpPoint` in `gigaKohn_similarity_blowUp_limit`.** For $p > 1$ and $T > 0$,
the identically zero function $u \equiv 0$ satisfies `IsClassicalPerturbedHeatSolution p 0 T 0`,
uniform similarity boundedness $|w_{b_0}(y, s)| \le 1$, and zero Gaussian dissipation on
$[s_0, \infty)$, yet $b_0$ is not a blow-up point and $w_{b_0}$ does not converge in $L^2_\rho$ to
$\pm \kappa(p)$. -/
theorem not_blowUp_limit_zero_solution {n : ℕ} {p T s₀ : ℝ} (hp : 1 < p) (hT : 0 < T)
    (b₀ : EuclideanSpace ℝ (Fin n)) :
    IsClassicalPerturbedHeatSolution (n := n) p 0 T 0 ∧
      (∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n),
        |similarityProfile p T (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) b₀ y s| ≤ 1) ∧
      (∀ s₂ ≥ s₀, ∫ s in s₀..s₂, ∫ y,
        (deriv (similarityProfile p T (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) b₀ y) s) ^ 2 *
          TauCeti.heatKernel 1 y ≤ 0) ∧
      ¬ IsBlowUpPoint T (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) b₀ ∧
      ¬ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        Filter.Tendsto (fun s ↦ ∫ y,
          (similarityProfile p T (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) b₀ y s -
            σ * blowUpKappa p) ^ 2 * TauCeti.heatKernel 1 y) Filter.atTop (𝓝 0) := by
  have hw0 : ∀ y : EuclideanSpace ℝ (Fin n),
      similarityProfile p T (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) b₀ y = fun _ ↦ 0 :=
    fun y ↦ funext fun s ↦ by simp [similarityProfile_apply]
  refine ⟨isClassicalPerturbedHeatSolution_zero p hT,
    fun s _ y ↦ by rw [congrFun (hw0 y) s]; norm_num,
    fun s₂ _ ↦ by simp_rw [hw0, deriv_const]; simp,
    ?_, ?_⟩
  · rw [isBlowUpPoint_iff]
    rintro ⟨x_seq, t_seq, -, -, -, hdiv⟩
    have h0 : (fun k : ℕ ↦ |(0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x_seq k) (t_seq k)|) =
        fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp
    rw [h0] at hdiv
    have hgt := (Filter.tendsto_atTop.mp hdiv 1).exists
    rcases hgt with ⟨k, hk⟩
    linarith
  · rintro ⟨σ, hσ, htend⟩
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hconst : (fun s : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
          (similarityProfile p T (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) b₀ y s -
            σ * blowUpKappa p) ^ 2 * TauCeti.heatKernel 1 y) =
        fun _ ↦ (blowUpKappa p) ^ 2 := by
      funext s
      have hint : (fun y : EuclideanSpace ℝ (Fin n) ↦
            (similarityProfile p T (0 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) b₀ y s -
              σ * blowUpKappa p) ^ 2 * TauCeti.heatKernel 1 y) =
          fun y ↦ (blowUpKappa p) ^ 2 * TauCeti.heatKernel 1 y := by
        funext y
        rw [congrFun (hw0 y) s]
        calc
          (0 - σ * blowUpKappa p) ^ 2 * TauCeti.heatKernel 1 y
              = σ ^ 2 * (blowUpKappa p) ^ 2 * TauCeti.heatKernel 1 y := by ring
          _ = (blowUpKappa p) ^ 2 * TauCeti.heatKernel 1 y := by rw [hσ2, one_mul]
      rw [hint, integral_const_mul, TauCeti.integral_heatKernel one_pos, mul_one]
    rw [hconst] at htend
    have heq : 0 = (blowUpKappa p) ^ 2 :=
      tendsto_nhds_unique (f := fun _ : ℝ ↦ (blowUpKappa p) ^ 2) (l := Filter.atTop)
        htend tendsto_const_nhds
    exact (pow_pos (blowUpKappa_pos hp) 2).ne heq

private lemma rescaledHermite_unbounded_of_pos {m : ℕ} (hm : 1 ≤ m) (A : ℝ) :
    ∃ t : ℝ, A < rescaledHermite m t := by
  let S : Finset ℕ := (Finset.range (m / 2 + 1)).erase 0
  let C : ℝ := ∑ k ∈ S, (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - 2 * k).factorial : ℝ))
  let t : ℝ := max 1 (max A 0 + C + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  refine ⟨t, ?_⟩
  rw [rescaledHermite_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ _)),
    show ((m.factorial : ℝ) / (((0 : ℕ).factorial : ℝ) * ((m - 2 * 0).factorial : ℝ))) *
      (-1 : ℝ) ^ (0 : ℕ) * t ^ (m - 2 * 0) = t ^ m by simp [Nat.factorial_ne_zero]]
  have hrem : |∑ k ∈ S, ((m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - 2 * k).factorial : ℝ))) *
        (-1 : ℝ) ^ k * t ^ (m - 2 * k)| ≤ C * t ^ (m - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    rw [abs_mul, abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by positivity),
      abs_of_nonneg (pow_nonneg (zero_le_one.trans ht1) _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) (by positivity)
  have htm : t ^ m = t ^ (m - 1) * t := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have ht_gt : max A 0 + C + 1 ≤ t := le_max_right _ _
  have htc : 0 < t - C := by linarith [le_max_right A 0]
  have hprod : t - C ≤ t ^ m - C * t ^ (m - 1) := by
    have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ ht1 (n := m - 1)) htc.le
    rwa [one_mul, mul_sub, ← htm, mul_comm (t ^ (m - 1)) C] at h1
  linarith [(abs_le.mp hrem).1, le_max_left A 0]

/-- **Sharpness of uniform boundedness `|w| ≤ M₀` in `velazquez_higherOrder_profile_extension`.**
For every dimension $n \ge 1$, every odd degree $m \ge 3$, and every $p \in \mathbb{R}$, there
exists a nontrivial degree-$m$ coefficient family $c$ such that the Ornstein–Uhlenbeck Hermite
ansatz $w(y, s) = \kappa(p) + H_{m, c}(y, s)$ converges uniformly on compact sets to $\kappa(p)$
and matches $\kappa(p) + H_{m, c}$ to arbitrary exponential order in $L^2_\rho$, yet is spatially
unbounded at every $s \in \mathbb{R}$ and violates nonnegativity of
$\sum_{|\alpha| = m} c_\alpha \xi^\alpha$. -/
theorem oddHermiteAnsatz_unbounded_and_not_nonneg {n m : ℕ}
    (hn : 1 ≤ n) (hm3 : 3 ≤ m) (hodd : Odd m) (p : ℝ) :
    ∃ c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ,
      (∃ α, c α ≠ 0) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        TendstoUniformlyOn (fun s y ↦ blowUpKappa p + higherHermiteMode m c s y)
          (fun _ ↦ blowUpKappa p) Filter.atTop K) ∧
      Filter.Tendsto (fun s ↦
        Real.exp (((m : ℝ) / 2 - 1) * s) *
          shiftedGaussianNorm 2 0
            (fun y ↦ (blowUpKappa p + higherHermiteMode m c s y) -
              blowUpKappa p - higherHermiteMode m c s y)) Filter.atTop (𝓝 0) ∧
      (∀ s M : ℝ, ∃ y : EuclideanSpace ℝ (Fin n),
        M < |blowUpKappa p + higherHermiteMode m c s y|) ∧
      ¬ (∀ ξ : EuclideanSpace ℝ (Fin n),
        0 ≤ ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let α₀ : {α : Fin n → ℕ // ∑ i, α i = m} :=
    ⟨Function.update 0 i₀ m, by rw [Finset.sum_update_of_mem (Finset.mem_univ i₀)]; simp⟩
  let c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ := fun α ↦ if α = α₀ then 1 else 0
  have hc_ne : ∃ α, c α ≠ 0 := ⟨α₀, by simp [c]⟩
  have hmode (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
      higherHermiteMode m c s y =
        -Real.exp ((1 - (m : ℝ) / 2) * s) * mvRescaledHermite α₀.1 y := by
    rw [higherHermiteMode_apply, Finset.sum_eq_single α₀]
    · simp [c]
    · intro α _ hne; simp [c, hne]
    · intro hmem; exact absurd (Finset.mem_univ α₀) hmem
  refine ⟨c, hc_ne, ?_, ?_, ?_, ?_⟩
  · intro K hK
    have hcont : Continuous (fun y ↦ |mvRescaledHermite α₀.1 y|) :=
      (contDiff_mvRescaledHermite α₀.1 (k := (0 : ℕ∞))).continuous.abs
    rcases (hK.image hcont).bddAbove with ⟨B, hB⟩
    have hrate : 1 - (m : ℝ) / 2 < 0 := by
      have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith
    have hexp0 : Filter.Tendsto (fun s : ℝ ↦ Real.exp ((1 - (m : ℝ) / 2) * s) * B)
        Filter.atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg hrate Filter.tendsto_id)).mul_const B
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hexp0.eventually (gt_mem_nhds hε)] with s hs y hy
    rw [Real.dist_eq, show blowUpKappa p - (blowUpKappa p + higherHermiteMode m c s y) =
        Real.exp ((1 - (m : ℝ) / 2) * s) * mvRescaledHermite α₀.1 y by rw [hmode s y]; ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hB ⟨y, hy, rfl⟩) (Real.exp_pos _).le).trans_lt hs
  · have hzero (s : ℝ) : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (blowUpKappa p + higherHermiteMode m c s y) - blowUpKappa p -
          higherHermiteMode m c s y) = fun _ ↦ 0 := funext fun _ ↦ by ring
    simp_rw [hzero, shiftedGaussianNorm_const (by norm_num : (0 : ℝ) < 2) le_rfl 0,
      abs_zero, mul_zero]
    exact tendsto_const_nhds
  · intro s M
    let a_exp : ℝ := Real.exp ((1 - (m : ℝ) / 2) * s)
    rcases rescaledHermite_unbounded_of_pos (by omega : 1 ≤ m)
      ((|M| + |blowUpKappa p| + 1) / a_exp) with ⟨t, ht⟩
    let y : EuclideanSpace ℝ (Fin n) := t • EuclideanSpace.single i₀ (1 : ℝ)
    refine ⟨y, ?_⟩
    have hy_val : mvRescaledHermite α₀.1 y = rescaledHermite m t := by
      rw [mvRescaledHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        show rescaledHermite (α₀.1 i₀) (y i₀) = rescaledHermite m t by simp [α₀, y],
        Finset.prod_eq_one fun j hj ↦ by
          have hj_ne := Finset.ne_of_mem_erase hj; simp [α₀, hj_ne],
        mul_one]
    have hmul : |M| + |blowUpKappa p| + 1 < a_exp * rescaledHermite m t := by
      linarith [(div_lt_iff₀ (Real.exp_pos ((1 - (m : ℝ) / 2) * s))).mp ht]
    rw [show blowUpKappa p + higherHermiteMode m c s y =
        blowUpKappa p - a_exp * rescaledHermite m t by
      rw [hmode s y, hy_val]; dsimp [a_exp]; ring]
    have htri := abs_sub_abs_le_abs_sub (a_exp * rescaledHermite m t) (blowUpKappa p)
    rw [abs_of_pos (by linarith [abs_nonneg M, abs_nonneg (blowUpKappa p)]),
      abs_sub_comm] at htri
    linarith [le_abs_self M]
  · exact fun hnonneg ↦
      Nat.not_even_iff_odd.mpr hodd (even_of_nonneg_homogeneous_mvPoly hc_ne hnonneg)

-- Non-degenerate `n = 3, p = 3` Sobolev-subcritical standing-hypothesis, even degree-4 Hermite
-- profile, nonzero `C^1` perturbation (`g(z) = z / (1 + z^2)`), and Pillar 4 (`q ≡ 1, α ≡ -1`)
-- ground witnesses (proved under standard Lean axioms).
example :
    let n : ℕ := 3
    let p : ℝ := 3
    let κ : ℝ := blowUpKappa p
    let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun _ _ ↦ κ
    let φ : ℝ → ℝ := fun _ ↦ κ
    let g : ℝ → ℝ := 0
    IsSobolevSubcritical n p ∧ ContDiff ℝ 1 g ∧
      (∀ s ≥ (1 : ℝ), ∀ z : ℝ, |z| ≤ κ →
        |Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * z)| ≤ 1 / s ^ (1 : ℝ)) ∧
      (∀ s ≥ (1 : ℝ), ∀ z ∈ Set.Icc (κ / 2) (2 * κ),
        |Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * z)| ≤ 1 / s ^ (1 : ℝ)) ∧
      (∀ s ≥ (1 : ℝ), |p * ((φ s) ^ (p - 1) - κ ^ (p - 1)) +
        Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * φ s)| ≤ 1 / s ^ (1 + (1 : ℝ))) ∧
      ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Ici (1 : ℝ)) ∧
      (∀ s ≥ (1 : ℝ), ContDiff ℝ 2 (fun y ↦ w y s)) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ∀ s > (1 : ℝ), DifferentiableAt ℝ (w y) s) ∧
      (∀ s ≥ (1 : ℝ), ∀ y : EuclideanSpace ℝ (Fin n), |w y s| ≤ κ) ∧
      (∀ s > (1 : ℝ), ∀ y : EuclideanSpace ℝ (Fin n), deriv (w y) s =
        ornsteinUhlenbeckDriftOp (fun z ↦ w z s) y - w y s / (p - 1) + |w y s| ^ (p - 1) * w y s +
          Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * w y s)) ∧
      DifferentiableOn ℝ φ (Set.Ici (1 : ℝ)) ∧ (∀ s ≥ (1 : ℝ), 0 < φ s) ∧
      Filter.Tendsto φ Filter.atTop (𝓝 κ) ∧
      (∀ s > (1 : ℝ), deriv φ s = -φ s / (p - 1) + (φ s) ^ p +
        Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * φ s)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        TendstoUniformlyOn (fun s y ↦ w y s) (fun _ ↦ κ) Filter.atTop K) ∧
      ∃ c : {α : Fin n → ℕ // ∑ i, α i = 4} → ℝ, Even (4 : ℕ) ∧ (∃ α, c α ≠ 0) ∧
        (∀ ξ : EuclideanSpace ℝ (Fin n),
          0 ≤ ∑ α : {α : Fin n → ℕ // ∑ i, α i = 4}, c α * ∏ i, ξ i ^ (α.1 i)) ∧
        (∀ ξ : EuclideanSpace ℝ (Fin n), 0 < 1 + κ ^ (-p) *
          ∑ α : {α : Fin n → ℕ // ∑ i, α i = 4}, c α * ∏ i, ξ i ^ (α.1 i)) ∧
        (∀ s : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), deriv (fun τ ↦ higherHermiteMode 4 c τ y) s =
          ornsteinUhlenbeckShiftOp (higherHermiteMode 4 c s) y) := by
  intro n p κ w φ g
  have hp1 : (1 : ℝ) < p := by norm_num [p]
  have hκ_pos : 0 < κ := blowUpKappa_pos hp1
  have hκ_eq : -κ / (p - 1) + κ ^ p = 0 := by dsimp [κ]; rw [blowUpKappa_rpow hp1]; ring
  have hdg : deriv g = 0 := funext fun x ↦ deriv_const x (0 : ℝ)
  refine ⟨(isSobolevSubcritical_iff_of_three_le (by norm_num : 3 ≤ n)).mpr
      ⟨hp1, by norm_num [n, p]⟩,
    contDiff_const, fun s hs _ _ ↦ by
      simp only [g, Pi.zero_apply, mul_zero, abs_zero]; positivity,
    fun s hs _ _ ↦ by
      simp only [hdg, Pi.zero_apply, mul_zero, abs_zero]; positivity,
    fun s hs ↦ by
      simp only [φ, hdg, Pi.zero_apply, sub_self, mul_zero, add_zero, abs_zero]; positivity,
    continuousOn_const, fun _ _ ↦ contDiff_const, fun _ _ _ ↦ differentiableAt_const κ,
    fun _ _ _ ↦ by simp [w, abs_of_pos hκ_pos], fun s _ y ↦ ?_, differentiableOn_const κ,
    fun _ _ ↦ hκ_pos, tendsto_const_nhds,
    fun s _ ↦ by simp only [φ, deriv_const, g, Pi.zero_apply, mul_zero, add_zero]; linarith,
    fun K _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Filter.Eventually.of_forall fun _ _ _ ↦ by simpa [w] using hε, ?_⟩
  · rw [show deriv (w y) s = 0 from deriv_const s κ,
      show (fun z ↦ w z s) = fun _ ↦ κ from rfl, ornsteinUhlenbeckDriftOp_const]
    simp only [w, g, Pi.zero_apply, mul_zero, add_zero, zero_sub, abs_of_pos hκ_pos]
    rw [show κ ^ (p - 1) * κ = κ ^ p by
      conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hκ_pos, Real.rpow_one]]
    linarith
  · let i₀ : Fin n := ⟨0, by norm_num [n]⟩
    let α₀ : {α : Fin n → ℕ // ∑ i, α i = 4} :=
      ⟨Function.update 0 i₀ 4, by rw [Finset.sum_update_of_mem (Finset.mem_univ i₀)]; simp⟩
    let c : {α : Fin n → ℕ // ∑ i, α i = 4} → ℝ := fun α ↦ if α = α₀ then 1 else 0
    have hP (ξ : EuclideanSpace ℝ (Fin n)) :
        ∑ α : {α : Fin n → ℕ // ∑ i, α i = 4}, c α * ∏ i, ξ i ^ (α.1 i) = (ξ i₀) ^ 4 := by
      rw [Finset.sum_eq_single α₀ (fun α _ h ↦ by simp [c, h])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [c, ↓reduceIte, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hr : (∏ j ∈ Finset.univ.erase i₀, ξ j ^ (α₀.1 j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [α₀, Finset.ne_of_mem_erase hj]
      rw [show α₀.1 i₀ = 4 by simp [α₀], hr, mul_one]
    refine ⟨c, ⟨2, rfl⟩, ⟨α₀, by simp [c]⟩,
      fun ξ ↦ by rw [hP, show (ξ i₀) ^ 4 = ((ξ i₀) ^ 2) ^ 2 by ring]; exact sq_nonneg _,
      fun ξ ↦ by
        rw [hP]; nlinarith [Real.rpow_pos_of_pos hκ_pos (-p), sq_nonneg ((ξ i₀) ^ 2)],
      fun s y ↦ deriv_higherHermiteMode_eq_ornsteinUhlenbeckShiftOp 4 c s y⟩

example :
    let g : ℝ → ℝ := fun z ↦ z / (1 + z ^ 2)
    let p : ℝ := 3
    g ≠ 0 ∧ ContDiff ℝ 1 g ∧
      (∀ s ≥ (1 : ℝ), ∀ z : ℝ, |z| ≤ 2 →
        |Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * z)| ≤ 2 / s ^ (1 : ℝ)) ∧
      (∀ s ≥ (1 : ℝ), ∀ z ∈ Set.Icc (blowUpKappa p / 2) (2 * blowUpKappa p),
        |Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * z)| ≤ 2 / s ^ (1 : ℝ)) ∧
      (∀ s ≥ (1 : ℝ), ∀ z : ℝ,
        |Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * z)| ≤ 2 / s ^ (1 + (1 : ℝ))) ∧
      (∀ s ≥ (4 : ℝ), ∀ τ ∈ Set.Ioo (s - Real.log s - 1) s, ∀ y : EuclideanSpace ℝ (Fin 1),
        deriv (fun _ : ℝ ↦ (1 : ℝ)) τ =
          ornsteinUhlenbeckShiftOp (fun _ ↦ (1 : ℝ)) y + (-1 : ℝ) * 1 + 0) := by
  intro g p
  have hdp (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
  have hgd (x : ℝ) : deriv g x = (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    rw [show g = (id / fun t : ℝ ↦ 1 + t ^ 2) from rfl,
      ((hasDerivAt_id x).div hd (hdp x).ne').deriv]; dsimp only [id]; ring
  have hga (x : ℝ) : |g x| ≤ 1 := by
    dsimp [g]; rw [abs_div, abs_of_pos (hdp x), div_le_one (hdp x)]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hg'a (x : ℝ) : |deriv g x| ≤ 1 := by
    rw [hgd, abs_div, abs_of_pos (pow_pos (hdp x) 2), div_le_one (pow_pos (hdp x) 2)]
    have h1 : |1 - x ^ 2| ≤ 1 + x ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg x],
      by nlinarith [sq_nonneg x]⟩
    exact h1.trans (by nlinarith [sq_nonneg x])
  have he2 (s : ℝ) (hs : 1 ≤ s) : Real.exp (-s) ≤ 2 / s ^ (2 : ℝ) := by
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    have hsum := Real.sum_le_exp_of_nonneg hs_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    rw [Real.exp_neg, Real.rpow_two, le_div_iff₀ (pow_pos hs_pos 2)]
    have hm := mul_le_mul_of_nonneg_left (show s ^ 2 / 2 ≤ Real.exp s by norm_num at hsum; linarith)
      (inv_pos.mpr (Real.exp_pos s)).le
    rw [inv_mul_cancel₀ (Real.exp_pos s).ne'] at hm; linarith
  have he1 (s : ℝ) (hs : 1 ≤ s) : Real.exp (-s) ≤ 2 / s ^ (1 : ℝ) :=
    (he2 s hs).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by rw [Real.rpow_one, Real.rpow_two]; nlinarith))
  refine ⟨fun h ↦ by have h1 := congrFun h 1; norm_num [g] at h1,
    contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ (hdp x).ne',
    fun s hs z _ ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-p * s / (p - 1)) ≤ Real.exp (-s) :=
        Real.exp_le_exp.mpr (by dsimp [p]; linarith)
      exact (mul_le_mul hle (hga _) (abs_nonneg _) (Real.exp_pos _).le).trans
        (by rw [mul_one]; exact he1 s hs),
    fun s hs z _ ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hg'a _) (Real.exp_pos _).le).trans
        (by rw [mul_one]; exact he1 s hs),
    fun s hs z ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), show (1 : ℝ) + 1 = 2 by norm_num]
      exact (mul_le_mul_of_nonneg_left (hg'a _) (Real.exp_pos _).le).trans
        (by rw [mul_one]; exact he2 s hs),
    fun _ _ _ _ y ↦ by simp [deriv_const]⟩

/-! ### Part 3: Five Atomic Peer-Reviewed Published Blow-Up Pillars (`megatheorem`) -/

/-- **Giga–Matsui–Sasayama / Giga–Kohn Uniform Type-I Similarity Bound (`2004 / 1987`).**
Let $u$ be a classical solution on $\mathbb{R}^n \times [0, T)$ ($n \ge 1$) of the Sobolev-
subcritical perturbed semilinear heat equation $\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$
with $g$ a subpower $C^1$ perturbation. Suppose there exist $T_0 \in (0, T)$, $s_0 > -\log T_0$,
and $B \ge 0$ such that for **every** intermediate terminal time $T' \in [T_0, T]$ and **every**
spatial center $b \in \mathbb{R}^n$, the rescaled similarity profiles $w_{b, T'}$ satisfy on
$[s_0, \infty)$:
1. a uniform Gaussian time-dissipation bound
   $\int_{s_0}^{s_2} \int_{\mathbb{R}^n} (\partial_s w_{b, T'})^2 \rho\,dy\,ds \le B$;
2. uniform linear domination of the $L^{p + 1}_\rho$ norm by the Gaussian time dissipation;
3. uniform linear domination of the $H^1_\rho$ norm by the $L^{p + 1}_\rho$ norm.
Then $w_{b, T}(y, s)$ is uniformly bounded on $\mathbb{R}^n \times [s_0 + 1, \infty)$ across all
$b \in \mathbb{R}^n$.

The variable-$T'$ hypothesis across $T' \in [T_0, T]$ is essential in the upper
Sobolev-subcritical range $\frac{3n + 8}{3n - 4} \le p < \frac{n + 2}{n - 2}$: the blow-up
rescaling contradiction argument of Giga–Matsui–Sasayama (2004) passes to an unperturbed limit
$\partial_\tau v = \Delta v + |v|^{p - 1} v$ (using only the $o(|z|^p)$ subpower vanishing of $g$,
without constructing a Lyapunov functional for $g$) and applies the uniform dissipation and
$L^{p + 1}_\rho$–$H^1_\rho$ bounds at variable intermediate times $T_k = t_k + R \lambda_k^2 \to
T^-$ to deduce $\partial_\tau v \equiv 0$ and $\int_{\mathbb{R}^n} |v|^{p + 1} = 0$, hence
$v \equiv 0$.

References:
- Y. Giga, S. Matsui, and S. Sasayama, *Blow up rate for semilinear heat equations with
  subcritical nonlinearity*, Indiana Univ. Math. J. 53 (2004), no. 2, 483–514, Theorem 1.1 and
  Section 5.
- Y. Giga and R. V. Kohn, *Characterizing blowup using similarity variables*, Indiana Univ.
  Math. J. 36 (1987), no. 1, 1–40, Theorem 1 and Section 5.
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626
  (doi:10.3934/dcds.2015.35.3585, arXiv:1401.3519), Section 2 (subpower perturbation $g(u)$). -/
megatheorem gigaMatsuiSasayama_similarity_blowUp_rate
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : IsSobolevSubcritical n p)
    {g : ℝ → ℝ} (hg : IsSubpowerPerturbation p g)
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    {T₀ s₀ B : ℝ} (hT₀_pos : 0 < T₀) (hT₀_lt : T₀ < T)
    (hs₀ : -Real.log T₀ < s₀) (hB : 0 ≤ B)
    (hdiss : ∀ T' ∈ Set.Icc T₀ T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s₂ ≥ s₀,
      ∫ s in s₀..s₂, ∫ y,
        (deriv (similarityProfile p T' u b y) s) ^ 2 * TauCeti.heatKernel 1 y ≤ B)
    (hlp : ∀ T' ∈ Set.Icc T₀ T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀,
      ∫ y, |similarityProfile p T' u b y s| ^ (p + 1) * TauCeti.heatKernel 1 y ≤
        B + B * ∫ y,
          (deriv (similarityProfile p T' u b y) s) ^ 2 * TauCeti.heatKernel 1 y)
    (hh1 : ∀ T' ∈ Set.Icc T₀ T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀,
      (∫ y, ‖∇ (fun z ↦ similarityProfile p T' u b z s) y‖ ^ 2 * TauCeti.heatKernel 1 y) +
        (∫ y, (similarityProfile p T' u b y s) ^ 2 * TauCeti.heatKernel 1 y) ≤
        B + B * ∫ y,
          |similarityProfile p T' u b y s| ^ (p + 1) * TauCeti.heatKernel 1 y) :
    ∃ C > 0, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀ + 1, ∀ y : EuclideanSpace ℝ (Fin n),
      |similarityProfile p T u b y s| ≤ C

/-- **Giga–Kohn Self-Similar Blow-Up Rigidity and Nondegeneracy (`1987 / 1989 / 2015`).**
Let $u$ be a classical finite-time blow-up solution on $\mathbb{R}^n \times [0, T)$ ($n \ge 1$) of
the Sobolev-subcritical perturbed semilinear heat equation $\partial_t u = \Delta u +
|u|^{p - 1} u + g(u)$ with subpower $C^1$ perturbation $g$, and let $b_0 \in \mathbb{R}^n$ be a
blow-up point of $u$ at time $T$. If the similarity profile $w_{b_0}$ centered at $(b_0, T)$ is
uniformly bounded on $\mathbb{R}^n \times [s_0, \infty)$ ($s_0 > -\log T$) and has finite Gaussian
time dissipation, then there exists a sign $\sigma \in \{1, -1\}$ such that $w_{b_0}(\cdot, s) \to
\sigma \kappa(p)$ as $s \to +\infty$ both in $L^2_\rho(\mathbb{R}^n)$ and uniformly on every
compact subset $K \subseteq \mathbb{R}^n$.

References:
- Y. Giga and R. V. Kohn, *Characterizing blowup using similarity variables*, Indiana Univ.
  Math. J. 36 (1987), no. 1, 1–40, Theorem 1 and Section 5.
- Y. Giga and R. V. Kohn, *Nondegeneracy of blowup for semilinear heat equations*, Comm. Pure
  Appl. Math. 42 (1989), no. 6, 845–884, Theorem 2.1 and Theorem 5.2.
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626
  (doi:10.3934/dcds.2015.35.3585, arXiv:1401.3519), Section 2 (subpower perturbation $g(u)$). -/
megatheorem gigaKohn_similarity_blowUp_limit
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : IsSobolevSubcritical n p)
    {g : ℝ → ℝ} (hg : IsSubpowerPerturbation p g)
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    (hbu : IsFiniteTimeBlowUp T u)
    {b₀ : EuclideanSpace ℝ (Fin n)} (hb₀ : IsBlowUpPoint T u b₀)
    {s₀ M B : ℝ} (hs₀ : -Real.log T < s₀) (hM : 0 < M) (hB : 0 ≤ B)
    (hbdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n),
      |similarityProfile p T u b₀ y s| ≤ M)
    (hdiss : ∀ s₂ ≥ s₀,
      ∫ s in s₀..s₂, ∫ y,
        (deriv (similarityProfile p T u b₀ y) s) ^ 2 * TauCeti.heatKernel 1 y ≤ B) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun s ↦ ∫ y,
        (similarityProfile p T u b₀ y s - σ * blowUpKappa p) ^ 2 *
          TauCeti.heatKernel 1 y) Filter.atTop (𝓝 0) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        TendstoUniformlyOn (fun s y ↦ similarityProfile p T u b₀ y s)
          (fun _ ↦ σ * blowUpKappa p) Filter.atTop K

/-- Reformulation of `gigaKohn_similarity_blowUp_limit` with the $L^2_\rho$ convergence expressed
directly via `PaperLib.MeasureTheory.shiftedGaussianNorm 2 0`. -/
@[megatheorem_corollary]
theorem gigaKohn_similarity_blowUp_limit_shiftedGaussianNorm
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : IsSobolevSubcritical n p)
    {g : ℝ → ℝ} (hg : IsSubpowerPerturbation p g)
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    (hbu : IsFiniteTimeBlowUp T u)
    {b₀ : EuclideanSpace ℝ (Fin n)} (hb₀ : IsBlowUpPoint T u b₀)
    {s₀ M B : ℝ} (hs₀ : -Real.log T < s₀) (hM : 0 < M) (hB : 0 ≤ B)
    (hbdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n),
      |similarityProfile p T u b₀ y s| ≤ M)
    (hdiss : ∀ s₂ ≥ s₀,
      ∫ s in s₀..s₂, ∫ y,
        (deriv (similarityProfile p T u b₀ y) s) ^ 2 * TauCeti.heatKernel 1 y ≤ B) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun s ↦ shiftedGaussianNorm 2 0
        (fun y ↦ similarityProfile p T u b₀ y s - σ * blowUpKappa p)) Filter.atTop (𝓝 0) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        TendstoUniformlyOn (fun s y ↦ similarityProfile p T u b₀ y s)
          (fun _ ↦ σ * blowUpKappa p) Filter.atTop K := by
  obtain ⟨σ, hσ, hl2, hloc⟩ :=
    gigaKohn_similarity_blowUp_limit hn hp hg hu hbu hb₀ hs₀ hM hB hbdd hdiss
  refine ⟨σ, hσ, ?_, hloc⟩
  have hsqrt : Filter.Tendsto (fun r : ℝ ↦ r ^ (1 / (2 : ℝ))) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using
      (Real.continuousAt_rpow_const (0 : ℝ) (1 / (2 : ℝ)) (Or.inr (by positivity))).tendsto
  refine (hsqrt.comp hl2).congr fun s ↦ ?_
  dsimp only [Function.comp_apply]
  rw [PaperLib.MeasureTheory.shiftedGaussianNorm_zero_radius_heatKernel]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [Real.rpow_two, sq_abs])

/-- **Filippas–Kohn / Filippas–Liu / Velázquez / Merle–Zaag / Nguyen Quadratic Ornstein–Uhlenbeck
Trichotomy (`1992–2015`).**
Let $V \colon \mathbb{R}^n \times [s_0, \infty) \to \mathbb{R}$ ($n \ge 1$, $s_0 > 0$) be a
uniformly bounded classical solution of $\partial_s V = \mathcal{L} V + \bar{F}(s, V)$ decaying to
$0$ in $L^2_\rho(\mathbb{R}^n)$ and locally uniformly on $\mathbb{R}^n$, where $\bar{F}(s, z) =
c_0 z^2 + O(z^2 / s^a + |z|^3)$ ($c_0 > 0$, $a > 0$) is $C^\infty$ with bounded derivatives on
$[s_0, \infty) \times [-\delta_0, \delta_0]$. Then $V(\cdot, s)$ becomes $C^\infty$ on every ball
$B_R(0)$ for $s$ sufficiently large, and one of three asymptotic regimes holds as $s \to +\infty$:
1. $V \equiv 0$ on $\mathbb{R}^n \times [s_0, \infty)$;
2. neutral quadratic center-manifold decay $V(\cdot, s) = Q_{l, R, c_0}(\cdot, s) +
   O(s^{-(a + 1)} + s^{-2} \log s)$ for some $1 \le l \le n$ and $R \in O(n)$ in both $L^2_\rho$
   and $C^{k, \gamma}_{\mathrm{loc}}(\mathbb{R}^n)$;
3. higher-order Hermite decay $V(\cdot, s) = H_{m, c}(\cdot, s) + o(e^{(1 - m / 2) s})$ for some
   integer $m \ge 3$ and nonzero homogeneous coefficient family $c = (c_\alpha)_{|\alpha| = m}$ in
   both $L^2_\rho$ and $C^{k, \gamma}_{\mathrm{loc}}(\mathbb{R}^n)$.

References:
- S. Filippas and R. V. Kohn, *Refined asymptotics for the blowup of $u_t - \Delta u = u^p$*,
  Comm. Pure Appl. Math. 45 (1992), no. 7, 821–869.
- S. Filippas and W. X. Liu, *On the blowup of multidimensional semilinear heat equations*, Ann.
  Inst. H. Poincaré Anal. Non Linéaire 10 (1993), no. 3, 313–344, Theorem 1.1.
- J. J. L. Velázquez, *Classification of singularities for blowing up solutions in higher
  dimensions*, Trans. Amer. Math. Soc. 338 (1993), no. 1, 441–464, Theorem 1.
- F. Merle and H. Zaag, *Stability of the blow-up profile for equations of the type
  $u_t = \Delta u + |u|^{p - 1} u$*, Duke Math. J. 86 (1997), no. 1, 143–195, Appendix B.
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626
  (doi:10.3934/dcds.2015.35.3585, arXiv:1401.3519), Section 3 (non-autonomous $O(z^2 / s^a)$
  perturbation and $O(s^{-(a + 1)} + s^{-2} \log s)$ neutral error rate). -/
megatheorem filippasKohnMerleZaag_ou_quadratic_trichotomy
    {n : ℕ} (hn : 1 ≤ n) {s₀ a c₀ M_V δ₀ C_F : ℝ}
    (hs₀ : 0 < s₀) (ha : 0 < a) (hc₀ : 0 < c₀) (hMV : 0 < M_V) (hδ₀ : 0 < δ₀) (hCF : 0 < C_F)
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {F_bar : ℝ → ℝ → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Ici s₀))
    (hV_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ V y s))
    (hV_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (V y) s)
    (hV_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |V y s| ≤ M_V)
    (hV_grad : ∀ s₁ ≥ s₀, ∃ M₁ ≥ 0, ∀ s ∈ Set.Icc s₀ s₁,
      ∀ y : EuclideanSpace ℝ (Fin n), ‖∇ (fun z ↦ V z s) y‖ ≤ M₁)
    (hV_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n),
      deriv (V y) s = ornsteinUhlenbeckShiftOp (fun z ↦ V z s) y + F_bar s (V y s))
    (hV_l2 : Filter.Tendsto (fun s ↦ ∫ y, (V y s) ^ 2 * TauCeti.heatKernel 1 y)
      Filter.atTop (𝓝 0))
    (hV_loc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      TendstoUniformlyOn (fun s y ↦ V y s) 0 Filter.atTop K)
    (hF_c1 : ∀ s ≥ s₀, ContDiff ℝ 1 (F_bar s))
    (hF_quad : ∀ s ≥ s₀, ∀ z : ℝ, |z| ≤ M_V →
      |F_bar s z - c₀ * z ^ 2| ≤ C_F * (z ^ 2 / s ^ a + |z| ^ 3))
    (hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F_bar)
      (Set.Ici s₀ ×ˢ Set.Icc (-δ₀) δ₀))
    (hF_derivs : ∀ k : ℕ, ∃ B_k ≥ 0, ∀ p_pt ∈ Set.Ici s₀ ×ˢ Set.Icc (-δ₀) δ₀,
      ‖iteratedFDeriv ℝ k (Function.uncurry F_bar) p_pt‖ ≤ B_k) :
    (∀ R_ball > 0, ∃ s_R ≥ s₀, ∀ s ≥ s_R,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ V y s) (Metric.ball 0 R_ball)) ∧
    ((∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), V y s = 0) ∨
      (∃ (l : ℕ) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
        1 ≤ l ∧ l ≤ n ∧ (∃ C > 0, ∃ s₁ ≥ s₀, ∀ s ≥ s₁, shiftedGaussianNorm 2 0
          (fun y ↦ V y s - quadraticNeutralMode l R c₀ s y) ≤
            C * (1 / s ^ (a + 1) + Real.log s / s ^ 2)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∃ C > 0, ∃ s₁ ≥ s₀, ∀ s ≥ s₁,
            ckHolderNormOn k γ K (fun y ↦ V y s - quadraticNeutralMode l R c₀ s y) ≤
              C * (1 / s ^ (a + 1) + Real.log s / s ^ 2))) ∨
      (∃ (m : ℕ) (c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ), 3 ≤ m ∧ (∃ α, c α ≠ 0) ∧
        Filter.Tendsto (fun s ↦ Real.exp (((m : ℝ) / 2 - 1) * s) * shiftedGaussianNorm 2 0
          (fun y ↦ V y s - higherHermiteMode m c s y)) Filter.atTop (𝓝 0) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Filter.Tendsto (fun s ↦
            Real.exp (((m : ℝ) / 2 - 1) * s) * ckHolderNormOn k γ K
              (fun y ↦ V y s - higherHermiteMode m c s y)) Filter.atTop (𝓝 0))))

section

/-- Time-dependent shifted-Gaussian radius $K_0 e^{(\tau - (s - \log s)) / 2}$ in Velázquez's
parabolic estimates. -/
noncomputable abbrev shiftedGaussianParabolicRadius (K₀ s τ : ℝ) : ℝ :=
  K₀ * Real.exp ((τ - (s - Real.log s)) / 2)

/-- **Velázquez–Nguyen Shifted-Gaussian Parabolic Delayed Integral and Smoothing Estimates
(`1992 / 2015`).**
Let $q \colon \mathbb{R}^n \times [s_0, \infty) \to \mathbb{R}$ ($n \ge 1$, $s_0 \ge 1$) be a
uniformly bounded classical solution of $\partial_s q = \mathcal{L} q + \alpha(y, s) q +
N_{\mathrm{rem}}(y, s)$ with $\alpha(y, s) \le C_1 / s^{a'}$ and
$|N_{\mathrm{rem}}(y, s)| \le C_1 \bigl(q^2 + (|y|^2 + 1) / s^2 + \mathbf{1}_{|y| \ge 2 K_0
\sqrt{s}}\bigr)$. Setting $\bar{s} = s - \log s$ and $r_s(\tau) = K_0 e^{(\tau - \bar{s}) / 2}$,
for $s$ sufficiently large the shifted Gaussian norm
$g(\tau) = \|q(\cdot, \tau)\|_{L^{2, r_s(\tau)}_\rho}$ satisfies Velázquez's delayed quadratic
Volterra inequality on $[\bar{s}, s]$ together with the parabolic
$L^\infty \leftarrow L^{2, r}_\rho$ smoothing bound on $|y| \le \frac{1}{2} K_0 \sqrt{s}$.

References:
- J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations (CPDE) 17 (1992), no. 9–10, 1567–1596, Proposition 2.3.
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626
  (doi:10.3934/dcds.2015.35.3585, arXiv:1401.3519), Section 3, Lemma 3.3 (decaying potential
  $\alpha(y, s) \le C_1 / s^{a'}$). -/
theorem velazquez_shiftedGaussian_parabolic_estimates
    {n : ℕ} (hn : 1 ≤ n) {K₀ M₀ C₁ a' s₀ : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0))) :
    ∃ C₀ > 0, ∃ δ₀ > 0, ∃ s₁ ≥ s₀ + 2, ∀ s ≥ s₁,
      (∀ τ ∈ Set.Icc (s - Real.log s) s,
        shiftedGaussianNorm 2 (shiftedGaussianParabolicRadius K₀ s τ) (fun y ↦ q y τ) ≤
          C₀ * (Real.exp (τ - (s - Real.log s)) *
              (sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
                  Set.Icc (s - Real.log s - 1) (s - Real.log s)) +
                (1 + (τ - (s - Real.log s))) / (s - Real.log s) ^ 2 +
                Real.exp (-δ₀ * (s - Real.log s))) +
            ∫ t in (s - Real.log s)..max (s - Real.log s) (τ - 2 * K₀),
              Real.exp (τ - t - 2 * K₀) * (shiftedGaussianNorm 2
                (shiftedGaussianParabolicRadius K₀ s t) (fun y ↦ q y t)) ^ 2 /
                (1 - Real.exp (-(τ - t - 2 * K₀))) ^ ((1 : ℝ) / 20))) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ K₀ * Real.sqrt s / 2 → |q y s| ≤ C₀ *
        (sSup ((fun t ↦ shiftedGaussianNorm 2 (shiftedGaussianParabolicRadius K₀ s t)
          (fun z ↦ q z t)) '' Set.Icc (s - 1) s) + 1 / s + Real.exp (-δ₀ * s))) :=
  PaperLib.SemilinearHeat.velazquez_shiftedGaussian_parabolic_estimates_proved
    hn hK₀ hM₀ hC₁ ha' hs₀ hq_cont hq_c2 hq_diff hq_bdd hq_pde hα hN

end

/-- **Velázquez–Nguyen Higher-Order Flat Blow-Up Profile Extension (`1992 / 1993 / 2015`).**
Let $n \ge 1$, let $p > 1$ be Sobolev-subcritical in dimension $n$ (`IsSobolevSubcritical n p`,
i.e., $(n - 2) p < n + 2$), and let $a, \delta, M_0, C_g > 0$, $s_0 \ge 1$, and $m \ge 3$.
Let $w \colon \mathbb{R}^n \times [s_0, \infty) \to \mathbb{R}$ be a uniformly bounded classical
solution of the rescaled perturbed similarity equation converging locally uniformly to
$\kappa(p)$, and let $\varphi \colon [s_0, \infty) \to (0, \infty)$ solve the spatially homogeneous
ODE with $\varphi(s) \to \kappa(p)$, where $g \in C^1(\mathbb{R})$ satisfies $O(s^{-a})$ rescaled
decay of $g$ and $g'$ and the linearized potential $\omega(s) = p (\varphi(s)^{p - 1} -
\kappa(p)^{p - 1}) + e^{-s} g'(e^{s / (p - 1)} \varphi(s))$ satisfies the integrable decay bound
$|\omega(s)| \le C_g / s^{1 + \delta}$. If $w(\cdot, s) - \varphi(s) = H_{m, c}(\cdot, s) +
o(e^{(1 - m / 2) s})$ in $L^2_\rho(\mathbb{R}^n)$ for some $m \ge 3$ and nonzero homogeneous
coefficient family $c = (c_\alpha)_{|\alpha| = m}$, then setting
$P(\xi) = \sum_{|\alpha| = m} c_\alpha \xi^\alpha$, one has
$w\bigl(e^{(1 / 2 - 1 / m) s} \xi, s\bigr) \to \kappa(p) \bigl(1 + \kappa(p)^{-p} P(\xi)\bigr)^{-1
/ (p - 1)}$ uniformly on $|\xi| \le K_0$ for every $K_0 > 0$.

References:
- J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations (CPDE) 17 (1992), no. 9–10, 1567–1596, Theorem 2 and
  Proposition 2.6 (unperturbed nonnegative case $g \equiv 0$, $\varphi \equiv \kappa(p)$).
- J. J. L. Velázquez, *Classification of singularities for blowing up solutions in higher
  dimensions*, Trans. Amer. Math. Soc. 338 (1993), no. 1, 441–464, Theorem 1 (signed
  nonlinearity $|u|^{p - 1} u$).
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626 (arXiv:1401.3519,
  DOI: 10.3934/dcds.2015.35.3585), Section 3, Proposition 3.4 (signed Sobolev-subcritical perturbed
  nonlinearity $g(u)$ and ODE reference trajectory $\varphi(s) \to \kappa(p)$ with integrable
  linearized potential $\omega(s) = O(s^{-(1 + \delta)})$). -/
megatheorem velazquez_higherOrder_profile_extension
    {n : ℕ} (hn : 1 ≤ n) {p a δ s₀ M₀ C_g : ℝ}
    (hp : IsSobolevSubcritical n p) (ha : 0 < a) (hδ : 0 < δ)
    (hs₀ : 1 ≤ s₀) (hM₀ : 0 < M₀) (hCg : 0 < C_g) {m : ℕ} (hm : 3 ≤ m)
    {g : ℝ → ℝ} (hg_c1 : ContDiff ℝ 1 g)
    (hg_bdd : ∀ s ≥ s₀, ∀ z : ℝ, |z| ≤ M₀ →
      |Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * z)| ≤ C_g / s ^ a)
    (hg'_bdd : ∀ s ≥ s₀, ∀ z ∈ Set.Icc (blowUpKappa p / 2) (2 * blowUpKappa p),
      |Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * z)| ≤ C_g / s ^ a)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Ici s₀))
    (hw_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ w y s))
    (hw_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (w y) s)
    (hw_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |w y s| ≤ M₀)
    (hw_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (w y) s =
      ornsteinUhlenbeckDriftOp (fun z ↦ w z s) y - w y s / (p - 1) + |w y s| ^ (p - 1) * w y s +
        Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * w y s))
    {φ : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ (Set.Ici s₀)) (hφ_pos : ∀ s ≥ s₀, 0 < φ s)
    (hφ_lim : Filter.Tendsto φ Filter.atTop (𝓝 (blowUpKappa p)))
    (hφ_ode : ∀ s > s₀, deriv φ s =
      -φ s / (p - 1) + (φ s) ^ p + Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * φ s))
    (hω_bdd : ∀ s ≥ s₀, |p * ((φ s) ^ (p - 1) - (blowUpKappa p) ^ (p - 1)) +
      Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * φ s)| ≤ C_g / s ^ (1 + δ))
    (hw_loc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      TendstoUniformlyOn (fun s y ↦ w y s) (fun _ ↦ blowUpKappa p) Filter.atTop K)
    {c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ} (hc_ne : ∃ α, c α ≠ 0)
    (hw_asymp : Filter.Tendsto (fun s ↦ Real.exp (((m : ℝ) / 2 - 1) * s) *
      shiftedGaussianNorm 2 0 (fun y ↦ w y s - φ s - higherHermiteMode m c s y))
      Filter.atTop (𝓝 0)) :
    ∀ K₀ > 0, Filter.Tendsto (fun s ↦ sSup ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        |w (Real.exp ((1 / 2 - 1 / (m : ℝ)) * s) • ξ) s - blowUpKappa p *
          (1 + (blowUpKappa p) ^ (-p) * ∑ α : {α : Fin n → ℕ // ∑ i, α i = m},
            c α * ∏ i, ξ i ^ (α.1 i)) ^ (-(1 / (p - 1)))|) ''
          Metric.closedBall 0 K₀)) Filter.atTop (𝓝 0)

/-- Combined higher-order flat blow-up profile theorem deducing `Even m` and $m \ge 4$ alongside
nonnegativity of $\sum_{|\alpha| = m} c_\alpha \xi^\alpha$ and outer profile convergence on
$|y| \sim e^{(1 / 2 - 1 / m) s}$ by combining `velazquez_higherOrder_profile_extension` with
`nonneg_homogeneous_mvPoly_of_outer_tendsto` and `even_of_nonneg_homogeneous_mvPoly`. -/
@[megatheorem_corollary]
theorem velazquez_higherOrder_profile_even_and_extension
    {n : ℕ} (hn : 1 ≤ n)
    {p a δ s₀ M₀ C_g : ℝ}
    (hp : IsSobolevSubcritical n p) (ha : 0 < a) (hδ : 0 < δ)
    (hs₀ : 1 ≤ s₀) (hM₀ : 0 < M₀) (hCg : 0 < C_g)
    {m : ℕ} (hm : 3 ≤ m)
    {g : ℝ → ℝ} (hg_c1 : ContDiff ℝ 1 g)
    (hg_bdd : ∀ s ≥ s₀, ∀ z : ℝ, |z| ≤ M₀ →
      |Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * z)| ≤ C_g / s ^ a)
    (hg'_bdd : ∀ s ≥ s₀, ∀ z ∈ Set.Icc (blowUpKappa p / 2) (2 * blowUpKappa p),
      |Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * z)| ≤ C_g / s ^ a)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Ici s₀))
    (hw_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ w y s))
    (hw_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (w y) s)
    (hw_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |w y s| ≤ M₀)
    (hw_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n),
      deriv (w y) s =
        ornsteinUhlenbeckDriftOp (fun z ↦ w z s) y - w y s / (p - 1) +
          |w y s| ^ (p - 1) * w y s +
          Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * w y s))
    {φ : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ici s₀))
    (hφ_pos : ∀ s ≥ s₀, 0 < φ s)
    (hφ_lim : Filter.Tendsto φ Filter.atTop (𝓝 (blowUpKappa p)))
    (hφ_ode : ∀ s > s₀,
      deriv φ s = -φ s / (p - 1) + (φ s) ^ p +
        Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * φ s))
    (hω_bdd : ∀ s ≥ s₀,
      |p * ((φ s) ^ (p - 1) - (blowUpKappa p) ^ (p - 1)) +
        Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * φ s)| ≤ C_g / s ^ (1 + δ))
    (hw_loc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      TendstoUniformlyOn (fun s y ↦ w y s) (fun _ ↦ blowUpKappa p) Filter.atTop K)
    {c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ} (hc_ne : ∃ α, c α ≠ 0)
    (hw_asymp : Filter.Tendsto (fun s ↦
      Real.exp (((m : ℝ) / 2 - 1) * s) *
        shiftedGaussianNorm 2 0
          (fun y ↦ w y s - φ s - higherHermiteMode m c s y)) Filter.atTop (𝓝 0)) :
    Even m ∧ 4 ≤ m ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        0 ≤ ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)) ∧
      (∀ K₀ > 0, Filter.Tendsto (fun s ↦ sSup ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
          |w (Real.exp ((1 / 2 - 1 / (m : ℝ)) * s) • ξ) s -
            blowUpKappa p * (1 + (blowUpKappa p) ^ (-p) *
              ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)) ^
                (-(1 / (p - 1)))|) '' Metric.closedBall 0 K₀)) Filter.atTop (𝓝 0)) := by
  have hext :=
    velazquez_higherOrder_profile_extension hn hp ha hδ hs₀ hM₀ hCg hm hg_c1 hg_bdd hg'_bdd
      hw_cont hw_c2 hw_diff hw_bdd hw_pde hφ_diff hφ_pos hφ_lim hφ_ode hω_bdd hw_loc hc_ne hw_asymp
  have hnonneg :=
    PaperLib.SemilinearHeat.nonneg_homogeneous_mvPoly_of_outer_tendsto hp.one_lt hM₀ hm hw_bdd hext
  have heven : Even m := even_of_nonneg_homogeneous_mvPoly hc_ne hnonneg
  have hm4 : 4 ≤ m := by
    rcases heven with ⟨k, rfl⟩
    omega
  exact ⟨heven, hm4, hnonneg, hext⟩

end PaperLib.SemilinearHeat
