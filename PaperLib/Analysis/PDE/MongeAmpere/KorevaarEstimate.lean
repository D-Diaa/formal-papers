/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Twist.Basic

/-!
# Pointwise Korevaar Maximum-Principle Calculus for Optimal-Transport Monge–Ampère Equations

Spectral Rayleigh bounds and orthogonal diagonalization of positive-definite matrices, Korevaar
quadratic localization cutoffs and interior product-maximizer transfer, Fermat–Hessian and
logarithmic-power differential identities, third-order tensor trace absorption, cutoff elliptic
lower bounds, and optimal-transport Kim–McCann and mixed-Hessian jet calculus on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.MongeAmpere.maxRayleigh`,
  `PaperLib.Analysis.PDE.MongeAmpere.maxRayleigh_def`,
  `PaperLib.Analysis.PDE.MongeAmpere.exists_unit_eq_maxRayleigh`,
  `PaperLib.Analysis.PDE.MongeAmpere.dotProduct_mulVec_le_maxRayleigh_of_norm_eq_one`,
  `PaperLib.Analysis.PDE.MongeAmpere.apply_diag_le_maxRayleigh`,
  `PaperLib.Analysis.PDE.MongeAmpere.dotProduct_mulVec_le_maxRayleigh_mul_norm_sq`,
  `PaperLib.Analysis.PDE.MongeAmpere.maxRayleigh_pos`,
  `PaperLib.Analysis.PDE.MongeAmpere.maxRayleigh_zero`,
  `PaperLib.Analysis.PDE.MongeAmpere.maxRayleigh_one`,
  `PaperLib.Analysis.PDE.MongeAmpere.maxRayleigh_conj_orthogonal`,
  `PaperLib.Analysis.PDE.MongeAmpere.continuousOn_maxRayleigh`,
  `PaperLib.Analysis.PDE.MongeAmpere.exists_orthogonal_diag_maxRayleigh_and_inv_bounds`.
* `PaperLib.Analysis.PDE.MongeAmpere.korevaarQuad`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarQuad_def`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarQuad_apply`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarCutoff`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarCutoff_def`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarCutoff_apply`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarCutoff_nonneg`,
  `PaperLib.Analysis.PDE.MongeAmpere.one_le_korevaarCutoff_zero`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarCutoff_sphere_and_closedBall_bounds`,
  `PaperLib.Analysis.PDE.MongeAmpere.exists_korevaar_interior_maximizer`.
* `PaperLib.Analysis.PDE.MongeAmpere.fermat_hessian_product_inequality`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaar_logarithmic_power_identity`.
* `PaperLib.Analysis.PDE.MongeAmpere.korevaar_third_order_trace_absorption`,
  `PaperLib.Analysis.PDE.MongeAmpere.korevaarQuad_elliptic_lower_bound`.
* `PaperLib.Analysis.PDE.MongeAmpere.otKimMcCannHessian`,
  `PaperLib.Analysis.PDE.MongeAmpere.otKimMcCannHessian_def`,
  `PaperLib.Analysis.PDE.MongeAmpere.otKimMcCannHessian_apply`,
  `PaperLib.Analysis.PDE.MongeAmpere.otMixedHessian`,
  `PaperLib.Analysis.PDE.MongeAmpere.otMixedHessian_def`,
  `PaperLib.Analysis.PDE.MongeAmpere.otMixedHessian_apply`,
  `PaperLib.Analysis.PDE.MongeAmpere.fderiv_and_fderiv_fderiv_log_det`,
  `PaperLib.Analysis.PDE.MongeAmpere.ot_cost_graph_jet_formulas`,
  `PaperLib.Analysis.PDE.MongeAmpere.fourth_partial_self_comm`.

## References

* N. J. Korevaar, *A priori interior gradient bounds for solutions to elliptic Weingarten
  equations*, Ann. Inst. H. Poincaré Anal. Non Linéaire **4** (1987), no. 5, 405–421,
  `doi:10.1016/s0294-1449(16)30357-2`.
* X.-N. Ma, N. S. Trudinger, and X.-J. Wang, *Regularity of potential functions of the optimal
  transportation problem*, Arch. Ration. Mech. Anal. **177** (2005), no. 2, 151–183,
  `doi:10.1007/s00205-005-0362-9`.
* Y.-H. Kim and R. J. McCann, *Continuity, curvature, and the general covariance of optimal
  transportation*, J. Eur. Math. Soc. **12** (2010), no. 4, 1009–1040,
  `doi:10.4171/jems/221`.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics, vol. 58,
  American Mathematical Society, 2003, `doi:10.1090/gsm/058`.
-/

noncomputable section

namespace PaperLib.Analysis.PDE.MongeAmpere

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Section 1: Spectral norm of positive-definite matrices and diagonal inverse bounds -/

section SpectralBounds

/-- Maximum unit-sphere Rayleigh quotient of a real `n × n` matrix `W`. -/
public def maxRayleigh {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {q : ℝ | ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 ∧ q = dotProduct e.ofLp (W.mulVec e.ofLp)}

/-- Function-level unfolding of `PaperLib.Analysis.PDE.MongeAmpere.maxRayleigh`. -/
public theorem maxRayleigh_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    maxRayleigh W = sSup {q : ℝ | ∃ e : EuclideanSpace ℝ (Fin n),
      ‖e‖ = 1 ∧ q = dotProduct e.ofLp (W.mulVec e.ofLp)} := by rw [maxRayleigh]

private lemma rayleighSet_isCompact {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsCompact {q : ℝ | ∃ e : EuclideanSpace ℝ (Fin n),
      ‖e‖ = 1 ∧ q = dotProduct e.ofLp (W.mulVec e.ofLp)} := by
  have heq : {q : ℝ | ∃ e : EuclideanSpace ℝ (Fin n),
      ‖e‖ = 1 ∧ q = dotProduct e.ofLp (W.mulVec e.ofLp)} =
      (fun e : EuclideanSpace ℝ (Fin n) ↦ dotProduct e.ofLp (W.mulVec e.ofLp)) ''
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_image, mem_sphere_iff_norm, sub_zero]
    exact ⟨fun ⟨e, he, hq⟩ ↦ ⟨e, he, hq.symm⟩, fun ⟨e, he, hq⟩ ↦ ⟨e, he, hq.symm⟩⟩
  exact heq ▸ (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).image
    (by simp only [dotProduct, Matrix.mulVec]; fun_prop)

private lemma rayleighSet_nonempty {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) ℝ) :
    {q : ℝ | ∃ e : EuclideanSpace ℝ (Fin n),
      ‖e‖ = 1 ∧ q = dotProduct e.ofLp (W.mulVec e.ofLp)}.Nonempty :=
  ⟨_, EuclideanSpace.single ⟨0, hn⟩ 1, by simp [PiLp.norm_single], rfl⟩

/-- Attainment of `maxRayleigh W` on the unit sphere in `ℝⁿ` (`1 ≤ n`). -/
public theorem exists_unit_eq_maxRayleigh {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ e_max : EuclideanSpace ℝ (Fin n),
      ‖e_max‖ = 1 ∧ dotProduct e_max.ofLp (W.mulVec e_max.ofLp) = maxRayleigh W := by
  obtain ⟨e, he, hq⟩ :=
    maxRayleigh_def W ▸ (rayleighSet_isCompact W).sSup_mem (rayleighSet_nonempty hn W)
  exact ⟨e, he, hq.symm⟩

/-- Every unit vector's Rayleigh quotient is bounded above by `maxRayleigh W`. -/
public theorem dotProduct_mulVec_le_maxRayleigh_of_norm_eq_one {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    dotProduct e.ofLp (W.mulVec e.ofLp) ≤ maxRayleigh W :=
  maxRayleigh_def W ▸ le_csSup (rayleighSet_isCompact W).bddAbove ⟨e, he, rfl⟩

/-- Diagonal entries of `W` are bounded above by `maxRayleigh W`. -/
public theorem apply_diag_le_maxRayleigh {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    W i i ≤ maxRayleigh W := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hq : dotProduct e.ofLp (W.mulVec e.ofLp) = W i i := by simp [e, dotProduct, Matrix.mulVec]
  exact hq ▸ dotProduct_mulVec_le_maxRayleigh_of_norm_eq_one W (by simp [e, PiLp.norm_single])

/-- Homogeneous quadratic upper bound `eᵀ W e ≤ maxRayleigh W * ‖e‖ ^ 2`. -/
public theorem dotProduct_mulVec_le_maxRayleigh_mul_norm_sq {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    dotProduct e.ofLp (W.mulVec e.ofLp) ≤ maxRayleigh W * ‖e‖ ^ 2 := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  · have hn_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
    have hle := dotProduct_mulVec_le_maxRayleigh_of_norm_eq_one W (e := ‖e‖⁻¹ • e)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn_pos.ne'])
    have hquad : dotProduct (‖e‖⁻¹ • e).ofLp (W.mulVec (‖e‖⁻¹ • e).ofLp) =
        (‖e‖ ^ 2)⁻¹ * dotProduct e.ofLp (W.mulVec e.ofLp) := by
      change (‖e‖⁻¹ • e.ofLp) ⬝ᵥ (W *ᵥ (‖e‖⁻¹ • e.ofLp)) = _
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left (hquad ▸ hle) (sq_nonneg ‖e‖)
    rwa [mul_inv_cancel_left₀ (pow_ne_zero 2 hn_pos.ne'), mul_comm] at hmul

/-- Strict positivity `0 < maxRayleigh W` for positive-definite `W` (`1 ≤ n`). -/
public theorem maxRayleigh_pos {n : ℕ} (hn : 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) : 0 < maxRayleigh W := by
  obtain ⟨e, he, hq⟩ := exists_unit_eq_maxRayleigh hn W
  have he_ne : e.ofLp ≠ 0 := fun h0 ↦ by
    have he0 : e = 0 := WithLp.ofLp_injective 2 h0; rw [he0, norm_zero] at he; linarith
  linarith [show 0 < dotProduct e.ofLp (W.mulVec e.ofLp) by
    simpa [star_trivial] using hW.re_dotProduct_pos he_ne]

/-- Evaluating `maxRayleigh` on the zero matrix gives `0` in every dimension `n`. -/
@[simp]
public theorem maxRayleigh_zero {n : ℕ} :
    maxRayleigh (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {q : ℝ | ∃ e : EuclideanSpace ℝ (Fin 0),
        ‖e‖ = 1 ∧ q = dotProduct e.ofLp ((0 : Matrix (Fin 0) (Fin 0) ℝ).mulVec e.ofLp)} = ∅ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro e ⟨he, _⟩; have : ‖e‖ = 0 := by simp [Subsingleton.elim e 0]
      linarith
    rw [maxRayleigh_def, hempty, Real.sSup_empty]
  · refine le_antisymm ?_
      (by simpa using apply_diag_le_maxRayleigh (0 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩)
    obtain ⟨e, _, hq⟩ := exists_unit_eq_maxRayleigh hn 0
    simp [← hq]

/-- Evaluating `maxRayleigh` on the identity matrix gives `1` for `1 ≤ n`. -/
@[simp]
public theorem maxRayleigh_one {n : ℕ} (hn : 1 ≤ n) :
    maxRayleigh (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  refine le_antisymm ?_
    (by simpa using apply_diag_le_maxRayleigh (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩)
  obtain ⟨e, he, hq⟩ := exists_unit_eq_maxRayleigh hn 1
  rw [← hq, Matrix.one_mulVec, show dotProduct e.ofLp e.ofLp = ‖e‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
    he, one_pow]

/-- Orthogonal invariance of `maxRayleigh` under conjugation by any `R ∈ Matrix.orthogonalGroup`. -/
public theorem maxRayleigh_conj_orthogonal {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    maxRayleigh (Rᵀ * W * R) = maxRayleigh W := by
  have hR_orth : Rᵀ * R = 1 ∧ R * Rᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      And.intro (Matrix.mem_unitaryGroup_iff'.mp hR) (Matrix.mem_unitaryGroup_iff.mp hR)
  have hdot_norm : ∀ x : EuclideanSpace ℝ (Fin n), x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hunit : ∀ (M : Matrix (Fin n) (Fin n) ℝ), Mᵀ * M = 1 →
      ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → ‖(WithLp.toLp 2 (M *ᵥ e.ofLp))‖ = 1 :=
    fun M hM e he ↦ by
      have hsq : ‖(WithLp.toLp 2 (M *ᵥ e.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
        rw [← hdot_norm]; change (M *ᵥ e.ofLp) ⬝ᵥ (M *ᵥ e.ofLp) = 1
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hM, Matrix.vecMul_one, hdot_norm, he,
          one_pow]
      nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ e.ofLp) : EuclideanSpace ℝ (Fin n))]
  rw [maxRayleigh_def, maxRayleigh_def]; congr 1; ext q; constructor
  · rintro ⟨e, he, rfl⟩; refine ⟨WithLp.toLp 2 (R *ᵥ e.ofLp), hunit R hR_orth.1 e he, ?_⟩
    change e.ofLp ⬝ᵥ ((Rᵀ * W * R) *ᵥ e.ofLp) = (R *ᵥ e.ofLp) ⬝ᵥ (W *ᵥ (R *ᵥ e.ofLp))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨WithLp.toLp 2 (Rᵀ *ᵥ f.ofLp),
      hunit Rᵀ (by rw [Matrix.transpose_transpose]; exact hR_orth.2) f hf, ?_⟩
    change f.ofLp ⬝ᵥ (W *ᵥ f.ofLp) = (Rᵀ *ᵥ f.ofLp) ⬝ᵥ ((Rᵀ * W * R) *ᵥ (Rᵀ *ᵥ f.ofLp))
    have hRRf : R *ᵥ (Rᵀ *ᵥ f.ofLp) = f.ofLp := by
      rw [Matrix.mulVec_mulVec, hR_orth.2, Matrix.one_mulVec]
    calc f.ofLp ⬝ᵥ (W *ᵥ f.ofLp) = (R *ᵥ (Rᵀ *ᵥ f.ofLp)) ⬝ᵥ (W *ᵥ f.ofLp) := by rw [hRRf]
      _ = (Rᵀ *ᵥ f.ofLp) ⬝ᵥ ((Rᵀ * W * R) *ᵥ (Rᵀ *ᵥ f.ofLp)) := by
          rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hRRf,
            Matrix.mulVec_mulVec]

/-- Continuity of `x ↦ maxRayleigh (W x)` on any set `K` where `W` is entrywise continuous. -/
public theorem continuousOn_maxRayleigh {n : ℕ} {α : Type*} [TopologicalSpace α]
    {W : α → Matrix (Fin n) (Fin n) ℝ} {K : Set α} (hW : ContinuousOn W K) :
    ContinuousOn (fun x ↦ maxRayleigh (W x)) K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, maxRayleigh M = 0 := fun M ↦ by
      have hempty : {q : ℝ | ∃ e : EuclideanSpace ℝ (Fin 0),
          ‖e‖ = 1 ∧ q = dotProduct e.ofLp (M.mulVec e.ofLp)} = ∅ := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro e ⟨he, _⟩; have : ‖e‖ = 0 := by simp [Subsingleton.elim e 0]
        linarith
      rw [maxRayleigh_def, hempty, Real.sSup_empty]
    simp only [hzero]; exact continuousOn_const
  · intro x₀ hx₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    let δ_entry : ℝ := ε / (2 * (n : ℝ) ^ 2)
    have hδ_pos : 0 < δ_entry := by positivity
    have hall : ∀ᶠ x in 𝓝[K] x₀, ∀ i j : Fin n, |W x i j - W x₀ i j| < δ_entry := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      have hproj : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply (ι := Fin n) i)
      exact (Metric.tendsto_nhds.mp (hproj.continuousAt.comp_continuousWithinAt (hW x₀ hx₀))
        δ_entry hδ_pos).mono fun x hx ↦ by simpa [Real.dist_eq] using hx
    refine hall.mono fun x hx ↦ ?_
    have hquad_diff : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        |dotProduct e.ofLp ((W x).mulVec e.ofLp) -
          dotProduct e.ofLp ((W x₀).mulVec e.ofLp)| ≤ ε / 2 := fun e he ↦ by
      have hcoord : ∀ i : Fin n, |e i| ≤ 1 := fun i ↦ by
        simpa [Real.norm_eq_abs, he] using PiLp.norm_apply_le e i
      rw [show dotProduct e.ofLp ((W x).mulVec e.ofLp) -
          dotProduct e.ofLp ((W x₀).mulVec e.ofLp) =
          ∑ i : Fin n, ∑ j : Fin n, (W x i j - W x₀ i j) * e i * e j by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      calc |∑ i : Fin n, ∑ j : Fin n, (W x i j - W x₀ i j) * e i * e j|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |(W x i j - W x₀ i j) * e i * e j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ_entry :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul, mul_assoc]
              have h1 : |e i| * |e j| ≤ 1 := by
                simpa using mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) zero_le_one
              exact (mul_le_mul (hx i j).le h1 (by positivity) hδ_pos.le).trans_eq (mul_one _)
        _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ_entry]
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp
    obtain ⟨e₁, he₁, hq₁⟩ := exists_unit_eq_maxRayleigh hn (W x)
    obtain ⟨e₂, he₂, hq₂⟩ := exists_unit_eq_maxRayleigh hn (W x₀)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_le.mp (hquad_diff e₂ he₂)).1,
        dotProduct_mulVec_le_maxRayleigh_of_norm_eq_one (W x) he₂],
      by linarith [(abs_le.mp (hquad_diff e₁ he₁)).2,
        dotProduct_mulVec_le_maxRayleigh_of_norm_eq_one (W x₀) he₁]⟩

/-- Pointwise orthogonal diagonalization placing `maxRayleigh W` in the `(0, 0)` entry, together
with lower eigenvalue and upper inverse-eigenvalue bounds from `det_lb ≤ W.det`. -/
public theorem exists_orthogonal_diag_maxRayleigh_and_inv_bounds {n : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} {det_lb : ℝ} (hW : W.PosDef) (hdet_lb : 0 < det_lb)
    (hdet : det_lb ≤ W.det) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      let M_R : Matrix (Fin n) (Fin n) ℝ :=
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis R.toLinearEquiv.toLinearMap
      let W_R : Matrix (Fin n) (Fin n) ℝ := M_Rᵀ * W * M_R
      M_R ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀ x : EuclideanSpace ℝ (Fin n), (R x).ofLp = M_R *ᵥ x.ofLp) ∧
      W_R.PosDef ∧ W_R.det = W.det ∧ maxRayleigh W_R = maxRayleigh W ∧
      (∀ i j : Fin n, i ≠ j → W_R i j = 0) ∧
      W_R ⟨0, hn⟩ ⟨0, hn⟩ = maxRayleigh W ∧
      (∀ i : Fin n, det_lb / (maxRayleigh W) ^ (n - 1) ≤ W_R i i ∧ W_R i i ≤ maxRayleigh W) ∧
      (∀ i j : Fin n, i ≠ j → W_R⁻¹ i j = 0) ∧
      (∀ i : Fin n, W_R⁻¹ i i = (W_R i i)⁻¹ ∧ W_R⁻¹ i i ≤ (maxRayleigh W) ^ (n - 1) / det_lb) := by
  classical
  have hWh : W.IsHermitian := hW.isHermitian
  let ev : Fin n → ℝ := hWh.eigenvalues
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ ev ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i_max
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hWh.eigenvectorBasis.reindex σ.symm
  let std : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := std.equiv b (Equiv.refl _)
  let M_R : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix std.toBasis std.toBasis R.toLinearEquiv.toLinearMap
  let W_R : Matrix (Fin n) (Fin n) ℝ := M_Rᵀ * W * M_R
  have hMR_apply : ∀ x : EuclideanSpace ℝ (Fin n), (R x).ofLp = M_R *ᵥ x.ofLp := fun x ↦ by
    ext i
    have h1 := LinearMap.toMatrix_mulVec_repr std.toBasis std.toBasis R.toLinearEquiv.toLinearMap x
    have hr : ∀ y : EuclideanSpace ℝ (Fin n), std.toBasis.repr y = y.ofLp := fun y ↦ by
      ext k; simp [std, EuclideanSpace.basisFun_repr]
    exact congrFun (hr (R x) ▸ hr x ▸ h1).symm i
  have hMR_col : ∀ j : Fin n, M_R *ᵥ Pi.single j 1 = (b j).ofLp := fun j ↦ by
    rw [← show (std j).ofLp = Pi.single j 1 by simp [std, EuclideanSpace.basisFun_apply],
      ← hMR_apply (std j)]; simp [R]
  have hinner_b : ∀ i j : Fin n, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := fun i j ↦ by
    have hin : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1 i]
      · simp [hij, b.orthonormal.2 hij]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hin
  have hMR_orth' : M_Rᵀ * M_R = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, ← hinner_b i j, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hci := congrFun (hMR_col i) k; have hcj := congrFun (hMR_col j) k
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hci hcj
    rw [Matrix.transpose_apply, hci, hcj]
  have hMR_orth : M_R ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hMR_orth')
  let μ : Fin n → ℝ := fun j ↦ ev (σ j)
  have hμ_pos : ∀ i : Fin n, 0 < μ i := fun i ↦ hW.eigenvalues_pos (σ i)
  have hμ0_max : ∀ i : Fin n, μ i ≤ μ ⟨0, hn⟩ := fun i ↦ by
    dsimp only [μ]; rw [Equiv.swap_apply_left]; exact hi_max (σ i) (Finset.mem_univ _)
  have hWR_eq_diag : W_R = Matrix.diagonal μ := by
    ext i j
    have hW_eig : W *ᵥ (b j).ofLp = μ j • (b j).ofLp := by
      simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, μ, ev]
      exact hWh.mulVec_eigenvectorBasis (σ j)
    rw [show W_R i j = Pi.single i 1 ⬝ᵥ ((M_Rᵀ * W * M_R) *ᵥ Pi.single j 1) by
      rw [Matrix.mulVec_single_one, dotProduct_comm, dotProduct_single_one, Matrix.col_apply],
      ← Matrix.mulVec_mulVec, hMR_col j, ← Matrix.mulVec_mulVec, hW_eig, Matrix.mulVec_smul,
      dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hMR_col i, smul_eq_mul,
      hinner_b i j, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  have hmax_eq : maxRayleigh W_R = maxRayleigh W := maxRayleigh_conj_orthogonal W hMR_orth
  have hμ0_eq : μ ⟨0, hn⟩ = maxRayleigh W := by
    refine le_antisymm
      (by calc μ ⟨0, hn⟩ = W_R ⟨0, hn⟩ ⟨0, hn⟩ := by rw [hWR_eq_diag, Matrix.diagonal_apply_eq]
            _ ≤ maxRayleigh W := hmax_eq ▸ apply_diag_le_maxRayleigh W_R ⟨0, hn⟩) ?_
    obtain ⟨e, he, hq⟩ := exists_unit_eq_maxRayleigh hn W_R
    rw [← hmax_eq, ← hq, hWR_eq_diag]
    have hnorm_sq : ∑ i : Fin n, (e i) ^ 2 = 1 := by
      have h1 : e.ofLp ⬝ᵥ e.ofLp = ‖e‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [he, one_pow] at h1; simpa [dotProduct, sq] using h1
    calc e.ofLp ⬝ᵥ (Matrix.diagonal μ *ᵥ e.ofLp)
        = ∑ i : Fin n, μ i * (e i) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin n, μ ⟨0, hn⟩ * (e i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ0_max i) (sq_nonneg _)
      _ = μ ⟨0, hn⟩ := by rw [← Finset.mul_sum, hnorm_sq, mul_one]
  have hWR_det : W_R.det = W.det := by
    dsimp only [W_R]; rw [Matrix.det_mul, Matrix.det_mul, mul_comm M_Rᵀ.det W.det, mul_assoc,
      ← Matrix.det_mul, hMR_orth', Matrix.det_one, mul_one]
  have hWR_inv : W_R⁻¹ = Matrix.diagonal (fun i ↦ (μ i)⁻¹) := by
    rw [hWR_eq_diag]; apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (hμ_pos i).ne'
  have hμ_lower : ∀ i : Fin n, det_lb / (maxRayleigh W) ^ (n - 1) ≤ μ i := fun i ↦ by
    have hprod_det : W.det = μ i * ∏ j ∈ Finset.univ.erase i, μ j := by
      rw [← hWR_det, hWR_eq_diag, Matrix.det_diagonal,
        ← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, μ j ≤ (maxRayleigh W) ^ (n - 1) :=
      (Finset.prod_le_prod₀ (fun j _ ↦ (hμ_pos j).le)
        (fun j _ ↦ (hμ0_max j).trans_eq hμ0_eq)).trans_eq (by simp [Finset.card_erase_of_mem])
    exact (div_le_iff₀ (pow_pos (maxRayleigh_pos hn hW) (n - 1))).mpr
      ((hdet.trans_eq hprod_det).trans (mul_le_mul_of_nonneg_left hrest (hμ_pos i).le))
  have hWR_pd : W_R.PosDef := hWR_eq_diag ▸ Matrix.posDef_diagonal_iff.mpr hμ_pos
  refine ⟨R, hMR_orth, hMR_apply, hWR_pd, hWR_det, hmax_eq,
    fun i j hij ↦ by change W_R i j = 0; rw [hWR_eq_diag, Matrix.diagonal_apply_ne _ hij],
    by change W_R ⟨0, hn⟩ ⟨0, hn⟩ = _; rw [hWR_eq_diag, Matrix.diagonal_apply_eq, hμ0_eq],
    fun i ↦ ?_,
    fun i j hij ↦ by change W_R⁻¹ i j = 0; rw [hWR_inv, Matrix.diagonal_apply_ne _ hij],
    fun i ↦ ?_⟩
  · change det_lb / (maxRayleigh W) ^ (n - 1) ≤ W_R i i ∧ W_R i i ≤ maxRayleigh W
    rw [hWR_eq_diag, Matrix.diagonal_apply_eq]; exact ⟨hμ_lower i, (hμ0_max i).trans_eq hμ0_eq⟩
  · change W_R⁻¹ i i = (W_R i i)⁻¹ ∧ W_R⁻¹ i i ≤ (maxRayleigh W) ^ (n - 1) / det_lb
    rw [hWR_inv, hWR_eq_diag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact ⟨rfl, inv_div det_lb ((maxRayleigh W) ^ (n - 1)) ▸
      inv_anti₀ (div_pos hdet_lb (pow_pos (maxRayleigh_pos hn hW) (n - 1))) (hμ_lower i)⟩
end SpectralBounds

/-! ### Section 2: Korevaar cutoff, Fermat–Hessian inequality, and log-power identity -/

section KorevaarProductMax

/-- Unclamped quadratic Korevaar localization profile
`1 + ‖∇ u x‖ ^ 2 / δ₀ ^ 2 - α * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)`. -/
public def korevaarQuad {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := 1 + ‖∇ u x‖ ^ 2 / δ₀ ^ 2 - α * ‖x‖ ^ 2

/-- Function-level unfolding of `PaperLib.Analysis.PDE.MongeAmpere.korevaarQuad`. -/
public theorem korevaarQuad_def {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    korevaarQuad α δ₀ u = fun x ↦ 1 + ‖∇ u x‖ ^ 2 / δ₀ ^ 2 - α * ‖x‖ ^ 2 := by
  funext x; rw [korevaarQuad]

/-- Pointwise evaluation of `PaperLib.Analysis.PDE.MongeAmpere.korevaarQuad`. -/
@[simp, grind =]
public theorem korevaarQuad_apply {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    korevaarQuad α δ₀ u x = 1 + ‖∇ u x‖ ^ 2 / δ₀ ^ 2 - α * ‖x‖ ^ 2 := by rw [korevaarQuad]

/-- Positive-part Korevaar cutoff `max (korevaarQuad α δ₀ u x) 0` on
`EuclideanSpace ℝ (Fin n)`. -/
public def korevaarCutoff {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := max (korevaarQuad α δ₀ u x) 0

/-- Function-level unfolding of `PaperLib.Analysis.PDE.MongeAmpere.korevaarCutoff`. -/
public theorem korevaarCutoff_def {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    korevaarCutoff α δ₀ u = fun x ↦ max (korevaarQuad α δ₀ u x) 0 := by
  funext x; rw [korevaarCutoff]

/-- Pointwise evaluation of `PaperLib.Analysis.PDE.MongeAmpere.korevaarCutoff`. -/
@[simp, grind =]
public theorem korevaarCutoff_apply {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    korevaarCutoff α δ₀ u x = max (korevaarQuad α δ₀ u x) 0 := by
  rw [korevaarCutoff]

/-- Nonnegativity of `korevaarCutoff`. -/
public theorem korevaarCutoff_nonneg {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ korevaarCutoff α δ₀ u x := le_max_right _ _

/-- At the origin `0`, `1 ≤ korevaarCutoff α δ₀ u 0` unconditionally. -/
public theorem one_le_korevaarCutoff_zero {n : ℕ} (α δ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    1 ≤ korevaarCutoff α δ₀ u 0 := by
  refine (?_ : 1 ≤ korevaarQuad α δ₀ u 0).trans (le_max_left _ _)
  rw [korevaarQuad_apply, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  linarith [div_nonneg (sq_nonneg ‖∇ u 0‖) (sq_nonneg δ₀)]

/-- Under `0 ≤ α`, `0 < δ₀`, `1 + M ^ 2 ≤ α * R ^ 2`, and `‖∇ u x‖ ≤ M * δ₀` on
`closedBall 0 R`, `korevaarCutoff α δ₀ u` vanishes on `sphere 0 R` and is bounded above by
`1 + M ^ 2` on `closedBall 0 R`. -/
public theorem korevaarCutoff_sphere_and_closedBall_bounds {n : ℕ} {α δ₀ R M : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hα : 0 ≤ α) (hδ₀ : 0 < δ₀)
    (hvanish : 1 + M ^ 2 ≤ α * R ^ 2)
    (hgrad : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖∇ u x‖ ≤ M * δ₀) :
    (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R, korevaarCutoff α δ₀ u x = 0) ∧
    (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      korevaarCutoff α δ₀ u x ≤ 1 + M ^ 2) := by
  have hgrad_div : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖∇ u x‖ ^ 2 / δ₀ ^ 2 ≤ M ^ 2 := fun x hx ↦ by
    rw [div_le_iff₀ (sq_pos_of_pos hδ₀)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hgrad x hx) 2]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hnorm : ‖x‖ = R := by simpa [mem_sphere_iff_norm] using hx
    rw [korevaarCutoff_apply, max_eq_right]
    rw [korevaarQuad_apply, hnorm]; linarith [hgrad_div x (sphere_subset_closedBall hx)]
  · rw [korevaarCutoff_apply, korevaarQuad_apply]
    have hquad_nonneg : 0 ≤ α * ‖x‖ ^ 2 := mul_nonneg hα (sq_nonneg ‖x‖)
    exact max_le (by linarith [hgrad_div x hx]) (by positivity)

/-- Interior maximizer of `korevaarCutoff α δ₀ u * V_bar` on `closedBall 0 R` for
`V_bar x = (maxRayleigh (W x)) ^ c`, positive quadratic cutoff value, spectral lower comparison
against the origin, and smooth directional `IsLocalMax` transfer. -/
public theorem exists_korevaar_interior_maximizer {n : ℕ} (hn : 1 ≤ n) {α δ₀ R M c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {W : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hα : 0 ≤ α) (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) (hc : 0 < c)
    (hvanish : 1 + M ^ 2 ≤ α * R ^ 2) (hΩ : IsOpen Ω)
    (hΩ_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ Ω)
    (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hW_cont : ContinuousOn W (closedBall (0 : EuclideanSpace ℝ (Fin n)) R))
    (hW_pd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, (W x).PosDef)
    (hgrad : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖∇ u x‖ ≤ M * δ₀) :
    let V_bar : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (maxRayleigh (W x)) ^ c
    ∃ x_max ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        korevaarCutoff α δ₀ u x * V_bar x ≤ korevaarCutoff α δ₀ u x_max * V_bar x_max) ∧
      0 < korevaarQuad α δ₀ u x_max ∧
      ((1 + M ^ 2)⁻¹) ^ c⁻¹ * maxRayleigh (W 0) ≤ maxRayleigh (W x_max) ∧
      ∀ e_max : EuclideanSpace ℝ (Fin n), ‖e_max‖ = 1 →
        dotProduct e_max.ofLp ((W x_max).mulVec e_max.ofLp) = maxRayleigh (W x_max) →
        IsLocalMax (fun x ↦ korevaarQuad α δ₀ u x *
          Real.exp (c * Real.log (dotProduct e_max.ofLp ((W x).mulVec e_max.ofLp)))) x_max := by
  intro V_bar
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := mem_closedBall_self hR
  have hgrad_cont : ContinuousOn (fun x ↦ ∇ u x) K :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      ((hu_c1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hΩ_sub)
  have hquad_cont : ContinuousOn (korevaarQuad α δ₀ u) K := by
    rw [korevaarQuad_def]
    exact (continuousOn_const.add ((hgrad_cont.norm.pow 2).div_const (δ₀ ^ 2))).sub
      (continuousOn_const.mul (continuousOn_id.norm.pow 2))
  have hV_cont : ContinuousOn V_bar K :=
    ContinuousOn.rpow_const (continuousOn_maxRayleigh hW_cont) fun x hx ↦
      Or.inl (maxRayleigh_pos hn (hW_pd x hx)).ne'
  obtain ⟨x_max, hx_max_K, hx_max_le⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMaxOn ⟨0, h0K⟩
      ((korevaarCutoff_def α δ₀ u ▸ hquad_cont.sup continuousOn_const).mul hV_cont)
  obtain ⟨hsphere_zero, hcut_upper⟩ :=
    korevaarCutoff_sphere_and_closedBall_bounds hα hδ₀ hvanish hgrad
  have hV0_pos : 0 < V_bar 0 := Real.rpow_pos_of_pos (maxRayleigh_pos hn (hW_pd 0 h0K)) c
  have hprod0_ge : V_bar 0 ≤ korevaarCutoff α δ₀ u 0 * V_bar 0 := by
    nlinarith [one_le_korevaarCutoff_zero α δ₀ u]
  have hprod_max_pos : 0 < korevaarCutoff α δ₀ u x_max * V_bar x_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hV0_pos hprod0_ge) (hx_max_le h0K)
  have hV_max_pos : 0 < V_bar x_max :=
    Real.rpow_pos_of_pos (maxRayleigh_pos hn (hW_pd x_max hx_max_K)) c
  have hcut_max_pos : 0 < korevaarCutoff α δ₀ u x_max := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (korevaarCutoff_nonneg α δ₀ u x_max), zero_mul] at hprod_max_pos
    exact lt_irrefl 0 hprod_max_pos
  have hquad_max_pos : 0 < korevaarQuad α δ₀ u x_max := by
    by_contra hle; push Not at hle
    rw [korevaarCutoff_apply, max_eq_right hle] at hcut_max_pos; exact lt_irrefl 0 hcut_max_pos
  have hx_max_ball : x_max ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    rcases (mem_closedBall.mp hx_max_K).lt_or_eq with hlt | heq
    · exact mem_ball.mpr hlt
    · exfalso; rw [hsphere_zero x_max (mem_sphere.mpr heq)] at hcut_max_pos
      exact lt_irrefl 0 hcut_max_pos
  have h1M_pos : 0 < 1 + M ^ 2 := by positivity
  have hV_ratio : (1 + M ^ 2)⁻¹ * V_bar 0 ≤ V_bar x_max := by
    rw [inv_mul_le_iff₀ h1M_pos]
    exact (hprod0_ge.trans (hx_max_le h0K)).trans
      (mul_le_mul_of_nonneg_right (hcut_upper x_max hx_max_K) hV_max_pos.le)
  have hrayleigh_ratio :
      ((1 + M ^ 2)⁻¹) ^ c⁻¹ * maxRayleigh (W 0) ≤ maxRayleigh (W x_max) := by
    have hrpow := Real.rpow_le_rpow (by positivity) hV_ratio (inv_nonneg.mpr hc.le)
    rw [Real.mul_rpow (inv_nonneg.mpr h1M_pos.le) (by positivity)] at hrpow
    have hrpow_cancel : ∀ r : ℝ, 0 ≤ r → (r ^ c) ^ c⁻¹ = r := fun r hr ↦ by
      rw [← Real.rpow_mul hr, mul_inv_cancel₀ hc.ne', Real.rpow_one]
    rwa [hrpow_cancel _ (maxRayleigh_pos hn (hW_pd 0 h0K)).le,
      hrpow_cancel _ (maxRayleigh_pos hn (hW_pd x_max hx_max_K)).le] at hrpow
  refine ⟨x_max, hx_max_ball, fun x hx ↦ hx_max_le hx, hquad_max_pos, hrayleigh_ratio, ?_⟩
  intro e_max he_norm he_eq
  let w₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ dotProduct e_max.ofLp ((W x).mulVec e_max.ofLp)
  let V_dir : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (c * Real.log (w₀ x))
  have hVdir_max : V_dir x_max = V_bar x_max := by
    dsimp only [V_dir, V_bar, w₀]
    rw [he_eq, Real.rpow_def_of_pos (maxRayleigh_pos hn (hW_pd x_max hx_max_K)), mul_comm]
  filter_upwards [isOpen_ball.mem_nhds hx_max_ball,
    (hquad_cont.continuousAt (closedBall_mem_nhds_of_mem hx_max_ball)).eventually
      (isOpen_Ioi.mem_nhds hquad_max_pos)] with x hx_ball hx_qpos
  have hxK : x ∈ K := ball_subset_closedBall hx_ball
  have he_ne : e_max.ofLp ≠ 0 := fun h0 ↦ by
    have he0 : e_max = 0 := WithLp.ofLp_injective 2 h0; rw [he0, norm_zero] at he_norm; linarith
  have hw₀_pos : 0 < w₀ x := by simpa [w₀, star_trivial] using (hW_pd x hxK).re_dotProduct_pos he_ne
  have hVdir_le : V_dir x ≤ V_bar x := by
    rw [show V_dir x = (w₀ x) ^ c by
      dsimp only [V_dir]; rw [Real.rpow_def_of_pos hw₀_pos, mul_comm]]
    exact Real.rpow_le_rpow hw₀_pos.le
      (dotProduct_mulVec_le_maxRayleigh_of_norm_eq_one (W x) he_norm) hc.le
  calc korevaarQuad α δ₀ u x * V_dir x
      = korevaarCutoff α δ₀ u x * V_dir x := by rw [korevaarCutoff_apply, max_eq_left hx_qpos.le]
    _ ≤ korevaarCutoff α δ₀ u x * V_bar x :=
        mul_le_mul_of_nonneg_left hVdir_le (korevaarCutoff_nonneg α δ₀ u x)
    _ ≤ korevaarCutoff α δ₀ u x_max * V_bar x_max := hx_max_le hxK
    _ = korevaarQuad α δ₀ u x_max * V_dir x_max := by
        rw [korevaarCutoff_apply, max_eq_left hquad_max_pos.le, hVdir_max]

/-- **Fermat–Hessian Product Inequality**: at a local maximum `x_max` of `η * V` with `η, V` `C²`
at `x_max`, `0 < η x_max ≤ M_η`, `0 < V x_max`, and positive-semidefinite symmetric `A`, a lower
bound `-K * V x_max` (`0 ≤ K`) on the `V`-bracket gives `∑ A_{ij} ∂_i ∂_j η ≤ M_η * K`. -/
public theorem fermat_hessian_product_inequality {n : ℕ}
    {η V : EuclideanSpace ℝ (Fin n) → ℝ} {x_max : EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} {M_η K : ℝ} (hA : A.PosSemidef)
    (hη_c2 : ContDiffAt ℝ 2 η x_max) (hV_c2 : ContDiffAt ℝ 2 V x_max)
    (hmax : IsLocalMax (fun x ↦ η x * V x) x_max)
    (hη_pos : 0 < η x_max) (hη_le : η x_max ≤ M_η) (hV_pos : 0 < V x_max) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
    V x_max * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ η) x_max (e i) (e j)) +
      η x_max * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ V) x_max (e i) (e j) -
        (2 / V x_max) * ∑ i, ∑ j, A i j * fderiv ℝ V x_max (e i) * fderiv ℝ V x_max (e j)) ≤ 0 ∧
    (0 ≤ K →
      -K * V x_max ≤ ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ V) x_max (e i) (e j) -
          (2 / V x_max) * ∑ i, ∑ j, A i j * fderiv ℝ V x_max (e i) * fderiv ℝ V x_max (e j) →
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ η) x_max (e i) (e j) ≤ M_η * K) := by
  intro e
  have hA_quad : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ := fun ξ ↦ by
    rw [Matrix.toQuadraticForm'_apply]; simpa [star_trivial] using hA.re_dotProduct_nonneg ξ.ofLp
  have hnonpos : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (η * V)) x_max (e i) (e j) ≤ 0 :=
    TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hA_quad (hη_c2.mul hV_c2) hmax
  have hV_ne : V x_max ≠ 0 := hV_pos.ne'
  have hcrit : ∀ i : Fin n,
      fderiv ℝ η x_max (e i) = -(η x_max / V x_max) * fderiv ℝ V x_max (e i) := fun i ↦ by
    have hi := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e i))
      ((((hη_c2.differentiableAt (by norm_num)).hasFDerivAt).mul
        ((hV_c2.differentiableAt (by norm_num)).hasFDerivAt)).fderiv.symm.trans hmax.fderiv_eq_zero)
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hi; field_simp [hV_ne]; linarith
  have hexp : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (η * V)) x_max (e i) (e j) =
      V x_max * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ η) x_max (e i) (e j)) +
        η x_max * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ V) x_max (e i) (e j) -
          (2 / V x_max) * ∑ i, ∑ j, A i j * fderiv ℝ V x_max (e i) * fderiv ℝ V x_max (e j)) := by
    have hterm : ∀ i j : Fin n,
        A i j * fderiv ℝ (fderiv ℝ (η * V)) x_max (e i) (e j) =
          V x_max * (A i j * fderiv ℝ (fderiv ℝ η) x_max (e i) (e j)) +
            η x_max * (A i j * fderiv ℝ (fderiv ℝ V) x_max (e i) (e j) -
              (2 / V x_max) * (A i j * fderiv ℝ V x_max (e i) * fderiv ℝ V x_max (e j))) :=
      fun i j ↦ by
        rw [TauCeti.fderiv_fderiv_mul_apply hη_c2 hV_c2 (e i) (e j), hcrit i, hcrit j]
        field_simp [hV_ne]; ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  refine ⟨hexp ▸ hnonpos, fun hK hbracket ↦ ?_⟩
  have h1 : V x_max * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ η) x_max (e i) (e j)) ≤
      V x_max * (η x_max * K) := by
    linarith [hexp ▸ hnonpos, mul_le_mul_of_nonneg_left hbracket hη_pos.le]
  exact (le_of_mul_le_mul_left h1 hV_pos).trans (mul_le_mul_of_nonneg_right hη_le hK)

/-- **Logarithmic Power Identity**: for `b(x) = Real.log (w₀ x)` and `V(x) = Real.exp (c * b x)`
with `w₀` `C²` at `x_max` and `0 < w₀ x_max`,
`∑ A_{ij} ∂_i ∂_j V - (2 / V) ∑ A_{ij} ∂_i V ∂_j V` equals
`c * V * (∑ A_{ij} ∂_i ∂_j b - c ∑ A_{ij} ∂_i b ∂_j b)`. -/
public theorem korevaar_logarithmic_power_identity {n : ℕ}
    {w₀ : EuclideanSpace ℝ (Fin n) → ℝ} {x_max : EuclideanSpace ℝ (Fin n)}
    (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hw₀_c2 : ContDiffAt ℝ 2 w₀ x_max) (hw₀_pos : 0 < w₀ x_max) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
    let b : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (w₀ x)
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (c * b x)
    ContDiffAt ℝ 2 b x_max ∧ ContDiffAt ℝ 2 V x_max ∧
    (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ V) x_max (e i) (e j) -
        (2 / V x_max) * ∑ i, ∑ j, A i j * fderiv ℝ V x_max (e i) * fderiv ℝ V x_max (e j) =
      c * V x_max * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ b) x_max (e i) (e j) -
        c * ∑ i, ∑ j, A i j * fderiv ℝ b x_max (e i) * fderiv ℝ b x_max (e j))) ∧
    (∀ i j : Fin n,
      fderiv ℝ b x_max (e i) = (w₀ x_max)⁻¹ * fderiv ℝ w₀ x_max (e i) ∧
      fderiv ℝ (fderiv ℝ b) x_max (e i) (e j) =
        (w₀ x_max)⁻¹ * fderiv ℝ (fderiv ℝ w₀) x_max (e i) (e j) -
          (w₀ x_max)⁻¹ ^ 2 * fderiv ℝ w₀ x_max (e i) * fderiv ℝ w₀ x_max (e j)) := by
  intro e b V
  have hb_c2 : ContDiffAt ℝ 2 b x_max := hw₀_c2.log hw₀_pos.ne'
  let φ_exp : ℝ → ℝ := fun t ↦ Real.exp (c * t)
  have hφ_c2 : ContDiff ℝ 2 φ_exp :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hV_c2 : ContDiffAt ℝ 2 V x_max := hφ_c2.contDiffAt.comp x_max hb_c2
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ_exp (c * Real.exp (c * t)) t := fun t ↦ by
    simpa [φ_exp, mul_comm] using ((hasDerivAt_id t).const_mul c).exp
  have hφ_deriv1 : deriv φ_exp = fun t ↦ c * Real.exp (c * t) := funext fun t ↦ (hφ_d1 t).deriv
  have hφ_deriv2 : ∀ t : ℝ, iteratedDeriv 2 φ_exp t = c ^ 2 * Real.exp (c * t) := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hφ_deriv1]
    have hd2 := (hφ_d1 t).const_mul c; rw [← mul_assoc, ← sq] at hd2; exact hd2.deriv
  have hV_d1 : ∀ i : Fin n, fderiv ℝ V x_max (e i) = c * V x_max * fderiv ℝ b x_max (e i) :=
    fun i ↦ by
      change fderiv ℝ (φ_exp ∘ b) x_max (e i) = _
      rw [((hφ_d1 (b x_max)).comp_hasFDerivAt x_max
        (hb_c2.differentiableAt (by norm_num)).hasFDerivAt).fderiv, smul_apply, smul_eq_mul]
  have hV_d2 : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ V) x_max (e i) (e j) =
      c ^ 2 * V x_max * fderiv ℝ b x_max (e i) * fderiv ℝ b x_max (e j) +
        c * V x_max * fderiv ℝ (fderiv ℝ b) x_max (e i) (e j) := fun i j ↦ by
    change fderiv ℝ (fderiv ℝ (φ_exp ∘ b)) x_max (e i) (e j) = _
    rw [TauCeti.fderiv_fderiv_scalar_comp_apply hφ_c2.contDiffAt hb_c2 (e i) (e j),
      hφ_deriv2 (b x_max), hφ_deriv1]
    change _ = c ^ 2 * Real.exp (c * b x_max) * _ * _ + c * Real.exp (c * b x_max) * _
    simp only [smul_eq_mul]; ring
  have hV_ne : V x_max ≠ 0 := (Real.exp_pos _).ne'
  have hterm : ∀ i j : Fin n,
      A i j * fderiv ℝ (fderiv ℝ V) x_max (e i) (e j) -
        (2 / V x_max) * (A i j * fderiv ℝ V x_max (e i) * fderiv ℝ V x_max (e j)) =
      c * V x_max * (A i j * fderiv ℝ (fderiv ℝ b) x_max (e i) (e j) -
        c * (A i j * fderiv ℝ b x_max (e i) * fderiv ℝ b x_max (e j))) := fun i j ↦ by
    rw [hV_d2 i j, hV_d1 i, hV_d1 j]; field_simp [hV_ne]; ring
  refine ⟨hb_c2, hV_c2, by simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← hterm],
    fun i j ↦ ?_⟩
  have hdw₀ := (hw₀_c2.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨by
    change fderiv ℝ (Real.log ∘ w₀) x_max (e i) = _
    rw [((Real.hasDerivAt_log hw₀_pos.ne').comp_hasFDerivAt x_max hdw₀).fderiv,
      smul_apply, smul_eq_mul], ?_⟩
  have hlog_d2 : iteratedDeriv 2 Real.log (w₀ x_max) = -((w₀ x_max) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']
    exact (hasDerivAt_inv hw₀_pos.ne').deriv
  change fderiv ℝ (fderiv ℝ (Real.log ∘ w₀)) x_max (e i) (e j) = _
  rw [TauCeti.fderiv_fderiv_scalar_comp_apply (Real.contDiffAt_log.mpr hw₀_pos.ne') hw₀_c2
    (e i) (e j), hlog_d2, Real.deriv_log, inv_pow]
  simp only [smul_eq_mul]; ring

end KorevaarProductMax

/-! ### Section 3: Third-order tensor trace absorption and cutoff elliptic lower bound -/

section ThirdOrderAndCutoffLower

/-- **Third-Order Tensor Trace Absorption**: for `1 ≤ n` and `c_n = 1 / (11 * n)`,
`(1 + c_n) * ((1 + c_n) / (1 - c_n)) + 2 * c_n ≤ 1 + 1 / (2 * n)`, and for any tensor
`h : Fin n → Fin n → Fin n → ℝ` symmetric in its first two indices satisfying the commutator-flip
bound `(h 0 0 i)² ≤ K₁ + ((1 + c_n) / (1 - c_n)) * (h i 0 0)²` and trace bound
`|∑ k, h k k 0| ≤ R_tr`, the third-order quadratic form is bounded below by
`-(n : ℝ) * (1 + c_n) * K₁ - (1 / (n : ℝ)) * R_tr ^ 2`. -/
public theorem korevaar_third_order_trace_absorption {n : ℕ} (hn : 1 ≤ n)
    (h : Fin n → Fin n → Fin n → ℝ) (hsym : ∀ i j k : Fin n, h i j k = h j i k) {K₁ R_tr : ℝ}
    (hcomm : ∀ i : Fin n, (h ⟨0, hn⟩ ⟨0, hn⟩ i) ^ 2 ≤
      K₁ + ((1 + 1 / (11 * (n : ℝ))) / (1 - 1 / (11 * (n : ℝ)))) * (h i ⟨0, hn⟩ ⟨0, hn⟩) ^ 2)
    (htr : |∑ k : Fin n, h k k ⟨0, hn⟩| ≤ R_tr) :
    let c_n : ℝ := 1 / (11 * (n : ℝ))
    let i₀ : Fin n := ⟨0, hn⟩
    (1 + c_n) * ((1 + c_n) / (1 - c_n)) + 2 * c_n ≤ 1 + 1 / (2 * (n : ℝ)) ∧
    -(n : ℝ) * (1 + c_n) * K₁ - (1 / (n : ℝ)) * R_tr ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 -
        2 * c_n * ∑ k : Fin n, (h k i₀ i₀) ^ 2 - (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2 := by
  classical
  intro c_n i₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c_n := by dsimp only [c_n]; positivity
  have hc_lt : c_n < 1 := by dsimp only [c_n]; rw [div_lt_one (by positivity)]; linarith
  have hsub_pos : 0 < 1 - c_n := sub_pos.mpr hc_lt
  have hcoef : (1 + c_n) * ((1 + c_n) / (1 - c_n)) + 2 * c_n ≤ 1 + 1 / (2 * (n : ℝ)) := by
    have hc_le : (1 + c_n) ^ 2 + 2 * c_n * (1 - c_n) ≤ (1 + 1 / (2 * (n : ℝ))) * (1 - c_n) := by
      nlinarith [one_div_mul_cancel (by positivity : (11 * (n : ℝ)) ≠ 0),
        one_div_mul_cancel (by positivity : (2 * (n : ℝ)) ≠ 0)]
    have hdiv := (div_le_iff₀ hsub_pos).mpr hc_le
    rwa [add_div, mul_div_cancel_right₀ _ hsub_pos.ne', sq, mul_div_assoc] at hdiv
  refine ⟨hcoef, ?_⟩
  have hsum_comm : (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2 ≤
      (n : ℝ) * (1 + c_n) * K₁ +
        ((1 + c_n) * ((1 + c_n) / (1 - c_n))) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcomm i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + c_n)]
  have hstep1 : ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 -
      (1 + 1 / (2 * (n : ℝ))) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 - (n : ℝ) * (1 + c_n) * K₁ ≤
      ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 -
        2 * c_n * ∑ k : Fin n, (h k i₀ i₀) ^ 2 - (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2 := by
    have hnn : 0 ≤ ∑ k : Fin n, (h k i₀ i₀) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith [mul_le_mul_of_nonneg_right hcoef hnn]
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f i₀ + ∑ i ∈ S, f i := fun f ↦
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have hdouble_ge : -(1 / (2 * (n : ℝ))) * (h i₀ i₀ i₀) ^ 2 + ∑ i ∈ S, (h i i i₀) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 -
        (1 + 1 / (2 * (n : ℝ))) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
    have hd1 : ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 =
        (h i₀ i₀ i₀) ^ 2 + 2 * (∑ k ∈ S, (h k i₀ i₀) ^ 2) + ∑ i ∈ S, ∑ j ∈ S, (h i j i₀) ^ 2 := by
      rw [hsplit, hsplit (fun j ↦ (h i₀ j i₀) ^ 2),
        Finset.sum_congr rfl fun k _ ↦ by rw [hsym i₀ k i₀],
        Finset.sum_congr rfl fun i _ ↦ hsplit (fun j ↦ (h i j i₀) ^ 2), Finset.sum_add_distrib]
      ring
    have hdiag_S : ∑ i ∈ S, (h i i i₀) ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, (h i j i₀) ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ Finset.single_le_sum (fun j _ ↦ sq_nonneg (h i j i₀)) hi
    have hcoef_S : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith : (2 : ℝ) ≤ 2 * n)]
    have hoff_nn : 0 ≤ (1 - 1 / (2 * (n : ℝ))) * ∑ k ∈ S, (h k i₀ i₀) ^ 2 :=
      mul_nonneg hcoef_S (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hd1, hsplit (fun k ↦ (h k i₀ i₀) ^ 2)]; linarith
  let T : ℝ := ∑ k : Fin n, h k k i₀
  have hCS_S : (∑ k ∈ S, h k k i₀) ^ 2 ≤ ((n : ℝ) - 1) * ∑ k ∈ S, (h k k i₀) ^ 2 := by
    have h1 : (∑ k ∈ S, h k k i₀) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, (h k k i₀) ^ 2 := by
      simpa [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun k ↦ h k k i₀)
    rwa [show S.card = n - 1 by simp [S, Finset.card_erase_of_mem], Nat.cast_sub hn,
      Nat.cast_one] at h1
  have hh0_sq : (h i₀ i₀ i₀) ^ 2 ≤ 2 * R_tr ^ 2 + 2 * (n : ℝ) * ∑ k ∈ S, (h k k i₀) ^ 2 := by
    have hT_sq_le : T ^ 2 ≤ R_tr ^ 2 := sq_abs T ▸ pow_le_pow_left₀ (abs_nonneg T) htr 2
    have hsum_nn : 0 ≤ ∑ k ∈ S, (h k k i₀) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [show h i₀ i₀ i₀ = T - ∑ k ∈ S, h k k i₀ by linarith [hsplit (fun k ↦ h k k i₀)]]
    nlinarith [sq_nonneg (T + ∑ k ∈ S, h k k i₀)]
  have hmul := mul_le_mul_of_nonneg_left hh0_sq (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
  have hrew : (1 / (2 * (n : ℝ))) * (2 * R_tr ^ 2 + 2 * (n : ℝ) * ∑ k ∈ S, (h k k i₀) ^ 2) =
      (1 / (n : ℝ)) * R_tr ^ 2 + ∑ k ∈ S, (h k k i₀) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
  linarith

/-- Exact second-derivative identity and elliptic lower bound for `korevaarQuad α δ₀ u` at a
point `x_max` where `W` is diagonal with top eigenvalue `w₁₁ = W ⟨0, hn⟩ ⟨0, hn⟩ ≥ 4 * n * M_c2`
and `‖∇ u x_max‖ ≤ M * δ₀`. -/
public theorem korevaarQuad_elliptic_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {α δ₀ M M_c2 R_third : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_max : EuclideanSpace ℝ (Fin n)} {W C_xx : Matrix (Fin n) (Fin n) ℝ}
    (hδ₀ : 0 < δ₀) (hR : 0 ≤ R_third) (hu_c3 : ContDiffAt ℝ 3 u x_max) (hW_pd : W.PosDef)
    (hW_diag : ∀ i j : Fin n, i ≠ j → W i j = 0)
    (hW_decomp : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ u) x_max (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        W i j - C_xx i j)
    (hC_bound : ∀ i j : Fin n, |C_xx i j| ≤ M_c2)
    (hw11_ge : 4 * (n : ℝ) * M_c2 ≤ W ⟨0, hn⟩ ⟨0, hn⟩)
    (hgrad_at : ‖∇ u x_max‖ ≤ M * δ₀)
    (hthird_at : ∀ k : Fin n,
      |∑ i : Fin n, (W i i)⁻¹ *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1))) x_max
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| ≤ R_third) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
    let w₁₁ : ℝ := W ⟨0, hn⟩ ⟨0, hn⟩
    ContDiffAt ℝ 2 (korevaarQuad α δ₀ u) x_max ∧
    w₁₁ / (2 * δ₀ ^ 2) - (2 * α) * (∑ i : Fin n, (W i i)⁻¹) -
        (2 * M ^ 2 * (n : ℝ) * R_third ^ 2) / w₁₁ ≤
      ∑ i : Fin n, (W i i)⁻¹ * fderiv ℝ (fderiv ℝ (korevaarQuad α δ₀ u)) x_max (e i) (e i) := by
  intro e w₁₁
  have hWi_pos : ∀ i : Fin n, 0 < W i i := fun i ↦ by
    simpa [star_trivial, Matrix.mulVec_single_one, dotProduct_single_one] using
      hW_pd.re_dotProduct_pos (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : ℝ) ≠ 0) :
        (Pi.single i 1 : Fin n → ℝ) ≠ 0)
  have hw11_pos : 0 < w₁₁ := hWi_pos ⟨0, hn⟩
  have hnorm_grad_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖∇ u y‖ ^ 2 = ∑ k : Fin n, (fderiv ℝ u y (e k)) ^ 2 := fun y ↦ by
    have hin : (∇ u y).ofLp ⬝ᵥ (∇ u y).ofLp = ‖∇ u y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [show ‖∇ u y‖ ^ 2 = ∑ k : Fin n, (∇ u y k) ^ 2 by simpa [dotProduct, sq] using hin.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]; simp
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ k : Fin n, (fderiv ℝ u y (e k)) ^ 2
  have hquad_eq : korevaarQuad α δ₀ u = fun y ↦ 1 + ((δ₀ ^ 2)⁻¹ * G y - α * ‖y‖ ^ 2) := by
    funext y; rw [korevaarQuad_apply, hnorm_grad_eq y]; dsimp only [G]; ring
  have hfk_c2 : ∀ k : Fin n, ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (e k)) x_max := fun k ↦
    (hu_c3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hG_c2 : ContDiffAt ℝ 2 G x_max := ContDiffAt.sum fun k _ ↦ (hfk_c2 k).pow 2
  refine ⟨hquad_eq ▸ contDiffAt_const.add
    ((contDiffAt_const.mul hG_c2).sub (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)), ?_⟩
  have hquad_d2 : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ (korevaarQuad α δ₀ u)) x_max (e i) (e i) =
        (2 / δ₀ ^ 2) * (∑ k : Fin n, (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2) +
          (2 / δ₀ ^ 2) * (∑ k : Fin n, fderiv ℝ u x_max (e k) *
            fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)) -
          2 * α := fun i ↦ by
    have hG_d2 : fderiv ℝ (fderiv ℝ G) x_max (e i) (e i) =
        ∑ k : Fin n, (2 * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2 +
          2 * fderiv ℝ u x_max (e k) *
            fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)) := by
      have hev1 : fderiv ℝ G =ᶠ[𝓝 x_max]
          fun y ↦ ∑ k : Fin n, fderiv ℝ (fun z ↦ (fderiv ℝ u z (e k)) ^ 2) y := by
        filter_upwards [Filter.eventually_all.mpr fun k ↦
          (((hfk_c2 k).pow 2).eventually (by norm_num)).mono fun _ hy ↦
            hy.differentiableAt two_ne_zero] with y hy using fderiv_fun_sum fun k _ ↦ hy k
      rw [hev1.fderiv_eq, fderiv_fun_sum (u := Finset.univ) (x := x_max) fun k _ ↦
        ((((hfk_c2 k).pow 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
      simp only [sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfk_d1 : fderiv ℝ (fun y ↦ fderiv ℝ u y (e k)) x_max (e i) =
          fderiv ℝ (fderiv ℝ u) x_max (e i) (e k) :=
        congrArg (fun L ↦ L (e i))
          (((hu_c3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (e k)).fderiv)
      rw [show (fun y ↦ (fderiv ℝ u y (e k)) ^ 2) =
          (fun y ↦ fderiv ℝ u y (e k)) * (fun y ↦ fderiv ℝ u y (e k)) from funext fun _ ↦ sq _,
        TauCeti.fderiv_fderiv_mul_apply (hfk_c2 k) (hfk_c2 k) (e i) (e i), hfk_d1]; ring
    let H : EuclideanSpace ℝ (Fin n) → ℝ := (δ₀ ^ 2)⁻¹ • G - α • fun y ↦ ‖y‖ ^ 2
    have hquad_H : korevaarQuad α δ₀ u = fun y ↦ H y + 1 := by
      funext y; rw [hquad_eq]; simp [H, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_comm]
    have hev_sub : fderiv ℝ H =ᶠ[𝓝 x_max]
        ((δ₀ ^ 2)⁻¹ • fderiv ℝ G -
          α • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)) := by
      filter_upwards [((hG_c2.eventually (by norm_num)).mono fun _ hy ↦
        hy.differentiableAt two_ne_zero)] with y hyG
      have hyN := ((contDiff_norm_sq ℝ).contDiffAt (x := y)).differentiableAt two_ne_zero
      dsimp only [H, Pi.sub_apply, Pi.smul_apply]
      rw [fderiv_sub (hyG.const_smul _) (hyN.const_smul _),
        fderiv_const_smul hyG, fderiv_const_smul hyN]
    have hd_sub := (((hG_c2.hasFDerivAt_fderiv le_rfl).const_smul (δ₀ ^ 2)⁻¹).sub
      (((contDiff_norm_sq ℝ).contDiffAt.hasFDerivAt_fderiv le_rfl).const_smul α)).fderiv
    have hnorm_d2 : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)) x_max
        (e i) (e i) = 2 := by rw [TauCeti.fderiv_fderiv_norm_sq_apply]; simp [e]
    rw [hquad_H, show fderiv ℝ (fun y ↦ H y + 1) = fderiv ℝ H from
      funext fun _ ↦ fderiv_add_const (1 : ℝ), hev_sub.fderiv_eq, hd_sub]
    simp only [sub_apply, smul_apply, smul_eq_mul, hG_d2, hnorm_d2, Finset.sum_add_distrib]
    have hp : ∑ x : Fin n, 2 * fderiv ℝ u x_max (e x) *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e x))) x_max (e i) (e i) =
        2 * ∑ x : Fin n, fderiv ℝ u x_max (e x) *
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e x))) x_max (e i) (e i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← Finset.mul_sum, hp]; ring
  have hsum_quad :
      ∑ i : Fin n, (W i i)⁻¹ * fderiv ℝ (fderiv ℝ (korevaarQuad α δ₀ u)) x_max (e i) (e i) =
        (2 / δ₀ ^ 2) * (∑ i : Fin n, ∑ k : Fin n,
            (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2) +
          (2 / δ₀ ^ 2) * (∑ k : Fin n, fderiv ℝ u x_max (e k) *
            (∑ i : Fin n, (W i i)⁻¹ *
              fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i))) -
          (2 * α) * ∑ i : Fin n, (W i i)⁻¹ := by
    simp only [hquad_d2]
    have h1 : ∀ i : Fin n,
        (W i i)⁻¹ * ((2 / δ₀ ^ 2) * (∑ k : Fin n, (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2) +
          (2 / δ₀ ^ 2) * (∑ k : Fin n, fderiv ℝ u x_max (e k) *
            fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)) - 2 * α) =
        (2 / δ₀ ^ 2) * (∑ k : Fin n, (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2) +
          (2 / δ₀ ^ 2) * (∑ k : Fin n, fderiv ℝ u x_max (e k) *
            ((W i i)⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i))) -
          (2 * α) * (W i i)⁻¹ := fun i ↦ by
      have hp1 : (W i i)⁻¹ * ((2 / δ₀ ^ 2) *
          ∑ k : Fin n, (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2) = (2 / δ₀ ^ 2) *
          ∑ k : Fin n, (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2 := by
        rw [← mul_assoc, mul_comm (W i i)⁻¹, mul_assoc, Finset.mul_sum]
      have hp2 : (W i i)⁻¹ * ((2 / δ₀ ^ 2) * ∑ k : Fin n, fderiv ℝ u x_max (e k) *
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)) =
          (2 / δ₀ ^ 2) * ∑ k : Fin n, fderiv ℝ u x_max (e k) *
            ((W i i)⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)) := by
        rw [← mul_assoc, mul_comm (W i i)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hhess_lower :
      w₁₁ / 2 ≤ ∑ i : Fin n, ∑ k : Fin n,
        (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2 := by
    have hexpand : ∀ i : Fin n,
        ∑ k : Fin n, (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2 =
          W i i - 2 * C_xx i i + ∑ k : Fin n, (W i i)⁻¹ * (C_xx i k) ^ 2 := fun i ↦ by
      have hsplit : ∀ k : Fin n,
          (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2 =
            (if k = i then W i i - 2 * C_xx i i else 0) + (W i i)⁻¹ * (C_xx i k) ^ 2 := fun k ↦ by
        rw [hW_decomp i k]
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte]; have hne := (hWi_pos k).ne'; field_simp [hne]; ring
        · simp [hki, hW_diag i k (Ne.symm hki)]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_exp : ∑ i : Fin n, ∑ k : Fin n,
        (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2 =
        (∑ i : Fin n, W i i) - 2 * (∑ i : Fin n, C_xx i i) +
          ∑ i : Fin n, ∑ k : Fin n, (W i i)⁻¹ * (C_xx i k) ^ 2 := by
      simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_exp]
    have hW_sum_ge : w₁₁ ≤ ∑ i : Fin n, W i i :=
      Finset.single_le_sum (fun i _ ↦ (hWi_pos i).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    have hC_sum_le : ∑ i : Fin n, C_xx i i ≤ (n : ℝ) * M_c2 :=
      ((Finset.sum_le_sum fun i _ ↦ le_abs_self (C_xx i i)).trans
        (Finset.sum_le_sum fun i _ ↦ hC_bound i i)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
    have hCsq_nn : 0 ≤ ∑ x : Fin n, ∑ k : Fin n, (W x x)⁻¹ * (C_xx x k) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (hWi_pos i).le) (sq_nonneg _)
    have hw11_ge' : 4 * (n : ℝ) * M_c2 ≤ w₁₁ := hw11_ge
    linarith
  let D_term : ℝ := ∑ k : Fin n, fderiv ℝ u x_max (e k) *
    (∑ i : Fin n, (W i i)⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i))
  have hD_abs : |D_term| ≤ M * δ₀ * Real.sqrt (n : ℝ) * R_third := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k : Fin n ↦ |fderiv ℝ u x_max (e k)|)
      (fun k : Fin n ↦ |∑ i : Fin n, (W i i)⁻¹ *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)|)
    have h1 : Real.sqrt (∑ k : Fin n, |fderiv ℝ u x_max (e k)| ^ 2) = ‖∇ u x_max‖ := by
      simp only [sq_abs, ← hnorm_grad_eq x_max, Real.sqrt_sq (norm_nonneg _)]
    have h2 : Real.sqrt (∑ k : Fin n, |∑ i : Fin n, (W i i)⁻¹ *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)| ^ 2) ≤
        Real.sqrt (n : ℝ) * R_third := by
      have hsum_le : ∑ k : Fin n, |∑ i : Fin n, (W i i)⁻¹ *
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)| ^ 2 ≤
          (n : ℝ) * R_third ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hthird_at k) 2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      exact (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hR])
    calc |D_term| ≤ ∑ k : Fin n, |fderiv ℝ u x_max (e k)| *
            |∑ i : Fin n, (W i i)⁻¹ *
              fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e k))) x_max (e i) (e i)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
      _ ≤ ‖∇ u x_max‖ * (Real.sqrt (n : ℝ) * R_third) :=
          h1 ▸ hcs.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      _ ≤ M * δ₀ * Real.sqrt (n : ℝ) * R_third := by
          linarith [mul_le_mul_of_nonneg_right hgrad_at (mul_nonneg (Real.sqrt_nonneg n) hR)]
  have hyoung : -(w₁₁ / (2 * δ₀ ^ 2)) - (2 * M ^ 2 * (n : ℝ) * R_third ^ 2) / w₁₁ ≤
      (2 / δ₀ ^ 2) * D_term := by
    let Y : ℝ := M * Real.sqrt (n : ℝ) * R_third
    have hY_sq : Y ^ 2 = M ^ 2 * (n : ℝ) * R_third ^ 2 := by
      dsimp only [Y]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have h1 : -(2 * Y / δ₀) ≤ (2 / δ₀ ^ 2) * D_term := by
      have hmul := mul_le_mul_of_nonneg_left
        (show -(δ₀ * Y) ≤ D_term by dsimp only [Y]; linarith [(abs_le.mp hD_abs).1])
        (by positivity : 0 ≤ 2 / δ₀ ^ 2)
      have hδ0 := hδ₀.ne'; linarith [show (2 / δ₀ ^ 2) * -(δ₀ * Y) = -(2 * Y / δ₀) by
        field_simp [hδ0]]
    have hident_y : (w₁₁ / δ₀ - 2 * Y) ^ 2 / (2 * w₁₁) =
        w₁₁ / (2 * δ₀ ^ 2) - 2 * Y / δ₀ + (2 * Y ^ 2) / w₁₁ := by
      have hδ0 := hδ₀.ne'; have hw0 := hw11_pos.ne'; field_simp [hδ0, hw0]; ring
    linarith [div_nonneg (sq_nonneg (w₁₁ / δ₀ - 2 * Y)) (by positivity : 0 ≤ 2 * w₁₁),
      show (2 * Y ^ 2) / w₁₁ = (2 * M ^ 2 * (n : ℝ) * R_third ^ 2) / w₁₁ by rw [hY_sq]; ring]
  rw [hsum_quad]
  change _ ≤ (2 / δ₀ ^ 2) * (∑ i : Fin n, ∑ k : Fin n,
      (W i i)⁻¹ * (fderiv ℝ (fderiv ℝ u) x_max (e i) (e k)) ^ 2) +
    (2 / δ₀ ^ 2) * D_term - (2 * α) * ∑ i : Fin n, (W i i)⁻¹
  linarith [mul_le_mul_of_nonneg_left hhess_lower (by positivity : 0 ≤ 2 / δ₀ ^ 2),
    show (2 / δ₀ ^ 2) * (w₁₁ / 2) = w₁₁ / δ₀ ^ 2 by ring,
    show w₁₁ / δ₀ ^ 2 - w₁₁ / (2 * δ₀ ^ 2) = w₁₁ / (2 * δ₀ ^ 2) by ring]

end ThirdOrderAndCutoffLower

/-! ### Section 4: Optimal-transport Kim–McCann Hessian and ball Korevaar dichotomy -/

section ChartDichotomy

/-- Optimal-transport Kim–McCann Hessian matrix
`W(x)_{ij} = ∂_i ∂_j u(x) + ∂_{x_i} ∂_{x_j} c(x, T x)` on `EuclideanSpace ℝ (Fin n)`. -/
public def otKimMcCannHessian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)

/-- Function-level unfolding of `PaperLib.Analysis.PDE.MongeAmpere.otKimMcCannHessian`. -/
public theorem otKimMcCannHessian_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    otKimMcCannHessian u c T x = fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by ext i j; rw [otKimMcCannHessian]

/-- Entrywise evaluation of `PaperLib.Analysis.PDE.MongeAmpere.otKimMcCannHessian`. -/
@[simp, grind =]
public theorem otKimMcCannHessian_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    otKimMcCannHessian u c T x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by rw [otKimMcCannHessian]

/-- Mixed source-target Hessian matrix `(D_{x,y} c(x, y))_{i,s} = ∂_{y_s} ∂_{x_i} c(x, y)` on
`EuclideanSpace ℝ (Fin n)`. -/
public def otMixedHessian {n : ℕ} (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i s ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ c (z, w)) x (EuclideanSpace.single i 1))
    y (EuclideanSpace.single s 1)

/-- Function-level unfolding of `PaperLib.Analysis.PDE.MongeAmpere.otMixedHessian`. -/
public theorem otMixedHessian_def {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    otMixedHessian c x y = fun i s ↦
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ c (z, w)) x (EuclideanSpace.single i 1))
        y (EuclideanSpace.single s 1) := by ext i s; rw [otMixedHessian]

/-- Entrywise evaluation of `PaperLib.Analysis.PDE.MongeAmpere.otMixedHessian`. -/
@[simp, grind =]
public theorem otMixedHessian_apply {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i s : Fin n) :
    otMixedHessian c x y i s =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ c (z, w)) x (EuclideanSpace.single i 1))
        y (EuclideanSpace.single s 1) := by rw [otMixedHessian]

open scoped Matrix.Norms.Operator in
/-- First and second directional derivatives of `x ↦ Real.log (A x).det` at `x₀` for an entrywise
`C²` matrix field `A` satisfying `0 < (A x₀).det`. -/
public theorem fderiv_and_fderiv_fderiv_log_det {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀) (hdet : 0 < (A x₀).det) :
    let d1A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
      fun x v i j ↦ fderiv ℝ (fun y ↦ A y i j) x v
    let d2A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
      fun v i j ↦ fderiv ℝ (fderiv ℝ (fun y ↦ A y i j)) x₀ v v
    (∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun x ↦ Real.log (A x).det) x₀ v =
      ∑ i : Fin n, ∑ j : Fin n, (A x₀)⁻¹ i j * d1A x₀ v j i) ∧
    (∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (A x).det)) x₀ v v =
      (∑ i : Fin n, ∑ j : Fin n, (A x₀)⁻¹ i j * d2A v j i) -
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (A x₀)⁻¹ i a * d1A x₀ v a b * (A x₀)⁻¹ b j * d1A x₀ v j i) := by
  classical
  intro d1A d2A
  have hdet_pos_ev : ∀ᶠ x in 𝓝 x₀, 0 < (A x).det :=
    (Matrix.differentiable_det.continuous.continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hA i j).continuousAt)).eventually
      (isOpen_Ioi.mem_nhds hdet)
  have hA_diff_ev : ∀ᶠ x in 𝓝 x₀, ∀ i j : Fin n, DifferentiableAt ℝ (fun y ↦ A y i j) x := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    exact ((hA i j).eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt two_ne_zero
  let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }
  have hd_logdet : ∀ x : EuclideanSpace ℝ (Fin n), 0 < (A x).det →
      (∀ i j : Fin n, DifferentiableAt ℝ (fun y ↦ A y i j) x) → ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (fun y ↦ Real.log (A y).det) x v =
          ∑ i : Fin n, ∑ j : Fin n, (A x)⁻¹ i j * d1A x v j i := fun x hx_pos hx_diff v ↦ by
    let D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → Fin n → ℝ :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun y ↦ A y i j) x
    have hD : HasFDerivAt (fun y i j ↦ A y i j) D x :=
      hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hx_diff i j).hasFDerivAt
    have hlog : HasFDerivAt (Real.log ∘ fun y ↦ (A y).det)
        ((A x).det⁻¹ • ((fderiv ℝ Matrix.det (A x)).comp (rowsToMatrix.comp D))) x :=
      (Real.hasDerivAt_log hx_pos.ne').comp_hasFDerivAt x
        ((Matrix.differentiable_det (A x)).hasFDerivAt.comp x (rowsToMatrix.hasFDerivAt.comp x hD))
    change fderiv ℝ (Real.log ∘ fun y ↦ (A y).det) x v = _
    have hv := congrArg (fun L ↦ L v) hlog.fderiv
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at hv
    have hDv : rowsToMatrix (D v) = d1A x v := by ext i j; rfl
    rw [hv, hDv, Matrix.fderiv_det_apply (isUnit_iff_ne_zero.mpr hx_pos.ne'),
      inv_mul_cancel_left₀ hx_pos.ne', Matrix.trace]
    simp [Matrix.diag_apply, Matrix.mul_apply]
  refine ⟨hd_logdet x₀ hdet (fun i j ↦ (hA i j).differentiableAt two_ne_zero), fun v ↦ ?_⟩
  have hinv_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun x ↦ (A x)⁻¹ i j) x₀ := fun i j ↦ by
    have hev_inv : (fun x ↦ (A x)⁻¹ i j) =ᶠ[𝓝 x₀]
        fun x ↦ ((A x).det)⁻¹ * (A x).adjugate i j := by
      filter_upwards [hdet_pos_ev] with x _
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    have hadj := Matrix.differentiableAt_adjugate_apply A x₀
      (fun a b ↦ (hA a b).differentiableAt two_ne_zero) i j
    have hD₀ : HasFDerivAt (fun y a b ↦ A y a b)
        (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.pi fun b ↦
          fderiv ℝ (fun y ↦ A y a b) x₀) x₀ :=
      hasFDerivAt_pi.mpr fun a ↦ hasFDerivAt_pi.mpr fun b ↦
        ((hA a b).differentiableAt two_ne_zero).hasFDerivAt
    have hdet_d : DifferentiableAt ℝ (fun x ↦ (A x).det) x₀ :=
      ((Matrix.differentiable_det (A x₀)).hasFDerivAt.comp x₀
        (rowsToMatrix.hasFDerivAt.comp x₀ hD₀)).differentiableAt
    exact (hev_inv.symm.differentiableAt_iff).mp ((hdet_d.inv hdet.ne').mul hadj)
  have hinv_fderiv : ∀ i j : Fin n, fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v =
      -∑ a : Fin n, ∑ b : Fin n, (A x₀)⁻¹ i a * d1A x₀ v a b * (A x₀)⁻¹ b j := fun i j ↦ by
    have hmul_one : ∀ a : Fin n,
        (fun x ↦ ∑ b : Fin n, A x a b * (A x)⁻¹ b j) =ᶠ[𝓝 x₀]
          Function.const _ ((1 : Matrix (Fin n) (Fin n) ℝ) a j) := fun a ↦
      hdet_pos_ev.mono fun x hx ↦ by
        simpa [Matrix.mul_apply] using
          congrArg (fun M ↦ M a j) (Matrix.mul_nonsing_inv (A x) (isUnit_iff_ne_zero.mpr hx.ne'))
    have hprod_d : ∀ a : Fin n, ∑ b : Fin n, (A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v +
        d1A x₀ v a b * (A x₀)⁻¹ b j) = 0 := fun a ↦ by
      have h0 : fderiv ℝ (fun x ↦ ∑ b : Fin n, A x a b * (A x)⁻¹ b j) x₀ v = 0 := by
        rw [(hmul_one a).fderiv_eq, fderiv_const]; rfl
      rw [fderiv_fun_sum (u := Finset.univ) (A := fun b x ↦ A x a b * (A x)⁻¹ b j)
        (fun b _ ↦ ((hA a b).differentiableAt two_ne_zero).mul (hinv_diff b j)), sum_apply] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hmv := congrArg (fun L ↦ L v)
        (fderiv_fun_mul ((hA a b).differentiableAt two_ne_zero) (hinv_diff b j))
      simp only [add_apply, smul_apply, smul_eq_mul] at hmv; dsimp only [d1A]; linarith
    have hlin : ∑ a : Fin n, (A x₀)⁻¹ i a *
        (∑ b : Fin n, A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v) =
        fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v := by
      calc ∑ a : Fin n, (A x₀)⁻¹ i a *
              (∑ b : Fin n, A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v)
          = ∑ b : Fin n, ((A x₀)⁻¹ * A x₀) i b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v := by
            simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v := by
            rw [Matrix.nonsing_inv_mul (A x₀) (isUnit_iff_ne_zero.mpr hdet.ne')]
            simp [Matrix.one_apply]
    have hzero_sum : ∑ a : Fin n, (A x₀)⁻¹ i a *
        (∑ b : Fin n, (A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v +
          d1A x₀ v a b * (A x₀)⁻¹ b j)) = 0 := by simp [hprod_d]
    have hsplit : ∑ a : Fin n, (A x₀)⁻¹ i a *
        (∑ b : Fin n, (A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v +
          d1A x₀ v a b * (A x₀)⁻¹ b j)) = fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v +
            ∑ a : Fin n, ∑ b : Fin n, (A x₀)⁻¹ i a * d1A x₀ v a b * (A x₀)⁻¹ b j := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, hlin]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    linarith
  have hd1_ev : (fun x ↦ fderiv ℝ (fun y ↦ Real.log (A y).det) x v) =ᶠ[𝓝 x₀]
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (A x)⁻¹ i j * d1A x v j i := by
    filter_upwards [hdet_pos_ev, hA_diff_ev] with x hx1 hx2 using hd_logdet x hx1 hx2 v
  have hlog_c2 : ContDiffAt ℝ 2 (fun y ↦ Real.log (A y).det) x₀ :=
    (Matrix.contDiff_det.contDiffAt.comp x₀ (rowsToMatrix.contDiff.contDiffAt.comp x₀
      (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hA i j))).log hdet.ne'
  have hd2_lhs : fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (A y).det)) x₀ v v =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Real.log (A y).det) x v) x₀ v := by
    rw [TauCeti.fderiv_clm_apply_const_apply (hlog_c2.hasFDerivAt_fderiv le_rfl).differentiableAt]
  rw [hd2_lhs, hd1_ev.fderiv_eq]
  have hd1A_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun x ↦ d1A x v j i) x₀ := fun i j ↦
    (((hA j i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun i x ↦ ∑ j : Fin n, (A x)⁻¹ i j * d1A x v j i)
    (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hinv_diff i j).mul (hd1A_diff i j)), sum_apply]
  have hterm : ∀ i j : Fin n, fderiv ℝ (fun x ↦ (A x)⁻¹ i j * d1A x v j i) x₀ v =
      (A x₀)⁻¹ i j * d2A v j i -
        ∑ a : Fin n, ∑ b : Fin n, (A x₀)⁻¹ i a * d1A x₀ v a b * (A x₀)⁻¹ b j * d1A x₀ v j i :=
    fun i j ↦ by
      have hm := congrArg (fun L ↦ L v) (fderiv_fun_mul (hinv_diff i j) (hd1A_diff i j))
      simp only [add_apply, smul_apply, smul_eq_mul] at hm
      have hd1A_f := TauCeti.fderiv_clm_apply_const_apply
        ((hA j i).hasFDerivAt_fderiv le_rfl).differentiableAt v v
      rw [hm, hinv_fderiv i j, show fderiv ℝ (fun x ↦ d1A x v j i) x₀ v = d2A v j i from hd1A_f,
        mul_neg, Finset.mul_sum]
      have hmul_c : ∀ a : Fin n, d1A x₀ v j i *
          (∑ b : Fin n, (A x₀)⁻¹ i a * d1A x₀ v a b * (A x₀)⁻¹ b j) =
          ∑ b : Fin n, (A x₀)⁻¹ i a * d1A x₀ v a b * (A x₀)⁻¹ b j * d1A x₀ v j i := fun a ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [hmul_c]; ring
  have hrow : ∀ i : Fin n, fderiv ℝ (fun x ↦ ∑ j : Fin n, (A x)⁻¹ i j * d1A x v j i) x₀ v =
      (∑ j : Fin n, (A x₀)⁻¹ i j * d2A v j i) - ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        (A x₀)⁻¹ i a * d1A x₀ v a b * (A x₀)⁻¹ b j * d1A x₀ v j i := fun i ↦ by
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun j x ↦ (A x)⁻¹ i j * d1A x v j i)
      (fun j _ ↦ (hinv_diff i j).mul (hd1A_diff i j)), sum_apply]
    simp only [hterm, Finset.sum_sub_distrib]
  simp only [hrow, Finset.sum_sub_distrib]

/-- Along a `C²` graph `x ↦ (x, T x)` into a `C⁴` cost `c`, the slices
`x ↦ ∂_{x_i} ∂_{x_j} c(x, T x)` and `x ↦ otMixedHessian c x (T x) i s` agree locally with
`C²` bilinear jets of `iteratedFDeriv ℝ 2 c` and satisfy explicit first- and second-order chain-rule
formulas in terms of `DT`, `D²T`, `iteratedFDeriv ℝ 3 c`, and `iteratedFDeriv ℝ 4 c`. -/
public theorem ot_cost_graph_jet_formulas {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hc : ContDiffAt ℝ 4 c (x₀, T x₀)) (hT : ContDiffAt ℝ 2 T x₀) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
    let inl : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun i ↦ (e i, 0)
    let inr : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun s ↦ (0, e s)
    let B₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun v₁ v₂ p ↦ iteratedFDeriv ℝ 2 c p ![v₁, v₂]
    let d1T : Fin n → Fin n → ℝ := fun s k ↦ fderiv ℝ (fun x ↦ T x s) x₀ (e k)
    let d2T : Fin n → Fin n → Fin n → ℝ :=
      fun s k l ↦ fderiv ℝ (fderiv ℝ (fun x ↦ T x s)) x₀ (e k) (e l)
    let D3c := iteratedFDeriv ℝ 3 c (x₀, T x₀)
    let D4c := iteratedFDeriv ℝ 4 c (x₀, T x₀)
    (∀ i j, (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (e i) (e j)) =ᶠ[𝓝 x₀]
      fun x ↦ B₂ (inl i) (inl j) (x, T x)) ∧
    (∀ i s, (fun x ↦ otMixedHessian c x (T x) i s) =ᶠ[𝓝 x₀] fun x ↦ B₂ (inr s) (inl i) (x, T x)) ∧
    (∀ u v w, D3c ![u, v, w] = D3c ![v, u, w] ∧ D3c ![u, v, w] = D3c ![u, w, v]) ∧
    (∀ v₁ v₂, ContDiffAt ℝ 2 (fun x ↦ B₂ v₁ v₂ (x, T x)) x₀ ∧
      (∀ k, fderiv ℝ (fun x ↦ B₂ v₁ v₂ (x, T x)) x₀ (e k) =
        D3c ![inl k, v₁, v₂] + ∑ s : Fin n, D3c ![inr s, v₁, v₂] * d1T s k) ∧
      (∀ k, fderiv ℝ (fderiv ℝ (fun x ↦ B₂ v₁ v₂ (x, T x))) x₀ (e k) (e k) =
        D4c ![inl k, inl k, v₁, v₂] +
          2 * (∑ s : Fin n, D4c ![inl k, inr s, v₁, v₂] * d1T s k) +
          (∑ s : Fin n, ∑ p : Fin n, D4c ![inr p, inr s, v₁, v₂] * d1T p k * d1T s k) +
          ∑ s : Fin n, D3c ![inr s, v₁, v₂] * d2T s k k)) := by
  intro e inl inr B₂ d1T d2T D3c D4c
  let P := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  have hB₂_eq_fderiv : ∀ v₁ v₂ p, B₂ v₁ v₂ p = fderiv ℝ (fderiv ℝ c) p v₁ v₂ := fun v₁ v₂ p ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two c p,
      TauCeti.continuousMultilinearCurryFin2_apply]
  have hB₂_c2 : ∀ v₁ v₂, ContDiffAt ℝ 2 (B₂ v₁ v₂) (x₀, T x₀) := fun v₁ v₂ ↦ by
    have hev : ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ P) ℝ ![v₁, v₂] ∘
        iteratedFDeriv ℝ 2 c = B₂ v₁ v₂ := rfl
    exact hev ▸ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ P) ℝ
      ![v₁, v₂]).contDiff.contDiffAt.comp (x₀, T x₀)
        (hc.iteratedFDeriv_right (i := 2) (by norm_num))
  have hgraph_c2 : ContDiffAt ℝ 2 (fun x ↦ (x, T x)) x₀ := contDiffAt_id.prodMk hT
  have hc_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 c (x, T x) :=
    hgraph_c2.continuousAt.eventually ((hc.of_le (by norm_num)).eventually (by norm_num))
  have hCxx_ev : ∀ i j, (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (e i) (e j)) =ᶠ[𝓝 x₀]
      fun x ↦ B₂ (inl i) (inl j) (x, T x) := fun i j ↦ hc_ev.mono fun x hcx ↦ by
    dsimp only; rw [hB₂_eq_fderiv]; dsimp only [inl]
    have hD : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, T x)) =
        fun _ ↦ ContinuousLinearMap.inl ℝ _ _ :=
      funext fun z ↦ (hasFDerivAt_prodMk_left z (T x)).fderiv
    simpa [Function.comp_def, hD] using TauCeti.fderiv_fderiv_comp_apply
      (φ := fun z ↦ (z, T x)) hcx (contDiffAt_id.prodMk contDiffAt_const) (e i) (e j)
  have hmix_ev : ∀ i s,
      (fun x ↦ otMixedHessian c x (T x) i s) =ᶠ[𝓝 x₀] fun x ↦ B₂ (inr s) (inl i) (x, T x) :=
    fun i s ↦ hc_ev.mono fun x hcx ↦ by
      dsimp only; rw [otMixedHessian_apply, hB₂_eq_fderiv]
      have hslice_ev : (fun w ↦ fderiv ℝ (fun z ↦ c (z, w)) x (e i)) =ᶠ[𝓝 (T x)]
          fun w ↦ fderiv ℝ c (x, w) (inl i) := by
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
          ((hcx.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt two_ne_zero)]
          with w hw
        have hw' : DifferentiableAt ℝ c (x, w) := hw
        have hc_sl := (hw'.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w)).fderiv
        change fderiv ℝ (c ∘ fun z ↦ (z, w)) x (e i) = _
        simpa [inl] using congrArg (fun L ↦ L (e i)) hc_sl
      rw [hslice_ev.fderiv_eq]
      have hd_app : HasFDerivAt (fun w ↦ fderiv ℝ c (x, w) (inl i))
          (((ContinuousLinearMap.apply ℝ ℝ (inl i)).comp
            ((fderiv ℝ (fderiv ℝ c) (x, T x)).comp (ContinuousLinearMap.inr ℝ _ _)))) (T x) :=
        (ContinuousLinearMap.apply ℝ ℝ (inl i)).hasFDerivAt.comp (T x)
          ((hcx.hasFDerivAt_fderiv le_rfl).comp (T x) (hasFDerivAt_prodMk_right x (T x)))
      simpa [inr] using congrArg (fun L ↦ L (e s)) hd_app.fderiv
  have hB₂_d1 : ∀ v₁ v₂ p, ContDiffAt ℝ 3 c p → ∀ u,
      fderiv ℝ (B₂ v₁ v₂) p u = iteratedFDeriv ℝ 3 c p ![u, v₁, v₂] := fun v₁ v₂ p hcp u ↦ by
    simpa [B₂, Fin.tail] using ((hcp.differentiableAt_iteratedFDeriv (m := 2)
      (by norm_num)).iteratedFDeriv_succ_apply_left' (m := ![u, v₁, v₂])).symm
  have hB₂_d2 : ∀ v₁ v₂ u w,
      fderiv ℝ (fderiv ℝ (B₂ v₁ v₂)) (x₀, T x₀) u w = D4c ![u, w, v₁, v₂] := fun v₁ v₂ u w ↦ by
    have hev : (fun p ↦ fderiv ℝ (B₂ v₁ v₂) p w) =ᶠ[𝓝 (x₀, T x₀)]
        fun p ↦ iteratedFDeriv ℝ 3 c p ![w, v₁, v₂] := by
      filter_upwards [((hc.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).eventually
        (by norm_num))] with p hp using hB₂_d1 v₁ v₂ p hp w
    rw [← TauCeti.fderiv_clm_apply_const_apply
      ((hB₂_c2 v₁ v₂).hasFDerivAt_fderiv le_rfl).differentiableAt w u, hev.fderiv_eq]
    simpa [D4c, Fin.tail] using ((hc.differentiableAt_iteratedFDeriv (m := 3)
      (by norm_num)).iteratedFDeriv_succ_apply_left' (m := ![u, w, v₁, v₂])).symm
  have hD3_symm : ∀ u v w, D3c ![u, v, w] = D3c ![v, u, w] ∧ D3c ![u, v, w] = D3c ![u, w, v] := by
    intro u v w
    have hc_w : ContDiffAt ℝ 2 (fun p ↦ fderiv ℝ c p w) (x₀, T x₀) :=
      ((hc.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).fderiv_right
        (m := 2) (by norm_num)).clm_apply contDiffAt_const
    refine ⟨?_, ?_⟩
    · have h1 := hc_w.isSymmSndFDerivAt (by norm_num) u v
      have hd_w : ∀ a b, fderiv ℝ (fderiv ℝ (fun p ↦ fderiv ℝ c p w)) (x₀, T x₀) a b =
          D3c ![a, b, w] := fun a b ↦ by
        have hev1 : (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ c q w) p b) =ᶠ[𝓝 (x₀, T x₀)] B₂ b w := by
          filter_upwards [((hc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).eventually
            (by norm_num))] with p hp
          rw [hB₂_eq_fderiv]
          exact TauCeti.fderiv_clm_apply_const_apply
            (hp.hasFDerivAt_fderiv le_rfl).differentiableAt w b
        rw [← TauCeti.fderiv_clm_apply_const_apply
          (hc_w.hasFDerivAt_fderiv le_rfl).differentiableAt b a,
          hev1.fderiv_eq, hB₂_d1 b w (x₀, T x₀) (hc.of_le (by norm_num)) a]
      rwa [hd_w u v, hd_w v u] at h1
    · have hev_sym : B₂ v w =ᶠ[𝓝 (x₀, T x₀)] B₂ w v := by
        filter_upwards [((hc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).eventually
          (by norm_num))] with p hp
        simp only [hB₂_eq_fderiv]; exact hp.isSymmSndFDerivAt (by norm_num) v w
      dsimp only [D3c]
      rw [← hB₂_d1 v w (x₀, T x₀) (hc.of_le (by norm_num)) u, hev_sym.fderiv_eq,
        hB₂_d1 w v (x₀, T x₀) (hc.of_le (by norm_num)) u]
  have hT_basis : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ T x₀ v = ∑ s : Fin n, fderiv ℝ (fun x ↦ T x s) x₀ v • e s := fun v ↦ by
    ext s; rw [← DifferentiableAt.fderiv_piLp_apply (hT.differentiableAt two_ne_zero) s v]
    simp [e, Pi.single_apply, Finset.sum_apply]
  have hT2_basis : ∀ k : Fin n,
      fderiv ℝ (fderiv ℝ T) x₀ (e k) (e k) = ∑ s : Fin n, d2T s k k • e s := fun k ↦ by
    let proj_s : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun s ↦
      (ContinuousLinearMap.proj s).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    ext s
    have hev_d1 : (fun x ↦ fderiv ℝ (fun y ↦ T y s) x (e k)) =ᶠ[𝓝 x₀]
        fun x ↦ proj_s s (fderiv ℝ T x (e k)) :=
      ((hT.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero).mono
        fun x hx ↦ DifferentiableAt.fderiv_piLp_apply hx s (e k)
    have hproj_d : fderiv ℝ (fun x ↦ proj_s s (fderiv ℝ T x (e k))) x₀ (e k) =
        (fderiv ℝ (fderiv ℝ T) x₀ (e k) (e k)) s := by
      have hc_p :=
        ((proj_s s).hasFDerivAt.comp x₀ (hT.hasFDerivAt_fderiv_apply le_rfl (e k))).fderiv
      change fderiv ℝ (proj_s s ∘ fun x ↦ fderiv ℝ T x (e k)) x₀ (e k) = _
      simpa [proj_s] using congrArg (fun L ↦ L (e k)) hc_p
    have hTs_c2 : ContDiffAt ℝ 2 (fun x ↦ T x s) x₀ := (proj_s s).contDiff.contDiffAt.comp x₀ hT
    rw [← hproj_d, ← hev_d1.fderiv_eq,
      show fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ T y s) x (e k)) x₀ (e k) = d2T s k k from
        TauCeti.fderiv_clm_apply_const_apply
          (hTs_c2.hasFDerivAt_fderiv le_rfl).differentiableAt (e k) (e k)]
    simp [e, Pi.single_apply, Finset.sum_apply]
  refine ⟨hCxx_ev, hmix_ev, hD3_symm, fun v₁ v₂ ↦
    ⟨by change ContDiffAt ℝ 2 ((B₂ v₁ v₂) ∘ fun x ↦ (x, T x)) x₀
        exact (hB₂_c2 v₁ v₂).comp x₀ hgraph_c2, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · have hg : HasFDerivAt (fun x ↦ (x, T x))
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ T x₀)) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hT.differentiableAt two_ne_zero).hasFDerivAt
    have hval := congrArg (fun L ↦ L (e k))
      (((hB₂_c2 v₁ v₂).differentiableAt two_ne_zero).hasFDerivAt.comp x₀ hg).fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply] at hval
    have hsplit_vec : (e k, fderiv ℝ T x₀ (e k)) = inl k + ∑ s : Fin n, d1T s k • inr s := by
      rw [hT_basis (e k)]
      ext i <;> simp [inl, inr, d1T, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    change fderiv ℝ ((B₂ v₁ v₂) ∘ fun x ↦ (x, T x)) x₀ (e k) = _
    rw [hval, hB₂_d1 v₁ v₂ (x₀, T x₀) (hc.of_le (by norm_num)) _, hsplit_vec]
    have hlin : ∀ u : P, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![u, v₁, v₂] =
        (D3c.curryLeft u) ![v₁, v₂] := fun u ↦ by
      simp [D3c, ContinuousMultilinearMap.curryLeft_apply]
    rw [hlin]
    simp only [map_add, add_apply, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ← hlin]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · let γ : EuclideanSpace ℝ (Fin n) → P := fun x ↦ (x, T x)
    change fderiv ℝ (fderiv ℝ ((B₂ v₁ v₂) ∘ γ)) x₀ (e k) (e k) = _
    rw [TauCeti.fderiv_fderiv_comp_apply (φ := γ) (hB₂_c2 v₁ v₂) hgraph_c2 (e k) (e k)]
    have hg1 : fderiv ℝ γ x₀ (e k) = inl k + ∑ s : Fin n, d1T s k • inr s := by
      have hg : HasFDerivAt γ ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ T x₀)) x₀ :=
        (hasFDerivAt_id x₀).prodMk (hT.differentiableAt two_ne_zero).hasFDerivAt
      rw [hg.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, hT_basis (e k)]
      ext i <;> simp [inl, inr, d1T, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    have hg2 : fderiv ℝ (fderiv ℝ γ) x₀ (e k) (e k) = ∑ s : Fin n, d2T s k k • inr s := by
      have hev_gk : (fun x ↦ fderiv ℝ γ x (e k)) =ᶠ[𝓝 x₀] fun x ↦ (e k, fderiv ℝ T x (e k)) := by
        filter_upwards [(hT.eventually (by norm_num)).mono fun x hx ↦
          hx.differentiableAt two_ne_zero] with x hx
        have hg_x : HasFDerivAt γ ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ T x)) x :=
          (hasFDerivAt_id x).prodMk hx.hasFDerivAt
        rw [hg_x.fderiv]; rfl
      have hprod_k := (hasFDerivAt_prodMk_right (e k) (fderiv ℝ T x₀ (e k))).comp x₀
        (hT.hasFDerivAt_fderiv_apply le_rfl (e k)).differentiableAt.hasFDerivAt
      rw [← TauCeti.fderiv_clm_apply_const_apply
        (hgraph_c2.hasFDerivAt_fderiv le_rfl).differentiableAt (e k) (e k), hev_gk.fderiv_eq]
      change fderiv ℝ ((fun f ↦ (e k, f)) ∘ fun y ↦ fderiv ℝ T y (e k)) x₀ (e k) = _
      rw [hprod_k.fderiv, ContinuousLinearMap.comp_apply,
        (hT.hasFDerivAt_fderiv_apply le_rfl (e k)).fderiv,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.inr_apply, hT2_basis k]
      ext i <;> simp [inr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    dsimp only [γ] at hg1 hg2 ⊢
    rw [hg1, hg2]
    simp only [map_add, add_apply, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [show (∑ x : Fin n, d1T x k * fderiv ℝ (fderiv ℝ (B₂ v₁ v₂)) (x₀, T x₀) (inr x) (inl k)) =
      ∑ s : Fin n, d1T s k * fderiv ℝ (fderiv ℝ (B₂ v₁ v₂)) (x₀, T x₀) (inl k) (inr s) from
        Finset.sum_congr rfl fun s _ ↦ by
          rw [(hB₂_c2 v₁ v₂).isSymmSndFDerivAt (by norm_num) (inr s) (inl k)]]
    simp only [hB₂_d2 v₁ v₂, hB₂_d1 v₁ v₂ (x₀, T x₀) (hc.of_le (by norm_num))]
    have h1 : ∑ x : Fin n, d1T x k * D4c ![inl k, inr x, v₁, v₂] =
        ∑ s : Fin n, D4c ![inl k, inr s, v₁, v₂] * d1T s k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hexp_mid : ∑ x : Fin n, d1T x k *
        (D4c ![inl k, inr x, v₁, v₂] + ∑ x_1 : Fin n, d1T x_1 k * D4c ![inr x_1, inr x, v₁, v₂]) =
        (∑ s : Fin n, D4c ![inl k, inr s, v₁, v₂] * d1T s k) +
          ∑ s : Fin n, ∑ p : Fin n, D4c ![inr p, inr s, v₁, v₂] * d1T p k * d1T s k := by
      have hlhs_exp : ∑ x : Fin n, d1T x k * (D4c ![inl k, inr x, v₁, v₂] +
          ∑ x_1 : Fin n, d1T x_1 k * D4c ![inr x_1, inr x, v₁, v₂]) =
          (∑ x : Fin n, d1T x k * D4c ![inl k, inr x, v₁, v₂]) +
            ∑ x : Fin n, ∑ x_1 : Fin n, d1T x k * (d1T x_1 k * D4c ![inr x_1, inr x, v₁, v₂]) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hlhs_exp, h1]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    have h3 : ∑ x : Fin n, d2T x k k * D3c ![inr x, v₁, v₂] =
        ∑ s : Fin n, D3c ![inr s, v₁, v₂] * d2T s k k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    dsimp only [D3c] at h3 ⊢; rw [hexp_mid, h1, h3]; ring

/-- Fourth-order repeated directional derivative symmetry `∂_w² (∂_v² u)(x) = ∂_v² (∂_w² u)(x)`
for any `C⁴` scalar function `u` at `x`. -/
public theorem fourth_partial_self_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x v w : E} (hu : ContDiffAt ℝ 4 u x) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v v)) x w w =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y w w)) x v v := by
  have hred : ∀ a b : E,
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y a a)) x b b =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y b))) x b a a := fun a b ↦ by
    have hD2_c2 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ u)) x :=
      (hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
    have hQ_c2 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (fderiv ℝ u) y a a) x :=
      (hD2_c2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hev1 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z a a) y b) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z b)) y a a := by
      filter_upwards [(hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).eventually (by norm_num)]
        with y hy
      have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) y :=
        ((hy.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
      rw [TauCeti.fderiv_clm_apply_const_apply (hd2.clm_apply (differentiableAt_const a)) a b,
        TauCeti.fderiv_clm_apply_const_apply hd2 a b,
        TauCeti.fderiv_fderiv_fderiv_apply hy b a a,
        TauCeti.fderiv_fderiv_fderiv_apply_comm hy (by simp) a a b,
        ← TauCeti.fderiv_fderiv_fderiv_apply hy a b a,
        ((hy.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).isSymmSndFDerivAt
          (by norm_num) b a,
        TauCeti.fderiv_fderiv_fderiv_apply hy a a b]
    have hfb_c3 : ContDiffAt ℝ 3 (fun z ↦ fderiv ℝ u z b) x :=
      (hu.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
    have hd_fb : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z b))) x :=
      ((hfb_c3.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
    rw [← TauCeti.fderiv_clm_apply_const_apply (hQ_c2.hasFDerivAt_fderiv le_rfl).differentiableAt
      b b, hev1.fderiv_eq,
      TauCeti.fderiv_clm_apply_const_apply (hd_fb.clm_apply (differentiableAt_const a)) a b,
      TauCeti.fderiv_clm_apply_const_apply hd_fb a b]
  have hfw_c3 : ContDiffAt ℝ 3 (fun z ↦ fderiv ℝ u z w) x :=
    (hu.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hfv_c3 : ContDiffAt ℝ 3 (fun z ↦ fderiv ℝ u z v) x :=
    (hu.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  rw [hred v w, hred w v,
    congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      ((hfw_c3.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num) w v),
    TauCeti.fderiv_fderiv_fderiv_apply_comm hfw_c3 (by simp) v w v]
  have hev_vw : (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z w)) y v w) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z v)) y w w := by
    filter_upwards [(hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).eventually (by norm_num)]
      with y hy
    calc fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z w)) y v w
        = fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z w)) y w v :=
          ((hy.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).isSymmSndFDerivAt
            (by norm_num) v w
      _ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y w v w := TauCeti.fderiv_fderiv_fderiv_apply hy w w v
      _ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y w w v :=
          TauCeti.fderiv_fderiv_fderiv_apply_comm hy (by simp) w v w
      _ = fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z v)) y w w :=
          (TauCeti.fderiv_fderiv_fderiv_apply hy v w w).symm
  have hd_fw : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z w))) x :=
    ((hfw_c3.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
  have hd_fv : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z v))) x :=
    ((hfv_c3.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
  have h1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hev_vw.fderiv_eq
  rwa [TauCeti.fderiv_clm_apply_const_apply (hd_fw.clm_apply (differentiableAt_const v)) w v,
    TauCeti.fderiv_clm_apply_const_apply hd_fw v v,
    TauCeti.fderiv_clm_apply_const_apply (hd_fv.clm_apply (differentiableAt_const w)) w v,
    TauCeti.fderiv_clm_apply_const_apply hd_fv w v] at h1

end ChartDichotomy

end PaperLib.Analysis.PDE.MongeAmpere
