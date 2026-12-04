/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianOperator
public import PaperLib.Analysis.NonlinearPotentialPDE.InteriorEvansKrylov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Global $C^2$ A Priori Estimates for the $k$-Hessian Dirichlet Problem on the Unit Ball

This module proves the initial global a priori estimates on $\overline{B_1(0)} \subset
\mathbb{R}^{n+1}$ for strictly $k$-admissible solutions $v \in C^4(B_1(0)) \cap
C^2(\overline{B_1(0)})$ of the $k$-Hessian Dirichlet problem
$$S_k(D^2 v)^{1/k} = g \quad \text{in } B_1(0), \qquad v = \varphi \text{ on } \partial B_1(0),$$
with $0 < c_g \le g \le M_{g,0}$, $\|Dg\| \le M_{g,1}$, $\|D^2 g\| \le M_{g,2}$, and
$\varphi \in C^4(\overline{B_1(0)})$:

1. **Trace-based maximum principle** (`le_of_sum_mul_fderiv_fderiv_nonneg_on_open`): works for
   positive-semidefinite coefficient matrices with positive trace, without requiring a prior
   uniform lower ellipticity bound.
2. **$C^0$ and global $C^1$ bounds** (`ball_kHessian_c0_bdry_c1_bound`,
   `ball_kHessian_global_c1_bound`): quadratic barrier $K_0(1 - \|x\|^2)$ for $v - \varphi$ and
   first-partial maximum principle using $1 \le \mathrm{tr}(DF_k(D^2 v))$.
3. **Boundary tangential and mixed $C^2$ bounds** (`ball_kHessian_bdry_mixed_c2_bound`):
   via rotation generators $R_{ij} = x_i \partial_j - x_j \partial_i$ and
   `sum_gradMat_fderiv_fderiv_rotDeriv`.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 0. Trace-Based Maximum Principle, Radial Barriers, and Linearized PDE Identities -/

/-- Every entry of a real positive-semidefinite matrix is bounded in absolute value by its trace. -/
theorem psd_entry_abs_le_trace {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (a b : Fin m) : |A a b| ≤ A.trace := by
  have hdiag : ∀ i : Fin m, 0 ≤ A i i := fun i => by
    have h := hA.2 (Finsupp.single i (1 : ℝ))
    simpa using h
  have hsym : A b a = A a b := by
    have := congrFun (congrFun hA.1 a) b
    simpa [Matrix.conjTranspose_apply] using this
  have htr : A.trace = ∑ i : Fin m, A i i := rfl
  by_cases hab : a = b
  · subst hab
    rw [abs_of_nonneg (hdiag a), htr]
    exact Finset.single_le_sum (fun i _ => hdiag i) (Finset.mem_univ a)
  · have hsum_ab : A a a + A b b ≤ A.trace := by
      rw [htr]
      have hpair : ({a, b} : Finset (Fin m)).sum (fun i => A i i) = A a a + A b b :=
        Finset.sum_pair hab
      rw [← hpair]
      exact Finset.sum_le_univ_sum_of_nonneg hdiag
    have hplus : 0 ≤ A a a + A b b + 2 * A a b := by
      let v : Fin m → ℝ := Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ)
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA).2 v
      have hcalc : star v ⬝ᵥ A *ᵥ v = A a a + A b b + 2 * A a b := by
        simp only [v, star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply,
          add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsym]
        ring
      linarith
    have hminus : 0 ≤ A a a + A b b - 2 * A a b := by
      let v : Fin m → ℝ := Pi.single a (1 : ℝ) + Pi.single b (-1 : ℝ)
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA).2 v
      have hcalc : star v ⬝ᵥ A *ᵥ v = A a a + A b b - 2 * A a b := by
        simp only [v, star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply,
          add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, neg_mul, mul_neg,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsym]
        ring
      linarith
    have htr_nn : 0 ≤ A.trace := Finset.sum_nonneg fun i _ => hdiag i
    rw [abs_le]
    constructor <;> linarith

/-- Contraction bound `|∑_{a,b} A_{ab} B_{ab}| ≤ (n + 1)² * tr(A) * M` for PSD `A`. -/
theorem abs_sum_psd_mul_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosSemidef) {B : Fin (n + 1) → Fin (n + 1) → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hB : ∀ a b : Fin (n + 1), |B a b| ≤ M) :
    |∑ a : Fin (n + 1), ∑ b : Fin (n + 1), A a b * B a b| ≤
      ((n + 1 : ℝ) ^ 2 * M) * A.trace := by
  have htr_nn : 0 ≤ A.trace := by
    have hdiag : ∀ i : Fin (n + 1), 0 ≤ A i i := fun i => by
      simpa using hA.2 (Finsupp.single i (1 : ℝ))
    exact Finset.sum_nonneg fun i _ => hdiag i
  calc |∑ a : Fin (n + 1), ∑ b : Fin (n + 1), A a b * B a b|
      ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), |A a b * B a b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : Fin (n + 1), ∑ _b : Fin (n + 1), A.trace * M := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        exact mul_le_mul (psd_entry_abs_le_trace hA a b) (hB a b) (abs_nonneg _) htr_nn
    _ = ((n + 1 : ℝ) ^ 2 * M) * A.trace := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Second derivative of `y ↦ ‖y - x₀‖ ^ 2` along standard basis vectors. -/
theorem fderiv_fderiv_norm_sq_sub (x₀ x : E) (a b : Fin (n + 1)) :
    _root_.fderiv ℝ (_root_.fderiv ℝ fun y : E => ‖y - x₀‖ ^ 2) x
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      if a = b then (2 : ℝ) else 0 := by
  have h1 : ∀ y : E,
      HasFDerivAt (fun t : E => ‖t - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
    intro y
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).fun_sub (hasFDerivAt_const x₀ y)
    refine hsub.norm_sq.congr_fderiv ?_
    ext v; simp [two_smul]
  have heq : _root_.fderiv ℝ (fun t : E => ‖t - x₀‖ ^ 2) =
      fun y => (2 : ℝ) • innerSL ℝ (y - x₀) :=
    funext fun y => (h1 y).fderiv
  have h2 : HasFDerivAt (fun y : E => (2 : ℝ) • innerSL ℝ (y - x₀))
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x := by
    have hsub : HasFDerivAt (fun y : E => y - x₀) (ContinuousLinearMap.id ℝ E) x := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) x).fun_sub (hasFDerivAt_const x₀ x)
    let hbase : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
    exact (hbase.hasFDerivAt.comp x hsub).congr_fderiv (by ext u v; simp [hbase])
  rw [heq, h2.fderiv, smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_left]
  by_cases hab : a = b <;> simp [hab, EuclideanSpace.single]

/-- Contraction of `A` with the Hessian of `y ↦ ‖y - x₀‖ ^ 2` equals `2 * A.trace`. -/
theorem sum_mul_fderiv_fderiv_norm_sq_sub (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x₀ x : E) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      A a b * _root_.fderiv ℝ (_root_.fderiv ℝ fun y : E => ‖y - x₀‖ ^ 2) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = 2 * A.trace := by
  simp_rw [fderiv_fderiv_norm_sq_sub]
  simp [Matrix.trace, Matrix.diag, Finset.mul_sum, mul_comm]

/-- Contraction of `A` with the Hessian of `y ↦ 1 - ‖y‖ ^ 2` equals `-2 * A.trace`. -/
theorem sum_mul_fderiv_fderiv_one_sub_norm_sq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : E) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      A a b * _root_.fderiv ℝ (_root_.fderiv ℝ fun y : E => (1 : ℝ) - ‖y‖ ^ 2) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = -2 * A.trace := by
  have hfun : (fun y : E => (1 : ℝ) - ‖y‖ ^ 2) =
      (fun _ : E => (1 : ℝ)) + (-1 : ℝ) • (fun y : E => ‖y‖ ^ 2) := by
    ext y; simp [sub_eq_add_neg]
  rw [hfun]
  have h1 := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := A) (x := x) (v := 0)
    (f := fun _ : E => (1 : ℝ)) (g := fun y : E => ‖y‖ ^ 2) (r := -1)
    contDiffAt_const (contDiffAt_id.norm_sq ℝ)
  have h2 := sum_mul_fderiv_fderiv_add_fderiv_norm_sq (A := A) (x := x) (v := 0)
  simp only [map_zero, add_zero, inner_zero_right, mul_zero] at h1 h2
  have hconst : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      A a b * _root_.fderiv ℝ (_root_.fderiv ℝ fun _ : E => (1 : ℝ)) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = 0 := by
    simp
  rw [h1, hconst, h2]; ring

/-- **Trace-based weak maximum principle** on a bounded open set `U ⊂ ℝ^{n+1}`:
if `a(x)` is positive semidefinite with strictly positive trace on `U`, and `f ∈ C(Ū) ∩ C²(U)`
satisfies `∑_{i,j} a_{ij}(x) ∂_i ∂_j f(x) ≥ 0` on `U` and `f ≤ m` on `∂U`, then `f ≤ m`
on `Ū`. -/
theorem le_of_sum_mul_fderiv_fderiv_nonneg_on_open {U : Set E} (hU : IsOpen U)
    (hK : IsCompact (closure U)) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {f : E → ℝ} {m : ℝ}
    (ha_psd : ∀ x ∈ U, (a x).PosSemidef)
    (ha_tr : ∀ x ∈ U, 0 < (a x).trace)
    (hf_cont : ContinuousOn f (closure U))
    (hf_c2 : ∀ x ∈ U, ContDiffAt ℝ 2 f x)
    (hsub : ∀ x ∈ U, 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ f) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hbdry : ∀ q ∈ frontier U, f q ≤ m) :
    ∀ x ∈ closure U, f x ≤ m := by
  intro x hx
  set w : E → ℝ := fun y => ‖y‖ ^ 2
  have hw_c2 : ContDiff ℝ 2 w := (contDiff_id.norm_sq ℝ).of_le (by norm_cast)
  obtain ⟨M_w, hMw⟩ := hK.bddAbove_image hw_c2.continuous.continuousOn
  have hle_eps : ∀ ε : ℝ, 0 < ε → f x ≤ m + ε * M_w := fun ε hε => by
    obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
      (hf_cont.add (hw_c2.continuous.continuousOn.const_smul ε))
    have hfz : f z ≤ m := by
      by_cases hzU : z ∈ U
      · exfalso
        have hloc : IsLocalMax (f + ε • w) z :=
          hzmax.isLocalMax (Filter.mem_of_superset (hU.mem_nhds hzU) subset_closure)
        have hcd : ContDiffAt ℝ 2 (f + ε • w) z :=
          (hf_c2 z hzU).add (hw_c2.contDiffAt.const_smul ε)
        have hL_pos : 0 < ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a z i j * _root_.fderiv ℝ (_root_.fderiv ℝ (f + ε • w)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            _root_.fderiv ℝ (f + ε • w) z 0 := by
          rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hf_c2 z hzU) hw_c2.contDiffAt]
          have hLw := sum_mul_fderiv_fderiv_add_fderiv_norm_sq (A := a z) (x := z) (v := 0)
          simp only [map_zero, add_zero, inner_zero_right, mul_zero] at hLw ⊢
          have h1 := hsub z hzU
          have h2 := ha_tr z hzU
          nlinarith
        exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos
          (fun ξ => by
            simpa [Matrix.toQuadraticForm'_apply, star_trivial] using
              (Matrix.posSemidef_iff_dotProduct_mulVec.1 (ha_psd z hzU)).2 ξ.ofLp)
          hcd hL_pos hloc
      · exact hbdry z ⟨hzK, by rwa [hU.interior_eq]⟩
    have hcmp : f x + ε * w x ≤ f z + ε * w z := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using isMaxOn_iff.1 hzmax x hx
    have hwx_nn : 0 ≤ w x := sq_nonneg ‖x‖
    have hwz_le : w z ≤ M_w := hMw ⟨z, hzK, rfl⟩
    nlinarith
  by_contra hlt
  push Not at hlt
  by_cases hMw_pos : 0 < M_w
  · set ε : ℝ := (f x - m) / (2 * M_w)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hbd := hle_eps ε hε
    have hprod : ε * M_w = (f x - m) / 2 := by simp only [ε]; field_simp [hMw_pos.ne']
    linarith
  · have hbd := hle_eps 1 zero_lt_one
    linarith

/-- **Local quadratic barrier radial-derivative bound**: if `f ∈ C(D̄) ∩ C¹(D)` on
`D = B₁(0) ∩ B_r(q)` (`q ∈ ∂B₁(0)`, `0 < r`), `f(q) = 0`, `Df` extends continuously to
`D̄`, and `-K₁ (1 - ‖x‖²) - K₂ ‖x - q‖² ≤ f(x)` on `D`, then `Df(q)(q) ≤ 2 K₁`. -/
theorem fderiv_radial_le_of_local_quad_barrier
    {f : E → ℝ} {Df : E → E →L[ℝ] ℝ} {q : E} {r K₁ K₂ : ℝ}
    (hq : q ∈ sphere (0 : E) 1) (hr : 0 < r)
    (hf_cont : ContinuousOn f (closedBall (0 : E) 1 ∩ closedBall q r))
    (hDf_cont : ContinuousOn Df (closedBall (0 : E) 1 ∩ closedBall q r))
    (hDf_eq : ∀ x ∈ ball (0 : E) 1 ∩ ball q r, HasFDerivAt f (Df x) x)
    (hfq : f q = 0)
    (hbar : ∀ x ∈ ball (0 : E) 1 ∩ ball q r,
      -K₁ * (1 - ‖x‖ ^ 2) - K₂ * ‖x - q‖ ^ 2 ≤ f x) :
    Df q q ≤ 2 * K₁ := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hmem_D : ∀ t : ℝ, 0 < t → t < min 1 r →
      (1 - t) • q ∈ ball (0 : E) 1 ∩ ball q r := by
    intro t ht0 htr
    have ht1 : t < 1 := lt_of_lt_of_le htr (min_le_left _ _)
    have htr' : t < r := lt_of_lt_of_le htr (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [mem_ball, dist_eq_norm, show (1 - t) • q - q = (-t) • q by module, norm_smul,
        hq_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
      exact htr'
  have hmem_cl : ∀ t : ℝ, 0 ≤ t → t ≤ min 1 r →
      (1 - t) • q ∈ closedBall (0 : E) 1 ∩ closedBall q r := by
    intro t ht0 htr
    have ht1 : t ≤ 1 := htr.trans (min_le_left _ _)
    have htr' : t ≤ r := htr.trans (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [mem_closedBall, dist_eq_norm, show (1 - t) • q - q = (-t) • q by module, norm_smul,
        hq_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
      exact htr'
  let ψ : ℝ → ℝ := fun t => f ((1 - t) • q)
  have hψ_cont : ContinuousOn ψ (Icc 0 (min 1 r)) :=
    hf_cont.comp ((continuous_const.sub continuous_id).smul continuous_const).continuousOn
      (fun t ht => hmem_cl t ht.1 ht.2)
  have hψ_deriv : ∀ t ∈ Ioo 0 (min 1 r), HasDerivAt ψ (-Df ((1 - t) • q) q) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ => (1 - s) • q) (-q) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const q
      simpa using h
    have hc := (hDf_eq _ (hmem_D t ht.1 ht.2)).comp_hasDerivAt t hline
    rw [map_neg] at hc
    exact hc
  have hlim_Df : Tendsto (fun t : ℝ => Df ((1 - t) • q) q) (𝓝[>] 0) (𝓝 (Df q q)) := by
    have hmap : Tendsto (fun t : ℝ => (1 - t) • q) (𝓝[>] 0)
        (𝓝[closedBall (0 : E) 1 ∩ closedBall q r] q) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun t : ℝ => (1 - t) • q) (𝓝 0) (𝓝 ((1 - (0 : ℝ)) • q)) :=
          ((continuous_const.sub continuous_id).smul continuous_const).continuousAt.tendsto
        simpa using h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hr)] with t ht
        exact hmem_cl t ht.1.le ht.2.le
    have hev : Continuous (fun L : E →L[ℝ] ℝ => L q) :=
      (ContinuousLinearMap.apply ℝ ℝ q).continuous
    have hq_cl : q ∈ closedBall (0 : E) 1 ∩ closedBall q r := by
      rw [mem_inter_iff, mem_closedBall_zero_iff, hq_norm]
      exact ⟨le_rfl, mem_closedBall_self hr.le⟩
    exact (hev.continuousAt.tendsto.comp (hDf_cont q hq_cl)).comp hmap
  -- For any `ε > 0`, show `Df q q ≤ 2 * K₁ + ε`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_near := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.1 hlim_Df (ε / 2) (by positivity))
  rcases h_near with ⟨δ, hδ_pos, hδ⟩
  -- Pick `t ∈ (0, min (min 1 r) δ)` small enough that `|K₁ * t - K₂ * t| ≤ ε / 2`.
  set t : ℝ := min (min (min 1 r) δ / 2) (ε / (2 * (|K₁| + |K₂| + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_r : t < min 1 r := by
    have h1 : t ≤ min (min 1 r) δ / 2 := min_le_left _ _
    have h2 : min (min 1 r) δ ≤ min 1 r := min_le_left _ _
    have h3 : 0 < min 1 r := lt_min zero_lt_one hr
    linarith
  have ht_lt_δ : t < δ := by
    have h1 : t ≤ min (min 1 r) δ / 2 := min_le_left _ _
    have h2 : min (min 1 r) δ ≤ δ := min_le_right _ _
    linarith
  -- Apply MVT on `[s, t]` and let `s → 0⁺`.
  have hslope_bound : ∀ s ∈ Ioo (0 : ℝ) t,
      Df q q - ε / 2 ≤ (ψ s - ψ t) / (t - s) := fun s hs => by
    have hsub : Icc s t ⊆ Icc 0 (min 1 r) := fun u hu =>
      ⟨hs.1.le.trans hu.1, hu.2.trans ht_lt_r.le⟩
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope ψ (fun u => -Df ((1 - u) • q) q) hs.2
      (hψ_cont.mono hsub) (fun u hu => hψ_deriv u ⟨hs.1.trans hu.1, hu.2.trans ht_lt_r⟩)
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hs.1.trans hc.1)]
      exact hc.2.trans ht_lt_δ
    have hc_near : dist (Df ((1 - c) • q) q) (Df q q) < ε / 2 :=
      hδ ⟨mem_ball.mpr hc_dist, hs.1.trans hc.1⟩
    rw [Real.dist_eq, abs_lt] at hc_near
    have hneg : (ψ s - ψ t) / (t - s) = Df ((1 - c) • q) q := by
      have hts : t - s ≠ 0 := sub_ne_zero.2 hs.2.ne'
      have h1 : (ψ t - ψ s) / (t - s) = -Df ((1 - c) • q) q := hceq.symm
      linarith [show (ψ s - ψ t) / (t - s) = -((ψ t - ψ s) / (t - s)) by ring]
    linarith
  have hlim_s : Tendsto (fun s : ℝ => (ψ s - ψ t) / (t - s)) (𝓝[>] 0)
      (𝓝 ((0 - ψ t) / (t - 0))) := by
    have hψ0' : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
      have h0 : ψ 0 = 0 := by simpa [ψ] using hfq
      have hlim : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
        (hψ_cont.continuousWithinAt ⟨le_rfl, (lt_min zero_lt_one hr).le⟩).tendsto.mono_left
          (nhdsWithin_le_iff.2 (by
            filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hr)] with u hu
            exact ⟨hu.1.le, hu.2.le⟩))
      rwa [h0] at hlim
    exact (hψ0'.sub_const (ψ t)).div
      ((tendsto_const_nhds.sub continuous_id.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (by linarith)
  have hge : Df q q - ε / 2 ≤ -ψ t / t := by
    have h := ge_of_tendsto hlim_s (by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with s hs
      exact hslope_bound s hs)
    simpa using h
  have hbar_t := hbar ((1 - t) • q) (hmem_D t ht_pos ht_lt_r)
  have hnorm1 : ‖(1 - t) • q‖ ^ 2 = (1 - t) ^ 2 := by
    rw [norm_smul, hq_norm, mul_one, Real.norm_of_nonneg (by
      have := ht_lt_r.trans_le (min_le_left _ _); linarith)]
  have hnorm2 : ‖(1 - t) • q - q‖ ^ 2 = t ^ 2 := by
    rw [show (1 - t) • q - q = (-t) • q by module, norm_smul, hq_norm, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
  rw [hnorm1, hnorm2] at hbar_t
  have hdiv_bar : -ψ t / t ≤ 2 * K₁ + (K₂ - K₁) * t := by
    rw [div_le_iff₀ ht_pos]
    change -f ((1 - t) • q) ≤ (2 * K₁ + (K₂ - K₁) * t) * t
    nlinarith
  have ht_err : (K₂ - K₁) * t ≤ ε / 2 := by
    have ht_le : t ≤ ε / (2 * (|K₁| + |K₂| + 1)) := min_le_right _ _
    have hK_le : K₂ - K₁ ≤ |K₁| + |K₂| + 1 := by
      have h1 := neg_abs_le K₁; have h2 := le_abs_self K₂; linarith
    have hpos : 0 < |K₁| + |K₂| + 1 := by positivity
    calc (K₂ - K₁) * t ≤ (|K₁| + |K₂| + 1) * t :=
          mul_le_mul_of_nonneg_right hK_le ht_pos.le
      _ ≤ (|K₁| + |K₂| + 1) * (ε / (2 * (|K₁| + |K₂| + 1))) :=
          mul_le_mul_of_nonneg_left ht_le hpos.le
      _ = ε / 2 := by field_simp [hpos.ne']
  linarith

/-- **Euler PDE identity**: if `v` solves `kHessianRoot k (D²v x) = g x` at `x`, then
`∑_{a,b} gradMat (kHessianRoot k) (D²v x) a b * ∂_a ∂_b v x = g x`. -/
theorem sum_gradMat_kHessianRoot_fderiv_fderiv_eq {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ n + 1) {v g : E → ℝ} {x : E} (hv : ContDiffAt ℝ 2 v x)
    (hv_cone : _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ kHessianCone (n := n) k)
    (hpde : kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ v) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = g x := by
  have hsym := hv.isSymmSndFDerivAt (by simp)
  have htr : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ v) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      (gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) *
        symMat (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [symMat_apply_of_symm hsym b a, hsym (EuclideanSpace.single b 1)]
  rw [htr, trace_gradMat_kHessianRoot_mul_self hk1 hkN hv_cone, hpde]

/-- Third Fréchet derivative symmetry in its first two arguments for a `C³` function. -/
theorem thirdFDeriv_swap_12 {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 3 v x) (u w z : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x u w z =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x w u z := by
  have h := (hv.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) u w
  exact congrArg (fun L : E →L[ℝ] ℝ => L z) h

/-- Third Fréchet derivative symmetry in its last two arguments for a `C³` function. -/
theorem thirdFDeriv_swap_23 {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 3 v x) (u w z : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x u w z =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x u z w := by
  have hev : ∀ᶠ y in 𝓝 x, _root_.fderiv ℝ (_root_.fderiv ℝ v) y w z =
      _root_.fderiv ℝ (_root_.fderiv ℝ v) y z w := by
    filter_upwards [hv.eventually (by norm_num)] with y hy
    exact (hy.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) w z
  have hD2 : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
    (((hv.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y w z)
      (((_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x).flip w).flip z) x := by
    have hc := (hD2.clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const z x)
    exact hc.congr_fderiv (by ext t; simp)
  have h2 : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y z w)
      (((_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x).flip z).flip w) x := by
    have hc := (hD2.clm_apply (hasFDerivAt_const z x)).clm_apply (hasFDerivAt_const w x)
    exact hc.congr_fderiv (by ext t; simp)
  have heq := (h1.congr_of_eventuallyEq (hev.mono fun _ h => h.symm)).unique h2
  simpa using congrArg (fun L : E →L[ℝ] ℝ => L u) heq

/-- **First-directional PDE differentiation**: if `v ∈ C³(Ω)` solves `kHessianRoot k (D²v) = g`
on an open set `Ω`, then for every fixed direction `e : E`, `y ↦ Dv(y)(e)` solves the linearized
PDE with right-hand side `Dg(x)(e)`. -/
theorem sum_gradMat_kHessianRoot_fderiv_fderiv_partial {k : ℕ} (hk1 : 1 ≤ k)
    {Ω : Set E} (hΩ : IsOpen Ω) {v g : E → ℝ} {x : E}
    (hv : ContDiffOn ℝ 3 v Ω)
    (hv_cone : ∀ y ∈ Ω, _root_.fderiv ℝ (_root_.fderiv ℝ v) y ∈ kHessianCone (n := n) k)
    (hg_diff : DifferentiableAt ℝ g x)
    (hpde : ∀ y ∈ Ω, kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) = g y)
    (hx : x ∈ Ω) (e : E) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ fun y => _root_.fderiv ℝ v y e) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      _root_.fderiv ℝ g x e := by
  have hv_at : ContDiffAt ℝ 3 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have hD2 : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
    (((hv_at.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hG : HasFDerivAt (kHessianRoot k)
      (_root_.fderiv ℝ (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x))
      (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) :=
    (((contDiffOn_kHessianRoot hk1).contDiffAt
      ((isOpen_kHessianCone k).mem_nhds (hv_cone x hx))).differentiableAt (by simp)).hasFDerivAt
  have hev : (fun y => kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) y))
      =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hpde y hy
  have hcomp := (hG.comp x hD2).congr_of_eventuallyEq hev.symm
  have heq := congrArg (fun L : E →L[ℝ] ℝ => L e) (hcomp.unique hg_diff.hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply] at heq
  rw [← heq, fderiv_bilin_eq_sum_gradMat]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  -- Show `∂_a ∂_b (y ↦ Dv y e) x = D³v x e e_a e_b`.
  have hev1 : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ v y e) =ᶠ[𝓝 x]
      fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y e := by
    filter_upwards [hv_at.eventually (by norm_num)] with y hy
    have hDw := ((hy.fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hsym := (hy.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)
    exact ((hDw.clm_apply (hasFDerivAt_const e y)).congr_fderiv
      (by ext u; simp [hsym.eq])).fderiv
  have heval : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y e)
      ((_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x).flip e) x := by
    have hc := hD2.clm_apply (hasFDerivAt_const e x)
    exact hc.congr_fderiv (by ext u w; simp)
  rw [hev1.fderiv_eq, heval.fderiv]
  simp only [ContinuousLinearMap.flip_apply]
  exact thirdFDeriv_swap_12 hv_at _ _ _

/-! ### 1. $C^0$, Boundary $C^1$, and Global $C^1$ A Priori Bounds -/

private lemma gradMat_kHessianRoot_psd_and_trace {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {v : E → ℝ}
    (hv_cone : ∀ x ∈ ball (0 : E) 1,
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ kHessianCone (n := n) k) :
    (∀ x ∈ ball (0 : E) 1,
      (gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)).PosSemidef) ∧
    (∀ x ∈ ball (0 : E) 1,
      1 ≤ (gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)).trace) :=
  ⟨fun x hx => (gradMat_kHessianRoot_posDef hk1 hkN (hv_cone x hx)).posSemidef,
    fun x hx => trace_gradMat_kHessianRoot_ge_one hk1 hkN (hv_cone x hx)⟩

/-- **$C^0$ and boundary $C^1$ a priori estimate**: on `B₁(0)`,
`|v - φ| ≤ K₀ (1 - ‖x‖²)` and `‖Dv q - Dφ q‖ ≤ 2 K₀` on `∂B₁(0)` for
`K₀ = (M_g₀ + (n + 1)² Mφ₂) / 2`. -/
theorem ball_kHessian_c0_bdry_c1_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {v φ g : E → ℝ} {Dv Dφ : E → E →L[ℝ] ℝ} {M_g₀ Mφ₂ : ℝ}
    (hMg0 : 0 ≤ M_g₀) (hMφ2 : 0 ≤ Mφ₂)
    (hv_cont : ContinuousOn v (closedBall (0 : E) 1))
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hv_c2 : ContDiffOn ℝ 2 v (ball (0 : E) 1))
    (hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x)
    (hφ_cont : ContinuousOn φ (closedBall (0 : E) 1))
    (hDφ_cont : ContinuousOn Dφ (closedBall (0 : E) 1))
    (hφ_c2 : ContDiffOn ℝ 2 φ (ball (0 : E) 1))
    (hDφ_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt φ (Dφ x) x)
    (hD2φ_bd : ∀ x ∈ ball (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hv_cone : ∀ x ∈ ball (0 : E) 1,
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ kHessianCone (n := n) k)
    (hpde : ∀ x ∈ ball (0 : E) 1,
      kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x)
    (hg_bd : ∀ x ∈ ball (0 : E) 1, |g x| ≤ M_g₀)
    (hbdry : ∀ q ∈ sphere (0 : E) 1, v q = φ q) :
    let K₀ : ℝ := (M_g₀ + (n + 1 : ℝ) ^ 2 * Mφ₂) / 2
    (∀ x ∈ closedBall (0 : E) 1, |v x - φ x| ≤ K₀ * (1 - ‖x‖ ^ 2)) ∧
    (∀ q ∈ sphere (0 : E) 1, ‖Dv q - Dφ q‖ ≤ 2 * K₀) := by
  intro K₀
  have hK0_nn : 0 ≤ K₀ := by positivity
  let a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x => gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)
  obtain ⟨ha_psd, ha_tr1⟩ := gradMat_kHessianRoot_psd_and_trace hk1 hkN hv_cone
  have hL_diff : ∀ x ∈ ball (0 : E) 1,
      |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ (v - φ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ 2 * K₀ * (a x).trace := by
    intro x hx
    have hvc : ContDiffAt ℝ 2 v x := hv_c2.contDiffAt (isOpen_ball.mem_nhds hx)
    have hφc : ContDiffAt ℝ 2 φ x := hφ_c2.contDiffAt (isOpen_ball.mem_nhds hx)
    have hsplit : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ (v - φ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        g x - ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) (x := x) (v := 0)
        (f := v) (g := φ) (r := -1) hvc hφc
      simp only [map_zero, add_zero] at hs
      have hsub_eq : v - φ = v + (-1 : ℝ) • φ := by ext y; simp [sub_eq_add_neg]
      rw [hsub_eq, hs, sum_gradMat_kHessianRoot_fderiv_fderiv_eq hk1 hkN hvc (hv_cone x hx)
        (hpde x hx)]
      ring
    rw [hsplit]
    have hφ_entry : ∀ i j : Fin (n + 1),
        |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mφ₂ := fun i j => by
      have he : ∀ c : Fin (n + 1), ‖EuclideanSpace.single c (1 : ℝ)‖ = 1 := fun c => by
        simp [PiLp.norm_single]
      rw [← Real.norm_eq_abs]
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
          ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single i 1)‖ * 1 := by
            simpa [he j] using ContinuousLinearMap.le_opNorm
              (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single i 1))
              (EuclideanSpace.single j 1)
        _ ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ * 1 * 1 := by
            gcongr
            simpa [he i] using ContinuousLinearMap.le_opNorm
              (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x) (EuclideanSpace.single i 1)
        _ ≤ Mφ₂ := by simpa using hD2φ_bd x hx
    have hLφ := abs_sum_psd_mul_le (ha_psd x hx) hMφ2 hφ_entry
    have hg1 : |g x| ≤ M_g₀ * (a x).trace :=
      (hg_bd x hx).trans (le_mul_of_one_le_right hMg0 (ha_tr1 x hx))
    calc |g x - ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
        ≤ |g x| + |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := abs_sub _ _
      _ ≤ M_g₀ * (a x).trace + ((n + 1 : ℝ) ^ 2 * Mφ₂) * (a x).trace := add_le_add hg1 hLφ
      _ = 2 * K₀ * (a x).trace := by simp only [K₀]; ring
  have hcl : closure (ball (0 : E) 1) = closedBall (0 : E) 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hK : IsCompact (closure (ball (0 : E) 1)) := by rw [hcl]; exact isCompact_closedBall 0 1
  have hbar_c2 : ContDiff ℝ 2 (fun y : E => (1 : ℝ) - ‖y‖ ^ 2) :=
    contDiff_const.sub ((contDiff_id.norm_sq ℝ).of_le (by norm_cast))
  have hc0 : ∀ x ∈ closedBall (0 : E) 1, |v x - φ x| ≤ K₀ * (1 - ‖x‖ ^ 2) := by
    have hupper : ∀ x ∈ closedBall (0 : E) 1, v x - φ x ≤ K₀ * (1 - ‖x‖ ^ 2) := by
      have hle := le_of_sum_mul_fderiv_fderiv_nonneg_on_open isOpen_ball hK ha_psd
        (fun x hx => lt_of_lt_of_le zero_lt_one (ha_tr1 x hx))
        (f := (v - φ) + (-K₀) • (fun y : E => (1 : ℝ) - ‖y‖ ^ 2)) (m := 0)
        (by
          rw [hcl]
          exact (hv_cont.sub hφ_cont).add (hbar_c2.continuous.continuousOn.const_smul (-K₀)))
        (fun x hx => ((hv_c2.contDiffAt (isOpen_ball.mem_nhds hx)).sub
          (hφ_c2.contDiffAt (isOpen_ball.mem_nhds hx))).add
          (hbar_c2.contDiffAt.const_smul (-K₀)))
        (fun x hx => by
          have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) (x := x) (v := 0)
            (f := v - φ) (g := fun y : E => (1 : ℝ) - ‖y‖ ^ 2) (r := -K₀)
            ((hv_c2.contDiffAt (isOpen_ball.mem_nhds hx)).sub
              (hφ_c2.contDiffAt (isOpen_ball.mem_nhds hx)))
            hbar_c2.contDiffAt
          simp only [map_zero, add_zero] at hs
          rw [hs, sum_mul_fderiv_fderiv_one_sub_norm_sq]
          have h1 := (abs_le.1 (hL_diff x hx)).1
          linarith)
        (fun q hq => by
          rw [hfr] at hq
          have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbdry q hq, hqn])
      intro x hx
      have h := hle x (by rwa [hcl])
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have hlower : ∀ x ∈ closedBall (0 : E) 1, -(v x - φ x) ≤ K₀ * (1 - ‖x‖ ^ 2) := by
      have hle := le_of_sum_mul_fderiv_fderiv_nonneg_on_open isOpen_ball hK ha_psd
        (fun x hx => lt_of_lt_of_le zero_lt_one (ha_tr1 x hx))
        (f := -(v - φ) + (-K₀) • (fun y : E => (1 : ℝ) - ‖y‖ ^ 2)) (m := 0)
        (by
          rw [hcl]
          exact (hv_cont.sub hφ_cont).neg.add (hbar_c2.continuous.continuousOn.const_smul (-K₀)))
        (fun x hx => ((hv_c2.contDiffAt (isOpen_ball.mem_nhds hx)).sub
          (hφ_c2.contDiffAt (isOpen_ball.mem_nhds hx))).neg.add
          (hbar_c2.contDiffAt.const_smul (-K₀)))
        (fun x hx => by
          have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) (x := x) (v := 0)
            (f := -(v - φ)) (g := fun y : E => (1 : ℝ) - ‖y‖ ^ 2) (r := -K₀)
            ((hv_c2.contDiffAt (isOpen_ball.mem_nhds hx)).sub
              (hφ_c2.contDiffAt (isOpen_ball.mem_nhds hx))).neg
            hbar_c2.contDiffAt
          have hneg := sum_mul_fderiv_fderiv_add_fderiv_neg (a x) (v - φ) x 0
          simp only [map_zero, add_zero] at hs hneg
          rw [hs, hneg, sum_mul_fderiv_fderiv_one_sub_norm_sq]
          have h2 := (abs_le.1 (hL_diff x hx)).2
          linarith)
        (fun q hq => by
          rw [hfr] at hq
          have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
          simp [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hbdry q hq, hqn])
      intro x hx
      have h := hle x (by rwa [hcl])
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    intro x hx
    exact abs_le.2 ⟨by linarith [hlower x hx], hupper x hx⟩
  refine ⟨hc0, fun q hq => ?_⟩
  have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hrad_pos : (Dv q - Dφ q) q ≤ 2 * K₀ :=
    fderiv_radial_le_of_local_quad_barrier (f := v - φ) (Df := Dv - Dφ) (r := 1)
      (K₁ := K₀) (K₂ := 0) hq zero_lt_one
      ((hv_cont.sub hφ_cont).mono inter_subset_left)
      ((hDv_cont.sub hDφ_cont).mono inter_subset_left)
      (fun x hx => (hDv_eq x hx.1).sub (hDφ_eq x hx.1))
      (by simp [hbdry q hq])
      (fun x hx => by
        have h := (abs_le.1 (hc0 x (ball_subset_closedBall hx.1))).1
        simp only [Pi.sub_apply, zero_mul, sub_zero]
        linarith)
  have hrad_neg : -((Dv q - Dφ q) q) ≤ 2 * K₀ := by
    have h := fderiv_radial_le_of_local_quad_barrier (f := -(v - φ)) (Df := -(Dv - Dφ)) (r := 1)
      (K₁ := K₀) (K₂ := 0) hq zero_lt_one
      ((hv_cont.sub hφ_cont).neg.mono inter_subset_left)
      ((hDv_cont.sub hDφ_cont).neg.mono inter_subset_left)
      (fun x hx => ((hDv_eq x hx.1).sub (hDφ_eq x hx.1)).neg)
      (by simp [hbdry q hq])
      (fun x hx => by
        have h := (abs_le.1 (hc0 x (ball_subset_closedBall hx.1))).2
        simp only [Pi.neg_apply, Pi.sub_apply, zero_mul, sub_zero]
        linarith)
    simpa using h
  have hrad_abs : |(Dv q - Dφ q) q| ≤ 2 * K₀ := abs_le.2 ⟨by linarith, hrad_pos⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have htan : (Dv q - Dφ q) (u - ⟪u, q⟫ • q) = 0 := by
    refine ball_jet_tangential_fderiv_eq_zero (h := v - φ) (Dh := Dv - Dφ)
      (hv_cont.sub hφ_cont) (hDv_cont.sub hDφ_cont)
      (fun x hx => (hDv_eq x hx).sub (hDφ_eq x hx))
      (fun p hp => by simp [hbdry p hp]) hq ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hqn, one_pow,
      mul_one, real_inner_comm, sub_self]
  have hu_eq : (Dv q - Dφ q) u = ⟪u, q⟫ * (Dv q - Dφ q) q := by
    have hsplit : u = (u - ⟪u, q⟫ • q) + ⟪u, q⟫ • q := by simp
    conv_lhs => rw [hsplit]
    rw [map_add, htan, zero_add, map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hu_eq, abs_mul]
  have hinner : |⟪u, q⟫| ≤ ‖u‖ := by
    simpa [hqn, mul_one] using abs_real_inner_le_norm u q
  calc |⟪u, q⟫| * |(Dv q - Dφ q) q| ≤ ‖u‖ * (2 * K₀) :=
        mul_le_mul hinner hrad_abs (abs_nonneg _) (norm_nonneg u)
    _ = 2 * K₀ * ‖u‖ := mul_comm _ _

/-- **Global $C^1$ a priori estimate** on `closedBall 0 1` from the boundary gradient bound and
`‖Dg‖ ≤ M_g₁`. -/
theorem ball_kHessian_global_c1_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {v g : E → ℝ} {Dv : E → E →L[ℝ] ℝ} {M_bdry M_g₁ : ℝ}
    (hMb : 0 ≤ M_bdry) (hMg1 : 0 ≤ M_g₁)
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hv_c3 : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x)
    (hv_cone : ∀ x ∈ ball (0 : E) 1,
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ kHessianCone (n := n) k)
    (hg_diff : ∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x)
    (hpde : ∀ x ∈ ball (0 : E) 1,
      kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x)
    (hDg_bd : ∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁)
    (hDv_bdry : ∀ q ∈ sphere (0 : E) 1, ‖Dv q‖ ≤ M_bdry) :
    ∀ x ∈ closedBall (0 : E) 1, ‖Dv x‖ ≤ (n + 1 : ℝ) * (M_bdry + M_g₁ / 2) := by
  let a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x => gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)
  obtain ⟨ha_psd, ha_tr1⟩ := gradMat_kHessianRoot_psd_and_trace hk1 hkN hv_cone
  have hcl : closure (ball (0 : E) 1) = closedBall (0 : E) 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hK : IsCompact (closure (ball (0 : E) 1)) := by rw [hcl]; exact isCompact_closedBall 0 1
  have hbar_c2 : ContDiff ℝ 2 (fun y : E => ‖y‖ ^ 2 - (1 : ℝ)) :=
    ((contDiff_id.norm_sq ℝ).of_le (by norm_cast)).sub contDiff_const
  have hcomp_bd : ∀ (i : Fin (n + 1)) (x : E), x ∈ closedBall (0 : E) 1 →
      |Dv x (EuclideanSpace.single i 1)| ≤ M_bdry + M_g₁ / 2 := by
    intro i x hx
    set e : E := EuclideanSpace.single i 1
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    let wi : E → ℝ := fun y => Dv y e
    have hwi_eq : ∀ y ∈ ball (0 : E) 1, wi y = _root_.fderiv ℝ v y e := fun y hy => by
      simp [wi, (hDv_eq y hy).fderiv]
    have hwi_cont : ContinuousOn wi (closedBall (0 : E) 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).continuous).comp_continuousOn hDv_cont
    have hwi_c2 : ∀ y ∈ ball (0 : E) 1, ContDiffAt ℝ 2 wi y := fun y hy => by
      have hev : wi =ᶠ[𝓝 y] fun z => _root_.fderiv ℝ v z e := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hwi_eq z hz
      exact (((hv_c3.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 2)
        (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq hev
    have hL_wi : ∀ y ∈ ball (0 : E) 1,
        ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          a y r s * _root_.fderiv ℝ (_root_.fderiv ℝ wi) y
            (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) =
          _root_.fderiv ℝ g y e := fun y hy => by
      have hev : wi =ᶠ[𝓝 y] fun z => _root_.fderiv ℝ v z e := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hwi_eq z hz
      have hfd2 : _root_.fderiv ℝ (_root_.fderiv ℝ wi) y =
          _root_.fderiv ℝ (_root_.fderiv ℝ fun z => _root_.fderiv ℝ v z e) y :=
        hev.fderiv.fderiv_eq
      rw [hfd2]
      exact sum_gradMat_kHessianRoot_fderiv_fderiv_partial hk1 isOpen_ball hv_c3 hv_cone
        (hg_diff y hy) hpde hy e
    have hLbar : ∀ y : E,
        ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          a y r s * _root_.fderiv ℝ (_root_.fderiv ℝ fun z : E => ‖z‖ ^ 2 - (1 : ℝ)) y
            (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) = 2 * (a y).trace := fun y => by
      have hf : (fun z : E => ‖z‖ ^ 2 - (1 : ℝ)) =
          -(fun z : E => (1 : ℝ) - ‖z‖ ^ 2) := by
        ext z; simp
      rw [hf]
      have hneg := sum_mul_fderiv_fderiv_add_fderiv_neg
        (a y) (fun z : E => (1 : ℝ) - ‖z‖ ^ 2) y 0
      simp only [map_zero, add_zero] at hneg
      rw [hneg, sum_mul_fderiv_fderiv_one_sub_norm_sq]; ring
    have hDge : ∀ y ∈ ball (0 : E) 1,
        |_root_.fderiv ℝ g y e| ≤ M_g₁ * (a y).trace := fun y hy => by
      have h1 : |_root_.fderiv ℝ g y e| ≤ M_g₁ := by
        rw [← Real.norm_eq_abs]
        calc ‖_root_.fderiv ℝ g y e‖ ≤ ‖_root_.fderiv ℝ g y‖ * ‖e‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_g₁ * 1 := by
              rw [he_norm]; exact mul_le_mul_of_nonneg_right (hDg_bd y hy) zero_le_one
          _ = M_g₁ := mul_one _
      exact h1.trans (le_mul_of_one_le_right hMg1 (ha_tr1 y hy))
    have hbdry_wi : ∀ q ∈ sphere (0 : E) 1, |wi q| ≤ M_bdry := fun q hq => by
      rw [← Real.norm_eq_abs]
      calc ‖Dv q e‖ ≤ ‖Dv q‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_bdry * 1 := by
            rw [he_norm]; exact mul_le_mul_of_nonneg_right (hDv_bdry q hq) zero_le_one
        _ = M_bdry := mul_one _
    have hup : wi x ≤ M_bdry + M_g₁ / 2 := by
      have hle := le_of_sum_mul_fderiv_fderiv_nonneg_on_open isOpen_ball hK ha_psd
        (fun y hy => lt_of_lt_of_le zero_lt_one (ha_tr1 y hy))
        (f := wi + (M_g₁ / 2) • (fun z : E => ‖z‖ ^ 2 - (1 : ℝ))) (m := M_bdry)
        (by rw [hcl]; exact hwi_cont.add (hbar_c2.continuous.continuousOn.const_smul (M_g₁ / 2)))
        (fun y hy => (hwi_c2 y hy).add (hbar_c2.contDiffAt.const_smul (M_g₁ / 2)))
        (fun y hy => by
          have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a y) (x := y) (v := 0)
            (f := wi) (g := fun z : E => ‖z‖ ^ 2 - (1 : ℝ)) (r := M_g₁ / 2)
            (hwi_c2 y hy) hbar_c2.contDiffAt
          simp only [map_zero, add_zero] at hs
          rw [hs, hL_wi y hy, hLbar y]
          have h1 := (abs_le.1 (hDge y hy)).1
          linarith)
        (fun q hq => by
          rw [hfr] at hq
          have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
          have hb := (abs_le.1 (hbdry_wi q hq)).2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqn, one_pow, sub_self, mul_zero,
            add_zero]
          exact hb)
        x (by rwa [hcl])
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
      have hx_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      nlinarith
    have hlo : -wi x ≤ M_bdry + M_g₁ / 2 := by
      have hle := le_of_sum_mul_fderiv_fderiv_nonneg_on_open isOpen_ball hK ha_psd
        (fun y hy => lt_of_lt_of_le zero_lt_one (ha_tr1 y hy))
        (f := -wi + (M_g₁ / 2) • (fun z : E => ‖z‖ ^ 2 - (1 : ℝ))) (m := M_bdry)
        (by
          rw [hcl]
          exact hwi_cont.neg.add (hbar_c2.continuous.continuousOn.const_smul (M_g₁ / 2)))
        (fun y hy => (hwi_c2 y hy).neg.add (hbar_c2.contDiffAt.const_smul (M_g₁ / 2)))
        (fun y hy => by
          have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a y) (x := y) (v := 0)
            (f := -wi) (g := fun z : E => ‖z‖ ^ 2 - (1 : ℝ)) (r := M_g₁ / 2)
            (hwi_c2 y hy).neg hbar_c2.contDiffAt
          have hneg := sum_mul_fderiv_fderiv_add_fderiv_neg (a y) wi y 0
          simp only [map_zero, add_zero] at hs hneg
          rw [hs, hneg, hL_wi y hy, hLbar y]
          have h2 := (abs_le.1 (hDge y hy)).2
          linarith)
        (fun q hq => by
          rw [hfr] at hq
          have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
          have hb := (abs_le.1 (hbdry_wi q hq)).1
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hqn, one_pow,
            sub_self, mul_zero, add_zero]
          linarith)
        x (by rwa [hcl])
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hle
      have hx_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      nlinarith
    exact abs_le.2 ⟨by linarith, hup⟩
  intro x hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hexp : Dv x u = ∑ i : Fin (n + 1), u i * Dv x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr u]
    simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [Real.norm_eq_abs, hexp]
  calc |∑ i : Fin (n + 1), u i * Dv x (EuclideanSpace.single i 1)|
      ≤ ∑ i : Fin (n + 1), |u i * Dv x (EuclideanSpace.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n + 1), ‖u‖ * (M_bdry + M_g₁ / 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hui : |u i| ≤ ‖u‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        exact mul_le_mul hui (hcomp_bd i x hx) (abs_nonneg _) (norm_nonneg u)
    _ = (n + 1 : ℝ) * (M_bdry + M_g₁ / 2) * ‖u‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### 2. Boundary Tangential and Mixed $C^2$ A Priori Bounds -/

/-- **Boundary mixed $C^2$ a priori estimate**: for every `q ∈ ∂B₁(0)` and `i, j`,
`|(D2v q - D2φ q) q (rotGen i j q)| ≤ M_g₁ + (n + 1)² * (Mφ₃ + 2 * Mφ₂)`. -/
theorem ball_kHessian_bdry_mixed_c2_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {v φ g : E → ℝ} {Dv Dφ : E → E →L[ℝ] ℝ} {D2v D2φ : E → Bilin}
    {M_g₁ Mφ₂ Mφ₃ : ℝ} (hMg1 : 0 ≤ M_g₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃)
    (hv_cont : ContinuousOn v (closedBall (0 : E) 1))
    (hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1))
    (hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1))
    (hv_c3 : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x)
    (hD2v_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x)
    (hφ_cont : ContinuousOn φ (closedBall (0 : E) 1))
    (hDφ_cont : ContinuousOn Dφ (closedBall (0 : E) 1))
    (hD2φ_cont : ContinuousOn D2φ (closedBall (0 : E) 1))
    (hφ_c3 : ContDiffOn ℝ 3 φ (ball (0 : E) 1))
    (hDφ_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt φ (Dφ x) x)
    (hD2φ_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dφ (D2φ x) x)
    (hD2φ_bd : ∀ x ∈ ball (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hD3φ_bd : ∀ x ∈ ball (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃)
    (hv_cone : ∀ x ∈ ball (0 : E) 1,
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ kHessianCone (n := n) k)
    (hg_diff : ∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x)
    (hpde : ∀ x ∈ ball (0 : E) 1,
      kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x)
    (hDg_bd : ∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁)
    (hbdry : ∀ q ∈ sphere (0 : E) 1, v q = φ q)
    (i j : Fin (n + 1)) {q : E} (hq : q ∈ sphere (0 : E) 1) :
    |(D2v q - D2φ q) q (rotGen i j q)| ≤
      M_g₁ + (n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) := by
  set K_mix : ℝ := (M_g₁ + (n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂)) / 2
  have hKmix_nn : 0 ≤ K_mix := by positivity
  let a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x => gradMat (kHessianRoot k) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)
  obtain ⟨ha_psd, ha_tr1⟩ := gradMat_kHessianRoot_psd_and_trace hk1 hkN hv_cone
  set R : E → ℝ := rotDeriv (Dv - Dφ) i j
  have hR_cont : ContinuousOn R (closedBall (0 : E) 1) :=
    continuousOn_rotDeriv (hDv_cont.sub hDφ_cont) i j
  have hR_zero : ∀ p ∈ sphere (0 : E) 1, R p = 0 := fun p hp =>
    ball_jet_rotDeriv_eq_zero_of_mem_sphere (hv_cont.sub hφ_cont) (hDv_cont.sub hDφ_cont)
      (fun x hx => (hDv_eq x hx).sub (hDφ_eq x hx)) (fun s hs => by simp [hbdry s hs]) i j hp
  have hR_eq : ∀ x ∈ ball (0 : E) 1,
      R x = rotDeriv (_root_.fderiv ℝ v) i j x -
        rotDeriv (_root_.fderiv ℝ φ) i j x := fun x hx => by
    simp only [R, rotDeriv_apply, Pi.sub_apply, sub_apply,
      (hDv_eq x hx).fderiv, (hDφ_eq x hx).fderiv]
  have hR_c2 : ∀ x ∈ ball (0 : E) 1, ContDiffAt ℝ 2 R x := fun x hx => by
    have hev : R =ᶠ[𝓝 x] fun y =>
        rotDeriv (_root_.fderiv ℝ v) i j y - rotDeriv (_root_.fderiv ℝ φ) i j y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hR_eq y hy
    exact (((contDiffOn_rotDeriv isOpen_ball hv_c3 i j).contDiffAt (isOpen_ball.mem_nhds hx)).sub
      ((contDiffOn_rotDeriv isOpen_ball hφ_c3 i j).contDiffAt
        (isOpen_ball.mem_nhds hx))).congr_of_eventuallyEq hev
  have hL_R : ∀ x ∈ ball (0 : E) 1,
      |∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
        a x r s * _root_.fderiv ℝ (_root_.fderiv ℝ R) x
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)| ≤ 2 * K_mix * (a x).trace := by
    intro x hx
    have hev : R =ᶠ[𝓝 x] fun y =>
        rotDeriv (_root_.fderiv ℝ v) i j y - rotDeriv (_root_.fderiv ℝ φ) i j y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hR_eq y hy
    have hfd2 : _root_.fderiv ℝ (_root_.fderiv ℝ R) x =
        _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j -
          rotDeriv (_root_.fderiv ℝ φ) i j)) x :=
      hev.fderiv.fderiv_eq
    have hRv_c2 := (contDiffOn_rotDeriv isOpen_ball hv_c3 i j).contDiffAt (isOpen_ball.mem_nhds hx)
    have hRφ_c2 :=
      (contDiffOn_rotDeriv isOpen_ball hφ_c3 i j).contDiffAt (isOpen_ball.mem_nhds hx)
    have hsplit : ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
        a x r s * _root_.fderiv ℝ (_root_.fderiv ℝ R) x
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) =
        _root_.fderiv ℝ g x (rotGen i j x) -
          ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
            a x r s * _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
      rw [hfd2]
      have hsub_eq : rotDeriv (_root_.fderiv ℝ v) i j - rotDeriv (_root_.fderiv ℝ φ) i j =
          rotDeriv (_root_.fderiv ℝ v) i j +
            (-1 : ℝ) • rotDeriv (_root_.fderiv ℝ φ) i j := by
        ext y; simp [sub_eq_add_neg]
      have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) (x := x) (v := 0)
        (f := rotDeriv (_root_.fderiv ℝ v) i j)
        (g := rotDeriv (_root_.fderiv ℝ φ) i j) (r := -1) hRv_c2 hRφ_c2
      simp only [map_zero, add_zero] at hs
      have hLv : ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          a x r s * _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x
            (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) =
          _root_.fderiv ℝ g x (rotGen i j x) :=
        sum_gradMat_fderiv_fderiv_rotDeriv (isOpen_kHessianCone k)
          ((contDiffOn_kHessianRoot hk1).differentiableOn (by simp))
          (fun Q B _ _ => kHessianRoot_conjBilin k Q B)
          hv_c3 hv_cone (hg_diff x hx) hpde hx i j
      rw [hsub_eq, hs, hLv]; ring
    rw [hsplit]
    have hRφ_entry : ∀ r s : Fin (n + 1),
        |_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)| ≤
            Mφ₃ + 2 * Mφ₂ := fun r s => by
      rw [fderiv_fderiv_rotDeriv_eq isOpen_ball hφ_c3 hx i j]
      have he : ∀ c : Fin (n + 1), ‖EuclideanSpace.single c (1 : ℝ)‖ = 1 := fun c => by
        simp [PiLp.norm_single]
      have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
      have hrot_x : ‖rotGen i j x‖ ≤ 1 := (norm_rotGen_apply_le i j x).trans hx1
      have hrot_e : ∀ c : Fin (n + 1), ‖rotGen i j (EuclideanSpace.single c 1)‖ ≤ 1 :=
        fun c => (norm_rotGen_apply_le i j _).trans (he c).le
      have ht1 : |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x
          (rotGen i j x) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)| ≤ Mφ₃ := by
        rw [← Real.norm_eq_abs]
        calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x
              (rotGen i j x) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)‖
            ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x
                (rotGen i j x) (EuclideanSpace.single r 1)‖ * 1 := by
              simpa [he s] using ContinuousLinearMap.le_opNorm
                (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x
                  (rotGen i j x) (EuclideanSpace.single r 1))
                (EuclideanSpace.single s (1 : ℝ))
          _ ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x
                (rotGen i j x)‖ * 1 * 1 := by
              gcongr
              simpa [he r] using ContinuousLinearMap.le_opNorm
                (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x))
                (EuclideanSpace.single r (1 : ℝ))
          _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ *
                ‖rotGen i j x‖) * 1 * 1 := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mφ₃ * 1 * 1 * 1 := by gcongr; exact hD3φ_bd x hx
          _ = Mφ₃ := by ring
      have ht2 : |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
          (rotGen i j (EuclideanSpace.single r 1)) (EuclideanSpace.single s 1)| ≤ Mφ₂ := by
        rw [← Real.norm_eq_abs]
        calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
              (rotGen i j (EuclideanSpace.single r 1)) (EuclideanSpace.single s 1)‖
            ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
                (rotGen i j (EuclideanSpace.single r 1))‖ * 1 := by
              simpa [he s] using ContinuousLinearMap.le_opNorm
                (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
                  (rotGen i j (EuclideanSpace.single r 1)))
                (EuclideanSpace.single s (1 : ℝ))
          _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ *
                ‖rotGen i j (EuclideanSpace.single r 1)‖) * 1 := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mφ₂ * 1 * 1 := by
              gcongr
              · exact hD2φ_bd x hx
              · exact hrot_e r
          _ = Mφ₂ := by ring
      have ht3 : |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
          (EuclideanSpace.single r 1) (rotGen i j (EuclideanSpace.single s 1))| ≤ Mφ₂ := by
        rw [← Real.norm_eq_abs]
        calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x
              (EuclideanSpace.single r 1) (rotGen i j (EuclideanSpace.single s 1))‖
            ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single r 1)‖ *
                ‖rotGen i j (EuclideanSpace.single s 1)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ * 1) * 1 := by
              gcongr
              · simpa [he r] using ContinuousLinearMap.le_opNorm
                  (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x)
                  (EuclideanSpace.single r (1 : ℝ))
              · exact hrot_e s
          _ ≤ Mφ₂ * 1 * 1 := by gcongr; exact hD2φ_bd x hx
          _ = Mφ₂ := by ring
      calc |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) +
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single r 1))
              (EuclideanSpace.single s 1) +
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single r 1)
              (rotGen i j (EuclideanSpace.single s 1))|
          ≤ |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) +
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single r 1))
              (EuclideanSpace.single s 1)| +
            |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single r 1)
              (rotGen i j (EuclideanSpace.single s 1))| := abs_add_le _ _
        _ ≤ |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)| +
            |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single r 1))
              (EuclideanSpace.single s 1)| +
            |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single r 1)
              (rotGen i j (EuclideanSpace.single s 1))| := by
            gcongr
            exact abs_add_le _ _
        _ ≤ Mφ₃ + 2 * Mφ₂ := by linarith
    have hLRφ := abs_sum_psd_mul_le (ha_psd x hx) (by positivity) hRφ_entry
    have hDg_x : |_root_.fderiv ℝ g x (rotGen i j x)| ≤ M_g₁ * (a x).trace := by
      have h1 : |_root_.fderiv ℝ g x (rotGen i j x)| ≤ M_g₁ := by
        rw [← Real.norm_eq_abs]
        calc ‖_root_.fderiv ℝ g x (rotGen i j x)‖
            ≤ ‖_root_.fderiv ℝ g x‖ * ‖rotGen i j x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_g₁ * 1 := by
              gcongr
              · exact hDg_bd x hx
              · exact (norm_rotGen_apply_le i j x).trans (mem_ball_zero_iff.1 hx).le
          _ = M_g₁ := mul_one _
      exact h1.trans (le_mul_of_one_le_right hMg1 (ha_tr1 x hx))
    calc |_root_.fderiv ℝ g x (rotGen i j x) -
            ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
              a x r s * _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
                (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)|
        ≤ |_root_.fderiv ℝ g x (rotGen i j x)| +
            |∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
              a x r s * _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
                (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)| := abs_sub _ _
      _ ≤ M_g₁ * (a x).trace +
            ((n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂)) * (a x).trace := add_le_add hDg_x hLRφ
      _ = 2 * K_mix * (a x).trace := by simp only [K_mix]; ring
  have hcl : closure (ball (0 : E) 1) = closedBall (0 : E) 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hK : IsCompact (closure (ball (0 : E) 1)) := by rw [hcl]; exact isCompact_closedBall 0 1
  have hbar_c2 : ContDiff ℝ 2 (fun y : E => (1 : ℝ) - ‖y‖ ^ 2) :=
    contDiff_const.sub ((contDiff_id.norm_sq ℝ).of_le (by norm_cast))
  have hR_bar : ∀ x ∈ ball (0 : E) 1, |R x| ≤ (2 * K_mix) * ballDist x := by
    have hup : ∀ x ∈ closedBall (0 : E) 1, R x ≤ K_mix * (1 - ‖x‖ ^ 2) := by
      have hle := le_of_sum_mul_fderiv_fderiv_nonneg_on_open isOpen_ball hK ha_psd
        (fun x hx => lt_of_lt_of_le zero_lt_one (ha_tr1 x hx))
        (f := R + (-K_mix) • (fun y : E => (1 : ℝ) - ‖y‖ ^ 2)) (m := 0)
        (by rw [hcl]; exact hR_cont.add (hbar_c2.continuous.continuousOn.const_smul (-K_mix)))
        (fun x hx => (hR_c2 x hx).add (hbar_c2.contDiffAt.const_smul (-K_mix)))
        (fun x hx => by
          have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) (x := x) (v := 0)
            (f := R) (g := fun y : E => (1 : ℝ) - ‖y‖ ^ 2) (r := -K_mix)
            (hR_c2 x hx) hbar_c2.contDiffAt
          simp only [map_zero, add_zero] at hs
          rw [hs, sum_mul_fderiv_fderiv_one_sub_norm_sq]
          have h1 := (abs_le.1 (hL_R x hx)).1
          linarith)
        (fun p hp => by
          rw [hfr] at hp
          have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR_zero p hp, hpn])
      intro x hx
      have h := hle x (by rwa [hcl])
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have hlo : ∀ x ∈ closedBall (0 : E) 1, -R x ≤ K_mix * (1 - ‖x‖ ^ 2) := by
      have hle := le_of_sum_mul_fderiv_fderiv_nonneg_on_open isOpen_ball hK ha_psd
        (fun x hx => lt_of_lt_of_le zero_lt_one (ha_tr1 x hx))
        (f := -R + (-K_mix) • (fun y : E => (1 : ℝ) - ‖y‖ ^ 2)) (m := 0)
        (by rw [hcl]; exact hR_cont.neg.add (hbar_c2.continuous.continuousOn.const_smul (-K_mix)))
        (fun x hx => (hR_c2 x hx).neg.add (hbar_c2.contDiffAt.const_smul (-K_mix)))
        (fun x hx => by
          have hs := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) (x := x) (v := 0)
            (f := -R) (g := fun y : E => (1 : ℝ) - ‖y‖ ^ 2) (r := -K_mix)
            (hR_c2 x hx).neg hbar_c2.contDiffAt
          have hneg := sum_mul_fderiv_fderiv_add_fderiv_neg (a x) R x 0
          simp only [map_zero, add_zero] at hs hneg
          rw [hs, hneg, sum_mul_fderiv_fderiv_one_sub_norm_sq]
          have h2 := (abs_le.1 (hL_R x hx)).2
          linarith)
        (fun p hp => by
          rw [hfr] at hp
          have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
          simp [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hR_zero p hp, hpn])
      intro x hx
      have h := hle x (by rwa [hcl])
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    intro x hx
    have hx_cl := ball_subset_closedBall hx
    have habs : |R x| ≤ K_mix * (1 - ‖x‖ ^ 2) :=
      abs_le.2 ⟨by linarith [hlo x hx_cl], hup x hx_cl⟩
    have hdist : 1 - ‖x‖ ^ 2 = 2 * ballDist x := by
      rw [ballDist_def]; ring
    calc |R x| ≤ K_mix * (1 - ‖x‖ ^ 2) := habs
      _ = (2 * K_mix) * ballDist x := by rw [hdist]; ring
  have hres := abs_secondFDeriv_rotGen_le_of_ballDist_bound (h := v - φ) (Dh := Dv - Dφ)
    (D2h := D2v - D2φ) (hv_cont.sub hφ_cont) (hDv_cont.sub hDφ_cont) (hD2v_cont.sub hD2φ_cont)
    (fun x hx => (hDv_eq x hx).sub (hDφ_eq x hx))
    (fun x hx => (hD2v_eq x hx).sub (hD2φ_eq x hx))
    (fun p hp => by simp [hbdry p hp]) i j hq hR_bar
  have h2K : 2 * K_mix = M_g₁ + (n + 1 : ℝ) ^ 2 * (Mφ₃ + 2 * Mφ₂) := by
    simp only [K_mix]; ring
  simpa [h2K] using hres

end TauCeti.PDE
