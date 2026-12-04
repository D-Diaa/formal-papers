/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Viscosity $k$-Subharmonic Functions and Touch-Above Equivalence

Establishes the structural theory of viscosity $k$-subharmonic functions
`TauCeti.PDE.IsKSubharmonicOn` on open subsets $\Omega \subseteq \mathbb{R}^{n+1}$
($1 \le k \le n + 1$):

1. **Viscosity touch-above equivalence**: `u` is viscosity $k$-subharmonic on open `Ω` iff `u < ⊤`,
   `u` is upper semicontinuous on `Ω`, and every `C²` test function `φ` touching `u` from above at
   `x₀ ∈ Ω` satisfies `IsKAdmissibleMatrix k (euclidHessian φ x₀)`.
2. **Consequences**: equivalence with `D²u ∈ \overline{\Gamma}_k` for `C²` functions, locality on
   open covers, closure under `max`, uniform limits, addition of `C²` convex functions, viscosity
   $k$-subharmonicity of `ballKHessianSol`, comparison against `ballKHessianSol k x₀ R φ 0`, and
   $A$-subharmonicity for every positive definite dual-admissible matrix $A$.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

section ViscosityTouchAbove

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- Restriction of viscosity $k$-subharmonicity to a subset. -/
theorem isKSubharmonicOn_mono_set {k : ℕ} {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂)
    {u : E → EReal} (hu : IsKSubharmonicOn k Ω₂ u) :
    IsKSubharmonicOn k Ω₁ u :=
  (isKSubharmonicOn_iff u).mpr
    ⟨fun _ hx => hu.lt_top (hsub hx), hu.upperSemicontinuousOn.mono hsub,
      fun D hD _ hv_c2 hv_cont hv_op hbdry _ hx =>
        let hD' := (isPrecompactSubdomain_iff D Ω₁).mp hD
        hu.comparison ((isPrecompactSubdomain_iff D Ω₂).mpr ⟨hD'.1, hD'.2.1, hD'.2.2.trans hsub⟩)
          hv_c2 hv_cont hv_op hbdry hx⟩

/-- Adding a continuous real-valued function to an upper semicontinuous `EReal`-valued function
preserves upper semicontinuity. -/
private lemma upperSemicontinuousOn_ereal_add_coe {S : Set E} {u : E → EReal} {f : E → ℝ}
    (hu : UpperSemicontinuousOn u S) (hf : ContinuousOn f S) :
    UpperSemicontinuousOn (fun x => u x + (f x : EReal)) S := by
  intro x hx b hb
  cases b using EReal.rec with
  | bot => exact absurd hb (not_lt_of_ge bot_le)
  | top =>
    have hux : u x < ⊤ := by
      by_contra hnot
      have htop : u x = ⊤ := eq_top_iff.mpr (not_lt.mp hnot)
      dsimp only at hb
      rw [htop, EReal.top_add_coe] at hb
      exact lt_irrefl ⊤ hb
    obtain ⟨c, hc⟩ : ∃ c : ℝ, u x < (c : EReal) := by
      cases hxval : u x using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => rw [hxval] at hux; exact absurd hux (lt_irrefl ⊤)
    filter_upwards [hu x hx (c : EReal) hc] with y hy
    exact (add_le_add hy.le (le_refl (f y : EReal))).trans_lt
      (by rw [← EReal.coe_add]; exact EReal.coe_lt_top _)
  | coe r =>
    obtain ⟨c, huc, hcr⟩ : ∃ c : ℝ, u x < (c : EReal) ∧ c < r - f x := by
      dsimp only at hb
      cases hxval : u x using EReal.rec with
      | bot => exact ⟨r - f x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top =>
        rw [hxval, EReal.top_add_coe] at hb
        exact absurd hb (not_lt_of_ge le_top)
      | coe a =>
        rw [hxval, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hb
        exact ⟨(a + (r - f x)) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    have hε : 0 < r - f x - c := by linarith
    have hf_ev : ∀ᶠ y in 𝓝[S] x, f y < f x + (r - f x - c) :=
      (hf x hx).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hu x hx (c : EReal) huc, hf_ev] with y hyu hyf
    have h1 : u y + (f y : EReal) ≤ (c : EReal) + (f y : EReal) :=
      add_le_add hyu.le (le_refl _)
    have h2 : ((c + f y : ℝ) : EReal) < (r : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    exact h1.trans_lt (by rw [← EReal.coe_add]; exact h2)

/-- Subtracting a continuous real-valued function from an upper semicontinuous `EReal`-valued
function preserves upper semicontinuity. -/
private lemma upperSemicontinuousOn_ereal_sub_coe {S : Set E} {u : E → EReal} {f : E → ℝ}
    (hu : UpperSemicontinuousOn u S) (hf : ContinuousOn f S) :
    UpperSemicontinuousOn (fun x => u x - (f x : EReal)) S := by
  convert upperSemicontinuousOn_ereal_add_coe hu hf.neg using 1
  ext x
  simp only [Pi.neg_apply, EReal.coe_neg, sub_eq_add_neg]

/-- Second-order Taylor remainder bound for a `C²` function at an interior point: if
`A := euclidHessian φ x₀` and `ε > 0`, then near `x₀` we have
`|φ y - (φ x₀ + fderiv ℝ φ x₀ (y - x₀) + (1/2) * (y - x₀) ⬝ᵥ (A *ᵥ (y - x₀)))| ≤ ε * ‖y - x₀‖²`. -/
private lemma taylor_quad_approx_of_contDiffAt {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closedBall x₀ r,
      |φ y - (φ x₀ + _root_.fderiv ℝ φ x₀ (y - x₀) +
        (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (euclidHessian φ x₀ *ᵥ (y - x₀).ofLp)))| ≤
      ε * ‖y - x₀‖ ^ 2 := by
  have hcont2 : ContinuousAt (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x₀ :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hdiff2 : ∀ᶠ z in 𝓝 x₀, ContDiffAt ℝ 2 φ z := hφ.eventually (by norm_num)
  have hball_ev : ∀ᶠ z in 𝓝 x₀,
      dist (_root_.fderiv ℝ (_root_.fderiv ℝ φ) z) (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀) < ε :=
    hcont2.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp (hball_ev.and hdiff2)
  set r : ℝ := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  have hsym0 := hφ.isSymmSndFDerivAt (by norm_num)
  have hmat0 := symMat_hessianMatrix hφ
  have hquad0 : ∀ v : E,
      _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v = v.ofLp ⬝ᵥ (euclidHessian φ x₀ *ᵥ v.ofLp) := by
    intro v
    have hv_exp : v = ∑ j : Fin (n + 1), v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv_exp]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : euclidHessian φ x₀ i j =
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
      rw [← hmat0, symMat_apply_of_symm hsym0]
    rw [hij, hsym0 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
    ring
  refine ⟨r, hr, fun y hy => ?_⟩
  set v : E := y - x₀
  have hv_le : ‖v‖ ≤ r := by simpa [v, mem_closedBall, dist_eq_norm] using hy
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • v ∈ ball x₀ r₁ := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have h1 : t * ‖v‖ ≤ 1 * r := mul_le_mul ht.2 hv_le (norm_nonneg v) zero_le_one
    dsimp only [r] at h1
    linarith
  let g : ℝ → ℝ := fun t =>
    φ (x₀ + t • v) - (φ x₀ + t * _root_.fderiv ℝ φ x₀ v +
      (1 / 2 : ℝ) * t ^ 2 * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v)
  let g' : ℝ → ℝ := fun t =>
    _root_.fderiv ℝ φ (x₀ + t • v) v - (_root_.fderiv ℝ φ x₀ v +
      t * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v)
  let g'' : ℝ → ℝ := fun t =>
    _root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) v v -
      _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hg1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
    have hcd := (hb₁ (hseg t ht)).2
    have h1 := (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun s : ℝ => φ x₀ + s * _root_.fderiv ℝ φ x₀ v +
        (1 / 2 : ℝ) * s ^ 2 * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v)
        (_root_.fderiv ℝ φ x₀ v + t * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v) t := by
      have ha : HasDerivAt (fun s : ℝ => φ x₀ + s * _root_.fderiv ℝ φ x₀ v)
          (_root_.fderiv ℝ φ x₀ v) t := by
        simpa using ((hasDerivAt_id t).mul_const (_root_.fderiv ℝ φ x₀ v)).const_add (φ x₀)
      have hb : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 *
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v)
          (t * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert (hp.const_mul (1 / 2 : ℝ)).mul_const
          (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v) using 1
        ring
      exact ha.add hb
    exact h1.sub h2
  have hg2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht => by
    have hcd := (hb₁ (hseg t ht)).2
    have hfd : DifferentiableAt ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => _root_.fderiv ℝ φ (x₀ + s • v) v)
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) v v) t := by
      have hc := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v (x₀ + t • v))).comp_hasDerivAt t
        (hline t)
      simp only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at hc
      exact hc
    have h2 : HasDerivAt (fun s : ℝ => _root_.fderiv ℝ φ x₀ v +
        s * _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v)
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v) t := by
      simpa using ((hasDerivAt_id t).mul_const
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ v v)).const_add (_root_.fderiv ℝ φ x₀ v)
    exact h1.sub h2
  have hg''_bd : ∀ t ∈ Icc (0 : ℝ) 1, |g'' t| ≤ ε * ‖v‖ ^ 2 := fun t ht => by
    have hdist : ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀‖ < ε := by
      simpa [dist_eq_norm] using (hb₁ (hseg t ht)).1
    have hdiff : g'' t =
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) -
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀) v v := by
      simp [g'']
    rw [hdiff]
    have h1 := ContinuousLinearMap.le_opNorm
      ((_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀) v) v
    have h2 := ContinuousLinearMap.le_opNorm
      (_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀) v
    have h3 : |(_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀) v v| ≤
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) -
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀‖ * ‖v‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
    have h4 : ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) (x₀ + t • v) -
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀‖ * ‖v‖ * ‖v‖ ≤ ε * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hdist.le (sq_nonneg ‖v‖)
    exact h3.trans h4
  have hg'_bd : ∀ t ∈ Icc (0 : ℝ) 1, |g' t| ≤ ε * ‖v‖ ^ 2 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [g', zero_smul, add_zero, zero_mul, sub_self, abs_zero]; positivity
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' ht_pos
        (fun s hs => (hg2 s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hg2 s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have hg'0 : g' 0 = 0 := by simp [g']
      have hgt : g' t = t * g'' c := by
        rw [hg'0, sub_zero, sub_zero] at hslope
        have := congrArg (fun z => t * z) hslope
        rw [mul_div_cancel₀ _ ht_pos.ne'] at this
        exact this.symm
      rw [hgt, abs_mul, abs_of_pos ht_pos]
      calc t * |g'' c| ≤ 1 * (ε * ‖v‖ ^ 2) :=
            mul_le_mul ht.2 (hg''_bd c ⟨hc.1.le, hc.2.le.trans ht.2⟩) (abs_nonneg _) zero_le_one
        _ = ε * ‖v‖ ^ 2 := one_mul _
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun s hs => (hg1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg1 s ⟨hs.1.le, hs.2.le⟩)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1_eq : g 1 = g' c := by
    rw [hg0, sub_zero, sub_zero, div_one] at hslope
    exact hslope.symm
  have hval : g 1 = φ y - (φ x₀ + _root_.fderiv ℝ φ x₀ v +
      (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (euclidHessian φ x₀ *ᵥ v.ofLp))) := by
    simp only [g, one_smul, one_mul, one_pow, mul_one, v, add_sub_cancel, hquad0]
  rw [← hval, hg1_eq]
  exact hg'_bd c ⟨hc.1.le, hc.2.le⟩

/-- **Viscosity touch-above necessary condition**: if `u` is viscosity $k$-subharmonic on open `Ω`
and a `C²` function `φ` touches `u` from above at `x₀ ∈ Ω` (`u x₀ = φ x₀` and `u ≤ φ` near `x₀`),
then `euclidHessian φ x₀ ∈ \overline{\Gamma}_k`. -/
theorem pv_isKAdm_touch_above {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {φ : E → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀)
    (htouch : u x₀ = (φ x₀ : EReal)) (hle : ∀ᶠ y in 𝓝 x₀, u y ≤ (φ y : EReal)) :
    IsKAdmissibleMatrix k (euclidHessian φ x₀) := by
  by_contra hnot
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := euclidHessian φ x₀
  have hA_herm : A.IsHermitian := by
    rw [show A = symMat (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀) from
      (symMat_hessianMatrix hφ).symm]
    exact symMat_isHermitian _
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ IsKAdmissibleMatrix k (A + t • 1)}
  have hS_ne : S.Nonempty := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i : Fin (n + 1), -C ≤ hA_herm.eigenvalues i := by
      let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |hA_herm.eigenvalues i|)
      refine ⟨m, fun i => ?_⟩
      have hi : |hA_herm.eigenvalues i| ≤ m :=
        Finset.le_sup' (f := fun i => |hA_herm.eigenvalues i|) (Finset.mem_univ i)
      linarith [(abs_le.mp hi).1]
    set t₀ : ℝ := max C 0 + 1
    have ht₀_nn : 0 ≤ t₀ := by positivity
    refine ⟨t₀, ht₀_nn, ?_⟩
    have hpsd : (A + t₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).PosSemidef := by
      have hherm : (A + t₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, star_trivial, hA_herm]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun w => ?_⟩
      simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hspec : w ⬝ᵥ (A *ᵥ w) ≥ (-C) * (w ⬝ᵥ w) := by
        let v : E := WithLp.toLp 2 w
        have hv_sq : w ⬝ᵥ w = ∑ i : Fin (n + 1),
            (@inner ℝ E _ (hA_herm.eigenvectorBasis i) v) ^ 2 := by
          have hn := hA_herm.eigenvectorBasis.sum_sq_norm_inner_right v
          have hdot : w ⬝ᵥ w = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, dotProduct]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [v, sq]
          rw [hdot, ← hn]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
        have hAv : w ⬝ᵥ (A *ᵥ w) = ∑ i : Fin (n + 1),
            hA_herm.eigenvalues i * (@inner ℝ E _ (hA_herm.eigenvectorBasis i) v) ^ 2 := by
          have hexp := hA_herm.eigenvectorBasis.sum_repr' v
          have hA_mul : A *ᵥ w = (∑ i : Fin (n + 1),
              (hA_herm.eigenvalues i * @inner ℝ E _ (hA_herm.eigenvectorBasis i) v) •
                hA_herm.eigenvectorBasis i).ofLp := by
            have hw_eq : w = (∑ i : Fin (n + 1),
                (@inner ℝ E _ (hA_herm.eigenvectorBasis i) v) •
                  hA_herm.eigenvectorBasis i).ofLp := congrArg WithLp.ofLp hexp.symm
            rw [hw_eq, WithLp.ofLp_sum, Matrix.mulVec_sum, WithLp.ofLp_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul,
              hA_herm.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
          rw [hA_mul]
          have hinner_eq : w ⬝ᵥ (∑ i : Fin (n + 1),
              (hA_herm.eigenvalues i * @inner ℝ E _ (hA_herm.eigenvectorBasis i) v) •
                hA_herm.eigenvectorBasis i).ofLp =
              @inner ℝ E _ (∑ i : Fin (n + 1),
                (hA_herm.eigenvalues i * @inner ℝ E _ (hA_herm.eigenvectorBasis i) v) •
                  hA_herm.eigenvectorBasis i) v := by
            rw [PiLp.inner_apply, dotProduct]
            refine Finset.sum_congr rfl fun j _ => by simp [v, mul_comm]
          rw [hinner_eq, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_smul_left]; ring
        rw [hAv, hv_sq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)
      have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
      have ht_gt : C ≤ t₀ := (le_max_left C 0).trans (by linarith)
      nlinarith
    exact Matrix.PosSemidef.isKAdmissibleMatrix hpsd
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set tStar : ℝ := sInf S
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun t : ℝ => A + t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact isClosed_Ici.inter ((isClosed_isKAdmissibleMatrix k).preimage hcont)
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1 with h0 | hpos
    · exfalso
      have hA_adm : IsKAdmissibleMatrix k A := by
        have h := htStar_mem.2
        rw [← h0, zero_smul, add_zero] at h
        exact h
      exact hnot hA_adm
    · exact hpos
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A + tStar • 1
  have hM_adm : IsKAdmissibleMatrix k M := htStar_mem.2
  have hM_zero : elemSymmMatrix k M = 0 := by
    have hSk_nn : 0 ≤ elemSymmMatrix k M :=
      ((isKAdmissibleMatrix_iff k M).mp hM_adm).2 k hk1 le_rfl
    rcases eq_or_lt_of_le hSk_nn with h0 | hpos
    · exact h0.symm
    · exfalso
      have hM_strict : IsStrictKAdmPV k M :=
        isStrictKAdmissibleMatrix_of_pos hkN hM_adm hpos
      have hcont_j : ∀ j : ℕ, Continuous (fun t : ℝ =>
          elemSymmMatrix j (A + t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))) := fun j =>
        (cont_pvElemSymm j).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have hev_pos : ∀ᶠ t in 𝓝 tStar,
          0 < t ∧ ∀ j ∈ Finset.Icc 1 k, 0 < elemSymmMatrix j (A + t • 1) := by
        have hpos_ev : ∀ᶠ t in 𝓝 tStar, 0 < t := Ioi_mem_nhds htStar_pos
        refine hpos_ev.and ?_
        have hfin : ∀ j ∈ Finset.Icc 1 k, ∀ᶠ t in 𝓝 tStar,
            0 < elemSymmMatrix j (A + t • 1) := fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
          exact (hcont_j j).continuousAt.eventually (Ioi_mem_nhds (hM_strict.2 j hj1 hjk))
        exact (Filter.eventually_all_finset (Finset.Icc 1 k)).mpr hfin
      obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hev_pos
      set t' : ℝ := tStar - δ / 2
      have ht'_mem : t' ∈ ball tStar δ := by
        rw [Metric.mem_ball, Real.dist_eq, show t' - tStar = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]
        linarith
      have ht'_ok := hb ht'_mem
      have ht'_inS : t' ∈ S := by
        refine ⟨ht'_ok.1.le, (isKAdmissibleMatrix_iff k _).mpr ⟨?_, fun j hj1 hjk =>
          (ht'_ok.2 j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)).le⟩⟩
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, star_trivial, hA_herm]
      have hle_inf : tStar ≤ t' := csInf_le hS_bdd ht'_inS
      dsimp only [t'] at hle_inf
      linarith
  obtain ⟨r₁, hr₁, htay⟩ := taylor_quad_approx_of_contDiffAt hφ (show 0 < tStar / 4 by linarith)
  have hΩ_ev : ∀ᶠ y in 𝓝 x₀, y ∈ Ω := hΩ.mem_nhds hx₀
  obtain ⟨r₂, hr₂, hball_sub⟩ := Metric.mem_nhds_iff.mp (hΩ_ev.and hle)
  set r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hcl_sub : closedBall x₀ r ⊆ ball x₀ r₂ := fun y hy => by
    rw [mem_closedBall] at hy
    rw [mem_ball]
    exact hy.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
  have hcl_r1 : closedBall x₀ r ⊆ closedBall x₀ r₁ := closedBall_subset_closedBall (min_le_left _ _)
  set η : ℝ := tStar * r ^ 2 / 8
  have hη : 0 < η := by positivity
  let v : E → ℝ := fun y =>
    φ x₀ + _root_.fderiv ℝ φ x₀ (y - x₀) +
      (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (M *ᵥ (y - x₀).ofLp)) - η
  have hv_c2 : ContDiff ℝ 2 v := by
    have hq_quad : ContDiff ℝ 2 (fun y : E => (y - x₀).ofLp ⬝ᵥ (M *ᵥ (y - x₀).ofLp)) := by
      have heq : (fun y : E => (y - x₀).ofLp ⬝ᵥ (M *ᵥ (y - x₀).ofLp)) =
          fun y : E => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            M i j * ((y - x₀).ofLp i * (y - x₀).ofLp j) := funext fun y => by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
      have hi : ContDiff ℝ 2 (fun y : E => (y - x₀).ofLp i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le (by norm_cast)).comp
          (contDiff_id.sub contDiff_const)
      have hj : ContDiff ℝ 2 (fun y : E => (y - x₀).ofLp j) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le (by norm_cast)).comp
          (contDiff_id.sub contDiff_const)
      exact contDiff_const.mul (hi.mul hj)
    have hlin : ContDiff ℝ 2 (fun y : E => _root_.fderiv ℝ φ x₀ (y - x₀)) :=
      ((_root_.fderiv ℝ φ x₀).contDiff.of_le (by norm_cast)).comp (contDiff_id.sub contDiff_const)
    exact ((contDiff_const.add hlin).add (contDiff_const.mul hq_quad)).sub contDiff_const
  have hv_hess : ∀ y : E, euclidHessian v y = M := fun y => by
    have hM_sym : ∀ i j : Fin (n + 1), M i j = M j i := fun i j => by
      have h := congrFun (congrFun ((isKAdmissibleMatrix_iff k M).mp hM_adm).1 j) i
      simpa [Matrix.conjTranspose_apply] using h
    have hv_fd : ∀ z : E, _root_.fderiv ℝ v z =
        _root_.fderiv ℝ φ x₀ +
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (M i j * (z - x₀).ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) j := fun z => by
      have hsum : v = fun w : E =>
          (φ x₀ - η) + _root_.fderiv ℝ φ x₀ (w - x₀) +
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              ((1 / 2 : ℝ) * M i j) * ((w - x₀).ofLp i * (w - x₀).ofLp j) := funext fun w => by
        have hq : (1 / 2 : ℝ) * ((w - x₀).ofLp ⬝ᵥ (M *ᵥ (w - x₀).ofLp)) =
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              ((1 / 2 : ℝ) * M i j) * ((w - x₀).ofLp i * (w - x₀).ofLp j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        dsimp only [v]
        rw [hq]
        ring
      have h1 : HasFDerivAt (fun w : E => (φ x₀ - η) + _root_.fderiv ℝ φ x₀ (w - x₀))
          (_root_.fderiv ℝ φ x₀) z := by
        have ha := (_root_.fderiv ℝ φ x₀).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
        simpa using ha.const_add (φ x₀ - η)
      have h2 : HasFDerivAt
          (fun w : E => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((1 / 2 : ℝ) * M i j) * ((w - x₀).ofLp i * (w - x₀).ofLp j))
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((1 / 2 : ℝ) * M i j) • ((z - x₀).ofLp i • EuclideanSpace.proj (𝕜 := ℝ) j +
              (z - x₀).ofLp j • EuclideanSpace.proj (𝕜 := ℝ) i)) z := by
        refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
        have hpi : HasFDerivAt (fun w : E => (w - x₀).ofLp i)
            (EuclideanSpace.proj (𝕜 := ℝ) i) z := by
          have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z) |>.sub_const (x₀.ofLp i)
          exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl)
        have hpj : HasFDerivAt (fun w : E => (w - x₀).ofLp j)
            (EuclideanSpace.proj (𝕜 := ℝ) j) z := by
          have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := z) |>.sub_const (x₀.ofLp j)
          exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl)
        exact (hpi.mul hpj).const_mul ((1 / 2 : ℝ) * M i j)
      have hL_eq : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((1 / 2 : ℝ) * M i j) • ((z - x₀).ofLp i • EuclideanSpace.proj (𝕜 := ℝ) j +
              (z - x₀).ofLp j • EuclideanSpace.proj (𝕜 := ℝ) i)) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (M i j * (z - x₀).ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) j := by
        ext w
        simp only [FunLike.coe_sum, FunLike.coe_smul, add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((1 / 2 : ℝ) * M i j) * ((z - x₀).ofLp i * w.ofLp j + (z - x₀).ofLp j * w.ofLp i)) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), M i j * (z - x₀).ofLp i * w.ofLp j
        have hsplit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((1 / 2 : ℝ) * M i j) * ((z - x₀).ofLp i * w.ofLp j + (z - x₀).ofLp j * w.ofLp i)) =
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (1 / 2 : ℝ) * M i j * (z - x₀).ofLp i * w.ofLp j) +
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (1 / 2 : ℝ) * M i j * (z - x₀).ofLp j * w.ofLp i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit]
        conv_lhs =>
          arg 2
          rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hM_sym j i]; ring
      rw [hsum]
      exact (h1.add (hL_eq ▸ h2)).fderiv
    ext i j
    rw [euclidHessian_apply]
    have hfun : (fun z : E => _root_.fderiv ℝ v z (EuclideanSpace.single j 1)) =
        fun z : E => _root_.fderiv ℝ φ x₀ (EuclideanSpace.single j 1) +
          ∑ a : Fin (n + 1), M a j * (z - x₀).ofLp a := funext fun z => by
      rw [hv_fd z]
      simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j]
      · change M a j * (z - x₀).ofLp a * (EuclideanSpace.single j (1 : ℝ)).ofLp j =
          M a j * (z - x₀).ofLp a
        simp [EuclideanSpace.single]
      · intro b _ hbj
        change M a b * (z - x₀).ofLp a * (EuclideanSpace.single j (1 : ℝ)).ofLp b = 0
        simp [EuclideanSpace.single, hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hfun]
    have hfd_sum : HasFDerivAt
        (fun z : E => _root_.fderiv ℝ φ x₀ (EuclideanSpace.single j 1) +
          ∑ a : Fin (n + 1), M a j * (z - x₀).ofLp a)
        (∑ a : Fin (n + 1), M a j • EuclideanSpace.proj (𝕜 := ℝ) a) y := by
      have hs : HasFDerivAt (fun z : E => ∑ a : Fin (n + 1), M a j * (z - x₀).ofLp a)
          (∑ a : Fin (n + 1), M a j • EuclideanSpace.proj (𝕜 := ℝ) a) y :=
        HasFDerivAt.fun_sum fun a _ => by
          have ha : HasFDerivAt (fun z : E => (z - x₀).ofLp a)
              (EuclideanSpace.proj (𝕜 := ℝ) a) y := by
            have h := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt (x := y)
              |>.sub_const (x₀.ofLp a)
            exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl)
          exact ha.const_mul (M a j)
      exact hs.const_add _
    rw [hfd_sum.fderiv]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · change M i j * (EuclideanSpace.single i (1 : ℝ)).ofLp i = M i j
      simp [EuclideanSpace.single]
    · intro a _ hai
      change M a j * (EuclideanSpace.single i (1 : ℝ)).ofLp a = 0
      simp [EuclideanSpace.single, hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hD : IsPrecompactSubdomain (ball x₀ r) Ω := by
    refine (isPrecompactSubdomain_iff (ball x₀ r) Ω).mpr ⟨isOpen_ball, ?_, ?_⟩
    · rw [closure_ball x₀ hr.ne']; exact isCompact_closedBall x₀ r
    · rw [closure_ball x₀ hr.ne']; exact fun y hy => (hball_sub (hcl_sub hy)).1
  have hbdry : ∀ y ∈ frontier (ball x₀ r), u y ≤ (v y : EReal) := fun y hy => by
    rw [frontier_ball x₀ hr.ne'] at hy
    have hy_cl : y ∈ closedBall x₀ r := sphere_subset_closedBall hy
    have huy : u y ≤ (φ y : EReal) := (hball_sub (hcl_sub hy_cl)).2
    have hy_norm : ‖y - x₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hy
    have ht : φ y - (φ x₀ + _root_.fderiv ℝ φ x₀ (y - x₀) +
        (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (A *ᵥ (y - x₀).ofLp))) ≤ (tStar / 4) * r ^ 2 := by
      have h1 := (abs_le.mp (htay y (hcl_r1 hy_cl))).2
      rwa [hy_norm] at h1
    have hMv : (y - x₀).ofLp ⬝ᵥ (M *ᵥ (y - x₀).ofLp) =
        (y - x₀).ofLp ⬝ᵥ (A *ᵥ (y - x₀).ofLp) + tStar * r ^ 2 := by
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hdot : (y - x₀).ofLp ⬝ᵥ (y - x₀).ofLp = ‖y - x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ => by simp [sq]
      rw [hdot, hy_norm]
    have hφ_le_v : φ y ≤ v y := by
      dsimp only [v]
      rw [hMv]
      dsimp only [η]
      nlinarith [sq_pos_of_pos hr, htStar_pos]
    exact huy.trans (EReal.coe_le_coe_iff.mpr hφ_le_v)
  have hcomp := hu.comparison hD hv_c2.contDiffOn hv_c2.continuous.continuousOn
    (fun y _ => ⟨by rw [hv_hess y]; exact hM_adm, by rw [kHessianOp_def, hv_hess y]; exact hM_zero⟩)
    hbdry (mem_ball_self hr)
  have hv0 : v x₀ = φ x₀ - η := by simp [v]
  rw [htouch, hv0, EReal.coe_le_coe_iff] at hcomp
  linarith

/-- **Viscosity touch-above sufficient condition**: if `u < ⊤` and `u` is upper semicontinuous on
open `Ω`, and every `C²` test function `φ` touching `u` from above at `x₀ ∈ Ω` has
`IsKAdmissibleMatrix k (euclidHessian φ x₀)`, then `IsKSubharmonicOn k Ω u`. -/
theorem isKSubharmonicOn_of_touch_above {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} {u : E → EReal}
    (htop : ∀ x ∈ Ω, u x < ⊤) (husc : UpperSemicontinuousOn u Ω)
    (htouch : ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      u x₀ = (φ x₀ : EReal) → (∀ᶠ y in 𝓝 x₀, u y ≤ (φ y : EReal)) →
      IsKAdmissibleMatrix k (euclidHessian φ x₀)) :
    IsKSubharmonicOn k Ω u := by
  refine (isKSubharmonicOn_iff u).mpr
    ⟨htop, husc, fun D hD v hv_c2 hv_cont hv_op hbdry x₀ hx₀ => ?_⟩
  obtain ⟨hD_open, hD_comp, hD_sub⟩ := (isPrecompactSubdomain_iff D Ω).mp hD
  by_contra! hgt
  obtain ⟨R, hR_sub⟩ := hD_comp.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_le : ∀ y ∈ closure D, ‖y‖ ≤ R' := fun y hy =>
    (mem_closedBall_zero_iff.mp (hR_sub hy)).trans (le_max_left R 1)
  have hu0_ne_bot : u x₀ ≠ ⊥ := (EReal.bot_lt_coe (v x₀) |>.trans hgt).ne'
  have hu0_ne_top : u x₀ ≠ ⊤ := (htop x₀ (hD.subset hx₀)).ne
  lift u x₀ to ℝ using ⟨hu0_ne_top, hu0_ne_bot⟩ with r₀ hr₀
  have hr₀_gt : v x₀ < r₀ := EReal.coe_lt_coe_iff.mp hgt
  set ε : ℝ := (r₀ - v x₀) / (R' ^ 2 + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hr₀_gt) (by positivity)
  let q : E → ℝ := fun y => (ε / 2) * (R' ^ 2 - ‖y‖ ^ 2)
  have hq_c2 : ContDiff ℝ 2 q :=
    contDiff_const.mul (contDiff_const.sub ((contDiff_norm_sq ℝ).of_le (by norm_cast)))
  let w : E → EReal := fun y => u y - ((v y + q y : ℝ) : EReal)
  have hw_usc : UpperSemicontinuousOn w (closure D) :=
    upperSemicontinuousOn_ereal_sub_coe (husc.mono hD_sub)
      (hv_cont.add hq_c2.continuous.continuousOn)
  obtain ⟨xStar, hxStar_cl, hmax⟩ := hw_usc.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hD_comp
  have hq0_lt : q x₀ < r₀ - v x₀ := by
    dsimp only [q, ε]
    have h1 : R' ^ 2 - ‖x₀‖ ^ 2 ≤ R' ^ 2 := by nlinarith [sq_nonneg ‖x₀‖]
    have h2 : (r₀ - v x₀) / (R' ^ 2 + 1) * R' ^ 2 < r₀ - v x₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h3 : (r₀ - v x₀) / (R' ^ 2 + 1) / 2 * (R' ^ 2 - ‖x₀‖ ^ 2) ≤
        (r₀ - v x₀) / (R' ^ 2 + 1) * R' ^ 2 := by
      have hd : 0 < (r₀ - v x₀) / (R' ^ 2 + 1) := div_pos (sub_pos.mpr hr₀_gt) (by positivity)
      nlinarith [sq_nonneg R']
    linarith
  have hw0_pos : (0 : EReal) < w x₀ := by
    dsimp only [w]
    rw [← hr₀, ← EReal.coe_sub, EReal.coe_pos]
    linarith
  have hwStar_pos : (0 : EReal) < w xStar := hw0_pos.trans_le (hmax (subset_closure hx₀))
  have hxStar_D : xStar ∈ D := by
    by_contra hnotD
    have hfr : xStar ∈ frontier D := ⟨hxStar_cl, by rwa [hD_open.interior_eq]⟩
    have hq_nn : 0 ≤ q xStar := by
      dsimp only [q]
      have hn : ‖xStar‖ ^ 2 ≤ R' ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg xStar, hnorm_le xStar hxStar_cl])
          (hnorm_le xStar hxStar_cl)
      nlinarith
    have hle_fr : u xStar ≤ ((v xStar + q xStar : ℝ) : EReal) :=
      (hbdry xStar hfr).trans (EReal.coe_le_coe_iff.mpr (by linarith))
    have hw_le0 : w xStar ≤ 0 := by
      dsimp only [w]
      exact EReal.sub_nonpos.mpr hle_fr
    exact not_lt_of_ge hw_le0 hwStar_pos
  have huStar_ne_top : u xStar ≠ ⊤ := (htop xStar (hD.subset hxStar_D)).ne
  have huStar_ne_bot : u xStar ≠ ⊥ := by
    intro hb
    simp only [w, hb, EReal.bot_sub] at hwStar_pos
    exact not_lt_of_ge bot_le hwStar_pos
  lift u xStar to ℝ using ⟨huStar_ne_top, huStar_ne_bot⟩ with rStar hrStar
  set m : ℝ := rStar - (v xStar + q xStar)
  let φ : E → ℝ := fun y => v y + q y + m
  have hφ_c2 : ContDiffAt ℝ 2 φ xStar :=
    ((hv_c2.contDiffAt (hD_open.mem_nhds hxStar_D)).add hq_c2.contDiffAt).add contDiffAt_const
  have hφ_eq : u xStar = (φ xStar : EReal) := by
    rw [← hrStar]; dsimp only [φ, m]; congr 1; ring
  have hφ_ge : ∀ᶠ y in 𝓝 xStar, u y ≤ (φ y : EReal) := by
    filter_upwards [hD_open.mem_nhds hxStar_D] with y hy
    have hmy : w y ≤ w xStar := hmax (subset_closure hy)
    have hwStar_eq : w xStar = (m : EReal) := by
      dsimp only [w, m]; rw [← hrStar, EReal.coe_sub]
    rw [hwStar_eq] at hmy
    dsimp only [w] at hmy
    have h1 := add_le_add hmy (le_refl ((v y + q y : ℝ) : EReal))
    rw [EReal.sub_add_cancel, add_comm, ← EReal.coe_add] at h1
    exact h1
  have hφ_adm := htouch xStar (hD.subset hxStar_D) φ hφ_c2 hφ_eq hφ_ge
  have hq_hess : euclidHessian q xStar = (-ε) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    have hq_eq : q = fun y : E => ((-ε) / 2) * ‖y - 0‖ ^ 2 + (ε / 2) * R' ^ 2 := funext fun y => by
      simp only [q, sub_zero]; ring
    rw [hq_eq, hessianMatrix_quad_sub]
  have hφ_hess : euclidHessian φ xStar = euclidHessian v xStar + (-ε) • 1 := by
    have h1 : euclidHessian φ xStar = euclidHessian (fun y => v y + q y) xStar :=
      euclidHessian_add_const _ m xStar
    rw [h1, hessianMatrix_add_on hD_open hxStar_D hv_c2 hq_c2.contDiffOn, hq_hess]
  have hv_decomp : euclidHessian v xStar = euclidHessian φ xStar + ε • 1 := by
    rw [hφ_hess, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  have hε1_adm : IsKAdmissibleMatrix k (ε • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
    (isKAdmissibleMatrix_one_matrix k).smulPV hε.le
  have hge := elemSymmMatrix_add_ge_of_isKAdmissible hk1 hkN hφ_adm hε1_adm
  have hφ_nn : 0 ≤ elemSymmMatrix k (euclidHessian φ xStar) :=
    ((isKAdmissibleMatrix_iff k _).mp hφ_adm).2 k hk1 le_rfl
  have hε_pos : 0 < elemSymmMatrix k (ε • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
    rw [pvElemSymm_smul, elemSymmMatrix_one_matrix]
    exact mul_pos (pow_pos hε k) (Nat.cast_pos.mpr (Nat.choose_pos hkN))
  have hv0 : elemSymmMatrix k (euclidHessian v xStar) = 0 := by
    rw [← kHessianOp_def]; exact (hv_op xStar hxStar_D).2
  rw [← hv_decomp, hv0] at hge
  linarith

/-- A `C²` function on open `Ω` with `k`-admissible Hessian everywhere is viscosity
$k$-subharmonic on `Ω`. -/
theorem isKSubharmonicOn_of_contDiffOn_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (_hΩ : IsOpen Ω) {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u Ω)
    (hu_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian u x)) :
    IsKSubharmonicOn k Ω (fun x => (u x : EReal)) := by
  refine (isKSubharmonicOn_iff _).mpr ⟨fun _ _ => EReal.coe_lt_top _,
    (continuous_coe_real_ereal.comp_continuousOn hu_c2.continuousOn).upperSemicontinuousOn,
    fun D hD v hv_c2 hv_cont hv_op hbdry x hx => ?_⟩
  obtain ⟨hD_open, hD_comp, hD_sub⟩ := (isPrecompactSubdomain_iff D Ω).mp hD
  rw [EReal.coe_le_coe_iff]
  exact kHessian_classical_comparison hk1 hkN hD_open (hD_comp.isBounded.subset subset_closure)
    (hu_c2.mono hD.subset) (hu_c2.continuousOn.mono hD_sub) hv_c2 hv_cont
    (fun y hy => hu_adm y (hD.subset hy)) (fun y hy => (hv_op y hy).1)
    (fun y hy => by
      rw [(hv_op y hy).2, kHessianOp_def]
      exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm y (hD.subset hy))).2 k hk1 le_rfl)
    (fun y hy => EReal.coe_le_coe_iff.mp (hbdry y hy)) x (subset_closure hx)

/-- Conversely, a `C²` viscosity $k$-subharmonic function on open `Ω` has `k`-admissible Hessian
everywhere on `Ω`. -/
theorem isKAdmissibleMatrix_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u Ω)
    (hu_sub : IsKSubharmonicOn k Ω (fun x => (u x : EReal))) :
    ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian u x) := fun _ hx =>
  pv_isKAdm_touch_above hk1 hkN hΩ hu_sub hx (hu_c2.contDiffAt (hΩ.mem_nhds hx))
    rfl (Filter.Eventually.of_forall fun _ => le_rfl)

/-- **Locality (sheaf property)** of viscosity $k$-subharmonicity on open covers. -/
theorem isKSubharmonicOn_of_open_cover {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} {u : E → EReal}
    (hcov : ∀ x ∈ Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ IsKSubharmonicOn k U u) :
    IsKSubharmonicOn k Ω u := by
  refine isKSubharmonicOn_of_touch_above hk1 hkN
    (fun x hx => by obtain ⟨U, _, hxU, _, hU⟩ := hcov x hx; exact hU.lt_top hxU)
    (fun x hx b hb => by
      obtain ⟨U, hUo, hxU, _, hU⟩ := hcov x hx
      have h1 := hU.upperSemicontinuousOn x hxU b hb
      rw [nhdsWithin_eq_nhds.mpr (hUo.mem_nhds hxU)] at h1
      exact h1.filter_mono nhdsWithin_le_nhds)
    (fun x₀ hx₀ φ hφ htouch hle => by
      obtain ⟨U, hUo, hx₀U, _, hU⟩ := hcov x₀ hx₀
      exact pv_isKAdm_touch_above hk1 hkN hUo hU hx₀U hφ htouch hle)

/-- Pointwise maximum of two viscosity $k$-subharmonic functions is viscosity $k$-subharmonic. -/
theorem isKSubharmonicOn_max {k : ℕ} {Ω : Set E} {u₁ u₂ : E → EReal}
    (h₁ : IsKSubharmonicOn k Ω u₁) (h₂ : IsKSubharmonicOn k Ω u₂) :
    IsKSubharmonicOn k Ω (fun x => max (u₁ x) (u₂ x)) :=
  (isKSubharmonicOn_iff _).mpr
    ⟨fun _ hx => max_lt (h₁.lt_top hx) (h₂.lt_top hx),
      fun x hx b hb => by
        filter_upwards [h₁.upperSemicontinuousOn x hx b (max_lt_iff.mp hb).1,
          h₂.upperSemicontinuousOn x hx b (max_lt_iff.mp hb).2] with y hy1 hy2
        exact max_lt hy1 hy2,
      fun _ hD _ hv_c2 hv_cont hv_op hbdry _ hx =>
        max_le (h₁.comparison hD hv_c2 hv_cont hv_op
          (fun y hy => (le_max_left _ _).trans (hbdry y hy)) hx)
          (h₂.comparison hD hv_c2 hv_cont hv_op
            (fun y hy => (le_max_right _ _).trans (hbdry y hy)) hx)⟩

/-- Adding a `C²` convex (positive semidefinite Hessian) function preserves viscosity
$k$-subharmonicity. -/
theorem isKSubharmonicOn_add_convex {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {q : E → ℝ} (hq : ContDiffOn ℝ 2 q Ω) (hq_psd : ∀ x ∈ Ω, (euclidHessian q x).PosSemidef) :
    IsKSubharmonicOn k Ω (fun x => u x + (q x : EReal)) := by
  refine isKSubharmonicOn_of_touch_above hk1 hkN
    (fun _ hx => EReal.add_lt_top (hu.lt_top hx).ne (EReal.coe_ne_top _))
    (upperSemicontinuousOn_ereal_add_coe hu.upperSemicontinuousOn hq.continuousOn)
    (fun x₀ hx₀ φ hφ htouch hle => ?_)
  have hq_at := hq.contDiffAt (hΩ.mem_nhds hx₀)
  have hsub_adm : IsKAdmissibleMatrix k (euclidHessian (fun y => φ y - q y) x₀) :=
    pv_isKAdm_touch_above hk1 hkN hΩ hu hx₀ (hφ.sub hq_at)
      (by
        have h := congrArg (fun z : EReal => z - (q x₀ : EReal)) htouch
        rw [EReal.add_sub_cancel_right, ← EReal.coe_sub] at h
        exact h)
      (hle.mono fun y hy => by
        have h := add_le_add hy (le_refl (-(q y : EReal)))
        rw [← sub_eq_add_neg, EReal.add_sub_cancel_right, ← sub_eq_add_neg, ← EReal.coe_sub] at h
        exact h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨r₁, hr₁, hφ_ev⟩ := Metric.mem_nhds_iff.mp (hφ.eventually (by norm_num))
  set r₀ : ℝ := min r r₁
  have hr₀ : 0 < r₀ := lt_min hr hr₁
  have hφ_on : ContDiffOn ℝ 2 φ (ball x₀ r₀) := fun y hy =>
    (hφ_ev (ball_subset_ball (min_le_right _ _) hy)).contDiffWithinAt
  have hq_on : ContDiffOn ℝ 2 q (ball x₀ r₀) := hq.mono ((ball_subset_ball (min_le_left _ _)).trans
    hball)
  have hhess : euclidHessian φ x₀ =
      euclidHessian (fun y => φ y - q y) x₀ + euclidHessian q x₀ := by
    rw [hessianMatrix_sub_on isOpen_ball (mem_ball_self hr₀) hφ_on hq_on, sub_add_cancel]
  rw [hhess]
  exact hsub_adm.addPV hkN (Matrix.PosSemidef.isKAdmissibleMatrix (hq_psd x₀ hx₀))

/-- Locally uniform limit of continuous viscosity $k$-subharmonic functions is viscosity
$k$-subharmonic. -/
theorem isKSubharmonicOn_of_tendstoUniformlyOn {k : ℕ} {Ω : Set E}
    {uSeq : ℕ → E → ℝ} {u : E → ℝ}
    (hu_cont : ContinuousOn u Ω)
    (hsub : ∀ m, IsKSubharmonicOn k Ω (fun x => (uSeq m x : EReal)))
    (hunif : ∀ K : Set E, IsCompact K → K ⊆ Ω → TendstoUniformlyOn uSeq u atTop K) :
    IsKSubharmonicOn k Ω (fun x => (u x : EReal)) := by
  refine (isKSubharmonicOn_iff _).mpr ⟨fun _ _ => EReal.coe_lt_top _,
    (continuous_coe_real_ereal.comp_continuousOn hu_cont).upperSemicontinuousOn,
    fun D hD v hv_c2 hv_cont hv_op hbdry x hx => ?_⟩
  obtain ⟨_, hD_comp, hD_sub⟩ := (isPrecompactSubdomain_iff D Ω).mp hD
  rw [EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have huD := Metric.tendstoUniformlyOn_iff.mp
    (hunif (closure D) hD_comp hD_sub) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp huD
  have hle_N := (hsub N).comparison hD (v := fun y => v y + ε / 2)
    (hv_c2.add contDiffOn_const) (hv_cont.add continuousOn_const)
    (fun y hy => by rw [euclidHessian_add_const, kHessianOp_add_const]; exact hv_op y hy)
    (fun y hy => by
      rw [EReal.coe_le_coe_iff]
      have h1 := hN N le_rfl y (frontier_subset_closure hy)
      rw [Real.dist_eq] at h1
      have h2 := (abs_lt.mp h1).1
      linarith [EReal.coe_le_coe_iff.mp (hbdry y hy)]) hx
  have hxN := hN N le_rfl x (subset_closure hx)
  rw [Real.dist_eq] at hxN
  have h3 := (abs_lt.mp hxN).2
  linarith [EReal.coe_le_coe_iff.mp hle_N]

/-- Every continuous viscosity ball solution `IsBallKHessianSol k x₀ R φ f v` is viscosity
$k$-subharmonic on `ball x₀ R`. -/
theorem isKSubharmonicOn_of_isBallKHessianSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} {φ f v : E → ℝ}
    (hv : IsBallKHessianSol k x₀ R φ f v) :
    IsKSubharmonicOn k (ball x₀ R) (fun x => (v x : EReal)) := by
  obtain ⟨hv_cont, _, hv_app⟩ := isBallKHessianSol_iff.mp hv
  have hex : ∀ m : ℕ, ∃ w : E → ℝ, ContDiffOn ℝ 4 w (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, IsStrictKAdmPV k (euclidHessian w x)) ∧
      (∀ x ∈ closedBall x₀ R, |w x - v x| < 1 / ((m : ℝ) + 1)) := fun m => by
    obtain ⟨_, _, w, _, _, _, _, hw_c4, hw_adm, _, _, hw_app⟩ :=
      hv_app (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨w, hw_c4, hw_adm, fun x hx => (hw_app x hx).2.2⟩
  choose wSeq hw_c4 hw_adm hw_app using hex
  refine isKSubharmonicOn_of_tendstoUniformlyOn (hv_cont.mono ball_subset_closedBall)
    (fun m => isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN isOpen_ball
      ((hw_c4 m).of_le (by norm_num)) (fun x hx => (hw_adm m x hx).isKAdmissible))
    (fun K _ hKsub => ?_)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm x hx => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  exact (hw_app m x (ball_subset_closedBall (hKsub hx))).trans (hle.trans_lt hN)

/-- **Comparison against continuous $k$-harmonic ball solutions**: if `u` is viscosity
$k$-subharmonic on `Ω`, `closedBall x₀ R ⊆ Ω`, and `u ≤ φ` on `sphere x₀ R`, then
`u ≤ v` on `ball x₀ R` where `v` solves `F_k[v] = 0` with `v = φ` on `sphere x₀ R`. -/
theorem le_isBallKHessianSol_zero_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {x₀ : E} {R : ℝ} (_hR : 0 < R) (hsub : closedBall x₀ R ⊆ Ω)
    {φ v : E → ℝ} (hv : IsBallKHessianSol k x₀ R φ 0 v)
    (hbdry : ∀ q ∈ sphere x₀ R, u q ≤ (φ q : EReal)) :
    ∀ x ∈ ball x₀ R, u x ≤ (v x : EReal) := by
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, _, hv_app⟩ := isBallKHessianSol_iff.mp hv
  intro x hx
  by_cases hbot : u x = ⊥
  · simp [hbot]
  have htop : u x < ⊤ := hu.lt_top (hsub (ball_subset_closedBall hx))
  lift u x to ℝ using ⟨htop.ne, hbot⟩ with rx hrx
  rw [EReal.coe_le_coe_iff]
  have hbd : ∀ ε : ℝ, 0 < ε → rx ≤ v x + 2 * ε + (1 / 2 : ℝ) *
      ((2 * ε) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun ε hε => by
    obtain ⟨φ', g', w, _, _, _, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry, hw_app⟩ := hv_app ε hε
    set a : ℝ := ((2 * ε) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
    have ha_pow : a ^ k * (Nat.choose (n + 1) k : ℝ) = 2 * ε := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_ne,
        Real.rpow_one, div_mul_cancel₀ _ hch_pos.ne']
    let wBar : E → ℝ := fun y => w y + ε + (a / 2) * (R ^ 2 - ‖y - x₀‖ ^ 2)
    have hq_c2 : ContDiff ℝ 2 (fun y : E => (a / 2) * (R ^ 2 - ‖y - x₀‖ ^ 2)) :=
      contDiff_const.mul (contDiff_const.sub
        (((contDiff_norm_sq ℝ).of_le (by norm_cast)).comp (contDiff_id.sub contDiff_const)))
    have hwBar_c2 : ContDiffOn ℝ 2 wBar (ball x₀ R) :=
      ((hw_c4.of_le (by norm_num)).add contDiffOn_const).add hq_c2.contDiffOn
    have hwBar_cont : ContinuousOn wBar (closedBall x₀ R) :=
      (hw_cont.add continuousOn_const).add hq_c2.continuous.continuousOn
    have hu_le_wBar : u x ≤ (wBar x : EReal) := by
      by_contra! hgt
      let diff : E → EReal := fun y => u y - (wBar y : EReal)
      have hdiff_usc : UpperSemicontinuousOn diff (closedBall x₀ R) :=
        upperSemicontinuousOn_ereal_sub_coe (hu.upperSemicontinuousOn.mono hsub) hwBar_cont
      obtain ⟨xStar, hxStar_cl, hmax⟩ :=
        hdiff_usc.exists_isMaxOn ⟨x, ball_subset_closedBall hx⟩ (isCompact_closedBall x₀ R)
      have hpos_x : (0 : EReal) < diff x := by
        dsimp only [diff]; rw [← hrx, ← EReal.coe_sub, EReal.coe_pos]
        exact sub_pos.mpr (EReal.coe_lt_coe_iff.mp (hrx.symm ▸ hgt))
      have hpos_star : (0 : EReal) < diff xStar :=
        hpos_x.trans_le (hmax (ball_subset_closedBall hx))
      have hxStar_ball : xStar ∈ ball x₀ R := by
        by_contra hnot
        have hq : xStar ∈ sphere x₀ R := by
          rw [mem_closedBall] at hxStar_cl
          rw [mem_ball, not_lt] at hnot
          exact mem_sphere.mpr (le_antisymm hxStar_cl hnot)
        have hq_norm : ‖xStar - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hq
        have hwBar_q : wBar xStar = φ' xStar + ε := by
          simp only [wBar, hw_bdry xStar hq, hq_norm, sub_self, mul_zero, add_zero]
        have hφ_le : φ xStar ≤ φ' xStar + ε := by
          have h1 := (abs_lt.mp (hw_app xStar hxStar_cl).1).1; linarith
        have hle_q : u xStar ≤ (wBar xStar : EReal) :=
          (hbdry xStar hq).trans (EReal.coe_le_coe_iff.mpr (by rw [hwBar_q]; exact hφ_le))
        exact not_lt_of_ge (EReal.sub_nonpos.mpr hle_q) hpos_star
      have huStar_top : u xStar ≠ ⊤ := (hu.lt_top (hsub hxStar_cl)).ne
      have huStar_bot : u xStar ≠ ⊥ := fun hb => by
        simp only [diff, hb, EReal.bot_sub] at hpos_star
        exact not_lt_of_ge bot_le hpos_star
      lift u xStar to ℝ using ⟨huStar_top, huStar_bot⟩ with rStar hrStar
      set m : ℝ := rStar - wBar xStar
      let φ : E → ℝ := fun y => wBar y + m
      have hφ_c2 : ContDiffAt ℝ 2 φ xStar :=
        (hwBar_c2.contDiffAt (isOpen_ball.mem_nhds hxStar_ball)).add contDiffAt_const
      have hφ_eq : u xStar = (φ xStar : EReal) := by
        rw [← hrStar]; dsimp only [φ, m]; congr 1; ring
      have hφ_ge : ∀ᶠ y in 𝓝 xStar, u y ≤ (φ y : EReal) := by
        filter_upwards [isOpen_ball.mem_nhds hxStar_ball] with y hy
        have hmy : diff y ≤ diff xStar := hmax (ball_subset_closedBall hy)
        have hstar_eq : diff xStar = (m : EReal) := by
          dsimp only [diff, m]; rw [← hrStar, EReal.coe_sub]
        rw [hstar_eq] at hmy
        dsimp only [diff] at hmy
        have h1 := add_le_add hmy (le_refl (wBar y : EReal))
        rw [EReal.sub_add_cancel, add_comm, ← EReal.coe_add] at h1
        exact h1
      have htouch_adm := pv_isKAdm_touch_above hk1 hkN hΩ hu
        (hsub hxStar_cl) hφ_c2 hφ_eq hφ_ge
      have hq_hess : euclidHessian (fun y : E => (a / 2) * (R ^ 2 - ‖y - x₀‖ ^ 2)) xStar =
          (-a) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
        have heq : (fun y : E => (a / 2) * (R ^ 2 - ‖y - x₀‖ ^ 2)) =
            fun y : E => ((-a) / 2) * ‖y - x₀‖ ^ 2 + (a / 2) * R ^ 2 := funext fun y => by ring
        rw [heq, hessianMatrix_quad_sub]
      have hwBar_hess : euclidHessian φ xStar =
          euclidHessian w xStar + (-a) • 1 := by
        rw [show euclidHessian φ xStar = euclidHessian wBar xStar from
            euclidHessian_add_const _ m xStar,
          hessianMatrix_add_on isOpen_ball hxStar_ball
            ((hw_c4.of_le (by norm_num)).add contDiffOn_const) hq_c2.contDiffOn,
          euclidHessian_add_const, hq_hess]
      have hdecomp : euclidHessian w xStar =
          euclidHessian φ xStar + a • 1 := by
        rw [hwBar_hess, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      have hge := elemSymmMatrix_add_ge_of_isKAdmissible hk1 hkN htouch_adm
        ((isKAdmissibleMatrix_one_matrix k).smulPV ha_pos.le)
      have htouch_nn : 0 ≤ elemSymmMatrix k (euclidHessian φ xStar) :=
        ((isKAdmissibleMatrix_iff k _).mp htouch_adm).2 k hk1 le_rfl
      have hwa1 : elemSymmMatrix k (a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) = 2 * ε := by
        rw [pvElemSymm_smul, elemSymmMatrix_one_matrix, ha_pow]
      have hw_lt : elemSymmMatrix k (euclidHessian w xStar) < ε := by
        have hp := hw_pde xStar hxStar_ball
        rw [kHessianOp_def] at hp
        have ha := (abs_lt.mp (hw_app xStar hxStar_cl).2.1).2
        simp only [Pi.zero_apply, sub_zero] at ha
        linarith
      rw [← hdecomp] at hge
      linarith
    rw [← hrx, EReal.coe_le_coe_iff] at hu_le_wBar
    have hwx := (abs_lt.mp (hw_app x (ball_subset_closedBall hx)).2.2).2
    dsimp only [wBar] at hu_le_wBar
    nlinarith [sq_nonneg ‖x - x₀‖, ha_pos]
  have hlim : Tendsto (fun t : ℝ => v x + 2 * t + (1 / 2 : ℝ) *
        ((2 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
      (𝓝[>] 0) (𝓝 (v x)) := by
    have hc : Continuous (fun t : ℝ => v x + 2 * t + (1 / 2 : ℝ) *
        ((2 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        ((continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
          ((continuous_const.mul continuous_id).div_const _))).mul continuous_const)
    have h0 : v x + 2 * (0 : ℝ) + (1 / 2 : ℝ) *
        ((2 * (0 : ℝ)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 = v x := by
      simp only [mul_zero, zero_div, one_div, Real.zero_rpow (inv_ne_zero hk_ne), zero_mul,
        add_zero]
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at ht
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hbd t ht)

/-- **$A$-subharmonicity of viscosity $k$-subharmonic functions**: for any positive definite
dual-admissible matrix `A`, every viscosity $k$-subharmonic function `u` on open `Ω` satisfies the
comparison principle on every precompact subdomain `D Subset Ω` against every classical
$A$-harmonic function `h ∈ C²(D) ∩ C(closure D)` (`(A * euclidHessian h x).trace = 0`). -/
theorem le_of_dual_harmonic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_dual : IsDualKAdmissibleMatrix k A) (hA_pd : A.PosDef)
    {D : Set E} (hD : IsPrecompactSubdomain D Ω) {h : E → ℝ}
    (hh_c2 : ContDiffOn ℝ 2 h D) (hh_cont : ContinuousOn h (closure D))
    (hh_op : ∀ x ∈ D, (A * euclidHessian h x).trace = 0)
    (hbdry : ∀ y ∈ frontier D, u y ≤ (h y : EReal)) :
    ∀ x ∈ D, u x ≤ (h x : EReal) := by
  obtain ⟨hD_open, hD_comp, hD_sub⟩ := (isPrecompactSubdomain_iff D Ω).mp hD
  intro x₀ hx₀
  by_contra! hgt
  obtain ⟨R, hR_sub⟩ := hD_comp.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 1
  have hnorm_le : ∀ y ∈ closure D, ‖y‖ ≤ R' := fun y hy =>
    (mem_closedBall_zero_iff.mp (hR_sub hy)).trans (le_max_left R 1)
  have hu0_ne_bot : u x₀ ≠ ⊥ := (EReal.bot_lt_coe (h x₀) |>.trans hgt).ne'
  have hu0_ne_top : u x₀ ≠ ⊤ := (hu.lt_top (hD.subset hx₀)).ne
  lift u x₀ to ℝ using ⟨hu0_ne_top, hu0_ne_bot⟩ with r₀ hr₀
  have hr₀_gt : h x₀ < r₀ := EReal.coe_lt_coe_iff.mp hgt
  set ε : ℝ := (r₀ - h x₀) / (R' ^ 2 + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hr₀_gt) (by positivity)
  let q : E → ℝ := fun y => (ε / 2) * (R' ^ 2 - ‖y‖ ^ 2)
  have hq_c2 : ContDiff ℝ 2 q :=
    contDiff_const.mul (contDiff_const.sub ((contDiff_norm_sq ℝ).of_le (by norm_cast)))
  let w : E → EReal := fun y => u y - ((h y + q y : ℝ) : EReal)
  have hw_usc : UpperSemicontinuousOn w (closure D) :=
    upperSemicontinuousOn_ereal_sub_coe (hu.upperSemicontinuousOn.mono hD_sub)
      (hh_cont.add hq_c2.continuous.continuousOn)
  obtain ⟨xStar, hxStar_cl, hmax⟩ := hw_usc.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hD_comp
  have hq0_lt : q x₀ < r₀ - h x₀ := by
    dsimp only [q, ε]
    have h1 : R' ^ 2 - ‖x₀‖ ^ 2 ≤ R' ^ 2 := by nlinarith [sq_nonneg ‖x₀‖]
    have h2 : (r₀ - h x₀) / (R' ^ 2 + 1) * R' ^ 2 < r₀ - h x₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hd : 0 < (r₀ - h x₀) / (R' ^ 2 + 1) := div_pos (sub_pos.mpr hr₀_gt) (by positivity)
    nlinarith [sq_nonneg R']
  have hw0_pos : (0 : EReal) < w x₀ := by
    dsimp only [w]; rw [← hr₀, ← EReal.coe_sub, EReal.coe_pos]; linarith
  have hwStar_pos : (0 : EReal) < w xStar := hw0_pos.trans_le (hmax (subset_closure hx₀))
  have hxStar_D : xStar ∈ D := by
    by_contra hnotD
    have hfr : xStar ∈ frontier D := ⟨hxStar_cl, by rwa [hD_open.interior_eq]⟩
    have hq_nn : 0 ≤ q xStar := by
      dsimp only [q]
      have hn : ‖xStar‖ ^ 2 ≤ R' ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg xStar, hnorm_le xStar hxStar_cl])
          (hnorm_le xStar hxStar_cl)
      nlinarith
    have hle_fr : u xStar ≤ ((h xStar + q xStar : ℝ) : EReal) :=
      (hbdry xStar hfr).trans (EReal.coe_le_coe_iff.mpr (by linarith))
    exact not_lt_of_ge (EReal.sub_nonpos.mpr hle_fr) hwStar_pos
  have huStar_top : u xStar ≠ ⊤ := (hu.lt_top (hD.subset hxStar_D)).ne
  have huStar_bot : u xStar ≠ ⊥ := fun hb => by
    simp only [w, hb, EReal.bot_sub] at hwStar_pos
    exact not_lt_of_ge bot_le hwStar_pos
  lift u xStar to ℝ using ⟨huStar_top, huStar_bot⟩ with rStar hrStar
  set m : ℝ := rStar - (h xStar + q xStar)
  let φ : E → ℝ := fun y => h y + q y + m
  have hφ_c2 : ContDiffAt ℝ 2 φ xStar :=
    ((hh_c2.contDiffAt (hD_open.mem_nhds hxStar_D)).add hq_c2.contDiffAt).add contDiffAt_const
  have hφ_eq : u xStar = (φ xStar : EReal) := by
    rw [← hrStar]; dsimp only [φ, m]; congr 1; ring
  have hφ_ge : ∀ᶠ y in 𝓝 xStar, u y ≤ (φ y : EReal) := by
    filter_upwards [hD_open.mem_nhds hxStar_D] with y hy
    have hmy : w y ≤ w xStar := hmax (subset_closure hy)
    have hstar_eq : w xStar = (m : EReal) := by
      dsimp only [w, m]; rw [← hrStar, EReal.coe_sub]
    rw [hstar_eq] at hmy
    dsimp only [w] at hmy
    have h1 := add_le_add hmy (le_refl ((h y + q y : ℝ) : EReal))
    rw [EReal.sub_add_cancel, add_comm, ← EReal.coe_add] at h1
    exact h1
  have hφ_adm := pv_isKAdm_touch_above hk1 hkN hΩ hu (hD.subset hxStar_D)
    hφ_c2 hφ_eq hφ_ge
  have htr_nn : 0 ≤ (A * euclidHessian φ xStar).trace :=
    hA_dual.2 (euclidHessian φ xStar) hφ_adm
  have hq_hess : euclidHessian q xStar = (-ε) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    have hq_eq : q = fun y : E => ((-ε) / 2) * ‖y - 0‖ ^ 2 + (ε / 2) * R' ^ 2 := funext fun y => by
      simp only [q, sub_zero]; ring
    rw [hq_eq, hessianMatrix_quad_sub]
  have hφ_hess : euclidHessian φ xStar = euclidHessian h xStar + (-ε) • 1 := by
    rw [show euclidHessian φ xStar = euclidHessian (fun y => h y + q y) xStar from
        euclidHessian_add_const _ m xStar,
      hessianMatrix_add_on hD_open hxStar_D hh_c2 hq_c2.contDiffOn, hq_hess]
  have htr_A : 0 < A.trace := by
    have hsum : A.trace = ∑ i : Fin (n + 1), hA_pd.isHermitian.eigenvalues i := by
      simpa [RCLike.re_to_real] using hA_pd.isHermitian.trace_eq_sum_eigenvalues
    rw [hsum]
    exact Finset.sum_pos (fun i _ => hA_pd.eigenvalues_pos i) Finset.univ_nonempty
  rw [hφ_hess, Matrix.mul_add, Matrix.trace_add, hh_op xStar hxStar_D, zero_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at htr_nn
  nlinarith

end ViscosityTouchAbove

end TauCeti.PDE

end
