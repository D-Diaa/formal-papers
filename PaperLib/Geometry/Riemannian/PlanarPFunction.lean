/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedBallBoundary
public import PaperLib.Geometry.Riemannian.WangConjecture

import PaperLib.Geometry.Riemannian.BarrierLaplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Planar Subharmonic `P`-Function and Large-Exponent Nonlinear Neumann Uniqueness

Under standard Lean axioms, this module establishes uniqueness of constant solutions to the planar
nonlinear Neumann problem `Δu = 0` in `FlatClosedBall 1` (`B²`), `u > 0`, and
`⟪∇u, ν⟫ + lam * u = u ^ q` on `∂(FlatClosedBall 1)` (`S¹`) across the large-exponent regime
`2 ≤ q` and `0 < lam ≤ 1 / (q - 1)`.

1. **Exact planar harmonic subharmonicity of `Φ = (1 / 2) u ^ (-p) ‖∇u‖²`**:
   for any smooth positive harmonic function `u` on `FlatClosedBall 1` and any `p : ℝ`, expanding
   the Hessian of `u` in a two-dimensional orthonormal frame yields the completed-square lower bound
   `(p / 2) u(x) ^ (-p - 2) ‖∇u(x)‖ ^ 4 ≤ Δ Φ(x)`, so `0 ≤ Δ Φ` whenever `0 ≤ p`.
2. **Strong maximum principle and Hopf boundary-point lemma on `FlatClosedBall 1`**:
   pulling back any smooth subharmonic function `Φ` on `FlatClosedBall 1` to the ambient Euclidean
   plane shows that either `Φ` is constant on `FlatClosedBall 1` or `Φ` attains its global maximum
   at a boundary point `x₀ ∈ ∂(FlatClosedBall 1)` with strictly positive outward normal derivative
   `0 < ⟪∇Φ(x₀), ν(x₀)⟫`.
3. **Large-exponent (`2 ≤ q`) boundary maximum contradiction**:
   at any boundary maximum `x₀ ∈ ∂(FlatClosedBall 1)` of `Φ = planarHarmonicPFunction q u` with
   `2 ≤ q` and `0 < lam ≤ 1 / (q - 1)`, vanishing of the tangential gradient `∇_{S¹}(Φ|_{S¹})(x₀)`
   when `∇_{S¹}(u|_{S¹})(x₀) ≠ 0` and nonpositivity of `Δ_{S¹}(Φ|_{S¹})(x₀)` when
   `∇_{S¹}(u|_{S¹})(x₀) = 0` both force `⟪∇Φ(x₀), ν(x₀)⟫ ≤ 0`, contradicting Hopf's lemma and
   forcing `Φ` and `u` to be constant.

## Main declarations

* `TauCeti.Manifold.planarHarmonicPFunction`,
  `TauCeti.Manifold.planarHarmonicPFunction_def`,
  `TauCeti.Manifold.planarHarmonicPFunction_apply`
* `TauCeti.Manifold.mul_rpow_norm_pow_four_le_laplaceBeltrami_planarHarmonicPFunction`,
  `TauCeti.Manifold.laplaceBeltrami_planarHarmonicPFunction_nonneg`
* `TauCeti.Manifold.eq_const_of_isPositiveHarmonicNonlinearNeumann_flatClosedBall_one_of_two_le`
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Laplacian MeasureTheory Metric
  Module PaperLib.Geometry.Riemannian Set Topology
open LinearMap (BilinForm)
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold RealInnerProductSpace

namespace TauCeti.Manifold

/-! ### Private Algebraic and Calculus Helpers on `FlatClosedBall 1` -/

section PrivateHelpers

private instance instFactFinrankTwoSubharm :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private instance instIsManifoldTopAddOneSubharm :
    IsManifold (𝓡∂ (1 + 1)) (∞ + 1) (FlatClosedBall 1) := by
  simpa using (inferInstance : IsManifold (𝓡∂ (1 + 1)) ∞ (FlatClosedBall 1))

private instance instIsManifoldOneSubharm :
    IsManifold (𝓡∂ (1 + 1)) 1 (FlatClosedBall 1) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsManifoldTwoSubharm :
    IsManifold (𝓡∂ (1 + 1)) 2 (FlatClosedBall 1) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsManifoldBoundaryTopAddOneSubharm :
    IsManifold (𝓡 1) (∞ + 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) := by
  simpa using (inferInstance : IsManifold (𝓡 1) ∞ ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)))

private instance instIsManifoldBoundaryOneSubharm :
    IsManifold (𝓡 1) 1 ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsManifoldBoundaryTwoSubharm :
    IsManifold (𝓡 1) 2 ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsContMDiffRiemannianBundleBoundaryOneSubharm :
    IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦ TangentSpace (𝓡 1) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma laplaceBeltrami_mul_smooth {E H M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    laplaceBeltrami I (f * g) x =
      f x * laplaceBeltrami I g x + g x * laplaceBeltrami I f x +
        2 * inner ℝ (mgradient I f x) (mgradient I g x) := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hGf : ContMDiff I I.tangent ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hGg : ContMDiff I I.tangent ∞ (T% (mgradient I g)) := contMDiff_mgradient hg
  have h1 := hf.smul_section hGg
  have h2 := hg.smul_section hGf
  rw [laplaceBeltrami_def,
    mgradient_mul (fun y ↦ (hf y).mdifferentiableAt (by simp))
      (fun y ↦ (hg y).mdifferentiableAt (by simp))]
  change divergence I ((f • mgradient I g) + (g • mgradient I f)) x = _
  rw [divergence_add I (f • mgradient I g) (g • mgradient I f) x
      ((h1 x).mdifferentiableAt (by simp)) ((h2 x).mdifferentiableAt (by simp)),
    divergence_smul_function I f (mgradient I g) x
      ((hf x).mdifferentiableAt (by simp)) ((hGg x).mdifferentiableAt (by simp)),
    divergence_smul_function I g (mgradient I f) x
      ((hg x).mdifferentiableAt (by simp)) ((hGf x).mdifferentiableAt (by simp)),
    ← laplaceBeltrami_def, ← laplaceBeltrami_def, ← inner_mgradient, ← inner_mgradient,
    real_inner_comm (mgradient I f x) (mgradient I g x)]
  ring

private lemma two_dim_orthonormal_trace_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 2) ℝ V) (B : BilinForm ℝ V)
    (hB : ∀ v w, B v w = B w v) {e₁ ν : V} (he₁ : ‖e₁‖ = 1) (hν : ‖ν‖ = 1)
    (horth : inner ℝ e₁ ν = 0) :
    B e₁ e₁ + B ν ν = B (b 0) (b 0) + B (b 1) (b 1) := by
  let a₀ := inner ℝ (b 0) e₁
  let a₁ := inner ℝ (b 1) e₁
  let c₀ := inner ℝ (b 0) ν
  let c₁ := inner ℝ (b 1) ν
  have he₁_eq : e₁ = a₀ • b 0 + a₁ • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr' e₁).symm
  have hν_eq : ν = c₀ • b 0 + c₁ • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr' ν).symm
  have ha : a₀ ^ 2 + a₁ ^ 2 = 1 := by
    have h := b.sum_sq_inner_right e₁
    rw [Fin.sum_univ_two, he₁, one_pow] at h; exact h
  have hc : c₀ ^ 2 + c₁ ^ 2 = 1 := by
    have h := b.sum_sq_inner_right ν
    rw [Fin.sum_univ_two, hν, one_pow] at h; exact h
  have hac : a₀ * c₀ + a₁ * c₁ = 0 := by
    have h := b.sum_inner_mul_inner e₁ ν
    rw [Fin.sum_univ_two, horth, real_inner_comm (b 0) e₁, real_inner_comm (b 1) e₁] at h
    exact h
  have hd0 : a₀ ^ 2 + c₀ ^ 2 = 1 := by
    linear_combination (1 - c₀ ^ 2) * ha + a₁ ^ 2 * hc + (a₀ * c₀ - a₁ * c₁) * hac
  have hd1 : a₁ ^ 2 + c₁ ^ 2 = 1 := by
    linear_combination ha + hc - hd0
  have hoff : a₀ * a₁ + c₀ * c₁ = 0 := by
    linear_combination -a₀ * a₁ * hc - c₀ * c₁ * ha + (a₀ * c₁ + a₁ * c₀) * hac
  conv_lhs => rw [he₁_eq, hν_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB (b 1) (b 0)]
  linear_combination B (b 0) (b 0) * hd0 + B (b 1) (b 1) * hd1 + 2 * B (b 0) (b 1) * hoff

private lemma hasDerivAt_rpow_sub_const_mul {q lam t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ q - lam * s) (q * t ^ (q - 1) - lam) t := by
  have h := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht)).fun_sub
    ((hasDerivAt_id t).const_mul lam)
  rwa [mul_one] at h

private lemma lap_smul_rpow_crit_alg {c r ur1 ur2 uθθ gsq lhs lrpow ur1_alt : ℝ}
    (hsmul : lhs = c * lrpow)
    (hrpow : lrpow = r * ur1 * uθθ + r * (r - 1) * ur2 * gsq)
    (hgsq : gsq = 0) (hur1 : ur1 = ur1_alt) :
    lhs = c * r * ur1_alt * uθθ := by
  rw [hsmul, hrpow, hgsq, hur1]; ring

private lemma tangential_ne_zero_alg
    {q lam ux uinv urp urp1 X gBsq gud χ nsq Hνν Hgd Hgv dΦg dΦν : ℝ}
    (hq : 1 < q) (hlam_le : lam ≤ 1 / (q - 1))
    (hurp_pos : 0 < urp) (hgBsq_pos : 0 < gBsq) (hpos_norm : 0 < dΦν)
    (hrp1 : urp1 = urp * uinv)
    (hgud : gud = gBsq)
    (hnsq : nsq = gBsq + χ ^ 2)
    (hχ_u : χ = ux * (X - lam))
    (hHgd : Hgd = gBsq * (-Hνν + χ * (q * X - lam - 1)))
    (hHgv : Hgv = gBsq * (q * X - lam - 1) + χ * Hνν)
    (hdΦg_eq : dΦg = urp * Hgd - (q / 2) * urp1 * nsq * gud)
    (hdΦg0 : dΦg = 0)
    (hdΦν_eq : dΦν = urp * Hgv - (q / 2) * urp1 * nsq * χ)
    (hinv_ux : uinv * ux = 1) : False := by
  rw [hrp1, hgud, hHgd] at hdΦg_eq
  rw [hrp1, hHgv] at hdΦν_eq
  have hfac : urp * gBsq * (-Hνν + χ * (q * X - lam - 1) - (q / 2) * uinv * nsq) = 0 := by
    linarith [hdΦg_eq, hdΦg0]
  have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_pos hurp_pos hgBsq_pos).ne'
  have hsolve : Hνν = χ * (q * X - lam - 1) - (q / 2) * uinv * nsq := by linarith
  have hinv_χ : uinv * χ = X - lam := by
    rw [hχ_u, ← mul_assoc, hinv_ux, one_mul]
  have hdΦν_val :
      urp * (gBsq * (q * X - lam - 1) + χ * Hνν) - (q / 2) * (urp * uinv) * nsq * χ =
        urp * ((q - 1) * lam - 1) * nsq := by
    rw [hsolve, hnsq]
    calc urp * (gBsq * (q * X - lam - 1) +
            χ * (χ * (q * X - lam - 1) - q / 2 * uinv * (gBsq + χ ^ 2))) -
          q / 2 * (urp * uinv) * (gBsq + χ ^ 2) * χ
        = urp * (gBsq + χ ^ 2) * (q * X - lam - 1 - q * (uinv * χ)) := by ring
      _ = urp * ((q - 1) * lam - 1) * (gBsq + χ ^ 2) := by rw [hinv_χ]; ring
  rw [hdΦν_eq, hdΦν_val] at hpos_norm
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hlam_q1 : (q - 1) * lam ≤ 1 := by
    have := (le_div_iff₀ hq1_pos).mp hlam_le; linarith
  have hnsq_nn : 0 ≤ nsq := by rw [hnsq]; positivity
  have hle0 : urp * ((q - 1) * lam - 1) * nsq ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hurp_pos.le (by linarith)) hnsq_nn
  linarith

private lemma bochner_circle_bound_alg {urp lapA2 th uθθ dim1 in0 ric0 : ℝ}
    (hurp : 0 < urp) (hth : 0 ≤ th)
    (hboch : (1 / 2 : ℝ) * lapA2 = th + uθθ ^ 2 / dim1 + in0 + ric0)
    (hdim1 : dim1 = 1) (hin0 : in0 = 0) (hric0 : ric0 = 0) :
    urp * uθθ ^ 2 ≤ ((1 / 2 : ℝ) * urp) * lapA2 := by
  rw [hdim1, hin0, hric0, div_one, add_zero, add_zero] at hboch
  nlinarith

private lemma eq_neg_sub_of_eq_add_add {z uθθ Hνν Hmc uν : ℝ}
    (hz : z = 0) (hmc : Hmc = ((1 : ℕ) : ℝ)) (hlb : z = uθθ + Hνν + Hmc * uν) :
    Hνν = -uθθ - uν := by
  rw [hz, hmc] at hlb; push_cast at hlb; linarith

private lemma nonpos_of_nonneg_of_eq_neg_one_mul {a b : ℝ} (ha : 0 ≤ a) (h : a = -1 * b) :
    b ≤ 0 := by
  linarith

private lemma u_sub_lam_alg {uν ux uq X lam : ℝ}
    (hub : uν + lam * ux = uq) (hpow : ux * X = uq) :
    uν = ux * (X - lam) := by
  linarith

private lemma phi_boundary_decomp_alg {urp gsq ux uq urp2 lam uν : ℝ}
    (hub : uν + lam * ux = uq)
    (hrpq : urp * uq ^ 2 = uq) (hrp1 : urp * (uq * ux) = ux) (hrp2 : urp * ux ^ 2 = urp2) :
    (1 / 2 : ℝ) * urp * (gsq + uν ^ 2) =
      ((1 / 2 : ℝ) * urp) * gsq +
        ((1 / 2 : ℝ) * uq + (-lam * ux) + (lam ^ 2 / 2) * urp2) := by
  have huv : uν = uq - lam * ux := by linarith
  rw [huv]
  calc (1 / 2 : ℝ) * urp * (gsq + (uq - lam * ux) ^ 2)
      = (1 / 2 : ℝ) * urp * gsq + (1 / 2 : ℝ) * (urp * uq ^ 2) -
          lam * (urp * (uq * ux)) + (lam ^ 2 / 2) * (urp * ux ^ 2) := by ring
    _ = _ := by rw [hrpq, hrp1, hrp2]; ring

private lemma lap_R_alg {q lam ux urp X Xinv uν uθθ l1 l2 l3 : ℝ}
    (hX_ne : X ≠ 0) (h1 : l1 = (q / 2) * X * uθθ) (h2 : l2 = -lam * uθθ)
    (h3 : l3 = (lam ^ 2 / 2) * (2 - q) * Xinv * uθθ)
    (hXinv : X * Xinv = 1)
    (huν : uν = ux * (X - lam)) (hurp : urp * ux = Xinv) :
    l1 + l2 + l3 = urp * uν * ((q / 2) * X + (q / 2 - 1) * lam) * uθθ := by
  have hinv_eq : Xinv = X⁻¹ := by
    apply mul_left_cancel₀ hX_ne
    rw [hXinv, mul_inv_cancel₀ hX_ne]
  rw [h1, h2, h3, huν]
  calc (q / 2) * X * uθθ + -lam * uθθ + (lam ^ 2 / 2) * (2 - q) * Xinv * uθθ
      = X⁻¹ * (X - lam) * ((q / 2) * X + (q / 2 - 1) * lam) * uθθ := by
          rw [hinv_eq]; field_simp [hX_ne]; ring
    _ = (urp * ux) * (X - lam) * ((q / 2) * X + (q / 2 - 1) * lam) * uθθ := by
          rw [← hinv_eq, hurp]
    _ = _ := by ring

private lemma dPhi_nu_eq_zero_alg {q lam ux uinv urp urp1 X uν uθθ Hgu nsq lhs : ℝ}
    (hlhs : lhs = urp * Hgu - (q / 2) * urp1 * nsq * uν)
    (hHgu : Hgu = uν * (-uθθ - uν))
    (hnsq : nsq = uν ^ 2)
    (hrp1 : urp1 = urp * uinv)
    (huν : uν = ux * (X - lam))
    (hinv_ux : uinv * ux = 1) :
    lhs = -urp * (uν * uθθ + (1 + (q / 2) * (X - lam)) * uν ^ 2) := by
  have hu_inv : uinv * uν = X - lam := by rw [huν, ← mul_assoc, hinv_ux, one_mul]
  rw [hlhs, hHgu, hnsq, hrp1]
  calc urp * (uν * (-uθθ - uν)) - (q / 2) * (urp * uinv) * uν ^ 2 * uν
      = -urp * (uν * uθθ + (1 + (q / 2) * (uinv * uν)) * uν ^ 2) := by ring
    _ = _ := by rw [hu_inv]

private lemma tangential_eq_zero_alg
    {q lam urp X uν uθθ lapΦ lapA1A2 lapR dΦν : ℝ}
    (hq2 : 2 ≤ q) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (q - 1))
    (hurp_pos : 0 < urp) (hX_pos : 0 < X)
    (hlap_le : lapΦ ≤ 0) (hdecomp : lapΦ = lapA1A2 + lapR)
    (hA : urp * uθθ ^ 2 ≤ lapA1A2)
    (hR : lapR = urp * uν * ((q / 2) * X + (q / 2 - 1) * lam) * uθθ)
    (hpos_norm : 0 < dΦν)
    (hdΦν : dΦν = -urp * (uν * uθθ + (1 + (q / 2) * (X - lam)) * uν ^ 2)) : False := by
  let B := (q / 2) * X + (q / 2 - 1) * lam
  have hB_pos : 0 < B := by
    have : 0 ≤ (q / 2 - 1) * lam := mul_nonneg (by linarith) hlam_pos.le
    have : 0 < (q / 2) * X := mul_pos (by linarith) hX_pos
    dsimp only [B]; linarith
  have hineq2 : uθθ ^ 2 + B * (uθθ * uν) ≤ 0 := by
    rw [hdecomp, hR] at hlap_le
    have hsum_le : urp * (uθθ ^ 2 + B * (uθθ * uν)) ≤ 0 := by dsimp only [B]; nlinarith
    nlinarith
  have hineq1 : uν * uθθ + B * uν ^ 2 < 0 := by
    rw [hdΦν] at hpos_norm
    have h1 : uν * uθθ + (1 + (q / 2) * (X - lam)) * uν ^ 2 < 0 := by nlinarith
    have hlam_q1 : (q - 1) * lam ≤ 1 := by
      have hq1_pos : 0 < q - 1 := by linarith
      have := (le_div_iff₀ hq1_pos).mp hlam_le; linarith
    have hB_le : B ≤ 1 + (q / 2) * (X - lam) := by dsimp only [B]; linarith
    nlinarith [sq_nonneg uν]
  have hsq_neg : (uθθ + B * uν) ^ 2 < 0 := by nlinarith [hineq1, hineq2, hB_pos]
  nlinarith [sq_nonneg (uθθ + B * uν)]

end PrivateHelpers

/-! ### 1. Planar Harmonic `P`-Function and Exact 2D Subharmonicity -/

section PlanarHarmonicPFunction

/-- The planar weighted gradient energy `P`-function on `FlatClosedBall 1`:
`Φ(x) = (1 / 2) u(x) ^ (-p) ‖∇u(x)‖²`. -/
def planarHarmonicPFunction (p : ℝ) (u : FlatClosedBall 1 → ℝ) (x : FlatClosedBall 1) : ℝ :=
  (1 / 2 : ℝ) * u x ^ (-p) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2

theorem planarHarmonicPFunction_def (p : ℝ) (u : FlatClosedBall 1 → ℝ) :
    planarHarmonicPFunction p u =
      fun x ↦ (1 / 2 : ℝ) * u x ^ (-p) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2 := by
  ext x; rw [planarHarmonicPFunction]

@[simp, grind =]
theorem planarHarmonicPFunction_apply (p : ℝ) (u : FlatClosedBall 1 → ℝ) (x : FlatClosedBall 1) :
    planarHarmonicPFunction p u x =
      (1 / 2 : ℝ) * u x ^ (-p) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2 := by
  rw [planarHarmonicPFunction]

private lemma contMDiff_planarHarmonicPFunction (p : ℝ) {u : FlatClosedBall 1 → ℝ}
    (hu : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) :
    ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ (planarHarmonicPFunction p u) := by
  rw [planarHarmonicPFunction_def]
  exact (contMDiff_const.mul (hu.rpow_const_of_ne (fun x ↦ (hu_pos x).ne') (-p))).mul
    (contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hu))

private lemma mgradient_planarHarmonicPFunction (p : ℝ) {u : FlatClosedBall 1 → ℝ}
    (hu : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) (x : FlatClosedBall 1) :
    mgradient (𝓡∂ (1 + 1)) (planarHarmonicPFunction p u) x =
      u x ^ (-p) •
        leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) u) x
          (mgradient (𝓡∂ (1 + 1)) u x) -
        ((p / 2) * u x ^ (-p - 1) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2) •
          mgradient (𝓡∂ (1 + 1)) u x := by
  let f : FlatClosedBall 1 → ℝ := fun y ↦ (1 / 2 : ℝ) * u y ^ (-p)
  let g : FlatClosedBall 1 → ℝ := fun y ↦ ‖mgradient (𝓡∂ (1 + 1)) u y‖ ^ 2
  have hf : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ f :=
    contMDiff_const.mul (hu.rpow_const_of_ne (fun y ↦ (hu_pos y).ne') (-p))
  have hg : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ g :=
    contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hu)
  have hfun : planarHarmonicPFunction p u = f * g := funext fun y ↦ planarHarmonicPFunction_apply ..
  have hmf : mgradient (𝓡∂ (1 + 1)) f x =
      (-(p / 2) * u x ^ (-p - 1)) • mgradient (𝓡∂ (1 + 1)) u x := by
    change mgradient (𝓡∂ (1 + 1)) ((1 / 2 : ℝ) • fun y ↦ u y ^ (-p)) x = _
    rw [mgradient_smul, Pi.smul_apply,
      mgradient_rpow_const ((hu x).mdifferentiableAt (by simp)) (hu_pos x).ne' (-p), smul_smul]
    congr 1; ring
  have hmg : mgradient (𝓡∂ (1 + 1)) g x =
      (2 : ℝ) • leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) u) x
        (mgradient (𝓡∂ (1 + 1)) u x) := by
    dsimp only [g]
    rw [leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq
      ((hu.of_le (by simp)).contMDiffAt), smul_smul]; norm_num
  apply ext_inner_right ℝ; intro w
  rw [hfun, mgradient_mul (fun y ↦ (hf y).mdifferentiableAt (by simp))
      (fun y ↦ (hg y).mdifferentiableAt (by simp))]
  dsimp only [Pi.add_apply, Pi.smul_apply]
  rw [hmf, hmg, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  dsimp only [f, g]; ring

private lemma inner_mgradient_planarHarmonicPFunction (p : ℝ) {u : FlatClosedBall 1 → ℝ}
    (hu : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (x : FlatClosedBall 1) (w : TangentSpace (𝓡∂ (1 + 1)) x) :
    inner ℝ (mgradient (𝓡∂ (1 + 1)) (planarHarmonicPFunction p u) x) w =
      u x ^ (-p) * hessian (𝓡∂ (1 + 1)) u x (mgradient (𝓡∂ (1 + 1)) u x) w -
        (p / 2) * u x ^ (-p - 1) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2 *
          inner ℝ (mgradient (𝓡∂ (1 + 1)) u x) w := by
  have h1 := congrArg (fun v ↦ inner ℝ v w) (mgradient_planarHarmonicPFunction p hu hu_pos x)
  rw [inner_sub_left] at h1
  exact h1.trans (congrArg₂ Sub.sub
    ((real_inner_smul_left _ _ _).trans
      (congrArg (_ * ·) (hessian_def (I := 𝓡∂ (1 + 1)) u x (mgradient (𝓡∂ (1 + 1)) u x) w).symm))
    (real_inner_smul_left _ _ _))

/-- **Exact 2D completed-square subharmonicity lower bound** for `planarHarmonicPFunction`:
for every smooth positive harmonic function `u` on `FlatClosedBall 1` and `p : ℝ`,
`(p / 2) * u(x) ^ (-p - 2) * ‖∇u(x)‖ ^ 4 ≤ Δ(planarHarmonicPFunction p u)(x)`. -/
theorem mul_rpow_norm_pow_four_le_laplaceBeltrami_planarHarmonicPFunction (p : ℝ)
    {u : FlatClosedBall 1 → ℝ} (hu : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (hu_harm : ∀ x, laplaceBeltrami (𝓡∂ (1 + 1)) u x = 0) (x : FlatClosedBall 1) :
    (p / 2) * u x ^ (-p - 2) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 4 ≤
      laplaceBeltrami (𝓡∂ (1 + 1)) (planarHarmonicPFunction p u) x := by
  let f : FlatClosedBall 1 → ℝ := fun y ↦ (1 / 2 : ℝ) * u y ^ (-p)
  let g : FlatClosedBall 1 → ℝ := fun y ↦ ‖mgradient (𝓡∂ (1 + 1)) u y‖ ^ 2
  have hrp : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ (fun y ↦ u y ^ (-p)) :=
    hu.rpow_const_of_ne (fun y ↦ (hu_pos y).ne') (-p)
  have hf : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ f := contMDiff_const.mul hrp
  have hg : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ g :=
    contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hu)
  have hfun : planarHarmonicPFunction p u = f * g := funext fun y ↦ planarHarmonicPFunction_apply ..
  have hΔf : laplaceBeltrami (𝓡∂ (1 + 1)) f x =
      (p * (p + 1) / 2) * u x ^ (-p - 2) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2 := by
    change laplaceBeltrami (𝓡∂ (1 + 1)) ((1 / 2 : ℝ) • fun y ↦ u y ^ (-p)) x = _
    rw [laplaceBeltrami_smul (𝓡∂ (1 + 1)) (1 / 2 : ℝ) (hrp.of_le (by simp)) x,
      laplaceBeltrami_rpow_const (I := 𝓡∂ (1 + 1)) hu hu_pos (-p) x, hu_harm x]
    ring
  have hmf : mgradient (𝓡∂ (1 + 1)) f x =
      (-(p / 2) * u x ^ (-p - 1)) • mgradient (𝓡∂ (1 + 1)) u x := by
    change mgradient (𝓡∂ (1 + 1)) ((1 / 2 : ℝ) • fun y ↦ u y ^ (-p)) x = _
    rw [mgradient_smul, Pi.smul_apply,
      mgradient_rpow_const ((hu x).mdifferentiableAt (by simp)) (hu_pos x).ne' (-p), smul_smul]
    congr 1; ring
  have hmg : mgradient (𝓡∂ (1 + 1)) g x =
      (2 : ℝ) • leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) u) x
        (mgradient (𝓡∂ (1 + 1)) u x) := by
    dsimp only [g]
    rw [leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq
      ((hu.of_le (by simp)).contMDiffAt), smul_smul]; norm_num
  have hcross : 2 * inner ℝ (mgradient (𝓡∂ (1 + 1)) f x) (mgradient (𝓡∂ (1 + 1)) g x) =
      -2 * p * u x ^ (-p - 1) *
        hessian (𝓡∂ (1 + 1)) u x (mgradient (𝓡∂ (1 + 1)) u x) (mgradient (𝓡∂ (1 + 1)) u x) := by
    rw [hmf, hmg, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm _ (mgradient (𝓡∂ (1 + 1)) u x), ← hessian_def (I := 𝓡∂ (1 + 1))]; ring
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡∂ (1 + 1)) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (1 + 1)) x)).reindex
      (finCongr (finrank_euclideanSpace_fin :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 2))
  have hboch := laplaceBeltrami_norm_sq_mgradient (I := 𝓡∂ (1 + 1)) hu x b
  have hgΔu : mgradient (𝓡∂ (1 + 1)) (laplaceBeltrami (𝓡∂ (1 + 1)) u) x = 0 := by
    rw [show laplaceBeltrami (𝓡∂ (1 + 1)) u = fun _ ↦ (0 : ℝ) from funext hu_harm]
    exact ext_inner_right ℝ fun w ↦ by
      rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
  rw [← inner_mgradient, hgΔu, inner_zero_left, ricciTensor_flatClosedBall_eq_zero 1 x,
    LinearMap.zero_apply, LinearMap.zero_apply] at hboch
  have htr : hessian (𝓡∂ (1 + 1)) u x (b 0) (b 0) + hessian (𝓡∂ (1 + 1)) u x (b 1) (b 1) = 0 := by
    have h := laplaceBeltrami_eq_sum_hessian (𝓡∂ (1 + 1)) u x b
    rw [hu_harm x, Fin.sum_univ_two] at h; exact h.symm
  have hsym : hessian (𝓡∂ (1 + 1)) u x (b 1) (b 0) = hessian (𝓡∂ (1 + 1)) u x (b 0) (b 1) :=
    hessian_symm x ((hu.of_le (by simp)).contMDiffAt) (b 1) (b 0)
  let h₀₀ := hessian (𝓡∂ (1 + 1)) u x (b 0) (b 0)
  let h₀₁ := hessian (𝓡∂ (1 + 1)) u x (b 0) (b 1)
  have hh₁₁ : hessian (𝓡∂ (1 + 1)) u x (b 1) (b 1) = -h₀₀ := by dsimp only [h₀₀]; linarith
  have hΔg : laplaceBeltrami (𝓡∂ (1 + 1)) g x = 4 * h₀₀ ^ 2 + 4 * h₀₁ ^ 2 := by
    dsimp only [g] at hboch ⊢
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hsym, hh₁₁] at hboch
    dsimp only [h₀₀, h₀₁] at hboch ⊢; linarith
  let g₀ := inner ℝ (b 0) (mgradient (𝓡∂ (1 + 1)) u x)
  let g₁ := inner ℝ (b 1) (mgradient (𝓡∂ (1 + 1)) u x)
  have hgu_eq : mgradient (𝓡∂ (1 + 1)) u x = g₀ • b 0 + g₁ • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr' (mgradient (𝓡∂ (1 + 1)) u x)).symm
  have hnsq : ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2 = g₀ ^ 2 + g₁ ^ 2 := by
    have h := b.sum_sq_inner_right (mgradient (𝓡∂ (1 + 1)) u x)
    rw [Fin.sum_univ_two] at h; exact h.symm
  have hhess_gu :
      hessian (𝓡∂ (1 + 1)) u x (mgradient (𝓡∂ (1 + 1)) u x) (mgradient (𝓡∂ (1 + 1)) u x) =
        (g₀ ^ 2 - g₁ ^ 2) * h₀₀ + 2 * g₀ * g₁ * h₀₁ := by
    change hessianBilin (𝓡∂ (1 + 1)) u x
      (mgradient (𝓡∂ (1 + 1)) u x) (mgradient (𝓡∂ (1 + 1)) u x) = _
    conv_lhs => rw [hgu_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hessianBilin_apply, hsym, hh₁₁]
    dsimp only [h₀₀, h₀₁]; ring
  have hrp1 : u x ^ (-p - 1) = u x ^ (-p) * (u x)⁻¹ := by
    rw [← Real.rpow_neg_one (u x), ← Real.rpow_add (hu_pos x)]; congr 1
  have hrp2 : u x ^ (-p - 2) = u x ^ (-p) * ((u x)⁻¹) ^ 2 := by
    rw [sq, ← Real.rpow_neg_one (u x), ← Real.rpow_add (hu_pos x), ← Real.rpow_add (hu_pos x)]
    congr 1; ring
  have hid : laplaceBeltrami (𝓡∂ (1 + 1)) (planarHarmonicPFunction p u) x =
      u x ^ (-p) *
        (2 * (h₀₀ - (p / 2) * (u x)⁻¹ * (g₀ ^ 2 - g₁ ^ 2)) ^ 2 +
          2 * (h₀₁ - p * (u x)⁻¹ * g₀ * g₁) ^ 2) +
        (p / 2) * u x ^ (-p - 2) * ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 4 := by
    rw [hfun, laplaceBeltrami_mul_smooth hf hg x, hΔg, hΔf, hcross, hhess_gu]
    dsimp only [f, g]
    rw [show ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 4 = (‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 2) ^ 2 by ring,
      hnsq, hrp1, hrp2]
    ring
  rw [hid]
  have hsq_nn : 0 ≤ u x ^ (-p) *
      (2 * (h₀₀ - (p / 2) * (u x)⁻¹ * (g₀ ^ 2 - g₁ ^ 2)) ^ 2 +
        2 * (h₀₁ - p * (u x)⁻¹ * g₀ * g₁) ^ 2) :=
    mul_nonneg (Real.rpow_nonneg (hu_pos x).le _) (by positivity)
  linarith

/-- For `0 ≤ p` and smooth positive harmonic `u` on `FlatClosedBall 1`,
`planarHarmonicPFunction p u` is subharmonic everywhere (`0 ≤ Δ Φ(x)`). -/
theorem laplaceBeltrami_planarHarmonicPFunction_nonneg {p : ℝ} (hp : 0 ≤ p)
    {u : FlatClosedBall 1 → ℝ} (hu : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (hu_harm : ∀ x, laplaceBeltrami (𝓡∂ (1 + 1)) u x = 0) (x : FlatClosedBall 1) :
    0 ≤ laplaceBeltrami (𝓡∂ (1 + 1)) (planarHarmonicPFunction p u) x :=
  (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu_pos x).le _))
    (pow_nonneg (norm_nonneg _) 4)).trans
    (mul_rpow_norm_pow_four_le_laplaceBeltrami_planarHarmonicPFunction p hu hu_pos hu_harm x)

end PlanarHarmonicPFunction

/-! ### 2. Strong Maximum Principle and Hopf Boundary-Point Dichotomy on `FlatClosedBall 1` -/

section PlanarBallHopfDichotomy

private noncomputable def toPlanarBall (y : EuclideanSpace ℝ (Fin (1 + 1))) : FlatClosedBall 1 :=
  if hy : ‖y‖ ≤ 1 then
    WithMetric.toWithMetric (flatClosedBallMetric 1) ⟨y, mem_closedBall_zero_iff.mpr hy⟩
  else
    WithMetric.toWithMetric (flatClosedBallMetric 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private lemma flatClosedBallVal_toPlanarBall {y : EuclideanSpace ℝ (Fin (1 + 1))} (hy : ‖y‖ ≤ 1) :
    flatClosedBallVal 1 (toPlanarBall y) = y := by
  simp only [toPlanarBall, hy, ↓reduceDIte, flatClosedBallVal_toWithMetric]

private lemma toPlanarBall_flatClosedBallVal (x : FlatClosedBall 1) :
    toPlanarBall (flatClosedBallVal 1 x) = x := by
  simp only [toPlanarBall, norm_flatClosedBallVal_le 1 x, ↓reduceDIte]
  exact flatClosedBallVal_injective 1 (flatClosedBallVal_toWithMetric 1 _)

private lemma contMDiffAt_toPlanarBall {y : EuclideanSpace ℝ (Fin (1 + 1))} (hy : ‖y‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (𝓡∂ (1 + 1)) ∞ toPlanarBall y := by
  let E := EuclideanSpace ℝ (Fin (1 + 1))
  let g₀ : E → Metric.closedBall (0 : E) 1 := fun z ↦
    if hz : ‖z‖ ≤ 1 then ⟨z, mem_closedBall_zero_iff.mpr hz⟩
    else ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hsub : (Subtype.val ∘ g₀) =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    simp [g₀, (mem_ball_zero_iff.mp hz).le]
  rw [show toPlanarBall = WithMetric.toWithMetric (flatClosedBallMetric 1) ∘ g₀ from by
    ext z; by_cases hz : ‖z‖ ≤ 1 <;> simp [toPlanarBall, g₀, hz]]
  exact (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric 1) (k := ∞)).contMDiffAt.comp
    y ((TauCeti.contMDiffAt_iff_comp_subtypeVal_closedBall (n := 1 + 1)).mpr
      (contMDiffAt_id.congr_of_eventuallyEq hsub))

private lemma continuousOn_comp_toPlanarBall {Φ : FlatClosedBall 1 → ℝ}
    (hΦ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ Φ) :
    ContinuousOn (Φ ∘ toPlanarBall)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1).domRestrict
      (Φ ∘ toPlanarBall) = Φ ∘ WithMetric.toWithMetric (flatClosedBallMetric 1) := by
    ext q
    have hq : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2
    dsimp only [Set.domRestrict, Function.comp_apply, toPlanarBall]
    rw [dite_eq_left hq]
  rw [heq]
  exact hΦ.continuous.comp
    (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric 1) (k := 0)).continuous

private lemma hasDerivWithinAt_comp_of_flatClosedBallVal {Φ : FlatClosedBall 1 → ℝ}
    (hΦ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ Φ) {γ : ℝ → FlatClosedBall 1}
    (hγ_md : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ (1 + 1)) γ (Iic 0) 0)
    {x₀ : FlatClosedBall 1} (hγ0 : γ 0 = x₀)
    (hx₀ : x₀ ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))
    (hγ_hd : HasDerivWithinAt (flatClosedBallVal 1 ∘ γ) (flatClosedBallVal 1 x₀) (Iic 0) 0) :
    HasDerivWithinAt (Φ ∘ γ)
      (inner ℝ (mgradient (𝓡∂ (1 + 1)) Φ x₀) (unitOutwardNormal hx₀)) (Iic 0) 0 := by
  subst hγ0
  have hu : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) 0 := uniqueDiffOn_Iic 0 0 self_mem_Iic
  have huM : UniqueMDiffWithinAt 𝓘(ℝ) (Iic (0 : ℝ)) 0 := hu.uniqueMDiffWithinAt
  have hv_eq : mfderivWithin 𝓘(ℝ) (𝓡∂ (1 + 1)) γ (Iic 0) 0 (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)) =
      unitOutwardNormal hx₀ := by
    apply (isLocalRiemannianIsometry_flatClosedBallVal 1).mfderiv_injective (γ 0)
    apply (NormedSpace.fromTangentSpace (flatClosedBallVal 1 (γ 0))).injective
    rw [fromTangentSpace_mfderiv_flatClosedBallVal_unitOutwardNormal hx₀]
    change (mvfderiv (𝓡∂ (1 + 1)) (flatClosedBallVal 1) (γ 0))
      (mfderivWithin 𝓘(ℝ) (𝓡∂ (1 + 1)) γ (Iic 0) 0 1) = flatClosedBallVal 1 (γ 0)
    have hcomp := ContinuousLinearMap.ext_iff.mp
      (mvfderiv_comp_mfderivWithin (0 : ℝ)
        ((isLocalRiemannianIsometry_flatClosedBallVal 1).mdifferentiableAt (γ 0)) hγ_md huM) 1
    rw [ContinuousLinearMap.comp_apply] at hcomp
    have hft : ((NormedSpace.fromTangentSpace (0 : ℝ)).toContinuousLinearMap)
        (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)) = (1 : ℝ) := rfl
    rw [← hcomp, mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply, hft,
      hγ_hd.hasFDerivWithinAt.fderivWithin hu, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul]
  have hΦγ_md : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (Φ ∘ γ) (Iic 0) 0 :=
    ((hΦ (γ 0)).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt 0 hγ_md
  have hΦγ_diff : DifferentiableWithinAt ℝ (Φ ∘ γ) (Iic 0) 0 :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp hΦγ_md
  have hΦγ_val : derivWithin (Φ ∘ γ) (Iic 0) 0 =
      inner ℝ (mgradient (𝓡∂ (1 + 1)) Φ (γ 0)) (unitOutwardNormal hx₀) := by
    have hcomp := ContinuousLinearMap.ext_iff.mp
      (mvfderiv_comp_mfderivWithin (0 : ℝ) ((hΦ (γ 0)).mdifferentiableAt (by simp)) hγ_md huM) 1
    rw [ContinuousLinearMap.comp_apply, hv_eq, ← inner_mgradient] at hcomp
    rw [← fderivWithin_derivWithin, ← hcomp, mvfderivWithin_eq_fderivWithin]
    rfl
  exact hΦγ_val ▸ hΦγ_diff.hasDerivWithinAt

private lemma hasDerivWithinAt_radial_inward {Φ : FlatClosedBall 1 → ℝ}
    (hΦ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ Φ) {x₀ : FlatClosedBall 1}
    (hx₀ : x₀ ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :
    HasDerivWithinAt
      (fun t : ℝ ↦
        (Φ ∘ toPlanarBall)
          (flatClosedBallVal 1 x₀ + t • ((1 : ℝ)⁻¹ • (flatClosedBallVal 1 x₀ - 0))))
      (inner ℝ (mgradient (𝓡∂ (1 + 1)) Φ x₀) (unitOutwardNormal hx₀)) (Iic 0) 0 := by
  let E := EuclideanSpace ℝ (Fin (1 + 1))
  let z₀ : E := flatClosedBallVal 1 x₀
  have hz₀ : ‖z₀‖ = 1 := (mem_boundary_flatClosedBall_iff 1 x₀).mp hx₀
  have hmem_seg {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) : ‖z₀ + t • z₀‖ ≤ 1 := by
    rw [show z₀ + t • z₀ = (1 + t) • z₀ by rw [add_smul, one_smul], norm_smul,
      Real.norm_eq_abs, hz₀, mul_one, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  let g₀ : ℝ → Metric.closedBall (0 : E) 1 := fun t ↦
    if ht : t ∈ Icc (-1 : ℝ) 0 then ⟨z₀ + t • z₀, mem_closedBall_zero_iff.mpr (hmem_seg ht)⟩
    else ⟨z₀, mem_closedBall_zero_iff.mpr hz₀.le⟩
  let γ : ℝ → FlatClosedBall 1 := WithMetric.toWithMetric (flatClosedBallMetric 1) ∘ g₀
  have hIcc_nhds : Icc (-1 : ℝ) 0 ∈ 𝓝[≤] (0 : ℝ) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Iic 0) (Ioi_mem_nhds (by norm_num)))
      (fun t ⟨ht1, ht2⟩ ↦ ⟨ht2.le, ht1⟩)
  have hval_ev : (Subtype.val ∘ g₀) =ᶠ[𝓝[≤] (0 : ℝ)] fun t : ℝ ↦ z₀ + t • z₀ := by
    filter_upwards [hIcc_nhds] with t ht
    dsimp only [Function.comp_apply, g₀]
    rw [dite_eq_left ht]
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have hg₀_0 : (g₀ 0).1 = z₀ := by
    dsimp only [g₀]; rw [dite_eq_left h0_mem]; dsimp only; rw [zero_smul, add_zero]
  have hγ0 : γ 0 = x₀ := by
    apply flatClosedBallVal_injective 1
    dsimp only [γ, Function.comp_apply]
    rw [flatClosedBallVal_toWithMetric, hg₀_0]
  have hg₀_cd : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ (1 + 1)) ∞ g₀ (Iic 0) 0 := by
    rw [TauCeti.contMDiffWithinAt_iff_comp_subtypeVal_closedBall (n := 1 + 1)]
    have hlin_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ z₀ + t • z₀) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact ((hlin_cd.contMDiff 0).contMDiffWithinAt).congr_of_eventuallyEq hval_ev
      (by dsimp only [Function.comp_apply]; rw [hg₀_0, zero_smul, add_zero])
  have hγ_md : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ (1 + 1)) γ (Iic 0) 0 :=
    (((WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric 1)
      (k := ∞)).contMDiffAt.comp_contMDiffWithinAt 0 hg₀_cd)).mdifferentiableWithinAt (by simp)
  have hlin_hd : HasDerivWithinAt (fun t : ℝ ↦ z₀ + t • z₀) z₀ (Iic 0) 0 := by
    simpa using ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).smul_const z₀).const_add z₀
  have hval_γ : (flatClosedBallVal 1 ∘ γ) =ᶠ[𝓝[≤] (0 : ℝ)] fun t : ℝ ↦ z₀ + t • z₀ := by
    filter_upwards [hIcc_nhds] with t ht
    dsimp only [Function.comp_apply, γ, g₀]
    rw [dite_eq_left ht, flatClosedBallVal_toWithMetric]
  have hγ_hd : HasDerivWithinAt (flatClosedBallVal 1 ∘ γ) z₀ (Iic 0) 0 :=
    hlin_hd.congr_of_eventuallyEq hval_γ
      (by dsimp only [Function.comp_apply, γ]; rw [flatClosedBallVal_toWithMetric, hg₀_0,
        zero_smul, add_zero])
  have hΦγ_hd := hasDerivWithinAt_comp_of_flatClosedBallVal hΦ hγ_md hγ0 hx₀ hγ_hd
  have htarget_ev :
      (fun t : ℝ ↦ (Φ ∘ toPlanarBall)
        (flatClosedBallVal 1 x₀ + t • ((1 : ℝ)⁻¹ • (flatClosedBallVal 1 x₀ - 0)))) =ᶠ[𝓝[≤] 0]
      (Φ ∘ γ) := by
    filter_upwards [hIcc_nhds] with t ht
    have hsimp : flatClosedBallVal 1 x₀ + t • ((1 : ℝ)⁻¹ • (flatClosedBallVal 1 x₀ - 0)) =
        z₀ + t • z₀ := by simp [z₀]
    rw [hsimp]
    dsimp only [Function.comp_apply]
    congr 1
    apply flatClosedBallVal_injective 1
    rw [flatClosedBallVal_toPlanarBall (hmem_seg ht)]
    dsimp only [γ, Function.comp_apply, g₀]
    rw [dite_eq_left ht, flatClosedBallVal_toWithMetric]
  exact hΦγ_hd.congr_of_eventuallyEq htarget_ev (by
    dsimp only [Function.comp_apply]
    rw [hγ0]; simp [toPlanarBall_flatClosedBallVal])

private lemma eq_const_or_exists_boundary_max_pos_normal {Φ : FlatClosedBall 1 → ℝ}
    (hΦ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ Φ)
    (hlap : ∀ x, 0 ≤ laplaceBeltrami (𝓡∂ (1 + 1)) Φ x) :
    (∃ c : ℝ, ∀ x : FlatClosedBall 1, Φ x = c) ∨
      ∃ (x₀ : FlatClosedBall 1) (hx₀ : x₀ ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
        IsMaxOn Φ univ x₀ ∧
          0 < inner ℝ (mgradient (𝓡∂ (1 + 1)) Φ x₀) (unitOutwardNormal hx₀) := by
  let E := EuclideanSpace ℝ (Fin (1 + 1))
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hΦ.continuous.continuousOn
  let F : E → ℝ := Φ ∘ toPlanarBall
  have hF_val (x : FlatClosedBall 1) : F (flatClosedBallVal 1 x) = Φ x :=
    congrArg Φ (toPlanarBall_flatClosedBallVal x)
  have hclos : closure (Metric.ball (0 : E) 1) = Metric.closedBall (0 : E) 1 :=
    closure_ball 0 one_ne_zero
  have hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) 1)) := by
    rw [hclos]; exact continuousOn_comp_toPlanarBall hΦ
  have hF_cd {z : E} (hz : z ∈ Metric.ball (0 : E) 1) : ContDiffAt ℝ 2 F z := by
    have hinf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F z :=
      (hΦ (toPlanarBall z)).comp z (contMDiffAt_toPlanarBall (mem_ball_zero_iff.mp hz))
    exact (contMDiffAt_iff_contDiffAt.mp hinf).of_le (by simp)
  have hF_lap {z : E} (hz : z ∈ Metric.ball (0 : E) 1) : 0 ≤ Δ F z := by
    have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hcd' : ContDiffAt ℝ 2 F (flatClosedBallVal 1 (toPlanarBall z)) := by
      rw [flatClosedBallVal_toPlanarBall hz_le]; exact hF_cd hz
    have hlb := laplaceBeltrami_comp_flatClosedBallVal (n := 1) (x := toPlanarBall z) hcd'
    rw [show F ∘ flatClosedBallVal 1 = Φ from funext hF_val,
      flatClosedBallVal_toPlanarBall hz_le] at hlb
    rw [← hlb]; exact hlap (toPlanarBall z)
  by_cases hint : ∃ x₁ : FlatClosedBall 1, ‖flatClosedBallVal 1 x₁‖ < 1 ∧ Φ x₁ = Φ x₀
  · rcases hint with ⟨x₁, hx₁_lt, hx₁_eq⟩
    let z₁ := flatClosedBallVal 1 x₁
    have hz₁_ball : z₁ ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr hx₁_lt
    have hF_max : IsMaxOn F (closure (Metric.ball (0 : E) 1)) z₁ := fun z hz ↦ by
      rw [hclos] at hz
      change F z ≤ F z₁
      rw [hF_val x₁, hx₁_eq]
      exact hx₀_max (mem_univ (toPlanarBall z))
    have hconst := TauCeti.eqOn_const_closure_of_laplacian_nonneg_of_isMaxOn
      Metric.isOpen_ball hz₁_ball (convex_ball (0 : E) 1).isPreconnected
      hF_cont (fun z hz ↦ hF_cd hz) (fun z hz ↦ hF_lap hz) hF_max
    refine Or.inl ⟨Φ x₁, fun x ↦ ?_⟩
    have hx_cb : flatClosedBallVal 1 x ∈ closure (Metric.ball (0 : E) 1) := by
      rw [hclos]; exact mem_closedBall_zero_iff.mpr (norm_flatClosedBallVal_le 1 x)
    have h := hconst hx_cb
    dsimp only [Function.const_apply] at h
    rwa [hF_val x, hF_val x₁] at h
  · push Not at hint
    have hx₀_bd : x₀ ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1) := by
      rw [mem_boundary_flatClosedBall_iff]
      by_contra hne
      exact hint x₀ (lt_of_le_of_ne (norm_flatClosedBallVal_le 1 x₀) hne) rfl
    refine Or.inr ⟨x₀, hx₀_bd, hx₀_max, ?_⟩
    let z₀ := flatClosedBallVal 1 x₀
    have hz₀_sph : z₀ ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact (mem_boundary_flatClosedBall_iff 1 x₀).mp hx₀_bd
    have hlt_ball : ∀ z ∈ Metric.ball (0 : E) 1, F z < F z₀ := fun z hz ↦ by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hle : F z ≤ F z₀ := by
        rw [hF_val x₀]; exact hx₀_max (mem_univ (toPlanarBall z))
      refine lt_of_le_of_ne hle fun heq ↦ hint (toPlanarBall z) ?_ ?_
      · rwa [flatClosedBallVal_toPlanarBall hz_lt.le]
      · rwa [hF_val x₀] at heq
    have hsub_sum : ∀ z ∈ Metric.ball (0 : E) 1,
        (0 : ℝ) * F z ≤
          ∑ i : Fin (1 + 1), ∑ j : Fin (1 + 1),
            (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) i j *
              fderiv ℝ (fderiv ℝ F) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ F z 0 := fun z hz ↦ by
      have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      have hcd' : ContDiffAt ℝ 2 F (flatClosedBallVal 1 (toPlanarBall z)) := by
        rw [flatClosedBallVal_toPlanarBall hz_le]; exact hF_cd hz
      have hsum := laplaceBeltrami_comp_flatClosedBallVal_eq_sum (n := 1) (x := toPlanarBall z) hcd'
      rw [show F ∘ flatClosedBallVal 1 = Φ from funext hF_val,
        flatClosedBallVal_toPlanarBall hz_le] at hsum
      simp only [zero_mul, map_zero, add_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← hsum]
      exact hlap (toPlanarBall z)
    have hquad : ∀ z ∈ Metric.ball (0 : E) 1, ∀ ξ : E,
        (1 : ℝ) * ‖ξ‖ ^ 2 ≤ (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ).toQuadraticForm' ξ :=
      fun _ _ ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct,
          PiLp.norm_sq_eq_of_L2, one_mul]
        refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp [sq]
    have htr_le : ∀ z ∈ Metric.ball (0 : E) 1,
        (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ).trace ≤ (2 : ℝ) :=
      fun _ _ ↦ by simp [Matrix.trace]
    have hF_cwithin : ContinuousWithinAt F (Metric.ball (0 : E) 1) z₀ := by
      have hc : ContinuousOn F (Metric.closedBall (0 : E) 1) := continuousOn_comp_toPlanarBall hΦ
      exact (hc.continuousWithinAt (Metric.sphere_subset_closedBall hz₀_sph)).mono
        Metric.ball_subset_closedBall
    exact TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
      (a := fun _ ↦ 1) (b := fun _ ↦ 0) (c := fun _ ↦ 0)
      (Λ := 2) (β := 0) (γ := 0)
      zero_lt_one hz₀_sph zero_lt_one hquad htr_le
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (fun z hz ↦ hF_cd hz) hF_cwithin hsub_sum hlt_ball
      (Or.inl fun _ _ ↦ rfl) (hasDerivWithinAt_radial_inward hΦ hx₀_bd)

end PlanarBallHopfDichotomy

/-! ### 3. Boundary Maximum Contradiction and Large-Exponent (`2 ≤ q`) Uniqueness -/

section LargeExponentUniqueness

private lemma hessian_eq_neg_of_laplaceBeltrami_eq_zero
    {u : FlatClosedBall 1 → ℝ} (hu_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u)
    (hu_harm : ∀ x, laplaceBeltrami (𝓡∂ (1 + 1)) u x = 0) (x : FlatClosedBall 1)
    {w ν : TangentSpace (𝓡∂ (1 + 1)) x} (hw : w ≠ 0) (hν : ‖ν‖ = 1)
    (horth : inner ℝ w ν = 0) :
    hessian (𝓡∂ (1 + 1)) u x w w = -‖w‖ ^ 2 * hessian (𝓡∂ (1 + 1)) u x ν ν := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
  let e₁ : TangentSpace (𝓡∂ (1 + 1)) x := ‖w‖⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  have horth_e₁ : inner ℝ e₁ ν = 0 := by
    rw [real_inner_smul_left, horth, mul_zero]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡∂ (1 + 1)) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (1 + 1)) x)).reindex
      (finCongr (finrank_euclideanSpace_fin :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 2))
  have htr := two_dim_orthonormal_trace_eq b (hessianBilin (𝓡∂ (1 + 1)) u x)
    (fun v₁ v₂ ↦ hessian_symm x ((hu_cd.of_le (by simp)).contMDiffAt) v₁ v₂)
    he₁_norm hν horth_e₁
  have hb_sum : hessianBilin (𝓡∂ (1 + 1)) u x (b 0) (b 0) +
      hessianBilin (𝓡∂ (1 + 1)) u x (b 1) (b 1) = 0 := by
    have h := laplaceBeltrami_eq_sum_hessian (𝓡∂ (1 + 1)) u x b
    rw [hu_harm x, Fin.sum_univ_two] at h
    simpa only [hessianBilin_apply] using h.symm
  have he₁_sq : hessianBilin (𝓡∂ (1 + 1)) u x e₁ e₁ =
      (‖w‖ ^ 2)⁻¹ * hessian (𝓡∂ (1 + 1)) u x w w := by
    dsimp only [e₁]
    rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, hessianBilin_apply,
      sq, mul_inv, mul_assoc]
  have hνν : hessianBilin (𝓡∂ (1 + 1)) u x ν ν = hessian (𝓡∂ (1 + 1)) u x ν ν := by
    rw [hessianBilin_apply]
  have halg {g a c1 c s1 s2 : ℝ} (hg : g ≠ 0) (htr0 : s1 + c1 = s2)
      (hs2 : s2 = 0) (hs1 : s1 = g⁻¹ * a) (hc : c1 = c) : a = -g * c := by
    rw [hs1, hc, hs2] at htr0; field_simp [hg] at htr0; linarith
  exact halg hw_sq_pos.ne' htr hb_sum he₁_sq hνν

private lemma inner_mgradient_dιg_eq {u : FlatClosedBall 1 → ℝ}
    (hu_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u)
    (y₀ : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))) :
    inner ℝ (mgradient (𝓡∂ (1 + 1)) u y₀.1)
      (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y₀
        (mgradient (𝓡 1) (boundaryRestrict u) y₀)) =
      ‖mgradient (𝓡 1) (boundaryRestrict u) y₀‖ ^ 2 := by
  let gB := mgradient (𝓡 1) (boundaryRestrict u) y₀
  let dιg := mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y₀ gB
  have hdιg_norm : ‖dιg‖ = ‖gB‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← inner_tangentSpace_boundary]
  conv_lhs => rw [mgradient_boundary_eq y₀ ((hu_cd y₀.1).mdifferentiableAt (by simp))]
  rw [inner_add_left, real_inner_smul_left, inner_unitOutwardNormal_boundaryTangent,
    mul_zero, add_zero, real_inner_self_eq_norm_sq, hdιg_norm]

private lemma hessian_dιg_nu_eq {q lam : ℝ} {u : FlatClosedBall 1 → ℝ}
    (hu_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (hu_bd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) u x) (unitOutwardNormal hx) + lam * u x = u x ^ q)
    (y₀ : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))) :
    hessian (𝓡∂ (1 + 1)) u y₀.1
      (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y₀
        (mgradient (𝓡 1) (boundaryRestrict u) y₀))
      (unitOutwardNormal y₀.2) =
      (q * u y₀.1 ^ (q - 1) - lam - 1) * ‖mgradient (𝓡 1) (boundaryRestrict u) y₀‖ ^ 2 := by
  let BM := ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))
  let gB := mgradient (𝓡 1) (boundaryRestrict u) y₀
  let χ : BM → ℝ := fun z ↦ inner ℝ (mgradient (𝓡∂ (1 + 1)) u z.1) (unitOutwardNormal z.2)
  have hχ_eq : χ = (fun t : ℝ ↦ t ^ q - lam * t) ∘ boundaryRestrict (n := 1) u :=
    funext fun z ↦ eq_sub_of_add_eq (hu_bd z.1 z.2)
  have hgrad_χ : mgradient (𝓡 1) χ y₀ =
      (q * u y₀.1 ^ (q - 1) - lam) • gB := by
    rw [hχ_eq]
    exact mgradient_comp_hasDerivAt (hasDerivAt_rpow_sub_const_mul (hu_pos y₀.1).ne')
      (((hu_cd.boundaryRestrict (by simp)) y₀).mdifferentiableAt (by simp))
  have h := hessian_boundaryInclusion_unitOutwardNormal_eq y₀
    ((hu_cd.of_le (by simp)).contMDiffAt) gB
  change hessian (𝓡∂ (1 + 1)) u y₀.1 _ _ = inner ℝ gB (mgradient (𝓡 1) χ y₀) -
    boundarySecondFundamentalForm y₀.2 _ _ at h
  rw [h, hgrad_χ, boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion,
    real_inner_smul_right, real_inner_self_eq_norm_sq, sub_one_mul]

private lemma hessian_mgradient_boundary_ne_zero_eq {q lam : ℝ} {u : FlatClosedBall 1 → ℝ}
    (hu_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (hu_harm : ∀ x, laplaceBeltrami (𝓡∂ (1 + 1)) u x = 0)
    (hu_bd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) u x) (unitOutwardNormal hx) + lam * u x = u x ^ q)
    (y₀ : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)))
    (hgB_ne : mgradient (𝓡 1) (boundaryRestrict u) y₀ ≠ 0) :
    let gB := mgradient (𝓡 1) (boundaryRestrict u) y₀
    let dιg := mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y₀ gB
    let ν := unitOutwardNormal y₀.2
    let χ₀ := inner ℝ (mgradient (𝓡∂ (1 + 1)) u y₀.1) ν
    hessian (𝓡∂ (1 + 1)) u y₀.1 (mgradient (𝓡∂ (1 + 1)) u y₀.1) dιg =
        ‖gB‖ ^ 2 * (-hessian (𝓡∂ (1 + 1)) u y₀.1 ν ν +
          χ₀ * (q * u y₀.1 ^ (q - 1) - lam - 1)) ∧
      hessian (𝓡∂ (1 + 1)) u y₀.1 (mgradient (𝓡∂ (1 + 1)) u y₀.1) ν =
        ‖gB‖ ^ 2 * (q * u y₀.1 ^ (q - 1) - lam - 1) +
          χ₀ * hessian (𝓡∂ (1 + 1)) u y₀.1 ν ν := by
  let gB := mgradient (𝓡 1) (boundaryRestrict u) y₀
  let dιg := mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y₀ gB
  let ν : TangentSpace (𝓡∂ (1 + 1)) y₀.1 := unitOutwardNormal y₀.2
  let χ₀ := inner ℝ (mgradient (𝓡∂ (1 + 1)) u y₀.1) ν
  have hdιg_norm : ‖dιg‖ = ‖gB‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← inner_tangentSpace_boundary]
  have hdιg_ne : dιg ≠ 0 := norm_ne_zero_iff.mp (hdιg_norm.trans_ne (norm_ne_zero_iff.mpr hgB_ne))
  have horth_dιg : inner ℝ dιg ν = 0 := by
    rw [real_inner_comm ν dιg, inner_unitOutwardNormal_boundaryTangent]
  have hhess_dιg : hessian (𝓡∂ (1 + 1)) u y₀.1 dιg dιg =
      -‖gB‖ ^ 2 * hessian (𝓡∂ (1 + 1)) u y₀.1 ν ν := by
    have h := hessian_eq_neg_of_laplaceBeltrami_eq_zero hu_cd hu_harm y₀.1 hdιg_ne
      (norm_unitOutwardNormal y₀.2) horth_dιg
    rwa [hdιg_norm] at h
  have hhess_tan_norm := hessian_dιg_nu_eq hu_cd hu_pos hu_bd y₀
  refine ⟨?_, ?_⟩
  · change hessianBilin (𝓡∂ (1 + 1)) u y₀.1 (mgradient (𝓡∂ (1 + 1)) u y₀.1) dιg = _
    conv_lhs => rw [mgradient_boundary_eq y₀ ((hu_cd y₀.1).mdifferentiableAt (by simp))]
    change hessianBilin (𝓡∂ (1 + 1)) u y₀.1 (dιg + χ₀ • ν) dιg = _
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hessianBilin_apply, hessianBilin_apply,
      hessian_symm y₀.1 ((hu_cd.of_le (by simp)).contMDiffAt) ν dιg, hhess_dιg, hhess_tan_norm]
    have halg (g h c a : ℝ) : -g * h + c * (a * g) = g * (-h + c * a) := by ring
    exact halg _ _ _ _
  · change hessianBilin (𝓡∂ (1 + 1)) u y₀.1 (mgradient (𝓡∂ (1 + 1)) u y₀.1) ν = _
    conv_lhs => rw [mgradient_boundary_eq y₀ ((hu_cd y₀.1).mdifferentiableAt (by simp))]
    change hessianBilin (𝓡∂ (1 + 1)) u y₀.1 (dιg + χ₀ • ν) ν = _
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hessianBilin_apply, hessianBilin_apply, hhess_tan_norm, mul_comm _ (‖gB‖ ^ 2)]

private lemma boundary_max_contradiction_tangential_ne_zero {q lam : ℝ} (hq : 1 < q)
    (hlam_le : lam ≤ 1 / (q - 1)) {u : FlatClosedBall 1 → ℝ}
    (hu_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (hu_harm : ∀ x, laplaceBeltrami (𝓡∂ (1 + 1)) u x = 0)
    (hu_bd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) u x) (unitOutwardNormal hx) + lam * u x = u x ^ q)
    (y₀ : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)))
    (hmax : IsMaxOn (planarHarmonicPFunction q u) univ y₀.1)
    (hpos_norm : 0 < inner ℝ (mgradient (𝓡∂ (1 + 1)) (planarHarmonicPFunction q u) y₀.1)
      (unitOutwardNormal y₀.2))
    (hgB_ne : mgradient (𝓡 1) (boundaryRestrict u) y₀ ≠ 0) : False := by
  let Φ := planarHarmonicPFunction q u
  have hΦ_cd := contMDiff_planarHarmonicPFunction q hu_cd hu_pos
  have hmax_bd : IsLocalMax (boundaryRestrict Φ) y₀ :=
    Filter.Eventually.of_forall fun y ↦ hmax (mem_univ y.1)
  have hcrit : mvfderiv (𝓡 1) (boundaryRestrict Φ) y₀ = 0 :=
    TauCeti.mem_criticalPoints.mp hmax_bd.mem_criticalPoints
  let gB := mgradient (𝓡 1) (boundaryRestrict u) y₀
  let dιg := mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y₀ gB
  have hdΦ_gB : inner ℝ (mgradient (𝓡∂ (1 + 1)) Φ y₀.1) dιg = 0 := by
    rw [inner_mgradient]
    have hcomp := mvfderiv_comp_apply y₀ ((hΦ_cd y₀.1).mdifferentiableAt (by simp))
      ((contMDiff_boundaryInclusion (n := 1) (M := FlatClosedBall 1) (r := 1)
        one_ne_zero y₀).mdifferentiableAt one_ne_zero) gB
    change (mvfderiv (𝓡∂ (1 + 1)) Φ y₀.1) dιg = 0
    rw [← hcomp]
    change mvfderiv (𝓡 1) (boundaryRestrict Φ) y₀ gB = 0
    rw [hcrit, zero_apply]
  have hgB_sq_pos : 0 < ‖gB‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgB_ne)
  rcases hessian_mgradient_boundary_ne_zero_eq hu_cd hu_pos hu_harm hu_bd y₀ hgB_ne with
    ⟨hhess_gu_dιg, hhess_gu_ν⟩
  have hgu_dιg := inner_mgradient_dιg_eq hu_cd y₀
  have hrp1 : u y₀.1 ^ (-q - 1) = u y₀.1 ^ (-q) * (u y₀.1)⁻¹ := by
    rw [← Real.rpow_neg_one (u y₀.1), ← Real.rpow_add (hu_pos y₀.1)]; congr 1
  have hu_rp_pos : 0 < u y₀.1 ^ (-q) := Real.rpow_pos_of_pos (hu_pos y₀.1) _
  have hdΦg_eq := inner_mgradient_planarHarmonicPFunction q hu_cd hu_pos y₀.1 dιg
  have hdΦν_eq := inner_mgradient_planarHarmonicPFunction q hu_cd hu_pos y₀.1
    (unitOutwardNormal y₀.2)
  have hnsq := norm_sq_mgradient_boundary_eq y₀ ((hu_cd y₀.1).mdifferentiableAt (by simp))
  have hpow_u : u y₀.1 * u y₀.1 ^ (q - 1) = u y₀.1 ^ q := by
    rw [mul_comm, ← Real.rpow_add_one (hu_pos y₀.1).ne' (q - 1)]; congr 1; ring
  have hχ_u := u_sub_lam_alg (hu_bd y₀.1 y₀.2) hpow_u
  exact tangential_ne_zero_alg hq hlam_le hu_rp_pos hgB_sq_pos hpos_norm
    hrp1 hgu_dιg hnsq hχ_u hhess_gu_dιg hhess_gu_ν hdΦg_eq hdΦ_gB hdΦν_eq
    (inv_mul_cancel₀ (hu_pos y₀.1).ne')

private lemma inner_mgradient_planarHarmonicPFunction_nu_at_crit
    {q lam : ℝ} {u : FlatClosedBall 1 → ℝ}
    (hu_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (hu_harm : ∀ x, laplaceBeltrami (𝓡∂ (1 + 1)) u x = 0)
    (hu_bd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) u x) (unitOutwardNormal hx) + lam * u x = u x ^ q)
    (y₀ : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)))
    (hgB_zero : mgradient (𝓡 1) (boundaryRestrict u) y₀ = 0) :
    let uθθ := laplaceBeltrami (𝓡 1) (boundaryRestrict (n := 1) u) y₀
    let uν := inner ℝ (mgradient (𝓡∂ (1 + 1)) u y₀.1) (unitOutwardNormal y₀.2)
    inner ℝ (mgradient (𝓡∂ (1 + 1)) (planarHarmonicPFunction q u) y₀.1)
        (unitOutwardNormal y₀.2) =
      -u y₀.1 ^ (-q) * (uν * uθθ + (1 + (q / 2) * (u y₀.1 ^ (q - 1) - lam)) * uν ^ 2) := by
  let uθθ := laplaceBeltrami (𝓡 1) (boundaryRestrict (n := 1) u) y₀
  let uν := inner ℝ (mgradient (𝓡∂ (1 + 1)) u y₀.1) (unitOutwardNormal y₀.2)
  have hgu_ν : mgradient (𝓡∂ (1 + 1)) u y₀.1 = uν • unitOutwardNormal y₀.2 :=
    (mgradient_boundary_eq y₀ ((hu_cd y₀.1).mdifferentiableAt (by simp))).trans
      ((congrArg (· + (uν • unitOutwardNormal y₀.2))
        ((congrArg (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y₀) hgB_zero).trans
          (ContinuousLinearMap.map_zero _))).trans (zero_add _))
  have hlb := laplaceBeltrami_boundary_eq y₀ ((hu_cd.of_le (by simp)).contMDiffAt)
  have hvνν : hessian (𝓡∂ (1 + 1)) u y₀.1 (unitOutwardNormal y₀.2) (unitOutwardNormal y₀.2) =
      -uθθ - uν :=
    eq_neg_sub_of_eq_add_add (hu_harm y₀.1) (boundaryMeanCurvature_flatClosedBall y₀.2) hlb
  have hhess_gu : hessian (𝓡∂ (1 + 1)) u y₀.1 (mgradient (𝓡∂ (1 + 1)) u y₀.1)
      (unitOutwardNormal y₀.2) = uν * (-uθθ - uν) := by
    change hessianBilin (𝓡∂ (1 + 1)) u y₀.1 (mgradient (𝓡∂ (1 + 1)) u y₀.1)
      (unitOutwardNormal y₀.2) = _
    rw [hgu_ν, map_smul, LinearMap.smul_apply, smul_eq_mul, hessianBilin_apply, hvνν]
  have hnsq : ‖mgradient (𝓡∂ (1 + 1)) u y₀.1‖ ^ 2 = uν ^ 2 := by
    rw [hgu_ν, norm_smul, Real.norm_eq_abs, norm_unitOutwardNormal y₀.2, mul_one, sq_abs]
  have hrp1 : u y₀.1 ^ (-q - 1) = u y₀.1 ^ (-q) * (u y₀.1)⁻¹ := by
    rw [← Real.rpow_neg_one (u y₀.1), ← Real.rpow_add (hu_pos y₀.1)]; congr 1
  have hpow_u : u y₀.1 * u y₀.1 ^ (q - 1) = u y₀.1 ^ q := by
    rw [mul_comm, ← Real.rpow_add_one (hu_pos y₀.1).ne' (q - 1)]; congr 1; ring
  have huν_eq : uν = u y₀.1 * (u y₀.1 ^ (q - 1) - lam) :=
    u_sub_lam_alg (hu_bd y₀.1 y₀.2) hpow_u
  exact dPhi_nu_eq_zero_alg
    (inner_mgradient_planarHarmonicPFunction q hu_cd hu_pos y₀.1 (unitOutwardNormal y₀.2))
    hhess_gu hnsq hrp1 huν_eq (inv_mul_cancel₀ (hu_pos y₀.1).ne')

private lemma boundary_max_contradiction_tangential_eq_zero {q lam : ℝ} (hq2 : 2 ≤ q)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (q - 1)) {u : FlatClosedBall 1 → ℝ}
    (hu_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (hu_harm : ∀ x, laplaceBeltrami (𝓡∂ (1 + 1)) u x = 0)
    (hu_bd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) u x) (unitOutwardNormal hx) + lam * u x = u x ^ q)
    (y₀ : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)))
    (hmax : IsMaxOn (planarHarmonicPFunction q u) univ y₀.1)
    (hpos_norm : 0 < inner ℝ (mgradient (𝓡∂ (1 + 1)) (planarHarmonicPFunction q u) y₀.1)
      (unitOutwardNormal y₀.2))
    (hgB_zero : mgradient (𝓡 1) (boundaryRestrict u) y₀ = 0) : False := by
  let BM := ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))
  let Φ := planarHarmonicPFunction q u
  let fB := boundaryRestrict (n := 1) u
  have hfB_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fB := hu_cd.boundaryRestrict (by simp)
  have hfB_pos : ∀ y : BM, 0 < fB y := fun y ↦ hu_pos y.1
  have hΦ_cd := contMDiff_planarHarmonicPFunction q hu_cd hu_pos
  have hmin_neg : IsLocalMin (-boundaryRestrict (n := 1) Φ) y₀ :=
    IsLocalMax.neg (Filter.Eventually.of_forall fun y ↦ hmax (mem_univ y.1))
  have hlap_neg_nn : 0 ≤ laplaceBeltrami (𝓡 1) (-boundaryRestrict (n := 1) Φ) y₀ :=
    TauCeti.laplaceBeltrami_nonneg_of_isLocalMin (n := 0)
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1)
      (((hΦ_cd.boundaryRestrict (by simp)).neg.of_le (by simp)).contMDiffAt) hmin_neg
  have hlap_φ_le : laplaceBeltrami (𝓡 1) (boundaryRestrict (n := 1) Φ) y₀ ≤ 0 := by
    have hsm := laplaceBeltrami_smul (𝓡 1) (-1 : ℝ)
      ((hΦ_cd.boundaryRestrict (by simp)).of_le (by simp)) y₀
    rw [neg_one_smul] at hsm
    exact nonpos_of_nonneg_of_eq_neg_one_mul hlap_neg_nn hsm
  let A₁ : BM → ℝ := fun y ↦ (1 / 2 : ℝ) * fB y ^ (-q)
  let A₂ : BM → ℝ := fun y ↦ ‖mgradient (𝓡 1) fB y‖ ^ 2
  let R : BM → ℝ := fun y ↦
    (1 / 2 : ℝ) * fB y ^ q + ((-lam) • fB) y + (lam ^ 2 / 2) * fB y ^ (2 - q)
  have hA₁_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ A₁ :=
    contMDiff_const.mul (hfB_cd.rpow_const_of_ne (fun y ↦ (hfB_pos y).ne') (-q))
  have hA₂_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ A₂ :=
    contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hfB_cd)
  have hR1_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun y ↦ (1 / 2 : ℝ) * fB y ^ q) :=
    contMDiff_const.mul (hfB_cd.rpow_const_of_ne (fun y ↦ (hfB_pos y).ne') q)
  have hR2_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ((-lam) • fB) :=
    (contDiff_const_smul (-lam)).contMDiff.comp hfB_cd
  have hR3_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun y ↦ (lam ^ 2 / 2) * fB y ^ (2 - q)) :=
    contMDiff_const.mul (hfB_cd.rpow_const_of_ne (fun y ↦ (hfB_pos y).ne') (2 - q))
  have hR_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ R := (hR1_cd.add hR2_cd).add hR3_cd
  have hφ_decomp : boundaryRestrict (n := 1) Φ = A₁ * A₂ + R := funext fun y ↦ by
    have hnsq := norm_sq_mgradient_boundary_eq y ((hu_cd y.1).mdifferentiableAt (by simp))
    have hrp_q : u y.1 ^ (-q) * (u y.1 ^ q) ^ 2 = u y.1 ^ q := by
      rw [sq, ← Real.rpow_add (hu_pos y.1), ← Real.rpow_add (hu_pos y.1)]; congr 1; ring
    have hrp_1 : u y.1 ^ (-q) * (u y.1 ^ q * u y.1) = u y.1 := by
      rw [← mul_assoc, ← Real.rpow_add (hu_pos y.1), neg_add_cancel, Real.rpow_zero, one_mul]
    have hrp_2 : u y.1 ^ (-q) * u y.1 ^ 2 = u y.1 ^ (2 - q) := by
      rw [← Real.rpow_natCast (u y.1) 2, ← Real.rpow_add (hu_pos y.1)]; congr 1; push_cast; ring
    change planarHarmonicPFunction q u y.1 =
      ((1 / 2 : ℝ) * u y.1 ^ (-q)) * ‖mgradient (𝓡 1) (boundaryRestrict (n := 1) u) y‖ ^ 2 +
        ((1 / 2 : ℝ) * u y.1 ^ q + (-lam * u y.1) + (lam ^ 2 / 2) * u y.1 ^ (2 - q))
    rw [planarHarmonicPFunction_apply, hnsq]
    exact phi_boundary_decomp_alg (hu_bd y.1 y.2) hrp_q hrp_1 hrp_2
  let uθθ := laplaceBeltrami (𝓡 1) fB y₀
  have hup_pos : 0 < u y₀.1 ^ (-q) := Real.rpow_pos_of_pos (hu_pos y₀.1) _
  have hΔ_A₁A₂ : u y₀.1 ^ (-q) * uθθ ^ 2 ≤ laplaceBeltrami (𝓡 1) (A₁ * A₂) y₀ := by
    have hA₂0 : A₂ y₀ = 0 := by dsimp only [A₂, fB]; rw [hgB_zero, norm_zero, zero_pow two_ne_zero]
    have hmA₁0 : mgradient (𝓡 1) A₁ y₀ = 0 := by
      change mgradient (𝓡 1) ((1 / 2 : ℝ) • fun y ↦ fB y ^ (-q)) y₀ = 0
      rw [mgradient_smul, Pi.smul_apply,
        mgradient_rpow_const ((hfB_cd y₀).mdifferentiableAt (by simp)) (hfB_pos y₀).ne' (-q),
        hgB_zero, smul_zero, smul_zero]
    rw [laplaceBeltrami_mul_smooth hA₁_cd hA₂_cd y₀, hA₂0, zero_mul, add_zero,
      hmA₁0, inner_zero_left, mul_zero, add_zero]
    have hboch := laplaceBeltrami_norm_sq_mgradient_traceless (𝓡 1) hfB_cd y₀
    have hdim1 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) = 1 := by simp
    have hin0 :
        inner ℝ (mgradient (𝓡 1) (laplaceBeltrami (𝓡 1) fB) y₀) (mgradient (𝓡 1) fB y₀) = 0 := by
      dsimp only [fB]; rw [hgB_zero, inner_zero_right]
    have hric0 :
        (leviCivitaConnection (𝓡 1) BM).ricciTensor y₀
          (mgradient (𝓡 1) fB y₀) (mgradient (𝓡 1) fB y₀) = 0 := by
      dsimp only [fB]; rw [hgB_zero, map_zero]
    exact bochner_circle_bound_alg hup_pos (tracelessHessianSqNorm_nonneg (𝓡 1) fB y₀)
      hboch hdim1 hin0 hric0
  let X := u y₀.1 ^ (q - 1)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos (hu_pos y₀.1) _
  let uν := inner ℝ (mgradient (𝓡∂ (1 + 1)) u y₀.1) (unitOutwardNormal y₀.2)
  have hpow_u : u y₀.1 * X = u y₀.1 ^ q := by
    dsimp only [X]
    rw [mul_comm, ← Real.rpow_add_one (hu_pos y₀.1).ne' (q - 1)]; congr 1; ring
  have huν_eq : uν = u y₀.1 * (X - lam) :=
    u_sub_lam_alg (hu_bd y₀.1 y₀.2) hpow_u
  have hΔ_R : laplaceBeltrami (𝓡 1) R y₀ =
      u y₀.1 ^ (-q) * uν * ((q / 2) * X + (q / 2 - 1) * lam) * uθθ := by
    have hgsq0 : ‖mgradient (𝓡 1) fB y₀‖ ^ 2 = 0 := by
      dsimp only [fB]; rw [hgB_zero, norm_zero, zero_pow two_ne_zero]
    have h1 : laplaceBeltrami (𝓡 1) (fun y ↦ (1 / 2 : ℝ) * fB y ^ q) y₀ =
        (1 / 2 : ℝ) * q * X * uθθ :=
      lap_smul_rpow_crit_alg
        (laplaceBeltrami_smul (𝓡 1) (1 / 2 : ℝ)
          ((hfB_cd.rpow_const_of_ne (fun y ↦ (hfB_pos y).ne') q).of_le (by simp)) y₀)
        (laplaceBeltrami_rpow_const (I := 𝓡 1) hfB_cd hfB_pos q y₀)
        hgsq0 rfl
    have h1' : laplaceBeltrami (𝓡 1) (fun y ↦ (1 / 2 : ℝ) * fB y ^ q) y₀ =
        (q / 2) * X * uθθ := by
      have halg (q X uθθ : ℝ) : (1 / 2 : ℝ) * q * X * uθθ = (q / 2) * X * uθθ := by ring
      exact h1.trans (halg _ _ _)
    have h2 : laplaceBeltrami (𝓡 1) ((-lam) • fB) y₀ = -lam * uθθ :=
      laplaceBeltrami_smul (𝓡 1) (-lam) (hfB_cd.of_le (by simp)) y₀
    have h3 : laplaceBeltrami (𝓡 1) (fun y ↦ (lam ^ 2 / 2) * fB y ^ (2 - q)) y₀ =
        (lam ^ 2 / 2) * (2 - q) * u y₀.1 ^ (1 - q) * uθθ :=
      lap_smul_rpow_crit_alg
        (laplaceBeltrami_smul (𝓡 1) (lam ^ 2 / 2 : ℝ)
          ((hfB_cd.rpow_const_of_ne (fun y ↦ (hfB_pos y).ne') (2 - q)).of_le (by simp)) y₀)
        (laplaceBeltrami_rpow_const (I := 𝓡 1) hfB_cd hfB_pos (2 - q) y₀)
        hgsq0 (by dsimp only [fB]; congr 1; ring)
    have hXinv : X * u y₀.1 ^ (1 - q) = 1 := by
      dsimp only [X]
      rw [← Real.rpow_add (hu_pos y₀.1), show (q - 1) + (1 - q) = 0 by ring, Real.rpow_zero]
    have hurp : u y₀.1 ^ (-q) * u y₀.1 = u y₀.1 ^ (1 - q) := by
      rw [← Real.rpow_add_one (hu_pos y₀.1).ne' (-q)]; congr 1; ring
    change laplaceBeltrami (𝓡 1)
      (((fun y ↦ (1 / 2 : ℝ) * fB y ^ q) + (-lam) • fB) +
        fun y ↦ (lam ^ 2 / 2) * fB y ^ (2 - q)) y₀ = _
    rw [laplaceBeltrami_add (𝓡 1) ((hR1_cd.add hR2_cd).of_le (by simp)) (hR3_cd.of_le (by simp)) y₀,
      laplaceBeltrami_add (𝓡 1) (hR1_cd.of_le (by simp)) (hR2_cd.of_le (by simp)) y₀]
    exact lap_R_alg hX_pos.ne' h1' h2 h3 hXinv huν_eq hurp
  have hdΦ_ν := inner_mgradient_planarHarmonicPFunction_nu_at_crit hu_cd hu_pos hu_harm hu_bd
    y₀ hgB_zero
  have hdecomp_lap : laplaceBeltrami (𝓡 1) (boundaryRestrict (n := 1) Φ) y₀ =
      laplaceBeltrami (𝓡 1) (A₁ * A₂) y₀ + laplaceBeltrami (𝓡 1) R y₀ := by
    rw [hφ_decomp]
    exact laplaceBeltrami_add (𝓡 1) ((hA₁_cd.mul hA₂_cd).of_le (by simp)) (hR_cd.of_le (by simp)) y₀
  exact tangential_eq_zero_alg hq2 hlam_pos hlam_le hup_pos hX_pos hlap_φ_le hdecomp_lap
    hΔ_A₁A₂ hΔ_R hpos_norm hdΦ_ν

/-- **Large-exponent planar nonlinear Neumann uniqueness (`2 ≤ q`)**:
for `2 ≤ q` and `0 < lam ≤ 1 / (q - 1)`, every smooth positive harmonic function `u` on
`FlatClosedBall 1` satisfying `⟪∇u, ν⟫ + lam * u = u ^ q` on `∂(FlatClosedBall 1)` is constant. -/
theorem eq_const_of_isPositiveHarmonicNonlinearNeumann_flatClosedBall_one_of_two_le
    {q lam : ℝ} (hq2 : 2 ≤ q) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (q - 1))
    {u : FlatClosedBall 1 → ℝ}
    (hu : IsPositiveHarmonicNonlinearNeumann 1 (FlatClosedBall 1) q lam u) :
    ∃ c : ℝ, ∀ x : FlatClosedBall 1, u x = c := by
  rw [isPositiveHarmonicNonlinearNeumann_iff] at hu
  rcases hu with ⟨hu_cd, hu_pos, hu_harm, hu_bd⟩
  have hq1 : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  let Φ := planarHarmonicPFunction q u
  have hΦ_cd := contMDiff_planarHarmonicPFunction q hu_cd hu_pos
  have hΦ_sub : ∀ x, 0 ≤ laplaceBeltrami (𝓡∂ (1 + 1)) Φ x :=
    laplaceBeltrami_planarHarmonicPFunction_nonneg hq_pos.le hu_cd hu_pos hu_harm
  rcases eq_const_or_exists_boundary_max_pos_normal hΦ_cd hΦ_sub with
    ⟨cΦ, hcΦ⟩ | ⟨x₀, hx₀, hmax, hpos_norm⟩
  · have hlap0 (x : FlatClosedBall 1) : laplaceBeltrami (𝓡∂ (1 + 1)) Φ x = 0 := by
      rw [show Φ = fun _ ↦ cΦ from funext hcΦ,
        laplaceBeltrami_eq_sum_hessian (𝓡∂ (1 + 1)) _ x (stdOrthonormalBasis ℝ _)]
      simp
    have hgrad0 (x : FlatClosedBall 1) : mgradient (𝓡∂ (1 + 1)) u x = 0 := by
      have hle := mul_rpow_norm_pow_four_le_laplaceBeltrami_planarHarmonicPFunction q
        hu_cd hu_pos hu_harm x
      rw [hlap0 x] at hle
      have hpref : 0 < (q / 2) * u x ^ (-q - 2) :=
        mul_pos (by linarith) (Real.rpow_pos_of_pos (hu_pos x) _)
      have hpow0 : ‖mgradient (𝓡∂ (1 + 1)) u x‖ ^ 4 = 0 :=
        le_antisymm (by nlinarith) (pow_nonneg (norm_nonneg _) 4)
      exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hpow0)
    exact eq_const_of_mgradient_eq_zero (hu_cd.mdifferentiable (by simp)) hgrad0
  · exfalso
    let y₀ : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) := ⟨x₀, hx₀⟩
    by_cases hgB : mgradient (𝓡 1) (boundaryRestrict u) y₀ = 0
    · exact boundary_max_contradiction_tangential_eq_zero hq2 hlam_pos hlam_le
        hu_cd hu_pos hu_harm hu_bd y₀ hmax hpos_norm hgB
    · exact boundary_max_contradiction_tangential_ne_zero hq1 hlam_le
        hu_cd hu_pos hu_harm hu_bd y₀ hmax hpos_norm hgB

end LargeExponentUniqueness

end TauCeti.Manifold

end
