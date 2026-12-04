/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.InteriorRegularityBootstrap
public import PaperLib.Analysis.NonlinearPotentialPDE.KrylovDirectionDecomp
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Scale-Invariant Interior Evans–Krylov $C^{2,\gamma}$ Estimate

Self-contained pure-proof under standard Lean axioms of the scale-invariant interior Evans–Krylov
theorem for smooth
concave uniformly elliptic fully nonlinear equations $G(D^2 v) = g$ on Euclidean balls
$B_R(x_0) \subseteq \mathbb{R}^{n+1}$:

1. **Concavity subsolution inequality** (`sum_mul_fderiv_fderiv_dirSecondDeriv_ge`): using the
   local minimum test `TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin` and fourth-order Schwarz
   symmetry, shows every pure second directional derivative $w_\gamma = D^2 v(\gamma, \gamma)$ is a
   subsolution of the linearized elliptic operator with right-hand side $D^2 g(\gamma, \gamma)$.
2. **Pigeonhole oscillation decay and interior Evans–Krylov**
   (`exists_interior_evansKrylov_holder`): combines the mean-value linearization of $G$, the
   finite direction decomposition (`exists_krylov_direction_decomp`), pigeonhole measure
   concentration, and the density-to-infimum lemma (`exists_density_inf_bound_ball`) to obtain
   scale-invariant $C^{2,\gamma}$ estimates on $\overline{B_{R/2}(x_0)}$.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 3. Concavity Subsolution Inequality for Pure Second Directional Derivatives -/

private theorem fderiv_partial_eq_fderiv_fderiv {f : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x : E} (hx : x ∈ Ω) (a b : E) :
    _root_.fderiv ℝ (fun y => _root_.fderiv ℝ f y a) x b =
      _root_.fderiv ℝ (_root_.fderiv ℝ f) x b a := by
  have hf_at : ContDiffAt ℝ 2 f x := hf.contDiffAt (hΩ.mem_nhds hx)
  have hD : DifferentiableAt ℝ (_root_.fderiv ℝ f) x :=
    (hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun y => _root_.fderiv ℝ f y a)
      ((ContinuousLinearMap.apply ℝ ℝ a).comp (_root_.fderiv ℝ (_root_.fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x hD.hasFDerivAt
  rw [hc.fderiv]
  rfl

private theorem partial_comm_of_contDiffOn_two {f : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x : E} (hx : x ∈ Ω) (a b : E) :
    _root_.fderiv ℝ (fun y => _root_.fderiv ℝ f y a) x b =
      _root_.fderiv ℝ (fun y => _root_.fderiv ℝ f y b) x a := by
  rw [fderiv_partial_eq_fderiv_fderiv hΩ hf hx a b, fderiv_partial_eq_fderiv_fderiv hΩ hf hx b a]
  exact (hf.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) b a

private theorem contDiffOn_partial_succ {m : ℕ} {f : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (m + 1) f Ω) (a : E) :
    ContDiffOn ℝ m (fun y => _root_.fderiv ℝ f y a) Ω :=
  (hf.fderiv_of_isOpen hΩ (m := m) (by norm_cast)).clm_apply contDiffOn_const

private theorem fderiv_fderiv_dirSecond_comm {v : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 4 v Ω) {x : E} (hx : x ∈ Ω) (a b c d : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y a b)) x c d =
      _root_.fderiv ℝ (_root_.fderiv ℝ
        (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y c d)) x a b := by
  have hv3 : ContDiffOn ℝ 3 v Ω := hv.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 v Ω := hv.of_le (by norm_num)
  have hD_c3 : ∀ w : E, ContDiffOn ℝ 3 (fun y => _root_.fderiv ℝ v y w) Ω := fun w =>
    contDiffOn_partial_succ (m := 3) hΩ hv w
  have hD_c2 : ∀ w : E, ContDiffOn ℝ 2 (fun y => _root_.fderiv ℝ v y w) Ω := fun w =>
    (hD_c3 w).of_le (by norm_num)
  have hDD_c2 : ∀ w₁ w₂ : E,
      ContDiffOn ℝ 2 (fun y => _root_.fderiv ℝ (fun z => _root_.fderiv ℝ v z w₁) y w₂) Ω :=
    fun w₁ w₂ => contDiffOn_partial_succ (m := 2) hΩ (hD_c3 w₁) w₂
  have hrewrite : ∀ p q r s : E,
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y p q)) x r s =
      _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
        (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w q) z p) y s) x r :=
    fun p q r s => by
    have hev1 : (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y p q) =ᶠ[𝓝 x]
        fun y => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w q) y p :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy =>
        (fderiv_partial_eq_fderiv_fderiv hΩ hv2 hy q p).symm
    have hev2 : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y p q) =ᶠ[𝓝 x]
        _root_.fderiv ℝ (fun y => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w q) y p) :=
      hev1.fderiv
    rw [hev2.fderiv_eq]
    exact (fderiv_partial_eq_fderiv_fderiv hΩ (hDD_c2 q p) hx s r).symm
  rw [hrewrite a b c d, hrewrite c d a b]
  have hswap_inner : ∀ p q : E,
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w p) z q) =ᶠ[𝓝 x]
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w q) z p) := fun p q =>
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun z hz =>
      partial_comm_of_contDiffOn_two hΩ hv2 hz p q
  have hswap_mid : ∀ w₀ p q : E,
      (fun y => _root_.fderiv ℝ
        (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w w₀) z p) y q) =ᶠ[𝓝 x]
      (fun y => _root_.fderiv ℝ
        (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w w₀) z q) y p) :=
    fun w₀ p q => Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy =>
      partial_comm_of_contDiffOn_two hΩ (hD_c2 w₀) hy p q
  have hstep1 : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w b) z a) y d) x c =
      _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w b) z d) y a) x c := by
    rw [(hswap_mid b a d).fderiv_eq]
  have hstep2 : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w b) z d) y a) x c =
      _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w b) z d) y c) x a :=
    partial_comm_of_contDiffOn_two hΩ (hDD_c2 b d) hx a c
  have hstep3 : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w b) z d) y c) x a =
      _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w d) z b) y c) x a := by
    have hev : (fun y => _root_.fderiv ℝ
        (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w b) z d) y c) =ᶠ[𝓝 x]
        (fun y => _root_.fderiv ℝ
        (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w d) z b) y c) :=
      (hswap_inner b d).fderiv.mono fun y hy => congrArg (fun L : E →L[ℝ] ℝ => L c) hy
    rw [hev.fderiv_eq]
  have hstep4 : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w d) z b) y c) x a =
      _root_.fderiv ℝ (fun y => _root_.fderiv ℝ
      (fun z => _root_.fderiv ℝ (fun w => _root_.fderiv ℝ v w d) z c) y b) x a := by
    rw [(hswap_mid d b c).fderiv_eq]
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Concavity tangent upper bound: if `G` is concave on a set `U` and differentiable at `B₀ ∈ U`,
then `G B - G B₀ ≤ DG(B₀)(B - B₀)` for every `B ∈ U`. -/
theorem sub_le_fderiv_of_concaveOn {U : Set Bilin} {G : Bilin → ℝ}
    (hconc : ConcaveOn ℝ U G) {B₀ B : Bilin} (hB₀ : B₀ ∈ U) (hB : B ∈ U)
    (hdiff : DifferentiableAt ℝ G B₀) :
    G B - G B₀ ≤ _root_.fderiv ℝ G B₀ (B - B₀) := by
  let φ : ℝ → ℝ := fun t => G (B₀ + t • (B - B₀))
  have hline : HasDerivAt (fun t : ℝ => B₀ + t • (B - B₀)) (B - B₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (B - B₀)).const_add B₀
  have hφ : HasDerivAt φ (_root_.fderiv ℝ G B₀ (B - B₀)) 0 := by
    have h := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline (by simp)
    exact h
  have hslope : Tendsto (fun t : ℝ => (φ t - φ 0) / t) (𝓝[>] 0)
      (𝓝 (_root_.fderiv ℝ G B₀ (B - B₀))) := by
    have h := hφ.tendsto_slope_zero_right
    simpa only [zero_add, smul_eq_mul, div_eq_inv_mul] using h
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), G B - G B₀ ≤ (φ t - φ 0) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have hcomb : (1 - t) • B₀ + t • B = B₀ + t • (B - B₀) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconc.2 hB₀ hB (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    rw [hcomb] at hcv
    have hφ0 : φ 0 = G B₀ := by simp [φ]
    rw [hφ0, le_div_iff₀ ht0]
    simp only [smul_eq_mul, φ] at hcv ⊢
    linarith
  exact ge_of_tendsto hslope hbound

/-- **Concavity subsolution inequality for pure second directional derivatives**:
if `G` is concave and differentiable on `U`, `v ∈ C⁴(Ω)` satisfies `G(D²v) = g` with `D²v(Ω) ⊆ U`
and `g ∈ C²(Ω)`, then for every direction `γ : E`, the pure second directional derivative
`w_γ(x) = D²v(x)(γ, γ)` satisfies `D²g(x)(γ, γ) ≤ ∑ᵢⱼ aᵢⱼ(x) ∂ᵢ∂ⱼ w_γ(x)` on `Ω`. -/
theorem sum_mul_fderiv_fderiv_dirSecondDeriv_ge {Ω : Set E} {U : Set Bilin}
    {G : Bilin → ℝ} {v g : E → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hG_diff : DifferentiableOn ℝ G U) (hG_conc : ConcaveOn ℝ U G)
    (hv : ContDiffOn ℝ 4 v Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hv_img : ∀ x ∈ Ω, _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ U)
    (hpde : ∀ x ∈ Ω, G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x)
    (γ : E) {x : E} (hx : x ∈ Ω) :
    _root_.fderiv ℝ (_root_.fderiv ℝ g) x γ γ ≤
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) i j *
          _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y γ γ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  set B₀ : Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ v) x
  have hB₀ : B₀ ∈ U := hv_img x hx
  have hG_at : DifferentiableAt ℝ G B₀ := (hG_diff B₀ hB₀).differentiableAt (hU.mem_nhds hB₀)
  let q : E → ℝ := fun y => _root_.fderiv ℝ G B₀ (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) - g y
  have hmin : IsLocalMin q x := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    change q x ≤ q y
    have hconc_ineq := sub_le_fderiv_of_concaveOn hG_conc hB₀ (hv_img y hy) hG_at
    rw [hpde y hy, hpde x hx, map_sub] at hconc_ineq
    simp only [q, B₀]
    linarith
  have hD2v_c2 : ContDiffOn ℝ 2 (_root_.fderiv ℝ (_root_.fderiv ℝ v)) Ω :=
    (hv.fderiv_of_isOpen hΩ (m := 3) (by norm_num)).fderiv_of_isOpen hΩ (m := 2) (by norm_num)
  have hq_c2 : ContDiffAt ℝ 2 q x :=
    (((_root_.fderiv ℝ G B₀).contDiff.comp_contDiffOn hD2v_c2).sub hg).contDiffAt (hΩ.mem_nhds hx)
  have hq_nn : 0 ≤ _root_.fderiv ℝ (_root_.fderiv ℝ q) x γ γ :=
    TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
      ((hq_c2.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)) hmin γ
  have hq_eq : ∀ y : E, q y =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), gradMat G B₀ i j *
        _root_.fderiv ℝ (_root_.fderiv ℝ v) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) - g y := fun y => by
    simp only [q, fderiv_bilin_eq_sum_gradMat]
  have hq_d2 : _root_.fderiv ℝ (_root_.fderiv ℝ q) x γ γ =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), gradMat G B₀ i j *
        _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) x γ γ) -
      _root_.fderiv ℝ (_root_.fderiv ℝ g) x γ γ := by
    have hbij_c2 : ∀ i j : Fin (n + 1),
        ContDiffAt ℝ 2 (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x := fun i j =>
      ((hD2v_c2.clm_apply contDiffOn_const).clm_apply contDiffOn_const).contDiffAt (hΩ.mem_nhds hx)
    have hsum_c2 : ContDiffAt ℝ 2 (fun y => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        gradMat G B₀ i j * _root_.fderiv ℝ (_root_.fderiv ℝ v) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x := by
      refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
      exact contDiffAt_const.mul (hbij_c2 i j)
    have hg_c2 : ContDiffAt ℝ 2 g x := hg.contDiffAt (hΩ.mem_nhds hx)
    have hfun : q = (fun y => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        gradMat G B₀ i j * _root_.fderiv ℝ (_root_.fderiv ℝ v) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) - g := funext hq_eq
    have hd1 : _root_.fderiv ℝ q =ᶠ[𝓝 x]
        fun y => (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          gradMat G B₀ i j • _root_.fderiv ℝ (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y) - _root_.fderiv ℝ g y := by
      have hopen_nbhd := hΩ.mem_nhds hx
      filter_upwards [hopen_nbhd] with y hy
      have hbij_d : ∀ i j : Fin (n + 1), DifferentiableAt ℝ (fun z =>
          _root_.fderiv ℝ (_root_.fderiv ℝ v) z (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) y := fun i j =>
        (((hD2v_c2.clm_apply contDiffOn_const).clm_apply contDiffOn_const).contDiffAt
          (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
      have hsum_d : DifferentiableAt ℝ (fun z => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          gradMat G B₀ i j * _root_.fderiv ℝ (_root_.fderiv ℝ v) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y :=
        DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          (hbij_d i j).const_mul _
      have hg_d : DifferentiableAt ℝ g y :=
        (hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
      rw [hfun]
      change _root_.fderiv ℝ ((fun z => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        gradMat G B₀ i j * _root_.fderiv ℝ (_root_.fderiv ℝ v) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) - g) y = _
      rw [fderiv_sub hsum_d hg_d]
      congr 1
      have hfd : HasFDerivAt (fun z => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          gradMat G B₀ i j * _root_.fderiv ℝ (_root_.fderiv ℝ v) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            gradMat G B₀ i j • _root_.fderiv ℝ (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y) y :=
        HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
          (hbij_d i j).hasFDerivAt.const_mul (gradMat G B₀ i j)
      exact hfd.fderiv
    have hbij_dd : ∀ i j : Fin (n + 1), DifferentiableAt ℝ (_root_.fderiv ℝ (fun z =>
        _root_.fderiv ℝ (_root_.fderiv ℝ v) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))) x := fun i j =>
      ((hbij_c2 i j).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hg_dd : DifferentiableAt ℝ (_root_.fderiv ℝ g) x :=
      (hg_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsum_fd : HasFDerivAt (fun y => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        gradMat G B₀ i j • _root_.fderiv ℝ (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y)
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          gradMat G B₀ i j • _root_.fderiv ℝ (_root_.fderiv ℝ (fun z =>
            _root_.fderiv ℝ (_root_.fderiv ℝ v) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) x) x :=
      HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
        (hbij_dd i j).hasFDerivAt.const_smul (gradMat G B₀ i j)
    rw [hd1.fderiv_eq, (hsum_fd.fun_sub hg_dd.hasFDerivAt).fderiv]
    simp [smul_eq_mul]
  rw [hq_d2] at hq_nn
  have hcomm : ∀ i j : Fin (n + 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) x γ γ =
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y γ γ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j =>
    fderiv_fderiv_dirSecond_comm hΩ hv hx
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) γ γ
  simp_rw [hcomm] at hq_nn
  linarith

/-! ### 4. Pigeonhole Oscillation Decay and Scale-Invariant Interior Evans–Krylov -/

private theorem mvt_linearize_pde_open {U : Set Bilin} {G : Bilin → ℝ}
    (hU : IsOpen U) (hU_conv : Convex ℝ U) (hG_diff : DifferentiableOn ℝ G U)
    {B₁ B₂ : Bilin} (hB₁ : B₁ ∈ U) (hB₂ : B₂ ∈ U) :
    ∃ Bmid ∈ U, G B₂ - G B₁ = _root_.fderiv ℝ G Bmid (B₂ - B₁) := by
  let Bline : ℝ → Bilin := fun t => (1 - t) • B₁ + t • B₂
  have hBline_mem : ∀ t ∈ Icc (0 : ℝ) 1, Bline t ∈ U := fun t ht =>
    hU_conv hB₁ hB₂ (by linarith [ht.2]) ht.1 (by ring)
  have hBline_deriv : ∀ t : ℝ, HasDerivAt Bline (B₂ - B₁) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • B₁) ((-1 : ℝ) • B₁) t :=
      ((hasDerivAt_id t).const_sub 1).smul_const B₁
    have h2 : HasDerivAt (fun s : ℝ => s • B₂) ((1 : ℝ) • B₂) t :=
      (hasDerivAt_id t).smul_const B₂
    convert h1.add h2 using 1
    simp [sub_eq_add_neg, add_comm]
  let φ : ℝ → ℝ := fun t => G (Bline t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    hG_diff.continuousOn.comp (by fun_prop : Continuous Bline).continuousOn hBline_mem
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (_root_.fderiv ℝ G (Bline t) (B₂ - B₁)) t :=
    fun t ht =>
      ((hG_diff (Bline t) (hBline_mem t ⟨ht.1.le, ht.2.le⟩)).differentiableAt
        (hU.mem_nhds (hBline_mem t ⟨ht.1.le, ht.2.le⟩))).hasFDerivAt.comp_hasDerivAt t
          (hBline_deriv t)
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t => _root_.fderiv ℝ G (Bline t) (B₂ - B₁))
    zero_lt_one hφ_cont hφ_deriv
  refine ⟨Bline t₀, hBline_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩, ?_⟩
  have hφ0 : φ 0 = G B₁ := by simp [φ, Bline]
  have hφ1 : φ 1 = G B₂ := by simp [φ, Bline]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  exact hslope.symm

private theorem symm_part_elliptic {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hlow : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hup : ∀ η ξ : E, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    let As := (2 : ℝ)⁻¹ • (A + Aᵀ)
    Asᵀ = As ∧
    (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ As.toQuadraticForm' ξ) ∧
    (∀ η ξ : E, |η ⬝ᵥ (As *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) := by
  intro As
  refine ⟨?_, ?_, ?_⟩
  · ext i j; simp [As, add_comm]
  · intro ξ
    have htr : ξ.ofLp ⬝ᵥ (Aᵀ *ᵥ ξ.ofLp) = ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have heq : As.toQuadraticForm' ξ = A.toQuadraticForm' ξ := by
      simp only [As, Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      linarith
    rw [heq]; exact hlow ξ
  · intro η ξ
    have htr : η.ofLp ⬝ᵥ (Aᵀ *ᵥ ξ.ofLp) = ξ.ofLp ⬝ᵥ (A *ᵥ η.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have heq : η.ofLp ⬝ᵥ (As *ᵥ ξ.ofLp) =
        (2 : ℝ)⁻¹ * (η.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp) + ξ.ofLp ⬝ᵥ (A *ᵥ η.ofLp)) := by
      simp only [As, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul, htr]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have h1 := hup η ξ
    have h2 : |ξ.ofLp ⬝ᵥ (A *ᵥ η.ofLp)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
      have h := hup ξ η; linarith
    have htri := abs_add_le (η.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)) (ξ.ofLp ⬝ᵥ (A *ᵥ η.ofLp))
    linarith

private theorem sum_symm_part_eq {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {S : Fin (n + 1) → Fin (n + 1) → ℝ} (hS : ∀ i j, S i j = S j i) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j * S i j =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((2 : ℝ)⁻¹ • (A + Aᵀ)) i j * S i j := by
  have htr : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Aᵀ i j * S i j =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j * S i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Matrix.transpose_apply, hS j i]
  have hrhs : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((2 : ℝ)⁻¹ • (A + Aᵀ)) i j * S i j =
      (2 : ℝ)⁻¹ * ((∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j * S i j) +
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Aᵀ i j * S i j)) := by
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  rw [hrhs, htr]; ring

private theorem osc_iter_decay {τ θ γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hθ0 : 0 < θ) (hθτ : θ < τ ^ γ) (_hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {R₀ B : ℝ} (hR₀ : 0 < R₀) (hB : 0 ≤ B)
    {ω : ℝ → ℝ} (hω_nn : ∀ r, 0 < r → r ≤ R₀ → 0 ≤ ω r)
    (hstep : ∀ r, 0 < r → r ≤ R₀ → ω (τ * r) ≤ θ * ω r + B * (r / R₀)) :
    ∀ k : ℕ, ω (τ ^ k * R₀) ≤ (ω R₀ + B / (τ ^ γ - θ)) * (τ ^ γ) ^ k := by
  have hden : 0 < τ ^ γ - θ := sub_pos.2 hθτ
  have hτ_le : τ ≤ τ ^ γ := by
    have h1 : τ ^ (1 : ℝ) ≤ τ ^ γ := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1.le hγ1
    simpa using h1
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    have : 0 ≤ B / (τ ^ γ - θ) := div_nonneg hB hden.le
    linarith
  | succ k ih =>
    have hr_pos : 0 < τ ^ k * R₀ := by positivity
    have hr_le : τ ^ k * R₀ ≤ R₀ :=
      mul_le_of_le_one_left hR₀.le (pow_le_one₀ hτ0.le hτ1.le)
    have h1 := hstep (τ ^ k * R₀) hr_pos hr_le
    rw [show τ * (τ ^ k * R₀) = τ ^ (k + 1) * R₀ by rw [pow_succ']; ring] at h1
    rw [mul_div_cancel_right₀ _ hR₀.ne'] at h1
    have hτk_le : τ ^ k ≤ (τ ^ γ) ^ k := pow_le_pow_left₀ hτ0.le hτ_le k
    have hω0_nn : 0 ≤ ω R₀ := hω_nn R₀ hR₀ le_rfl
    have halg : θ * (ω R₀ + B / (τ ^ γ - θ)) + B ≤ τ ^ γ * (ω R₀ + B / (τ ^ γ - θ)) := by
      have heq : θ * (B / (τ ^ γ - θ)) + B = τ ^ γ * (B / (τ ^ γ - θ)) := by
        field_simp [hden.ne']; ring
      nlinarith
    calc ω (τ ^ (k + 1) * R₀)
        ≤ θ * ω (τ ^ k * R₀) + B * τ ^ k := h1
      _ ≤ θ * ((ω R₀ + B / (τ ^ γ - θ)) * (τ ^ γ) ^ k) + B * (τ ^ γ) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih hθ0.le)
            (mul_le_mul_of_nonneg_left hτk_le hB)
      _ = (θ * (ω R₀ + B / (τ ^ γ - θ)) + B) * (τ ^ γ) ^ k := by ring
      _ ≤ (τ ^ γ * (ω R₀ + B / (τ ^ γ - θ))) * (τ ^ γ) ^ k :=
          mul_le_mul_of_nonneg_right halg (by positivity)
      _ = (ω R₀ + B / (τ ^ γ - θ)) * (τ ^ γ) ^ (k + 1) := by rw [pow_succ']; ring

/-- **Scale-invariant interior Evans–Krylov $C^{2,\gamma}$ estimate**:
For any ellipticity constants `0 < lam ≤ Lam`, there exist an exponent `γ ∈ (0, 1)` and constant
`C_EK > 0` depending only on `n, lam, Lam` such that for any smooth concave uniformly elliptic
equation `G(D²v) = g` on a ball `B(x₀, R)` (`v ∈ C⁴(B(x₀, R))`, `D²v` continuous on
`closedBall x₀ R`, `‖D²v‖ ≤ M₂`, `‖Dg‖ ≤ Mg₁`, `‖D²g‖ ≤ Mg₂`), the Hessian satisfies
`‖D²v(x) - D²v(y)‖ ≤ C_EK * (M₂ + R * Mg₁ + R² * Mg₂) * (‖x - y‖ / R)^γ`
for all `x, y ∈ closedBall x₀ (R / 2)`. -/
theorem exists_interior_evansKrylov_holder {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (γ cEK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < cEK ∧
      ∀ ⦃U : Set Bilin⦄ ⦃G : Bilin → ℝ⦄ ⦃x₀ : E⦄ ⦃R M₂ Mg₁ Mg₂ : ℝ⦄ ⦃v g : E → ℝ⦄,
        IsOpen U → Convex ℝ U → DifferentiableOn ℝ G U → ConcaveOn ℝ U G →
        (∀ B ∈ U,
          (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
          (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)) →
        0 < R → 0 ≤ M₂ → 0 ≤ Mg₁ → 0 ≤ Mg₂ →
        ContDiffOn ℝ 4 v (ball x₀ R) →
        ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ v)) (closedBall x₀ R) →
        (∀ x ∈ closedBall x₀ R, ‖_root_.fderiv ℝ (_root_.fderiv ℝ v) x‖ ≤ M₂) →
        (∀ x ∈ ball x₀ R, _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ U) →
        ContDiffOn ℝ 2 g (ball x₀ R) →
        (∀ x ∈ ball x₀ R, ‖_root_.fderiv ℝ g x‖ ≤ Mg₁) →
        (∀ x ∈ ball x₀ R, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ Mg₂) →
        (∀ x ∈ ball x₀ R, G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x) →
        ∀ x ∈ closedBall x₀ (R / 2), ∀ y ∈ closedBall x₀ (R / 2),
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ v) x - _root_.fderiv ℝ (_root_.fderiv ℝ v) y‖ ≤
            cEK * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by
  obtain ⟨L, γdir, lamS, LamS, hL_pos, hγ_norm, hlamS_pos, hlamS_le, hdecomp, hrecov⟩ :=
    exists_krylov_direction_decomp (n := n) hlam hlamLam
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hLamS_pos : 0 < LamS := hlamS_pos.trans_le hlamS_le
  have hL_real : (0 : ℝ) < L := Nat.cast_pos.2 hL_pos
  set κ : ℝ := Lam / lam
  have hκ_pos : 0 < κ := div_pos hLam_pos hlam
  obtain ⟨cDens, cRhs, hcDens, hcRhs, hKS⟩ :=
    exists_density_inf_bound_ball (n := n) hκ_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ))
  set τ : ℝ := 1 / (8 * √(n + 1 : ℝ))
  have hτ_pos : 0 < τ := by positivity
  have hτ_lt1 : τ < 1 := by
    have hsq : (1 : ℝ) ≤ √(n + 1 : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos n
    simp only [τ]
    rw [div_lt_one (by positivity)]
    linarith
  have hτ_lt_half : τ < 1 / 2 := by
    have hsq : (1 : ℝ) ≤ √(n + 1 : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos n
    simp only [τ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set c3 : ℝ := cDens * lamS / ((L : ℝ) ^ 2 * LamS)
  have hc3_pos : 0 < c3 := by positivity
  set θ : ℝ := 1 / (1 + c3)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by simp only [θ]; rw [div_lt_one (by positivity)]; linarith
  set γ₁ : ℝ := Real.log ((1 + θ) / 2) / Real.log τ
  have hlogτ : Real.log τ < 0 := Real.log_neg hτ_pos hτ_lt1
  have hmid_pos : 0 < (1 + θ) / 2 := by linarith
  have hmid_lt1 : (1 + θ) / 2 < 1 := by linarith
  have hγ₁_pos : 0 < γ₁ := div_pos_of_neg_of_neg (Real.log_neg hmid_pos hmid_lt1) hlogτ
  set γ : ℝ := min γ₁ (1 / 2)
  have hγ_pos : 0 < γ := lt_min hγ₁_pos (by norm_num)
  have hγ_lt1 : γ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hθ_lt_τγ : θ < τ ^ γ := by
    have h1 : τ ^ γ₁ = (1 + θ) / 2 := by
      rw [Real.rpow_def_of_pos hτ_pos, mul_div_cancel₀ _ hlogτ.ne, Real.exp_log hmid_pos]
    have h2 : τ ^ γ₁ ≤ τ ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_lt1.le (min_le_left _ _)
    linarith
  have hden_pos : 0 < τ ^ γ - θ := sub_pos.2 hθ_lt_τγ
  set C1 : ℝ := (cDens / ((L : ℝ) * LamS)) / (1 + c3)
  set C2 : ℝ := (cRhs / lam) / (1 + c3)
  set Cscale : ℝ := max (2 * (L : ℝ))
    (max (2 * C1 / (τ ^ γ - θ)) (C2 / (τ ^ γ - θ)))
  have hCscale_pos : 0 < Cscale := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set Cfac : ℝ := max (2 : ℝ) (Cscale * τ ^ (-γ)) * (2 : ℝ) ^ γ
  have hCfac_pos : 0 < Cfac := by positivity
  set cEK : ℝ := ((n + 1 : ℝ) ^ 2) * (L : ℝ) * Cfac
  refine ⟨γ, cEK, hγ_pos, hγ_lt1, by positivity, ?_⟩
  intro U G x₀ R M₂ Mg₁ Mg₂ v g hU hU_conv hG_diff hG_conc hG_ell
    hR hM₂ hMg₁ hMg₂ hv hv_cont hM₂_bd hv_img hg hMg₁_bd hMg₂_bd hpde x hx y hy
  by_cases hxy0 : x = y
  · subst hxy0
    rw [sub_self, norm_zero, sub_self, norm_zero, zero_div, Real.zero_rpow hγ_pos.ne', mul_zero]
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy0)
  -- Work on the centered ball `ball x R'` with `R' = R / 2` inside `ball x₀ R`.
  set R' : ℝ := R / 2
  have hR'_eq : R' = R / 2 := rfl
  have hR'_pos : 0 < R' := half_pos hR
  have hball_sub : ball x R' ⊆ ball x₀ R := fun z hz => by
    rw [mem_ball] at hz ⊢
    have hx' : dist x x₀ ≤ R / 2 := by simpa [mem_closedBall] using hx
    linarith [dist_triangle z x x₀]
  have hcl_sub : closedBall x R' ⊆ closedBall x₀ R := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    have hx' : dist x x₀ ≤ R / 2 := by simpa [mem_closedBall] using hx
    linarith [dist_triangle z x x₀]
  let w : Fin L → E → ℝ := fun l z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z (γdir l) (γdir l)
  have hw_cont : ∀ l : Fin L, ContinuousOn (w l) (closedBall x R') := fun l => by
    have hcont_x := hv_cont.mono hcl_sub
    have h1 : ContinuousOn (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ v) z (γdir l))
        (closedBall x R') :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (γdir l)).continuous.comp_continuousOn hcont_x
    exact (ContinuousLinearMap.apply ℝ ℝ (γdir l)).continuous.comp_continuousOn h1
  have hw_c2 : ∀ l : Fin L, ContDiffOn ℝ 2 (w l) (ball x R') := fun l =>
    (((hv.mono hball_sub).fderiv_of_isOpen isOpen_ball (m := 3) (by norm_num)).fderiv_of_isOpen
      isOpen_ball (m := 2) (by norm_num)).clm_apply contDiffOn_const |>.clm_apply contDiffOn_const
  have hw_bd : ∀ l : Fin L, ∀ z ∈ closedBall x R', |w l z| ≤ M₂ := fun l z hz => by
    rw [← Real.norm_eq_abs]
    calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ v) z (γdir l) (γdir l)‖
        ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ v) z (γdir l)‖ * ‖γdir l‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ v) z‖ * ‖γdir l‖) * ‖γdir l‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ M₂ := by rw [hγ_norm l, mul_one, mul_one]; exact hM₂_bd z (hcl_sub hz)
  let Msup : Fin L → ℝ → ℝ := fun l r => sSup (w l '' closedBall x r)
  let minf : Fin L → ℝ → ℝ := fun l r => sInf (w l '' closedBall x r)
  let ω : ℝ → ℝ := fun r => ∑ l : Fin L, (Msup l r - minf l r)
  have hne_im : ∀ l : Fin L, ∀ r, 0 < r → (w l '' closedBall x r).Nonempty := fun l r hr =>
    ⟨w l x, x, mem_closedBall_self hr.le, rfl⟩
  have hcomp_im : ∀ l : Fin L, ∀ r, 0 < r → r ≤ R' → IsCompact (w l '' closedBall x r) :=
    fun l r _ hr => (isCompact_closedBall x r).image_of_continuousOn
      ((hw_cont l).mono (closedBall_subset_closedBall hr))
  have hmem_Msup : ∀ l : Fin L, ∀ r, 0 < r → r ≤ R' →
      ∃ z ∈ closedBall x r, w l z = Msup l r := fun l r hr hr' => by
    have hmem := (hcomp_im l r hr hr').sSup_mem (hne_im l r hr)
    rcases hmem with ⟨z, hz, hzeq⟩; exact ⟨z, hz, hzeq⟩
  have hmem_minf : ∀ l : Fin L, ∀ r, 0 < r → r ≤ R' →
      ∃ z ∈ closedBall x r, w l z = minf l r := fun l r hr hr' => by
    have hmem := (hcomp_im l r hr hr').sInf_mem (hne_im l r hr)
    rcases hmem with ⟨z, hz, hzeq⟩; exact ⟨z, hz, hzeq⟩
  have hle_Msup : ∀ l : Fin L, ∀ r, 0 < r → r ≤ R' → ∀ z ∈ closedBall x r, w l z ≤ Msup l r :=
    fun l r hr hr' z hz => le_csSup (hcomp_im l r hr hr').bddAbove ⟨z, hz, rfl⟩
  have hminf_le : ∀ l : Fin L, ∀ r, 0 < r → r ≤ R' → ∀ z ∈ closedBall x r, minf l r ≤ w l z :=
    fun l r hr hr' z hz => csInf_le (hcomp_im l r hr hr').bddBelow ⟨z, hz, rfl⟩
  have hω_nn : ∀ r, 0 < r → r ≤ R' → 0 ≤ ω r := fun r hr hr' =>
    Finset.sum_nonneg fun l _ => by
      have h1 := hminf_le l r hr hr' x (mem_closedBall_self hr.le)
      have h2 := hle_Msup l r hr hr' x (mem_closedBall_self hr.le)
      linarith
  -- One-step oscillation decay on `ball x r` for all `0 < r ≤ R'`.
  have hstep : ∀ r, 0 < r → r ≤ R' →
      ω (τ * r) ≤ θ * ω r + (2 * C1 * (R' * Mg₁) + C2 * (R' ^ 2 * Mg₂)) * (r / R') := by
    intro r hr hr'
    set r₁ : ℝ := τ * r
    have hr₁_pos : 0 < r₁ := mul_pos hτ_pos hr
    have hr₁_lt_r : r₁ < r := mul_lt_of_lt_one_left hr hτ_lt1
    have hr₁_le : r₁ ≤ R' := hr₁_lt_r.le.trans hr'
    have hcl_r₁_ball : closedBall x r₁ ⊆ ball x r := closedBall_subset_ball hr₁_lt_r
    have hcl_r₁_half : closedBall x r₁ ⊆ ball x (r / 2) :=
      closedBall_subset_ball (by
        have := mul_lt_mul_of_pos_right hτ_lt_half hr; simp only [r₁]; linarith)
    let u : Fin L → E → ℝ := fun l z => Msup l r - w l z
    have hu_nn : ∀ l : Fin L, ∀ z ∈ closedBall x r, 0 ≤ u l z := fun l z hz =>
      sub_nonneg.2 (hle_Msup l r hr hr' z hz)
    -- Oscillation bound on `g` over `closedBall x r₁` using mean value inequality on `ball x r`.
    have hg_osc : ∀ z₁ ∈ closedBall x r₁, ∀ z₂ ∈ closedBall x r₁,
        |g z₁ - g z₂| ≤ 2 * r * Mg₁ := fun z₁ hz₁ z₂ hz₂ => by
      have hconv : Convex ℝ (ball x r) := convex_ball x r
      have hdiff_g : DifferentiableOn ℝ g (ball x r) :=
        ((hg.mono (hball_sub.trans' (ball_subset_ball hr'))).differentiableOn (by norm_num))
      have hbd_g : ∀ z ∈ ball x r, ‖_root_.fderiv ℝ g z‖ ≤ Mg₁ := fun z hz =>
        hMg₁_bd z (hball_sub (ball_subset_ball hr' hz))
      have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hdiff_g z hz).differentiableAt (isOpen_ball.mem_nhds hz)) hbd_g
        (hcl_r₁_ball hz₂) (hcl_r₁_ball hz₁)
      rw [Real.norm_eq_abs] at hlip
      have hdist : ‖z₁ - z₂‖ ≤ 2 * r := by
        have h1 : ‖z₁ - x‖ ≤ r := by
          have := mem_closedBall.1 hz₁; rw [dist_eq_norm] at this; linarith
        have h2 : ‖z₂ - x‖ ≤ r := by
          have := mem_closedBall.1 hz₂; rw [dist_eq_norm] at this; linarith
        have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - x‖ + ‖z₂ - x‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using dist_triangle z₁ x z₂
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdist hMg₁
      linarith
    -- Pointwise lower bound on `∑ l, u l z` for all `z ∈ closedBall x r₁`.
    have hsum_low : ∀ z ∈ closedBall x r₁,
        (lamS / ((L : ℝ) * LamS)) * ω r₁ - (2 * r * Mg₁) / LamS ≤ ∑ l : Fin L, u l z := by
      intro z hz
      have hk_bd : ∀ k : Fin L,
          lamS * (Msup k r₁ - minf k r₁) ≤ LamS * (∑ l : Fin L, u l z) + 2 * r * Mg₁ := by
        intro k
        obtain ⟨yk, hyk_mem, hyk_eq⟩ := hmem_minf k r₁ hr₁_pos hr₁_le
        have hBz : _root_.fderiv ℝ (_root_.fderiv ℝ v) z ∈ U :=
          hv_img z (hball_sub (ball_subset_ball hr' (hcl_r₁_ball hz)))
        have hBy : _root_.fderiv ℝ (_root_.fderiv ℝ v) yk ∈ U :=
          hv_img yk (hball_sub (ball_subset_ball hr' (hcl_r₁_ball hyk_mem)))
        obtain ⟨Bmid, hBmid_U, hlin⟩ := mvt_linearize_pde_open hU hU_conv hG_diff hBy hBz
        rw [hpde z (hball_sub (ball_subset_ball hr' (hcl_r₁_ball hz))),
          hpde yk (hball_sub (ball_subset_ball hr' (hcl_r₁_ball hyk_mem)))] at hlin
        rw [fderiv_bilin_eq_sum_gradMat] at hlin
        have hsym_D2 : ∀ i j : Fin (n + 1),
            (_root_.fderiv ℝ (_root_.fderiv ℝ v) z - _root_.fderiv ℝ (_root_.fderiv ℝ v) yk)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            (_root_.fderiv ℝ (_root_.fderiv ℝ v) z - _root_.fderiv ℝ (_root_.fderiv ℝ v) yk)
              (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := fun i j => by
          have hz2 := (hv.contDiffAt (isOpen_ball.mem_nhds
            (hball_sub (ball_subset_ball hr' (hcl_r₁_ball hz))))).isSymmSndFDerivAt (by norm_num)
          have hy2 := (hv.contDiffAt (isOpen_ball.mem_nhds
            (hball_sub (ball_subset_ball hr' (hcl_r₁_ball hyk_mem))))).isSymmSndFDerivAt
              (by norm_num)
          simp only [FunLike.coe_sub, Pi.sub_apply]
          rw [hz2, hy2]
        rw [sum_symm_part_eq hsym_D2] at hlin
        obtain ⟨hAsym, hAlow, hAup⟩ := symm_part_elliptic (hG_ell Bmid hBmid_U).1
          (hG_ell Bmid hBmid_U).2
        obtain ⟨c, hc_bd, hA_eq⟩ := hdecomp _ hAsym hAlow hAup
        have hsum_dir : g z - g yk = ∑ l : Fin L, c l * (w l z - w l yk) := by
          rw [hlin]
          have h1 : ∀ i j : Fin (n + 1),
              ((2 : ℝ)⁻¹ • (gradMat G Bmid + (gradMat G Bmid)ᵀ)) i j *
                (_root_.fderiv ℝ (_root_.fderiv ℝ v) z - _root_.fderiv ℝ (_root_.fderiv ℝ v) yk)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              ∑ l : Fin L, c l * ((γdir l i * γdir l j) *
                (_root_.fderiv ℝ (_root_.fderiv ℝ v) z - _root_.fderiv ℝ (_root_.fderiv ℝ v) yk)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun i j => by
            rw [hA_eq i j, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by ring
          simp_rw [h1]
          have h2 : ∀ i : Fin (n + 1),
              ∑ j : Fin (n + 1), ∑ l : Fin L, c l * ((γdir l i * γdir l j) *
                (_root_.fderiv ℝ (_root_.fderiv ℝ v) z - _root_.fderiv ℝ (_root_.fderiv ℝ v) yk)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
              ∑ l : Fin L, ∑ j : Fin (n + 1), c l * ((γdir l i * γdir l j) *
                (_root_.fderiv ℝ (_root_.fderiv ℝ v) z - _root_.fderiv ℝ (_root_.fderiv ℝ v) yk)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun _ =>
            Finset.sum_comm
          simp_rw [h2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hBexp : ∀ B : Bilin, B (γdir l) (γdir l) =
              ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                (γdir l i * γdir l j) * B (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) := fun B => by
            conv_lhs => rw [bilin_eq_sum_basisBilin B]
            simp only [FunLike.coe_sum, Finset.sum_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, basisBilin_apply]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          have hBdiff := hBexp (_root_.fderiv ℝ (_root_.fderiv ℝ v) z -
            _root_.fderiv ℝ (_root_.fderiv ℝ v) yk)
          simp only [w, FunLike.coe_sub, Pi.sub_apply] at hBdiff ⊢
          rw [hBdiff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
        have hu_ident : ∑ l : Fin L, c l * u l yk =
            (∑ l : Fin L, c l * u l z) + (g z - g yk) := by
          have hdiff : ∑ l : Fin L, c l * u l yk - ∑ l : Fin L, c l * u l z =
              ∑ l : Fin L, c l * (w l z - w l yk) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun l _ => by simp only [u]; ring
          linarith
        have hlow_k : lamS * u k yk ≤ ∑ l : Fin L, c l * u l yk := by
          have hterm_nn : ∀ l : Fin L, 0 ≤ c l * u l yk := fun l =>
            mul_nonneg (hlamS_pos.le.trans (hc_bd l).1)
              (hu_nn l yk (hcl_r₁_ball.trans ball_subset_closedBall hyk_mem))
          calc lamS * u k yk ≤ c k * u k yk :=
                mul_le_mul_of_nonneg_right (hc_bd k).1
                  (hu_nn k yk (hcl_r₁_ball.trans ball_subset_closedBall hyk_mem))
            _ ≤ ∑ l : Fin L, c l * u l yk :=
                Finset.single_le_sum (fun l _ => hterm_nn l) (Finset.mem_univ k)
        have hup_z : ∑ l : Fin L, c l * u l z ≤ LamS * ∑ l : Fin L, u l z := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hc_bd l).2
            (hu_nn l z (hcl_r₁_ball.trans ball_subset_closedBall hz))
        have hosc_le : Msup k r₁ - minf k r₁ ≤ u k yk := by
          have hM_mono : Msup k r₁ ≤ Msup k r := by
            refine csSup_le (hne_im k r₁ hr₁_pos) ?_
            rintro _ ⟨z', hz', rfl⟩
            exact hle_Msup k r hr hr' z' (closedBall_subset_closedBall hr₁_lt_r.le hz')
          simp only [u, hyk_eq]; linarith
        have hgz_le : g z - g yk ≤ 2 * r * Mg₁ := (le_abs_self _).trans (hg_osc z hz yk hyk_mem)
        calc lamS * (Msup k r₁ - minf k r₁)
            ≤ lamS * u k yk := mul_le_mul_of_nonneg_left hosc_le hlamS_pos.le
          _ ≤ ∑ l : Fin L, c l * u l yk := hlow_k
          _ = (∑ l : Fin L, c l * u l z) + (g z - g yk) := hu_ident
          _ ≤ LamS * (∑ l : Fin L, u l z) + 2 * r * Mg₁ := add_le_add hup_z hgz_le
      have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk_bd k
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum_k
      have hdiv : (lamS / ((L : ℝ) * LamS)) * ω r₁ - (2 * r * Mg₁) / LamS =
          (lamS * ω r₁ - (L : ℝ) * (2 * r * Mg₁)) / ((L : ℝ) * LamS) := by
        field_simp [hL_real.ne', hLamS_pos.ne']
      rw [hdiv, div_le_iff₀ (mul_pos hL_real hLamS_pos)]
      change lamS * ω r₁ - (L : ℝ) * (2 * r * Mg₁) ≤ (∑ l : Fin L, u l z) * ((L : ℝ) * LamS)
      linarith
    set δtot : ℝ := max ((lamS / ((L : ℝ) * LamS)) * ω r₁ - (2 * r * Mg₁) / LamS) 0
    have hδtot_nn : 0 ≤ δtot := le_max_right _ _
    have hsum_ge_δ : ∀ z ∈ ball x r₁, δtot ≤ ∑ l : Fin L, u l z := fun z hz =>
      max_le (hsum_low z (ball_subset_closedBall hz))
        (Finset.sum_nonneg fun l _ => hu_nn l z
          (ball_subset_closedBall (ball_subset_ball hr₁_lt_r.le hz)))
    -- Pigeonhole over `l : Fin L` on `ball x r₁`.
    have hcover : ball x r₁ ⊆ ⋃ l : Fin L, ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁) := by
      intro z hz
      by_contra hnone
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, not_exists, not_and] at hnone
      have hlt_sum : ∑ l : Fin L, u l z < ∑ _l : Fin L, (δtot / (L : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hL_pos⟩⟩)
          fun l _ => lt_of_not_ge fun hle => hnone l hle hz
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hL_real.ne'] at hlt_sum
      linarith [hsum_ge_δ z hz]
    have hvol_sum : volume (ball x r₁) ≤
        ∑ l : Fin L, volume ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁) := by
      calc volume (ball x r₁)
          ≤ volume (⋃ l ∈ (Finset.univ : Finset (Fin L)),
              ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁)) := by
            refine measure_mono fun z hz => ?_
            rcases mem_iUnion.1 (hcover hz) with ⟨l, hl⟩
            exact mem_iUnion₂.2 ⟨l, Finset.mem_univ l, hl⟩
        _ ≤ ∑ l : Fin L, volume ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁) :=
            measure_biUnion_finset_le _ _
    have hex_l₀ : ∃ l₀ : Fin L,
        ENNReal.ofReal (1 / (L : ℝ)) * volume (ball x r₁) ≤
          volume ({z | δtot / (L : ℝ) ≤ u l₀ z} ∩ ball x r₁) := by
      by_contra hnone
      simp only [not_exists, not_le] at hnone
      have hvol_lt : volume (ball x r₁) < ∞ := measure_ball_lt_top
      have hmul_ne : ENNReal.ofReal (1 / (L : ℝ)) * volume (ball x r₁) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt.ne
      have hlt_real : ∀ l : Fin L,
          (volume ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁)).toReal <
            (1 / (L : ℝ)) * (volume (ball x r₁)).toReal := fun l => by
        have h1 := (ENNReal.toReal_lt_toReal (ne_top_of_lt (hnone l)) hmul_ne).2 (hnone l)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      have hlt_sum : ∑ l : Fin L, (volume ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁)).toReal <
          (volume (ball x r₁)).toReal := by
        calc ∑ l : Fin L, (volume ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁)).toReal
            < ∑ _l : Fin L, ((1 / (L : ℝ)) * (volume (ball x r₁)).toReal) :=
              Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hL_pos⟩⟩)
                fun l _ => hlt_real l
          _ = (volume (ball x r₁)).toReal := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hL_real.ne']
      have hsum_ne : ∑ l : Fin L, volume ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁) ≠ ∞ :=
        ENNReal.sum_ne_top.2 fun l _ => ne_top_of_lt (hnone l)
      have hle_real : (volume (ball x r₁)).toReal ≤
          ∑ l : Fin L, (volume ({z | δtot / (L : ℝ) ≤ u l z} ∩ ball x r₁)).toReal := by
        rw [← ENNReal.toReal_sum fun l _ => ne_top_of_lt (hnone l)]
        exact ENNReal.toReal_mono hsum_ne hvol_sum
      linarith
    obtain ⟨l₀, hl₀_dens⟩ := hex_l₀
    -- Apply Krylov–Safonov density-to-infimum to `u l₀` on `ball x r`.
    have ha_ell : UniformlyEllipticOn (ball x r)
        (fun z => gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) z)) lam Lam := by
      rw [uniformlyEllipticOn_iff]
      refine ⟨hlam, hlamLam, fun z hz =>
        hG_ell _ (hv_img z (hball_sub (ball_subset_ball hr' hz)))⟩
    have hu_super : ∀ z ∈ ball x r,
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) z) i j *
            _root_.fderiv ℝ (_root_.fderiv ℝ (u l₀)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ Mg₂ := fun z hz => by
      have hu_d2 : ∀ i j : Fin (n + 1),
          _root_.fderiv ℝ (_root_.fderiv ℝ (u l₀)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          -_root_.fderiv ℝ (_root_.fderiv ℝ (w l₀)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j => by
        have h1 : _root_.fderiv ℝ (u l₀) = fun t => -_root_.fderiv ℝ (w l₀) t := by
          funext t; simp [u, fderiv_const_sub]
        rw [h1, fderiv_fun_neg]
        simp
      have hsub := sum_mul_fderiv_fderiv_dirSecondDeriv_ge isOpen_ball hU hG_diff hG_conc
        hv hg hv_img hpde (γdir l₀) (hball_sub (ball_subset_ball hr' hz))
      have hD2g_bd : -_root_.fderiv ℝ (_root_.fderiv ℝ g) z (γdir l₀) (γdir l₀) ≤ Mg₂ := by
        have h1 : |_root_.fderiv ℝ (_root_.fderiv ℝ g) z (γdir l₀) (γdir l₀)| ≤ Mg₂ := by
          rw [← Real.norm_eq_abs]
          calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) z (γdir l₀) (γdir l₀)‖
              ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) z (γdir l₀)‖ * ‖γdir l₀‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ g) z‖ * ‖γdir l₀‖) * ‖γdir l₀‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ Mg₂ := by
                rw [hγ_norm l₀, mul_one, mul_one]
                exact hMg₂_bd z (hball_sub (ball_subset_ball hr' hz))
        linarith [(abs_le.1 h1).1]
      have hsum_neg : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) z) i j *
            _root_.fderiv ℝ (_root_.fderiv ℝ (u l₀)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          -(∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) z) i j *
              _root_.fderiv ℝ (_root_.fderiv ℝ (w l₀)) z
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        simp_rw [hu_d2, mul_neg, Finset.sum_neg_distrib]
      rw [hsum_neg]; linarith
    have hr₁_eq : r / (8 * √(n + 1 : ℝ)) = r₁ := by simp only [r₁, τ]; ring
    have hinf_bd := hKS hr hMg₂ (div_nonneg hδtot_nn hL_real.le) ha_ell
      (by simp only [κ]; rw [div_mul_cancel₀ _ hlam.ne'])
      (continuousOn_const.sub ((hw_cont l₀).mono (closedBall_subset_closedBall hr')))
      (contDiffOn_const.sub ((hw_c2 l₀).mono (ball_subset_ball hr')))
      (hu_nn l₀) hu_super (by rwa [hr₁_eq])
    obtain ⟨xmax, hxmax_mem, hxmax_eq⟩ := hmem_Msup l₀ r₁ hr₁_pos hr₁_le
    have hlow_max : cDens * (δtot / (L : ℝ)) - cRhs * (r ^ 2 * Mg₂ / lam) ≤ u l₀ xmax :=
      hinf_bd xmax (hcl_r₁_half hxmax_mem)
    -- Compare `u l₀ xmax = Msup l₀ r - Msup l₀ r₁` with `ω r - ω r₁`.
    have hosc_diff : u l₀ xmax ≤ ω r - ω r₁ := by
      have hterm_le : ∀ l : Fin L,
          0 ≤ (Msup l r - minf l r) - (Msup l r₁ - minf l r₁) := fun l => by
        have hM : Msup l r₁ ≤ Msup l r := csSup_le (hne_im l r₁ hr₁_pos) fun _ ⟨z, hz, hzeq⟩ => by
          rw [← hzeq]; exact hle_Msup l r hr hr' z (closedBall_subset_closedBall hr₁_lt_r.le hz)
        have hm : minf l r ≤ minf l r₁ := le_csInf (hne_im l r₁ hr₁_pos) fun _ ⟨z, hz, hzeq⟩ => by
          rw [← hzeq]; exact hminf_le l r hr hr' z (closedBall_subset_closedBall hr₁_lt_r.le hz)
        linarith
      have hm₀ : minf l₀ r ≤ minf l₀ r₁ := le_csInf (hne_im l₀ r₁ hr₁_pos) fun _ ⟨z, hz, hzeq⟩ => by
        rw [← hzeq]; exact hminf_le l₀ r hr hr' z (closedBall_subset_closedBall hr₁_lt_r.le hz)
      have h1 : u l₀ xmax ≤ (Msup l₀ r - minf l₀ r) - (Msup l₀ r₁ - minf l₀ r₁) := by
        simp only [u, hxmax_eq]; linarith
      have h2 := Finset.single_le_sum (f := fun l : Fin L =>
        (Msup l r - minf l r) - (Msup l r₁ - minf l r₁)) (fun l _ => hterm_le l)
        (Finset.mem_univ l₀)
      rw [Finset.sum_sub_distrib] at h2
      exact h1.trans h2
    have hδ_ge : (lamS / ((L : ℝ) * LamS)) * ω r₁ - (2 * r * Mg₁) / LamS ≤ δtot := le_max_left _ _
    have hineq : cDens * (((lamS / ((L : ℝ) * LamS)) * ω r₁ - (2 * r * Mg₁) / LamS) / (L : ℝ)) -
        cRhs * (r ^ 2 * Mg₂ / lam) ≤ ω r - ω r₁ := by
      have hmono : cDens * (((lamS / ((L : ℝ) * LamS)) * ω r₁ - (2 * r * Mg₁) / LamS) / (L : ℝ)) ≤
          cDens * (δtot / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ_ge hL_real.le) hcDens.le
      linarith
    have hrearr : (1 + c3) * ω r₁ ≤
        ω r + (cDens / ((L : ℝ) * LamS)) * (2 * r * Mg₁) + (cRhs / lam) * (r ^ 2 * Mg₂) := by
      have hc3_alg : cDens * (((lamS / ((L : ℝ) * LamS)) * ω r₁ - (2 * r * Mg₁) / LamS) / (L : ℝ)) =
          c3 * ω r₁ - (cDens / ((L : ℝ) * LamS)) * (2 * r * Mg₁) := by
        simp only [c3]; field_simp [hL_real.ne', hLamS_pos.ne']
      have hcR_alg : cRhs * (r ^ 2 * Mg₂ / lam) = (cRhs / lam) * (r ^ 2 * Mg₂) := by ring
      linarith
    have hdiv_step : ω r₁ ≤ θ * ω r + C1 * (2 * r * Mg₁) + C2 * (r ^ 2 * Mg₂) := by
      have h1 := div_le_div_of_nonneg_right hrearr (by positivity : (0 : ℝ) ≤ 1 + c3)
      rw [mul_div_cancel_left₀ _ (by positivity : (1 + c3) ≠ 0)] at h1
      have h2 : (ω r + (cDens / ((L : ℝ) * LamS)) * (2 * r * Mg₁) + (cRhs / lam) * (r ^ 2 * Mg₂)) /
          (1 + c3) = θ * ω r + C1 * (2 * r * Mg₁) + C2 * (r ^ 2 * Mg₂) := by
        simp only [θ, C1, C2]; ring
      rwa [h2] at h1
    have hr_sq : r ^ 2 ≤ R' ^ 2 * (r / R') := by
      have heq : R' ^ 2 * (r / R') = R' * r := by field_simp [hR'_pos.ne']
      rw [heq, sq]
      exact mul_le_mul_of_nonneg_right hr' hr.le
    have hterm_le : C1 * (2 * r * Mg₁) + C2 * (r ^ 2 * Mg₂) ≤
        (2 * C1 * (R' * Mg₁) + C2 * (R' ^ 2 * Mg₂)) * (r / R') := by
      have h1 : C1 * (2 * r * Mg₁) = 2 * C1 * (R' * Mg₁) * (r / R') := by
        field_simp [hR'_pos.ne']
      have h2 : C2 * (r ^ 2 * Mg₂) ≤ C2 * (R' ^ 2 * Mg₂) * (r / R') := by
        have hC2_nn : 0 ≤ C2 := by positivity
        have := mul_le_mul_of_nonneg_right hr_sq hMg₂
        have := mul_le_mul_of_nonneg_left this hC2_nn
        linarith
      linarith
    linarith
  -- Bound `|w l x - w l y|` for every `l : Fin L` using `osc_iter_decay`.
  have hωR'_le : ω R' ≤ 2 * (L : ℝ) * M₂ := by
    calc ω R' = ∑ l : Fin L, (Msup l R' - minf l R') := rfl
      _ ≤ ∑ _l : Fin L, (2 * M₂) := by
          refine Finset.sum_le_sum fun l _ => ?_
          obtain ⟨z₁, hz₁, h1⟩ := hmem_Msup l R' hR'_pos le_rfl
          obtain ⟨z₂, hz₂, h2⟩ := hmem_minf l R' hR'_pos le_rfl
          have hb1 := abs_le.1 (hw_bd l z₁ hz₁)
          have hb2 := abs_le.1 (hw_bd l z₂ hz₂)
          linarith
      _ = 2 * (L : ℝ) * M₂ := by simp; ring
  have hw_hol : ∀ l : Fin L,
      |w l x - w l y| ≤ Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by
    intro l
    have hrpow_ratio : (‖x - y‖ / R') ^ γ = (2 : ℝ) ^ γ * (‖x - y‖ / R) ^ γ := by
      have hdiv : ‖x - y‖ / R' = 2 * (‖x - y‖ / R) := by simp only [R']; ring
      rw [hdiv, Real.mul_rpow (by norm_num) (by positivity)]
    by_cases hbig : R' < ‖x - y‖
    · have hge1 : (1 : ℝ) ≤ (‖x - y‖ / R') ^ γ :=
        Real.one_le_rpow ((one_le_div hR'_pos).2 hbig.le) hγ_pos.le
      have hdiff_le : |w l x - w l y| ≤ 2 * M₂ := by
        have h1 := hw_bd l x (mem_closedBall_self hR'_pos.le)
        have h2 : |w l y| ≤ M₂ := by
          have hy_in : y ∈ closedBall x₀ R := closedBall_subset_closedBall (by linarith) hy
          rw [← Real.norm_eq_abs]
          calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ v) y (γdir l) (γdir l)‖
              ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ v) y (γdir l)‖ * ‖γdir l‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ v) y‖ * ‖γdir l‖) * ‖γdir l‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ M₂ := by rw [hγ_norm l, mul_one, mul_one]; exact hM₂_bd y hy_in
        calc |w l x - w l y| ≤ |w l x| + |w l y| := abs_sub _ _
          _ ≤ M₂ + M₂ := add_le_add h1 h2
          _ = 2 * M₂ := by ring
      have hsum_ge : M₂ ≤ M₂ + R * Mg₁ + R ^ 2 * Mg₂ := by
        have : 0 ≤ R * Mg₁ + R ^ 2 * Mg₂ := by positivity
        linarith
      calc |w l x - w l y| ≤ 2 * M₂ := hdiff_le
        _ ≤ 2 * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R') ^ γ := by
            have h1 : 2 * M₂ ≤ 2 * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) := by linarith
            exact h1.trans (le_mul_of_one_le_right (by positivity) hge1)
        _ = (2 * (2 : ℝ) ^ γ) * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by
            rw [hrpow_ratio]; ring
        _ ≤ Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [not_lt] at hbig
      set B : ℝ := 2 * C1 * (R' * Mg₁) + C2 * (R' ^ 2 * Mg₂)
      have hB_nn : 0 ≤ B := by positivity
      have hiter := osc_iter_decay hτ_pos hτ_lt1 hθ_pos hθ_lt_τγ hγ_pos hγ_lt1.le hR'_pos hB_nn
        hω_nn hstep
      set q : ℝ := ‖x - y‖ / R'
      have hq_pos : 0 < q := div_pos hxy_pos hR'_pos
      have hq_le1 : q ≤ 1 := (div_le_one hR'_pos).2 hbig
      have hlogq_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq_le1
      have hratio_nn : 0 ≤ Real.log q / Real.log τ :=
        div_nonneg_of_nonpos hlogq_nonpos hlogτ.le
      set k : ℕ := ⌊Real.log q / Real.log τ⌋₊
      have hk_le : (k : ℝ) ≤ Real.log q / Real.log τ := Nat.floor_le hratio_nn
      have hk_lt : Real.log q / Real.log τ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq_le_τk : q ≤ τ ^ k := by
        have h1 : Real.log q ≤ (k : ℝ) * Real.log τ := (le_div_iff_of_neg hlogτ).1 hk_le
        have h2 : Real.log q ≤ Real.log (τ ^ k) := by rw [Real.log_pow]; exact h1
        exact (Real.log_le_log_iff hq_pos (by positivity)).1 h2
      have hτk1_lt_q : τ ^ (k + 1) < q := by
        have h1 : ((k : ℝ) + 1) * Real.log τ < Real.log q := (div_lt_iff_of_neg hlogτ).1 hk_lt
        have h2 : Real.log (τ ^ (k + 1)) < Real.log q := by
          rw [Real.log_pow]; simpa [Nat.cast_add, Nat.cast_one] using h1
        exact (Real.log_lt_log_iff (by positivity) hq_pos).1 h2
      have hy_mem : y ∈ closedBall x (τ ^ k * R') := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact (div_le_iff₀ hR'_pos).1 hq_le_τk
      have hτk_pos : 0 < τ ^ k * R' := by positivity
      have hτk_le : τ ^ k * R' ≤ R' :=
        mul_le_of_le_one_left hR'_pos.le (pow_le_one₀ hτ_pos.le hτ_lt1.le)
      have hw_osc : |w l x - w l y| ≤ ω (τ ^ k * R') := by
        have hx1 := hminf_le l (τ ^ k * R') hτk_pos hτk_le x (mem_closedBall_self hτk_pos.le)
        have hx2 := hle_Msup l (τ ^ k * R') hτk_pos hτk_le x (mem_closedBall_self hτk_pos.le)
        have hy1 := hminf_le l (τ ^ k * R') hτk_pos hτk_le y hy_mem
        have hy2 := hle_Msup l (τ ^ k * R') hτk_pos hτk_le y hy_mem
        have habs : |w l x - w l y| ≤ Msup l (τ ^ k * R') - minf l (τ ^ k * R') :=
          abs_le.2 ⟨by linarith, by linarith⟩
        refine habs.trans (Finset.single_le_sum (f := fun l' : Fin L =>
            Msup l' (τ ^ k * R') - minf l' (τ ^ k * R')) (fun l' _ => ?_) (Finset.mem_univ l))
        have h1 := hminf_le l' (τ ^ k * R') hτk_pos hτk_le x (mem_closedBall_self hτk_pos.le)
        have h2 := hle_Msup l' (τ ^ k * R') hτk_pos hτk_le x (mem_closedBall_self hτk_pos.le)
        linarith
      have hpow_le : (τ ^ γ) ^ k ≤ τ ^ (-γ) * q ^ γ := by
        have h1 : (τ ^ (k + 1)) ^ γ ≤ q ^ γ :=
          Real.rpow_le_rpow (by positivity) hτk1_lt_q.le hγ_pos.le
        have h2 : (τ ^ (k + 1)) ^ γ = τ ^ γ * (τ ^ γ) ^ k := by
          rw [pow_succ', Real.mul_rpow hτ_pos.le (by positivity),
            ← Real.rpow_natCast τ k, ← Real.rpow_mul hτ_pos.le, mul_comm (k : ℝ) γ,
            Real.rpow_mul hτ_pos.le, Real.rpow_natCast]
        rw [h2] at h1
        have h3 : (τ ^ γ) ^ k = τ ^ (-γ) * (τ ^ γ * (τ ^ γ) ^ k) := by
          rw [← mul_assoc, Real.rpow_neg hτ_pos.le,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hτ_pos γ).ne',
            one_mul]
        rw [h3]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hcoeff_le : ω R' + B / (τ ^ γ - θ) ≤ Cscale * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) := by
        have hB_split : B / (τ ^ γ - θ) =
            (2 * C1 / (τ ^ γ - θ)) * (R' * Mg₁) + (C2 / (τ ^ γ - θ)) * (R' ^ 2 * Mg₂) := by
          simp only [B]; ring
        have hR'1 : R' * Mg₁ ≤ R * Mg₁ :=
          mul_le_mul_of_nonneg_right (by simp only [R']; linarith) hMg₁
        have hR'2 : R' ^ 2 * Mg₂ ≤ R ^ 2 * Mg₂ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hR'_pos.le (by simp only [R']; linarith) 2) hMg₂
        rw [hB_split]
        have h1 : 2 * (L : ℝ) ≤ Cscale := le_max_left _ _
        have h2 : 2 * C1 / (τ ^ γ - θ) ≤ Cscale := (le_max_left _ _).trans (le_max_right _ _)
        have h3 : C2 / (τ ^ γ - θ) ≤ Cscale := (le_max_right _ _).trans (le_max_right _ _)
        calc ω R' + ((2 * C1 / (τ ^ γ - θ)) * (R' * Mg₁) + (C2 / (τ ^ γ - θ)) * (R' ^ 2 * Mg₂))
            ≤ 2 * (L : ℝ) * M₂ + (Cscale * (R * Mg₁) + Cscale * (R ^ 2 * Mg₂)) := by
              refine add_le_add hωR'_le (add_le_add ?_ ?_)
              · exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans
                  (mul_le_mul_of_nonneg_left hR'1 hCscale_pos.le)
              · exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans
                  (mul_le_mul_of_nonneg_left hR'2 hCscale_pos.le)
          _ ≤ Cscale * M₂ + (Cscale * (R * Mg₁) + Cscale * (R ^ 2 * Mg₂)) :=
              add_le_add (mul_le_mul_of_nonneg_right h1 hM₂) le_rfl
          _ = Cscale * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) := by ring
      calc |w l x - w l y| ≤ ω (τ ^ k * R') := hw_osc
        _ ≤ (ω R' + B / (τ ^ γ - θ)) * (τ ^ γ) ^ k := hiter k
        _ ≤ (Cscale * (M₂ + R * Mg₁ + R ^ 2 * Mg₂)) * (τ ^ (-γ) * q ^ γ) :=
            mul_le_mul hcoeff_le hpow_le (by positivity) (by positivity)
        _ = (Cscale * τ ^ (-γ) * (2 : ℝ) ^ γ) * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) *
              (‖x - y‖ / R) ^ γ := by
            simp only [q]; rw [hrpow_ratio]; ring
        _ ≤ Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- Recover `‖D²v(x) - D²v(y)‖` from `|w l x - w l y|` via `hrecov` and `bilin_eq_sum_basisBilin`.
  set Bdiff : Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ v) x - _root_.fderiv ℝ (_root_.fderiv ℝ v) y
  have hBdiff_sym : ∀ a b : E, Bdiff a b = Bdiff b a := fun a b => by
    have hx_ball : x ∈ ball x₀ R := closedBall_subset_ball (by linarith) hx
    have hy_ball : y ∈ ball x₀ R := closedBall_subset_ball (by linarith) hy
    have h1 := (hv.contDiffAt (isOpen_ball.mem_nhds hx_ball)).isSymmSndFDerivAt (by norm_num) a b
    have h2 := (hv.contDiffAt (isOpen_ball.mem_nhds hy_ball)).isSymmSndFDerivAt (by norm_num) a b
    simp only [Bdiff, FunLike.coe_sub, Pi.sub_apply]
    rw [h1, h2]
  have hsum_w : ∑ l : Fin L, |Bdiff (γdir l) (γdir l)| ≤
      (L : ℝ) * Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by
    calc ∑ l : Fin L, |Bdiff (γdir l) (γdir l)|
        ≤ ∑ _l : Fin L, Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ :=
          Finset.sum_le_sum fun l _ => hw_hol l
      _ = (L : ℝ) * Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by simp; ring
  calc ‖Bdiff‖
      = ‖∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Bdiff (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • basisBilin i j‖ := by
        rw [← bilin_eq_sum_basisBilin Bdiff]
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ‖Bdiff (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • basisBilin i j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1),
          ((L : ℝ) * Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |Bdiff (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| * ‖basisBilin i j‖
            ≤ |Bdiff (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| * 1 :=
              mul_le_mul_of_nonneg_left (norm_basisBilin_le i j) (abs_nonneg _)
          _ = |Bdiff (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := mul_one _
          _ ≤ ∑ l : Fin L, |Bdiff (γdir l) (γdir l)| := hrecov Bdiff hBdiff_sym i j
          _ ≤ (L : ℝ) * Cfac * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := hsum_w
    _ = cEK * (M₂ + R * Mg₁ + R ^ 2 * Mg₂) * (‖x - y‖ / R) ^ γ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, cEK]
        ring

end TauCeti.PDE
