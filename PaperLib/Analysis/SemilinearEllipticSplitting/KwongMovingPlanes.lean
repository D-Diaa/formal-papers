module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Method of Moving Planes for Positive Decaying Solutions

Alexandrov--Serrin--Gidas--Ni--Nirenberg moving-plane symmetry for positive decaying $C^2$
solutions of $-\Delta g + g = g^{p-1}$ on $\mathbb{R}^N$ ($N \ge 2$, $p > 2$).

## Main declarations

* `TauCeti.kwong_movingPlanes_radial`: every positive decaying $C^2$ solution of
  $-\Delta g + g = g^{p-1}$ on $\mathbb{R}^N$ ($N \ge 2$, $p > 2$) with exponential decay is
  radially symmetric and strictly radially decreasing about some center $y \in \mathbb{R}^N$,
  with radial profile solving $u'' + \frac{N-1}{r} u' - u + u^{p-1} = 0$, $u'(0) = 0$, and
  exponential decay of both $u$ and $|u'|$.
-/

public section
noncomputable section

namespace TauCeti

open Filter Metric Set TopologicalSpace
open scoped InnerProductSpace Laplacian Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

section MovingPlanes

private def reflectVec {N : ℕ} (e x : ℝ^[N]) : ℝ^[N] :=
  x - (2 * ⟪x, e⟫_ℝ) • e

private def reflect {N : ℕ} (e : ℝ^[N]) (lam : ℝ) (x : ℝ^[N]) : ℝ^[N] :=
  x + (2 * (lam - ⟪x, e⟫_ℝ)) • e

private lemma reflectVec_norm {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (x : ℝ^[N]) :
    ‖reflectVec e x‖ = ‖x‖ := by
  have he2 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have hsq : ‖reflectVec e x‖ ^ 2 = ‖x‖ ^ 2 := by
    dsimp only [reflectVec]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he2]
    ring
  nlinarith [norm_nonneg (reflectVec e x), norm_nonneg x]

private lemma reflectVec_invol {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectVec e (reflectVec e x) = x := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflectVec]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one]
  rw [show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

private def reflectLIE {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] where
  toFun := reflectVec e
  map_add' x y := by
    dsimp only [reflectVec]
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    dsimp only [reflectVec, RingHom.id_apply]
    rw [real_inner_smul_left, smul_sub, smul_smul]
    congr 2; ring
  invFun := reflectVec e
  left_inv := reflectVec_invol he
  right_inv := reflectVec_invol he
  norm_map' := reflectVec_norm he

private lemma reflect_eq_add {N : ℕ} (e : ℝ^[N]) (lam : ℝ) (x : ℝ^[N]) :
    reflect e lam x = reflectVec e x + (2 * lam) • e := by
  dsimp only [reflect, reflectVec]
  rw [mul_sub, sub_smul]
  abel

private def reflectAIE {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) (lam : ℝ) : ℝ^[N] ≃ᵃⁱ[ℝ] ℝ^[N] :=
  AffineIsometryEquiv.mk' (reflect e lam) (reflectLIE e he) 0 fun x ↦ by
    have h0 : reflect e lam 0 = (2 * lam) • e := by simp [reflect]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, h0]
    exact reflect_eq_add e lam x

private lemma reflect_invol {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) (x : ℝ^[N]) :
    reflect e lam (reflect e lam x) = x := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflect]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one, add_assoc, ← add_smul]
  have : 2 * (lam - ⟪x, e⟫_ℝ) + 2 * (lam - (⟪x, e⟫_ℝ + 2 * (lam - ⟪x, e⟫_ℝ))) = 0 := by ring
  rw [this, zero_smul, add_zero]

private lemma inner_reflect {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) (x : ℝ^[N]) :
    ⟪reflect e lam x, e⟫_ℝ = 2 * lam - ⟪x, e⟫_ℝ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflect]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one]; ring

private lemma reflect_eq_self_of_inner {N : ℕ} {e : ℝ^[N]} {lam : ℝ} {x : ℝ^[N]}
    (hx : ⟪x, e⟫_ℝ = lam) : reflect e lam x = x := by
  simp [reflect, hx]

private lemma norm_reflect_ge' {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) (x : ℝ^[N]) :
    ‖x‖ - 2 * |lam| ≤ ‖reflect e lam x‖ := by
  have h1 : reflectVec e x = reflect e lam x - (2 * lam) • e :=
    eq_sub_of_add_eq (reflect_eq_add e lam x).symm
  have htri : ‖reflectVec e x‖ ≤ ‖reflect e lam x‖ + ‖(2 * lam) • e‖ := by
    rw [h1]; exact norm_sub_le _ _
  rw [reflectVec_norm he, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos zero_lt_two] at htri
  linarith

private lemma contDiff_reflect {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) :
    ContDiff ℝ 2 (reflect e lam) := by
  have heq : reflect e lam = fun x ↦ (reflectLIE e he).toContinuousLinearMap x + (2 * lam) • e :=
    funext fun x ↦ reflect_eq_add e lam x
  rw [heq]
  exact (reflectLIE e he).toContinuousLinearMap.contDiff.add contDiff_const

private lemma laplacian_comp_reflect {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    (g : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    Δ (fun z ↦ g (reflect e lam z)) x = Δ g (reflect e lam x) := by
  have h := congrFun (laplacian_comp_affineIsometryEquiv_right (reflectAIE e he lam) g) x
  change Δ (g ∘ reflect e lam) x = (Δ g ∘ reflect e lam) x
  simpa only [reflectAIE, AffineIsometryEquiv.coe_mk'] using h

private lemma fderiv_comp_reflect_apply {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {g : ℝ^[N] → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ^[N]) :
    fderiv ℝ (fun z ↦ g (reflect e lam z)) x e = - fderiv ℝ g (reflect e lam x) e := by
  have hlin : HasFDerivAt (reflect e lam) (reflectLIE e he).toContinuousLinearMap x := by
    have heq : reflect e lam = fun z ↦ (reflectLIE e he).toContinuousLinearMap z + (2 * lam) • e :=
      funext fun z ↦ reflect_eq_add e lam z
    rw [heq]
    exact (reflectLIE e he).toContinuousLinearMap.hasFDerivAt.add_const ((2 * lam) • e)
  have hcomp := (hg.differentiable (by norm_num) (reflect e lam x)).hasFDerivAt.comp x hlin
  change fderiv ℝ (g ∘ reflect e lam) x e = - fderiv ℝ g (reflect e lam x) e
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hre : (reflectLIE e he).toContinuousLinearMap e = -e := by
    change reflectVec e e = -e
    dsimp only [reflectVec]
    rw [real_inner_self_eq_norm_sq, he, one_pow, mul_one, two_smul, sub_add_eq_sub_sub,
      sub_self, zero_sub]
  rw [hre, map_neg]

private lemma rpow_sub_le_mul {p a b : ℝ} (hp2 : 2 < p) (ha : 0 < a) (hab : a < b) :
    b ^ (p - 1) - a ^ (p - 1) ≤ (p - 1) * b ^ (p - 2) * (b - a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Icc a b) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have hder : ∀ t ∈ Ioo a b, HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t :=
    fun t ht ↦ by
      have ht0 : 0 < t := ha.trans ht.1
      have h := (hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht0.ne')
      refine h.congr_deriv ?_
      dsimp only [id_eq]; rw [show p - 1 - 1 = p - 2 by ring]; ring
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p - 1))
    (fun t ↦ (p - 1) * t ^ (p - 2)) hab hcont hder
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : b ^ (p - 1) - a ^ (p - 1) = (p - 1) * ξ ^ (p - 2) * (b - a) := by
    rw [eq_div_iff hba.ne'] at hmv; linarith
  rw [heq]
  have hpow : ξ ^ (p - 2) ≤ b ^ (p - 2) :=
    Real.rpow_le_rpow (ha.trans hξ.1).le hξ.2.le (by linarith)
  have hp1 : 0 ≤ p - 1 := by linarith
  gcongr

private lemma movingPlanes_direction {N : ℕ} {p : ℝ} (hp2 : 2 < p) {g : ℝ^[N] → ℝ}
    (hg_cd : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hg_pde : ∀ x : ℝ^[N], -Δ g x + g x = (g x) ^ (p - 1))
    (hg_lim : Tendsto g (cocompact ℝ^[N]) (𝓝 0))
    {e : ℝ^[N]} (he : ‖e‖ = 1) :
    ∃ lam₀ : ℝ,
      (∀ x : ℝ^[N], g (reflect e lam₀ x) = g x) ∧
      (∀ x : ℝ^[N], lam₀ < ⟪x, e⟫_ℝ → fderiv ℝ g x e < 0) ∧
      (∀ x : ℝ^[N], ⟪x, e⟫_ℝ < lam₀ → 0 < fderiv ℝ g x e) := by
  let w : ℝ → ℝ^[N] → ℝ := fun lam x ↦ g (reflect e lam x) - g x
  let Hset : ℝ → Set ℝ^[N] := fun lam ↦ {x : ℝ^[N] | lam < ⟪x, e⟫_ℝ}
  have hw_cd : ∀ lam, ContDiff ℝ 2 (w lam) := fun lam ↦
    (hg_cd.comp (contDiff_reflect he lam)).sub hg_cd
  have hw_lap : ∀ lam x, Δ (w lam) x =
      w lam x - ((g (reflect e lam x)) ^ (p - 1) - (g x) ^ (p - 1)) := fun lam x ↦ by
    have h1 : ContDiffAt ℝ 2 (fun z ↦ g (reflect e lam z)) x :=
      (hg_cd.comp (contDiff_reflect he lam)).contDiffAt
    rw [show w lam = (fun z ↦ g (reflect e lam z)) - g from rfl,
      h1.laplacian_sub hg_cd.contDiffAt, laplacian_comp_reflect he lam g x]
    dsimp only [Pi.sub_apply]
    linarith [hg_pde (reflect e lam x), hg_pde x]
  have hw_lim : ∀ lam, Tendsto (w lam) (cocompact ℝ^[N]) (𝓝 0) := fun lam ↦ by
    have h1 : Tendsto (fun x ↦ g (reflect e lam x)) (cocompact ℝ^[N]) (𝓝 0) := by
      refine hg_lim.comp ?_
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have hnorm0 : Tendsto (fun x : ℝ^[N] ↦ ‖x‖) (Bornology.cobounded ℝ^[N]) atTop :=
        tendsto_norm_cobounded_atTop
      have hnorm : Tendsto (fun x : ℝ^[N] ↦ ‖x‖ - 2 * |lam|) (Bornology.cobounded ℝ^[N]) atTop := by
        simpa only [sub_eq_add_neg] using
          hnorm0.atTop_add (tendsto_const_nhds (x := -(2 * |lam|)))
      exact tendsto_atTop_mono (norm_reflect_ge' he lam) hnorm
    simpa only [sub_self] using h1.sub hg_lim
  -- Radius R₀ beyond which (p - 1) * g(x)^(p-2) < 1
  obtain ⟨R₀, hR₀_pos, hR₀⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : ℝ^[N], R₀ ≤ ‖x‖ →
      (p - 1) * (g x) ^ (p - 2) < 1 := by
    have hpow0 : Tendsto (fun x : ℝ^[N] ↦ (p - 1) * (g x) ^ (p - 2)) (cocompact ℝ^[N]) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (p - 1) * t ^ (p - 2)) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
      change Tendsto ((fun t : ℝ ↦ (p - 1) * t ^ (p - 2)) ∘ g) (cocompact ℝ^[N]) (𝓝 0)
      simpa only [Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero] using
        (hc.tendsto 0).comp hg_lim
    have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hpow0).eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    exact ⟨max R 1 + 1, by positivity, fun x hx ↦ hR (le_trans (le_max_left R 1) (by linarith))⟩
  -- Key interior minimum property: if w lam < 0 somewhere on Hset lam, it has an interior minimizer
  -- inside ball 0 R₀ with vanishing e-derivative.
  have hneg_min' : ∀ lam : ℝ, (∃ x ∈ Hset lam, w lam x < 0) →
      ∃ y ∈ Hset lam, w lam y < 0 ∧ ‖y‖ < R₀ ∧ fderiv ℝ (w lam) y e = 0 := by
    rintro lam ⟨x₁, hx₁_mem, hx₁_neg⟩
    let ε : ℝ := -(w lam x₁) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hw_lim lam).eventually
      (Metric.ball_mem_nhds (0 : ℝ) hε)
    obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    let R : ℝ := max (R1 + 1) (‖x₁‖ + 1)
    let K : Set ℝ^[N] := closedBall 0 R ∩ {x : ℝ^[N] | lam ≤ ⟪x, e⟫_ℝ}
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℝ^[N]) R).inter_right
        (isClosed_le continuous_const (continuous_id.inner continuous_const))
    have hx₁K : x₁ ∈ K :=
      ⟨mem_closedBall_zero_iff.mpr (le_trans (by linarith) (le_max_right _ _)),
        show lam ≤ ⟪x₁, e⟫_ℝ from le_of_lt hx₁_mem⟩
    obtain ⟨y, hyK, hy_min⟩ := hK_comp.exists_isMinOn ⟨x₁, hx₁K⟩ (hw_cd lam).continuous.continuousOn
    have hwy_le : w lam y ≤ w lam x₁ := hy_min hx₁K
    have hwy_neg : w lam y < 0 := hwy_le.trans_lt hx₁_neg
    have hy_norm_lt : ‖y‖ < R := by
      by_contra hge; push Not at hge
      have hlt : R1 < ‖y‖ := lt_of_lt_of_le (by linarith [le_max_left (R1 + 1) (‖x₁‖ + 1)]) hge
      have h1 : |w lam y| < ε := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hR1 hlt.le
      have : -ε < w lam y := (abs_lt.mp h1).1
      dsimp only [ε] at this; linarith
    have hy_mem : y ∈ Hset lam := by
      rcases eq_or_lt_of_le (show lam ≤ ⟪y, e⟫_ℝ from hyK.2) with hEq | hlt
      · exfalso; have : w lam y = 0 := by simp [w, reflect_eq_self_of_inner hEq.symm]
        linarith
      · exact hlt
    have hU_open : IsOpen (ball (0 : ℝ^[N]) R ∩ Hset lam) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hy_locMin : IsLocalMin (w lam) y := by
      refine Filter.eventually_of_mem
        (hU_open.mem_nhds ⟨mem_ball_zero_iff.mpr hy_norm_lt, hy_mem⟩) fun z hz ↦ ?_
      exact hy_min ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz.1).le,
        show lam ≤ ⟪z, e⟫_ℝ from le_of_lt hz.2⟩
    have hy_fderiv : fderiv ℝ (w lam) y e = 0 := by
      rw [hy_locMin.fderiv_eq_zero, zero_apply]
    have hy_lt_R₀ : ‖y‖ < R₀ := by
      by_contra hge; push Not at hge
      have hlap_nn : 0 ≤ Δ (w lam) y :=
        laplacian_nonneg_of_isLocalMin (hw_cd lam).contDiffAt hy_locMin
      have hlt_g : g (reflect e lam y) < g y := sub_neg.mp hwy_neg
      have hmvt := rpow_sub_le_mul hp2 (hg_pos (reflect e lam y)) hlt_g
      have hlap_le : Δ (w lam) y ≤ (1 - (p - 1) * (g y) ^ (p - 2)) * w lam y := by
        rw [hw_lap lam y]
        dsimp only [w] at hmvt ⊢
        linarith
      have hcoef : 0 < 1 - (p - 1) * (g y) ^ (p - 2) := sub_pos.mpr (hR₀ y hge)
      nlinarith
    exact ⟨y, hy_mem, hwy_neg, hy_lt_R₀, hy_fderiv⟩
  -- Strong minimum principle + Hopf dichotomy on Hset lam whenever w lam ≥ 0 on Hset lam
  have hdichot : ∀ lam : ℝ, (∀ x ∈ Hset lam, 0 ≤ w lam x) →
      (∀ x : ℝ^[N], g (reflect e lam x) = g x) ∨
      ((∀ x ∈ Hset lam, 0 < w lam x) ∧ ∀ x₀ : ℝ^[N], ⟪x₀, e⟫_ℝ = lam → fderiv ℝ g x₀ e < 0) := by
    intro lam hnn
    have hH_open : IsOpen (Hset lam) :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hH_conn : IsPreconnected (Hset lam) := by
      have hH_eq : Hset lam = {x : ℝ^[N] | lam < (InnerProductSpace.toDual ℝ ℝ^[N] e) x} := by
        ext x; simp [Hset, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [hH_eq]
      exact (convex_halfSpace_gt (InnerProductSpace.toDual ℝ ℝ^[N] e).isLinear lam).isPreconnected
    have hsuper : ∀ x ∈ Hset lam, Δ (w lam) x + fderiv ℝ (w lam) x 0 ≤ (1 : ℝ) * w lam x := by
      intro x hx
      simp only [map_zero, add_zero, one_mul]
      rw [hw_lap lam x]
      have hge : g x ≤ g (reflect e lam x) := sub_nonneg.mp (hnn x hx)
      have hpow : (g x) ^ (p - 1) ≤ (g (reflect e lam x)) ^ (p - 1) :=
        Real.rpow_le_rpow (hg_pos x).le hge (by linarith)
      linarith
    by_cases hzero : ∃ a ∈ Hset lam, w lam a = 0
    · left
      obtain ⟨a, ha_mem, ha0⟩ := hzero
      have hconst := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        (u := w lam) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ (1 : ℝ))
        hH_open ha_mem hH_conn (fun x _ ↦ (hw_cd lam).contDiffAt)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ isBoundedUnder_const)
        (fun _ _ ↦ isBoundedUnder_const) hsuper ha0.le (fun x hx ↦ ha0 ▸ hnn x hx)
      intro x
      rcases lt_trichotomy lam ⟪x, e⟫_ℝ with hgt | hEq | hlt
      · have := hconst hgt; simp only [Function.const_apply, ha0] at this
        exact sub_eq_zero.mp this
      · exact congrArg g (reflect_eq_self_of_inner hEq.symm)
      · have href : reflect e lam x ∈ Hset lam := by
          change lam < ⟪reflect e lam x, e⟫_ℝ; rw [inner_reflect he]; linarith
        have := hconst href; simp only [Function.const_apply, ha0, w, reflect_invol he] at this
        exact (sub_eq_zero.mp this).symm
    · right
      have hpos : ∀ x ∈ Hset lam, 0 < w lam x := fun x hx ↦
        lt_of_le_of_ne (hnn x hx) fun h0 ↦ hzero ⟨x, hx, h0.symm⟩
      refine ⟨hpos, fun x₀ hx₀ ↦ ?_⟩
      let y0 : ℝ^[N] := x₀ + e
      have hball_sub : ball y0 1 ⊆ Hset lam := fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz
        have hcs : ⟪y0 - z, e⟫_ℝ ≤ ‖y0 - z‖ * ‖e‖ := real_inner_le_norm _ _
        rw [he, mul_one, norm_sub_rev] at hcs
        have hy0e : ⟪y0, e⟫_ℝ = lam + 1 := by
          dsimp only [y0]
          rw [inner_add_left, hx₀, real_inner_self_eq_norm_sq, he, one_pow]
        rw [inner_sub_left] at hcs
        change lam < ⟪z, e⟫_ℝ; linarith
      have hsphere_ge : ∀ z ∈ sphere y0 1, 0 ≤ w lam z := fun z hz ↦ by
        rw [mem_sphere, dist_eq_norm] at hz
        have hcs : ⟪y0 - z, e⟫_ℝ ≤ ‖y0 - z‖ * ‖e‖ := real_inner_le_norm _ _
        rw [he, mul_one, norm_sub_rev, hz] at hcs
        have hy0e : ⟪y0, e⟫_ℝ = lam + 1 := by
          dsimp only [y0]
          rw [inner_add_left, hx₀, real_inner_self_eq_norm_sq, he, one_pow]
        rw [inner_sub_left] at hcs
        rcases eq_or_lt_of_le (show lam ≤ ⟪z, e⟫_ℝ by linarith) with hEq | hlt
        · simp [w, reflect_eq_self_of_inner hEq.symm]
        · exact hnn z hlt
      have hx₀_eq : y0 + (1 : ℝ) • (-e) = x₀ := by
        dsimp only [y0]; rw [one_smul, add_neg_cancel_right]
      have hwx₀ : w lam x₀ = 0 := by simp [w, reflect_eq_self_of_inner hx₀]
      have hhopf := fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball_of_ge_sphere
        (u := w lam) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ (1 : ℝ))
        (y := y0) (e := -e) (R := 1) (β := 0) (γ := 1)
        zero_lt_one (by rw [norm_neg, he])
        (hw_cd lam).continuous.continuousOn (fun z _ ↦ (hw_cd lam).contDiffAt)
        ((hw_cd lam).differentiable (by norm_num) _)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
        (fun z hz ↦ hsuper z (hball_sub hz))
        (by rw [hx₀_eq, hwx₀])
        (fun z hz ↦ by rw [hx₀_eq, hwx₀]; exact hpos z (hball_sub hz))
        (fun z hz ↦ by rw [hx₀_eq, hwx₀]; exact hsphere_ge z hz)
      rw [hx₀_eq, map_neg] at hhopf
      have hfd_w : fderiv ℝ (w lam) x₀ e = -2 * fderiv ℝ g x₀ e := by
        have h1 : fderiv ℝ (w lam) x₀ =
            fderiv ℝ (fun z ↦ g (reflect e lam z)) x₀ - fderiv ℝ g x₀ :=
          fderiv_sub ((hg_cd.comp (contDiff_reflect he lam)).differentiable (by norm_num) x₀)
            (hg_cd.differentiable (by norm_num) x₀)
        rw [h1, sub_apply, fderiv_comp_reflect_apply he lam hg_cd x₀,
          reflect_eq_self_of_inner hx₀]
        ring
      linarith
  -- Set of valid planes Λ
  let Λ : Set ℝ := {μ : ℝ | ∀ lam ≥ μ, ∀ x ∈ Hset lam, 0 ≤ w lam x}
  have hR₀_mem : R₀ ∈ Λ := by
    intro lam hlam x hx
    by_contra hneg; push Not at hneg
    obtain ⟨y, hy_mem, _, hy_lt, _⟩ := hneg_min' lam ⟨x, hx, hneg⟩
    have hcs : ⟪y, e⟫_ℝ ≤ ‖y‖ * ‖e‖ := real_inner_le_norm y e
    rw [he, mul_one] at hcs
    have : lam < ⟪y, e⟫_ℝ := hy_mem
    linarith
  have hΛ_bdd : BddBelow Λ := by
    have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hg_lim).eventually
      (Iio_mem_nhds (hg_pos 0))
    obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    refine ⟨-(max R1 1) / 2 - 1, fun μ hμ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have h0_mem : (0 : ℝ^[N]) ∈ Hset μ := by
      change μ < ⟪(0 : ℝ^[N]), e⟫_ℝ; rw [inner_zero_left]
      have : 0 < max R1 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith
    have hnorm0 : R1 < ‖reflect e μ 0‖ := by
      have : reflect e μ 0 = (2 * μ) • e := by simp [reflect]
      rw [this, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      have hneg : μ < 0 := by
        have : 0 < max R1 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith
      rw [abs_of_neg hneg]
      linarith [le_max_left R1 1]
    have hg_lt : g (reflect e μ 0) < g 0 := hR1 hnorm0.le
    have hnn := hμ μ le_rfl 0 h0_mem
    dsimp only [w] at hnn; linarith
  let lam₀ : ℝ := sInf Λ
  -- w lam₀ ≥ 0 on Hset lam₀ by continuity in lam
  have hlam₀_nn : ∀ x ∈ Hset lam₀, 0 ≤ w lam₀ x := fun x hx ↦ by
    have hcont_lam : Continuous (fun lam : ℝ ↦ w lam x) := by
      have href_cont : Continuous (fun lam : ℝ ↦ reflect e lam x) :=
        continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul
          continuous_const)
      exact (hg_cd.continuous.comp href_cont).sub continuous_const
    have hseq : ∀ n : ℕ, ∃ μ ∈ Λ, μ < lam₀ + 1 / (n + 1 : ℝ) ∧ μ < ⟪x, e⟫_ℝ := fun n ↦ by
      have hpos : 0 < min (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - lam₀) :=
        lt_min (div_pos zero_lt_one (Nat.cast_add_one_pos n)) (sub_pos.mpr hx)
      obtain ⟨μ, hμΛ, hμlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ (lt_add_of_pos_right lam₀ hpos)
      exact ⟨μ, hμΛ, by linarith [min_le_left (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - lam₀)],
        by linarith [min_le_right (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - lam₀)]⟩
    let μs : ℕ → ℝ := fun n ↦ (hseq n).choose
    have hμ_tendsto : Tendsto μs atTop (𝓝 lam₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := lam₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ csInf_le hΛ_bdd (hseq n).choose_spec.1)
        (fun n ↦ (hseq n).choose_spec.2.1.le)
    exact ge_of_tendsto ((hcont_lam.tendsto lam₀).comp hμ_tendsto)
      (Eventually.of_forall fun n ↦ (hseq n).choose_spec.1 (μs n) le_rfl x
        (hseq n).choose_spec.2.2)
  -- Reflection symmetry at lam₀: rule out the strict-positivity branch of hdichot
  have hsymm : ∀ x : ℝ^[N], g (reflect e lam₀ x) = g x := by
    rcases hdichot lam₀ hlam₀_nn with hsym | ⟨hpos, hhopf⟩
    · exact hsym
    · exfalso
      have hfail : ∀ k : ℕ, ∃ μ : ℝ, lam₀ - 1 / (k + 1 : ℝ) ≤ μ ∧ μ < lam₀ ∧
          ∃ x ∈ Hset μ, w μ x < 0 := fun k ↦ by
        have hnot : lam₀ - 1 / (k + 1 : ℝ) ∉ Λ := fun hmem ↦ by
          have := csInf_le hΛ_bdd hmem
          have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
          linarith
        simp only [Λ, mem_ofPred_eq, not_forall, not_le] at hnot
        obtain ⟨μ, hμge, x, hx, hneg⟩ := hnot
        have hμlt : μ < lam₀ := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · linarith [hlam₀_nn x hx]
          · obtain ⟨ν, hνΛ, hνlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ hgt
            linarith [hνΛ μ hνlt.le x hx]
        exact ⟨μ, hμge, hμlt, x, hx, hneg⟩
      let μk : ℕ → ℝ := fun k ↦ (hfail k).choose
      have hμ_lim : Tendsto μk atTop (𝓝 lam₀) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using
            (tendsto_const_nhds (x := lam₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
          tendsto_const_nhds
          (fun k ↦ (hfail k).choose_spec.1)
          (fun k ↦ (hfail k).choose_spec.2.1.le)
      have hy_ex : ∀ k : ℕ, ∃ y ∈ Hset (μk k), w (μk k) y < 0 ∧ ‖y‖ < R₀ ∧
          fderiv ℝ (w (μk k)) y e = 0 := fun k ↦ hneg_min' (μk k) (hfail k).choose_spec.2.2
      let yk : ℕ → ℝ^[N] := fun k ↦ (hy_ex k).choose
      obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ :=
        (isCompact_closedBall (0 : ℝ^[N]) R₀).tendsto_subseq
          (fun k ↦ mem_closedBall_zero_iff.mpr (hy_ex k).choose_spec.2.2.1.le)
      have hμφ_lim : Tendsto (μk ∘ φ) atTop (𝓝 lam₀) := hμ_lim.comp hφ_mono.tendsto_atTop
      have hinner_ge : lam₀ ≤ ⟪yStar, e⟫_ℝ :=
        le_of_tendsto_of_tendsto hμφ_lim
          ((continuous_id.inner continuous_const).tendsto yStar |>.comp hy_lim)
          (Eventually.of_forall fun k ↦ (hy_ex (φ k)).choose_spec.1.le)
      have href_lim : Tendsto (fun k ↦ reflect e (μk (φ k)) (yk (φ k))) atTop
          (𝓝 (reflect e lam₀ yStar)) := by
        dsimp only [reflect]
        have h1 : Tendsto (fun k ↦ ⟪yk (φ k), e⟫_ℝ) atTop (𝓝 ⟪yStar, e⟫_ℝ) :=
          ((continuous_id.inner continuous_const).tendsto yStar).comp hy_lim
        exact hy_lim.add (((tendsto_const_nhds.mul (hμφ_lim.sub h1))).smul tendsto_const_nhds)
      have hw_lim_y : Tendsto (fun k ↦ w (μk (φ k)) (yk (φ k))) atTop (𝓝 (w lam₀ yStar)) :=
        ((hg_cd.continuous.tendsto _).comp href_lim).sub ((hg_cd.continuous.tendsto _).comp hy_lim)
      have hw_le0 : w lam₀ yStar ≤ 0 :=
        le_of_tendsto hw_lim_y (Eventually.of_forall fun k ↦ (hy_ex (φ k)).choose_spec.2.1.le)
      rcases eq_or_lt_of_le hinner_ge with hEq | hgt
      · have hfd_cont : Continuous (fun z : ℝ^[N] ↦ fderiv ℝ g z e) :=
          ((hg_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        have hfd_lim : Tendsto (fun k ↦ -fderiv ℝ g (reflect e (μk (φ k)) (yk (φ k))) e -
            fderiv ℝ g (yk (φ k)) e) atTop
            (𝓝 (-fderiv ℝ g (reflect e lam₀ yStar) e - fderiv ℝ g yStar e)) :=
          (((hfd_cont.tendsto _).comp href_lim).neg).sub ((hfd_cont.tendsto _).comp hy_lim)
        have hfd_zero : ∀ k : ℕ, -fderiv ℝ g (reflect e (μk (φ k)) (yk (φ k))) e -
            fderiv ℝ g (yk (φ k)) e = 0 := fun k ↦ by
          have h0 := (hy_ex (φ k)).choose_spec.2.2.2
          have hsub : fderiv ℝ (w (μk (φ k))) (yk (φ k)) =
              fderiv ℝ (fun z ↦ g (reflect e (μk (φ k)) z)) (yk (φ k)) -
                fderiv ℝ g (yk (φ k)) :=
            fderiv_sub ((hg_cd.comp (contDiff_reflect he _)).differentiable (by norm_num) _)
              (hg_cd.differentiable (by norm_num) _)
          rw [hsub, sub_apply, fderiv_comp_reflect_apply he _ hg_cd _] at h0
          exact h0
        have hlim0 : -fderiv ℝ g (reflect e lam₀ yStar) e - fderiv ℝ g yStar e = 0 :=
          tendsto_nhds_unique hfd_lim (tendsto_const_nhds.congr fun k ↦ (hfd_zero k).symm)
        rw [reflect_eq_self_of_inner hEq.symm] at hlim0
        linarith [hhopf yStar hEq.symm]
      · linarith [hpos yStar hgt]
  -- Strict monotonicity for lam > lam₀ and lam < lam₀
  have hgt_neg : ∀ x : ℝ^[N], lam₀ < ⟪x, e⟫_ℝ → fderiv ℝ g x e < 0 := fun x hx ↦ by
    let lam : ℝ := ⟪x, e⟫_ℝ
    have hlam_gt : lam₀ < lam := hx
    obtain ⟨ν, hνΛ, hνlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ hlam_gt
    have hnn_lam : ∀ z ∈ Hset lam, 0 ≤ w lam z := hνΛ lam hνlt.le
    rcases hdichot lam hnn_lam with hsym_lam | ⟨_, hhopf_lam⟩
    · exfalso
      let d : ℝ := 2 * (lam - lam₀)
      have hd_pos : 0 < d := by dsimp only [d]; linarith
      have hshift : ∀ z : ℝ^[N], g (z + d • e) = g z := fun z ↦ by
        have hcomp : reflect e lam (reflect e lam₀ z) = z + d • e := by
          dsimp only [reflect, d]
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, add_assoc, ← add_smul]
          congr 2; ring
        rw [← hcomp, hsym_lam, hsymm]
      have hper : ∀ k : ℕ, g ((k : ℝ) • (d • e)) = g 0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, hshift, ih]
      have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hg_lim).eventually
        (Iio_mem_nhds (hg_pos 0))
      obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
      obtain ⟨k, hk⟩ := exists_nat_gt (max R 0 / d)
      have hnorm_k : R < ‖(k : ℝ) • (d • e)‖ := by
        rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hd_pos]
        have := (div_lt_iff₀ hd_pos).mp hk
        linarith [le_max_left R 0]
      linarith [hR hnorm_k.le, hper k]
    · exact hhopf_lam x rfl
  refine ⟨lam₀, hsymm, hgt_neg, fun x hx ↦ ?_⟩
  have h1 : fderiv ℝ (fun z ↦ g (reflect e lam₀ z)) x e = fderiv ℝ g x e := by
    rw [show (fun z ↦ g (reflect e lam₀ z)) = g from funext hsymm]
  rw [fderiv_comp_reflect_apply he lam₀ hg_cd x] at h1
  have href_gt : lam₀ < ⟪reflect e lam₀ x, e⟫_ℝ := by rw [inner_reflect he]; linarith
  linarith [hgt_neg (reflect e lam₀ x) href_gt]

/-- **Radial symmetry and strict radial decrease (Gidas--Ni--Nirenberg moving planes)** for every
positive decaying $C^2$ solution of $-\Delta g + g = g^{p-1}$ on $\mathbb{R}^N$ ($N \ge 2$). -/
theorem kwong_movingPlanes_radial {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp2 : 2 < p)
    {g : ℝ^[N] → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hg_pde : ∀ x : ℝ^[N], -Δ g x + g x = (g x) ^ (p - 1))
    (hg_lim : Tendsto g (cocompact ℝ^[N]) (𝓝 0))
    {C_exp : ℝ} (hC_exp : 0 < C_exp)
    (hg_exp : ∀ x : ℝ^[N], g x ≤ C_exp * Real.exp (-(1 / 2) * ‖x‖)) :
    ∃ (y : ℝ^[N]) (u : ℝ → ℝ),
      ContDiff ℝ 2 u ∧
      (∀ r : ℝ, 0 ≤ r → 0 < u r) ∧
      StrictAntiOn u (Ici 0) ∧
      (∀ x : ℝ^[N], g x = u ‖x - y‖) ∧
      deriv u 0 = 0 ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv u) r + ((N : ℝ) - 1) * deriv u r / r - u r + (u r) ^ (p - 1) = 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
        u r ≤ C * Real.exp (-(1 / 2) * r) ∧ |deriv u r| ≤ C * Real.exp (-(1 / 2) * r)) := by
  -- Global maximum y of g
  obtain ⟨y, hy_max⟩ : ∃ y : ℝ^[N], ∀ x : ℝ^[N], g x ≤ g y := by
    have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hg_lim).eventually (Iio_mem_nhds (hg_pos 0))
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : ℝ^[N]) (max R 1)).exists_isMaxOn
      (nonempty_closedBall.mpr (by positivity)) hg_cd.continuous.continuousOn
    refine ⟨y, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ max R 1
    · exact hy (mem_closedBall_zero_iff.mpr hx)
    · push Not at hx
      exact (hR (le_trans (le_max_left R 1) hx.le)).le.trans
        (hy (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)))
  have hy_fderiv : fderiv ℝ g y = 0 := IsLocalMax.fderiv_eq_zero (Eventually.of_forall hy_max)
  -- Center shifted solution h x := g (x + y)
  let h : ℝ^[N] → ℝ := fun x ↦ g (x + y)
  have hh_symm : ∀ e : ℝ^[N], ‖e‖ = 1 →
      (∀ x : ℝ^[N], h (reflectVec e x) = h x) ∧
      (∀ x : ℝ^[N], 0 < ⟪x, e⟫_ℝ → fderiv ℝ g (x + y) e < 0) := fun e he ↦ by
    obtain ⟨lam₀, hsym, hneg, hpos⟩ := movingPlanes_direction hp2 hg_cd hg_pos hg_pde hg_lim he
    have hlam_eq : lam₀ = ⟪y, e⟫_ℝ := by
      rcases lt_trichotomy lam₀ ⟪y, e⟫_ℝ with hlt | hEq | hgt
      · exfalso; have := hneg y hlt; rw [hy_fderiv, zero_apply] at this
        exact lt_irrefl 0 this
      · exact hEq
      · exfalso; have := hpos y hgt; rw [hy_fderiv, zero_apply] at this
        exact lt_irrefl 0 this
    refine ⟨fun x ↦ ?_, fun x hx ↦ hneg (x + y) (by rw [inner_add_left, hlam_eq]; linarith)⟩
    have h1 : reflectVec e x + y = reflect e lam₀ (x + y) := by
      rw [hlam_eq]; dsimp only [reflectVec, reflect]
      rw [inner_add_left, sub_add_cancel_right, mul_neg, neg_smul, sub_eq_add_neg, add_right_comm]
    dsimp only [h]; rw [h1, hsym]
  -- Radial symmetry of h: ‖x₁‖ = ‖x₂‖ → h x₁ = h x₂
  have hh_radial : ∀ x₁ x₂ : ℝ^[N], ‖x₁‖ = ‖x₂‖ → h x₁ = h x₂ := fun x₁ x₂ hnorm ↦ by
    by_cases heq : x₁ = x₂
    · rw [heq]
    · have hne : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      let e : ℝ^[N] := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
      have he : ‖e‖ = 1 := by
        dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
          (norm_pos_iff.mpr (sub_ne_zero.mpr heq))), inv_mul_cancel₀ hne]
      have href : reflectVec e x₁ = x₂ := by
        have h2in : 2 * ⟪x₁, x₁ - x₂⟫_ℝ = ‖x₁ - x₂‖ ^ 2 := by
          have h1 := norm_sub_sq_real x₁ x₂
          have h2 : ⟪x₁, x₁ - x₂⟫_ℝ = ‖x₁‖ ^ 2 - ⟪x₁, x₂⟫_ℝ := by
            rw [inner_sub_right, real_inner_self_eq_norm_sq]
          rw [hnorm] at h1 h2; linarith
        dsimp only [reflectVec, e]
        rw [real_inner_smul_right, smul_smul,
          show 2 * (‖x₁ - x₂‖⁻¹ * ⟪x₁, x₁ - x₂⟫_ℝ) * ‖x₁ - x₂‖⁻¹ =
            (2 * ⟪x₁, x₁ - x₂⟫_ℝ) * (‖x₁ - x₂‖⁻¹ * ‖x₁ - x₂‖⁻¹) by ring,
          h2in, show ‖x₁ - x₂‖ ^ 2 * (‖x₁ - x₂‖⁻¹ * ‖x₁ - x₂‖⁻¹) = 1 by field_simp [hne],
          one_smul, sub_sub_cancel]
      rw [← href, (hh_symm e he).1]
  let e0 : ℝ^[N] := EuclideanSpace.basisFun (Fin N) ℝ ⟨0, by omega⟩
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let u : ℝ → ℝ := fun r ↦ h (r • e0)
  have hlin : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s • e0) e0 r := fun r ↦
    ((hasDerivAt_id r).smul_const e0).congr_deriv (one_smul ℝ e0)
  have hu_cd : ContDiff ℝ 2 u :=
    (hg_cd.comp (contDiff_id.add contDiff_const)).comp (contDiff_id.smul contDiff_const)
  have hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < u r := fun r _ ↦ hg_pos _
  have hu_rep : ∀ x : ℝ^[N], g x = u ‖x - y‖ := fun x ↦ by
    have hnorm : ‖x - y‖ = ‖‖x - y‖ • e0‖ := by
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1 := hh_radial (x - y) (‖x - y‖ • e0) hnorm
    simpa only [h, sub_add_cancel] using h1
  have hu_deriv : ∀ r : ℝ, deriv u r = fderiv ℝ g (r • e0 + y) e0 := fun r ↦ by
    have h1 : HasFDerivAt h (fderiv ℝ g (r • e0 + y)) (r • e0) := by
      have hadd : HasFDerivAt (fun z : ℝ^[N] ↦ z + y) (ContinuousLinearMap.id ℝ ℝ^[N]) (r • e0) :=
        (hasFDerivAt_id (r • e0)).add_const y
      change HasFDerivAt (g ∘ fun z : ℝ^[N] ↦ z + y) (fderiv ℝ g (r • e0 + y)) (r • e0)
      simpa only [ContinuousLinearMap.comp_id] using
        (hg_cd.differentiable (by norm_num) (r • e0 + y)).hasFDerivAt.comp (r • e0) hadd
    exact (h1.comp_hasDerivAt r (hlin r)).deriv
  have hu_d0 : deriv u 0 = 0 := by
    rw [hu_deriv 0, zero_smul, zero_add, hy_fderiv, zero_apply]
  have hu_anti : StrictAntiOn u (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hu_cd.continuous.continuousOn fun r hr ↦ ?_
    have hrpos : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    rw [hu_deriv r]
    refine (hh_symm e0 he0).2 (r • e0) ?_
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he0, one_pow, mul_one]
    exact hrpos
  have hu_ode : ∀ r : ℝ, 0 < r →
      deriv (deriv u) r + ((N : ℝ) - 1) * deriv u r / r - u r + (u r) ^ (p - 1) = 0 := fun r hr ↦ by
    have hh_eq : h = fun z : ℝ^[N] ↦ u ‖z‖ := funext fun z ↦ by
      have := hu_rep (z + y); simpa only [h, add_sub_cancel_right] using this
    have hne : r • e0 ≠ 0 :=
      smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [he0]; exact one_ne_zero))
    have hnr : ‖r • e0‖ = r := by
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have hlap1 : Δ h (r • e0) = deriv (deriv u) r + ((N : ℝ) - 1) * deriv u r / r := by
      rw [hh_eq]
      have hrad := (hu_cd.contDiffAt (x := ‖r • e0‖)).laplacian_comp_norm hne
      simpa only [hnr, finrank_euclideanSpace_fin] using hrad
    have hlap2 : Δ h (r • e0) = Δ g (r • e0 + y) := congrFun (laplacian_comp_add_right g y) (r • e0)
    have hpde := hg_pde (r • e0 + y)
    change -Δ g (r • e0 + y) + u r = (u r) ^ (p - 1) at hpde
    linarith
  -- Exponential decay of u and |deriv u|
  have hu_exp_u : ∀ r : ℝ, 0 ≤ r → u r ≤ (C_exp * Real.exp (‖y‖ / 2)) * Real.exp (-(1 / 2) * r) :=
    fun r hr ↦ by
      have h1 := hg_exp (r • e0 + y)
      have htri : r - ‖y‖ ≤ ‖r • e0 + y‖ := by
        have hnr : ‖r • e0‖ = r := by
          rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
        have := norm_sub_le (r • e0 + y) y
        rw [add_sub_cancel_right, hnr] at this
        linarith
      have hexp : Real.exp (-(1 / 2) * ‖r • e0 + y‖) ≤
          Real.exp (‖y‖ / 2) * Real.exp (-(1 / 2) * r) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc u r = g (r • e0 + y) := rfl
        _ ≤ C_exp * Real.exp (-(1 / 2) * ‖r • e0 + y‖) := h1
        _ ≤ C_exp * (Real.exp (‖y‖ / 2) * Real.exp (-(1 / 2) * r)) := by gcongr
        _ = (C_exp * Real.exp (‖y‖ / 2)) * Real.exp (-(1 / 2) * r) := by ring
  let C1 : ℝ := C_exp * Real.exp (‖y‖ / 2)
  have hC1 : 0 < C1 := by positivity
  -- Find R_dec ≥ 1 such that u r ≤ 1 for all r ≥ R_dec
  obtain ⟨R_dec, hR_dec_ge1, hR_dec⟩ : ∃ R_dec : ℝ, 1 ≤ R_dec ∧ ∀ r ≥ R_dec, u r ≤ 1 := by
    let R : ℝ := max 1 (2 * Real.log (max C1 1))
    refine ⟨R, le_max_left _ _, fun r hr ↦ ?_⟩
    have h1 := hu_exp_u r (le_trans zero_le_one (le_trans (le_max_left _ _) hr))
    have h2 : C1 * Real.exp (-(1 / 2) * r) ≤ 1 := by
      have hle : Real.log (max C1 1) ≤ (1 / 2) * r := by
        linarith [le_max_right 1 (2 * Real.log (max C1 1))]
      have h3 : max C1 1 ≤ Real.exp ((1 / 2) * r) := by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C1 1))]
        exact Real.exp_le_exp.mpr hle
      have h4 : C1 ≤ Real.exp ((1 / 2) * r) := (le_max_left C1 1).trans h3
      calc C1 * Real.exp (-(1 / 2) * r)
          ≤ Real.exp ((1 / 2) * r) * Real.exp (-(1 / 2) * r) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    exact h1.trans h2
  -- On [R_dec, ∞), u'' ≥ 0 so deriv u is monotone increasing
  have hdu_mono : MonotoneOn (deriv u) (Ici R_dec) := by
    have hcd1 : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu_cd).2.2
    refine monotoneOn_of_deriv_nonneg (convex_Ici R_dec) hcd1.continuous.continuousOn
      (fun r _ ↦ (hcd1.differentiable one_ne_zero r).differentiableWithinAt) fun r hr ↦ ?_
    have hr_gt : R_dec < r := by simpa only [interior_Ici, mem_Ioi] using hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR_dec_ge1.trans hr_gt.le)
    have hdu_le0 : deriv u r ≤ 0 := by
      rw [hu_deriv r]
      refine ((hh_symm e0 he0).2 (r • e0) ?_).le
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he0, one_pow, mul_one]
      exact hr_pos
    have hu_le1 : u r ≤ 1 := hR_dec r hr_gt.le
    have hpow_le : (u r) ^ (p - 1) ≤ u r := by
      calc (u r) ^ (p - 1) ≤ (u r) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (hu_pos r hr_pos.le) hu_le1 (by linarith)
        _ = u r := Real.rpow_one _
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hterm : ((N : ℝ) - 1) * deriv u r / r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN1 hdu_le0) hr_pos.le
    linarith [hu_ode r hr_pos]
  -- Bound |deriv u| on [0, R_dec + 1] by compactness
  have hdu_cont : Continuous (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hu_cd).2.2.continuous
  obtain ⟨rM, _, hrM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R_dec + 1)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hdu_cont.abs.continuousOn
  let C : ℝ := max (C1 * Real.exp (1 / 2)) (max |deriv u rM| 1 * Real.exp ((R_dec + 1) / 2))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨y, u, hu_cd, hu_pos, hu_anti, hu_rep, hu_d0, hu_ode, C, hC, fun r hr ↦ ?_⟩
  constructor
  · have hC1_le : C1 ≤ C :=
      (le_mul_of_one_le_right hC1.le (Real.one_le_exp (by norm_num))).trans (le_max_left _ _)
    exact (hu_exp_u r hr).trans (by gcongr)
  · by_cases hbig : R_dec + 1 ≤ r
    · have hr1_ge : R_dec ≤ r - 1 := by linarith
      have hr1_nn : 0 ≤ r - 1 := le_trans (by linarith) hr1_ge
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope u (deriv u) (show r - 1 < r by linarith)
        hu_cd.continuous.continuousOn (fun s _ ↦ (hu_cd.differentiable (by norm_num) s).hasDerivAt)
      have hξ_ge : R_dec ≤ ξ := hr1_ge.trans hξ.1.le
      have hdu_r_le0 : deriv u r ≤ 0 := by
        rw [hu_deriv r]
        exact ((hh_symm e0 he0).2 (r • e0) (by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he0, one_pow, mul_one]
          linarith)).le
      have hdu_le : deriv u ξ ≤ deriv u r := hdu_mono hξ_ge (show R_dec ≤ r by linarith) hξ.2.le
      have hslope : deriv u ξ = u r - u (r - 1) := by
        rw [hmv, show r - (r - 1) = 1 by ring, div_one]
      have habs : |deriv u r| ≤ u (r - 1) := by
        rw [abs_of_nonpos hdu_r_le0]
        linarith [hu_pos r hr]
      have hdecay : u (r - 1) ≤ (C1 * Real.exp (1 / 2)) * Real.exp (-(1 / 2) * r) := by
        have h1 : u (r - 1) ≤ C1 * Real.exp (-(1 / 2) * (r - 1)) := hu_exp_u (r - 1) hr1_nn
        have hexp : Real.exp (-(1 / 2) * (r - 1)) = Real.exp (1 / 2) * Real.exp (-(1 / 2) * r) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp, ← mul_assoc] at h1
        exact h1
      exact habs.trans (hdecay.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.exp_pos _).le))
    · push Not at hbig
      have hbd : |deriv u r| ≤ max |deriv u rM| 1 :=
        (hrM ⟨hr, hbig.le⟩).trans (le_max_left _ _)
      have h1 : (1 : ℝ) ≤ Real.exp ((R_dec + 1) / 2) * Real.exp (-(1 / 2) * r) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hC_ge : max |deriv u rM| 1 * Real.exp ((R_dec + 1) / 2) ≤ C := le_max_right _ _
      calc |deriv u r| ≤ max |deriv u rM| 1 * 1 := by linarith
        _ ≤ max |deriv u rM| 1 * (Real.exp ((R_dec + 1) / 2) * Real.exp (-(1 / 2) * r)) := by
            gcongr
        _ = (max |deriv u rM| 1 * Real.exp ((R_dec + 1) / 2)) * Real.exp (-(1 / 2) * r) := by ring
        _ ≤ C * Real.exp (-(1 / 2) * r) := by gcongr

end MovingPlanes

end TauCeti

end
end
