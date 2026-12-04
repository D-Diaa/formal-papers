module

public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundStateRegularity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Gidas–Ni–Nirenberg Moving-Planes Symmetry for Autonomous Ground States

Every strictly positive $C^2$ decaying solution $g : \mathbb{R}^N \to \mathbb{R}$ ($N \ge 1$,
$p > 2$, $\lambda > 0$) of $-\Delta g + \lambda g = |g|^{p-2} g$ is radially symmetric and strictly
decreasing about a unique global maximizer $y \in \mathbb{R}^N$, with $C^2$ radial profile
$w_{\mathrm{rad}}(r) = g(y + r e_0)$ satisfying $w_{\mathrm{rad}}'(0) = 0$ and the radial ODE
$-w_{\mathrm{rad}}''(r) - \frac{N-1}{r} w_{\mathrm{rad}}'(r) + \lambda w_{\mathrm{rad}}(r) =
w_{\mathrm{rad}}(r)^{p-1}$ for all $r > 0$.

## Main declarations

* `TauCeti.exists_radial_profile_of_c2_pos_sol`: Gidas–Ni–Nirenberg radial symmetry, strict
  monotonicity, $C^2$ regularity, decay, and the radial ODE.
-/

public section
noncomputable section

namespace TauCeti

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient InnerProductSpace Laplacian Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### Hyperplane reflections and elementary inequalities -/

section Reflection

/-- Orthogonal reflection across the hyperplane orthogonal to a unit vector `e`. -/
private def reflectLinear {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) :
    ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] :=
  { toLinearEquiv :=
      { toFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
        invFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
        map_add' := fun x y ↦ by
          rw [inner_add_left, mul_add, add_smul]
          abel
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
          congr 2; ring
        left_inv := fun x ↦ by
          dsimp only
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
            one_pow, mul_one]
          rw [show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
            neg_smul, sub_neg_eq_add, sub_add_cancel]
        right_inv := fun x ↦ by
          dsimp only
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
            one_pow, mul_one]
          rw [show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
            neg_smul, sub_neg_eq_add, sub_add_cancel] }
    norm_map' := fun x ↦ by
      change ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ = ‖x‖
      have hsq : ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one,
          sq_abs]
        ring
      have h1 : 0 ≤ ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ := norm_nonneg _
      have h2 : 0 ≤ ‖x‖ := norm_nonneg _
      nlinarith }

private lemma reflectLinear_apply {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectLinear e he x = x - (2 * ⟪x, e⟫_ℝ) • e := rfl

/-- Affine reflection across the hyperplane `{x | ⟪x, e⟫ = μ}` for a unit vector `e`. -/
private def reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    ℝ^[N] ≃ᵃⁱ[ℝ] ℝ^[N] :=
  (reflectLinear e he).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ ((2 * μ) • e))

private lemma reflectPlane_eq_linear_add {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1)
    (x : ℝ^[N]) :
    reflectPlane e μ he x = (reflectLinear e he).toContinuousLinearMap x + (2 * μ) • e := by
  simp only [reflectPlane, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    vadd_eq_add]
  rfl

private lemma reflectPlane_apply {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1)
    (x : ℝ^[N]) :
    reflectPlane e μ he x = x - (2 * (⟪x, e⟫_ℝ - μ)) • e := by
  rw [reflectPlane_eq_linear_add]
  change (x - (2 * ⟪x, e⟫_ℝ) • e) + (2 * μ) • e = x - (2 * (⟪x, e⟫_ℝ - μ)) • e
  rw [mul_sub, sub_smul]
  abel

private lemma reflectPlane_involutive {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1)
    (x : ℝ^[N]) :
    reflectPlane e μ he (reflectPlane e μ he x) = x := by
  rw [reflectPlane_apply, reflectPlane_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have h : 2 * (⟪x, e⟫_ℝ - 2 * (⟪x, e⟫_ℝ - μ) - μ) =
      -(2 * (⟪x, e⟫_ℝ - μ)) := by ring
  rw [h, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma inner_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1)
    (x : ℝ^[N]) :
    ⟪reflectPlane e μ he x, e⟫_ℝ = 2 * μ - ⟪x, e⟫_ℝ := by
  rw [reflectPlane_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  ring

private lemma reflectPlane_eq_self_of_inner_eq {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1)
    {x : ℝ^[N]} (hx : ⟪x, e⟫_ℝ = μ) : reflectPlane e μ he x = x := by
  rw [reflectPlane_apply, hx, sub_self, mul_zero, zero_smul, sub_zero]

private lemma reflectPlane_comp_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ₁ μ₂ : ℝ)
    (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectPlane e μ₁ he (reflectPlane e μ₂ he x) = x + (2 * (μ₁ - μ₂)) • e := by
  rw [reflectPlane_apply, reflectPlane_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  rw [show 2 * (⟪x, e⟫_ℝ - 2 * (⟪x, e⟫_ℝ - μ₂) - μ₁) =
      -(2 * (⟪x, e⟫_ℝ - μ₂)) - 2 * (μ₁ - μ₂) by ring, sub_smul, neg_smul]
  abel

private lemma contDiff_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    ContDiff ℝ 2 (reflectPlane e μ he : ℝ^[N] → ℝ^[N]) := by
  have h : (reflectPlane e μ he : ℝ^[N] → ℝ^[N]) =
      fun x ↦ (reflectLinear e he).toContinuousLinearMap x + (2 * μ) • e :=
    funext (reflectPlane_eq_linear_add e μ he)
  rw [h]
  exact (reflectLinear e he).toContinuousLinearMap.contDiff.add contDiff_const

private lemma hasFDerivAt_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1)
    (x : ℝ^[N]) :
    HasFDerivAt (reflectPlane e μ he : ℝ^[N] → ℝ^[N])
      (reflectLinear e he).toContinuousLinearMap x := by
  have h : (reflectPlane e μ he : ℝ^[N] → ℝ^[N]) =
      fun z ↦ (reflectLinear e he).toContinuousLinearMap z + (2 * μ) • e :=
    funext (reflectPlane_eq_linear_add e μ he)
  rw [h]
  exact (reflectLinear e he).toContinuousLinearMap.hasFDerivAt.add_const ((2 * μ) • e)

private lemma reflectLinear_apply_self {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) :
    (reflectLinear e he).toContinuousLinearMap e = -e := by
  change reflectLinear e he e = -e
  rw [reflectLinear_apply, real_inner_self_eq_norm_sq, he, one_pow, mul_one, two_smul]
  abel

private lemma tendsto_cocompact_reflectPlane {N : ℕ} (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    Tendsto (reflectPlane e μ he) (cocompact ℝ^[N]) (cocompact ℝ^[N]) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [hasBasis_cocompact.mem_iff] at hs
  obtain ⟨K, hK_comp, hK_sub⟩ := hs
  rw [hasBasis_cocompact.eventually_iff]
  refine ⟨reflectPlane e μ he '' K, hK_comp.image (reflectPlane e μ he).continuous, ?_⟩
  intro x hx
  apply hK_sub
  intro hmem
  exact hx ⟨reflectPlane e μ he x, hmem, reflectPlane_involutive e μ he x⟩

private lemma rpow_sub_rpow_le {p a b : ℝ} (hp : 2 < p) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (p - 1) - a ^ (p - 1) ≤ (p - 1) * b ^ (p - 2) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'
    have hderiv : ∀ t ∈ Ioo a b,
        HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans ha ht.1
      have h := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl ht0.ne')
      rwa [show p - 1 - 1 = p - 2 by ring] at h
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p - 1))
      (fun t ↦ (p - 1) * t ^ (p - 2)) hlt hcont hderiv
    have hc_le : c ^ (p - 2) ≤ b ^ (p - 2) :=
      Real.rpow_le_rpow (lt_trans ha hc.1).le hc.2.le (by linarith)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have heq : b ^ (p - 1) - a ^ (p - 1) = (p - 1) * c ^ (p - 2) * (b - a) := by
      have h := (div_eq_iff hba.ne').mp hslope.symm
      linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_le (by linarith)) hba.le

private lemma exists_global_max_of_pos_cocompact {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hdecay : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ x_max : ℝ^[N], ∀ x : ℝ^[N], g x ≤ g x_max := by
  have hev : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N], g x < g 0 :=
    hdecay.eventually (Iio_mem_nhds (hg_pos 0))
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
  set R : ℝ := max 1 R₀
  have hR_nn : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : ℝ^[N]) R).exists_isMaxOn
    (nonempty_closedBall.mpr hR_nn) hg_cont.continuousOn
  refine ⟨x_max, fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
  · exact hx_max hx
  · have hxK : x ∉ K := fun hmem ↦
      hx (closedBall_subset_closedBall (le_max_right _ _) (hR₀ hmem))
    have h0 : g 0 ≤ g x_max := hx_max (mem_closedBall_self hR_nn)
    exact (hK_sub hxK).le.trans h0

end Reflection

/-! ### Moving planes in a fixed direction -/

section FixedDirection

/-- Reflected difference `w_μ(x) = g(R_μ x) - g(x)`. -/
private def reflDiff {N : ℕ} (g : ℝ^[N] → ℝ) (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    ℝ^[N] → ℝ :=
  fun x ↦ g (reflectPlane e μ he x) - g x

private lemma contDiff_reflDiff {N : ℕ} {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) :
    ContDiff ℝ 2 (reflDiff g e μ he) :=
  (hg_c2.comp (contDiff_reflectPlane e μ he)).sub hg_c2

private lemma fderiv_reflDiff_apply_self {N : ℕ} {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    fderiv ℝ (reflDiff g e μ he) x e =
      -(fderiv ℝ g (reflectPlane e μ he x) e) - fderiv ℝ g x e := by
  have hg1 : HasFDerivAt g (fderiv ℝ g (reflectPlane e μ he x)) (reflectPlane e μ he x) :=
    (hg_c2.differentiable (by norm_num) _).hasFDerivAt
  have hg2 : HasFDerivAt g (fderiv ℝ g x) x :=
    (hg_c2.differentiable (by norm_num) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ g (reflectPlane e μ he z))
      ((fderiv ℝ g (reflectPlane e μ he x)).comp (reflectLinear e he).toContinuousLinearMap) x :=
    hg1.comp x (hasFDerivAt_reflectPlane e μ he x)
  have hsub := hcomp.sub hg2
  rw [show reflDiff g e μ he = (fun z ↦ g (reflectPlane e μ he z)) - g from rfl, hsub.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, reflectLinear_apply_self, map_neg]

private lemma laplacian_reflDiff {N : ℕ} {p lam : ℝ} {g : ℝ^[N] → ℝ}
    (hg_c2 : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x)
    (e : ℝ^[N]) (μ : ℝ) (he : ‖e‖ = 1) (x : ℝ^[N]) :
    Δ (reflDiff g e μ he) x =
      lam * reflDiff g e μ he x -
        ((g (reflectPlane e μ he x)) ^ (p - 1) - (g x) ^ (p - 1)) := by
  have hcd1 : ContDiffAt ℝ 2 (fun z ↦ g (reflectPlane e μ he z)) x :=
    (hg_c2.comp (contDiff_reflectPlane e μ he)).contDiffAt
  have hsub : Δ (reflDiff g e μ he) x =
      Δ (g ∘ reflectPlane e μ he) x - Δ g x :=
    hcd1.laplacian_sub hg_c2.contDiffAt
  have hiso : Δ (g ∘ reflectPlane e μ he) x = Δ g (reflectPlane e μ he x) :=
    congrFun (laplacian_comp_affineIsometryEquiv_right (reflectPlane e μ he) g) x
  have hΔg : ∀ z : ℝ^[N], Δ g z = lam * g z - (g z) ^ (p - 1) := fun z ↦ by
    have h := hpde z
    have hpos : 0 < g z := hg_pos z
    rw [abs_of_pos hpos] at h
    have hpow : (g z) ^ (p - 2) * g z = (g z) ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    linarith
  rw [hsub, hiso, hΔg, hΔg]
  dsimp only [reflDiff]
  ring

/-- Outside a fixed decay radius `R₀`, the reflected difference `w_μ` cannot have a negative
interior minimum on `Σ_μ = {x | ⟪x, e⟫ > μ}`. Thus any negative value on `Σ_μ` produces an
interior local minimum inside `ball 0 R₀`. -/
private lemma exists_neg_localMin_in_ball {N : ℕ} {p lam R₀ : ℝ} (hp : 2 < p)
    {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x)
    (hdecay : Tendsto g (cocompact ℝ^[N]) (𝓝 0))
    (hR₀ : ∀ x : ℝ^[N], R₀ ≤ ‖x‖ → (p - 1) * (g x) ^ (p - 2) < lam)
    {e : ℝ^[N]} (he : ‖e‖ = 1) {μ : ℝ} {x₁ : ℝ^[N]}
    (hx₁ : μ < ⟪x₁, e⟫_ℝ) (hneg : reflDiff g e μ he x₁ < 0) :
    ∃ x₀ : ℝ^[N], μ < ⟪x₀, e⟫_ℝ ∧ reflDiff g e μ he x₀ < 0 ∧
      IsLocalMin (reflDiff g e μ he) x₀ ∧ ‖x₀‖ < R₀ := by
  have hw_cont : Continuous (reflDiff g e μ he) := (contDiff_reflDiff hg_c2 e μ he).continuous
  have hw_decay : Tendsto (reflDiff g e μ he) (cocompact ℝ^[N]) (𝓝 0) := by
    have h1 : Tendsto (g ∘ reflectPlane e μ he) (cocompact ℝ^[N]) (𝓝 0) :=
      hdecay.comp (tendsto_cocompact_reflectPlane e μ he)
    have h2 : Tendsto (fun x ↦ g (reflectPlane e μ he x) - g x)
        (cocompact ℝ^[N]) (𝓝 (0 - 0)) := h1.sub hdecay
    unfold reflDiff
    simpa only [sub_self] using h2
  have hev : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N],
      reflDiff g e μ he x₁ / 2 < reflDiff g e μ he x :=
    hw_decay.eventually (Ioi_mem_nhds (by linarith))
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
  set R : ℝ := max (‖x₁‖ + 1) (R₁ + 1)
  have hK_closed : IsClosed {x : ℝ^[N] | μ ≤ ⟪x, e⟫_ℝ} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  set C : Set ℝ^[N] := closedBall (0 : ℝ^[N]) R ∩ {x : ℝ^[N] | μ ≤ ⟪x, e⟫_ℝ}
  have hC_comp : IsCompact C := (isCompact_closedBall (0 : ℝ^[N]) R).inter_right hK_closed
  have hx₁_mem : x₁ ∈ C := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hx₁.le⟩
    linarith [le_max_left (‖x₁‖ + 1) (R₁ + 1)]
  obtain ⟨x₀, hx₀C, hx₀min⟩ :=
    hC_comp.exists_isMinOn ⟨x₁, hx₁_mem⟩ hw_cont.continuousOn
  have hw_x₀_le : reflDiff g e μ he x₀ ≤ reflDiff g e μ he x₁ := hx₀min hx₁_mem
  have hw_x₀_neg : reflDiff g e μ he x₀ < 0 := lt_of_le_of_lt hw_x₀_le hneg
  have hx₀_inner : μ < ⟪x₀, e⟫_ℝ := by
    refine lt_of_le_of_ne hx₀C.2 fun heq ↦ ?_
    have h0 : reflDiff g e μ he x₀ = 0 := by
      dsimp only [reflDiff]
      rw [reflectPlane_eq_self_of_inner_eq e μ he heq.symm, sub_self]
    linarith
  have hx₀_norm : ‖x₀‖ < R := by
    by_contra hge
    push Not at hge
    have hx₀_notK : x₀ ∉ K := fun hmem ↦ by
      have hle : ‖x₀‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ hmem)
      linarith [le_max_right (‖x₁‖ + 1) (R₁ + 1)]
    have hgt := hK_sub hx₀_notK
    linarith
  have hlocalMin : IsLocalMin (reflDiff g e μ he) x₀ := by
    have hopen : IsOpen (ball (0 : ℝ^[N]) R ∩ {x : ℝ^[N] | μ < ⟪x, e⟫_ℝ}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hmem : x₀ ∈ ball (0 : ℝ^[N]) R ∩ {x : ℝ^[N] | μ < ⟪x, e⟫_ℝ} :=
      ⟨mem_ball_zero_iff.mpr hx₀_norm, hx₀_inner⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have hy2 : μ < ⟪y, e⟫_ℝ := hy.2
    exact hx₀min ⟨ball_subset_closedBall hy.1, hy2.le⟩
  have hΔ_nn : 0 ≤ Δ (reflDiff g e μ he) x₀ :=
    laplacian_nonneg_of_isLocalMin (contDiff_reflDiff hg_c2 e μ he).contDiffAt hlocalMin
  have hx₀_lt_R₀ : ‖x₀‖ < R₀ := by
    by_contra hge
    push Not at hge
    have hlt_lam : (p - 1) * (g x₀) ^ (p - 2) < lam := hR₀ x₀ hge
    have hg_lt : g (reflectPlane e μ he x₀) < g x₀ := sub_neg.mp hw_x₀_neg
    have hpow_le := rpow_sub_rpow_le hp (hg_pos (reflectPlane e μ he x₀)) hg_lt.le
    have hΔ_eq := laplacian_reflDiff hg_c2 hg_pos hpde e μ he x₀
    dsimp only [reflDiff] at hΔ_eq
    have hdiff_pos : 0 < g x₀ - g (reflectPlane e μ he x₀) := sub_pos.mpr hg_lt
    have hmul : (p - 1) * (g x₀) ^ (p - 2) * (g x₀ - g (reflectPlane e μ he x₀)) <
        lam * (g x₀ - g (reflectPlane e μ he x₀)) :=
      mul_lt_mul_of_pos_right hlt_lam hdiff_pos
    linarith
  exact ⟨x₀, hx₀_inner, hw_x₀_neg, hlocalMin, hx₀_lt_R₀⟩

/-- Strong minimum principle and Hopf boundary-point lemma on the half-space
`Σ_μ = {x | ⟪x, e⟫ > μ}` when `w_μ ≥ 0` on `Σ_μ` and `w_μ ≢ 0` there. -/
private lemma pos_and_hopf_of_nonneg_not_eq_zero {N : ℕ} {p lam : ℝ} (hp : 2 < p)
    (hlam : 0 < lam) {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x)
    {e : ℝ^[N]} (he : ‖e‖ = 1) {μ : ℝ}
    (hnn : ∀ x : ℝ^[N], μ < ⟪x, e⟫_ℝ → 0 ≤ reflDiff g e μ he x)
    (hne : ∃ x₁ : ℝ^[N], μ < ⟪x₁, e⟫_ℝ ∧ reflDiff g e μ he x₁ ≠ 0) :
    (∀ x : ℝ^[N], μ < ⟪x, e⟫_ℝ → 0 < reflDiff g e μ he x) ∧
    (∀ x : ℝ^[N], ⟪x, e⟫_ℝ = μ → fderiv ℝ g x e < 0) := by
  set U : Set ℝ^[N] := {x : ℝ^[N] | μ < ⟪x, e⟫_ℝ}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change μ < ⟪a • x + b • y, e⟫_ℝ
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have hx' : μ < ⟪x, e⟫_ℝ := hx
    have hy' : μ < ⟪y, e⟫_ℝ := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy'
    · have h1 : a * μ < a * ⟪x, e⟫_ℝ := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 : b * μ ≤ b * ⟪y, e⟫_ℝ := mul_le_mul_of_nonneg_left hy'.le hb
      have h3 : (a + b) * μ = μ := by rw [hab, one_mul]
      linarith
  have hsuper : ∀ x ∈ U, Δ (reflDiff g e μ he) x ≤ lam * reflDiff g e μ he x :=
    fun x hx ↦ by
      have hΔ := laplacian_reflDiff hg_c2 hg_pos hpde e μ he x
      have hle : g x ≤ g (reflectPlane e μ he x) := sub_nonneg.mp (hnn x hx)
      have hpow : (g x) ^ (p - 1) ≤ (g (reflectPlane e μ he x)) ^ (p - 1) :=
        Real.rpow_le_rpow (hg_pos x).le hle (by linarith)
      linarith
  have hbbdd : ∀ x ∈ U,
      (𝓝 x).IsBoundedUnder (· ≤ ·) fun _ ↦ ‖(0 : ℝ^[N])‖ := fun _ _ ↦ by
    simpa using (isBoundedUnder_const : (𝓝 _).IsBoundedUnder (· ≤ ·) fun _ ↦ (0 : ℝ))
  have hpos : ∀ x : ℝ^[N], μ < ⟪x, e⟫_ℝ → 0 < reflDiff g e μ he x := by
    intro a ha
    by_contra hle
    have ha0 : reflDiff g e μ he a = 0 := le_antisymm (not_lt.mp hle) (hnn a ha)
    have heq := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
      (U := U) (a := a) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ lam)
      hU_open ha hU_conv.isPreconnected (fun x _ ↦ (contDiff_reflDiff hg_c2 e μ he).contDiffAt)
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ isBoundedUnder_const) hbbdd
      (fun x hx ↦ by simpa only [map_zero, add_zero] using hsuper x hx)
      ha0.le (fun x hx ↦ by simp only [ha0]; exact hnn x hx)
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := hne
    exact hx₁_ne (by simpa [ha0] using heq hx₁)
  refine ⟨hpos, fun x₀ hx₀ ↦ ?_⟩
  -- Apply Hopf's lemma on the interior tangent ball `ball (x₀ + e) 1` with outward normal `-e`.
  set y : ℝ^[N] := x₀ + e
  have hy_eq : y + (1 : ℝ) • (-e) = x₀ := by simp [y]
  have hne_norm : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hball_U : ∀ x ∈ ball y 1, x ∈ U := fun x hx ↦ by
    have hlt : ‖x - y‖ < 1 := mem_ball_iff_norm.mp hx
    have hcs : ⟪x - y, -e⟫_ℝ < 1 :=
      (real_inner_le_norm (x - y) (-e)).trans_lt (by rwa [hne_norm, mul_one])
    rw [inner_neg_right, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, he,
      one_pow, hx₀] at hcs
    change μ < ⟪x, e⟫_ℝ
    linarith
  have hsphere_ge : ∀ x ∈ sphere y 1, 0 ≤ reflDiff g e μ he x := fun x hx ↦ by
    have heq1 : ‖x - y‖ = 1 := mem_sphere_iff_norm.mp hx
    have hcs : ⟪x - y, -e⟫_ℝ ≤ 1 :=
      (real_inner_le_norm (x - y) (-e)).trans (by rw [heq1, hne_norm, mul_one])
    rw [inner_neg_right, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, he,
      one_pow, hx₀] at hcs
    rcases eq_or_lt_of_le (show μ ≤ ⟪x, e⟫_ℝ by linarith) with heqm | hltm
    · dsimp only [reflDiff]
      rw [reflectPlane_eq_self_of_inner_eq e μ he heqm.symm, sub_self]
    · exact hnn x hltm
  have hw0 : reflDiff g e μ he x₀ = 0 := by
    dsimp only [reflDiff]
    rw [reflectPlane_eq_self_of_inner_eq e μ he hx₀, sub_self]
  have hhopf := fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball_of_ge_sphere
    (u := reflDiff g e μ he) (c := fun _ ↦ lam) (b := fun _ ↦ (0 : ℝ^[N]))
    (y := y) (e := -e) (R := 1) (β := 0) (γ := lam)
    one_pos hne_norm (contDiff_reflDiff hg_c2 e μ he).continuous.continuousOn
    (fun x _ ↦ (contDiff_reflDiff hg_c2 e μ he).contDiffAt)
    ((contDiff_reflDiff hg_c2 e μ he).differentiable (by norm_num) _)
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun x hx ↦ by simpa only [map_zero, add_zero] using hsuper x (hball_U x hx))
    (by rw [hy_eq, hw0])
    (fun x hx ↦ by rw [hy_eq, hw0]; exact hpos x (hball_U x hx))
    (fun x hx ↦ by rw [hy_eq, hw0]; exact hsphere_ge x hx)
  rw [hy_eq, map_neg, neg_lt_zero, fderiv_reflDiff_apply_self hg_c2 e μ he x₀,
    reflectPlane_eq_self_of_inner_eq e μ he hx₀] at hhopf
  linarith

/-- Moving-planes theorem in a single unit direction `e`: there exists a critical plane
`μ₀ ∈ ℝ` such that `g` is symmetric across `{x | ⟪x, e⟫ = μ₀}` and strictly decreasing
in direction `e` on the open half-space `{x | ⟪x, e⟫ > μ₀}`. -/
private lemma exists_moving_plane_symmetry {N : ℕ} {p lam : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x)
    (hdecay : Tendsto g (cocompact ℝ^[N]) (𝓝 0))
    {e : ℝ^[N]} (he : ‖e‖ = 1) :
    ∃ μ₀ : ℝ,
      (∀ x : ℝ^[N], g (reflectPlane e μ₀ he x) = g x) ∧
      (∀ x : ℝ^[N], μ₀ < ⟪x, e⟫_ℝ → fderiv ℝ g x e < 0) := by
  -- Choose a decay radius `R₀ > 0` outside which `(p - 1) * g(x)^(p - 2) < lam`.
  have hε_pos : 0 < (lam / (2 * (p - 1))) ^ (1 / (p - 2)) :=
    Real.rpow_pos_of_pos (div_pos hlam (by linarith)) _
  have hev : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N],
      g x < (lam / (2 * (p - 1))) ^ (1 / (p - 2)) :=
    hdecay.eventually (Iio_mem_nhds hε_pos)
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
  set R₀ : ℝ := max 1 (R₁ + 1)
  have hR₀_decay : ∀ x : ℝ^[N], R₀ ≤ ‖x‖ → (p - 1) * (g x) ^ (p - 2) < lam :=
    fun x hx ↦ by
      have hxK : x ∉ K := fun hmem ↦ by
        have hle : ‖x‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ hmem)
        linarith [le_max_right (1 : ℝ) (R₁ + 1)]
      have hlt := hK_sub hxK
      have hpow : (g x) ^ (p - 2) ≤ lam / (2 * (p - 1)) := by
        have h1 := Real.rpow_le_rpow (hg_pos x).le hlt.le (by linarith : 0 ≤ p - 2)
        rwa [← Real.rpow_mul (div_nonneg hlam.le (by linarith)),
          one_div_mul_cancel (by linarith : p - 2 ≠ 0), Real.rpow_one] at h1
      have h2 : (p - 1) * (g x) ^ (p - 2) ≤ lam / 2 := by
        calc (p - 1) * (g x) ^ (p - 2)
            ≤ (p - 1) * (lam / (2 * (p - 1))) := mul_le_mul_of_nonneg_left hpow (by linarith)
          _ = lam / 2 := by field_simp [(by linarith : p - 1 ≠ 0)]
      linarith
  -- Define the admissible plane set `S`.
  set S : Set ℝ :=
    {μ : ℝ | ∀ μ' : ℝ, μ ≤ μ' → ∀ x : ℝ^[N], μ' < ⟪x, e⟫_ℝ →
      0 ≤ reflDiff g e μ' he x}
  have hS_ne : S.Nonempty := by
    refine ⟨R₀, fun μ' hμ' x hx ↦ ?_⟩
    by_contra hneg
    push Not at hneg
    obtain ⟨x₀, hx₀_in, _, _, hx₀_norm⟩ :=
      exists_neg_localMin_in_ball hp hg_c2 hg_pos hpde hdecay hR₀_decay he hx hneg
    have hcs : ⟪x₀, e⟫_ℝ ≤ ‖x₀‖ := by
      simpa only [he, mul_one] using real_inner_le_norm x₀ e
    linarith
  obtain ⟨x_max, hx_max⟩ := exists_global_max_of_pos_cocompact hg_c2.continuous hg_pos hdecay
  have hS_bdd : BddBelow S := by
    have hev_m : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N], g x < g x_max :=
      hdecay.eventually (Iio_mem_nhds (hg_pos x_max))
    rw [hasBasis_cocompact.eventually_iff] at hev_m
    obtain ⟨Km, hKm_comp, hKm_sub⟩ := hev_m
    obtain ⟨Rm, hRm⟩ := hKm_comp.isBounded.subset_closedBall (0 : ℝ^[N])
    refine ⟨min ⟪x_max, e⟫_ℝ ((⟪x_max, e⟫_ℝ - (max 1 Rm + 1)) / 2), ?_⟩
    intro μ hμ
    by_cases hlt : μ < ⟪x_max, e⟫_ℝ
    · have hge : g x_max ≤ g (reflectPlane e μ he x_max) :=
        sub_nonneg.mp (hμ μ le_rfl x_max hlt)
      have hmemKm : reflectPlane e μ he x_max ∈ Km := by
        by_contra hnot
        linarith [hKm_sub hnot]
      have hnorm : ‖reflectPlane e μ he x_max‖ ≤ Rm :=
        mem_closedBall_zero_iff.mp (hRm hmemKm)
      have hinner : |2 * μ - ⟪x_max, e⟫_ℝ| ≤ Rm := by
        rw [← inner_reflectPlane e μ he x_max]
        exact (abs_real_inner_le_norm _ _).trans (by rwa [he, mul_one])
      have h1 : -(max 1 Rm + 1) ≤ 2 * μ - ⟪x_max, e⟫_ℝ := by
        have := (abs_le.mp hinner).1
        linarith [le_max_right (1 : ℝ) Rm]
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (not_lt.mp hlt)
  set μ₀ : ℝ := sInf S
  have hμ₀_mem : μ₀ ∈ S := by
    intro μ' hμ' x hx
    rcases eq_or_lt_of_le hμ' with rfl | hgt
    · -- Continuity in `μ` as `μ_k ↓ μ₀`.
      have hten : Tendsto (fun k : ℕ ↦ reflDiff g e (μ₀ + 1 / ((k : ℝ) + 1)) he x)
          atTop (𝓝 (reflDiff g e μ₀ he x)) := by
        have hμ_ten :
            Tendsto (fun k : ℕ ↦ μ₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 μ₀) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := μ₀)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hrefl_ten : Tendsto (fun k : ℕ ↦ reflectPlane e (μ₀ + 1 / ((k : ℝ) + 1)) he x)
            atTop (𝓝 (reflectPlane e μ₀ he x)) := by
          simp_rw [reflectPlane_apply]
          exact tendsto_const_nhds.sub
            (((tendsto_const_nhds.mul (tendsto_const_nhds.sub hμ_ten)).smul tendsto_const_nhds))
        exact (hg_c2.continuous.continuousAt.tendsto.comp hrefl_ten).sub tendsto_const_nhds
      refine ge_of_tendsto hten ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
      have hlt_x : μ₀ + 1 / ((k : ℝ) + 1) < ⟪x, e⟫_ℝ := by
        have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        linarith
      obtain ⟨μ₁, hμ₁S, hμ₁lt⟩ :=
        Real.lt_sInf_add_pos hS_ne (show 0 < 1 / ((k : ℝ) + 1) by positivity)
      exact hμ₁S _ hμ₁lt.le x hlt_x
    · obtain ⟨μ₁, hμ₁S, hμ₁lt⟩ := Real.lt_sInf_add_pos hS_ne (sub_pos.mpr hgt)
      exact hμ₁S μ' (by linarith) x hx
  -- Claim 1: `w_{μ₀} ≡ 0` on `{x | ⟪x, e⟫ > μ₀}`, so `g ∘ R_{μ₀} = g` everywhere.
  have hsymm_half : ∀ x : ℝ^[N], μ₀ < ⟪x, e⟫_ℝ → reflDiff g e μ₀ he x = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hpos0, hhopf0⟩ :=
      pos_and_hopf_of_nonneg_not_eq_zero hp hlam hg_c2 hg_pos hpde he (hμ₀_mem μ₀ le_rfl) hnot
    -- Construct `μ_k < μ₀`, `μ_k → μ₀`, with negative local minima `x_k ∈ ball 0 R₀`.
    have hex : ∀ k : ℕ, ∃ (μk : ℝ) (xk : ℝ^[N]),
        μ₀ - 1 / ((k : ℝ) + 1) ≤ μk ∧ μk < μ₀ ∧ μk < ⟪xk, e⟫_ℝ ∧
        reflDiff g e μk he xk < 0 ∧ IsLocalMin (reflDiff g e μk he) xk ∧ ‖xk‖ < R₀ := by
      intro k
      have hnotS : μ₀ - 1 / ((k : ℝ) + 1) ∉ S := fun hmem ↦ by
        have hle := csInf_le hS_bdd hmem
        have hposk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      simp only [S, mem_ofPred_eq, not_forall, not_le] at hnotS
      obtain ⟨μk, hμk_ge, xk', hxk'_in, hxk'_neg⟩ := hnotS
      have hμk_lt : μk < μ₀ := by
        by_contra hge
        push Not at hge
        linarith [hμ₀_mem μk hge xk' hxk'_in]
      obtain ⟨xk, hxk_in, hxk_neg, hxk_min, hxk_norm⟩ :=
        exists_neg_localMin_in_ball hp hg_c2 hg_pos hpde hdecay hR₀_decay he hxk'_in hxk'_neg
      exact ⟨μk, xk, hμk_ge, hμk_lt, hxk_in, hxk_neg, hxk_min, hxk_norm⟩
    choose μseq xseq hμ_ge hμ_lt hx_in hx_neg hx_min hx_norm using hex
    have hx_mem : ∀ k : ℕ, xseq k ∈ closedBall (0 : ℝ^[N]) R₀ :=
      fun k ↦ mem_closedBall_zero_iff.mpr (hx_norm k).le
    obtain ⟨x_star, _, φ, hφ_mono, hx_ten⟩ :=
      (isCompact_closedBall (0 : ℝ^[N]) R₀).tendsto_subseq hx_mem
    have hμ_ten : Tendsto (μseq ∘ φ) atTop (𝓝 μ₀) := by
      have hlow : Tendsto (fun k : ℕ ↦ μ₀ - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 μ₀) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
        simpa only [sub_zero] using (tendsto_const_nhds (x := μ₀)).sub hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun k ↦ hμ_ge (φ k)) (fun k ↦ (hμ_lt (φ k)).le)
    have hinner_ge : μ₀ ≤ ⟪x_star, e⟫_ℝ :=
      le_of_tendsto_of_tendsto hμ_ten (hx_ten.inner tendsto_const_nhds)
        (Eventually.of_forall fun k ↦ (hx_in (φ k)).le)
    have hrefl_ten : Tendsto (fun k : ℕ ↦ reflectPlane e (μseq (φ k)) he (xseq (φ k)))
        atTop (𝓝 (reflectPlane e μ₀ he x_star)) := by
      simp_rw [reflectPlane_apply]
      exact hx_ten.sub ((tendsto_const_nhds.mul
        ((hx_ten.inner tendsto_const_nhds).sub hμ_ten)).smul tendsto_const_nhds)
    have hw_le0 : reflDiff g e μ₀ he x_star ≤ 0 := by
      have hw_ten : Tendsto (fun k : ℕ ↦ reflDiff g e (μseq (φ k)) he (xseq (φ k)))
          atTop (𝓝 (reflDiff g e μ₀ he x_star)) :=
        (hg_c2.continuous.continuousAt.tendsto.comp hrefl_ten).sub
          (hg_c2.continuous.continuousAt.tendsto.comp hx_ten)
      exact le_of_tendsto hw_ten (Eventually.of_forall fun k ↦ (hx_neg (φ k)).le)
    rcases eq_or_lt_of_le hinner_ge with hbdry | hint
    · -- Boundary `⟪x_star, e⟫ = μ₀`: local-min critical points force `Df(x_star) e = 0`.
      have hfd_cont : Continuous (fun z : ℝ^[N] ↦ fderiv ℝ g z e) :=
        ((hg_c2.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      have hfd_zero : ∀ k : ℕ,
          -(fderiv ℝ g (reflectPlane e (μseq (φ k)) he (xseq (φ k))) e) -
            fderiv ℝ g (xseq (φ k)) e = 0 := fun k ↦ by
        rw [← fderiv_reflDiff_apply_self hg_c2 e (μseq (φ k)) he (xseq (φ k)),
          (hx_min (φ k)).fderiv_eq_zero, zero_apply]
      have hfd_ten : Tendsto
          (fun k : ℕ ↦ -(fderiv ℝ g (reflectPlane e (μseq (φ k)) he (xseq (φ k))) e) -
            fderiv ℝ g (xseq (φ k)) e)
          atTop
          (𝓝 (-(fderiv ℝ g (reflectPlane e μ₀ he x_star) e) - fderiv ℝ g x_star e)) :=
        ((hfd_cont.continuousAt.tendsto.comp hrefl_ten).neg).sub
          (hfd_cont.continuousAt.tendsto.comp hx_ten)
      have hlim0 : -(fderiv ℝ g (reflectPlane e μ₀ he x_star) e) - fderiv ℝ g x_star e = 0 :=
        tendsto_nhds_unique hfd_ten
          (tendsto_const_nhds.congr fun k ↦ (hfd_zero k).symm)
      rw [reflectPlane_eq_self_of_inner_eq e μ₀ he hbdry.symm] at hlim0
      linarith [hhopf0 x_star hbdry.symm]
    · linarith [hpos0 x_star hint]
  have hsymm : ∀ x : ℝ^[N], g (reflectPlane e μ₀ he x) = g x := fun x ↦ by
    rcases lt_trichotomy μ₀ ⟪x, e⟫_ℝ with hlt | heq | hgt
    · exact sub_eq_zero.mp (hsymm_half x hlt)
    · rw [reflectPlane_eq_self_of_inner_eq e μ₀ he heq.symm]
    · have hrefl_in : μ₀ < ⟪reflectPlane e μ₀ he x, e⟫_ℝ := by
        rw [inner_reflectPlane]; linarith
      have h := sub_eq_zero.mp (hsymm_half (reflectPlane e μ₀ he x) hrefl_in)
      rw [reflectPlane_involutive] at h
      exact h.symm
  -- Claim 2: for `μ > μ₀`, `w_μ ≢ 0` on `Σ_μ`, so Hopf yields `Df(x) e < 0`.
  refine ⟨μ₀, hsymm, fun x hx ↦ ?_⟩
  set μ : ℝ := ⟪x, e⟫_ℝ
  have hμ_gt : μ₀ < μ := hx
  have hne_μ : ∃ x₁ : ℝ^[N], μ < ⟪x₁, e⟫_ℝ ∧ reflDiff g e μ he x₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsymm_μ : ∀ z : ℝ^[N], g (reflectPlane e μ he z) = g z := fun z ↦ by
      rcases lt_trichotomy μ ⟪z, e⟫_ℝ with hlt | heq | hgt
      · exact sub_eq_zero.mp (hall z hlt)
      · rw [reflectPlane_eq_self_of_inner_eq e μ he heq.symm]
      · have hrefl_in : μ < ⟪reflectPlane e μ he z, e⟫_ℝ := by
          rw [inner_reflectPlane]; linarith
        have h := sub_eq_zero.mp (hall (reflectPlane e μ he z) hrefl_in)
        rw [reflectPlane_involutive] at h
        exact h.symm
    -- Composing the two reflections yields a nonzero translation preserving `g`.
    set v : ℝ^[N] := (2 * (μ - μ₀)) • e
    have hv_norm : ‖v‖ = 2 * (μ - μ₀) := by
      rw [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos (by linarith)]
    have hshift : ∀ z : ℝ^[N], g (z + v) = g z := fun z ↦ by
      rw [← reflectPlane_comp_reflectPlane e μ μ₀ he z, hsymm_μ, hsymm]
    have hiter : ∀ k : ℕ, g ((k : ℝ) • v) = g 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul, hshift, ih]
    have hten_cocomp : Tendsto (fun k : ℕ ↦ (k : ℝ) • v) atTop (cocompact ℝ^[N]) := by
      rw [tendsto_iff_forall_eventually_mem]
      intro s hs
      rw [hasBasis_cocompact.mem_iff] at hs
      obtain ⟨K', hK'_comp, hK'_sub⟩ := hs
      obtain ⟨R', hR'⟩ := hK'_comp.isBounded.subset_closedBall (0 : ℝ^[N])
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 0 R' / (2 * (μ - μ₀)))
      refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ hK'_sub fun hmem ↦ ?_⟩
      have hle : ‖(k : ℝ) • v‖ ≤ R' := mem_closedBall_zero_iff.mp (hR' hmem)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k), hv_norm] at hle
      have hk' : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hgt' : max 0 R' < (k : ℝ) * (2 * (μ - μ₀)) := by
        have hpos_d : (0 : ℝ) < 2 * (μ - μ₀) := by linarith
        have := (div_lt_iff₀ hpos_d).mp (lt_of_lt_of_le hK₀ hk')
        linarith
      linarith [le_max_right (0 : ℝ) R']
    have h0 : g 0 = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun k ↦ (hiter k).symm)
      (hdecay.comp hten_cocomp)
    linarith [hg_pos 0]
  exact (pos_and_hopf_of_nonneg_not_eq_zero hp hlam hg_c2 hg_pos hpde he
    (hμ₀_mem μ hμ_gt.le) hne_μ).2 x rfl

end FixedDirection

/-! ### Global radial symmetry, strict radial decrease, and the radial ODE -/

section RadialSymmetry

/-- **Gidas–Ni–Nirenberg radial symmetry theorem** for positive decaying $C^2$ solutions of
$-\Delta g + \lambda g = |g|^{p-2} g$ on $\mathbb{R}^N$ ($N \ge 1$, $p > 2$, $\lambda > 0$). -/
theorem exists_radial_profile_of_c2_pos_sol {N : ℕ} {p lam : ℝ} (hN : 1 ≤ N) (hp : 2 < p)
    (hlam : 0 < lam) {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x)
    (hdecay : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ (y : ℝ^[N]) (w_rad : ℝ → ℝ),
      (∀ x : ℝ^[N], g x = w_rad ‖x - y‖) ∧
      ContDiff ℝ 2 w_rad ∧
      ContDiff ℝ 2 (fun x : ℝ^[N] ↦ w_rad ‖x‖) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      deriv w_rad 0 = 0 ∧
      Tendsto w_rad atTop (𝓝 0) ∧
      (∀ r : ℝ, 0 < r →
        -(deriv (deriv w_rad) r) - ((N : ℝ) - 1) / r * deriv w_rad r + lam * w_rad r =
          (w_rad r) ^ (p - 1)) := by
  -- Apply moving planes in each coordinate direction to identify the unique critical point `y`.
  have he_norm : ∀ i : Fin N, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real]
      simp [EuclideanSpace.single]
    nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
  have hcoord : ∀ i : Fin N, ∃ μi : ℝ,
      (∀ x : ℝ^[N], g (reflectPlane (EuclideanSpace.single i 1) μi (he_norm i) x) = g x) ∧
      (∀ x : ℝ^[N], μi < ⟪x, EuclideanSpace.single i 1⟫_ℝ →
        fderiv ℝ g x (EuclideanSpace.single i 1) < 0) :=
    fun i ↦ exists_moving_plane_symmetry hp hlam hg_c2 hg_pos hpde hdecay (he_norm i)
  choose μc hsymm_c hneg_c using hcoord
  let y : ℝ^[N] := (EuclideanSpace.equiv (Fin N) ℝ).symm μc
  have hy_coord : ∀ i : Fin N, ⟪y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = μc i :=
    fun i ↦ by
      rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
      rfl
  -- Any critical point of `g` must coincide with `y`.
  have hcrit_eq_y : ∀ x : ℝ^[N], fderiv ℝ g x = 0 → x = y := fun x hfd0 ↦ by
    ext i
    have hxi : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = μc i := by
      rcases lt_trichotomy (μc i) ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ with
        hlt | heq | hgt
      · exfalso
        have h := hneg_c i x hlt
        rw [hfd0, zero_apply] at h
        exact lt_irrefl 0 h
      · exact heq.symm
      · exfalso
        set x' := reflectPlane (EuclideanSpace.single i 1) (μc i) (he_norm i) x
        have hx'_gt : μc i < ⟪x', EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
          rw [inner_reflectPlane]; linarith
        have hcomp : HasFDerivAt (fun z ↦ g (reflectPlane (EuclideanSpace.single i 1) (μc i)
            (he_norm i) z)) ((fderiv ℝ g x').comp
              (reflectLinear (EuclideanSpace.single i 1) (he_norm i)).toContinuousLinearMap) x :=
          (hg_c2.differentiable (by norm_num) _).hasFDerivAt.comp x
            (hasFDerivAt_reflectPlane _ _ _ x)
        have hfun : (fun z ↦ g (reflectPlane (EuclideanSpace.single i 1) (μc i)
            (he_norm i) z)) = g := funext (hsymm_c i)
        rw [hfun] at hcomp
        have heq_fd := hcomp.fderiv
        have hval :=
          congrArg (fun L : ℝ^[N] →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) heq_fd
        simp only [ContinuousLinearMap.comp_apply, reflectLinear_apply_self, map_neg,
          hfd0, zero_apply] at hval
        linarith [hneg_c i x' hx'_gt]
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hxi
    exact hxi
  obtain ⟨x_max, hx_max⟩ := exists_global_max_of_pos_cocompact hg_c2.continuous hg_pos hdecay
  have hxmax_eq_y : x_max = y := by
    have hx_loc : IsLocalMax g x_max := Eventually.of_forall hx_max
    exact hcrit_eq_y x_max hx_loc.fderiv_eq_zero
  have hy_max : ∀ x : ℝ^[N], g x ≤ g y := by
    rw [← hxmax_eq_y]; exact hx_max
  have hy_unique_max : ∀ x : ℝ^[N], g x = g y → x = y := fun x hgx ↦ by
    have hx_isMax : IsLocalMax g x :=
      Filter.Eventually.of_forall fun z ↦ (hy_max z).trans_eq hgx.symm
    exact hcrit_eq_y x hx_isMax.fderiv_eq_zero
  -- In EVERY unit direction `e`, the critical plane passes through `y`: `μ₀(e) = ⟪y, e⟫`.
  have hsymm_any : ∀ {e : ℝ^[N]} (he : ‖e‖ = 1),
      (∀ x : ℝ^[N], g (reflectPlane e ⟪y, e⟫_ℝ he x) = g x) ∧
      (∀ x : ℝ^[N], ⟪y, e⟫_ℝ < ⟪x, e⟫_ℝ → fderiv ℝ g x e < 0) := by
    intro e he
    obtain ⟨μ₀, hsymm₀, hneg₀⟩ :=
      exists_moving_plane_symmetry hp hlam hg_c2 hg_pos hpde hdecay he
    have hμ₀_eq : μ₀ = ⟪y, e⟫_ℝ := by
      have hrefl_y : g (reflectPlane e μ₀ he y) = g y := hsymm₀ y
      have hfix : reflectPlane e μ₀ he y = y := hy_unique_max _ hrefl_y
      have hin := inner_reflectPlane e μ₀ he y
      rw [hfix] at hin
      linarith
    rw [← hμ₀_eq]
    exact ⟨hsymm₀, hneg₀⟩
  -- Radial symmetry about `y`: `‖u‖ = ‖v‖ → g (y + u) = g (y + v)`.
  have hradial : ∀ u v : ℝ^[N], ‖u‖ = ‖v‖ → g (y + u) = g (y + v) := by
    intro u v huv
    by_cases hEq : u = v
    · rw [hEq]
    · have hne : u - v ≠ 0 := sub_ne_zero.mpr hEq
      have hnorm_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr hne
      set e : ℝ^[N] := ‖u - v‖⁻¹ • (u - v)
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hinner_uv : 2 * ⟪u, u - v⟫_ℝ = ‖u - v‖ ^ 2 := by
        have h1 : ‖v‖ ^ 2 = ‖u - (u - v)‖ ^ 2 := by abel_nf
        rw [norm_sub_sq_real] at h1
        rw [huv] at h1
        linarith
      have hrefl_eq : reflectPlane e ⟪y, e⟫_ℝ he (y + u) = y + v := by
        rw [reflectPlane_apply, inner_add_left, add_sub_cancel_left]
        have hcoeff : 2 * ⟪u, e⟫_ℝ = ‖u - v‖ := by
          dsimp only [e]
          rw [inner_smul_right, ← mul_assoc, mul_comm 2, mul_assoc, hinner_uv, sq,
            inv_mul_cancel_left₀ hnorm_pos.ne']
        rw [hcoeff]
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        abel
      have h := (hsymm_any he).1 (y + u)
      rw [hrefl_eq] at h
      exact h.symm
  -- Define the radial profile `w_rad r := g (y + r • e₀)`.
  set e₀ : ℝ^[N] := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := he_norm ⟨0, hN⟩
  set w_rad : ℝ → ℝ := fun r ↦ g (y + r • e₀)
  have hg_eq : ∀ x : ℝ^[N], g x = w_rad ‖x - y‖ := fun x ↦ by
    have hnorm : ‖x - y‖ = ‖‖x - y‖ • e₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), he₀, mul_one]
    have h := hradial (x - y) (‖x - y‖ • e₀) hnorm
    simpa only [add_sub_cancel] using h
  have hw_c2 : ContDiff ℝ 2 w_rad :=
    hg_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hw_norm_c2 : ContDiff ℝ 2 (fun x : ℝ^[N] ↦ w_rad ‖x‖) := by
    have heq : (fun x : ℝ^[N] ↦ w_rad ‖x‖) = fun x ↦ g (x + y) := by
      funext x
      rw [hg_eq (x + y), add_sub_cancel_right]
    rw [heq]
    exact hg_c2.comp (contDiff_id.add contDiff_const)
  have hw_deriv : ∀ r : ℝ, deriv w_rad r = fderiv ℝ g (y + r • e₀) e₀ := fun r ↦ by
    have hray : HasDerivAt (fun t : ℝ ↦ y + t • e₀) e₀ r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const e₀).const_add y
    have hcomp :=
      (hg_c2.differentiable (by norm_num) (y + r • e₀)).hasFDerivAt.comp_hasDerivAt r hray
    exact hcomp.deriv
  have hw_deriv_neg : ∀ r : ℝ, 0 < r → deriv w_rad r < 0 := fun r hr ↦ by
    rw [hw_deriv r]
    refine (hsymm_any he₀).2 (y + r • e₀) ?_
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀,
      one_pow, mul_one]
    linarith
  have hw_strictAnti : StrictAntiOn w_rad (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hw_c2.continuous.continuousOn
      fun r hr ↦ hw_deriv_neg r (by rw [interior_Ici] at hr; exact hr)
  have hw_deriv0 : deriv w_rad 0 = 0 := by
    rw [hw_deriv 0, zero_smul, add_zero]
    have hy_loc : IsLocalMax g y := Eventually.of_forall hy_max
    rw [hy_loc.fderiv_eq_zero, zero_apply]
  have hw_decay : Tendsto w_rad atTop (𝓝 0) := by
    have hray_cocomp : Tendsto (fun r : ℝ ↦ y + r • e₀) atTop (cocompact ℝ^[N]) := by
      rw [tendsto_iff_forall_eventually_mem]
      intro s hs
      rw [hasBasis_cocompact.mem_iff] at hs
      obtain ⟨K, hK_comp, hK_sub⟩ := hs
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
      refine eventually_atTop.mpr ⟨max 0 R + ‖y‖ + 1, fun r hr ↦ hK_sub fun hmem ↦ ?_⟩
      have hle : ‖y + r • e₀‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
      have htri : ‖r • e₀‖ ≤ ‖y + r • e₀‖ + ‖y‖ := by
        have := norm_sub_le (y + r • e₀) y
        simpa only [add_sub_cancel_left] using this
      rw [norm_smul, Real.norm_eq_abs, he₀, mul_one,
        abs_of_nonneg (by linarith [le_max_left (0 : ℝ) R, norm_nonneg y])] at htri
      linarith [le_max_right (0 : ℝ) R]
    exact hdecay.comp hray_cocomp
  -- Radial ODE for `r > 0` via `ContDiffAt.laplacian_comp` and `laplacian_norm_rpow_of_ne`.
  have hw_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv w_rad) r) - ((N : ℝ) - 1) / r * deriv w_rad r + lam * w_rad r =
        (w_rad r) ^ (p - 1) := by
    intro r hr
    set x : ℝ^[N] := r • e₀
    have hx_norm : ‖x‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he₀, mul_one]
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx_norm; linarith
    have hfun : (fun z : ℝ^[N] ↦ g (z + y)) = w_rad ∘ (fun z : ℝ^[N] ↦ ‖z‖) := by
      funext z
      simp only [Function.comp_apply, hg_eq (z + y), add_sub_cancel_right]
    have hΔ_trans : Δ (fun z : ℝ^[N] ↦ g (z + y)) x = Δ g (x + y) :=
      congrFun (laplacian_comp_add_right g y) x
    have hΔ_comp : Δ (w_rad ∘ (fun z : ℝ^[N] ↦ ‖z‖)) x =
        deriv (deriv w_rad) ‖x‖ * ‖∇ (fun z : ℝ^[N] ↦ ‖z‖) x‖ ^ 2 +
          deriv w_rad ‖x‖ * Δ (fun z : ℝ^[N] ↦ ‖z‖) x :=
      hw_c2.contDiffAt.laplacian_comp (contDiffAt_norm ℝ hx_ne)
    have hgrad_norm : ‖∇ (fun z : ℝ^[N] ↦ ‖z‖) x‖ = 1 := by
      have hfd := (hasFDerivAt_norm_of_ne hx_ne).fderiv
      have hgr : ∇ (fun z : ℝ^[N] ↦ ‖z‖) x = ‖x‖⁻¹ • x := by
        apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective
        ext v
        rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hfd,
          InnerProductSpace.toDual_apply_apply]
        simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
          RCLike.conj_to_real, smul_eq_mul]
      rw [hgr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    have hΔ_norm : Δ (fun z : ℝ^[N] ↦ ‖z‖) x = ((N : ℝ) - 1) / r := by
      have h1 : (fun z : ℝ^[N] ↦ ‖z‖) = fun z : ℝ^[N] ↦ ‖z‖ ^ (1 : ℝ) := by
        funext z; exact (Real.rpow_one ‖z‖).symm
      rw [h1, laplacian_norm_rpow_of_ne 1 hx_ne, finrank_euclideanSpace_fin, hx_norm,
        show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      ring
    rw [hfun] at hΔ_trans
    have hΔ_val : Δ g (x + y) =
        deriv (deriv w_rad) r + ((N : ℝ) - 1) / r * deriv w_rad r := by
      rw [← hΔ_trans, hΔ_comp, hgrad_norm, hΔ_norm, hx_norm]
      ring
    have hg_xy : g (x + y) = w_rad r := by
      rw [hg_eq (x + y), add_sub_cancel_right, hx_norm]
    have hpde_xy := hpde (x + y)
    rw [hΔ_val, hg_xy, abs_of_pos (hg_pos (y + r • e₀))] at hpde_xy
    have hpow : (w_rad r) ^ (p - 2) * w_rad r = (w_rad r) ^ (p - 1) := by
      conv_rhs =>
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (hg_pos (y + r • e₀)),
          Real.rpow_one]
    linarith
  exact ⟨y, w_rad, hg_eq, hw_c2, hw_norm_c2, fun r _ ↦ hg_pos (y + r • e₀), hw_strictAnti,
    hw_deriv0, hw_decay, hw_ode⟩

end RadialSymmetry

end TauCeti
