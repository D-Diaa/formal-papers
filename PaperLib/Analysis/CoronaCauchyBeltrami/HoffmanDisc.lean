module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman
public import PaperLib.Analysis.CoronaCauchyBeltrami.WolffCoronaH

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Hoffman Analytic Discs, Ultrafilter Montel Limits, and Forward CNBP Non-Vanishing

This module develops the analytic-disc machinery on the Gelfand character space
$\mathfrak{M}(H^\infty_b(B(0, 1)))$ needed for Hoffman's theorem and the forward direction of the
Hoffman–Guillory–Izuchi–Sarason theorem:

1. **Integral-free Montel ultrafilter limit with derivative convergence**
   (`Complex.montel_ultrafilter_holomorphic_and_deriv`): via double `dslope` and the maximum
   modulus principle, any ultrafilter limit of uniformly bounded holomorphic functions on $B(0, 1)$
   is holomorphic with pointwise convergence of complex derivatives.
2. **Disc Möbius automorphisms** (`Complex.hMobius`): $\sigma_a(w) = (a + w)/(1 + \bar{a} w)$,
   pseudo-hyperbolic isometry, derivative at $0$, and the chain-rule identity
   $\|(\sigma_a \circ \sigma_v)'(0)\| = 1 - \|\sigma_a(v)\|^2$.
3. **Ultrafilter characters and Hoffman analytic discs** (`Complex.ultrafilterCharacter`,
   `Complex.hoffmanDisc`, `Complex.hoffmanDiscMap`): weak-$*$ ultrafilter limits in the compact
   character space $\mathfrak{M}(H^\infty_b(B(0, 1)))$, existence of an approximating ultrafilter
   of point evaluations via `Complex.denseRange_evalCharacter_ball_pure`, Gleason distance bounds,
   and derivative convergence on Hoffman discs.
4. **Sharp Gleason-part contraction and forward CNBP non-vanishing**:
   - `Complex.norm_apply_le_of_gleasonDist_lt_two`: if $\rho_G(\varphi, \psi) = d < 2$,
     $\|f\| \le 1$, and $\varphi(f) = 0$, then $\|\psi(f)\| \le 4d/(4 + d^2) < 1$.
   - `Complex.notMem_trivialGleasonLocus_of_norm_lt_of_isInterpolatingBlaschkeElement`: every
     non-constant interpolating Blaschke product $b$ admits $\eta > 0$ such that
     $\|\varphi(b)\| < \eta \implies \varphi \notin X_{\mathrm{triv}}$.
   - `Complex.forall_trivialGleasonLocus_ne_zero_of_isCarlesonNewmanBlaschke`: every
     Carleson–Newman Blaschke product is non-vanishing on $X_{\mathrm{triv}}$.
-/

@[expose] public section

open Set Metric Filter WeakDual
open scoped ComplexConjugate Topology

namespace Complex

open PaperLib.Complex

/-! ### 1. Integral-free Montel ultrafilter limits with derivative convergence -/

section MontelUltrafilter

/-- Double-`dslope` quadratic Taylor remainder and first-derivative bound for any bounded
holomorphic function on $B(0, 1)$, proved purely from `Complex.differentiableOn_dslope` and the
maximum modulus principle. -/
private lemma holo_deriv_and_taylor_bound {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hMf : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    let r : ℝ := (1 - ‖w₀‖) / 2
    ‖deriv f w₀‖ ≤ 2 * M / r ∧
      ∀ z ∈ closedBall w₀ r,
        ‖f z - f w₀ - (z - w₀) * deriv f w₀‖ ≤ (4 * M / r ^ 2) * ‖z - w₀‖ ^ 2 := by
  intro r
  have hw₀1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hcl_sub : closedBall w₀ r ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have htri : ‖z‖ ≤ ‖z - w₀‖ + ‖w₀‖ := by
      have := norm_add_le (z - w₀) w₀; rwa [sub_add_cancel] at this
    dsimp only [r] at hz
    linarith
  have hcl_eq : closure (ball w₀ r) = closedBall w₀ r := closure_ball w₀ hr_pos.ne'
  have hfr_eq : frontier (ball w₀ r) = sphere w₀ r := frontier_ball w₀ hr_pos.ne'
  -- Step 1: First divided difference `f₁ = dslope f w₀`.
  let f₁ : ℂ → ℂ := dslope f w₀
  have hf₁_hol : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw₀)).mpr hf
  have hf₁_dcl : DiffContOnCl ℂ f₁ (ball w₀ r) :=
    ⟨hf₁_hol.mono (ball_subset_closedBall.trans hcl_sub),
      (hf₁_hol.mono (hcl_eq ▸ hcl_sub)).continuousOn⟩
  have hf₁_le : ∀ z ∈ closedBall w₀ r, ‖f₁ z‖ ≤ 2 * M / r := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf₁_dcl (fun ζ hζ ↦ ?_)
      (hcl_eq ▸ hz)
    rw [hfr_eq, mem_sphere, dist_eq_norm] at hζ
    have hne : ζ ≠ w₀ := sub_ne_zero.mp (norm_pos_iff.mp (hζ ▸ hr_pos))
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := hcl_sub (by rw [mem_closedBall, dist_eq_norm]; exact hζ.le)
    have hval : f₁ ζ = (ζ - w₀)⁻¹ * (f ζ - f w₀) := by
      dsimp only [f₁]
      rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul]
    rw [hval, norm_mul, norm_inv, hζ, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    calc ‖f ζ - f w₀‖ ≤ ‖f ζ‖ + ‖f w₀‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hMf ζ hζ_ball) (hMf w₀ hw₀)
      _ = 2 * M := by ring
  have hderiv_le : ‖deriv f w₀‖ ≤ 2 * M / r := by
    have h1 := hf₁_le w₀ (mem_closedBall_self hr_pos.le)
    rwa [show f₁ w₀ = deriv f w₀ from dslope_same f w₀] at h1
  -- Step 2: Second divided difference `f₂ = dslope f₁ w₀`.
  let f₂ : ℂ → ℂ := dslope f₁ w₀
  have hf₂_hol : DifferentiableOn ℂ f₂ (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw₀)).mpr hf₁_hol
  have hf₂_dcl : DiffContOnCl ℂ f₂ (ball w₀ r) :=
    ⟨hf₂_hol.mono (ball_subset_closedBall.trans hcl_sub),
      (hf₂_hol.mono (hcl_eq ▸ hcl_sub)).continuousOn⟩
  have hf₂_le : ∀ z ∈ closedBall w₀ r, ‖f₂ z‖ ≤ 4 * M / r ^ 2 := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf₂_dcl (fun ζ hζ ↦ ?_)
      (hcl_eq ▸ hz)
    rw [hfr_eq, mem_sphere, dist_eq_norm] at hζ
    have hne : ζ ≠ w₀ := sub_ne_zero.mp (norm_pos_iff.mp (hζ ▸ hr_pos))
    have hζ_cl : ζ ∈ closedBall w₀ r := by rw [mem_closedBall, dist_eq_norm]; exact hζ.le
    have hval : f₂ ζ = (ζ - w₀)⁻¹ * (f₁ ζ - f₁ w₀) := by
      dsimp only [f₂]
      rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul]
    rw [hval, norm_mul, norm_inv, hζ, inv_mul_eq_div]
    calc ‖f₁ ζ - f₁ w₀‖ / r
        ≤ (‖f₁ ζ‖ + ‖f₁ w₀‖) / r := div_le_div_of_nonneg_right (norm_sub_le _ _) hr_pos.le
      _ ≤ (2 * M / r + 2 * M / r) / r :=
          div_le_div_of_nonneg_right (add_le_add (hf₁_le ζ hζ_cl)
            (hf₁_le w₀ (mem_closedBall_self hr_pos.le))) hr_pos.le
      _ = 4 * M / r ^ 2 := by field_simp; ring
  refine ⟨hderiv_le, fun z hz ↦ ?_⟩
  by_cases hzw : z = w₀
  · subst hzw; simp
  · have hsub : z - w₀ ≠ 0 := sub_ne_zero.mpr hzw
    have hf1_eq : f₁ z = (z - w₀)⁻¹ * (f z - f w₀) := by
      dsimp only [f₁]; rw [dslope_of_ne _ hzw, slope_def_module, smul_eq_mul]
    have hf1_0 : f₁ w₀ = deriv f w₀ := dslope_same f w₀
    have hf2_eq : f₂ z = (z - w₀)⁻¹ * (f₁ z - f₁ w₀) := by
      dsimp only [f₂]; rw [dslope_of_ne _ hzw, slope_def_module, smul_eq_mul]
    have hid : f z - f w₀ - (z - w₀) * deriv f w₀ = (z - w₀) ^ 2 * f₂ z := by
      rw [hf2_eq, hf1_eq, hf1_0]; field_simp
    rw [hid, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf₂_le z hz) (sq_nonneg _)

/-- **Montel ultrafilter limit with derivative convergence**: along any ultrafilter `U`, a
uniformly bounded family of holomorphic functions `g : ι → ℂ → ℂ` on $B(0, 1)$ converges pointwise
to a bounded holomorphic function `gLim` on $B(0, 1)$, and the complex derivatives `deriv (g i)`
converge pointwise on $B(0, 1)$ to `deriv gLim`. -/
theorem montel_ultrafilter_holomorphic_and_deriv {ι : Type*} (U : Ultrafilter ι)
    (g : ι → ℂ → ℂ) {M : ℝ}
    (hg_hol : ∀ i, DifferentiableOn ℂ (g i) (ball (0 : ℂ) 1))
    (hg_le : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ‖g i z‖ ≤ M) :
    let gLim : ℂ → ℂ := fun z ↦ limUnder (U : Filter ι) (fun i ↦ g i z)
    (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun i ↦ g i z) (U : Filter ι) (𝓝 (gLim z))) ∧
      DifferentiableOn ℂ gLim (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖gLim z‖ ≤ M) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun i ↦ deriv (g i) z) (U : Filter ι) (𝓝 (deriv gLim z))) := by
  intro gLim
  have hconv_val : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun i ↦ g i z) (U : Filter ι) (𝓝 (gLim z)) := by
    intro z hz
    have hcomp : IsCompact (closedBall (0 : ℂ) M) := ProperSpace.isCompact_closedBall 0 M
    have hmem : closedBall (0 : ℂ) M ∈ Filter.map (fun i ↦ g i z) (U : Filter ι) := by
      rw [Filter.mem_map]
      exact Filter.univ_mem' fun i ↦ mem_closedBall_zero_iff.mpr (hg_le i z hz)
    obtain ⟨L, _, hL⟩ := hcomp.ultrafilter_le_nhds (U.map fun i ↦ g i z)
      (Filter.le_principal_iff.mpr hmem)
    have htend : Tendsto (fun i ↦ g i z) (U : Filter ι) (𝓝 L) := hL
    dsimp only [gLim]
    rwa [htend.limUnder_eq]
  have hle_lim : ∀ z ∈ ball (0 : ℂ) 1, ‖gLim z‖ ≤ M := fun z hz ↦
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hconv_val z hz))
      (Eventually.of_forall fun i ↦ hg_le i z hz)
  have hderiv_all : ∀ w₀ ∈ ball (0 : ℂ) 1,
      HasDerivAt gLim (limUnder (U : Filter ι) (fun i ↦ deriv (g i) w₀)) w₀ ∧
        Tendsto (fun i ↦ deriv (g i) w₀) (U : Filter ι)
          (𝓝 (limUnder (U : Filter ι) (fun i ↦ deriv (g i) w₀))) := by
    intro w₀ hw₀
    have hw₀1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
    set r : ℝ := (1 - ‖w₀‖) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hcl_sub : closedBall w₀ r ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖z - w₀‖ + ‖w₀‖ := by
        have := norm_add_le (z - w₀) w₀; rwa [sub_add_cancel] at this
      dsimp only [r] at hz
      linarith
    have hbd : ∀ i, ‖deriv (g i) w₀‖ ≤ 2 * M / r ∧
        ∀ z ∈ closedBall w₀ r,
          ‖g i z - g i w₀ - (z - w₀) * deriv (g i) w₀‖ ≤ (4 * M / r ^ 2) * ‖z - w₀‖ ^ 2 :=
      fun i ↦ holo_deriv_and_taylor_bound (hg_hol i) (hg_le i) hw₀
    set dLim : ℂ := limUnder (U : Filter ι) (fun i ↦ deriv (g i) w₀)
    have hd_tend : Tendsto (fun i ↦ deriv (g i) w₀) (U : Filter ι) (𝓝 dLim) := by
      have hcomp : IsCompact (closedBall (0 : ℂ) (2 * M / r)) :=
        ProperSpace.isCompact_closedBall 0 (2 * M / r)
      have hmem : closedBall (0 : ℂ) (2 * M / r) ∈
          Filter.map (fun i ↦ deriv (g i) w₀) (U : Filter ι) := by
        rw [Filter.mem_map]
        exact Filter.univ_mem' fun i ↦ mem_closedBall_zero_iff.mpr (hbd i).1
      obtain ⟨D, _, hD⟩ := hcomp.ultrafilter_le_nhds (U.map fun i ↦ deriv (g i) w₀)
        (Filter.le_principal_iff.mpr hmem)
      have htend : Tendsto (fun i ↦ deriv (g i) w₀) (U : Filter ι) (𝓝 D) := hD
      dsimp only [dLim]
      rwa [htend.limUnder_eq]
    have htaylor_lim : ∀ z ∈ closedBall w₀ r,
        ‖gLim z - gLim w₀ - (z - w₀) * dLim‖ ≤ (4 * M / r ^ 2) * ‖z - w₀‖ ^ 2 := by
      intro z hz
      have ht : Tendsto (fun i ↦ ‖g i z - g i w₀ - (z - w₀) * deriv (g i) w₀‖)
          (U : Filter ι) (𝓝 ‖gLim z - gLim w₀ - (z - w₀) * dLim‖) :=
        continuous_norm.continuousAt.tendsto.comp
          (((hconv_val z (hcl_sub hz)).sub (hconv_val w₀ hw₀)).sub (hd_tend.const_mul (z - w₀)))
      exact le_of_tendsto ht (Eventually.of_forall fun i ↦ (hbd i).2 z hz)
    have hhas : HasDerivAt gLim dLim w₀ := by
      rw [hasDerivAt_iff_tendsto]
      refine squeeze_zero' (g := fun z : ℂ ↦ (4 * M / r ^ 2) * ‖z - w₀‖)
        (Eventually.of_forall fun z ↦ by positivity) ?_ ?_
      · filter_upwards [closedBall_mem_nhds w₀ hr_pos] with z hz
        simp only [smul_eq_mul]
        by_cases hzw : z = w₀
        · subst hzw; simp
        · have hpos : 0 < ‖z - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
          calc ‖z - w₀‖⁻¹ * ‖gLim z - gLim w₀ - (z - w₀) * dLim‖
              ≤ ‖z - w₀‖⁻¹ * ((4 * M / r ^ 2) * ‖z - w₀‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (htaylor_lim z hz) (by positivity)
            _ = (4 * M / r ^ 2) * ‖z - w₀‖ := by field_simp
      · have h0 : Tendsto (fun z : ℂ ↦ (4 * M / r ^ 2) * ‖z - w₀‖)
            (𝓝 w₀) (𝓝 ((4 * M / r ^ 2) * ‖w₀ - w₀‖)) :=
          ((continuous_norm.comp (continuous_id.sub continuous_const)).const_mul _).continuousAt
        simpa using h0
    exact ⟨hhas, hd_tend⟩
  refine ⟨hconv_val, fun w₀ hw₀ ↦ (hderiv_all w₀ hw₀).1.differentiableAt.differentiableWithinAt,
    hle_lim, fun w₀ hw₀ ↦ ?_⟩
  rw [(hderiv_all w₀ hw₀).1.deriv]
  exact (hderiv_all w₀ hw₀).2

end MontelUltrafilter

/-! ### 2. Disc Möbius automorphisms -/

section DiscMobius

/-- The disc Möbius automorphism $\sigma_a(w) = \frac{a + w}{1 + \bar{a} w}$ sending $0$ to $a$. -/
noncomputable def hMobius (a w : ℂ) : ℂ := (a + w) / (1 + starRingEnd ℂ a * w)

/-- Explicit formula for `Complex.hMobius`. -/
theorem hMobius_def (a w : ℂ) : hMobius a w = (a + w) / (1 + starRingEnd ℂ a * w) := rfl

@[simp]
theorem discMobius_zero_right (a : ℂ) : hMobius a 0 = a := by
  simp [hMobius]

@[simp]
theorem discMobius_zero_left (w : ℂ) : hMobius 0 w = w := by
  simp [hMobius]

theorem one_add_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 + starRingEnd ℂ a * w ≠ 0 := by
  intro h0
  have h1 : starRingEnd ℂ a * w = -1 := eq_neg_of_add_eq_zero_right h0
  have h2 : ‖starRingEnd ℂ a * w‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_mul, norm_conj] at h2
  nlinarith [norm_nonneg a, norm_nonneg w]

theorem one_sub_norm_discMobius_sq {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 - ‖hMobius a w‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by
  have hneg : ‖-a‖ < 1 := by rwa [norm_neg]
  have hnorm_eq : ‖hMobius a w‖ = TauCeti.pseudoHyperbolicExpr w (-a) := by
    rw [hMobius_def, TauCeti.pseudoHyperbolicExpr_def]
    congr 1
    rw [map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  rw [hnorm_eq, TauCeti.one_sub_pseudoHyperbolicExpr_sq hw hneg, norm_neg, map_neg, neg_mul,
    sub_neg_eq_add, mul_comm (1 - ‖w‖ ^ 2)]

theorem norm_discMobius_lt_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    ‖hMobius a w‖ < 1 := by
  have hsq := one_sub_norm_discMobius_sq ha hw
  have hpos : 0 < 1 - ‖hMobius a w‖ ^ 2 := by
    rw [hsq]
    have h1 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
    have h2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
    have h3 : 0 < ‖1 + starRingEnd ℂ a * w‖ :=
      norm_pos_iff.mpr (one_add_conj_mul_ne_zero ha hw)
    positivity
  nlinarith [norm_nonneg (hMobius a w)]

theorem hMobius_mem_ball {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    hMobius a w ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr (norm_discMobius_lt_one (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hw))

theorem pseudoHyperbolicExpr_discMobius_pair {a w₁ w₂ : ℂ}
    (ha : ‖a‖ < 1) (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    TauCeti.pseudoHyperbolicExpr (hMobius a w₁) (hMobius a w₂) =
      TauCeti.pseudoHyperbolicExpr w₁ w₂ := by
  have hd₁ : 1 + starRingEnd ℂ a * w₁ ≠ 0 := one_add_conj_mul_ne_zero ha hw₁
  have hd₂ : 1 + starRingEnd ℂ a * w₂ ≠ 0 := one_add_conj_mul_ne_zero ha hw₂
  have hd₂c : 1 + a * starRingEnd ℂ w₂ ≠ 0 := by
    intro h0
    apply hd₂
    have := congrArg (starRingEnd ℂ) h0
    simpa [mul_comm] using this
  have h1a : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).ne'
  have hca : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
  have hnum : hMobius a w₁ - hMobius a w₂ =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (w₁ - w₂) /
        ((1 + starRingEnd ℂ a * w₁) * (1 + starRingEnd ℂ a * w₂)) := by
    dsimp only [hMobius]
    rw [div_sub_div _ _ hd₁ hd₂]
    congr 1
    push_cast
    linear_combination (w₂ - w₁) * hca
  have hden : 1 - starRingEnd ℂ (hMobius a w₂) * hMobius a w₁ =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - starRingEnd ℂ w₂ * w₁) /
        ((1 + a * starRingEnd ℂ w₂) * (1 + starRingEnd ℂ a * w₁)) := by
    dsimp only [hMobius]
    simp only [map_div₀, map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hd₂c hd₁)]
    congr 1
    push_cast
    linear_combination (starRingEnd ℂ w₂ * w₁ - 1) * hca
  have hnorm_d₂ : ‖1 + a * starRingEnd ℂ w₂‖ = ‖1 + starRingEnd ℂ a * w₂‖ := by
    rw [← norm_conj]; simp [mul_comm]
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    hnum, hden, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_d₂]
  have h1a_ne : ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ)‖ ≠ 0 := (norm_pos_iff.mpr h1a).ne'
  have hd₁_ne : ‖1 + starRingEnd ℂ a * w₁‖ ≠ 0 := (norm_pos_iff.mpr hd₁).ne'
  have hd₂_ne : ‖1 + starRingEnd ℂ a * w₂‖ ≠ 0 := (norm_pos_iff.mpr hd₂).ne'
  have hdw_ne : ‖1 - starRingEnd ℂ w₂ * w₁‖ ≠ 0 :=
    (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw₁.le hw₂).ne'
  rw [div_div_div_eq]
  have hnum_eq : ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ)‖ * ‖w₁ - w₂‖ *
        (‖1 + starRingEnd ℂ a * w₂‖ * ‖1 + starRingEnd ℂ a * w₁‖) =
      (‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ)‖ * ‖1 + starRingEnd ℂ a * w₁‖ * ‖1 + starRingEnd ℂ a * w₂‖) *
        ‖w₁ - w₂‖ := by ring
  have hden_eq : ‖1 + starRingEnd ℂ a * w₁‖ * ‖1 + starRingEnd ℂ a * w₂‖ *
        (‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ)‖ * ‖1 - starRingEnd ℂ w₂ * w₁‖) =
      (‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ)‖ * ‖1 + starRingEnd ℂ a * w₁‖ * ‖1 + starRingEnd ℂ a * w₂‖) *
        ‖1 - starRingEnd ℂ w₂ * w₁‖ := by ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero h1a_ne hd₁_ne) hd₂_ne)]

theorem pseudoHyperbolicExpr_hMobius {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    TauCeti.pseudoHyperbolicExpr (hMobius a w) a = ‖w‖ := by
  have h := pseudoHyperbolicExpr_discMobius_pair ha hw (by simp : ‖(0 : ℂ)‖ < 1)
  simpa [TauCeti.pseudoHyperbolicExpr_def] using h

theorem hasDerivAt_discMobius {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    HasDerivAt (hMobius a) (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ a * w) ^ 2) w := by
  have hden : 1 + starRingEnd ℂ a * w ≠ 0 := one_add_conj_mul_ne_zero ha hw
  have hnum_d : HasDerivAt (fun z : ℂ ↦ a + z) 1 w := (hasDerivAt_id w).const_add a
  have hden_d : HasDerivAt (fun z : ℂ ↦ 1 + starRingEnd ℂ a * z) (starRingEnd ℂ a) w := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) + starRingEnd ℂ a * z)
        (0 + starRingEnd ℂ a * 1) w :=
      (hasDerivAt_const w (1 : ℂ)).add ((hasDerivAt_id w).const_mul (starRingEnd ℂ a))
    simpa only [zero_add, mul_one] using h1
  have hquot := hnum_d.div hden_d hden
  have hnum_eq : 1 * (1 + starRingEnd ℂ a * w) - (a + w) * starRingEnd ℂ a =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hca : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
    push_cast; linear_combination -hca
  rw [hnum_eq] at hquot
  exact hquot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

theorem differentiableOn_discMobius {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (hMobius a) (ball (0 : ℂ) 1) :=
  fun _ hw ↦ (hasDerivAt_discMobius ha (mem_ball_zero_iff.mp hw)).differentiableAt
    |>.differentiableWithinAt

theorem deriv_discMobius_zero {a : ℂ} (ha : ‖a‖ < 1) :
    deriv (hMobius a) 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  simpa using (hasDerivAt_discMobius ha (by simp : ‖(0 : ℂ)‖ < 1)).deriv

/-- Chain-rule hyperbolic derivative identity for composed disc Möbius maps at $0$:
$\|(\sigma_a \circ \sigma_v)'(0)\| = 1 - \|\sigma_a(v)\|^2$. -/
theorem norm_deriv_comp_discMobius_zero {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    ‖deriv (fun u ↦ hMobius a (hMobius v u)) 0‖ = 1 - ‖hMobius a v‖ ^ 2 := by
  have hd_v : HasDerivAt (hMobius v) ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) 0 := by
    simpa using hasDerivAt_discMobius hv (by simp : ‖(0 : ℂ)‖ < 1)
  have hd_a : HasDerivAt (hMobius a)
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ a * v) ^ 2) (hMobius v 0) := by
    simpa using hasDerivAt_discMobius ha hv
  have hcomp := HasDerivAt.comp (0 : ℂ) hd_a hd_v
  rw [show (fun u ↦ hMobius a (hMobius v u)) = hMobius a ∘ hMobius v from rfl,
    hcomp.deriv, norm_mul, norm_div, norm_pow,
    Complex.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le,
    Complex.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hv).le,
    one_sub_norm_discMobius_sq ha hv, div_mul_eq_mul_div]

end DiscMobius

/-! ### 3. Ultrafilter characters and Hoffman analytic discs -/

section UltrafilterCharactersAndHoffmanDiscs

/-- Ultrafilter limit of a family of Gelfand characters in the compact character space
$\mathfrak{M}(H^\infty_b(B(0, 1)))$. -/
noncomputable def ultrafilterCharacter {ι : Type*} (U : Ultrafilter ι)
    (χ : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  Classical.choose (isCompact_univ.ultrafilter_le_nhds (U.map χ) (by simp))

theorem tendsto_ultrafilterCharacter {ι : Type*} (U : Ultrafilter ι)
    (χ : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    Tendsto χ (U : Filter ι) (𝓝 (ultrafilterCharacter U χ)) :=
  (Classical.choose_spec (isCompact_univ.ultrafilter_le_nhds (U.map χ) (by simp))).2

theorem tendsto_ultrafilterCharacter_apply {ι : Type*} (U : Ultrafilter ι)
    (χ : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Tendsto (fun i ↦ χ i f) (U : Filter ι) (𝓝 (ultrafilterCharacter U χ f)) :=
  ((WeakDual.eval_continuous f).comp continuous_subtype_val).continuousAt.tendsto.comp
    (tendsto_ultrafilterCharacter U χ)

@[simp]
theorem ultrafilterCharacter_apply {ι : Type*} (U : Ultrafilter ι)
    (χ : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ultrafilterCharacter U χ f = limUnder (U : Filter ι) (fun i ↦ χ i f) :=
  (tendsto_ultrafilterCharacter_apply U χ f).limUnder_eq.symm

theorem ultrafilterCharacter_eq_of_tendsto {ι : Type*} (U : Ultrafilter ι)
    {χ : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (h : Tendsto χ (U : Filter ι) (𝓝 φ)) :
    ultrafilterCharacter U χ = φ :=
  tendsto_nhds_unique (tendsto_ultrafilterCharacter U χ) h

theorem ultrafilterCharacter_mem_of_isClosed {ι : Type*} (U : Ultrafilter ι)
    {χ : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {K : Set (characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))}
    (hK : IsClosed K) (hmem : ∀ᶠ i in (U : Filter ι), χ i ∈ K) :
    ultrafilterCharacter U χ ∈ K :=
  hK.mem_of_tendsto (tendsto_ultrafilterCharacter U χ) hmem

theorem gleasonDist_ultrafilterCharacter_le {ι : Type*} (U : Ultrafilter ι)
    (χ₁ χ₂ : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) {c : ℝ}
    (h : ∀ᶠ i in (U : Filter ι), gleasonDist (χ₁ i) (χ₂ i) ≤ c) :
    gleasonDist (ultrafilterCharacter U χ₁) (ultrafilterCharacter U χ₂) ≤ c := by
  refine gleasonDist_le_of_forall fun f hf ↦ ?_
  have ht : Tendsto (fun i ↦ ‖χ₁ i f - χ₂ i f‖) (U : Filter ι)
      (𝓝 ‖ultrafilterCharacter U χ₁ f - ultrafilterCharacter U χ₂ f‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((tendsto_ultrafilterCharacter_apply U χ₁ f).sub
        (tendsto_ultrafilterCharacter_apply U χ₂ f))
  refine le_of_tendsto ht ?_
  filter_upwards [h] with i hi
  exact (norm_sub_le_gleasonDist (χ₁ i) (χ₂ i) hf).trans hi

/-- Every Gelfand character $\varphi \in \mathfrak{M}(H^\infty_b(B(0, 1)))$ is the weak-$*$ limit
of point-evaluation characters along an ultrafilter on $B(0, 1)$, by Carleson's corona theorem
(`Complex.denseRange_evalCharacter_ball_pure`). -/
theorem exists_ultrafilter_evalCharacter_tendsto
    (φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    ∃ U : Ultrafilter (ball (0 : ℂ) 1),
      Tendsto evalCharacter (U : Filter (ball (0 : ℂ) 1)) (𝓝 φ) := by
  have hcl : φ ∈ closure (Set.range (evalCharacter (Ω := ball (0 : ℂ) 1))) :=
    denseRange_evalCharacter_ball_pure φ
  have hne : Filter.NeBot (Filter.comap (evalCharacter (Ω := ball (0 : ℂ) 1)) (𝓝 φ)) := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    obtain ⟨_, hws, ⟨w, rfl⟩⟩ := mem_closure_iff_nhds.mp hcl s hs
    exact ⟨w, hws⟩
  exact ⟨Ultrafilter.of (Filter.comap evalCharacter (𝓝 φ)),
    (Filter.map_mono (Ultrafilter.of_le _)).trans Filter.tendsto_comap⟩

/-- The *Hoffman analytic disc* $L_{\mathcal{U}, z}(w) := \lim_{i \to \mathcal{U}}
\delta_{\sigma_{z_i}(w)} \in \mathfrak{M}(H^\infty_b(B(0, 1)))$ associated to an ultrafilter
$\mathcal{U}$ and a family $z : \iota \to B(0, 1)$. -/
noncomputable def hoffmanDisc {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1)
    (w : ball (0 : ℂ) 1) : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  ultrafilterCharacter U fun i ↦
    evalCharacter ⟨hMobius (z i).1 w.1, hMobius_mem_ball (z i).2 w.2⟩

theorem hoffmanDisc_def {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1)
    (w : ball (0 : ℂ) 1) :
    hoffmanDisc U z w =
      ultrafilterCharacter U (fun i ↦
        evalCharacter ⟨hMobius (z i).1 w.1, hMobius_mem_ball (z i).2 w.2⟩) := rfl

@[simp]
theorem hoffmanDisc_zero {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1) :
    hoffmanDisc U z ⟨0, mem_ball_self zero_lt_one⟩ =
      ultrafilterCharacter U (fun i ↦ evalCharacter (z i)) := by
  dsimp only [hoffmanDisc]
  congr 1; ext i; congr 1; apply Subtype.ext; simp

theorem gleasonDist_hoffmanDisc_le {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1)
    (w₁ w₂ : ball (0 : ℂ) 1) :
    gleasonDist (hoffmanDisc U z w₁) (hoffmanDisc U z w₂) ≤
      1 + TauCeti.pseudoHyperbolicExpr w₁.1 w₂.1 := by
  refine gleasonDist_ultrafilterCharacter_le U _ _ (Eventually.of_forall fun i ↦ ?_)
  have h1 := gleasonDist_evalCharacter_le
    ⟨hMobius (z i).1 w₁.1, hMobius_mem_ball (z i).2 w₁.2⟩
    ⟨hMobius (z i).1 w₂.1, hMobius_mem_ball (z i).2 w₂.2⟩
  rwa [pseudoHyperbolicExpr_discMobius_pair (mem_ball_zero_iff.mp (z i).2)
    (mem_ball_zero_iff.mp w₁.2) (mem_ball_zero_iff.mp w₂.2)] at h1

theorem inSameGleasonPart_hoffmanDisc {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1)
    (w₁ w₂ : ball (0 : ℂ) 1) :
    InSameGleasonPart (hoffmanDisc U z w₁) (hoffmanDisc U z w₂) := by
  rw [inSameGleasonPart_iff]
  have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball w₁.2 w₂.2
  exact (gleasonDist_hoffmanDisc_le U z w₁ w₂).trans_lt (by linarith)

/-- Scalar evaluation $w \mapsto L_{\mathcal{U}, z}(w)(f)$ of $f \in H^\infty_b(B(0, 1))$ on a
Hoffman analytic disc (extended by $0$ outside $B(0, 1)$). -/
noncomputable def hoffmanDiscMap {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ℂ) : ℂ :=
  by classical exact if hw : w ∈ ball (0 : ℂ) 1 then hoffmanDisc U z ⟨w, hw⟩ f else 0

@[simp]
theorem hoffmanDiscMap_of_mem {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hoffmanDiscMap U z f w = hoffmanDisc U z ⟨w, hw⟩ f := by
  classical simp [hoffmanDiscMap, hw]

@[simp]
theorem hoffmanDiscMap_of_notMem {ι : Type*} (U : Ultrafilter ι) (z : ι → ball (0 : ℂ) 1)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    hoffmanDiscMap U z f w = 0 := by
  classical simp [hoffmanDiscMap, hw]

/-- Holomorphicity, uniform norm bound, and derivative convergence at $0$ for `hoffmanDiscMap`. -/
theorem hoffmanDiscMap_holomorphic_and_deriv {ι : Type*} (U : Ultrafilter ι)
    (z : ι → ball (0 : ℂ) 1) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (hoffmanDiscMap U z f) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖hoffmanDiscMap U z f w‖ ≤ ‖f‖) ∧
      Tendsto (fun i ↦ (1 - ‖(z i).1‖ ^ 2) * ‖deriv (bcfZeroExtend f.1) (z i).1‖)
        (U : Filter ι) (𝓝 ‖deriv (hoffmanDiscMap U z f) 0‖) := by
  let g : ι → ℂ → ℂ := fun i w ↦ bcfZeroExtend f.1 (hMobius (z i).1 w)
  have hg_hol : ∀ i, DifferentiableOn ℂ (g i) (ball (0 : ℂ) 1) := fun i ↦
    (isBoundedHolomorphicOn_bcfZeroExtend f).1.comp
      (differentiableOn_discMobius (mem_ball_zero_iff.mp (z i).2))
      (fun w hw ↦ hMobius_mem_ball (z i).2 hw)
  have hg_le : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, ‖g i w‖ ≤ ‖f‖ := fun i w _ ↦
    norm_bcfZeroExtend_le_norm f _
  obtain ⟨hconv, hhol, hle, hderiv⟩ :=
    montel_ultrafilter_holomorphic_and_deriv U g hg_hol hg_le
  have heqOn : EqOn (hoffmanDiscMap U z f)
      (fun w ↦ limUnder (U : Filter ι) (fun i ↦ g i w)) (ball (0 : ℂ) 1) := by
    intro w hw
    rw [hoffmanDiscMap_of_mem U z f hw, hoffmanDisc_def, ultrafilterCharacter_apply]
    congr 1; ext i
    dsimp only [g]
    rw [evalCharacter_apply, bcfZeroExtend_of_mem f.1 (hMobius_mem_ball (z i).2 hw)]
  have hhol' : DifferentiableOn ℂ (hoffmanDiscMap U z f) (ball (0 : ℂ) 1) :=
    hhol.congr heqOn
  have hle' : ∀ w ∈ ball (0 : ℂ) 1, ‖hoffmanDiscMap U z f w‖ ≤ ‖f‖ := fun w hw ↦ by
    rw [heqOn hw]; exact hle w hw
  have hderiv0_eq : deriv (hoffmanDiscMap U z f) 0 =
      deriv (fun w ↦ limUnder (U : Filter ι) (fun i ↦ g i w)) 0 :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heqOn)
  have hderiv_gi : ∀ i, ‖deriv (g i) 0‖ =
      (1 - ‖(z i).1‖ ^ 2) * ‖deriv (bcfZeroExtend f.1) (z i).1‖ := by
    intro i
    have hzi : ‖(z i).1‖ < 1 := mem_ball_zero_iff.mp (z i).2
    have hdf : DifferentiableAt ℂ (bcfZeroExtend f.1) (hMobius (z i).1 0) := by
      rw [discMobius_zero_right]
      exact (isBoundedHolomorphicOn_bcfZeroExtend f).1.differentiableAt
        (isOpen_ball.mem_nhds (z i).2)
    have hdm : HasDerivAt (hMobius (z i).1) ((1 - ‖(z i).1‖ ^ 2 : ℝ) : ℂ) 0 := by
      simpa using hasDerivAt_discMobius hzi (by simp : ‖(0 : ℂ)‖ < 1)
    have hcomp := HasDerivAt.comp (0 : ℂ) hdf.hasDerivAt hdm
    have hgi_eq : deriv (g i) 0 = deriv (bcfZeroExtend f.1) (z i).1 *
        ((1 - ‖(z i).1‖ ^ 2 : ℝ) : ℂ) := by
      rw [show g i = bcfZeroExtend f.1 ∘ hMobius (z i).1 from rfl, hcomp.deriv,
        discMobius_zero_right]
    rw [hgi_eq, norm_mul,
      Complex.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzi).le, mul_comm]
  refine ⟨hhol', hle', ?_⟩
  rw [hderiv0_eq]
  have ht := continuous_norm.continuousAt.tendsto.comp (hderiv 0 (mem_ball_self zero_lt_one))
  exact ht.congr fun i ↦ hderiv_gi i

end UltrafilterCharactersAndHoffmanDiscs

/-! ### 4. Gleason contraction bound and forward CNBP non-vanishing -/

section GleasonContractionAndForwardCNBP

/-- Character evaluation on a Frostman shift:
$\varphi(B_w) = (\varphi(B) - w) / (1 - \bar{w} \varphi(B))$. -/
theorem character_frostmanShift_apply
    (φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))
    (w : ball (0 : ℂ) 1) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (hf : ‖f‖ ≤ 1) :
    φ (frostmanShift w f hf) = (φ f - w.1) / (1 - starRingEnd ℂ w.1 * φ f) := by
  have hrel : (1 - starRingEnd ℂ w.1 • f) * frostmanShift w f hf =
      f - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) w.1 := by
    apply Subtype.ext; ext z
    have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    have hfz : ‖f.1 z‖ ≤ 1 := (BoundedContinuousFunction.norm_coe_le_norm f.1 z).trans hf
    have hden : 1 - starRingEnd ℂ w.1 * f.1 z ≠ 0 :=
      norm_pos_iff.mp (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hfz hw_lt)
    change (1 - starRingEnd ℂ w.1 * f.1 z) * (frostmanShift w f hf).1 z = f.1 z - w.1
    rw [coe_frostmanShift_apply, mul_div_cancel₀ _ hden]
  have hφ_rel := congrArg φ hrel
  simp only [map_mul, map_sub, map_one, map_smul, smul_eq_mul, AlgHomClass.commutes,
    Algebra.algebraMap_self, RingHom.id_apply] at hφ_rel
  have hden_φ : 1 - starRingEnd ℂ w.1 * φ f ≠ 0 :=
    norm_pos_iff.mp (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      ((norm_character_apply_le φ f).trans hf) (mem_ball_zero_iff.mp w.2))
  exact eq_div_of_mul_eq hden_φ (by rw [mul_comm]; exact hφ_rel)

/-- **Sharp Gleason-part contraction**: if $\rho_G(\varphi, \psi) = d < 2$, $\|f\| \le 1$, and
$\varphi(f) = 0$, then $\|\psi(f)\| \le \frac{4d}{4 + d^2} < 1$. -/
theorem norm_apply_le_of_gleasonDist_lt_two
    {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (h : gleasonDist φ ψ < 2) {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : ‖f‖ ≤ 1) (hφ : φ f = 0) :
    ‖ψ f‖ ≤ 4 * gleasonDist φ ψ / (4 + gleasonDist φ ψ ^ 2) := by
  set d : ℝ := gleasonDist φ ψ
  have hd_nn : 0 ≤ d := gleasonDist_nonneg φ ψ
  have hden4 : 0 < 4 + d ^ 2 := by positivity
  by_cases hψ0 : ψ f = 0
  · rw [hψ0, norm_zero]; positivity
  set r : ℝ := ‖ψ f‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hψ0
  have hr_le : r ≤ 1 := (norm_character_apply_le ψ f).trans hf
  set t : ℝ := d / 2
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  have ht_lt : t < 1 := by dsimp only [t]; linarith
  let c : ℂ := ((t / r : ℝ) : ℂ) * ψ f
  have hc_norm : ‖c‖ = t := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), div_mul_cancel₀ t hr_pos.ne']
  let w : ball (0 : ℂ) 1 := ⟨c, mem_ball_zero_iff.mpr (hc_norm.symm ▸ ht_lt)⟩
  let g : HInftyBanachAlg (ball (0 : ℂ) 1) := frostmanShift w f hf
  have hg_norm : ‖g‖ ≤ 1 := norm_frostmanShift_le_one w f hf
  have hφg : φ g = -c := by
    rw [character_frostmanShift_apply, hφ]; simp [w]
  have hc_mul_ψ : starRingEnd ℂ c * ψ f = ((t * r : ℝ) : ℂ) := by
    dsimp only [c]
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    congr 1; dsimp only [r]; field_simp
  have h1tr_pos : 0 < 1 - t * r := by nlinarith
  have h1tr_ne : ((1 - t * r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1tr_pos.ne'
  have hψg : ψ g = (((1 - t / r) / (1 - t * r) : ℝ) : ℂ) * ψ f := by
    rw [character_frostmanShift_apply]
    change (ψ f - c) / (1 - starRingEnd ℂ c * ψ f) = _
    rw [hc_mul_ψ]
    dsimp only [c]
    rw [show ψ f - ((t / r : ℝ) : ℂ) * ψ f = ((1 - t / r : ℝ) : ℂ) * ψ f by push_cast; ring,
      show (1 : ℂ) - ((t * r : ℝ) : ℂ) = ((1 - t * r : ℝ) : ℂ) by push_cast; ring,
      mul_div_right_comm, ← Complex.ofReal_div]
  have hdiff : ψ g - φ g = (((1 - t ^ 2) / (1 - t * r) : ℝ) : ℂ) * ψ f := by
    rw [hψg, hφg, sub_neg_eq_add]
    dsimp only [c]
    rw [← add_mul, ← Complex.ofReal_add]
    congr 1; congr 1
    field_simp
    ring
  have hdiff_norm : ‖ψ g - φ g‖ = r * (1 - t ^ 2) / (1 - t * r) := by
    rw [hdiff, norm_mul, Complex.norm_of_nonneg (div_nonneg (by nlinarith) h1tr_pos.le)]
    dsimp only [r]; ring
  have hle_d : ‖ψ g - φ g‖ ≤ d := by
    rw [norm_sub_rev]
    exact norm_sub_le_gleasonDist φ ψ hg_norm
  rw [hdiff_norm, div_le_iff₀ h1tr_pos] at hle_d
  rw [le_div_iff₀ hden4]
  have halg : r * (4 + d ^ 2) = 4 * (r * (1 - t ^ 2) + d * t * r) := by dsimp only [t]; ring
  nlinarith

/-- Any two characters in the same Gleason part satisfy a uniform contraction strictly below $1$
on the unit ball of the kernel of the first character. -/
theorem exists_lt_one_of_inSameGleasonPart
    {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (h : InSameGleasonPart φ ψ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ‖f‖ ≤ 1 → φ f = 0 → ‖ψ f‖ ≤ ρ := by
  set d : ℝ := gleasonDist φ ψ
  have hd_nn : 0 ≤ d := gleasonDist_nonneg φ ψ
  have hd_lt : d < 2 := h
  refine ⟨4 * d / (4 + d ^ 2), by positivity, ?_, fun f hf hφ ↦
    norm_apply_le_of_gleasonDist_lt_two h hf hφ⟩
  rw [div_lt_one (by positivity : 0 < 4 + d ^ 2)]
  nlinarith

/-- **Open neighborhood of zeros of non-constant interpolating Blaschke products avoids
$X_{\mathrm{triv}}$**: every non-constant interpolating Blaschke product $b$ admits $\eta > 0$
such that $\|\varphi(b)\| < \eta \implies \varphi \notin X_{\mathrm{triv}}$. -/
theorem notMem_trivialGleasonLocus_of_norm_lt_of_isInterpolatingBlaschkeElement
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsInterpolatingBlaschkeElement b)
    (hzero : ∃ w₀ : ball (0 : ℂ) 1, b.1 w₀ = 0) :
    ∃ η : ℝ, 0 < η ∧
      ∀ φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)),
        ‖φ b‖ < η → φ ∉ trivialGleasonLocus := by
  obtain ⟨η, c, hη, hc, hderiv_lb⟩ :=
    exists_deriv_lower_bound_of_isInterpolatingBlaschkeElement hb hzero
  refine ⟨η, hη, fun φ hφ_lt htriv ↦ ?_⟩
  obtain ⟨U, hU⟩ := exists_ultrafilter_evalCharacter_tendsto φ
  have hφ_eq : ultrafilterCharacter U evalCharacter = φ :=
    ultrafilterCharacter_eq_of_tendsto U hU
  have hev_lt : ∀ᶠ w in (U : Filter (ball (0 : ℂ) 1)), ‖b.1 w‖ < η := by
    have ht : Tendsto (fun w : ball (0 : ℂ) 1 ↦ ‖b.1 w‖) (U : Filter (ball (0 : ℂ) 1)) (𝓝 ‖φ b‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (((WeakDual.eval_continuous b).comp continuous_subtype_val).continuousAt.tendsto.comp hU)
    exact ht.eventually (gt_mem_nhds hφ_lt)
  have hev_ge : ∀ᶠ w in (U : Filter (ball (0 : ℂ) 1)),
      c ≤ (1 - ‖w.1‖ ^ 2) * ‖deriv (bcfZeroExtend b.1) w.1‖ := by
    filter_upwards [hev_lt] with w hw
    exact hderiv_lb w hw
  obtain ⟨_, _, htend_d⟩ := hoffmanDiscMap_holomorphic_and_deriv U id b
  have hd_ge : c ≤ ‖deriv (hoffmanDiscMap U id b) 0‖ := ge_of_tendsto htend_d hev_ge
  -- Since `φ ∈ trivialGleasonLocus`, `hoffmanDisc U id w = φ` for every `w ∈ ball 0 1`,
  -- contradicting `‖deriv (hoffmanDiscMap U id b) 0‖ ≥ c > 0`.
  have hconst : hoffmanDiscMap U id b =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ φ b := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
    rw [hoffmanDiscMap_of_mem U id b hw]
    have hsame : InSameGleasonPart φ (hoffmanDisc U id ⟨w, hw⟩) := by
      have h0 : hoffmanDisc U id ⟨0, mem_ball_self zero_lt_one⟩ = φ := by
        rw [hoffmanDisc_zero]; exact hφ_eq
      rw [← h0]
      exact inSameGleasonPart_hoffmanDisc U id ⟨0, mem_ball_self zero_lt_one⟩ ⟨w, hw⟩
    rw [htriv (hoffmanDisc U id ⟨w, hw⟩) hsame]
  have hd_zero : deriv (hoffmanDiscMap U id b) 0 = 0 := by
    rw [hconst.deriv_eq, deriv_const]
  rw [hd_zero, norm_zero] at hd_ge
  linarith

/-- Every interpolating Blaschke element is non-vanishing on $X_{\mathrm{triv}}$. -/
theorem forall_trivialGleasonLocus_ne_zero_of_isInterpolatingBlaschkeElement
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsInterpolatingBlaschkeElement b) :
    ∀ φ ∈ trivialGleasonLocus, φ b ≠ 0 := by
  by_cases hzero : ∃ w₀ : ball (0 : ℂ) 1, b.1 w₀ = 0
  · obtain ⟨η, hη, havoid⟩ :=
      notMem_trivialGleasonLocus_of_norm_lt_of_isInterpolatingBlaschkeElement hb hzero
    intro φ hφ h0
    exact havoid φ (by rw [h0, norm_zero]; exact hη) hφ
  · intro φ _
    rcases hb with ⟨u, s, hs, rfl⟩ | ⟨u, z, hz, rfl⟩
    · have hs_empty : s = ∅ := by
        by_contra hne
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have ha1 : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hs a ha)
        apply hzero ⟨⟨a, ha1⟩, ?_⟩
        have hmem : a ∈ s.val := ha
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
        rw [coe_finiteBlaschkeHInfty_apply, ht, blaschkeProduct_cons, blaschkeFactor_self,
          zero_mul]
      have hconst : finiteBlaschkeHInfty u hs =
          algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
        apply Subtype.ext; ext w
        simp [hs_empty, coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def,
          Algebra.algebraMap_eq_smul_one]
      rw [hconst, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact Circle.coe_ne_zero u
    · exfalso
      exact hzero ⟨⟨z 0, hz.1 0⟩, (coe_blaschkeSeqHInfty_eq_zero_iff u hz.isBlaschkeSeq
        ⟨z 0, hz.1 0⟩).mpr ⟨0, rfl⟩⟩

/-- **Forward direction of Hoffman–Guillory–Izuchi–Sarason**: every Carleson–Newman Blaschke
element is non-vanishing on $X_{\mathrm{triv}}$. -/
theorem forall_trivialGleasonLocus_ne_zero_of_isCarlesonNewmanBlaschke
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B) :
    ∀ φ ∈ trivialGleasonLocus, φ B ≠ 0 := by
  obtain ⟨L, hL, rfl⟩ := hB
  intro φ hφ
  rw [map_list_prod]
  exact List.prod_ne_zero fun hmem ↦ by
    rcases List.mem_map.mp hmem with ⟨b, hbL, hb0⟩
    exact forall_trivialGleasonLocus_ne_zero_of_isInterpolatingBlaschkeElement (hL b hbL) φ hφ hb0

end GleasonContractionAndForwardCNBP

end Complex
