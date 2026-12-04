/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszJumpLaw
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Convexity of the Renormalized Newtonian Potential and the Escape Theorem

This module proves the core Nazarov–Tolsa–Volberg reflectionless rigidity mechanism for measures
with vanishing Riesz field gradient `rieszFieldGrad n μ = 0` on `Eᶜ`:

1. `integral_fderiv_rieszDiff_inner_nonpos`: clamped integration by parts across the paired
   reduced boundaries of the complementary components of `Eᶜ` shows
   $\int \partial_e \psi \, \langle V, e \rangle \, dx \le 0$ for every $\psi \in C^1_c$ with
   $\psi \ge 0$.
2. `integral_rieszPotential_secondDeriv_nonneg` and `convexOn_of_integral_secondDeriv_nonneg`:
   combining with the distributional gradient identity gives $\int \Psi \, \partial_e^2 \psi \ge 0$,
   which by mollification implies global convexity of $\Psi$.
3. `convexOn_rieszPotential` and `norm_rieszDiff_le_of_convexOn`: the renormalized Newtonian
   potential $\Psi$ is convex on all of $\mathbb{R}^{n+1}$, and the supporting-hyperplane secant
   bound yields local uniform boundedness of $V = \nabla \Psi$ on $E^c \cap B(0, R)$.
4. `measure_comap_absolutelyContinuous_sum_variationMeasure`: unclamped divergence pairing proves
   that $\mu|_{B(0, R)}$ is absolutely continuous with respect to $\sum_k \sigma_k$.
5. `ae_tendsto_bilateralBeta_zero_of_rieszFieldGrad_zero` (**Escape Theorem**): for every $n$-ADR
   measure $\mu$ on $E$ with `rieszFieldGrad n μ = 0` on $E^c$,
   $\mathrm{b}\beta_\infty(E; x, r) \to 0$ as $r \to 0^+$ for $\mu$-almost every $x$.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff Convolution

namespace MeasureTheory

variable {n : ℕ}

/-- Clamping `t ↦ max (-M) (min M t)` is monotone and shrinks absolute value for `0 ≤ M`. -/
private lemma abs_clamp_le {M t : ℝ} (hM : 0 ≤ M) : |max (-M) (min M t)| ≤ |t| := by
  rcases le_total t (-M) with h1 | h1
  · have hmin : min M t = t := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1, abs_neg, abs_of_nonneg hM, abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hM,
        abs_of_nonneg (by linarith)]
      exact h2

private lemma abs_clamp_le_const {M t : ℝ} (hM : 0 ≤ M) : |max (-M) (min M t)| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp_mono {M a b : ℝ} (hab : a ≤ b) :
    max (-M) (min M a) ≤ max (-M) (min M b) :=
  max_le_max_left (-M) (min_le_min_left M hab)

private lemma exists_affine_on_component_seq {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_conn : ∀ k, IsPreconnected (U k))
    (hU_sub : ∀ k, U k ⊆ Eᶜ) (k : ℕ) :
    ∃ (v : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ),
      (∀ x ∈ U k, rieszDiff n μ x z₀ = v) ∧
      ((U k).Nonempty → ∀ x ∈ closure (U k), rieszPotential n μ z₀ x = c + ⟪v, x⟫) := by
  by_cases hne : (U k).Nonempty
  · obtain ⟨v, c, hV, hΨ⟩ := rieszPotential_affine_on_component hn hμ hδ₀ hz₀
      (hU_open k) (hU_conn k) hne (fun x hx ↦ hμ_supp x (hU_sub k hx))
      (fun x hx ↦ hH_zero x (hU_sub k hx))
    exact ⟨v, c, hV, fun _ ↦ hΨ⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, 0, fun x hx ↦ by simp [hne] at hx, fun h ↦ by simp [hne] at h⟩

/-- **Clamped directional IBP inequality**: if `rieszFieldGrad n μ = 0` on `Eᶜ`, then for every
direction `e` and every nonnegative test function `ψ ∈ C^1_c`,
`∫ ∂_e ψ(x) * ⟪rieszDiff n μ x z₀, e⟫ dx ≤ 0`. -/
lemma integral_fderiv_rieszDiff_inner_nonpos {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    (e : EuclideanSpace ℝ (Fin (n + 1)))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    ∫ x, fderiv ℝ ψ x e * ⟪rieszDiff n μ x z₀, e⟫ ∂volume ≤ 0 := by
  classical
  obtain ⟨R, hR, hψs⟩ : ∃ R > 0, tsupport ψ ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := hψc.isBounded.subset_ball 0
    exact ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨U, hU_open, hU_conn, hU_disj, hU_union, _⟩ :=
    exists_seq_open_connected_components hE_closed
  have hU_sub : ∀ k, U k ⊆ Eᶜ := fun k x hx ↦ by
    rw [← hU_union]; exact Set.mem_iUnion.mpr ⟨k, hx⟩
  choose v c hV_eq hΨ_eq using
    exists_affine_on_component_seq hn hμ hμ_supp hδ₀ hz₀ hH_zero hU_open hU_conn hU_sub
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
  let σ : Measure Ω := Measure.sum σ_k
  have hpair := ae_reducedBoundary_pairing hn hE_closed hE_haus hU_open hU_disj hU_union hR
  -- Clamped sequence `M : ℕ`
  let a : ℕ → ℕ → ℝ := fun M k ↦ max (-(M : ℝ)) (min (M : ℝ) ⟪v k, e⟫)
  let g : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun M x ↦
    max (-(M : ℝ)) (min (M : ℝ) ⟪rieszDiff n μ x z₀, e⟫)
  have hstep : ∀ M : ℕ, ∫ x, fderiv ℝ ψ x e * g M x ∂volume ≤ 0 := fun M ↦ by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hibp := integral_piecewiseConst_fderiv_apply_eq hE_closed hE_haus hU_open hU_disj
      hU_union hR (a := a M) (M := (M : ℝ)) (fun k ↦ abs_clamp_le_const hM0) (g := g M)
      (fun k x hx ↦ by dsimp only [g, a]; rw [hV_eq k x hx]) e hψ hψc hψs
    rw [hibp]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hpair] with y hy
    obtain ⟨i, j, hij, hyi, hyj, hν_opp, hrni, hrnj, hrn_other⟩ := hy
    have hUi_ne : (U i).Nonempty := by
      have hcl : (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ closure (U i) :=
        mem_closure_of_mem_reducedBoundary hn hyi
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hcl
    have hUj_ne : (U j).Nonempty := by
      have hcl : (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ closure (U j) :=
        mem_closure_of_mem_reducedBoundary hn hyj
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hcl
    obtain ⟨hjump, hlam_nn, _⟩ := jump_eq_smul_outerNormal_and_nonneg hn hμ hE_closed hE_haus
      hμ_supp hδ₀ hz₀ (hU_open i) (hU_open j) (hU_sub i) (hU_sub j)
      (hV_eq i) (hΨ_eq i hUi_ne) (hΨ_eq j hUj_ne) hyi hyj hν_opp
    set ν := TauCeti.outerNormal volume Ω (U i) y
    have hterm_zero : ∀ k, k ∉ ({i, j} : Finset ℕ) →
        a M k * ((σ_k k).rnDeriv σ y).toReal * ⟪e, TauCeti.outerNormal volume Ω (U k) y⟫ = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hrn_other k hk.1 hk.2, ENNReal.toReal_zero, mul_zero, zero_mul]
    have htsum_eq : ∑' k, a M k * ((σ_k k).rnDeriv σ y).toReal *
          ⟪e, TauCeti.outerNormal volume Ω (U k) y⟫ =
        (2 : ℝ)⁻¹ * (a M i - a M j) * ⟪e, ν⟫ := by
      rw [tsum_eq_sum hterm_zero, Finset.sum_pair hij.ne]
      have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by simp
      rw [hrni, hrnj, hhalf, hν_opp, inner_neg_right]
      ring
    change ψ y * ∑' k, a M k * ((σ_k k).rnDeriv σ y).toReal *
        ⟪e, TauCeti.outerNormal volume Ω (U k) y⟫ ≤ 0
    rw [htsum_eq]
    refine mul_nonpos_of_nonneg_of_nonpos (hψ_nn y) ?_
    have hdiff_in : ⟪v j, e⟫ - ⟪v i, e⟫ = ⟪v j - v i, ν⟫ * ⟪e, ν⟫ := by
      rw [← inner_sub_left]
      conv_lhs => rw [hjump]
      rw [real_inner_smul_left, real_inner_comm e ν]
    have hprod_le : (a M i - a M j) * ⟪e, ν⟫ ≤ 0 := by
      rcases le_total 0 ⟪e, ν⟫ with hge | hle
      · have hv_le : ⟪v i, e⟫ ≤ ⟪v j, e⟫ := by
          have hnn : 0 ≤ ⟪v j - v i, ν⟫ * ⟪e, ν⟫ := mul_nonneg hlam_nn hge
          linarith
        have ha_le : a M i ≤ a M j := clamp_mono hv_le
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha_le) hge
      · have hv_le : ⟪v j, e⟫ ≤ ⟪v i, e⟫ := by
          have hnp : ⟪v j - v i, ν⟫ * ⟪e, ν⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_nn hle
          linarith
        have ha_le : a M j ≤ a M i := clamp_mono hv_le
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha_le) hle
    nlinarith
  -- Pass to the limit M → ∞ via DCT
  have hψ'_cont : Continuous (fun x ↦ fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ'_supp : HasCompactSupport (fun x ↦ fderiv ℝ ψ x e) :=
    hψc.fderiv_apply (𝕜 := ℝ) e
  obtain ⟨C_ψ, hC_ψ⟩ := hψ'_cont.norm.bounded_above_of_compact_support hψ'_supp.norm
  have hC_ψ' : ∀ x, |fderiv ℝ ψ x e| ≤ max C_ψ 0 := fun x ↦
    (by simpa [Real.norm_eq_abs] using hC_ψ x : |fderiv ℝ ψ x e| ≤ C_ψ).trans (le_max_left _ _)
  set B : ℝ := max C_ψ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hV_int : IntegrableOn (fun x ↦ rieszDiff n μ x z₀)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) volume :=
    integrableOn_rieszDiff_ball hμ hδ₀ hz₀ 0 hR
  let bound : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).indicator
      (fun x ↦ B * (‖rieszDiff n μ x z₀‖ * ‖e‖))
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hV_int.norm.mul_const ‖e‖).const_mul B
  have hzero_out : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R →
      fderiv ℝ ψ x e = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ ψ y e) fun hm ↦
      hx (hψs (tsupport_fderiv_apply_subset (𝕜 := ℝ) e hm))
  have hmeas_M : ∀ M : ℕ,
      AEStronglyMeasurable (fun x ↦ fderiv ℝ ψ x e * g M x) volume := fun M ↦ by
    have heq : (fun x ↦ fderiv ℝ ψ x e * g M x) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).indicator
          (fun x ↦ fderiv ℝ ψ x e * g M x) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hzero_out x hx, zero_mul]
    rw [heq, aestronglyMeasurable_indicator_iff measurableSet_ball]
    have h1 : AEStronglyMeasurable (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)) :=
      continuous_inner.comp_aestronglyMeasurable
        (hV_int.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
    have h2 : AEStronglyMeasurable (g M)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)) :=
      aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf h1)
    exact hψ'_cont.aestronglyMeasurable.mul h2
  have hdom_M : ∀ M : ℕ, ∀ᵐ x ∂volume, ‖fderiv ℝ ψ x e * g M x‖ ≤ bound x := fun M ↦
    ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
      · dsimp only [bound]
        rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        calc |fderiv ℝ ψ x e| * |g M x|
            ≤ B * |⟪rieszDiff n μ x z₀, e⟫| :=
              mul_le_mul (hC_ψ' x) (abs_clamp_le (Nat.cast_nonneg M)) (abs_nonneg _) hB0
          _ ≤ B * (‖rieszDiff n μ x z₀‖ * ‖e‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hB0
      · dsimp only [bound]
        rw [Set.indicator_of_notMem hx, hzero_out x hx, zero_mul, norm_zero]
  have hlim_pt : ∀ᵐ x ∂volume, Tendsto (fun M : ℕ ↦ fderiv ℝ ψ x e * g M x)
      atTop (𝓝 (fderiv ℝ ψ x e * ⟪rieszDiff n μ x z₀, e⟫)) := ae_of_all _ fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |⟪rieszDiff n μ x z₀, e⟫|
    filter_upwards [Filter.eventually_ge_atTop N] with M hMN
    have hle : |⟪rieszDiff n μ x z₀, e⟫| ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hMN)
    obtain ⟨h1, h2⟩ := abs_le.mp hle
    dsimp only [g]
    rw [min_eq_right h2, max_eq_right h1]
  have htend := tendsto_integral_of_dominated_convergence bound hmeas_M hbound_int hdom_M hlim_pt
  exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- **Distributional second-derivative nonnegativity of the renormalized Newtonian potential**:
if `rieszFieldGrad n μ = 0` on `Eᶜ`, then `∫ Ψ * ∂_e² ψ ≥ 0` for every unit vector `e` and every
nonnegative `ψ ∈ C^2_c`. -/
lemma integral_rieszPotential_secondDeriv_nonneg {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    0 ≤ ∫ x, rieszPotential n μ z₀ x *
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y e) x e ∂volume := by
  have hde_c1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y e) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hde_supp : HasCompactSupport (fun y ↦ fderiv ℝ ψ y e) :=
    hψc.fderiv_apply (𝕜 := ℝ) e
  rw [integral_rieszPotential_fderiv_eq hn hμ hE_closed hE_haus hμ_supp hδ₀ hz₀ e he hde_c1
    hde_supp]
  have hcomm : (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫ * fderiv ℝ ψ x e) =
      fun x ↦ fderiv ℝ ψ x e * ⟪rieszDiff n μ x z₀, e⟫ :=
    funext fun x ↦ mul_comm _ _
  rw [hcomm, neg_nonneg]
  exact integral_fderiv_rieszDiff_inner_nonpos hn hμ hE_closed hE_haus hμ_supp hδ₀ hz₀ hH_zero e
    (hψ.of_le (by norm_num)) hψc hψ_nn

/-- **Distributional convexity criterion**: a continuous function `Ψ : ℝ^{n+1} → ℝ` satisfying
`∫ Ψ * ∂_e² ψ ≥ 0` for all unit vectors `e` and all nonnegative `ψ ∈ C^2_c` is convex on `univ`. -/
lemma convexOn_of_integral_secondDeriv_nonneg
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hΨ : Continuous Ψ)
    (hsec : ∀ (e : EuclideanSpace ℝ (Fin (n + 1))), ‖e‖ = 1 →
      ∀ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∀ x, 0 ≤ ψ x) →
        0 ≤ ∫ x, Ψ x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e) x e ∂volume) :
    ConvexOn ℝ Set.univ Ψ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  by_cases hxy : y = x
  · subst hxy
    have h1 : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    rw [h1, ← add_smul, hab, one_smul]
  set d : ℝ := ‖y - x‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set e : EuclideanSpace ℝ (Fin (n + 1)) := d⁻¹ • (y - x)
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  -- Mollify `Ψ` by shrinking smooth bumps `φ k`
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    ⟨((k : ℝ) + 1)⁻¹ / 2, ((k : ℝ) + 1)⁻¹, by positivity, by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith⟩
  have hφ_tend : Tendsto (fun k : ℕ ↦ (φ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by simp [φ, one_div]
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hflip : L.flip = L := by ext; simp [L]
  have hconv_eq : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))),
      ((φ k).normed volume ⋆[L, volume] Ψ) z =
        (Ψ ⋆[L, volume] (φ k).normed volume) z := fun k z ↦ by
    have h := congrFun (convolution_flip (L := L) (μ := volume) (f := Ψ)
      (g := (φ k).normed volume)) z
    rwa [hflip] at h
  -- Each mollification `Ψ_k = Ψ ⋆ ρ_k` is convex along the line `γ(t) = x + t • e`.
  have hconv_k : ∀ k : ℕ,
      (Ψ ⋆[L, volume] (φ k).normed volume) (a • x + b • y) ≤
        a * (Ψ ⋆[L, volume] (φ k).normed volume) x +
          b * (Ψ ⋆[L, volume] (φ k).normed volume) y := fun k ↦ by
    let ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := (φ k).normed volume
    have hρ_c2 : ContDiff ℝ 2 ρ := (φ k).contDiff_normed
    have hρ_c1 : ContDiff ℝ 1 ρ := (φ k).contDiff_normed
    have hρ_supp : HasCompactSupport ρ := (φ k).hasCompactSupport_normed
    have hρ_nn : ∀ z, 0 ≤ ρ z := (φ k).nonneg_normed
    let ρ₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ fderiv ℝ ρ z e
    have hρ₁_c1 : ContDiff ℝ 1 ρ₁ :=
      (hρ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hρ₁_supp : HasCompactSupport ρ₁ := hρ_supp.fderiv_apply (𝕜 := ℝ) e
    let ρ₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ fderiv ℝ ρ₁ z e
    let G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := Ψ ⋆[L, volume] ρ
    let G₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := Ψ ⋆[L, volume] ρ₁
    let G₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := Ψ ⋆[L, volume] ρ₂
    have hG_fd : ∀ z, HasFDerivAt G ((Ψ ⋆[L.precompR (EuclideanSpace ℝ (Fin (n + 1))), volume]
        fderiv ℝ ρ) z) z := fun z ↦
      hρ_supp.hasFDerivAt_convolution_right L hΨ.locallyIntegrable hρ_c1 z
    have hG₁_fd : ∀ z, HasFDerivAt G₁ ((Ψ ⋆[L.precompR (EuclideanSpace ℝ (Fin (n + 1))), volume]
        fderiv ℝ ρ₁) z) z := fun z ↦
      hρ₁_supp.hasFDerivAt_convolution_right L hΨ.locallyIntegrable hρ₁_c1 z
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ x + t • e
    have hγ_d : ∀ t : ℝ, HasDerivAt γ e t := fun t ↦ by
      have h := ((hasDerivAt_id t).smul_const e).const_add x
      rwa [one_smul] at h
    have hf' : ∀ t : ℝ, HasDerivAt (G ∘ γ) (G₁ (γ t)) t := fun t ↦ by
      have hc := (hG_fd (γ t)).comp_hasDerivAt t (hγ_d t)
      have heq : (Ψ ⋆[L.precompR (EuclideanSpace ℝ (Fin (n + 1))), volume] fderiv ℝ ρ) (γ t) e =
          G₁ (γ t) :=
        convolution_precompR_apply L hΨ.locallyIntegrable (hρ_supp.fderiv ℝ)
          (hρ_c1.continuous_fderiv one_ne_zero) (γ t) e
      rwa [heq] at hc
    have hf'' : ∀ t : ℝ, HasDerivAt (G₁ ∘ γ) (G₂ (γ t)) t := fun t ↦ by
      have hc := (hG₁_fd (γ t)).comp_hasDerivAt t (hγ_d t)
      have heq : (Ψ ⋆[L.precompR (EuclideanSpace ℝ (Fin (n + 1))), volume] fderiv ℝ ρ₁) (γ t) e =
          G₂ (γ t) :=
        convolution_precompR_apply L hΨ.locallyIntegrable (hρ₁_supp.fderiv ℝ)
          (hρ₁_c1.continuous_fderiv one_ne_zero) (γ t) e
      rwa [heq] at hc
    have hG₂_nn : ∀ z, 0 ≤ G₂ z := fun z ↦ by
      let ψ_z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u ↦ ρ (z - u)
      have hψz_c2 : ContDiff ℝ 2 ψ_z := hρ_c2.comp (contDiff_const.sub contDiff_id)
      have hψz_supp : HasCompactSupport ψ_z :=
        hρ_supp.comp_homeomorph (Homeomorph.subLeft z)
      have hψz_nn : ∀ u, 0 ≤ ψ_z u := fun u ↦ hρ_nn (z - u)
      have hsub_fd : ∀ u, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ z - w)
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) u := fun u ↦
        (hasFDerivAt_const z u).sub (hasFDerivAt_id u) |>.congr_fderiv (by simp)
      have hd1 : ∀ u, fderiv ℝ ψ_z u e = -ρ₁ (z - u) := fun u ↦ by
        have hcomp : HasFDerivAt ψ_z
            ((fderiv ℝ ρ (z - u)).comp
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))) u :=
          (hρ_c1.differentiable one_ne_zero (z - u)).hasFDerivAt.comp u (hsub_fd u)
        rw [hcomp.fderiv]
        simp [ρ₁]
      have hd2 : ∀ u, fderiv ℝ (fun w ↦ fderiv ℝ ψ_z w e) u e = ρ₂ (z - u) := fun u ↦ by
        have hfun : (fun w ↦ fderiv ℝ ψ_z w e) = fun w ↦ -ρ₁ (z - w) := funext hd1
        rw [hfun]
        have hcomp0 := ((hρ₁_c1.differentiable one_ne_zero (z - u)).hasFDerivAt.comp u
          (hsub_fd u)).neg
        have hcomp : HasFDerivAt (fun w ↦ -ρ₁ (z - w))
            (-((fderiv ℝ ρ₁ (z - u)).comp
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))))) u :=
          hcomp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        rw [hcomp.fderiv]
        simp [ρ₂]
      have hG2_eq : G₂ z = ∫ u, Ψ u * fderiv ℝ (fun w ↦ fderiv ℝ ψ_z w e) u e ∂volume := by
        dsimp only [G₂]
        rw [convolution_def]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [← hd2 u]
        simp [L]
      rw [hG2_eq]
      exact hsec e he ψ_z hψz_c2 hψz_supp hψz_nn
    have hline_conv : ConvexOn ℝ Set.univ (G ∘ γ) :=
      convexOn_of_hasDerivWithinAt2_nonneg convex_univ
        (continuous_iff_continuousAt.mpr fun t ↦ (hf' t).continuousAt).continuousOn
        (fun t _ ↦ (hf' t).hasDerivWithinAt)
        (fun t _ ↦ (hf'' t).hasDerivWithinAt)
        (fun t _ ↦ hG₂_nn (γ t))
    have hγ0 : γ 0 = x := by simp [γ]
    have hγd : γ d = y := by
      dsimp only [γ, e]
      rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
    have hγ_comb : γ (a * 0 + b * d) = a • x + b • y := by
      dsimp only [γ, e]
      rw [mul_zero, zero_add, smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one,
        smul_sub]
      have ha1 : a = 1 - b := by linarith
      rw [ha1, sub_smul, one_smul]
      abel
    have hstep := hline_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ d) ha hb hab
    simp only [Function.comp_apply, smul_eq_mul, hγ0, hγd, hγ_comb] at hstep
    exact hstep
  -- Pass to the limit k → ∞ via `ContDiffBump.convolution_tendsto_right_of_continuous`
  have hlim_z : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun k : ℕ ↦ (Ψ ⋆[L, volume] (φ k).normed volume) z) atTop (𝓝 (Ψ z)) := fun z ↦ by
    have ht := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ_tend hΨ z
    exact ht.congr fun k ↦ hconv_eq k z
  exact le_of_tendsto_of_tendsto' (hlim_z (a • x + b • y))
    (((hlim_z x).const_mul a).add ((hlim_z y).const_mul b)) hconv_k

/-- **Global convexity of the renormalized Newtonian potential**: if `rieszFieldGrad n μ = 0` on
`Eᶜ`, then `rieszPotential n μ z₀` is convex on all of `ℝ^{n+1}`. -/
lemma convexOn_rieszPotential {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0) :
    ConvexOn ℝ Set.univ (rieszPotential n μ z₀) :=
  convexOn_of_integral_secondDeriv_nonneg (continuous_rieszPotential hn hμ hδ₀ hz₀)
    fun _ he _ hψ hψc hψ_nn ↦
      integral_rieszPotential_secondDeriv_nonneg hn hμ hE_closed hE_haus hμ_supp hδ₀ hz₀ hH_zero
        he hψ hψc hψ_nn

/-- **Supporting-hyperplane secant bound**: convexity and continuity of `rieszPotential n μ z₀`
imply that `rieszDiff n μ · z₀` is uniformly bounded on `Eᶜ ∩ ball 0 R` for every `R > 0`. -/
lemma norm_rieszDiff_le_of_convexOn {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {R : ℝ} (_hR : 0 < R) :
    ∃ M > 0, ∀ x ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      ‖rieszDiff n μ x z₀‖ ≤ M := by
  have hΨ_cont := continuous_rieszPotential hn hμ hδ₀ hz₀
  have hΨ_conv := convexOn_rieszPotential hn hμ hE_closed hE_haus hμ_supp hδ₀ hz₀ hH_zero
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (R + 1)).exists_bound_of_continuousOn
      hΨ_cont.continuousOn
  set M_Ψ : ℝ := max M₀ 1
  have hM_Ψ_pos : 0 < M_Ψ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΨ_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (R + 1),
      |rieszPotential n μ z₀ y| ≤ M_Ψ := fun y hy ↦
    (by simpa [Real.norm_eq_abs] using hM₀ y hy : |rieszPotential n μ z₀ y| ≤ M₀).trans
      (le_max_left _ _)
  refine ⟨2 * M_Ψ, by positivity, fun x ⟨hxE, hxB⟩ ↦ ?_⟩
  set v := rieszDiff n μ x z₀
  by_cases hv : v = 0
  · rw [hv, norm_zero]; positivity
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set e : EuclideanSpace ℝ (Fin (n + 1)) := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨δ, hδ, hx_null⟩ := hμ_supp x hxE
  set δ_m : ℝ := min δ δ₀
  have hδ_m : 0 < δ_m := lt_min hδ hδ₀
  have hfd := hasFDerivAt_rieszPotential hn hμ hδ_m
    (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hx_null)
    (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀)
  let f : ℝ → ℝ := fun t ↦ rieszPotential n μ z₀ (x + t • e)
  have hf_d0 : HasDerivAt f ‖v‖ 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      rwa [one_smul] at h
    have hfd0 : HasFDerivAt (rieszPotential n μ z₀) (innerSL ℝ v) (x + (0 : ℝ) • e) := by
      simpa [v] using hfd
    have hc := hfd0.comp_hasDerivAt 0 hγ
    have hin : (innerSL ℝ v) e = ‖v‖ := by
      dsimp only [e]
      rw [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv_pos.ne']
    rw [hin] at hc
    exact hc
  have hslope_tend : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 ‖v‖) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hf_d0
    refine (h1.mono_left (nhdsWithin_mono 0
      (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht ↦ ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field, div_eq_inv_mul]
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t - f 0) / t ≤ f 1 - f 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hcomb : x + t • e = (1 - t) • x + t • (x + e) := by
      rw [sub_smul, one_smul, smul_add]; abel
    have hconv_t : f t ≤ (1 - t) * f 0 + t * f 1 := by
      have hc : rieszPotential n μ z₀ ((1 - t) • x + t • (x + e)) ≤
          (1 - t) • rieszPotential n μ z₀ x + t • rieszPotential n μ z₀ (x + e) :=
        hΨ_conv.2 (Set.mem_univ x) (Set.mem_univ (x + e)) (by linarith) ht0.le (by ring)
      simpa [f, hcomb] using hc
    rw [div_le_iff₀ ht0]
    linarith
  have hv_le : ‖v‖ ≤ f 1 - f 0 := le_of_tendsto hslope_tend hslope_le
  have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (R + 1) := by
    rw [Metric.mem_ball, dist_zero_right] at hxB
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hxe_mem : x + e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (R + 1) := by
    rw [Metric.mem_ball, dist_zero_right] at hxB
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x + e‖ ≤ ‖x‖ + ‖e‖ := norm_add_le x e
      _ ≤ R + 1 := by rw [he]; linarith
  have h1 : |f 1| ≤ M_Ψ := by simpa [f] using hΨ_bd (x + e) hxe_mem
  have h0 : |f 0| ≤ M_Ψ := by simpa [f] using hΨ_bd x hx_mem
  calc ‖v‖ ≤ f 1 - f 0 := hv_le
    _ ≤ |f 1| + |f 0| := by linarith [le_abs_self (f 1), neg_le_abs (f 0)]
    _ ≤ M_Ψ + M_Ψ := add_le_add h1 h0
    _ = 2 * M_Ψ := by ring

/-- Helper for absolute continuity on an open ball `Ω = B(0, R)`: if `c * ∫ φ dμ_Ω = ∫ φ * ρ dσ`
for every `φ ∈ C^∞_c(B(0, R))` with `c > 0` and bounded measurable `ρ`, then `μ_Ω ≪ σ`. -/
private lemma absolutelyContinuous_of_forall_integral_eq_aux {R c M : ℝ} (hR : 0 < R) (hc : 0 < c)
    (_hM : 0 ≤ M)
    (μ_Ω σ τ : Measure (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    [IsFiniteMeasure μ_Ω] [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (hτ : τ = μ_Ω + σ)
    {ρ : (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ σ) (hρ_bd : ∀ᵐ y ∂σ, ‖ρ y‖ ≤ M)
    (heq : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 R →
        c * ∫ y, φ y ∂μ_Ω = ∫ y, φ y * ρ y ∂σ) :
    μ_Ω ≪ σ := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hμ_ac : μ_Ω ≪ τ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [hτ, add_apply, add_eq_zero] at hs; exact hs.1
  have hσ_ac : σ ≪ τ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [hτ, add_apply, add_eq_zero] at hs; exact hs.2
  have hρ_int_σ : Integrable ρ σ := (integrable_const M).mono' hρ_meas hρ_bd
  have h1_int_μ : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ_Ω := integrable_const 1
  have hf1_int : Integrable (fun y : Ω ↦ c * (μ_Ω.rnDeriv τ y).toReal) τ := by
    have h := (integrable_toReal_rnDeriv_mul_iff hμ_ac).mpr h1_int_μ
    simpa only [mul_one] using h.const_mul c
  have hf2_int : Integrable (fun y : Ω ↦ (σ.rnDeriv τ y).toReal * ρ y) τ :=
    (integrable_toReal_rnDeriv_mul_iff hσ_ac).mpr hρ_int_σ
  let f : Ω → ℝ := fun y ↦ c * (μ_Ω.rnDeriv τ y).toReal - (σ.rnDeriv τ y).toReal * ρ y
  have hf_int : Integrable f τ := hf1_int.sub hf2_int
  have hf_zero : f =ᵐ[τ] 0 := by
    refine ae_eq_zero_of_forall_integral_contDiff_smul_eq_zero hR hf_int fun φ hφ hφc hφs ↦ ?_
    obtain ⟨Bφ, hBφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
    have hφ_bd : ∀ y : Ω, ‖φ y‖ ≤ Bφ := fun y ↦ hBφ y
    have hφ_cont : Continuous (fun y : Ω ↦ φ y) := hφ.continuous.comp continuous_subtype_val
    have hφ_int_μ : Integrable (fun y : Ω ↦ φ y) μ_Ω :=
      (integrable_const Bφ).mono' hφ_cont.aestronglyMeasurable (ae_of_all _ hφ_bd)
    have hφρ_int_σ : Integrable (fun y : Ω ↦ φ y * ρ y) σ := by
      refine (integrable_const (max Bφ 0 * M)).mono' (hφ_cont.aestronglyMeasurable.mul hρ_meas) ?_
      filter_upwards [hρ_bd] with y hy
      rw [norm_mul]
      exact mul_le_mul ((hφ_bd y).trans (le_max_left _ _)) hy (norm_nonneg _) (le_max_right _ _)
    have hterm1 : Integrable (fun y : Ω ↦ c * ((μ_Ω.rnDeriv τ y).toReal * φ y)) τ :=
      ((integrable_toReal_rnDeriv_mul_iff hμ_ac).mpr hφ_int_μ).const_mul c
    have hterm2 : Integrable (fun y : Ω ↦ (σ.rnDeriv τ y).toReal * (φ y * ρ y)) τ :=
      (integrable_toReal_rnDeriv_mul_iff hσ_ac).mpr hφρ_int_σ
    have hfun_eq : (fun y : Ω ↦ φ y • f y) =
        fun y ↦ c * ((μ_Ω.rnDeriv τ y).toReal * φ y) -
          (σ.rnDeriv τ y).toReal * (φ y * ρ y) := by
      funext y; dsimp only [f]; rw [smul_eq_mul]; ring
    rw [hfun_eq, integral_sub hterm1 hterm2, integral_const_mul,
      integral_toReal_rnDeriv_mul hμ_ac, integral_toReal_rnDeriv_mul hσ_ac, heq φ hφ hφc hφs,
      sub_self]
  refine Measure.AbsolutelyContinuous.mk fun s hs hσs ↦ ?_
  have hσ_rn_zero : ∫⁻ y in s, σ.rnDeriv τ y ∂τ = 0 := by
    rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq σ τ hσ_ac, hσs]
  have hσ_rn_ae : ∀ᵐ y ∂(τ.restrict s), σ.rnDeriv τ y = 0 :=
    (lintegral_eq_zero_iff' (Measure.measurable_rnDeriv σ τ).aemeasurable).mp hσ_rn_zero
  have hμ_rn_ae : ∀ᵐ y ∂(τ.restrict s), μ_Ω.rnDeriv τ y = 0 := by
    filter_upwards [ae_restrict_of_ae hf_zero, hσ_rn_ae,
      ae_restrict_of_ae (Measure.rnDeriv_lt_top μ_Ω τ)] with y hy0 hσ0 hlt
    have h1 : c * (μ_Ω.rnDeriv τ y).toReal = 0 := by
      have hy : c * (μ_Ω.rnDeriv τ y).toReal - (σ.rnDeriv τ y).toReal * ρ y = 0 := hy0
      rw [hσ0, ENNReal.toReal_zero, zero_mul, sub_zero] at hy
      exact hy
    have htr0 : (μ_Ω.rnDeriv τ y).toReal = 0 := (mul_eq_zero.mp h1).resolve_left hc.ne'
    exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right hlt.ne
  have hμ_lint : ∫⁻ y in s, μ_Ω.rnDeriv τ y ∂τ = μ_Ω s := by
    rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq μ_Ω τ hμ_ac]
  rw [← hμ_lint, lintegral_congr_ae hμ_rn_ae, lintegral_zero]

/-- Helper: on `Ω = B(0, R)`, `((σ_k k).rnDeriv σ y).toReal • outerNormal` agrees `σ`-a.e. with
`((σ_k k).rnDeriv σ y).toReal • (-polarDensity)`, hence is `AEStronglyMeasurable`. -/
private lemma ae_rnDeriv_smul_outerNormal_eq_neg_polarDensity {R : ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (σ_k : ℕ → Measure (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    (σ : Measure (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    (hσ_k : σ_k = fun k ↦ TauCeti.variationMeasure volume
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ((U k).indicator 1))
    (hσ : σ = Measure.sum σ_k)
    [∀ k, IsFiniteMeasure (σ_k k)] [IsFiniteMeasure σ] (k : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    (fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal • TauCeti.outerNormal volume Ω (U k) y) =ᵐ[σ]
      fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal •
        (-TauCeti.polarDensity volume Ω ((U k).indicator 1) y) := by
  intro Ω
  have hσ_ac : σ_k k ≪ σ := by
    rw [hσ]
    exact Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.sum_apply _ hs] at h0
      exact tsum_eq_zero_iff.mp h0 k
  let A : Set Ω := {y | TauCeti.outerNormal volume Ω (U k) y ≠
    -TauCeti.polarDensity volume Ω ((U k).indicator 1) y}
  have hA_null : σ_k k A = 0 := by
    rw [hσ_k]
    simpa [A, ae_iff] using TauCeti.ae_outerNormal_eq (μ := volume) (Ω := Ω) (s := U k)
  let B : Set Ω := toMeasurable (σ_k k) A
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable (σ_k k) A
  have hB_null : σ_k k B = 0 := by rw [measure_toMeasurable]; exact hA_null
  have hlint : ∫⁻ y in B, (σ_k k).rnDeriv σ y ∂σ = 0 := by
    rw [← withDensity_apply _ hB_meas, Measure.withDensity_rnDeriv_eq (σ_k k) σ hσ_ac, hB_null]
  have hae_B : ∀ᵐ y ∂σ, y ∈ B → (σ_k k).rnDeriv σ y = 0 := by
    have h : ∀ᵐ y ∂(σ.restrict B), (σ_k k).rnDeriv σ y = 0 :=
      (lintegral_eq_zero_iff' ((σ_k k).measurable_rnDeriv σ).aemeasurable).mp hlint
    rwa [ae_restrict_iff' hB_meas] at h
  filter_upwards [hae_B] with y hy
  by_cases hyB : y ∈ B
  · simp [hy hyB]
  · have hnotA : y ∉ A := fun hA ↦ hyB (subset_toMeasurable (σ_k k) A hA)
    dsimp only [A] at hnotA
    rw [not_not.mp hnotA]

/-- **Absolute continuity of `μ` on `B(0, R)` with respect to the total boundary variation `σ`**:
if `rieszFieldGrad n μ = 0` on `Eᶜ`, then `μ.comap Subtype.val ≪ Measure.sum σ_k` on
`Ω = B(0, R)` for any component decomposition `⋃ k, U k = Eᶜ`. -/
lemma measure_comap_absolutelyContinuous_sum_variationMeasure {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤)
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_conn : ∀ k, IsPreconnected (U k))
    (hU_disj : Pairwise (Function.onFun Disjoint U)) (hU_union : ⋃ k, U k = Eᶜ)
    {R : ℝ} (hR : 0 < R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
    let σ : Measure Ω := Measure.sum σ_k
    μ.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1))) ≪ σ := by
  classical
  intro Ω σ_k σ
  have hU_sub : ∀ k, U k ⊆ Eᶜ := fun k x hx ↦ by
    rw [← hU_union]; exact Set.mem_iUnion.mpr ⟨k, hx⟩
  obtain ⟨M, hM_pos, hV_bd⟩ := norm_rieszDiff_le_of_convexOn hn hμ hE_closed hE_haus hμ_supp
    hδ₀ hz₀ hH_zero hR
  choose v c hV_eq hΨ_eq using
    exists_affine_on_component_seq hn hμ hμ_supp hδ₀ hz₀ hH_zero hU_open hU_conn hU_sub
  -- Keep `v k` on components meeting `B(0, R)`, zero elsewhere, giving uniform bound `‖w k‖ ≤ M`.
  let w : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
    if (U k ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).Nonempty then v k else 0
  have hw_bd : ∀ k, ‖w k‖ ≤ M := fun k ↦ by
    dsimp only [w]
    split_ifs with hne
    · obtain ⟨x, hxU, hxB⟩ := hne
      rw [← hV_eq k x hxU]
      exact hV_bd x ⟨hU_sub k hxU, hxB⟩
    · rw [norm_zero]; exact hM_pos.le
  -- Finite measure instances
  obtain ⟨_, htv_lt, hv_eq, hσ_lt⟩ :=
    tsum_variationMeasure_univ_lt_top hE_closed hU_open hU_disj hU_union hR (hE_haus R hR)
  have hfin_k : ∀ k, IsFiniteMeasure (σ_k k) :=
    fun k ↦ ⟨by rw [hv_eq k, TauCeti.perimeter_def]; exact htv_lt k⟩
  have hfin_σ : IsFiniteMeasure σ := ⟨hσ_lt⟩
  let μ_Ω : Measure Ω := μ.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1)))
  have hfin_μ : IsFiniteMeasure μ_Ω := by
    refine ⟨?_⟩
    have hme : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1))) :=
      MeasurableEmbedding.subtype_coe measurableSet_ball
    rw [Measure.comap_apply _ hme.injective (fun s hs ↦ hme.measurableSet_image.mpr hs) _
      MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact (hμ.2 0 R hR).trans_lt ENNReal.ofReal_lt_top
  let τ : Measure Ω := μ_Ω + σ
  have hfin_τ : IsFiniteMeasure τ := ⟨by
    change μ_Ω Set.univ + σ Set.univ < ⊤
    exact ENNReal.add_lt_top.mpr ⟨hfin_μ.measure_univ_lt_top, hfin_σ.measure_univ_lt_top⟩⟩
  -- Define boundary density `ρ` from orthonormal basis sum
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let ρ_m : Fin (n + 1) → Ω → ℝ := fun m y ↦
    ∑' k, ⟪w k, b m⟫ * ((σ_k k).rnDeriv σ y).toReal * ⟪b m, TauCeti.outerNormal volume Ω (U k) y⟫
  let ρ : Ω → ℝ := fun y ↦ - ∑ m : Fin (n + 1), ρ_m m y
  have hpair := ae_reducedBoundary_pairing hn hE_closed hE_haus hU_open hU_disj hU_union hR
  have houter_eq : ∀ k,
      (fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal • TauCeti.outerNormal volume Ω (U k) y) =ᵐ[σ]
        fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal •
          (-TauCeti.polarDensity volume Ω ((U k).indicator 1) y) := fun k ↦
    @ae_rnDeriv_smul_outerNormal_eq_neg_polarDensity n R U σ_k σ rfl rfl hfin_k hfin_σ k
  have hρm_meas : ∀ m, AEStronglyMeasurable (ρ_m m) σ := fun m ↦ by
    refine AEStronglyMeasurable.tsum fun k ↦ ?_
    have hterm_eq : (fun y : Ω ↦ ⟪w k, b m⟫ * ((σ_k k).rnDeriv σ y).toReal *
          ⟪b m, TauCeti.outerNormal volume Ω (U k) y⟫) =ᵐ[σ]
        fun y : Ω ↦ ⟪w k, b m⟫ * ⟪b m, ((σ_k k).rnDeriv σ y).toReal •
          (-TauCeti.polarDensity volume Ω ((U k).indicator 1) y)⟫ := by
      filter_upwards [houter_eq k] with y hy
      rw [← hy, real_inner_smul_right]; ring
    have hmeas_rhs : Measurable (fun y : Ω ↦ ⟪w k, b m⟫ * ⟪b m, ((σ_k k).rnDeriv σ y).toReal •
        (-TauCeti.polarDensity volume Ω ((U k).indicator 1) y)⟫) := by
      have hp : Measurable (fun y : Ω ↦ ((σ_k k).rnDeriv σ y).toReal •
          (-TauCeti.polarDensity volume Ω ((U k).indicator 1) y)) :=
        ((σ_k k).measurable_rnDeriv σ).ennreal_toReal.smul (TauCeti.measurable_polarDensity.neg)
      exact measurable_const.mul (continuous_inner.measurable.comp (measurable_const.prodMk hp))
    exact hmeas_rhs.aestronglyMeasurable.congr hterm_eq.symm
  have hρm_bd : ∀ m, ∀ᵐ y : Ω ∂σ, ‖ρ_m m y‖ ≤ M := fun m ↦ by
    filter_upwards [hpair] with y ⟨i, j, hij, hyi, _, hν_opp, hrni, hrnj, hrn_other⟩
    have hterm_zero : ∀ k, k ∉ ({i, j} : Finset ℕ) →
        ⟪w k, b m⟫ * ((σ_k k).rnDeriv σ y).toReal *
          ⟪b m, TauCeti.outerNormal volume Ω (U k) y⟫ = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hrn_other k hk.1 hk.2, ENNReal.toReal_zero, mul_zero, zero_mul]
    have hval : ρ_m m y = (2 : ℝ)⁻¹ * ⟪w i - w j, b m⟫ *
        ⟪b m, TauCeti.outerNormal volume Ω (U i) y⟫ := by
      dsimp only [ρ_m]
      rw [tsum_eq_sum hterm_zero, Finset.sum_pair hij.ne, hrni, hrnj, hν_opp, inner_neg_right,
        inner_sub_left]
      have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by simp
      rw [hhalf]; ring
    rw [hval, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have h1 : |⟪w i - w j, b m⟫| ≤ 2 * M := by
      calc |⟪w i - w j, b m⟫| ≤ ‖w i - w j‖ * ‖b m‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖w i‖ + ‖w j‖) * 1 := by
            rw [b.orthonormal.1 m]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) zero_le_one
        _ ≤ (M + M) * 1 := by linarith [hw_bd i, hw_bd j]
        _ = 2 * M := by ring
    have h2 : |⟪b m, TauCeti.outerNormal volume Ω (U i) y⟫| ≤ 1 := by
      calc |⟪b m, TauCeti.outerNormal volume Ω (U i) y⟫|
          ≤ ‖b m‖ * ‖TauCeti.outerNormal volume Ω (U i) y‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [b.orthonormal.1 m, TauCeti.norm_outerNormal hyi, mul_one]
    calc (2 : ℝ)⁻¹ * |⟪w i - w j, b m⟫| * |⟪b m, TauCeti.outerNormal volume Ω (U i) y⟫|
        ≤ (2 : ℝ)⁻¹ * (2 * M) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by positivity)
      _ = M := by ring
  have hρ_meas : AEStronglyMeasurable ρ σ :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦ hρm_meas m).neg
  have hρ_bd : ∀ᵐ y : Ω ∂σ, ‖ρ y‖ ≤ ((n + 1 : ℕ) : ℝ) * M := by
    have hall : ∀ᵐ y : Ω ∂σ, ∀ m : Fin (n + 1), ‖ρ_m m y‖ ≤ M := ae_all_iff.mpr hρm_bd
    filter_upwards [hall] with y hy
    dsimp only [ρ]
    rw [norm_neg]
    calc ‖∑ m : Fin (n + 1), ρ_m m y‖
        ≤ ∑ m : Fin (n + 1), ‖ρ_m m y‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin (n + 1), M := Finset.sum_le_sum fun m _ ↦ hy m
      _ = ((n + 1 : ℕ) : ℝ) * M := by simp
  -- Distributional pairing identity for every φ ∈ C^∞_c(B(0, R))
  have hpairing : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 R →
        divConst n * ∫ y, φ y ∂μ_Ω = ∫ y, φ y * ρ y ∂σ := fun φ hφ hφc hφs ↦ by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hvolE : volume E = 0 :=
      volume_eq_zero_of_hausdorffMeasure_inter_ball_lt_top hE_closed hE_haus
    have hV_int : IntegrableOn (fun x ↦ rieszDiff n μ x z₀)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) volume :=
      integrableOn_rieszDiff_ball hμ hδ₀ hz₀ 0 hR
    have hcoord_ibp : ∀ m : Fin (n + 1),
        ∫ x, fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫ ∂volume =
          ∫ y : Ω, φ y * ρ_m m y ∂σ := fun m ↦ by
      let g_m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
        if h : ∃ k, x ∈ U k then ⟪w (Classical.choose h), b m⟫ else 0
      have hg_eq : ∀ k, ∀ x ∈ U k, g_m x = ⟪w k, b m⟫ := fun k x hx ↦ by
        dsimp only [g_m]
        split_ifs with h
        · have hkeq : Classical.choose h = k := by
            by_contra hne
            exact Set.disjoint_left.mp (hU_disj hne) (Classical.choose_spec h) hx
          rw [hkeq]
        · exact (h ⟨k, hx⟩).elim
      have ha_bd : ∀ k, |⟪w k, b m⟫| ≤ M := fun k ↦ by
        calc |⟪w k, b m⟫| ≤ ‖w k‖ * ‖b m‖ := abs_real_inner_le_norm _ _
          _ ≤ M * 1 := by
            rw [b.orthonormal.1 m]; exact mul_le_mul_of_nonneg_right (hw_bd k) zero_le_one
          _ = M := mul_one M
      have hibp := integral_piecewiseConst_fderiv_apply_eq hE_closed hE_haus hU_open hU_disj
        hU_union hR (a := fun k ↦ ⟪w k, b m⟫) (M := M) ha_bd hg_eq (b m) hφ1 hφc hφs
      rw [← hibp]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hvolE] with x hxE
      by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
      · have hxU : x ∈ ⋃ k, U k := by rwa [hU_union]
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
        have hwk : w k = v k := by
          dsimp only [w]; split_ifs with h
          · rfl
          · exact (h ⟨x, hxk, hxB⟩).elim
        rw [hg_eq k x hxk, hwk, hV_eq k x hxk]
      · have h0 : fderiv ℝ φ x (b m) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y (b m)) fun hm ↦
            hxB (hφs (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b m) hm))
        rw [h0, zero_mul, zero_mul]
    -- Integrability on both sides to sum over `m : Fin (n + 1)`
    have hint_L : ∀ m : Fin (n + 1),
        Integrable (fun x ↦ fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫) volume := fun m ↦ by
      have hdm_cont : Continuous (fun x ↦ fderiv ℝ φ x (b m)) :=
        (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      obtain ⟨C_m, hC_m⟩ :=
        hdm_cont.norm.bounded_above_of_compact_support (hφc.fderiv_apply (𝕜 := ℝ) (b m)).norm
      have hCm' : ∀ x, ‖fderiv ℝ φ x (b m)‖ ≤ max C_m 0 := fun x ↦
        (by simpa [norm_norm] using hC_m x : ‖fderiv ℝ φ x (b m)‖ ≤ C_m).trans (le_max_left _ _)
      have hind : (fun x ↦ fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).indicator
            (fun x ↦ fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫) := by
        funext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
        · rw [Set.indicator_of_mem hx]
        · have h0 : fderiv ℝ φ x (b m) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y (b m)) fun hm ↦
              hx (hφs (tsupport_fderiv_apply_subset (𝕜 := ℝ) (b m) hm))
          rw [Set.indicator_of_notMem hx, h0, zero_mul]
      rw [hind, integrable_indicator_iff measurableSet_ball]
      have hmeas : AEStronglyMeasurable
          (fun x ↦ fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫)
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)) :=
        hdm_cont.aestronglyMeasurable.mul
          (continuous_inner.comp_aestronglyMeasurable
            (hV_int.aestronglyMeasurable.prodMk aestronglyMeasurable_const))
      refine (hV_int.norm.const_mul (max C_m 0)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]
      calc ‖fderiv ℝ φ x (b m)‖ * ‖⟪rieszDiff n μ x z₀, b m⟫‖
          ≤ max C_m 0 * (‖rieszDiff n μ x z₀‖ * ‖b m‖) :=
            mul_le_mul (hCm' x) (norm_inner_le_norm _ _) (norm_nonneg _) (le_max_right _ _)
        _ = max C_m 0 * ‖rieszDiff n μ x z₀‖ := by rw [b.orthonormal.1 m, mul_one]
    have hint_R : ∀ m : Fin (n + 1), Integrable (fun y : Ω ↦ φ y * ρ_m m y) σ := fun m ↦ by
      obtain ⟨Bφ, hBφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
      have hφ_cont : Continuous (fun y : Ω ↦ φ y) := hφ.continuous.comp continuous_subtype_val
      refine (integrable_const (max Bφ 0 * M)).mono'
        (hφ_cont.aestronglyMeasurable.mul (hρm_meas m)) ?_
      filter_upwards [hρm_bd m] with y hy
      rw [norm_mul]
      exact mul_le_mul ((hBφ y).trans (le_max_left _ _)) hy (norm_nonneg _) (le_max_right _ _)
    have hsum_L : ∀ x, ∑ m : Fin (n + 1), fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫ =
        fderiv ℝ φ x (rieszDiff n μ x z₀) := fun x ↦ by
      have hexp : rieszDiff n μ x z₀ =
          ∑ m : Fin (n + 1), ⟪b m, rieszDiff n μ x z₀⟫ • b m := (b.sum_repr' _).symm
      conv_rhs => rw [hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, real_inner_comm, mul_comm]
    have hμ_int_eq : ∫ y : Ω, φ y ∂μ_Ω = ∫ x, φ x ∂μ := by
      change ∫ y : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, φ y ∂(μ.comap Subtype.val) =
        ∫ x, φ x ∂μ
      rw [integral_subtype_comap measurableSet_ball]
      have hind : (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).indicator φ = φ := by
        funext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφs hm)).symm
      rw [← integral_indicator measurableSet_ball, hind]
    have htot : -divConst n * ∫ y : Ω, φ y ∂μ_Ω = - ∫ y : Ω, φ y * ρ y ∂σ := by
      calc -divConst n * ∫ y : Ω, φ y ∂μ_Ω
          = -divConst n * ∫ x, φ x ∂μ := by rw [hμ_int_eq]
        _ = ∫ x, fderiv ℝ φ x (rieszDiff n μ x z₀) ∂volume :=
            (integral_fderiv_rieszDiff_eq hμ hδ₀ hz₀ hφ1 hφc).symm
        _ = ∫ x, ∑ m : Fin (n + 1), fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫ ∂volume := by
            simp_rw [hsum_L]
        _ = ∑ m : Fin (n + 1), ∫ x, fderiv ℝ φ x (b m) * ⟪rieszDiff n μ x z₀, b m⟫ ∂volume :=
            integral_finsetSum _ fun m _ ↦ hint_L m
        _ = ∑ m : Fin (n + 1), ∫ y : Ω, φ y * ρ_m m y ∂σ :=
            Finset.sum_congr rfl fun m _ ↦ hcoord_ibp m
        _ = ∫ y : Ω, ∑ m : Fin (n + 1), φ y * ρ_m m y ∂σ :=
            (integral_finsetSum _ fun m _ ↦ hint_R m).symm
        _ = - ∫ y : Ω, φ y * ρ y ∂σ := by
            rw [← integral_neg]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only [ρ]
            rw [← Finset.mul_sum, mul_neg, neg_neg]
    linarith
  exact @absolutelyContinuous_of_forall_integral_eq_aux n R (divConst n)
    (((n + 1 : ℕ) : ℝ) * M) hR (divConst_pos n) (by positivity)
    μ_Ω σ τ hfin_μ hfin_σ hfin_τ rfl ρ hρ_meas hρ_bd hpairing

/-- **Escape Theorem (Nazarov–Tolsa–Volberg)**: for every `n`-ADR measure `μ` on `E` whose
Riesz field gradient vanishes identically on `Eᶜ`, the bilateral flatness `bilateralBeta E x r`
tends to `0` as `r → 0⁺` for `μ`-almost every `x`. -/
theorem ae_tendsto_bilateralBeta_zero_of_rieszFieldGrad_zero {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsADRMeasureWith n C μ E)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ ↦ bilateralBeta E x r) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hsf : SigmaFinite μ := hADR.sigmaFinite
  have hμ_ug : HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := hADR.hasUpperGrowth
  have hE_closed : IsClosed E := hADR.isClosed
  have hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤ := fun r hr ↦ by
    refine lt_of_le_of_lt (measure_mono (Set.inter_subset_inter_right E
      (Metric.closedBall_subset_ball (by linarith : r < r + 1)))) ?_
    exact (hADR.hausdorffMeasure_inter_ball_le 0 (by positivity)).trans_lt ENNReal.ofReal_lt_top
  have hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0 := fun w hw ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl w hw
    exact ⟨δ, hδ, measure_mono_null hsub hADR.measure_compl⟩
  -- Pick a basepoint `z₀ ∈ Eᶜ` (exists since `volume E = 0`)
  have hvolE : volume E = 0 :=
    volume_eq_zero_of_hausdorffMeasure_inter_ball_lt_top hE_closed hE_haus
  have hEc_ne : Eᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    have h0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = 0 := by
      refine measure_mono_null ?_ hvolE
      rw [hempty]; exact Set.subset_univ _
    exact (Metric.measure_ball_pos volume 0 one_pos).ne' h0
  obtain ⟨z₀, hz₀_mem⟩ := hEc_ne
  obtain ⟨δ₀, hδ₀, hz₀⟩ := hμ_supp z₀ hz₀_mem
  obtain ⟨U, hU_open, hU_conn, hU_disj, hU_union, _⟩ :=
    exists_seq_open_connected_components hE_closed
  have hU_sub : ∀ k, U k ⊆ Eᶜ := fun k x hx ↦ by
    rw [← hU_union]; exact Set.mem_iUnion.mpr ⟨k, hx⟩
  choose v c hV_eq hΨ_eq using
    exists_affine_on_component_seq hn hμ_ug hμ_supp hδ₀ hz₀ hH_zero hU_open hU_conn hU_sub
  let Bad : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | ¬ Tendsto (fun r : ℝ ↦ bilateralBeta E x r) (𝓝[>] 0) (𝓝 0)}
  have hbad_ball : ∀ R > 0, μ (Bad ∩ Metric.ball 0 R) = 0 := fun R hR ↦ by
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let σ_k : ℕ → Measure Ω := fun k ↦ TauCeti.variationMeasure volume Ω ((U k).indicator 1)
    let σ : Measure Ω := Measure.sum σ_k
    let μ_Ω : Measure Ω := μ.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1)))
    have h_ac : μ_Ω ≪ σ := @measure_comap_absolutelyContinuous_sum_variationMeasure n
      ((2 : ℝ) ^ n * C) hn μ hsf hμ_ug E hE_closed hE_haus hμ_supp z₀ δ₀ hδ₀ hz₀ hH_zero
      U hU_open hU_conn hU_disj hU_union R hR
    have hpair_μ : ∀ᵐ y : Ω ∂μ_Ω, ∃ i j : ℕ, i < j ∧
        (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U i) ∧
        (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ TauCeti.reducedBoundary volume Ω (U j) ∧
        TauCeti.outerNormal volume Ω (U j) y = -TauCeti.outerNormal volume Ω (U i) y := by
      filter_upwards [h_ac.ae_le
        (ae_reducedBoundary_pairing hn hE_closed hE_haus hU_open hU_disj hU_union hR)]
        with y ⟨i, j, hij, hyi, hyj, hν_opp, _⟩
      exact ⟨i, j, hij, hyi, hyj, hν_opp⟩
    have hmemE_μ : ∀ᵐ y : Ω ∂μ_Ω, (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ E := by
      rw [ae_iff]
      have hme : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1))) :=
        MeasurableEmbedding.subtype_coe measurableSet_ball
      have hset : {y : Ω | (y : EuclideanSpace ℝ (Fin (n + 1))) ∉ E} =
          Subtype.val ⁻¹' Eᶜ := rfl
      rw [hset]
      refine le_antisymm ?_ zero_le
      have hopen : MeasurableSet (Subtype.val ⁻¹' Eᶜ : Set Ω) :=
        hE_closed.isOpen_compl.measurableSet.preimage hme.measurable
      rw [Measure.comap_apply _ hme.injective (fun s hs ↦ hme.measurableSet_image.mpr hs) _ hopen]
      exact (measure_mono (Set.image_preimage_subset _ _)).trans_eq hADR.measure_compl
    have hgood_μ : ∀ᵐ y : Ω ∂μ_Ω,
        Tendsto (fun r : ℝ ↦ bilateralBeta E (y : EuclideanSpace ℝ (Fin (n + 1))) r)
          (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [hpair_μ, hmemE_μ] with y ⟨i, j, _, hyi, hyj, hν_opp⟩ hyE
      have hUi_ne : (U i).Nonempty := by
        have hcl := mem_closure_of_mem_reducedBoundary hn hyi
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hcl
      have hUj_ne : (U j).Nonempty := by
        have hcl := mem_closure_of_mem_reducedBoundary hn hyj
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hcl
      exact (jump_bounds_and_tendsto_bilateralBeta_of_adr hn hADR hδ₀ hz₀
        (hU_open i) (hU_open j) (hU_sub i) (hU_sub j)
        (hV_eq i) (hΨ_eq i hUi_ne) (hΨ_eq j hUj_ne) hyE hyi hyj hν_opp).2
    have hpre_null : μ_Ω (Subtype.val ⁻¹' Bad) = 0 := by
      simpa [ae_iff, Bad] using hgood_μ
    let T : Set Ω := toMeasurable μ_Ω (Subtype.val ⁻¹' Bad)
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ_Ω _
    have hT_null : μ_Ω T = 0 := by rw [measure_toMeasurable]; exact hpre_null
    have hme : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1))) :=
      MeasurableEmbedding.subtype_coe measurableSet_ball
    have himg_null : μ (Subtype.val '' T) = 0 := by
      rwa [Measure.comap_apply _ hme.injective (fun s hs ↦ hme.measurableSet_image.mpr hs) _
        hT_meas] at hT_null
    refine measure_mono_null (fun x ⟨hxB, hxR⟩ ↦ ?_) himg_null
    exact ⟨⟨x, hxR⟩, subset_toMeasurable μ_Ω (Subtype.val ⁻¹' Bad) hxB, rfl⟩
  rw [ae_iff]
  have hcov : Bad =
      ⋃ m : ℕ, Bad ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (m + 1 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hx; exact ⟨Nat.floor ‖x‖, hx, Nat.lt_floor_add_one ‖x‖⟩
    · rintro ⟨_, hx, _⟩; exact hx
  change μ Bad = 0
  rw [hcov]
  exact measure_iUnion_null fun m ↦ hbad_ball (m + 1 : ℝ) (by positivity)

end MeasureTheory
