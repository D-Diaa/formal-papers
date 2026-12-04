module

public import PaperLib.Analysis.Analytic.CompactGerms
public import Mathlib.Topology.Connected.LocallyConnected

import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PiBall
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Locally Connected Gluing and Uniform Cauchy Bounds for Real-Analytic Germs on Compact Sets

This module establishes the uniform holomorphic gluing theorem for real-analytic germs on compact,
locally connected subsets $K \subseteq \mathbb{R}^d$: given any uniform Cauchy derivative growth
rate $k \ge 1$, there exist a single complex-thickening step index $n \in \mathbb{N}$ and a uniform
constant $R \ge 0$ (independent of the germ $\varphi$ and scale $C \ge 0$) such that every germ
$\varphi \in \mathcal{A}(K; \mathbb{K})$ satisfying
$\|\partial^\alpha \varphi(x)\| \le C \, \alpha! \, k^{|\alpha|}$ for all $x \in K$ and
$\alpha \in \mathbb{N}^d$ extends to a bounded holomorphic function in the step Banach space
`analyticGermStepSubmodule d K 𝕜 n` of norm at most $C R$.

## Main declarations

* `analyticOnSetGerms.exists_stepToGerms_norm_le_of_cauchy_bound_of_locallyConnected`: uniform
  locally connected gluing theorem converting uniform Cauchy derivative bounds on $K$ into uniform
  bounds in a single Banach step space.
-/

@[expose] public section

open BoundedContinuousFunction Filter Finset Function Metric Set Topology TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal

namespace analyticOnSetGerms

variable {d : ℕ} {K : Set (Fin d → ℝ)} {𝕜 : Type*} [RCLike 𝕜]

private theorem hasSum_quarter_degree (d : ℕ) :
    HasSum (fun α : MultiIndex d ↦ ((1 / 4 : ℝ) ^ α.degree)) ((4 / 3 : ℝ) ^ d) := by
  have h := TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin d ↦ (1 / 4 : ℝ))
    (fun _ ↦ by norm_num)
  refine (h.congr_fun fun α ↦ ?_).trans_eq ?_
  · rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num

private noncomputable def localTaylorSum (φ : analyticOnSetGerms d K 𝕜) (w : K)
    (z : Fin d → ℂ) : ℂ :=
  ∑' α : MultiIndex d, (∏ j : Fin d, (z j - ofRealPi w j) ^ α j) *
    ((α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ))

private theorem localTaylorSum_term_le {φ : analyticOnSetGerms d K 𝕜} {k C : ℝ}
    (hk : 1 ≤ k) (hbound : ∀ (x : K) (α : MultiIndex d),
      ‖evalDeriv x α φ‖ ≤ C * (α.factorial : ℝ) * k ^ α.degree)
    (w : K) {z : Fin d → ℂ} (hz : z ∈ ball (ofRealPi w) (1 / (4 * k))) (α : MultiIndex d) :
    ‖(∏ j : Fin d, (z j - ofRealPi w j) ^ α j) *
      ((α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ))‖ ≤
      C * (1 / 4 : ℝ) ^ α.degree := by
  have hk_pos : 0 < k := by linarith
  have hfac : (0 : ℝ) < (α.factorial : ℝ) := Nat.cast_pos.mpr α.factorial_pos
  have hc : ‖(α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ)‖ ≤ C * k ^ α.degree := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_cplxEmbed]
    calc (α.factorial : ℝ)⁻¹ * ‖evalDeriv w α φ‖
        ≤ (α.factorial : ℝ)⁻¹ * (C * (α.factorial : ℝ) * k ^ α.degree) :=
          mul_le_mul_of_nonneg_left (hbound w α) (inv_nonneg.mpr hfac.le)
      _ = C * k ^ α.degree := by field_simp [hfac.ne']
  have hcoord (j : Fin d) : ‖z j - ofRealPi w j‖ ≤ 1 / (4 * k) := by
    have hdist : dist z (ofRealPi w) < 1 / (4 * k) := mem_ball.mp hz
    rw [dist_eq_norm] at hdist
    exact (norm_le_pi_norm (z - ofRealPi w) j).trans hdist.le
  have hprod : (∏ j : Fin d, ‖(z j - ofRealPi w j) ^ α j‖) ≤ (1 / (4 * k)) ^ α.degree := by
    rw [MultiIndex.degree_def, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hcoord j) _
  rw [norm_mul, norm_prod]
  calc (∏ j : Fin d, ‖(z j - ofRealPi w j) ^ α j‖) *
          ‖(α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ)‖
      ≤ (1 / (4 * k)) ^ α.degree * (C * k ^ α.degree) :=
        mul_le_mul hprod hc (norm_nonneg _) (by positivity)
    _ = C * ((1 / (4 * k)) * k) ^ α.degree := by rw [mul_pow]; ring
    _ = C * (1 / 4 : ℝ) ^ α.degree := by
        have : (1 / (4 * k)) * k = 1 / 4 := by field_simp [hk_pos.ne']
        rw [this]

private theorem localTaylorSum_properties {φ : analyticOnSetGerms d K 𝕜} {k C : ℝ}
    (hk : 1 ≤ k) (hbound : ∀ (x : K) (α : MultiIndex d),
      ‖evalDeriv x α φ‖ ≤ C * (α.factorial : ℝ) * k ^ α.degree) (w : K) :
    AnalyticOnNhd ℂ (localTaylorSum φ w) (ball (ofRealPi w) (1 / (4 * k))) ∧
    (∀ z ∈ ball (ofRealPi w) (1 / (4 * k)), ‖localTaylorSum φ w z‖ ≤ C * (4 / 3 : ℝ) ^ d) ∧
    (∀ α : MultiIndex d,
      Complex.holomorphicTaylorCoeff (localTaylorSum φ w) (ofRealPi w) α =
        (α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ)) := by
  have hk_pos : 0 < k := by linarith
  have hrad : 0 < 1 / (4 * k) := by positivity
  let c : MultiIndex d → ℂ := fun α ↦ (α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ)
  have hmaj : Summable (fun α : MultiIndex d ↦ C * (1 / 4 : ℝ) ^ α.degree) :=
    (hasSum_quarter_degree d).summable.mul_left C
  have hunif : TendstoUniformlyOn
      (fun (s : Finset (MultiIndex d)) (z : Fin d → ℂ) ↦
        ∑ α ∈ s, (∏ j : Fin d, (z j - ofRealPi w j) ^ α j) * c α)
      (localTaylorSum φ w) atTop (ball (ofRealPi w) (1 / (4 * k))) :=
    tendstoUniformlyOn_tsum hmaj fun α z hz ↦ localTaylorSum_term_le hk hbound w hz α
  have hdiff : DifferentiableOn ℂ (localTaylorSum φ w) (ball (ofRealPi w) (1 / (4 * k))) := by
    refine TendstoUniformlyOn.differentiableOn hunif (Eventually.of_forall fun s ↦ ?_) isOpen_ball
    refine DifferentiableOn.fun_sum fun α _ ↦ ?_
    have hprod : DifferentiableOn ℂ (fun z : Fin d → ℂ ↦ ∏ j : Fin d, (z j - ofRealPi w j) ^ α j)
        (ball (ofRealPi w) (1 / (4 * k))) := by
      suffices ∀ (t : Finset (Fin d)),
          DifferentiableOn ℂ (fun z : Fin d → ℂ ↦ ∏ j ∈ t, (z j - ofRealPi w j) ^ α j)
            (ball (ofRealPi w) (1 / (4 * k))) from this Finset.univ
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj ih =>
        simp_rw [Finset.prod_insert hj]
        exact ((((differentiableOn_apply j _).fun_sub
          (differentiableOn_const _)).fun_pow _).fun_mul ih)
    exact hprod.mul (differentiableOn_const _)
  have hnorm_le : ∀ z ∈ ball (ofRealPi w) (1 / (4 * k)),
      ‖localTaylorSum φ w z‖ ≤ C * (4 / 3 : ℝ) ^ d := fun z hz ↦ by
    have hsum_z : Summable (fun α : MultiIndex d ↦
        ‖(∏ j : Fin d, (z j - ofRealPi w j) ^ α j) * c α‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun α ↦ localTaylorSum_term_le hk hbound w hz α) hmaj
    calc ‖localTaylorSum φ w z‖
        ≤ ∑' α : MultiIndex d, ‖(∏ j : Fin d, (z j - ofRealPi w j) ^ α j) * c α‖ :=
          norm_tsum_le_tsum_norm hsum_z
      _ ≤ ∑' α : MultiIndex d, C * (1 / 4 : ℝ) ^ α.degree :=
          hsum_z.tsum_le_tsum (fun α ↦ localTaylorSum_term_le hk hbound w hz α) hmaj
      _ = C * (4 / 3 : ℝ) ^ d := by rw [tsum_mul_left, (hasSum_quarter_degree d).tsum_eq]
  have hcoeff : ∀ α : MultiIndex d,
      Complex.holomorphicTaylorCoeff (localTaylorSum φ w) (ofRealPi w) α = c α := by
    let g : (Fin d → ℂ) → ℂ := fun u ↦ localTaylorSum φ w (ofRealPi w + u)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : Fin d → ℂ) (1 / (4 * k))) :=
      hdiff.comp ((differentiableOn_const _).add differentiableOn_id)
        fun u hu ↦ by simpa [mem_ball, dist_eq_norm] using hu
    have hg_sum : ∀ u ∈ ball (0 : Fin d → ℂ) (1 / (4 * k)),
        HasSum (fun α : MultiIndex d ↦ (∏ j, u j ^ α j) • c α) (g u) := fun u hu ↦ by
      have hu' : ofRealPi w + u ∈ ball (ofRealPi w) (1 / (4 * k)) := by
        simpa [mem_ball, dist_eq_norm] using hu
      have hs : Summable (fun α : MultiIndex d ↦ (∏ j, u j ^ α j) • c α) :=
        Summable.of_norm_bounded hmaj fun α ↦ by
          simpa [c, smul_eq_mul, add_sub_cancel_left] using
            localTaylorSum_term_le hk hbound w hu' α
      simpa [g, localTaylorSum, smul_eq_mul, add_sub_cancel_left] using hs.hasSum
    have hcr : Complex.IsCompleteReinhardt (ball (0 : Fin d → ℂ) (1 / (4 * k))) := by
      rw [Complex.isCompleteReinhardt_iff]
      intro z w' hz hw'
      rw [mem_ball_zero_iff, pi_norm_lt_iff hrad] at hz ⊢
      exact fun j ↦ (hw' j).trans_lt (hz j)
    have huniq := Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (nonempty_ball.mpr hrad) isOpen_ball hcr hg_diff
    have heq_c : c = Complex.holomorphicTaylorCoeff g 0 :=
      huniq.unique hg_sum fun u hu ↦
        Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_ball hcr hg_diff hu
    intro α
    rw [congr_fun heq_c α, Complex.holomorphicTaylorCoeff_def, Complex.holomorphicTaylorCoeff_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have htr : iteratedFDeriv ℂ (∑ j, α j) g 0 =
        iteratedFDeriv ℂ (∑ j, α j) (localTaylorSum φ w) (ofRealPi w) := by
      have hsub : g = fun u ↦ localTaylorSum φ w (u + ofRealPi w) := by
        ext u; simp [g, add_comm]
      rw [hsub, iteratedFDeriv_comp_add_right, zero_add]
    rw [htr]
  exact ⟨hdiff.analyticOnNhd_of_finiteDimensional isOpen_ball, hnorm_le, hcoeff⟩

private theorem eventuallyEq_of_forall_partialDerivVec_eq {F G : (Fin d → ℂ) → ℂ}
    {c : Fin d → ℂ} (hF : AnalyticAt ℂ F c) (hG : AnalyticAt ℂ G c)
    (h : ∀ α : MultiIndex d, partialDerivVec ℂ α F c = partialDerivVec ℂ α G c) :
    F =ᶠ[𝓝 c] G := by
  obtain ⟨U, hU_nhds, hU_anF⟩ := hF.exists_mem_nhds_analyticOnNhd
  obtain ⟨V, hV_nhds, hV_anG⟩ := hG.exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_nhds hV_nhds)
  have hcl : (univ.pi fun j : Fin d ↦ closedBall (c j) (r / 2)) ⊆ ball c r := by
    rw [← closedBall_pi c (half_pos hr).le]; exact closedBall_subset_ball (half_lt_self hr)
  have hcoeff (α : MultiIndex d) :
      Complex.holomorphicTaylorCoeff F c α = Complex.holomorphicTaylorCoeff G c α := by
    have h1 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hF α
    have h2 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hG α
    have h3 : (α.factorial : ℂ) • Complex.holomorphicTaylorCoeff F c α =
        (α.factorial : ℂ) • Complex.holomorphicTaylorCoeff G c α := by rw [← h1, ← h2, h α]
    exact smul_right_injective ℂ (Nat.cast_ne_zero.mpr α.factorial_ne_zero) h3
  filter_upwards [ball_mem_nhds c (half_pos hr)] with z hz
  have hz_pi : z ∈ univ.pi fun j : Fin d ↦ ball (c j) (r / 2) := (ball_pi c (half_pos hr)) ▸ hz
  have hsumF := Complex.hasSum_holomorphicTaylorCoeff isOpen_ball
    (hU_anF.mono (hball.trans inter_subset_left)).differentiableOn
    (R := fun _ ↦ r / 2) (fun _ ↦ half_pos hr) hcl hz_pi
  have hsumG := Complex.hasSum_holomorphicTaylorCoeff isOpen_ball
    (hV_anG.mono (hball.trans inter_subset_right)).differentiableOn
    (R := fun _ ↦ r / 2) (fun _ ↦ half_pos hr) hcl hz_pi
  simp_rw [hcoeff] at hsumF
  exact hsumF.unique hsumG

/-- On the connected component `W` of `w` in `K ∩ ball w (1 / (8 * k))`, the local Taylor sum
`localTaylorSum φ w` matches every jet `evalDeriv u α φ`. -/
private theorem localTaylorSum_matches_component [LocallyConnectedSpace K]
    {φ : analyticOnSetGerms d K 𝕜} {k C : ℝ} (hk : 1 ≤ k)
    (hbound : ∀ (x : K) (α : MultiIndex d),
      ‖evalDeriv x α φ‖ ≤ C * (α.factorial : ℝ) * k ^ α.degree) (w : K) :
    ∀ u ∈ connectedComponentIn
        {u : K | (u : Fin d → ℝ) ∈ ball (w : Fin d → ℝ) (1 / (8 * k))} w,
      ∀ α : MultiIndex d,
        partialDerivVec ℂ α (localTaylorSum φ w) (ofRealPi u) = cplxEmbed 𝕜 (evalDeriv u α φ) := by
  have hk_pos : 0 < k := by linarith
  have hδ_pos : 0 < 1 / (8 * k) := by positivity
  let W : Set K := connectedComponentIn
    {u : K | (u : Fin d → ℝ) ∈ ball (w : Fin d → ℝ) (1 / (8 * k))} w
  have hW_open : IsOpen W := (isOpen_ball.preimage continuous_subtype_val).connectedComponentIn
  have hW_mem : w ∈ W := mem_connectedComponentIn (mem_ball_self hδ_pos)
  have hW_ball4 (u : K) (hu : u ∈ W) :
      ofRealPi (u : Fin d → ℝ) ∈ ball (ofRealPi (w : Fin d → ℝ)) (1 / (4 * k)) := by
    have huB : (u : Fin d → ℝ) ∈ ball (w : Fin d → ℝ) (1 / (8 * k)) :=
      connectedComponentIn_subset
        {u : K | (u : Fin d → ℝ) ∈ ball (w : Fin d → ℝ) (1 / (8 * k))} w hu
    rw [mem_ball, dist_ofRealPi]
    exact (mem_ball.mp huB).trans (div_lt_div_of_pos_left one_pos (by positivity) (by linarith))
  obtain ⟨hT_an, _, hT_coeff⟩ := localTaylorSum_properties hk hbound w
  let Z : Set K := {u ∈ W | ∀ α : MultiIndex d,
    partialDerivVec ℂ α (localTaylorSum φ w) (ofRealPi u) = cplxEmbed 𝕜 (evalDeriv u α φ)}
  have hwZ : w ∈ Z := ⟨hW_mem, fun α ↦ by
    rw [partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
      (hT_an _ (mem_ball_self (by positivity))) α, hT_coeff α, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr α.factorial_ne_zero), one_mul]⟩
  have hZ_closed : ∀ u ∈ W, u ∈ closure Z → u ∈ Z := fun u huW hucl ↦ ⟨huW, fun α ↦ by
    have hcd : ContDiffAt ℂ α.degree (localTaylorSum φ w) (ofRealPi u) :=
      (hT_an _ (hW_ball4 u huW)).contDiffAt.of_le le_top
    have heval : Continuous (fun L : (Fin d → ℂ) [×α.degree]→L[ℂ] ℂ ↦
        L fun j ↦ Pi.single (α.coordFun j) 1) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin α.degree ↦ Fin d → ℂ) ℂ
        (fun j ↦ Pi.single (α.coordFun j) 1)).continuous
    have hcont_c : ContinuousAt (fun z : Fin d → ℂ ↦
        partialDerivVec ℂ α (localTaylorSum φ w) z) (ofRealPi (u : Fin d → ℝ)) :=
      heval.continuousAt.comp (hcd.continuousAt_iteratedFDeriv (by simp))
    have hcontL : ContinuousAt (fun v : K ↦
        partialDerivVec ℂ α (localTaylorSum φ w) (ofRealPi (v : Fin d → ℝ))) u :=
      (hcont_c.comp (continuous_ofRealPi d).continuousAt).comp continuous_subtype_val.continuousAt
    have hcontR : ContinuousAt (fun v : K ↦ cplxEmbed 𝕜 (evalDeriv v α φ)) u :=
      ((cplxEmbedCLM 𝕜).continuous.comp (continuous_evalDeriv_on_K α φ)).continuousAt
    let Sα : Set K := {v : K |
      partialDerivVec ℂ α (localTaylorSum φ w) (ofRealPi v) = cplxEmbed 𝕜 (evalDeriv v α φ)}
    have hZS : Z ⊆ Sα := fun _ hv ↦ hv.2 α
    have _ : (𝓝[Sα] u).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_mono hZS hucl)
    exact tendsto_nhds_unique ((hcontL.tendsto.mono_left nhdsWithin_le_nhds).congr'
      self_mem_nhdsWithin) (hcontR.tendsto.mono_left nhdsWithin_le_nhds)⟩
  have hZ_open : IsOpen Z := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ
    refine isOpen_iff_mem_nhds.mpr fun u huZ ↦ ?_
    obtain ⟨r₀, hr₀, Fu, hFu_an, hFur⟩ := exists_local_complexification (hf u u.2)
    have hpd_eq (α : MultiIndex d) :
        partialDerivVec ℂ α (localTaylorSum (ofAnalyticOnK f hf) w) (ofRealPi u) =
          partialDerivVec ℂ α Fu (ofRealPi u) := by
      rw [huZ.2 α, evalDeriv_ofAnalyticOnK,
        partialDerivVec_eq_ofReal (hFu_an _ (mem_ball_self hr₀))
          (eventually_of_mem (ball_mem_nhds (u : Fin d → ℝ) hr₀) hFur) α]
    obtain ⟨ε, hε, hε_eq⟩ := Metric.eventually_nhds_iff.mp
      (eventuallyEq_of_forall_partialDerivVec_eq (hT_an _ (hW_ball4 u huZ.1))
        (hFu_an _ (mem_ball_self hr₀)) hpd_eq)
    have hnhds : W ∩ {v : K | (v : Fin d → ℝ) ∈ ball (u : Fin d → ℝ) (min ε r₀)} ∈ 𝓝 u :=
      inter_mem (hW_open.mem_nhds huZ.1)
        ((isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self (lt_min hε hr₀)))
    refine mem_of_superset hnhds fun v ⟨hvW, hvB⟩ ↦ ⟨hvW, fun α ↦ ?_⟩
    have hvε : ofRealPi (v : Fin d → ℝ) ∈ ball (ofRealPi (u : Fin d → ℝ)) ε := by
      rw [mem_ball, dist_ofRealPi]; exact (mem_ball.mp hvB).trans_le (min_le_left _ _)
    have hvr₀ : (v : Fin d → ℝ) ∈ ball (u : Fin d → ℝ) r₀ :=
      ball_subset_ball (min_le_right _ _) hvB
    rw [partialDerivVec_congr_of_eventuallyEq
          (eventually_of_mem (isOpen_ball.mem_nhds hvε) fun _ hz ↦ hε_eq hz) α,
      partialDerivVec_eq_ofReal (hFu_an _ (by simpa [mem_ball, dist_ofRealPi] using hvr₀))
        (eventually_of_mem (isOpen_ball.mem_nhds hvr₀) hFur) α]
    rfl
  have hcomp_open : IsOpen (W \ Z) := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨huW, huZ⟩
    have hu_nc : u ∉ closure Z := fun hcl ↦ huZ (hZ_closed u huW hcl)
    exact mem_of_superset (inter_mem (hW_open.mem_nhds huW)
      (isClosed_closure.isOpen_compl.mem_nhds hu_nc))
      fun v ⟨hvW, hvnc⟩ ↦ ⟨hvW, fun hvZ ↦ hvnc (subset_closure hvZ)⟩
  intro u huW
  by_contra hu_not
  have hsub : W ⊆ Z ∪ (W \ Z) := fun v hv ↦ by
    by_cases h : v ∈ Z <;> [exact Or.inl h; exact Or.inr ⟨hv, h⟩]
  obtain ⟨v, _, hvZ, _, hvnot⟩ :=
    isPreconnected_connectedComponentIn Z (W \ Z) hZ_open hcomp_open hsub
      ⟨w, hW_mem, hwZ⟩ ⟨u, huW, huW, fun huZ ↦ hu_not huZ.2⟩
  exact hvnot hvZ

private theorem localTaylorSum_im_ofRealPi {φ : analyticOnSetGerms d K 𝕜} {k C : ℝ}
    (hk : 1 ≤ k) (hbound : ∀ (x : K) (α : MultiIndex d),
      ‖evalDeriv x α φ‖ ≤ C * (α.factorial : ℝ) * k ^ α.degree)
    (hI : (RCLike.I : 𝕜) = 0) (w : K) {y : Fin d → ℝ}
    (hy : ofRealPi y ∈ ball (ofRealPi (w : Fin d → ℝ)) (1 / (4 * k))) :
    (localTaylorSum φ w (ofRealPi y)).im = 0 := by
  have him0 (α : MultiIndex d) :
      ((∏ j : Fin d, (ofRealPi y j - ofRealPi (w : Fin d → ℝ) j) ^ α j) *
        ((α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ))).im = 0 := by
    have him_e : RCLike.im (evalDeriv w α φ) = 0 := by
      have h := RCLike.re_add_im (evalDeriv w α φ)
      rw [hI, mul_zero, add_zero] at h; rw [← h, RCLike.ofReal_im]
    have hterm_real :
        (∏ j : Fin d, (ofRealPi y j - ofRealPi (w : Fin d → ℝ) j) ^ α j) *
          ((α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ)) =
        (((∏ j : Fin d, (y j - (w : Fin d → ℝ) j) ^ α j) *
          ((α.factorial : ℝ)⁻¹ * RCLike.re (evalDeriv w α φ)) : ℝ) : ℂ) := by
      simp only [ofRealPi_apply, cplxEmbed_apply, him_e, Complex.ofReal_zero, mul_zero, add_zero]
      push_cast; rfl
    rw [hterm_real, Complex.ofReal_im]
  have hsum_y : Summable (fun α : MultiIndex d ↦
      (∏ j : Fin d, (ofRealPi y j - ofRealPi (w : Fin d → ℝ) j) ^ α j) *
        ((α.factorial : ℂ)⁻¹ * cplxEmbed 𝕜 (evalDeriv w α φ))) :=
    Summable.of_norm_bounded ((hasSum_quarter_degree d).summable.mul_left C)
      fun α ↦ localTaylorSum_term_le hk hbound w hy α
  have htsum_im := (Complex.imCLM.hasSum hsum_y.hasSum).tsum_eq
  simp only [Complex.imCLM_apply] at htsum_im
  rw [localTaylorSum, ← htsum_im, tsum_congr him0, tsum_zero]

/-- **Locally connected gluing theorem.** Assume `K ⊆ Fin d → ℝ` is compact and locally connected
in the subspace topology. For every `k ≥ 1`, there exist a step index `n : ℕ` and a constant
`R ≥ 0` (independent of `φ` and `C`) such that every `φ ∈ analyticOnSetGerms d K 𝕜` obeying the
uniform Cauchy derivative estimate `‖evalDeriv x α φ‖ ≤ C * α! * k ^ |α|` on `K` (for `C ≥ 0`)
lies in `stepToGerms n '' closedBall 0 (C * R)`. -/
theorem exists_stepToGerms_norm_le_of_cauchy_bound_of_locallyConnected
    (hK : IsCompact K) [LocallyConnectedSpace K] {k : ℝ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (R : ℝ), 0 ≤ R ∧
      ∀ (φ : analyticOnSetGerms d K 𝕜) (C : ℝ), 0 ≤ C →
        (∀ (x : K) (α : MultiIndex d),
          ‖evalDeriv x α φ‖ ≤ C * (α.factorial : ℝ) * k ^ α.degree) →
        ∃ g ∈ closedBall (0 : analyticGermStepSubmodule d K 𝕜 n) (C * R),
          stepToGerms n g = φ := by
  have hk_pos : 0 < k := by linarith
  have hδ_pos : 0 < 1 / (8 * k) := by positivity
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let W : K → Set K := fun w ↦
    connectedComponentIn {u : K | (u : Fin d → ℝ) ∈ ball (w : Fin d → ℝ) (1 / (8 * k))} w
  have hW_open (w : K) : IsOpen (W w) :=
    (isOpen_ball.preimage continuous_subtype_val).connectedComponentIn
  have hW_mem (w : K) : w ∈ W w := mem_connectedComponentIn (mem_ball_self hδ_pos)
  have hW_sub_ball (w : K) : ∀ u ∈ W w, (u : Fin d → ℝ) ∈ ball (w : Fin d → ℝ) (1 / (8 * k)) :=
    fun _ hu ↦ connectedComponentIn_subset
      {u : K | (u : Fin d → ℝ) ∈ ball (w : Fin d → ℝ) (1 / (8 * k))} w hu
  obtain ⟨sW, hsW⟩ := isCompact_univ.elim_finite_subcover W hW_open
    fun u _ ↦ mem_iUnion.mpr ⟨u, hW_mem u⟩
  classical
  let O : K → Set K := fun x ↦ ⋂ w ∈ sW.filter (fun w ↦ x ∈ W w), W w
  have hO_open (x : K) : IsOpen (O x) := isOpen_biInter_finset fun w _ ↦ hW_open w
  have hO_mem (x : K) : x ∈ O x := by
    simp only [O, mem_iInter, Finset.mem_filter]; exact fun _ h ↦ h.2
  have hO_sub_W {x w : K} (hws : w ∈ sW) (hxw : x ∈ W w) : O x ⊆ W w := fun u hu ↦ by
    simp only [O, mem_iInter, Finset.mem_filter] at hu; exact hu w ⟨hws, hxw⟩
  have hρ_ex (x : K) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / (8 * k) ∧
      ∀ y : K, dist (y : Fin d → ℝ) (x : Fin d → ℝ) < 2 * ρ → y ∈ O x := by
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp (hO_open x) x (hO_mem x)
    refine ⟨min (ε / 2) (1 / (8 * k)), lt_min (half_pos hε) hδ_pos, min_le_right _ _,
      fun y hy ↦ hεO (mem_ball.mpr ?_)⟩
    rw [Subtype.dist_eq]; exact hy.trans_le (by linarith [min_le_left (ε / 2) (1 / (8 * k))])
  choose ρ hρ_pos hρ_le hρ_O using hρ_ex
  obtain ⟨sA, hsA⟩ := hK.elim_finite_subcover
    (fun a : K ↦ ball (a : Fin d → ℝ) (ρ a / 2)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hρ_pos ⟨x, hx⟩))⟩)
  obtain ⟨n, hn⟩ := exists_complexThickening_subset_biUnion_ball hρ_pos hsA
  have hwOf_ex (a : K) : ∃ w ∈ sW, a ∈ W w := by
    obtain ⟨w, hws, haw⟩ := mem_iUnion₂.mp (hsW (mem_univ a)); exact ⟨w, hws, haw⟩
  choose wOf hwOf_mem hwOf_W using hwOf_ex
  refine ⟨n, (4 / 3 : ℝ) ^ d, by positivity, fun φ C hC hbound ↦ ?_⟩
  have hT_match (w : K) := localTaylorSum_matches_component hk hbound w
  have hball_sub_T (a : K) :
      ball (ofRealPi (a : Fin d → ℝ)) (ρ a) ⊆
        ball (ofRealPi (wOf a : Fin d → ℝ)) (1 / (4 * k)) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    have haw : dist (ofRealPi (a : Fin d → ℝ)) (ofRealPi (wOf a : Fin d → ℝ)) < 1 / (8 * k) := by
      rw [dist_ofRealPi]; exact mem_ball.mp (hW_sub_ball (wOf a) a (hwOf_W a))
    calc dist z (ofRealPi (wOf a : Fin d → ℝ))
        ≤ dist z (ofRealPi (a : Fin d → ℝ)) +
            dist (ofRealPi (a : Fin d → ℝ)) (ofRealPi (wOf a : Fin d → ℝ)) := dist_triangle _ _ _
      _ < ρ a + 1 / (8 * k) := add_lt_add hz haw
      _ ≤ 1 / (4 * k) := by
          have h84 : 1 / (8 * k) + 1 / (8 * k) = 1 / (4 * k) := by field_simp; ring
          linarith [hρ_le a, h84]
  have hglue_compat (a b : K) :
      EqOn (localTaylorSum φ (wOf a)) (localTaylorSum φ (wOf b))
        (ball (ofRealPi (a : Fin d → ℝ)) (ρ a) ∩ ball (ofRealPi (b : Fin d → ℝ)) (ρ b)) := by
    intro z ⟨hza, hzb⟩
    have hpoint : ∃ c : K, c ∈ W (wOf a) ∧ c ∈ W (wOf b) := by
      have hab : dist (a : Fin d → ℝ) (b : Fin d → ℝ) < ρ a + ρ b := by
        rw [← dist_ofRealPi]
        exact (dist_triangle_left _ _ z).trans_lt (add_lt_add (by simpa [dist_comm] using hza) hzb)
      by_cases hρab : ρ b ≤ ρ a
      · exact ⟨b, hO_sub_W (hwOf_mem a) (hwOf_W a)
          (hρ_O a b (by linarith [dist_comm (a : Fin d → ℝ) b])), hwOf_W b⟩
      · push Not at hρab
        exact ⟨a, hwOf_W a, hO_sub_W (hwOf_mem b) (hwOf_W b) (hρ_O b a (by linarith))⟩
    obtain ⟨c, hca, hcb⟩ := hpoint
    obtain ⟨hTa_an, _, _⟩ := localTaylorSum_properties hk hbound (wOf a)
    obtain ⟨hTb_an, _, _⟩ := localTaylorSum_properties hk hbound (wOf b)
    have hc_a : ofRealPi (c : Fin d → ℝ) ∈ ball (ofRealPi (wOf a : Fin d → ℝ)) (1 / (4 * k)) := by
      rw [mem_ball, dist_ofRealPi]
      exact (mem_ball.mp (hW_sub_ball (wOf a) c hca)).trans
        (div_lt_div_of_pos_left one_pos (by positivity) (by linarith))
    have hc_b : ofRealPi (c : Fin d → ℝ) ∈ ball (ofRealPi (wOf b : Fin d → ℝ)) (1 / (4 * k)) := by
      rw [mem_ball, dist_ofRealPi]
      exact (mem_ball.mp (hW_sub_ball (wOf b) c hcb)).trans
        (div_lt_div_of_pos_left one_pos (by positivity) (by linarith))
    have hev_c := eventuallyEq_of_forall_partialDerivVec_eq (hTa_an _ hc_a) (hTb_an _ hc_b)
      fun α ↦ by rw [hT_match (wOf a) c hca α, hT_match (wOf b) c hcb α]
    exact (hTa_an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hTb_an.mono inter_subset_right)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ⟨hc_a, hc_b⟩ hev_c
      ⟨hball_sub_T a hza, hball_sub_T b hzb⟩
  let G : (Fin d → ℂ) → ℂ := fun z ↦
    if h : ∃ a ∈ sA, z ∈ ball (ofRealPi (a : Fin d → ℝ)) (ρ a) then
      localTaylorSum φ (wOf (Classical.choose h)) z
    else 0
  have hG_eq {a : K} (ha : a ∈ sA) {z : Fin d → ℂ}
      (hz : z ∈ ball (ofRealPi (a : Fin d → ℝ)) (ρ a)) :
      G z = localTaylorSum φ (wOf a) z := by
    have hex : ∃ b ∈ sA, z ∈ ball (ofRealPi (b : Fin d → ℝ)) (ρ b) := ⟨a, ha, hz⟩
    simp only [G, hex, ↓reduceDIte]
    exact hglue_compat (Classical.choose hex) a ⟨(Classical.choose_spec hex).2, hz⟩
  have hG_diff : DifferentiableOn ℂ G (complexThickening K n) := fun z hz ↦ by
    obtain ⟨a, has, hza⟩ := mem_iUnion₂.mp (hn hz)
    obtain ⟨hTa_an, _, _⟩ := localTaylorSum_properties hk hbound (wOf a)
    have hev : G =ᶠ[𝓝 z] localTaylorSum φ (wOf a) :=
      eventually_of_mem (isOpen_ball.mem_nhds hza) fun w hw ↦ hG_eq has hw
    exact ((hTa_an _ (hball_sub_T a hza)).differentiableAt.congr_of_eventuallyEq
      hev).differentiableWithinAt
  have hG_bound : ∀ z ∈ complexThickening K n, ‖G z‖ ≤ C * (4 / 3 : ℝ) ^ d := fun z hz ↦ by
    obtain ⟨a, has, hza⟩ := mem_iUnion₂.mp (hn hz)
    obtain ⟨_, hTa_bdd, _⟩ := localTaylorSum_properties hk hbound (wOf a)
    rw [hG_eq has hza]; exact hTa_bdd z (hball_sub_T a hza)
  let g₀ := TauCeti.BoundedHolomorphicFunctions.of (complexThickening K n) G hG_diff
    (C * (4 / 3 : ℝ) ^ d) hG_bound
  have hg₀_mem : g₀ ∈ analyticGermStepSubmodule d K 𝕜 n := by
    intro hI y hy
    obtain ⟨a, has, hya⟩ := mem_iUnion₂.mp (hn hy)
    rw [TauCeti.BoundedHolomorphicFunctions.of_apply, hG_eq has hya]
    exact localTaylorSum_im_ofRealPi hk hbound hI (wOf a) (hball_sub_T a hya)
  let g : analyticGermStepSubmodule d K 𝕜 n := ⟨g₀, hg₀_mem⟩
  have hg_norm : g ∈ closedBall (0 : analyticGermStepSubmodule d K 𝕜 n) (C * (4 / 3 : ℝ) ^ d) := by
    rw [mem_closedBall_zero_iff]
    change ‖(g₀ : complexThickening K n →ᵇ ℂ)‖ ≤ C * (4 / 3 : ℝ) ^ d
    exact BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun z ↦ by
      rw [TauCeti.BoundedHolomorphicFunctions.of_apply]; exact hG_bound z.1 z.2
  refine ⟨g, hg_norm, ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalDeriv_eq_zero fun x α ↦ ?_
  rw [map_sub, sub_eq_zero]
  apply cplxEmbed_injective 𝕜
  rw [cplxEmbed_evalDeriv_stepToGerms n g x α]
  obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hsA x.2)
  have hxa_c : ofRealPi (x : Fin d → ℝ) ∈ ball (ofRealPi (a : Fin d → ℝ)) (ρ a) := by
    rw [mem_ball, dist_ofRealPi]; exact (mem_ball.mp hxa).trans (half_lt_self (hρ_pos a))
  have hx_Wa : x ∈ W (wOf a) :=
    hO_sub_W (hwOf_mem a) (hwOf_W a)
      (hρ_O a x ((mem_ball.mp hxa).trans (by linarith [hρ_pos a])))
  have hev : TauCeti.BoundedHolomorphicFunctions.extend g₀ =ᶠ[𝓝 (ofRealPi (x : Fin d → ℝ))]
      localTaylorSum φ (wOf a) := by
    filter_upwards [(complexThickening K n).isOpen.mem_nhds
        (ofRealPi_image_subset_complexThickening K n ⟨x.1, x.2, rfl⟩),
      isOpen_ball.mem_nhds hxa_c] with z hzU hza
    rw [TauCeti.BoundedHolomorphicFunctions.extend_apply g₀ ⟨z, hzU⟩,
      TauCeti.BoundedHolomorphicFunctions.of_apply]
    exact hG_eq has hza
  rw [partialDerivVec_congr_of_eventuallyEq hev α]
  exact hT_match (wOf a) x hx_Wa α

end analyticOnSetGerms
