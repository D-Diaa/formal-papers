module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPrincipal
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiUniqueness
public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import PaperLib.Dynamics.Complex.FatouSullivan.CauchyParameterC1

/-!
# Smooth Parameter Dependence of Compactly Supported Beltrami Solutions

This file proves the $C^1$ parameter dependence of normalized compactly supported planar Beltrami
homeomorphisms $\rho_t \colon \mathbb{C} \simeq_t \mathbb{C}$ solving
$\partial_{\bar z} \rho_t = \mu_t \partial_z \rho_t$ with $\rho_t(z) - z \to 0$ as $z \to \infty$,
following Ahlfors–Bers (1960) and Sullivan (1985):

1. Every `Complex.IsCompactBeltramiSolution` coincides pointwise with `Complex.principalBeltramiMap`
   for any admissible Beurling exponent $p > 2$ with $k \|B_p\| < 1$.
2. For a $C^1$ family $t \mapsto \mu_t$ on `ball 0 ε₀` supported in `closedBall 0 R` with
   $\|\mu_t\|_\infty \le 1/2$ and $\mu_0 = 0$, the unique $L^p$ Beltrami source
   $h_t = (I - M_{\mu_t} B_p)^{-1} \mu_t$ is `ContDiffOn ℝ 1` into `Lp ℂ p volume` and globally
   Lipschitz on `ball 0 ε₀`.
3. Consequently, $(t, w) \mapsto \rho_t(w)$ is globally uniformly Lipschitz in $t$, extends to
   homeomorphisms $\Phi_t \colon \widehat{\mathbb{C}} \simeq_t \widehat{\mathbb{C}}$ fixing
   $\infty$ with $t \mapsto \Phi_t(z)$ continuous for every $z \in \widehat{\mathbb{C}}$, and is
   jointly `ContDiffOn ℝ 1` on `ball 0 ε₀ ×ˢ W` for any open $W \subseteq \mathbb{C}$ separated
   from a closed set $K \subseteq \overline{B}(0, R)$ containing all $\mathrm{supp}(\mu_t)$.

## References

- Lars V. Ahlfors and Lipman Bers, *Riemann's mapping theorem for variable metrics*, Annals of
  Mathematics (2) **72** (1960), no. 2, 385–404, DOI `10.2307/1970141`.
- Dennis Sullivan, *Quasiconformal homeomorphisms and dynamics I. Solution of the Fatou–Julia
  problem on wandering domains*, Annals of Mathematics (2) **122** (1985), no. 3, 401–418,
  DOI `10.2307/1971308`.
-/

public section

namespace PaperLib.Dynamics

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section BeltramiDependence

/-! ### Step 1: Identifying `IsCompactBeltramiSolution` with `principalBeltramiMap` -/

private lemma isACLOn_sub {Ω : Set ℂ} {f g : ℂ → ℂ} (hf : IsACLOn Ω f) (hg : IsACLOn Ω g) :
    IsACLOn Ω (fun z ↦ f z - g z) := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨hfx, hfy⟩ := hf a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨hgx, hgy⟩ := hg a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  exact ⟨by filter_upwards [hfx, hgx] with y h1 h2 using h1.sub h2,
    by filter_upwards [hfy, hgy] with x h1 h2 using h1.sub h2⟩

private lemma eq_principalBeltramiMap_of_isCompactBeltramiSolution
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hρ : IsCompactBeltramiSolution k μ ρ)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∀ w : ℂ, ρ w = principalBeltramiMap hp2 hρ.isCompactBeltramiCoeff.isBeltramiCoeff.nonneg
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable
      hρ.isCompactBeltramiCoeff.hasCompactSupport
      hρ.isCompactBeltramiCoeff.ae_norm_le hcontr w := by
  have hk := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hμm := hρ.isCompactBeltramiCoeff.aestronglyMeasurable
  have hμc := hρ.isCompactBeltramiCoeff.hasCompactSupport
  have hμk := hρ.isCompactBeltramiCoeff.ae_norm_le
  set f : ℂ → ℂ := principalBeltramiMap hp2 hk.nonneg hμm hμc hμk hcontr
  set u : ℂ → ℂ := fun z ↦ ρ z - f z
  have hu_cont : Continuous u :=
    ρ.continuous.sub (continuous_principalBeltramiMap hp2 hk.nonneg hμm hμc hμk hcontr)
  have hu_acl : IsACLOn Set.univ u :=
    isACLOn_sub hρ.isQuasiconformalHomeomorphOn.isACLOn
      (isACLOn_principalBeltramiMap hp2 hk.nonneg hμm hμc hμk hcontr)
  have hρ_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z := by
    simpa only [Measure.restrict_univ] using hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
  have hf_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z :=
    ae_differentiableAt_principalBeltramiMap hp2 hk.nonneg hμm hμc hμk hcontr
  have hu_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z := by
    filter_upwards [hρ_diff, hf_diff] with z h1 h2 using h1.sub h2
  have hu_l2loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Set.univ volume := by
    have hρ_l2 := hρ.isQuasiconformalHomeomorphOn.2.2.2.1
    have hf_l2 :=
      locallyIntegrableOn_norm_fderiv_sq_principalBeltramiMap hp2 hk.nonneg hμm hμc hμk hcontr
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) volume :=
      ((measurable_fderiv ℝ u).aestronglyMeasurable.norm).pow 2
    intro x hx
    obtain ⟨s₁, hs₁, hi₁⟩ := hρ_l2 x hx
    obtain ⟨s₂, hs₂, hi₂⟩ := hf_l2 x hx
    refine ⟨s₁ ∩ s₂, Filter.inter_mem hs₁ hs₂, ?_⟩
    have hmaj : IntegrableOn
        (fun z : ℂ ↦ 2 * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2 + 2 * ‖fderiv ℝ f z‖ ^ 2)
        (s₁ ∩ s₂) volume :=
      ((hi₁.mono_set inter_subset_left).const_mul 2).add
        ((hi₂.mono_set inter_subset_right).const_mul 2)
    refine hmaj.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_of_ae hρ_diff, ae_restrict_of_ae hf_diff] with z h1 h2
    have hfd : fderiv ℝ u z = fderiv ℝ (ρ : ℂ → ℂ) z - fderiv ℝ f z :=
      (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
    rw [hfd]
    have htri : ‖fderiv ℝ (ρ : ℂ → ℂ) z - fderiv ℝ f z‖ ≤
        ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ + ‖fderiv ℝ f z‖ := norm_sub_le _ _
    have hsq : ‖fderiv ℝ (ρ : ℂ → ℂ) z - fderiv ℝ f z‖ ^ 2 ≤
        (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ + ‖fderiv ℝ f z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ - ‖fderiv ℝ f z‖)]
  have hu_bel : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar u z = μ z * planarWirtingerDeriv u z := by
    filter_upwards [hρ_diff, hf_diff, hρ.ae_planarWirtingerDerivBar_eq,
      ae_beltrami_principalBeltramiMap hp2 hk.nonneg hμm hμc hμk hcontr] with z h1 h2 hb1 hb2
    have hfd : fderiv ℝ u z = fderiv ℝ (ρ : ℂ → ℂ) z - fderiv ℝ f z :=
      (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
    have hd : planarWirtingerDeriv u z =
        planarWirtingerDeriv ρ z - planarWirtingerDeriv f z := by
      simp only [planarWirtingerDeriv_eq_fderiv, hfd, sub_apply]; ring
    have hdb : planarWirtingerDerivBar u z =
        planarWirtingerDerivBar ρ z - planarWirtingerDerivBar f z := by
      simp only [planarWirtingerDerivBar_eq_fderiv, hfd, sub_apply]; ring
    rw [hd, hdb, hb1, hb2]
    ring
  have hu_hol : DifferentiableOn ℂ u (tsupport μ)ᶜ :=
    hρ.differentiableOn_compl_tsupport.sub
      (differentiableOn_principalBeltramiMap_compl_tsupport hp2 hk.nonneg hμm hμc hμk hcontr)
  have hu_lim : Tendsto u (cocompact ℂ) (𝓝 0) := by
    have hsub := hρ.tendsto_sub_cocompact.sub
      (tendsto_principalBeltramiMap_sub_id_cocompact hp2 hk.nonneg hμm hμc hμk hcontr)
    rw [sub_self] at hsub
    refine hsub.congr fun z ↦ ?_
    change (ρ z - z) - (f z - z) = ρ z - f z
    ring
  intro w
  exact sub_eq_zero.mp (eq_zero_of_compactBeltrami_vanishing hk hμc hμk
    hu_cont hu_acl hu_diff hu_l2loc hu_bel hu_hol hu_lim w)

/-! ### Step 2: Inverse of `I - M_μ B_p` on `Lp ℂ p volume` via Banach contraction -/

private noncomputable def beltramiResolvent {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    (rhs : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  let M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
  have hc : ContractingWith
      ⟨k * ‖B‖, mul_nonneg hk (norm_nonneg _)⟩ (fun g ↦ rhs + M (B g)) := by
    refine ⟨by exact_mod_cast hcontr, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    calc ‖M (B (g₁ - g₂))‖ ≤ ‖M‖ * ‖B (g₁ - g₂)‖ := M.le_opNorm _
      _ ≤ k * (‖B‖ * ‖g₁ - g₂‖) :=
          mul_le_mul (norm_mulBeltramiCLM_le hk hμm hμk) (B.le_opNorm _) (norm_nonneg _) hk
      _ = (k * ‖B‖) * ‖g₁ - g₂‖ := by ring
  hc.fixedPoint _

private lemma beltramiResolvent_spec {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    (rhs : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) :
    beltramiResolvent hp2 hk hμm hμk hcontr rhs -
      mulBeltramiCLM hk hμm hμk
        (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
          (beltramiResolvent hp2 hk hμm hμk hcontr rhs)) = rhs := by
  rw [sub_eq_iff_eq_add]
  exact ((ContractingWith.fixedPoint_isFixedPt _).symm)

private lemma beltramiResolvent_unique {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    {u rhs : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)}
    (hu : u - mulBeltramiCLM hk hμm hμk
      (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top u) =
      rhs) :
    u = beltramiResolvent hp2 hk hμm hμk hcontr rhs := by
  set v := beltramiResolvent hp2 hk hμm hμk hcontr rhs
  have hv := beltramiResolvent_spec hp2 hk hμm hμk hcontr rhs
  have hbound := norm_le_of_sub_mulBeltrami_beurling hp2 hk hμm hμk hcontr (u - v)
  have hzero : u - v - mulBeltramiCLM hk hμm hμk
      (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        (u - v)) = 0 := by
    let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
    let M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
    change u - v - M (B (u - v)) = 0
    rw [map_sub, map_sub]
    calc u - v - (M (B u) - M (B v))
        = (u - M (B u)) - (v - M (B v)) := by abel
      _ = rhs - rhs := by rw [hu, hv]
      _ = 0 := sub_self rhs
  rw [hzero, norm_zero, mul_zero] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

private noncomputable def beltramiResolventCLM {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) →L[ℝ] Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := beltramiResolvent hp2 hk hμm hμk hcontr
      map_add' := fun x y ↦ by
        symm
        apply beltramiResolvent_unique hp2 hk hμm hμk hcontr
        let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        let M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
        let R := beltramiResolvent hp2 hk hμm hμk hcontr
        change R x + R y - M (B (R x + R y)) = x + y
        rw [map_add, map_add]
        calc R x + R y - (M (B (R x)) + M (B (R y)))
            = (R x - M (B (R x))) + (R y - M (B (R y))) := by abel
          _ = x + y := by
              rw [beltramiResolvent_spec, beltramiResolvent_spec]
      map_smul' := fun c x ↦ by
        symm
        dsimp only [RingHom.id_apply]
        apply beltramiResolvent_unique hp2 hk hμm hμk hcontr
        have hsmul : ∀ (T : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) →L[ℂ]
              Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ))
            (u : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)), T (c • u) = c • T u := fun T u ↦
          (T.restrictScalars ℝ).map_smul c u
        rw [hsmul, hsmul, ← smul_sub, beltramiResolvent_spec] }
    (1 - k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖)⁻¹
    (fun x ↦ by
      have h := norm_le_of_sub_mulBeltrami_beurling hp2 hk hμm hμk hcontr
        (beltramiResolvent hp2 hk hμm hμk hcontr x)
      rwa [beltramiResolvent_spec] at h)

/-! ### Step 3: `L^p` multiplication helpers on `closedBall 0 R` -/

private lemma memLp_mul_one_add {p : ℝ≥0} {R C : ℝ}
    {a : ℂ → ℂ} (hC : 0 ≤ C) (ham : AEStronglyMeasurable a volume)
    (hasupp : Function.support a ⊆ closedBall (0 : ℂ) R)
    (habd : ∀ᵐ z : ℂ ∂volume, ‖a z‖ ≤ C) (g : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) :
    MemLp (fun z : ℂ ↦ a z * (1 + (g : ℂ → ℂ) z)) (p : ℝ≥0∞) volume := by
  have ha_lp : MemLp a (p : ℝ≥0∞) volume :=
    memLp_of_hasCompactSupport_ae_bound ham
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) hasupp) habd
  have hag_lp : MemLp (fun z : ℂ ↦ a z * (g : ℂ → ℂ) z) (p : ℝ≥0∞) volume :=
    memLp_mulBeltrami hC ham habd g
  have hfun : (fun z : ℂ ↦ a z * (1 + (g : ℂ → ℂ) z)) =
      fun z ↦ a z + a z * (g : ℂ → ℂ) z := by
    ext z; ring
  rw [hfun]
  exact ha_lp.add hag_lp

private lemma norm_toLp_mul_one_add_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R C : ℝ}
    (hp2 : 2 < p) (hC : 0 ≤ C) {a : ℂ → ℂ} (ham : AEStronglyMeasurable a volume)
    (hasupp : Function.support a ⊆ closedBall (0 : ℂ) R)
    (habd : ∀ᵐ z : ℂ ∂volume, ‖a z‖ ≤ C) (g : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) :
    ‖(memLp_mul_one_add hC ham hasupp habd g).toLp (fun z ↦ a z * (1 + (g : ℂ → ℂ) z))‖ ≤
      C * (((volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))).toReal + ‖g‖) := by
  have ha_lp : MemLp a (p : ℝ≥0∞) volume :=
    memLp_of_hasCompactSupport_ae_bound ham
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) hasupp) habd
  have hag_lp : MemLp (fun z : ℂ ↦ a z * (g : ℂ → ℂ) z) (p : ℝ≥0∞) volume :=
    memLp_mulBeltrami hC ham habd g
  have hsplit : (memLp_mul_one_add hC ham hasupp habd g).toLp (fun z ↦ a z * (1 + (g : ℂ → ℂ) z)) =
      ha_lp.toLp a + mulBeltramiCLM hC ham habd g := by
    apply Lp.ext
    filter_upwards [(memLp_mul_one_add hC ham hasupp habd g).coeFn_toLp,
      Lp.coeFn_add (ha_lp.toLp a) (mulBeltramiCLM hC ham habd g),
      ha_lp.coeFn_toLp, coeFn_mulBeltramiCLM hC ham habd g] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    ring
  rw [hsplit]
  have h1 : ‖ha_lp.toLp a‖ ≤ C * ((volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))).toReal := by
    rw [Lp.norm_toLp]
    have he := eLpNorm_le_of_support_subset_closedBall hp2 hC ham hasupp habd
    have hfin : ENNReal.ofReal C * (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfin he
  have h2 : ‖mulBeltramiCLM hC ham habd g‖ ≤ C * ‖g‖ :=
    (mulBeltramiCLM hC ham habd).le_opNorm g |>.trans
      (mul_le_mul_of_nonneg_right (norm_mulBeltramiCLM_le hC ham habd) (norm_nonneg g))
  calc ‖ha_lp.toLp a + mulBeltramiCLM hC ham habd g‖
      ≤ ‖ha_lp.toLp a‖ + ‖mulBeltramiCLM hC ham habd g‖ := norm_add_le _ _
    _ ≤ C * ((volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))).toReal + C * ‖g‖ :=
        add_le_add h1 h2
    _ = C * (((volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))).toReal + ‖g‖) := by ring

/-! ### Step 5: Main `C¹` parameter-dependence theorem for Beltrami solutions -/

/-- **Smooth parameter dependence of compactly supported Beltrami homeomorphisms**:
given a `C¹` family `μ : (Fin M → ℝ) → ℂ → ℂ` on `ball 0 ε₀` supported in `closedBall 0 R` with
`μ 0 = 0`, `‖μ t z‖ ≤ 1 / 2` a.e., and uniform Lipschitz derivative `dμ`, the unique normalized
Beltrami homeomorphisms `ρ t : ℂ ≃ₜ ℂ` satisfy:
1. `ρ 0 = Homeomorph.refl ℂ`;
2. `IsCompactBeltramiSolution (1 / 2) (μ t) (ρ t)` for all `t ∈ ball 0 ε₀`;
3. Global uniform Lipschitz bound `‖ρ s w - ρ t w‖ ≤ C_lip * ‖s - t‖` for all `s, t ∈ ball 0 ε₀`
   and `w : ℂ`;
4. Joint `ContDiffOn ℝ 1` regularity of `(t, w) ↦ ρ t w` on `ball 0 ε₀ ×ˢ W` for any open set
   `W ⊆ ℂ` at positive distance from a closed set `K ⊆ closedBall 0 R` containing all
   `Function.support (μ t)`. -/
theorem exists_beltrami_family_solution {M : ℕ} {ε₀ R C₁ : ℝ}
    (hε₀ : 0 < ε₀) (hC₁ : 0 ≤ C₁)
    {μ : (Fin M → ℝ) → ℂ → ℂ}
    {dμ : (Fin M → ℝ) → ℂ → ((Fin M → ℝ) →L[ℝ] ℂ)}
    (hμ_zero : μ 0 = 0)
    (hμ_meas : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, AEStronglyMeasurable (μ t) volume)
    (hμ_supp : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, Function.support (μ t) ⊆ closedBall (0 : ℂ) R)
    (hμ_bound : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ᵐ z : ℂ ∂volume, ‖μ t z‖ ≤ 1 / 2)
    (hdμ_meas : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ v : Fin M → ℝ,
      AEStronglyMeasurable (fun z ↦ dμ t z v) volume)
    (hdμ_supp : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ v : Fin M → ℝ,
      Function.support (fun z ↦ dμ t z v) ⊆ closedBall (0 : ℂ) R)
    (hdμ_bound : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ᵐ z : ℂ ∂volume, ‖dμ t z‖ ≤ C₁)
    (hdμ_lip : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
      ∀ᵐ z : ℂ ∂volume, ‖dμ s z - dμ t z‖ ≤ C₁ * ‖s - t‖)
    (hμ_taylor : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
      ∀ᵐ z : ℂ ∂volume, ‖μ s z - μ t z - dμ t z (s - t)‖ ≤ C₁ * ‖s - t‖ ^ 2) :
    ∃ ρ : (Fin M → ℝ) → (ℂ ≃ₜ ℂ),
      ρ 0 = Homeomorph.refl ℂ ∧
      (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, IsCompactBeltramiSolution (1 / 2) (μ t) (ρ t)) ∧
      (∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
        ∀ w : ℂ, ‖ρ s w - ρ t w‖ ≤ C_lip * ‖s - t‖) ∧
      (∀ (K W : Set ℂ) (δ : ℝ), IsClosed K → K ⊆ closedBall (0 : ℂ) R →
        (∀ t ∈ ball (0 : Fin M → ℝ) ε₀, Function.support (μ t) ⊆ K) →
        IsOpen W → 0 < δ → (∀ w ∈ W, ∀ z ∈ K, δ ≤ ‖z - w‖) →
        ContDiffOn ℝ 1 (fun p : (Fin M → ℝ) × ℂ ↦ ρ p.1 p.2) (ball (0 : Fin M → ℝ) ε₀ ×ˢ W)) := by
  have hk : IsBeltramiCoeff (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hk0 : (0 : ℝ) ≤ 1 / 2 := hk.nonneg
  have hμ_cpt : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, HasCompactSupport (μ t) := fun t ht ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) (hμ_supp t ht)
  have hμ_coeff : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, IsCompactBeltramiCoeff (1 / 2) (μ t) :=
    fun t ht ↦ ⟨hk, hμ_meas t ht, hμ_cpt t ht, hμ_bound t ht⟩
  -- Choose a single Beurling exponent `p > 2` with `(1 / 2) * ‖B_p‖ < 1`.
  obtain ⟨p, hp2, _hp4, hcontr⟩ := exists_beurlingLp_mul_lt_one hk
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨one_le_coe_of_two_lt hp2⟩
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  let c₀ : ℝ := (1 - (1 / 2 : ℝ) * ‖B‖)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (by linarith)
  -- Define `ρ t` on `ball 0 ε₀` via `exists_isCompactBeltramiSolution`, and `refl` outside.
  classical
  let ρ : (Fin M → ℝ) → (ℂ ≃ₜ ℂ) := fun t ↦
    if ht : t ∈ ball (0 : Fin M → ℝ) ε₀ then
      (exists_isCompactBeltramiSolution (hμ_coeff t ht)).choose
    else Homeomorph.refl ℂ
  have hρ_sol : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, IsCompactBeltramiSolution (1 / 2) (μ t) (ρ t) := by
    intro t ht
    simp only [ρ, ht, ↓reduceDIte]
    exact (exists_isCompactBeltramiSolution (hμ_coeff t ht)).choose_spec
  have hρ0 : ρ 0 = Homeomorph.refl ℂ := by
    have hsol0 := hρ_sol 0 (mem_ball_self hε₀)
    rw [hμ_zero] at hsol0
    exact hsol0.eq_refl_of_zero
  -- Define the `L^p` Beltrami source `hLp t : Lp ℂ p volume` on `ball 0 ε₀` (and `0` outside).
  let hLp : (Fin M → ℝ) → Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := fun t ↦
    if ht : t ∈ ball (0 : Fin M → ℝ) ε₀ then
      beltramiSourceLp hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr
    else 0
  have hhLp_eq : ∀ t (ht : t ∈ ball (0 : Fin M → ℝ) ε₀),
      hLp t = beltramiSourceLp hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr :=
    fun t ht ↦ by simp only [hLp, ht, ↓reduceDIte]
  have hρ_eq_principal : ∀ t (ht : t ∈ ball (0 : Fin M → ℝ) ε₀) (w : ℂ),
      ρ t w = w + TauCeti.cauchyTransform
        (beltramiSource hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr) w :=
    fun t ht w ↦ eq_principalBeltramiMap_of_isCompactBeltramiSolution hp2 (hρ_sol t ht) hcontr w
  -- Uniform `L^p` norm bound on `hLp t` and `1 + B (hLp t)`.
  let Vp : ℝ := ((volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))).toReal
  have hVp_nn : 0 ≤ Vp := ENNReal.toReal_nonneg
  let M_h : ℝ := c₀ * ((1 / 2 : ℝ) * Vp)
  have hM_h_nn : 0 ≤ M_h := by positivity
  have hhLp_bound : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ‖hLp t‖ ≤ M_h := by
    intro t ht
    rw [hhLp_eq t ht]
    have h1 := norm_beltramiSourceLp_le hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr
    have h2 : ‖(memLp_of_hasCompactSupport_ae_bound (p := (p : ℝ≥0∞))
        (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht)).toLp (μ t)‖ ≤ (1 / 2 : ℝ) * Vp := by
      rw [Lp.norm_toLp]
      have he := eLpNorm_le_of_support_subset_closedBall hp2 hk0 (hμ_meas t ht) (hμ_supp t ht)
        (hμ_bound t ht)
      have hfin : ENNReal.ofReal (1 / 2 : ℝ) *
          (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
      simpa only [Vp, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hk0] using ENNReal.toReal_mono hfin he
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc₀_pos.le)
  let M_1B : ℝ := Vp + ‖B‖ * M_h
  have hM_1B_nn : 0 ≤ M_1B := by positivity
  have h1B_le : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, Vp + ‖B (hLp t)‖ ≤ M_1B := fun t ht ↦ by
    have hBh : ‖B (hLp t)‖ ≤ ‖B‖ * M_h :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hhLp_bound t ht) (norm_nonneg _))
    dsimp only [M_1B]; linarith
  -- Global Lipschitz bound on `μ`: `‖μ s z - μ t z‖ ≤ C_μ * ‖s - t‖` a.e.
  let C_μ : ℝ := C₁ * (1 + 2 * ε₀)
  have hC_μ_nn : 0 ≤ C_μ := by positivity
  have hμ_lip : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
      ∀ᵐ z : ℂ ∂volume, ‖μ s z - μ t z‖ ≤ C_μ * ‖s - t‖ := by
    intro t ht s hs
    have hst : ‖s - t‖ ≤ 2 * ε₀ := by
      rw [mem_ball_zero_iff] at hs ht
      calc ‖s - t‖ ≤ ‖s‖ + ‖t‖ := norm_sub_le s t
        _ ≤ ε₀ + ε₀ := add_le_add hs.le ht.le
        _ = 2 * ε₀ := by ring
    filter_upwards [hμ_taylor t ht s hs, hdμ_bound t ht] with z htz hdz
    have htri : ‖μ s z - μ t z‖ ≤ ‖μ s z - μ t z - dμ t z (s - t)‖ + ‖dμ t z (s - t)‖ := by
      simpa [sub_add_cancel] using norm_add_le (μ s z - μ t z - dμ t z (s - t)) (dμ t z (s - t))
    have hd_le : ‖dμ t z (s - t)‖ ≤ C₁ * ‖s - t‖ :=
      ((dμ t z).le_opNorm (s - t)).trans (mul_le_mul_of_nonneg_right hdz (norm_nonneg _))
    have hsq_le : C₁ * ‖s - t‖ ^ 2 ≤ C₁ * (2 * ε₀) * ‖s - t‖ := by
      have : ‖s - t‖ ^ 2 ≤ (2 * ε₀) * ‖s - t‖ := by nlinarith [norm_nonneg (s - t)]
      nlinarith
    dsimp only [C_μ]; linarith
  -- Key algebraic identity for `hLp s - hLp t`:
  -- `(1 - M_s B)(hLp s - hLp t) = (μ s - μ t) * (1 + B (hLp t))`.
  have hdiff_id : ∀ t (ht : t ∈ ball (0 : Fin M → ℝ) ε₀) s (hs : s ∈ ball (0 : Fin M → ℝ) ε₀),
      hLp s - hLp t - mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp s - hLp t)) =
        (memLp_mul_one_add (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
          ((hμ_meas s hs).sub (hμ_meas t ht) :
            AEStronglyMeasurable (fun z ↦ μ s z - μ t z) volume)
          (fun z hz ↦ by
            by_cases hs0 : μ s z = 0
            · have ht0 : μ t z ≠ 0 := by intro h; exact hz (by simp [hs0, h])
              exact hμ_supp t ht ht0
            · exact hμ_supp s hs hs0)
          (hμ_lip t ht s hs) (B (hLp t))).toLp
          (fun z ↦ (μ s z - μ t z) * (1 + (B (hLp t) : ℂ → ℂ) z)) := by
    intro t ht s hs
    apply Lp.ext
    have hfs := beltramiSourceLp_eq hp2 hk0 (hμ_meas s hs) (hμ_cpt s hs) (hμ_bound s hs) hcontr
    have hft := beltramiSourceLp_eq hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr
    rw [← hhLp_eq s hs] at hfs
    rw [← hhLp_eq t ht] at hft
    let a₁ := (memLp_of_hasCompactSupport_ae_bound (p := (p : ℝ≥0∞))
      (hμ_meas s hs) (hμ_cpt s hs) (hμ_bound s hs)).toLp (μ s)
    let a₂ := (memLp_of_hasCompactSupport_ae_bound (p := (p : ℝ≥0∞))
      (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht)).toLp (μ t)
    let b₁ := mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp t))
    let b₂ := mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (hLp t))
    have hlhs_eq : hLp s - hLp t -
        mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp s - hLp t)) =
        (a₁ - a₂) + (b₁ - b₂) := by
      rw [map_sub, map_sub]
      nth_rw 1 [hfs, hft]
      abel
    rw [hlhs_eq]
    have hsub_lp : MemLp (fun z ↦ (μ s z - μ t z) * (1 + (B (hLp t) : ℂ → ℂ) z))
        (p : ℝ≥0∞) volume :=
      memLp_mul_one_add (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
        ((hμ_meas s hs).sub (hμ_meas t ht))
        (fun z hz ↦ by
          by_cases hs0 : μ s z = 0
          · have ht0 : μ t z ≠ 0 := by intro h; exact hz (by simp [hs0, h])
            exact hμ_supp t ht ht0
          · exact hμ_supp s hs hs0)
        (hμ_lip t ht s hs) (B (hLp t))
    filter_upwards [Lp.coeFn_add (a₁ - a₂) (b₁ - b₂), Lp.coeFn_sub a₁ a₂, Lp.coeFn_sub b₁ b₂,
      (memLp_of_hasCompactSupport_ae_bound (p := (p : ℝ≥0∞))
        (hμ_meas s hs) (hμ_cpt s hs) (hμ_bound s hs)).coeFn_toLp,
      (memLp_of_hasCompactSupport_ae_bound (p := (p : ℝ≥0∞))
        (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht)).coeFn_toLp,
      coeFn_mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp t)),
      coeFn_mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (hLp t)),
      hsub_lp.coeFn_toLp]
      with z h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.add_apply, h2, h3, Pi.sub_apply, Pi.sub_apply, h4, h5, h6, h7, h8]
    ring
  -- Global Lipschitz bound on `hLp`: `‖hLp s - hLp t‖ ≤ C_h * ‖s - t‖`.
  let C_h : ℝ := c₀ * C_μ * M_1B
  have hC_h_nn : 0 ≤ C_h := by positivity
  have hhLp_lip : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
      ‖hLp s - hLp t‖ ≤ C_h * ‖s - t‖ := by
    intro t ht s hs
    have hnb := norm_le_of_sub_mulBeltrami_beurling hp2 hk0 (hμ_meas s hs) (hμ_bound s hs) hcontr
      (hLp s - hLp t)
    rw [hdiff_id t ht s hs] at hnb
    have hrhs := norm_toLp_mul_one_add_le hp2 (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
      ((hμ_meas s hs).sub (hμ_meas t ht))
      (fun z hz ↦ by
        by_cases hs0 : μ s z = 0
        · exact hμ_supp t ht (fun h ↦ hz (by simp [hs0, h]))
        · exact hμ_supp s hs hs0)
      (hμ_lip t ht s hs) (B (hLp t))
    calc ‖hLp s - hLp t‖
        ≤ c₀ * (C_μ * ‖s - t‖ * (Vp + ‖B (hLp t)‖)) :=
          hnb.trans (mul_le_mul_of_nonneg_left hrhs hc₀_pos.le)
      _ ≤ c₀ * (C_μ * ‖s - t‖ * M_1B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (h1B_le t ht) (mul_nonneg hC_μ_nn (norm_nonneg _)))
            hc₀_pos.le
      _ = C_h * ‖s - t‖ := by dsimp only [C_h]; ring
  -- Part 3: Global uniform Lipschitz bound on `ρ s w - ρ t w`.
  obtain ⟨C_T, hC_T_nn, hC_T⟩ := exists_global_cauchyTransform_bound p hp2 R
  have hρ_lip : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
      ∀ w : ℂ, ‖ρ s w - ρ t w‖ ≤ (C_T * C_h) * ‖s - t‖ := by
    intro t ht s hs w
    rw [hρ_eq_principal s hs w, hρ_eq_principal t ht w]
    set fs := beltramiSource hp2 hk0 (hμ_meas s hs) (hμ_cpt s hs) (hμ_bound s hs) hcontr
    set ft := beltramiSource hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr
    have hfs_m : MemLp fs (p : ℝ≥0∞) volume :=
      memLp_beltramiSource hp2 hk0 (hμ_meas s hs) (hμ_cpt s hs) (hμ_bound s hs) hcontr
    have hft_m : MemLp ft (p : ℝ≥0∞) volume :=
      memLp_beltramiSource hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr
    have hfs_s : Function.support fs ⊆ closedBall (0 : ℂ) R :=
      (support_beltramiSource_subset hp2 hk0 (hμ_meas s hs) (hμ_cpt s hs) (hμ_bound s hs) hcontr)
        |>.trans (hμ_supp s hs)
    have hft_s : Function.support ft ⊆ closedBall (0 : ℂ) R :=
      (support_beltramiSource_subset hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr)
        |>.trans (hμ_supp t ht)
    have hsub_eq : (w + TauCeti.cauchyTransform fs w) - (w + TauCeti.cauchyTransform ft w) =
        TauCeti.cauchyTransform (fs - ft) w := by
      rw [add_sub_add_left_eq_sub, cauchyTransform_sub_of_memLp hp2 hfs_m hft_m hfs_s hft_s w]
    rw [hsub_eq]
    have hsupp_sub : Function.support (fs - ft) ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
      by_cases h1 : fs z = 0
      · exact hft_s (fun h2 ↦ hz (by simp [Pi.sub_apply, h1, h2]))
      · exact hfs_s h1
    have hbd := hC_T (fs - ft) (hfs_m.sub hft_m) hsupp_sub w
    have hnorm_eq : (eLpNorm (fs - ft) (p : ℝ≥0∞) volume).toReal = ‖hLp s - hLp t‖ := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [beltramiSource_ae_eq_lp hp2 hk0 (hμ_meas s hs) (hμ_cpt s hs)
          (hμ_bound s hs) hcontr,
        beltramiSource_ae_eq_lp hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr,
        Lp.coeFn_sub (hLp s) (hLp t)] with z h1 h2 h3
      dsimp only [fs, ft]
      rw [Pi.sub_apply, h3, Pi.sub_apply, hhLp_eq s hs, hhLp_eq t ht, h1, h2]
    rw [hnorm_eq] at hbd
    calc ‖TauCeti.cauchyTransform (fs - ft) w‖
        ≤ C_T * ‖hLp s - hLp t‖ := hbd
      _ ≤ C_T * (C_h * ‖s - t‖) := mul_le_mul_of_nonneg_left (hhLp_lip t ht s hs) hC_T_nn
      _ = C_T * C_h * ‖s - t‖ := by ring
  -- Construct the Fréchet derivative `L t : (Fin M → ℝ) →L[ℝ] Lp ℂ p volume` of `hLp`.
  let mkRhs : ∀ (t : Fin M → ℝ), t ∈ ball (0 : Fin M → ℝ) ε₀ → ∀ (v : Fin M → ℝ),
      MemLp (fun z ↦ dμ t z v * (1 + (B (hLp t) : ℂ → ℂ) z)) (p : ℝ≥0∞) volume :=
    fun t ht v ↦ memLp_mul_one_add (mul_nonneg hC₁ (norm_nonneg v)) (hdμ_meas t ht v)
      (hdμ_supp t ht v)
      (by
        filter_upwards [hdμ_bound t ht] with z hz
        exact ((dμ t z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg v)))
      (B (hLp t))
  let rhsDeriv : ∀ (t : Fin M → ℝ), t ∈ ball (0 : Fin M → ℝ) ε₀ →
      (Fin M → ℝ) →L[ℝ] Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := fun t ht ↦
    LinearMap.mkContinuous
      { toFun := fun v ↦ (mkRhs t ht v).toLp _
        map_add' := fun v₁ v₂ ↦ by
          apply Lp.ext
          filter_upwards [(mkRhs t ht (v₁ + v₂)).coeFn_toLp,
            Lp.coeFn_add ((mkRhs t ht v₁).toLp _) ((mkRhs t ht v₂).toLp _),
            (mkRhs t ht v₁).coeFn_toLp, (mkRhs t ht v₂).coeFn_toLp] with z h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4, map_add, add_mul]
        map_smul' := fun c v ↦ by
          dsimp only [RingHom.id_apply]
          apply Lp.ext
          filter_upwards [(mkRhs t ht (c • v)).coeFn_toLp,
            Lp.coeFn_smul c ((mkRhs t ht v).toLp _), (mkRhs t ht v).coeFn_toLp] with z h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, map_smul, smul_mul_assoc] }
      (C₁ * M_1B)
      (fun v ↦ by
        have h1 := norm_toLp_mul_one_add_le hp2 (mul_nonneg hC₁ (norm_nonneg v))
          (hdμ_meas t ht v) (hdμ_supp t ht v)
          (by
            filter_upwards [hdμ_bound t ht] with z hz
            exact ((dμ t z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg v)))
          (B (hLp t))
        calc _ ≤ C₁ * ‖v‖ * M_1B :=
              h1.trans (mul_le_mul_of_nonneg_left (h1B_le t ht) (mul_nonneg hC₁ (norm_nonneg v)))
          _ = C₁ * M_1B * ‖v‖ := by ring)
  let L : (Fin M → ℝ) → ((Fin M → ℝ) →L[ℝ] Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) := fun t ↦
    if ht : t ∈ ball (0 : Fin M → ℝ) ε₀ then
      (beltramiResolventCLM hp2 hk0 (hμ_meas t ht) (hμ_bound t ht) hcontr).comp (rhsDeriv t ht)
    else 0
  have hL_spec : ∀ t (ht : t ∈ ball (0 : Fin M → ℝ) ε₀) (v : Fin M → ℝ),
      L t v - mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (L t v)) =
        rhsDeriv t ht v := by
    intro t ht v
    simp only [L, ht, ↓reduceDIte, ContinuousLinearMap.comp_apply]
    exact beltramiResolvent_spec hp2 hk0 (hμ_meas t ht) (hμ_bound t ht) hcontr (rhsDeriv t ht v)
  have hL_norm : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ‖L t‖ ≤ c₀ * (C₁ * M_1B) := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h := norm_le_of_sub_mulBeltrami_beurling hp2 hk0 (hμ_meas t ht) (hμ_bound t ht) hcontr
      (L t v)
    rw [hL_spec t ht v] at h
    have hr := (rhsDeriv t ht).le_opNorm v
    have hr_le : ‖rhsDeriv t ht‖ ≤ C₁ * M_1B := LinearMap.mkContinuous_norm_le _ (by positivity) _
    calc ‖L t v‖ ≤ c₀ * ‖rhsDeriv t ht v‖ := h
      _ ≤ c₀ * (C₁ * M_1B * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right hr_le (norm_nonneg v)))
            hc₀_pos.le
      _ = c₀ * (C₁ * M_1B) * ‖v‖ := by ring
  -- Prove `HasFDerivAt hLp (L t) t` for every `t ∈ ball 0 ε₀`.
  have hhLp_fderiv : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, HasFDerivAt hLp (L t) t := by
    intro t ht
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    let C_err : ℝ := c₀ * (C₁ * M_1B + C_μ * ‖B‖ * C_h)
    have hC_err_nn : 0 ≤ C_err := by positivity
    have hquad : ∀ᶠ v in 𝓝 (0 : Fin M → ℝ), ‖hLp (t + v) - hLp t - L t v‖ ≤ C_err * ‖v‖ ^ 2 := by
      have hopen : {v : Fin M → ℝ | t + v ∈ ball (0 : Fin M → ℝ) ε₀} ∈ 𝓝 (0 : Fin M → ℝ) := by
        have hc : Continuous (fun v : Fin M → ℝ ↦ t + v) := continuous_const.add continuous_id
        exact (isOpen_ball.preimage hc).mem_nhds (by simpa using ht)
      filter_upwards [hopen] with v hv
      set s : Fin M → ℝ := t + v
      have hs : s ∈ ball (0 : Fin M → ℝ) ε₀ := hv
      have hsv : s - t = v := by simp [s]
      have hnb := norm_le_of_sub_mulBeltrami_beurling hp2 hk0 (hμ_meas t ht) (hμ_bound t ht) hcontr
        (hLp s - hLp t - L t v)
      -- Split `(1 - M_t B)(h_s - h_t - L_t v) = rem₁ + rem₂`.
      have hrem1_m : AEStronglyMeasurable (fun z ↦ μ s z - μ t z - dμ t z v) volume :=
        ((hμ_meas s hs).sub (hμ_meas t ht)).sub (hdμ_meas t ht v)
      have hrem1_s : Function.support (fun z ↦
          μ s z - μ t z - dμ t z v) ⊆ closedBall (0 : ℂ) R := by
        intro z hz
        by_cases h1 : μ s z ≠ 0
        · exact hμ_supp s hs h1
        · by_cases h2 : μ t z ≠ 0
          · exact hμ_supp t ht h2
          · push Not at h1 h2
            exact hdμ_supp t ht v (fun h3 ↦ hz (by simp [h1, h2, h3]))
      have hrem1_b : ∀ᵐ z : ℂ ∂volume, ‖μ s z - μ t z - dμ t z v‖ ≤ C₁ * ‖v‖ ^ 2 := by
        simpa [hsv] using hμ_taylor t ht s hs
      let rem₁ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
        (memLp_mul_one_add (by positivity : 0 ≤ C₁ * ‖v‖ ^ 2) hrem1_m hrem1_s hrem1_b
          (B (hLp t))).toLp (fun z ↦ (μ s z - μ t z - dμ t z v) * (1 + (B (hLp t) : ℂ → ℂ) z))
      let rem₂ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
        mulBeltramiCLM (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
          ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs) (B (hLp s - hLp t))
      have hsplit : hLp s - hLp t - L t v -
          mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (hLp s - hLp t - L t v)) =
          rem₁ + rem₂ := by
        have hrel : hLp s - hLp t - L t v -
            mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (hLp s - hLp t - L t v)) =
            ((hLp s - hLp t - mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp s -
              hLp t))) -
              (L t v - mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (L t v)))) +
            (mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp s - hLp t)) -
              mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (hLp s - hLp t))) := by
          rw [map_sub, map_sub]
          abel
        rw [hrel, hdiff_id t ht s hs, hL_spec t ht v]
        apply Lp.ext
        have hsub_lp : MemLp (fun z ↦ (μ s z - μ t z) * (1 + (B (hLp t) : ℂ → ℂ) z))
            (p : ℝ≥0∞) volume :=
          memLp_mul_one_add (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
            ((hμ_meas s hs).sub (hμ_meas t ht))
            (fun z hz ↦ by
              by_cases hs0 : μ s z = 0
              · have ht0 : μ t z ≠ 0 := by intro h; exact hz (by simp [hs0, h])
                exact hμ_supp t ht ht0
              · exact hμ_supp s hs hs0)
            (hμ_lip t ht s hs) (B (hLp t))
        have hrem1_lp : MemLp (fun z ↦ (μ s z - μ t z - dμ t z v) * (1 + (B (hLp t) : ℂ → ℂ) z))
            (p : ℝ≥0∞) volume :=
          memLp_mul_one_add (by positivity : 0 ≤ C₁ * ‖v‖ ^ 2) hrem1_m hrem1_s hrem1_b (B (hLp t))
        let a₁ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
          hsub_lp.toLp (fun z ↦ (μ s z - μ t z) * (1 + (B (hLp t) : ℂ → ℂ) z))
        let a₂ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := rhsDeriv t ht v
        let a₃ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
          mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp s - hLp t))
        let a₄ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
          mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (hLp s - hLp t))
        change ((a₁ - a₂ + (a₃ - a₄) : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ) =ᵐ[volume]
          ((rem₁ + rem₂ : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ)
        filter_upwards [Lp.coeFn_add (a₁ - a₂) (a₃ - a₄), Lp.coeFn_sub a₁ a₂, Lp.coeFn_sub a₃ a₄,
          hsub_lp.coeFn_toLp, (mkRhs t ht v).coeFn_toLp,
          coeFn_mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (hLp s - hLp t)),
          coeFn_mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (hLp s - hLp t)),
          Lp.coeFn_add rem₁ rem₂, hrem1_lp.coeFn_toLp,
          coeFn_mulBeltramiCLM (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
            ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs) (B (hLp s - hLp t))]
          with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        rw [h1, Pi.add_apply, h2, h3, Pi.sub_apply, Pi.sub_apply]
        dsimp only [a₁, a₂, a₃, a₄, rhsDeriv, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, rem₁, rem₂]
        rw [h4, h5, h6, h7, h8, Pi.add_apply, h9, h10]
        simp only [Pi.sub_apply]
        ring
      have hrem1_norm : ‖rem₁‖ ≤ C₁ * M_1B * ‖v‖ ^ 2 := by
        have h1 := norm_toLp_mul_one_add_le hp2 (by positivity : 0 ≤ C₁ * ‖v‖ ^ 2)
          hrem1_m hrem1_s hrem1_b (B (hLp t))
        calc ‖rem₁‖ ≤ C₁ * ‖v‖ ^ 2 * M_1B :=
              h1.trans (mul_le_mul_of_nonneg_left (h1B_le t ht) (by positivity))
          _ = C₁ * M_1B * ‖v‖ ^ 2 := by ring
      have hrem2_norm : ‖rem₂‖ ≤ C_μ * ‖B‖ * C_h * ‖v‖ ^ 2 := by
        have h1 := (mulBeltramiCLM (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
          ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs)).le_opNorm (B (hLp s - hLp t))
        have h2 := norm_mulBeltramiCLM_le (p := (p : ℝ≥0∞))
          (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
          ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs)
        have h3 := (B.le_opNorm (hLp s - hLp t)).trans
          (mul_le_mul_of_nonneg_left (hhLp_lip t ht s hs) (norm_nonneg _))
        calc ‖rem₂‖ ≤ (C_μ * ‖s - t‖) * (‖B‖ * (C_h * ‖s - t‖)) :=
              h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
          _ = C_μ * ‖B‖ * C_h * ‖v‖ ^ 2 := by rw [hsv]; ring
      rw [hsplit] at hnb
      calc ‖hLp s - hLp t - L t v‖
          ≤ c₀ * (‖rem₁‖ + ‖rem₂‖) := hnb.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _)
            hc₀_pos.le)
        _ ≤ c₀ * (C₁ * M_1B * ‖v‖ ^ 2 + C_μ * ‖B‖ * C_h * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hrem1_norm hrem2_norm) hc₀_pos.le
        _ = C_err * ‖v‖ ^ 2 := by dsimp only [C_err]; ring
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hball_nhds : Metric.ball (0 : Fin M → ℝ) (ε / (C_err + 1)) ∈ 𝓝 (0 : Fin M → ℝ) :=
      Metric.ball_mem_nhds 0 (div_pos hε (by positivity))
    filter_upwards [hquad, hball_nhds] with v hv hvb
    have hlt : ‖v‖ < ε / (C_err + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hvb
    have h1 : C_err * ‖v‖ ≤ ε := by
      have hle : (C_err + 1) * ‖v‖ < ε := (lt_div_iff₀' (by positivity : 0 < C_err + 1)).mp hlt
      nlinarith [norm_nonneg v]
    calc ‖hLp (t + v) - hLp t - L t v‖
        ≤ C_err * ‖v‖ ^ 2 := hv
      _ = (C_err * ‖v‖) * ‖v‖ := by ring
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
  -- Prove `L` is Lipschitz (hence continuous) on `ball 0 ε₀`.
  have hL_cont : ContinuousOn L (ball (0 : Fin M → ℝ) ε₀) := by
    let C_L : ℝ := c₀ * (C₁ * M_1B + C₁ * ‖B‖ * C_h + C_μ * ‖B‖ * (c₀ * (C₁ * M_1B)))
    have hL_lip : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ s ∈ ball (0 : Fin M → ℝ) ε₀,
        ‖L s - L t‖ ≤ C_L * ‖s - t‖ := by
      intro t ht s hs
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hnb := norm_le_of_sub_mulBeltrami_beurling hp2 hk0 (hμ_meas t ht) (hμ_bound t ht) hcontr
        (L s v - L t v)
      have hdμ_sub_m : AEStronglyMeasurable (fun z ↦ dμ s z v - dμ t z v) volume :=
        (hdμ_meas s hs v).sub (hdμ_meas t ht v)
      have hdμ_sub_s : Function.support (fun z ↦ dμ s z v - dμ t z v) ⊆ closedBall (0 : ℂ) R := by
        intro z hz
        by_cases h1 : dμ s z v ≠ 0
        · exact hdμ_supp s hs v h1
        · push Not at h1
          exact hdμ_supp t ht v (fun h2 ↦ hz (by simp [h1, h2]))
      have hdμ_sub_b : ∀ᵐ z : ℂ ∂volume, ‖dμ s z v - dμ t z v‖ ≤ C₁ * ‖s - t‖ * ‖v‖ := by
        filter_upwards [hdμ_lip t ht s hs] with z hz
        calc ‖dμ s z v - dμ t z v‖ = ‖(dμ s z - dμ t z) v‖ := rfl
          _ ≤ ‖dμ s z - dμ t z‖ * ‖v‖ := (dμ s z - dμ t z).le_opNorm v
          _ ≤ (C₁ * ‖s - t‖) * ‖v‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg v)
      have ht1_lp : MemLp (fun z ↦ (dμ s z v - dμ t z v) * (1 + (B (hLp s) : ℂ → ℂ) z))
          (p : ℝ≥0∞) volume :=
        memLp_mul_one_add (by positivity : 0 ≤ C₁ * ‖s - t‖ * ‖v‖) hdμ_sub_m hdμ_sub_s hdμ_sub_b
          (B (hLp s))
      let term1 : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
        ht1_lp.toLp (fun z ↦ (dμ s z v - dμ t z v) * (1 + (B (hLp s) : ℂ → ℂ) z))
      have hdμ_t_b : ∀ᵐ z : ℂ ∂volume, ‖dμ t z v‖ ≤ C₁ * ‖v‖ := by
        filter_upwards [hdμ_bound t ht] with z hz
        exact ((dμ t z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg v))
      let term2 : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
        mulBeltramiCLM (mul_nonneg hC₁ (norm_nonneg v)) (hdμ_meas t ht v) hdμ_t_b
          (B (hLp s - hLp t))
      let term3 : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
        mulBeltramiCLM (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
          ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs) (B (L s v))
      have hsplit : L s v - L t v -
          mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (L s v - L t v)) =
          term1 + term2 + term3 := by
        have hrel : L s v - L t v -
            mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (L s v - L t v)) =
            (rhsDeriv s hs v - rhsDeriv t ht v) +
            (mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (L s v)) -
              mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (L s v))) := by
          rw [map_sub, map_sub, ← hL_spec s hs v, ← hL_spec t ht v]
          abel
        rw [hrel]
        apply Lp.ext
        let b₁ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := rhsDeriv s hs v
        let b₂ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := rhsDeriv t ht v
        let b₃ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
          mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (L s v))
        let b₄ : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
          mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (L s v))
        change ((b₁ - b₂ + (b₃ - b₄) : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ) =ᵐ[volume]
          ((term1 + term2 + term3 : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ)
        filter_upwards [Lp.coeFn_add (b₁ - b₂) (b₃ - b₄), Lp.coeFn_sub b₁ b₂, Lp.coeFn_sub b₃ b₄,
          (mkRhs s hs v).coeFn_toLp, (mkRhs t ht v).coeFn_toLp,
          coeFn_mulBeltramiCLM hk0 (hμ_meas s hs) (hμ_bound s hs) (B (L s v)),
          coeFn_mulBeltramiCLM hk0 (hμ_meas t ht) (hμ_bound t ht) (B (L s v)),
          Lp.coeFn_add (term1 + term2) term3, Lp.coeFn_add term1 term2,
          ht1_lp.coeFn_toLp,
          coeFn_mulBeltramiCLM (mul_nonneg hC₁ (norm_nonneg v)) (hdμ_meas t ht v) hdμ_t_b
            (B (hLp s - hLp t)),
          coeFn_mulBeltramiCLM (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
            ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs) (B (L s v)),
          Lp.coeFn_sub (B (hLp s)) (B (hLp t))]
          with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        have hBs : (B (hLp s - hLp t) : ℂ → ℂ) z = (B (hLp s) : ℂ → ℂ) z -
            (B (hLp t) : ℂ → ℂ) z := by
          rw [map_sub, h13, Pi.sub_apply]
        rw [h1, Pi.add_apply, h2, h3, Pi.sub_apply, Pi.sub_apply, h8, Pi.add_apply, h9,
          Pi.add_apply]
        dsimp only [b₁, b₂, b₃, b₄, rhsDeriv, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, term1, term2, term3]
        rw [h4, h5, h6, h7, h10, h11, h12, hBs]
        simp only [Pi.sub_apply]
        ring
      have ht1 : ‖term1‖ ≤ C₁ * M_1B * ‖s - t‖ * ‖v‖ := by
        have h1 := norm_toLp_mul_one_add_le hp2 (by positivity : 0 ≤ C₁ * ‖s - t‖ * ‖v‖)
          hdμ_sub_m hdμ_sub_s hdμ_sub_b (B (hLp s))
        calc ‖term1‖ ≤ C₁ * ‖s - t‖ * ‖v‖ * M_1B :=
              h1.trans (mul_le_mul_of_nonneg_left (h1B_le s hs) (by positivity))
          _ = C₁ * M_1B * ‖s - t‖ * ‖v‖ := by ring
      have ht2 : ‖term2‖ ≤ C₁ * ‖B‖ * C_h * ‖s - t‖ * ‖v‖ := by
        have h1 := (mulBeltramiCLM (mul_nonneg hC₁ (norm_nonneg v)) (hdμ_meas t ht v)
          hdμ_t_b).le_opNorm (B (hLp s - hLp t))
        have h2 := norm_mulBeltramiCLM_le (p := (p : ℝ≥0∞))
          (mul_nonneg hC₁ (norm_nonneg v)) (hdμ_meas t ht v) hdμ_t_b
        have h3 := (B.le_opNorm (hLp s - hLp t)).trans
          (mul_le_mul_of_nonneg_left (hhLp_lip t ht s hs) (norm_nonneg _))
        calc ‖term2‖ ≤ (C₁ * ‖v‖) * (‖B‖ * (C_h * ‖s - t‖)) :=
              h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
          _ = C₁ * ‖B‖ * C_h * ‖s - t‖ * ‖v‖ := by ring
      have ht3 : ‖term3‖ ≤ C_μ * ‖B‖ * (c₀ * (C₁ * M_1B)) * ‖s - t‖ * ‖v‖ := by
        have h1 := (mulBeltramiCLM (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
          ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs)).le_opNorm (B (L s v))
        have h2 := norm_mulBeltramiCLM_le (p := (p : ℝ≥0∞))
          (mul_nonneg hC_μ_nn (norm_nonneg (s - t)))
          ((hμ_meas s hs).sub (hμ_meas t ht)) (hμ_lip t ht s hs)
        have hLsv : ‖L s v‖ ≤ c₀ * (C₁ * M_1B) * ‖v‖ :=
          ((L s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hL_norm s hs) (norm_nonneg v))
        have h3 := (B.le_opNorm (L s v)).trans
          (mul_le_mul_of_nonneg_left hLsv (norm_nonneg _))
        calc ‖term3‖ ≤ (C_μ * ‖s - t‖) * (‖B‖ * (c₀ * (C₁ * M_1B) * ‖v‖)) :=
              h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
          _ = C_μ * ‖B‖ * (c₀ * (C₁ * M_1B)) * ‖s - t‖ * ‖v‖ := by ring
      rw [hsplit] at hnb
      calc ‖(L s - L t) v‖ = ‖L s v - L t v‖ := rfl
        _ ≤ c₀ * ‖term1 + term2 + term3‖ := hnb
        _ ≤ c₀ * (‖term1‖ + ‖term2‖ + ‖term3‖) :=
            mul_le_mul_of_nonneg_left
              (by linarith [norm_add_le (term1 + term2) term3, norm_add_le term1 term2]) hc₀_pos.le
        _ ≤ c₀ * (C₁ * M_1B * ‖s - t‖ * ‖v‖ + C₁ * ‖B‖ * C_h * ‖s - t‖ * ‖v‖ +
              C_μ * ‖B‖ * (c₀ * (C₁ * M_1B)) * ‖s - t‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le
        _ = C_L * ‖s - t‖ * ‖v‖ := by dsimp only [C_L]; ring
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (C_L + 1), div_pos hε (by positivity), fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖L s - L t‖ ≤ C_L * ‖s - t‖ := hL_lip t ht s hs
      _ ≤ (C_L + 1) * ‖s - t‖ := by nlinarith [norm_nonneg (s - t)]
      _ < ε := (lt_div_iff₀' (by positivity : 0 < C_L + 1)).mp hdist
  -- Assemble the 4 conclusions.
  refine ⟨ρ, hρ0, hρ_sol, ⟨C_T * C_h, mul_nonneg hC_T_nn hC_h_nn, hρ_lip⟩, ?_⟩
  -- Part 4: Joint `ContDiffOn ℝ 1` of `(t, w) ↦ ρ t w` on `ball 0 ε₀ ×ˢ W`.
  intro K W δ hK_cl hK_sub hμ_K hW_open hδ hdist_KW
  have hK_meas : MeasurableSet K := hK_cl.measurableSet
  let cπ : ℝ := -(Real.pi)⁻¹
  have hρ_int : ∀ t ∈ ball (0 : Fin M → ℝ) ε₀, ∀ w ∈ W,
      ρ t w = w + cπ • ∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z := by
    intro t ht w _hw
    rw [hρ_eq_principal t ht w]
    congr 1
    set ft := beltramiSource hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr
    rw [TauCeti.cauchyTransform_apply]
    simp_rw [smul_eq_mul]
    have hft_K : Function.support ft ⊆ K :=
      (support_beltramiSource_subset hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht) (hμ_bound t ht) hcontr)
        |>.trans (hμ_K t ht)
    have hneg_eq : (∫ z : ℂ, (w - z)⁻¹ * ft z) = -(∫ z : ℂ, (z - w)⁻¹ * ft z) := by
      rw [← integral_neg]
      congr 1; ext z
      have : (w - z)⁻¹ = -((z - w)⁻¹) := by rw [← neg_sub z w, inv_neg]
      rw [this, neg_mul]
    have hint_eq : (∫ z : ℂ, (z - w)⁻¹ * ft z) = ∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z := by
      have hind : K.indicator (fun z ↦ (z - w)⁻¹ * ft z) = fun z ↦ (z - w)⁻¹ * ft z := by
        ext z
        by_cases hz : z ∈ K
        · simp [indicator_of_mem hz]
        · have h0 : ft z = 0 := Function.notMem_support.mp fun h ↦ hz (hft_K h)
          simp [indicator_of_notMem hz, h0]
      rw [← hind, integral_indicator hK_meas]
      refine setIntegral_congr_ae hK_meas ?_
      filter_upwards [beltramiSource_ae_eq_lp hp2 hk0 (hμ_meas t ht) (hμ_cpt t ht)
        (hμ_bound t ht) hcontr] with z hz _
      dsimp only [ft]
      rw [hhLp_eq t ht, hz]
    rw [hneg_eq, hint_eq]
    simp only [cπ, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv]
    ring
  have hWK : Disjoint W K := Set.disjoint_left.mpr fun w hwW hzK ↦ by
    have hle := hdist_KW w hwW w hzK
    simp only [sub_self, norm_zero] at hle
    linarith
  have hI_cd : ContDiffOn ℝ 1
      (fun q : (Fin M → ℝ) × ℂ ↦ ∫ z in K, (z - q.2)⁻¹ * (hLp q.1 : ℂ → ℂ) z)
      (ball (0 : Fin M → ℝ) ε₀ ×ˢ W) :=
    contDiffOn_cauchyIntegral_of_hasFDerivAt isOpen_ball hK_meas
      ((measure_mono hK_sub).trans_lt measure_closedBall_lt_top) hW_open hWK
      hhLp_fderiv hL_cont
  exact (contDiff_snd.contDiffOn.add (hI_cd.const_smul cπ)).congr fun q hq ↦
    hρ_int q.1 hq.1 q.2 hq.2

end BeltramiDependence

end PaperLib.Dynamics
