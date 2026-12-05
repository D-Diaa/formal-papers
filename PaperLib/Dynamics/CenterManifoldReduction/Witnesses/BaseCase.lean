module

public import PaperLib.Dynamics.CenterManifoldReduction.Evolutionary

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Concrete Positive Base-Case Witnesses for Parabolic Slow-Manifold Reduction

Base-case (under standard Lean axioms) witnesses for sectorial evolutionary slow-manifold reduction:

* Unconditional $C^m$ slow-manifold reduction charts on a nonlinear boundary-coupled sectorial
  system ($j(u, (y, z)) = (u, y)$, $\Phi(u, p) = (u, (p u^2, 2 p u^2))$).
* Unconditional $C^m$ slow-manifold reduction charts on a nonzero-slow-drift bounded sectorial
  system ($\dot u = p$, $\dot y = -y$, $g(u, p) = p \ne 0$).

## Main declarations

* Boundary-coupled witness: `Dynamics.coupledSlowDomainEmbed`, `Dynamics.coupledSlowEvolutionOp`,
  `Dynamics.coupledSlowBoundaryOp`, `Dynamics.coupledSlowAmpGauge`,
  `Dynamics.coupledSlowSpectralProj`, `Dynamics.coupledSlowEquilEmbed`,
  `Dynamics.coupledSlowLinearOp`, `Dynamics.coupledSlowChartMap`,
  `Dynamics.coupledSlowReducedField`, `Dynamics.isSectorialSlowSystem_coupledSlow`,
  `Dynamics.isSmoothNearEquilSet_coupledSlow`, `Dynamics.isSemilinearNearEquilSet_coupledSlow`,
  `Dynamics.isInvariantEvolutionaryChartOn_coupledSlow`,
  `Dynamics.hasSlowManifoldEmergence_coupledSlow`,
  `Dynamics.hasSlowManifoldResidualApprox_coupledSlow`,
  `Dynamics.isSlowManifoldReductionChart_coupledSlow`.
* Nonzero-slow-drift witness: `Dynamics.driftSlowEvolutionOp`, `Dynamics.driftSlowLinearOp`,
  `Dynamics.driftSlowChartMap`, `Dynamics.driftSlowReducedField`,
  `Dynamics.driftSlowReducedField_ne_zero`, `Dynamics.hasFastSpectralGap_driftSlow`,
  `Dynamics.isSectorialSlowSystem_driftSlow`, `Dynamics.isSmoothNearEquilSet_driftSlow`,
  `Dynamics.isSemilinearNearEquilSet_driftSlow`,
  `Dynamics.isInvariantEvolutionaryChartOn_driftSlow`,
  `Dynamics.hasSlowManifoldEmergence_driftSlow`,
  `Dynamics.hasSlowManifoldResidualApprox_driftSlow`,
  `Dynamics.isSlowManifoldReductionChart_driftSlow`.
-/

@[expose] public section

namespace Dynamics

open Set Filter
open ContinuousLinearMap (fst snd inl inr)
open scoped Topology

/-! ### Private analytic helpers -/

section PrivateHelpers

private lemma norm_zero_snd (y : ℝ) : ‖((0 : ℝ), y)‖ = |y| := by
  rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]

private lemma sectorial_scalar_bound {lam ω a₁ a₂ : ℝ} (hlam : 0 ≤ lam) :
    (|ω| + lam + 1) * max |a₁| |a₂| ≤
      2 * max |(lam + 1) * a₁ - ω * a₂| |ω * a₁ + (lam + 1) * a₂| := by
  let r₁ := (lam + 1) * a₁ - ω * a₂; let r₂ := ω * a₁ + (lam + 1) * a₂
  have h1 : (|ω| + lam + 1) ^ 2 ≤ 2 * ((lam + 1) ^ 2 + ω ^ 2) := by
    nlinarith [sq_nonneg (|ω| - (lam + 1)), sq_abs ω]
  have h2 : (max |a₁| |a₂|) ^ 2 ≤ a₁ ^ 2 + a₂ ^ 2 := by
    rcases le_total |a₁| |a₂| with h | h <;>
      simp only [max_eq_right, max_eq_left, h, sq_abs] <;> nlinarith [sq_nonneg a₁, sq_nonneg a₂]
  have h3 : r₁ ^ 2 + r₂ ^ 2 = ((lam + 1) ^ 2 + ω ^ 2) * (a₁ ^ 2 + a₂ ^ 2) := by dsimp [r₁, r₂]; ring
  have h4 : r₁ ^ 2 + r₂ ^ 2 ≤ 2 * (max |r₁| |r₂|) ^ 2 := by
    rcases le_total |r₁| |r₂| with h | h <;>
      [rw [max_eq_right h, sq_abs]; rw [max_eq_left h, sq_abs]] <;>
      nlinarith [sq_abs r₁, sq_abs r₂, abs_nonneg r₁, abs_nonneg r₂]
  have hmul := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hlnn : 0 ≤ (|ω| + lam + 1) * max |a₁| |a₂| :=
    mul_nonneg (by linarith [abs_nonneg ω]) ((abs_nonneg a₁).trans (le_max_left _ _))
  have hrnn : 0 ≤ 2 * max |r₁| |r₂| :=
    mul_nonneg zero_le_two ((abs_nonneg r₁).trans (le_max_left _ _))
  nlinarith [sq_nonneg (2 * max |r₁| |r₂| - (|ω| + lam + 1) * max |a₁| |a₂|)]

private lemma eq_const_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {t₀ T : ℝ}
    (hf : ContinuousOn f (Icc t₀ T)) (hd : ∀ t ∈ Ico t₀ T, HasDerivWithinAt f 0 (Ici t) t) :
    ∀ t ∈ Icc t₀ T, f t = f t₀ := fun t ht ↦ by
  have hg : ContinuousOn (fun s ↦ f s - f t₀) (Icc t₀ T) := hf.sub continuousOn_const
  have hle := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := 0) (ε := 0) hg
    (fun s hs ↦ by simpa using (hd s hs).sub_const (f t₀)) (by simp) (fun _ _ ↦ by simp) t ht
  rw [gronwallBound_ε0, zero_mul, norm_le_zero_iff] at hle; exact sub_eq_zero.mp hle

private lemma eq_exp_neg_of_hasDerivWithinAt {f : ℝ → ℝ} {t₀ T : ℝ}
    (hf : ContinuousOn f (Icc t₀ T)) (hd : ∀ t ∈ Ico t₀ T, HasDerivWithinAt f (-f t) (Ici t) t) :
    ∀ t ∈ Icc t₀ T, f t = f t₀ * Real.exp (-1 * (t - t₀)) := fun t ht ↦ by
  let g : ℝ → ℝ := fun s ↦ f s - f t₀ * Real.exp (-(s - t₀))
  have hg : ContinuousOn g (Icc t₀ T) := hf.sub (continuous_const.mul
    (Real.continuous_exp.comp ((continuous_id.sub continuous_const).neg))).continuousOn
  have hle := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := 1) (ε := 0)
    (f' := fun s ↦ -g s) hg (fun s hs ↦ by
      have he : HasDerivAt (fun τ : ℝ ↦ f t₀ * Real.exp (-(τ - t₀)))
          (f t₀ * (Real.exp (-(s - t₀)) * (-1))) s :=
        (((hasDerivAt_id' s).sub_const t₀).neg.exp).const_mul (f t₀)
      convert (hd s hs).sub he.hasDerivWithinAt using 1; dsimp [g]; ring)
    (by simp [g]) (fun _ _ ↦ by simp) t ht
  rw [gronwallBound_ε0, zero_mul, norm_le_zero_iff] at hle
  rw [show (-1 : ℝ) * (t - t₀) = -(t - t₀) by ring]; linarith

private lemma fderiv_fst_chart_of_gauge {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {Φ : ℝ × ℝ → ℝ × W'} {Ω : Set (ℝ × ℝ)} {u p du : ℝ} (hΩ : IsOpen Ω)
    (hcd : ContDiffOn ℝ (1 : ℕ) Φ Ω) (hgauge : ∀ u' p', (u', p') ∈ Ω → (Φ (u', p')).1 = u')
    (hmem : (u, p) ∈ Ω) : (fderiv ℝ (fun u' ↦ Φ (u', p)) u du).1 = du := by
  have hd : DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hmem)).comp u
      (differentiableAt_id.prodMk (differentiableAt_const p))
  have hev := (continuous_id.prodMk continuous_const).continuousAt.eventually (hΩ.mem_nhds hmem)
  exact DFunLike.congr_fun (((fst ℝ ℝ W').hasFDerivAt.comp u hd.hasFDerivAt).unique
    ((hasFDerivAt_id u).congr_of_eventuallyEq (hev.mono fun u' hu' ↦ hgauge u' p hu'))) du

private lemma uniform_norm_fderiv_chart_on_compact {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Φ : ℝ × ℝ → V} {Ω : Set (ℝ × ℝ)} {K : Set ℝ} {ρ : ℝ}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hρ : 0 < ρ)
    (hsub : ∀ u ∈ K, ∀ p : ℝ, |p| < ρ → (u, p) ∈ Ω) (hcd : ContDiffOn ℝ (1 : ℕ) Φ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ K, ∀ p : ℝ, |p| ≤ ρ / 2 →
      ‖fderiv ℝ (fun u' : ℝ ↦ Φ (u', p)) u‖ ≤ M := by
  let S : Set (ℝ × ℝ) := K ×ˢ Icc (-ρ / 2) (ρ / 2)
  have hS_sub : S ⊆ Ω := fun ⟨u, p⟩ ⟨hu, hp⟩ ↦
    hsub u hu p (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  have hcont : ContinuousOn (fun up ↦ ‖(fderiv ℝ Φ up).comp (inl ℝ ℝ ℝ)‖) S :=
    (continuous_norm.comp ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) V).flip
      (inl ℝ ℝ ℝ)).continuous).comp_continuousOn
      ((hcd.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hS_sub)
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨0, le_rfl, fun u hu p hp ↦ ?_⟩
    have hm : (u, p) ∈ S := ⟨hu, by linarith [abs_le.mp hp], by linarith [abs_le.mp hp]⟩
    exact False.elim (hS_emp.subset hm)
  · obtain ⟨up₀, _, hmax⟩ := (hK.prod isCompact_Icc).exists_isMaxOn hS_ne hcont
    refine ⟨‖(fderiv ℝ Φ up₀).comp (inl ℝ ℝ ℝ)‖, norm_nonneg _, fun u hu p hp ↦ ?_⟩
    have hm : (u, p) ∈ S := ⟨hu, by linarith [abs_le.mp hp], by linarith [abs_le.mp hp]⟩
    have hsl : fderiv ℝ (fun u' : ℝ ↦ Φ (u', p)) u = (fderiv ℝ Φ (u, p)).comp (inl ℝ ℝ ℝ) :=
      (((hcd.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hS_sub hm))).hasFDerivAt
        |>.comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const p u))).fderiv
    rw [hsl]; exact hmax hm

private lemma hasSlowManifoldResidualApprox_of_uniformTransfer {V W B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {j : V →L[ℝ] W} {F : V × ℝ → W} {Bop : V × ℝ → B}
    {πV : V →L[ℝ] ℝ} {πW : W →L[ℝ] ℝ} {ιV : ℝ →L[ℝ] V} {L : ℝ → V →L[ℝ] W} {ν : ℝ → ℝ}
    {Φ : ℝ × ℝ → V} {g : ℝ × ℝ → ℝ} (hE : IsDissipativeSlowSystem Set.univ j F Bop πV πW ιV L ν)
    (hC : IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Set.univ (fun _ ↦ 1)) Φ g)
    (hUnif : ∀ (k : ℕ), 1 ≤ k → ∀ (Φapp : ℝ × ℝ → V) (gapp : ℝ × ℝ → ℝ) (rapp : ℝ → ℝ),
      (∀ u ∈ (Set.univ : Set ℝ), 0 < rapp u) → ContinuousOn rapp Set.univ →
      IsAsymptoticSlowChartApprox Set.univ j F Bop πV ιV Φapp gapp
        (parameterSliceSet Set.univ rapp) k →
      HasUniformResidualErrorTransfer Set.univ j F Bop Φ g Φapp gapp (fun _ ↦ 1) rapp k) :
    HasSlowManifoldResidualApprox Set.univ j F Bop πV πW ιV L ν Φ g (fun _ ↦ 1) := by
  refine hasSlowManifoldResidualApprox_iff.mpr
    ⟨hE, fun _ _ ↦ zero_lt_one, hC, fun k hk Φapp gapp rapp hrapp hrapp_cont hCapp ↦ ?_⟩
  have htr := hUnif k hk Φapp gapp rapp hrapp hrapp_cont hCapp
  have hslice : ∀ u₀ ∈ (Set.univ : Set ℝ), ∃ ρ' Cerr : ℝ, 0 < ρ' ∧ ∀ p : ℝ, ‖p‖ < ρ' →
      ‖Φapp (u₀, p) - Φ (u₀, p)‖ ≤ Cerr * ‖p‖ ^ k ∧
      ‖gapp (u₀, p) - g (u₀, p)‖ ≤ Cerr * ‖p‖ ^ k := fun u₀ hu₀ ↦ by
    obtain ⟨CR, hCR⟩ := ((isAsymptoticSlowChartApprox_iff.mp hCapp).2.2.2.2.1 u₀ hu₀).bound
    obtain ⟨CB, hCB⟩ := ((isAsymptoticSlowChartApprox_iff.mp hCapp).2.2.2.2.2.1 u₀ hu₀).bound
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.mp (hCR.and hCB)
    have hr₀ := hrapp u₀ hu₀
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.mp <|
      ((hrapp_cont u₀ hu₀).continuousAt univ_mem).eventually (lt_mem_nhds (half_lt_self hr₀))
    let ρ₀ : ℝ := min 1 (min (ε₁ / 2) (min (ε₂ / 2) (rapp u₀ / 2)))
    have hρ₀ : 0 < ρ₀ :=
      lt_min zero_lt_one (lt_min (half_pos hε₁) (lt_min (half_pos hε₂) (half_pos hr₀)))
    have hρ₁ : ρ₀ < ε₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)
    have hρ₂ : ρ₀ < ε₂ := (((min_le_right _ _).trans (min_le_right _ _)).trans
      (min_le_left _ _)).trans_lt (half_lt_self hε₂)
    have hρr : ρ₀ ≤ rapp u₀ / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    obtain ⟨ρ', Cerr, hρ', _, _, herr⟩ := htr {u₀} (Ioo (u₀ - ρ₀) (u₀ + ρ₀)) ρ₀ (max (max CR CB) 0)
      isCompact_singleton isOpen_Ioo
      (fun u hu ↦ by rw [mem_singleton_iff.mp hu]; exact ⟨by linarith, by linarith⟩)
      (subset_univ _) hρ₀ (le_max_right _ _)
      (fun u hu ↦ ⟨min_le_left _ _, hρr.trans (hb₂ (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).le⟩)
      (fun u hu p hp ↦ by
        have hd : dist (u, p) (u₀, 0) < ε₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          exact max_lt ((abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans hρ₁)
            ((Real.norm_eq_abs p ▸ hp).trans hρ₁)
        obtain ⟨hR, hB⟩ := hb₁ hd
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) k)] at hR hB
        exact ⟨hR.trans (mul_le_mul_of_nonneg_right ((le_max_left CR CB).trans (le_max_left _ 0))
            (by positivity)),
          hB.trans (mul_le_mul_of_nonneg_right ((le_max_right CR CB).trans (le_max_left _ 0))
            (by positivity))⟩)
    exact ⟨ρ', Cerr, hρ', fun p hp ↦ herr u₀ (mem_singleton u₀) p hp⟩
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ ↦ ?_, htr⟩ <;>
  · obtain ⟨_, Cerr, hρ', he⟩ := hslice u₀ hu₀
    refine Asymptotics.IsBigO.of_bound Cerr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ'] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) k)]
    first | exact (he p hp).1 | exact (he p hp).2

private lemma exp_neg_div_le_pow {δ p : ℝ} (hδ : 0 < δ) (hp : p ≠ 0) (k : ℕ) :
    Real.exp (-(δ / |p|)) ≤ (k.factorial : ℝ) * (1 / δ) ^ k * |p| ^ k := by
  have hx : 0 < δ / |p| := div_pos hδ (abs_pos.mpr hp)
  have hf : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hmul : (δ / |p|) ^ k / (k.factorial : ℝ) * Real.exp (-(δ / |p|)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (δ / |p|) hx.le k)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hprod : ((k.factorial : ℝ) * (1 / δ) ^ k * |p| ^ k) *
      ((δ / |p|) ^ k / (k.factorial : ℝ)) = 1 := by
    have h1 : |p| ≠ 0 := (abs_pos.mpr hp).ne'; have h2 := hδ.ne'
    rw [one_div_pow, div_pow]; field_simp
  calc Real.exp (-(δ / |p|)) = ((k.factorial : ℝ) * (1 / δ) ^ k * |p| ^ k) *
        (((δ / |p|) ^ k / (k.factorial : ℝ)) * Real.exp (-(δ / |p|))) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ (k.factorial : ℝ) * (1 / δ) ^ k * |p| ^ k :=
        (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq (mul_one _)

private lemma exists_compact_collar {K U_K : Set ℝ} (hK : IsCompact K) (hU : IsOpen U_K)
    (hsub : K ⊆ U_K) : ∃ (S_K : Set ℝ) (δ : ℝ), IsCompact S_K ∧ S_K ⊆ U_K ∧ 0 < δ ∧
      ∀ u₀ ∈ K, ∀ u : ℝ, |u - u₀| ≤ δ → u ∈ S_K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨∅, 1, isCompact_empty, empty_subset _, zero_lt_one, fun _ h ↦ False.elim h⟩
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Icc (x.1 - 2 * r) (x.1 + 2 * r) ⊆ U_K := fun x ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x.1 (hsub x.2)
    exact ⟨ε / 4, by linarith, fun u hu ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ Ioo (x.1 - rad x) (x.1 + rad x))
    (fun _ ↦ isOpen_Ioo) fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, by linarith [hrad_pos ⟨u, hu⟩],
      by linarith [hrad_pos ⟨u, hu⟩]⟩
  have ht_ne : t.Nonempty :=
    let ⟨u₀, hu₀⟩ := hK_ne; let ⟨x, hx⟩ := mem_iUnion₂.mp (ht_cov hu₀); ⟨x, hx.1⟩
  refine ⟨⋃ x ∈ t, Icc (x.1 - 2 * rad x) (x.1 + 2 * rad x), t.inf' ht_ne rad,
    t.isCompact_biUnion fun _ _ ↦ isCompact_Icc, iUnion₂_subset fun x _ ↦ hrad_sub x,
    (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hrad_pos x, fun u₀ hu₀ u hu ↦ ?_⟩
  obtain ⟨x, hxt, hx_mem⟩ := mem_iUnion₂.mp (ht_cov hu₀)
  have hδ_le := Finset.inf'_le rad hxt; have habs := abs_le.mp hu
  exact mem_iUnion₂.mpr ⟨x, hxt, by linarith [hx_mem.1], by linarith [hx_mem.2]⟩

end PrivateHelpers

/-! ### Part 1: Nonlinear boundary-coupled sectorial base-case witness -/

section CoupledSlowWitness

/-- Domain embedding $j(u, (y, z)) = (u, y)$ from $\mathbb{R} \times \mathbb{R}^2$ to
$\mathbb{R}^2$. -/
def coupledSlowDomainEmbed : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (fst ℝ ℝ (ℝ × ℝ)).prod ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))

/-- Definitional expansion of `Dynamics.coupledSlowDomainEmbed`. -/
lemma coupledSlowDomainEmbed_def :
    coupledSlowDomainEmbed = (fst ℝ ℝ (ℝ × ℝ)).prod ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowDomainEmbed`. -/
@[simp, grind =]
lemma coupledSlowDomainEmbed_apply (v : ℝ × (ℝ × ℝ)) :
    coupledSlowDomainEmbed v = (v.1, v.2.1) := rfl

/-- Boundary-coupled evolution operator $\mathcal{F}((u, (y, z)), p) = (0, -z + 2 p u^2)$. -/
def coupledSlowEvolutionOp (vp : (ℝ × (ℝ × ℝ)) × ℝ) : ℝ × ℝ :=
  (0, -vp.1.2.2 + 2 * vp.2 * vp.1.1 ^ 2)

/-- Definitional expansion of `Dynamics.coupledSlowEvolutionOp`. -/
lemma coupledSlowEvolutionOp_def :
    coupledSlowEvolutionOp = fun vp ↦ (0, -vp.1.2.2 + 2 * vp.2 * vp.1.1 ^ 2) := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowEvolutionOp` on pairs `(v, p)`. -/
@[simp, grind =]
lemma coupledSlowEvolutionOp_apply (v : ℝ × (ℝ × ℝ)) (p : ℝ) :
    coupledSlowEvolutionOp (v, p) = (0, -v.2.2 + 2 * p * v.1 ^ 2) := rfl

/-- Nonlinear boundary operator $\mathcal{B}((u, (y, z)), p) = z - y - p u^2$. -/
def coupledSlowBoundaryOp (vp : (ℝ × (ℝ × ℝ)) × ℝ) : ℝ :=
  vp.1.2.2 - vp.1.2.1 - vp.2 * vp.1.1 ^ 2

/-- Definitional expansion of `Dynamics.coupledSlowBoundaryOp`. -/
lemma coupledSlowBoundaryOp_def :
    coupledSlowBoundaryOp = fun vp ↦ vp.1.2.2 - vp.1.2.1 - vp.2 * vp.1.1 ^ 2 := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowBoundaryOp` on pairs `(v, p)`. -/
@[simp, grind =]
lemma coupledSlowBoundaryOp_apply (v : ℝ × (ℝ × ℝ)) (p : ℝ) :
    coupledSlowBoundaryOp (v, p) = v.2.2 - v.2.1 - p * v.1 ^ 2 := rfl

/-- Amplitude gauge $\Pi_V(u, (y, z)) = u$ on $\mathbb{R} \times \mathbb{R}^2$. -/
def coupledSlowAmpGauge : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ)

/-- Definitional expansion of `Dynamics.coupledSlowAmpGauge`. -/
lemma coupledSlowAmpGauge_def : coupledSlowAmpGauge = fst ℝ ℝ (ℝ × ℝ) := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowAmpGauge`. -/
@[simp, grind =]
lemma coupledSlowAmpGauge_apply (v : ℝ × (ℝ × ℝ)) : coupledSlowAmpGauge v = v.1 := rfl

/-- Ambient spectral projection $\Pi_W(u, y) = u$ on $\mathbb{R} \times \mathbb{R}$. -/
def coupledSlowSpectralProj : ℝ × ℝ →L[ℝ] ℝ := fst ℝ ℝ ℝ

/-- Definitional expansion of `Dynamics.coupledSlowSpectralProj`. -/
lemma coupledSlowSpectralProj_def : coupledSlowSpectralProj = fst ℝ ℝ ℝ := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowSpectralProj`. -/
@[simp, grind =]
lemma coupledSlowSpectralProj_apply (w : ℝ × ℝ) : coupledSlowSpectralProj w = w.1 := rfl

/-- Equilibrium embedding $\iota_V(u) = (u, (0, 0))$ into $\mathbb{R} \times \mathbb{R}^2$. -/
def coupledSlowEquilEmbed : ℝ →L[ℝ] ℝ × (ℝ × ℝ) := inl ℝ ℝ (ℝ × ℝ)

/-- Definitional expansion of `Dynamics.coupledSlowEquilEmbed`. -/
lemma coupledSlowEquilEmbed_def : coupledSlowEquilEmbed = inl ℝ ℝ (ℝ × ℝ) := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowEquilEmbed`. -/
@[simp, grind =]
lemma coupledSlowEquilEmbed_apply (u : ℝ) : coupledSlowEquilEmbed u = (u, (0, 0)) := rfl

/-- Critical linearization $L_u(w_1, (w_2, w_3)) = (0, -w_3)$. -/
def coupledSlowLinearOp (_ : ℝ) : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (inr ℝ ℝ ℝ).comp ((-snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))

/-- Definitional expansion of `Dynamics.coupledSlowLinearOp`. -/
lemma coupledSlowLinearOp_def :
    coupledSlowLinearOp = fun _ ↦ (inr ℝ ℝ ℝ).comp ((-snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowLinearOp`. -/
@[simp, grind =]
lemma coupledSlowLinearOp_apply (u : ℝ) (v : ℝ × (ℝ × ℝ)) :
    coupledSlowLinearOp u v = (0, -v.2.2) := rfl

/-- Exact curved slow-manifold chart $\Phi(u, p) = (u, (p u^2, 2 p u^2))$. -/
def coupledSlowChartMap (up : ℝ × ℝ) : ℝ × (ℝ × ℝ) :=
  (up.1, (up.2 * up.1 ^ 2, 2 * up.2 * up.1 ^ 2))

/-- Definitional expansion of `Dynamics.coupledSlowChartMap`. -/
lemma coupledSlowChartMap_def :
    coupledSlowChartMap = fun up ↦ (up.1, (up.2 * up.1 ^ 2, 2 * up.2 * up.1 ^ 2)) := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowChartMap` on pairs `(u, p)`. -/
@[simp, grind =]
lemma coupledSlowChartMap_apply (u p : ℝ) :
    coupledSlowChartMap (u, p) = (u, (p * u ^ 2, 2 * p * u ^ 2)) := rfl

/-- Exact reduced vector field $g(u, p) = 0$ on the curved slow manifold. -/
def coupledSlowReducedField (_ : ℝ × ℝ) : ℝ := 0

/-- Definitional expansion of `Dynamics.coupledSlowReducedField`. -/
lemma coupledSlowReducedField_def : coupledSlowReducedField = fun _ ↦ 0 := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowReducedField` on pairs `(u, p)`. -/
@[simp, grind =]
lemma coupledSlowReducedField_apply (u p : ℝ) : coupledSlowReducedField (u, p) = 0 := rfl

private def coupledSlowBoundaryLinear : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
  ((snd ℝ ℝ ℝ) - (fst ℝ ℝ ℝ)).comp (snd ℝ ℝ (ℝ × ℝ))

private lemma hasFDerivAt_coupledSlowBoundaryOp_zero (u : ℝ) :
    HasFDerivAt (fun v : ℝ × (ℝ × ℝ) ↦ coupledSlowBoundaryOp (v, 0))
      coupledSlowBoundaryLinear (coupledSlowEquilEmbed u) := by
  rw [show (fun v : ℝ × (ℝ × ℝ) ↦ coupledSlowBoundaryOp (v, 0)) = coupledSlowBoundaryLinear by
    ext ⟨vx, vy, vz⟩; simp [coupledSlowBoundaryLinear]]
  exact coupledSlowBoundaryLinear.hasFDerivAt

/-- **Sectorial Base-Case Witness (Boundary-Coupled)**: the nonlinear boundary-coupled system on
$\mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}^2$ is a sectorial evolutionary slow system with
exact bordered resolvent inverse and sectorial constant $C_s = 2$. -/
theorem isSectorialSlowSystem_coupledSlow :
    IsSectorialSlowSystem Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowSpectralProj coupledSlowEquilEmbed
      coupledSlowLinearOp (fun _ ↦ 1) := by
  refine isSectorialSlowSystem_iff.mpr
    ⟨?_, ?_, ?_, ⟨coupledSlowSpectralProj, ContinuousLinearMap.ext fun _ ↦ rfl⟩, ?_⟩
  · refine isDissipativeSlowSystem_iff.mpr ⟨isOpen_univ, fun u _ ⟨w₁, w₂, w₃⟩ hj hbc ↦ ?_,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun u _ ↦ ?_,
      fun u _ ↦ (hasFDerivAt_coupledSlowBoundaryOp_zero u).differentiableAt, fun u _ ↦ ?_⟩
    · rw [(hasFDerivAt_coupledSlowBoundaryOp_zero u).fderiv] at hbc
      have h1 : w₁ = 0 := congr_arg Prod.fst hj; have h2 : w₂ = 0 := congr_arg Prod.snd hj
      have h3 : w₃ - w₂ = 0 := hbc; exact Prod.ext h1 (Prod.ext h2 (by change w₃ = 0; linarith))
    · rw [show (fun v : ℝ × (ℝ × ℝ) ↦ coupledSlowEvolutionOp (v, 0)) = coupledSlowLinearOp u by
        ext ⟨vx, vy, vz⟩ <;> simp]; exact (coupledSlowLinearOp u).hasFDerivAt
    · refine ⟨fun _ ↦ by simp, fun _ _ ↦ rfl, zero_lt_one, normSeminorm ℝ (ℝ × ℝ), 1, 1,
        zero_lt_one, zero_lt_one, fun z ↦ by simp, fun z _ ↦ by simp, ?_⟩
      rintro ⟨w₁, w₂, w₃⟩ lam hlam hw_spec hw_bc
      have hw₁ : w₁ = 0 := hw_spec; rw [(hasFDerivAt_coupledSlowBoundaryOp_zero u).fderiv] at hw_bc
      have hw₃ : w₃ = w₂ := sub_eq_zero.mp hw_bc; subst hw₁; rw [hw₃]
      rw [coe_normSeminorm, show lam • coupledSlowDomainEmbed (0, (w₂, w₂)) -
          coupledSlowLinearOp u (0, (w₂, w₂)) = (0, (lam + 1) * w₂) by ext <;> simp; ring,
        coupledSlowDomainEmbed_apply, norm_zero_snd, norm_zero_snd, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ lam + 1)]
  · intro u _ lam hlam ⟨z₁, z₂⟩ hz b
    have hz₁ : z₁ = 0 := hz; subst hz₁; have hpos : lam + 1 ≠ 0 := by linarith
    refine ⟨(0, ((z₂ - b) / (lam + 1), (z₂ + lam * b) / (lam + 1))), rfl,
      by ext <;> simp; field_simp; ring, ?_⟩
    rw [(hasFDerivAt_coupledSlowBoundaryOp_zero u).fderiv]
    simp only [coupledSlowBoundaryLinear, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']; field_simp; ring
  · refine fun u _ ↦ ⟨2, zero_lt_two, ?_⟩
    rintro lam ω ⟨w₁₁, w₁₂, w₁₃⟩ ⟨w₂₁, w₂₂, w₂₃⟩ hlam h1s h2s h1b h2b
    have hw₁₁ : w₁₁ = 0 := h1s; have hw₂₁ : w₂₁ = 0 := h2s
    rw [(hasFDerivAt_coupledSlowBoundaryOp_zero u).fderiv] at h1b h2b
    have hw₁₃ : w₁₃ = w₁₂ := sub_eq_zero.mp h1b; have hw₂₃ : w₂₃ = w₂₂ := sub_eq_zero.mp h2b
    subst hw₁₁; subst hw₂₁; rw [hw₁₃, hw₂₃]
    rw [show lam • coupledSlowDomainEmbed (0, (w₁₂, w₁₂)) -
        ω • coupledSlowDomainEmbed (0, (w₂₂, w₂₂)) - coupledSlowLinearOp u (0, (w₁₂, w₁₂)) =
        (0, (lam + 1) * w₁₂ - ω * w₂₂) by ext <;> simp; ring,
      show ω • coupledSlowDomainEmbed (0, (w₁₂, w₁₂)) +
        lam • coupledSlowDomainEmbed (0, (w₂₂, w₂₂)) - coupledSlowLinearOp u (0, (w₂₂, w₂₂)) =
        (0, ω * w₁₂ + (lam + 1) * w₂₂) by ext <;> simp; ring,
      coupledSlowDomainEmbed_apply, coupledSlowDomainEmbed_apply, norm_zero_snd, norm_zero_snd,
      norm_zero_snd, norm_zero_snd]
    exact sectorial_scalar_bound hlam
  · refine fun u _ ↦ ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    rintro lam ⟨w₁, w₂, w₃⟩ hlam hw_spec hres
    have hw₁ : w₁ = 0 := hw_spec
    have h2 : lam * w₂ + w₃ = 0 := by
      have := congr_arg Prod.snd hres
      simpa [coupledSlowDomainEmbed_apply, coupledSlowLinearOp_apply] using this
    rw [(hasFDerivAt_coupledSlowBoundaryOp_zero u).fderiv, hw₁, coupledSlowDomainEmbed_apply,
      norm_zero_snd, Real.rpow_one, one_mul, Real.norm_eq_abs]
    simp only [coupledSlowBoundaryLinear, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
    rw [show w₃ - w₂ = -((lam + 1) * w₂) by linarith, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ lam + 1)]

/-- The boundary-coupled witness system is $C^m$-smooth near $\mathbb{E}_0(\mathbb{R})$ for every
$m \in \mathbb{N}$. -/
theorem isSmoothNearEquilSet_coupledSlow (m : ℕ) :
    IsSmoothNearEquilSet Set.univ coupledSlowEquilEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp m :=
  (isSmoothNearEquilSet_iff ..).mpr ⟨Set.univ, isOpen_univ, subset_univ _,
    (contDiff_const.prodMk (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).neg).add
      ((contDiff_const.mul contDiff_snd).mul ((contDiff_fst.comp contDiff_fst).pow 2)))).contDiffOn,
    (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).sub
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).sub
      (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).pow 2))).contDiffOn⟩

/-- The boundary-coupled witness system is $C^m$ semilinear near $\mathbb{E}_0(\mathbb{R})$ for
every $m \in \mathbb{N}$. -/
theorem isSemilinearNearEquilSet_coupledSlow (m : ℕ) :
    IsSemilinearNearEquilSet Set.univ coupledSlowDomainEmbed coupledSlowAmpGauge
      coupledSlowEquilEmbed coupledSlowEvolutionOp coupledSlowBoundaryOp m :=
  (isSemilinearNearEquilSet_iff ..).mpr ⟨Set.univ, coupledSlowLinearOp, coupledSlowBoundaryLinear,
    fun wp : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), 2 * wp.2 * wp.1.1 ^ 2),
    fun wp : (ℝ × ℝ) × ℝ ↦ -(wp.2 * wp.1.1 ^ 2), isOpen_univ, fun _ _ ↦ trivial, contDiffOn_const,
    (contDiff_const.prodMk ((contDiff_const.mul contDiff_snd).mul
      ((contDiff_fst.comp contDiff_fst).pow 2))).contDiffOn,
    (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).pow 2)).neg.contDiffOn,
    Set.univ, isOpen_univ, subset_univ _, fun ⟨⟨u, y, z⟩, p⟩ _ ↦
      ⟨trivial, trivial, by ext <;> simp, by simp [coupledSlowBoundaryLinear]; ring⟩⟩

/-- The curved chart $(\Phi, g)$ is globally invariant for the boundary-coupled system on every
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
theorem isInvariantEvolutionaryChartOn_coupledSlow (Ω : Set (ℝ × ℝ)) :
    IsInvariantEvolutionaryChartOn coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowEquilEmbed Ω
      coupledSlowChartMap coupledSlowReducedField :=
  isInvariantEvolutionaryChartOn_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ by simp,
    fun u p _ ↦ differentiableAt_id.prodMk (((differentiableAt_const p).mul
      (differentiableAt_id.pow 2)).prodMk ((differentiableAt_const (2 * p)).mul
      (differentiableAt_id.pow 2))), fun _ _ _ ↦ by ext <;> simp, fun _ _ _ ↦ by simp; ring⟩

/-- Exponential slow-manifold emergence on the boundary-coupled witness system with uniform
constants $\rho = \delta = \mu = C_{\mathrm{em}} = 1$. -/
theorem hasSlowManifoldEmergence_coupledSlow :
    HasSlowManifoldEmergence Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowSpectralProj coupledSlowEquilEmbed
      coupledSlowLinearOp (fun _ ↦ 1) coupledSlowChartMap coupledSlowReducedField (fun _ ↦ 1) := by
  refine hasSlowManifoldEmergence_iff.mpr ⟨isSectorialSlowSystem_coupledSlow.isDissipative,
    fun _ _ ↦ zero_lt_one, isInvariantEvolutionaryChartOn_coupledSlow _,
    fun _ _ _ ↦ ⟨1, 1, 1, 1, zero_lt_one, fun _ _ ↦ le_rfl, zero_lt_one, zero_lt_one,
      zero_lt_one, ?_⟩⟩
  intro v p t₀ T ht₀T hp hadm _ _
  obtain ⟨hv_cont, hv_bc, hv_deriv⟩ := isAdmissibleEvolutionaryTrajectory_iff.mp hadm
  let u₀ : ℝ := (v t₀).1
  have hu_const : ∀ t ∈ Icc t₀ T, (v t).1 = u₀ :=
    eq_const_of_hasDerivWithinAt_zero (continuous_fst.comp_continuousOn hv_cont)
      fun t ht ↦ (fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hv_deriv t ht)
  let dy : ℝ → ℝ := fun s ↦ (v s).2.1 - p * u₀ ^ 2
  have hdy_cont : ContinuousOn dy (Icc t₀ T) :=
    ((continuous_fst.comp continuous_snd).comp_continuousOn hv_cont).sub continuousOn_const
  have hdy_exp := eq_exp_neg_of_hasDerivWithinAt hdy_cont fun t ht ↦ by
    have hbc_t := hv_bc t ⟨ht.1, ht.2.le⟩
    simp only [coupledSlowBoundaryOp_apply, hu_const t ⟨ht.1, ht.2.le⟩] at hbc_t
    have hy_d : HasDerivWithinAt (fun s ↦ (v s).2.1) (-(v t).2.2 + 2 * p * (v t).1 ^ 2) (Ici t) t :=
      (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hv_deriv t ht)
    convert hy_d.sub_const (p * u₀ ^ 2) using 1
    rw [hu_const t ⟨ht.1, ht.2.le⟩]; dsimp [dy]; linarith
  have hdef : ∀ t ∈ Icc t₀ T, ‖v t - coupledSlowChartMap (u₀, p)‖ = |dy t| := fun t ht ↦ by
    have hbc_t := hv_bc t ht; simp only [coupledSlowBoundaryOp_apply, hu_const t ht] at hbc_t
    rw [show v t - coupledSlowChartMap (u₀, p) = (0, (dy t, dy t)) from
        Prod.ext (by simp [hu_const t ht]) (Prod.ext (by simp [dy]) (by simp [dy]; linarith)),
      Prod.norm_mk, Prod.norm_mk, norm_zero, max_self, Real.norm_eq_abs,
      max_eq_right (abs_nonneg _)]
  refine ⟨fun _ ↦ u₀, continuousOn_const, fun _ _ ↦ ⟨trivial, hp⟩,
    fun t _ ↦ hasDerivWithinAt_const t (Ici t) u₀, fun t ht ↦ ?_⟩
  rw [hdef t ht, coupledSlowAmpGauge_apply, hdef t₀ ⟨le_rfl, ht₀T⟩, one_mul, hdy_exp t ht,
    abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma coupledSlow_pointwise_error {Φapp : ℝ × ℝ → ℝ × (ℝ × ℝ)} {gapp : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {u p : ℝ} (hΩ : IsOpen Ω) (hcd : ContDiffOn ℝ (1 : ℕ) Φapp Ω)
    (hgauge : ∀ u' p', (u', p') ∈ Ω → (Φapp (u', p')).1 = u') (hmem : (u, p) ∈ Ω) :
    ‖Φapp (u, p) - coupledSlowChartMap (u, p)‖ ≤
        (1 + ‖fderiv ℝ (fun u' ↦ Φapp (u', p)) u‖) *
          ‖evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
            Φapp gapp (u, p)‖ +
          ‖evolutionaryBoundaryResidual coupledSlowBoundaryOp Φapp (u, p)‖ ∧
      |gapp (u, p) - coupledSlowReducedField (u, p)| ≤
        ‖evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
          Φapp gapp (u, p)‖ := by
  let R := evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
    Φapp gapp (u, p)
  let Bval := evolutionaryBoundaryResidual coupledSlowBoundaryOp Φapp (u, p)
  let L := fderiv ℝ (fun u' ↦ Φapp (u', p)) u
  have hR1 : R.1 = -gapp (u, p) := by
    dsimp only [R]; rw [evolutionaryTangencyResidual_apply, coupledSlowEvolutionOp_apply,
      coupledSlowDomainEmbed_apply, Prod.fst_sub,
      fderiv_fst_chart_of_gauge hΩ hcd hgauge hmem (du := gapp (u, p)), zero_sub]
  have hg_abs : |gapp (u, p)| ≤ ‖R‖ := by
    have h1 := Real.norm_eq_abs R.1 ▸ norm_fst_le R; rwa [hR1, abs_neg] at h1
  have hu_eq := hgauge u p hmem
  have hR2 : R.2 = -(Φapp (u, p)).2.2 + 2 * p * u ^ 2 - (L (gapp (u, p))).2.1 := by
    dsimp only [R]; rw [evolutionaryTangencyResidual_apply, coupledSlowEvolutionOp_apply,
      coupledSlowDomainEmbed_apply, hu_eq]; rfl
  have hB_eq : Bval = (Φapp (u, p)).2.2 - (Φapp (u, p)).2.1 - p * u ^ 2 := by
    dsimp only [Bval]; simp [hu_eq]
  have hR2_le : |R.2| ≤ ‖R‖ := Real.norm_eq_abs R.2 ▸ norm_snd_le R
  have hL21 : |(L (gapp (u, p))).2.1| ≤ ‖L‖ * ‖R‖ :=
    ((Real.norm_eq_abs _ ▸ (norm_fst_le _).trans (norm_snd_le _))).trans <|
      (by simpa [Real.norm_eq_abs] using L.le_opNorm (gapp (u, p)) :
        ‖L (gapp (u, p))‖ ≤ ‖L‖ * |gapp (u, p)|).trans
        (mul_le_mul_of_nonneg_left hg_abs (norm_nonneg L))
  have hz : |(Φapp (u, p)).2.2 - 2 * p * u ^ 2| ≤ (1 + ‖L‖) * ‖R‖ := by
    rw [show (Φapp (u, p)).2.2 - 2 * p * u ^ 2 = -R.2 - (L (gapp (u, p))).2.1 by linarith]
    have ht := abs_sub (-R.2) ((L (gapp (u, p))).2.1); rw [abs_neg] at ht; linarith
  have hy : |(Φapp (u, p)).2.1 - p * u ^ 2| ≤ (1 + ‖L‖) * ‖R‖ + ‖Bval‖ := by
    rw [show (Φapp (u, p)).2.1 - p * u ^ 2 = ((Φapp (u, p)).2.2 - 2 * p * u ^ 2) - Bval by linarith,
      Real.norm_eq_abs]; linarith [abs_sub ((Φapp (u, p)).2.2 - 2 * p * u ^ 2) Bval]
  refine ⟨?_, by rw [coupledSlowReducedField_apply, sub_zero]; exact hg_abs⟩
  rw [show Φapp (u, p) - coupledSlowChartMap (u, p) =
      (0, ((Φapp (u, p)).2.1 - p * u ^ 2, (Φapp (u, p)).2.2 - 2 * p * u ^ 2)) from
      Prod.ext (by simp [hu_eq]) (Prod.ext (by simp) (by simp)), Prod.norm_mk, Prod.norm_mk,
    norm_zero]
  exact max_le (by positivity) (max_le (Real.norm_eq_abs _ ▸ hy)
    (by rw [Real.norm_eq_abs]; linarith [norm_nonneg Bval]))

/-- Residual-order asymptotic approximation on the boundary-coupled witness system. -/
theorem hasSlowManifoldResidualApprox_coupledSlow :
    HasSlowManifoldResidualApprox Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowSpectralProj coupledSlowEquilEmbed
      coupledSlowLinearOp (fun _ ↦ 1) coupledSlowChartMap coupledSlowReducedField (fun _ ↦ 1) := by
  refine hasSlowManifoldResidualApprox_of_uniformTransfer
    isSectorialSlowSystem_coupledSlow.isDissipative
    (isInvariantEvolutionaryChartOn_coupledSlow _) fun k _ Φapp gapp rapp _ hrapp_cont hCapp ↦ ?_
  obtain ⟨hcd, _, hgauge, _, _, _, _, _⟩ := isAsymptoticSlowChartApprox_iff.mp hCapp
  have hΩ := isOpen_parameterSliceSet (P := ℝ) isOpen_univ hrapp_cont
  intro K U_K ρ Cres hK _ hK_sub _ hρ hCres hrad hres
  have hsub : ∀ u ∈ K, ∀ p : ℝ, |p| < ρ → (u, p) ∈ parameterSliceSet Set.univ rapp :=
    fun u hu p hp ↦ ⟨trivial, by rw [Real.norm_eq_abs]; exact hp.trans_le (hrad u (hK_sub hu)).2⟩
  obtain ⟨M, hM, hM_u⟩ := uniform_norm_fderiv_chart_on_compact hK hΩ hρ hsub hcd
  refine ⟨ρ / 2, (2 + M) * Cres, by linarith, by linarith, by positivity, fun u hu p hp ↦ ?_⟩
  have hp_a : |p| < ρ / 2 := by simpa [Real.norm_eq_abs] using hp
  obtain ⟨hΦ, hg⟩ := coupledSlow_pointwise_error hΩ hcd hgauge (hsub u hu p (by linarith))
  obtain ⟨hR, hB⟩ := hres u (hK_sub hu) p (by linarith [hp])
  have hpr := mul_le_mul (by linarith [hM_u u hu p hp_a.le] :
      1 + ‖fderiv ℝ (fun u' ↦ Φapp (u', p)) u‖ ≤ 1 + M) hR (norm_nonneg _) (by positivity)
  have hex : 0 ≤ (1 + M) * (Cres * ‖p‖ ^ k) := by positivity
  exact ⟨by linarith, by rw [Real.norm_eq_abs]; linarith⟩

/-- **Unconditional $C^m$ Slow-Manifold Reduction Chart (Boundary-Coupled Witness)**: for every
$m \in \mathbb{N}$, $(\Phi, g)$ is a complete slow-manifold reduction chart on
$\Omega(\mathbb{R}, 1)$. -/
theorem isSlowManifoldReductionChart_coupledSlow (m : ℕ) :
    IsSlowManifoldReductionChart Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowSpectralProj coupledSlowEquilEmbed
      coupledSlowLinearOp (fun _ ↦ 1) m (fun _ ↦ 1) coupledSlowChartMap coupledSlowReducedField :=
  isSlowManifoldReductionChart_iff.mpr
    ⟨fun _ _ ↦ zero_lt_one, continuousOn_const,
      (contDiff_fst.prodMk ((contDiff_snd.mul (contDiff_fst.pow 2)).prodMk
        ((contDiff_const.mul contDiff_snd).mul (contDiff_fst.pow 2)))).contDiffOn,
      contDiffOn_const, isInvariantEvolutionaryChartOn_coupledSlow _,
      hasSlowManifoldEmergence_coupledSlow, hasSlowManifoldResidualApprox_coupledSlow⟩

end CoupledSlowWitness

/-! ### Part 2: Nonzero-slow-drift bounded sectorial base-case witness -/

section DriftSlowWitness

/-- Nonzero-slow-drift planar evolution operator $\mathcal{F}((u, y), p) = (p, -y)$. -/
def driftSlowEvolutionOp (vp : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (vp.2, -vp.1.2)

/-- Definitional expansion of `Dynamics.driftSlowEvolutionOp`. -/
lemma driftSlowEvolutionOp_def : driftSlowEvolutionOp = fun vp ↦ (vp.2, -vp.1.2) := rfl

/-- Pointwise evaluation of `Dynamics.driftSlowEvolutionOp` on pairs `(v, p)`. -/
@[simp, grind =]
lemma driftSlowEvolutionOp_apply (v : ℝ × ℝ) (p : ℝ) :
    driftSlowEvolutionOp (v, p) = (p, -v.2) := rfl

/-- Critical fast-damping linear operator $L_u(w_1, w_2) = (0, -w_2)$ on $\mathbb{R}^2$. -/
def driftSlowLinearOp (_ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := (inr ℝ ℝ ℝ).comp (-snd ℝ ℝ ℝ)

/-- Definitional expansion of `Dynamics.driftSlowLinearOp`. -/
lemma driftSlowLinearOp_def : driftSlowLinearOp = fun _ ↦ (inr ℝ ℝ ℝ).comp (-snd ℝ ℝ ℝ) := rfl

/-- Pointwise evaluation of `Dynamics.driftSlowLinearOp`. -/
@[simp, grind =]
lemma driftSlowLinearOp_apply (u : ℝ) (v : ℝ × ℝ) : driftSlowLinearOp u v = (0, -v.2) := rfl

/-- Exact slow-manifold chart $\Phi(u, p) = (u, 0)$ for the nonzero-slow-drift system. -/
def driftSlowChartMap (up : ℝ × ℝ) : ℝ × ℝ := (up.1, 0)

/-- Definitional expansion of `Dynamics.driftSlowChartMap`. -/
lemma driftSlowChartMap_def : driftSlowChartMap = fun up ↦ (up.1, 0) := rfl

/-- Pointwise evaluation of `Dynamics.driftSlowChartMap` on pairs `(u, p)`. -/
@[simp, grind =]
lemma driftSlowChartMap_apply (u p : ℝ) : driftSlowChartMap (u, p) = (u, 0) := rfl

/-- Exact nonzero-drift reduced vector field $g(u, p) = p$. -/
def driftSlowReducedField (up : ℝ × ℝ) : ℝ := up.2

/-- Definitional expansion of `Dynamics.driftSlowReducedField`. -/
lemma driftSlowReducedField_def : driftSlowReducedField = fun up ↦ up.2 := rfl

/-- Pointwise evaluation of `Dynamics.driftSlowReducedField` on pairs `(u, p)`. -/
@[simp, grind =]
lemma driftSlowReducedField_apply (u p : ℝ) : driftSlowReducedField (u, p) = p := rfl

/-- Nonzero slow-drift witness: $g(0, 1) = 1 \ne 0$. -/
theorem driftSlowReducedField_ne_zero : driftSlowReducedField (0, 1) ≠ 0 := one_ne_zero

/-- The critical linearization $L_u(w_1, w_2) = (0, -w_2)$ has fast spectral gap of rate $1$. -/
theorem hasFastSpectralGap_driftSlow (u : ℝ) :
    HasFastSpectralGap planarSlowProj planarSlowIncl (driftSlowLinearOp u) 1 := by
  refine hasFastSpectralGap_iff.mpr ⟨fun _ ↦ by simp, fun _ _ ↦ rfl, zero_lt_one, ?_⟩
  rintro lam ⟨w₁, w₂⟩ hlam hw; have hw₁ : w₁ = 0 := hw; subst hw₁
  rw [show lam • ((0 : ℝ), w₂) - driftSlowLinearOp u (0, w₂) = (0, (lam + 1) * w₂) by
      ext <;> simp; ring,
    norm_zero_snd, norm_zero_snd, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ lam + 1)]

/-- **Sectorial Base-Case Witness (Nonzero Slow Drift)**: $\dot u = p$, $\dot y = -y$ is a
sectorial evolutionary slow system via `Dynamics.isSectorialSlowSystem_of_hasFastSpectralGap`. -/
theorem isSectorialSlowSystem_driftSlow :
    IsSectorialSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
      (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) planarSlowProj planarSlowProj planarSlowIncl
      driftSlowLinearOp (fun _ ↦ 1) :=
  isSectorialSlowSystem_of_hasFastSpectralGap isOpen_univ isAmplitudeSplitting_planarSlow
    (fun _ _ ↦ by simp) (fun u _ ↦ by
      rw [show (fun v : ℝ × ℝ ↦ driftSlowEvolutionOp (v, 0)) = driftSlowLinearOp u by
        ext ⟨vx, vy⟩ <;> simp]; exact (driftSlowLinearOp u).hasFDerivAt)
    (fun u _ ↦ hasFastSpectralGap_driftSlow u)

/-- The nonzero-slow-drift system is $C^m$-smooth near $\mathbb{E}_0(\mathbb{R})$ for every
$m \in \mathbb{N}$. -/
theorem isSmoothNearEquilSet_driftSlow (m : ℕ) :
    IsSmoothNearEquilSet Set.univ planarSlowIncl driftSlowEvolutionOp
      (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) m :=
  (isSmoothNearEquilSet_iff ..).mpr ⟨Set.univ, isOpen_univ, subset_univ _,
    (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst).neg).contDiffOn, contDiffOn_const⟩

/-- The nonzero-slow-drift system is $C^m$ semilinear near $\mathbb{E}_0(\mathbb{R})$ for every
$m \in \mathbb{N}$. -/
theorem isSemilinearNearEquilSet_driftSlow (m : ℕ) :
    IsSemilinearNearEquilSet Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) planarSlowProj
      planarSlowIncl driftSlowEvolutionOp (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) m :=
  isSemilinearNearEquilSet_of_id_zero isOpen_univ isAmplitudeSplitting_planarSlow isOpen_univ
    (subset_univ _) (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst).neg).contDiffOn

/-- The chart $\Phi(u, p) = (u, 0)$, $g(u, p) = p$ is globally invariant on every $\Omega$. -/
theorem isInvariantEvolutionaryChartOn_driftSlow (Ω : Set (ℝ × ℝ)) :
    IsInvariantEvolutionaryChartOn (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
      (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) planarSlowProj planarSlowIncl Ω
      driftSlowChartMap driftSlowReducedField := by
  refine isInvariantEvolutionaryChartOn_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun _ _ _ ↦ differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)), fun u p _ ↦ ?_,
    fun _ _ _ ↦ rfl⟩
  have hf : HasFDerivAt (fun u' : ℝ ↦ driftSlowChartMap (u', p)) (inl ℝ ℝ ℝ) u :=
    (hasFDerivAt_id u).prodMk (hasFDerivAt_const (0 : ℝ) u)
  rw [hf.fderiv]; ext <;> simp

/-- Exponential slow-manifold emergence on the nonzero-slow-drift system with uniform constants
$\rho = \delta = \mu = C_{\mathrm{em}} = 1$. -/
theorem hasSlowManifoldEmergence_driftSlow :
    HasSlowManifoldEmergence Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
      (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) planarSlowProj planarSlowProj planarSlowIncl
      driftSlowLinearOp (fun _ ↦ 1) driftSlowChartMap driftSlowReducedField (fun _ ↦ 1) := by
  refine hasSlowManifoldEmergence_iff.mpr ⟨isSectorialSlowSystem_driftSlow.isDissipative,
    fun _ _ ↦ zero_lt_one, isInvariantEvolutionaryChartOn_driftSlow _,
    fun _ _ _ ↦ ⟨1, 1, 1, 1, zero_lt_one, fun _ _ ↦ le_rfl, zero_lt_one, zero_lt_one,
      zero_lt_one, ?_⟩⟩
  intro v p t₀ T _ hp hadm _ _
  obtain ⟨hv_cont, _, hv_deriv⟩ := isAdmissibleEvolutionaryTrajectory_iff.mp hadm
  have hy_exp := eq_exp_neg_of_hasDerivWithinAt (continuous_snd.comp_continuousOn hv_cont)
    fun t ht ↦ (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hv_deriv t ht)
  refine ⟨fun t ↦ (v t).1, continuous_fst.comp_continuousOn hv_cont, fun _ _ ↦ ⟨trivial, hp⟩,
    fun t ht ↦ (fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hv_deriv t ht), fun t ht ↦ ?_⟩
  have hnorm : ∀ s : ℝ, ‖v s - driftSlowChartMap ((v s).1, p)‖ = |(v s).2| := fun s ↦ by
    rw [show v s - driftSlowChartMap ((v s).1, p) = (0, (v s).2) by ext <;> simp, norm_zero_snd]
  have hy_eq : (v t).2 = (v t₀).2 * Real.exp (-1 * (t - t₀)) := hy_exp t ht
  rw [planarSlowProj_apply, hnorm t, hnorm t₀, one_mul, hy_eq, abs_mul,
    abs_of_pos (Real.exp_pos _)]

private lemma abs_snd_chart_driftSlow_le {Φapp : ℝ × ℝ → ℝ × ℝ} {gapp : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {u₀ p δ M₀ M₁ B : ℝ} (hΩ : IsOpen Ω) (hcd : ContDiffOn ℝ (1 : ℕ) Φapp Ω)
    (hgauge : ∀ u' p', (u', p') ∈ Ω → (Φapp (u', p')).1 = u') (hδ : 0 < δ) (hp_ne : p ≠ 0)
    (hM₁ : 0 ≤ M₁) (hB : 0 ≤ B) (hsub : ∀ u : ℝ, |u - u₀| ≤ δ → (u, p) ∈ Ω)
    (hy_le : ∀ u : ℝ, |u - u₀| ≤ δ → |(Φapp (u, p)).2| ≤ M₀)
    (hf_le : ∀ u : ℝ, |u - u₀| ≤ δ → ‖fderiv ℝ (fun u' ↦ Φapp (u', p)) u‖ ≤ M₁)
    (hR_le : ∀ u : ℝ, |u - u₀| ≤ δ →
      ‖evolutionaryTangencyResidual (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
        Φapp gapp (u, p)‖ ≤ B) :
    |(Φapp (u₀, p)).2| ≤ (1 + M₁) * B + M₀ * Real.exp (-(δ / |p|)) := by
  let τ := δ / |p|; have hτ : 0 < τ := div_pos hδ (abs_pos.mpr hp_ne)
  let γ : ℝ → ℝ := fun t ↦ u₀ - p * τ + p * t
  have hγ : ∀ t ∈ Icc 0 τ, |γ t - u₀| ≤ δ := fun t ⟨_, htτ⟩ ↦ by
    rw [show γ t - u₀ = p * (t - τ) by dsimp [γ]; ring, abs_mul, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr htτ)]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg p)).trans_eq
      (mul_div_cancel₀ δ (abs_pos.mpr hp_ne).ne')
  let w : ℝ → ℝ × ℝ := fun t ↦ (0, (Φapp (γ t, p)).2)
  let w' : ℝ → ℝ × ℝ := fun t ↦ (0, (fderiv ℝ (fun u' ↦ Φapp (u', p)) (γ t) p).2)
  have hw_cont : ContinuousOn w (Icc 0 τ) := continuousOn_const.prodMk <|
    continuous_snd.comp_continuousOn <| hcd.continuousOn.comp
      (((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        continuous_const).continuousOn) fun t ht ↦ hsub (γ t) (hγ t ht)
  have hw_deriv : ∀ t ∈ Ico 0 τ, HasDerivWithinAt w (w' t) (Ici t) t := fun t ht ↦ by
    have hd : DifferentiableAt ℝ (fun u' ↦ Φapp (u', p)) (γ t) :=
      ((hcd.differentiableOn one_ne_zero).differentiableAt
        (hΩ.mem_nhds (hsub (γ t) (hγ t ⟨ht.1, ht.2.le⟩)))).comp (γ t)
        (differentiableAt_id.prodMk (differentiableAt_const p))
    have hγd : HasDerivAt γ p t := by
      simpa [γ] using ((hasDerivAt_id' t).const_mul p).const_add (u₀ - p * τ)
    have htot : HasDerivAt w (w' t) t := (hasDerivAt_const t (0 : ℝ)).prodMk
      (((snd ℝ ℝ ℝ).hasFDerivAt.comp (γ t) hd.hasFDerivAt).comp_hasDerivAt t hγd)
    exact htot.hasDerivWithinAt
  have hdec := (hasFastSpectralGap_driftSlow 0).norm_le_exp_add_div_of_hasDerivWithinAt
    (κ := 0) (ε := (1 + M₁) * B) zero_lt_one hw_cont (fun _ _ ↦ rfl) hw_deriv (fun t ht ↦ ?_)
    ⟨hτ.le, le_rfl⟩
  · have hwτ : ‖w τ‖ = |(Φapp (u₀, p)).2| := by
      rw [norm_zero_snd, show γ τ = u₀ by dsimp [γ]; ring]
    have hw0 : ‖w 0‖ ≤ M₀ := by rw [norm_zero_snd]; exact hy_le (γ 0) (hγ 0 ⟨le_rfl, hτ.le⟩)
    rw [hwτ, sub_zero, div_one, sub_zero, neg_one_mul] at hdec
    have hdrop : 0 ≤ (1 + M₁) * B * Real.exp (-τ) := by positivity
    linarith [mul_le_mul_of_nonneg_right hw0 (Real.exp_pos (-τ)).le]
  · have hu := hγ t ⟨ht.1, ht.2.le⟩
    let R := evolutionaryTangencyResidual (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
      Φapp gapp (γ t, p)
    let L := fderiv ℝ (fun u' ↦ Φapp (u', p)) (γ t)
    have hR1 : R.1 = p - gapp (γ t, p) := by
      dsimp only [R]; rw [evolutionaryTangencyResidual_apply, ContinuousLinearMap.id_apply,
        Prod.fst_sub, driftSlowEvolutionOp_apply,
        fderiv_fst_chart_of_gauge hΩ hcd hgauge (hsub (γ t) hu) (du := gapp (γ t, p))]
    have hR2 : R.2 = -(Φapp (γ t, p)).2 - (L (gapp (γ t, p))).2 := by
      dsimp only [R, L]; rw [evolutionaryTangencyResidual_apply, ContinuousLinearMap.id_apply,
        Prod.snd_sub, driftSlowEvolutionOp_apply]
    have h2 : (L p).2 - (L (gapp (γ t, p))).2 = (L R.1).2 :=
      congr_arg Prod.snd (by rw [← map_sub, hR1] : L p - L (gapp (γ t, p)) = L R.1)
    have hR1_le : |R.1| ≤ B := (Real.norm_eq_abs R.1 ▸ norm_fst_le R).trans (hR_le (γ t) hu)
    have hR2_le : |R.2| ≤ B := (Real.norm_eq_abs R.2 ▸ norm_snd_le R).trans (hR_le (γ t) hu)
    have hLR1 : |(L R.1).2| ≤ M₁ * B := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans <|
      (by simpa [Real.norm_eq_abs] using L.le_opNorm R.1 : ‖L R.1‖ ≤ ‖L‖ * |R.1|).trans
        (mul_le_mul (hf_le (γ t) hu) hR1_le (abs_nonneg _) hM₁)
    rw [show w' t - driftSlowLinearOp 0 (w t) = (0, -R.2 + (L R.1).2) from
      Prod.ext (by simp [w, w']) (by
        simp only [w, w', Prod.snd_sub, driftSlowLinearOp_apply, sub_neg_eq_add]
        dsimp only [L] at h2 hR2; linarith),
      zero_mul, zero_add, norm_zero_snd]
    have htri := abs_add_le (-R.2) (L R.1).2; rw [abs_neg] at htri; linarith

/-- Residual-order asymptotic approximation on the nonzero-slow-drift system via integration along
characteristics. -/
theorem hasSlowManifoldResidualApprox_driftSlow :
    HasSlowManifoldResidualApprox Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
      (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) planarSlowProj planarSlowProj planarSlowIncl
      driftSlowLinearOp (fun _ ↦ 1) driftSlowChartMap driftSlowReducedField (fun _ ↦ 1) := by
  refine hasSlowManifoldResidualApprox_of_uniformTransfer
    isSectorialSlowSystem_driftSlow.isDissipative
    (isInvariantEvolutionaryChartOn_driftSlow _) fun k hk Φapp gapp rapp _ hrapp_cont hCapp ↦ ?_
  obtain ⟨hcd, _, hgauge, hanchor, _, _, _, _⟩ := isAsymptoticSlowChartApprox_iff.mp hCapp
  let Ω : Set (ℝ × ℝ) := parameterSliceSet Set.univ rapp
  have hΩ : IsOpen Ω := isOpen_parameterSliceSet isOpen_univ hrapp_cont
  intro K U_K ρ Cres hK hUK hK_sub _ hρ hCres hrad hres
  obtain ⟨S_K, δ, hSK, hSK_sub, hδ, hcol⟩ := exists_compact_collar hK hUK hK_sub
  have hsub_S : ∀ u ∈ S_K, ∀ p : ℝ, |p| < ρ → (u, p) ∈ Ω := fun u hu p hp ↦
    ⟨trivial, by rw [Real.norm_eq_abs]; exact hp.trans_le (hrad u (hSK_sub hu)).2⟩
  obtain ⟨M₁, hM₁, hM₁_u⟩ := uniform_norm_fderiv_chart_on_compact hSK hΩ hρ hsub_S hcd
  let Box : Set (ℝ × ℝ) := S_K ×ˢ Icc (-ρ / 2) (ρ / 2)
  have hBox_sub : Box ⊆ Ω := fun ⟨u, p⟩ ⟨hu, hp⟩ ↦
    hsub_S u hu p (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  obtain ⟨M₀, hM₀, hy_u⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ up ∈ Box, |(Φapp up).2| ≤ M₀ := by
    rcases Box.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, fun _ h ↦ False.elim (he.subset h)⟩
    · obtain ⟨up₀, _, hmax⟩ := (hSK.prod isCompact_Icc).exists_isMaxOn hne
        ((continuous_abs.comp continuous_snd).comp_continuousOn (hcd.continuousOn.mono hBox_sub))
      exact ⟨|(Φapp up₀).2|, abs_nonneg _, fun up hup ↦ hmax hup⟩
  let Cerr : ℝ := (1 + M₁) * Cres + M₀ * (k.factorial : ℝ) * (1 / δ) ^ k
  refine ⟨ρ / 2, Cerr, by linarith, by linarith, by positivity, fun u₀ hu₀ p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    rw [norm_zero, zero_pow (Nat.ne_of_gt hk), mul_zero, (hanchor u₀ trivial).1,
      (hanchor u₀ trivial).2]; simp
  · have hp_a : |p| < ρ / 2 := by simpa [Real.norm_eq_abs] using hp
    have hp_ρ : ‖p‖ < ρ := by linarith
    have hm0 := hsub_S u₀ (hcol u₀ hu₀ u₀ (by simp [hδ.le])) p (by linarith)
    have hR1 : (evolutionaryTangencyResidual (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
        Φapp gapp (u₀, p)).1 = p - gapp (u₀, p) := by
      rw [evolutionaryTangencyResidual_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
        driftSlowEvolutionOp_apply,
        fderiv_fst_chart_of_gauge hΩ hcd hgauge hm0 (du := gapp (u₀, p))]
    have hg_le : ‖gapp (u₀, p) - driftSlowReducedField (u₀, p)‖ ≤ Cres * ‖p‖ ^ k := by
      rw [driftSlowReducedField_apply, Real.norm_eq_abs, abs_sub_comm, ← hR1]
      exact (Real.norm_eq_abs _ ▸ norm_fst_le _).trans (hres u₀ (hK_sub hu₀) p hp_ρ).1
    have hy_pt := abs_snd_chart_driftSlow_le hΩ hcd hgauge hδ hp0 hM₁ (by positivity)
      (fun u hu ↦ hsub_S u (hcol u₀ hu₀ u hu) p (by linarith))
      (fun u hu ↦ hy_u (u, p) ⟨hcol u₀ hu₀ u hu, by linarith [abs_lt.mp hp_a],
        by linarith [abs_lt.mp hp_a]⟩)
      (fun u hu ↦ hM₁_u u (hcol u₀ hu₀ u hu) p hp_a.le)
      (fun u hu ↦ (hres u (hSK_sub (hcol u₀ hu₀ u hu)) p hp_ρ).1)
    have hexp := mul_le_mul_of_nonneg_left (exp_neg_div_le_pow hδ hp0 k) hM₀
    have hu_fst : (Φapp (u₀, p)).1 = u₀ := hgauge u₀ p hm0
    have hdiff : ‖Φapp (u₀, p) - driftSlowChartMap (u₀, p)‖ = |(Φapp (u₀, p)).2| := by
      rw [show Φapp (u₀, p) - driftSlowChartMap (u₀, p) = (0, (Φapp (u₀, p)).2) from
        Prod.ext (by simp [hu_fst]) (by simp), norm_zero_snd]
    rw [show |p| ^ k = ‖p‖ ^ k by rw [Real.norm_eq_abs]] at hexp
    have hex : 0 ≤ (M₁ * Cres + M₀ * k.factorial * (1 / δ) ^ k) * ‖p‖ ^ k := by positivity
    have h1 : (1 + M₁) * (Cres * ‖p‖ ^ k) + M₀ * ((k.factorial : ℝ) * (1 / δ) ^ k * ‖p‖ ^ k) =
        Cerr * ‖p‖ ^ k := by dsimp [Cerr]; ring
    have h2 : Cerr * ‖p‖ ^ k = Cres * ‖p‖ ^ k +
        (M₁ * Cres + M₀ * (k.factorial : ℝ) * (1 / δ) ^ k) * ‖p‖ ^ k := by dsimp [Cerr]; ring
    exact ⟨by rw [hdiff]; linarith, by linarith⟩

/-- **Unconditional $C^m$ Slow-Manifold Reduction Chart (Nonzero-Drift Witness)**: for every
$m \in \mathbb{N}$, $\Phi(u, p) = (u, 0)$, $g(u, p) = p$ is a complete reduction chart on
$\Omega(\mathbb{R}, 1)$. -/
theorem isSlowManifoldReductionChart_driftSlow (m : ℕ) :
    IsSlowManifoldReductionChart Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) driftSlowEvolutionOp
      (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) planarSlowProj planarSlowProj planarSlowIncl
      driftSlowLinearOp (fun _ ↦ 1) m (fun _ ↦ 1) driftSlowChartMap driftSlowReducedField :=
  isSlowManifoldReductionChart_iff.mpr
    ⟨fun _ _ ↦ zero_lt_one, continuousOn_const, (contDiff_fst.prodMk contDiff_const).contDiffOn,
      contDiff_snd.contDiffOn, isInvariantEvolutionaryChartOn_driftSlow _,
      hasSlowManifoldEmergence_driftSlow, hasSlowManifoldResidualApprox_driftSlow⟩

end DriftSlowWitness

end Dynamics
