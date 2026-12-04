/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.Mollification
public import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.TruncationMeasure

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Variational Monotone Approximating Sequence Above Truncations

Given $N \ge 1$, $1 < p \le N$, a bounded open domain $\Omega \subseteq \mathbb{R}^N$, finite
Borel measures $\mu, \nu$ with $\mu|_\Omega \le \nu|_\Omega$, and a renormalized $p$-Laplace
solution $u$ of $-\Delta_p u = \mu$ in $\Omega$, this module constructs a variational
$W_0^{1,p}(\Omega)$ approximating sequence $(v_n)$ lying above the smooth truncations $(w_n)$
($0 \le v_n$, $w_n \le v_n$ a.e. on $\Omega$, $w_n \to u$ a.e. on $\Omega$) solving
$-\Delta_p v_n = \mu_{0,n} + s_n\,dx$ in both `HasWeakDirichletGrad` and `pLaplacePairing` forms,
with strong $L^1(\Omega) \times L^{p/(p-1)}(\Omega; \mathbb{R}^N)$ diffuse-data convergence and
narrow singular-data convergence $s_n\,dx|_\Omega \to \mu_s + \delta_s$ on $\Omega$.

## Main declarations

* `TauCeti.PDE.exists_w1p0_monotone_approx_seq`: constructs a full capacity decomposition
  $\nu|_\Omega = \nu_0|_\Omega + (\mu_s + \delta_s)|_\Omega$ together with a variational sequence
  $(v_n) \subseteq W_0^{1,p}(\Omega)$ above the smooth truncations $(w_n)$ solving
  $-\Delta_p v_n = \mu_{0,n} + s_n\,dx$ with strong diffuse convergence and narrow singular
  convergence.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### Variational Approximating Sequence Above Truncations -/

section MonotoneApproxSequence

variable {N : ℕ}

private lemma integral_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E ψ : α → ℝ}
    (hE_nn : ∀ x, 0 ≤ E x) (hE_m : AEMeasurable E μ) :
    ∫ x, ψ x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (E x))) = ∫ x, E x * ψ x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hE_m.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hE_nn x), smul_eq_mul]

private lemma measure_restrict_finset_sum {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) :
    (∑ j ∈ s, ν j).restrict A = ∑ j ∈ s, (ν j).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, Measure.restrict_add, ih]

private lemma holderConjugate_ofReal_conj {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    (real_holderConjugate_conj hp).inv_add_inv_eq_one, ENNReal.ofReal_one]

private lemma exists_supportsPPoincare_of_isBounded [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ C_P : ℝ, SupportsPPoincare volume ⟨Ω, hΩ⟩ p C_P := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
    exact ⟨2 * (max R 0 + 1), supportsPPoincare_of_subset_ball (by positivity)
      (hR.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R 0])))⟩

private lemma ae_le_of_pLaplacePairing_posPart_le {pE : ℝ≥0∞} [Fact (1 ≤ pE)]
    (hp1 : 1 < pE) (hp_top : pE ≠ ⊤) {U : Opens (EuclideanSpace ℝ (Fin N))} {C_P : ℝ}
    (hP : SupportsPPoincare volume U pE C_P) {u w : W1p volume U pE}
    (hbdry : W1p.posPart hp_top (u - w) ∈ w1p0Submodule volume U pE)
    (hle : pLaplacePairing u (W1p.posPart hp_top (u - w)) ≤
      pLaplacePairing w (W1p.posPart hp_top (u - w))) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))),
      W1p.value u x ≤ W1p.value w x := by
  have hp_gt : 1 < pE.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let η : W1p0 volume U pE := ⟨W1p.posPart hp_top (u - w), hbdry⟩
  set S : Set (EuclideanSpace ℝ (Fin N)) := {x | 0 < W1p.value (u - w) x}
  set ψ : EuclideanSpace ℝ (Fin N) → ℝ := S.indicator fun x ↦
    ⟪pLaplaceVec pE.toReal (W1p.gradient u x) - pLaplaceVec pE.toReal (W1p.gradient w x),
      W1p.gradient u x - W1p.gradient w x⟫_ℝ
  have hgrad_η : ⇑(W1p.gradient (η : W1p volume U pE)) =ᵐ[volume.restrict (U : Set _)]
      S.indicator (⇑(W1p.gradient u) - ⇑(W1p.gradient w)) := by
    have hsub : ⇑(W1p.gradient (u - w)) =ᵐ[volume.restrict (U : Set _)]
        ⇑(W1p.gradient u) - ⇑(W1p.gradient w) :=
      W1p.gradient_sub u w ▸ Lp.coeFn_sub (W1p.gradient u) (W1p.gradient w)
    filter_upwards [W1p.gradient_posPart_ae hp_top (u - w), hsub] with x hx hgx
    rw [hx]; by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS]; exact hgx
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
  have hint_u := integrable_inner_pLaplaceVec_gradient hp1 hp_top u (η : W1p volume U pE)
  have hint_w := integrable_inner_pLaplaceVec_gradient hp1 hp_top w (η : W1p volume U pE)
  have hψ_ae : (fun x ↦ ⟪pLaplaceVec pE.toReal (W1p.gradient u x),
        W1p.gradient (η : W1p volume U pE) x⟫_ℝ -
      ⟪pLaplaceVec pE.toReal (W1p.gradient w x), W1p.gradient (η : W1p volume U pE) x⟫_ℝ)
      =ᵐ[volume.restrict (U : Set _)] ψ := by
    filter_upwards [hgrad_η] with x hx
    rw [hx]; by_cases hxS : x ∈ S <;> simp [ψ, hxS, inner_sub_left]
  have hψ_nonneg : 0 ≤ᵐ[volume.restrict (U : Set _)] ψ := Eventually.of_forall fun x ↦
    indicator_nonneg (fun _ _ ↦ inner_pLaplaceVec_sub_nonneg hp_gt _ _) x
  have hint_nonpos : ∫ x, ψ x ∂volume.restrict (U : Set _) ≤ 0 := by
    rw [← integral_congr_ae hψ_ae, integral_sub hint_u hint_w, ← pLaplacePairing_def,
      ← pLaplacePairing_def]; exact sub_nonpos.mpr hle
  have hψ_zero : ψ =ᵐ[volume.restrict (U : Set _)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hψ_nonneg ((hint_u.sub hint_w).congr hψ_ae)).mp
      (le_antisymm hint_nonpos (integral_nonneg_of_ae hψ_nonneg))
  have hgrad_zero_ae : ⇑(W1p.gradient (η : W1p volume U pE)) =ᵐ[volume.restrict (U : Set _)] 0 := by
    filter_upwards [hgrad_η, hψ_zero] with x hx hψx
    rw [hx]; by_cases hxS : x ∈ S
    · simp only [ψ, indicator_of_mem hxS, Pi.zero_apply] at hψx
      simp [hxS, sub_eq_zero.mpr ((inner_pLaplaceVec_sub_eq_zero_iff hp_gt).mp hψx)]
    · simp [hxS]
  have hη_eq0 : (η : W1p volume U pE) = 0 :=
    hP.eq_zero_of_gradient_eq_zero hbdry (Lp.eq_zero_iff_ae_eq_zero.mpr hgrad_zero_ae)
  have hval_posPart0 : Lp.posPart (W1p.value (u - w)) = 0 := by
    rw [← W1p.value_posPart hp_top (u - w)]; change W1p.value (η : W1p volume U pE) = 0
    rw [hη_eq0, ← W1p.valueL_apply, map_zero]
  filter_upwards [W1p.value_sub_ae u w, Lp.coeFn_posPart (W1p.value (u - w)),
    Lp.eq_zero_iff_ae_eq_zero.mp hval_posPart0] with x hsub_x hpos_x hz_x
  have hle_diff : W1p.value (u - w) x ≤ 0 := (le_max_left _ _).trans_eq (hpos_x.symm.trans hz_x)
  rw [hsub_x, Pi.sub_apply] at hle_diff; linarith

private lemma w1p0_dual_of_memLp_pair {pE qE : ℝ≥0∞}
    [Fact (1 ≤ pE)] [Fact (1 ≤ qE)] [qE.HolderConjugate pE]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f qE (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : MemLp g qE (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ L : StrongDual ℝ (W1p0 volume U pE),
      ∀ φ : W1p0 volume U pE,
        L φ = (∫ x in (U : Set (EuclideanSpace ℝ (Fin N))),
            f x * W1p.value (φ : W1p volume U pE) x ∂volume) +
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin N))),
            ⟪W1p.gradient (φ : W1p volume U pE) x, g x⟫_ℝ ∂volume := by
  let Lf : StrongDual ℝ (W1p volume U pE) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (U : Set _)) qE pE
      (hf.toLp f)).comp W1p.valueL
  let Lg : StrongDual ℝ (W1p volume U pE) :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
      (volume.restrict (U : Set _)) qE pE (hg.toLp g)).comp W1p.gradientL
  refine ⟨(Lf + Lg).comp (w1p0Submodule volume U pE).subtypeL, fun φ ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    Submodule.subtypeL_apply, Lf, Lg, ContinuousLinearMap.lpPairing_eq_integral,
    W1p.valueL_apply, W1p.gradientL_apply]
  congr 1
  · exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, ContinuousLinearMap.mul_apply'])
  · exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, innerSL_apply_apply, real_inner_comm])

private lemma solve_variational_above_wW {pE : ℝ≥0∞} [Fact (1 ≤ pE)]
    (hp1 : 1 < pE) (hp_top : pE ≠ ⊤)
    {U : Opens (EuclideanSpace ℝ (Fin N))} {C_P : ℝ}
    (hP : SupportsPPoincare volume U pE C_P)
    (wW : W1p0 volume U pE)
    (Lδ Lh : StrongDual ℝ (W1p0 volume U pE))
    (hLδ_nn : ∀ φ : W1p0 volume U pE,
      (∀ᵐ x ∂(volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))),
        0 ≤ W1p.value (φ : W1p volume U pE) x) → 0 ≤ Lδ φ)
    (hLh_nn : ∀ φ : W1p0 volume U pE,
      (∀ᵐ x ∂(volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))),
        0 ≤ W1p.value (φ : W1p volume U pE) x) → 0 ≤ Lh φ) :
    ∃ v : W1p volume U pE,
      v ∈ w1p0Submodule volume U pE ∧
      (∀ φ : W1p0 volume U pE,
        pLaplacePairing v (φ : W1p volume U pE) =
          pLaplacePairing (wW : W1p volume U pE) (φ : W1p volume U pE) + Lδ φ + Lh φ) ∧
      (∀ᵐ x ∂(volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))),
        W1p.value (wW : W1p volume U pE) x ≤ W1p.value v x) := by
  let Lw : StrongDual ℝ (W1p0 volume U pE) :=
    (pLaplacePairingL hp1 hp_top (wW : W1p volume U pE)).comp (w1p0Submodule volume U pE).subtypeL
  let ℓ : StrongDual ℝ (W1p0 volume U pE) := Lw + Lδ + Lh
  obtain ⟨v, hv_sol, _⟩ := existsUnique_isWeakPLaplaceDirichletSol hp1 hp_top hP 0 ℓ
  have hv_mem : v ∈ w1p0Submodule volume U pE := by
    simpa only [sub_zero] using (isWeakPLaplaceDirichletSol_iff.mp hv_sol).1
  have hv_eq : ∀ φ : W1p0 volume U pE, pLaplacePairing v (φ : W1p volume U pE) =
      pLaplacePairing (wW : W1p volume U pE) (φ : W1p volume U pE) + Lδ φ + Lh φ := fun φ ↦ by
    have h := (isWeakPLaplaceDirichletSol_iff.mp hv_sol).2 φ
    simpa only [ℓ, Lw, add_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, pLaplacePairingL_apply] using h
  have hbdry : W1p.posPart hp_top ((wW : W1p volume U pE) - v) ∈ w1p0Submodule volume U pE :=
    W1p.posPart_mem_w1p0Submodule hp_top (Submodule.sub_mem _ wW.2 hv_mem)
  let η : W1p0 volume U pE := ⟨W1p.posPart hp_top ((wW : W1p volume U pE) - v), hbdry⟩
  have hη_nn : ∀ᵐ x ∂(volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))),
      0 ≤ W1p.value (η : W1p volume U pE) x := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value ((wW : W1p volume U pE) - v))] with x hx
    rw [hx]; exact le_max_right _ _
  have hle : pLaplacePairing (wW : W1p volume U pE) (η : W1p volume U pE) ≤
      pLaplacePairing v (η : W1p volume U pE) := by
    rw [hv_eq η]; linarith [hLδ_nn η hη_nn, hLh_nn η hη_nn]
  exact ⟨v, hv_mem, hv_eq, ae_le_of_pLaplacePairing_posPart_le hp1 hp_top hP hbdry hle⟩

private lemma w1p0_dual_nonneg_of_diffuse {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hν_fin : IsFiniteMeasure (ν.restrict Ω)) (hν_diff : IsPCapDiffuseOn p Ω ν)
    (hrep : HasDivergenceRepOn p Ω ν f g)
    {L : StrongDual ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))}
    (hL : ∀ φ : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      L φ = (∫ x in Ω, f x *
          W1p.value (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) x ∂volume) +
        ∫ x in Ω, ⟪W1p.gradient (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) x, g x⟫_ℝ ∂volume) :
    ∀ φ : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      (∀ᵐ x ∂(volume.restrict Ω),
        0 ≤ W1p.value (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) x) →
      0 ≤ L φ := by
  intro φ hφ_nn
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcl : (φ : W1p volume U (ENNReal.ofReal p)) ∈
      closure (Set.range (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p))) := by
    rw [← coe_w1p0Submodule]; exact φ.2
  have hget : ∀ k : ℕ, ∃ ψ : 𝓓(U, ℝ),
      dist (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) ψ)
        (φ : W1p volume U (ENNReal.ofReal p)) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      rcases Metric.mem_closure_iff.mp hcl (1 / ((k : ℝ) + 1)) (by positivity) with
        ⟨_, ⟨ψ, rfl⟩, hlt⟩
      exact ⟨ψ, by rwa [dist_comm]⟩
  choose ψSeq hψ_dist using hget
  have hψ_tend : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) (ψSeq k)) atTop
      (𝓝 (φ : W1p volume U (ENNReal.ofReal p))) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (hψ_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let ηSeq : ℕ → W1p0 volume U (ENNReal.ofReal p) := fun k ↦
    ⟨W1p.posPart ENNReal.ofReal_ne_top (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) (ψSeq k)),
      W1p.posPart_mem_w1p0Submodule ENNReal.ofReal_ne_top
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψSeq k))⟩
  have hpos_φ : W1p.posPart ENNReal.ofReal_ne_top (φ : W1p volume U (ENNReal.ofReal p)) =
      (φ : W1p volume U (ENNReal.ofReal p)) := by
    apply W1p.ext_value; rw [W1p.value_posPart]; refine Lp.ext_iff.mpr ?_
    filter_upwards [Lp.coeFn_posPart (W1p.value (φ : W1p volume U (ENNReal.ofReal p))), hφ_nn]
      with x hx hnn
    rw [hx, max_eq_left hnn]
  have hη_tend : Tendsto ηSeq atTop (𝓝 φ) := by
    rw [tendsto_subtype_rng]
    simpa only [Function.comp_def, hpos_φ] using
      ((W1p.continuous_posPart ENNReal.ofReal_ne_top).tendsto _).comp hψ_tend
  refine ge_of_tendsto ((L.continuous.tendsto φ).comp hη_tend) (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_def]
  let ψk : EuclideanSpace ℝ (Fin N) → ℝ := ψSeq k
  have hψk_cd : ContDiff ℝ 1 ψk := (ψSeq k).contDiff.of_le (by simp)
  have hwk_wdg := (hasWeakDirichletGrad_of_contDiff_one hp hψk_cd (ψSeq k).hasCompactSupport
    (ψSeq k).tsupport_subset).posPartAbove hp hΩ hΩb le_rfl
  obtain ⟨wW, hwW_val, hwW_grad⟩ := toW1p0_of_hasWeakDirichletGrad hp hΩ hΩb hwk_wdg
  have hη_eq : (ηSeq k : W1p volume U (ENNReal.ofReal p)) =
      (wW : W1p volume U (ENNReal.ofReal p)) := by
    apply W1p.ext_value; rw [W1p.value_posPart]; refine Lp.ext_iff.mpr ?_
    filter_upwards [Lp.coeFn_posPart
        (W1p.value (W1p.ofTestFunctionₗ volume U (ENNReal.ofReal p) (ψSeq k))),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := ENNReal.ofReal p) (ψSeq k),
      hwW_val] with x h1 h2 h3
    rw [h1, h2, h3, sub_zero]
  obtain ⟨M0, hM0⟩ := hψk_cd.continuous.bounded_above_of_compact_support (ψSeq k).hasCompactSupport
  have hsd : IsSignedCapacityDecomp p Ω ν 0 0 0 f g :=
    ((isCapacityDecomp_iff (μ := ν)).mpr ⟨by simp, hν_fin,
      by rw [Measure.restrict_zero]; infer_instance,
      hν_diff, hrep, isPCapConcentratedOn_zero hp0 Ω⟩).toSigned hp0
  have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp hsd hwk_wdg
    (le_max_right M0 0) fun x ↦ by
      rw [sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans ((hM0 x).trans (le_max_left _ _))) (le_max_right _ _)
  simp only [Measure.restrict_zero, integral_zero_measure, sub_zero] at hpair
  rw [hL (ηSeq k), hη_eq]
  have hI1 : ∫ x in Ω, f x * W1p.value (wW : W1p volume U (ENNReal.ofReal p)) x ∂volume =
      ∫ x in Ω, f x * max (ψk x) 0 ∂volume :=
    integral_congr_ae (hwW_val.mono fun _ hx ↦ by simp only [hx, sub_zero])
  have hI2 : ∫ x in Ω, ⟪W1p.gradient (wW : W1p volume U (ENNReal.ofReal p)) x, g x⟫_ℝ ∂volume =
      ∫ x in Ω, ⟪Ω.indicator (fun x ↦ if 0 < ψk x then gradient ψk x else 0) x,
        g x⟫_ℝ ∂volume :=
    integral_congr_ae (hwW_grad.mono fun _ hx ↦ by simp only [hx])
  rw [hI1, hI2, ← hpair]
  exact integral_nonneg fun _ ↦ le_max_right _ _

private lemma integrable_mul_of_compact_C1 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f φ : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IntegrableOn f Ω volume)
    (hφ1 : ContDiff ℝ 1 φ) (hφ2 : HasCompactSupport φ) :
    Integrable (fun x ↦ f x * φ x) (volume.restrict Ω) := by
  obtain ⟨B, hB⟩ := hφ1.continuous.bounded_above_of_compact_support hφ2
  exact (hf.norm.const_mul (max B 0)).mono'
    (hf.aestronglyMeasurable.mul hφ1.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm (max B 0)]
      exact mul_le_mul_of_nonneg_left ((hB x).trans (le_max_left _ _)) (abs_nonneg _))

private lemma integrable_fderiv_of_compact_C1 {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩb : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hφ1 : ContDiff ℝ 1 φ) (hφ2 : HasCompactSupport φ) :
    Integrable (fun x ↦ (fderiv ℝ φ x) (g x)) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hcs_g : HasCompactSupport (gradient φ) := (hφ2.fderiv ℝ).mono fun x hx ↦ by
    simp only [Function.mem_support, ne_eq, gradient] at hx ⊢
    exact fun h0 ↦ hx (by simp [h0])
  obtain ⟨G, hG⟩ := (hφ1.continuous_gradient one_ne_zero).bounded_above_of_compact_support hcs_g
  have hgφ : MemLp (gradient φ) (ENNReal.ofReal p) (volume.restrict Ω) :=
    MemLp.of_bound (hφ1.continuous_gradient one_ne_zero).aestronglyMeasurable (max G 0)
      (Eventually.of_forall fun x ↦ (hG x).trans (le_max_left _ _))
  exact (integrable_inner_of_memLp hp1 hgφ hg).congr (Eventually.of_forall fun x ↦ by
    simp only [gradient, InnerProductSpace.toDual_symm_apply])

private lemma integrable_of_compact_C1_finite {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {τ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (τ.restrict Ω)]
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ1 : ContDiff ℝ 1 φ) (hφ2 : HasCompactSupport φ) :
    Integrable φ (τ.restrict Ω) := by
  obtain ⟨B, hB⟩ := hφ1.continuous.bounded_above_of_compact_support hφ2
  exact (integrable_const (max B 0)).mono' hφ1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hB x).trans (le_max_left _ _))

private lemma hasDivergenceRepOn_add {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩb : Bornology.IsBounded Ω)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (μ₁.restrict Ω)] [IsFiniteMeasure (μ₂.restrict Ω)]
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h₁ : HasDivergenceRepOn p Ω μ₁ f₁ g₁) (h₂ : HasDivergenceRepOn p Ω μ₂ f₂ g₂) :
    HasDivergenceRepOn p Ω (μ₁ + μ₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  rcases hasDivergenceRepOn_iff.mp h₁ with ⟨hf₁, hg₁, heq₁⟩
  rcases hasDivergenceRepOn_iff.mp h₂ with ⟨hf₂, hg₂, heq₂⟩
  refine hasDivergenceRepOn_iff.mpr ⟨hf₁.add hf₂, hg₁.add hg₂, fun φ hφ1 hφ2 hφ3 ↦ ?_⟩
  have h1 : ∫ x in Ω, (f₁ x + f₂ x) * φ x ∂volume =
      (∫ x in Ω, f₁ x * φ x ∂volume) + ∫ x in Ω, f₂ x * φ x ∂volume := by
    rw [← integral_add (integrable_mul_of_compact_C1 hf₁ hφ1 hφ2)
      (integrable_mul_of_compact_C1 hf₂ hφ1 hφ2)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ add_mul _ _ _)
  have h2 : ∫ x in Ω, (fderiv ℝ φ x) (g₁ x + g₂ x) ∂volume =
      (∫ x in Ω, (fderiv ℝ φ x) (g₁ x) ∂volume) + ∫ x in Ω, (fderiv ℝ φ x) (g₂ x) ∂volume := by
    rw [← integral_add (integrable_fderiv_of_compact_C1 hp1 hΩb hg₁ hφ1 hφ2)
      (integrable_fderiv_of_compact_C1 hp1 hΩb hg₂ hφ1 hφ2)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ map_add _ _ _)
  rw [Measure.restrict_add, integral_add_measure (integrable_of_compact_C1_finite hφ1 hφ2)
    (integrable_of_compact_C1_finite hφ1 hφ2), heq₁ φ hφ1 hφ2 hφ3, heq₂ φ hφ1 hφ2 hφ3, h1, h2]
  ring

private lemma hasDivergenceRepOn_finset_range {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩb : Bornology.IsBounded Ω)
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {g : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hfin : ∀ j, IsFiniteMeasure ((ν j).restrict Ω))
    (hrep : ∀ j, HasDivergenceRepOn p Ω (ν j) (f j) (g j)) (n : ℕ) :
    HasDivergenceRepOn p Ω (∑ j ∈ Finset.range n, ν j)
      (fun x ↦ ∑ j ∈ Finset.range n, f j x) (fun x ↦ ∑ j ∈ Finset.range n, g j x) := by
  have hg_lp : MemLp (fun x ↦ ∑ j ∈ Finset.range n, g j x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
    have hfun : (fun x ↦ ∑ j ∈ Finset.range n, g j x) = ∑ j ∈ Finset.range n, g j := by
      ext x; simp
    rw [hfun]
    exact memLp_finsetSum' _ fun j _ ↦ (hasDivergenceRepOn_iff.mp (hrep j)).2.1
  have hf_int : IntegrableOn (fun x ↦ ∑ j ∈ Finset.range n, f j x) Ω volume :=
    integrable_finsetSum (Finset.range n) fun j _ ↦ (hasDivergenceRepOn_iff.mp (hrep j)).1
  refine hasDivergenceRepOn_iff.mpr ⟨hf_int, hg_lp, fun φ hφ1 hφ2 hφ3 ↦ ?_⟩
  have hL : ∫ x in Ω, φ x ∂(∑ j ∈ Finset.range n, ν j) =
      ∑ j ∈ Finset.range n, ∫ x in Ω, φ x ∂(ν j) := by
    rw [measure_restrict_finset_sum, integral_finsetSum_measure fun j _ ↦ by
      have := hfin j; exact integrable_of_compact_C1_finite hφ1 hφ2]
  have hR1 : ∫ x in Ω, (∑ j ∈ Finset.range n, f j x) * φ x ∂volume =
      ∑ j ∈ Finset.range n, ∫ x in Ω, f j x * φ x ∂volume := by
    rw [← integral_finsetSum _ fun j _ ↦
      integrable_mul_of_compact_C1 (hasDivergenceRepOn_iff.mp (hrep j)).1 hφ1 hφ2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ Finset.sum_mul _ _ _)
  have hR2 : ∫ x in Ω, (fderiv ℝ φ x) (∑ j ∈ Finset.range n, g j x) ∂volume =
      ∑ j ∈ Finset.range n, ∫ x in Ω, (fderiv ℝ φ x) (g j x) ∂volume := by
    rw [← integral_finsetSum _ fun j _ ↦
      integrable_fderiv_of_compact_C1 hp1 hΩb (hasDivergenceRepOn_iff.mp (hrep j)).2.1 hφ1 hφ2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ map_sum _ _ _)
  rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (hasDivergenceRepOn_iff.mp (hrep j)).2.2 φ hφ1 hφ2 hφ3

private lemma tendsto_L1_tail_tsum {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf_int : ∀ j, IntegrableOn (f j) Ω volume)
    (hF_int : IntegrableOn (fun x ↦ ∑' j, f j x) Ω volume)
    (hsum : ∑' j, ∫⁻ x in Ω, ‖f j x‖ₑ ∂volume < ⊤) :
    Tendsto (fun n ↦ ∫ x in Ω, |(∑ j ∈ Finset.range n, f j x) - ∑' j, f j x| ∂volume)
      atTop (𝓝 0) := by
  let FLp : ℕ → Lp ℝ 1 (volume.restrict Ω) :=
    fun j ↦ (memLp_one_iff_integrable.mpr (hf_int j)).toLp (f j)
  have hFLp_sum : ∑' j, ‖FLp j‖ₑ ≠ ⊤ := by
    have heq : ∀ j, ‖FLp j‖ₑ = ∫⁻ x in Ω, ‖f j x‖ₑ ∂volume := fun j ↦ by
      rw [Lp.eNorm_toLp (memLp_one_iff_integrable.mpr (hf_int j)),
        eLpNorm_one_eq_lintegral_eNorm (hf_int j).aestronglyMeasurable]
    simpa only [heq] using hsum.ne
  have hFLp_ae : ⇑(∑' j, FLp j) =ᵐ[volume.restrict Ω] fun x ↦ ∑' j, f j x := by
    filter_upwards [Lp.coeFn_tsum hFLp_sum,
      ae_all_iff.mpr fun j ↦ (memLp_one_iff_integrable.mpr (hf_int j)).coeFn_toLp]
      with x hx1 hx2
    exact hx1.trans (tsum_congr fun j ↦ hx2 j)
  have hFLp_summ : Summable FLp := Summable.of_norm (by
    simpa only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] using
      ENNReal.summable_toReal hFLp_sum)
  have hnorm_eq : ∀ n, ‖(∑ j ∈ Finset.range n, FLp j) - ∑' j, FLp j‖ =
      ∫ x in Ω, |(∑ j ∈ Finset.range n, f j x) - ∑' j, f j x| ∂volume := fun n ↦ by
    have hsum_ae : ⇑(∑ j ∈ Finset.range n, FLp j) =ᵐ[volume.restrict Ω]
        fun x ↦ ∑ j ∈ Finset.range n, f j x := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.range n) FLp,
        ae_all_iff.mpr fun j ↦ (memLp_one_iff_integrable.mpr (hf_int j)).coeFn_toLp]
        with x hx1 hx2
      rw [hx1, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hx2 j
    have hdiff_ae : ⇑((∑ j ∈ Finset.range n, FLp j) - ∑' j, FLp j) =ᵐ[volume.restrict Ω]
        fun x ↦ (∑ j ∈ Finset.range n, f j x) - ∑' j, f j x := by
      filter_upwards [Lp.coeFn_sub (∑ j ∈ Finset.range n, FLp j) (∑' j, FLp j),
        hsum_ae, hFLp_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hdiff_int : Integrable (fun x ↦ (∑ j ∈ Finset.range n, f j x) - ∑' j, f j x)
        (volume.restrict Ω) :=
      (integrable_finsetSum (Finset.range n) fun j _ ↦ hf_int j).sub hF_int
    rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae,
      eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
  have h0 : Tendsto (fun n ↦ ‖(∑ j ∈ Finset.range n, FLp j) - ∑' j, FLp j‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using
      tendsto_iff_dist_tendsto_zero.mp hFLp_summ.hasSum.tendsto_sum_nat
  simpa only [hnorm_eq] using h0

private lemma tendsto_Lp_tail_tsum {Ω : Set (EuclideanSpace ℝ (Fin N))} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {g : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg_lp : ∀ j, MemLp (g j) q (volume.restrict Ω))
    (hsum : ∑' j, eLpNorm (g j) q (volume.restrict Ω) < ⊤) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ (∑ j ∈ Finset.range n, g j x) - ∑' j, g j x)
      q (volume.restrict Ω)) atTop (𝓝 0) := by
  let GLp : ℕ → Lp (EuclideanSpace ℝ (Fin N)) q (volume.restrict Ω) :=
    fun j ↦ (hg_lp j).toLp (g j)
  have hGLp_sum : ∑' j, ‖GLp j‖ₑ ≠ ⊤ := by
    have heq : ∀ j, ‖GLp j‖ₑ = eLpNorm (g j) q (volume.restrict Ω) :=
      fun j ↦ Lp.eNorm_toLp (hg_lp j)
    simpa only [heq] using hsum.ne
  have hGLp_ae : ⇑(∑' j, GLp j) =ᵐ[volume.restrict Ω] fun x ↦ ∑' j, g j x := by
    filter_upwards [Lp.coeFn_tsum hGLp_sum, ae_all_iff.mpr fun j ↦ (hg_lp j).coeFn_toLp]
      with x hx1 hx2
    exact hx1.trans (tsum_congr fun j ↦ hx2 j)
  have hGLp_summ : Summable GLp := Summable.of_norm (by
    simpa only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] using
      ENNReal.summable_toReal hGLp_sum)
  have heq : ∀ n, eLpNorm (fun x ↦ (∑ j ∈ Finset.range n, g j x) - ∑' j, g j x)
      q (volume.restrict Ω) = ‖(∑ j ∈ Finset.range n, GLp j) - ∑' j, GLp j‖ₑ := fun n ↦ by
    have hsum_ae : ⇑(∑ j ∈ Finset.range n, GLp j) =ᵐ[volume.restrict Ω]
        fun x ↦ ∑ j ∈ Finset.range n, g j x := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.range n) GLp,
        ae_all_iff.mpr fun j ↦ (hg_lp j).coeFn_toLp] with x hx1 hx2
      rw [hx1, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hx2 j
    have hdiff_ae : ⇑((∑ j ∈ Finset.range n, GLp j) - ∑' j, GLp j) =ᵐ[volume.restrict Ω]
        fun x ↦ (∑ j ∈ Finset.range n, g j x) - ∑' j, g j x := by
      filter_upwards [Lp.coeFn_sub (∑ j ∈ Finset.range n, GLp j) (∑' j, GLp j),
        hsum_ae, hGLp_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← eLpNorm_congr_ae hdiff_ae, Lp.eNorm_def]
  simp_rw [heq]
  have h0 : Tendsto (fun n ↦ ‖(∑ j ∈ Finset.range n, GLp j) - ∑' j, GLp j‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using
      tendsto_iff_dist_tendsto_zero.mp hGLp_summ.hasSum.tendsto_sum_nat
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal ‖(∑ j ∈ Finset.range n, GLp j) - ∑' j, GLp j‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  simpa only [ofReal_norm] using h1

private lemma tendstoNarrowOn_withDensity_add {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {E h : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {μs δs : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (μs.restrict Ω)] [IsFiniteMeasure (δs.restrict Ω)]
    (hE_nn : ∀ n x, 0 ≤ E n x) (hE_int : ∀ n, IntegrableOn (E n) Ω volume)
    (hh_nn : ∀ n x, 0 ≤ h n x) (hh_int : ∀ n, IntegrableOn (h n) Ω volume)
    (hE_nar : TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (E n x))).restrict Ω) μs)
    (hh_nar : TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (h n x))).restrict Ω) δs) :
    TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (E n x + h n x))).restrict Ω)
      (μs + δs) := by
  refine tendstoNarrowOn_iff.mpr fun ψ hψ ⟨B0, hψ_b0⟩ ↦ ?_
  set B := max B0 0
  have hψ_b : ∀ x, |ψ x| ≤ B := fun x ↦ (hψ_b0 x).trans (le_max_left _ _)
  have hrew : ∀ n, ∫ x in Ω, ψ x ∂((volume.withDensity
      (fun x ↦ ENNReal.ofReal (E n x + h n x))).restrict Ω) =
      (∫ x in Ω, ψ x ∂((volume.withDensity (fun x ↦ ENNReal.ofReal (E n x))).restrict Ω)) +
      ∫ x in Ω, ψ x ∂((volume.withDensity (fun x ↦ ENNReal.ofReal (h n x))).restrict Ω) :=
    fun n ↦ by
      rw [Measure.restrict_restrict hΩ.measurableSet, inter_self,
        Measure.restrict_restrict hΩ.measurableSet, inter_self,
        Measure.restrict_restrict hΩ.measurableSet, inter_self,
        restrict_withDensity hΩ.measurableSet, restrict_withDensity hΩ.measurableSet,
        restrict_withDensity hΩ.measurableSet,
        integral_withDensity_ofReal_eq (fun x ↦ add_nonneg (hE_nn n x) (hh_nn n x))
          ((hE_int n).add (hh_int n)).aestronglyMeasurable.aemeasurable,
        integral_withDensity_ofReal_eq (hE_nn n) (hE_int n).aestronglyMeasurable.aemeasurable,
        integral_withDensity_ofReal_eq (hh_nn n) (hh_int n).aestronglyMeasurable.aemeasurable]
      have h1 : Integrable (fun x ↦ E n x * ψ x) (volume.restrict Ω) :=
        ((hE_int n).const_mul B).mono' ((hE_int n).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE_nn n x), mul_comm B]
            exact mul_le_mul_of_nonneg_left (hψ_b x) (hE_nn n x))
      have h2 : Integrable (fun x ↦ h n x * ψ x) (volume.restrict Ω) :=
        ((hh_int n).const_mul B).mono' ((hh_int n).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn n x), mul_comm B]
            exact mul_le_mul_of_nonneg_left (hψ_b x) (hh_nn n x))
      rw [← integral_add h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ add_mul _ _ _)
  simp_rw [hrew]
  have hψ_i : ∀ (τ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure (τ.restrict Ω)],
      Integrable ψ (τ.restrict Ω) := fun τ _ ↦
    (integrable_const B).mono' hψ.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_b x)
  rw [Measure.restrict_add, integral_add_measure (hψ_i μs) (hψ_i δs)]
  exact (tendstoNarrowOn_iff.mp hE_nar ψ hψ ⟨B, hψ_b⟩).add
    (tendstoNarrowOn_iff.mp hh_nar ψ hψ ⟨B, hψ_b⟩)

private lemma integrable_of_bounded_hasWeakDirichletGrad {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {C : ℝ} (hφ_b : ∀ x, |φ x| ≤ C)
    (τ : Measure (EuclideanSpace ℝ (Fin N))) (hτf : IsFiniteMeasure (τ.restrict Ω))
    (hτd : IsPCapDiffuseOn p Ω τ) :
    Integrable φ (τ.restrict Ω) := by
  rcases hasWeakDirichletGrad_iff.mp hφ with ⟨_, _, _, _, φSeq, hφr, _, _, hqe⟩
  have hφm : AEStronglyMeasurable φ (τ.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j ↦ (hφr j).1.continuous.aestronglyMeasurable) (hqe τ hτf hτd)
  exact (integrable_const C).mono' hφm
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_b x)

private lemma integral_mul_add_eq {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {E hδ φ : EuclideanSpace ℝ (Fin N) → ℝ} {C : ℝ}
    (hE_nn : ∀ x, 0 ≤ E x) (hE_int : IntegrableOn E Ω volume)
    (hhδ_nn : ∀ x, 0 ≤ hδ x) (hhδ_int : IntegrableOn hδ Ω volume)
    (hφ_m : AEStronglyMeasurable φ (volume.restrict Ω)) (hφ_b : ∀ x, |φ x| ≤ C) :
    ∫ x in Ω, (E x + hδ x) * φ x ∂volume =
      (∫ x in Ω, E x * φ x ∂volume) + ∫ x in Ω, hδ x * φ x ∂volume := by
  have h1 : Integrable (fun x ↦ E x * φ x) (volume.restrict Ω) :=
    (hE_int.const_mul C).mono' (hE_int.aestronglyMeasurable.mul hφ_m)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE_nn x), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hφ_b x) (hE_nn x))
  have h2 : Integrable (fun x ↦ hδ x * φ x) (volume.restrict Ω) :=
    (hhδ_int.const_mul C).mono' (hhδ_int.aestronglyMeasurable.mul hφ_m)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hhδ_nn x), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hφ_b x) (hhδ_nn x))
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ add_mul _ _ _)

private lemma integral_sub_rampPos_withDensity_eq {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_meas : Measurable u)
    {M k : ℝ} (hM : 0 < M) (hk : 0 < k)
    {μ₀ μ₀n : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ₀n_eq : μ₀n = μ₀.withDensity fun x ↦ ENNReal.ofReal (1 - rampPos M (symmTruncEReal k (u x))))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ x in Ω, φ x ∂μ₀n = ∫ x in Ω, (1 - rampPos M (symmTruncEReal k (u x))) * φ x ∂μ₀ := by
  have hrp := rampPos_props hM
  have hm : Measurable (fun x ↦ 1 - rampPos M (symmTruncEReal k (u x))) :=
    (continuous_const.sub hrp.1.continuous).comp
      (continuous_symmTruncEReal hk.le) |>.measurable.comp hu_meas
  rw [hμ₀n_eq, restrict_withDensity hΩ.measurableSet,
    integral_withDensity_ofReal_eq (fun _ ↦ sub_nonneg.mpr (hrp.2.1 _).2) hm.aemeasurable]

private lemma pLaplacePairing_toW1p0_eq {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {v : W1p volume U (ENNReal.ofReal p)} {φW : W1p0 volume U (ENNReal.ofReal p)}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφW_grad :
      ⇑(W1p.gradient (φW : W1p volume U (ENNReal.ofReal p))) =ᵐ[volume.restrict (U : Set _)]
        gradPhi) :
    pLaplacePairing v (φW : W1p volume U (ENNReal.ofReal p)) =
      ∫ x in (U : Set _), ⟪pLaplaceVec p (W1p.gradient v x), gradPhi x⟫_ℝ ∂volume := by
  rw [pLaplacePairing_def, ENNReal.toReal_ofReal (zero_lt_one.trans hp1).le]
  exact integral_congr_ae (hφW_grad.mono fun _ hx ↦ by simp only [hx])

private lemma pLaplacePairing_wW_eq {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_meas : Measurable u)
    {M k : ℝ} (hM : 0 < M) (hk : 0 < k)
    {μ₀ μ₀n : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ₀n_eq : μ₀n = μ₀.withDensity fun x ↦ ENNReal.ofReal (1 - rampPos M (symmTruncEReal k (u x))))
    {E gradW : EuclideanSpace ℝ (Fin N) → _}
    {wW φW : W1p0 volume U (ENNReal.ofReal p)}
    (hwW_grad :
      ⇑(W1p.gradient (wW : W1p volume U (ENNReal.ofReal p))) =ᵐ[volume.restrict (U : Set _)]
        gradW)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p (U : Set _) φ gradPhi) {C : ℝ} (hφ_b : ∀ x, |φ x| ≤ C)
    (hφW_grad :
      ⇑(W1p.gradient (φW : W1p volume U (ENNReal.ofReal p))) =ᵐ[volume.restrict (U : Set _)]
        gradPhi)
    (hw_weak : ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPsi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p (U : Set _) ψ gradPsi → (∃ B : ℝ, ∀ x, |ψ x| ≤ B) →
      ∫ x in (U : Set _), ⟪pLaplaceVec p (gradW x), gradPsi x⟫_ℝ ∂volume =
        (∫ x in (U : Set _), (1 - rampPos M (symmTruncEReal k (u x))) * ψ x ∂μ₀) +
        ∫ x in (U : Set _), E x * ψ x ∂volume) :
    pLaplacePairing (wW : W1p volume U (ENNReal.ofReal p)) (φW : W1p volume U (ENNReal.ofReal p)) =
      (∫ x in (U : Set _), φ x ∂μ₀n) + ∫ x in (U : Set _), E x * φ x ∂volume := by
  have h1 : pLaplacePairing (wW : W1p volume U (ENNReal.ofReal p))
        (φW : W1p volume U (ENNReal.ofReal p)) =
      ∫ x in (U : Set _), ⟪pLaplaceVec p (gradW x), gradPhi x⟫_ℝ ∂volume := by
    rw [pLaplacePairing_def, ENNReal.toReal_ofReal (zero_lt_one.trans hp1).le]
    refine integral_congr_ae ?_
    filter_upwards [hwW_grad, hφW_grad] with x hx1 hx2
    rw [hx1, hx2]
  rw [h1, hw_weak φ gradPhi hφ ⟨C, hφ_b⟩,
    integral_sub_rampPos_withDensity_eq U.isOpen hu_meas hM hk hμ₀n_eq φ]

private lemma strongDual_diffuse_pairing_eq {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {νδ_sum : Measure (EuclideanSpace ℝ (Fin N))}
    (hνδ_fin : IsFiniteMeasure (νδ_sum.restrict (U : Set _)))
    (hνδ_diff : IsPCapDiffuseOn p (U : Set _) νδ_sum)
    {fδ_sum : EuclideanSpace ℝ (Fin N) → ℝ}
    {gδ_sum : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hνδ_rep' : HasDivergenceRepOn p (U : Set _) νδ_sum fδ_sum gδ_sum)
    {Lδ : StrongDual ℝ (W1p0 volume U (ENNReal.ofReal p))}
    (hLδ : ∀ φ : W1p0 volume U (ENNReal.ofReal p),
      Lδ φ = (∫ x in (U : Set _),
          fδ_sum x * W1p.value (φ : W1p volume U (ENNReal.ofReal p)) x ∂volume) +
        ∫ x in (U : Set _),
          ⟪W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) x, gδ_sum x⟫_ℝ ∂volume)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p (U : Set _) φ gradPhi) {C : ℝ} (hC : 0 ≤ C)
    (hφ_b : ∀ x, |φ x| ≤ C) {φW : W1p0 volume U (ENNReal.ofReal p)}
    (hφW_val : ⇑(W1p.value (φW : W1p volume U (ENNReal.ofReal p))) =ᵐ[volume.restrict (U : Set _)]
      φ)
    (hφW_grad :
      ⇑(W1p.gradient (φW : W1p volume U (ENNReal.ofReal p))) =ᵐ[volume.restrict (U : Set _)]
        gradPhi) :
    Lδ φW = ∫ x in (U : Set _), φ x ∂νδ_sum := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsd : IsSignedCapacityDecomp p (U : Set (EuclideanSpace ℝ (Fin N)))
      νδ_sum 0 0 0 fδ_sum gδ_sum :=
    ((isCapacityDecomp_iff (μ := νδ_sum)).mpr ⟨by simp, hνδ_fin,
      by rw [Measure.restrict_zero]; infer_instance, hνδ_diff,
      hνδ_rep', isPCapConcentratedOn_zero hp0 (U : Set (EuclideanSpace ℝ (Fin N)))⟩).toSigned hp0
  have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp1 hsd hφ hC hφ_b
  simp only [Measure.restrict_zero, integral_zero_measure, sub_zero] at hpair
  rw [hLδ φW, hpair]
  congr 1
  · exact integral_congr_ae (hφW_val.mono fun _ hx ↦ by simp only [hx])
  · exact integral_congr_ae (hφW_grad.mono fun _ hx ↦ by simp only [hx])

private lemma strongDual_density_eq {pE : ℝ≥0∞} [Fact (1 ≤ pE)]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {hδ : EuclideanSpace ℝ (Fin N) → ℝ}
    {Lh : StrongDual ℝ (W1p0 volume U pE)}
    (hLh : ∀ φ : W1p0 volume U pE,
      Lh φ = (∫ x in (U : Set _), hδ x * W1p.value (φ : W1p volume U pE) x ∂volume) +
        ∫ x in (U : Set _), ⟪W1p.gradient (φ : W1p volume U pE) x, 0⟫_ℝ ∂volume)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {φW : W1p0 volume U pE}
    (hφW_val : ⇑(W1p.value (φW : W1p volume U pE)) =ᵐ[volume.restrict (U : Set _)] φ) :
    Lh φW = ∫ x in (U : Set _), hδ x * φ x ∂volume := by
  rw [hLh φW]; simp only [inner_zero_right, integral_zero, add_zero]
  exact integral_congr_ae (hφW_val.mono fun _ hx ↦ by simp only [hx])

private lemma monotoneApprox_hv_wdg_eq {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin N))))
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_meas : Measurable u)
    {M k : ℝ} (hM : 0 < M) (hk : 0 < k)
    {μ₀ νδ_sum μ₀n : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ₀n_eq : μ₀n = μ₀.withDensity fun x ↦ ENNReal.ofReal (1 - rampPos M (symmTruncEReal k (u x))))
    (hμ₀n_fin : IsFiniteMeasure (μ₀n.restrict (U : Set _)))
    (hμ₀n_diff : IsPCapDiffuseOn p (U : Set _) μ₀n)
    (hνδ_fin : IsFiniteMeasure (νδ_sum.restrict (U : Set _)))
    (hνδ_diff : IsPCapDiffuseOn p (U : Set _) νδ_sum)
    {fδ_sum : EuclideanSpace ℝ (Fin N) → ℝ}
    {gδ_sum : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hνδ_rep' : HasDivergenceRepOn p (U : Set _) νδ_sum fδ_sum gδ_sum)
    {E hδ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hE_nn : ∀ x, 0 ≤ E x) (hE_int : IntegrableOn E (U : Set _) volume)
    (hhδ_nn : ∀ x, 0 ≤ hδ x) (hhδ_int : IntegrableOn hδ (U : Set _) volume)
    {gradW : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {wW : W1p0 volume U (ENNReal.ofReal p)}
    (hwW_grad :
      ⇑(W1p.gradient (wW : W1p volume U (ENNReal.ofReal p))) =ᵐ[volume.restrict (U : Set _)]
        gradW)
    (hw_weak : ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p (U : Set _) φ gradPhi → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      ∫ x in (U : Set _), ⟪pLaplaceVec p (gradW x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in (U : Set _), (1 - rampPos M (symmTruncEReal k (u x))) * φ x ∂μ₀) +
        ∫ x in (U : Set _), E x * φ x ∂volume)
    {Lδ Lh : StrongDual ℝ (W1p0 volume U (ENNReal.ofReal p))}
    (hLδ : ∀ φ : W1p0 volume U (ENNReal.ofReal p),
      Lδ φ = (∫ x in (U : Set _),
          fδ_sum x * W1p.value (φ : W1p volume U (ENNReal.ofReal p)) x ∂volume) +
        ∫ x in (U : Set _),
          ⟪W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) x, gδ_sum x⟫_ℝ ∂volume)
    (hLh : ∀ φ : W1p0 volume U (ENNReal.ofReal p),
      Lh φ = (∫ x in (U : Set _),
          hδ x * W1p.value (φ : W1p volume U (ENNReal.ofReal p)) x ∂volume) +
        ∫ x in (U : Set _),
          ⟪W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) x, 0⟫_ℝ ∂volume)
    {v : W1p volume U (ENNReal.ofReal p)}
    (hv_eq : ∀ φ : W1p0 volume U (ENNReal.ofReal p),
      pLaplacePairing v (φ : W1p volume U (ENNReal.ofReal p)) =
        pLaplacePairing (wW : W1p volume U (ENNReal.ofReal p))
          (φ : W1p volume U (ENNReal.ofReal p)) + Lδ φ + Lh φ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p (U : Set _) φ gradPhi) (hφ_b0 : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ x in (U : Set _), ⟪pLaplaceVec p (W1p.gradient v x), gradPhi x⟫_ℝ ∂volume =
      (∫ x in (U : Set _), φ x ∂(μ₀n + νδ_sum)) +
      ∫ x in (U : Set _), (E x + hδ x) * φ x ∂volume := by
  rcases hφ_b0 with ⟨C0, hC0⟩
  let C : ℝ := max C0 0
  have hφ_b : ∀ x, |φ x| ≤ C := fun x ↦ (hC0 x).trans (le_max_left _ _)
  obtain ⟨φW, hφW_val, hφW_grad⟩ := toW1p0_of_hasWeakDirichletGrad hp1 U.isOpen hΩb hφ
  have hsol_eq := hv_eq φW
  have hLHS := pLaplacePairing_toW1p0_eq hp1 hφW_grad (v := v)
  have hLw_eq := pLaplacePairing_wW_eq hp1 hu_meas hM hk hμ₀n_eq hwW_grad hφ hφ_b hφW_grad hw_weak
  have hLδ_eq := strongDual_diffuse_pairing_eq hp1 hνδ_fin hνδ_diff hνδ_rep' hLδ hφ
    (le_max_right C0 0) hφ_b hφW_val hφW_grad
  have hLh_eq := strongDual_density_eq hLh hφW_val
  have hμ_sum : ∫ x in (U : Set _), φ x ∂(μ₀n + νδ_sum) =
      (∫ x in (U : Set _), φ x ∂μ₀n) + ∫ x in (U : Set _), φ x ∂νδ_sum := by
    rw [Measure.restrict_add, integral_add_measure
      (integrable_of_bounded_hasWeakDirichletGrad hφ hφ_b μ₀n hμ₀n_fin hμ₀n_diff)
      (integrable_of_bounded_hasWeakDirichletGrad hφ hφ_b νδ_sum hνδ_fin hνδ_diff)]
  have hs_sum : ∫ x in (U : Set _), (E x + hδ x) * φ x ∂volume =
      (∫ x in (U : Set _), E x * φ x ∂volume) + ∫ x in (U : Set _), hδ x * φ x ∂volume :=
    integral_mul_add_eq hE_nn hE_int hhδ_nn hhδ_int
      (hasWeakDirichletGrad_iff.mp hφ).2.1.aestronglyMeasurable hφ_b
  let a : ℝ := ∫ x in (U : Set _), φ x ∂μ₀n
  let b : ℝ := ∫ x in (U : Set _), E x * φ x ∂volume
  let c : ℝ := ∫ x in (U : Set _), φ x ∂νδ_sum
  let d : ℝ := ∫ x in (U : Set _), hδ x * φ x ∂volume
  have hLHS' : ∫ x in (U : Set _), ⟪pLaplaceVec p (W1p.gradient v x), gradPhi x⟫_ℝ ∂volume =
      pLaplacePairing v (φW : W1p volume U (ENNReal.ofReal p)) := hLHS.symm
  have hLw' : pLaplacePairing (wW : W1p volume U (ENNReal.ofReal p))
      (φW : W1p volume U (ENNReal.ofReal p)) = a + b := hLw_eq
  have hLδ' : Lδ φW = c := hLδ_eq
  have hLh' : Lh φW = d := hLh_eq
  rw [hLHS', hsol_eq, hLw', hLδ', hLh', hμ_sum, hs_sum]
  change (a + b) + c + d = (a + c) + (b + d)
  rw [add_assoc (a + b) c d, add_add_add_comm]

private lemma monotoneApprox_hv_pair_eq [NeZero N] {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin N))))
    {v : W1p volume U (ENNReal.ofReal p)}
    {μ₀n : Measure (EuclideanSpace ℝ (Fin N))} {sn : EuclideanSpace ℝ (Fin N) → ℝ}
    (hwdg_eq : ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p (U : Set _) φ gradPhi → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      ∫ x in (U : Set _), ⟪pLaplaceVec p (W1p.gradient v x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in (U : Set _), φ x ∂μ₀n) + ∫ x in (U : Set _), sn x * φ x ∂volume)
    (φ : W1p0 volume U (ENNReal.ofReal p))
    (hC0 : ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (U : Set _)),
      |W1p.value (φ : W1p volume U (ENNReal.ofReal p)) x| ≤ C) :
    ∃ φRep : EuclideanSpace ℝ (Fin N) → ℝ,
      φRep =ᵐ[volume.restrict (U : Set _)]
        (W1p.value (φ : W1p volume U (ENNReal.ofReal p)) : EuclideanSpace ℝ (Fin N) → ℝ) ∧
      HasWeakDirichletGrad p (U : Set _) φRep
        ((U : Set _).indicator (W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) ∧
      pLaplacePairing v (φ : W1p volume U (ENNReal.ofReal p)) =
        (∫ x in (U : Set _), φRep x ∂μ₀n) + ∫ x in (U : Set _), sn x * φRep x ∂volume := by
  rcases hC0 with ⟨C0, hC0⟩
  let C : ℝ := max C0 0
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp1).le
  obtain ⟨φ₀, _, hφ₀_ae, hφ₀_wdg⟩ := exists_hasWeakDirichletGrad_of_w1p0 hp1 U.isOpen hΩb φ
  let φRep : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTrunc C (φ₀ x)
  have hφRep_ae : φRep =ᵐ[volume.restrict (U : Set _)]
      (W1p.value (φ : W1p volume U (ENNReal.ofReal p)) : EuclideanSpace ℝ (Fin N) → ℝ) := by
    filter_upwards [hφ₀_ae, hC0] with x hx hb
    have hle : |φ₀ x| ≤ C := hx ▸ hb.trans (le_max_left _ _)
    dsimp only [φRep]
    rw [symmTrunc_def, min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1, hx]
  have hφRep_wdg0 := hφ₀_wdg.comp_symmTrunc hp1 U.isOpen hΩb (le_max_right C0 0)
  have hgrad_ae := (ae_eq_of_ae_eq hp1 U.isOpen hΩb hφRep_wdg0 hφ₀_wdg
    (hφRep_ae.trans hφ₀_ae.symm)).1
  have hgrad_ae' := hgrad_ae.trans (indicator_ae_eq_restrict U.isOpen.measurableSet _)
  have hφRep_wdg : HasWeakDirichletGrad p (U : Set _) φRep
      ((U : Set _).indicator (W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) :=
    hφRep_wdg0.congr_grad hp1 U.isOpen hgrad_ae'
  have heq := hwdg_eq φRep _ hφRep_wdg ⟨C, fun x ↦ abs_symmTrunc_le (le_max_right C0 0) _⟩
  refine ⟨φRep, hφRep_ae, hφRep_wdg, ?_⟩
  rw [pLaplacePairing_def, hp_toReal, ← heq]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxΩ
  change ⟪pLaplaceVec p (W1p.gradient v x),
      W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) x⟫_ℝ =
    ⟪pLaplaceVec p (W1p.gradient v x),
      (U : Set _).indicator (W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x⟫_ℝ
  rw [indicator_of_mem hxΩ]

private lemma monotoneApprox_rho_mass_tendsto_zero
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (μ₀.restrict Ω)]
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_meas : Measurable u)
    (hu_fin_μ0 : ∀ᵐ x ∂(μ₀.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ((μ₀.withDensity fun x ↦ ENNReal.ofReal
      (rampPos ((n : ℝ) + 1) (symmTruncEReal (2 * ((n : ℝ) + 1) + 1) (u x)))) Ω).toReal)
      atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let k : ℕ → ℝ := fun n ↦ 2 * M n + 1
  have hM_pos : ∀ n, 0 < M n := fun n ↦ by dsimp only [M]; positivity
  have hk_pos : ∀ n, 0 < k n := fun n ↦ by dsimp only [k]; linarith [hM_pos n]
  have hrp := fun n ↦ rampPos_props (hM_pos n)
  have hrew : ∀ n, ((μ₀.withDensity fun x ↦ ENNReal.ofReal
      (rampPos (M n) (symmTruncEReal (k n) (u x)))) Ω).toReal =
      ∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) ∂μ₀ := fun n ↦ by
    have hm : Measurable (fun x ↦ rampPos (M n) (symmTruncEReal (k n) (u x))) :=
      ((hrp n).1.continuous.comp (continuous_symmTruncEReal (hk_pos n).le)).measurable.comp hu_meas
    have h1 : ((μ₀.withDensity fun x ↦ ENNReal.ofReal
        (rampPos (M n) (symmTruncEReal (k n) (u x)))) Ω).toReal =
        ∫ x in Ω, (1 : ℝ) ∂(μ₀.withDensity fun x ↦ ENNReal.ofReal
          (rampPos (M n) (symmTruncEReal (k n) (u x)))) := by
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [h1, restrict_withDensity hΩ.measurableSet,
      integral_withDensity_ofReal_eq (fun _ ↦ ((hrp n).2.1 _).1) hm.aemeasurable]
    simp only [mul_one]
  simp_rw [show (fun n : ℕ ↦ ((μ₀.withDensity fun x ↦ ENNReal.ofReal
      (rampPos ((n : ℝ) + 1) (symmTruncEReal (2 * ((n : ℝ) + 1) + 1) (u x)))) Ω).toReal) =
      fun n ↦ ∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) ∂μ₀ from funext hrew]
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun n x ↦ rampPos (M n) (symmTruncEReal (k n) (u x))) (f := fun _ ↦ (0 : ℝ))
    (fun _ ↦ (1 : ℝ))
    (fun n ↦
      (((hrp n).1.continuous.comp (continuous_symmTruncEReal (hk_pos n).le)).measurable.comp
        hu_meas).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg ((hrp n).2.1 _).1]; exact ((hrp n).2.1 _).2)
    ((tendsto_rampPos_trunc_zero_ae hu_fin_μ0).mono fun x hx ↦
      tendsto_const_nhds.congr' (hx.mono fun n hn ↦ by dsimp only [M, k]; exact hn.symm))
  simpa only [integral_zero] using hlim

private lemma monotoneApprox_capacityDecomp_add {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ ν μ₀ μs δ₀ δs : Measure (EuclideanSpace ℝ (Fin N))}
    (hν : ν Ω < ⊤) (hμν : μ.restrict Ω ≤ ν.restrict Ω)
    (hμ_decomp : μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω)
    (hμ₀_fin : IsFiniteMeasure (μ₀.restrict Ω)) (hμs_fin : IsFiniteMeasure (μs.restrict Ω))
    (hμ₀_diff : IsPCapDiffuseOn p Ω μ₀) (hμs_conc : IsPCapConcentratedOn p Ω μs)
    {fμ Fδ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gμ Gδ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hrep_μ₀ : HasDivergenceRepOn p Ω μ₀ fμ gμ)
    (hFδ_rep : HasDivergenceRepOn p Ω δ₀ Fδ Gδ)
    (hδ_split : (ν.restrict Ω - μ.restrict Ω).restrict Ω = δ₀.restrict Ω + δs.restrict Ω)
    (hδ₀_fin : IsFiniteMeasure (δ₀.restrict Ω)) (hδs_fin : IsFiniteMeasure (δs.restrict Ω))
    (hδ₀_diff : IsPCapDiffuseOn p Ω δ₀) (hδs_conc : IsPCapConcentratedOn p Ω δs) :
    IsCapacityDecomp p Ω ν (μ₀ + δ₀) (μs + δs) (fun x ↦ fμ x + Fδ x) (fun x ↦ gμ x + Gδ x) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let δ : Measure (EuclideanSpace ℝ (Fin N)) := ν.restrict Ω - μ.restrict Ω
  have hsplit : ν.restrict Ω = (μ₀ + δ₀).restrict Ω + (μs + δs).restrict Ω := by
    have : IsFiniteMeasure (μ.restrict Ω) := by rw [hμ_decomp]; infer_instance
    have hμ_add_δ : μ.restrict Ω + δ = ν.restrict Ω := by
      rw [add_comm]; exact Measure.sub_add_cancel_of_le hμν
    have hδ_res : δ.restrict Ω = δ := by
      have : IsFiniteMeasure (ν.restrict Ω) := ⟨by simpa [Measure.restrict_apply_univ] using hν⟩
      refine Measure.ext fun A hAm ↦ ?_
      rw [Measure.restrict_apply hAm, Measure.sub_apply (hAm.inter hΩ.measurableSet) hμν,
        Measure.sub_apply hAm hμν, ← Measure.restrict_apply hAm, ← Measure.restrict_apply hAm,
        Measure.restrict_restrict hΩ.measurableSet, inter_self,
        Measure.restrict_restrict hΩ.measurableSet, inter_self]
    rw [← hμ_add_δ, hμ_decomp, ← hδ_res, hδ_split, Measure.restrict_add, Measure.restrict_add]
    abel
  have hν₀_fin : IsFiniteMeasure ((μ₀ + δ₀).restrict Ω) := by
    rw [Measure.restrict_add]; infer_instance
  have hνs_fin : IsFiniteMeasure ((μs + δs).restrict Ω) := by
    rw [Measure.restrict_add]; infer_instance
  exact isCapacityDecomp_iff.mpr ⟨hsplit, hν₀_fin, hνs_fin,
    isPCapDiffuseOn_add hμ₀_diff hδ₀_diff,
    hasDivergenceRepOn_add hp1 hΩb hrep_μ₀ hFδ_rep,
    isPCapConcentratedOn_add hp0 hμs_conc hδs_conc⟩

private lemma monotoneApprox_hasDivergenceRepOn_seq {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩb : Bornology.IsBounded Ω)
    {μ₀ μ₀n ρn νδ_sum : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (μ₀.restrict Ω)] [IsFiniteMeasure (νδ_sum.restrict Ω)]
    (hμ₀n_add_ρn : μ₀n.restrict Ω + ρn.restrict Ω = μ₀.restrict Ω)
    (hμ₀n_le : μ₀n.restrict Ω ≤ μ₀.restrict Ω) (hρn_le : ρn.restrict Ω ≤ μ₀.restrict Ω)
    {fμ fρ fδ_sum : EuclideanSpace ℝ (Fin N) → ℝ}
    {gμ gρ gδ_sum : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hrep_μ₀ : HasDivergenceRepOn p Ω μ₀ fμ gμ)
    (hρ_rep : HasDivergenceRepOn p Ω ρn fρ gρ)
    (hfρ_int : IntegrableOn fρ Ω volume)
    (hνδ_rep : HasDivergenceRepOn p Ω νδ_sum fδ_sum gδ_sum) :
    HasDivergenceRepOn p Ω (μ₀n + νδ_sum)
      (fun x ↦ fμ x - fρ x + fδ_sum x) (fun x ↦ gμ x - gρ x + gδ_sum x) := by
  have hμ₀n_fin : IsFiniteMeasure (μ₀n.restrict Ω) := isFiniteMeasure_of_le (μ₀.restrict Ω) hμ₀n_le
  have hρn_fin : IsFiniteMeasure (ρn.restrict Ω) := isFiniteMeasure_of_le (μ₀.restrict Ω) hρn_le
  have hμ₀n_rep : HasDivergenceRepOn p Ω μ₀n (fun x ↦ fμ x - fρ x) (fun x ↦ gμ x - gρ x) := by
    rcases hasDivergenceRepOn_iff.mp hrep_μ₀ with ⟨hfμ_i, hgμ_lp, hμ₀_eq⟩
    rcases hasDivergenceRepOn_iff.mp hρ_rep with ⟨_, hgρ_lp, hρ_eq⟩
    refine hasDivergenceRepOn_iff.mpr ⟨hfμ_i.sub hfρ_int, hgμ_lp.sub hgρ_lp,
      fun φ hφ1 hφ2 hφ3 ↦ ?_⟩
    have hμ₀n_int : ∫ x in Ω, φ x ∂μ₀n = (∫ x in Ω, φ x ∂μ₀) - ∫ x in Ω, φ x ∂ρn := by
      have hadd := integral_add_measure
        (integrable_of_compact_C1_finite (Ω := Ω) (τ := μ₀n) hφ1 hφ2)
        (integrable_of_compact_C1_finite (Ω := Ω) (τ := ρn) hφ1 hφ2)
      rw [hμ₀n_add_ρn] at hadd; linarith
    have h1 : ∫ x in Ω, (fμ x - fρ x) * φ x ∂volume =
        (∫ x in Ω, fμ x * φ x ∂volume) - ∫ x in Ω, fρ x * φ x ∂volume := by
      rw [← integral_sub (integrable_mul_of_compact_C1 hfμ_i hφ1 hφ2)
        (integrable_mul_of_compact_C1 hfρ_int hφ1 hφ2)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ sub_mul _ _ _)
    have h2 : ∫ x in Ω, (fderiv ℝ φ x) (gμ x - gρ x) ∂volume =
        (∫ x in Ω, (fderiv ℝ φ x) (gμ x) ∂volume) -
        ∫ x in Ω, (fderiv ℝ φ x) (gρ x) ∂volume := by
      rw [← integral_sub (integrable_fderiv_of_compact_C1 hp1 hΩb hgμ_lp hφ1 hφ2)
        (integrable_fderiv_of_compact_C1 hp1 hΩb hgρ_lp hφ1 hφ2)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ map_sub _ _ _)
    rw [hμ₀n_int, hμ₀_eq φ hφ1 hφ2 hφ3, hρ_eq φ hφ1 hφ2 hφ3, h1, h2]; ring
  exact hasDivergenceRepOn_add hp1 hΩb hμ₀n_rep hνδ_rep

private lemma monotoneApprox_fSeq_tendsto_L1 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ρn : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fμ : EuclideanSpace ℝ (Fin N) → ℝ}
    {fρ fδ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hρn_mass_tend : Tendsto (fun n ↦ (ρn n Ω).toReal) atTop (𝓝 0))
    (hfρ_nn : ∀ n x, 0 ≤ fρ n x) (hfρ_int : ∀ n, IntegrableOn (fρ n) Ω volume)
    (hfρ_mass : ∀ n, ∫ x in Ω, fρ n x ∂volume ≤ (ρn n Ω).toReal)
    (hfδ_int : ∀ j, IntegrableOn (fδ j) Ω volume)
    (hFδ_int : IntegrableOn (fun x ↦ ∑' j, fδ j x) Ω volume)
    (hfδ_lint_sum : ∑' j, ∫⁻ x in Ω, ‖fδ j x‖ₑ ∂volume < ⊤) :
    Tendsto (fun n ↦ ∫ x in Ω, |(fμ x - fρ n x + ∑ j ∈ Finset.range n, fδ j x) -
      (fμ x + ∑' j, fδ j x)| ∂volume) atTop (𝓝 0) := by
  have htail_tend := tendsto_L1_tail_tsum hfδ_int hFδ_int hfδ_lint_sum
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using hρn_mass_tend.add htail_tend)
  have hfn_int : Integrable (fun x ↦ ∑ j ∈ Finset.range n, fδ j x) (volume.restrict Ω) :=
    integrable_finsetSum (Finset.range n) fun j _ ↦ hfδ_int j
  have h1 : Integrable (fun x ↦ fρ n x + |(∑ j ∈ Finset.range n, fδ j x) - ∑' j, fδ j x|)
      (volume.restrict Ω) :=
    (hfρ_int n).add (hfn_int.sub hFδ_int).norm
  calc ∫ x in Ω, |(fμ x - fρ n x + ∑ j ∈ Finset.range n, fδ j x) - (fμ x + ∑' j, fδ j x)| ∂volume
      ≤ ∫ x in Ω, (fρ n x + |(∑ j ∈ Finset.range n, fδ j x) - ∑' j, fδ j x|) ∂volume :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) h1
          (Eventually.of_forall fun x ↦ by
            have heq : (fμ x - fρ n x + ∑ j ∈ Finset.range n, fδ j x) - (fμ x + ∑' j, fδ j x) =
                -fρ n x + ((∑ j ∈ Finset.range n, fδ j x) - ∑' j, fδ j x) := by ring
            dsimp only; rw [heq]
            exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg (hfρ_nn n x)]))
    _ = (∫ x in Ω, fρ n x ∂volume) +
        ∫ x in Ω, |(∑ j ∈ Finset.range n, fδ j x) - ∑' j, fδ j x| ∂volume :=
        integral_add (hfρ_int n) (hfn_int.sub hFδ_int).norm
    _ ≤ (ρn n Ω).toReal + ∫ x in Ω, |(∑ j ∈ Finset.range n, fδ j x) - ∑' j, fδ j x| ∂volume :=
        add_le_add_left (hfρ_mass n) _

private lemma monotoneApprox_gSeq_tendsto_Lp {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {gμ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gρ gδ : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgρ_norm : ∀ n, eLpNorm (gρ n) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤
      ((2 : ℝ≥0∞) ^ n)⁻¹)
    (hgδ_lp : ∀ j, MemLp (gδ j) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hgδ_eLp_le2 : ∑' j, eLpNorm (gδ j) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ 2) :
    Tendsto (fun n ↦ eLpNorm
      (fun x ↦ (gμ x - gρ n x + ∑ j ∈ Finset.range n, gδ j x) - (gμ x + ∑' j, gδ j x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0) := by
  have hq_gt1 : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp1)]; linarith
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := ENNReal.one_le_ofReal.mpr hq_gt1.le
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq_ge1⟩
  have htail_g := tendsto_Lp_tail_tsum hgδ_lp (hgδ_eLp_le2.trans_lt ENNReal.ofNat_lt_top)
  have hpow_tend : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hconv : (fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) =
        fun n : ℕ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) := by
      ext n; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    rw [hconv]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hpow_tend.add htail_g) (fun _ ↦ zero_le) fun n ↦ ?_
  have heq : (fun x ↦ (gμ x - gρ n x + ∑ j ∈ Finset.range n, gδ j x) - (gμ x + ∑' j, gδ j x)) =
      (-gρ n) + fun x ↦ (∑ j ∈ Finset.range n, gδ j x) - ∑' j, gδ j x := by
    ext x; simp only [Pi.add_apply, Pi.neg_apply]; abel_nf
  rw [heq]
  calc eLpNorm ((-gρ n) + fun x ↦ (∑ j ∈ Finset.range n, gδ j x) - ∑' j, gδ j x)
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)
      ≤ eLpNorm (-gρ n) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) +
        eLpNorm (fun x ↦ (∑ j ∈ Finset.range n, gδ j x) - ∑' j, gδ j x)
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
        eLpNorm_add_le hq_ge1
    _ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ + eLpNorm (fun x ↦ (∑ j ∈ Finset.range n, gδ j x) - ∑' j, gδ j x)
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
        rw [eLpNorm_neg]; exact add_le_add_left (hgρ_norm n) _

private lemma monotoneApprox_mu0n_add_rhon {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_meas : Measurable u)
    {M k : ℝ} (hM : 0 < M) (hk : 0 < k) :
    (μ₀.withDensity fun x ↦
        ENNReal.ofReal (1 - rampPos M (symmTruncEReal k (u x)))).restrict Ω +
      (μ₀.withDensity fun x ↦
        ENNReal.ofReal (rampPos M (symmTruncEReal k (u x)))).restrict Ω =
      μ₀.restrict Ω := by
  have hrp := rampPos_props hM
  have h1m : Measurable (fun x ↦
      ENNReal.ofReal (1 - rampPos M (symmTruncEReal k (u x)))) :=
    ENNReal.measurable_ofReal.comp ((continuous_const.sub hrp.1.continuous).comp
      (continuous_symmTruncEReal hk.le) |>.measurable.comp hu_meas)
  have hsum : (μ₀.withDensity fun x ↦ ENNReal.ofReal (1 - rampPos M (symmTruncEReal k (u x)))) +
      (μ₀.withDensity fun x ↦ ENNReal.ofReal (rampPos M (symmTruncEReal k (u x)))) = μ₀ := by
    rw [← withDensity_add_left h1m]
    have h1 : (fun x ↦ ENNReal.ofReal (1 - rampPos M (symmTruncEReal k (u x)))) +
        (fun x ↦ ENNReal.ofReal (rampPos M (symmTruncEReal k (u x)))) =
        (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) := by
      ext x; simp only [Pi.add_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hrp.2.1 _).2) (hrp.2.1 _).1,
        sub_add_cancel, ENNReal.ofReal_one]
    rw [h1, withDensity_one]
  rw [← Measure.restrict_add, hsum]

private lemma measure_finset_sum_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) :
    (∑ j ∈ s, ν j) A = ∑ j ∈ s, ν j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp only [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih]

private lemma monotoneApprox_finsetRange_diffuse_rep {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {δ₀ : Measure (EuclideanSpace ℝ (Fin N))} {νδ : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fδ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gδ : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hδ₀_fin : IsFiniteMeasure (δ₀.restrict Ω))
    (hδ₀_sum_eq : δ₀.restrict Ω = Measure.sum νδ)
    (hνδ_sum_lt : (Measure.sum νδ) Ω < ⊤)
    (hνδ_diff : ∀ j, IsPCapDiffuseOn p Ω (νδ j))
    (hνδ_rep : ∀ j, HasDivergenceRepOn p Ω (νδ j) (fδ j) (gδ j)) (n : ℕ) :
    (∑ j ∈ Finset.range n, νδ j).restrict Ω ≤ δ₀.restrict Ω ∧
    IsFiniteMeasure ((∑ j ∈ Finset.range n, νδ j).restrict Ω) ∧
    IsPCapDiffuseOn p Ω (∑ j ∈ Finset.range n, νδ j) ∧
    HasDivergenceRepOn p Ω (∑ j ∈ Finset.range n, νδ j)
      (fun x ↦ ∑ j ∈ Finset.range n, fδ j x) (fun x ↦ ∑ j ∈ Finset.range n, gδ j x) := by
  have : IsFiniteMeasure (δ₀.restrict Ω) := hδ₀_fin
  have hνδ_fin_j : ∀ j, IsFiniteMeasure ((νδ j).restrict Ω) := fun j ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact ((Measure.le_sum νδ j) Ω).trans_lt hνδ_sum_lt⟩
  have hle : (∑ j ∈ Finset.range n, νδ j) ≤ Measure.sum νδ := Measure.le_iff.mpr fun A _ ↦ by
    rw [measure_finset_sum_apply, Measure.sum_apply_of_countable]
    exact sum_le_tsum _
  have hsum_res : (Measure.sum νδ).restrict Ω = Measure.sum νδ := by
    rw [← hδ₀_sum_eq, Measure.restrict_restrict hΩ.measurableSet, inter_self]
  have hle_res : (∑ j ∈ Finset.range n, νδ j).restrict Ω ≤ δ₀.restrict Ω := by
    rw [hδ₀_sum_eq, ← hsum_res]
    exact Measure.restrict_mono_measure hle Ω
  have hdiff : IsPCapDiffuseOn p Ω (∑ j ∈ Finset.range n, νδ j) :=
    isPCapDiffuseOn_iff.mpr fun E hEm hEΩ hcap ↦ by
      rw [measure_finset_sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ isPCapDiffuseOn_iff.mp (hνδ_diff j) E hEm hEΩ hcap
  exact ⟨hle_res, isFiniteMeasure_of_le (δ₀.restrict Ω) hle_res, hdiff,
    hasDivergenceRepOn_finset_range hp1 hΩb hνδ_fin_j hνδ_rep n⟩

private structure MonotoneApproxBundle {N : ℕ} (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (hΩ : IsOpen Ω)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → EReal) where
  ν₀ : Measure (EuclideanSpace ℝ (Fin N))
  μs : Measure (EuclideanSpace ℝ (Fin N))
  δs : Measure (EuclideanSpace ℝ (Fin N))
  fLim : EuclideanSpace ℝ (Fin N) → ℝ
  gLim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  vSeq : ℕ → W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)
  wSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N))
  fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  decomp : IsCapacityDecomp p Ω ν ν₀ (μs + δs) fLim gLim
  v_mem : ∀ n, vSeq n ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)
  v_nonneg : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ W1p.value (vSeq n) x
  w_le_v : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), (wSeq n x : EReal) ≤ (W1p.value (vSeq n) x : EReal)
  w_tend : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ (wSeq n x : EReal)) atTop (𝓝 (u x))
  μ₀_fin : ∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω)
  μ₀_le : ∀ n, (μ₀Seq n).restrict Ω ≤ ν₀.restrict Ω
  μ₀_diff : ∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n)
  μ₀_rep : ∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n)
  s_nonneg : ∀ n x, 0 ≤ sSeq n x
  s_int : ∀ n, IntegrableOn (sSeq n) Ω volume
  v_wdg : ∀ n (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
    HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
    ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (vSeq n) x), gradPhi x⟫_ℝ ∂volume =
      (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume
  v_pair : ∀ n (φ : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)),
    (∃ M : ℝ, ∀ᵐ x ∂(volume.restrict Ω),
      |W1p.value (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) x| ≤ M) →
    ∃ φRep : EuclideanSpace ℝ (Fin N) → ℝ,
      φRep =ᵐ[volume.restrict Ω]
        (W1p.value (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
          EuclideanSpace ℝ (Fin N) → ℝ) ∧
      HasWeakDirichletGrad p Ω φRep
        (Ω.indicator (W1p.gradient (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) ∧
      pLaplacePairing (vSeq n) (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) =
        (∫ x in Ω, φRep x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φRep x ∂volume
  f_conv : Tendsto (fun n ↦ ∫ x in Ω, |fSeq n x - fLim x| ∂volume) atTop (𝓝 0)
  g_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - gLim x)
    (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0)
  s_narrow : TendstoNarrowOn Ω atTop
    (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (sSeq n x))).restrict Ω) (μs + δs)

private lemma monotoneApprox_assemble_bundle [NeZero N] {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ ν μ₀ μs δ₀ δs : Measure (EuclideanSpace ℝ (Fin N))}
    (hν : ν Ω < ⊤) (hμν : μ.restrict Ω ≤ ν.restrict Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    {fμ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gμ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hrep_μ₀ : HasDivergenceRepOn p Ω μ₀ fμ gμ) (hμs_conc : IsPCapConcentratedOn p Ω μs)
    {νδ : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fδ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gδ : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hδ_split : (ν.restrict Ω - μ.restrict Ω).restrict Ω = δ₀.restrict Ω + δs.restrict Ω)
    (hδ₀_fin : IsFiniteMeasure (δ₀.restrict Ω)) (hδs_fin : IsFiniteMeasure (δs.restrict Ω))
    (hδ₀_diff : IsPCapDiffuseOn p Ω δ₀) (hδs_conc : IsPCapConcentratedOn p Ω δs)
    (hδ₀_sum_eq : δ₀.restrict Ω = Measure.sum νδ)
    (hνδ_sum_lt : (Measure.sum νδ) Ω < ⊤)
    (hνδ_diff : ∀ j, IsPCapDiffuseOn p Ω (νδ j))
    (hνδ_rep : ∀ j, HasDivergenceRepOn p Ω (νδ j) (fδ j) (gδ j))
    (hfδ_int : ∀ j, IntegrableOn (fδ j) Ω volume)
    (hfδ_lp : ∀ j, MemLp (fδ j) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hFδ_int : IntegrableOn (fun x ↦ ∑' j, fδ j x) Ω volume)
    (hFδ_rep : HasDivergenceRepOn p Ω δ₀ (fun x ↦ ∑' j, fδ j x) (fun x ↦ ∑' j, gδ j x))
    (hfδ_lint_sum : ∑' j, ∫⁻ x in Ω, ‖fδ j x‖ₑ ∂volume < ⊤)
    (hgδ_eLp_le2 : ∑' j, eLpNorm (gδ j) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ 2)
    (hδ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hhδ_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (hδ n))
    (hhδ_cs : ∀ n, HasCompactSupport (hδ n))
    (hhδ_nn : ∀ n x, 0 ≤ hδ n x) (hhδ_int : ∀ n, IntegrableOn (hδ n) Ω volume)
    (hhδ_narrow : TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (hδ n x))).restrict Ω) δs) :
    Nonempty (MonotoneApproxBundle p Ω hΩ ν u) := by
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1E : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hq_gt1 : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp1)]; linarith
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := ENNReal.one_le_ofReal.mpr hq_gt1.le
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq_ge1⟩
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (holderConjugate_ofReal_conj hp1).symm
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  obtain ⟨hw_wdg, _, hw_ae_le, hw_tend, hE_nn, hE_int, hw_weak, hEn_narrow⟩ :=
    truncation_weak_plaplace_decomp hp1 hΩ hΩb hsol
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let k : ℕ → ℝ := fun n ↦ 2 * M n + 1
  let w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ truncRampPhi p (M n) (symmTruncEReal (2 * M n) (u x))
  let E : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ deriv (rampPos (M n)) (symmTruncEReal (k n) (u x)) * ‖gradTrunc (k n) x‖ ^ p
  have hM_pos : ∀ n, 0 < M n := fun n ↦ by dsimp only [M]; positivity
  have hk_pos : ∀ n, 0 < k n := fun n ↦ by dsimp only [k]; linarith [hM_pos n]
  let μ₀n : ℕ → Measure (EuclideanSpace ℝ (Fin N)) := fun n ↦
    μ₀.withDensity fun x ↦ ENNReal.ofReal (1 - rampPos (M n) (symmTruncEReal (k n) (u x)))
  let ρn : ℕ → Measure (EuclideanSpace ℝ (Fin N)) := fun n ↦
    μ₀.withDensity fun x ↦ ENNReal.ofReal (rampPos (M n) (symmTruncEReal (k n) (u x)))
  have hμ₀n_add_ρn : ∀ n, (μ₀n n).restrict Ω + (ρn n).restrict Ω = μ₀.restrict Ω := fun n ↦
    monotoneApprox_mu0n_add_rhon hsol.u_meas (hM_pos n) (hk_pos n)
  have hμ₀_lt : μ₀ Ω < ⊤ := by
    have h := hsol.μ0_fin.measure_univ_lt_top; rwa [Measure.restrict_apply_univ] at h
  have hμ₀n_le : ∀ n, (μ₀n n).restrict Ω ≤ μ₀.restrict Ω := fun n ↦ by
    rw [← hμ₀n_add_ρn n]; exact Measure.le_add_right le_rfl
  have hρn_le : ∀ n, (ρn n).restrict Ω ≤ μ₀.restrict Ω := fun n ↦ by
    rw [← hμ₀n_add_ρn n]; exact Measure.le_add_left le_rfl
  have hρn_lt : ∀ n, ρn n Ω < ⊤ := fun n ↦ by
    have h := hρn_le n Ω; rw [Measure.restrict_apply_self, Measure.restrict_apply_self] at h
    exact h.trans_lt hμ₀_lt
  have : IsFiniteMeasure (μ₀.restrict Ω) := hsol.μ0_fin
  have hρn_mass_tend : Tendsto (fun n ↦ (ρn n Ω).toReal) atTop (𝓝 0) :=
    monotoneApprox_rho_mass_tendsto_zero hΩ hsol.u_meas hsol.u_fin_μ0
  have hex_ρ := fun n ↦ exists_diffuse_divergenceRep_small_flux hp1 hΩ hΩb (hρn_lt n)
    (isPCapDiffuseOn_withDensity hsol.μ0_diff _) n
  choose fρ gρ hρ_rep hfρ_nn hfρ_int hfρ_mass hgρ_norm using hex_ρ
  let μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N)) :=
    fun n ↦ μ₀n n + ∑ j ∈ Finset.range n, νδ j
  let fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ fμ x - fρ n x + ∑ j ∈ Finset.range n, fδ j x
  let gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun n x ↦ gμ x - gρ n x + ∑ j ∈ Finset.range n, gδ j x
  let sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ E n x + hδ n x
  have hex_wW := fun n ↦ toW1p0_of_hasWeakDirichletGrad hp1 hΩ hΩb (hw_wdg n)
  choose wW hwW_val hwW_grad using hex_wW
  have hδ_fin_lp : ∀ n, MemLp (fun x ↦ ∑ j ∈ Finset.range n, fδ j x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := fun n ↦ by
    have hfun : (fun x ↦ ∑ j ∈ Finset.range n, fδ j x) = ∑ j ∈ Finset.range n, fδ j := by
      ext x; simp
    rw [hfun]; exact memLp_finsetSum' _ fun j _ ↦ hfδ_lp j
  have hgδ_fin_lp : ∀ n, MemLp (fun x ↦ ∑ j ∈ Finset.range n, gδ j x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := fun n ↦ by
    have hfun : (fun x ↦ ∑ j ∈ Finset.range n, gδ j x) = ∑ j ∈ Finset.range n, gδ j := by
      ext x; simp
    rw [hfun]; exact memLp_finsetSum' _ fun j _ ↦ (hasDivergenceRepOn_iff.mp (hνδ_rep j)).2.1
  have hhδ_lp : ∀ n, MemLp (hδ n) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := fun n ↦ by
    obtain ⟨B, hB⟩ := (hhδ_cd n).continuous.bounded_above_of_compact_support (hhδ_cs n)
    exact MemLp.of_bound (hhδ_cd n).continuous.aestronglyMeasurable (max B 0)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hhδ_nn n x)]
        exact ((le_abs_self _).trans (hB x)).trans (le_max_left _ _))
  have hex_Lδ := fun n ↦
    w1p0_dual_of_memLp_pair (pE := ENNReal.ofReal p) (U := U) (hδ_fin_lp n) (hgδ_fin_lp n)
  choose Lδ hLδ using hex_Lδ
  have hex_Lh := fun n ↦
    w1p0_dual_of_memLp_pair (pE := ENNReal.ofReal p) (U := U) (hhδ_lp n) MemLp.zero
  choose Lh hLh using hex_Lh
  have hνδ_fin_rep := fun n ↦ monotoneApprox_finsetRange_diffuse_rep hp1 hΩ hΩb hδ₀_fin
    hδ₀_sum_eq hνδ_sum_lt hνδ_diff hνδ_rep n
  obtain ⟨C_P, hP⟩ := exists_supportsPPoincare_of_isBounded (p := ENNReal.ofReal p) hΩ hΩb
  have hex_v := fun n ↦
    solve_variational_above_wW hp1E ENNReal.ofReal_ne_top hP (wW n) (Lδ n) (Lh n)
      (w1p0_dual_nonneg_of_diffuse hp1 hΩ hΩb (hνδ_fin_rep n).2.1 (hνδ_fin_rep n).2.2.1
        (hνδ_fin_rep n).2.2.2 (hLδ n))
      (fun φ hφ_nn ↦ by
        rw [hLh n φ]; simp only [Pi.zero_apply, inner_zero_right, integral_zero, add_zero]
        exact integral_nonneg_of_ae (hφ_nn.mono fun x hx ↦ mul_nonneg (hhδ_nn n x) hx))
  choose vSeq hv_mem hv_eq hw_le_v using hex_v
  have : IsFiniteMeasure (μs.restrict Ω) := hsol.μs_fin
  have : IsFiniteMeasure (δ₀.restrict Ω) := hδ₀_fin
  have : IsFiniteMeasure (δs.restrict Ω) := hδs_fin
  have : IsFiniteMeasure ((μ₀ + δ₀).restrict Ω) := by rw [Measure.restrict_add]; infer_instance
  have hν_decomp := monotoneApprox_capacityDecomp_add hp1 hΩ hΩb hν hμν hsol.μ_decomp
    hsol.μ0_fin hsol.μs_fin hsol.μ0_diff hμs_conc hrep_μ₀ hFδ_rep
    hδ_split hδ₀_fin hδs_fin hδ₀_diff hδs_conc
  have hμ₀Seq_le : ∀ n, (μ₀Seq n).restrict Ω ≤ (μ₀ + δ₀).restrict Ω := fun n ↦ by
    dsimp only [μ₀Seq]
    rw [Measure.restrict_add, Measure.restrict_add]
    exact add_le_add (hμ₀n_le n) (hνδ_fin_rep n).1
  have hμ₀Seq_fin : ∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω) := fun n ↦
    isFiniteMeasure_of_le ((μ₀ + δ₀).restrict Ω) (hμ₀Seq_le n)
  have hμ₀Seq_diff : ∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n) := fun n ↦
    isPCapDiffuseOn_add (isPCapDiffuseOn_withDensity hsol.μ0_diff _) (hνδ_fin_rep n).2.2.1
  have hμ₀Seq_rep : ∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n) := fun n ↦ by
    have : IsFiniteMeasure ((∑ j ∈ Finset.range n, νδ j).restrict Ω) := (hνδ_fin_rep n).2.1
    exact monotoneApprox_hasDivergenceRepOn_seq hp1 hΩb (hμ₀n_add_ρn n) (hμ₀n_le n) (hρn_le n)
      hrep_μ₀ (hρ_rep n) (hfρ_int n) (hνδ_fin_rep n).2.2.2
  have hv_wdg_eq : ∀ n (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (vSeq n) x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume :=
    fun n φ gradPhi hφ hφ_b ↦ monotoneApprox_hv_wdg_eq hp1 (U := U) hΩb hsol.u_meas (hM_pos n)
      (hk_pos n) rfl (isFiniteMeasure_of_le (μ₀.restrict Ω) (hμ₀n_le n))
      (isPCapDiffuseOn_withDensity hsol.μ0_diff _) (hνδ_fin_rep n).2.1
      (hνδ_fin_rep n).2.2.1 (hνδ_fin_rep n).2.2.2
      (hE_nn n) (hE_int n) (hhδ_nn n) (hhδ_int n) (hwW_grad n) (hw_weak n)
      (hLδ n) (hLh n) (hv_eq n) hφ hφ_b
  have hv_pair_eq : ∀ n (φ : W1p0 volume U (ENNReal.ofReal p)),
      (∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω),
        |W1p.value (φ : W1p volume U (ENNReal.ofReal p)) x| ≤ C) →
      ∃ φRep : EuclideanSpace ℝ (Fin N) → ℝ,
        φRep =ᵐ[volume.restrict Ω]
          (W1p.value (φ : W1p volume U (ENNReal.ofReal p)) : EuclideanSpace ℝ (Fin N) → ℝ) ∧
        HasWeakDirichletGrad p Ω φRep
          (Ω.indicator (W1p.gradient (φ : W1p volume U (ENNReal.ofReal p)) :
            EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) ∧
        pLaplacePairing (vSeq n) (φ : W1p volume U (ENNReal.ofReal p)) =
          (∫ x in Ω, φRep x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φRep x ∂volume :=
    fun n φ hC0 ↦ monotoneApprox_hv_pair_eq hp1 (U := U) hΩb (hv_wdg_eq n) φ hC0
  have hf_conv := monotoneApprox_fSeq_tendsto_L1 (fμ := fμ) hρn_mass_tend hfρ_nn hfρ_int hfρ_mass
    hfδ_int hFδ_int hfδ_lint_sum
  have hg_conv := monotoneApprox_gSeq_tendsto_Lp hp1 (gμ := gμ) hgρ_norm
    (fun j ↦ (hasDivergenceRepOn_iff.mp (hνδ_rep j)).2.1) hgδ_eLp_le2
  have hs_narrow := tendstoNarrowOn_withDensity_add hΩ hE_nn hE_int hhδ_nn hhδ_int
    hEn_narrow hhδ_narrow
  exact ⟨{
    ν₀ := μ₀ + δ₀
    μs := μs
    δs := δs
    fLim := fun x ↦ fμ x + ∑' j, fδ j x
    gLim := fun x ↦ gμ x + ∑' j, gδ j x
    vSeq := vSeq
    wSeq := w
    μ₀Seq := μ₀Seq
    fSeq := fSeq
    gSeq := gSeq
    sSeq := sSeq
    decomp := hν_decomp
    v_mem := hv_mem
    v_nonneg := fun n ↦ by
      filter_upwards [hw_ae_le n, hwW_val n, hw_le_v n] with x h1 h2 h3
      exact h1.1.trans (h2 ▸ h3)
    w_le_v := fun n ↦ by
      filter_upwards [hwW_val n, hw_le_v n] with x h2 h3
      dsimp only [w, M]
      exact EReal.coe_le_coe_iff.mpr (h2 ▸ h3)
    w_tend := hw_tend
    μ₀_fin := hμ₀Seq_fin
    μ₀_le := hμ₀Seq_le
    μ₀_diff := hμ₀Seq_diff
    μ₀_rep := hμ₀Seq_rep
    s_nonneg := fun n x ↦ add_nonneg (hE_nn n x) (hhδ_nn n x)
    s_int := fun n ↦ (hE_int n).add (hhδ_int n)
    v_wdg := hv_wdg_eq
    v_pair := hv_pair_eq
    f_conv := hf_conv
    g_conv := hg_conv
    s_narrow := hs_narrow }⟩

private lemma monotoneApprox_build [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ ν : Measure (EuclideanSpace ℝ (Fin N))} (hν : ν Ω < ⊤) (hμν : μ.restrict Ω ≤ ν.restrict Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : IsRenormalizedPLaplaceSol p Ω μ u) :
    Nonempty (MonotoneApproxBundle p Ω hΩ ν u) := by
  obtain ⟨μ₀, μs, gradU, gradTrunc, lamPos, hsol⟩ := exists_cleanRenormalizedSol hp1 hpN hΩ hΩb hu
  obtain ⟨fμ, gμ, hrep_μ₀, hμs_conc⟩ := cleanRenormalizedSol_capacity_data hp1 hΩ hΩb hsol hu
  let δ : Measure (EuclideanSpace ℝ (Fin N)) := ν.restrict Ω - μ.restrict Ω
  have hδ_lt : δ Ω < ⊤ := (Measure.sub_le Ω).trans_lt (by rwa [Measure.restrict_apply_self])
  obtain ⟨δ₀, δs, _, _, hdecomp_δ⟩ := boccardoGallouetOrsina_capacityDecomp_proved hp1 hΩ hΩb hδ_lt
  rcases isCapacityDecomp_iff.mp hdecomp_δ with
    ⟨hδ_split, hδ₀_fin, hδs_fin, hδ₀_diff, _, hδs_conc⟩
  have hδ₀_lt : δ₀ Ω < ⊤ := by
    have h := hδ₀_fin.measure_univ_lt_top; rwa [Measure.restrict_apply_univ] at h
  have hδs_lt : δs Ω < ⊤ := by
    have h := hδs_fin.measure_univ_lt_top; rwa [Measure.restrict_apply_univ] at h
  obtain ⟨νδ, fδ, gδ, hδ₀_sum_eq, hνδ_diff, hνδ_rep, _, hfδ_int, hfδ_lp, _, _,
    hFδ_int, _, hFδ_rep, hfδ_lint_sum, hgδ_eLp_le2⟩ :=
    diffuse_series_sum_bounds hp1 hΩ hΩb hδ₀_lt hδ₀_diff
  have hνδ_sum_lt : (Measure.sum νδ) Ω < ⊤ := by rwa [← hδ₀_sum_eq, Measure.restrict_apply_self]
  obtain ⟨hδ, hhδ_cd, hhδ_cs, _, hhδ_nn, hhδ_int, _, hhδ_narrow⟩ :=
    exists_smooth_mollification_tendstoNarrowOn hΩ hΩb hδs_lt
  exact monotoneApprox_assemble_bundle hp1 hΩ hΩb hν hμν hsol hrep_μ₀ hμs_conc
    hδ_split hδ₀_fin hδs_fin hδ₀_diff hδs_conc hδ₀_sum_eq hνδ_sum_lt hνδ_diff hνδ_rep
    hfδ_int hfδ_lp hFδ_int hFδ_rep hfδ_lint_sum hgδ_eLp_le2
    hδ hhδ_cd hhδ_cs hhδ_nn hhδ_int hhδ_narrow

/-- **Variational monotone approximating sequence** for $-\Delta_p v_n = \mu_{0,n} + s_n\,dx$:
given $N \ge 1$, $1 < p \le N$, a bounded open set $\Omega \subseteq \mathbb{R}^N$, finite Borel
measures $\mu, \nu$ with $\mu|_\Omega \le \nu|_\Omega$, and a renormalized $p$-Laplace solution
$u$ of $-\Delta_p u = \mu$ in $\Omega$, there exist a full capacity decomposition
$\nu|_\Omega = \nu_0|_\Omega + (\mu_s + \delta_s)|_\Omega$ with
$\nu_0 = f_{\lim} - \mathrm{div}\,g_{\lim}$ and a sequence $(v_n) \subseteq W_0^{1,p}(\Omega)$
lying above the smooth truncations $(w_n)$ ($0 \le v_n$, $w_n \le v_n$ a.e. on $\Omega$,
$w_n \to u$ a.e. on $\Omega$) solving $-\Delta_p v_n = \mu_{0,n} + s_n\,dx$ in both
`HasWeakDirichletGrad` and `pLaplacePairing` forms, with $f_n \to f_{\lim}$ strongly in
$L^1(\Omega)$, $g_n \to g_{\lim}$ strongly in $L^{p/(p-1)}(\Omega; \mathbb{R}^N)$, and
$s_n\,dx|_\Omega \to \mu_s + \delta_s$ narrowly on $\Omega$. -/
theorem exists_w1p0_monotone_approx_seq [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ ν : Measure (EuclideanSpace ℝ (Fin N))} (hν : ν Ω < ⊤) (hμν : μ.restrict Ω ≤ ν.restrict Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∃ (ν₀ μs δs : Measure (EuclideanSpace ℝ (Fin N)))
      (fLim : EuclideanSpace ℝ (Fin N) → ℝ)
      (gLim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (vSeq : ℕ → W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
      (wSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
      (fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ),
      IsCapacityDecomp p Ω ν ν₀ (μs + δs) fLim gLim ∧
      (∀ n, vSeq n ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) ∧
      (∀ n, ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ W1p.value (vSeq n) x) ∧
      (∀ n, ∀ᵐ x ∂(volume.restrict Ω),
        (wSeq n x : EReal) ≤ (W1p.value (vSeq n) x : EReal)) ∧
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ (wSeq n x : EReal)) atTop (𝓝 (u x))) ∧
      (∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω)) ∧
      (∀ n, (μ₀Seq n).restrict Ω ≤ ν₀.restrict Ω) ∧
      (∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n)) ∧
      (∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n)) ∧
      (∀ n x, 0 ≤ sSeq n x) ∧
      (∀ n, IntegrableOn (sSeq n) Ω volume) ∧
      (∀ n (φ : EuclideanSpace ℝ (Fin N) → ℝ)
        (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
        ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (vSeq n) x), gradPhi x⟫_ℝ ∂volume =
          (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume) ∧
      (∀ n (φ : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)),
        (∃ M : ℝ, ∀ᵐ x ∂(volume.restrict Ω),
          |W1p.value (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) x| ≤ M) →
        ∃ φRep : EuclideanSpace ℝ (Fin N) → ℝ,
          φRep =ᵐ[volume.restrict Ω]
            (W1p.value (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
              EuclideanSpace ℝ (Fin N) → ℝ) ∧
          HasWeakDirichletGrad p Ω φRep
            (Ω.indicator (W1p.gradient (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
              EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) ∧
          pLaplacePairing (vSeq n) (φ : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) =
            (∫ x in Ω, φRep x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φRep x ∂volume) ∧
      Tendsto (fun n ↦ ∫ x in Ω, |fSeq n x - fLim x| ∂volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - gLim x)
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0) ∧
      TendstoNarrowOn Ω atTop
        (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (sSeq n x))).restrict Ω)
        (μs + δs) :=
  let b := Classical.choice (monotoneApprox_build hp1 hpN hΩ hΩb hν hμν hu)
  ⟨b.ν₀, b.μs, b.δs, b.fLim, b.gLim, b.vSeq, b.wSeq, b.μ₀Seq, b.fSeq, b.gSeq, b.sSeq,
    b.decomp, b.v_mem, b.v_nonneg, b.w_le_v, b.w_tend, b.μ₀_fin, b.μ₀_le, b.μ₀_diff, b.μ₀_rep,
    b.s_nonneg, b.s_int, b.v_wdg, b.v_pair, b.f_conv, b.g_conv, b.s_narrow⟩

end MonotoneApproxSequence

end TauCeti.PDE
