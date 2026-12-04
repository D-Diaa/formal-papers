/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CoupledSymmetry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Precompact Continuation and Complete Proof of Coupled Parabolic–ODE Well-Posedness

This module proves precompact finite-horizon continuation
(`exists_regular_parabolicODE_continuation_of_precompact_proof`) by restarting from an interior
point via the uniform local existence theorem
(`exists_uniform_local_regular_parabolicODE_solution`), identifying the overlap by uniqueness
(`regular_parabolicODE_solution_unique_proof`), and gluing the weak parabolic equation across the
overlap using a smooth temporal partition of unity (`Real.smoothTransition`). It then assembles the
complete four-part theorem under standard Lean axioms
`coupled_parabolicODE_cauchy_wellPosedness_proof`.

## Main declarations

- `TauCeti.PDE.exists_regular_parabolicODE_continuation_of_precompact_proof`: finite-horizon
  continuation of a regular coupled solution with a precompact trajectory in `U`.
- `TauCeti.PDE.coupled_parabolicODE_cauchy_wellPosedness_proof`: complete proof in Lean with
  standard axioms of local
  regular existence, uniqueness, $\mathrm{O}(d)$ symmetry preservation, and precompact
  continuation.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

private lemma integrableOn_of_subset_of_sdiff_eq_zero' {f : ℝ → ℝ} {s t : Set ℝ}
    (hst : s ⊆ t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : IntegrableOn f s volume) (hzero : ∀ x ∈ t \ s, f x = 0) :
    IntegrableOn f t volume := by
  have hdiff : IntegrableOn f (t \ s) volume :=
    (integrableOn_zero (μ := volume) (s := t \ s)).congr_fun
      (fun x hx ↦ (hzero x hx).symm) (ht.diff hs)
  simpa [Set.union_sdiff_cancel hst] using hf.union hdiff

private lemma isWeakParabolicDivSolutionOnIoo_congr_ae {d : ℕ} {a b : ℝ}
    {A₁ A₂ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsWeakParabolicDivSolutionOnIoo a b A₁ u₁)
    (hA : ∀ t ∈ Ioo a b, ∀ v, A₁ t v = A₂ t v)
    (heq : ∀ t ∈ Ioo a b, u₁ t =ᵐ[volume] u₂ t) :
    IsWeakParabolicDivSolutionOnIoo a b A₂ u₂ := by
  rw [isWeakParabolicDivSolutionOnIoo_iff] at hu ⊢
  refine ⟨fun t ht ↦ (hu.1 t ht).congr_ae (heq t ht), fun ψ hcd hcs hts ↦ ?_⟩
  obtain ⟨hi1, hi2, hid⟩ := hu.2 ψ hcd hcs hts
  have heq₁ : EqOn (fun t ↦ ∫ v, u₁ t v * deriv (fun s ↦ ψ (s, v)) t)
      (fun t ↦ ∫ v, u₂ t v * deriv (fun s ↦ ψ (s, v)) t) (Ioo a b) := fun t ht ↦
    integral_congr_ae ((heq t ht).mono fun _ hv ↦ by simp [hv])
  have heq₂ : EqOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A₁ t v).toEuclideanLin (wholeSpaceWeakGradient (u₁ t) v)))
      (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A₂ t v).toEuclideanLin (wholeSpaceWeakGradient (u₂ t) v))) (Ioo a b) := fun t ht ↦
    integral_congr_ae ((wholeSpaceWeakGradient_congr_ae (heq t ht)).mono fun v hv ↦ by
      simp [hA t ht v, hv])
  refine ⟨hi1.congr_fun heq₁ measurableSet_Ioo,
    hi2.congr_fun heq₂ measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo heq₁,
    ← setIntegral_congr_fun measurableSet_Ioo heq₂]
  exact hid

private lemma isRegularParabolicODESolutionOn_shift {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T t_star : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (ht_pos : 0 < t_star) (ht_lt : t_star < T) :
    IsRegularParabolicODESolutionOn U A B (u t_star) (y t_star) (T - t_star)
      (fun s ↦ u (t_star + s)) (fun s ↦ y (t_star + s)) := by
  have ht_oo : t_star ∈ Ioo 0 T := ⟨ht_pos, ht_lt⟩
  have hTsh : 0 < T - t_star := sub_pos.mpr ht_lt
  refine ⟨hTsh, by simp, by simp,
    fun s hs ↦ hsol.2.2.2.1 (t_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    hsol.2.2.2.2.1.comp (contDiffOn_const.add contDiffOn_id)
      (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩), ?_, ?_,
    fun s hs ↦ hsol.2.2.2.2.2.2.2.1 (t_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ?_, ?_, ?_⟩
  · have hc_at : ContinuousAt y (t_star + 0) := by
      simpa using hsol.continuousOn_ode.continuousAt (Ico_mem_nhds ht_pos ht_lt)
    have hcomp : ContinuousAt (fun s ↦ y (t_star + s)) 0 :=
      hc_at.comp (continuousAt_const.add continuousAt_id)
    simpa using hcomp.tendsto.mono_left nhdsWithin_le_nhds
  · intro s hs
    have hmem : t_star + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdiff : DifferentiableAt ℝ y (t_star + s) :=
      (hsol.2.2.2.2.1.differentiableOn one_ne_zero (t_star + s) hmem).differentiableAt
        (isOpen_Ioo.mem_nhds hmem)
    have hd := hdiff.hasDerivAt.scomp s ((hasDerivAt_id' s).const_add t_star)
    simpa [Function.comp_def, hsol.2.2.2.2.2.2.1 (t_star + s) hmem] using hd.deriv
  · intro s₀ hs₀
    have hmem : t_star + s₀ ∈ Ioo 0 T := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hshift : Tendsto (fun s ↦ t_star + s) (𝓝 s₀) (𝓝 (t_star + s₀)) :=
      (continuousAt_const.add continuousAt_id).tendsto
    exact (hsol.2.2.2.2.2.2.2.2.1 (t_star + s₀) hmem).comp hshift
  · have h0 : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hshift : Tendsto (fun s ↦ t_star + s) (𝓝[>] 0) (𝓝 t_star) := by
      simpa using (tendsto_const_nhds (x := t_star)).add h0
    have hX : Tendsto (fun s ↦ parabolicInitialSpaceENorm (u (t_star + s) - u t_star))
        (𝓝[>] 0) (𝓝 0) :=
      (hsol.2.2.2.2.2.2.2.2.1 t_star ht_oo).comp hshift
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX
      (fun _ ↦ zero_le) (fun s ↦ ?_)
    classical
    by_cases hH : MemWholeSpaceSobolevH1 (u (t_star + s) - u t_star)
    · rw [parabolicInitialSpaceENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hH h]
      exact le_self_add
    · rw [parabolicInitialSpaceENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH]
      exact le_top
  · have hioo := (isWeakParabolicDivSolutionOn_iff_Ioo.mp hsol.2.2.2.2.2.2.2.2.2.2).mono
      ht_pos.le le_rfl
    have hsh := hioo.shift (c := t_star)
    rw [sub_self] at hsh
    refine isWeakParabolicDivSolutionOn_iff_Ioo.mpr ?_
    simpa only [add_comm] using hsh

private lemma integrable_test_time_slice {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hH1 : MemWholeSpaceSobolevH1 u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (t : ℝ) :
    Integrable (fun v ↦ u v * deriv (fun s ↦ φ (s, v)) t) volume := by
  have hfderiv_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ φ (t, v)) :=
    (hφ_cd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  have hK_comp : IsCompact (Prod.snd '' tsupport φ) := hφ_cs.image continuous_snd
  have hd_cont : Continuous (fun v ↦ deriv (fun s ↦ φ (s, v)) t) := by
    have heq : (fun v ↦ deriv (fun s ↦ φ (s, v)) t) = fun v ↦ fderiv ℝ φ (t, v) (1, 0) :=
      funext fun v ↦ by
        have h1 : HasDerivAt (fun s ↦ (s, v)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t v)
        exact ((hφ_cd.differentiable (by simp)) (t, v)).hasFDerivAt.comp_hasDerivAt t h1 |>.deriv
    rw [heq]
    exact hfderiv_cont.clm_apply continuous_const
  have hd_cs : HasCompactSupport (fun v ↦ deriv (fun s ↦ φ (s, v)) t) := by
    refine HasCompactSupport.of_support_subset_isCompact hK_comp fun v hv ↦ ?_
    by_contra hnot
    have htv : (t, v) ∉ tsupport φ := fun h ↦ hnot ⟨(t, v), h, rfl⟩
    have hev : (fun s ↦ φ (s, v)) =ᶠ[𝓝 t] 0 := by
      have ho := (isClosed_tsupport φ).isOpen_compl.mem_nhds htv
      have hc : Continuous (fun s : ℝ ↦ (s, v)) := continuous_id.prodMk continuous_const
      filter_upwards [hc.continuousAt.preimage_mem_nhds ho] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    exact hv (by simpa [deriv_const] using hev.deriv_eq)
  have hd_L2 : MemLp (fun v ↦ deriv (fun s ↦ φ (s, v)) t) 2 volume :=
    hd_cont.memLp_of_hasCompactSupport hd_cs
  exact hH1.memLp_two.integrable_mul hd_L2

private lemma integrable_test_grad_slice {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUniformlyEllipticDiffusion U A)
    {y : EuclideanSpace ℝ (Fin m)} (hyU : y ∈ U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hH1 : MemWholeSpaceSobolevH1 u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (t : ℝ) :
    Integrable (fun v ↦ inner ℝ (gradient (fun w ↦ φ (t, w)) v)
      ((A y v).toEuclideanLin (wholeSpaceWeakGradient u v))) volume := by
  have hK_comp : IsCompact (Prod.snd '' tsupport φ) := hφ_cs.image continuous_snd
  have hψt : ContDiff ℝ ∞ (fun w ↦ φ (t, w)) :=
    hφ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hg_cont : Continuous (fun v ↦ gradient (fun w ↦ φ (t, w)) v) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψt.continuous_fderiv (by simp))
  have hg_cs : HasCompactSupport (fun v ↦ gradient (fun w ↦ φ (t, w)) v) := by
    refine HasCompactSupport.of_support_subset_isCompact hK_comp fun v hv ↦ ?_
    by_contra hnot
    have htv : (t, v) ∉ tsupport φ := fun h ↦ hnot ⟨(t, v), h, rfl⟩
    have hev : (fun w ↦ φ (t, w)) =ᶠ[𝓝 v] 0 := by
      have ho := (isClosed_tsupport φ).isOpen_compl.mem_nhds htv
      have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (t, w)) :=
        continuous_const.prodMk continuous_id
      filter_upwards [hc.continuousAt.preimage_mem_nhds ho] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    exact hv (by simpa [gradient_fun_const] using hev.gradient_eq)
  have hg_L2 : MemLp (fun v ↦ gradient (fun w ↦ φ (t, w)) v) 2 volume :=
    hg_cont.memLp_of_hasCompactSupport hg_cs
  obtain ⟨Lam, _, hbound⟩ :=
    hA.norm_toEuclideanLin_le (singleton_subset_iff.mpr hyU) isCompact_singleton
  have hAg_asm : AEStronglyMeasurable
      (fun v ↦ (A y v).toEuclideanLin (wholeSpaceWeakGradient u v)) volume := by
    have heq : (fun v ↦ (A y v).toEuclideanLin (wholeSpaceWeakGradient u v)) = fun v ↦
        ∑ i : Fin d, (∑ j : Fin d, A y v i j * wholeSpaceWeakGradient u v j) •
          EuclideanSpace.single i (1 : ℝ) := funext fun v ↦ by
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_
    have hsum : AEStronglyMeasurable
        (fun v ↦ ∑ j : Fin d, A y v i j * wholeSpaceWeakGradient u v j) volume := by
      refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
      have hAij : Continuous (fun v ↦ A y v i j) :=
        (hA.2.1 i j).continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hyU, trivial⟩
      have hgj : AEStronglyMeasurable (fun v ↦ wholeSpaceWeakGradient u v j) volume :=
        (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
          hH1.memLp_wholeSpaceWeakGradient.aestronglyMeasurable
      exact hAij.aestronglyMeasurable.mul hgj
    exact hsum.smul aestronglyMeasurable_const
  have hAg_L2 : MemLp (fun v ↦ (A y v).toEuclideanLin (wholeSpaceWeakGradient u v)) 2 volume := by
    refine (hH1.memLp_wholeSpaceWeakGradient.norm.const_mul Lam).mono' hAg_asm ?_
    exact Eventually.of_forall fun v ↦ hbound y (mem_singleton y) v (wholeSpaceWeakGradient u v)
  refine (hg_L2.norm.integrable_mul hAg_L2.norm).mono'
    (hg_cont.aestronglyMeasurable.inner hAg_asm) ?_
  exact Eventually.of_forall fun v ↦ by
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _

private lemma isWeakParabolicDivSolutionOn_glue {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUniformlyEllipticDiffusion U A)
    {t_star T T' : ℝ} (ht_pos : 0 < t_star) (ht_lt : t_star < T) (hT_lt : T < T')
    {u' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy'U : ∀ t ∈ Ioo 0 T', y' t ∈ U)
    (hleft : IsWeakParabolicDivSolutionOnIoo 0 T (fun t v ↦ A (y' t) v) u')
    (hright : IsWeakParabolicDivSolutionOnIoo t_star T' (fun t v ↦ A (y' t) v) u') :
    IsWeakParabolicDivSolutionOn T' (fun t v ↦ A (y' t) v) u' := by
  rw [isWeakParabolicDivSolutionOnIoo_iff] at hleft hright
  have hH1 : ∀ t ∈ Ioo 0 T', MemWholeSpaceSobolevH1 (u' t) := fun t ht ↦ by
    rcases lt_or_ge t T with hlt | hge
    · exact hleft.1 t ⟨ht.1, hlt⟩
    · exact hright.1 t ⟨lt_of_lt_of_le ht_lt hge, ht.2⟩
  refine ⟨hH1, fun ψ hψ ↦ ?_⟩
  set t₁ : ℝ := t_star + (T - t_star) / 3 with ht₁_def
  set t₂ : ℝ := t_star + 2 * (T - t_star) / 3 with ht₂_def
  have ht₁_gt : t_star < t₁ := by linarith [ht₁_def]
  have ht₁₂ : t₁ < t₂ := by linarith [ht₁_def, ht₂_def]
  have ht₂_lt : t₂ < T := by linarith [ht₂_def]
  let η : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - t₁) / (t₂ - t₁))
  have hη_cd : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (t₂ - t₁))
  have hη_zero : ∀ t ≤ t₁, η t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hη_one : ∀ t ≥ t₂, η t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith)).mpr (by linarith))
  let ψ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ (1 - η p.1) * ψ p
  let ψ₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ η p.1 * ψ p
  have hψ₁_cd : ContDiff ℝ ∞ ψ₁ :=
    (contDiff_const.sub (hη_cd.comp contDiff_fst)).mul hψ.1
  have hψ₂_cd : ContDiff ℝ ∞ ψ₂ :=
    (hη_cd.comp contDiff_fst).mul hψ.1
  have hψ₁_sub : tsupport ψ₁ ⊆ tsupport ψ :=
    tsupport_mul_subset_right
  have hψ₂_sub : tsupport ψ₂ ⊆ tsupport ψ :=
    tsupport_mul_subset_right
  have hψ₁_cs : HasCompactSupport ψ₁ :=
    HasCompactSupport.of_support_subset_isCompact hψ.2.1
      ((subset_tsupport ψ₁).trans hψ₁_sub)
  have hψ₂_cs : HasCompactSupport ψ₂ :=
    HasCompactSupport.of_support_subset_isCompact hψ.2.1
      ((subset_tsupport ψ₂).trans hψ₂_sub)
  have hψ₁_ts : tsupport ψ₁ ⊆ Ioo 0 T ×ˢ univ := by
    have hle : tsupport ψ₁ ⊆ Iic t₂ ×ˢ univ := by
      refine closure_minimal (fun p hp ↦ ⟨?_, trivial⟩) (isClosed_Iic.prod isClosed_univ)
      by_contra hgt
      rw [mem_Iic, not_le] at hgt
      exact hp (by simp [ψ₁, hη_one p.1 hgt.le])
    intro p hp
    exact ⟨⟨(hψ.2.2 (hψ₁_sub hp)).1.1, lt_of_le_of_lt (hle hp).1 ht₂_lt⟩, trivial⟩
  have hψ₂_ts : tsupport ψ₂ ⊆ Ioo t_star T' ×ˢ univ := by
    have hge : tsupport ψ₂ ⊆ Ici t₁ ×ˢ univ := by
      refine closure_minimal (fun p hp ↦ ⟨?_, trivial⟩) (isClosed_Ici.prod isClosed_univ)
      by_contra hlt
      rw [mem_Ici, not_le] at hlt
      exact hp (by simp [ψ₂, hη_zero p.1 hlt.le])
    intro p hp
    exact ⟨⟨lt_of_lt_of_le ht₁_gt (hge hp).1, (hψ.2.2 (hψ₂_sub hp)).1.2⟩, trivial⟩
  obtain ⟨hi1_1, hi2_1, hid_1⟩ := hleft.2 ψ₁ hψ₁_cd hψ₁_cs hψ₁_ts
  obtain ⟨hi1_2, hi2_2, hid_2⟩ := hright.2 ψ₂ hψ₂_cd hψ₂_cs hψ₂_ts
  have hzero_t : ∀ {a b : ℝ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      tsupport φ ⊆ Ioo a b ×ˢ univ →
        ∀ t, t ∉ Ioo a b → ∀ v, deriv (fun s ↦ φ (s, v)) t = 0 :=
    fun {a b φ} hts t ht v ↦ by
      have hnot : (t, v) ∉ tsupport φ := fun h ↦ ht (hts h).1
      have hev : (fun s ↦ φ (s, v)) =ᶠ[𝓝 t] 0 := by
        have ho := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds ho]
          with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      simpa [deriv_const] using hev.deriv_eq
  have hzero_v : ∀ {a b : ℝ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      tsupport φ ⊆ Ioo a b ×ˢ univ →
        ∀ t, t ∉ Ioo a b → ∀ v, gradient (fun w ↦ φ (t, w)) v = 0 :=
    fun {a b φ} hts t ht v ↦ by
      have hnot : (t, v) ∉ tsupport φ := fun h ↦ ht (hts h).1
      have hev : (fun w ↦ φ (t, w)) =ᶠ[𝓝 v] 0 := by
        have ho := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ho]
          with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      simpa [gradient_fun_const] using hev.gradient_eq
  have hsub₁ : Ioo 0 T ⊆ Ioo 0 T' := Ioo_subset_Ioo_right hT_lt.le
  have hsub₂ : Ioo t_star T' ⊆ Ioo 0 T' := Ioo_subset_Ioo_left ht_pos.le
  have hi1_1' : IntegrableOn (fun t ↦ ∫ v, u' t v * deriv (fun s ↦ ψ₁ (s, v)) t)
      (Ioo 0 T') volume :=
    integrableOn_of_subset_of_sdiff_eq_zero' hsub₁ measurableSet_Ioo measurableSet_Ioo hi1_1
      fun t ht ↦ by simp [hzero_t hψ₁_ts t ht.2]
  have hi2_1' : IntegrableOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ₁ (t, w)) v)
        ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v))) (Ioo 0 T') volume :=
    integrableOn_of_subset_of_sdiff_eq_zero' hsub₁ measurableSet_Ioo measurableSet_Ioo hi2_1
      fun t ht ↦ by simp [hzero_v hψ₁_ts t ht.2]
  have hi1_2' : IntegrableOn (fun t ↦ ∫ v, u' t v * deriv (fun s ↦ ψ₂ (s, v)) t)
      (Ioo 0 T') volume :=
    integrableOn_of_subset_of_sdiff_eq_zero' hsub₂ measurableSet_Ioo measurableSet_Ioo hi1_2
      fun t ht ↦ by simp [hzero_t hψ₂_ts t ht.2]
  have hi2_2' : IntegrableOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ₂ (t, w)) v)
        ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v))) (Ioo 0 T') volume :=
    integrableOn_of_subset_of_sdiff_eq_zero' hsub₂ measurableSet_Ioo measurableSet_Ioo hi2_2
      fun t ht ↦ by simp [hzero_v hψ₂_ts t ht.2]
  have hψ_add : ∀ p, ψ p = ψ₁ p + ψ₂ p := fun p ↦ by simp only [ψ₁, ψ₂]; ring
  have hdt_add : ∀ t v, deriv (fun s ↦ ψ (s, v)) t =
      deriv (fun s ↦ ψ₁ (s, v)) t + deriv (fun s ↦ ψ₂ (s, v)) t := fun t v ↦ by
    have h1 : DifferentiableAt ℝ (fun s ↦ ψ₁ (s, v)) t :=
      (hψ₁_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
    have h2 : DifferentiableAt ℝ (fun s ↦ ψ₂ (s, v)) t :=
      (hψ₂_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
    have hfun : (fun s ↦ ψ (s, v)) = fun s ↦ ψ₁ (s, v) + ψ₂ (s, v) :=
      funext fun s ↦ hψ_add (s, v)
    rw [hfun]
    exact (h1.hasDerivAt.add h2.hasDerivAt).deriv
  have hgv_add : ∀ t v, gradient (fun w ↦ ψ (t, w)) v =
      gradient (fun w ↦ ψ₁ (t, w)) v + gradient (fun w ↦ ψ₂ (t, w)) v := fun t v ↦ by
    have h1 : DifferentiableAt ℝ (fun w ↦ ψ₁ (t, w)) v :=
      (hψ₁_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) v
    have h2 : DifferentiableAt ℝ (fun w ↦ ψ₂ (t, w)) v :=
      (hψ₂_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) v
    have hfun : (fun w ↦ ψ (t, w)) = fun w ↦ ψ₁ (t, w) + ψ₂ (t, w) :=
      funext fun w ↦ hψ_add (t, w)
    rw [hfun]
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun w ↦ ψ₁ (t, w) + ψ₂ (t, w)) v) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun w ↦ ψ₁ (t, w)) v) +
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun w ↦ ψ₂ (t, w)) v)
    have hadd : HasFDerivAt (fun w ↦ ψ₁ (t, w) + ψ₂ (t, w))
        (fderiv ℝ (fun w ↦ ψ₁ (t, w)) v + fderiv ℝ (fun w ↦ ψ₂ (t, w)) v) v :=
      h1.hasFDerivAt.add h2.hasFDerivAt
    rw [hadd.fderiv, map_add]
  have hslice₁ : EqOn (fun t ↦ ∫ v, u' t v * deriv (fun s ↦ ψ (s, v)) t)
      (fun t ↦ (∫ v, u' t v * deriv (fun s ↦ ψ₁ (s, v)) t) +
        (∫ v, u' t v * deriv (fun s ↦ ψ₂ (s, v)) t)) (Ioo 0 T') := fun t ht ↦ by
    dsimp only
    have hi1 := integrable_test_time_slice (hH1 t ht) hψ₁_cd hψ₁_cs t
    have hi2 := integrable_test_time_slice (hH1 t ht) hψ₂_cd hψ₂_cs t
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [hdt_add t v, mul_add]
  have hslice₂ : EqOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v)))
      (fun t ↦ (∫ v, inner ℝ (gradient (fun w ↦ ψ₁ (t, w)) v)
          ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v))) +
        (∫ v, inner ℝ (gradient (fun w ↦ ψ₂ (t, w)) v)
          ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v))))
      (Ioo 0 T') := fun t ht ↦ by
    dsimp only
    have hi1 := integrable_test_grad_slice hA (hy'U t ht) (hH1 t ht) hψ₁_cd hψ₁_cs t
    have hi2 := integrable_test_grad_slice hA (hy'U t ht) (hH1 t ht) hψ₂_cd hψ₂_cs t
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [hgv_add t v, inner_add_left]
  refine ⟨(hi1_1'.add hi1_2').congr_fun hslice₁.symm measurableSet_Ioo,
    (hi2_1'.add hi2_2').congr_fun hslice₂.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hslice₁,
    setIntegral_congr_fun measurableSet_Ioo hslice₂,
    integral_add hi1_1' hi1_2', integral_add hi2_1' hi2_2']
  have heq_11 : (∫ t in Ioo 0 T', ∫ v, u' t v * deriv (fun s ↦ ψ₁ (s, v)) t) =
      ∫ t in Ioo 0 T, ∫ v, u' t v * deriv (fun s ↦ ψ₁ (s, v)) t :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub₁
      (Eventually.of_forall fun t ht ↦ by simp [hzero_t hψ₁_ts t ht.2])
  have heq_21 : (∫ t in Ioo 0 T', ∫ v, inner ℝ (gradient (fun w ↦ ψ₁ (t, w)) v)
        ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v))) =
      ∫ t in Ioo 0 T, ∫ v, inner ℝ (gradient (fun w ↦ ψ₁ (t, w)) v)
        ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v)) :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub₁
      (Eventually.of_forall fun t ht ↦ by simp [hzero_v hψ₁_ts t ht.2])
  have heq_12 : (∫ t in Ioo 0 T', ∫ v, u' t v * deriv (fun s ↦ ψ₂ (s, v)) t) =
      ∫ t in Ioo t_star T', ∫ v, u' t v * deriv (fun s ↦ ψ₂ (s, v)) t :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub₂
      (Eventually.of_forall fun t ht ↦ by simp [hzero_t hψ₂_ts t ht.2])
  have heq_22 : (∫ t in Ioo 0 T', ∫ v, inner ℝ (gradient (fun w ↦ ψ₂ (t, w)) v)
        ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v))) =
      ∫ t in Ioo t_star T', ∫ v, inner ℝ (gradient (fun w ↦ ψ₂ (t, w)) v)
        ((A (y' t) v).toEuclideanLin (wholeSpaceWeakGradient (u' t) v)) :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub₂
      (Eventually.of_forall fun t ht ↦ by simp [hzero_v hψ₂_ts t ht.2])
  rw [heq_11, heq_21, heq_12, heq_22]
  linarith

/-- Precompact finite-horizon continuation (Part 4 of
`coupled_parabolicODE_cauchy_wellPosedness`). -/
theorem exists_regular_parabolicODE_continuation_of_precompact_proof {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hpre : HasPrecompactParabolicODETrajectoryOn U T u y) :
    ∃ T' > T, ∃ u' y',
      IsRegularParabolicODESolutionOn U A B u₀ y₀ T' u' y' ∧
      (∀ t ∈ Set.Ico 0 T, y' t = y t) ∧
      ∀ t ∈ Set.Ioo 0 T, u' t =ᵐ[volume] u t := by
  obtain ⟨⟨K, hKU, hK, hyK⟩, _, ⟨M_u, hMu_nn, hu_bd⟩⟩ := hpre
  have hT : 0 < T := hsol.1
  obtain ⟨τ, hτ_pos, hex⟩ :=
    exists_uniform_local_regular_parabolicODE_solution hsys hKU hK hMu_nn
  set t_star : ℝ := max (T / 2) (T - τ / 2)
  have ht_pos : 0 < t_star := lt_of_lt_of_le (half_pos hT) (le_max_left _ _)
  have ht_lt : t_star < T := max_lt (half_lt_self hT) (by linarith)
  have ht_oo : t_star ∈ Ioo 0 T := ⟨ht_pos, ht_lt⟩
  set T' : ℝ := t_star + τ
  have hT_lt : T < T' := by linarith [le_max_right (T / 2) (T - τ / 2)]
  have hT'_pos : 0 < T' := hT.trans hT_lt
  have hu_star_X : MemParabolicInitialSpace (u t_star) := (hsol.2.2.2.2.2.2.2.1 t_star ht_oo).1
  have hu_star_nn : ∀ᵐ v ∂volume, 0 ≤ u t_star v := (hsol.2.2.2.2.2.2.2.1 t_star ht_oo).2
  have hy_star_K : y t_star ∈ K := hyK t_star ⟨ht_pos.le, ht_lt⟩
  have hinit_star : IsAdmissibleParabolicODEInitialData U (u t_star) (y t_star) :=
    ⟨hu_star_X, hu_star_nn, hKU hy_star_K⟩
  have hu_star_norm : weightedSpaceLNorm 1 (u t_star) ≤ M_u := by
    have hX_le : parabolicInitialSpaceNorm (u t_star) ≤ M_u := by
      rw [hu_star_X.parabolicInitialSpaceNorm_eq_toReal]
      exact ((ENNReal.toReal_le_toReal
        (memParabolicInitialSpace_iff_enorm_lt_top.mp hu_star_X).ne ENNReal.ofReal_ne_top).mpr
        (hu_bd t_star ht_oo)).trans_eq (ENNReal.toReal_ofReal hMu_nn)
    exact (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm _).trans hX_le
  obtain ⟨u_ext, y_ext, hsol_ext⟩ :=
    hex (u t_star) (y t_star) hinit_star hy_star_K hu_star_norm
  have hsol_sh := isRegularParabolicODESolutionOn_shift hsol ht_pos ht_lt
  have hTsh_pos : 0 < T - t_star := sub_pos.mpr ht_lt
  have hTsh_le : T - t_star ≤ τ := by linarith
  obtain ⟨hy_sh_eq, hu_sh_eq⟩ := regular_parabolicODE_solution_unique_proof hsys hinit_star
    hTsh_pos hsol_sh (hsol_ext.mono hTsh_pos hTsh_le)
  have hy_agree : ∀ t ∈ Ico t_star T, y t = y_ext (t - t_star) := fun t ht ↦ by
    have h := hy_sh_eq (t - t_star) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [add_sub_cancel] using h
  have hu_agree : ∀ t ∈ Ioo t_star T, u t =ᵐ[volume] u_ext (t - t_star) := fun t ht ↦ by
    have h := hu_sh_eq (t - t_star) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [add_sub_cancel] using h
  set t_mid : ℝ := (t_star + T) / 2 with ht_mid_def
  have ht_star_mid : t_star < t_mid := by linarith [ht_mid_def]
  have ht_mid_T : t_mid < T := by linarith [ht_mid_def]
  let y' : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ if t < T then y t else y_ext (t - t_star)
  let u' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t ↦ if t < t_mid then u t else u_ext (t - t_star)
  have hy'_left : ∀ t ∈ Ico 0 T, y' t = y t := fun t ht ↦ by simp [y', ht.2]
  have hy'_right : ∀ t ∈ Ioo t_star T', y' t = y_ext (t - t_star) := fun t ht ↦ by
    by_cases hlt : t < T
    · simp only [y', ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact hy_agree t ⟨ht.1.le, hlt⟩
    · simp only [y', ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
  have hu'_left : ∀ t ∈ Ioo 0 T, u' t =ᵐ[volume] u t := fun t ht ↦ by
    by_cases hlt : t < t_mid
    · simp only [u', ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; rfl
    · simp only [u', ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact (hu_agree t ⟨lt_of_lt_of_le ht_star_mid (not_lt.mp hlt), ht.2⟩).symm
  have hu'_right : ∀ t ∈ Ioo t_star T', u' t =ᵐ[volume] u_ext (t - t_star) := fun t ht ↦ by
    by_cases hlt : t < t_mid
    · simp only [u', ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact hu_agree t ⟨ht.1, hlt.trans ht_mid_T⟩
    · simp only [u', ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; rfl
  have hy'U : ∀ t ∈ Ico 0 T', y' t ∈ U := fun t ht ↦ by
    rcases lt_or_ge t T with hlt | hge
    · rw [hy'_left t ⟨ht.1, hlt⟩]; exact hsol.2.2.2.1 t ⟨ht.1, hlt⟩
    · rw [hy'_right t ⟨lt_of_lt_of_le ht_lt hge, ht.2⟩]
      exact hsol_ext.2.2.2.1 (t - t_star) ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨T', hT_lt, u', y', ?_, hy'_left, hu'_left⟩
  refine ⟨hT'_pos, by rw [hy'_left 0 ⟨le_rfl, hT⟩, hsol.2.1],
    by
      simp only [u', ite_eq_left_iff.mpr fun h ↦ absurd (ht_pos.trans ht_star_mid) h, hsol.2.2.1],
    hy'U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_or_ge t T with hlt | hge
    · have hmem : t ∈ Ioo 0 T := ⟨ht.1, hlt⟩
      have hca : ContDiffAt ℝ 1 y t := hsol.2.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hmem)
      have hev : y' =ᶠ[𝓝 t] y := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem)
        fun s hs ↦ hy'_left s ⟨hs.1.le, hs.2⟩
      exact (hca.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hmem : t ∈ Ioo t_star T' := ⟨lt_of_lt_of_le ht_lt hge, ht.2⟩
      have hmem' : t - t_star ∈ Ioo 0 τ := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hca : ContDiffAt ℝ 1 (fun s ↦ y_ext (s - t_star)) t :=
        (hsol_ext.2.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hmem')).comp t
          (contDiffAt_id.sub contDiffAt_const)
      have hev : y' =ᶠ[𝓝 t] fun s ↦ y_ext (s - t_star) :=
        eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem) fun s hs ↦ hy'_right s hs
      exact (hca.congr_of_eventuallyEq hev).contDiffWithinAt
  · refine hsol.2.2.2.2.2.1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    exact (hy'_left t ⟨ht.1.le, ht.2⟩).symm
  · intro t ht
    rcases lt_or_ge t T with hlt | hge
    · have hmem : t ∈ Ioo 0 T := ⟨ht.1, hlt⟩
      have hev : y' =ᶠ[𝓝 t] y := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem)
        fun s hs ↦ hy'_left s ⟨hs.1.le, hs.2⟩
      rw [hev.deriv_eq, hy'_left t ⟨ht.1.le, hlt⟩, hsol.2.2.2.2.2.2.1 t hmem]
      exact hsys.2.2.2.congr_ae (hsol.2.2.2.1 t ⟨ht.1.le, hlt⟩) (hu'_left t hmem).symm
    · have hmem : t ∈ Ioo t_star T' := ⟨lt_of_lt_of_le ht_lt hge, ht.2⟩
      have hmem' : t - t_star ∈ Ioo 0 τ := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hev : y' =ᶠ[𝓝 t] fun s ↦ y_ext (s - t_star) :=
        eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem) fun s hs ↦ hy'_right s hs
      have hdiff : DifferentiableAt ℝ y_ext (t - t_star) :=
        (hsol_ext.2.2.2.2.1.differentiableOn one_ne_zero (t - t_star) hmem').differentiableAt
          (isOpen_Ioo.mem_nhds hmem')
      have hd : deriv (fun s ↦ y_ext (s - t_star)) t = deriv y_ext (t - t_star) := by
        simpa [Function.comp_def] using
          (hdiff.hasDerivAt.scomp t ((hasDerivAt_id' t).sub_const t_star)).deriv
      rw [hev.deriv_eq, hd, hy'_right t hmem, hsol_ext.2.2.2.2.2.2.1 (t - t_star) hmem']
      exact hsys.2.2.2.congr_ae
        (hsol_ext.2.2.2.1 (t - t_star) ⟨hmem'.1.le, hmem'.2⟩) (hu'_right t hmem).symm
  · intro t ht
    by_cases hlt : t < t_mid
    · simp only [u', ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact hsol.2.2.2.2.2.2.2.1 t ⟨ht.1, hlt.trans ht_mid_T⟩
    · simp only [u', ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact hsol_ext.2.2.2.2.2.2.2.1 (t - t_star)
        ⟨by linarith [not_lt.mp hlt], by linarith [ht.2]⟩
  · intro t₀ ht₀
    rcases lt_or_ge t₀ T with hlt | hge
    · have hmem : t₀ ∈ Ioo 0 T := ⟨ht₀.1, hlt⟩
      refine (hsol.2.2.2.2.2.2.2.2.1 t₀ hmem).congr' ?_
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
      exact parabolicInitialSpaceENorm_congr_ae ((hu'_left t ht).symm.sub (hu'_left t₀ hmem).symm)
    · have hmem : t₀ ∈ Ioo t_star T' := ⟨lt_of_lt_of_le ht_lt hge, ht₀.2⟩
      have hmem' : t₀ - t_star ∈ Ioo 0 τ := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hshift : Tendsto (fun t ↦ t - t_star) (𝓝 t₀) (𝓝 (t₀ - t_star)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      refine ((hsol_ext.2.2.2.2.2.2.2.2.1 (t₀ - t_star) hmem').comp hshift).congr' ?_
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
      exact parabolicInitialSpaceENorm_congr_ae
        ((hu'_right t ht).symm.sub (hu'_right t₀ hmem).symm)
  · refine hsol.2.2.2.2.2.2.2.2.2.1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (ht_pos.trans ht_star_mid)] with t ht
    simp only [u', ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  · have hleft : IsWeakParabolicDivSolutionOnIoo 0 T (fun t v ↦ A (y' t) v) u' :=
      isWeakParabolicDivSolutionOnIoo_congr_ae
        (isWeakParabolicDivSolutionOn_iff_Ioo.mp hsol.2.2.2.2.2.2.2.2.2.2)
        (fun t ht _ ↦ by rw [hy'_left t ⟨ht.1.le, ht.2⟩])
        (fun t ht ↦ (hu'_left t ht).symm)
    have hright_sh :=
      (isWeakParabolicDivSolutionOn_iff_Ioo.mp hsol_ext.2.2.2.2.2.2.2.2.2.2).shift (c := -t_star)
    have hright_raw : IsWeakParabolicDivSolutionOnIoo t_star T'
        (fun t v ↦ A (y_ext (t - t_star)) v) (fun t ↦ u_ext (t - t_star)) := by
      have h0 : (0 : ℝ) - -t_star = t_star := by ring
      have h1 : τ - -t_star = T' := by simp only [T']; ring
      rw [h0, h1] at hright_sh
      simpa only [sub_eq_add_neg] using hright_sh
    have hright : IsWeakParabolicDivSolutionOnIoo t_star T' (fun t v ↦ A (y' t) v) u' :=
      isWeakParabolicDivSolutionOnIoo_congr_ae hright_raw
        (fun t ht _ ↦ by rw [hy'_right t ht])
        (fun t ht ↦ (hu'_right t ht).symm)
    exact isWeakParabolicDivSolutionOn_glue hsys.2.2.1 ht_pos ht_lt hT_lt
      (fun t ht ↦ hy'U t ⟨ht.1.le, ht.2⟩) hleft hright

/-- Complete proof under standard Lean axioms of all four parts of
`coupled_parabolicODE_cauchy_wellPosedness`:
(1) local regular existence, (2) uniqueness, (3) `O(d)` rotational symmetry preservation, and
(4) precompact finite-horizon continuation. -/
theorem coupled_parabolicODE_cauchy_wellPosedness_proof {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀) :
    (∃ T_loc > 0, ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T_loc u y) ∧
    (∀ T > 0, ∀ u₁ y₁ u₂ y₂,
      IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₁ y₁ →
      IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₂ y₂ →
      (∀ t ∈ Set.Ico 0 T, y₁ t = y₂ t) ∧
        ∀ t ∈ Set.Ioo 0 T, u₁ t =ᵐ[volume] u₂ t) ∧
    (IsRotationallySymmetricParabolicODE U A B → IsRotationallyInvariantProfile u₀ →
      ∀ T u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y →
        ∀ t ∈ Set.Ico 0 T,
          ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
            IsRotationallyInvariantProfile w ∧ u t =ᵐ[volume] w) ∧
    (∀ T u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y →
      HasPrecompactParabolicODETrajectoryOn U T u y →
      ∃ T' > T, ∃ u' y',
        IsRegularParabolicODESolutionOn U A B u₀ y₀ T' u' y' ∧
        (∀ t ∈ Set.Ico 0 T, y' t = y t) ∧
        ∀ t ∈ Set.Ioo 0 T, u' t =ᵐ[volume] u t) :=
  ⟨exists_local_regular_parabolicODE_solution_proof hsys hinit,
    fun _ hT _ _ _ _ hsol₁ hsol₂ ↦
      regular_parabolicODE_solution_unique_proof hsys hinit hT hsol₁ hsol₂,
    fun hsym hu₀_sym _ _ _ hsol _ ht ↦
      regular_parabolicODE_solution_rotational_symmetry_proof hsys hinit hsym hu₀_sym hsol ht,
    fun _ _ _ hsol hpre ↦
      exists_regular_parabolicODE_continuation_of_precompact_proof hsys hsol hpre⟩

end TauCeti.PDE
