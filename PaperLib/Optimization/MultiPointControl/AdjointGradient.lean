module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Compartmental
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Optimization.Control.MaximumPrinciple.Necessity
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Adjoint Variational Gradient Identities and Parametric ODE Sensitivity

This module develops first-order adjoint gradient identities and unconditional smooth parameter
dependence for parametric controlled ordinary differential equations `x'(t) = F(p, x(t))` on real
Banach and Hilbert spaces:

1. **First-order variational ODE and adjoint gradient identity**: differentiating
   `γ p t = x₀ + ∫ r in a..t, F(p, γ p r)` in `C(Icc a b, E)` via local superposition
   (`ContinuousMap.hasFDerivAt_of_eventually_apply_eq`) yields the variational ODE for `Dγ v`.
   Pairing against a backward co-state `V` solving `V'(t) = -(D_x F(p₀, γ p₀ t))^* V(t)` with
   `V(b) = ∇g(γ p₀ b)` via `Dynamics.adjoint_variational_identity` gives
   `∇_p (g(γ p b))|_{p=p₀} = ∫ t in a..b, (D_p F(p₀, γ p₀ t))^* V(t)`.
2. **Unconditional smooth parameter dependence on open domains**: applying the Banach-space
   implicit function theorem (`ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`) to the
   Picard residual on `C(Icc a b, E)` with linearized Volterra invertibility via
   `ODE.nonautFlow` yields a `C¹` solution family `γ` around `x_star` inside open `s ⊆ P × E`,
   and combining with `ODE.existsUnique_backward_linear_sol_on_Icc` gives `(γ, V)` and the
   adjoint gradient formula unconditionally.

## Main declarations

- `Dynamics.variational_ode_of_hasFDerivAt_param_ode`: variational ODE for `Dγ v`.
- `Dynamics.hasGradientAt_terminalCost_of_adjoint`, `Dynamics.gradient_terminalCost_of_adjoint`:
  adjoint gradient identity for differentiable terminal costs of parametric ODE trajectories.
- `Dynamics.exists_contDiffOn_autonomous_param_ode`: local `C¹` parameter dependence and
  uniqueness on open domains via the Banach-space implicit function theorem.
- `Dynamics.exists_adjoint_and_hasGradientAt_terminalCost`: combined existence, uniqueness, and
  adjoint gradient identity for parametric ODEs and backward co-states.
-/

public section

open Filter Function intervalIntegral MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Dynamics

/-! ### 1. Local $C^1$ Superposition and Invertible Linearized Volterra Helpers -/

section InternalHelpers

private def paramPathPair {P E : Type*} (K : Type*) [TopologicalSpace K]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : P × C(K, E) →L[ℝ] C(K, P × E) :=
  (((ContinuousLinearMap.inl ℝ P E).compLeftContinuous ℝ K).comp
    (ContinuousLinearMap.const ℝ K)).coprod ((ContinuousLinearMap.inr ℝ P E).compLeftContinuous ℝ K)

@[simp]
private lemma paramPathPair_apply {P E K : Type*} [TopologicalSpace K]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : P × C(K, E)) (t : K) : paramPathPair K q t = (q.1, q.2 t) := by simp [paramPathPair]

private lemma contDiffAt_one_mkD_comp {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → E₂} {s : Set E₁} (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s)
    {g : C(K, E₁)} (hg : ∀ t, g t ∈ s) (default : C(K, E₂)) :
    ContDiffAt ℝ 1 (fun h : C(K, E₁) ↦ ContinuousMap.mkD (fun t ↦ f (h t)) default) g := by
  let D : C(K, E₁) → C(K, E₁ →L[ℝ] E₂) := fun h ↦ ContinuousMap.mkD (fun t ↦ fderiv ℝ f (h t)) 0
  have hu : {h : C(K, E₁) | ∀ t, h t ∈ s} ∈ 𝓝 g :=
    (ContinuousMap.eventually_mapsTo isCompact_univ hs fun t _ ↦ hg t).mono
      fun _ hh t ↦ hh (mem_univ t)
  have hdf := hf.continuousOn_fderiv_of_isOpen hs le_rfl
  refine contDiffAt_one_iff.mpr ⟨fun h ↦ ContinuousMap.applyContinuousLinearMap (D h), _, hu,
    fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · have hD_near : ∀ᶠ h' in 𝓝 h, ∀ t, D h' t = fderiv ℝ f (h' t) :=
      (ContinuousMap.eventually_mapsTo isCompact_univ hs fun t _ ↦ hh t).mono fun h' hh' _ ↦
        ContinuousMap.mkD_apply_of_continuous
          (hdf.comp_continuous h'.continuous fun τ ↦ hh' (mem_univ τ))
    exact ((ContinuousMap.applyContinuousLinearMap.continuous.continuousAt).comp
      (ContinuousMap.continuousAt_of_eventually_apply_eq
        (fun t ↦ hdf.continuousAt (hs.mem_nhds (hh t))) hD_near)).continuousWithinAt
  · dsimp only
    rw [show D h = ⟨fun t ↦ fderiv ℝ f (h t), hdf.comp_continuous h.continuous hh⟩ from
      ContinuousMap.ext fun _ ↦
        ContinuousMap.mkD_apply_of_continuous (hdf.comp_continuous h.continuous hh)]
    exact ContinuousMap.hasFDerivAt_of_eventually_apply_eq hs hf hh
      ((ContinuousMap.eventually_mapsTo isCompact_univ hs fun t _ ↦ hh t).mono fun h' hh' _ ↦
        ContinuousMap.mkD_apply_of_continuous
          (hf.continuousOn.comp_continuous h'.continuous fun τ ↦ hh' (mem_univ τ)))

private lemma isInvertible_id_sub_intervalIntegral_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (A : C(Icc a b, E →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (ContinuousMap.intervalIntegralOperator a b hab).comp
        (ContinuousMap.applyContinuousLinearMap A)).IsInvertible := by
  set L : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
    ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (ContinuousMap.intervalIntegralOperator a b hab).comp
        (ContinuousMap.applyContinuousLinearMap A)
  have hL_apply (h : C(Icc a b, E)) (t : Icc a b) : L h t =
      h t - ∫ s in a..(t : ℝ), A (Set.projIcc a b hab s) (h (Set.projIcc a b hab s)) := by
    change (ContinuousLinearMap.id ℝ C(Icc a b, E) h -
      ContinuousMap.intervalIntegralOperator a b hab
        (ContinuousMap.applyContinuousLinearMap A h)) t = _
    simp only [ContinuousMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousMap.intervalIntegralOperator_apply, ContinuousMap.applyContinuousLinearMap_apply]
  have h_lip (g : ℝ → E) : ∀ s ∈ Icc a b, ∀ x y,
      ‖A (Set.projIcc a b hab s) (x + g s) - A (Set.projIcc a b hab s) (y + g s)‖ ≤
        ‖A‖ * ‖x - y‖ := fun _ _ _ _ ↦ by
    rw [← map_sub, add_sub_add_right_eq_sub]
    exact (A _).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
  have hinj : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro h hh
    let Flin : ℝ → E → E := fun s y ↦ A (Set.projIcc a b hab s) y
    have hF_cont : ContinuousOn (uncurry Flin) (Icc a b ×ˢ univ) :=
      ((A.continuous.comp (continuous_projIcc.comp continuous_fst)).clm_apply
        continuous_snd).continuousOn
    have hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖Flin s x - Flin s y‖ ≤ ‖A‖ * ‖x - y‖ :=
      fun s hs x y ↦ by simpa [Flin] using h_lip 0 s hs x y
    have heq (t : Icc a b) :
        h t = ∫ s in a..(t : ℝ), A (Set.projIcc a b hab s) (h (Set.projIcc a b hab s)) :=
      sub_eq_zero.mp ((hL_apply h t).symm.trans (congrArg (fun w : C(Icc a b, E) ↦ w t) hh))
    let H : ℝ → E := fun r ↦ h (Set.projIcc a b hab r)
    have hH_cont : Continuous H := h.continuous.comp continuous_projIcc
    have hH_a : H a = 0 := by
      have ha0 := heq ⟨a, left_mem_Icc.mpr hab⟩; rw [intervalIntegral.integral_same] at ha0
      simpa [H, Set.projIcc_of_mem hab (left_mem_Icc.mpr hab)] using ha0
    have hH_deriv : ∀ r ∈ Ioo a b, HasDerivAt H (Flin r (H r)) r := fun r hr ↦ by
      have hgc : Continuous fun s : ℝ ↦ Flin s (H s) :=
        (A.continuous.comp continuous_projIcc).clm_apply hH_cont
      refine (hgc.integral_hasStrictDerivAt a r).hasDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) fun s hs ↦ by
          simpa only [H, Flin, Set.projIcc_of_mem hab hs] using heq ⟨s, hs⟩)
    have hH_flow := ODE.eq_nonautFlow_of_hasDerivAt (left_mem_Icc.mpr hab) hF_cont hF_lip
      hH_cont.continuousOn hH_a hH_deriv
    ext t
    simpa only [H, Set.projIcc_of_mem hab t.2, ContinuousMap.zero_apply] using
      (hH_flow t.2).trans ((ODE.eq_nonautFlow_of_hasDerivAt (left_mem_Icc.mpr hab) hF_cont hF_lip
        (γ := fun _ ↦ (0 : E)) continuousOn_const rfl fun r _ ↦ by
          simpa [Flin] using hasDerivAt_const r (0 : E)) t.2).symm
  have hsurj : L.range = ⊤ := by
    rw [LinearMap.range_eq_top]; intro g
    let g_ext : ℝ → E := fun s ↦ g (Set.projIcc a b hab s)
    let Faff : ℝ → E → E := fun s y ↦ A (Set.projIcc a b hab s) (y + g_ext s)
    have hF_cont : ContinuousOn (uncurry Faff) (Icc a b ×ˢ univ) :=
      ((A.continuous.comp (continuous_projIcc.comp continuous_fst)).clm_apply
        (continuous_snd.add
          (g.continuous.comp (continuous_projIcc.comp continuous_fst)))).continuousOn
    let z : ℝ → E := ODE.nonautFlow Faff a b a 0
    let h : C(Icc a b, E) := ⟨fun t ↦ z t + g t,
      ((ODE.continuousOn_nonautFlow (left_mem_Icc.mpr hab) hF_cont (h_lip g_ext) 0).comp_continuous
        continuous_subtype_val Subtype.prop).add g.continuous⟩
    refine ⟨h, ?_⟩; ext t; rw [show (L.toLinearMap h) t = L h t from rfl, hL_apply]
    have hz_int := ODE.nonautFlow_eq_integral (left_mem_Icc.mpr hab) hF_cont (h_lip g_ext) 0 t.2
    rw [zero_add] at hz_int
    rw [show (∫ s in a..(t : ℝ), A (Set.projIcc a b hab s) (h (Set.projIcc a b hab s))) =
        ∫ s in a..(t : ℝ), Faff s (z s) from intervalIntegral.integral_congr fun s hs ↦ by
      simp [h, Faff, g_ext, Set.projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) t.2 hs)],
      ← hz_int]
    exact add_sub_cancel_left (z t) (g t)
  exact ⟨ContinuousLinearEquiv.ofBijective L hinj hsurj, rfl⟩

private lemma fderiv_split_prod {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s) {p₀ : P} {x : E} (hx : (p₀, x) ∈ s)
    (v : P) (w : E) :
    fderiv ℝ F (p₀, x) (v, w) =
      fderiv ℝ (fun y ↦ F (p₀, y)) x w + fderiv ℝ (fun p ↦ F (p, x)) p₀ v := by
  have hdiff := (hF.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hy : fderiv ℝ (fun y ↦ F (p₀, y)) x =
      (fderiv ℝ F (p₀, x)).comp (ContinuousLinearMap.inr ℝ P E) :=
    (hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p₀ x)).fderiv
  have hp : fderiv ℝ (fun p ↦ F (p, x)) p₀ =
      (fderiv ℝ F (p₀, x)).comp (ContinuousLinearMap.inl ℝ P E) :=
    (hdiff.hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_left p₀ x)).fderiv
  rw [hy, hp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inl_apply, ← map_add]
  congr 1; ext <;> simp

private lemma continuous_fderiv_snd_along {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s) {p₀ : P} {c : ℝ → E}
    (hc_cont : Continuous c) (hc_mem : ∀ r, (p₀, c r) ∈ s) :
    Continuous fun r ↦ fderiv ℝ (fun y ↦ F (p₀, y)) (c r) :=
  (((ContinuousLinearMap.compL ℝ E (P × E) E).flip (ContinuousLinearMap.inr ℝ P E)).continuous.comp
    ((hF.continuousOn_fderiv_of_isOpen hs le_rfl).comp_continuous
      (continuous_const.prodMk hc_cont) hc_mem)).congr fun r ↦
    (((hF.contDiffAt (hs.mem_nhds (hc_mem r))).differentiableAt one_ne_zero).hasFDerivAt.comp
      (c r) (hasFDerivAt_prodMk_right p₀ (c r))).fderiv.symm

private lemma continuous_fderiv_fst_along {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s) {p₀ : P} {c : ℝ → E}
    (hc_cont : Continuous c) (hc_mem : ∀ r, (p₀, c r) ∈ s) :
    Continuous fun r ↦ fderiv ℝ (fun p ↦ F (p, c r)) p₀ :=
  (((ContinuousLinearMap.compL ℝ P (P × E) E).flip (ContinuousLinearMap.inl ℝ P E)).continuous.comp
    ((hF.continuousOn_fderiv_of_isOpen hs le_rfl).comp_continuous
      (continuous_const.prodMk hc_cont) hc_mem)).congr fun r ↦
    (((hF.contDiffAt (hs.mem_nhds (hc_mem r))).differentiableAt one_ne_zero).hasFDerivAt.comp
      p₀ (hasFDerivAt_prodMk_left p₀ (c r))).fderiv.symm

private lemma extend_backward_sol_to_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → E →L[ℝ] E} {p : ℝ → E}
    (hp_dIcc : ∀ t ∈ Icc a b, HasDerivWithinAt p (M t (p t)) (Icc a b) t) :
    ∃ pExt : ℝ → E, EqOn pExt p (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt pExt (M t (pExt t)) t := by
  have haff (c : ℝ) : HasDerivAt (fun r ↦ p c + (r - c) • M c (p c)) (M c (p c)) c := by
    simpa using (((hasDerivAt_id c).sub_const c).smul_const (M c (p c))).const_add (p c)
  rcases eq_or_lt_of_le hab with h_eq | hlt
  · let pExt : ℝ → E := fun t ↦ p a + (t - a) • M a (p a)
    refine ⟨pExt, fun t ht ↦ by simp [pExt, le_antisymm (h_eq ▸ ht.2) ht.1], fun t ht ↦ ?_⟩
    obtain rfl : t = a := le_antisymm (h_eq ▸ ht.2) ht.1
    simpa [pExt] using haff t
  · let pExt : ℝ → E := fun t ↦
      if t < a then p a + (t - a) • M a (p a)
      else if t ≤ b then p t else p b + (t - b) • M b (p b)
    have heq_Icc : EqOn pExt p (Icc a b) := fun t ht ↦ by simp [pExt, not_lt_of_ge ht.1, ht.2]
    refine ⟨pExt, heq_Icc, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · rw [heq_Icc ht, ← hta]
      have hleft : HasDerivWithinAt pExt (M a (p a)) (Iic a) a :=
        (haff a).hasDerivWithinAt.congr (fun r hr ↦ by
          rcases eq_or_lt_of_le hr with r_eq | hra
          · rw [r_eq]; simp [pExt, hlt.le]
          · simp [pExt, hra]) (by simp [pExt, hlt.le])
      have hright : HasDerivWithinAt pExt (M a (p a)) (Ici a) a := by
        rw [← hasDerivWithinAt_inter (Iio_mem_nhds hlt), show Ici a ∩ Iio b = Ico a b from rfl]
        exact ((hp_dIcc a (left_mem_Icc.mpr hab)).mono Ico_subset_Icc_self).congr
          (fun r hr ↦ heq_Icc ⟨hr.1, hr.2.le⟩) (heq_Icc (left_mem_Icc.mpr hab))
      simpa [Iic_union_Ici] using hleft.union hright
    · rcases eq_or_lt_of_le ht.2 with htb | htb
      · rw [heq_Icc ht, htb]
        have hright : HasDerivWithinAt pExt (M b (p b)) (Ici b) b :=
          (haff b).hasDerivWithinAt.congr (fun r hr ↦ by
            rcases eq_or_lt_of_le hr with r_eq | hrb
            · rw [← r_eq]; simp [pExt, not_lt_of_ge hlt.le]
            · simp [pExt, not_lt_of_ge (hlt.le.trans hr), not_le_of_gt hrb])
            (by simp [pExt, not_lt_of_ge hlt.le])
        have hleft : HasDerivWithinAt pExt (M b (p b)) (Iic b) b := by
          rw [← hasDerivWithinAt_inter (Ioi_mem_nhds hlt),
            show Iic b ∩ Ioi a = Ioc a b from Set.inter_comm _ _]
          exact ((hp_dIcc b (right_mem_Icc.mpr hab)).mono Ioc_subset_Icc_self).congr
            (fun r hr ↦ heq_Icc ⟨hr.1.le, hr.2⟩) (heq_Icc (right_mem_Icc.mpr hab))
        simpa [Iic_union_Ici] using hleft.union hright
      · rw [heq_Icc ht]
        exact ((hp_dIcc t ht).hasDerivAt (Icc_mem_nhds hta htb)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds hta htb) fun r hr ↦ heq_Icc hr)

private lemma picard_integral_hasDerivAt {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {s : Set (P × E)} {F : P × E → E} (hF : ContinuousOn F s)
    {p : P} {η : ℝ → E} (hη_cont : ContinuousOn η (Icc a b))
    (hη_mem : ∀ t ∈ Icc a b, (p, η t) ∈ s)
    (hη_sol : ∀ t ∈ Icc a b, η t = η a + ∫ r in a..t, F (p, η r)) :
    ∀ t ∈ Ioo a b, HasDerivAt η (F (p, η t)) t := by
  let η₀ : ℝ → E := fun r ↦ η (Set.projIcc a b hab r)
  have hF_cont : Continuous fun r ↦ F (p, η₀ r) :=
    hF.comp_continuous (continuous_const.prodMk
      (hη_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun r ↦ (Set.projIcc a b hab r).2)) fun r ↦ hη_mem _ (Set.projIcc a b hab r).2
  intro t ht
  have hprim := (hF_cont.integral_hasStrictDerivAt a t).hasDerivAt.const_add (η a)
  rw [show η₀ t = η t from by simp [η₀, Set.projIcc_of_mem hab (Ioo_subset_Icc_self ht)]] at hprim
  refine hprim.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ ?_)
  rw [hη_sol r hr]
  exact congrArg (η a + ·) (intervalIntegral.integral_congr fun u hu ↦ by
    simp [η₀, Set.projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hr hu)])

private lemma eqOn_of_contDiffOn_ode {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {s : Set (P × E)} (hs : IsOpen s) {F : P × E → E} (hF : ContDiffOn ℝ 1 F s)
    {p : P} {x₀ : E} {η₁ η₂ : ℝ → E}
    (h₁_cont : ContinuousOn η₁ (Icc a b)) (h₁_a : η₁ a = x₀)
    (h₁_mem : ∀ t ∈ Icc a b, (p, η₁ t) ∈ s)
    (h₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt η₁ (F (p, η₁ t)) t)
    (h₂_cont : ContinuousOn η₂ (Icc a b)) (h₂_a : η₂ a = x₀)
    (h₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt η₂ (F (p, η₂ t)) t) :
    EqOn η₁ η₂ (Icc a b) := by
  classical
  by_contra hne; change ¬ ∀ t ∈ Icc a b, η₁ t = η₂ t at hne; push Not at hne
  obtain ⟨t₁, ht₁, hne₁⟩ := hne
  let T : Set ℝ := {t ∈ Icc a b | η₁ t ≠ η₂ t}
  have hT_ne : T.Nonempty := ⟨t₁, ht₁, hne₁⟩
  have hT_bdd : BddBelow T := ⟨a, fun _ ht ↦ ht.1.1⟩
  let t₀ := sInf T
  have ht₀_a : a ≤ t₀ := le_csInf hT_ne fun _ ht ↦ ht.1.1
  have ht₀_b : t₀ ≤ b := (csInf_le hT_bdd ⟨ht₁, hne₁⟩).trans ht₁.2
  have ht₀_mem : t₀ ∈ Icc a b := ⟨ht₀_a, ht₀_b⟩
  have heq_before : ∀ t ∈ Ico a t₀, η₁ t = η₂ t := fun t ht ↦ by
    by_contra h
    exact absurd (csInf_le hT_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_b⟩, h⟩) (not_le_of_gt ht.2)
  have heq_t₀ : η₁ t₀ = η₂ t₀ := by
    rcases eq_or_lt_of_le ht₀_a with h_eq | h_lt
    · rw [← h_eq, h₁_a, h₂_a]
    · have hnhds_le : 𝓝[<] t₀ ≤ 𝓝[Icc a b] t₀ := le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT h_lt)
          fun r hr ↦ ⟨hr.1.le, hr.2.le.trans ht₀_b⟩))
      exact tendsto_nhds_unique ((h₁_cont t₀ ht₀_mem).tendsto.mono_left hnhds_le)
        (((h₂_cont t₀ ht₀_mem).tendsto.mono_left hnhds_le).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT h_lt)
            fun r hr ↦ (heq_before r ⟨hr.1.le, hr.2⟩).symm))
  have ht₀_lt_b : t₀ < b := lt_of_le_of_ne ht₀_b fun h_eq ↦
    hne₁ ((le_antisymm ht₁.2 (h_eq ▸ csInf_le hT_bdd ⟨ht₁, hne₁⟩)) ▸ h_eq ▸ heq_t₀)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hs (p, η₁ t₀) (h₁_mem t₀ ht₀_mem)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hF.continuousOn_fderiv_of_isOpen hs le_rfl (p, η₁ t₀)
      (h₁_mem t₀ ht₀_mem)).norm.tendsto).eventually
        (Iio_mem_nhds (lt_add_one ‖fderiv ℝ F (p, η₁ t₀)‖)))
  let r := min r₀ r₁; let L := ‖fderiv ℝ F (p, η₁ t₀)‖ + 1
  have hr : 0 < r := lt_min hr₀ hr₁
  have hF_lip : ∀ u ∈ Metric.ball (η₁ t₀) r, ∀ w ∈ Metric.ball (η₁ t₀) r,
      ‖F (p, u) - F (p, w)‖ ≤ L * ‖u - w‖ := by
    intro u hu w hw
    have hball_prod (y : E) (hy : y ∈ Metric.ball (η₁ t₀) r) : dist (p, y) (p, η₁ t₀) < r := by
      rw [Metric.mem_ball] at hy; rw [Prod.dist_eq, dist_self]; exact max_lt hr hy
    have hmem_s (y : E) (hy : y ∈ Metric.ball (η₁ t₀) r) : (p, y) ∈ s :=
      hball₀ (Metric.mem_ball.mpr ((hball_prod y hy).trans_le (min_le_left _ _)))
    refine (convex_ball (η₁ t₀) r).norm_image_sub_le_of_norm_fderiv_le (f := fun y ↦ F (p, y))
      (fun y hy ↦ ((hF.contDiffAt (hs.mem_nhds (hmem_s y hy))).differentiableAt
        one_ne_zero).comp y (differentiableAt_const p |>.prodMk differentiableAt_id))
      (fun y hy ↦ ?_) hw hu
    have hdiff := (hF.contDiffAt (hs.mem_nhds (hmem_s y hy))).differentiableAt one_ne_zero
    rw [show fderiv ℝ (fun y ↦ F (p, y)) y =
        (fderiv ℝ F (p, y)).comp (ContinuousLinearMap.inr ℝ P E) from
      (hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hbd := (hball₁ ⟨Metric.mem_ball.mpr ((hball_prod y hy).trans_le (min_le_right _ _)),
      hmem_s y hy⟩).le
    calc ‖((fderiv ℝ F (p, y)).comp (ContinuousLinearMap.inr ℝ P E)) v‖
      _ ≤ ‖fderiv ℝ F (p, y)‖ * ‖(0, v)‖ := (fderiv ℝ F (p, y)).le_opNorm _
      _ ≤ L * ‖v‖ := by
          rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)]
          exact mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
  have h1_tend : ∀ᶠ t in 𝓝[Icc a b] t₀, η₁ t ∈ Metric.ball (η₁ t₀) r :=
    (h₁_cont t₀ ht₀_mem).tendsto (Metric.ball_mem_nhds (η₁ t₀) hr)
  have h2_tend : ∀ᶠ t in 𝓝[Icc a b] t₀, η₂ t ∈ Metric.ball (η₁ t₀) r := by
    rw [heq_t₀]; exact (h₂_cont t₀ ht₀_mem).tendsto (Metric.ball_mem_nhds (η₂ t₀) hr)
  obtain ⟨δ₀, hδ₀, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (h1_tend.and h2_tend)
  let δ := min (δ₀ / 2) ((b - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr ht₀_lt_b))
  have hsub_Icc : Icc t₀ (t₀ + δ) ⊆ Icc a b := fun t ht ↦
    ⟨ht₀_a.trans ht.1, ht.2.trans (by linarith [min_le_right (δ₀ / 2) ((b - t₀) / 2)])⟩
  have hsub_Ioo : Ioo t₀ (t₀ + δ) ⊆ Ioo a b := fun t ht ↦
    ⟨ht₀_a.trans_lt ht.1, ht.2.trans_le (by linarith [min_le_right (δ₀ / 2) ((b - t₀) / 2)])⟩
  have hsub_ball (t : ℝ) (ht : t ∈ Icc t₀ (t₀ + δ)) :=
    hδ_ball ⟨(by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
                 linarith [ht.2, min_le_left (δ₀ / 2) ((b - t₀) / 2)]), hsub_Icc ht⟩
  have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := fun _ y ↦ F (p, y))
    (v₂ := fun _ y ↦ F (p, y)) (s := fun _ ↦ Metric.ball (η₁ t₀) r) (L := L) (δ := 0)
    (h₁_cont.mono hsub_Icc) (fun t ht ↦ h₁_deriv t (hsub_Ioo ht))
    (fun t ht ↦ (hsub_ball t (Ioo_subset_Icc_self ht)).1) (h₂_cont.mono hsub_Icc)
    (fun t ht ↦ h₂_deriv t (hsub_Ioo ht)) (fun t ht ↦ (hsub_ball t (Ioo_subset_Icc_self ht)).2)
    (fun _ _ u hu w hw ↦ hF_lip u hu w hw) (fun _ _ ↦ by simp)
  have hle_T : t₀ + δ ≤ t₀ := le_csInf hT_ne fun t ht ↦ by
    by_contra hlt; push Not at hlt
    rcases le_or_gt t₀ t with hle | hgt
    · have hbd := hgr t ⟨hle, hlt.le⟩
      rw [heq_t₀, sub_self, norm_zero, gronwallBound_ε0_δ0] at hbd
      exact ht.2 (sub_eq_zero.mp (norm_le_zero_iff.mp hbd))
    · exact ht.2 (heq_before t ⟨ht.1.1, hgt⟩)
  linarith

end InternalHelpers

/-! ### 2. First-Order Variational ODE and Adjoint Gradient Identity -/

section AdjointVariationalGradient

/-- **Variational ODE for a differentiable parametric trajectory family.** If
`γ : P → C(Icc a b, E)` is Fréchet differentiable at `p₀` with derivative `Dγ`, stays in the
open `C¹` domain `s` at `p₀`, and solves `γ p t = x₀ + ∫ r in a..t, F(p, γ p r)` near `p₀`,
then for every parameter perturbation `v : P`, the path sensitivity `t ↦ Dγ v t` is continuous on
`[a, b]`, vanishes at `a`, and solves the linear nonautonomous variational ODE
`y'(t) = D_x F(p₀, γ p₀ t)(y(t)) + D_p F(p₀, γ p₀ t)(v)` on `[a, b]` (within `[a, b]`) and on
`(a, b)`. -/
theorem variational_ode_of_hasFDerivAt_param_ode
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s)
    {p₀ : P} {x₀ : E} {γ : P → C(Icc a b, E)} {Dγ : P →L[ℝ] C(Icc a b, E)}
    (hγ_diff : HasFDerivAt γ Dγ p₀)
    (hγ_mem : ∀ t : Icc a b, (p₀, γ p₀ t) ∈ s)
    (hγ_sol : ∀ᶠ p in 𝓝 p₀, ∀ t : Icc a b,
      γ p t = x₀ + ∫ r in a..(t : ℝ), F (p, γ p (Set.projIcc a b hab r)))
    (v : P) :
    ContinuousOn (fun t : ℝ ↦ Dγ v (Set.projIcc a b hab t)) (Icc a b) ∧
    Dγ v ⟨a, left_mem_Icc.mpr hab⟩ = 0 ∧
    (∀ t : ℝ, ∀ ht : t ∈ Icc a b,
      HasDerivWithinAt (fun r : ℝ ↦ Dγ v (Set.projIcc a b hab r))
        (fderiv ℝ (fun y ↦ F (p₀, y)) (γ p₀ ⟨t, ht⟩) (Dγ v ⟨t, ht⟩) +
          fderiv ℝ (fun p ↦ F (p, γ p₀ ⟨t, ht⟩)) p₀ v) (Icc a b) t) ∧
    (∀ t : ℝ, ∀ ht : t ∈ Ioo a b,
      HasDerivAt (fun r : ℝ ↦ Dγ v (Set.projIcc a b hab r))
        (fderiv ℝ (fun y ↦ F (p₀, y)) (γ p₀ ⟨t, Ioo_subset_Icc_self ht⟩)
            (Dγ v ⟨t, Ioo_subset_Icc_self ht⟩) +
          fderiv ℝ (fun p ↦ F (p, γ p₀ ⟨t, Ioo_subset_Icc_self ht⟩)) p₀ v) t) := by
  let pp : P × C(Icc a b, E) →L[ℝ] C(Icc a b, P × E) := paramPathPair (Icc a b)
  let pairMap : P → C(Icc a b, P × E) := fun p ↦ pp (p, γ p)
  have hmem₀ : ∀ t : Icc a b, pairMap p₀ t ∈ s := fun t ↦ by
    dsimp only [pairMap, pp]; rw [paramPathPair_apply]; exact hγ_mem t
  have hpair_diff : HasFDerivAt pairMap (pp.comp ((ContinuousLinearMap.id ℝ P).prod Dγ)) p₀ :=
    pp.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀ : HasFDerivAt (fun p : P ↦ p) _ p₀).prodMk hγ_diff)
  let Θ : C(Icc a b, P × E) → C(Icc a b, E) := fun h ↦ ContinuousMap.mkD (fun t ↦ F (h t)) 0
  have hΘ_near : ∀ᶠ h in 𝓝 (pairMap p₀), ∀ t : Icc a b, Θ h t = F (h t) :=
    (ContinuousMap.eventually_mapsTo isCompact_univ hs fun t _ ↦ hmem₀ t).mono fun h hh _ ↦
      ContinuousMap.mkD_apply_of_continuous
        (hF.continuousOn.comp_continuous h.continuous fun τ ↦ hh (mem_univ τ))
  let Iop := ContinuousMap.intervalIntegralOperator (E := E) a b hab
  let DF₀ : C(Icc a b, (P × E) →L[ℝ] E) := ⟨fun t ↦ fderiv ℝ F (pairMap p₀ t),
    (hF.continuousOn_fderiv_of_isOpen hs le_rfl).comp_continuous (pairMap p₀).continuous hmem₀⟩
  have hRHS_diff : HasFDerivAt
      (fun p ↦ ContinuousMap.const (Icc a b) x₀ + Iop (Θ (pairMap p)))
      (Iop.comp ((ContinuousMap.applyContinuousLinearMap DF₀).comp
        (pp.comp ((ContinuousLinearMap.id ℝ P).prod Dγ)))) p₀ :=
    (Iop.hasFDerivAt.comp _ ((ContinuousMap.hasFDerivAt_of_eventually_apply_eq hs hF
      (g := pairMap p₀) hmem₀ hΘ_near).comp p₀ hpair_diff)).const_add _
  have hγ_ev_RHS : γ =ᶠ[𝓝 p₀] fun p ↦ ContinuousMap.const (Icc a b) x₀ + Iop (Θ (pairMap p)) := by
    have hpair_mem : ∀ᶠ p in 𝓝 p₀, ∀ t : Icc a b, (p, γ p t) ∈ s :=
      (hpair_diff.continuousAt.eventually
        (ContinuousMap.eventually_mapsTo isCompact_univ hs fun t _ ↦ hmem₀ t)).mono
          fun p hp t ↦ by simpa [pairMap, pp] using hp (mem_univ t)
    filter_upwards [hγ_sol, hpair_mem] with p hp_sol hp_mem
    ext t
    have hcont : Continuous fun τ : Icc a b ↦ F (p, γ p τ) :=
      hF.continuousOn.comp_continuous (continuous_const.prodMk (γ p).continuous) hp_mem
    have hmk : Θ (pairMap p) = ⟨fun τ ↦ F (p, γ p τ), hcont⟩ := ContinuousMap.ext fun τ ↦ by
      simp only [Θ, pairMap, pp, paramPathPair_apply]
      exact ContinuousMap.mkD_apply_of_continuous hcont
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, Iop, hmk,
      ContinuousMap.intervalIntegralOperator_apply, ContinuousMap.coe_mk]
    exact hp_sol t
  have hDγ_eq := hγ_diff.unique (hRHS_diff.congr_of_eventuallyEq hγ_ev_RHS)
  let y : ℝ → E := fun r ↦ Dγ v (Set.projIcc a b hab r)
  have hy_cont : Continuous y := (Dγ v).continuous.comp continuous_projIcc
  let g_int : ℝ → E := fun r ↦ fderiv ℝ F (p₀, γ p₀ (Set.projIcc a b hab r)) (v, y r)
  have hg_cont : Continuous g_int :=
    ((hF.continuousOn_fderiv_of_isOpen hs le_rfl).comp_continuous
      (continuous_const.prodMk ((γ p₀).continuous.comp continuous_projIcc))
      fun _ ↦ hγ_mem _).clm_apply (continuous_const.prodMk hy_cont)
  have hy_eq (t : Icc a b) : Dγ v t = ∫ r in a..(t : ℝ), g_int r := by
    simpa [Iop, g_int, y, pairMap, pp, DF₀] using
      congrArg (fun L : P →L[ℝ] C(Icc a b, E) ↦ L v t) hDγ_eq
  have hy_deriv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt y
        (fderiv ℝ (fun y ↦ F (p₀, y)) (γ p₀ ⟨t, ht⟩) (Dγ v ⟨t, ht⟩) +
          fderiv ℝ (fun p ↦ F (p, γ p₀ ⟨t, ht⟩)) p₀ v) (Icc a b) t := by
    have hprim : HasDerivWithinAt (fun r ↦ ∫ s in a..r, g_int s) (g_int t) (Icc a b) t :=
      (hg_cont.integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt
    rw [show g_int t = fderiv ℝ (fun y ↦ F (p₀, y)) (γ p₀ ⟨t, ht⟩) (Dγ v ⟨t, ht⟩) +
        fderiv ℝ (fun p ↦ F (p, γ p₀ ⟨t, ht⟩)) p₀ v by
      simp only [g_int, y, Set.projIcc_of_mem hab ht]
      exact fderiv_split_prod hs hF (hγ_mem ⟨t, ht⟩) v (Dγ v ⟨t, ht⟩)] at hprim
    exact hprim.congr (fun r hr ↦ by simpa [y, Set.projIcc_of_mem hab hr] using hy_eq ⟨r, hr⟩)
      (by simpa [y, Set.projIcc_of_mem hab ht] using hy_eq ⟨t, ht⟩)
  refine ⟨hy_cont.continuousOn, ?_, hy_deriv, fun t ht ↦ ?_⟩
  · simpa only [intervalIntegral.integral_same] using hy_eq ⟨a, left_mem_Icc.mpr hab⟩
  · exact (hy_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Adjoint gradient identity for parametric ODE terminal costs.** Under the hypotheses of
`Dynamics.variational_ode_of_hasFDerivAt_param_ode`, if `g : E → ℝ` has gradient `g_grad` at the
terminal state `γ p₀ b` and `V : ℝ → E` solves the backward adjoint ODE
`V'(t) = -(D_x F(p₀, γ p₀ t))^* V(t)` on `(a, b)` with `ContinuousOn V [a, b]` and
`V b = g_grad`, then `p ↦ g(γ p b)` has gradient `∫ t in a..b, (D_p F(p₀, γ p₀ t))^* V(t)` at
`p₀`. -/
theorem hasGradientAt_terminalCost_of_adjoint
    {P E : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s)
    {p₀ : P} {x₀ : E} {γ : P → C(Icc a b, E)} {Dγ : P →L[ℝ] C(Icc a b, E)}
    (hγ_diff : HasFDerivAt γ Dγ p₀)
    (hγ_mem : ∀ t : Icc a b, (p₀, γ p₀ t) ∈ s)
    (hγ_sol : ∀ᶠ p in 𝓝 p₀, ∀ t : Icc a b,
      γ p t = x₀ + ∫ r in a..(t : ℝ), F (p, γ p (Set.projIcc a b hab r)))
    {g : E → ℝ} {g_grad : E}
    (hg_grad : HasGradientAt g g_grad (γ p₀ ⟨b, right_mem_Icc.mpr hab⟩))
    {V : ℝ → E} (hV_cont : ContinuousOn V (Icc a b))
    (hV_deriv : ∀ t ∈ Ioo a b, HasDerivAt V
      (-((fderiv ℝ (fun y ↦ F (p₀, y)) (γ p₀ (Set.projIcc a b hab t))).adjoint (V t))) t)
    (hV_term : V b = g_grad) :
    HasGradientAt (fun p ↦ g (γ p ⟨b, right_mem_Icc.mpr hab⟩))
      (∫ t in a..b,
        (fderiv ℝ (fun p ↦ F (p, γ p₀ (Set.projIcc a b hab t))) p₀).adjoint (V t)) p₀ := by
  let A : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun y ↦ F (p₀, y)) (γ p₀ (Set.projIcc a b hab t))
  let B : ℝ → P →L[ℝ] E := fun t ↦ fderiv ℝ (fun p ↦ F (p, γ p₀ (Set.projIcc a b hab t))) p₀
  have hγ_proj_cont : Continuous fun r : ℝ ↦ γ p₀ (Set.projIcc a b hab r) :=
    (γ p₀).continuous.comp continuous_projIcc
  have hA_cont := continuous_fderiv_snd_along hs hF hγ_proj_cont fun _ ↦ hγ_mem _
  have hB_cont := continuous_fderiv_fst_along hs hF hγ_proj_cont fun _ ↦ hγ_mem _
  obtain ⟨V₀, -, hV₀_b, hV₀_dIcc, -, hV₀_uniq⟩ := ODE.existsUnique_backward_linear_sol_on_Icc
    (F := fun _ ↦ (0 : E)) hab
    (ContinuousLinearMap.adjoint.continuous.comp hA_cont).neg.continuousOn
    continuousOn_const g_grad
  have hV_eq_V₀ := hV₀_uniq V hV_cont hV_term fun t ht ↦ by simpa [A, add_zero] using hV_deriv t ht
  obtain ⟨Vext, hVext_eq, hVext_deriv⟩ := extend_backward_sol_to_hasDerivAt hab
    (M := fun t ↦ -(A t).adjoint) fun t ht ↦ by simpa [add_zero] using hV₀_dIcc t ht
  have hBadj_int : IntervalIntegrable (fun t ↦ (B t).adjoint (V t)) volume a b :=
    ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB_cont.continuousOn).clm_apply
      hV_cont).intervalIntegrable_of_Icc hab
  let G : P := ∫ t in a..b, (B t).adjoint (V t)
  let ev : C(Icc a b, E) →L[ℝ] E := ContinuousMap.evalCLM (R := ℝ) ⟨b, right_mem_Icc.mpr hab⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hg_grad.hasFDerivAt.comp p₀ (ev.hasFDerivAt.comp p₀ hγ_diff)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  obtain ⟨hy_cont, hy_a, -, hy_dIoo⟩ :=
    variational_ode_of_hasFDerivAt_param_ode hab hs hF hγ_diff hγ_mem hγ_sol v
  let y : ℝ → E := fun r ↦ Dγ v (Set.projIcc a b hab r)
  have hid := adjoint_variational_identity (H := E) (U := P) hab hA_cont.continuousOn
    (g_x := fun _ ↦ (0 : E)) (p := Vext) (y := y) (g_f := g_grad) (δu := fun _ ↦ v)
    (F_y := ∅) continuousOn_const (fun t ht ↦ by simpa using hVext_deriv t ht)
    (by rw [hVext_eq (right_mem_Icc.mpr hab), hV₀_b]) (by simpa [y] using hy_a)
    hy_cont ((hB_cont.clm_apply continuous_const).intervalIntegrable a b) (fun t ht ↦ by
      simpa [A, B, y, Set.projIcc_of_mem hab (Ioo_subset_Icc_self ht.1)] using hy_dIoo t ht.1)
  simp only [inner_zero_left, intervalIntegral.integral_zero, zero_add] at hid
  calc ((InnerProductSpace.toDual ℝ E g_grad).comp (ev.comp Dγ)) v
    _ = inner ℝ g_grad (y b) := by simp [ev, y]
    _ = ∫ t in a..b, inner ℝ (Vext t) (B t v) := hid
    _ = ∫ t in a..b, inner ℝ (V t) (B t v) := intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; rw [(hVext_eq ht).trans (hV_eq_V₀ ht).symm]
    _ = ∫ t in a..b, InnerProductSpace.toDual ℝ P v ((B t).adjoint (V t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [← ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_apply_apply,
            real_inner_comm]
    _ = InnerProductSpace.toDual ℝ P G v := by
        rw [(InnerProductSpace.toDual ℝ P v).intervalIntegral_comp_comm hBadj_int,
          InnerProductSpace.toDual_apply_apply, real_inner_comm]
        rw [InnerProductSpace.toDual_apply_apply]

/-- Gradient equality form of `Dynamics.hasGradientAt_terminalCost_of_adjoint`. -/
theorem gradient_terminalCost_of_adjoint
    {P E : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s)
    {p₀ : P} {x₀ : E} {γ : P → C(Icc a b, E)} {Dγ : P →L[ℝ] C(Icc a b, E)}
    (hγ_diff : HasFDerivAt γ Dγ p₀)
    (hγ_mem : ∀ t : Icc a b, (p₀, γ p₀ t) ∈ s)
    (hγ_sol : ∀ᶠ p in 𝓝 p₀, ∀ t : Icc a b,
      γ p t = x₀ + ∫ r in a..(t : ℝ), F (p, γ p (Set.projIcc a b hab r)))
    {g : E → ℝ} {g_grad : E}
    (hg_grad : HasGradientAt g g_grad (γ p₀ ⟨b, right_mem_Icc.mpr hab⟩))
    {V : ℝ → E} (hV_cont : ContinuousOn V (Icc a b))
    (hV_deriv : ∀ t ∈ Ioo a b, HasDerivAt V
      (-((fderiv ℝ (fun y ↦ F (p₀, y)) (γ p₀ (Set.projIcc a b hab t))).adjoint (V t))) t)
    (hV_term : V b = g_grad) :
    gradient (fun p ↦ g (γ p ⟨b, right_mem_Icc.mpr hab⟩)) p₀ =
      ∫ t in a..b, (fderiv ℝ (fun p ↦ F (p, γ p₀ (Set.projIcc a b hab t))) p₀).adjoint (V t) :=
  (hasGradientAt_terminalCost_of_adjoint hab hs hF hγ_diff hγ_mem hγ_sol hg_grad hV_cont
    hV_deriv hV_term).gradient

end AdjointVariationalGradient

/-! ### 3. Unconditional Smooth Parameter Dependence via the Implicit Function Theorem -/

section SmoothParameterDependence

/-- **Unconditional local `C¹` parameter dependence on open domains.** Let `s ⊆ P × E` be open,
`F : P × E → E` be `C¹` on `s`, and `x_star : ℝ → E` be a continuous base trajectory on `[a, b]`
(`a ≤ b`) staying in the `p₀`-slice of `s` and solving
`x_star t = x₀ + ∫ r in a..t, F(p₀, x_star r)`. Then there exist an open neighborhood `U` of `p₀`
and a `C¹` family `γ : P → C(Icc a b, E)` on `U` such that `γ p₀` agrees with `x_star` on
`[a, b]`, `(p, γ p t) ∈ s` and `γ p t = x₀ + ∫ r in a..t, F(p, γ p r)` for all `p ∈ U` and
`t ∈ [a, b]`, and `γ p` is the unique continuous solution on `[a, b]` starting at `x₀` and
remaining in `s`. -/
theorem exists_contDiffOn_autonomous_param_ode
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s)
    {p₀ : P} {x₀ : E} {x_star : ℝ → E}
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hx_mem : ∀ t ∈ Icc a b, (p₀, x_star t) ∈ s)
    (hx_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ r in a..t, F (p₀, x_star r)) :
    ∃ (U : Set P) (γ : P → C(Icc a b, E)),
      IsOpen U ∧ p₀ ∈ U ∧ ContDiffOn ℝ 1 γ U ∧
      (∀ t : Icc a b, γ p₀ t = x_star t) ∧
      (∀ p ∈ U, ∀ t : Icc a b, (p, γ p t) ∈ s) ∧
      (∀ p ∈ U, ∀ t : Icc a b,
        γ p t = x₀ + ∫ r in a..(t : ℝ), F (p, γ p (Set.projIcc a b hab r))) ∧
      (∀ p ∈ U, ∀ η : ℝ → E, ContinuousOn η (Icc a b) → η a = x₀ →
        (∀ t ∈ Icc a b, (p, η t) ∈ s) →
        (∀ t ∈ Ioo a b, HasDerivAt η (F (p, η t)) t) →
        ∀ t (ht : t ∈ Icc a b), η t = γ p ⟨t, ht⟩) := by
  let γ₀ : C(Icc a b, E) :=
    ⟨fun t : Icc a b ↦ x_star t, hx_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  let Ω : Set (P × C(Icc a b, E)) := {q | ∀ t : Icc a b, (q.1, q.2 t) ∈ s}
  have hΩ_open : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun q hq ↦
    ((paramPathPair (Icc a b) (P := P) (E := E)).continuous.continuousAt.eventually
      (ContinuousMap.eventually_mapsTo isCompact_univ hs fun t _ ↦ by simpa using hq t)).mono
        fun q' hq' t ↦ by simpa using hq' (mem_univ t)
  have hbase_mem : (p₀, γ₀) ∈ Ω := fun t ↦ hx_mem t t.2
  let Iop := ContinuousMap.intervalIntegralOperator (E := E) a b hab
  let R : P × C(Icc a b, E) → C(Icc a b, E) := fun q ↦
    q.2 - ContinuousMap.const (Icc a b) x₀ -
      Iop (ContinuousMap.mkD (fun t ↦ F (paramPathPair (Icc a b) q t)) 0)
  have hR_contDiff : ContDiffOn ℝ 1 R Ω := fun q hq ↦
    ((contDiffAt_snd.sub contDiffAt_const).sub
      ((ContinuousLinearMap.contDiff (Iop : C(Icc a b, E) →L[ℝ] C(Icc a b, E))).comp_contDiffAt q
        ((contDiffAt_one_mkD_comp hs hF (fun t ↦ by simpa using hq t) 0).comp q
          (paramPathPair (Icc a b) (P := P) (E := E)).contDiff.contDiffAt))).contDiffWithinAt
  have hR_eq_iff (q : P × C(Icc a b, E)) (hq : q ∈ Ω) :
      R q = 0 ↔ ∀ t : Icc a b,
        q.2 t = x₀ + ∫ r in a..(t : ℝ), F (q.1, q.2 (Set.projIcc a b hab r)) := by
    have hcont : Continuous fun t : Icc a b ↦ F (paramPathPair (Icc a b) q t) :=
      hF.continuousOn.comp_continuous (paramPathPair (Icc a b) q).continuous
        fun t ↦ by simpa using hq t
    dsimp only [R]; rw [ContinuousMap.mkD_of_continuous hcont, ContinuousMap.ext_iff]
    simp [Iop, sub_sub, sub_eq_zero]
  have hR_base : R (p₀, γ₀) = 0 := (hR_eq_iff (p₀, γ₀) hbase_mem).mpr fun t ↦ by
    have hcongr : ∫ r in a..(t : ℝ), F (p₀, γ₀ (Set.projIcc a b hab r)) =
        ∫ r in a..(t : ℝ), F (p₀, x_star r) := intervalIntegral.integral_congr fun r hr ↦ by
      simp [γ₀, Set.projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) t.2 hr)]
    rw [hcongr]; exact hx_sol t t.2
  let A₀ : C(Icc a b, E →L[ℝ] E) := ⟨fun t ↦ fderiv ℝ (fun y ↦ F (p₀, y)) (γ₀ t),
    (continuous_fderiv_snd_along hs hF (γ₀.continuous.comp continuous_projIcc)
      fun r ↦ hx_mem _ (Set.projIcc a b hab r).2).comp continuous_subtype_val |>.congr
        fun t ↦ by simp [Set.projIcc_of_mem hab t.2]⟩
  have hpartial : HasFDerivAt (fun η : C(Icc a b, E) ↦ R (p₀, η))
      (ContinuousLinearMap.id ℝ C(Icc a b, E) -
        Iop.comp (ContinuousMap.applyContinuousLinearMap A₀)) γ₀ := by
    let s₀ : Set E := {y : E | (p₀, y) ∈ s}
    have hs₀ : IsOpen s₀ := hs.preimage (continuous_const.prodMk continuous_id)
    have hF₀ : ContDiffOn ℝ 1 (fun y ↦ F (p₀, y)) s₀ :=
      hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy ↦ hy
    let N₀ : C(Icc a b, E) → C(Icc a b, E) := fun η ↦
      ContinuousMap.mkD (fun t ↦ F (paramPathPair (Icc a b) (p₀, η) t)) 0
    have hN₀_near : ∀ᶠ η in 𝓝 γ₀, ∀ t : Icc a b, N₀ η t = F (p₀, η t) :=
      (ContinuousMap.eventually_mapsTo isCompact_univ hs₀ fun (t : Icc a b) _ ↦ hx_mem t t.2).mono
        fun η hη _ ↦ by
          have hcont : Continuous fun τ : Icc a b ↦ F (p₀, η τ) :=
            hF₀.continuousOn.comp_continuous η.continuous fun τ ↦ hη (mem_univ τ)
          simpa [N₀] using ContinuousMap.mkD_apply_of_continuous hcont
    exact ((hasFDerivAt_id γ₀).sub_const _).sub (Iop.hasFDerivAt.comp γ₀
      (by refine (ContinuousMap.hasFDerivAt_of_eventually_apply_eq hs₀ hF₀
            (g := γ₀) (fun t ↦ hx_mem t t.2) hN₀_near).congr_fderiv ?_
          congr 1))
  have hR_at := hR_contDiff.contDiffAt (hΩ_open.mem_nhds hbase_mem)
  have hinv : (fderiv ℝ R (p₀, γ₀) ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)).IsInvertible := by
    rw [((hR_at.differentiableAt one_ne_zero).hasFDerivAt.comp γ₀
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀ γ₀)).unique hpartial]
    exact isInvertible_id_sub_intervalIntegral_comp hab A₀
  obtain ⟨U₀, hU₀_open, hp₀U₀, hγ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hR_contDiff hΩ_open hbase_mem
      one_ne_zero hinv
  let γ := hR_at.implicitFunction one_ne_zero hinv
  have hγ_self : γ p₀ = γ₀ := hR_at.implicitFunction_apply_self one_ne_zero hinv
  have hγ_mem_ev : ∀ᶠ p in 𝓝 p₀, (p, γ p) ∈ Ω :=
    (continuous_id.continuousAt.prodMk
      (hγ_cd.contDiffAt (hU₀_open.mem_nhds hp₀U₀)).continuousAt :
        ContinuousAt (fun p : P ↦ (p, γ p)) p₀).eventually
      (hΩ_open.mem_nhds (by dsimp only; rw [hγ_self]; exact hbase_mem))
  obtain ⟨V, hVsub, hVopen, hp₀V⟩ := mem_nhds_iff.mp
    (((hR_at.eventually_apply_implicitFunction one_ne_zero hinv).mono
      fun _ hp ↦ hp.trans hR_base).and hγ_mem_ev)
  refine ⟨U₀ ∩ V, γ, hU₀_open.inter hVopen, ⟨hp₀U₀, hp₀V⟩, hγ_cd.mono inter_subset_left,
    fun t ↦ by simp [hγ_self, γ₀], fun p hp t ↦ (hVsub hp.2).2 t,
    fun p hp ↦ (hR_eq_iff (p, γ p) (hVsub hp.2).2).mp (hVsub hp.2).1,
    fun p hp η hη_cont hη_a hη_mem hη_deriv t ht ↦ ?_⟩
  have hp_mem := (hVsub hp.2).2
  have hp_sol := (hR_eq_iff (p, γ p) hp_mem).mp (hVsub hp.2).1
  let ζ : ℝ → E := fun r ↦ γ p (Set.projIcc a b hab r)
  have hζ_cont : ContinuousOn ζ (Icc a b) := ((γ p).continuous.comp continuous_projIcc).continuousOn
  have hζ_a : ζ a = x₀ := by
    have ha0 := hp_sol ⟨a, left_mem_Icc.mpr hab⟩
    rw [intervalIntegral.integral_same, add_zero] at ha0
    simpa [ζ, Set.projIcc_of_mem hab (left_mem_Icc.mpr hab)] using ha0
  simpa [ζ, Set.projIcc_of_mem hab ht] using eqOn_of_contDiffOn_ode hs hF hη_cont hη_a hη_mem
    hη_deriv hζ_cont hζ_a (picard_integral_hasDerivAt hab hF.continuousOn hζ_cont
      (fun r _ ↦ hp_mem _) fun r hr ↦ by
        rw [hζ_a]; simpa only [ζ, Set.projIcc_of_mem hab hr] using hp_sol ⟨r, hr⟩) ht

/-- **Combined unconditional existence, uniqueness, and adjoint gradient identity.** Under the
hypotheses of `Dynamics.exists_contDiffOn_autonomous_param_ode` together with differentiability of
the terminal cost `g : E → ℝ` at `x_star b`, there exist an open neighborhood `U` of `p₀`, a
unique `C¹` local solution family `γ : P → C(Icc a b, E)`, and a unique backward co-state
`V : ℝ → E` with `V b = ∇g(x_star b)` such that `p ↦ g(γ p b)` has exact gradient
`∫ t in a..b, (D_p F(p₀, x_star t))^* V(t)` at `p₀`. -/
theorem exists_adjoint_and_hasGradientAt_terminalCost
    {P E : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {s : Set (P × E)} (hs : IsOpen s)
    {F : P × E → E} (hF : ContDiffOn ℝ 1 F s)
    {p₀ : P} {x₀ : E} {x_star : ℝ → E}
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hx_mem : ∀ t ∈ Icc a b, (p₀, x_star t) ∈ s)
    (hx_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ r in a..t, F (p₀, x_star r))
    {g : E → ℝ} (hg : DifferentiableAt ℝ g (x_star b)) :
    ∃ (U : Set P) (γ : P → C(Icc a b, E)) (V : ℝ → E),
      IsOpen U ∧ p₀ ∈ U ∧ ContDiffOn ℝ 1 γ U ∧
      (∀ t : Icc a b, γ p₀ t = x_star t) ∧
      (∀ p ∈ U, ∀ t : Icc a b, (p, γ p t) ∈ s) ∧
      (∀ p ∈ U, ∀ t : Icc a b,
        γ p t = x₀ + ∫ r in a..(t : ℝ), F (p, γ p (Set.projIcc a b hab r))) ∧
      (∀ p ∈ U, ∀ η : ℝ → E, ContinuousOn η (Icc a b) → η a = x₀ →
        (∀ t ∈ Icc a b, (p, η t) ∈ s) →
        (∀ t ∈ Ioo a b, HasDerivAt η (F (p, η t)) t) →
        ∀ t (ht : t ∈ Icc a b), η t = γ p ⟨t, ht⟩) ∧
      ContinuousOn V (Icc a b) ∧ V b = gradient g (x_star b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt V
        (-((fderiv ℝ (fun y ↦ F (p₀, y)) (x_star t)).adjoint (V t))) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt V
        (-((fderiv ℝ (fun y ↦ F (p₀, y)) (x_star t)).adjoint (V t))) t) ∧
      (∀ q : ℝ → E, ContinuousOn q (Icc a b) → q b = gradient g (x_star b) →
        (∀ t ∈ Ioo a b, HasDerivAt q
          (-((fderiv ℝ (fun y ↦ F (p₀, y)) (x_star t)).adjoint (q t))) t) →
        EqOn q V (Icc a b)) ∧
      HasGradientAt (fun p ↦ g (γ p ⟨b, right_mem_Icc.mpr hab⟩))
        (∫ t in a..b, (fderiv ℝ (fun p ↦ F (p, x_star t)) p₀).adjoint (V t)) p₀ ∧
      gradient (fun p ↦ g (γ p ⟨b, right_mem_Icc.mpr hab⟩)) p₀ =
        ∫ t in a..b, (fderiv ℝ (fun p ↦ F (p, x_star t)) p₀).adjoint (V t) := by
  obtain ⟨U, γ, hU_open, hp₀U, hγ_cd, hγ_base, hγ_mem, hγ_sol, hγ_uniq⟩ :=
    exists_contDiffOn_autonomous_param_ode hab hs hF hx_cont hx_mem hx_sol
  let x_ext : ℝ → E := fun t ↦ γ p₀ (Set.projIcc a b hab t)
  have hx_ext_eq {t : ℝ} (ht : t ∈ Icc a b) : x_ext t = x_star t := by
    simp [x_ext, Set.projIcc_of_mem hab ht, hγ_base]
  let M : ℝ → E →L[ℝ] E := fun t ↦ -(fderiv ℝ (fun y ↦ F (p₀, y)) (x_ext t)).adjoint
  have hM_cont : ContinuousOn M (Icc a b) := (ContinuousLinearMap.adjoint.continuous.comp
    (continuous_fderiv_snd_along hs hF ((γ p₀).continuous.comp continuous_projIcc)
      fun r ↦ hγ_mem p₀ hp₀U (Set.projIcc a b hab r))).neg.continuousOn
  obtain ⟨V, hV_cont, hV_b, hV_dIcc, hV_dIoo, hV_uniq⟩ :=
    ODE.existsUnique_backward_linear_sol_on_Icc (F := fun _ ↦ (0 : E)) hab hM_cont
      continuousOn_const (gradient g (x_star b))
  have hgrad := hasGradientAt_terminalCost_of_adjoint hab hs hF
    ((hγ_cd.contDiffAt (hU_open.mem_nhds hp₀U)).differentiableAt one_ne_zero).hasFDerivAt
    (hγ_mem p₀ hp₀U) (eventually_of_mem (hU_open.mem_nhds hp₀U) hγ_sol)
    (by simpa only [hγ_base ⟨b, right_mem_Icc.mpr hab⟩] using hg.hasGradientAt) hV_cont
    (fun t ht ↦ by simpa [M, x_ext, add_zero] using hV_dIoo t ht) hV_b
  rw [show ∫ t in a..b, (fderiv ℝ (fun p ↦ F (p, γ p₀ (Set.projIcc a b hab t))) p₀).adjoint (V t) =
      ∫ t in a..b, (fderiv ℝ (fun p ↦ F (p, x_star t)) p₀).adjoint (V t) from
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.projIcc_of_mem hab (uIcc_of_le hab ▸ ht), hγ_base]] at hgrad
  refine ⟨U, γ, V, hU_open, hp₀U, hγ_cd, hγ_base, hγ_mem, hγ_sol, hγ_uniq, hV_cont, hV_b,
    fun t ht ↦ by simpa [M, hx_ext_eq ht, add_zero] using hV_dIcc t ht,
    fun t ht ↦ by simpa [M, hx_ext_eq (Ioo_subset_Icc_self ht), add_zero] using hV_dIoo t ht,
    fun q hq_cont hq_b hq_deriv ↦ hV_uniq q hq_cont hq_b fun t ht ↦ by
      simpa [M, hx_ext_eq (Ioo_subset_Icc_self ht), add_zero] using hq_deriv t ht,
    hgrad, hgrad.gradient⟩

end SmoothParameterDependence

end Dynamics

end
