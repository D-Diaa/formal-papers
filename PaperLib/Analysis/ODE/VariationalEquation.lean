module

public import PaperLib.Analysis.ODE.ParametricSensitivity
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Linear Variational Equations and Joint Differentiability of Parametric Flows

This module develops (under standard Lean axioms) the identification of the parameter-state
Fréchet derivative of a parametric ODE flow `Φ : P × E → ℝ → E` with the solution of the linear
variational equation via `ODE.nonautFlow`, joint `C^1` regularity of `(w, t) ↦ Φ w t` on
`W ×ˢ Ioo a b`, first-order variational sensitivity ODEs with respect to parameters and initial
conditions, and exponential Grönwall norm bounds.

## Main declarations

- `ODE.fderiv_parametricFlow_eq_nonautFlow`: identification of `fderiv ℝ (fun w' ↦ Φ w' t) w`
  with `ODE.nonautFlow` of the linear variational equation on `(P × E) →L[ℝ] E`.
- `ODE.hasFDerivAt_parametricFlow_joint`, `ODE.contDiffOn_parametricFlow_joint`: joint Fréchet
  differentiability and `C^1` regularity of `(w, t) ↦ Φ w t` on `W ×ˢ Ioo a b`.
- `ODE.parametricFlow_sensitivity_param_hasDerivAt`,
  `ODE.parametricFlow_sensitivity_init_hasDerivAt`: first-order variational sensitivity ODEs for
  `t ↦ fderiv ℝ (fun p' ↦ Φ (p', x₀) t) p` and `t ↦ fderiv ℝ (fun x' ↦ Φ (p, x') t) x₀`.
- `ODE.parametricFlow_sensitivity_param_norm_le`,
  `ODE.parametricFlow_sensitivity_init_norm_le`: exponential Grönwall operator-norm bounds for
  parameter and initial-condition sensitivities.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Linear Variational Vector Field and Flow Identification -/

section VariationalFlow

private noncomputable def linVarField
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : P → ℝ → E → E) (w : P × E) (Φ : P × E → ℝ → E)
    (s : ℝ) (Y : (P × E) →L[ℝ] E) : (P × E) →L[ℝ] E :=
  (fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)).comp Y +
    (fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1).comp (ContinuousLinearMap.fst ℝ P E)

private lemma partial_fderiv_state_eq
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {p : P} {s : ℝ} {y : E} (hmem : (p, s, y) ∈ Ω) :
    fderiv ℝ (fun y' ↦ F p s y') y =
      (fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (p, s, y)).comp
        ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) := by
  have hd := ((hF.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
  have harg : HasFDerivAt (fun y' : E ↦ (p, s, y'))
      ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) y :=
    (hasFDerivAt_const p y).prodMk ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
  exact (hd.comp y harg).fderiv

private lemma partial_fderiv_param_eq
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {p : P} {s : ℝ} {y : E} (hmem : (p, s, y) ∈ Ω) :
    fderiv ℝ (fun p' ↦ F p' s y) p =
      (fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (p, s, y)).comp
        ((ContinuousLinearMap.id ℝ P).prod ((0 : P →L[ℝ] ℝ).prod (0 : P →L[ℝ] E))) := by
  have hd := ((hF.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
  have harg : HasFDerivAt (fun p' : P ↦ (p', s, y))
      ((ContinuousLinearMap.id ℝ P).prod ((0 : P →L[ℝ] ℝ).prod (0 : P →L[ℝ] E))) p :=
    (hasFDerivAt_id p).prodMk ((hasFDerivAt_const s p).prodMk (hasFDerivAt_const y p))
  exact (hd.comp p harg).fderiv

private lemma continuousOn_fderiv_uncurry
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω) :
    ContinuousOn (fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2)) Ω :=
  hF.continuousOn_fderiv_of_isOpen hΩ le_rfl

private lemma linVarField_regularity
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {a b : ℝ} {w : P × E} {Φ : P × E → ℝ → E}
    (hmem : ∀ s ∈ Set.Icc a b, (w.1, s, Φ w s) ∈ Ω)
    (hcont : ContinuousOn (Φ w) (Set.Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ContinuousOn (uncurry (linVarField F w Φ)) (Set.Icc a b ×ˢ Set.univ) ∧
      ∀ s ∈ Set.Icc a b, ∀ Y₁ Y₂ : (P × E) →L[ℝ] E,
        ‖linVarField F w Φ s Y₁ - linVarField F w Φ s Y₂‖ ≤ K * ‖Y₁ - Y₂‖ := by
  have hDF_cont := continuousOn_fderiv_uncurry hΩ hF
  have hcurve : ContinuousOn (fun s : ℝ ↦ (w.1, s, Φ w s)) (Set.Icc a b) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk hcont)
  have hDF_curve : ContinuousOn
      (fun s : ℝ ↦ fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (w.1, s, Φ w s))
      (Set.Icc a b) :=
    hDF_cont.comp hcurve fun s hs ↦ hmem s hs
  let ix : E →L[ℝ] P × ℝ × E :=
    (0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))
  let ip : P →L[ℝ] P × ℝ × E :=
    (ContinuousLinearMap.id ℝ P).prod ((0 : P →L[ℝ] ℝ).prod (0 : P →L[ℝ] E))
  have hAx_cont :
      ContinuousOn (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)) (Set.Icc a b) := by
    refine (((ContinuousLinearMap.compL ℝ E (P × ℝ × E) E).flip ix).continuous.comp_continuousOn
      hDF_curve).congr fun s hs ↦ ?_
    exact partial_fderiv_state_eq hΩ hF (hmem s hs)
  have hAp_cont : ContinuousOn
      (fun s : ℝ ↦ (fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1).comp
        (ContinuousLinearMap.fst ℝ P E)) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1) (Set.Icc a b) := by
      refine (((ContinuousLinearMap.compL ℝ P (P × ℝ × E) E).flip ip).continuous.comp_continuousOn
        hDF_curve).congr fun s hs ↦ ?_
      exact partial_fderiv_param_eq hΩ hF (hmem s hs)
    exact ((ContinuousLinearMap.compL ℝ (P × E) P E).flip
      (ContinuousLinearMap.fst ℝ P E)).continuous.comp_continuousOn h1
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAx_cont
  refine ⟨max K₀ 0, le_max_right _ _, ?_, ?_⟩
  · have hcomp_cont :
        Continuous (fun p : (E →L[ℝ] E) × ((P × E) →L[ℝ] E) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ (P × E) E E).isBoundedBilinearMap.continuous
    have h1 : ContinuousOn (fun q : ℝ × ((P × E) →L[ℝ] E) ↦
        (fderiv ℝ (fun y ↦ F w.1 q.1 y) (Φ w q.1)).comp q.2) (Set.Icc a b ×ˢ Set.univ) :=
      hcomp_cont.comp_continuousOn
        ((hAx_cont.comp continuousOn_fst fun q (hq : q ∈ Set.Icc a b ×ˢ Set.univ) ↦ hq.1).prodMk
          continuousOn_snd)
    have h2 : ContinuousOn (fun q : ℝ × ((P × E) →L[ℝ] E) ↦
        (fderiv ℝ (fun p' ↦ F p' q.1 (Φ w q.1)) w.1).comp (ContinuousLinearMap.fst ℝ P E))
        (Set.Icc a b ×ˢ Set.univ) :=
      hAp_cont.comp continuousOn_fst fun q (hq : q ∈ Set.Icc a b ×ˢ Set.univ) ↦ hq.1
    exact h1.add h2
  · intro s hs Y₁ Y₂
    have hsub : linVarField F w Φ s Y₁ - linVarField F w Φ s Y₂ =
        (fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)).comp (Y₁ - Y₂) := by
      simp [linVarField, ContinuousLinearMap.comp_sub]
    rw [hsub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hK₀ s hs).trans (le_max_left _ _)) (norm_nonneg _))

private lemma exists_tube_fderiv_bound
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {a b : ℝ} (hab : a ≤ b) {w : P × E} {Φ : P × E → ℝ → E}
    (hmem : ∀ s ∈ Set.Icc a b, (w.1, s, Φ w s) ∈ Ω)
    (hcont : ContinuousOn (Φ w) (Set.Icc a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc a b, ∀ p' : P, ∀ y' : E,
      ‖p' - w.1‖ < δ → ‖y' - Φ w s‖ < δ →
      (p', s, y') ∈ Ω ∧
      ‖F p' s y' - F w.1 s (Φ w s) -
        fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (w.1, s, Φ w s)
          (p' - w.1, 0, y' - Φ w s)‖ ≤ η * max ‖p' - w.1‖ ‖y' - Φ w s‖ := by
  let DF := fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2)
  have hDF_cont := continuousOn_fderiv_uncurry hΩ hF
  have hpoint (τ : Set.Icc a b) :
      ∃ r : ℝ, 0 < r ∧ Metric.ball (w.1, (τ : ℝ), Φ w τ) r ⊆ Ω ∧
      ∀ q ∈ Metric.ball (w.1, (τ : ℝ), Φ w τ) r, ‖DF q - DF (w.1, (τ : ℝ), Φ w τ)‖ < η / 2 := by
    have h1 : Ω ∈ 𝓝 (w.1, (τ : ℝ), Φ w τ) := hΩ.mem_nhds (hmem τ τ.2)
    have h1' : ∀ᶠ q in 𝓝 (w.1, (τ : ℝ), Φ w τ), q ∈ Ω := h1
    have h2 : ∀ᶠ q in 𝓝 (w.1, (τ : ℝ), Φ w τ), ‖DF q - DF (w.1, (τ : ℝ), Φ w τ)‖ < η / 2 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hDF_cont.continuousAt h1) (η / 2) (half_pos hη)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h1'.and h2)
    exact ⟨r, hr, fun q hq ↦ (hball hq).1, fun q hq ↦ (hball hq).2⟩
  choose r hr hball_Ω hball_DF using hpoint
  have hcurve : Continuous (fun τ : Set.Icc a b ↦ (w.1, (τ : ℝ), Φ w τ)) :=
    continuous_const.prodMk (continuous_subtype_val.prodMk
      (hcont.comp_continuous continuous_subtype_val fun τ ↦ τ.2))
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun τ : Set.Icc a b ↦
      {s : Set.Icc a b | dist (w.1, (s : ℝ), Φ w s) (w.1, (τ : ℝ), Φ w τ) < r τ / 2})
    (fun τ ↦ isOpen_lt (hcurve.dist continuous_const) continuous_const)
    (fun τ _ ↦ mem_iUnion.mpr ⟨τ, by simpa using half_pos (hr τ)⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨τ, hτS, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ (⟨a, le_rfl, hab⟩ : Set.Icc a b)))
    exact ⟨τ, hτS⟩
  refine ⟨S.inf' hS_ne (fun τ ↦ r τ / 2),
    (Finset.lt_inf'_iff hS_ne).mpr fun τ _ ↦ half_pos (hr τ), ?_⟩
  intro s hs p' y' hp' hy'
  obtain ⟨τ, hτS, hdist_s⟩ := mem_iUnion₂.mp (hS_cov (mem_univ (⟨s, hs⟩ : Set.Icc a b)))
  have hδ_le : S.inf' hS_ne (fun τ ↦ r τ / 2) ≤ r τ / 2 :=
    Finset.inf'_le (fun τ ↦ r τ / 2) hτS
  have hseg_sub : segment ℝ (w.1, s, Φ w s) (p', s, y') ⊆
      Metric.ball (w.1, (τ : ℝ), Φ w τ) (r τ) := by
    intro q hq
    rw [Metric.mem_ball]
    have hq_dist : dist q (w.1, s, Φ w s) ≤ dist (p', s, y') (w.1, s, Φ w s) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_sub_le_of_mem_segment hq
    have hpy_dist : dist (p', s, y') (w.1, s, Φ w s) < r τ / 2 := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_right dist_nonneg, dist_eq_norm, dist_eq_norm]
      exact (max_lt hp' hy').trans_le hδ_le
    exact lt_of_le_of_lt (dist_triangle q (w.1, s, Φ w s) (w.1, (τ : ℝ), Φ w τ))
      (by linarith [hq_dist, hpy_dist,
        show dist (w.1, s, Φ w s) (w.1, (τ : ℝ), Φ w τ) < r τ / 2 from hdist_s])
  refine ⟨hball_Ω τ (hseg_sub (right_mem_segment _ _ _)), ?_⟩
  let g : P × ℝ × E → E := fun q ↦ F q.1 q.2.1 q.2.2 - DF (w.1, s, Φ w s) q
  have hg_diff : ∀ q ∈ segment ℝ (w.1, s, Φ w s) (p', s, y'),
      HasFDerivAt g (DF q - DF (w.1, s, Φ w s)) q := fun q hq ↦
    ((hF.contDiffAt (hΩ.mem_nhds (hball_Ω τ (hseg_sub hq)))).differentiableAt
      one_ne_zero).hasFDerivAt.sub (DF (w.1, s, Φ w s)).hasFDerivAt
  have hmvt :=
    (convex_segment (𝕜 := ℝ) (w.1, s, Φ w s) (p', s, y')).norm_image_sub_le_of_norm_fderiv_le
    (fun q hq ↦ (hg_diff q hq).differentiableAt)
    (fun q hq ↦ by
      rw [(hg_diff q hq).fderiv]
      have hb1 := hball_DF τ q (hseg_sub hq)
      have hb2 := hball_DF τ (w.1, s, Φ w s) (hseg_sub (left_mem_segment _ _ _))
      calc
        ‖DF q - DF (w.1, s, Φ w s)‖
          ≤ ‖DF q - DF (w.1, (τ : ℝ), Φ w τ)‖ +
              ‖DF (w.1, (τ : ℝ), Φ w τ) - DF (w.1, s, Φ w s)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ η / 2 + η / 2 := add_le_add hb1.le (by rw [norm_sub_rev]; exact hb2.le)
        _ = η := add_halves η)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hdiff_eq : g (p', s, y') - g (w.1, s, Φ w s) =
      F p' s y' - F w.1 s (Φ w s) - DF (w.1, s, Φ w s) (p' - w.1, 0, y' - Φ w s) := by
    dsimp only [g]
    have hsub : ((p', s, y') : P × ℝ × E) - (w.1, s, Φ w s) = (p' - w.1, 0, y' - Φ w s) := by
      ext <;> simp
    rw [sub_sub_sub_comm, ← map_sub, hsub]
  rw [← hdiff_eq]
  refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
  rw [Prod.norm_def, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
    sub_self, norm_zero, max_eq_right (norm_nonneg _)]

private lemma exists_norm_parametricFlow_sub_le
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t)
    {w : P × E} (hw : w ∈ W) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.ball w r ⊆ W ∧
      ∀ w' ∈ Metric.ball w r, ∀ s ∈ Set.Icc a b, ‖Φ w' s - Φ w s‖ ≤ C * ‖w' - w‖ := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let DF := fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2)
  have hDF_cont := continuousOn_fderiv_uncurry hΩ hF
  obtain ⟨M_DF, hM_DF⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hDF_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk (hΦ_sol w hw).2.2.1))
      fun s hs ↦ (hΦ_sol w hw).1 s hs)
  let L : ℝ := max M_DF 0 + 1
  have hL : 0 < L := by have : 0 ≤ max M_DF 0 := le_max_right _ _; linarith
  let C : ℝ := (1 + L * (b - a)) * Real.exp (L * (b - a))
  have hC : 0 < C := by
    have : 0 ≤ L * (b - a) := mul_nonneg hL.le (sub_nonneg.mpr hab)
    positivity
  obtain ⟨δ₁, hδ₁, htube⟩ :=
    exists_tube_fderiv_bound hΩ hF hab (hΦ_sol w hw).1 (hΦ_sol w hw).2.2.1 zero_lt_one
  obtain ⟨rW, hrW, hballW⟩ := Metric.isOpen_iff.mp hW w hw
  let r : ℝ := min rW (δ₁ / (2 * (C + 1)))
  have hr : 0 < r := lt_min hrW (by positivity)
  refine ⟨r, C, hr, hC,
    fun w' (hw' : w' ∈ Metric.ball w r) ↦
      hballW ((Metric.mem_ball.mp hw').trans_le (min_le_left _ _)),
    ?_⟩
  intro w' hw'
  have hw'W : w' ∈ W := hballW ((Metric.mem_ball.mp hw').trans_le (min_le_left _ _))
  have hw'_small : ‖w' - w‖ < δ₁ / (2 * (C + 1)) := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      (Metric.mem_ball.mp hw').trans_le (min_le_right _ _)
  have hC_small : C * ‖w' - w‖ < δ₁ / 2 := by
    have hC1 : C + 1 ≠ 0 := by positivity
    calc
      C * ‖w' - w‖ < (C + 1) * (δ₁ / (2 * (C + 1))) :=
        mul_lt_mul' (by linarith) hw'_small (norm_nonneg _) (by positivity)
      _ = δ₁ / 2 := by field_simp [hC1]
  have hcont_diff : Continuous (fun s : Set.Icc a b ↦ ‖Φ w' s - Φ w s‖) :=
    ((hΦ_sol w' hw'W).2.2.1.sub (hΦ_sol w hw).2.2.1).norm.comp_continuous
      continuous_subtype_val fun s ↦ s.2
  have : ConnectedSpace (Set.Icc a b) := Subtype.connectedSpace (isConnected_Icc hab)
  let Z : Set (Set.Icc a b) :=
    {s | ∀ u : Set.Icc a b, (u : ℝ) ∈ Set.Icc (min t₀ s) (max t₀ s) →
      ‖Φ w' u - Φ w u‖ ≤ C * ‖w' - w‖}
  have hZ_closed : IsClosed Z := by
    rw [isClosed_iff_frequently]
    intro s hs u hu
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨η, hη, hball_u⟩ := Metric.continuousAt_iff.mp (hcont_diff.continuousAt (x := u)) ε hε
    have hnhds_s : Metric.ball s η ∈ 𝓝 s := Metric.ball_mem_nhds s hη
    obtain ⟨v, hvZ, hv_ball⟩ := (hs.and_eventually hnhds_s).exists
    have hvs : dist (v : ℝ) (s : ℝ) < η := hv_ball
    rw [Real.dist_eq, abs_lt] at hvs
    let x : ℝ := max (min t₀ (v : ℝ)) (min (u : ℝ) (max t₀ (v : ℝ)))
    have hx_sub : x ∈ Set.Icc (min t₀ (v : ℝ)) (max t₀ (v : ℝ)) :=
      ⟨le_max_left _ _,
        max_le ((min_le_left _ _).trans (le_max_left _ _)) (min_le_right _ _)⟩
    have hx_mem : x ∈ Set.Icc a b :=
      ⟨(le_min ht₀.1 v.2.1).trans hx_sub.1, hx_sub.2.trans (max_le ht₀.2 v.2.2)⟩
    have hmin_lt : min t₀ (v : ℝ) < min t₀ (s : ℝ) + η := by
      rcases le_total t₀ (s : ℝ) with hts | hts
      · rw [min_eq_left hts]; exact (min_le_left _ _).trans_lt (by linarith)
      · rw [min_eq_right hts]; exact (min_le_right _ _).trans_lt (by linarith)
    have hmax_lt : max t₀ (s : ℝ) < max t₀ (v : ℝ) + η := by
      rcases le_total t₀ (s : ℝ) with hts | hts
      · rw [max_eq_right hts]
        exact lt_of_lt_of_le (by linarith : (s : ℝ) < (v : ℝ) + η)
          (add_le_add_left (le_max_right t₀ (v : ℝ)) η)
      · rw [max_eq_left hts]
        exact lt_of_lt_of_le (by linarith : t₀ < t₀ + η)
          (add_le_add_left (le_max_left t₀ (v : ℝ)) η)
    have hxu_dist : dist (⟨x, hx_mem⟩ : Set.Icc a b) u < η := by
      change |(x : ℝ) - (u : ℝ)| < η
      rw [abs_lt]
      dsimp only [x]
      have hleft : (u : ℝ) - η < max (min t₀ (v : ℝ)) (min (u : ℝ) (max t₀ (v : ℝ))) :=
        lt_max_iff.mpr (Or.inr (lt_min (by linarith) (by linarith [hu.2, hmax_lt])))
      have hright : max (min t₀ (v : ℝ)) (min (u : ℝ) (max t₀ (v : ℝ))) < (u : ℝ) + η :=
        max_lt_iff.mpr ⟨by linarith [hu.1, hmin_lt],
          (min_le_left (u : ℝ) (max t₀ (v : ℝ))).trans_lt (by linarith)⟩
      exact ⟨by linarith, by linarith⟩
    have hclose := hball_u hxu_dist
    rw [Real.dist_eq, abs_lt] at hclose
    have hvx := hvZ ⟨x, hx_mem⟩ hx_sub
    linarith [hclose.2]
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    have hlt_s₀ : ‖Φ w' s₀ - Φ w s₀‖ < δ₁ / 2 :=
      lt_of_le_of_lt (hs₀ s₀ ⟨min_le_right _ _, le_max_right _ _⟩) hC_small
    obtain ⟨η, hη, hball_s₀⟩ :=
      Metric.continuousAt_iff.mp (hcont_diff.continuousAt (x := s₀))
        (δ₁ / 2 - ‖Φ w' s₀ - Φ w s₀‖) (sub_pos.mpr hlt_s₀)
    filter_upwards [Metric.ball_mem_nhds s₀ hη] with s hs_ball
    intro u hu
    have hsub : Set.Icc (min t₀ (s : ℝ)) (max t₀ (s : ℝ)) ⊆ Set.Icc a b := fun τ hτ ↦
      ⟨(le_min ht₀.1 s.2.1).trans hτ.1, hτ.2.trans (max_le ht₀.2 s.2.2)⟩
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun τ ↦ Φ w' τ - Φ w τ) (f' := fun τ ↦ F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ))
      (a := min t₀ (s : ℝ)) (b := max t₀ (s : ℝ)) (t₀ := t₀)
      (δ := ‖w' - w‖) (K := L) (ε := L * ‖w' - w‖)
      ⟨min_le_left _ _, le_max_left _ _⟩
      (((hΦ_sol w' hw'W).2.2.1.sub (hΦ_sol w hw).2.2.1).mono hsub)
      (fun τ hτ ↦ ((hΦ_sol w' hw'W).2.2.2 τ
        ⟨lt_of_le_of_lt (le_min ht₀.1 s.2.1) hτ.1,
          lt_of_lt_of_le hτ.2 (max_le ht₀.2 s.2.2)⟩).sub
        ((hΦ_sol w hw).2.2.2 τ
        ⟨lt_of_le_of_lt (le_min ht₀.1 s.2.1) hτ.1,
          lt_of_lt_of_le hτ.2 (max_le ht₀.2 s.2.2)⟩))
      (by
        rw [(hΦ_sol w' hw'W).2.1, (hΦ_sol w hw).2.1]
        exact norm_snd_le (w' - w))
      (fun τ hτ ↦ by
        have hτ_mem : τ ∈ Set.Icc a b := hsub (Ioo_subset_Icc_self hτ)
        have hτ_half : ‖Φ w' τ - Φ w τ‖ < δ₁ / 2 := by
          by_cases hτ_in : τ ∈ Set.Icc (min t₀ (s₀ : ℝ)) (max t₀ (s₀ : ℝ))
          · exact lt_of_le_of_lt (hs₀ ⟨τ, hτ_mem⟩ hτ_in) hC_small
          · have hdist_τ : dist (⟨τ, hτ_mem⟩ : Set.Icc a b) s₀ < η := by
              change |τ - (s₀ : ℝ)| < η
              have hs_dist : |(s : ℝ) - (s₀ : ℝ)| < η := hs_ball
              rw [abs_lt] at hs_dist ⊢
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ_in
              rcases le_total t₀ (s : ℝ) with hts | hts
              · rw [min_eq_left hts, max_eq_right hts] at hτ
                rcases hτ_in with h1 | h2
                · have : τ < min t₀ (s₀ : ℝ) := h1
                  have : t₀ < τ := hτ.1
                  exact ⟨by linarith [min_le_left t₀ (s₀ : ℝ)],
                    by linarith [min_le_left t₀ (s₀ : ℝ)]⟩
                · have : max t₀ (s₀ : ℝ) < τ := h2
                  have : τ < (s : ℝ) := hτ.2
                  exact ⟨by linarith [le_max_right t₀ (s₀ : ℝ)],
                    by linarith [le_max_right t₀ (s₀ : ℝ)]⟩
              · rw [min_eq_right hts, max_eq_left hts] at hτ
                rcases hτ_in with h1 | h2
                · have : τ < min t₀ (s₀ : ℝ) := h1
                  have : (s : ℝ) < τ := hτ.1
                  exact ⟨by linarith [min_le_right t₀ (s₀ : ℝ)],
                    by linarith [min_le_right t₀ (s₀ : ℝ)]⟩
                · have : max t₀ (s₀ : ℝ) < τ := h2
                  have : τ < t₀ := hτ.2
                  exact ⟨by linarith [le_max_left t₀ (s₀ : ℝ)],
                    by linarith [le_max_left t₀ (s₀ : ℝ)]⟩
            have hb := hball_s₀ hdist_τ
            rw [Real.dist_eq, abs_lt] at hb
            linarith [hb.2]
        have hτ_lt : ‖Φ w' τ - Φ w τ‖ < δ₁ := lt_trans hτ_half (half_lt_self hδ₁)
        have hdiv_lt : δ₁ / (2 * (C + 1)) < δ₁ := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hp'_lt : ‖w'.1 - w.1‖ < δ₁ :=
          (norm_fst_le (w' - w)).trans_lt (hw'_small.trans hdiv_lt)
        have htb := (htube τ hτ_mem w'.1 (Φ w' τ) hp'_lt hτ_lt).2
        have hDF_le : ‖DF (w.1, τ, Φ w τ)‖ ≤ max M_DF 0 :=
          (hM_DF τ hτ_mem).trans (le_max_left _ _)
        have harg_norm : ‖(w'.1 - w.1, (0 : ℝ), Φ w' τ - Φ w τ)‖ ≤
            ‖Φ w' τ - Φ w τ‖ + ‖w' - w‖ := by
          rw [Prod.norm_def, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
          dsimp only
          exact max_le ((norm_fst_le (w' - w)).trans (le_add_of_nonneg_left (norm_nonneg _)))
            (le_add_of_nonneg_right (norm_nonneg (w' - w)))
        have htri :
            ‖F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ)‖ ≤
              ‖F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ) -
                DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Φ w' τ - Φ w τ)‖ +
              ‖DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Φ w' τ - Φ w τ)‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ) -
              DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Φ w' τ - Φ w τ))
            (DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Φ w' τ - Φ w τ))
        calc
          ‖F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ)‖
            ≤ ‖F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ) -
                  DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Φ w' τ - Φ w τ)‖ +
                ‖DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Φ w' τ - Φ w τ)‖ := htri
          _ ≤ 1 * max ‖w'.1 - w.1‖ ‖Φ w' τ - Φ w τ‖ +
                ‖DF (w.1, τ, Φ w τ)‖ * ‖(w'.1 - w.1, (0 : ℝ), Φ w' τ - Φ w τ)‖ :=
              add_le_add htb ((DF (w.1, τ, Φ w τ)).le_opNorm _)
          _ ≤ 1 * (‖Φ w' τ - Φ w τ‖ + ‖w' - w‖) +
                max M_DF 0 * (‖Φ w' τ - Φ w τ‖ + ‖w' - w‖) :=
              add_le_add
                (mul_le_mul_of_nonneg_left
                  (max_le ((norm_fst_le (w' - w)).trans (le_add_of_nonneg_left (norm_nonneg _)))
                    (le_add_of_nonneg_right (norm_nonneg _))) zero_le_one)
                ((mul_le_mul_of_nonneg_right hDF_le (norm_nonneg _)).trans
                  (mul_le_mul_of_nonneg_left harg_norm (le_max_right M_DF 0)))
          _ = L * ‖Φ w' τ - Φ w τ‖ + L * ‖w' - w‖ := by dsimp only [L]; ring)
      (u : ℝ) hu
    have hdecomp : gronwallBound ‖w' - w‖ L (L * ‖w' - w‖) |(u : ℝ) - t₀| =
        ‖w' - w‖ * Real.exp (L * |(u : ℝ) - t₀|) +
          gronwallBound 0 L (L * ‖w' - w‖) |(u : ℝ) - t₀| := by
      unfold gronwallBound
      split_ifs with h
      · simp [h]
      · ring
    have hdist_le : |(u : ℝ) - t₀| ≤ b - a := by
      rw [abs_le]; exact ⟨by linarith [u.2.1, ht₀.2], by linarith [u.2.2, ht₀.1]⟩
    have hgr0 := TauCeti.gronwallBound_zero_le_mul_exp hL.le
      (mul_nonneg hL.le (norm_nonneg (w' - w))) (x := |(u : ℝ) - t₀|)
    rw [hdecomp] at hgr
    calc
      ‖Φ w' u - Φ w u‖
        ≤ ‖w' - w‖ * Real.exp (L * |(u : ℝ) - t₀|) +
            (L * ‖w' - w‖) * |(u : ℝ) - t₀| * Real.exp (L * |(u : ℝ) - t₀|) := by
          linarith [hgr, hgr0]
      _ ≤ ‖w' - w‖ * Real.exp (L * (b - a)) +
            (L * ‖w' - w‖) * (b - a) * Real.exp (L * (b - a)) := by
          gcongr
      _ = C * ‖w' - w‖ := by dsimp only [C]; ring
  have hZ_univ : Z = univ := IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨⟨t₀, ht₀⟩, by
    intro u hu
    rw [min_self, max_self, Set.mem_Icc] at hu
    have hut : (u : ℝ) = t₀ := le_antisymm hu.2 hu.1
    rw [hut, (hΦ_sol w' hw'W).2.1, (hΦ_sol w hw).2.1]
    have h1C : 1 ≤ C := by
      have : 0 ≤ L * (b - a) := mul_nonneg hL.le (sub_nonneg.mpr hab)
      have : 1 ≤ Real.exp (L * (b - a)) := Real.one_le_exp this
      dsimp only [C]; nlinarith
    exact (norm_snd_le (w' - w)).trans
      ((one_mul ‖w' - w‖).symm.trans_le (mul_le_mul_of_nonneg_right h1C (norm_nonneg (w' - w))))⟩
  exact fun s hs ↦ Set.ext_iff.mp hZ_univ ⟨s, hs⟩ |>.mpr (mem_univ _) ⟨s, hs⟩
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Identification of parameter-state Fréchet derivative with linear variational flow**:
for a parametric ODE flow `Φ : P × E → ℝ → E` of `x'(t) = F p t (x t)` on `[a, b]` inside an open
`C^1` domain `Ω`, `fderiv ℝ (fun w' ↦ Φ w' t) w` equals `ODE.nonautFlow` of the linear variational
equation `Y'(t) = ∂_x F(w₁, t, Φ(w, t)) ∘ Y(t) + ∂_p F(w₁, t, Φ(w, t)) ∘ π₁` with `Y(t₀) = π₂`. -/
theorem fderiv_parametricFlow_eq_nonautFlow
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t)
    {w : P × E} (hw : w ∈ W) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    fderiv ℝ (fun w' ↦ Φ w' t) w =
      nonautFlow
        (fun s (Y : (P × E) →L[ℝ] E) ↦
          (fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)).comp Y +
            (fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1).comp (ContinuousLinearMap.fst ℝ P E))
        a b t₀ (ContinuousLinearMap.snd ℝ P E) t := by
  have _ := hΦ_diff
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  obtain ⟨K, hK, hV_cont, hV_lip⟩ :=
    linVarField_regularity hΩ hF (hΦ_sol w hw).1 (hΦ_sol w hw).2.2.1
  let Y_sol : ℝ → (P × E) →L[ℝ] E :=
    nonautFlow (linVarField F w Φ) a b t₀ (ContinuousLinearMap.snd ℝ P E)
  have hY_init : Y_sol t₀ = ContinuousLinearMap.snd ℝ P E := nonautFlow_init _ ht₀ _
  have hY_cont : ContinuousOn Y_sol (Set.Icc a b) :=
    continuousOn_nonautFlow ht₀ hV_cont hV_lip _
  have hY_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt Y_sol (linVarField F w Φ s (Y_sol s)) s :=
    fun s hs ↦ hasDerivAt_nonautFlow ht₀ hV_cont hV_lip _ hs
  obtain ⟨r_lip, C_lip, hr_lip, hC_lip, hball_lip, hstate_lip⟩ :=
    exists_norm_parametricFlow_sub_le hΩ hF hW ht₀ hΦ_sol hw
  have hhas : HasFDerivAt (fun w' ↦ Φ w' t) (Y_sol t) w := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let DF := fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2)
    let C_gron : ℝ := (1 + C_lip) * (b - a + 1) * Real.exp (K * (b - a))
    have hC_gron : 0 < C_gron := by
      have : 0 ≤ K * (b - a) := mul_nonneg hK (sub_nonneg.mpr hab)
      positivity
    let η : ℝ := min 1 (c / (2 * C_gron))
    have hη : 0 < η := lt_min zero_lt_one (by positivity)
    obtain ⟨δ₁, hδ₁, htube⟩ :=
      exists_tube_fderiv_bound hΩ hF hab (hΦ_sol w hw).1 (hΦ_sol w hw).2.2.1 hη
    let δ : ℝ := min r_lip (δ₁ / (2 * (C_lip + 1)))
    have hδ : 0 < δ := lt_min hr_lip (by positivity)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun w' hw' ↦ ?_⟩
    have hw'_ball : w' ∈ Metric.ball w r_lip := hw'.trans_le (min_le_left _ _)
    have hw'W : w' ∈ W := hball_lip hw'_ball
    rw [dist_eq_norm] at hw'
    have hw'_small : ‖w' - w‖ < δ₁ / (2 * (C_lip + 1)) := hw'.trans_le (min_le_right _ _)
    let r : ℝ → E := fun s ↦ Φ w' s - Φ w s - Y_sol s (w' - w)
    have hr_cont : ContinuousOn r (Set.Icc a b) :=
      ((hΦ_sol w' hw'W).2.2.1.sub (hΦ_sol w hw).2.2.1).sub
        (((ContinuousLinearMap.apply ℝ E (w' - w)).continuous).comp_continuousOn hY_cont)
    have hr_init : r t₀ = 0 := by
      simp [r, (hΦ_sol w' hw'W).2.1, (hΦ_sol w hw).2.1, hY_init]
    have hr_deriv : ∀ s ∈ Set.Ioo a b,
        HasDerivAt r (F w'.1 s (Φ w' s) - F w.1 s (Φ w s) -
          linVarField F w Φ s (Y_sol s) (w' - w)) s := fun s hs ↦
      (((hΦ_sol w' hw'W).2.2.2 s hs).sub ((hΦ_sol w hw).2.2.2 s hs)).sub
        (((ContinuousLinearMap.apply ℝ E (w' - w)).hasFDerivAt).comp_hasDerivAt s (hY_deriv s hs))
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := r) (f' := fun s ↦ F w'.1 s (Φ w' s) - F w.1 s (Φ w s) -
        linVarField F w Φ s (Y_sol s) (w' - w))
      ht₀ hr_cont hr_deriv (by rw [hr_init, norm_zero])
      (fun τ hτ ↦ by
        have hτ_mem : τ ∈ Set.Icc a b := Ioo_subset_Icc_self hτ
        have hdiv_le : δ₁ / (2 * (C_lip + 1)) ≤ δ₁ :=
          div_le_self hδ₁.le (by linarith)
        have hp'_lt : ‖w'.1 - w.1‖ < δ₁ :=
          (norm_fst_le (w' - w)).trans_lt (hw'_small.trans_le hdiv_le)
        have hτ_lt : ‖Φ w' τ - Φ w τ‖ < δ₁ := by
          calc
            ‖Φ w' τ - Φ w τ‖ ≤ C_lip * ‖w' - w‖ := hstate_lip w' hw'_ball τ hτ_mem
            _ ≤ (C_lip + 1) * (δ₁ / (2 * (C_lip + 1))) :=
              mul_le_mul (by linarith) hw'_small.le (norm_nonneg _) (by positivity)
            _ = δ₁ / 2 := by field_simp
            _ < δ₁ := half_lt_self hδ₁
        have htb := (htube τ hτ_mem w'.1 (Φ w' τ) hp'_lt hτ_lt).2
        have hlin_id : linVarField F w Φ τ (Y_sol τ) (w' - w) =
            DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Y_sol τ (w' - w)) := by
          dsimp only [linVarField, DF]
          rw [add_apply, partial_fderiv_state_eq hΩ hF ((hΦ_sol w hw).1 τ hτ_mem),
            partial_fderiv_param_eq hΩ hF ((hΦ_sol w hw).1 τ hτ_mem)]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
          rw [← map_add, add_comm]
          congr 1
          ext <;> simp
        have hlin_diff : DF (w.1, τ, Φ w τ) (w'.1 - w.1, 0, Φ w' τ - Φ w τ) -
            linVarField F w Φ τ (Y_sol τ) (w' - w) =
            (fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)) (r τ) := by
          rw [hlin_id, ← map_sub, partial_fderiv_state_eq hΩ hF ((hΦ_sol w hw).1 τ hτ_mem)]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            zero_apply, ContinuousLinearMap.id_apply]
          congr 1
          ext <;> simp [r]
        have hAx_le : ‖fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)‖ ≤ K := by
          have hsubV : linVarField F w Φ τ (ContinuousLinearMap.snd ℝ P E) -
              linVarField F w Φ τ 0 =
              (fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)).comp (ContinuousLinearMap.snd ℝ P E) := by
            simp [linVarField]
          have h1 := hV_lip τ hτ_mem (ContinuousLinearMap.snd ℝ P E) 0
          rw [sub_zero, hsubV] at h1
          have heq : fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ) =
              ((fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)).comp (ContinuousLinearMap.snd ℝ P E)).comp
                (ContinuousLinearMap.inr ℝ P E) := by
            ext v; simp
          rw [heq]
          calc
            ‖((fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)).comp (ContinuousLinearMap.snd ℝ P E)).comp
                (ContinuousLinearMap.inr ℝ P E)‖
              ≤ ‖(fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)).comp (ContinuousLinearMap.snd ℝ P E)‖ *
                  ‖ContinuousLinearMap.inr ℝ P E‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (K * ‖ContinuousLinearMap.snd ℝ P E‖) * 1 :=
                mul_le_mul h1 (ContinuousLinearMap.norm_inr_le_one ℝ P E) (norm_nonneg _)
                  (mul_nonneg hK (norm_nonneg _))
            _ ≤ K * 1 * 1 := by
                gcongr
                exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                  simpa using norm_snd_le v
            _ = K := by ring
        have hmax_bound : max ‖w'.1 - w.1‖ ‖Φ w' τ - Φ w τ‖ ≤ (1 + C_lip) * ‖w' - w‖ := by
          refine max_le ?_ ?_
          · calc
              ‖w'.1 - w.1‖ ≤ ‖w' - w‖ := norm_fst_le (w' - w)
              _ ≤ (1 + C_lip) * ‖w' - w‖ := by nlinarith [norm_nonneg (w' - w)]
          · calc
              ‖Φ w' τ - Φ w τ‖ ≤ C_lip * ‖w' - w‖ := hstate_lip w' hw'_ball τ hτ_mem
              _ ≤ (1 + C_lip) * ‖w' - w‖ := by nlinarith [norm_nonneg (w' - w)]
        calc
          ‖F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ) - linVarField F w Φ τ (Y_sol τ) (w' - w)‖
            ≤ ‖F w'.1 τ (Φ w' τ) - F w.1 τ (Φ w τ) -
                  fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (w.1, τ, Φ w τ)
                    (w'.1 - w.1, 0, Φ w' τ - Φ w τ)‖ +
                ‖fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (w.1, τ, Φ w τ)
                    (w'.1 - w.1, 0, Φ w' τ - Φ w τ) -
                  linVarField F w Φ τ (Y_sol τ) (w' - w)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η * max ‖w'.1 - w.1‖ ‖Φ w' τ - Φ w τ‖ +
                ‖(fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)) (r τ)‖ := by
              rw [hlin_diff]
              exact add_le_add htb le_rfl
          _ ≤ η * ((1 + C_lip) * ‖w' - w‖) + K * ‖r τ‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hmax_bound hη.le)
                (((fderiv ℝ (fun y ↦ F w.1 τ y) (Φ w τ)).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right hAx_le (norm_nonneg _)))
          _ = K * ‖r τ‖ + η * (1 + C_lip) * ‖w' - w‖ := by ring)
      t ht
    have hε2 : 0 ≤ η * (1 + C_lip) * ‖w' - w‖ :=
      mul_nonneg (mul_nonneg hη.le (by positivity)) (norm_nonneg _)
    have hgr0 := TauCeti.gronwallBound_zero_le_mul_exp hK hε2 (x := |t - t₀|)
    have hdist_le : |t - t₀| ≤ b - a + 1 := by
      rw [abs_le]; exact ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
    have hexp_le : Real.exp (K * |t - t₀|) ≤ Real.exp (K * (b - a)) := by
      have : |t - t₀| ≤ b - a := by
        rw [abs_le]; exact ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
      gcongr
    have hη_c : η * C_gron ≤ c := by
      have h1 : η ≤ c / (2 * C_gron) := by dsimp only [η]; exact min_le_right 1 _
      have h2 : η * (2 * C_gron) ≤ c := (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    calc
      ‖r t‖ ≤ gronwallBound 0 K (η * (1 + C_lip) * ‖w' - w‖) |t - t₀| := hgr
      _ ≤ (η * (1 + C_lip) * ‖w' - w‖) * |t - t₀| * Real.exp (K * |t - t₀|) := hgr0
      _ ≤ (η * (1 + C_lip) * ‖w' - w‖) * (b - a + 1) * Real.exp (K * (b - a)) := by gcongr
      _ = (η * C_gron) * ‖w' - w‖ := by dsimp only [C_gron]; ring
      _ ≤ c * ‖w' - w‖ := mul_le_mul_of_nonneg_right hη_c (norm_nonneg _)
  exact hhas.fderiv

end VariationalFlow

/-! ### 2. Joint `C^1` Regularity and Sensitivity ODEs / Bounds -/

section JointAndSensitivity

private lemma continuousOn_fderiv_parametricFlow
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t) :
    ContinuousOn (fun q : (P × E) × ℝ ↦ fderiv ℝ (fun w' ↦ Φ w' q.2) q.1)
      (W ×ˢ Set.Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  rw [Metric.continuousOn_iff]
  rintro ⟨w₀, t₁⟩ ⟨hw₀, ht₁⟩ ε hε
  obtain ⟨_, _, hV₀_cont, hV₀_lip⟩ :=
    linVarField_regularity hΩ hF (hΦ_sol w₀ hw₀).1 (hΦ_sol w₀ hw₀).2.2.1
  let Y₀ : ℝ → (P × E) →L[ℝ] E :=
    nonautFlow (linVarField F w₀ Φ) a b t₀ (ContinuousLinearMap.snd ℝ P E)
  have hY₀_cont : ContinuousOn Y₀ (Set.Icc a b) :=
    continuousOn_nonautFlow ht₀ hV₀_cont hV₀_lip _
  obtain ⟨M_Y0, hM_Y0⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₀_cont
  let M_Y : ℝ := max M_Y0 0
  have hM_Y_nonneg : 0 ≤ M_Y := le_max_right _ _
  obtain ⟨δt, hδt, hball_t⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hY₀_cont t₁ ht₁).eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  let DF := fderiv ℝ (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2)
  have hDF_cont := continuousOn_fderiv_uncurry hΩ hF
  obtain ⟨M_DF0, hM_DF0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hDF_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk (hΦ_sol w₀ hw₀).2.2.1))
      fun s hs ↦ (hΦ_sol w₀ hw₀).1 s hs)
  let K : ℝ := max M_DF0 0 + 1
  have hK : 0 < K := by have : 0 ≤ max M_DF0 0 := le_max_right _ _; linarith
  let C_gron : ℝ := (M_Y + 1) * (b - a + 1) * Real.exp (K * (b - a))
  have hC_gron : 0 < C_gron := by
    have : 0 ≤ K * (b - a) := mul_nonneg hK.le (sub_nonneg.mpr hab)
    positivity
  let η : ℝ := min 1 (ε / (2 * C_gron))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hpoint (τ : Set.Icc a b) :
      ∃ r : ℝ, 0 < r ∧ Metric.ball (w₀.1, (τ : ℝ), Φ w₀ τ) r ⊆ Ω ∧
      ∀ q ∈ Metric.ball (w₀.1, (τ : ℝ), Φ w₀ τ) r, ‖DF q - DF (w₀.1, (τ : ℝ), Φ w₀ τ)‖ < η / 2 := by
    have h1 : Ω ∈ 𝓝 (w₀.1, (τ : ℝ), Φ w₀ τ) := hΩ.mem_nhds ((hΦ_sol w₀ hw₀).1 τ τ.2)
    have h1' : ∀ᶠ q in 𝓝 (w₀.1, (τ : ℝ), Φ w₀ τ), q ∈ Ω := h1
    have h2 : ∀ᶠ q in 𝓝 (w₀.1, (τ : ℝ), Φ w₀ τ), ‖DF q - DF (w₀.1, (τ : ℝ), Φ w₀ τ)‖ < η / 2 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hDF_cont.continuousAt h1) (η / 2) (half_pos hη)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h1'.and h2)
    exact ⟨r, hr, fun q hq ↦ (hball hq).1, fun q hq ↦ (hball hq).2⟩
  choose r hr hball_Ω hball_DF using hpoint
  have hcurve : Continuous (fun τ : Set.Icc a b ↦ (w₀.1, (τ : ℝ), Φ w₀ τ)) :=
    continuous_const.prodMk (continuous_subtype_val.prodMk
      ((hΦ_sol w₀ hw₀).2.2.1.comp_continuous continuous_subtype_val fun τ ↦ τ.2))
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun τ : Set.Icc a b ↦
      {s : Set.Icc a b | dist (w₀.1, (s : ℝ), Φ w₀ s) (w₀.1, (τ : ℝ), Φ w₀ τ) < r τ / 2})
    (fun τ ↦ isOpen_lt (hcurve.dist continuous_const) continuous_const)
    (fun τ _ ↦ mem_iUnion.mpr ⟨τ, by simpa using half_pos (hr τ)⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨τ, hτS, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ (⟨a, le_rfl, hab⟩ : Set.Icc a b)))
    exact ⟨τ, hτS⟩
  let δ_tube : ℝ := S.inf' hS_ne (fun τ ↦ r τ / 2)
  have hδ_tube : 0 < δ_tube := (Finset.lt_inf'_iff hS_ne).mpr fun τ _ ↦ half_pos (hr τ)
  obtain ⟨r_lip, C_lip, hr_lip, hC_lip, hball_lip, hstate_lip⟩ :=
    exists_norm_parametricFlow_sub_le hΩ hF hW ht₀ hΦ_sol hw₀
  let δw : ℝ := min r_lip (δ_tube / (2 * (C_lip + 1)))
  have hδw : 0 < δw := lt_min hr_lip (by positivity)
  refine ⟨min δw δt, lt_min hδw hδt, ?_⟩
  rintro ⟨w, t⟩ ⟨hwW, htIcc⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hdist_w : dist w w₀ < δw := lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have hdist_t : dist t t₁ < δt := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have hw_ball : w ∈ Metric.ball w₀ r_lip := hdist_w.trans_le (min_le_left _ _)
  have hw_mem : w ∈ W := hball_lip hw_ball
  have hw_small : ‖w - w₀‖ < δ_tube / (2 * (C_lip + 1)) := by
    simpa [dist_eq_norm] using hdist_w.trans_le (min_le_right _ _)
  have hstate_close : ∀ s ∈ Set.Icc a b, ‖Φ w s - Φ w₀ s‖ < δ_tube := by
    intro s hs
    calc
      ‖Φ w s - Φ w₀ s‖ ≤ C_lip * ‖w - w₀‖ := hstate_lip w hw_ball s hs
      _ ≤ (C_lip + 1) * (δ_tube / (2 * (C_lip + 1))) :=
        mul_le_mul (by linarith) hw_small.le (norm_nonneg _) (by positivity)
      _ = δ_tube / 2 := by field_simp
      _ < δ_tube := half_lt_self hδ_tube
  have hDF_close : ∀ s ∈ Set.Icc a b,
      ‖DF (w.1, s, Φ w s) - DF (w₀.1, s, Φ w₀ s)‖ ≤ η := by
    intro s hs
    obtain ⟨τc, hτcS, hdist_s⟩ :=
      mem_iUnion₂.mp (hS_cov (mem_univ (⟨s, hs⟩ : Set.Icc a b)))
    have hδ_le : δ_tube ≤ r τc / 2 := Finset.inf'_le (fun u ↦ r u / 2) hτcS
    have hmem_ball : (w.1, s, Φ w s) ∈ Metric.ball (w₀.1, (τc : ℝ), Φ w₀ τc) (r τc) := by
      rw [Metric.mem_ball]
      have hw_dist : dist (w.1, s, Φ w s) (w₀.1, s, Φ w₀ s) < r τc / 2 := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_right dist_nonneg, dist_eq_norm, dist_eq_norm]
        have hw1_lt : ‖w.1 - w₀.1‖ < δ_tube := by
          calc
            ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := norm_fst_le (w - w₀)
            _ < δ_tube / (2 * (C_lip + 1)) := hw_small
            _ ≤ δ_tube := by rw [div_le_iff₀ (by positivity)]; nlinarith
        exact (max_lt hw1_lt (hstate_close s hs)).trans_le hδ_le
      exact lt_of_le_of_lt (dist_triangle (w.1, s, Φ w s) (w₀.1, s, Φ w₀ s)
        (w₀.1, (τc : ℝ), Φ w₀ τc))
        (by linarith [hw_dist,
          show dist (w₀.1, s, Φ w₀ s) (w₀.1, (τc : ℝ), Φ w₀ τc) < r τc / 2 from hdist_s])
    have hb1 := hball_DF τc (w.1, s, Φ w s) hmem_ball
    have hb2 := hball_DF τc (w₀.1, s, Φ w₀ s) (by
      rw [Metric.mem_ball]
      exact lt_of_lt_of_le hdist_s (half_le_self (hr τc).le))
    calc
      ‖DF (w.1, s, Φ w s) - DF (w₀.1, s, Φ w₀ s)‖
        ≤ ‖DF (w.1, s, Φ w s) - DF (w₀.1, (τc : ℝ), Φ w₀ τc)‖ +
            ‖DF (w₀.1, (τc : ℝ), Φ w₀ τc) - DF (w₀.1, s, Φ w₀ s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η / 2 + η / 2 := add_le_add hb1.le (by rw [norm_sub_rev]; exact hb2.le)
      _ = η := add_halves η
  obtain ⟨_, _, hVw_cont, hVw_lip⟩ :=
    linVarField_regularity hΩ hF (hΦ_sol w hw_mem).1 (hΦ_sol w hw_mem).2.2.1
  let Yw : ℝ → (P × E) →L[ℝ] E :=
    nonautFlow (linVarField F w Φ) a b t₀ (ContinuousLinearMap.snd ℝ P E)
  have hYw_cont : ContinuousOn Yw (Set.Icc a b) :=
    continuousOn_nonautFlow ht₀ hVw_cont hVw_lip _
  have hYw_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt Yw (linVarField F w Φ s (Yw s)) s :=
    fun s hs ↦ hasDerivAt_nonautFlow ht₀ hVw_cont hVw_lip _ hs
  have hY₀_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt Y₀ (linVarField F w₀ Φ s (Y₀ s)) s :=
    fun s hs ↦ hasDerivAt_nonautFlow ht₀ hV₀_cont hV₀_lip _ hs
  have hgr_Y := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ Yw s - Y₀ s)
    (f' := fun s ↦ linVarField F w Φ s (Yw s) - linVarField F w₀ Φ s (Y₀ s))
    (δ := 0) (K := K) (ε := η * (M_Y + 1)) ht₀
    (hYw_cont.sub hY₀_cont)
    (fun s hs ↦ (hYw_deriv s hs).sub (hY₀_deriv s hs))
    (by simp [Yw, Y₀, nonautFlow_init _ ht₀])
    (fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc a b := Ioo_subset_Icc_self hs
      have hAxw : ‖fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)‖ ≤ K := by
        rw [partial_fderiv_state_eq hΩ hF ((hΦ_sol w hw_mem).1 s hs_mem)]
        have hDF_w : ‖DF (w.1, s, Φ w s)‖ ≤ K := by
          have h1 := hDF_close s hs_mem
          have h2 : ‖DF (w₀.1, s, Φ w₀ s)‖ ≤ max M_DF0 0 :=
            (hM_DF0 s hs_mem).trans (le_max_left _ _)
          have h3 : η ≤ 1 := by dsimp only [η]; exact min_le_left _ _
          have h4 := norm_le_insert' (DF (w.1, s, Φ w s)) (DF (w₀.1, s, Φ w₀ s))
          dsimp only [K]; linarith
        calc
          ‖(DF (w.1, s, Φ w s)).comp
              ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))‖
            ≤ ‖DF (w.1, s, Φ w s)‖ *
                ‖((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K * 1 := by
              refine mul_le_mul hDF_w ?_ (norm_nonneg _) hK.le
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                simp [Prod.norm_def]
          _ = K := mul_one K
      have hAx_diff : ‖fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s) -
          fderiv ℝ (fun y ↦ F w₀.1 s y) (Φ w₀ s)‖ ≤ η := by
        rw [partial_fderiv_state_eq hΩ hF ((hΦ_sol w hw_mem).1 s hs_mem),
          partial_fderiv_state_eq hΩ hF ((hΦ_sol w₀ hw₀).1 s hs_mem),
          ← ContinuousLinearMap.sub_comp]
        calc
          ‖(DF (w.1, s, Φ w s) - DF (w₀.1, s, Φ w₀ s)).comp
              ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))‖
            ≤ ‖DF (w.1, s, Φ w s) - DF (w₀.1, s, Φ w₀ s)‖ *
                ‖((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ η * 1 := by
              refine mul_le_mul (hDF_close s hs_mem) ?_ (norm_nonneg _) hη.le
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                simp [Prod.norm_def]
          _ = η := mul_one η
      have hAp_diff : ‖(fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1).comp
          (ContinuousLinearMap.fst ℝ P E) -
          (fderiv ℝ (fun p' ↦ F p' s (Φ w₀ s)) w₀.1).comp
          (ContinuousLinearMap.fst ℝ P E)‖ ≤ η := by
        rw [partial_fderiv_param_eq hΩ hF ((hΦ_sol w hw_mem).1 s hs_mem),
          partial_fderiv_param_eq hΩ hF ((hΦ_sol w₀ hw₀).1 s hs_mem),
          ← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.sub_comp]
        calc
          ‖((DF (w.1, s, Φ w s) - DF (w₀.1, s, Φ w₀ s)).comp
              ((ContinuousLinearMap.id ℝ P).prod ((0 : P →L[ℝ] ℝ).prod (0 : P →L[ℝ] E)))).comp
              (ContinuousLinearMap.fst ℝ P E)‖
            ≤ ‖(DF (w.1, s, Φ w s) - DF (w₀.1, s, Φ w₀ s)).comp
                ((ContinuousLinearMap.id ℝ P).prod ((0 : P →L[ℝ] ℝ).prod (0 : P →L[ℝ] E)))‖ *
                ‖ContinuousLinearMap.fst ℝ P E‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖DF (w.1, s, Φ w s) - DF (w₀.1, s, Φ w₀ s)‖ *
                ‖((ContinuousLinearMap.id ℝ P).prod ((0 : P →L[ℝ] ℝ).prod (0 : P →L[ℝ] E)))‖) *
                ‖ContinuousLinearMap.fst ℝ P E‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ (η * 1) * 1 := by
              refine mul_le_mul (mul_le_mul (hDF_close s hs_mem) ?_ (norm_nonneg _) hη.le)
                (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                  simpa using norm_fst_le v)
                (norm_nonneg _) (mul_nonneg hη.le zero_le_one)
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                simp [Prod.norm_def]
          _ = η := by ring
      have hsplit : linVarField F w Φ s (Yw s) - linVarField F w₀ Φ s (Y₀ s) =
          (fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)).comp (Yw s - Y₀ s) +
          ((fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s) -
            fderiv ℝ (fun y ↦ F w₀.1 s y) (Φ w₀ s)).comp (Y₀ s) +
           ((fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1).comp (ContinuousLinearMap.fst ℝ P E) -
            (fderiv ℝ (fun p' ↦ F p' s (Φ w₀ s)) w₀.1).comp (ContinuousLinearMap.fst ℝ P E))) := by
        simp only [linVarField, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
        abel
      have hY₀_le : ‖Y₀ s‖ ≤ M_Y := (hM_Y0 s hs_mem).trans (le_max_left _ _)
      rw [hsplit]
      calc
        ‖(fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)).comp (Yw s - Y₀ s) +
            ((fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s) -
              fderiv ℝ (fun y ↦ F w₀.1 s y) (Φ w₀ s)).comp (Y₀ s) +
             ((fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1).comp (ContinuousLinearMap.fst ℝ P E) -
              (fderiv ℝ (fun p' ↦ F p' s (Φ w₀ s)) w₀.1).comp (ContinuousLinearMap.fst ℝ P E)))‖
          ≤ ‖(fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s)).comp (Yw s - Y₀ s)‖ +
              (‖(fderiv ℝ (fun y ↦ F w.1 s y) (Φ w s) -
                fderiv ℝ (fun y ↦ F w₀.1 s y) (Φ w₀ s)).comp (Y₀ s)‖ +
               ‖(fderiv ℝ (fun p' ↦ F p' s (Φ w s)) w.1).comp (ContinuousLinearMap.fst ℝ P E) -
                (fderiv ℝ (fun p' ↦ F p' s (Φ w₀ s)) w₀.1).comp (ContinuousLinearMap.fst ℝ P E)‖) :=
            (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ K * ‖Yw s - Y₀ s‖ + (η * M_Y + η) :=
            add_le_add
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right hAxw (norm_nonneg _)))
              (add_le_add
                ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul hAx_diff hY₀_le (norm_nonneg _) hη.le))
                hAp_diff)
        _ = K * ‖Yw s - Y₀ s‖ + η * (M_Y + 1) := by ring)
    t htIcc
  have hε_nn : 0 ≤ η * (M_Y + 1) := mul_nonneg hη.le (by linarith [hM_Y_nonneg])
  have hgr0 := TauCeti.gronwallBound_zero_le_mul_exp hK.le hε_nn (x := |t - t₀|)
  have hdist_le : |t - t₀| ≤ b - a + 1 := by
    rw [abs_le]; exact ⟨by linarith [htIcc.1, ht₀.2], by linarith [htIcc.2, ht₀.1]⟩
  have hexp_le : Real.exp (K * |t - t₀|) ≤ Real.exp (K * (b - a)) := by
    have : |t - t₀| ≤ b - a := by
      rw [abs_le]; exact ⟨by linarith [htIcc.1, ht₀.2], by linarith [htIcc.2, ht₀.1]⟩
    gcongr
  have hη_eps : η * C_gron ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * C_gron) := by dsimp only [η]; exact min_le_right _ _
    have h2 : η * (2 * C_gron) ≤ ε := (le_div_iff₀ (mul_pos zero_lt_two hC_gron)).mp h1
    linarith
  have hYw_t : ‖Yw t - Y₀ t‖ ≤ ε / 2 := by
    calc
      ‖Yw t - Y₀ t‖ ≤ gronwallBound 0 K (η * (M_Y + 1)) |t - t₀| := hgr_Y
      _ ≤ (η * (M_Y + 1)) * |t - t₀| * Real.exp (K * |t - t₀|) := hgr0
      _ ≤ (η * (M_Y + 1)) * (b - a + 1) * Real.exp (K * (b - a)) := by gcongr
      _ = η * C_gron := by dsimp only [C_gron]; ring
      _ ≤ ε / 2 := hη_eps
  have hY₀_t : ‖Y₀ t - Y₀ t₁‖ < ε / 2 := by
    simpa [dist_eq_norm] using hball_t ⟨hdist_t, htIcc⟩
  rw [dist_eq_norm, fderiv_parametricFlow_eq_nonautFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol hw_mem htIcc,
    fderiv_parametricFlow_eq_nonautFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol hw₀ ht₁]
  change ‖Yw t - Y₀ t₁‖ < ε
  calc
    ‖Yw t - Y₀ t₁‖ ≤ ‖Yw t - Y₀ t‖ + ‖Y₀ t - Y₀ t₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hYw_t hY₀_t
    _ = ε := add_halves ε

/-- **Joint Fréchet differentiability of a parametric ODE flow** `(w, t) ↦ Φ w t` at every
`(w, t) ∈ W ×ˢ Set.Ioo a b`. -/
theorem hasFDerivAt_parametricFlow_joint
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t)
    {w : P × E} (hw : w ∈ W) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasFDerivAt (fun q : (P × E) × ℝ ↦ Φ q.1 q.2)
      ((fderiv ℝ (fun w' ↦ Φ w' t) w).comp (ContinuousLinearMap.fst ℝ (P × E) ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ (F w.1 t (Φ w t))).comp
          (ContinuousLinearMap.snd ℝ (P × E) ℝ))
      (w, t) :=
  hasFDerivAt_prod_of_hasFDerivAt_partial
    (D₁ := fun q : (P × E) × ℝ ↦ fderiv ℝ (fun w' ↦ Φ w' q.2) q.1)
    (D₂ := fun q : (P × E) × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (F q.1.1 q.2 (Φ q.1 q.2)))
    hW hw ht (Ioo_mem_nhds ht.1 ht.2)
    (fun w' hw' t' ht' ↦ (hΦ_diff w' hw' t' (Ioo_subset_Icc_self ht')).hasFDerivAt)
    (((continuousOn_fderiv_parametricFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol).mono
      (prod_mono_right Ioo_subset_Icc_self)).continuousAt
      ((hW.prod isOpen_Ioo).mem_nhds ⟨hw, ht⟩))
    (((hΦ_sol w hw).2.2.2 t ht).hasFDerivAt)

/-- **Joint `C^1` regularity of a parametric ODE flow** `(w, t) ↦ Φ w t` on
`W ×ˢ Set.Ioo a b`. -/
theorem contDiffOn_parametricFlow_joint
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t) :
    ContDiffOn ℝ 1 (fun q : (P × E) × ℝ ↦ Φ q.1 q.2) (W ×ˢ Set.Ioo a b) := by
  refine contDiffOn_one_of_hasFDerivAt_partial (hW.prod isOpen_Ioo)
    (fun q hq ↦ (hΦ_diff q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)).hasFDerivAt)
    (fun q hq ↦ ((hΦ_sol q.1 hq.1).2.2.2 q.2 hq.2).hasFDerivAt)
    ((continuousOn_fderiv_parametricFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol).mono
      (prod_mono_right Ioo_subset_Icc_self))
    ?_
  let Ψ : (P × E) × ℝ → E := fun q ↦ Φ q.1 q.2
  have hΨ_cont : ContinuousOn Ψ (W ×ˢ Set.Ioo a b) := fun q hq ↦
    (hasFDerivAt_parametricFlow_joint hΩ hF hW ht₀ hΦ_diff hΦ_sol
      hq.1 hq.2).continuousAt.continuousWithinAt
  have harg : ContinuousOn (fun q : (P × E) × ℝ ↦ (q.1.1, q.2, Ψ q)) (W ×ˢ Set.Ioo a b) :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk hΨ_cont)
  have hF_comp :
      ContinuousOn (fun q : (P × E) × ℝ ↦ F q.1.1 q.2 (Φ q.1 q.2)) (W ×ˢ Set.Ioo a b) :=
    hF.continuousOn.comp harg fun q hq ↦ (hΦ_sol q.1 hq.1).1 q.2 (Ioo_subset_Icc_self hq.2)
  have hspan_cont : Continuous (ContinuousLinearMap.toSpanSingleton ℝ : E → ℝ →L[ℝ] E) :=
    IsBoundedLinearMap.continuous (𝕜 := ℝ)
      ⟨⟨fun x y ↦ by ext; simp, fun c x ↦ by ext; simp⟩,
        ⟨1, zero_lt_one, fun x ↦ by simp⟩⟩
  exact hspan_cont.comp_continuousOn hF_comp

/-- **First-order parameter sensitivity ODE**: for `(p, x₀) ∈ W` and `t ∈ (a, b)`, the parameter
Jacobian `u(t) = fderiv ℝ (fun p' ↦ Φ (p', x₀) t) p` solves
`u'(t) = ∂_p F(p, t, Φ(p, x₀, t)) + ∂_x F(p, t, Φ(p, x₀, t)) ∘ u(t)`. -/
theorem parametricFlow_sensitivity_param_hasDerivAt
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t)
    {p : P} {x₀ : E} (hw : (p, x₀) ∈ W) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun p' ↦ Φ (p', x₀) s) p)
      (fderiv ℝ (fun p' ↦ F p' t (Φ (p, x₀) t)) p +
        (fderiv ℝ (fun y ↦ F p t y) (Φ (p, x₀) t)).comp
          (fderiv ℝ (fun p' ↦ Φ (p', x₀) t) p))
      t := by
  obtain ⟨_, _, hV_cont, hV_lip⟩ :=
    linVarField_regularity hΩ hF (hΦ_sol (p, x₀) hw).1 (hΦ_sol (p, x₀) hw).2.2.1
  let Y : ℝ → (P × E) →L[ℝ] E :=
    nonautFlow (linVarField F (p, x₀) Φ) a b t₀ (ContinuousLinearMap.snd ℝ P E)
  have hY_deriv : HasDerivAt Y (linVarField F (p, x₀) Φ t (Y t)) t :=
    hasDerivAt_nonautFlow ht₀ hV_cont hV_lip _ ht
  let postInl : ((P × E) →L[ℝ] E) →L[ℝ] (P →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ P (P × E) E).flip (ContinuousLinearMap.inl ℝ P E)
  have hcomp := postInl.hasFDerivAt.comp_hasDerivAt t hY_deriv
  have hcongr : EqOn (fun s ↦ postInl (Y s)) (fun s ↦ fderiv ℝ (fun p' ↦ Φ (p', x₀) s) p)
      (Set.Icc a b) := by
    intro s hs
    have hf_s : fderiv ℝ (fun w' ↦ Φ w' s) (p, x₀) = Y s :=
      fderiv_parametricFlow_eq_nonautFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol hw hs
    have hslice := TauCeti.fderiv_slice_left (hΦ_diff (p, x₀) hw s hs)
    exact (congrArg postInl hf_s).symm.trans hslice.symm
  refine (hcomp.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      (hcongr (Ioo_subset_Icc_self hs)).symm)).congr_deriv ?_
  ext v
  simp [postInl, linVarField, ← hcongr (Ioo_subset_Icc_self ht), add_comm]

/-- **First-order initial-condition sensitivity ODE**: for `(p, x₀) ∈ W` and `t ∈ (a, b)`, the
state Jacobian `v(t) = fderiv ℝ (fun x' ↦ Φ (p, x') t) x₀` solves
`v'(t) = ∂_x F(p, t, Φ(p, x₀, t)) ∘ v(t)`. -/
theorem parametricFlow_sensitivity_init_hasDerivAt
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t)
    {p : P} {x₀ : E} (hw : (p, x₀) ∈ W) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun x' ↦ Φ (p, x') s) x₀)
      ((fderiv ℝ (fun y ↦ F p t y) (Φ (p, x₀) t)).comp
        (fderiv ℝ (fun x' ↦ Φ (p, x') t) x₀))
      t := by
  obtain ⟨_, _, hV_cont, hV_lip⟩ :=
    linVarField_regularity hΩ hF (hΦ_sol (p, x₀) hw).1 (hΦ_sol (p, x₀) hw).2.2.1
  let Y : ℝ → (P × E) →L[ℝ] E :=
    nonautFlow (linVarField F (p, x₀) Φ) a b t₀ (ContinuousLinearMap.snd ℝ P E)
  have hY_deriv : HasDerivAt Y (linVarField F (p, x₀) Φ t (Y t)) t :=
    hasDerivAt_nonautFlow ht₀ hV_cont hV_lip _ ht
  let postInr : ((P × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (P × E) E).flip (ContinuousLinearMap.inr ℝ P E)
  have hcomp := postInr.hasFDerivAt.comp_hasDerivAt t hY_deriv
  have hcongr : EqOn (fun s ↦ postInr (Y s)) (fun s ↦ fderiv ℝ (fun x' ↦ Φ (p, x') s) x₀)
      (Set.Icc a b) := by
    intro s hs
    have hf_s : fderiv ℝ (fun w' ↦ Φ w' s) (p, x₀) = Y s :=
      fderiv_parametricFlow_eq_nonautFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol hw hs
    have hslice := TauCeti.fderiv_slice_right (hΦ_diff (p, x₀) hw s hs)
    exact (congrArg postInr hf_s).symm.trans hslice.symm
  refine (hcomp.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      (hcongr (Ioo_subset_Icc_self hs)).symm)).congr_deriv ?_
  ext v
  simp [postInr, linVarField, ← hcongr (Ioo_subset_Icc_self ht)]

/-- **Exponential Grönwall bound for parameter sensitivity**: if
`‖∂_x F(p, s, Φ(p, x₀, s))‖ ≤ L_x` (`L_x > 0`) and `‖∂_p F(p, s, Φ(p, x₀, s))‖ ≤ L_p` (`L_p ≥ 0`)
on `[a, b]`, then `‖∂_p Φ(p, x₀, t)‖ ≤ (L_p / L_x) (e^{L_x |t - t₀|} - 1)`. -/
theorem parametricFlow_sensitivity_param_norm_le
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ L_x L_p : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hLx : 0 < L_x) (hLp : 0 ≤ L_p)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t)
    {p : P} {x₀ : E} (hw : (p, x₀) ∈ W)
    (hFx_bound : ∀ s ∈ Set.Icc a b, ‖fderiv ℝ (fun y ↦ F p s y) (Φ (p, x₀) s)‖ ≤ L_x)
    (hFp_bound : ∀ s ∈ Set.Icc a b, ‖fderiv ℝ (fun p' ↦ F p' s (Φ (p, x₀) s)) p‖ ≤ L_p)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖fderiv ℝ (fun p' ↦ Φ (p', x₀) t) p‖ ≤ (L_p / L_x) * (Real.exp (L_x * |t - t₀|) - 1) := by
  have _ := hLp
  let u : ℝ → P →L[ℝ] E := fun s ↦ fderiv ℝ (fun p' ↦ Φ (p', x₀) s) p
  let postInl : ((P × E) →L[ℝ] E) →L[ℝ] (P →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ P (P × E) E).flip (ContinuousLinearMap.inl ℝ P E)
  have hu_eq : EqOn u
      (postInl ∘ (fun q : (P × E) × ℝ ↦ fderiv ℝ (fun w' ↦ Φ w' q.2) q.1) ∘
        fun s : ℝ ↦ ((p, x₀), s))
      (Set.Icc a b) :=
    fun s hs ↦ TauCeti.fderiv_slice_left (hΦ_diff (p, x₀) hw s hs)
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    (postInl.continuous.comp_continuousOn
      ((continuousOn_fderiv_parametricFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol).comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hw, hs⟩)).congr
      fun s hs ↦ by simpa using hu_eq hs
  have hu_init : u t₀ = 0 := by
    rw [hu_eq ht₀]
    simp only [Function.comp_apply,
      fderiv_parametricFlow_eq_nonautFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol hw ht₀,
      nonautFlow_init _ ht₀]
    ext v; simp [postInl]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := u)
    (f' := fun s ↦ fderiv ℝ (fun p' ↦ F p' s (Φ (p, x₀) s)) p +
      (fderiv ℝ (fun y ↦ F p s y) (Φ (p, x₀) s)).comp (u s))
    (δ := 0) (K := L_x) (ε := L_p) ht₀ hu_cont
    (fun s hs ↦ parametricFlow_sensitivity_param_hasDerivAt hΩ hF hW ht₀ hΦ_diff hΦ_sol hw hs)
    (by simp [hu_init])
    (fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc a b := Ioo_subset_Icc_self hs
      calc
        ‖fderiv ℝ (fun p' ↦ F p' s (Φ (p, x₀) s)) p +
            (fderiv ℝ (fun y ↦ F p s y) (Φ (p, x₀) s)).comp (u s)‖
          ≤ ‖fderiv ℝ (fun p' ↦ F p' s (Φ (p, x₀) s)) p‖ +
              ‖(fderiv ℝ (fun y ↦ F p s y) (Φ (p, x₀) s)).comp (u s)‖ := norm_add_le _ _
        _ ≤ L_p + L_x * ‖u s‖ :=
            add_le_add (hFp_bound s hs_mem)
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (hFx_bound s hs_mem) (norm_nonneg _)))
        _ = L_x * ‖u s‖ + L_p := add_comm _ _)
    t ht
  have hgb :
      gronwallBound 0 L_x L_p |t - t₀| = (L_p / L_x) * (Real.exp (L_x * |t - t₀|) - 1) := by
    unfold gronwallBound
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hLx.ne', zero_mul, zero_add]
  exact hgr.trans_eq hgb

/-- **Exponential Grönwall bound for initial-condition sensitivity**: if
`‖∂_x F(p, s, Φ(p, x₀, s))‖ ≤ L_x` (`L_x ≥ 0`) on `[a, b]`, then
`‖∂_{x₀} Φ(p, x₀, t)‖ ≤ e^{L_x |t - t₀|}`. -/
theorem parametricFlow_sensitivity_init_norm_le
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {W : Set (P × E)} (hW : IsOpen W) {Φ : P × E → ℝ → E}
    {a b t₀ L_x : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hLx : 0 ≤ L_x)
    (hΦ_diff : ∀ w ∈ W, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun w' ↦ Φ w' t) w)
    (hΦ_sol : ∀ w ∈ W,
      (∀ t ∈ Set.Icc a b, (w.1, t, Φ w t) ∈ Ω) ∧
      Φ w t₀ = w.2 ∧
      ContinuousOn (Φ w) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (Φ w) (F w.1 t (Φ w t)) t)
    {p : P} {x₀ : E} (hw : (p, x₀) ∈ W)
    (hFx_bound : ∀ s ∈ Set.Icc a b, ‖fderiv ℝ (fun y ↦ F p s y) (Φ (p, x₀) s)‖ ≤ L_x)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖fderiv ℝ (fun x' ↦ Φ (p, x') t) x₀‖ ≤ Real.exp (L_x * |t - t₀|) := by
  have _ := hLx
  let v : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (fun x' ↦ Φ (p, x') s) x₀
  let postInr : ((P × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (P × E) E).flip (ContinuousLinearMap.inr ℝ P E)
  have hv_eq : EqOn v
      (postInr ∘ (fun q : (P × E) × ℝ ↦ fderiv ℝ (fun w' ↦ Φ w' q.2) q.1) ∘
        fun s : ℝ ↦ ((p, x₀), s))
      (Set.Icc a b) :=
    fun s hs ↦ TauCeti.fderiv_slice_right (hΦ_diff (p, x₀) hw s hs)
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    (postInr.continuous.comp_continuousOn
      ((continuousOn_fderiv_parametricFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol).comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hw, hs⟩)).congr
      fun s hs ↦ by simpa using hv_eq hs
  have hv_init : v t₀ = ContinuousLinearMap.id ℝ E := by
    rw [hv_eq ht₀]
    simp only [Function.comp_apply,
      fderiv_parametricFlow_eq_nonautFlow hΩ hF hW ht₀ hΦ_diff hΦ_sol hw ht₀,
      nonautFlow_init _ ht₀]
    ext y; simp [postInr]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := v)
    (f' := fun s ↦ (fderiv ℝ (fun y ↦ F p s y) (Φ (p, x₀) s)).comp (v s))
    (δ := 1) (K := L_x) (ε := 0) ht₀ hv_cont
    (fun s hs ↦ parametricFlow_sensitivity_init_hasDerivAt hΩ hF hW ht₀ hΦ_diff hΦ_sol hw hs)
    (by rw [hv_init]; exact ContinuousLinearMap.norm_id_le)
    (fun s hs ↦ by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hFx_bound s (Ioo_subset_Icc_self hs)) (norm_nonneg _)))
    t ht
  simpa only [gronwallBound_ε0, one_mul] using hgr

end JointAndSensitivity

end ODE
