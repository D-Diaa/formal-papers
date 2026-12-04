module

public import PaperLib.Optimization.NonlinearProgramming.ParametricSensitivity.BasicExt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Optimal-Value Lipschitz Stability for Parametric Inequality Programs

Reusable perturbation stability theory for smooth parametric inequality programs
$\min_{z \in Z} \{ f(z, x) \mid g_j(z, x) \le 0 \text{ for all } j \in J \}$:

1. **Local Lipschitz stability of the optimal value function (Still Lemma 6.2)**:
   `exists_lipschitzOnWith_optValue_of_hasPartialMFCQ` establishing local feasibility, minimizer
   existence, and `LipschitzOnWith` regularity of `optValue` near `xBar` under partial MFCQ on the
   nominal minimizer set.
2. **Hypothesis-sharpness witness**:
   `exists_not_lipschitzOnWith_optValue_without_hasPartialMFCQ` showing that dropping
   `HasPartialMFCQ` destroys local Lipschitz continuity of `optValue`.

## Main declarations

- `PaperLib.Optimization.ParametricIneqProgram.exists_lipschitzOnWith_optValue_of_hasPartialMFCQ`.
- `PaperLib.Optimization.exists_not_lipschitzOnWith_optValue_without_hasPartialMFCQ`.
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff NNReal

namespace PaperLib.Optimization

namespace ParametricIneqProgram

section PartialCalculusHelpers
variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma contDiffAt_of_contDiffOn_prod {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    ContDiffAt ℝ 1 φ (z, x) :=
  hφ.contDiffAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ z, hx⟩)

private lemma hasFDerivAt_partial_z {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    HasFDerivAt (fun w ↦ φ (w, x))
      ((fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inl ℝ Z X)) z := by
  have h1 := (contDiffAt_of_contDiffOn_prod hT hφ hx (z := z)).differentiableAt one_ne_zero
    |>.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Z ↦ (w, x)) (ContinuousLinearMap.inl ℝ Z X) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)
  exact h1.comp z h2

private lemma fderiv_partial_z_eq {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    fderiv ℝ (fun w ↦ φ (w, x)) z = (fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inl ℝ Z X) :=
  (hasFDerivAt_partial_z hT hφ hx).fderiv

private lemma hasFDerivAt_partial_x {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    HasFDerivAt (fun y ↦ φ (z, y))
      ((fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inr ℝ Z X)) x := by
  have h1 := (contDiffAt_of_contDiffOn_prod hT hφ hx (z := z)).differentiableAt one_ne_zero
    |>.hasFDerivAt
  have h2 : HasFDerivAt (fun y : X ↦ (z, y)) (ContinuousLinearMap.inr ℝ Z X) x :=
    (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  exact h1.comp x h2

private lemma fderiv_partial_x_eq {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    fderiv ℝ (fun y ↦ φ (z, y)) x = (fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inr ℝ Z X) :=
  (hasFDerivAt_partial_x hT hφ hx).fderiv

private lemma continuousOn_fderiv_partial_z {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) (ξ : Z) :
    ContinuousOn (fun p : Z × X ↦ fderiv ℝ (fun w ↦ φ (w, p.2)) p.1 ξ) (Set.univ ×ˢ T) := by
  have hc : ContinuousOn (fderiv ℝ φ) (Set.univ ×ˢ T) :=
    hφ.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hT) le_rfl
  have hcomp : ContinuousOn (fun p : Z × X ↦ fderiv ℝ φ p (ξ, 0)) (Set.univ ×ˢ T) :=
    (ContinuousLinearMap.apply ℝ ℝ (ξ, (0 : X))).continuous.comp_continuousOn hc
  refine hcomp.congr fun p hp ↦ ?_
  rw [fderiv_partial_z_eq hT hφ hp.2]
  rfl

private lemma exists_fderiv_norm_bound_on_compact {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {K : Set Z} (hK : IsCompact K) {xBar : X}
    (hxBar : xBar ∈ T) :
    ∃ r > 0, Metric.ball xBar r ⊆ T ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ K, ∀ x ∈ Metric.ball xBar r, ‖fderiv ℝ φ (z, x)‖ ≤ M := by
  classical
  obtain ⟨rT, hrT_pos, hrT_sub⟩ := Metric.isOpen_iff.mp hT xBar hxBar
  have hcont : ContinuousOn (fun p : Z × X ↦ ‖fderiv ℝ φ p‖) (Set.univ ×ˢ T) :=
    (hφ.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hT) le_rfl).norm
  have hloc : ∀ z ∈ K, ∃ ρ > 0, ∃ η > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ z' ∈ Metric.ball z ρ, ∀ x ∈ Metric.ball xBar η, ‖fderiv ℝ φ (z', x)‖ ≤ M := by
    intro z _
    have hcz : ContinuousAt (fun p : Z × X ↦ ‖fderiv ℝ φ p‖) (z, xBar) :=
      hcont.continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ z, hxBar⟩)
    have hev := hcz.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ φ (z, xBar)‖))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨p, hp, q, hq, hpq⟩ := hev
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hp
    obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp hq
    exact ⟨ρ, hρ, η, hη, ‖fderiv ℝ φ (z, xBar)‖ + 1, by positivity,
      fun z' hz' x hx ↦ (hpq (hρ_sub hz') (hη_sub hx)).le⟩
  choose ρ hρ η hη M hM_nn hM_bd using hloc
  obtain ⟨t, ht_sub, ht_cov⟩ := hK.elim_nhds_subcover
    (fun z ↦ if hz : z ∈ K then Metric.ball z (ρ z hz) else ∅)
    fun z hz ↦ by rw [dite_eq_left hz]; exact Metric.ball_mem_nhds z (hρ z hz)
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · exact ⟨rT, hrT_pos, hrT_sub, 0, le_rfl, fun z hz _ _ ↦
      False.elim (by simpa using ht_cov hz)⟩
  · let r : ℝ := min rT (t.inf' ht_ne fun z ↦ if hz : z ∈ K then η z hz else 1)
    have hr_pos : 0 < r := lt_min hrT_pos ((Finset.lt_inf'_iff ht_ne).2 fun z hz ↦ by
      rw [dite_eq_left (ht_sub z hz)]; exact hη z (ht_sub z hz))
    let Mmax : ℝ := t.sup' ht_ne fun z ↦ if hz : z ∈ K then M z hz else 0
    have hMmax_nn : 0 ≤ Mmax := by
      obtain ⟨z₀, hz₀⟩ := ht_ne
      have h0 := hM_nn z₀ (ht_sub z₀ hz₀)
      have heq : M z₀ (ht_sub z₀ hz₀) = if hz : z₀ ∈ K then M z₀ hz else 0 :=
        (dite_eq_left (ht_sub z₀ hz₀)).symm
      exact (h0.trans_eq heq).trans
        (Finset.le_sup' (fun z ↦ if hz : z ∈ K then M z hz else 0) hz₀)
    refine ⟨r, hr_pos, (Metric.ball_subset_ball (min_le_left _ _)).trans hrT_sub,
      Mmax, hMmax_nn, fun z hz x hx ↦ ?_⟩
    obtain ⟨u, hu_mem, hu_ball⟩ := mem_iUnion₂.1 (ht_cov hz)
    have huK := ht_sub u hu_mem
    rw [dite_eq_left huK] at hu_ball
    have hx_u : x ∈ Metric.ball xBar (η u huK) :=
      Metric.ball_subset_ball ((min_le_right _ _).trans
        ((Finset.inf'_le (fun v ↦ if hv : v ∈ K then η v hv else 1) hu_mem).trans_eq
          (dite_eq_left huK))) hx
    exact (hM_bd u huK z hu_ball x hx_u).trans
      ((Finset.le_sup' (fun v ↦ if hv : v ∈ K then M v hv else 0) hu_mem).trans_eq'
        (dite_eq_left huK))

private lemma abs_sub_x_le_of_fderiv_bound {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {xBar : X} {r M : ℝ}
    (hr_sub : Metric.ball xBar r ⊆ T) (hM : ∀ x ∈ Metric.ball xBar r, ‖fderiv ℝ φ (z, x)‖ ≤ M)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ Metric.ball xBar r) (hx₂ : x₂ ∈ Metric.ball xBar r) :
    |φ (z, x₂) - φ (z, x₁)| ≤ M * ‖x₂ - x₁‖ := by
  have hd : ∀ x ∈ Metric.ball xBar r, HasFDerivWithinAt (fun y ↦ φ (z, y))
      ((fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inr ℝ Z X)) (Metric.ball xBar r) x :=
    fun x hx ↦ (hasFDerivAt_partial_x hT hφ (hr_sub hx)).hasFDerivWithinAt
  have hinr : ‖ContinuousLinearMap.inr ℝ Z X‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [Prod.norm_def]
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM x₁ hx₁)
  have hbd : ∀ x ∈ Metric.ball xBar r,
      ‖(fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inr ℝ Z X)‖ ≤ M := fun x hx ↦
    ((fderiv ℝ φ (z, x)).opNorm_comp_le _).trans <| by
      simpa using mul_le_mul (hM x hx) hinr (norm_nonneg _) hM_nn
  simpa [Real.norm_eq_abs] using (convex_ball xBar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd hbd hx₁ hx₂

private lemma sub_z_le_of_fderiv_le {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {ξ : Z} {x : X} (hx : x ∈ T) {t c : ℝ}
    (ht : 0 ≤ t) (hc : ∀ s ∈ Icc (0 : ℝ) t, fderiv ℝ (fun w ↦ φ (w, x)) (z + s • ξ) ξ ≤ c) :
    φ (z + t • ξ, x) - φ (z, x) ≤ c * t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · let ψ : ℝ → ℝ := fun s ↦ φ (z + s • ξ, x)
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (fderiv ℝ (fun w ↦ φ (w, x)) (z + s • ξ) ξ) s := by
      intro s
      have hline : HasDerivAt (fun u : ℝ ↦ z + u • ξ) ξ s := by
        have h0 : HasDerivAt (fun u : ℝ ↦ z + u • ξ) ((1 : ℝ) • ξ) s :=
          ((hasDerivAt_id' s).smul_const ξ).const_add z
        rwa [one_smul] at h0
      have h1 := (hasFDerivAt_partial_z hT hφ hx (z := z + s • ξ)).comp_hasDerivAt s hline
      rw [← fderiv_partial_z_eq hT hφ hx] at h1
      exact h1
    have hcont : ContinuousOn ψ (Icc 0 t) := fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ ht_pos hcont fun s _ ↦ hψ_deriv s
    have hle := (hc s (Ioo_subset_Icc_self hs)).trans_eq' hslope
    have hmul := mul_le_mul_of_nonneg_right hle ht_pos.le
    rw [sub_zero, div_mul_cancel₀ _ ht_pos.ne'] at hmul
    simpa [ψ] using hmul

end PartialCalculusHelpers

section LipschitzSensitivity
variable {Z X J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]

/-- **Local Lipschitz stability of the optimal value function (Still, Lemma 6.2)**:
if `T` is an open neighborhood of `xBar`, `P.obj` and all `P.con j` are `C¹` on `Set.univ ×ˢ T`,
`P.feasibleSet xBar` is nonempty, `P.feasibleSet x ⊆ C₀` on `Metric.ball xBar ε₀ ⊆ T` for some
compact set `C₀`, and `P.HasPartialMFCQ z xBar` holds at every minimizer `z ∈ P.minimizerSet xBar`,
then on some `Metric.ball xBar δ` (`0 < δ ≤ ε₀`), `P.feasibleSet x` and `P.minimizerSet x` are
nonempty and `P.optValue` is Lipschitz continuous. -/
theorem exists_lipschitzOnWith_optValue_of_hasPartialMFCQ (P : ParametricIneqProgram Z X J)
    {xBar : X} {T : Set X} (hT : IsOpen T) (hxBar : xBar ∈ T)
    (hne : (P.feasibleSet xBar).Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hballT : Metric.ball xBar ε₀ ⊆ T)
    {C₀ : Set Z} (hC₀ : IsCompact C₀) (hsubC₀ : ∀ x ∈ Metric.ball xBar ε₀, P.feasibleSet x ⊆ C₀)
    (hObj : ContDiffOn ℝ 1 P.obj (Set.univ ×ˢ T))
    (hCon : ∀ j, ContDiffOn ℝ 1 (P.con j) (Set.univ ×ˢ T))
    (hmfcq : ∀ z ∈ P.minimizerSet xBar, P.HasPartialMFCQ z xBar) :
    ∃ δ ∈ Ioo 0 ε₀, ∃ K : ℝ≥0,
      (∀ x ∈ Metric.ball xBar δ, (P.feasibleSet x).Nonempty ∧ (P.minimizerSet x).Nonempty) ∧
      LipschitzOnWith K P.optValue (Metric.ball xBar δ) := by
  classical
  cases nonempty_fintype J
  have hObj_cont : ContinuousOn P.obj (Set.univ ×ˢ T) := hObj.continuousOn
  have hCon_cont : ∀ j, ContinuousOn (P.con j) (Set.univ ×ˢ T) := fun j ↦ (hCon j).continuousOn
  have hObj_slice : ∀ x ∈ T, Continuous fun z ↦ P.obj (z, x) := fun x hx ↦
    hObj_cont.comp_continuous (continuous_id.prodMk continuous_const) fun z ↦ ⟨mem_univ z, hx⟩
  have hCon_slice : ∀ x ∈ T, ∀ j, Continuous fun z ↦ P.con j (z, x) := fun x hx j ↦
    (hCon_cont j).comp_continuous (continuous_id.prodMk continuous_const) fun z ↦ ⟨mem_univ z, hx⟩
  have hFeas_comp_bar : IsCompact (P.feasibleSet xBar) :=
    hC₀.of_isClosed_subset (P.isClosed_feasibleSet (hCon_slice xBar hxBar))
      (hsubC₀ xBar (Metric.mem_ball_self hε₀))
  obtain ⟨⟨zBar, hzBar⟩, hMin_comp⟩ := P.nonempty_and_isCompact_minimizerSet_of_isCompact
    hne hFeas_comp_bar (hObj_slice xBar hxBar)
  have hzBar_diff : ∀ j, DifferentiableAt ℝ (fun w ↦ P.con j (w, xBar)) zBar := fun j ↦
    (hasFDerivAt_partial_z hT (hCon j) hxBar).differentiableAt
  obtain ⟨zSlater, hzSlater⟩ := P.exists_slater_of_hasPartialMFCQ hzBar.1 (hmfcq zBar hzBar)
    hzBar_diff
  have hzSlater_cont : ∀ j, ContinuousAt (fun x ↦ P.con j (zSlater, x)) xBar := fun j ↦
    ((hCon_cont j).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨δ_sl, hδ_sl_pos, hδ_sl⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_all.2 fun j ↦ (hzSlater_cont j).eventually (gt_mem_nhds (hzSlater j)))
  -- Local MFCQ ball data around every `z₀ ∈ P.minimizerSet xBar`.
  have hloc_mfcq : ∀ z₀ ∈ P.minimizerSet xBar, ∃ (ξ : Z) (ρ c : ℝ),
      0 < ρ ∧ 0 < c ∧ Metric.ball xBar (2 * ρ) ⊆ T ∧
      (∀ j ∈ P.activeSet z₀ xBar, ∀ z ∈ Metric.ball z₀ (2 * ρ), ∀ x ∈ Metric.ball xBar (2 * ρ),
        fderiv ℝ (fun w ↦ P.con j (w, x)) z ξ ≤ -c) ∧
      (∀ j ∉ P.activeSet z₀ xBar, ∀ z ∈ Metric.ball z₀ (2 * ρ), ∀ x ∈ Metric.ball xBar (2 * ρ),
        P.con j (z, x) ≤ 0) := by
    intro z₀ hz₀
    obtain ⟨ξ, hξ⟩ := hmfcq z₀ hz₀
    have hact_c : ∀ j : P.activeSet z₀ xBar,
        ∃ r > 0, ∃ c > 0, ∀ z ∈ Metric.ball z₀ r, ∀ x ∈ Metric.ball xBar r,
          fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z ξ ≤ -c := fun j ↦ by
      let c : ℝ := -(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z₀ ξ) / 2
      have hc : 0 < c := by dsimp [c]; linarith [hξ j.1 j.2]
      have hcont : ContinuousAt (fun p : Z × X ↦ fderiv ℝ (fun w ↦ P.con j.1 (w, p.2)) p.1 ξ)
          (z₀, xBar) :=
        (continuousOn_fderiv_partial_z hT (hCon j.1) ξ).continuousAt
          ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)
      have hlt_c :
          (fun p : Z × X ↦ fderiv ℝ (fun w ↦ P.con j.1 (w, p.2)) p.1 ξ) (z₀, xBar) < -c := by
        dsimp [c]; linarith [hξ j.1 j.2]
      have hev := hcont.eventually (gt_mem_nhds hlt_c)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      obtain ⟨p, hp, q, hq, hpq⟩ := hev
      obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.eventually_nhds_iff.mp hp
      obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.eventually_nhds_iff.mp hq
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂, c, hc, fun z hz x hx ↦
        (hpq (hr₁s (Metric.ball_subset_ball (min_le_left _ _) hz))
          (hr₂s (Metric.ball_subset_ball (min_le_right _ _) hx))).le⟩
    have hinact_c : ∀ j : {j : J // j ∉ P.activeSet z₀ xBar},
        ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, ∀ x ∈ Metric.ball xBar r, P.con j.1 (z, x) ≤ 0 :=
      fun j ↦ by
        have hlt : P.con j.1 (z₀, xBar) < 0 := lt_of_le_of_ne (hz₀.1 j.1) j.2
        have hcont : ContinuousAt (P.con j.1) (z₀, xBar) :=
          (hCon_cont j.1).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)
        have hev := hcont.eventually (gt_mem_nhds hlt)
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
        obtain ⟨p, hp, q, hq, hpq⟩ := hev
        obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.eventually_nhds_iff.mp hp
        obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.eventually_nhds_iff.mp hq
        exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz x hx ↦
          (hpq (hr₁s (Metric.ball_subset_ball (min_le_left _ _) hz))
            (hr₂s (Metric.ball_subset_ball (min_le_right _ _) hx))).le⟩
    choose rA hrA cA hcA hA_bd using hact_c
    choose rI hrI hI_bd using hinact_c
    obtain ⟨rT, hrT, hrT_sub⟩ := Metric.isOpen_iff.mp hT xBar hxBar
    let rA_min : ℝ := if h : Nonempty (P.activeSet z₀ xBar) then
      Finset.univ.inf' Finset.univ_nonempty rA else rT
    let rI_min : ℝ := if h : Nonempty {j : J // j ∉ P.activeSet z₀ xBar} then
      Finset.univ.inf' Finset.univ_nonempty rI else rT
    let cMin : ℝ := if h : Nonempty (P.activeSet z₀ xBar) then
      Finset.univ.inf' Finset.univ_nonempty cA else 1
    have hrA_pos : 0 < rA_min := by
      dsimp [rA_min]; split_ifs with h
      · exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hrA j
      · exact hrT
    have hrI_pos : 0 < rI_min := by
      dsimp [rI_min]; split_ifs with h
      · exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hrI j
      · exact hrT
    have hcMin_pos : 0 < cMin := by
      dsimp [cMin]; split_ifs with h
      · exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hcA j
      · exact one_pos
    let ρ : ℝ := min (min rT rA_min) rI_min / 2
    have hρ_pos : 0 < ρ := by positivity
    have h2ρ_rT : 2 * ρ ≤ rT := by
      dsimp [ρ]
      linarith [min_le_left (min rT rA_min) rI_min, min_le_left rT rA_min]
    refine ⟨ξ, ρ, cMin, hρ_pos, hcMin_pos,
      (Metric.ball_subset_ball h2ρ_rT).trans hrT_sub, fun j hj z hz x hx ↦ ?_,
      fun j hj z hz x hx ↦ ?_⟩
    · have h_non : Nonempty (P.activeSet z₀ xBar) := ⟨⟨j, hj⟩⟩
      have h_inf := Finset.inf'_le rA (Finset.mem_univ (⟨j, hj⟩ : P.activeSet z₀ xBar))
      have hr_le : 2 * ρ ≤ rA ⟨j, hj⟩ := by
        dsimp [ρ, rA_min] at *; rw [dite_eq_left h_non] at *
        linarith [min_le_left (min rT (Finset.univ.inf' Finset.univ_nonempty rA)) rI_min,
          min_le_right rT (Finset.univ.inf' Finset.univ_nonempty rA)]
      have hc_le : cMin ≤ cA ⟨j, hj⟩ := by
        dsimp [cMin]; rw [dite_eq_left h_non]; exact Finset.inf'_le cA (Finset.mem_univ _)
      exact (hA_bd ⟨j, hj⟩ z (Metric.ball_subset_ball hr_le hz) x
        (Metric.ball_subset_ball hr_le hx)).trans (neg_le_neg hc_le)
    · have h_non : Nonempty {j : J // j ∉ P.activeSet z₀ xBar} := ⟨⟨j, hj⟩⟩
      have h_inf := Finset.inf'_le rI
        (Finset.mem_univ (⟨j, hj⟩ : {j : J // j ∉ P.activeSet z₀ xBar}))
      have hr_le : 2 * ρ ≤ rI ⟨j, hj⟩ := by
        dsimp [ρ, rI_min] at *; rw [dite_eq_left h_non] at *
        linarith [min_le_right (min rT rA_min) (Finset.univ.inf' Finset.univ_nonempty rI)]
      exact hI_bd ⟨j, hj⟩ z (Metric.ball_subset_ball hr_le hz) x
        (Metric.ball_subset_ball hr_le hx)
  choose ξ ρ c hρ hc hρ_T hρ_act hρ_inact using hloc_mfcq
  obtain ⟨F, hF_sub, hF_cov⟩ := hMin_comp.elim_nhds_subcover
    (fun z ↦ if hz : z ∈ P.minimizerSet xBar then Metric.ball z (ρ z hz) else ∅)
    fun z hz ↦ by rw [dite_eq_left hz]; exact Metric.ball_mem_nhds z (hρ z hz)
  have hF_ne : F.Nonempty := by
    by_contra hFe
    rw [Finset.not_nonempty_iff_eq_empty] at hFe
    have := hF_cov hzBar
    simp [hFe] at this
  let U : Set Z := ⋃ z ∈ F, if hz : z ∈ P.minimizerSet xBar then Metric.ball z (ρ z hz) else ∅
  have hU_open : IsOpen U := isOpen_biUnion fun z _ ↦ by
    split_ifs with hz
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have hMin_sub_U : P.minimizerSet xBar ⊆ U := hF_cov
  -- Show `P.minimizerSet x ⊆ U` for `x` sufficiently close to `xBar`.
  have hMin_near : ∃ δ₁ > 0, Metric.ball xBar δ₁ ⊆ Metric.ball xBar (min ε₀ δ_sl) ∧
      ∀ x ∈ Metric.ball xBar δ₁,
        (P.feasibleSet x).Nonempty ∧ (P.minimizerSet x).Nonempty ∧ P.minimizerSet x ⊆ U := by
    have hfeas_min : ∀ x ∈ Metric.ball xBar (min ε₀ δ_sl),
        (P.feasibleSet x).Nonempty ∧ (P.minimizerSet x).Nonempty := fun x hx ↦ by
      have hx_sl : x ∈ Metric.ball xBar δ_sl := Metric.ball_subset_ball (min_le_right _ _) hx
      have hx_e : x ∈ Metric.ball xBar ε₀ := Metric.ball_subset_ball (min_le_left _ _) hx
      have hne_x : (P.feasibleSet x).Nonempty := ⟨zSlater, fun j ↦ (hδ_sl hx_sl j).le⟩
      have hxT : x ∈ T := hballT hx_e
      have hcomp_x : IsCompact (P.feasibleSet x) :=
        hC₀.of_isClosed_subset (P.isClosed_feasibleSet (hCon_slice x hxT)) (hsubC₀ x hx_e)
      exact ⟨hne_x, (P.nonempty_and_isCompact_minimizerSet_of_isCompact hne_x hcomp_x
        (hObj_slice x hxT)).1⟩
    by_contra hnot
    push Not at hnot
    have hseq : ∀ n : ℕ, ∃ x : X, x ∈ Metric.ball xBar (min (min ε₀ δ_sl) (1 / (n + 1 : ℝ))) ∧
        ∃ z ∈ P.minimizerSet x, z ∉ U := fun n ↦ by
      have hpos : 0 < min (min ε₀ δ_sl) (1 / (n + 1 : ℝ)) :=
        lt_min (lt_min hε₀ hδ_sl_pos) (by positivity)
      obtain ⟨x, hx, hfail⟩ := hnot (min (min ε₀ δ_sl) (1 / (n + 1 : ℝ))) hpos
        (Metric.ball_subset_ball (min_le_left _ _))
      have hx_m := hfeas_min x (Metric.ball_subset_ball (min_le_left _ _) hx)
      have hnotsub := hfail hx_m.1 hx_m.2
      rw [Set.not_subset] at hnotsub
      obtain ⟨z, hz, hzU⟩ := hnotsub
      exact ⟨x, hx, z, hz, hzU⟩
    choose x hx z hz_min hzU using hseq
    have hz_C₀ : ∀ n, z n ∈ C₀ := fun n ↦
      hsubC₀ (x n) (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hx n))
        (hz_min n).1
    obtain ⟨zStar, hzStar_C₀, φ, hφ_mono, hφ_lim⟩ := hC₀.tendsto_subseq hz_C₀
    have hx_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt : dist (x (φ k)) xBar < 1 / ((φ k : ℝ) + 1) :=
        (Metric.mem_ball.1 (hx (φ k))).trans_le (min_le_right _ _)
      have hle_N : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr; exact_mod_cast hk.trans (hφ_mono.id_le k)
      exact hlt.trans_le (hle_N.trans hN.le)
    have hzStar_feas : zStar ∈ P.feasibleSet xBar := fun j ↦ by
      have htend_j : Tendsto (fun k ↦ P.con j (z (φ k), x (φ k))) atTop
          (𝓝 (P.con j (zStar, xBar))) :=
        ((hCon_cont j).continuousAt
          ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).tendsto.comp
          (hφ_lim.prodMk_nhds hx_lim)
      exact le_of_tendsto htend_j (Eventually.of_forall fun k ↦ (hz_min (φ k)).1 j)
    have hzStar_le : P.obj (zStar, xBar) ≤ P.optValue xBar := by
      rw [← P.obj_eq_optValue_of_mem_minimizerSet hzBar]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨ξ₀, hξ₀⟩ := hmfcq zBar hzBar
      have hObj_zBar : ContinuousAt (fun w ↦ P.obj (w, xBar)) zBar :=
        (hObj_slice xBar hxBar).continuousAt
      have hline_cont : ContinuousAt (fun t : ℝ ↦ zBar + t • ξ₀) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hcomp_cont : ContinuousAt (fun t : ℝ ↦ P.obj (zBar + t • ξ₀, xBar)) 0 := by
        have h0 : ContinuousAt (fun w ↦ P.obj (w, xBar)) (zBar + (0 : ℝ) • ξ₀) := by
          rw [zero_smul, add_zero]
          exact hObj_zBar
        exact ContinuousAt.comp (g := fun w ↦ P.obj (w, xBar)) (f := fun t : ℝ ↦ zBar + t • ξ₀)
          h0 hline_cont
      have htend_obj : Tendsto (fun t : ℝ ↦ P.obj (zBar + t • ξ₀, xBar)) (𝓝 0)
          (𝓝 (P.obj (zBar, xBar))) := by
        have h0 := hcomp_cont.tendsto
        rw [zero_smul, add_zero] at h0
        exact h0
      have hev_obj : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          P.obj (zBar + t • ξ₀, xBar) < P.obj (zBar, xBar) + ε :=
        nhdsWithin_le_nhds (htend_obj.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))
      have hev_con : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j : J, P.con j (zBar + t • ξ₀, xBar) < 0 :=
        Filter.eventually_all.2 fun j ↦ by
          by_cases hj : j ∈ P.activeSet zBar xBar
          · have hline : HasDerivAt (fun t : ℝ ↦ zBar + t • ξ₀) ξ₀ 0 := by
              have h0 : HasDerivAt (fun t : ℝ ↦ zBar + t • ξ₀) ((1 : ℝ) • ξ₀) 0 :=
                ((hasDerivAt_id' (0 : ℝ)).smul_const ξ₀).const_add zBar
              rwa [one_smul] at h0
            have hfz : HasFDerivAt (fun w ↦ P.con j (w, xBar))
                (fderiv ℝ (fun w ↦ P.con j (w, xBar)) zBar) (zBar + (0 : ℝ) • ξ₀) := by
              rw [zero_smul, add_zero]
              exact (hasFDerivAt_partial_z hT (hCon j) hxBar).differentiableAt.hasFDerivAt
            have hd : HasDerivAt (fun t : ℝ ↦ P.con j (zBar + t • ξ₀, xBar))
                (fderiv ℝ (fun w ↦ P.con j (w, xBar)) zBar ξ₀) 0 := by
              have hd0 := hfz.comp_hasDerivAt (0 : ℝ) hline
              exact hd0
            have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
              (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi 0) ↦ ne_of_gt ht)
            have htend : Tendsto
                (fun t : ℝ ↦ (P.con j (zBar + t • ξ₀, xBar) - P.con j (zBar, xBar)) / t)
                (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fun w ↦ P.con j (w, xBar)) zBar ξ₀)) :=
              hslope.congr fun t ↦ by simp [slope_def_field]
            filter_upwards [htend.eventually (gt_mem_nhds (hξ₀ j hj)),
              self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htp
            have hmul := mul_lt_mul_of_pos_right ht htp
            rw [div_mul_cancel₀ _ htp.ne', zero_mul, show P.con j (zBar, xBar) = 0 from hj,
              sub_zero] at hmul
            exact hmul
          · have hlt : P.con j (zBar, xBar) < 0 := lt_of_le_of_ne (hzBar.1 j) hj
            have h0 : ContinuousAt (fun w : Z ↦ P.con j (w, xBar)) (zBar + (0 : ℝ) • ξ₀) := by
              rw [zero_smul, add_zero]
              exact (hCon_slice xBar hxBar j).continuousAt
            have hline_c : ContinuousAt (fun t : ℝ ↦ zBar + t • ξ₀) 0 :=
              continuousAt_const.add (continuousAt_id.smul continuousAt_const)
            have hcont_j : ContinuousAt (fun t : ℝ ↦ P.con j (zBar + t • ξ₀, xBar)) 0 :=
              ContinuousAt.comp (g := fun w : Z ↦ P.con j (w, xBar))
                (f := fun t : ℝ ↦ zBar + t • ξ₀) h0 hline_c
            have htend_j : Tendsto (fun t : ℝ ↦ P.con j (zBar + t • ξ₀, xBar)) (𝓝 0)
                (𝓝 (P.con j (zBar, xBar))) := by
              have h0' := hcont_j.tendsto
              rw [zero_smul, add_zero] at h0'
              exact h0'
            exact nhdsWithin_le_nhds (htend_j.eventually (gt_mem_nhds hlt))
      obtain ⟨t, ht_obj, ht_con⟩ := (hev_obj.and hev_con).exists
      let z_pert : Z := zBar + t • ξ₀
      have hev_feas : ∀ᶠ k in atTop, z_pert ∈ P.feasibleSet (x (φ k)) := by
        simp_rw [ParametricIneqProgram.mem_feasibleSet_iff]
        rw [Filter.eventually_all]
        intro j
        have hcont_x : ContinuousAt (fun y ↦ P.con j (z_pert, y)) xBar :=
          ((hCon_cont j).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).comp
            (continuousAt_const.prodMk continuousAt_id)
        exact ((hcont_x.tendsto.comp hx_lim).eventually (gt_mem_nhds (ht_con j))).mono
          fun _ h ↦ h.le
      have htend_lhs : Tendsto (fun k ↦ P.obj (z (φ k), x (φ k))) atTop
          (𝓝 (P.obj (zStar, xBar))) :=
        ((hObj_cont).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).tendsto.comp
          (hφ_lim.prodMk_nhds hx_lim)
      have hpair_rhs : Tendsto (fun k ↦ (z_pert, x (φ k))) atTop (𝓝 (z_pert, xBar)) :=
        tendsto_const_nhds.prodMk_nhds hx_lim
      have htend_rhs : Tendsto (fun k ↦ P.obj (z_pert, x (φ k))) atTop
          (𝓝 (P.obj (z_pert, xBar))) :=
        ((hObj_cont).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).tendsto.comp
          hpair_rhs
      have hle_lim : P.obj (zStar, xBar) ≤ P.obj (z_pert, xBar) :=
        le_of_tendsto_of_tendsto htend_lhs htend_rhs
          (hev_feas.mono fun k hk ↦ (hz_min (φ k)).2.2 ⟨z_pert, hk, rfl⟩)
      exact hle_lim.trans ht_obj.le
    have hzStar_min : zStar ∈ P.minimizerSet xBar := by
      rw [P.minimizerSet_eq_of_isCompact hFeas_comp_bar (hObj_slice xBar hxBar)]
      exact ⟨hzStar_feas, le_antisymm hzStar_le
        (csInf_le (hFeas_comp_bar.image (hObj_slice xBar hxBar)).bddBelow
          ⟨zStar, hzStar_feas, rfl⟩)⟩
    have hzStar_nmem : zStar ∉ U :=
      hU_open.isClosed_compl.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hzU (φ k))
    exact hzStar_nmem (hMin_sub_U hzStar_min)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub, hδ₁_prop⟩ := hMin_near
  let K_z : Set Z := C₀ ∪ ⋃ z ∈ F, if hz : z ∈ P.minimizerSet xBar then
    Metric.closedBall z (2 * ρ z hz) else ∅
  have hK_z_comp : IsCompact K_z :=
    hC₀.union (F.isCompact_biUnion fun z _ ↦ by
      split_ifs with hz
      · exact isCompact_closedBall _ _
      · exact isCompact_empty)
  obtain ⟨rf, hrf_pos, hrf_sub, Mf, hMf_nn, hMf_bd⟩ :=
    exists_fderiv_norm_bound_on_compact hT hObj hK_z_comp hxBar
  have hg_bds : ∀ j : J, ∃ r > 0, Metric.ball xBar r ⊆ T ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ K_z, ∀ x ∈ Metric.ball xBar r, ‖fderiv ℝ (P.con j) (z, x)‖ ≤ M := fun j ↦
    exists_fderiv_norm_bound_on_compact hT (hCon j) hK_z_comp hxBar
  choose rg hrg hrg_sub Mg hMg_nn hMg_bd using hg_bds
  let rg_min : ℝ := if h : Nonempty J then Finset.univ.inf' Finset.univ_nonempty rg else rf
  have hrg_pos : 0 < rg_min := by
    dsimp [rg_min]; split_ifs with h
    · exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hrg j
    · exact hrf_pos
  let Mg_max : ℝ := if h : Nonempty J then Finset.univ.sup' Finset.univ_nonempty Mg else 0
  have hMg_nn_max : 0 ≤ Mg_max := by
    dsimp [Mg_max]; split_ifs with h
    · obtain ⟨j₀⟩ := h
      exact (hMg_nn j₀).trans (Finset.le_sup' Mg (Finset.mem_univ j₀))
    · exact le_rfl
  let ρ_min : ℝ := F.inf' hF_ne fun z ↦ if hz : z ∈ P.minimizerSet xBar then ρ z hz else 1
  have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff hF_ne).2 fun z hz ↦ by
    rw [dite_eq_left (hF_sub z hz)]; exact hρ z (hF_sub z hz)
  let c_min : ℝ := F.inf' hF_ne fun z ↦ if hz : z ∈ P.minimizerSet xBar then c z hz else 1
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff hF_ne).2 fun z hz ↦ by
    rw [dite_eq_left (hF_sub z hz)]; exact hc z (hF_sub z hz)
  let ξ_max : ℝ := F.sup' hF_ne fun z ↦ if hz : z ∈ P.minimizerSet xBar then ‖ξ z hz‖ else 0
  have hξ_max_nn : 0 ≤ ξ_max := by
    obtain ⟨z₀, hz₀⟩ := hF_ne
    have h0 : 0 ≤ (if hz : z₀ ∈ P.minimizerSet xBar then ‖ξ z₀ hz‖ else 0) := by
      split_ifs <;> positivity
    exact h0.trans
      (Finset.le_sup' (fun z ↦ if hz : z ∈ P.minimizerSet xBar then ‖ξ z hz‖ else 0) hz₀)
  let δ_step : ℝ := (c_min * ρ_min) / (2 * (Mg_max + 1) * (ξ_max + 1))
  have hδ_step_pos : 0 < δ_step := by positivity
  let δ : ℝ := min (min δ₁ (min rf rg_min)) (min (ε₀ / 2) (min ρ_min δ_step))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_ε₀ : δ < ε₀ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  let K_real : ℝ := Mf * ((Mg_max / c_min) * ξ_max + 1)
  have hK_nn : 0 ≤ K_real := by positivity
  let K : ℝ≥0 := ⟨K_real, hK_nn⟩
  refine ⟨δ, ⟨hδ_pos, hδ_lt_ε₀⟩, K, fun x hx ↦ ?_, ?_⟩
  · have hx1 := hδ₁_prop x (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
    exact ⟨hx1.1, hx1.2.1⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have hlip_one : ∀ y₁ ∈ Metric.ball xBar δ, ∀ y₂ ∈ Metric.ball xBar δ,
        P.optValue y₂ - P.optValue y₁ ≤ K_real * ‖y₂ - y₁‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hy₁_prop := hδ₁_prop y₁
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy₁)
      obtain ⟨z₁, hz₁_min⟩ := hy₁_prop.2.1
      have hz₁_U : z₁ ∈ U := hy₁_prop.2.2 hz₁_min
      obtain ⟨u, hu_F, hu_ball⟩ := mem_iUnion₂.1 hz₁_U
      have hu_min : u ∈ P.minimizerSet xBar := hF_sub u hu_F
      rw [dite_eq_left hu_min] at hu_ball
      let t : ℝ := (Mg_max / c u hu_min) * ‖y₂ - y₁‖
      have ht_nn : 0 ≤ t := by have := hc u hu_min; positivity
      let z_tilde : Z := z₁ + t • ξ u hu_min
      have hdist_y : ‖y₂ - y₁‖ < 2 * δ := by
        calc ‖y₂ - y₁‖ = dist y₂ y₁ := (dist_eq_norm _ _).symm
          _ ≤ dist y₂ xBar + dist xBar y₁ := dist_triangle y₂ xBar y₁
          _ < δ + δ :=
            add_lt_add (Metric.mem_ball.1 hy₂) (Metric.mem_ball_comm.1 (Metric.mem_ball.1 hy₁))
          _ = 2 * δ := by ring
      have hc_le : c_min ≤ c u hu_min :=
        (Finset.inf'_le _ hu_F).trans_eq (dite_eq_left hu_min)
      have hρ_le : ρ_min ≤ ρ u hu_min :=
        (Finset.inf'_le _ hu_F).trans_eq (dite_eq_left hu_min)
      have hξ_le : ‖ξ u hu_min‖ ≤ ξ_max :=
        (Finset.le_sup' (fun z ↦ if hz : z ∈ P.minimizerSet xBar then ‖ξ z hz‖ else 0)
          hu_F).trans_eq' (dite_eq_left hu_min)
      have ht_norm : t * ‖ξ u hu_min‖ < ρ u hu_min := by
        have hstep_le : δ ≤ δ_step :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hc_pos : 0 < c u hu_min := hc u hu_min
        have h1 : t * ‖ξ u hu_min‖ ≤ ((Mg_max + 1) / c_min) * ‖y₂ - y₁‖ * (ξ_max + 1) := by
          calc t * ‖ξ u hu_min‖ = (Mg_max / c u hu_min) * ‖y₂ - y₁‖ * ‖ξ u hu_min‖ := rfl
            _ ≤ ((Mg_max + 1) / c_min) * ‖y₂ - y₁‖ * (ξ_max + 1) := by gcongr <;> linarith
        have h2 : ((Mg_max + 1) / c_min) * ‖y₂ - y₁‖ * (ξ_max + 1) <
            ((Mg_max + 1) / c_min) * (2 * δ) * (ξ_max + 1) := by
          have hpos_l : 0 < (Mg_max + 1) / c_min := by positivity
          have hpos_r : 0 < ξ_max + 1 := by positivity
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdist_y hpos_l) hpos_r
        have h3 : ((Mg_max + 1) / c_min) * (2 * δ) * (ξ_max + 1) ≤ ρ_min := by
          calc ((Mg_max + 1) / c_min) * (2 * δ) * (ξ_max + 1)
              ≤ ((Mg_max + 1) / c_min) * (2 * δ_step) * (ξ_max + 1) := by gcongr
            _ = ρ_min := by dsimp [δ_step]; field_simp [hc_min_pos.ne']
        exact ((h1.trans_lt h2).trans_le h3).trans_le hρ_le
      have hseg_ball :
          ∀ s ∈ Icc (0 : ℝ) t, z₁ + s • ξ u hu_min ∈ Metric.ball u (2 * ρ u hu_min) := by
        intro s hs
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z₁ + s • ξ u hu_min - u‖ = ‖(z₁ - u) + s • ξ u hu_min‖ := by abel_nf
          _ ≤ ‖z₁ - u‖ + ‖s • ξ u hu_min‖ := norm_add_le _ _
          _ = dist z₁ u + s * ‖ξ u hu_min‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hs.1]
          _ < ρ u hu_min + t * ‖ξ u hu_min‖ :=
              add_lt_add_of_lt_of_le (Metric.mem_ball.1 hu_ball)
                (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _))
          _ < ρ u hu_min + ρ u hu_min := by linarith
          _ = 2 * ρ u hu_min := by ring
      have hz_tilde_ball : z_tilde ∈ Metric.ball u (2 * ρ u hu_min) := hseg_ball t ⟨ht_nn, le_rfl⟩
      have hz_tilde_K : z_tilde ∈ K_z := Or.inr <| mem_iUnion₂.2 ⟨u, hu_F, by
        rw [dite_eq_left hu_min]; exact Metric.ball_subset_closedBall hz_tilde_ball⟩
      have hy₁_ε₀ : y₁ ∈ Metric.ball xBar ε₀ :=
        Metric.ball_subset_ball (min_le_left ε₀ δ_sl)
          (hδ₁_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy₁))
      have hz₁_K : z₁ ∈ K_z := Or.inl (hsubC₀ y₁ hy₁_ε₀ hz₁_min.1)
      have hy₂_2ρ : y₂ ∈ Metric.ball xBar (2 * ρ u hu_min) :=
        Metric.ball_subset_ball (by
          have h1 : δ ≤ ρ_min :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          linarith) hy₂
      have hy₁_2ρ : y₁ ∈ Metric.ball xBar (2 * ρ u hu_min) :=
        Metric.ball_subset_ball (by
          have h1 : δ ≤ ρ_min :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          linarith) hy₁
      have hy₂_T : y₂ ∈ T := hρ_T u hu_min hy₂_2ρ
      have hy₁_rf : y₁ ∈ Metric.ball xBar rf := Metric.ball_subset_ball
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hy₁
      have hy₂_rf : y₂ ∈ Metric.ball xBar rf := Metric.ball_subset_ball
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hy₂
      have hz_tilde_feas : z_tilde ∈ P.feasibleSet y₂ := fun j ↦ by
        by_cases hj : j ∈ P.activeSet u xBar
        · have hy₁_rg : y₁ ∈ Metric.ball xBar (rg j) :=
            Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (by
                dsimp [rg_min]; rw [dite_eq_left ⟨j⟩]
                exact Finset.inf'_le rg (Finset.mem_univ j))))) hy₁
          have hy₂_rg : y₂ ∈ Metric.ball xBar (rg j) :=
            Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (by
                dsimp [rg_min]; rw [dite_eq_left ⟨j⟩]
                exact Finset.inf'_le rg (Finset.mem_univ j))))) hy₂
          have h_x : P.con j (z₁, y₂) - P.con j (z₁, y₁) ≤ Mg_max * ‖y₂ - y₁‖ := by
            have hbd := abs_sub_x_le_of_fderiv_bound hT (hCon j) (hrg_sub j)
              (fun y hy ↦ hMg_bd j z₁ hz₁_K y hy) hy₁_rg hy₂_rg
            have hle_Mg : Mg j ≤ Mg_max := by
              dsimp [Mg_max]; rw [dite_eq_left ⟨j⟩]; exact Finset.le_sup' Mg (Finset.mem_univ j)
            exact ((le_abs_self _).trans hbd).trans
              (mul_le_mul_of_nonneg_right hle_Mg (norm_nonneg _))
          have h_z : P.con j (z_tilde, y₂) - P.con j (z₁, y₂) ≤ -(c u hu_min) * t :=
            sub_z_le_of_fderiv_le hT (hCon j) hy₂_T ht_nn
              (fun s hs ↦ hρ_act u hu_min j hj (z₁ + s • ξ u hu_min) (hseg_ball s hs) y₂ hy₂_2ρ)
          have hcancel : -(c u hu_min) * t + Mg_max * ‖y₂ - y₁‖ = 0 := by
            dsimp [t]; field_simp [(hc u hu_min).ne']; ring
          have hz₁_le : P.con j (z₁, y₁) ≤ 0 := hz₁_min.1 j
          linarith
        · exact hρ_inact u hu_min j hj z_tilde hz_tilde_ball y₂ hy₂_2ρ
      have hopt_le : P.optValue y₂ ≤ P.obj (z_tilde, y₂) := by
        have hy₂_e : y₂ ∈ Metric.ball xBar ε₀ :=
          Metric.ball_subset_ball (hδ_lt_ε₀.le) hy₂
        have hcomp_y₂ : IsCompact (P.feasibleSet y₂) :=
          hC₀.of_isClosed_subset (P.isClosed_feasibleSet (hCon_slice y₂ hy₂_T)) (hsubC₀ y₂ hy₂_e)
        exact csInf_le (hcomp_y₂.image (hObj_slice y₂ hy₂_T)).bddBelow ⟨z_tilde, hz_tilde_feas, rfl⟩
      have hobj_x : P.obj (z₁, y₂) - P.obj (z₁, y₁) ≤ Mf * ‖y₂ - y₁‖ :=
        (le_abs_self _).trans (abs_sub_x_le_of_fderiv_bound hT hObj hrf_sub
          (fun y hy ↦ hMf_bd z₁ hz₁_K y hy) hy₁_rf hy₂_rf)
      have hobj_z : P.obj (z_tilde, y₂) - P.obj (z₁, y₂) ≤ (Mf * ‖ξ u hu_min‖) * t := by
        refine (sub_z_le_of_fderiv_le (c := Mf * ‖ξ u hu_min‖) hT hObj hy₂_T ht_nn
          fun s hs ↦ ?_)
        have hzs_K : z₁ + s • ξ u hu_min ∈ K_z := Or.inr <| mem_iUnion₂.2 ⟨u, hu_F, by
          rw [dite_eq_left hu_min]; exact Metric.ball_subset_closedBall (hseg_ball s hs)⟩
        rw [fderiv_partial_z_eq hT hObj hy₂_T]
        change (fderiv ℝ P.obj (z₁ + s • ξ u hu_min, y₂)) (ξ u hu_min, 0) ≤ Mf * ‖ξ u hu_min‖
        calc (fderiv ℝ P.obj (z₁ + s • ξ u hu_min, y₂)) (ξ u hu_min, 0)
            ≤ ‖fderiv ℝ P.obj (z₁ + s • ξ u hu_min, y₂)‖ * ‖(ξ u hu_min, (0 : X))‖ :=
              (le_abs_self _).trans ((fderiv ℝ P.obj _).le_opNorm _)
          _ ≤ Mf * ‖ξ u hu_min‖ := by
              have hn : ‖(ξ u hu_min, (0 : X))‖ = ‖ξ u hu_min‖ := by
                simp [Prod.norm_def]
              rw [hn]
              exact mul_le_mul_of_nonneg_right (hMf_bd _ hzs_K _ hy₂_rf) (norm_nonneg _)
      have hK_step : (Mf * ‖ξ u hu_min‖) * t + Mf * ‖y₂ - y₁‖ ≤ K_real * ‖y₂ - y₁‖ := by
        have ht_le : t ≤ (Mg_max / c_min) * ‖y₂ - y₁‖ := by
          dsimp [t]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hMg_nn_max
            hc_min_pos hc_le) (norm_nonneg _)
        calc (Mf * ‖ξ u hu_min‖) * t + Mf * ‖y₂ - y₁‖
            ≤ (Mf * ξ_max) * ((Mg_max / c_min) * ‖y₂ - y₁‖) + Mf * ‖y₂ - y₁‖ := by
              gcongr
          _ = K_real * ‖y₂ - y₁‖ := by dsimp [K_real]; ring
      rw [← P.obj_eq_optValue_of_mem_minimizerSet hz₁_min]
      linarith
    change |P.optValue x₁ - P.optValue x₂| ≤ K_real * dist x₁ x₂
    rw [dist_eq_norm, abs_le]
    refine ⟨?_, hlip_one x₂ hx₂ x₁ hx₁⟩
    have := hlip_one x₁ hx₁ x₂ hx₂
    rw [norm_sub_rev] at this
    linarith

end LipschitzSensitivity

end ParametricIneqProgram

section Witness

/-- **Sharpness witness without MFCQ**: for `min { z | -x - z^3 ≤ 0, z - 1 ≤ 0, -z - 1 ≤ 0 }`
on `ℝ × ℝ`, `feasibleSet x` is nonempty and contained in `[-1, 1]` for all `x ∈ [-1, 1]`,
yet `HasPartialMFCQ` fails at `(0, 0)` and `optValue` is not locally Lipschitz at `0`. -/
theorem exists_not_lipschitzOnWith_optValue_without_hasPartialMFCQ :
    ∃ (P : ParametricIneqProgram ℝ ℝ (Fin 3)),
      (P.feasibleSet 0).Nonempty ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, (P.feasibleSet x).Nonempty ∧ P.feasibleSet x ⊆ Icc (-1) 1) ∧
      (∀ z ∈ P.minimizerSet 0, ¬ P.HasPartialMFCQ z 0) ∧
      ¬ ∃ δ > 0, ∃ K : ℝ≥0, LipschitzOnWith K P.optValue (Metric.ball 0 δ) := by
  let P : ParametricIneqProgram ℝ ℝ (Fin 3) :=
    { obj := fun p ↦ p.1
      con := fun j p ↦ match j with | 0 => -p.2 - p.1 ^ 3 | 1 => p.1 - 1 | 2 => -p.1 - 1 }
  have hfeas_box : ∀ x ∈ Icc (-1 : ℝ) 1,
      (P.feasibleSet x).Nonempty ∧ P.feasibleSet x ⊆ Icc (-1) 1 := by
    intro x hx
    refine ⟨⟨1, fun j ↦ ?_⟩, fun z hz ↦ ?_⟩
    · fin_cases j <;> simp [P]; linarith [hx.1, hx.2]
    · have h1 := hz 1; have h2 := hz 2
      simp only [P] at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hmin0 : ∀ z ∈ P.minimizerSet 0, z = 0 := fun z hz ↦ by
    have hz0 : -0 - z ^ 3 ≤ 0 := hz.1 0
    have h0_feas : (0 : ℝ) ∈ P.feasibleSet 0 := fun j ↦ by fin_cases j <;> simp [P]
    have hle : z ≤ 0 := hz.2.2 ⟨0, h0_feas, rfl⟩
    have hge : 0 ≤ z := by
      by_contra hlt
      push Not at hlt
      have hz2 : 0 < z ^ 2 := sq_pos_of_neg hlt
      have hz3 : z ^ 3 < 0 := by nlinarith
      linarith
    linarith
  have hno_mfcq : ∀ z ∈ P.minimizerSet 0, ¬ P.HasPartialMFCQ z 0 := by
    intro z hz hmfcq
    rcases hmin0 z hz with rfl
    obtain ⟨ξ, hξ⟩ := hmfcq
    have h0_act : (0 : Fin 3) ∈ P.activeSet 0 0 := by
      simp [ParametricIneqProgram.mem_activeSet_iff, P]
    have hderiv0 : fderiv ℝ (fun w : ℝ ↦ P.con 0 (w, 0)) 0 =
        ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) := by
      have hcube : HasDerivAt (fun w : ℝ ↦ w * (w * w)) 0 0 := by
        have h1 :=
          (hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ)))
        simp only [Pi.mul_apply, mul_zero, zero_mul, add_zero] at h1
        exact h1
      have hd : HasDerivAt (fun w : ℝ ↦ -0 - w ^ 3) 0 0 := by
        simpa [pow_three] using hcube.neg.const_add (-0 : ℝ)
      exact hd.hasFDerivAt.fderiv
    have hlt := hξ 0 h0_act
    rw [hderiv0, ContinuousLinearMap.toSpanSingleton_apply, smul_zero] at hlt
    exact lt_irrefl 0 hlt
  have hnot_lip : ¬ ∃ δ > 0, ∃ K : ℝ≥0, LipschitzOnWith K P.optValue (Metric.ball 0 δ) := by
    rintro ⟨δ, hδ, K, hLip⟩
    let t : ℝ := min (1 / 2) (min (δ / 2) (1 / ((K : ℝ) + 2)))
    have ht_pos : 0 < t := by positivity
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_δ : t ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_le_K : t ≤ 1 / ((K : ℝ) + 2) := (min_le_right _ _).trans (min_le_right _ _)
    let x : ℝ := t ^ 3
    have hx_pos : 0 < x := by positivity
    have hx_lt_t : x < t := by
      dsimp [x]
      have : t ^ 2 < 1 := by nlinarith
      nlinarith
    have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
      linarith
    have h_neg_t_feas : -t ∈ P.feasibleSet x := fun j ↦ by
      fin_cases j
      · change -x - (-t) ^ 3 ≤ 0
        have : (-t) ^ 3 = -(t ^ 3) := by ring
        rw [this]; dsimp [x]; linarith
      · change -t - 1 ≤ 0; linarith
      · change -(-t) - 1 ≤ 0; linarith
    have hbdd : BddBelow ((fun z ↦ P.obj (z, x)) '' P.feasibleSet x) :=
      ⟨-1, by rintro _ ⟨z, hz, rfl⟩; exact (hfeas_box x ⟨by linarith, by linarith⟩).2 hz |>.1⟩
    have hopt_le : P.optValue x ≤ -t := csInf_le hbdd ⟨-t, h_neg_t_feas, rfl⟩
    have hopt0 : P.optValue 0 = 0 := by
      have h0_feas : (0 : ℝ) ∈ P.feasibleSet 0 := fun j ↦ by fin_cases j <;> simp [P]
      have hleast : IsLeast ((fun z ↦ P.obj (z, 0)) '' P.feasibleSet 0) 0 :=
        ⟨⟨0, h0_feas, rfl⟩, by
          rintro _ ⟨z, hz, rfl⟩
          have hz0 : -0 - z ^ 3 ≤ 0 := hz 0
          by_contra hlt; push Not at hlt
          have hz2 : 0 < z ^ 2 := sq_pos_of_neg hlt
          have hz3 : z ^ 3 < 0 := by nlinarith
          linarith⟩
      exact hleast.csInf_eq
    have hdist := hLip.dist_le_mul (x := x) (y := (0 : ℝ)) hx_ball (Metric.mem_ball_self hδ)
    rw [Real.dist_eq, Real.dist_eq, hopt0, sub_zero, sub_zero, abs_of_pos hx_pos] at hdist
    have habs_ge : t ≤ |P.optValue x| := by
      rw [le_abs]; right; linarith
    have hKt : (K : ℝ) * x < t := by
      have h1 : (K : ℝ) * t ≤ (K : ℝ) * (1 / ((K : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left ht_le_K K.coe_nonneg
      have h2 : (K : ℝ) * (1 / ((K : ℝ) + 2)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      have h3 : (K : ℝ) * x ≤ (K : ℝ) * t := mul_le_mul_of_nonneg_left hx_lt_t.le K.coe_nonneg
      have h4 : (K : ℝ) * x = ((K : ℝ) * t) * t ^ 2 := by dsimp [x]; ring
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    linarith
  exact ⟨P, (hfeas_box 0 (by norm_num)).1, hfeas_box, hno_mfcq, hnot_lip⟩

end Witness

end PaperLib.Optimization
