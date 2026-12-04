/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.Monodromy
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm

@[expose] public section

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric Real Set Topology
open scoped Manifold

/-- Every bounded globally subharmonic function on `S` is constant. -/
def ParabolicLiouville (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] : Prop :=
  ∀ u : S → ℝ, SurfaceSubharmonicOn u univ → (∃ B : ℝ, ∀ x : S, u x ≤ B) →
    ∀ x y : S, u x = u y

@[simp]
lemma parabolicLiouville_iff (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] :
    ParabolicLiouville S ↔
      ∀ u : S → ℝ, SurfaceSubharmonicOn u univ → (∃ B : ℝ, ∀ x : S, u x ≤ B) →
        ∀ x y : S, u x = u y :=
  Iff.rfl

/-- Exterior maximum principle for bounded subharmonic functions outside any coordinate disc. -/
def ParabolicMaxPrinciple (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] : Prop :=
  ∀ (q : S) (d : CoordDisc S q) (r : ℝ), 0 < r → r < 2 →
    ∀ (u : S → ℝ), SurfaceSubharmonicOn u (d.closedDisc r)ᶜ →
      ContinuousOn u (d.disc r)ᶜ →
      (∃ B : ℝ, ∀ x ∈ (d.disc r)ᶜ, u x ≤ B) →
      ∀ M : ℝ, (∀ x ∈ d.circle r, u x ≤ M) →
      ∀ x ∈ (d.disc r)ᶜ, u x ≤ M

section GreenFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

/-- Perron family for the Green's function with pole at `p` in coordinate disc `d`. -/
def greenFamily {p : S} (d : CoordDisc S p) : Set (S → ℝ) :=
  {v : S → ℝ | SurfaceSubharmonicOn v ({p}ᶜ : Set S) ∧
    (∃ K : Set S, IsCompact K ∧ ∀ x ∉ K, v x ≤ 0) ∧
    (∃ C : ℝ, ∀ x ∈ d.disc 1 \ {p}, v x + Real.log ‖d.chart x‖ ≤ C)}

@[simp]
lemma mem_greenFamily {p : S} (d : CoordDisc S p) {v : S → ℝ} :
    v ∈ greenFamily d ↔ SurfaceSubharmonicOn v ({p}ᶜ : Set S) ∧
      (∃ K : Set S, IsCompact K ∧ ∀ x ∉ K, v x ≤ 0) ∧
      (∃ C : ℝ, ∀ x ∈ d.disc 1 \ {p}, v x + Real.log ‖d.chart x‖ ≤ C) :=
  Iff.rfl

@[simp]
lemma parabolicMaxPrinciple_iff :
    ParabolicMaxPrinciple S ↔
      ∀ (q : S) (d : CoordDisc S q) (r : ℝ), 0 < r → r < 2 →
        ∀ (u : S → ℝ), SurfaceSubharmonicOn u (d.closedDisc r)ᶜ →
          ContinuousOn u (d.disc r)ᶜ →
          (∃ B : ℝ, ∀ x ∈ (d.disc r)ᶜ, u x ≤ B) →
          ∀ M : ℝ, (∀ x ∈ d.circle r, u x ≤ M) →
          ∀ x ∈ (d.disc r)ᶜ, u x ≤ M :=
  Iff.rfl

private lemma symm_ne_center {p : S} (d : CoordDisc S p) {z : ℂ} (hz2 : ‖z‖ ≤ 2) (hz0 : z ≠ 0) :
    d.chart.symm z ≠ p := fun h ↦
  hz0 (by
    simpa [d.chart.right_inv (d.closedBall_subset_target le_rfl (mem_closedBall_zero_iff.mpr hz2)),
      d.map_center] using congrArg d.chart h)

private lemma closedDisc_sdiff_disc [T2Space S] {p : S} (d : CoordDisc S p) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 2) {x : S} (hcl : x ∈ d.closedDisc r) (hnd : x ∉ d.disc r) :
    x ∈ d.circle r := by
  rw [← d.frontier_disc hr0 hr, (d.isOpen_disc hr).frontier_eq, d.closure_disc hr0 hr]
  exact ⟨hcl, hnd⟩

private lemma circle_nonempty {p : S} (d : CoordDisc S p) {r : ℝ} (hr : 0 ≤ r) :
    (d.circle r).Nonempty :=
  ⟨d.chart.symm (r : ℂ), (r : ℂ), by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr], rfl⟩

private lemma isOpen_compl_closedDisc [T2Space S] {p : S} (d : CoordDisc S p) {r : ℝ}
    (hr : r ≤ 2) : IsOpen (d.closedDisc r)ᶜ :=
  (d.isCompact_closedDisc hr).isClosed.isOpen_compl

private lemma pos_of_harmonic_nonneg {U : Set S} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {u : S → ℝ} (hu : SurfaceHarmonicOn u U) (h0 : ∀ x ∈ U, 0 ≤ u x)
    {y₀ : S} (hy₀ : y₀ ∈ U) (hne : u y₀ ≠ 0) : ∀ x ∈ U, 0 < u x := fun x hx ↦
  (h0 x hx).lt_or_eq.resolve_right fun hzero ↦ hne
    ((hu.eqOn_const_of_isMinOn hUo hUc hx (fun y hy ↦ by rw [← hzero]; exact h0 y hy)
      y₀ hy₀).trans hzero.symm)

omit [IsManifold 𝓘(ℂ) 1 S] in
private lemma surfaceSubharmonicOn_add {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (hv : SurfaceSubharmonicOn v U) :
    SurfaceSubharmonicOn (u + v) U :=
  ⟨hu.1.add hv.1, fun e he ↦
    subharmonicOn_of_forall_le_harmonic_ball ((hu.2 e he).continuousOn.add (hv.2 e he).continuousOn)
      fun x hx ↦ by
        obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp
          ((inter_comm _ _ ▸ e.continuousOn_symm.isOpen_inter_preimage e.open_target hU).mem_nhds
            hx)
        refine ⟨R, hR, hRU, fun s hs H hH hHc hHeq ↦ ?_⟩
        have hsU := (closedBall_subset_closedBall hs.2.le).trans hRU
        have huc := (hu.2 e he).continuousOn.mono hsU
        have hvc := (hv.2 e he).continuousOn.mono hsU
        obtain ⟨H₁, hH₁, hH₁c, hH₁e⟩ :=
          TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
            (huc.mono sphere_subset_closedBall)
        obtain ⟨H₂, hH₂, hH₂c, hH₂e⟩ :=
          TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
            (hvc.mono sphere_subset_closedBall)
        have hxs : x ∈ closedBall x s := mem_closedBall_self hs.1.le
        have h1 := ((hu.2 e he).mono (ball_subset_closedBall.trans hsU)).le_of_le_sphere
          huc hH₁ hH₁c (fun _ hw ↦ (hH₁e hw).ge) x hxs
        have h2 := ((hv.2 e he).mono (ball_subset_closedBall.trans hsU)).le_of_le_sphere
          hvc hH₂ hH₂c (fun _ hw ↦ (hH₂e hw).ge) x hxs
        have h3 := (hH₁.add hH₂).subharmonicOn.le_of_le_sphere (hH₁c.add hH₂c) hH hHc
          (fun w hw ↦ by rw [Pi.add_apply, hH₁e hw, hH₂e hw, hHeq hw]; rfl) x hxs
        simp only [Function.comp_apply, Pi.add_apply] at h1 h2 h3 ⊢; linarith⟩

private lemma exists_mem_inter_compl {z : S} {Z U : Set S}
    (hZ : ∃ W₀ ∈ 𝓝 z, W₀ ∩ Z = {z}) (hU : U ∈ 𝓝 z) : ∃ y ∈ U, y ∉ Z := by
  obtain ⟨W₀, hW₀, hW₀_eq⟩ := hZ
  obtain ⟨d, hd⟩ := exists_coordDisc z (Filter.inter_mem hW₀ hU)
  have hmem := hd ⟨(1 / 2 : ℂ), by norm_num [mem_closedBall_zero_iff], rfl⟩
  exact ⟨_, hmem.2, fun hyZ ↦ symm_ne_center d (z := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
    (mem_singleton_iff.mp (hW₀_eq ▸ (⟨hmem.1, hyZ⟩ : _ ∈ W₀ ∩ Z)))⟩

private def greenBase {p : S} (d : CoordDisc S p) (x : S) : ℝ :=
  @ite _ (x ∈ d.disc 1 \ {p}) (Classical.propDecidable _) (-Real.log ‖d.chart x‖) 0

private lemma zero_mem_greenFamily {p : S} (d : CoordDisc S p) :
    (0 : S → ℝ) ∈ greenFamily d :=
  ⟨(surfaceHarmonicOn_const 0 _).subharmonicOn, ⟨∅, isCompact_empty, fun _ _ ↦ le_rfl⟩,
    ⟨0, fun x hx ↦ by
      simpa using Real.log_nonpos (norm_nonneg _)
        ((d.mem_disc_iff (by norm_num)).mp hx.1).2.le⟩⟩

private lemma greenBase_mem_greenFamily [T2Space S] {p : S} (d : CoordDisc S p) :
    greenBase d ∈ greenFamily d := by
  have hlog : SurfaceHarmonicOn (fun x ↦ -Real.log ‖d.chart x‖) (d.disc 2 \ {p}) :=
    surfaceHarmonicOn_of_locally fun x hx ↦ by
      have hs := d.disc_subset_source le_rfl hx.1
      refine ⟨d.chart, d.mem_atlas, hs, (harmonicAt_congr_nhds ?_).2
        (analyticAt_id.harmonicAt_log_norm fun h0 ↦ hx.2 ((d.chart_eq_zero_iff hs).mp h0)).neg⟩
      filter_upwards [d.chart.open_target.mem_nhds (d.chart.map_source hs)] with z hz
      simp [Function.comp_apply, d.chart.right_inv hz]
  refine ⟨surfaceSubharmonicOn_of_open_cover fun x hx ↦ ?_,
    ⟨d.closedDisc 1, d.isCompact_closedDisc (by norm_num), fun x hx ↦ by
      simp [greenBase, show x ∉ d.disc 1 \ {p} from fun h ↦ hx (d.disc_subset_closedDisc 1 h.1)]⟩,
    ⟨0, fun x hx ↦ by simp only [greenBase, ite_eq_left hx, neg_add_cancel, le_rfl]⟩⟩
  by_cases hx1 : x ∈ d.closedDisc 1
  · have hU : IsOpen (d.disc 2 \ {p}) := (d.isOpen_disc le_rfl).sdiff isClosed_singleton
    obtain ⟨z, hz, rfl⟩ := hx1
    refine ⟨d.disc 2 \ {p}, hU, ⟨⟨z, closedBall_subset_ball (by norm_num) hz, rfl⟩, hx⟩,
      fun _ hy ↦ hy.2, (hlog.subharmonicOn.sup hU
        (surfaceHarmonicOn_const 0 _).subharmonicOn).congr hU fun y hy ↦ ?_⟩
    by_cases hy1 : y ∈ d.disc 1
    · have hneg := Real.log_nonpos (norm_nonneg _) ((d.mem_disc_iff (by norm_num)).mp hy1).2.le
      simp only [greenBase, Pi.sup_apply, ite_eq_left (show y ∈ d.disc 1 \ {p} from ⟨hy1, hy.2⟩)]
      exact (max_eq_left (by linarith)).symm
    · have hpos := Real.log_nonneg (not_lt.mp fun h ↦
        hy1 ((d.mem_disc_iff (by norm_num)).mpr ⟨d.disc_subset_source le_rfl hy.1, h⟩))
      simp only [greenBase, Pi.sup_apply,
        ite_eq_right (show y ∉ d.disc 1 \ {p} from fun h ↦ hy1 h.1)]
      exact (max_eq_right (by linarith)).symm
  · have hU := isOpen_compl_closedDisc d (r := 1) (by norm_num)
    refine ⟨(d.closedDisc 1)ᶜ, hU, hx1, fun y hy hp ↦
      hy ((mem_singleton_iff.mp hp).symm ▸
        d.disc_subset_closedDisc 1 (d.center_mem_disc one_pos)),
      (surfaceHarmonicOn_const 0 _).subharmonicOn.congr hU fun y hy ↦ by
        simp [greenBase, show y ∉ d.disc 1 \ {p} from fun h ↦ hy (d.disc_subset_closedDisc 1 h.1)]⟩

private lemma greenFamily_sup [T2Space S] {p : S} (d : CoordDisc S p) {v w : S → ℝ}
    (hv : v ∈ greenFamily d) (hw : w ∈ greenFamily d) : v ⊔ w ∈ greenFamily d := by
  obtain ⟨hvs, ⟨Kv, hKv, hv0⟩, Cv, hvC⟩ := hv
  obtain ⟨hws, ⟨Kw, hKw, hw0⟩, Cw, hwC⟩ := hw
  refine ⟨hvs.sup isOpen_ne hws,
    ⟨Kv ∪ Kw, hKv.union hKw, fun x hx ↦ max_le (hv0 x (hx ∘ Or.inl)) (hw0 x (hx ∘ Or.inr))⟩,
    ⟨max Cv Cw, fun x hx ↦ ?_⟩⟩
  rcases max_choice (v x) (w x) with h | h <;> simp only [Pi.sup_apply, h]
  · exact (hvC x hx).trans (le_max_left _ _)
  · exact (hwC x hx).trans (le_max_right _ _)

private lemma greenFamily_discLift [T2Space S] {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : v ∈ greenFamily d) {q : S} (dq : CoordDisc S q)
    (hdq : dq.closedDisc 1 ⊆ ({p}ᶜ : Set S)) : discLift dq v ∈ greenFamily d := by
  obtain ⟨hvs, ⟨K, hK, hv0⟩, C, hvC⟩ := hv
  obtain ⟨M', hM'⟩ := (dq.isCompact_closedDisc (by norm_num)).exists_bound_of_continuousOn
    ((continuousOn_discLift dq hvs.1 hdq).mono hdq)
  refine ⟨surfaceSubharmonicOn_discLift dq isOpen_ne hvs hdq,
    ⟨K ∪ dq.closedDisc 1, hK.union (dq.isCompact_closedDisc (by norm_num)), fun x hx ↦ by
      rw [discLift_eq_of_notMem dq v fun h ↦ hx (Or.inr (dq.disc_subset_closedDisc 1 h))]
      exact hv0 x (hx ∘ Or.inl)⟩, ⟨max M' C, fun x hx ↦ ?_⟩⟩
  by_cases hxD : x ∈ dq.disc 1
  · have h1 := (le_abs_self _).trans (hM' x (dq.disc_subset_closedDisc 1 hxD))
    have hlog := Real.log_nonpos (norm_nonneg _) ((d.mem_disc_iff (by norm_num)).mp hx.1).2.le
    linarith [le_max_left M' C]
  · rw [discLift_eq_of_notMem dq v hxD]; exact (hvC x hx).trans (le_max_right M' C)

private lemma isPreconnected_compl_singleton [T2Space S] [ConnectedSpace S] (p : S) :
    IsPreconnected ({p}ᶜ : Set S) :=
  isPreconnected_compl_closedDiscrete isClosed_singleton fun z hz ↦
    ⟨univ, univ_mem, by simp [mem_singleton_iff.mp hz]⟩

private lemma greenFamily_dichotomy [T2Space S] [ConnectedSpace S] {p : S} (d : CoordDisc S p) :
    ((∀ x ∈ ({p}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily d)) ∧
      SurfaceHarmonicOn (perronSup (greenFamily d)) ({p}ᶜ : Set S)) ∨
    ∀ x ∈ ({p}ᶜ : Set S), ¬ BddAbove ((fun v ↦ v x) '' greenFamily d) :=
  perron_dichotomy isOpen_ne (isPreconnected_compl_singleton p) ⟨0, zero_mem_greenFamily d⟩
    (fun _ hv ↦ hv.1) (fun _ hv _ hw ↦ greenFamily_sup d hv hw)
    (fun _ hv _ dq hdq ↦ greenFamily_discLift d hv dq hdq)

private lemma green_add_log_le_on_unitBall {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : v ∈ greenFamily d) {M : ℝ} (hM : ∀ x ∈ d.circle 1, v x ≤ M) :
    ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, v (d.chart.symm z) + Real.log ‖z‖ ≤ M := by
  obtain ⟨hvs, -, C, hvC⟩ := hv
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1 \ {(0 : ℂ)}, d.chart.symm z ≠ p := fun z hz ↦
    symm_ne_center d ((mem_closedBall_zero_iff.mp hz.1).trans (by norm_num)) hz.2
  let f : ℂ → ℝ := fun z ↦ v (d.chart.symm z) + Real.log ‖z‖
  have hv1 : TauCeti.SubharmonicOn (v ∘ d.chart.symm) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    (hvs.2 d.chart d.mem_atlas).mono fun z hz ↦
      ⟨hne z ⟨ball_subset_closedBall hz.1, hz.2⟩, d.ball_subset_target (by norm_num) hz.1⟩
  have hsub : TauCeti.SubharmonicOn f (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    (hv1.sub_harmonicOnNhd (fun z hz ↦ (analyticAt_id.harmonicAt_log_norm hz.2).neg)
      (isOpen_ball.sdiff isClosed_singleton)).congr (isOpen_ball.sdiff isClosed_singleton)
      fun z _ ↦ by simp [f, sub_eq_add_neg]
  have hcont : ContinuousOn f (closedBall (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    (hvs.1.comp (d.chart.continuousOn_symm.mono
      (sdiff_subset.trans (d.closedBall_subset_target (by norm_num)))) fun z hz ↦ hne z hz).add
      (continuousOn_id.norm.log fun z hz ↦ norm_ne_zero_iff.mpr hz.2)
  have hbdd : ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, f z ≤ B := ⟨C, fun z ⟨hz1, hz0⟩ ↦ by
    simpa [f, d.chart.right_inv (d.ball_subset_target (by norm_num) hz1)] using
      hvC _ ⟨⟨z, hz1, rfl⟩, hne z ⟨ball_subset_closedBall hz1, hz0⟩⟩⟩
  exact subharmonicOn_le_of_le_sphere_punctured one_pos hsub hcont hbdd fun z hz ↦ by
    simpa [f, mem_sphere_zero_iff_norm.mp hz] using hM _ ⟨z, hz, rfl⟩

end GreenFamily

section Hyperbolic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]

private lemma green_pos_and_removable [ConnectedSpace S] {p : S} (d : CoordDisc S p)
    (hbdd : ∀ x ∈ ({p}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily d))
    (hg_harm : SurfaceHarmonicOn (perronSup (greenFamily d)) ({p}ᶜ : Set S)) :
    (∀ x : S, x ≠ p → 0 < perronSup (greenFamily d) x) ∧
    (∃ h : ℂ → ℝ, HarmonicOnNhd h (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0},
        h z = perronSup (greenFamily d) (d.chart.symm z) + Real.log ‖z‖) := by
  let g := perronSup (greenFamily d)
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1 \ {(0 : ℂ)}, d.chart.symm z ≠ p := fun z hz ↦
    symm_ne_center d ((mem_closedBall_zero_iff.mp hz.1).trans (by norm_num)) hz.2
  have hge_log : ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, -Real.log ‖z‖ ≤ g (d.chart.symm z) :=
    fun z ⟨hz1, hz0⟩ ↦ by
      have hpt := hne z ⟨ball_subset_closedBall hz1, hz0⟩
      have h : greenBase d (d.chart.symm z) ≤ g (d.chart.symm z) :=
        le_csSup (hbdd _ hpt) ⟨greenBase d, greenBase_mem_greenFamily d, rfl⟩
      simpa only [greenBase, ite_eq_left (show d.chart.symm z ∈ d.disc 1 \ {p} from
        ⟨⟨z, hz1, rfl⟩, hpt⟩), d.chart.right_inv (d.ball_subset_target (by norm_num) hz1)] using h
  have h12_pos : 0 < g (d.chart.symm (1 / 2 : ℂ)) := by
    have h := hge_log (1 / 2 : ℂ) ⟨by norm_num [mem_ball_zero_iff], by norm_num⟩
    have hlt : Real.log ‖(1 / 2 : ℂ)‖ < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  refine ⟨pos_of_harmonic_nonneg isOpen_ne (isPreconnected_compl_singleton p) hg_harm
    (fun x hx ↦ le_csSup (hbdd x hx) ⟨0, zero_mem_greenFamily d, rfl⟩)
    (symm_ne_center d (by norm_num) (by norm_num)) h12_pos.ne', ?_⟩
  let u₀ : ℂ → ℝ := fun z ↦ g (d.chart.symm z) + Real.log ‖z‖
  have hu₀_harm : HarmonicOnNhd u₀ (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := fun z ⟨hz1, hz0⟩ ↦
    (hg_harm d.chart d.mem_atlas z ⟨hne z ⟨ball_subset_closedBall hz1, hz0⟩,
      d.ball_subset_target (by norm_num) hz1⟩).add (analyticAt_id.harmonicAt_log_norm hz0)
  have hcirc_sub : d.circle 1 ⊆ ({p}ᶜ : Set S) := fun _ ⟨z, hz, h⟩ ↦
    h ▸ symm_ne_center d (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)
      (by rintro rfl; simp at hz)
  obtain ⟨M, hM⟩ := (d.isCompact_circle (by norm_num : (1 : ℝ) ≤ 2)).exists_bound_of_continuousOn
    (hg_harm.continuousOn.mono hcirc_sub)
  obtain ⟨h, hh_harm, hh_eq⟩ := harmonicOnNhd_removable_singularity one_pos hu₀_harm
    ⟨|M|, fun z hz ↦ by
      have hle : g (d.chart.symm z) ≤ M - Real.log ‖z‖ :=
        csSup_le ⟨0, 0, zero_mem_greenFamily d, rfl⟩ <| by
          rintro _ ⟨v, hv, rfl⟩
          linarith [green_add_log_le_on_unitBall d hv (fun x hx ↦
            (le_csSup (hbdd x (hcirc_sub hx)) ⟨v, hv, rfl⟩).trans
              ((le_abs_self _).trans (hM x hx))) z hz]
      rw [abs_of_nonneg (by dsimp only [u₀]; linarith [hge_log z hz])]
      exact (by dsimp only [u₀]; linarith : u₀ z ≤ M).trans (le_abs_self _)⟩
  exact ⟨h, hh_harm, fun z hz ↦ hh_eq hz⟩

private def mobius (a : ℂ) (f : S → ℂ) (x : S) : ℂ :=
  (f x - a) / (1 - starRingEnd ℂ a * f x)

omit [IsManifold 𝓘(ℂ) 1 S] [T2Space S] in
private lemma mobius_props {f : S → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hlt : ∀ x, ‖f x‖ < 1) {a : ℂ} (ha : ‖a‖ < 1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (mobius a f) ∧ ∀ x, ‖mobius a f x‖ < 1 := by
  have hden : ∀ x, 0 < ‖1 - starRingEnd ℂ a * f x‖ := fun x ↦ by
    have : ‖starRingEnd ℂ a * f x‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg (f x), hlt x]
    have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * f x)
    rw [norm_one] at h1; linarith
  refine ⟨fun x ↦ (mdifferentiableAt_iff_differentiableAt.mpr
      ((differentiableAt_id.sub (differentiableAt_const a)).div
        ((differentiableAt_const (1 : ℂ)).sub
          ((differentiableAt_const (starRingEnd ℂ a)).mul differentiableAt_id))
        (norm_pos_iff.mp (hden x)))).comp x (hf x), fun x ↦ ?_⟩
  rw [mobius, norm_div, div_lt_one (hden x), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have ha2 : Complex.normSq a < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hw2 : Complex.normSq (f x) < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (f x), hlt x]
  have : Complex.normSq (1 - starRingEnd ℂ a * f x) - Complex.normSq (f x - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq (f x)) := by
    simp [Complex.normSq_apply]; ring
  nlinarith

private lemma exists_green_map [SimplyConnectedSpace S] {p : S} (d : CoordDisc S p)
    (hbdd : ∀ x ∈ ({p}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily d))
    (hg_harm : SurfaceHarmonicOn (perronSup (greenFamily d)) ({p}ᶜ : Set S)) :
    ∃ f : S → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ f p = 0 ∧
      (∀ x ≠ p, ‖f x‖ = Real.exp (-perronSup (greenFamily d) x)) ∧ ∀ x, ‖f x‖ < 1 := by
  have ⟨hg_pos, hg_rem⟩ := green_pos_and_removable d hbdd hg_harm
  obtain ⟨f, hf_md, hfp, hf_norm⟩ := exists_mdifferentiable_norm_eq_exp_neg d hg_harm hg_rem
  refine ⟨f, hf_md, hfp, hf_norm, fun x ↦ ?_⟩
  by_cases hxp : x = p
  · simp [hxp, hfp]
  · rw [hf_norm x hxp, Real.exp_lt_one_iff]; linarith [hg_pos x hxp]

private lemma greenFamily_le_neg_log_norm [ConnectedSpace S]
    {q : S} (dq : CoordDisc S q) {ψ : S → ℂ} (hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ)
    (hψ_lt : ∀ x : S, ‖ψ x‖ < 1) (hψq : ψ q = 0) (hψ_ne : ∃ p₀ : S, ψ p₀ ≠ 0) :
    let Z : Set S := {x : S | ψ x = 0}
    IsClosed Z ∧ IsPreconnected (Zᶜ : Set S) ∧
    (∀ z ∈ Z, ∃ V ∈ 𝓝 z, V ∩ Z = {z}) ∧
    SurfaceHarmonicOn (fun x ↦ -Real.log ‖ψ x‖) (Zᶜ : Set S) ∧
    ∀ v ∈ greenFamily dq, ∀ x ∈ (Zᶜ : Set S), v x ≤ -Real.log ‖ψ x‖ := by
  intro Z
  have hZc : IsClosed Z := isClosed_singleton.preimage hψ.continuous
  obtain ⟨p₀, hp₀⟩ := hψ_ne
  have hZd : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, V ∩ Z = {z} := fun z hz ↦
    ⟨_, eventually_nhdsWithin_iff.mp
      (TauCeti.RiemannSurface.eventually_apply_ne_of_ne_const hψ (fun h ↦ hp₀ (congrFun h p₀)) z),
      subset_antisymm (fun _ ⟨hyV, hyZ⟩ ↦ by_contra fun hyz ↦ hyV hyz hyZ)
        (singleton_subset_iff.mpr ⟨fun h _ ↦ (h rfl).elim, hz⟩)⟩
  have hZc_conn : IsPreconnected (Zᶜ : Set S) := isPreconnected_compl_closedDiscrete hZc hZd
  let w : S → ℝ := fun x ↦ -Real.log ‖ψ x‖
  have hw_pos : ∀ x ∈ (Zᶜ : Set S), 0 < w x := fun x hx ↦
    neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx) (hψ_lt x))
  have hw_harm : SurfaceHarmonicOn w (Zᶜ : Set S) := surfaceHarmonicOn_of_locally fun x hx ↦
    ⟨chartAt ℂ x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source ℂ x,
      ((TauCeti.analyticAt_comp_chartAt_symm (.of_forall hψ)).harmonicAt_log_norm
        (by simpa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using show ψ x ≠ 0 from hx)).neg⟩
  refine ⟨hZc, hZc_conn, hZd, hw_harm, fun v hv x hx ↦ ?_⟩
  obtain ⟨hvs, ⟨K, hK, hv0⟩, C, hvC⟩ := hv
  have hZc_sub : (Zᶜ : Set S) ⊆ ({q}ᶜ : Set S) := fun y hy hq ↦ hy (hq ▸ hψq)
  have hstep : ∀ ε : ℝ, 0 < ε → v x - (1 + ε) * w x ≤ 0 := fun ε hε ↦ by
    let φ : S → ℝ := fun y ↦ v y - (1 + ε) * w y
    have hφ_sub : SurfaceSubharmonicOn φ (Zᶜ : Set S) :=
      ((hvs.mono hZc_sub).sub_harmonicOn hZc.isOpen_compl (hw_harm.const_smul (1 + ε))).congr
        hZc.isOpen_compl fun _ _ ↦ rfl
    let U : Set S := interior {y : S | y ∈ (Zᶜ : Set S) → φ y < 0}
    have hZU : Z ⊆ U := fun z hz ↦ mem_interior_iff_mem_nhds.mpr <| by
      by_cases hzq : z = q
      · subst z
        have han := TauCeti.analyticAt_chart_comp_comp_symm dq.mem_atlas
          (IsManifold.chart_mem_maximalAtlas (ψ q)) dq.mem_source (mem_chart_source ℂ (ψ q))
          (.of_forall hψ)
        rw [dq.map_center] at han
        obtain ⟨L₀, hL₀⟩ := Asymptotics.isBigO_iff.mp han.differentiableAt.hasDerivAt.isBigO_sub
        let L : ℝ := max L₀ 1
        have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hL₀
        let B₁ : ℝ := C + (1 + ε) * Real.log L
        let δ : ℝ := min (min δ₁ 1) (Real.exp (-B₁ / ε))
        have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
        filter_upwards [(dq.isOpen_disc (hδ1.trans (by norm_num))).mem_nhds
          (dq.center_mem_disc (lt_min (lt_min hδ₁_pos one_pos) (Real.exp_pos _)))] with y hyD hyZc
        obtain ⟨hys, hynorm⟩ := (dq.mem_disc_iff (hδ1.trans (by norm_num))).mp hyD
        have hyq : y ≠ q := hZc_sub hyZc
        have hzy_pos : 0 < ‖dq.chart y‖ :=
          norm_pos_iff.mpr fun h0 ↦ hyq ((dq.chart_eq_zero_iff hys).mp h0)
        have hψ_le : ‖ψ y‖ ≤ L * ‖dq.chart y‖ := by
          have h1 := hδ₁ (y := dq.chart y) (by
            rw [dist_zero_right]
            exact hynorm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
          simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, dq.symm_zero, hψq, sub_zero,
            dq.chart.left_inv hys, id_eq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        have hlog_le := Real.log_le_log (norm_pos_iff.mpr hyZc) hψ_le
        rw [Real.log_mul hL_pos.ne' hzy_pos.ne'] at hlog_le
        have hv_le := hvC y ⟨(dq.mem_disc_iff (by norm_num)).mpr ⟨hys, hynorm.trans_le hδ1⟩, hyq⟩
        have hlog := Real.log_lt_log hzy_pos (hynorm.trans_le (min_le_right _ _))
        rw [Real.log_exp, lt_div_iff₀ hε] at hlog
        dsimp only [φ, w, B₁] at hlog ⊢; nlinarith
      · filter_upwards
          [(hvs.1.continuousAt (isOpen_ne.mem_nhds hzq)).eventually (Iio_mem_nhds (lt_add_one _)),
           hψ.continuous.norm.continuousAt.eventually
             (Iio_mem_nhds (show ‖ψ z‖ < Real.exp (-(v z + 1) / (1 + ε)) by
               rw [show ψ z = 0 from hz, norm_zero]; exact Real.exp_pos _))]
          with y hvy hψy hyZc
        have hlog := Real.log_lt_log (norm_pos_iff.mpr hyZc) hψy
        rw [Real.log_exp, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)] at hlog
        dsimp only [φ, w]; linarith
    classical
    have hout : ∀ y ∈ (Zᶜ : Set S), y ∉ K \ U → φ y ≤ 0 := fun y hyZc hyK' ↦
      if hyK : y ∈ K then (interior_subset (by_contra fun h ↦ hyK' ⟨hyK, h⟩) hyZc).le
      else by dsimp only [φ]; nlinarith [hv0 y hyK, hw_pos y hyZc]
    have hK'Z : K \ U ⊆ (Zᶜ : Set S) := fun y hy hyZ ↦ hy.2 (hZU hyZ)
    by_contra! hpos
    have hxK' : x ∈ K \ U := by_contra fun h ↦ by linarith [hout x hx h]
    obtain ⟨x₀, hx₀, hmax⟩ :=
      (hK.diff isOpen_interior).exists_isMaxOn ⟨x, hxK'⟩ (hφ_sub.1.mono hK'Z)
    have hgt0 : 0 < φ x₀ := hpos.trans_le (hmax hxK')
    obtain ⟨y₁, hy₁U, hy₁Zc⟩ :=
      exists_mem_inter_compl (hZd q hψq) (isOpen_interior.mem_nhds (hZU hψq))
    have hglob : ∀ y ∈ (Zᶜ : Set S), φ y ≤ φ x₀ := fun y hy ↦
      if hyK' : y ∈ K \ U then hmax hyK' else (hout y hy hyK').trans hgt0.le
    linarith [hφ_sub.eqOn_const_of_isMaxOn hZc.isOpen_compl hZc_conn (hK'Z hx₀) hglob y₁ hy₁Zc,
      interior_subset hy₁U hy₁Zc]
  by_contra! hgt
  let ε₀ : ℝ := (v x - w x) / (2 * w x)
  have h1 := hstep ε₀ (div_pos (sub_pos.mpr hgt) (mul_pos two_pos (hw_pos x hx)))
  have h2 : ε₀ * w x = (v x - w x) / 2 := by dsimp only [ε₀]; field_simp [(hw_pos x hx).ne']
  linarith

private lemma green_mobius_data [ConnectedSpace S] {p q : S} (d : CoordDisc S p)
    (dq : CoordDisc S q) (hqp : q ≠ p) {f : S → ℂ} (hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hfp : f p = 0) (hf_norm : ∀ x ≠ p, ‖f x‖ = Real.exp (-perronSup (greenFamily d) x))
    (hf_lt : ∀ x, ‖f x‖ < 1) :
    let ψ := mobius (f q) f
    let Z : Set S := {x | ψ x = 0}
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ ∧ IsClosed Z ∧ IsPreconnected (Zᶜ : Set S) ∧
    (∀ z ∈ Z, ∃ V ∈ 𝓝 z, V ∩ Z = {z}) ∧
    SurfaceHarmonicOn (fun x ↦ -Real.log ‖ψ x‖) (Zᶜ : Set S) ∧
    (∀ x ∈ ({q}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily dq)) ∧
    SurfaceHarmonicOn (perronSup (greenFamily dq)) ({q}ᶜ : Set S) ∧
    (∀ x ∈ (Zᶜ : Set S), perronSup (greenFamily dq) x ≤ -Real.log ‖ψ x‖) ∧
    ψ p ≠ 0 ∧ -Real.log ‖ψ p‖ = perronSup (greenFamily d) q := by
  have ⟨hψ_md, hψ_lt⟩ := mobius_props hf_md hf_lt (hf_lt q)
  have hψp : mobius (f q) f p = -f q := by simp [mobius, hfp]
  have hψp_ne : mobius (f q) f p ≠ 0 := by
    rw [hψp, neg_ne_zero, ← norm_ne_zero_iff, hf_norm q hqp]; exact (Real.exp_pos _).ne'
  obtain ⟨hZc, hZc_conn, hZd, hw_harm, hcomp⟩ :=
    greenFamily_le_neg_log_norm dq hψ_md hψ_lt (by simp [mobius]) ⟨p, hψp_ne⟩
  have ⟨hbdd_q, hgq_harm⟩ := (greenFamily_dichotomy dq).resolve_right fun hunb ↦
    hunb p hqp.symm ⟨-Real.log ‖mobius (f q) f p‖, by
      rintro _ ⟨v, hv, rfl⟩; exact hcomp v hv p hψp_ne⟩
  refine ⟨hψ_md, hZc, hZc_conn, hZd, hw_harm, hbdd_q, hgq_harm, fun x hx ↦
    csSup_le ⟨0, 0, zero_mem_greenFamily dq, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hcomp v hv x hx),
    hψp_ne, by simp [hψp, hf_norm q hqp]⟩

private theorem exists_injective_mdifferentiable_of_green_bddAbove [SimplyConnectedSpace S]
    {p : S} (d : CoordDisc S p)
    (hbdd : ∀ x ∈ ({p}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily d))
    (hg_harm : SurfaceHarmonicOn (perronSup (greenFamily d)) ({p}ᶜ : Set S)) :
    ∃ f : S → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ Function.Injective f := by
  obtain ⟨f, hf_md, hfp, hf_norm, hf_lt⟩ := exists_green_map d hbdd hg_harm
  have hf0 : ∀ x, f x = 0 ↔ x = p := fun x ↦
    ⟨fun h ↦ by_contra fun hx ↦ (Real.exp_pos _).ne (by simpa [h] using hf_norm x hx),
      fun h ↦ h ▸ hfp⟩
  refine ⟨f, hf_md, fun q₁ q₂ hfeq ↦ ?_⟩
  by_cases hq₁p : q₁ = p
  · subst q₁; exact ((hf0 q₂).mp (hfeq.symm.trans hfp)).symm
  by_cases hq₂p : q₂ = p
  · subst q₂; exact (hf0 q₁).mp (hfeq.trans hfp)
  obtain ⟨dq₁, _⟩ := exists_coordDisc q₁ univ_mem
  obtain ⟨hψ_md, hZc, hZc_conn, hZd, hw_harm, hbdd_q₁, hgq₁_harm, hgq₁_le, hψp_ne, hwp⟩ :=
    green_mobius_data d dq₁ hq₁p hf_md hfp hf_norm hf_lt
  obtain ⟨f₁, hf₁_md, hf₁q₁, hf₁_norm, hf₁_lt⟩ := exists_green_map dq₁ hbdd_q₁ hgq₁_harm
  obtain ⟨-, -, -, -, -, -, -, hg_le₁, hψ₁q₁_ne, hwp₁⟩ :=
    green_mobius_data dq₁ d (Ne.symm hq₁p) hf₁_md hf₁q₁ hf₁_norm hf₁_lt
  have hsymm : perronSup (greenFamily dq₁) p = -Real.log ‖mobius (f q₁) f p‖ :=
    (le_antisymm ((hgq₁_le p hψp_ne).trans_eq hwp) ((hg_le₁ q₁ hψ₁q₁_ne).trans_eq hwp₁)).trans
      hwp.symm
  by_contra hq₁₂
  have hq₂Z : mobius (f q₁) f q₂ = 0 := by simp [mobius, ← hfeq]
  obtain ⟨y₂, hlt, hy₂Zc⟩ := exists_mem_inter_compl (hZd q₂ hq₂Z)
    (hψ_md.continuous.norm.continuousAt.eventually_lt
      (Real.continuous_exp.continuousAt.comp
        (hgq₁_harm.continuousOn.continuousAt (isOpen_ne.mem_nhds (Ne.symm hq₁₂))).neg)
      (by rw [hq₂Z, norm_zero]; exact Real.exp_pos _))
  have hconst := (hw_harm.sub (hgq₁_harm.mono fun y hy hq ↦
    hy (by rw [mem_singleton_iff.mp hq]; simp [mobius]))).eqOn_const_of_isMinOn
      hZc.isOpen_compl hZc_conn hψp_ne
      (fun y hy ↦ by simp only [Pi.sub_apply, hsymm]; linarith [hgq₁_le y hy]) y₂ hy₂Zc
  simp only [Pi.sub_apply, hsymm, sub_self, sub_eq_zero] at hconst
  exact hlt.ne (by
    simp only [Function.comp_apply, Pi.neg_apply, ← hconst, neg_neg,
      Real.exp_log (norm_pos_iff.mpr hy₂Zc)])

end Hyperbolic

section Parabolic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]

private lemma parabolicLiouville_of_unbounded [ConnectedSpace S]
    {p : S} (d₀ : CoordDisc S p)
    (hunb : ∀ x ∈ ({p}ᶜ : Set S), ¬ BddAbove ((fun v ↦ v x) '' greenFamily d₀)) :
    ParabolicLiouville S := fun u hu ⟨B, hB⟩ x y ↦ by
  classical
  let W : Set S := (d₀.closedDisc (1 / 2 : ℝ))ᶜ
  let E : Set S := (d₀.disc (1 / 2 : ℝ))ᶜ
  have hWo : IsOpen W := isOpen_compl_closedDisc d₀ (by norm_num)
  have hW_conn : IsPreconnected W := isPreconnected_compl_closedDisc d₀ (by norm_num) (by norm_num)
  have hW_sub_E : W ⊆ E := fun z hz hD ↦ hz (d₀.disc_subset_closedDisc _ hD)
  have hE_or : ∀ {z}, z ∈ E → z ∈ W ∨ z ∈ d₀.circle (1 / 2 : ℝ) := fun hzE ↦
    (em _).symm.imp_right fun h ↦ closedDisc_sdiff_disc d₀ (by norm_num) (by norm_num) h hzE
  obtain ⟨x₀, _, hx₀_max⟩ :=
    (d₀.isCompact_circle (by norm_num : (1 / 2 : ℝ) ≤ 2)).exists_isMaxOn
      (circle_nonempty d₀ (by norm_num)) (hu.1.mono (subset_univ _))
  have hle_in : ∀ z ∈ d₀.closedDisc (1 / 2 : ℝ), u z ≤ u x₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact ((hu.2 d₀.chart d₀.mem_atlas).mono fun ζ hζ ↦
        ⟨trivial, d₀.ball_subset_target (by norm_num) hζ⟩).le_of_le_sphere
      ((hu.1.mono (subset_univ _)).comp
        (d₀.chart.continuousOn_symm.mono (d₀.closedBall_subset_target (by norm_num)))
        fun _ _ ↦ mem_univ _)
      (harmonicOnNhd_const (u x₀)) continuousOn_const (fun ζ hζ ↦ hx₀_max ⟨ζ, hζ, rfl⟩) w hw
  have hle_out : ∀ z ∈ W, u z ≤ u x₀ := by
    by_contra! ⟨y₀, hy₀W, hy₀_gt⟩
    let ℱ : Set (S → ℝ) :=
      {w : S → ℝ | SurfaceSubharmonicOn w W ∧ ContinuousOn w E ∧
        (∀ z ∈ d₀.circle (1 / 2 : ℝ), w z ≤ 0) ∧ ∀ z, w z ≤ 1}
    have h0_mem : (0 : S → ℝ) ∈ ℱ :=
      ⟨(surfaceHarmonicOn_const 0 W).subharmonicOn, continuousOn_const,
        fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
    have hℱ_sup : ∀ a ∈ ℱ, ∀ b ∈ ℱ, a ⊔ b ∈ ℱ := fun a ha b hb ↦
      ⟨ha.1.sup hWo hb.1, ha.2.1.sup hb.2.1,
        fun z hz ↦ max_le (ha.2.2.1 z hz) (hb.2.2.1 z hz),
        fun z ↦ max_le (ha.2.2.2 z) (hb.2.2.2 z)⟩
    have hℱ_lift : ∀ a ∈ ℱ, ∀ (q : S) (dq : CoordDisc S q),
        dq.closedDisc 1 ⊆ W → discLift dq a ∈ ℱ := fun a ha q dq hdq ↦ by
      refine ⟨surfaceSubharmonicOn_discLift dq hWo ha.1 hdq, fun z hzE ↦ ?_, fun z hz ↦ ?_,
        fun z ↦ (discLift_mono dq (ha.2.1.mono ((dq.circle_subset_closedDisc 1).trans
          (hdq.trans hW_sub_E))) continuousOn_const ha.2.2.2 z).trans_eq <| by
            by_cases hzD : z ∈ dq.disc 1
            · rw [discLift_eq_of_mem dq _ hzD]
              exact TauCeti.planarPoissonIntegral_const (a := 1) (by
                rw [abs_one, mem_ball_zero_iff]; exact ((dq.mem_disc_iff (by norm_num)).mp hzD).2)
            · exact discLift_eq_of_notMem dq _ hzD⟩
      · by_cases hzW : z ∈ W
        · exact ((continuousOn_discLift dq ha.1.1 hdq).continuousAt
            (hWo.mem_nhds hzW)).continuousWithinAt
        · have hz_out : z ∈ (dq.closedDisc 1)ᶜ := fun h ↦ hzW (hdq h)
          refine (ha.2.1 z hzE).congr_of_eventuallyEq ?_
            (discLift_eq_of_notMem dq a fun h ↦ hz_out (dq.disc_subset_closedDisc 1 h))
          filter_upwards [nhdsWithin_le_nhds
            ((isOpen_compl_closedDisc dq (by norm_num)).mem_nhds hz_out)] with w hw
          exact discLift_eq_of_notMem dq a fun h ↦ hw (dq.disc_subset_closedDisc 1 h)
      · rw [discLift_eq_of_notMem dq a fun h ↦
          (hdq (dq.disc_subset_closedDisc 1 h)) (d₀.circle_subset_closedDisc _ hz)]
        exact ha.2.2.1 z hz
    have hbdd_ℱ : ∀ z ∈ W, BddAbove ((fun a ↦ a z) '' ℱ) := fun z _ ↦
      ⟨1, by rintro _ ⟨a, ha, rfl⟩; exact ha.2.2.2 z⟩
    have hc1_sub_W : d₀.circle 1 ⊆ W := fun _ ⟨z, hz, h⟩ hcl ↦ by
      have hle := ((d₀.mem_closedDisc_iff (by norm_num)).mp (h ▸ hcl)).2
      rw [d₀.chart.right_inv (d₀.closedBall_subset_target (by norm_num)
        (sphere_subset_closedBall hz)), mem_sphere_zero_iff_norm.mp hz] at hle
      norm_num at hle
    have h1_mem : d₀.chart.symm (1 : ℂ) ∈ W := hc1_sub_W ⟨1, by simp, rfl⟩
    have hω_harm : SurfaceHarmonicOn (perronSup ℱ) W :=
      ((perron_dichotomy hWo hW_conn ⟨0, h0_mem⟩ (fun _ ha ↦ ha.1) hℱ_sup hℱ_lift).resolve_right
        fun hunb' ↦ hunb' _ h1_mem (hbdd_ℱ _ h1_mem)).2
    let ω : S → ℝ := perronSup ℱ
    have hB_pos : 0 < B - u x₀ := by linarith [hB y₀]
    let u₁ : S → ℝ := fun z ↦ (B - u x₀)⁻¹ * (u z - u x₀)
    have hu₁_mem : u₁ ∈ ℱ :=
      ⟨(((hu.mono (subset_univ _)).sub_harmonicOn hWo
          (surfaceHarmonicOn_const (u x₀) W)).const_smul (inv_nonneg.mpr hB_pos.le)).congr hWo
          fun _ _ ↦ rfl,
        continuousOn_const.mul ((hu.1.mono (subset_univ _)).sub continuousOn_const),
        fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hB_pos.le)
          (sub_nonpos.mpr (hx₀_max hz)),
        fun z ↦ by dsimp only [u₁]; rw [inv_mul_le_iff₀ hB_pos]; linarith [hB z]⟩
    have hω_pos := pos_of_harmonic_nonneg hWo hW_conn hω_harm
      (fun z hz ↦ le_csSup (hbdd_ℱ z hz) ⟨0, h0_mem, rfl⟩) hy₀W
      ((mul_pos (inv_pos.mpr hB_pos) (sub_pos.mpr hy₀_gt)).trans_le
        (le_csSup (hbdd_ℱ y₀ hy₀W) ⟨u₁, hu₁_mem, rfl⟩)).ne'
    obtain ⟨xα, hxα_mem, hxα_min⟩ :=
      (d₀.isCompact_circle (by norm_num : (1 : ℝ) ≤ 2)).exists_isMinOn
        (circle_nonempty d₀ zero_le_one) (hω_harm.continuousOn.mono hc1_sub_W)
    let α : ℝ := ω xα
    have hα_pos : 0 < α := hω_pos xα (hc1_sub_W hxα_mem)
    refine hunb _ (symm_ne_center d₀ (by norm_num) one_ne_zero) ⟨Real.log 2 / α, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    let vp : S → ℝ := v ⊔ 0
    have hvp : vp ∈ greenFamily d₀ := greenFamily_sup d₀ hv (zero_mem_greenFamily d₀)
    have ⟨hvp_sub, ⟨K, hK, hvp0⟩, _⟩ := hvp
    have hE_sub_p : E ⊆ ({p}ᶜ : Set S) := fun z hz hp ↦
      hz ((mem_singleton_iff.mp hp).symm ▸ d₀.center_mem_disc (by norm_num))
    obtain ⟨xM, hxM_mem, hxM_max⟩ :=
      (d₀.isCompact_circle (by norm_num : (1 : ℝ) ≤ 2)).exists_isMaxOn
        (circle_nonempty d₀ zero_le_one)
        (hvp_sub.1.mono (hc1_sub_W.trans (hW_sub_E.trans hE_sub_p)))
    obtain ⟨xm, hxm_mem, hxm_max⟩ :=
      (d₀.isCompact_circle (by norm_num : (1 / 2 : ℝ) ≤ 2)).exists_isMaxOn
        (circle_nonempty d₀ (by norm_num))
        (hvp_sub.1.mono fun z hz ↦ hE_sub_p fun hD ↦ by
          linarith [((d₀.mem_circle_iff (by norm_num)).mp hz).2,
            ((d₀.mem_disc_iff (by norm_num)).mp hD).2])
    let M : ℝ := vp xM
    let m : ℝ := vp xm
    have hm_nonneg : 0 ≤ m := le_max_right (v xm) 0
    have hm_le : m ≤ M + Real.log 2 := by
      obtain ⟨zm, hzm_sph, hzm_eq⟩ := hxm_mem
      have hzmn := mem_sphere_zero_iff_norm.mp hzm_sph
      have hle := green_add_log_le_on_unitBall d₀ hvp (fun _ hz ↦ hxM_max hz) zm
        ⟨by rw [mem_ball_zero_iff, hzmn]; norm_num, fun h0 ↦ by
          rw [mem_singleton_iff.mp h0, norm_zero] at hzmn; norm_num at hzmn⟩
      rw [hzm_eq, hzmn, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hle
      linarith
    have hvp_le_a : ∀ a ∈ ℱ, ∀ z ∈ W, vp z + m * a z ≤ m := fun a ha ↦ by
      by_contra! ⟨z, hzW, hgt⟩
      let φ : S → ℝ := fun w ↦ vp w + m * a w
      have hφ_sub : SurfaceSubharmonicOn φ W :=
        (surfaceSubharmonicOn_add hWo (hvp_sub.mono (hW_sub_E.trans hE_sub_p))
          (ha.1.const_smul hm_nonneg)).congr hWo fun _ _ ↦ rfl
      have hφ_cont : ContinuousOn φ E :=
        (hvp_sub.1.mono hE_sub_p).add (continuousOn_const.mul ha.2.1)
      have hφ_circ : ∀ w ∈ d₀.circle (1 / 2 : ℝ), φ w ≤ m := fun w hw ↦ by
        have : vp w ≤ m := hxm_max hw; dsimp only [φ]; nlinarith [ha.2.2.1 w hw]
      have hφ_out : ∀ w, w ∉ K → φ w ≤ m := fun w hw ↦ by
        dsimp only [φ]; nlinarith [hvp0 w hw, ha.2.2.2 w]
      have hzK : z ∈ K := by_contra fun h ↦ by linarith [hφ_out z h]
      have hE_closed : IsClosed E := (d₀.isOpen_disc (by norm_num)).isClosed_compl
      obtain ⟨z₀, hz₀, hz₀_max⟩ := (hK.inter_right hE_closed).exists_isMaxOn
        ⟨z, hzK, hW_sub_E hzW⟩ (hφ_cont.mono inter_subset_right)
      have hφ_gt : m < φ z₀ := hgt.trans_le (hz₀_max ⟨hzK, hW_sub_E hzW⟩)
      have hz₀W : z₀ ∈ W := (hE_or hz₀.2).resolve_right fun hC ↦ by linarith [hφ_circ z₀ hC]
      have hconst := hφ_sub.eqOn_const_of_isMaxOn hWo hW_conn hz₀W fun w hwW ↦
        if hwK : w ∈ K then hz₀_max ⟨hwK, hW_sub_E hwW⟩ else (hφ_out w hwK).trans hφ_gt.le
      obtain ⟨ξ, hξcl, hξW⟩ := Set.not_subset.mp fun h ↦
        ((isClopen_iff.mp ⟨closure_subset_iff_isClosed.mp h, hWo⟩).resolve_left
          (Set.Nonempty.ne_empty ⟨_, h1_mem⟩) ▸ mem_univ p : p ∈ W)
          (d₀.disc_subset_closedDisc _ (d₀.center_mem_disc (by norm_num)))
      have hclE : closure W ⊆ E := closure_minimal hW_sub_E hE_closed
      have hφξ := Set.EqOn.of_subset_closure (show EqOn φ (fun _ ↦ φ z₀) W from hconst)
        (hφ_cont.mono hclE) continuousOn_const subset_closure Subset.rfl hξcl
      linarith [hφ_circ ξ ((hE_or (hclE hξcl)).resolve_left hξW)]
    have hMm : M + m * ω xM ≤ m := by
      rcases hm_nonneg.lt_or_eq with hm0 | hm0
      · have hle : ω xM ≤ (m - M) / m := csSup_le ⟨0, 0, h0_mem, rfl⟩ <| by
          rintro _ ⟨a, ha, rfl⟩
          rw [le_div_iff₀ hm0]; linarith [hvp_le_a a ha xM (hc1_sub_W hxM_mem)]
        rw [le_div_iff₀ hm0] at hle; linarith
      · have := hvp_le_a 0 h0_mem xM (hc1_sub_W hxM_mem); simp only [← hm0] at this ⊢; linarith
    have hα_le : α ≤ ω xM := hxα_min hxM_mem
    have hM_bound : M ≤ Real.log 2 / α := by
      have : M + m * α ≤ m := by nlinarith
      rw [le_div_iff₀ hα_pos]; nlinarith [show M ≤ m by nlinarith]
    exact ((le_max_left (v _) 0).trans (hxM_max ⟨1, by simp, rfl⟩)).trans hM_bound
  have hconst := hu.eqOn_const_of_isMaxOn isOpen_univ isPreconnected_univ (mem_univ x₀) fun z _ ↦
    if hz : z ∈ d₀.closedDisc (1 / 2 : ℝ) then hle_in z hz else hle_out z hz
  exact (hconst x (mem_univ x)).trans (hconst y (mem_univ y)).symm

theorem parabolicMaxPrinciple_of_liouville (hL : ParabolicLiouville S) :
    ParabolicMaxPrinciple S := by
  intro q d r hr0 hr2 u hu_sub hu_cont ⟨B, hB⟩ M hM
  classical
  let v : S → ℝ := fun x ↦ if x ∈ d.disc r then M else max (u x) M
  have hv_on_closed : ∀ x ∈ d.closedDisc r, v x = M := fun x hx ↦ by
    by_cases hxD : x ∈ d.disc r
    · simp [v, hxD]
    · simp [v, hxD, hM x (closedDisc_sdiff_disc d hr0 hr2.le hx hxD)]
  have hv_cont : ContinuousOn v univ := by
    rw [show (univ : Set S) = (d.disc r)ᶜ ∪ d.closedDisc r by
      ext y; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
      exact (em (y ∈ d.disc r)).symm.imp_right fun h ↦ d.disc_subset_closedDisc r h]
    exact (continuousOn_union_iff_of_isClosed (d.isOpen_disc hr2.le).isClosed_compl
      (d.isCompact_closedDisc hr2.le).isClosed).mpr
      ⟨(hu_cont.sup (continuousOn_const (c := M))).congr fun y hy ↦ by
          simp [v, show y ∉ d.disc r from hy],
        continuousOn_const.congr fun y hy ↦ hv_on_closed y hy⟩
  have hv_sub : SurfaceSubharmonicOn v univ := ⟨hv_cont, fun e he ↦ by
    have hcont_e : ContinuousOn (v ∘ e.symm) (e.symm ⁻¹' (univ : Set S) ∩ e.target) :=
      hv_cont.comp (e.continuousOn_symm.mono inter_subset_right) fun _ _ ↦ trivial
    refine ⟨hcont_e, fun z hz ↦ ?_⟩
    by_cases hzcl : e.symm z ∈ d.closedDisc r
    · exact ((harmonicOnNhd_const M).subharmonicOn).frequently_le_setAverage_of_le
        (by simpa using e.open_target) hcont_e
        (fun w _ ↦ by by_cases hw : e.symm w ∈ d.disc r <;> simp [v, hw]) hz (hv_on_closed _ hzcl)
    · have hWo := isOpen_compl_closedDisc d hr2.le
      exact (((hu_sub.sup hWo (surfaceHarmonicOn_const M _).subharmonicOn).congr hWo fun y hy ↦ by
        simp [v, show y ∉ d.disc r from fun hD ↦ hy (d.disc_subset_closedDisc r hD)]).2
        e he).frequently_le_setAverage z ⟨hzcl, hz.2⟩⟩
  intro x hxE
  have hconst := hL v hv_sub ⟨max B M, fun y ↦ by
    by_cases hy : y ∈ d.disc r
    · simp [v, hy]
    · simp only [v, ite_eq_right hy]; exact max_le_max (hB y hy) le_rfl⟩ x q
  rw [hv_on_closed q (d.disc_subset_closedDisc r (d.center_mem_disc hr0))] at hconst
  simp only [v, ite_eq_right (show x ∉ d.disc r from hxE)] at hconst
  exact (le_max_left (u x) M).trans_eq hconst

end Parabolic

section MainDichotomy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]

theorem hyperbolic_or_parabolic [SimplyConnectedSpace S] :
    (∃ f : S → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ Function.Injective f) ∨
      (ParabolicLiouville S ∧ ParabolicMaxPrinciple S) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  obtain ⟨d₀, _⟩ := exists_coordDisc p univ_mem
  rcases greenFamily_dichotomy d₀ with ⟨hbdd, hg_harm⟩ | hunb
  · exact Or.inl (exists_injective_mdifferentiable_of_green_bddAbove d₀ hbdd hg_harm)
  · have hL := parabolicLiouville_of_unbounded d₀ hunb
    exact Or.inr ⟨hL, parabolicMaxPrinciple_of_liouville hL⟩

end MainDichotomy

end Complex.Uniformization

end

