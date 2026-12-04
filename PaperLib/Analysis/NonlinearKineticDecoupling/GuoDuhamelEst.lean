/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDuhamel

/-!
# Pointwise and Weighted L^2 Estimates for the Inhomogeneous Duhamel Operator

Provides `guoDuhamelKernel`, joint continuity `continuous_guoDuhamelKernel`, pointwise
Cauchy-Schwarz kernel bound `duhamelKernel_sq_pointwise_le`, weighted `L^2_{ν⁻¹}` Duhamel
estimates `duhamelKernel_est` and `duhamel_nuInv_est`, and `L^2` Duhamel estimates
`duhamelKernel_l2_est` and `duhamel_l2_est`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section InhomogeneousDuhamelEstimates

variable {d : ℕ}

/-- Exponentially weighted inhomogeneous Duhamel integral with kernel decay rate `c`:
`guoDuhamelKernel d γ b c G t x v =
  ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * guoCollisionFreq d γ b v) *
    phaseShiftFlow (t - s) (G s) x v`. -/
noncomputable def guoDuhamelKernel (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (c : ℝ)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    Real.exp (-c * (t - s) * guoCollisionFreq d γ b v) * phaseShiftFlow (t - s) (G s) x v

lemma guoDuhamel_eq_guoDuhamelKernel_one (γ : ℝ) (b : ℝ → ℝ)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoDuhamel d γ b G t x v = guoDuhamelKernel d γ b 1 G t x v := by
  rw [guoDuhamel_def, guoDuhamelKernel]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [guoS_apply]
  congr 2
  ring

@[simp]
lemma guoDuhamelKernel_zero (γ : ℝ) (b : ℝ → ℝ) (c : ℝ)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoDuhamelKernel d γ b c G 0 x v = 0 := by
  simp [guoDuhamelKernel]

private noncomputable def guoProjIccExt {T : ℝ} (hT : 0 ≤ T)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun s y w ↦ G (Set.projIcc 0 T hT s).1 y w

private lemma continuous_guoProjIccExt {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    Continuous (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      guoProjIccExt hT G p.1 p.2.1 p.2.2) := by
  have hmap : Continuous (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ((Set.projIcc 0 T hT p.1).1, p.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hmem : ∀ p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)),
      ((Set.projIcc 0 T hT p.1).1, p.2) ∈ Set.Icc (0 : ℝ) T ×ˢ Set.univ := fun p ↦
    ⟨(Set.projIcc 0 T hT p.1).2, trivial⟩
  exact hG_cont.comp_continuous hmap hmem

private lemma guoProjIccExt_eq_of_mem {T : ℝ} (hT : 0 ≤ T)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    guoProjIccExt hT G s = G s := by
  ext y w
  dsimp only [guoProjIccExt]
  rw [Set.projIcc_of_mem hT hs]

lemma continuous_guoDuhamelKernel {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) (c : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      guoDuhamelKernel d γ b c G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
  let G' := guoProjIccExt hT G
  have hG'_cont := continuous_guoProjIccExt hT hG_cont
  have hG_eq : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ :
        Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))),
      guoDuhamelKernel d γ b c G p.1 p.2.1 p.2.2 =
        guoDuhamelKernel d γ b c G' p.1 p.2.1 p.2.2 := fun p hp ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hp.1.1] at hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hp.1.2⟩
    dsimp only [G']
    rw [guoProjIccExt_eq_of_mem hT G hsT]
  refine ContinuousOn.congr ?_ hG_eq
  intro p₀ hp₀
  let S : Set (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    Set.Icc (0 : ℝ) T ×ˢ (Set.univ ×ˢ Metric.closedBall p₀.2.2 1)
  have hS_nhds : S ∈ 𝓝[Set.Icc (0 : ℝ) T ×ˢ Set.univ] p₀ := by
    let U : Set (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      Set.univ ×ˢ (Set.univ ×ˢ Metric.ball p₀.2.2 1)
    have hU_open : IsOpen U :=
      isOpen_univ.prod (isOpen_univ.prod Metric.isOpen_ball)
    have hp₀_U : p₀ ∈ U := ⟨trivial, trivial, Metric.mem_ball_self one_pos⟩
    refine mem_nhdsWithin.mpr ⟨U, hU_open, hp₀_U, ?_⟩
    rintro p ⟨hpU, hpI⟩
    exact ⟨hpI.1, trivial, Metric.ball_subset_closedBall hpU.2.2⟩
  suffices hcont_S : ContinuousWithinAt
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        guoDuhamelKernel d γ b c G' p.1 p.2.1 p.2.2) S p₀ from
    hcont_S.mono_of_mem_nhdsWithin hS_nhds
  let Φ : (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) → ℝ → ℝ :=
    fun p s ↦
      Real.exp (-c * (p.1 - s) * guoCollisionFreq d γ b p.2.2) *
        phaseShiftFlow (p.1 - s) (G' s) p.2.1 p.2.2
  have hΦ_cont : Continuous (fun q :
      (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦ Φ q.1 q.2) := by
    have hν : Continuous (fun q :
        (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦
        guoCollisionFreq d γ b q.1.2.2) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hexp : Continuous (fun q :
        (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦
        Real.exp (-c * (q.1.1 - q.2) * guoCollisionFreq d γ b q.1.2.2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul ((continuous_fst.comp continuous_fst).sub continuous_snd)).mul hν)
    have harg : Continuous (fun q :
        (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦
        (q.2, (q.1.2.1 - toUnitAddTorus ((q.1.1 - q.2) • q.1.2.2), q.1.2.2))) := by
      have htau : Continuous (fun q :
          (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦ q.1.1 - q.2) :=
        (continuous_fst.comp continuous_fst).sub continuous_snd
      have hv : Continuous (fun q :
          (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦ q.1.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_fst)
      have hx : Continuous (fun q :
          (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦ q.1.2.1) :=
        continuous_fst.comp (continuous_snd.comp continuous_fst)
      exact continuous_snd.prodMk
        ((hx.sub (continuous_toUnitAddTorus.comp (htau.smul hv))).prodMk hv)
    exact hexp.mul (hG'_cont.comp harg)
  have hS_comp : IsCompact (S ×ˢ Set.Icc (0 : ℝ) T) :=
    (isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))).prod isCompact_Icc
  have hST_ne : (S ×ˢ Set.Icc (0 : ℝ) T).Nonempty :=
    ⟨(p₀, 0),
      ⟨hp₀.1, trivial, Metric.mem_closedBall_self zero_le_one⟩, ⟨le_rfl, hT⟩⟩
  obtain ⟨qmax, _, hqmax⟩ := hS_comp.exists_isMaxOn hST_ne
    (continuous_abs.comp hΦ_cont).continuousOn
  let M : ℝ := |Φ qmax.1 qmax.2|
  let F : (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) → ℝ → ℝ :=
    fun p s ↦ if s ≤ p.1 then Φ p s else 0
  have hK_eq : ∀ p ∈ S,
      guoDuhamelKernel d γ b c G' p.1 p.2.1 p.2.2 = ∫ s in (0 : ℝ)..T, F p s := fun p hp ↦ by
    have h0p : 0 ≤ p.1 := hp.1.1
    have hpT : p.1 ≤ T := hp.1.2
    have hΦ_ii : IntervalIntegrable (Φ p) volume 0 p.1 :=
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.1
    have hF_ii1 : IntervalIntegrable (F p) volume 0 p.1 := by
      refine hΦ_ii.congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le h0p] at hs
      change Φ p s = if s ≤ p.1 then Φ p s else 0
      simp only [hs.2, ↓reduceIte]
    have hF_ii2 : IntervalIntegrable (F p) volume p.1 T := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le hpT] at hs
      change (0 : ℝ) = if s ≤ p.1 then Φ p s else 0
      simp only [not_le_of_gt hs.1, ↓reduceIte]
    have hI1 : (∫ s in (0 : ℝ)..p.1, F p s) = ∫ s in (0 : ℝ)..p.1, Φ p s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le h0p] at hs
      simp only [F, hs.2, ↓reduceIte]
    have hI2 : (∫ s in p.1..T, F p s) = 0 := by
      rw [intervalIntegral.integral_of_le hpT]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp only [F, not_le_of_gt hs.1, ↓reduceIte]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hF_ii1 hF_ii2
    rw [hI1, hI2, add_zero] at hsplit
    change ∫ s in (0 : ℝ)..p.1, Φ p s = ∫ s in (0 : ℝ)..T, F p s
    exact hsplit
  have hcont_F : ContinuousWithinAt
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in (0 : ℝ)..T, F p s) S p₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (F := F)
      (bound := fun _ ↦ M) (a := 0) (b := T) (s := S) (x₀ := p₀) ?_ ?_
      intervalIntegrable_const ?_
    · refine .of_forall fun p ↦ ?_
      have hm_phi : Measurable (Φ p) :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_id)).measurable
      exact (Measurable.ite measurableSet_Iic hm_phi measurable_const).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with p hp
      refine .of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le hT] at hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      by_cases hsp : s ≤ p.1
      · change ‖if s ≤ p.1 then Φ p s else 0‖ ≤ M
        simp only [hsp, ↓reduceIte, Real.norm_eq_abs]
        exact hqmax (show (p, s) ∈ S ×ˢ Set.Icc (0 : ℝ) T from ⟨hp, hsIcc⟩)
      · change ‖if s ≤ p.1 then Φ p s else 0‖ ≤ M
        simp only [hsp, ↓reduceIte, norm_zero]
        exact abs_nonneg _
    · have hae_ne : ∀ᵐ s ∂volume, s ≠ p₀.1 := ae_iff.mpr (by simp)
      filter_upwards [hae_ne] with s hs_ne _
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · have h_ev : (fun p ↦ F p s) =ᶠ[𝓝 p₀] fun p ↦ Φ p s := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hlt] with p hp
          simp only [F, hp.le, ↓reduceIte]
        exact ((hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.congr
          h_ev.symm).continuousWithinAt
      · have h_ev : (fun p ↦ F p s) =ᶠ[𝓝 p₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hgt] with p hp
          simp only [F, not_le_of_gt hp, ↓reduceIte]
        exact (continuousAt_const.congr h_ev.symm).continuousWithinAt
  have hp₀S : p₀ ∈ S := ⟨hp₀.1, trivial, Metric.mem_closedBall_self zero_le_one⟩
  refine hcont_F.congr (fun p hp ↦ hK_eq p hp) (hK_eq p₀ hp₀S)

lemma duhamelKernel_sq_pointwise_le {γ : ℝ} (_hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {c : ℝ} (hc : 0 < c) {T : ℝ}
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (hν : 0 < guoCollisionFreq d γ b v) :
    (guoDuhamelKernel d γ b c G t x v) ^ 2 ≤
      (c * guoCollisionFreq d γ b v)⁻¹ *
        ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * guoCollisionFreq d γ b v) *
          (phaseShiftFlow (t - s) (G s) x v) ^ 2 := by
  let ν : ℝ := guoCollisionFreq d γ b v
  let a : ℝ → ℝ := fun s ↦ Real.exp (-(c / 2) * (t - s) * ν)
  let g : ℝ → ℝ := fun s ↦
    Real.exp (-(c / 2) * (t - s) * ν) * phaseShiftFlow (t - s) (G s) x v
  have ha_cont : Continuous a :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      continuous_const)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    have hmap : Continuous (fun s : ℝ ↦ (s, (x - toUnitAddTorus ((t - s) • v), v))) :=
      continuous_id.prodMk ((continuous_const.sub (continuous_toUnitAddTorus.comp
        ((continuous_const.sub continuous_id).smul continuous_const))).prodMk continuous_const)
    have hG_s : ContinuousOn (fun s : ℝ ↦ phaseShiftFlow (t - s) (G s) x v) (Set.Icc 0 t) :=
      hG_cont.comp hmap.continuousOn fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, trivial⟩
    have hexp : Continuous (fun s : ℝ ↦ Real.exp (-(c / 2) * (t - s) * ν)) :=
      Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        continuous_const)
    exact hexp.continuousOn.mul hG_s
  have ha_ii : IntervalIntegrable (fun s ↦ (a s) ^ 2) volume 0 t :=
    (ha_cont.pow 2).intervalIntegrable 0 t
  have hg_ii : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 t :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc ht.1
  have ha_sm : AEStronglyMeasurable a (volume.restrict (Set.Ioc 0 t)) :=
    ha_cont.aestronglyMeasurable
  have hg_sm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (hg_cont.intervalIntegrable_of_Icc ht.1)).aestronglyMeasurable
  have hprod : ∀ s : ℝ,
      a s * g s = Real.exp (-c * (t - s) * ν) * phaseShiftFlow (t - s) (G s) x v := fun s ↦ by
    dsimp only [a, g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have ha2 : ∀ s : ℝ, (a s) ^ 2 = Real.exp (-(c * ν) * (t - s)) := fun s ↦ by
    dsimp only [a]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hg2 : ∀ s : ℝ,
      (g s) ^ 2 = Real.exp (-c * (t - s) * ν) * (phaseShiftFlow (t - s) (G s) x v) ^ 2 :=
    fun s ↦ by
      dsimp only [g]
      rw [mul_pow, sq, ← Real.exp_add]
      congr 2
      ring
  have hab_le : |guoDuhamelKernel d γ b c G t x v| ≤ ∫ s in (0 : ℝ)..t, |a s * g s| := by
    rw [guoDuhamelKernel]
    have heq : (fun s ↦ Real.exp (-c * (t - s) * ν) * phaseShiftFlow (t - s) (G s) x v) =
        fun s ↦ a s * g s := by ext s; exact (hprod s).symm
    rw [heq]
    exact intervalIntegral.abs_integral_le_integral_abs ht.1
  have hcs := sq_intervalIntegral_mul_le ht.1 ha_sm hg_sm ha_ii hg_ii
  have hexp_int : (∫ s in (0 : ℝ)..t, (a s) ^ 2) ≤ (c * ν)⁻¹ := by
    have heq : (fun s ↦ (a s) ^ 2) = fun s ↦ Real.exp (-(c * ν) * (t - s)) := funext ha2
    rw [heq, ← one_div]
    exact intervalIntegral_exp_neg_sub_le (mul_pos hc hν) ht.1
  have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (g s) ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hsq : (guoDuhamelKernel d γ b c G t x v) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, |a s * g s|) ^ 2 := by
    rw [← sq_abs (guoDuhamelKernel d γ b c G t x v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hab_le 2
  have hg_eq : (∫ s in (0 : ℝ)..t, (g s) ^ 2) =
      ∫ s in (0 : ℝ)..t,
        Real.exp (-c * (t - s) * ν) * (phaseShiftFlow (t - s) (G s) x v) ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ hg2 s
  calc (guoDuhamelKernel d γ b c G t x v) ^ 2
      ≤ (∫ s in (0 : ℝ)..t, |a s * g s|) ^ 2 := hsq
    _ ≤ (∫ s in (0 : ℝ)..t, (a s) ^ 2) * (∫ s in (0 : ℝ)..t, (g s) ^ 2) := hcs
    _ ≤ (c * ν)⁻¹ * (∫ s in (0 : ℝ)..t, (g s) ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_int hg_nn
    _ = (c * ν)⁻¹ *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-c * (t - s) * ν) * (phaseShiftFlow (t - s) (G s) x v) ^ 2 :=
        by rw [hg_eq]

private lemma lintegral_ofReal_phaseShiftFlow (τ : ℝ)
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_nn : ∀ y w, 0 ≤ f y w) :
    (∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (phaseShiftFlow τ f q.1 q.2) ∂(volume.prod volume)) =
      ∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (f q.1 q.2) ∂(volume.prod volume) := by
  classical
  let fn : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun n y w ↦
    if w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n then
      min (f y w) (n : ℝ)
    else 0
  have hfn_nn : ∀ n y w, 0 ≤ fn n y w := fun n y w ↦ by
    dsimp only [fn]
    split_ifs
    · exact le_min (hf_nn y w) (Nat.cast_nonneg n)
    · exact le_rfl
  have hfn_meas : ∀ n : ℕ, Measurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ fn n q.1 q.2) := fun n ↦
    Measurable.ite (measurableSet_closedBall.preimage measurable_snd)
      (hf_cont.measurable.min measurable_const) measurable_const
  have hfn_int : ∀ n : ℕ, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ fn n q.1 q.2)
      (volume.prod volume) := fun n ↦ by
    let S : Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      Set.univ ×ˢ Metric.closedBall 0 (n : ℝ)
    have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_closedBall
    have hS_fin : (volume.prod volume) S < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_lt_top volume Set.univ)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).measure_lt_top
    have hind : Integrable (S.indicator fun _ ↦ (n : ℝ)) (volume.prod volume) :=
      (integrable_indicator_iff hS_meas).mpr
        (integrableOn_const (C := (n : ℝ)) (hs := hS_fin.ne))
    refine hind.mono' (hfn_meas n).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (hfn_nn n q.1 q.2)]
    by_cases hq : q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n
    · have hqS : q ∈ S := ⟨trivial, hq⟩
      rw [Set.indicator_of_mem hqS]
      dsimp only [fn]
      simp only [hq, ↓reduceIte]
      exact min_le_right _ _
    · have hqS : q ∉ S := fun h ↦ hq h.2
      rw [Set.indicator_of_notMem hqS]
      dsimp only [fn]
      simp only [hq, ↓reduceIte, le_rfl]
  have hsh_eq : ∀ n : ℕ,
      (∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (phaseShiftFlow τ (fn n) q.1 q.2) ∂(volume.prod volume)) =
      ∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (fn n q.1 q.2) ∂(volume.prod volume) := fun n ↦ by
    have hsh_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phaseShiftFlow τ (fn n) q.1 q.2) (volume.prod volume) :=
      (integrable_phaseShiftFlow_iff (d := d) τ).mpr (hfn_int n)
    have hint_eq := integral_phaseShiftFlow (d := d) τ (fn n)
    rw [← ofReal_integral_eq_lintegral_ofReal hsh_int
        (.of_forall fun q ↦ hfn_nn n _ _),
      ← ofReal_integral_eq_lintegral_ofReal (hfn_int n)
        (.of_forall fun q ↦ hfn_nn n _ _),
      ← Measure.volume_eq_prod, hint_eq]
  have hmono : ∀ (y : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)),
      Monotone (fun n ↦ ENNReal.ofReal (fn n y w)) := fun y w m n hmn ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [fn]
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    by_cases hm : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) m
    · have hn : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n :=
        Metric.closedBall_subset_closedBall hmn_r hm
      simp only [hm, hn, ↓reduceIte]
      exact min_le_min le_rfl hmn_r
    · simp only [hm, ↓reduceIte]
      split_ifs
      · exact le_min (hf_nn y w) (Nat.cast_nonneg n)
      · exact le_rfl
  have hsup : ∀ (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (hg_nn : ∀ y w, 0 ≤ g y w)
      (q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)),
      (⨆ n : ℕ, ENNReal.ofReal
        (if q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n then
          min (g q.1 q.2) (n : ℝ) else 0)) = ENNReal.ofReal (g q.1 q.2) := fun g hg_nn q ↦ by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · split_ifs
      · exact min_le_left _ _
      · exact hg_nn q.1 q.2
    · obtain ⟨n, hn⟩ := exists_nat_ge (max ‖q.2‖ (g q.1 q.2))
      have hn1 : q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (le_max_left _ _).trans hn
      have hn2 : g q.1 q.2 ≤ (n : ℝ) := (le_max_right _ _).trans hn
      have heq : (if q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n then
          min (g q.1 q.2) (n : ℝ) else 0) = g q.1 q.2 := by
        simp only [hn1, ↓reduceIte, min_eq_left hn2]
      conv_lhs => rw [← heq]
      exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal
        (if q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) m then
          min (g q.1 q.2) (m : ℝ) else 0)) n
  have hmono_L : Monotone (fun n (q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (phaseShiftFlow τ (fn n) q.1 q.2)) := fun m n hmn q ↦
    hmono _ q.2 hmn
  have hmono_R : Monotone (fun n (q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (fn n q.1 q.2)) := fun m n hmn q ↦
    hmono q.1 q.2 hmn
  have hm_L : ∀ n, Measurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (phaseShiftFlow τ (fn n) q.1 q.2)) := fun n ↦ by
    have hsh_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (q.1 - toUnitAddTorus (τ • q.2), q.2)) :=
      (continuous_fst.sub (continuous_toUnitAddTorus.comp
        (continuous_snd.const_smul τ))).prodMk continuous_snd
    exact ENNReal.continuous_ofReal.measurable.comp
      ((hfn_meas n).comp hsh_cont.measurable)
  have hm_R : ∀ n, Measurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (fn n q.1 q.2)) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp (hfn_meas n)
  have hsup_L : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (phaseShiftFlow τ f q.1 q.2)) =
      fun q ↦ ⨆ n : ℕ, ENNReal.ofReal (phaseShiftFlow τ (fn n) q.1 q.2) := by
    ext q
    exact (hsup (phaseShiftFlow τ f) (fun y w ↦ hf_nn _ _) q).symm
  have hsup_R : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (f q.1 q.2)) =
      fun q ↦ ⨆ n : ℕ, ENNReal.ofReal (fn n q.1 q.2) := by
    ext q
    exact (hsup f hf_nn q).symm
  rw [hsup_L, hsup_R, lintegral_iSup hm_L hmono_L, lintegral_iSup hm_R hmono_R]
  congr 1
  ext n
  exact hsh_eq n

private lemma guoCollisionFreq_pos (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) : 0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
    Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
  exact lt_of_lt_of_le (by nlinarith) (hbd v).1

private lemma integrable_duhamelKernel_sq_base (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) ≤
      c⁻¹ * ∫ s in (0 : ℝ)..t,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 := by
  have hG'_cont := continuous_guoProjIccExt hT hG_cont
  let G' := guoProjIccExt hT G
  let ν : EuclideanSpace ℝ (Fin d) → ℝ := guoCollisionFreq d γ b
  have hν_pos : ∀ v, 0 < ν v := guoCollisionFreq_pos hd hγ₀ hγ₁ hb
  have hK_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoDuhamelKernel d γ b c G t q.1 q.2) := by
    have hcont := continuous_guoDuhamelKernel hγ₀ hγ₁ b c hT hG_cont
    exact hcont.comp_continuous (continuous_const.prodMk continuous_id) fun q ↦ ⟨ht, trivial⟩
  let k : (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ≥0∞ := fun q s ↦
    ENNReal.ofReal ((ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2)
  have hk_meas : Measurable (Function.uncurry k) := by
    have hνc : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν q.2) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp continuous_snd
    have harg : Continuous (fun p : (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
        (p.2, (p.1.1 - toUnitAddTorus ((t - p.2) • p.1.2), p.1.2))) :=
      continuous_snd.prodMk
        (((continuous_fst.comp continuous_fst).sub (continuous_toUnitAddTorus.comp
          ((continuous_const.sub continuous_snd).smul
            (continuous_snd.comp continuous_fst)))).prodMk
          (continuous_snd.comp continuous_fst))
    have hc_prod : Continuous
        (fun p : (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
          (ν p.1.2)⁻¹ * (G' p.2 (p.1.1 - toUnitAddTorus ((t - p.2) • p.1.2)) p.1.2) ^ 2) :=
      ((hνc.comp continuous_fst).inv₀ fun p ↦ (hν_pos p.1.2).ne').mul
        ((hG'_cont.comp harg).pow 2)
    exact ENNReal.continuous_ofReal.measurable.comp hc_prod.measurable
  have hpt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioc 0 t, k q s := fun q ↦ by
    have hle := duhamelKernel_sq_pointwise_le hγ₀ hγ₁ b hc hG_cont ht q.1 q.2 (hν_pos q.2)
    have hmul : (c * ν q.2)⁻¹ *
        (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
          (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2) ≤
        c⁻¹ * ∫ s in (0 : ℝ)..t,
          (ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2 := by
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
      have harg : Continuous (fun s : ℝ ↦
          (s, (q.1 - toUnitAddTorus ((t - s) • q.2), q.2))) :=
        continuous_id.prodMk ((continuous_const.sub (continuous_toUnitAddTorus.comp
          ((continuous_const.sub continuous_id).smul continuous_const))).prodMk continuous_const)
      have hGs_cont : Continuous (fun s : ℝ ↦ phaseShiftFlow (t - s) (G' s) q.1 q.2) :=
        hG'_cont.comp harg
      have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-c * (t - s) * ν q.2)) :=
        Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const)
      have hii1 : IntervalIntegrable (fun s ↦ Real.exp (-c * (t - s) * ν q.2) *
          (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2) volume 0 t := by
        refine (hexp_cont.mul (hGs_cont.pow 2)).intervalIntegrable 0 t |>.congr fun s hs ↦ ?_
        rw [Set.uIoc_of_le ht.1] at hs
        dsimp only [G', Pi.mul_apply, Pi.pow_apply]
        rw [guoProjIccExt_eq_of_mem hT G (hsub ⟨hs.1.le, hs.2⟩)]
      have hii2 : IntervalIntegrable (fun s ↦
          (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2) volume 0 t :=
        (hGs_cont.pow 2).intervalIntegrable 0 t
      have hint_mono : (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
          (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2) ≤
          ∫ s in (0 : ℝ)..t, (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2 := by
        refine intervalIntegral.integral_mono_on ht.1 hii1 hii2 fun s hs ↦ ?_
        dsimp only [G']
        rw [guoProjIccExt_eq_of_mem hT G (hsub hs)]
        have hexp_le : Real.exp (-c * (t - s) * ν q.2) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_mul, neg_mul]
          exact neg_nonpos.mpr
            (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hs.2)) (hν_pos q.2).le)
        nlinarith [sq_nonneg (phaseShiftFlow (t - s) (G' s) q.1 q.2)]
      calc (c * ν q.2)⁻¹ *
            (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
              (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2)
          ≤ (c * ν q.2)⁻¹ *
              ∫ s in (0 : ℝ)..t, (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2 :=
            mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr (mul_pos hc (hν_pos q.2)).le)
        _ = c⁻¹ * ((ν q.2)⁻¹ *
              ∫ s in (0 : ℝ)..t, (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2) := by
            rw [mul_inv, mul_assoc]
        _ = c⁻¹ * ∫ s in (0 : ℝ)..t,
              (ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2 := by
            rw [intervalIntegral.integral_const_mul]
    have hRHS_eq : ENNReal.ofReal (c⁻¹ *
        ∫ s in (0 : ℝ)..t, (ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2) =
        ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioc 0 t, k q s := by
      have harg : Continuous (fun s : ℝ ↦
          (s, (q.1 - toUnitAddTorus ((t - s) • q.2), q.2))) :=
        continuous_id.prodMk ((continuous_const.sub (continuous_toUnitAddTorus.comp
          ((continuous_const.sub continuous_id).smul continuous_const))).prodMk continuous_const)
      have hGs_cont : Continuous (fun s : ℝ ↦
          (ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2) :=
        continuous_const.mul ((hG'_cont.comp harg).pow 2)
      have hint_q : IntegrableOn (fun s ↦
          (ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2) (Set.Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (hGs_cont.intervalIntegrable 0 t)
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), intervalIntegral.integral_of_le ht.1]
      congr 1
      exact ofReal_integral_eq_lintegral_ofReal hint_q (.of_forall fun s ↦
        mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))
    exact (ENNReal.ofReal_le_ofReal (hle.trans hmul)).trans_eq hRHS_eq
  have hlint_le : (∫⁻ q, ENNReal.ofReal ((guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2)
        ∂(volume.prod volume)) ≤
      ENNReal.ofReal (c⁻¹ * ∫ s in (0 : ℝ)..t,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
    calc (∫⁻ q, ENNReal.ofReal ((guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2)
            ∂(volume.prod volume))
        ≤ ∫⁻ q, ENNReal.ofReal c⁻¹ *
            (∫⁻ s in Set.Ioc 0 t, k q s) ∂(volume.prod volume) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal c⁻¹ *
            ∫⁻ q, (∫⁻ s in Set.Ioc 0 t, k q s) ∂(volume.prod volume) :=
          lintegral_const_mul _ (Measurable.lintegral_prod_right' hk_meas)
      _ = ENNReal.ofReal c⁻¹ *
            ∫⁻ s in Set.Ioc 0 t, ∫⁻ q, k q s ∂(volume.prod volume) := by
          rw [lintegral_lintegral_swap hk_meas.aemeasurable]
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioc 0 t,
            ENNReal.ofReal (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
          congr 1
          refine lintegral_congr_ae ?_
          have hsub_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
              Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume) :=
            ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hG_nuInv
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub_ae] with s hs hs_int
          have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hsh : (∫⁻ q, k q s ∂(volume.prod volume)) =
              ∫⁻ q, ENNReal.ofReal ((ν q.2)⁻¹ * (G s q.1 q.2) ^ 2)
                ∂(volume.prod volume) := by
            have hsh_int : Integrable
                (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                  (ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2)
                (volume.prod volume) :=
              (integrable_velWeight_phaseShiftFlow_iff (d := d) (t - s)
                (w := fun w ↦ (ν w)⁻¹) (F := fun y w ↦ (G s y w) ^ 2)).mpr hs_int
            have heq_k : (fun q ↦ k q s) =
                fun q ↦ ENNReal.ofReal
                  ((ν q.2)⁻¹ * (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2) := by
              ext q; dsimp only [k, G']; rw [guoProjIccExt_eq_of_mem hT G hsT]
            rw [heq_k, ← ofReal_integral_eq_lintegral_ofReal hsh_int (.of_forall fun q ↦
              mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _)),
              ← ofReal_integral_eq_lintegral_ofReal hs_int (.of_forall fun q ↦
              mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))]
            congr 1
            exact integral_velWeight_phaseShiftFlow (d := d) (t - s)
              (fun w ↦ (ν w)⁻¹) (fun y w ↦ (G s y w) ^ 2)
          rw [hsh]
          exact (ofReal_integral_eq_lintegral_ofReal hs_int (.of_forall fun q ↦
            mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))).symm
      _ = ENNReal.ofReal (c⁻¹ * ∫ s in (0 : ℝ)..t,
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
          have hii_t : IntervalIntegrable (fun s ↦
              ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 t :=
            hG_time.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
              (by rw [Set.uIcc_of_le hT]; exact ht))
          have hnn_s : ∀ s, 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2 := fun s ↦
            integral_nonneg fun q ↦ mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _)
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), intervalIntegral.integral_of_le ht.1,
            ofReal_integral_eq_lintegral_ofReal
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hii_t)
              (.of_forall hnn_s)]
  have hm_sq : AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) :=
    (hK_cont.pow 2).aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun q ↦ sq_nonneg _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) := ⟨hm_sq, hfin⟩
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod, ← ENNReal.ofReal_le_ofReal_iff]
  · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun q ↦ sq_nonneg _)]
    exact hlint_le
  · have hnn_s : ∀ s, 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2 := fun s ↦
      integral_nonneg fun q ↦ mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _)
    exact mul_nonneg (inv_nonneg.mpr hc.le)
      (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hnn_s s)

lemma duhamelKernel_l2_est_ae (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) ≤
      c⁻¹ * ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 := by
  obtain ⟨hint, hle⟩ :=
    integrable_duhamelKernel_sq_base hd hγ₀ hγ₁ hb hT hc hG_cont hG_nuInv hG_time ht
  refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le))⟩
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (.of_forall fun s ↦ ?_) hG_time
  exact integral_nonneg fun q ↦
    mul_nonneg (inv_nonneg.mpr (guoCollisionFreq_pos hd hγ₀ hγ₁ hb q.2).le) (sq_nonneg _)

lemma duhamelKernel_l2_est (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) ≤
      c⁻¹ * ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 :=
  duhamelKernel_l2_est_ae hd hγ₀ hγ₁ hb hT hc hG_cont
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hG_nuInv s ⟨hs.1.le, hs.2⟩)
    hG_time ht

lemma duhamel_l2_est_ae (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamel d γ b G t q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoDuhamel d γ b G t q.1 q.2) ^ 2) ≤
      ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 := by
  have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamel d γ b G t q.1 q.2) ^ 2) =
      fun q ↦ (guoDuhamelKernel d γ b 1 G t q.1 q.2) ^ 2 := by
    ext q; rw [guoDuhamel_eq_guoDuhamelKernel_one]
  rw [heq]
  simpa only [inv_one, one_mul] using
    duhamelKernel_l2_est_ae hd hγ₀ hγ₁ hb hT one_pos hG_cont hG_nuInv hG_time ht

lemma duhamel_l2_est (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamel d γ b G t q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoDuhamel d γ b G t q.1 q.2) ^ 2) ≤
      ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 :=
  duhamel_l2_est_ae hd hγ₀ hγ₁ hb hT hG_cont
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hG_nuInv s ⟨hs.1.le, hs.2⟩)
    hG_time ht

private noncomputable def guoDuhamelKernelProj {d : ℕ} (γ : ℝ) (b : ℝ → ℝ) (c T : ℝ)
    (hT : 0 ≤ T)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoDuhamelKernel d γ b c G (Set.projIcc 0 T hT t).1 q.1 q.2

private lemma continuous_guoDuhamelKernelProj {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) (c : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    Continuous (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      guoDuhamelKernelProj γ b c T hT G p.1 p.2) := by
  have hcont := continuous_guoDuhamelKernel hγ₀ hγ₁ b c hT hG_cont
  have hmap : Continuous (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ((Set.projIcc 0 T hT p.1).1, p.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  exact hcont.comp_continuous hmap fun p ↦ ⟨(Set.projIcc 0 T hT p.1).2, trivial⟩

private lemma duhamelKernel_triple_lintegral_le (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T) :
    (∫⁻ t in Set.Ioc 0 T,
      ∫⁻ q, ENNReal.ofReal (guoCollisionFreq d γ b q.2 *
        (guoDuhamelKernelProj γ b c T hT G t q) ^ 2) ∂(volume.prod volume)) ≤
      ENNReal.ofReal ((1 / c ^ 2) * ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
  let G' := guoProjIccExt hT G
  have hG'_cont := continuous_guoProjIccExt hT hG_cont
  let ν : EuclideanSpace ℝ (Fin d) → ℝ := guoCollisionFreq d γ b
  have hν_pos : ∀ v, 0 < ν v := guoCollisionFreq_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous ν := (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  let g_ker : ℝ → (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ≥0∞ :=
    fun t q s ↦
      if s ≤ t then
        ENNReal.ofReal (Real.exp (-c * (t - s) * ν q.2) *
          (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2)
      else 0
  have hg_cont : Continuous
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
        Real.exp (-c * (p.1 - p.2.2) * ν p.2.1.2) *
          (phaseShiftFlow (p.1 - p.2.2) (G' p.2.2) p.2.1.1 p.2.1.2) ^ 2) := by
    have hexp : Continuous
        (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
          Real.exp (-c * (p.1 - p.2.2) * ν p.2.1.2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_fst.sub (continuous_snd.comp continuous_snd))).mul
          (hν_cont.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))))
    have harg : Continuous
        (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
          (p.2.2, (p.2.1.1 - toUnitAddTorus ((p.1 - p.2.2) • p.2.1.2), p.2.1.2))) :=
      (continuous_snd.comp continuous_snd).prodMk
        ((((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub
          (continuous_toUnitAddTorus.comp
            ((continuous_fst.sub (continuous_snd.comp continuous_snd)).smul
              (continuous_snd.comp (continuous_fst.comp continuous_snd))))).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_snd))))
    exact hexp.mul ((hG'_cont.comp harg).pow 2)
  have hg_meas : Measurable
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
        g_ker p.1 p.2.1 p.2.2) := by
    have hset : MeasurableSet
        {p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ | p.2.2 ≤ p.1} :=
      isClosed_le (continuous_snd.comp continuous_snd) continuous_fst |>.measurableSet
    exact Measurable.ite hset
      (ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable) measurable_const
  have hpt_t : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → ∀ q,
      ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2) ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioc 0 T, g_ker t q s := fun {t} ht q ↦ by
    dsimp only [guoDuhamelKernelProj]
    rw [Set.projIcc_of_mem hT ht]
    have hle := duhamelKernel_sq_pointwise_le hγ₀ hγ₁ b hc hG_cont ht q.1 q.2 (hν_pos q.2)
    have hν_ne : ν q.2 ≠ 0 := (hν_pos q.2).ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hmul : ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2 ≤
        c⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
          (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2 := by
      calc ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2
          ≤ ν q.2 * ((c * ν q.2)⁻¹ *
              ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
                (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hle (hν_pos q.2).le
        _ = (ν q.2 * (c * ν q.2)⁻¹) * ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
              (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2 := by ring
        _ = c⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
              (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2 := by
            congr 1; field_simp
    have harg : Continuous (fun s : ℝ ↦ (s, (q.1 - toUnitAddTorus ((t - s) • q.2), q.2))) :=
      continuous_id.prodMk ((continuous_const.sub (continuous_toUnitAddTorus.comp
        ((continuous_const.sub continuous_id).smul continuous_const))).prodMk continuous_const)
    have hcont_s : Continuous (fun s : ℝ ↦ Real.exp (-c * (t - s) * ν q.2) *
        (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2) :=
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        continuous_const)).mul ((hG'_cont.comp harg).pow 2)
    have hint_s : IntegrableOn (fun s ↦ Real.exp (-c * (t - s) * ν q.2) *
        (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2) (Set.Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (hcont_s.intervalIntegrable 0 t)
    have heq_int : (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
          (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2) =
        ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s) * ν q.2) *
          (phaseShiftFlow (t - s) (G' s) q.1 q.2) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      dsimp only [G']
      rw [guoProjIccExt_eq_of_mem hT G ⟨hs.1, hs.2.trans ht.2⟩]
    have heq_enn :
        ENNReal.ofReal (c⁻¹ * ∫ s in (0 : ℝ)..t,
          Real.exp (-c * (t - s) * ν q.2) * (phaseShiftFlow (t - s) (G s) q.1 q.2) ^ 2) =
        ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioc 0 T, g_ker t q s := by
      rw [heq_int, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), intervalIntegral.integral_of_le ht.1,
        ofReal_integral_eq_lintegral_ofReal hint_s
          (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      congr 1
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      congr 1
      ext s
      by_cases hst : s ≤ t
      · by_cases hs0 : 0 < s
        · have hsT : s ≤ T := hst.trans ht.2
          simp [Set.indicator_of_mem, hs0, hst, hsT, g_ker]
        · simp [Set.indicator_of_notMem, hs0]
      · have hs_not_t : s ∉ Set.Ioc 0 t := fun hs ↦ hst hs.2
        by_cases hsT : s ∈ Set.Ioc 0 T
        · simp [Set.indicator_of_mem hsT, g_ker, hst]
        · simp [Set.indicator_of_notMem hs_not_t, Set.indicator_of_notMem hsT]
    exact (ENNReal.ofReal_le_ofReal hmul).trans_eq heq_enn
  let H : ℝ → ℝ → (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun s t q ↦
      ENNReal.ofReal (Real.exp (-c * (t - s) * ν q.2) * (G' s q.1 q.2) ^ 2)
  have hH_meas : Measurable
      (fun p : ℝ × ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        H p.1 p.2.1 p.2.2) := by
    have hexp : Continuous
        (fun p : ℝ × ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          Real.exp (-c * (p.2.1 - p.1) * ν p.2.2.2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul ((continuous_fst.comp continuous_snd).sub continuous_fst)).mul
          (hν_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    have hGc : Continuous
        (fun p : ℝ × ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          G' p.1 p.2.2.1 p.2.2.2) :=
      hG'_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact ENNReal.continuous_ofReal.measurable.comp (hexp.mul (hGc.pow 2)).measurable
  have hstep1 : (∫⁻ t in Set.Ioc 0 T,
        ∫⁻ q, ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2)
          ∂(volume.prod volume)) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ t in Set.Ioc 0 T,
        ∫⁻ q, (∫⁻ s in Set.Ioc 0 T, g_ker t q s) ∂(volume.prod volume) := by
    calc (∫⁻ t in Set.Ioc 0 T,
            ∫⁻ q, ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2)
              ∂(volume.prod volume))
        ≤ ∫⁻ t in Set.Ioc 0 T,
            ENNReal.ofReal c⁻¹ * ∫⁻ q, (∫⁻ s in Set.Ioc 0 T, g_ker t q s)
              ∂(volume.prod volume) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          calc (∫⁻ q, ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2)
                  ∂(volume.prod volume))
              ≤ ∫⁻ q, ENNReal.ofReal c⁻¹ * (∫⁻ s in Set.Ioc 0 T, g_ker t q s)
                  ∂(volume.prod volume) :=
                lintegral_mono fun q ↦ hpt_t ⟨ht.1.le, ht.2⟩ q
            _ = ENNReal.ofReal c⁻¹ * ∫⁻ q, (∫⁻ s in Set.Ioc 0 T, g_ker t q s)
                  ∂(volume.prod volume) :=
                lintegral_const_mul' (ENNReal.ofReal c⁻¹) _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ t in Set.Ioc 0 T,
            ∫⁻ q, (∫⁻ s in Set.Ioc 0 T, g_ker t q s) ∂(volume.prod volume) :=
          lintegral_const_mul' (ENNReal.ofReal c⁻¹) _ ENNReal.ofReal_ne_top
  have hstep2 : (∫⁻ t in Set.Ioc 0 T,
        ∫⁻ q, (∫⁻ s in Set.Ioc 0 T, g_ker t q s) ∂(volume.prod volume)) =
      ∫⁻ s in Set.Ioc 0 T, ∫⁻ t in Set.Ioc s T,
        ∫⁻ q, H s t q ∂(volume.prod volume) := by
    have hswap_qs : ∀ t : ℝ,
        (∫⁻ q, (∫⁻ s in Set.Ioc 0 T, g_ker t q s) ∂(volume.prod volume)) =
        ∫⁻ s in Set.Ioc 0 T, ∫⁻ q, g_ker t q s ∂(volume.prod volume) := fun t ↦
      lintegral_lintegral_swap
        (hg_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hswap_qs]
    let g' : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
      if s ≤ t then ∫⁻ q, H s t q ∂(volume.prod volume) else 0
    have hinner_eq : ∀ t s : ℝ,
        (∫⁻ q, g_ker t q s ∂(volume.prod volume)) = g' t s := fun t s ↦ by
      by_cases hst : s ≤ t
      · simp only [g', hst, ↓reduceIte]
        let f_st : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun y w ↦
          Real.exp (-c * (t - s) * ν w) * (G' s y w) ^ 2
        have hf_cont : Continuous (Function.uncurry f_st) := by
          have hexp : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              Real.exp (-c * (t - s) * ν q.2)) :=
            Real.continuous_exp.comp (continuous_const.mul (hν_cont.comp continuous_snd))
          have hGc : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              G' s q.1 q.2) :=
            hG'_cont.comp (continuous_const.prodMk continuous_id)
          exact hexp.mul (hGc.pow 2)
        have hf_nn : ∀ y w, 0 ≤ f_st y w := fun y w ↦
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        have heq_g : (fun q ↦ g_ker t q s) =
            fun q ↦ ENNReal.ofReal (phaseShiftFlow (t - s) f_st q.1 q.2) := by
          ext q
          simp only [g_ker, hst, ↓reduceIte]
          rfl
        have heq_H : (fun q ↦ H s t q) = fun q ↦ ENNReal.ofReal (f_st q.1 q.2) := by
          ext q; rfl
        rw [heq_g, heq_H]
        exact lintegral_ofReal_phaseShiftFlow (t - s) hf_cont hf_nn
      · simp [g_ker, g', hst]
    simp_rw [hinner_eq]
    have hg'_meas : Measurable (Function.uncurry g') := by
      have hH_lint : Measurable (fun p : ℝ × ℝ ↦
          ∫⁻ q, H p.2 p.1 q ∂(volume.prod volume)) := by
        have hm : Measurable (fun p : (ℝ × ℝ) ×
            (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ H p.1.2 p.1.1 p.2) :=
          hH_meas.comp ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        exact hm.lintegral_prod_right'
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      exact Measurable.ite hset hH_lint measurable_const
    rw [lintegral_lintegral_swap hg'_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hIcc_eq : (∫⁻ t in Set.Ioc 0 T, g' t s) = ∫⁻ t in Set.Icc s T, ∫⁻ q, H s t q
        ∂(volume.prod volume) := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc]
      congr 1
      ext t
      by_cases hst : s ≤ t
      · by_cases htT : t ≤ T
        · have ht0 : 0 < t := lt_of_lt_of_le hs.1 hst
          simp [Set.indicator_of_mem, ht0, htT, hst, g']
        · simp [Set.indicator_of_notMem, htT]
      · have ht_not : t ∉ Set.Icc s T := fun h ↦ hst h.1
        by_cases htIoc : t ∈ Set.Ioc 0 T
        · simp [Set.indicator_of_mem htIoc, g', hst]
        · simp [Set.indicator_of_notMem htIoc, Set.indicator_of_notMem ht_not]
    rw [hIcc_eq]
    exact setLIntegral_congr Ioc_ae_eq_Icc.symm
  have hstep3 : (∫⁻ s in Set.Ioc 0 T, ∫⁻ t in Set.Ioc s T,
        ∫⁻ q, H s t q ∂(volume.prod volume)) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioc 0 T,
        ENNReal.ofReal (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal c⁻¹) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hG_nuInv] with s hs hs_int
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    have hs_swap : (∫⁻ t in Set.Ioc s T, ∫⁻ q, H s t q ∂(volume.prod volume)) =
        ∫⁻ q, (∫⁻ t in Set.Ioc s T, H s t q) ∂(volume.prod volume) := by
      refine (lintegral_lintegral_swap ?_).symm
      exact (hH_meas.comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).aemeasurable
    rw [hs_swap]
    have hq_bd : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫⁻ t in Set.Ioc s T, H s t q) ≤
          ENNReal.ofReal c⁻¹ *
            ENNReal.ofReal ((ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := fun q ↦ by
      have hfac : ∀ t : ℝ, H s t q =
          ENNReal.ofReal ((G' s q.1 q.2) ^ 2) *
            ENNReal.ofReal (Real.exp (-(c * ν q.2) * (t - s))) := fun t ↦ by
        dsimp only [H]
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm ((G' s q.1 q.2) ^ 2)]
        congr 1
        ring_nf
      simp_rw [hfac]
      rw [lintegral_const_mul' (ENNReal.ofReal ((G' s q.1 q.2) ^ 2)) _ ENNReal.ofReal_ne_top]
      have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-(c * ν q.2) * (t - s))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * ν q.2) * (t - s)))
          (Set.Ioc s T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp
          (hcont_exp.intervalIntegrable s T)
      have hle_exp : (∫⁻ t in Set.Ioc s T,
            ENNReal.ofReal (Real.exp (-(c * ν q.2) * (t - s)))) ≤
          ENNReal.ofReal (1 / (c * ν q.2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
            (.of_forall fun _ ↦ (Real.exp_pos _).le),
          ← intervalIntegral.integral_of_le hs.2]
        exact ENNReal.ofReal_le_ofReal
          (intervalIntegral_exp_neg_sub_left_le (mul_pos hc (hν_pos q.2)) hs.2)
      have hGs_eq : G' s q.1 q.2 = G s q.1 q.2 := by
        dsimp only [G']
        rw [guoProjIccExt_eq_of_mem hT G hsT]
      calc ENNReal.ofReal ((G' s q.1 q.2) ^ 2) *
            ∫⁻ t in Set.Ioc s T, ENNReal.ofReal (Real.exp (-(c * ν q.2) * (t - s)))
          ≤ ENNReal.ofReal ((G' s q.1 q.2) ^ 2) * ENNReal.ofReal (1 / (c * ν q.2)) :=
            mul_le_mul_of_nonneg_left hle_exp zero_le
        _ = ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
            rw [hGs_eq, ← ENNReal.ofReal_mul (sq_nonneg _),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
            congr 1
            rw [one_div, mul_inv]
            ring
    calc (∫⁻ q, (∫⁻ t in Set.Ioc s T, H s t q) ∂(volume.prod volume))
        ≤ ∫⁻ q, ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((ν q.2)⁻¹ * (G s q.1 q.2) ^ 2)
            ∂(volume.prod volume) := lintegral_mono hq_bd
      _ = ENNReal.ofReal c⁻¹ *
            ∫⁻ q, ENNReal.ofReal ((ν q.2)⁻¹ * (G s q.1 q.2) ^ 2)
              ∂(volume.prod volume) :=
          lintegral_const_mul' (ENNReal.ofReal c⁻¹) _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal c⁻¹ * ENNReal.ofReal
            (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
          congr 1
          exact (ofReal_integral_eq_lintegral_ofReal hs_int (.of_forall fun q ↦
            mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))).symm
  have htime_eq : (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
    have hnn_s : ∀ s, 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2 := fun s ↦
      integral_nonneg fun q ↦ mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _)
    rw [intervalIntegral.integral_of_le hT,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hG_time)
        (.of_forall hnn_s)]
  calc (∫⁻ t in Set.Ioc 0 T,
          ∫⁻ q, ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2)
            ∂(volume.prod volume))
      ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioc 0 T,
          ENNReal.ofReal (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans_le hstep3) zero_le)
    _ = ENNReal.ofReal (1 / c ^ 2) * ENNReal.ofReal (∫ s in (0 : ℝ)..T,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
        rw [htime_eq, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
        congr 2
        ring
    _ = ENNReal.ofReal ((1 / c ^ 2) * ∫ s in (0 : ℝ)..T,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity)]

lemma duhamelKernel_est_ae (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2)
        (volume.prod volume)) ∧
    IntervalIntegrable (fun t ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2)
      volume 0 T ∧
    (∫ t in (0 : ℝ)..T, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) ≤
      (1 / c ^ 2) * ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 := by
  let ν : EuclideanSpace ℝ (Fin d) → ℝ := guoCollisionFreq d γ b
  have hν_pos : ∀ v, 0 < ν v := guoCollisionFreq_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous ν := (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hK_cont := continuous_guoDuhamelKernelProj hγ₀ hγ₁ b c hT hG_cont
  have hK_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → ∀ q,
      guoDuhamelKernelProj γ b c T hT G t q = guoDuhamelKernel d γ b c G t q.1 q.2 :=
    fun ht q ↦ by
      dsimp only [guoDuhamelKernelProj]
      rw [Set.projIcc_of_mem hT ht]
  let F_enn : ℝ → ℝ≥0∞ := fun t ↦
    ∫⁻ q, ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2)
      ∂(volume.prod volume)
  have hF_meas : Measurable F_enn := by
    have hm_integrand : Measurable
        (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          ENNReal.ofReal (ν p.2.2 * (guoDuhamelKernelProj γ b c T hT G p.1 p.2) ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (((hν_cont.comp (continuous_snd.comp continuous_snd)).mul (hK_cont.pow 2)).measurable)
    exact hm_integrand.lintegral_prod_right'
  have htriple :=
    duhamelKernel_triple_lintegral_le hd hγ₀ hγ₁ hb hT hc hG_cont hG_nuInv hG_time
  have hF_lt_top : (∫⁻ t in Set.Ioc 0 T, F_enn t) < ⊤ :=
    lt_of_le_of_lt htriple ENNReal.ofReal_lt_top
  have hF_ae_lt : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), F_enn t < ⊤ :=
    ae_lt_top hF_meas hF_lt_top.ne
  have hInt_of_lt : ∀ {f : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ},
      AEStronglyMeasurable f (volume.prod volume) → (∀ q, 0 ≤ f q) →
      (∫⁻ q, ENNReal.ofReal (f q) ∂(volume.prod volume)) < ⊤ →
      Integrable f (volume.prod volume) := fun hm hnn hlt ↦
    ⟨hm, (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).mpr hlt⟩
  have hae_int : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hF_ae_lt] with t ht hlt
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have heq_f : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) =
        fun q ↦ ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2 := by
      ext q; rw [hK_eq htIcc q]
    have hm_t : AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (volume.prod volume) := by
      rw [heq_f]
      exact ((hν_cont.comp continuous_snd).mul
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).pow 2)).aestronglyMeasurable
    have hlt_f : (∫⁻ q, ENNReal.ofReal
        (ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) ∂(volume.prod volume)) < ⊤ := by
      have heq_enn :
          (fun q ↦ ENNReal.ofReal (ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2)) =
          fun q ↦ ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2) := by
        ext q; rw [hK_eq htIcc q]
      rw [heq_enn]
      exact hlt
    exact hInt_of_lt hm_t (fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _)) hlt_f
  have htoReal_int : IntegrableOn (fun t ↦ (F_enn t).toReal) (Set.Ioc 0 T) volume := by
    refine ⟨hF_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hF_lt_top
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hcongr_ae : (fun t ↦ (F_enn t).toReal) =ᵐ[volume.restrict (Set.Ioc 0 T)]
      fun t ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hF_ae_lt, hae_int] with t ht _ hint_t
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have heq_t : F_enn t = ENNReal.ofReal
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) := by
      have heq_q : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (ν q.2 * (guoDuhamelKernelProj γ b c T hT G t q) ^ 2)) =
          fun q ↦ ENNReal.ofReal (ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) := by
        ext q; rw [hK_eq htIcc q]
      dsimp only [F_enn]
      rw [heq_q]
      exact (ofReal_integral_eq_lintegral_ofReal hint_t (.of_forall fun q ↦
        mul_nonneg (hν_pos q.2).le (sq_nonneg _))).symm
    rw [heq_t, ENNReal.toReal_ofReal]
    exact integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _)
  have hIoc_int : IntegrableOn (fun t ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) (Set.Ioc 0 T) volume :=
    htoReal_int.congr hcongr_ae
  have hii : IntervalIntegrable (fun t ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hIoc_int
  refine ⟨hae_int, hii, ?_⟩
  rw [intervalIntegral.integral_of_le hT, ← integral_congr_ae hcongr_ae]
  have hLHS_eq : (∫ t in Set.Ioc 0 T, (F_enn t).toReal) =
      (∫⁻ t in Set.Ioc 0 T, F_enn t).toReal := by
    have hnn_F : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), 0 ≤ (F_enn t).toReal :=
      .of_forall fun _ ↦ ENNReal.toReal_nonneg
    have h_ofReal : (∫⁻ t in Set.Ioc 0 T, F_enn t) =
        ENNReal.ofReal (∫ t in Set.Ioc 0 T, (F_enn t).toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal htoReal_int hnn_F]
      refine lintegral_congr_ae ?_
      filter_upwards [hF_ae_lt] with t ht
      exact (ENNReal.ofReal_toReal ht.ne).symm
    rw [h_ofReal, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  rw [hLHS_eq]
  have hRHS_nn : 0 ≤ (1 / c ^ 2) * ∫ s in (0 : ℝ)..T,
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2 := by
    have hnn_s : ∀ s, 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2 := fun s ↦
      integral_nonneg fun q ↦ mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _)
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun s _ ↦ hnn_s s)
  calc (∫⁻ t in Set.Ioc 0 T, F_enn t).toReal
      ≤ (ENNReal.ofReal ((1 / c ^ 2) * ∫ s in (0 : ℝ)..T,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top htriple
    _ = (1 / c ^ 2) * ∫ s in (0 : ℝ)..T,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (ν q.2)⁻¹ * (G s q.1 q.2) ^ 2 := ENNReal.toReal_ofReal hRHS_nn

lemma duhamelKernel_est (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2)
        (volume.prod volume)) ∧
    IntervalIntegrable (fun t ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2)
      volume 0 T ∧
    (∫ t in (0 : ℝ)..T, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (guoDuhamelKernel d γ b c G t q.1 q.2) ^ 2) ≤
      (1 / c ^ 2) * ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 :=
  duhamelKernel_est_ae hd hγ₀ hγ₁ hb hT hc hG_cont
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hG_nuInv s ⟨hs.1.le, hs.2⟩)
    hG_time

lemma duhamel_nuInv_est_ae (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoDuhamel d γ b G t q.1 q.2) ^ 2)
        (volume.prod volume)) ∧
    IntervalIntegrable (fun t ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoDuhamel d γ b G t q.1 q.2) ^ 2)
      volume 0 T ∧
    (∫ t in (0 : ℝ)..T, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (guoDuhamel d γ b G t q.1 q.2) ^ 2) ≤
      ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 := by
  have heq : ∀ t : ℝ, (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (guoDuhamel d γ b G t q.1 q.2) ^ 2) =
      fun q ↦ guoCollisionFreq d γ b q.2 * (guoDuhamelKernel d γ b 1 G t q.1 q.2) ^ 2 := by
    intro t; ext q; rw [guoDuhamel_eq_guoDuhamelKernel_one]
  simp_rw [heq]
  simpa using duhamelKernel_est_ae hd hγ₀ hγ₁ hb hT one_pos hG_cont hG_nuInv hG_time

lemma duhamel_nuInv_est (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hG_nuInv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) (volume.prod volume))
    (hG_time : IntervalIntegrable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2) volume 0 T) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoDuhamel d γ b G t q.1 q.2) ^ 2)
        (volume.prod volume)) ∧
    IntervalIntegrable (fun t ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoDuhamel d γ b G t q.1 q.2) ^ 2)
      volume 0 T ∧
    (∫ t in (0 : ℝ)..T, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (guoDuhamel d γ b G t q.1 q.2) ^ 2) ≤
      ∫ s in (0 : ℝ)..T,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (G s q.1 q.2) ^ 2 :=
  duhamel_nuInv_est_ae hd hγ₀ hγ₁ hb hT hG_cont
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hG_nuInv s ⟨hs.1.le, hs.2⟩)
    hG_time

end InhomogeneousDuhamelEstimates

end MeasureTheory
