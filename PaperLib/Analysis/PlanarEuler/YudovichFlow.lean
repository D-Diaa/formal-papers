/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PlanarEuler.FlowTubeTopology
public import PaperLib.Analysis.PlanarEuler.YudovichUniqueness

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Yudovich Flow Existence and Odd Half-Disk Symmetries on the Tangent Unit Disk

Global existence via Marchioro–Pulvirenti Picard iteration, interior/boundary invariance, vertical
reflection equivariance, half-disk flow structure, vorticity positivity and sublevel-set area
preservation, and non-vacuity witnesses for 2D incompressible Euler vorticity flows on
`diskUnit = Metric.ball Complex.I 1`.

Core predicates, the classical-to-Lagrangian PDE bridge, and global Yudovich uniqueness are
publicly re-exported from `PaperLib.Analysis.PlanarEuler.YudovichUniqueness`.

## Main declarations

* `PlanarEuler.exists_yudovichDiskFlow_of_bounded`, `PlanarEuler.exists_yudovichDiskFlow`: global
  existence of the Lagrangian Yudovich flow via Marchioro–Pulvirenti Picard iteration.
* `PlanarEuler.IsYudovichDiskFlow.mem_sphere`, `PlanarEuler.IsYudovichDiskFlow.mem_diskUnit`:
  boundary and interior disk invariance of any Yudovich flow.
* `PlanarEuler.IsYudovichDiskFlow.reflectVert_comm`,
  `PlanarEuler.IsYudovichDiskFlow.vorticity_reflectVert`,
  `PlanarEuler.IsYudovichDiskFlow.vorticity_axis_eq_zero`,
  `PlanarEuler.IsYudovichDiskFlow.re_eq_zero`, `PlanarEuler.IsYudovichDiskFlow.map_zero`,
  `PlanarEuler.IsYudovichDiskFlow.re_pos_iff`,
  `PlanarEuler.IsYudovichDiskFlow.mapsTo_diskUnitRight`,
  `PlanarEuler.IsYudovichDiskFlow.isHalfDiskFlow`,
  `PlanarEuler.IsYudovichDiskFlow.vorticity_nonneg_of_nonneg`,
  `PlanarEuler.IsYudovichDiskFlow.volume_sublevel_diskUnitRight`: oddness, axis/origin/half-disk
  invariance, `PlanarEuler.IsHalfDiskFlow` structure, and area-preserving transport.
* `PlanarEuler.IsClassicalDiskEulerVorticity.vorticity_reflectVert`,
  `PlanarEuler.IsClassicalDiskEulerVorticity.axis_eq_zero`,
  `PlanarEuler.IsClassicalDiskEulerVorticity.nonneg_diskUnitRight`,
  `PlanarEuler.IsClassicalDiskEulerVorticity.volume_sublevel_diskUnitRight`,
  `PlanarEuler.IsClassicalDiskEulerVorticity.exists_halfDiskFlow`: odd classical Euler corollaries.
* `PlanarEuler.isClassicalDiskEulerVorticity_zero`,
  `PlanarEuler.not_isClassicalDiskEulerVorticity_time`, `PlanarEuler.isYudovichDiskFlow_zero`,
  `PlanarEuler.not_isYudovichDiskFlow_const_zero`,
  `PlanarEuler.exists_nontrivial_yudovichDiskFlow`: positive, negative, and active witnesses.
-/

@[expose] public section

noncomputable section

namespace PlanarEuler

open Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Pointwise Real Topology

/-! ### 1. Global existence via Marchioro–Pulvirenti Picard iteration -/

private def IsPicardFlow (Φ : ℝ → ℝ → ℂ → ℂ) : Prop :=
  (∀ s t, MapsTo (Φ s t) diskUnitClosed diskUnitClosed) ∧
  (∀ s, ∀ x ∈ diskUnitClosed, Φ s s x = x) ∧
  (∀ t₁ t₂ t₃, ∀ x ∈ diskUnitClosed, Φ t₂ t₃ (Φ t₁ t₂ x) = Φ t₁ t₃ x) ∧
  ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ Φ p.1.1 p.1.2 p.2) ((univ ×ˢ univ) ×ˢ diskUnitClosed) ∧
  (∀ s t, MeasurePreserving (Φ s t) (volume.restrict diskUnit) (volume.restrict diskUnit))

private lemma IsPicardFlow.inv_zero {Φ : ℝ → ℝ → ℂ → ℂ} (hΦ : IsPicardFlow Φ) (t : ℝ)
    {z : ℂ} (hz : z ∈ diskUnit) : Φ t 0 (Φ 0 t z) = z := by
  rw [hΦ.2.2.1 0 t 0 z (diskUnit_subset_diskUnitClosed hz),
    hΦ.2.1 0 z (diskUnit_subset_diskUnitClosed hz)]

private lemma exists_yudovichDiskFlow_of_bounded_aux {ω₀ : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω₀) (hωb : ∀ y, |ω₀ y| ≤ M) :
    ∃ Φ : ℝ → ℝ → ℂ → ℂ, IsYudovichDiskFlow ω₀ Φ ∧
      (∀ s t, MapsTo (Φ s t) diskUnitClosed diskUnitClosed) ∧
      (∀ s t, MapsTo (Φ s t) diskUnit diskUnit) ∧
      (∀ s t, MapsTo (Φ s t) (sphere Complex.I 1) (sphere Complex.I 1)) ∧
      ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ Φ p.1.1 p.1.2 p.2) ((univ ×ˢ univ) ×ˢ diskUnitClosed) ∧
      (∀ s t, MeasurePreserving (Φ s t) (volume.restrict diskUnit) (volume.restrict diskUnit)) ∧
      (∀ t₁ t₂ t₃, ∀ x ∈ diskUnitClosed, Φ t₂ t₃ (Φ t₁ t₂ x) = Φ t₁ t₃ x) := by
  classical
  let vel : (ℝ → ℝ → ℂ → ℂ) → ℝ → ℂ → ℂ := fun Ψ t x ↦ diskBiotSavart (fun y ↦ ω₀ (Ψ t 0 y)) x
  have hvel_props (Ψ : ℝ → ℝ → ℂ → ℂ) (hΨ : IsPicardFlow Ψ) :
      ContinuousOn (uncurry (vel Ψ)) (univ ×ˢ closedBall Complex.I 1) ∧
      (∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall Complex.I 1,
        ∀ y ∈ closedBall Complex.I 1, ‖vel Ψ t x - vel Ψ t y‖ ≤ L * logLipModulus ‖x - y‖) ∧
      (∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (vel Ψ t y) (y - Complex.I) = 0) :=
    ⟨diskUnitClosed_def ▸ continuousOn_lagrangian_velocity hM hωm hωb isClosed_univ
        (fun t _ ↦ hΨ.1 0 t) (fun t _ ↦ hΨ.2.2.2.2 0 t) (fun t _ ↦ hΨ.2.2.2.2 t 0)
        (fun t _ _ hz ↦ hΨ.inv_zero t hz)
        (hΨ.2.2.2.1.comp ((continuous_const.prodMk continuous_fst).prodMk
          continuous_snd).continuousOn fun _ hp ↦ ⟨⟨mem_univ _, mem_univ _⟩, hp.2⟩),
      fun _ _ ↦ ⟨64 * M, by positivity, fun t _ _ hx _ hy ↦
        diskBiotSavart_logLip_bound hM (hωm.comp (hΨ.2.2.2.2 t 0).measurable)
          (fun _ _ ↦ hωb _) hx hy⟩,
      fun t _ hy ↦ inner_diskBiotSavart_boundary (hωm.comp (hΨ.2.2.2.2 t 0).measurable)
        (fun _ _ ↦ hωb _) hy⟩
  let step : {Ψ // IsPicardFlow Ψ} → {Ψ // IsPicardFlow Ψ} := fun ⟨Ψ, hΨ⟩ ↦
    let hp := hvel_props Ψ hΨ
    ⟨osgoodBallFlow zero_lt_one hp.1 hp.2.1 hp.2.2,
      fun s t _ hx ↦ diskUnitClosed_def.symm ▸
        osgoodBallFlow_mem_closedBall zero_lt_one hp.1 hp.2.1 hp.2.2 s t (diskUnitClosed_def ▸ hx),
      fun s x _ ↦ osgoodBallFlow_self zero_lt_one hp.1 hp.2.1 hp.2.2 s x,
      fun t₁ t₂ t₃ _ hx ↦
        osgoodBallFlow_comp zero_lt_one hp.1 hp.2.1 hp.2.2 t₁ t₂ t₃ (diskUnitClosed_def ▸ hx),
      diskUnitClosed_def.symm ▸ continuousOn_osgoodBallFlow zero_lt_one hp.1 hp.2.1 hp.2.2,
      fun s t ↦ by
        have heq : diskBiotSavart = PaperLib.Analysis.PlanarEuler.ballBiotSavart Complex.I 1 := by
          ext ω' x
          simp [diskBiotSavart_def, diskUnit_def, PaperLib.Analysis.PlanarEuler.ballBiotSavart_def,
            diskBiotSavartKernel_def, PaperLib.Analysis.PlanarEuler.ballBiotSavartKernel_def]
        suffices ∀ (v : ℝ → ℂ → ℂ) (hvc : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
            (hvl : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall Complex.I 1,
              ∀ y ∈ closedBall Complex.I 1, ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
            (hvt : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 →
              inner ℝ (v t y) (y - Complex.I) = 0),
            v = (fun t x ↦ PaperLib.Analysis.PlanarEuler.ballBiotSavart Complex.I 1
              (fun y ↦ ω₀ (Ψ t 0 y)) x) →
            MeasurePreserving (osgoodBallFlow zero_lt_one hvc hvl hvt s t)
              (volume.restrict diskUnit) (volume.restrict diskUnit) from
          this _ hp.1 hp.2.1 hp.2.2 (by ext t x; exact congr_fun (congr_fun heq _) x)
        rintro v hvc hvl hvt rfl
        simpa only [diskUnit_def] using
          PaperLib.Analysis.PlanarEuler.measurePreserving_osgoodBallFlow_ballBiotSavart zero_lt_one
            (fun τ ↦ (hωm.comp (hΨ.2.2.2.2 τ 0).measurable).aestronglyMeasurable)
            (fun _ _ ↦ ⟨M, hM, fun _ _ ↦ Eventually.of_forall fun _ ↦ hωb _⟩)
            hvc hvl hvt s t⟩
  let seq : ℕ → {Ψ // IsPicardFlow Ψ} := Nat.rec
    ⟨fun _ _ x ↦ x, fun _ _ _ hx ↦ hx, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
      continuousOn_snd, fun _ _ ↦ MeasurePreserving.id _⟩ (fun _ cur ↦ step cur)
  let Φn : ℕ → ℝ → ℝ → ℂ → ℂ := fun n ↦ (seq n).1
  have hΦn : ∀ n, IsPicardFlow (Φn n) := fun n ↦ (seq n).2
  have hΦn_d : ∀ n s t, ∀ x ∈ diskUnitClosed,
      HasDerivAt (fun τ ↦ Φn (n + 1) s τ x) (vel (Φn n) t (Φn (n + 1) s t x)) t :=
    fun n s t _ hx ↦ osgoodBallFlow_hasDerivAt zero_lt_one (hvel_props _ (hΦn n)).1
      (hvel_props _ (hΦn n)).2.1 (hvel_props _ (hΦn n)).2.2 s t (diskUnitClosed_def ▸ hx)
  let dn : ℕ → ℕ → ℝ → ℝ := fun n m t ↦ Real.pi⁻¹ * ∫ x in diskUnit, ‖Φn n 0 t x - Φn m 0 t x‖
  have hdn_nn (n m : ℕ) (t : ℝ) : 0 ≤ dn n m t :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hdn_le2 (n m : ℕ) (t : ℝ) : dn n m t ≤ 2 :=
    avg_diskUnit_le_of_le (integrableOn_norm_sub_diskUnit ((hΦn n).1 0 t) ((hΦn m).1 0 t)
      ((hΦn n).2.2.2.2 0 t).measurable ((hΦn m).2.2.2.2 0 t).measurable) fun _ hx ↦
      norm_sub_le_two_of_mem_diskUnitClosed ((hΦn n).1 0 t (diskUnit_subset_diskUnitClosed hx))
        ((hΦn m).1 0 t (diskUnit_subset_diskUnitClosed hx))
  have hdn_lip (n m : ℕ) (t₁ t₂ : ℝ) : |dn (n + 1) (m + 1) t₁ - dn (n + 1) (m + 1) t₂| ≤
      8 * M * |t₁ - t₂| :=
    abs_avg_flow_diff_sub_le (u₁ := vel (Φn n)) (u₂ := vel (Φn m))
      (Φ₁ := Φn (n + 1) 0) (Φ₂ := Φn (m + 1) 0)
      (fun τ _ _ hw ↦ norm_diskBiotSavart_le hM (hωm.comp ((hΦn n).2.2.2.2 τ 0).measurable)
        (fun _ _ ↦ hωb _) hw)
      (fun τ _ _ hw ↦ norm_diskBiotSavart_le hM (hωm.comp ((hΦn m).2.2.2.2 τ 0).measurable)
        (fun _ _ ↦ hωb _) hw)
      (fun τ _ ↦ (hΦn (n + 1)).1 0 τ) (fun τ _ ↦ (hΦn (m + 1)).1 0 τ)
      (fun x hx τ _ ↦ hΦn_d n 0 τ x hx) (fun x hx τ _ ↦ hΦn_d m 0 τ x hx)
      (integrableOn_norm_sub_diskUnit ((hΦn (n + 1)).1 0 t₁) ((hΦn (m + 1)).1 0 t₁)
        ((hΦn (n + 1)).2.2.2.2 0 t₁).measurable ((hΦn (m + 1)).2.2.2.2 0 t₁).measurable)
      (integrableOn_norm_sub_diskUnit ((hΦn (n + 1)).1 0 t₂) ((hΦn (m + 1)).1 0 t₂)
        ((hΦn (n + 1)).2.2.2.2 0 t₂).measurable ((hΦn (m + 1)).2.2.2.2 0 t₂).measurable)
  let e : ℕ → ℝ → ℝ := fun N t ↦ sSup {r | ∃ n ≥ N, ∃ m ≥ N, r = dn n m t}
  have he_ne (N : ℕ) (t : ℝ) : {r | ∃ n ≥ N, ∃ m ≥ N, r = dn n m t}.Nonempty :=
    ⟨dn N N t, N, le_rfl, N, le_rfl, rfl⟩
  have he_bdd (N : ℕ) (t : ℝ) : BddAbove {r | ∃ n ≥ N, ∃ m ≥ N, r = dn n m t} :=
    ⟨2, by rintro _ ⟨n, -, m, -, rfl⟩; exact hdn_le2 n m t⟩
  have hdn_le_e {N n m : ℕ} (hn : N ≤ n) (hm : N ≤ m) (t : ℝ) : dn n m t ≤ e N t :=
    le_csSup (he_bdd N t) ⟨n, hn, m, hm, rfl⟩
  have he_nn (N : ℕ) (t : ℝ) : 0 ≤ e N t := (hdn_nn N N t).trans (hdn_le_e le_rfl le_rfl t)
  have he_le2 (N : ℕ) (t : ℝ) : e N t ≤ 2 :=
    csSup_le (he_ne N t) (by rintro _ ⟨n, -, m, -, rfl⟩; exact hdn_le2 n m t)
  have he_anti (t : ℝ) : Antitone (fun N ↦ e N t) := fun N₁ N₂ hN ↦
    csSup_le_csSup (he_bdd N₁ t) (he_ne N₂ t) fun _ ⟨n, hn, m, hm, h⟩ ↦
      ⟨n, hN.trans hn, m, hN.trans hm, h⟩
  have he_lip (N : ℕ) (t₁ t₂ : ℝ) : |e (N + 1) t₁ - e (N + 1) t₂| ≤ 8 * M * |t₁ - t₂| := by
    have hside (a b : ℝ) : e (N + 1) a - e (N + 1) b ≤ 8 * M * |a - b| := by
      refine sub_le_iff_le_add.mpr (csSup_le (he_ne (N + 1) a) ?_)
      rintro _ ⟨n, hn, m, hm, rfl⟩
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 1 N) hn)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 1 N) hm)
      linarith [(le_abs_self _).trans (hdn_lip n' m' a b), hdn_le_e hn hm b]
    exact abs_sub_le_iff.mpr ⟨hside t₁ t₂, by rw [abs_sub_comm]; exact hside t₂ t₁⟩
  let eInf : ℝ → ℝ := fun t ↦ ⨅ N, e (N + 1) t
  have he_tend (t : ℝ) : Tendsto (fun N ↦ e (N + 1) t) atTop (𝓝 (eInf t)) :=
    tendsto_atTop_ciInf (fun _ _ h ↦ he_anti t (Nat.add_le_add_right h 1))
      ⟨0, by rintro _ ⟨N, rfl⟩; exact he_nn (N + 1) t⟩
  have heInf_nn (t : ℝ) : 0 ≤ eInf t := le_ciInf fun N ↦ he_nn (N + 1) t
  have heInf_lip (t₁ t₂ : ℝ) : |eInf t₁ - eInf t₂| ≤ 8 * M * |t₁ - t₂| :=
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ((he_tend t₁).sub (he_tend t₂)))
      (Eventually.of_forall fun N ↦ he_lip N t₁ t₂)
  have hstep_e (N : ℕ) (t : ℝ) :
      let d : ℝ := if 0 ≤ t then 1 else -1
      e (N + 2) t ≤ ∫ τ in (0 : ℝ)..|t|, (128 * M) * logLipModulus (e (N + 1) (d * τ)) := by
    intro d; refine csSup_le (he_ne (N + 2) t) ?_; rintro _ ⟨n, hn, m, hm, rfl⟩
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 1 (N + 1)) hn)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 1 (N + 1)) hm)
    have hn' : N + 1 ≤ n' := by omega
    have hm' : N + 1 ≤ m' := by omega
    have hΦc (k : ℕ) : ContinuousOn (fun p : ℝ × ℂ ↦ Φn k 0 p.1 p.2) (univ ×ˢ diskUnitClosed) :=
      (hΦn k).2.2.2.1.comp ((continuous_const.prodMk continuous_fst).prodMk
        continuous_snd).continuousOn fun _ hp ↦ ⟨⟨mem_univ _, mem_univ _⟩, hp.2⟩
    have huc (k : ℕ) : ContinuousOn (uncurry (vel (Φn k))) (univ ×ˢ diskUnitClosed) :=
      diskUnitClosed_def.symm ▸ (hvel_props (Φn k) (hΦn k)).1
    have ⟨hii, h1⟩ := integral_norm_flow_diff_le (u₁ := vel (Φn n')) (u₂ := vel (Φn m'))
      (Φ₁ := Φn (n' + 1) 0) (Φ₂ := Φn (m' + 1) 0) (t := t)
      (fun τ _ _ hw ↦ norm_diskBiotSavart_le hM (hωm.comp ((hΦn n').2.2.2.2 τ 0).measurable)
        (fun _ _ ↦ hωb _) hw)
      (fun τ _ _ hw ↦ norm_diskBiotSavart_le hM (hωm.comp ((hΦn m').2.2.2.2 τ 0).measurable)
        (fun _ _ ↦ hωb _) hw)
      ((hΦn (n' + 1)).2.1 0) ((hΦn (m' + 1)).2.1 0)
      (fun τ _ ↦ (hΦn (n' + 1)).1 0 τ) (fun τ _ ↦ (hΦn (m' + 1)).1 0 τ)
      (fun x hx τ _ ↦ hΦn_d n' 0 τ x hx) (fun x hx τ _ ↦ hΦn_d m' 0 τ x hx)
      ((((hΦc (n' + 1)).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx ↦ ⟨mem_univ _, hx⟩).sub
        ((hΦc (m' + 1)).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx ↦ ⟨mem_univ _, hx⟩)).norm)
      (((huc n').comp (continuousOn_fst.prodMk ((hΦc (n' + 1)).mono
          (Set.prod_mono (subset_univ _) Subset.rfl)))
          fun p hp ↦ ⟨mem_univ _, (hΦn (n' + 1)).1 0 p.1 hp.2⟩).sub
        ((huc m').comp (continuousOn_fst.prodMk ((hΦc (m' + 1)).mono
          (Set.prod_mono (subset_univ _) Subset.rfl)))
          fun p hp ↦ ⟨mem_univ _, (hΦn (m' + 1)).1 0 p.1 hp.2⟩))
    refine h1.trans (intervalIntegral.integral_mono_on (abs_nonneg t) hii
      ((continuous_const.mul (continuous_logLipModulus.comp
        ((continuous_of_lip (by positivity) (he_lip N)).comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _) fun τ _ ↦ ?_)
    have hs := yudovich_L1_step_bound hM hωm hωb
      ((hΦn (n' + 1)).1 0 (d * τ)) ((hΦn (m' + 1)).1 0 (d * τ))
      ((hΦn n').1 0 (d * τ)) ((hΦn m').1 0 (d * τ))
      ((hΦn (n' + 1)).2.2.2.2 0 (d * τ)) ((hΦn (m' + 1)).2.2.2.2 0 (d * τ))
      ((hΦn n').2.2.2.2 0 (d * τ)) ((hΦn m').2.2.2.2 0 (d * τ))
      ((hΦn n').2.2.2.2 (d * τ) 0) ((hΦn m').2.2.2.2 (d * τ) 0)
      (fun _ hz ↦ (hΦn n').inv_zero (d * τ) hz) (fun _ hz ↦ (hΦn m').inv_zero (d * τ) hz)
    have hm1 := monotoneOn_logLipModulus (hdn_nn (n' + 1) (m' + 1) (d * τ)) (he_nn (N + 1) (d * τ))
      (hdn_le_e (Nat.le_succ_of_le hn') (Nat.le_succ_of_le hm') (d * τ))
    have hm2 := monotoneOn_logLipModulus (hdn_nn n' m' (d * τ)) (he_nn (N + 1) (d * τ))
      (hdn_le_e hn' hm' (d * τ))
    nlinarith
  have heInf_eq0 : ∀ t : ℝ, eInf t = 0 := fun t ↦ by
    let d : ℝ := if 0 ≤ t then 1 else -1
    have hle : ∀ r ∈ Icc 0 |t|,
        eInf (d * r) ≤ ∫ τ in (0 : ℝ)..r, (128 * M) * logLipModulus (eInf (d * τ)) := fun r hr ↦ by
      have h_rhs : Tendsto
          (fun N ↦ ∫ τ in (0 : ℝ)..r, (128 * M) * logLipModulus (e (N + 1) (d * τ)))
          atTop (𝓝 (∫ τ in (0 : ℝ)..r, (128 * M) * logLipModulus (eInf (d * τ)))) := by
        simp_rw [intervalIntegral.integral_of_le hr.1]
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) r)) := ⟨by simp [Real.volume_Ioc]⟩
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ 128 * M * logLipModulus 2)
          (fun N ↦ (continuous_const.mul (continuous_logLipModulus.comp
            ((continuous_of_lip (by positivity) (he_lip N)).comp
              (continuous_const.mul continuous_id)))).aestronglyMeasurable)
          (integrable_const _) (fun N ↦ ae_of_all _ fun τ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (logLipModulus_nonneg _))]
            exact mul_le_mul_of_nonneg_left
              (monotoneOn_logLipModulus (he_nn (N + 1) _) zero_le_two (he_le2 (N + 1) _))
              (by positivity))
          (ae_of_all _ fun τ ↦
            (continuous_const.mul continuous_logLipModulus).continuousAt.tendsto.comp
              (he_tend (d * τ)))
      refine le_of_tendsto_of_tendsto ((he_tend (d * r)).comp (tendsto_add_atTop_nat 1)) h_rhs
        (Eventually.of_forall fun N ↦ ?_)
      dsimp only [Function.comp_apply]; have h := hstep_e N (d * r)
      rcases hr.1.eq_or_lt with rfl | hr_pos
      · simp only [mul_zero, abs_zero, intervalIntegral.integral_same] at h ⊢; exact h
      · have hds : (if 0 ≤ d * r then (1 : ℝ) else -1) = d := by
          dsimp only [d]; split_ifs with h1 h2 h3 <;> first | rfl | nlinarith
        have habs : |d * r| = r := by
          rw [abs_mul, abs_of_nonneg hr.1]; dsimp only [d]; split_ifs <;> norm_num
        simpa only [hds, habs] using h
    have h0 := ODE.eq_zero_of_le_integral_mul_osgood isOsgoodModulus_logLipModulus
      ((continuous_of_lip (by positivity) heInf_lip).comp
        (continuous_const.mul continuous_id)).continuousOn
      (fun _ _ ↦ heInf_nn _) continuousOn_const (fun _ _ ↦ by positivity) hle |t|
      ⟨abs_nonneg t, le_rfl⟩
    change eInf (d * |t|) = 0 at h0; rwa [(dirSign_spec t).2.1] at h0
  have he_unif (T : ℝ) :
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (-T) T, dn n m t < ε := fun ε hε ↦ by
    let δ : ℝ := ε / (2 * (8 * M + 1)); have hδ : 0 < δ := by positivity
    obtain ⟨S, hS_fin, hS_cov⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_Icc (a := -T) (b := T)).totallyBounded δ hδ
    have hpt : ∀ s ∈ S, ∃ N : ℕ, ∀ k ≥ N, e (k + 1) s < ε / 2 := fun s _ ↦ by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (heInf_eq0 s ▸ he_tend s)) (ε / 2) (half_pos hε)
      exact ⟨N, fun k hk ↦ by
        have hk' := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (he_nn (k + 1) s)] at hk'⟩
    choose fN hfN using hpt
    let N₀ : ℕ := hS_fin.toFinset.sup (fun s ↦ if h : s ∈ S then fN s h else 0)
    refine ⟨N₀ + 1, fun n hn m hm t ht ↦ ?_⟩
    obtain ⟨s, hsS, hts⟩ := mem_iUnion₂.mp (hS_cov ht)
    have hNle : fN s hsS ≤ N₀ := by
      simpa only [hsS, ↓reduceDIte] using
        Finset.le_sup (f := fun s ↦ if h : s ∈ S then fN s h else 0) (hS_fin.mem_toFinset.mpr hsS)
    have hlt1 : e (N₀ + 1) s < ε / 2 := hfN s hsS N₀ hNle
    have hlip := (le_abs_self _).trans (he_lip N₀ t s)
    have hdt : |t - s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hts
    have hlt2 : 8 * M * |t - s| < ε / 2 := by
      have : 8 * M * |t - s| < (8 * M + 1) * δ :=
        (mul_le_mul_of_nonneg_left hdt.le (by positivity)).trans_lt
          (mul_lt_mul_of_pos_right (by linarith) hδ)
      have heq : (8 * M + 1) * δ = ε / 2 := by
        dsimp only [δ]; field_simp [(by positivity : 8 * M + 1 ≠ 0)]
      linarith
    exact (hdn_le_e hn hm t).trans_lt (by linarith)
  have hvel_cauchy (T : ℝ) : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ t ∈ Icc (-T) T, ∀ x ∈ diskUnitClosed, ‖vel (Φn n) t x - vel (Φn m) t x‖ < ε := fun ε hε ↦ by
    obtain ⟨η, hη, hηs⟩ := exists_delta_lagrangian_sub_lt hM hε
    obtain ⟨N, hN⟩ := he_unif T η hη
    exact ⟨N, fun n hn m hm t ht x hx ↦ hηs hωm hωb ((hΦn n).1 0 t) ((hΦn m).1 0 t)
      ((hΦn n).2.2.2.2 0 t) ((hΦn m).2.2.2.2 0 t) ((hΦn n).2.2.2.2 t 0) ((hΦn m).2.2.2.2 t 0)
      (fun _ hz ↦ (hΦn n).inv_zero t hz) (fun _ hz ↦ (hΦn m).inv_zero t hz)
      (hN n hn m hm t ht).le x hx⟩
  let u : ℝ → ℂ → ℂ := fun t x ↦ limUnder atTop (fun n ↦ vel (Φn n) t x)
  have hu_tend (T : ℝ) :
      TendstoUniformlyOn (fun n (p : ℝ × ℂ) ↦ vel (Φn n) p.1 p.2) (uncurry u) atTop
        (Icc (-T) T ×ˢ closedBall Complex.I 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hvel_cauchy T (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn p hp
    have hcauchy : CauchySeq (fun k ↦ vel (Φn k) p.1 p.2) := Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
      obtain ⟨K, hK⟩ := hvel_cauchy T δ hδ
      exact ⟨K, fun i hi j hj ↦ by
        rw [dist_eq_norm]; exact hK i hi j hj p.1 hp.1 p.2 (diskUnitClosed_def.symm ▸ hp.2)⟩
    exact (le_of_tendsto (hcauchy.tendsto_limUnder.dist tendsto_const_nhds) (by
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [dist_eq_norm]
      exact (hN m hm n hn p.1 hp.1 p.2 (diskUnitClosed_def.symm ▸ hp.2)).le)).trans_lt
      (half_lt_self hε)
  have hu_cont : ContinuousOn (uncurry u) (univ ×ˢ closedBall Complex.I 1) := by
    rw [Metric.continuousOn_iff]; rintro ⟨t₀, x₀⟩ ⟨-, hx₀⟩ ε hε
    let T := |t₀| + 1
    have huc : ContinuousOn (uncurry u) (Icc (-T) T ×ˢ closedBall Complex.I 1) :=
      (hu_tend T).continuousOn (Frequently.of_forall fun n ↦
        (hvel_props (Φn n) (hΦn n)).1.mono (Set.prod_mono (subset_univ _) Subset.rfl))
    obtain ⟨δ, hδ, hδs⟩ := Metric.continuousOn_iff.mp huc (t₀, x₀)
      ⟨⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩, hx₀⟩ ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun p hp hdp ↦ ?_⟩
    have h1 : |p.1 - t₀| < 1 := by
      simpa [Prod.dist_eq, Real.dist_eq] using
        (le_max_left (dist p.1 t₀) (dist p.2 x₀)).trans_lt (hdp.trans_le (min_le_right _ _))
    rw [abs_lt] at h1
    exact hδs p ⟨⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩, hp.2⟩
      (hdp.trans_le (min_le_left _ _))
  have hu_lip_pt (t : ℝ) {x y : ℂ} (hx : x ∈ closedBall Complex.I 1)
      (hy : y ∈ closedBall Complex.I 1) : ‖u t x - u t y‖ ≤ 64 * M * logLipModulus ‖x - y‖ :=
    le_of_tendsto (((hu_tend |t|).tendsto_at (x := (t, x)) ⟨⟨neg_abs_le t, le_abs_self t⟩, hx⟩).sub
      ((hu_tend |t|).tendsto_at (x := (t, y)) ⟨⟨neg_abs_le t, le_abs_self t⟩, hy⟩)).norm
      (Eventually.of_forall fun n ↦ diskBiotSavart_logLip_bound hM
        (hωm.comp ((hΦn n).2.2.2.2 t 0).measurable) (fun _ _ ↦ hωb _) hx hy)
  have hu_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall Complex.I 1,
      ∀ y ∈ closedBall Complex.I 1, ‖u t x - u t y‖ ≤ L * logLipModulus ‖x - y‖ :=
    fun _ _ ↦ ⟨64 * M, by positivity, fun t _ _ hx _ hy ↦ hu_lip_pt t hx hy⟩
  have hu_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (u t y) (y - Complex.I) = 0 := by
    intro t y hy
    have hinner := Tendsto.inner (𝕜 := ℝ) ((hu_tend |t|).tendsto_at (x := (t, y))
      ⟨⟨neg_abs_le t, le_abs_self t⟩, by simp [mem_closedBall, dist_eq_norm, hy]⟩)
      (tendsto_const_nhds (x := y - Complex.I))
    rw [show (fun n ↦ inner ℝ (vel (Φn n) t y) (y - Complex.I)) = fun _ ↦ (0 : ℝ) from
      funext fun n ↦ inner_diskBiotSavart_boundary (hωm.comp ((hΦn n).2.2.2.2 t 0).measurable)
        (fun _ _ ↦ hωb _) hy] at hinner
    exact tendsto_nhds_unique hinner tendsto_const_nhds
  let Φ : ℝ → ℝ → ℂ → ℂ := osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan
  have hΦ_conv (T : ℝ) (hT : 0 ≤ T) :
      TendstoUniformlyOn (fun n (p : (ℝ × ℝ) × ℂ) ↦ Φn (n + 1) p.1.1 p.1.2 p.2)
        (fun p : (ℝ × ℝ) × ℂ ↦ Φ p.1.1 p.1.2 p.2) atTop
        ((Icc (-T) T ×ˢ Icc (-T) T) ×ˢ closedBall Complex.I 1) :=
    tendstoUniformlyOn_osgoodBallFlow (a := -T) (b := T) (by linarith) (by positivity)
      (fun t _ _ hx _ hy ↦ hu_lip_pt t hx hy)
      (fun s _ x _ ↦ osgoodBallFlow_self zero_lt_one hu_cont hu_lip hu_tan s x)
      (fun s _ t _ _ hx ↦ osgoodBallFlow_mem_closedBall zero_lt_one hu_cont hu_lip hu_tan s t hx)
      (fun s _ _ hx t _ ↦ osgoodBallFlow_hasDerivAt zero_lt_one hu_cont hu_lip hu_tan s t hx)
      (fun n s _ x hx ↦ (hΦn (n + 1)).2.1 s x (diskUnitClosed_def.symm ▸ hx))
      (fun n s _ t _ _ hx ↦ diskUnitClosed_def ▸ (hΦn (n + 1)).1 s t (diskUnitClosed_def.symm ▸ hx))
      (fun n s _ x hx t _ ↦ hΦn_d n s t x (diskUnitClosed_def.symm ▸ hx)) (hu_tend T)
  have hΦ_mp (s t : ℝ) :
      MeasurePreserving (Φ s t) (volume.restrict diskUnit) (volume.restrict diskUnit) := by
    let T := max |s| |t|
    have hsT : s ∈ Icc (-T) T := ⟨by linarith [neg_abs_le s, le_max_left |s| |t|],
      (le_abs_self s).trans (le_max_left _ _)⟩
    have htT : t ∈ Icc (-T) T := ⟨by linarith [neg_abs_le t, le_max_right |s| |t|],
      (le_abs_self t).trans (le_max_right _ _)⟩
    have hconv (a b : ℝ) (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) :
        TendstoUniformlyOn (fun n x ↦ Φn (n + 1) a b x) (Φ a b) atTop diskUnitClosed := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (hΦ_conv T (le_trans (abs_nonneg s) (le_max_left _ _))) ε hε] with n hn x hx
      exact hn ((a, b), x) ⟨⟨ha, hb⟩, diskUnitClosed_def ▸ hx⟩
    exact PaperLib.Analysis.PlanarEuler.measurePreserving_of_tendstoUniformlyOn_homeomorph
      (diskUnit_def ▸ isOpen_ball) diskUnit_subset_diskUnitClosed
      (PaperLib.Analysis.PlanarEuler.measurable_osgoodBallFlow
        zero_lt_one hu_cont hu_lip hu_tan s t)
      ((continuousOn_osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan).comp
        (continuousOn_const (c := (s, t)) |>.prodMk continuousOn_id)
        fun _ hx ↦ ⟨⟨mem_univ _, mem_univ _⟩, diskUnitClosed_def ▸ hx⟩)
      ((continuousOn_osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan).comp
        (continuousOn_const (c := (t, s)) |>.prodMk continuousOn_id)
        fun _ hx ↦ ⟨⟨mem_univ _, mem_univ _⟩, diskUnitClosed_def ▸ hx⟩)
      (fun _ hx ↦ diskUnit_def.symm ▸ osgoodBallFlow_mem_ball zero_lt_one hu_cont hu_lip hu_tan
        s t (diskUnit_def ▸ hx))
      (fun _ hx ↦ diskUnit_def.symm ▸ osgoodBallFlow_mem_ball zero_lt_one hu_cont hu_lip hu_tan
        t s (diskUnit_def ▸ hx))
      (fun x hx ↦ by
        dsimp only [Φ, Function.comp_def, id_eq]
        rw [osgoodBallFlow_comp zero_lt_one hu_cont hu_lip hu_tan s t s
          (diskUnitClosed_def ▸ diskUnit_subset_diskUnitClosed hx), osgoodBallFlow_self])
      (fun x hx ↦ by
        dsimp only [Φ, Function.comp_def, id_eq]
        rw [osgoodBallFlow_comp zero_lt_one hu_cont hu_lip hu_tan t s t
          (diskUnitClosed_def ▸ diskUnit_subset_diskUnitClosed hx), osgoodBallFlow_self])
      (fun n ↦ (hΦn (n + 1)).2.2.2.2 s t) (fun n ↦ (hΦn (n + 1)).2.2.2.2 t s)
      (hconv s t hsT htT) (hconv t s htT hsT)
  have hu_eq (t : ℝ) {x : ℂ} (hx : x ∈ diskUnitClosed) :
      u t x = diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) x := by
    refine tendsto_nhds_unique (((hu_tend |t|).tendsto_at (x := (t, x))
      ⟨⟨neg_abs_le t, le_abs_self t⟩, diskUnitClosed_def ▸ hx⟩).comp (tendsto_add_atTop_nat 1)) ?_
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨η, hη, hηs⟩ := exists_delta_lagrangian_sub_lt hM hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hΦ_conv |t| (abs_nonneg t)) η hη)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
    have havg : Real.pi⁻¹ * ∫ z in diskUnit, ‖Φn (n + 1) 0 t z - Φ 0 t z‖ ≤ η :=
      avg_diskUnit_le_of_le (integrableOn_norm_sub_diskUnit ((hΦn (n + 1)).1 0 t)
        (fun _ hy ↦ diskUnitClosed_def.symm ▸ osgoodBallFlow_mem_closedBall zero_lt_one
          hu_cont hu_lip hu_tan 0 t (diskUnitClosed_def ▸ hy))
        ((hΦn (n + 1)).2.2.2.2 0 t).measurable (hΦ_mp 0 t).measurable) fun z hz ↦ by
        have hd := hN n hn ((0, t), z) ⟨⟨⟨by linarith [abs_nonneg t], abs_nonneg t⟩,
          ⟨neg_abs_le t, le_abs_self t⟩⟩, diskUnitClosed_def ▸ diskUnit_subset_diskUnitClosed hz⟩
        rw [dist_comm, dist_eq_norm] at hd; exact hd.le
    exact hηs hωm hωb ((hΦn (n + 1)).1 0 t)
      (fun _ hy ↦ diskUnitClosed_def.symm ▸ osgoodBallFlow_mem_closedBall zero_lt_one
        hu_cont hu_lip hu_tan 0 t (diskUnitClosed_def ▸ hy))
      ((hΦn (n + 1)).2.2.2.2 0 t) (hΦ_mp 0 t) ((hΦn (n + 1)).2.2.2.2 t 0) (hΦ_mp t 0)
      (fun _ hz ↦ (hΦn (n + 1)).inv_zero t hz)
      (fun z hz ↦ by
        dsimp only [Φ]
        rw [osgoodBallFlow_comp zero_lt_one hu_cont hu_lip hu_tan 0 t 0
          (diskUnitClosed_def ▸ diskUnit_subset_diskUnitClosed hz), osgoodBallFlow_self])
      havg x hx
  refine ⟨Φ, ⟨fun s _ t _ _ hx ↦ diskUnitClosed_def.symm ▸
        osgoodBallFlow_mem_closedBall zero_lt_one hu_cont hu_lip hu_tan s t
          (diskUnitClosed_def ▸ hx),
      fun s _ x _ ↦ osgoodBallFlow_self zero_lt_one hu_cont hu_lip hu_tan s x,
      fun s _ t _ x hx ↦ by
        rw [← hu_eq t (diskUnitClosed_def.symm ▸
          osgoodBallFlow_mem_closedBall zero_lt_one hu_cont hu_lip hu_tan s t
            (diskUnitClosed_def ▸ hx))]
        exact osgoodBallFlow_hasDerivAt zero_lt_one hu_cont hu_lip hu_tan s t
          (diskUnitClosed_def ▸ hx),
      (continuousOn_osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan).mono
        (diskUnitClosed_def.symm ▸ Set.prod_mono (Set.prod_mono (subset_univ _) (subset_univ _))
          Subset.rfl),
      fun s _ t _ ↦ hΦ_mp s t⟩,
    fun s t _ hx ↦ diskUnitClosed_def.symm ▸ osgoodBallFlow_mem_closedBall zero_lt_one
      hu_cont hu_lip hu_tan s t (diskUnitClosed_def ▸ hx),
    fun s t _ hx ↦ diskUnit_def.symm ▸ osgoodBallFlow_mem_ball zero_lt_one hu_cont hu_lip hu_tan
      s t (diskUnit_def ▸ hx),
    fun s t _ hx ↦ osgoodBallFlow_mem_sphere zero_lt_one hu_cont hu_lip hu_tan s t hx,
    diskUnitClosed_def.symm ▸ continuousOn_osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan,
    hΦ_mp, fun t₁ t₂ t₃ _ hx ↦ osgoodBallFlow_comp zero_lt_one hu_cont hu_lip hu_tan
      t₁ t₂ t₃ (diskUnitClosed_def ▸ hx)⟩

/-- **Global existence of the Yudovich flow for bounded measurable initial vorticity** on
`diskUnit`. -/
theorem exists_yudovichDiskFlow_of_bounded {ω₀ : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω₀) (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) :
    ∃ Φ : ℝ → ℝ → ℂ → ℂ, IsYudovichDiskFlow ω₀ Φ ∧
      (∀ s t, MapsTo (Φ s t) diskUnit diskUnit) ∧
      (∀ s t, MapsTo (Φ s t) (sphere Complex.I 1) (sphere Complex.I 1)) ∧
      ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ Φ p.1.1 p.1.2 p.2) ((univ ×ˢ univ) ×ˢ diskUnitClosed) ∧
      (∀ s t, MeasurePreserving (Φ s t) (volume.restrict diskUnit) (volume.restrict diskUnit)) := by
  obtain ⟨Φ, h1, -, h2, h3, h4, h5, -⟩ := exists_yudovichDiskFlow_of_bounded_aux hM
    (hωm.indicator measurableSet_diskUnit) (abs_indicator_diskUnit_le hM hωb)
  exact ⟨Φ, isYudovichDiskFlow_indicator_iff.mp h1, h2, h3, h4, h5⟩

/-- **Global existence of the Yudovich flow for continuous initial vorticity** on `diskUnitClosed`,
together with global continuity and transport of the Eulerian vorticity `ω(t, x) = ω₀(Φ t 0 x)`. -/
theorem exists_yudovichDiskFlow {ω₀ : ℂ → ℝ} (hω₀ : ContinuousOn ω₀ diskUnitClosed) :
    ∃ Φ : ℝ → ℝ → ℂ → ℂ, IsYudovichDiskFlow ω₀ Φ ∧
      ContinuousOn (uncurry fun t x ↦ ω₀ (Φ t 0 x)) (univ ×ˢ diskUnitClosed) ∧
      (∃ M ≥ 0, ∀ t x, x ∈ diskUnitClosed → |ω₀ (Φ t 0 x)| ≤ M) ∧
      (∀ t, ∀ x ∈ diskUnit, ω₀ (Φ t 0 (Φ 0 t x)) = ω₀ x) := by
  classical
  obtain ⟨M, hM_bd⟩ :=
    (diskUnitClosed_def.symm ▸ isCompact_closedBall Complex.I 1).exists_bound_of_continuousOn hω₀
  let ω₁ : ℂ → ℝ := diskUnitClosed.piecewise ω₀ (fun _ ↦ 0)
  have hω₁b : ∀ y, |ω₁ y| ≤ max M 0 := fun y ↦ by
    dsimp only [ω₁]; by_cases hy : y ∈ diskUnitClosed
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      exact (Real.norm_eq_abs (ω₀ y) ▸ hM_bd y hy).trans (le_max_left M 0)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy, abs_zero]; exact le_max_right M 0
  obtain ⟨Φ, hΦ₁, hcl, hball, -, hcont, -, hcomp⟩ := exists_yudovichDiskFlow_of_bounded_aux
    (le_max_right M 0)
    (hω₀.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_diskUnitClosed) hω₁b
  refine ⟨Φ, ⟨hΦ₁.1, hΦ₁.2.1, fun s hs t ht x hx ↦ by
      rw [show diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) (Φ s t x) =
          diskBiotSavart (fun y ↦ ω₁ (Φ t 0 y)) (Φ s t x) from
        diskBiotSavart_congr_ae (ae_restrict_of_forall_mem measurableSet_diskUnit fun y hy ↦
          (Set.piecewise_eq_of_mem _ _ _ (diskUnit_subset_diskUnitClosed (hball t 0 hy))).symm) _]
      exact hΦ₁.2.2.1 s hs t ht x hx, hΦ₁.2.2.2.1, hΦ₁.2.2.2.2⟩,
    hω₀.comp (hcont.comp ((continuous_fst.prodMk continuous_const).prodMk
      continuous_snd).continuousOn fun _ hp ↦ ⟨⟨mem_univ _, mem_univ _⟩, hp.2⟩)
      fun p hp ↦ hcl p.1 0 hp.2,
    ⟨max M 0, le_max_right M 0, fun t x hx ↦
      (Real.norm_eq_abs _ ▸ hM_bd _ (hcl t 0 hx)).trans (le_max_left M 0)⟩,
    fun t x hx ↦ by
      rw [hcomp 0 t 0 x (diskUnit_subset_diskUnitClosed hx),
        hΦ₁.2.1 0 le_rfl x (diskUnit_subset_diskUnitClosed hx)]⟩

/-- Boundary invariance of any `IsYudovichDiskFlow` with bounded measurable initial vorticity. -/
theorem IsYudovichDiskFlow.mem_sphere {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {x : ℂ} (hx : x ∈ sphere Complex.I 1) : Φ s t x ∈ sphere Complex.I 1 := by
  obtain ⟨Φ₀, hΦ₀, -, hsph, -, -⟩ := exists_yudovichDiskFlow_of_bounded hM hωm hωb
  rw [yudovich_flow_unique hM hωm hωb hΦ hΦ₀ s hs t ht x
    (diskUnitClosed_def.symm ▸ sphere_subset_closedBall hx)]
  exact hsph s t hx

/-- Interior disk invariance of any `IsYudovichDiskFlow` with bounded measurable initial data. -/
theorem IsYudovichDiskFlow.mem_diskUnit {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {x : ℂ} (hx : x ∈ diskUnit) : Φ s t x ∈ diskUnit := by
  obtain ⟨Φ₀, hΦ₀, hball, -, -, -⟩ := exists_yudovichDiskFlow_of_bounded hM hωm hωb
  rw [yudovich_flow_unique hM hωm hωb hΦ hΦ₀ s hs t ht x (diskUnit_subset_diskUnitClosed hx)]
  exact hball s t hx

/-! ### 2. Oddness, non-negativity, level-set measure preservation, and `IsHalfDiskFlow` -/

private lemma measurePreserving_reflectVert_diskUnit :
    MeasurePreserving reflectVert (volume.restrict diskUnit) (volume.restrict diskUnit) := by
  have hcont : Continuous reflectVert := by
    rw [show reflectVert = fun y ↦ -starRingEnd ℂ y from funext reflectVert_def]
    exact Complex.continuous_conj.neg
  refine ⟨hcont.measurable, ?_⟩
  conv_rhs => rw [← measurePreserving_reflectVert.map_eq]
  rw [Measure.restrict_map hcont.measurable measurableSet_diskUnit,
    show reflectVert ⁻¹' diskUnit = diskUnit by ext y; exact mem_diskUnit_reflectVert]

/-- **Vertical reflection equivariance**: if initial vorticity `ω₀` is odd under `reflectVert`,
then any `IsYudovichDiskFlow` commutes with `reflectVert` on `[0, ∞)² × diskUnitClosed`. -/
theorem IsYudovichDiskFlow.reflectVert_comm {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnitClosed) :
    Φ s t (reflectVert x) = reflectVert (Φ s t x) := by
  let Ψ : ℝ → ℝ → ℂ → ℂ := fun a b z ↦ reflectVert (Φ a b (reflectVert z))
  let L : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap
  have hL : ∀ z, L z = reflectVert z := fun z ↦ (reflectVert_def z).symm
  have href_cont : Continuous reflectVert := (funext hL) ▸ L.continuous
  have hΨ_mp (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : 0 ≤ b) :
      MeasurePreserving (Ψ a b) (volume.restrict diskUnit) (volume.restrict diskUnit) :=
    (measurePreserving_reflectVert_diskUnit.comp (hΦ.2.2.2.2 a ha b hb)).comp
      measurePreserving_reflectVert_diskUnit
  have hΨ : IsYudovichDiskFlow ω₀ Ψ := by
    refine ⟨fun a ha b hb _ hz ↦ mem_diskUnitClosed_reflectVert.mpr
        (hΦ.1 a ha b hb (mem_diskUnitClosed_reflectVert.mpr hz)),
      fun a ha z hz ↦ by
        dsimp only [Ψ]
        rw [hΦ.2.1 a ha _ (mem_diskUnitClosed_reflectVert.mpr hz), reflectVert_reflectVert],
      fun a ha b hb z hz ↦ ?_,
      href_cont.comp_continuousOn (hΦ.2.2.2.1.comp (continuousOn_fst.prodMk
        (href_cont.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _))
        fun p hp ↦ ⟨hp.1, mem_diskUnitClosed_reflectVert.mpr hp.2⟩), hΨ_mp⟩
    have hd : HasDerivAt (fun τ ↦ Ψ a τ z)
        (reflectVert (diskBiotSavart (fun y ↦ ω₀ (Φ b 0 y)) (Φ a b (reflectVert z)))) b := by
      simpa only [Function.comp_def, hL, Ψ] using L.hasFDerivAt.comp_hasDerivAt b
        (hΦ.2.2.1 a ha b hb (reflectVert z) (mem_diskUnitClosed_reflectVert.mpr hz))
    have hvel : reflectVert (diskBiotSavart (fun y ↦ ω₀ (Φ b 0 y)) (Φ a b (reflectVert z))) =
        diskBiotSavart (fun y ↦ ω₀ (Ψ b 0 y)) (Ψ a b z) := by
      rw [diskBiotSavart_comp_eq_indicator (hΦ.2.2.2.2 b hb 0 le_rfl),
        diskBiotSavart_comp_eq_indicator (hΨ_mp b hb 0 le_rfl),
        diskBiotSavart_def, diskBiotSavart_def]
      have hchg : ∫ y in diskUnit,
            ((diskUnit.indicator ω₀ (Ψ b 0 y) : ℝ) : ℂ) * diskBiotSavartKernel (Ψ a b z) y =
          ∫ y in diskUnit, ((diskUnit.indicator ω₀ (Ψ b 0 (reflectVert y)) : ℝ) : ℂ) *
            diskBiotSavartKernel (Ψ a b z) (reflectVert y) := by
        conv_lhs => rw [← measurePreserving_reflectVert_diskUnit.map_eq]
        rw [integral_map measurePreserving_reflectVert_diskUnit.measurable.aemeasurable
          (measurePreserving_reflectVert_diskUnit.map_eq.symm ▸
            (integrableOn_vorticity_mul_kernel
              ((hωm.indicator measurableSet_diskUnit).comp (hΨ_mp b hb 0 le_rfl).measurable)
              (fun _ _ ↦ abs_indicator_diskUnit_le hM hωb _)
              (mem_diskUnitClosed_reflectVert.mpr
                (hΦ.1 a ha b hb (mem_diskUnitClosed_reflectVert.mpr hz)))).aestronglyMeasurable)]
      have hcongr : ∫ y in diskUnit, ((diskUnit.indicator ω₀ (Ψ b 0 (reflectVert y)) : ℝ) : ℂ) *
            diskBiotSavartKernel (Ψ a b z) (reflectVert y) =
          ∫ y in diskUnit, L (((diskUnit.indicator ω₀ (Φ b 0 y) : ℝ) : ℂ) *
            diskBiotSavartKernel (Φ a b (reflectVert z)) y) :=
        integral_congr_ae
          ((ae_mem_diskUnit_of_measurePreserving (hΦ.2.2.2.2 b hb 0 le_rfl)).mono fun y hy ↦ by
            dsimp only [Ψ]
            rw [reflectVert_reflectVert, Set.indicator_of_mem (mem_diskUnit_reflectVert.mpr hy),
              Set.indicator_of_mem hy, hodd _ hy, diskBiotSavartKernel_reflectVert,
              Complex.ofReal_neg, neg_mul, mul_neg, neg_neg, hL, reflectVert_ofReal_mul])
      rw [hchg, hcongr]
      exact (hL _).symm.trans (ContinuousLinearMap.integral_comp_comm L
        (integrableOn_vorticity_mul_kernel
          ((hωm.indicator measurableSet_diskUnit).comp (hΦ.2.2.2.2 b hb 0 le_rfl).measurable)
          (fun _ _ ↦ abs_indicator_diskUnit_le hM hωb _)
          (hΦ.1 a ha b hb (mem_diskUnitClosed_reflectVert.mpr hz)))).symm
    rwa [hvel] at hd
  simpa only [Ψ, reflectVert_reflectVert] using
    yudovich_flow_unique hM hωm hωb hΦ hΨ s hs t ht (reflectVert x)
      (mem_diskUnitClosed_reflectVert.mpr hx)

/-- Oddness of the transported Eulerian vorticity `ω(t, x) = ω₀(Φ t 0 x)` for odd initial data. -/
theorem IsYudovichDiskFlow.vorticity_reflectVert {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {t : ℝ} (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnit) :
    ω₀ (Φ t 0 (reflectVert x)) = -ω₀ (Φ t 0 x) := by
  rw [hΦ.reflectVert_comm hM hωm hωb hodd ht le_rfl (diskUnit_subset_diskUnitClosed hx),
    hodd _ (hΦ.mem_diskUnit hM hωm hωb ht le_rfl hx)]

/-- Vanishing of the transported vorticity on the vertical symmetry axis `x.re = 0`. -/
theorem IsYudovichDiskFlow.vorticity_axis_eq_zero {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {t : ℝ} (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnit) (hre : x.re = 0) :
    ω₀ (Φ t 0 x) = 0 := by
  have h := hΦ.vorticity_reflectVert hM hωm hωb hodd ht hx
  rw [show reflectVert x = x from Complex.ext (by simp [hre]) (by simp)] at h; linarith

/-- Invariance of the vertical symmetry axis `{x ∈ diskUnitClosed | x.re = 0}` under an odd flow. -/
theorem IsYudovichDiskFlow.re_eq_zero {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnitClosed) (hre : x.re = 0) :
    (Φ s t x).re = 0 := by
  have h := congr_arg Complex.re (hΦ.reflectVert_comm hM hωm hωb hodd hs ht hx)
  rw [show reflectVert x = x from Complex.ext (by simp [hre]) (by simp), reflectVert_re] at h
  linarith

/-- Fixation of the origin `0` under any odd Yudovich flow on the tangent unit disk. -/
theorem IsYudovichDiskFlow.map_zero {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : Φ s t 0 = 0 := by
  have h0c : (0 : ℂ) ∈ diskUnitClosed := mem_diskUnitClosed_iff.mpr (by simp)
  have him : ∀ τ ≥ 0, (Φ s τ 0).im = 0 ∨ (Φ s τ 0).im = 2 := fun τ hτ ↦ by
    have hre := hΦ.re_eq_zero hM hωm hωb hodd hs hτ h0c rfl
    have hsp := Metric.mem_sphere.mp (hΦ.mem_sphere hM hωm hωb hs hτ (x := 0) (by simp))
    rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq] at hsp
    have hsq := congr_arg (· ^ 2) hsp
    rw [Real.sq_sqrt (by positivity), Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
      hre] at hsq
    rcases sq_eq_one_iff.mp (show ((Φ s τ 0).im - 1) ^ 2 = 1 by linarith) with h1 | h1 <;>
      [right; left] <;> linarith
  have hpre := isPreconnected_uIcc.image (fun τ ↦ (Φ s τ 0).im)
    (Complex.continuous_im.comp_continuousOn (hΦ.2.2.2.1.comp
      ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
      fun τ hτ ↦ ⟨⟨hs, (le_min hs ht).trans hτ.1⟩, h0c⟩))
  refine Complex.ext (hΦ.re_eq_zero hM hωm hωb hodd hs ht h0c rfl)
    ((him t ht).resolve_right fun h ↦ ?_)
  obtain ⟨τ, hτ, hτ1⟩ := hpre.Icc_subset ⟨s, left_mem_uIcc, by simp [hΦ.2.1 s hs 0 h0c]⟩
    (h ▸ ⟨t, right_mem_uIcc, rfl⟩)
    (mem_Icc.mpr ⟨(by norm_num : (0 : ℝ) ≤ 1), (by norm_num : (1 : ℝ) ≤ 2)⟩)
  rcases him τ ((le_min hs ht).trans hτ.1) with h0 | h2 <;>
    [change (Φ s τ 0).im = 1 at hτ1; change (Φ s τ 0).im = 1 at hτ1] <;> linarith

/-- Strict preservation of the right half-disk `{x ∈ diskUnitClosed | 0 < x.re}` by an odd flow. -/
theorem IsYudovichDiskFlow.re_pos_iff {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnitClosed) :
    0 < (Φ s t x).re ↔ 0 < x.re := by
  have hfwd : ∀ a ≥ 0, ∀ b ≥ 0, ∀ y ∈ diskUnitClosed, 0 < y.re → 0 < (Φ a b y).re := by
    intro a ha b hb y hy hpos; by_contra hle; push Not at hle
    have hcont : ContinuousOn (fun τ ↦ (Φ a τ y).re) (uIcc a b) :=
      Complex.continuous_re.comp_continuousOn (hΦ.2.2.2.1.comp
        ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
        fun τ hτ ↦ ⟨⟨ha, (le_min ha hb).trans hτ.1⟩, hy⟩)
    obtain ⟨τ, hτ, hτ0⟩ := (isPreconnected_uIcc.image _ hcont).Icc_subset
      ⟨b, right_mem_uIcc, rfl⟩ ⟨a, left_mem_uIcc, by simp [hΦ.2.1 a ha y hy]⟩ ⟨hle, hpos.le⟩
    have hback := hΦ.re_eq_zero hM hωm hωb hodd ((le_min ha hb).trans hτ.1) ha
      (hΦ.1 a ha τ ((le_min ha hb).trans hτ.1) hy) hτ0
    rw [hΦ.comp hM hωm hωb ha ((le_min ha hb).trans hτ.1) ha hy, hΦ.2.1 a ha y hy] at hback
    linarith
  refine ⟨fun hpos ↦ ?_, hfwd s hs t ht x hx⟩
  have h := hfwd t ht s hs (Φ s t x) (hΦ.1 s hs t ht hx) hpos
  rwa [hΦ.comp hM hωm hωb hs ht hs hx, hΦ.2.1 s hs x hx] at h

/-- Invariance of the open right half-disk `diskUnitRight` under an odd Yudovich flow. -/
theorem IsYudovichDiskFlow.mapsTo_diskUnitRight {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : MapsTo (Φ s t) diskUnitRight diskUnitRight :=
  fun _ hx ↦ mem_diskUnitRight_iff.mpr ⟨hΦ.mem_diskUnit hM hωm hωb hs ht
    (mem_diskUnitRight_iff.mp hx).1,
    (hΦ.re_pos_iff hM hωm hωb hodd hs ht (diskUnit_subset_diskUnitClosed
      (mem_diskUnitRight_iff.mp hx).1)).mpr (mem_diskUnitRight_iff.mp hx).2⟩

/-- Every odd Yudovich flow satisfies `PlanarEuler.IsHalfDiskFlow` on `[0, s₀]` from any base
time `T ≥ 0`. -/
theorem IsYudovichDiskFlow.isHalfDiskFlow {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {T s₀ : ℝ} (hT : 0 ≤ T) (hs₀ : 0 ≤ s₀) :
    IsHalfDiskFlow (fun s x ↦ Φ T (T + s) x) s₀ := by
  rw [isHalfDiskFlow_iff]
  refine ⟨hs₀, hΦ.2.2.2.1.comp ((continuous_const.prodMk
      (continuous_const.add continuous_fst)).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨⟨hT, add_nonneg hT hp.1.1⟩, diskUnitClosed_def.symm ▸ hp.2⟩,
    fun x hx ↦ by rw [add_zero]; exact hΦ.2.1 T hT x (diskUnitClosed_def.symm ▸ hx),
    fun τ hτ ↦ ⟨hΦ.map_zero hM hωm hωb hodd hT (add_nonneg hT hτ.1),
      fun _ hx ↦ diskUnitClosed_def ▸ hΦ.1 T hT (T + τ) (add_nonneg hT hτ.1)
        (diskUnitClosed_def.symm ▸ hx),
      fun _ hx ↦ diskUnit_def ▸ hΦ.mem_diskUnit hM hωm hωb hT (add_nonneg hT hτ.1)
        (diskUnit_def.symm ▸ hx),
      fun _ hx ↦ hΦ.mem_sphere hM hωm hωb hT (add_nonneg hT hτ.1) hx,
      fun _ hx hre ↦ (hΦ.re_pos_iff hM hωm hωb hodd hT (add_nonneg hT hτ.1)
        (diskUnitClosed_def.symm ▸ hx)).mpr hre,
      fun _ hx hre ↦ hΦ.re_eq_zero hM hωm hωb hodd hT (add_nonneg hT hτ.1)
        (diskUnitClosed_def.symm ▸ hx) hre⟩,
    diskUnitClosed_def ▸ hΦ.bijOn_diskUnitClosed hM hωm hωb hT (add_nonneg hT hs₀),
    fun _ hx ↦ hΦ.re_pos_iff hM hωm hωb hodd hT (add_nonneg hT hs₀)
      (diskUnitClosed_def.symm ▸ hx)⟩

/-- Preservation of non-negativity of vorticity on `diskUnitRight` for odd Yudovich flows. -/
theorem IsYudovichDiskFlow.vorticity_nonneg_of_nonneg {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    (hnn : ∀ x ∈ diskUnitRight, 0 ≤ ω₀ x) {t : ℝ} (ht : 0 ≤ t)
    {x : ℂ} (hx : x ∈ diskUnitRight) : 0 ≤ ω₀ (Φ t 0 x) :=
  hnn _ (hΦ.mapsTo_diskUnitRight hM hωm hωb hodd ht le_rfl hx)

/-- Preservation of sublevel-set areas on `diskUnitRight` for any odd Yudovich flow. -/
theorem IsYudovichDiskFlow.volume_sublevel_diskUnitRight {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume {x ∈ diskUnitRight | ω₀ (Φ t 0 x) < c} = volume {x ∈ diskUnitRight | ω₀ x < c} := by
  have hmeas_S : MeasurableSet {y ∈ diskUnitRight | ω₀ y < c} :=
    measurableSet_diskUnitRight.inter (hωm measurableSet_Iio)
  have hsub : {y ∈ diskUnitRight | ω₀ y < c} ⊆ diskUnit := fun _ hy ↦
    (mem_diskUnitRight_iff.mp hy.1).1
  have hpre : diskUnit ∩ (Φ t 0) ⁻¹' {y ∈ diskUnitRight | ω₀ y < c} =
      {x ∈ diskUnitRight | ω₀ (Φ t 0 x) < c} := by
    ext x; simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_diskUnitRight_iff]
    exact ⟨fun ⟨hxD, ⟨_, hre⟩, hlt⟩ ↦ ⟨⟨hxD,
      (hΦ.re_pos_iff hM hωm hωb hodd ht le_rfl (diskUnit_subset_diskUnitClosed hxD)).mp hre⟩, hlt⟩,
      fun ⟨⟨hxD, hre⟩, hlt⟩ ↦ ⟨hxD, ⟨hΦ.mem_diskUnit hM hωm hωb ht le_rfl hxD,
        (hΦ.re_pos_iff hM hωm hωb hodd ht le_rfl (diskUnit_subset_diskUnitClosed hxD)).mpr hre⟩,
        hlt⟩⟩
  have hmp := (hΦ.2.2.2.2 t ht 0 le_rfl).measure_preimage hmeas_S.nullMeasurableSet
  rwa [Measure.restrict_apply ((hΦ.2.2.2.2 t ht 0 le_rfl).measurable hmeas_S), inter_comm, hpre,
    Measure.restrict_apply hmeas_S, inter_eq_left.mpr hsub] at hmp

private lemma classical_odd_flow_aux {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ}
    (hω : IsClassicalDiskEulerVorticity ω₀ ω)
    (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y) :
    ∃ (M : ℝ) (Φ : ℝ → ℝ → ℂ → ℂ), 0 ≤ M ∧ Measurable (diskUnit.indicator ω₀) ∧
      (∀ y ∈ diskUnit, |diskUnit.indicator ω₀ y| ≤ M) ∧
      (∀ y ∈ diskUnit, diskUnit.indicator ω₀ (reflectVert y) = -diskUnit.indicator ω₀ y) ∧
      IsYudovichDiskFlow ω₀ Φ ∧ IsYudovichDiskFlow (diskUnit.indicator ω₀) Φ ∧
      (∀ t ≥ 0, ∀ x ∈ diskUnit, ω t (Φ 0 t x) = ω₀ x) ∧
      (∀ t ≥ 0, ∀ x ∈ diskUnit, ω t x = ω₀ (Φ t 0 x)) := by
  obtain ⟨M, hM, hMb⟩ := hω.1
  obtain ⟨Φ, hΦ, -, htrans, hpull⟩ := exists_flow_of_isClassicalDiskEulerVorticity hω
  exact ⟨M, Φ, hM, (show diskUnit.indicator (ω 0) = diskUnit.indicator ω₀ from
      Set.indicator_congr fun y hy ↦ hω.2.2.2.2 y hy) ▸
      (hMb 0 le_rfl).1.indicator measurableSet_diskUnit,
    fun y hy ↦ by rw [Set.indicator_of_mem hy, ← hω.2.2.2.2 y hy]; exact (hMb 0 le_rfl).2 y hy,
    fun y hy ↦ by
      rw [Set.indicator_of_mem (mem_diskUnit_reflectVert.mpr hy),
        Set.indicator_of_mem hy, hodd y hy],
    hΦ, isYudovichDiskFlow_indicator_iff.mpr hΦ, htrans, hpull⟩

/-- Oddness persistence for classical 2D Euler vorticity solutions on `diskUnit`. -/
theorem IsClassicalDiskEulerVorticity.vorticity_reflectVert {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ}
    (hω : IsClassicalDiskEulerVorticity ω₀ ω)
    (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {t : ℝ} (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnit) :
    ω t (reflectVert x) = -ω t x := by
  obtain ⟨M, Φ, hM, hm, hb, hi, -, hΦi, -, hpull⟩ := classical_odd_flow_aux hω hodd
  rw [hpull t ht _ (mem_diskUnit_reflectVert.mpr hx), hpull t ht x hx]
  have h1 := hΦi.vorticity_reflectVert hM hm hb hi ht hx
  rwa [Set.indicator_of_mem (hΦi.mem_diskUnit hM hm hb ht le_rfl (mem_diskUnit_reflectVert.mpr hx)),
    Set.indicator_of_mem (hΦi.mem_diskUnit hM hm hb ht le_rfl hx)] at h1

/-- Vanishing on the vertical symmetry axis `x.re = 0` for odd classical Euler solutions. -/
theorem IsClassicalDiskEulerVorticity.axis_eq_zero {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ}
    (hω : IsClassicalDiskEulerVorticity ω₀ ω)
    (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    {t : ℝ} (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnit) (hre : x.re = 0) : ω t x = 0 := by
  have h := hω.vorticity_reflectVert hodd ht hx
  rw [show reflectVert x = x from Complex.ext (by simp [hre]) (by simp)] at h; linarith

/-- Persistence of non-negativity on `diskUnitRight` for odd classical Euler solutions. -/
theorem IsClassicalDiskEulerVorticity.nonneg_diskUnitRight {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ}
    (hω : IsClassicalDiskEulerVorticity ω₀ ω)
    (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y)
    (hnn : ∀ x ∈ diskUnitRight, 0 ≤ ω₀ x) {t : ℝ} (ht : 0 ≤ t)
    {x : ℂ} (hx : x ∈ diskUnitRight) : 0 ≤ ω t x := by
  obtain ⟨M, Φ, hM, hm, hb, hi, -, hΦi, -, hpull⟩ := classical_odd_flow_aux hω hodd
  rw [hpull t ht x (mem_diskUnitRight_iff.mp hx).1]
  exact hnn _ (hΦi.mapsTo_diskUnitRight hM hm hb hi ht le_rfl hx)

/-- Sublevel-set area preservation on `diskUnitRight` for odd classical Euler solutions. -/
theorem IsClassicalDiskEulerVorticity.volume_sublevel_diskUnitRight {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ}
    (hω : IsClassicalDiskEulerVorticity ω₀ ω)
    (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume {x ∈ diskUnitRight | ω t x < c} = volume {x ∈ diskUnitRight | ω₀ x < c} := by
  obtain ⟨M, Φ, hM, hm, hb, hi, -, hΦi, -, hpull⟩ := classical_odd_flow_aux hω hodd
  have h1 := hΦi.volume_sublevel_diskUnitRight hM hm hb hi c ht
  rwa [show {x ∈ diskUnitRight | diskUnit.indicator ω₀ (Φ t 0 x) < c} =
      {x ∈ diskUnitRight | ω t x < c} by
      ext x; refine and_congr_right fun hx ↦ ?_
      have hxD := (mem_diskUnitRight_iff.mp hx).1
      rw [Set.indicator_of_mem (hΦi.mem_diskUnit hM hm hb ht le_rfl hxD), ← hpull t ht x hxD],
    show {x ∈ diskUnitRight | diskUnit.indicator ω₀ x < c} = {x ∈ diskUnitRight | ω₀ x < c} by
      ext x; refine and_congr_right fun hx ↦ ?_
      rw [Set.indicator_of_mem (mem_diskUnitRight_iff.mp hx).1]] at h1

/-- Every odd classical 2D Euler vorticity solution induces a global `IsYudovichDiskFlow` whose
forward time shifts satisfy `PlanarEuler.IsHalfDiskFlow` for all `T ≥ 0, s₀ ≥ 0`. -/
theorem IsClassicalDiskEulerVorticity.exists_halfDiskFlow {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ}
    (hω : IsClassicalDiskEulerVorticity ω₀ ω)
    (hodd : ∀ y ∈ diskUnit, ω₀ (reflectVert y) = -ω₀ y) :
    ∃ Φ : ℝ → ℝ → ℂ → ℂ, IsYudovichDiskFlow ω₀ Φ ∧
      (∀ t ≥ 0, ∀ x ∈ diskUnit, ω t (Φ 0 t x) = ω₀ x) ∧
      (∀ T ≥ 0, ∀ s₀ ≥ 0, IsHalfDiskFlow (fun s x ↦ Φ T (T + s) x) s₀) := by
  obtain ⟨M, Φ, hM, hm, hb, hi, hΦ, hΦi, htrans, -⟩ := classical_odd_flow_aux hω hodd
  exact ⟨Φ, hΦ, htrans, fun T hT s₀ hs₀ ↦ hΦi.isHalfDiskFlow hM hm hb hi hT hs₀⟩

/-! ### 3. Non-vacuity and sharpness witnesses -/

/-- Positive witness: the identically zero vorticity is a classical 2D Euler vorticity solution. -/
theorem isClassicalDiskEulerVorticity_zero :
    IsClassicalDiskEulerVorticity (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨⟨0, le_rfl, fun _ _ ↦ ⟨measurable_const, fun _ _ ↦ by simp⟩⟩,
    continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const (0 : ℝ),
    fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- Negative witness: `ω(t, x) = t` fails the classical 2D Euler vorticity PDE for `ω₀ = 0`. -/
theorem not_isClassicalDiskEulerVorticity_time :
    ¬ IsClassicalDiskEulerVorticity (fun _ ↦ 0) (fun t _ ↦ t) := fun h ↦ by
  have hpde := h.2.2.2.1 1 zero_lt_one Complex.I (by simp [mem_diskUnit_iff])
  rw [show deriv (fun s : ℝ ↦ s) 1 = 1 by simp,
    show fderiv ℝ (fun _ : ℂ ↦ (1 : ℝ)) Complex.I = 0 by simp] at hpde
  norm_num at hpde

/-- Positive witness: the identity flow is a `IsYudovichDiskFlow` for zero initial vorticity. -/
theorem isYudovichDiskFlow_zero : IsYudovichDiskFlow (fun _ ↦ 0) (fun _ _ x ↦ x) :=
  ⟨fun _ _ _ _ _ hx ↦ hx, fun _ _ _ _ ↦ rfl, fun _ _ t _ x _ ↦ by
    rw [show diskBiotSavart (fun _ ↦ (0 : ℝ)) x = 0 from diskBiotSavart_zero x]
    exact hasDerivAt_const t x, continuousOn_snd, fun _ _ _ _ ↦ MeasurePreserving.id _⟩

/-- Negative witness: the constant zero map is not a `IsYudovichDiskFlow` (violates `Φ 0 0 = id`).
-/
theorem not_isYudovichDiskFlow_const_zero :
    ¬ IsYudovichDiskFlow (fun _ ↦ 0) (fun _ _ _ ↦ 0) := fun h ↦
  Complex.I_ne_zero (h.2.1 0 le_rfl Complex.I (mem_diskUnitClosed_iff.mpr (by simp))).symm

/-- Active non-vacuity witness: the nontrivial odd initial vorticity `ω₀(x) = x.re` admits a
global `IsYudovichDiskFlow` with `IsHalfDiskFlow` structure. -/
theorem exists_nontrivial_yudovichDiskFlow :
    ∃ Φ : ℝ → ℝ → ℂ → ℂ, IsYudovichDiskFlow Complex.re Φ ∧
      (∀ T ≥ 0, ∀ s₀ ≥ 0, IsHalfDiskFlow (fun s x ↦ Φ T (T + s) x) s₀) := by
  obtain ⟨Φ, hΦ, -, -, -⟩ := exists_yudovichDiskFlow Complex.continuous_re.continuousOn
  exact ⟨Φ, hΦ, fun T hT s₀ hs₀ ↦ hΦ.isHalfDiskFlow zero_le_one Complex.continuous_re.measurable
    (fun y hy ↦ by
      rw [show |y.re| = |(y - Complex.I).re| by simp]
      exact (Complex.abs_re_le_norm (y - Complex.I)).trans (mem_diskUnit_iff.mp hy).le)
    (fun y _ ↦ reflectVert_re y) hT hs₀⟩

end PlanarEuler

end
