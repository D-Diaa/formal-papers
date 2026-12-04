/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoSolution

/-!
# Characteristic Grönwall, Non-Negativity, Uniqueness, and Global Villani–Guo Theorem

Uses `collision_phiNeg_integral_le` and `collision_phiAbs_integral_le` along forward
characteristics (`hasDerivWithinAt_charFlow`, `integral_torus_vel_shift_eq`) to prove:
1. `char_gronwall_step_Icc` and `char_gronwall_zero_of_step`.
2. `maxwellianPerturbation_nonneg_of_global_candidate` (upgrading
   `exists_global_sym_boltzmann_candidate` to `IsPeriodicBoltzmannSolution`).
3. `periodicBoltzmannSolution_unique`.
4. `exists_unique_villaniGuo_solution`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open PaperLib.MeasureTheory (collision_phiNeg_integral_le collision_phiAbs_integral_le)
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section CharacteristicGronwall

private lemma torus_open_measure_pos {d : ℕ}
    {U : Set (UnitAddTorus (Fin d))} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < (volume : Measure (UnitAddTorus (Fin d))) U := by
  by_contra hzero
  have hle0 : (volume : Measure (UnitAddTorus (Fin d))) U = 0 :=
    le_antisymm (not_lt.mp hzero) zero_le
  have hcov : (Set.univ : Set (UnitAddTorus (Fin d))) ⊆ ⋃ x : UnitAddTorus (Fin d),
      ((fun y ↦ y + x) ⁻¹' U) := by
    intro y _
    obtain ⟨u₀, hu₀⟩ := hU_ne
    refine Set.mem_iUnion.mpr ⟨u₀ - y, ?_⟩
    simpa [add_sub_cancel] using hu₀
  have hopen_cov : ∀ x : UnitAddTorus (Fin d), IsOpen ((fun y ↦ y + x) ⁻¹' U) :=
    fun x ↦ hU_open.preimage (continuous_id.add continuous_const)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen_cov hcov
  have huniv0 : (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 0 := by
    refine le_antisymm ?_ zero_le
    calc (volume : Measure (UnitAddTorus (Fin d))) Set.univ
        ≤ volume (⋃ x ∈ t, (fun y ↦ y + x) ⁻¹' U) := measure_mono ht
      _ ≤ ∑ x ∈ t, volume ((fun y ↦ y + x) ⁻¹' U) := measure_biUnion_finset_le _ _
      _ = ∑ _x ∈ t, volume U := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          exact (measurePreserving_add_right
            (volume : Measure (UnitAddTorus (Fin d))) x).measure_preimage
            hU_open.measurableSet.nullMeasurableSet
      _ = 0 := by simp [hle0]
  have hpos := (Measure.measure_univ_pos
    (μ := (volume : Measure (UnitAddTorus (Fin d))))).mpr
    (NeZero.ne (volume : Measure (UnitAddTorus (Fin d))))
  exact hpos.ne' huniv0

private lemma char_gronwall_zero_of_bound {d : ℕ}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    {Φ : ℝ → ℝ → ℝ} {Φ_lim : ℝ → ℝ}
    (hΦ_nn : ∀ {a_pt : ℝ}, 0 < a_pt → ∀ r, 0 ≤ Φ a_pt r)
    (hΦ_lim_nn : ∀ r, 0 ≤ Φ_lim r)
    (hΦ_lim_cont : Continuous Φ_lim)
    (hΦ_lim_le : ∀ {a_pt : ℝ}, 0 < a_pt → ∀ r, Φ_lim r ≤ Φ a_pt r + a_pt)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous (Function.uncurry g))
    {M_const : ℝ} (hM_nn : 0 ≤ M_const)
    (hbound : ∀ a > 0,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2)) (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2)) ≤ a * M_const)
    (x₀ : UnitAddTorus (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Φ_lim (g x₀ v₀) = 0 := by
  by_contra hne
  have hpos : 0 < Φ_lim (g x₀ v₀) := lt_of_le_of_ne (hΦ_lim_nn _) (Ne.symm hne)
  let η : ℝ := Φ_lim (g x₀ v₀) / 2
  have hη : 0 < η := half_pos hpos
  have hcomp_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Φ_lim (g q.1 q.2)) := hΦ_lim_cont.comp hg_cont
  have hnhds : ∀ᶠ q in 𝓝 (x₀, v₀), η < Φ_lim (g q.1 q.2) :=
    hcomp_cont.continuousAt.eventually (lt_mem_nhds (by dsimp only [η]; linarith))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
  obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := hnhds
  have hU_mem : {x : UnitAddTorus (Fin d) | U x} ∈ 𝓝 x₀ := hU_nhds
  have hV_mem : {v : EuclideanSpace ℝ (Fin d) | V v} ∈ 𝓝 v₀ := hV_nhds
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := mem_nhds_iff.mp hU_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV_mem
  let B := Metric.ball v₀ r
  let S := U₀ ×ˢ B
  have hS_meas : MeasurableSet S := hU₀_open.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hU₀_pos : 0 < (volume : Measure (UnitAddTorus (Fin d))) U₀ :=
    torus_open_measure_pos hU₀_open ⟨x₀, hx₀_U₀⟩
  have hB_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) B :=
    Metric.measure_ball_pos volume v₀ hr_pos
  have hS_pos : 0 < (volume.prod volume :
      Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) S := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hU₀_pos.ne' hB_pos.ne'
  have hS_lt_top : (volume.prod volume :
      Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) S < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_ball_lt_top
  have hS_toReal_pos : 0 < ((volume.prod volume) S).toReal :=
    ENNReal.toReal_pos hS_pos.ne' hS_lt_top.ne
  have hexp_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖q.2‖ ^ 2 / 4)) (volume.prod volume) := by
    have h1 := integrable_psi_exp_one_add_sq (d := d) 0 (by norm_num)
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle1 : (1 : ℝ) ≤ 1 + ‖q.2‖ ^ 2 := by linarith [sq_nonneg ‖q.2‖]
    calc Real.exp (-‖q.2‖ ^ 2 / 4)
        = Real.exp (0 * (1 + ‖q.2‖ ^ 2)) * 1 * Real.exp (-‖q.2‖ ^ 2 / 4) := by simp
      _ ≤ Real.exp (0 * (1 + ‖q.2‖ ^ 2)) * (1 + ‖q.2‖ ^ 2) *
            Real.exp (-‖q.2‖ ^ 2 / 4) := by
          gcongr
  let I_exp : ℝ := ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    Real.exp (-‖q.2‖ ^ 2 / 4)
  have hI_exp_nn : 0 ≤ I_exp := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let K_tot : ℝ := M_const + I_exp + 1
  have hK_tot_pos : 0 < K_tot := by dsimp only [K_tot]; linarith
  let a : ℝ := η * ((volume.prod volume) S).toReal / (2 * K_tot)
  have ha : 0 < a := div_pos (mul_pos hη hS_toReal_pos) (mul_pos two_pos hK_tot_pos)
  obtain ⟨hΦ_int, hΦ_le⟩ := hbound a ha
  have hint_const : (∫ _q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) in S, η) =
      ((volume.prod volume) S).toReal * η := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.volume_eq_prod]
  have hS_bound : ((volume.prod volume) S).toReal * η ≤
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
        a * Real.exp (-‖q.2‖ ^ 2 / 4) := by
    rw [← hint_const]
    have hsum_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
        a * Real.exp (-‖q.2‖ ^ 2 / 4)) (volume.prod volume) :=
      hΦ_int.add (hexp_int.const_mul a)
    have hset_le : (∫ _q in S, η) ≤
        ∫ q in S, Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
          a * Real.exp (-‖q.2‖ ^ 2 / 4) := by
      refine setIntegral_mono_on (integrableOn_const (hs := by
          rw [Measure.volume_eq_prod]; exact hS_lt_top.ne))
        hsum_int.integrableOn hS_meas fun q hq ↦ ?_
      have hqU : U q.1 := hU₀_sub hq.1
      have hqV : V q.2 := hr_sub hq.2
      have hη_lt : η ≤ Φ_lim (g q.1 q.2) := (hUV hqU hqV).le
      have hε_pos : 0 < a * Real.exp (-‖q.2‖ ^ 2 / 4) := mul_pos ha (Real.exp_pos _)
      have h1_le_ψ : 1 ≤ Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) :=
        Real.one_le_exp (mul_nonneg hc_s (by positivity))
      have hΦ_nonneg : 0 ≤ Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) :=
        hΦ_nn hε_pos _
      calc η ≤ Φ_lim (g q.1 q.2) := hη_lt
        _ ≤ Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
              a * Real.exp (-‖q.2‖ ^ 2 / 4) := hΦ_lim_le hε_pos _
        _ ≤ Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
              Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
              a * Real.exp (-‖q.2‖ ^ 2 / 4) := by
            gcongr
            exact le_mul_of_one_le_left hΦ_nonneg h1_le_ψ
    have hset_le_full : (∫ q in S, Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
          a * Real.exp (-‖q.2‖ ^ 2 / 4)) ≤
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
            Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
          a * Real.exp (-‖q.2‖ ^ 2 / 4) := by
      refine setIntegral_le_integral hsum_int (.of_forall fun q ↦ ?_)
      have hε_pos : 0 < a * Real.exp (-‖q.2‖ ^ 2 / 4) := mul_pos ha (Real.exp_pos _)
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hΦ_nn hε_pos _))
        (mul_nonneg ha.le (Real.exp_pos _).le)
    rw [Measure.volume_eq_prod]
    exact hset_le.trans hset_le_full
  have hRHS_lt : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) +
        a * Real.exp (-‖q.2‖ ^ 2 / 4)) < ((volume.prod volume) S).toReal * η := by
    rw [Measure.volume_eq_prod] at hΦ_le ⊢
    rw [integral_add hΦ_int (hexp_int.const_mul a), integral_const_mul]
    have ha_eq : a * (M_const + I_exp) < ((volume.prod volume) S).toReal * η := by
      have h1 : a * (M_const + I_exp) ≤ a * K_tot := by
        refine mul_le_mul_of_nonneg_left ?_ ha.le
        dsimp only [K_tot]; linarith
      have h2 : a * K_tot = (((volume.prod volume) S).toReal * η) / 2 := by
        dsimp only [a]
        field_simp [hK_tot_pos.ne']
      linarith [mul_pos hS_toReal_pos hη]
    change (∫ q, Real.exp (c_s * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (g q.1 q.2) ∂(volume.prod volume)) +
        a * I_exp < ((volume.prod volume) S).toReal * η
    linarith
  linarith

lemma char_gronwall_step_Icc {d : ℕ}
    {t₀ Δt : ℝ} (_ht₀ : 0 ≤ t₀) (hΔt : 0 < Δt)
    {c₀ K_gron C_err : ℝ} (hc₀ : 0 < c₀) (_hc₀_le : c₀ ≤ 1 / 8)
    (hK_pos : 0 < K_gron) (hC_err : 0 ≤ C_err) (hΔt_bd : K_gron * Δt ≤ c₀ / 2)
    {Φ Φ' : ℝ → ℝ → ℝ}
    (hΦ_cont : Continuous (fun p : ℝ × ℝ ↦ Φ p.1 p.2))
    (hΦ_nn : ∀ {a_pt : ℝ}, 0 < a_pt → ∀ r, 0 ≤ Φ a_pt r)
    (hΦ_der : ∀ {a_pt : ℝ}, 0 < a_pt → ∀ r, HasDerivAt (Φ a_pt) (Φ' a_pt r) r)
    (hΦ_bd : ∀ {a_pt : ℝ}, 0 < a_pt → ∀ r, Φ a_pt r ≤ |r| + a_pt)
    (hΦ'_bd : ∀ {a_pt : ℝ}, 0 < a_pt → ∀ r, |Φ' a_pt r| ≤ 1)
    {G G' : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_G C_col C_init : ℝ} (hCG : 0 ≤ C_G) (hCcol : 0 ≤ C_col) (_hCinit : 0 ≤ C_init)
    (hG_cont : ∀ s ∈ Set.Icc (0 : ℝ) Δt, Continuous (Function.uncurry (G (t₀ + s))))
    (hG_char : ∀ x v, ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      HasDerivWithinAt (fun τ ↦ G (t₀ + τ) (x + toUnitAddTorus (τ • v)) v)
        (G' (t₀ + s) (x + toUnitAddTorus (s • v)) v) (Set.Icc (0 : ℝ) Δt) s)
    (hG_bd : ∀ s ∈ Set.Icc (0 : ℝ) Δt, ∀ x v,
      |G (t₀ + s) x v| ≤ C_G * Real.exp (-‖v‖ ^ 2 / 4))
    (hG'_bd : ∀ s ∈ Set.Icc (0 : ℝ) Δt, ∀ x v,
      |G' (t₀ + s) x v| ≤ C_col * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4))
    (hG_col : ∀ s ∈ Set.Icc (0 : ℝ) Δt, ∀ a > 0, ∀ x : UnitAddTorus (Fin d),
      Integrable (fun v ↦ Real.exp ((c₀ - K_gron * s) * (1 + ‖v‖ ^ 2)) *
        (Φ' (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + s) x v) * G' (t₀ + s) x v)) volume ∧
      Integrable (fun v ↦ (1 + ‖v‖ ^ 2) *
        (Real.exp ((c₀ - K_gron * s) * (1 + ‖v‖ ^ 2)) *
          Φ (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + s) x v))) volume ∧
      (∫ v, Real.exp ((c₀ - K_gron * s) * (1 + ‖v‖ ^ 2)) *
          (Φ' (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + s) x v) * G' (t₀ + s) x v)) ≤
        K_gron * (∫ v, (1 + ‖v‖ ^ 2) *
          (Real.exp ((c₀ - K_gron * s) * (1 + ‖v‖ ^ 2)) *
            Φ (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + s) x v))) + a * C_err)
    (hE_init : ∀ a > 0,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.exp (c₀ * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2)) ≤ a * C_init) :
    ∀ a > 0, ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((c₀ - K_gron * s) * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G (t₀ + s) q.1 q.2)) (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.exp ((c₀ - K_gron * s) * (1 + ‖q.2‖ ^ 2)) *
          Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G (t₀ + s) q.1 q.2)) ≤
        a * (C_init +
          (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * C_err * Δt) := by
  intro a ha
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s v ↦ Real.exp ((c₀ - K_gron * s) * (1 + ‖v‖ ^ 2))
  let ε : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ a * Real.exp (-‖v‖ ^ 2 / 4)
  have hε_pos : ∀ v, 0 < ε v := fun v ↦ mul_pos ha (Real.exp_pos _)
  have hc_mem : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      c₀ - K_gron * s ∈ Set.Icc (0 : ℝ) (1 / 8) := by
    intro s hs
    have h1 : K_gron * s ≤ c₀ / 2 := (mul_le_mul_of_nonneg_left hs.2 hK_pos.le).trans hΔt_bd
    have h2 : 0 ≤ K_gron * s := mul_nonneg hK_pos.le hs.1
    exact ⟨by linarith, by linarith⟩
  have hψ_le_exp8 : ∀ s ∈ Set.Icc (0 : ℝ) Δt, ∀ v : EuclideanSpace ℝ (Fin d),
      ψ s v * Real.exp (-‖v‖ ^ 2 / 4) ≤ Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8) :=
    fun s hs v ↦ psi_exp_neg_div_four_le (hc_mem s hs).2 v
  let F : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s q ↦ ψ s q.2 * Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)
  let F' : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s q ↦
      (-K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2) *
        Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) +
      ψ s q.2 *
        (Φ' (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) *
          G' (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)
  have hbase_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) volume := by
    have h1 := integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 8) 1
    have h2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ) * (Real.exp (1 / 8) *
          ((1 + ‖q.2‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖q.2‖ ^ 2))))
        (volume.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (h1.const_mul (Real.exp (1 / 8)))
    rw [← Measure.volume_eq_prod] at h2
    refine h2.congr (.of_forall fun q ↦ ?_)
    dsimp only
    rw [Real.rpow_one]
    have hexp8 : -(1 / 8 : ℝ) * ‖q.2‖ ^ 2 = -‖q.2‖ ^ 2 / 8 := by ring
    rw [hexp8]
    ring
  have hF_meas : ∀ s ∈ Set.Icc (0 : ℝ) Δt, AEStronglyMeasurable (F s) volume := by
    intro s hs
    have hc_G : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) :=
      (hG_cont s hs).comp ((continuous_fst.add (continuous_toUnitAddTorus.comp
        (continuous_snd.const_smul s))).prodMk continuous_snd)
    have hc_ε : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε q.2) := by
      dsimp only [ε]; fun_prop
    have hc_ψ : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ s q.2) := by
      dsimp only [ψ]; fun_prop
    exact (hc_ψ.mul (hΦ_cont.comp (hc_ε.prodMk hc_G))).aestronglyMeasurable
  have hF_int : ∀ s ∈ Set.Icc (0 : ℝ) Δt, Integrable (F s) volume := by
    intro s hs
    refine (hbase_int.const_mul (C_G + a)).mono' (hF_meas s hs) (.of_forall fun q ↦ ?_)
    have h1_le : (1 : ℝ) ≤ 1 + ‖q.2‖ ^ 2 := by linarith [sq_nonneg ‖q.2‖]
    have hΦ_nonneg : 0 ≤ Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) :=
      hΦ_nn (hε_pos q.2) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hΦ_nonneg)]
    calc F s q
        ≤ ψ s q.2 * (|G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2| + ε q.2) :=
          mul_le_mul_of_nonneg_left (hΦ_bd (hε_pos q.2) _) (Real.exp_pos _).le
      _ ≤ ψ s q.2 *
            (C_G * Real.exp (-‖q.2‖ ^ 2 / 4) + a * Real.exp (-‖q.2‖ ^ 2 / 4)) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add (hG_bd s hs _ q.2) le_rfl) (Real.exp_pos _).le
      _ = (C_G + a) * (ψ s q.2 * Real.exp (-‖q.2‖ ^ 2 / 4)) := by ring
      _ ≤ (C_G + a) * (Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_le_exp8 s hs q.2) (by positivity)
      _ ≤ (C_G + a) *
            (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)
              = Real.exp (1 / 8) * 1 * Real.exp (-‖q.2‖ ^ 2 / 8) := by ring
            _ ≤ Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) *
                  Real.exp (-‖q.2‖ ^ 2 / 8) := by gcongr
  have hderiv : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ∀ s ∈ Set.Icc (0 : ℝ) Δt,
        HasDerivWithinAt (fun τ ↦ F τ q) (F' s q) (Set.Icc (0 : ℝ) Δt) s := by
    intro q s hs
    have hψ_der : HasDerivWithinAt (fun τ ↦ ψ τ q.2)
        (-K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2) (Set.Icc (0 : ℝ) Δt) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ (c₀ - K_gron * τ) * (1 + ‖q.2‖ ^ 2))
          (-K_gron * (1 + ‖q.2‖ ^ 2)) s := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ c₀ - K_gron * τ) (-K_gron) s :=
          ((hasDerivAt_const s c₀).sub ((hasDerivAt_id s).const_mul K_gron)).congr_deriv
            (by ring)
        exact h1.mul_const (1 + ‖q.2‖ ^ 2)
      have hexp := hlin.exp.hasDerivWithinAt (s := Set.Icc (0 : ℝ) Δt)
      refine hexp.congr_deriv ?_
      dsimp only [ψ]
      ring
    have hΦ_comp : HasDerivWithinAt
        (fun τ ↦ Φ (ε q.2) (G (t₀ + τ) (q.1 + toUnitAddTorus (τ • q.2)) q.2))
        (Φ' (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) *
          G' (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) (Set.Icc (0 : ℝ) Δt) s :=
      (hΦ_der (hε_pos q.2) _).comp_hasDerivWithinAt s (hG_char q.1 q.2 s hs)
    exact hψ_der.mul hΦ_comp
  have hF'_meas : ∀ s ∈ Set.Icc (0 : ℝ) Δt, AEStronglyMeasurable (F' s) volume := by
    intro s hs
    let u : ℕ → ℝ := fun n ↦
      if s < Δt then s + (Δt - s) / ((n : ℝ) + 2) else Δt - Δt / ((n : ℝ) + 2)
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) Δt := by
      intro n
      dsimp only [u]
      split_ifs with hlt
      · have hpos : 0 < (Δt - s) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt) (by positivity)
        have hle1 : (Δt - s) / ((n : ℝ) + 2) ≤ Δt - s :=
          div_le_self (sub_nonneg.mpr hlt.le) (by linarith)
        exact ⟨by linarith [hs.1], by linarith⟩
      · have hs_eq : s = Δt := le_antisymm hs.2 (not_lt.mp hlt)
        have hpos : 0 < Δt / ((n : ℝ) + 2) := div_pos hΔt (by positivity)
        have hle1 : Δt / ((n : ℝ) + 2) ≤ Δt := div_le_self hΔt.le (by linarith)
        exact ⟨by linarith, by linarith⟩
    have hu_ne : ∀ n : ℕ, u n ≠ s := by
      intro n
      dsimp only [u]
      split_ifs with hlt
      · have hpos : 0 < (Δt - s) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt) (by positivity)
        linarith
      · have hs_eq : s = Δt := le_antisymm hs.2 (not_lt.mp hlt)
        have hpos : 0 < Δt / ((n : ℝ) + 2) := div_pos hΔt (by positivity)
        linarith
    have hu_tendsto : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) Δt \ {s}] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, .of_forall fun n ↦ ⟨hu_mem n, hu_ne n⟩⟩
      dsimp only [u]
      split_ifs with hlt
      · have h0 : Tendsto (fun n : ℕ ↦ (Δt - s) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0
      · have hs_eq : s = Δt := le_antisymm hs.2 (not_lt.mp hlt)
        have h0 : Tendsto (fun n : ℕ ↦ Δt / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rw [hs_eq]
        simpa using tendsto_const_nhds.sub h0
    have hsl_lim : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ ↦ (u n - s)⁻¹ • (F (u n) q - F s q)) atTop (𝓝 (F' s q)) := by
      intro q
      have hds := (hasDerivWithinAt_iff_tendsto_slope'
        (fun h : s ∈ Set.Icc (0 : ℝ) Δt \ {s} ↦ h.2 rfl)).1
        ((hderiv q s hs).mono Set.sdiff_subset)
      exact hds.comp hu_tendsto
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (.of_forall hsl_lim)
    exact ((hF_meas (u n) (hu_mem n)).sub (hF_meas s hs)).const_smul ((u n - s)⁻¹)
  let M_bd : ℝ := K_gron * (C_G + a) + C_col
  have hM_bd_nn : 0 ≤ M_bd := by positivity
  let bound : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ M_bd * (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8))
  have hbound_int : Integrable bound volume := hbase_int.const_mul M_bd
  have hbound : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))),
      ∀ s ∈ Set.Icc (0 : ℝ) Δt, ‖F' s q‖ ≤ bound q := by
    refine .of_forall fun q s hs ↦ ?_
    dsimp only [F', bound, M_bd]
    have hΦ_nonneg : 0 ≤ Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) :=
      hΦ_nn (hε_pos q.2) _
    have hterm1 : ‖(-K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2) *
          Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)‖ ≤
        (K_gron * (C_G + a)) *
          (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hK_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖q.2‖ ^ 2), abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hΦ_nonneg]
      calc K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 *
            Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)
          ≤ K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 *
              (|G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2| + ε q.2) :=
            mul_le_mul_of_nonneg_left (hΦ_bd (hε_pos q.2) _) (by positivity)
        _ ≤ K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 *
              (C_G * Real.exp (-‖q.2‖ ^ 2 / 4) + a * Real.exp (-‖q.2‖ ^ 2 / 4)) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add (hG_bd s hs _ q.2) le_rfl) (by positivity)
        _ = (K_gron * (C_G + a)) * (1 + ‖q.2‖ ^ 2) *
              (ψ s q.2 * Real.exp (-‖q.2‖ ^ 2 / 4)) := by
            ring
        _ ≤ (K_gron * (C_G + a)) * (1 + ‖q.2‖ ^ 2) *
              (Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hψ_le_exp8 s hs q.2) (by positivity)
        _ = (K_gron * (C_G + a)) *
              (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by ring
    have hterm2 : ‖ψ s q.2 *
          (Φ' (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) *
            G' (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)‖ ≤
        C_col * (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc ψ s q.2 *
            (|Φ' (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)| *
              |G' (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2|)
          ≤ ψ s q.2 * (1 * (C_col * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hΦ'_bd (hε_pos q.2) _) (hG'_bd s hs _ q.2) (abs_nonneg _) zero_le_one)
              (Real.exp_pos _).le
        _ = C_col * (1 + ‖q.2‖ ^ 2) * (ψ s q.2 * Real.exp (-‖q.2‖ ^ 2 / 4)) := by ring
        _ ≤ C_col * (1 + ‖q.2‖ ^ 2) * (Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hψ_le_exp8 s hs q.2) (by positivity)
        _ = C_col *
              (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by ring
    calc ‖(-K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2) *
            Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) +
          ψ s q.2 *
            (Φ' (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) *
              G' (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)‖
        ≤ ‖(-K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2) *
              Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)‖ +
            ‖ψ s q.2 *
              (Φ' (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) *
                G' (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)‖ := norm_add_le _ _
      _ ≤ (K_gron * (C_G + a)) *
              (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) +
            C_col * (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) :=
          add_le_add hterm1 hterm2
      _ = (K_gron * (C_G + a) + C_col) *
            (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by ring
  let E : ℝ → ℝ := fun s ↦ ∫ q, F s q
  have hE_eq_unshifted : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ s q.2 * Φ (ε q.2) (G (t₀ + s) q.1 q.2)) (volume.prod volume) ∧
      E s = ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ψ s q.2 * Φ (ε q.2) (G (t₀ + s) q.1 q.2) := by
    intro s hs
    let Q₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x v ↦ ψ s v * Φ (ε v) (G (t₀ + s) x v)
    have hQ₀_int : Integrable (Function.uncurry Q₀) (volume.prod volume) := by
      have hc_Q₀ : Continuous (Function.uncurry Q₀) := by
        have hc_ψ : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ψ s q.2) := by dsimp only [ψ]; fun_prop
        have hc_ε : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ε q.2) := by dsimp only [ε]; fun_prop
        exact hc_ψ.mul (hΦ_cont.comp (hc_ε.prodMk (hG_cont s hs)))
      have hbase_prod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hbase_int
      refine (hbase_prod.const_mul (C_G + a)).mono' hc_Q₀.aestronglyMeasurable
        (.of_forall fun q ↦ ?_)
      have hΦ_nonneg : 0 ≤ Φ (ε q.2) (G (t₀ + s) q.1 q.2) := hΦ_nn (hε_pos q.2) _
      dsimp only [Function.uncurry_def, Q₀]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hΦ_nonneg)]
      calc ψ s q.2 * Φ (ε q.2) (G (t₀ + s) q.1 q.2)
          ≤ ψ s q.2 * (|G (t₀ + s) q.1 q.2| + ε q.2) :=
            mul_le_mul_of_nonneg_left (hΦ_bd (hε_pos q.2) _) (Real.exp_pos _).le
        _ ≤ ψ s q.2 *
              (C_G * Real.exp (-‖q.2‖ ^ 2 / 4) + a * Real.exp (-‖q.2‖ ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hG_bd s hs _ q.2) le_rfl) (Real.exp_pos _).le
        _ = (C_G + a) * (ψ s q.2 * Real.exp (-‖q.2‖ ^ 2 / 4)) := by ring
        _ ≤ (C_G + a) * (Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hψ_le_exp8 s hs q.2) (by positivity)
        _ ≤ (C_G + a) *
              (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1_le : (1 : ℝ) ≤ 1 + ‖q.2‖ ^ 2 := by linarith [sq_nonneg ‖q.2‖]
            calc Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)
                = Real.exp (1 / 8) * 1 * Real.exp (-‖q.2‖ ^ 2 / 8) := by ring
              _ ≤ Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) *
                    Real.exp (-‖q.2‖ ^ 2 / 8) := by gcongr
    exact ⟨hQ₀_int, integral_torus_vel_shift_eq hQ₀_int s⟩
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      Integrable (F' s) volume ∧
      HasDerivWithinAt E (∫ q, F' s q) (Set.Icc (0 : ℝ) Δt) s := fun s hs ↦
    hasDerivWithinAt_integral_of_dominated_icc hF_meas hF_int hF'_meas
      (.of_forall hderiv) bound hbound_int hbound hs
  have hE'_le : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      (∫ q, F' s q) ≤
        (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * (a * C_err) := by
    intro s hs
    let T₁ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x v ↦ (-K_gron * (1 + ‖v‖ ^ 2) * ψ s v) * Φ (ε v) (G (t₀ + s) x v)
    let T₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x v ↦ ψ s v * (Φ' (ε v) (G (t₀ + s) x v) * G' (t₀ + s) x v)
    have hT₁_shift_int : Integrable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          T₁ (q.1 + toUnitAddTorus (s • q.2)) q.2) volume := by
      have hsm : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            T₁ (q.1 + toUnitAddTorus (s • q.2)) q.2) volume := by
        have hc1 : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            -K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2) := by dsimp only [ψ]; fun_prop
        have hc_G : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) :=
          (hG_cont s hs).comp ((continuous_fst.add (continuous_toUnitAddTorus.comp
            (continuous_snd.const_smul s))).prodMk continuous_snd)
        have hc_ε : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ε q.2) := by dsimp only [ε]; fun_prop
        exact (hc1.mul (hΦ_cont.comp (hc_ε.prodMk hc_G))).aestronglyMeasurable
      refine (hbase_int.const_mul (K_gron * (C_G + a))).mono' hsm (.of_forall fun q ↦ ?_)
      have hΦ_nonneg : 0 ≤ Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2) :=
        hΦ_nn (hε_pos q.2) _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hK_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖q.2‖ ^ 2), abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hΦ_nonneg]
      calc K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 *
            Φ (ε q.2) (G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2)
          ≤ K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 *
              (|G (t₀ + s) (q.1 + toUnitAddTorus (s • q.2)) q.2| + ε q.2) :=
            mul_le_mul_of_nonneg_left (hΦ_bd (hε_pos q.2) _) (by positivity)
        _ ≤ K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 *
              (C_G * Real.exp (-‖q.2‖ ^ 2 / 4) + a * Real.exp (-‖q.2‖ ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hG_bd s hs _ q.2) le_rfl) (by positivity)
        _ = (K_gron * (C_G + a)) * (1 + ‖q.2‖ ^ 2) *
              (ψ s q.2 * Real.exp (-‖q.2‖ ^ 2 / 4)) := by
            ring
        _ ≤ (K_gron * (C_G + a)) * (1 + ‖q.2‖ ^ 2) *
              (Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hψ_le_exp8 s hs q.2) (by positivity)
        _ = (K_gron * (C_G + a)) *
              (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by ring
    have hT₂_shift_int : Integrable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          T₂ (q.1 + toUnitAddTorus (s • q.2)) q.2) volume := by
      have heq2 : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            T₂ (q.1 + toUnitAddTorus (s • q.2)) q.2) =
          fun q ↦ F' s q - T₁ (q.1 + toUnitAddTorus (s • q.2)) q.2 := by
        ext q; dsimp only [F', T₁, T₂]; ring
      rw [heq2]
      exact (hE_deriv s hs).1.sub hT₁_shift_int
    have hT₁_int : Integrable (Function.uncurry T₁) (volume.prod volume) := by
      have hc1 : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          -K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2) := by dsimp only [ψ]; fun_prop
      have hc_ε : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ε q.2) := by dsimp only [ε]; fun_prop
      have hsm : AEStronglyMeasurable (Function.uncurry T₁) (volume.prod volume) :=
        (hc1.mul (hΦ_cont.comp (hc_ε.prodMk (hG_cont s hs)))).aestronglyMeasurable
      have hbase_prod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hbase_int
      refine (hbase_prod.const_mul (K_gron * (C_G + a))).mono' hsm (.of_forall fun q ↦ ?_)
      have hΦ_nonneg : 0 ≤ Φ (ε q.2) (G (t₀ + s) q.1 q.2) := hΦ_nn (hε_pos q.2) _
      rw [Real.norm_eq_abs]
      dsimp only [Function.uncurry_def, T₁]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hK_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖q.2‖ ^ 2), abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hΦ_nonneg]
      calc K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 * Φ (ε q.2) (G (t₀ + s) q.1 q.2)
          ≤ K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 * (|G (t₀ + s) q.1 q.2| + ε q.2) :=
            mul_le_mul_of_nonneg_left (hΦ_bd (hε_pos q.2) _) (by positivity)
        _ ≤ K_gron * (1 + ‖q.2‖ ^ 2) * ψ s q.2 *
              (C_G * Real.exp (-‖q.2‖ ^ 2 / 4) + a * Real.exp (-‖q.2‖ ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hG_bd s hs _ q.2) le_rfl) (by positivity)
        _ = (K_gron * (C_G + a)) * (1 + ‖q.2‖ ^ 2) *
              (ψ s q.2 * Real.exp (-‖q.2‖ ^ 2 / 4)) := by
            ring
        _ ≤ (K_gron * (C_G + a)) * (1 + ‖q.2‖ ^ 2) *
              (Real.exp (1 / 8) * Real.exp (-‖q.2‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hψ_le_exp8 s hs q.2) (by positivity)
        _ = (K_gron * (C_G + a)) *
              (Real.exp (1 / 8) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 8)) := by ring
    have hT₂_int : Integrable (Function.uncurry T₂) (volume.prod volume) := by
      have heq_T₂ : Function.uncurry T₂ =
          fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            T₂ ((q.1 + toUnitAddTorus ((-s) • q.2)) + toUnitAddTorus (s • q.2)) q.2 := by
        ext q
        dsimp only [Function.uncurry_def]
        rw [add_assoc, ← toUnitAddTorus_add, neg_smul, neg_add_cancel, toUnitAddTorus_zero,
          add_zero]
      have hT₂_shift_prod : Integrable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            T₂ (q.1 + toUnitAddTorus (s • q.2)) q.2) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hT₂_shift_int
      let e_neg : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) →
          UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) :=
        fun q ↦ (q.1 + toUnitAddTorus ((-s) • q.2), q.2)
      have hc_e : Continuous e_neg :=
        (continuous_fst.add (continuous_toUnitAddTorus.comp
          (continuous_snd.const_smul (-s)))).prodMk continuous_snd
      have hmp_neg : MeasurePreserving e_neg (volume.prod volume) (volume.prod volume) := by
        refine ⟨hc_e.measurable, Measure.ext fun S hS ↦ ?_⟩
        rw [Measure.map_apply hc_e.measurable hS,
          Measure.prod_apply_symm (hS.preimage hc_e.measurable),
          Measure.prod_apply_symm hS]
        refine lintegral_congr fun v ↦ ?_
        have hpre : (fun x : UnitAddTorus (Fin d) ↦ (x, v)) ⁻¹' (e_neg ⁻¹' S) =
            (fun x ↦ x + toUnitAddTorus ((-s) • v)) ⁻¹'
              ((fun x : UnitAddTorus (Fin d) ↦ (x, v)) ⁻¹' S) := rfl
        rw [hpre]
        exact (measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin d)))
          (toUnitAddTorus ((-s) • v))).measure_preimage
          (hS.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
      rw [heq_T₂]
      exact hmp_neg.integrable_comp_of_integrable hT₂_shift_prod
    have hsplit_int : (∫ q, F' s q) =
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), T₁ q.1 q.2) +
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), T₂ q.1 q.2 := by
      have heq_f' : (fun q ↦ F' s q) =
          fun q ↦ T₁ (q.1 + toUnitAddTorus (s • q.2)) q.2 +
            T₂ (q.1 + toUnitAddTorus (s • q.2)) q.2 := rfl
      rw [heq_f', integral_add hT₁_shift_int hT₂_shift_int,
        integral_torus_vel_shift_eq hT₁_int s, integral_torus_vel_shift_eq hT₂_int s]
    have hsum_int : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), T₁ q.1 q.2) +
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), T₂ q.1 q.2) =
        ∫ x : UnitAddTorus (Fin d),
          (∫ v : EuclideanSpace ℝ (Fin d), T₁ x v + T₂ x v) := by
      change (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), Function.uncurry T₁ q) +
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), Function.uncurry T₂ q) = _
      rw [Measure.volume_eq_prod, ← integral_add hT₁_int hT₂_int,
        integral_prod (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Function.uncurry T₁ q + Function.uncurry T₂ q) (hT₁_int.add hT₂_int)]
      rfl
    have hslice_le : ∀ x : UnitAddTorus (Fin d),
        (∫ v : EuclideanSpace ℝ (Fin d), T₁ x v + T₂ x v) ≤ a * C_err := by
      intro x
      obtain ⟨hcol2, hcol1, hcol_le⟩ := hG_col s hs a ha x
      have hT₁_x : Integrable (T₁ x) volume := by
        have heq1 : T₁ x = fun v ↦ (-K_gron) * ((1 + ‖v‖ ^ 2) *
            (ψ s v * Φ (ε v) (G (t₀ + s) x v))) := by
          ext v; dsimp only [T₁]; ring
        rw [heq1]
        exact hcol1.const_mul (-K_gron)
      have hT₂_x : Integrable (T₂ x) volume := hcol2
      rw [integral_add hT₁_x hT₂_x]
      have hT₁_val : (∫ v, T₁ x v) = -K_gron *
          ∫ v, (1 + ‖v‖ ^ 2) * (ψ s v * Φ (ε v) (G (t₀ + s) x v)) := by
        have heq1 : T₁ x = fun v ↦ (-K_gron) * ((1 + ‖v‖ ^ 2) *
            (ψ s v * Φ (ε v) (G (t₀ + s) x v))) := by
          ext v; dsimp only [T₁]; ring
        rw [heq1, integral_const_mul]
      rw [hT₁_val]
      linarith
    have hconst_int : Integrable (fun _x : UnitAddTorus (Fin d) ↦ a * C_err) volume :=
      integrable_const _
    have hsum_slice_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ∫ v : EuclideanSpace ℝ (Fin d), T₁ x v + T₂ x v) volume :=
      (hT₁_int.add hT₂_int).integral_prod_left
    calc (∫ q, F' s q)
        = ∫ x : UnitAddTorus (Fin d),
            (∫ v : EuclideanSpace ℝ (Fin d), T₁ x v + T₂ x v) := by
          rw [hsplit_int, hsum_int]
      _ ≤ ∫ _x : UnitAddTorus (Fin d), a * C_err :=
          integral_mono hsum_slice_int hconst_int hslice_le
      _ = (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * (a * C_err) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]
  have hmvt : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      E s - E 0 ≤ ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * (a * C_err)) *
        (s - 0) := by
    intro s hs
    exact (convex_Icc (0 : ℝ) Δt).image_sub_le_mul_sub_of_deriv_le
      (fun τ hτ ↦ (hE_deriv τ hτ).2.continuousWithinAt)
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        exact ((hE_deriv τ ⟨hτ.1.le, hτ.2.le⟩).2.hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        have hd_eq := ((hE_deriv τ ⟨hτ.1.le, hτ.2.le⟩).2.hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2)).deriv
        rw [hd_eq]
        exact hE'_le τ ⟨hτ.1.le, hτ.2.le⟩)
      0 (Set.left_mem_Icc.mpr hΔt.le) s hs hs.1
  intro s hs
  refine ⟨(hE_eq_unshifted s hs).1, ?_⟩
  rw [← (hE_eq_unshifted s hs).2]
  have hE0_eq : E 0 = ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (c₀ * (1 + ‖q.2‖ ^ 2)) *
        Φ (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2) := by
    rw [(hE_eq_unshifted 0 (Set.left_mem_Icc.mpr hΔt.le)).2]
    congr 1; ext q; simp [ψ, ε]
  have hmvt_s := hmvt s hs
  have h0_le := hE_init a ha
  have hvol_nn : 0 ≤ (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal :=
    ENNReal.toReal_nonneg
  have hlin_s : ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * (a * C_err)) *
        (s - 0) ≤
      a * ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * C_err * Δt) := by
    have hsub_le : s - 0 ≤ Δt := by linarith [hs.2]
    calc ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * (a * C_err)) * (s - 0)
        ≤ ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * (a * C_err)) * Δt :=
          mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hvol_nn (mul_nonneg ha.le hC_err))
      _ = a * ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * C_err * Δt) := by ring
  linarith

end CharacteristicGronwall

section NonnegativityAndUniqueness

private lemma continuous_maxwellianPerturbation_of_contDiff {d N : ℕ}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ N
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f (x₀ + toUnitAddTorus p.1) p.2)) :
    Continuous (Function.uncurry (maxwellianPerturbation f)) := by
  have hc_f : Continuous (Function.uncurry f) :=
    IsPhaseSmooth.continuous (k := (N : WithTop ℕ∞)) hcd
  have hc_m : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      standardMaxwellian d q.2) :=
    (contDiff_standardMaxwellian d).continuous.comp continuous_snd
  have hc_sq : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d q.2)) :=
    (contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_snd
  exact hc_m.add (hc_sq.mul hc_f)

lemma maxwellianPerturbation_nonneg_of_global_candidate {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h0_nn : ∀ x v, 0 ≤ maxwellianPerturbation (h 0) x v)
    (hbd : ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v, |h t x v| ≤ M)
    (hdiff : ∀ x₀, DifferentiableOn ℝ
      (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h t (x₀ + toUnitAddTorus u) v) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hcd : ∀ t ≥ 0, ∀ x₀, ContDiff ℝ N
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h t (x₀ + toUnitAddTorus p.1) p.2))
    (hint : ∀ t ≥ 0, ∀ x v,
      Integrable (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b))
        (maxwellianPerturbation (h t) x) v) (volume.prod (sphereSurfaceMeasure d)) ∧
      Integrable (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b))
        (maxwellianPerturbation (h t) x) v) volume)
    (hpde : ∀ t ≥ 0, ∀ x v,
      derivWithin (fun s ↦ maxwellianPerturbation (h s) x v) (Set.Ici 0) t +
        torusFDeriv (fun y ↦ maxwellianPerturbation (h t) y v) x v =
      boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b))
        (maxwellianPerturbation (h t) x) v) :
    ∀ t ≥ 0, ∀ x v, 0 ≤ maxwellianPerturbation (h t) x v := by
  intro t_target ht_target
  obtain ⟨M, hM⟩ := hbd t_target ht_target
  let C_f : ℝ := 1 + max M 0
  have hCf_pos : 0 < C_f := by dsimp only [C_f]; linarith [le_max_right M 0]
  obtain ⟨K_ker, hK_ker_pos, hK_ker⟩ := exists_symKernel_exp_bound hd hγ₀ hγ₁ hb
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  let G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x v ↦ maxwellianPerturbation (h t) x v
  let G' : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x v ↦ boltzmannCollisionOp B (G t x) v
  let K_gron : ℝ := (2 * Real.exp (1 / 8) + 1) * C_f * K_ker + 1
  have hK_gron_pos : 0 < K_gron := by positivity
  let C_col : ℝ := 2 * C_f ^ 2 * K_ker
  have hC_col_nn : 0 ≤ C_col := by positivity
  let C_err : ℝ := (1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
    ∫ v : EuclideanSpace ℝ (Fin d),
      (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
  have hC_err_nn : 0 ≤ C_err := by
    refine mul_nonneg (by positivity) (integral_nonneg fun v ↦ by positivity)
  have hI0_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) * Real.exp (-‖q.2‖ ^ 2 / 4))
      (volume.prod volume) := by
    have h1 := integrable_psi_exp_one_add_sq (d := d) (1 / 8) le_rfl
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (1 : ℝ) ≤ 1 + ‖q.2‖ ^ 2 := by linarith [sq_nonneg ‖q.2‖]
    calc Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) * Real.exp (-‖q.2‖ ^ 2 / 4)
        = Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) * 1 *
            Real.exp (-‖q.2‖ ^ 2 / 4) := by ring
      _ ≤ Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) * (1 + ‖q.2‖ ^ 2) *
            Real.exp (-‖q.2‖ ^ 2 / 4) := by gcongr
  let C_init : ℝ := (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) * Real.exp (-‖q.2‖ ^ 2 / 4)) / 2
  have hC_init_nn : 0 ≤ C_init := by
    dsimp only [C_init]
    exact div_nonneg (integral_nonneg fun _ ↦ by positivity) zero_le_two
  let Δt : ℝ := 1 / (16 * K_gron)
  have hΔt_pos : 0 < Δt := by positivity
  have hstep_ind : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) t_target,
      t ≤ (n : ℝ) * Δt → ∀ x v, 0 ≤ G t x v := by
    intro n
    induction n with
    | zero =>
      intro t ht hle x v
      have ht0 : t = 0 := le_antisymm (by simpa using hle) ht.1
      rw [ht0]
      exact h0_nn x v
    | succ n ih =>
      intro t ht hle x_in v_in
      by_cases h_prev : t ≤ (n : ℝ) * Δt
      · exact ih t ht h_prev x_in v_in
      · push Not at h_prev
        let t₀ : ℝ := (n : ℝ) * Δt
        have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
        have ht₀_le : t₀ ≤ t_target := h_prev.le.trans ht.2
        have hih_t₀ : ∀ x v, 0 ≤ G t₀ x v := ih t₀ ⟨ht₀_nn, ht₀_le⟩ le_rfl
        let Δt_step : ℝ := min Δt (t_target - t₀)
        have hΔt_step_pos : 0 < Δt_step := lt_min hΔt_pos (sub_pos.mpr (h_prev.trans_le ht.2))
        have hΔt_step_bd : K_gron * Δt_step ≤ (1 / 8 : ℝ) / 2 := by
          have h1 : Δt_step ≤ Δt := min_le_left _ _
          have h2 : K_gron * Δt = 1 / 16 := by dsimp only [Δt]; field_simp [hK_gron_pos.ne']
          linarith [mul_le_mul_of_nonneg_left h1 hK_gron_pos.le]
        have hmem_target : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step,
            t₀ + τ ∈ Set.Icc (0 : ℝ) t_target := by
          intro τ hτ
          have h1 : Δt_step ≤ t_target - t₀ := min_le_right _ _
          exact ⟨add_nonneg ht₀_nn hτ.1, by linarith [hτ.2]⟩
        have hG_bd : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step, ∀ x v,
            |G (t₀ + τ) x v| ≤ C_f * Real.exp (-‖v‖ ^ 2 / 4) := fun τ hτ x v ↦
          abs_maxwellianPerturbation_le_exp_div_four
            (fun x' v' ↦ hM (t₀ + τ) (hmem_target τ hτ) x' v') x v
        have hG'_bd : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step, ∀ x v,
            |G' (t₀ + τ) x v| ≤ C_col * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
          intro τ hτ x v
          have htau_nn : 0 ≤ t₀ + τ := (hmem_target τ hτ).1
          have hgl := boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf_pos.le
            (fun w ↦ hG_bd τ hτ x w) v (hint (t₀ + τ) htau_nn x v).1
            (hint (t₀ + τ) htau_nn x v).2
          dsimp only [G']
          rw [boltzmannCollisionOp_apply]
          calc |boltzmannGainOp B (G (t₀ + τ) x) v - boltzmannLossOp B (G (t₀ + τ) x) v|
              ≤ |boltzmannGainOp B (G (t₀ + τ) x) v| +
                  |boltzmannLossOp B (G (t₀ + τ) x) v| := abs_sub _ _
            _ ≤ C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) +
                  C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) :=
                add_le_add hgl.1 hgl.2
            _ = C_col * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
                dsimp only [C_col]; ring
        have hG_cont : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step,
            Continuous (Function.uncurry (G (t₀ + τ))) := fun τ hτ ↦
          continuous_maxwellianPerturbation_of_contDiff (hcd (t₀ + τ) (hmem_target τ hτ).1)
        have hG_char : ∀ x v, ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step,
            HasDerivWithinAt (fun σ ↦ G (t₀ + σ) (x + toUnitAddTorus (σ • v)) v)
              (G' (t₀ + τ) (x + toUnitAddTorus (τ • v)) v) (Set.Icc (0 : ℝ) Δt_step) τ :=
          fun x v τ hτ ↦ hasDerivWithinAt_charFlow hdiff hpde ht₀_nn hΔt_step_pos.le x v hτ
        have hG_col : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step,
            ∀ a > 0, ∀ x : UnitAddTorus (Fin d),
            Integrable (fun v ↦ Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
              (phiNegDeriv (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v) *
                G' (t₀ + τ) x v)) volume ∧
            Integrable (fun v ↦ (1 + ‖v‖ ^ 2) *
              (Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
                phiNeg (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v))) volume ∧
            (∫ v, Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
                (phiNegDeriv (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v) *
                  G' (t₀ + τ) x v)) ≤
              K_gron * (∫ v, (1 + ‖v‖ ^ 2) *
                (Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
                  phiNeg (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v))) + a * C_err := by
          intro τ hτ a ha x
          have hc0 : 0 ≤ 1 / 8 - K_gron * τ := by
            have h1 : K_gron * τ ≤ (1 / 8 : ℝ) / 2 :=
              (mul_le_mul_of_nonneg_left hτ.2 hK_gron_pos.le).trans hΔt_step_bd
            linarith
          have hc1 : 1 / 8 - K_gron * τ ≤ 1 / 8 := by
            linarith [mul_nonneg hK_gron_pos.le hτ.1]
          have hfm : Measurable (G (t₀ + τ) x) :=
            ((hG_cont τ hτ).comp (continuous_const.prodMk continuous_id)).measurable
          have htau_nn : 0 ≤ t₀ + τ := (hmem_target τ hτ).1
          exact collision_phiNeg_integral_le hd hb hK_ker_pos hK_ker hfm hCf_pos.le
            (fun w ↦ hG_bd τ hτ x w) (fun w ↦ (hint (t₀ + τ) htau_nn x w).1)
            (fun w ↦ (hint (t₀ + τ) htau_nn x w).2) hc0 hc1 ha
        have hE_init : ∀ a > 0,
            (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                phiNeg (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2)) ≤ a * C_init := by
          intro a ha
          have hc_G0 : Continuous (Function.uncurry (G t₀)) :=
            continuous_maxwellianPerturbation_of_contDiff (hcd t₀ ht₀_nn)
          have hsm : AEStronglyMeasurable
              (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                  phiNeg (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2))
              (volume.prod volume) := by
            have hpc : Continuous (fun p : ℝ × ℝ ↦ phiNeg p.1 p.2) := continuous_phiNeg
            have hc1 : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2))) := by fun_prop
            have hc2 : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                a * Real.exp (-‖q.2‖ ^ 2 / 4)) := by fun_prop
            exact (hc1.mul (hpc.comp (hc2.prodMk hc_G0))).aestronglyMeasurable
          have hpt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                phiNeg (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2) ≤
              (a / 2) * (Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                Real.exp (-‖q.2‖ ^ 2 / 4)) := by
            intro q
            have hε_pos : 0 < a * Real.exp (-‖q.2‖ ^ 2 / 4) := mul_pos ha (Real.exp_pos _)
            have hneg0 : max (-G t₀ q.1 q.2) 0 = 0 :=
              max_eq_right (neg_nonpos.mpr (hih_t₀ q.1 q.2))
            have hle := phiNeg_le_negPart_add hε_pos.le (G t₀ q.1 q.2)
            rw [hneg0, zero_add] at hle
            calc Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                  phiNeg (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2)
                ≤ Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                    ((a * Real.exp (-‖q.2‖ ^ 2 / 4)) / 2) :=
                  mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
              _ = (a / 2) * (Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                    Real.exp (-‖q.2‖ ^ 2 / 4)) := by ring
          have hint_lhs : Integrable
              (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                  phiNeg (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2))
              (volume.prod volume) := by
            refine (hI0_int.const_mul (a / 2)).mono' hsm (.of_forall fun q ↦ ?_)
            have hε_pos : 0 < a * Real.exp (-‖q.2‖ ^ 2 / 4) := mul_pos ha (Real.exp_pos _)
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (phiNeg_nonneg hε_pos.le _))]
            exact hpt q
          calc (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                  phiNeg (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2))
              ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  (a / 2) * (Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                    Real.exp (-‖q.2‖ ^ 2 / 4)) := by
                rw [Measure.volume_eq_prod]
                exact integral_mono hint_lhs (hI0_int.const_mul (a / 2)) hpt
            _ = a * C_init := by
                rw [integral_const_mul]
                dsimp only [C_init]; ring
        have hstep := char_gronwall_step_Icc ht₀_nn hΔt_step_pos
          (by norm_num : (0 : ℝ) < 1 / 8) le_rfl hK_gron_pos hC_err_nn hΔt_step_bd
          continuous_phiNeg
          (fun ha_pt r ↦ phiNeg_nonneg ha_pt.le r)
          (fun ha_pt r ↦ hasDerivAt_phiNeg ha_pt r)
          (fun ha_pt r ↦ (phiNeg_le_abs_add ha_pt.le r).trans (by linarith))
          (fun ha_pt r ↦ abs_le.mpr
            ⟨neg_one_le_phiNegDeriv ha_pt r, (phiNegDeriv_le_zero ha_pt r).trans zero_le_one⟩)
          hCf_pos.le hC_col_nn hC_init_nn hG_cont hG_char hG_bd hG'_bd hG_col hE_init
        let s : ℝ := t - t₀
        have hs_mem : s ∈ Set.Icc (0 : ℝ) Δt_step := by
          have hle_next : t ≤ t₀ + Δt := by
            dsimp only [t₀]
            push_cast at hle
            linarith
          exact ⟨sub_nonneg.mpr h_prev.le, le_min (by linarith) (by linarith [ht.2])⟩
        have hts_eq : t₀ + s = t := by dsimp only [s]; ring
        have hcs_nn : 0 ≤ 1 / 8 - K_gron * s := by
          have h1 : K_gron * s ≤ (1 / 8 : ℝ) / 2 :=
            (mul_le_mul_of_nonneg_left hs_mem.2 hK_gron_pos.le).trans hΔt_step_bd
          linarith
        have hM_const_nn : 0 ≤ C_init +
            (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * C_err * Δt_step :=
          add_nonneg hC_init_nn (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC_err_nn)
            hΔt_step_pos.le)
        have hlim0 : max (-G t x_in v_in) 0 = 0 := by
          rw [← hts_eq]
          exact char_gronwall_zero_of_bound hcs_nn
            (fun ha_pt r ↦ phiNeg_nonneg ha_pt.le r)
            (fun r ↦ le_max_right (-r) 0)
            (by fun_prop)
            (fun ha_pt r ↦ (negPart_le_phiNeg ha_pt.le r).trans (by linarith))
            (hG_cont s hs_mem) hM_const_nn (fun a ha ↦ hstep a ha s hs_mem) x_in v_in
        exact neg_nonpos.mp ((le_max_left (-G t x_in v_in) 0).trans_eq hlim0)
  have hceil : t_target ≤ (Nat.ceil (t_target / Δt) : ℝ) * Δt :=
    (div_le_iff₀ hΔt_pos).mp (Nat.le_ceil _)
  exact hstep_ind (Nat.ceil (t_target / Δt)) t_target ⟨ht_target, le_rfl⟩ hceil

lemma periodicBoltzmannSolution_unique {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h₁ h₂ : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs₁ : IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h₁)
    (hs₂ : IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h₂)
    (h0_eq : h₁ 0 = h₂ 0) :
    ∀ t ≥ 0, h₁ t = h₂ t := by
  have hs₁_sym := (isPeriodicBoltzmannSolution_gradCutoff_iff_sym hd hb h₁).mp hs₁
  have hs₂_sym := (isPeriodicBoltzmannSolution_gradCutoff_iff_sym hd hb h₂).mp hs₂
  rcases hs₁_sym with ⟨h1_nn, h1_bd, h1_diff, h1_cd, h1_int, h1_pde⟩
  rcases hs₂_sym with ⟨_h2_nn, h2_bd, h2_diff, h2_cd, h2_int, h2_pde⟩
  intro t_target ht_target
  ext x_in v_in
  obtain ⟨M₁, hM₁⟩ := h1_bd t_target ht_target
  obtain ⟨M₂, hM₂⟩ := h2_bd t_target ht_target
  let C_f : ℝ := 1 + max (max M₁ M₂) 0
  have hCf_pos : 0 < C_f := by dsimp only [C_f]; linarith [le_max_right (max M₁ M₂) 0]
  obtain ⟨K_ker, hK_ker_pos, hK_ker⟩ := exists_symKernel_exp_bound hd hγ₀ hγ₁ hb
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  let f₁ : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x v ↦ maxwellianPerturbation (h₁ t) x v
  let f₂ : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x v ↦ maxwellianPerturbation (h₂ t) x v
  let G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x v ↦ f₁ t x v - f₂ t x v
  let G' : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x v ↦ boltzmannCollisionOp B (f₁ t x) v - boltzmannCollisionOp B (f₂ t x) v
  let K_gron : ℝ := 3 * C_f * Real.exp (1 / 8) * K_ker + 1
  have hK_gron_pos : 0 < K_gron := by positivity
  let C_col : ℝ := 4 * C_f ^ 2 * K_ker
  have hC_col_nn : 0 ≤ C_col := by positivity
  let C_err : ℝ := 3 * C_f * Real.exp (1 / 4) * K_ker *
    ∫ v : EuclideanSpace ℝ (Fin d),
      (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
  have hC_err_nn : 0 ≤ C_err := by
    refine mul_nonneg (by positivity) (integral_nonneg fun v ↦ by positivity)
  let Δt : ℝ := 1 / (16 * K_gron)
  have hΔt_pos : 0 < Δt := by positivity
  have hstep_ind : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) t_target,
      t ≤ (n : ℝ) * Δt → ∀ x v, h₁ t x v = h₂ t x v := by
    intro n
    induction n with
    | zero =>
      intro t ht hle x v
      have ht0 : t = 0 := le_antisymm (by simpa using hle) ht.1
      rw [ht0, h0_eq]
    | succ n ih =>
      intro t ht hle x₀ v₀
      by_cases h_prev : t ≤ (n : ℝ) * Δt
      · exact ih t ht h_prev x₀ v₀
      · push Not at h_prev
        let t₀ : ℝ := (n : ℝ) * Δt
        have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
        have ht₀_le : t₀ ≤ t_target := h_prev.le.trans ht.2
        have hih_t₀ : ∀ x v, h₁ t₀ x v = h₂ t₀ x v :=
          ih t₀ ⟨ht₀_nn, ht₀_le⟩ le_rfl
        let Δt_step : ℝ := min Δt (t_target - t₀)
        have hΔt_step_pos : 0 < Δt_step := lt_min hΔt_pos (sub_pos.mpr (h_prev.trans_le ht.2))
        have hΔt_step_bd : K_gron * Δt_step ≤ (1 / 8 : ℝ) / 2 := by
          have h1 : Δt_step ≤ Δt := min_le_left _ _
          have h2 : K_gron * Δt = 1 / 16 := by dsimp only [Δt]; field_simp [hK_gron_pos.ne']
          linarith [mul_le_mul_of_nonneg_left h1 hK_gron_pos.le]
        have hmem_target : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step,
            t₀ + τ ∈ Set.Icc (0 : ℝ) t_target := by
          intro τ hτ
          have h1 : Δt_step ≤ t_target - t₀ := min_le_right _ _
          exact ⟨add_nonneg ht₀_nn hτ.1, by linarith [hτ.2]⟩
        have hf₁_bd : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step, ∀ x v,
            |f₁ (t₀ + τ) x v| ≤ C_f * Real.exp (-‖v‖ ^ 2 / 4) := by
          intro τ hτ x v
          have hbd := abs_maxwellianPerturbation_le_exp_div_four
            (fun x' v' ↦ hM₁ (t₀ + τ) (hmem_target τ hτ) x' v') x v
          refine hbd.trans ?_
          dsimp only [C_f]
          gcongr
          exact le_max_left M₁ M₂
        have hf₂_bd : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step, ∀ x v,
            |f₂ (t₀ + τ) x v| ≤ C_f * Real.exp (-‖v‖ ^ 2 / 4) := by
          intro τ hτ x v
          have hbd := abs_maxwellianPerturbation_le_exp_div_four
            (fun x' v' ↦ hM₂ (t₀ + τ) (hmem_target τ hτ) x' v') x v
          refine hbd.trans ?_
          dsimp only [C_f]
          gcongr
          exact le_max_right M₁ M₂
        have hG_bd : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step, ∀ x v,
            |G (t₀ + τ) x v| ≤ (2 * C_f) * Real.exp (-‖v‖ ^ 2 / 4) := by
          intro τ hτ x v
          dsimp only [G]
          calc |f₁ (t₀ + τ) x v - f₂ (t₀ + τ) x v|
              ≤ |f₁ (t₀ + τ) x v| + |f₂ (t₀ + τ) x v| := abs_sub _ _
            _ ≤ C_f * Real.exp (-‖v‖ ^ 2 / 4) + C_f * Real.exp (-‖v‖ ^ 2 / 4) :=
                add_le_add (hf₁_bd τ hτ x v) (hf₂_bd τ hτ x v)
            _ = (2 * C_f) * Real.exp (-‖v‖ ^ 2 / 4) := by ring
        have hG'_bd : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step, ∀ x v,
            |G' (t₀ + τ) x v| ≤ C_col * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
          intro τ hτ x v
          have htau_nn : 0 ≤ t₀ + τ := (hmem_target τ hτ).1
          have hgl1 := boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf_pos.le
            (fun w ↦ hf₁_bd τ hτ x w) v (h1_int (t₀ + τ) htau_nn x v).1
            (h1_int (t₀ + τ) htau_nn x v).2
          have hgl2 := boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf_pos.le
            (fun w ↦ hf₂_bd τ hτ x w) v (h2_int (t₀ + τ) htau_nn x v).1
            (h2_int (t₀ + τ) htau_nn x v).2
          have hcol1 : |boltzmannCollisionOp B (f₁ (t₀ + τ) x) v| ≤
              2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
            rw [boltzmannCollisionOp_apply]
            calc |boltzmannGainOp B (f₁ (t₀ + τ) x) v -
                    boltzmannLossOp B (f₁ (t₀ + τ) x) v|
                ≤ |boltzmannGainOp B (f₁ (t₀ + τ) x) v| +
                    |boltzmannLossOp B (f₁ (t₀ + τ) x) v| := abs_sub _ _
              _ ≤ C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) +
                    C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) :=
                  add_le_add hgl1.1 hgl1.2
              _ = _ := by ring
          have hcol2 : |boltzmannCollisionOp B (f₂ (t₀ + τ) x) v| ≤
              2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
            rw [boltzmannCollisionOp_apply]
            calc |boltzmannGainOp B (f₂ (t₀ + τ) x) v -
                    boltzmannLossOp B (f₂ (t₀ + τ) x) v|
                ≤ |boltzmannGainOp B (f₂ (t₀ + τ) x) v| +
                    |boltzmannLossOp B (f₂ (t₀ + τ) x) v| := abs_sub _ _
              _ ≤ C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) +
                    C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) :=
                  add_le_add hgl2.1 hgl2.2
              _ = _ := by ring
          dsimp only [G']
          calc |boltzmannCollisionOp B (f₁ (t₀ + τ) x) v -
                  boltzmannCollisionOp B (f₂ (t₀ + τ) x) v|
              ≤ |boltzmannCollisionOp B (f₁ (t₀ + τ) x) v| +
                  |boltzmannCollisionOp B (f₂ (t₀ + τ) x) v| := abs_sub _ _
            _ ≤ 2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) +
                  2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) :=
                add_le_add hcol1 hcol2
            _ = C_col * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
                dsimp only [C_col]; ring
        have hG_cont : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step,
            Continuous (Function.uncurry (G (t₀ + τ))) := fun τ hτ ↦
          (continuous_maxwellianPerturbation_of_contDiff
            (h1_cd (t₀ + τ) (hmem_target τ hτ).1)).sub
            (continuous_maxwellianPerturbation_of_contDiff
              (h2_cd (t₀ + τ) (hmem_target τ hτ).1))
        have hG_char : ∀ x v, ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step,
            HasDerivWithinAt (fun σ ↦ G (t₀ + σ) (x + toUnitAddTorus (σ • v)) v)
              (G' (t₀ + τ) (x + toUnitAddTorus (τ • v)) v) (Set.Icc (0 : ℝ) Δt_step) τ :=
          fun x v τ hτ ↦
            (hasDerivWithinAt_charFlow h1_diff h1_pde ht₀_nn hΔt_step_pos.le x v hτ).sub
              (hasDerivWithinAt_charFlow h2_diff h2_pde ht₀_nn hΔt_step_pos.le x v hτ)
        have hG_col : ∀ τ ∈ Set.Icc (0 : ℝ) Δt_step, ∀ a > 0,
            ∀ x : UnitAddTorus (Fin d),
            Integrable (fun v ↦ Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
              (phiAbsDeriv (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v) *
                G' (t₀ + τ) x v)) volume ∧
            Integrable (fun v ↦ (1 + ‖v‖ ^ 2) *
              (Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
                phiAbs (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v))) volume ∧
            (∫ v, Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
                (phiAbsDeriv (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v) *
                  G' (t₀ + τ) x v)) ≤
              K_gron * (∫ v, (1 + ‖v‖ ^ 2) *
                (Real.exp ((1 / 8 - K_gron * τ) * (1 + ‖v‖ ^ 2)) *
                  phiAbs (a * Real.exp (-‖v‖ ^ 2 / 4)) (G (t₀ + τ) x v))) + a * C_err := by
          intro τ hτ a ha x
          have hc0 : 0 ≤ 1 / 8 - K_gron * τ := by
            have h1 : K_gron * τ ≤ (1 / 8 : ℝ) / 2 :=
              (mul_le_mul_of_nonneg_left hτ.2 hK_gron_pos.le).trans hΔt_step_bd
            linarith
          have hc1 : 1 / 8 - K_gron * τ ≤ 1 / 8 := by
            linarith [mul_nonneg hK_gron_pos.le hτ.1]
          have htau_nn : 0 ≤ t₀ + τ := (hmem_target τ hτ).1
          have hfm1 : Measurable (f₁ (t₀ + τ) x) :=
            ((continuous_maxwellianPerturbation_of_contDiff
              (h1_cd (t₀ + τ) htau_nn)).comp (continuous_const.prodMk continuous_id)).measurable
          have hfm2 : Measurable (f₂ (t₀ + τ) x) :=
            ((continuous_maxwellianPerturbation_of_contDiff
              (h2_cd (t₀ + τ) htau_nn)).comp (continuous_const.prodMk continuous_id)).measurable
          exact collision_phiAbs_integral_le hd hb hK_ker_pos hK_ker hfm1 hfm2
            (fun w ↦ h1_nn (t₀ + τ) htau_nn x w) hCf_pos.le (fun w ↦ hf₁_bd τ hτ x w)
            (fun w ↦ hf₂_bd τ hτ x w) (fun w ↦ (h1_int (t₀ + τ) htau_nn x w).1)
            (fun w ↦ (h1_int (t₀ + τ) htau_nn x w).2)
            (fun w ↦ (h2_int (t₀ + τ) htau_nn x w).1)
            (fun w ↦ (h2_int (t₀ + τ) htau_nn x w).2) hc0 hc1 ha
        have hE_init : ∀ a > 0,
            (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                phiAbs (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2)) ≤ a * 0 := by
          intro a ha
          have hzero : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              Real.exp ((1 / 8 : ℝ) * (1 + ‖q.2‖ ^ 2)) *
                phiAbs (a * Real.exp (-‖q.2‖ ^ 2 / 4)) (G t₀ q.1 q.2)) = 0 := by
            ext q
            have hG0 : G t₀ q.1 q.2 = 0 := by
              dsimp only [G, f₁, f₂]
              rw [maxwellianPerturbation_apply, maxwellianPerturbation_apply,
                hih_t₀ q.1 q.2, sub_self]
            have hε_pos : 0 < a * Real.exp (-‖q.2‖ ^ 2 / 4) := mul_pos ha (Real.exp_pos _)
            simp [hG0, phiAbs_zero_right hε_pos.le]
          rw [hzero]
          simp
        have hstep := char_gronwall_step_Icc ht₀_nn hΔt_step_pos
          (by norm_num : (0 : ℝ) < 1 / 8)
          le_rfl hK_gron_pos hC_err_nn hΔt_step_bd
          continuous_phiAbs
          (fun ha_pt r ↦ phiAbs_nonneg ha_pt.le r)
          (fun ha_pt r ↦ hasDerivAt_phiAbs ha_pt r)
          (fun ha_pt r ↦ (phiAbs_le_abs ha_pt.le r).trans (by linarith))
          (fun ha_pt r ↦ abs_phiAbsDeriv_le_one ha_pt r)
          (by positivity) hC_col_nn le_rfl hG_cont hG_char hG_bd hG'_bd hG_col hE_init
        let s : ℝ := t - t₀
        have hs_mem : s ∈ Set.Icc (0 : ℝ) Δt_step := by
          have hle_next : t ≤ t₀ + Δt := by
            dsimp only [t₀]
            push_cast at hle
            linarith
          exact ⟨sub_nonneg.mpr h_prev.le, le_min (by linarith) (by linarith [ht.2])⟩
        have hts_eq : t₀ + s = t := by dsimp only [s]; ring
        have hcs_nn : 0 ≤ 1 / 8 - K_gron * s := by
          have h1 : K_gron * s ≤ (1 / 8 : ℝ) / 2 :=
            (mul_le_mul_of_nonneg_left hs_mem.2 hK_gron_pos.le).trans hΔt_step_bd
          linarith
        have hM_const_nn : 0 ≤ (0 : ℝ) +
            (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal * C_err * Δt_step :=
          add_nonneg le_rfl (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC_err_nn)
            hΔt_step_pos.le)
        have hlim0 : |G t x₀ v₀| = 0 := by
          rw [← hts_eq]
          exact char_gronwall_zero_of_bound hcs_nn
            (fun ha_pt r ↦ phiAbs_nonneg ha_pt.le r)
            (fun r ↦ abs_nonneg r)
            continuous_abs
            (fun ha_pt r ↦ abs_le_phiAbs_add ha_pt.le r)
            (hG_cont s hs_mem) hM_const_nn (fun a ha ↦ hstep a ha s hs_mem) x₀ v₀
        have hdiff_eq0 :
            Real.sqrt (standardMaxwellian d v₀) * (h₁ t x₀ v₀ - h₂ t x₀ v₀) = 0 := by
          have hGeq : G t x₀ v₀ =
              Real.sqrt (standardMaxwellian d v₀) * (h₁ t x₀ v₀ - h₂ t x₀ v₀) := by
            simp only [G, f₁, f₂, maxwellianPerturbation_apply]
            ring
          rw [← hGeq]
          exact abs_eq_zero.mp hlim0
        rcases mul_eq_zero.mp hdiff_eq0 with hsq0 | hsub0
        · exact absurd hsq0 (sqrt_standardMaxwellian_pos v₀).ne'
        · exact sub_eq_zero.mp hsub0
  have hceil : t_target ≤ (Nat.ceil (t_target / Δt) : ℝ) * Δt :=
    (div_le_iff₀ hΔt_pos).mp (Nat.le_ceil _)
  exact hstep_ind (Nat.ceil (t_target / Δt)) t_target ⟨ht_target, le_rfl⟩ hceil x_in v_in

theorem exists_unique_villaniGuo_solution {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {N : ℕ} (hN : d + 2 ≤ N) :
    ∃ (δN CN lamStar : ℝ), 0 < δN ∧ 1 ≤ CN ∧ 0 < lamStar ∧
      ∀ (h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsVillaniGuoInitialPerturbation N δN h₀ →
          ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
            IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h ∧ h 0 = h₀ ∧
              (∀ h', IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h' → h' 0 = h₀ →
                ∀ t ≥ 0, h' t = h t) ∧
              ∀ t ≥ 0,
                phaseSobolevENorm N (h t) ≤
                  ENNReal.ofReal (CN * Real.exp (-lamStar * t)) * phaseSobolevENorm N h₀ ∧
                phaseSobolevNorm N (h t) ≤
                  CN * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀ := by
  obtain ⟨δN, CN, lamStar, hδN, hCN, hlamStar, hcand⟩ :=
    exists_global_sym_boltzmann_candidate hd hN hγ₀ hγ₁ hb
  refine ⟨δN, CN, lamStar, hδN, hCN, hlamStar, fun h₀ hh₀ ↦ ?_⟩
  obtain ⟨h, hh0, hbd, hdiff, hcd, hint, hpde, hdec⟩ := hcand hh₀
  have h0_nn : ∀ x v, 0 ≤ maxwellianPerturbation (h 0) x v := by
    rw [hh0]
    exact hh₀.1
  have hnn : ∀ t ≥ 0, ∀ x v, 0 ≤ maxwellianPerturbation (h t) x v :=
    maxwellianPerturbation_nonneg_of_global_candidate hd hγ₀ hγ₁ hb h0_nn hbd hdiff hcd hint
      hpde
  have hsol_sym : IsPeriodicBoltzmannSolution N (gradCutoffKernel γ (symCutoffProfile b)) h :=
    ⟨hnn, hbd, hdiff, hcd, hint, hpde⟩
  have hsol : IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h :=
    (isPeriodicBoltzmannSolution_gradCutoff_iff_sym hd hb h).mpr hsol_sym
  exact ⟨h, hsol, hh0, fun h' hs' hh'0 t ht ↦
    periodicBoltzmannSolution_unique hd hγ₀ hγ₁ hb hs' hsol (hh'0.trans hh0.symm) t ht,
    hdec⟩

end NonnegativityAndUniqueness

end MeasureTheory
