module

public import PaperLib.Analysis.CompressibleNavierStokes.VolumeBounds

import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Velocity and First-Derivative Bounds

This module establishes time-horizon-uniform pointwise bounds on the fluid velocity `u`,
the Bresch–Desjardins effective velocity `h`, the spatial derivative `∂_x v`, and the
`L²` bounds for `∂_x v` and `∂_x u` on any smooth slab solution `(v, u)` on `[0, T₁] × ℝ`
(`0 < T₁ ≤ T`) with admissible initial data `(v₀, u₀)`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section VelocityBounds

/-- Uniform `L^∞` bounds on the fluid velocity `u` and the Bresch–Desjardins effective velocity
`h` over all smooth slab solutions `(v, u)` on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`). -/
theorem uniform_velocity_bound
    {γ α v_minus u_minus v_plus u_plus T : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ c_T > 0, ∃ C_T > 0, ∃ B_T ≥ 0,
      ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
        0 < T₁ → T₁ ≤ T →
        IsSmoothSlabSolution γ α 0 T₁ v u →
        (∀ x, v (0, x) = v₀ x) →
        (∀ x, u (0, x) = u₀ x) →
        ∀ t ∈ Icc 0 T₁, ∀ x : ℝ,
          c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧ |u (t, x)| ≤ B_T ∧
            |bdEffectiveVelocity γ α 1 v u (t, x)| ≤ B_T := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c_T, hcT_pos, C_T, hCT_pos, hv_unif⟩ := uniform_volume_upper_bound hγ hα hαγ hT hinit
  obtain ⟨hd₀_bd, ⟨M_u0, hMu0_nn, hMu0_bd⟩⟩ := exists_bounds_of_admissible_init hinit
  obtain ⟨M_10, hM10_nn, hM10_bd⟩ := hd₀_bd 1 le_rfl
  rcases hinit with ⟨_, _, hv₀_cd, _, ⟨c₀, hc₀_pos, _, _, hv₀_bd⟩, _, _, _⟩
  let K_q : ℝ := c_T ^ (α - γ)
  have hKq_pos : 0 < K_q := Real.rpow_pos_of_pos hcT_pos _
  let lam : ℝ := 3 * K_q
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let M₀ : ℝ := M_u0 + γ * c₀ ^ (-α - 1) * M_10
  have hM0_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  let B_T : ℝ := M₀ * Real.exp (lam * T)
  refine ⟨c_T, hcT_pos, C_T, hCT_pos, B_T, by dsimp only [B_T]; positivity, ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hv0 hu0
  have hv_cc := hv_unif hT₁ hT₁_le hsol hv0 hu0
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, hM, hmass, hmom⟩
  obtain ⟨B_s, hBs_nn, hB_bd⟩ := hM 0
  obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := hM 1
  have hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s := fun t ht x ↦ by
    simpa only [iteratedDeriv_zero] using (hB_bd t ht x).2
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    lt_of_lt_of_le hc_s (hv_bd t ht x).1
  have hq_bd : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) ^ (α - γ) ∧ v (t, x) ^ (α - γ) ≤ K_q :=
    fun t ht x ↦ ⟨Real.rpow_pos_of_pos (hv_pos t ht x) _,
      Real.rpow_le_rpow_of_nonpos hcT_pos (hv_cc t ht x).1 (by linarith)⟩
  let h_eff : ℝ × ℝ → ℝ := bdEffectiveVelocity γ α 1 v u
  have hh_eq : ∀ q ∈ Icc 0 T₁ ×ˢ (univ : Set ℝ),
      h_eff q = u q - γ * v q ^ (-α - 1) * iteratedDeriv 1 (fun y ↦ v (q.1, y)) q.2 := by
    intro q hq
    have hv_sl := contDiff_snd_slice_slab hv_cd hq.1
    have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) hγ_pos.ne' hα.ne' u
      (p := q) (Eventually.of_forall fun y ↦ hv_pos q.1 hq.1 y)
      (hv_sl.differentiable (by simp) q.2)
    simpa only [h_eff, one_mul, iteratedDeriv_one] using hbd
  have hh_cd : ContDiffOn ℝ ∞ h_eff (Icc 0 T₁ ×ˢ univ) := by
    have hv1 := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1
    have hr := contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (-α - 1)
    exact (hu_cd.sub ((contDiffOn_const.mul hr).mul hv1)).congr hh_eq
  have hh0_bd : ∀ x, |h_eff (0, x)| ≤ M₀ := fun x ↦ by
    rw [hh_eq (0, x) ⟨left_mem_Icc.2 hT₁.le, mem_univ x⟩]
    have hv_eq : (fun y ↦ v (0, y)) = v₀ := funext hv0
    rw [hu0 x, hv0 x, hv_eq]
    have hv0_lo := (hv₀_bd x).1
    have hv0_p : 0 < v₀ x := lt_of_lt_of_le hc₀_pos hv0_lo
    have h1 : |u₀ x - γ * v₀ x ^ (-α - 1) * iteratedDeriv 1 v₀ x| ≤
        |u₀ x| + |γ * v₀ x ^ (-α - 1) * iteratedDeriv 1 v₀ x| := abs_sub _ _
    have h2 : |γ * v₀ x ^ (-α - 1) * iteratedDeriv 1 v₀ x| ≤ γ * c₀ ^ (-α - 1) * M_10 := by
      rw [abs_mul, abs_mul, abs_of_pos hγ_pos, abs_of_pos (Real.rpow_pos_of_pos hv0_p _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc₀_pos hv0_lo (by linarith)) hγ_pos.le)
        (hM10_bd x).1 (abs_nonneg _) (by positivity)
    dsimp only [M₀]
    linarith [hMu0_bd x]
  let w : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-lam * t) * u (t, x)
  let htld : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-lam * t) * h_eff (t, x)
  let S_set : Set ℝ := (fun p : ℝ × ℝ ↦ |w p.1 p.2|) '' (Icc 0 T₁ ×ˢ univ)
  have hS_ne : S_set.Nonempty := ⟨|w 0 0|, (0, 0), ⟨left_mem_Icc.2 hT₁.le, mem_univ 0⟩, rfl⟩
  have hS_bdd : BddAbove S_set := by
    refine ⟨B_s, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
    dsimp only [w]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    calc
      Real.exp (-lam * t) * |u (t, x)| ≤ 1 * B_s :=
        mul_le_mul hexp (hu_bd t ht x) (abs_nonneg _) zero_le_one
      _ = B_s := one_mul _
  let S : ℝ := sSup S_set
  have hw_le_S : ∀ t ∈ Icc 0 T₁, ∀ x, |w t x| ≤ S := fun t ht x ↦
    le_csSup hS_bdd ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
  have hS_nn : 0 ≤ S := (abs_nonneg (w 0 0)).trans (hw_le_S 0 (left_mem_Icc.2 hT₁.le) 0)
  let M_h : ℝ := max M₀ (S / 2)
  have hMh_nn : 0 ≤ M_h := le_trans hM0_nn (le_max_left _ _)
  have hhtld_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |htld t x| ≤ M_h := by
    intro t ht x
    let E : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, (lam + v (r, x) ^ (α - γ))
    have hvx_cont : ContinuousOn (fun s ↦ v (s, x)) (Icc 0 T₁) :=
      hv_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩
    have hq_cont : ContinuousOn (fun s ↦ lam + v (s, x) ^ (α - γ)) (Icc 0 T₁) :=
      continuousOn_const.add fun s hs ↦ (hvx_cont s hs).rpow_const (Or.inl (hv_pos s hs x).ne')
    have hE_cont : ContinuousOn E (Icc 0 T₁) := by
      have hint : IntegrableOn (fun r ↦ lam + v (r, x) ^ (α - γ)) (uIcc 0 T₁) volume := by
        rw [uIcc_of_le hT₁.le]; exact hq_cont.integrableOn_Icc
      simpa only [uIcc_of_le hT₁.le] using intervalIntegral.continuousOn_primitive_interval hint
    have hhtld_cont : ContinuousOn (fun s ↦ htld s x) (Icc 0 T₁) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hh_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, mem_univ x⟩)
    have hhtld_hd : ∀ s ∈ Ioo 0 T₁, HasDerivAt (fun r ↦ htld r x)
        (-(lam + v (s, x) ^ (α - γ)) * htld s x + v (s, x) ^ (α - γ) * w s x) s := by
      intro s hs
      have hs_icc := Ioo_subset_Icc_self hs
      have hnhds := Icc_mem_nhds hs.1 hs.2
      have hdt_h : HasDerivAt (fun r ↦ h_eff (r, x))
          (v (s, x) ^ (α - γ) * (u (s, x) - h_eff (s, x))) s := by
        have hdw := hasDerivWithinAt_bdEffectiveVelocity_slab hγ_pos hα hT₁ hv_cd hu_cd hv_pos
          hmass hmom hs_icc x
        have hv_sl := contDiff_snd_slice_slab hv_cd hs_icc
        have hdv : HasDerivAt (fun y ↦ v (s, y)) (deriv (fun y ↦ v (s, y)) x) x :=
          (hv_sl.differentiable (by simp) x).hasDerivAt
        have hr := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos s hs_icc x).ne') (p := -γ)).comp
          x hdv
        have hdr : -deriv (fun y ↦ v (s, y) ^ (-γ)) x =
            v (s, x) ^ (α - γ) * (u (s, x) - h_eff (s, x)) := by
          have h1 : deriv (fun y ↦ v (s, y) ^ (-γ)) x =
              (-γ) * v (s, x) ^ (-γ - 1) * deriv (fun y ↦ v (s, y)) x := by
            simpa only [Function.comp_def] using hr.deriv
          have h2 : u (s, x) - h_eff (s, x) =
              γ * v (s, x) ^ (-α - 1) * deriv (fun y ↦ v (s, y)) x := by
            have he := hh_eq (s, x) ⟨hs_icc, mem_univ x⟩
            rw [iteratedDeriv_one] at he; linarith
          have hp : v (s, x) ^ (α - γ) * v (s, x) ^ (-α - 1) = v (s, x) ^ (-γ - 1) := by
            rw [← Real.rpow_add (hv_pos s hs_icc x)]; congr 1; ring
          rw [h1, h2]
          calc
            -((-γ) * v (s, x) ^ (-γ - 1) * deriv (fun y ↦ v (s, y)) x) =
                γ * v (s, x) ^ (-γ - 1) * deriv (fun y ↦ v (s, y)) x := by ring
            _ = γ * (v (s, x) ^ (α - γ) * v (s, x) ^ (-α - 1)) * deriv (fun y ↦ v (s, y)) x := by
                rw [hp]
            _ = v (s, x) ^ (α - γ) * (γ * v (s, x) ^ (-α - 1) * deriv (fun y ↦ v (s, y)) x) := by
                ring
        rw [hdr] at hdw
        exact hdw.hasDerivAt hnhds
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) s := by
        have h1 : HasDerivAt (fun r ↦ Real.exp (-lam * r))
            (Real.exp (-lam * s) * (-lam * 1)) s := by
          simpa only [id_eq] using ((hasDerivAt_id s).const_mul (-lam)).exp
        exact h1.congr_deriv (by ring)
      refine (hexp_d.fun_mul hdt_h).congr_deriv ?_
      dsimp only [htld, w]; ring
    have hsign_bd : ∀ σ : ℝ, |σ| = 1 → σ * htld t x ≤ M_h := by
      intro σ hσ
      let ψ : ℝ → ℝ := fun s ↦ Real.exp (E s) * (σ * htld s x - M_h)
      have hψ_cont : ContinuousOn ψ (Icc 0 T₁) :=
        (Real.continuous_exp.comp_continuousOn hE_cont).mul
          ((continuousOn_const.mul hhtld_cont).sub continuousOn_const)
      have hψ_hd : ∀ s ∈ Ioo 0 T₁, HasDerivAt ψ
          (Real.exp (E s) * (σ * v (s, x) ^ (α - γ) * w s x -
            (lam + v (s, x) ^ (α - γ)) * M_h)) s := by
        intro s hs
        have hnhds := Icc_mem_nhds hs.1 hs.2
        have hE_d : HasDerivAt E (lam + v (s, x) ^ (α - γ)) s := by
          have hint : IntervalIntegrable (fun r ↦ lam + v (r, x) ^ (α - γ)) volume 0 s :=
            (hq_cont.mono (by
              rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
          exact intervalIntegral.integral_hasDerivAt_right hint
            ((hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
            (hq_cont.continuousAt hnhds)
        refine ((hE_d.exp).fun_mul (((hhtld_hd s hs).const_mul σ).sub_const M_h)).congr_deriv ?_
        ring
      have hanti : AntitoneOn ψ (Icc 0 T₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₁) hψ_cont ?_ ?_
        · rw [interior_Icc]
          exact fun s hs ↦ (hψ_hd s hs).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro s hs
          rw [(hψ_hd s hs).deriv]
          have hs_icc := Ioo_subset_Icc_self hs
          have hqs := hq_bd s hs_icc x
          have h1 : σ * v (s, x) ^ (α - γ) * w s x ≤ K_q * S := by
            have habs : |σ * v (s, x) ^ (α - γ) * w s x| ≤ K_q * S := by
              rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hqs.1]
              exact mul_le_mul hqs.2 (hw_le_S s hs_icc x) (abs_nonneg _) hKq_pos.le
            exact (le_abs_self _).trans habs
          have h2 : K_q * S ≤ (lam + v (s, x) ^ (α - γ)) * M_h := by
            have hMh_ge : S / 2 ≤ M_h := le_max_right _ _
            have h3 : lam * (S / 2) ≤ (lam + v (s, x) ^ (α - γ)) * M_h :=
              mul_le_mul (by linarith [hqs.1]) hMh_ge (by linarith) (by linarith [hqs.1])
            dsimp only [lam] at h3
            nlinarith [hKq_pos, hS_nn]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hle0 : ψ t ≤ ψ 0 := hanti (left_mem_Icc.2 hT₁.le) ht ht.1
      have hψ0_le : ψ 0 ≤ 0 := by
        dsimp only [ψ, E, htld]
        rw [intervalIntegral.integral_same, Real.exp_zero, one_mul, mul_zero, Real.exp_zero,
          one_mul]
        have h1 : σ * h_eff (0, x) ≤ M₀ := by
          have habs : |σ * h_eff (0, x)| ≤ M₀ := by
            rw [abs_mul, hσ, one_mul]; exact hh0_bd x
          exact (le_abs_self _).trans habs
        linarith [le_max_left M₀ (S / 2)]
      have hprod_le : Real.exp (E t) * (σ * htld t x - M_h) ≤ 0 := hle0.trans hψ0_le
      have hsub_le : σ * htld t x - M_h ≤ 0 :=
        nonpos_of_mul_nonpos_right hprod_le (Real.exp_pos _)
      linarith
    exact abs_le.2 ⟨by linarith [hsign_bd (-1) (by norm_num)],
      by linarith [hsign_bd 1 (by norm_num)]⟩
  let a : ℝ → ℝ → ℝ := fun t x ↦ γ * v (t, x) ^ (-α - 1)
  let b : ℝ → ℝ → ℝ := fun t x ↦ -γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x
  let c : ℝ → ℝ → ℝ := fun t x ↦ v (t, x) ^ (α - γ) - lam
  have hw_sign_bd : ∀ σ : ℝ, |σ| = 1 → ∀ t ∈ Icc 0 T₁, ∀ x, σ * w t x ≤ M_h := by
    intro σ hσ
    refine PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := a) (b := b) (c := c) (u := fun t x ↦ σ * w t x) (v := fun _ _ ↦ M_h)
      (Lam := γ * c_s ^ (-α - 1)) (β := γ * (α + 1) * c_s ^ (-α - 2) * M₁) (γ := 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht x
      exact (mul_pos hγ_pos
        (Real.rpow_pos_of_pos (hv_pos t (Ioo_subset_Icc_self ht) x) _)).le
    · intro t ht x
      have h1 : γ * v (t, x) ^ (-α - 1) ≤ γ * c_s ^ (-α - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t (Ioo_subset_Icc_self ht) x).1 (by linarith))
          hγ_pos.le
      nlinarith [sq_nonneg x, show 0 ≤ γ * c_s ^ (-α - 1) by positivity]
    · intro t ht x
      have ht_icc := Ioo_subset_Icc_self ht
      have hvx_p := hv_pos t ht_icc x
      dsimp only [b]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hγ_pos,
        abs_of_pos (by linarith : 0 < α + 1), abs_of_pos (Real.rpow_pos_of_pos hvx_p _)]
      have h1 : γ * (α + 1) * v (t, x) ^ (-α - 2) ≤ γ * (α + 1) * c_s ^ (-α - 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht_icc x).1 (by linarith)) (by positivity)
      have h2 : |deriv (fun y ↦ v (t, y)) x| ≤ M₁ := by
        simpa only [iteratedDeriv_one] using (hM₁_bd t ht_icc x).1
      have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      nlinarith [abs_nonneg x, show 0 ≤ γ * (α + 1) * c_s ^ (-α - 2) * M₁ by positivity]
    · intro t ht x
      dsimp only [c, lam]
      linarith [(hq_bd t (Ioo_subset_Icc_self ht) x).2]
    · exact (continuousOn_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
          hu_cd.continuousOn))
    · exact continuousOn_const
    · refine ⟨B_s - M_h, ?_⟩
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      dsimp only [Function.uncurry, Pi.sub_apply, w]
      have habs : |σ * (Real.exp (-lam * t) * u (t, x))| ≤ B_s := by
        rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
        calc
          Real.exp (-lam * t) * |u (t, x)| ≤ 1 * B_s :=
            mul_le_mul hexp (hu_bd t ht x) (abs_nonneg _) zero_le_one
          _ = B_s := one_mul _
      linarith [(le_abs_self _).trans habs]
    · intro t ht x
      have hu_sl := contDiff_snd_slice_slab hu_cd (Ioo_subset_Icc_self ht)
      exact ((contDiff_const.mul (contDiff_const.mul hu_sl)).of_le (by simp)).contDiffAt
    · intro _ _ _; exact contDiffAt_const
    · intro t ht x
      have hdw := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 0 t
        (Ioo_subset_Icc_self ht) x
      simp only [iteratedDeriv_zero] at hdw
      have hut := hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hexp := ((hasDerivAt_id t).const_mul (-lam)).exp
      exact ((hexp.fun_mul hut).const_mul σ).differentiableAt
    · intro _ _ _; exact differentiableAt_const _
    · intro t ht x
      have ht_icc := Ioo_subset_Icc_self ht
      have hnhds := Icc_mem_nhds ht.1 ht.2
      have hv_sl := contDiff_snd_slice_slab hv_cd ht_icc
      have hu_sl := contDiff_snd_slice_slab hu_cd ht_icc
      have hmom_val : deriv (fun s ↦ u (s, x)) t =
          a t x * deriv (deriv (fun y ↦ u (t, y))) x + b t x * deriv (fun y ↦ u (t, y)) x +
            v (t, x) ^ (α - γ) * (u (t, x) - h_eff (t, x)) := by
        have hdw := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 0 t ht_icc x
        simp only [iteratedDeriv_zero] at hdw
        have hut_eq : deriv (fun s ↦ u (s, x)) t = derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t :=
          (hdw.hasDerivAt hnhds).deriv
        rw [hut_eq]
        have hm := hmom t ht_icc x
        have hvisc : (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
            deriv (fun z ↦ u (t, z)) y) =
            fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y := by
          ext y; rw [polytropicViscosity_div_self γ α (hv_pos t ht_icc y)]
        have hpress : (fun y ↦ polytropicPressure γ (v (t, y))) = fun y ↦ v (t, y) ^ (-γ) := by
          ext y; exact polytropicPressure_apply γ (v (t, y))
        rw [hvisc, hpress] at hm
        have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) x) x :=
          (hv_sl.differentiable (by simp) x).hasDerivAt
        have hdu2 : HasDerivAt (fun y ↦ deriv (fun z ↦ u (t, z)) y)
            (deriv (deriv (fun y ↦ u (t, y))) x) x :=
          ((contDiff_infty_iff_deriv.1 hu_sl).2.differentiable (by simp) x).hasDerivAt
        have hr1 : HasDerivAt (fun y ↦ γ * v (t, y) ^ (-α - 1))
            (γ * ((-α - 1) * v (t, x) ^ (-α - 1 - 1) * deriv (fun y ↦ v (t, y)) x)) x := by
          simpa only [Function.comp_def] using
            ((Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht_icc x).ne')
              (p := -α - 1)).comp x hdv).const_mul γ
        have hr2 := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht_icc x).ne')
          (p := -γ)).comp x hdv
        have hd_visc : deriv (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) x =
            a t x * deriv (deriv (fun y ↦ u (t, y))) x + b t x * deriv (fun y ↦ u (t, y)) x := by
          rw [(hr1.fun_mul hdu2).deriv, show (-α - 1 - 1 : ℝ) = -α - 2 by ring]
          dsimp only [a, b]; ring
        have hd_press : deriv (fun y ↦ v (t, y) ^ (-γ)) x =
            -(v (t, x) ^ (α - γ) * (u (t, x) - h_eff (t, x))) := by
          have h1 : deriv (fun y ↦ v (t, y) ^ (-γ)) x =
              (-γ) * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x := by
            simpa only [Function.comp_def] using hr2.deriv
          have h2 : u (t, x) - h_eff (t, x) =
              γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x := by
            have he := hh_eq (t, x) ⟨ht_icc, mem_univ x⟩
            rw [iteratedDeriv_one] at he; linarith
          have hp : v (t, x) ^ (α - γ) * v (t, x) ^ (-α - 1) = v (t, x) ^ (-γ - 1) := by
            rw [← Real.rpow_add (hv_pos t ht_icc x)]; congr 1; ring
          rw [h1, h2]
          calc
            (-γ) * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x =
                -(γ * (v (t, x) ^ (α - γ) * v (t, x) ^ (-α - 1)) *
                  deriv (fun y ↦ v (t, y)) x) := by rw [hp]; ring
            _ = -(v (t, x) ^ (α - γ) *
                  (γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x)) := by ring
        rw [hd_visc, hd_press] at hm
        linarith
      have hwt : deriv (fun s ↦ σ * w s x) t =
          σ * (-lam * Real.exp (-lam * t) * u (t, x) +
            Real.exp (-lam * t) * deriv (fun s ↦ u (s, x)) t) := by
        have hdw := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 0 t ht_icc x
        simp only [iteratedDeriv_zero] at hdw
        have hut := hdw.hasDerivAt hnhds
        have hexp : HasDerivAt (fun r ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * t)) t := by
          have h1 : HasDerivAt (fun r ↦ Real.exp (-lam * r))
              (Real.exp (-lam * t) * (-lam * 1)) t := by
            simpa only [id_eq] using ((hasDerivAt_id t).const_mul (-lam)).exp
          exact h1.congr_deriv (by ring)
        have hd := (hexp.fun_mul hut).const_mul σ
        rw [hd.deriv, hut.deriv]
      have hwx : deriv (fun y ↦ σ * w t y) x =
          σ * Real.exp (-lam * t) * deriv (fun y ↦ u (t, y)) x := by
        have heq : (fun y ↦ σ * w t y) = fun y ↦ (σ * Real.exp (-lam * t)) * u (t, y) := by
          ext y; dsimp only [w]; ring
        rw [heq, deriv_const_mul _ (hu_sl.differentiable (by simp) x)]
      have hwxx : deriv (deriv (fun y ↦ σ * w t y)) x =
          σ * Real.exp (-lam * t) * deriv (deriv (fun y ↦ u (t, y))) x := by
        have heq : deriv (fun y ↦ σ * w t y) =
            fun y ↦ (σ * Real.exp (-lam * t)) * deriv (fun z ↦ u (t, z)) y := by
          ext y
          have h1 : (fun z ↦ σ * w t z) = fun z ↦ (σ * Real.exp (-lam * t)) * u (t, z) := by
            ext z; dsimp only [w]; ring
          rw [h1, deriv_const_mul _ (hu_sl.differentiable (by simp) y)]
        rw [heq,
          deriv_const_mul _ ((contDiff_infty_iff_deriv.1 hu_sl).2.differentiable (by simp) x)]
      have hM_d1 : deriv (fun _ : ℝ ↦ M_h) x = 0 := deriv_const x M_h
      have hM_d2 : deriv (deriv (fun _ : ℝ ↦ M_h)) x = 0 := by
        have heq : deriv (fun _ : ℝ ↦ M_h) = fun _ ↦ (0 : ℝ) := by ext y; exact deriv_const y M_h
        rw [heq]; exact deriv_const x 0
      rw [hwt, hmom_val, hwx, hwxx, deriv_const, hM_d1, hM_d2]
      have hlhs_eq : σ * (-lam * Real.exp (-lam * t) * u (t, x) +
            Real.exp (-lam * t) * (a t x * deriv (deriv (fun y ↦ u (t, y))) x +
              b t x * deriv (fun y ↦ u (t, y)) x +
              v (t, x) ^ (α - γ) * (u (t, x) - h_eff (t, x)))) -
          (a t x * (σ * Real.exp (-lam * t) * deriv (deriv (fun y ↦ u (t, y))) x) +
            b t x * (σ * Real.exp (-lam * t) * deriv (fun y ↦ u (t, y)) x) +
            c t x * (σ * w t x)) =
          -σ * v (t, x) ^ (α - γ) * htld t x := by
        dsimp only [w, htld, c]; ring
      rw [hlhs_eq]
      have hrhs_eq : (0 : ℝ) - (a t x * 0 + b t x * 0 + c t x * M_h) =
          (lam - v (t, x) ^ (α - γ)) * M_h := by
        dsimp only [c]; ring
      rw [hrhs_eq]
      have hqt := hq_bd t ht_icc x
      have h1 : -σ * v (t, x) ^ (α - γ) * htld t x ≤ K_q * M_h := by
        have habs : |-σ * v (t, x) ^ (α - γ) * htld t x| ≤ K_q * M_h := by
          rw [abs_mul, abs_mul, abs_neg, hσ, one_mul, abs_of_pos hqt.1]
          exact mul_le_mul hqt.2 (hhtld_bd t ht_icc x) (abs_nonneg _) hKq_pos.le
        exact (le_abs_self _).trans habs
      have h2 : K_q * M_h ≤ (lam - v (t, x) ^ (α - γ)) * M_h := by
        dsimp only [lam]
        exact mul_le_mul_of_nonneg_right (by linarith [hqt.2]) hMh_nn
      exact h1.trans h2
    · intro x
      dsimp only [w]
      rw [mul_zero, Real.exp_zero, one_mul, hu0 x]
      have h1 : |σ * u₀ x| ≤ M₀ := by
        rw [abs_mul, hσ, one_mul]
        dsimp only [M₀]
        linarith [hMu0_bd x, show 0 ≤ γ * c₀ ^ (-α - 1) * M_10 by positivity]
      exact ((le_abs_self _).trans h1).trans (le_max_left _ _)
  have hw_le_Mh : ∀ t ∈ Icc 0 T₁, ∀ x, |w t x| ≤ M_h := fun t ht x ↦
    abs_le.2 ⟨by linarith [hw_sign_bd (-1) (by norm_num) t ht x],
      by linarith [hw_sign_bd 1 (by norm_num) t ht x]⟩
  have hS_le_Mh : S ≤ M_h := csSup_le hS_ne <| by
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩; exact hw_le_Mh t ht x
  have hS_le_M0 : S ≤ M₀ := by
    dsimp only [M_h] at hS_le_Mh
    rcases le_max_iff.1 hS_le_Mh with h1 | h2
    · exact h1
    · linarith
  have hMh_le_M0 : M_h ≤ M₀ := max_le le_rfl (by linarith)
  intro t ht x
  have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have hexp_le : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hT₁_le) hlam_pos.le)
  have hu_le : |u (t, x)| ≤ B_T := by
    have h1 : Real.exp (-lam * t) * |u (t, x)| ≤ M₀ := by
      have h2 := (hw_le_Mh t ht x).trans hMh_le_M0
      dsimp only [w] at h2
      rwa [abs_mul, abs_of_pos hexp_pos] at h2
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * t)).le
    have hcancel : Real.exp (lam * t) * (Real.exp (-lam * t) * |u (t, x)|) = |u (t, x)| := by
      rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul.trans (by dsimp only [B_T]; nlinarith)
  have hh_le : |h_eff (t, x)| ≤ B_T := by
    have h1 : Real.exp (-lam * t) * |h_eff (t, x)| ≤ M₀ := by
      have h2 := (hhtld_bd t ht x).trans hMh_le_M0
      dsimp only [htld] at h2
      rwa [abs_mul, abs_of_pos hexp_pos] at h2
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * t)).le
    have hcancel :
        Real.exp (lam * t) * (Real.exp (-lam * t) * |h_eff (t, x)|) = |h_eff (t, x)| := by
      rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul.trans (by dsimp only [B_T]; nlinarith)
  exact ⟨(hv_cc t ht x).1, (hv_cc t ht x).2, hu_le, hh_le⟩

/-- Bundled time-horizon-uniform bounds on `v`, `u`, `h`, `∂_x v` (both `L^∞` and `L²`), and
the spacetime `L²` integral of `∂_x u` for smooth slab solutions on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`). -/
theorem uniform_volume_and_energy_bounds
    {γ α v_minus u_minus v_plus u_plus T : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ c_T > 0, ∃ C_T > 0, ∃ B_T ≥ 0, ∃ M_v1_inf ≥ 0, ∃ M_v1 ≥ 0, ∃ M_u1_int ≥ 0,
      ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
        0 < T₁ → T₁ ≤ T →
        IsSmoothSlabSolution γ α 0 T₁ v u →
        (∀ x, v (0, x) = v₀ x) →
        (∀ x, u (0, x) = u₀ x) →
        ∀ t ∈ Icc 0 T₁,
          (∀ x : ℝ, c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧ |u (t, x)| ≤ B_T ∧
            |bdEffectiveVelocity γ α 1 v u (t, x)| ≤ B_T ∧
            |deriv (fun y ↦ v (t, y)) x| ≤ M_v1_inf) ∧
          (∫ x : ℝ, deriv (fun y ↦ v (t, y)) x ^ 2) ≤ M_v1 ∧
          (∫ s in (0 : ℝ)..t, ∫ x : ℝ, deriv (fun z ↦ u (s, z)) x ^ 2) ≤ M_u1_int := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hv_m : 0 < v_minus := hinit.1
  have hv_p : 0 < v_plus := hinit.2.1
  obtain ⟨c_T, hcT_pos, C_T, hCT_pos, B_T, hBT_nn, hpt_unif⟩ :=
    uniform_velocity_bound hγ hα hαγ hT hinit
  obtain ⟨M_E, hME_nn, hME_unif⟩ := uniform_energy_and_bd_bounds hγ hα hαγ hT hinit
  let M_v1_inf : ℝ := (C_T ^ (α + 1) / γ) * (2 * B_T)
  let M_v1 : ℝ := 8 * (C_T ^ (α + 1) / γ) ^ 2 * M_E
  let M_u1_int : ℝ := (2 / γ) * C_T ^ (α + 1) * M_E
  refine ⟨c_T, hcT_pos, C_T, hCT_pos, B_T, hBT_nn,
    M_v1_inf, by dsimp only [M_v1_inf]; positivity,
    M_v1, by dsimp only [M_v1]; positivity,
    M_u1_int, by dsimp only [M_u1_int]; positivity, ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hv0 hu0 t ht
  have hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u := by
    rcases hinit with ⟨_, _, _, _, _, hv₀_hl, hu₀_hl, hd₀_lp⟩
    refine propagate_slab_admissibility hγ_pos hα hv_m hv_p hT₁ hsol
      (by simpa only [hv0] using hv₀_hl) (by simpa only [hu0] using hu₀_hl) fun k hk ↦ ?_
    have hv_eq : (fun y ↦ v (0, y)) = v₀ := funext hv0
    have hu_eq : (fun y ↦ u (0, y)) = u₀ := funext hu0
    rw [hv_eq, hu_eq]
    exact ⟨(hd₀_lp k hk).1, (hd₀_lp k hk).2.2.1⟩
  have hpt_all := hpt_unif hT₁ hT₁_le hsol hv0 hu0
  have hME_t := hME_unif hT₁ hT₁_le hsol hv0 hu0 t ht
  obtain ⟨_, _, huU_mem, huU_le, hhU_mem, hhU_le, hD1_le⟩ :=
    slab_energy_components_le hγ hα hv_m hv_p hT₁ hsol hadm ht hME_t.1 hME_t.2
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, _, _, hv_bd⟩, hM, hmass, hmom⟩
  have hv_pos : ∀ s ∈ Icc 0 T₁, ∀ x, 0 < v (s, x) := fun s hs x ↦
    lt_of_lt_of_le hc_s (hv_bd s hs x).1
  have hvx_eq : ∀ x, deriv (fun y ↦ v (t, y)) x =
      (v (t, x) ^ (α + 1) / γ) * (u (t, x) - bdEffectiveVelocity γ α 1 v u (t, x)) := fun x ↦ by
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) (v := v) hγ_pos.ne' hα.ne' u
      (p := (t, x)) (Eventually.of_forall (hv_pos t ht)) (hv_sl.differentiable (by simp) x)
    have hpos := hv_pos t ht x
    have hmul : v (t, x) ^ (α + 1) * v (t, x) ^ (-α - 1) = 1 := by
      rw [← Real.rpow_add hpos, show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero]
    rw [hbd, one_mul]
    have hne : γ ≠ 0 := hγ_pos.ne'
    calc
      deriv (fun y ↦ v (t, y)) x = 1 * deriv (fun y ↦ v (t, y)) x := (one_mul _).symm
      _ = (v (t, x) ^ (α + 1) * v (t, x) ^ (-α - 1)) * deriv (fun y ↦ v (t, y)) x := by rw [hmul]
      _ = (v (t, x) ^ (α + 1) / γ) *
            (u (t, x) - (u (t, x) - γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x)) := by
          field_simp [hne]; ring
  have hvx_inf : ∀ x, |deriv (fun y ↦ v (t, y)) x| ≤ M_v1_inf := fun x ↦ by
    have hptx := hpt_all t ht x
    rw [hvx_eq x, abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _) hγ_pos)]
    have h1 : v (t, x) ^ (α + 1) / γ ≤ C_T ^ (α + 1) / γ :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (hv_pos t ht x).le hptx.2.1 (by linarith)) hγ_pos.le
    have h2 : |u (t, x) - bdEffectiveVelocity γ α 1 v u (t, x)| ≤ 2 * B_T := by
      linarith [abs_sub (u (t, x)) (bdEffectiveVelocity γ α 1 v u (t, x)), hptx.2.2.1, hptx.2.2.2]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  obtain ⟨K₁, _, hK₁_bd⟩ := hadm.2 1 le_rfl
  have hvx_l2 : (∫ x : ℝ, deriv (fun y ↦ v (t, y)) x ^ 2) ≤ M_v1 := by
    have hvx_sq_int : Integrable (fun x ↦ deriv (fun y ↦ v (t, y)) x ^ 2) volume := by
      simpa only [iteratedDeriv_one] using (hK₁_bd t ht).1.integrable_sq
    have hdom : Integrable (fun x ↦ 2 * (C_T ^ (α + 1) / γ) ^ 2 *
        ((u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
          (bdEffectiveVelocity γ α 1 v u (t, x) -
            eulerianRefVel u_minus u_plus v u (t, x)) ^ 2)) volume :=
      (huU_mem.integrable_sq.add hhU_mem.integrable_sq).const_mul _
    have hpt_sq : ∀ x, deriv (fun y ↦ v (t, y)) x ^ 2 ≤ 2 * (C_T ^ (α + 1) / γ) ^ 2 *
        ((u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
          (bdEffectiveVelocity γ α 1 v u (t, x) -
            eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) := fun x ↦ by
      rw [hvx_eq x, mul_pow]
      have h1 : (v (t, x) ^ (α + 1) / γ) ^ 2 ≤ (C_T ^ (α + 1) / γ) ^ 2 :=
        pow_le_pow_left₀ (by have := hv_pos t ht x; positivity)
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (hv_pos t ht x).le (hpt_all t ht x).2.1 (by linarith)) hγ_pos.le) 2
      set a := u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)
      set b := bdEffectiveVelocity γ α 1 v u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)
      have hdiff : u (t, x) - bdEffectiveVelocity γ α 1 v u (t, x) = a - b := by
        dsimp only [a, b]; ring
      rw [hdiff]
      have h2 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      calc
        (v (t, x) ^ (α + 1) / γ) ^ 2 * (a - b) ^ 2 ≤
            (C_T ^ (α + 1) / γ) ^ 2 * (2 * (a ^ 2 + b ^ 2)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = 2 * (C_T ^ (α + 1) / γ) ^ 2 * (a ^ 2 + b ^ 2) := by ring
    calc
      ∫ x : ℝ, deriv (fun y ↦ v (t, y)) x ^ 2 ≤ ∫ x : ℝ, 2 * (C_T ^ (α + 1) / γ) ^ 2 *
          ((u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
            (bdEffectiveVelocity γ α 1 v u (t, x) -
              eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) :=
        integral_mono hvx_sq_int hdom hpt_sq
      _ = 2 * (C_T ^ (α + 1) / γ) ^ 2 *
          ((∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) +
            (∫ x : ℝ, (bdEffectiveVelocity γ α 1 v u (t, x) -
              eulerianRefVel u_minus u_plus v u (t, x)) ^ 2)) := by
        rw [integral_const_mul, integral_add huU_mem.integrable_sq hhU_mem.integrable_sq]
      _ ≤ 2 * (C_T ^ (α + 1) / γ) ^ 2 * (2 * M_E + 2 * M_E) :=
        mul_le_mul_of_nonneg_left (add_le_add huU_le hhU_le) (by positivity)
      _ = M_v1 := by dsimp only [M_v1]; ring
  have hux_int : (∫ s in (0 : ℝ)..t, ∫ x : ℝ, deriv (fun z ↦ u (s, z)) x ^ 2) ≤ M_u1_int := by
    obtain ⟨M₁, _, hM₁_bd⟩ := hM 1
    obtain ⟨_, ⟨K_utx, _, hKutx_bd⟩⟩ :=
      slab_ut_and_utx_l2 hγ hα hT₁ hc_s hv_cd hu_cd hv_bd hM hmom hadm
    have hux_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
        (Icc 0 T₁ ×ˢ univ) := by
      have h := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1
      simpa only [iteratedDeriv_one] using h
    have hux_sq_l2 : ∀ s ∈ Icc 0 T₁,
        MemLp (fun x ↦ deriv (fun z ↦ u (s, z)) x) 2 volume ∧
          (∫ x : ℝ, deriv (fun z ↦ u (s, z)) x ^ 2) ≤ K₁ := fun s hs ↦ by
      have h1 : MemLp (fun x ↦ deriv (fun z ↦ u (s, z)) x) 2 volume := by
        simpa only [iteratedDeriv_one] using (hK₁_bd s hs).2.1
      refine ⟨h1, ?_⟩
      have h2 := (integral_mono (hK₁_bd s hs).2.1.integrable_sq
        ((hK₁_bd s hs).1.integrable_sq.add (hK₁_bd s hs).2.1.integrable_sq)
        fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans (hK₁_bd s hs).2.2
      simpa only [iteratedDeriv_one] using h2
    have hcont_1 : ContinuousOn (fun s ↦ ∫ x : ℝ, (1 : ℝ) * v (s, x) ^ (0 : ℝ) *
        deriv (fun z ↦ u (s, z)) x ^ 2) (Icc 0 T₁) :=
      continuousOn_integral_rpow_mul_sq hT₁ hc_s hv_cd hux_cd hv_bd
        (fun s hs x ↦ by rw [hmass s hs x, ← iteratedDeriv_one]; exact (hM₁_bd s hs x).2)
        (fun s hs x ↦ by rw [← iteratedDeriv_one]; exact (hM₁_bd s hs x).2)
        hux_sq_l2 hKutx_bd
    have hcont_ux : ContinuousOn (fun s ↦ ∫ x : ℝ, deriv (fun z ↦ u (s, z)) x ^ 2) (Icc 0 T₁) := by
      simpa only [Real.rpow_zero, one_mul] using hcont_1
    have hcont_D : ContinuousOn (fun s ↦ ∫ x : ℝ, (1 / 2) * γ * v (s, x) ^ (-α - 1) *
        deriv (fun z ↦ u (s, z)) x ^ 2) (Icc 0 T₁) :=
      continuousOn_integral_rpow_mul_sq hT₁ hc_s hv_cd hux_cd hv_bd
        (fun s hs x ↦ by rw [hmass s hs x, ← iteratedDeriv_one]; exact (hM₁_bd s hs x).2)
        (fun s hs x ↦ by rw [← iteratedDeriv_one]; exact (hM₁_bd s hs x).2)
        hux_sq_l2 hKutx_bd
    have hcoeff_pos : 0 < (1 / 2) * γ * C_T ^ (-α - 1) := by positivity
    have hmono : ∫ s in (0 : ℝ)..t, ((1 / 2) * γ * C_T ^ (-α - 1)) *
          (∫ x : ℝ, deriv (fun z ↦ u (s, z)) x ^ 2) ≤
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
          (1 / 2) * γ * v (s, x) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) x ^ 2 := by
      refine intervalIntegral.integral_mono_on ht.1
        ((continuousOn_const.mul hcont_ux).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
        (hcont_D.mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
        fun s hs ↦ ?_
      have hs_icc : s ∈ Icc 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
      rw [← integral_const_mul]
      have hD_int_s : Integrable (fun x ↦ (1 / 2) * γ * v (s, x) ^ (-α - 1) *
          deriv (fun z ↦ u (s, z)) x ^ 2) volume := by
        have hv_sl := contDiff_snd_slice_slab hv_cd hs_icc
        have hu_sl := contDiff_snd_slice_slab hu_cd hs_icc
        have hcont : Continuous (fun x ↦ (1 / 2) * γ * v (s, x) ^ (-α - 1) *
            deriv (fun z ↦ u (s, z)) x ^ 2) :=
          (continuous_const.mul (hv_sl.continuous.rpow_const fun x ↦
            Or.inl (hv_pos s hs_icc x).ne')).mul
            (((contDiff_infty_iff_deriv.1 hu_sl).2).continuous.pow 2)
        refine ((hux_sq_l2 s hs_icc).1.integrable_sq.const_mul
            ((1 / 2) * γ * c_s ^ (-α - 1))).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have hvx_p := Real.rpow_pos_of_pos (hv_pos s hs_icc x) (-α - 1)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd s hs_icc x).1 (by linarith)) (by positivity))
          (sq_nonneg _)
      refine integral_mono ((hux_sq_l2 s hs_icc).1.integrable_sq.const_mul _) hD_int_s fun x ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hv_pos s hs_icc x) (hpt_all s hs_icc x).2.1 (by linarith))
          (by positivity))
        (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hle := hmono.trans hD1_le
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (2 / γ) * C_T ^ (α + 1) by positivity)
    have hcancel : (2 / γ) * C_T ^ (α + 1) * ((1 / 2) * γ * C_T ^ (-α - 1)) = 1 := by
      have hp : C_T ^ (α + 1) * C_T ^ (-α - 1) = 1 := by
        rw [← Real.rpow_add hCT_pos, show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero]
      have hne : γ ≠ 0 := hγ_pos.ne'
      calc
        (2 / γ) * C_T ^ (α + 1) * ((1 / 2) * γ * C_T ^ (-α - 1)) =
            ((2 / γ) * ((1 / 2) * γ)) * (C_T ^ (α + 1) * C_T ^ (-α - 1)) := by ring
        _ = 1 * 1 := by rw [hp]; field_simp [hne]
        _ = 1 := one_mul 1
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  exact ⟨fun x ↦ ⟨(hpt_all t ht x).1, (hpt_all t ht x).2.1, (hpt_all t ht x).2.2.1,
    (hpt_all t ht x).2.2.2, hvx_inf x⟩, hvx_l2, hux_int⟩

end VelocityBounds

end CompressibleNavierStokes
