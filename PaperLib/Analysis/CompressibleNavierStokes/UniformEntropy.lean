module

public import PaperLib.Analysis.CompressibleNavierStokes.EntropyBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Bresch–Desjardins Entropy and Energy Closure

This module proves the slab Bresch–Desjardins (BD) entropy bound `slab_bd_entropy_bound` and
combines it with `slab_basic_energy_bound` to obtain `uniform_energy_and_bd_bounds`: a single
constant `M_E ≥ 0`, depending only on `(γ, α, v_minus, u_minus, v_plus, u_plus, T, v₀, u₀)`,
bounding both the basic relative energy with viscous dissipation and the BD relative entropy
with density-gradient dissipation uniformly over every smooth slab solution `(v, u)` on
`[0, T₁] × ℝ` (`0 < T₁ ≤ T`).
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section UniformEntropyClosure

/-- Global uniform bound on the derivative of `transitionProfile a_minus a_plus`. -/
theorem exists_bound_deriv_transitionProfile (a_minus a_plus : ℝ) :
    ∃ M ≥ 0, ∀ y : ℝ, |deriv (transitionProfile a_minus a_plus) y| ≤ M := by
  have hcont : Continuous (fun y : ℝ ↦ deriv (transitionProfile a_minus a_plus) y) :=
    (contDiff_infty_iff_deriv.1 (contDiff_transitionProfile a_minus a_plus)).2.continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · exact (show |deriv (transitionProfile a_minus a_plus) y| ≤ C by
      simpa only [Real.norm_eq_abs] using hC y hy).trans (le_max_left _ _)
  · have hgt : 1 < |y| := by
      rcases not_and_or.1 hy with h1 | h2
      · push Not at h1
        exact lt_of_lt_of_le (by linarith) (neg_le_abs y)
      · push Not at h2
        exact lt_of_lt_of_le h2 (le_abs_self y)
    rw [deriv_transitionProfile_eq_zero_of_one_lt_abs a_minus a_plus hgt, abs_zero]
    exact le_max_right _ _

/-- Bresch–Desjardins relative entropy and density-gradient dissipation bound on a smooth
admissible slab `[0, T₁] × ℝ`, given a bound `M_E1` on the basic relative energy. -/
theorem slab_bd_entropy_bound
    {γ α v_minus u_minus v_plus u_plus T₁ T c_s C_s B_s M_U' M_V' M_E1 : ℝ}
    (hγ : 1 < γ) (hα : 0 < α)
    (hv_m : 0 < v_minus) (hv_p : 0 < v_plus)
    (hT₁ : 0 < T₁) (hT₁_le : T₁ ≤ T) (hc_s : 0 < c_s)
    (hMU'_nn : 0 ≤ M_U') (hMU'_bd : ∀ y, |deriv (transitionProfile u_minus u_plus) y| ≤ M_U')
    (hMV'_nn : 0 ≤ M_V') (hMV'_bd : ∀ y, |deriv (transitionProfile v_minus v_plus) y| ≤ M_V')
    (hME1_nn : 0 ≤ M_E1)
    {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hv_bd : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x) ∧ v (t, x) ≤ C_s)
    (hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s)
    (hM : ∀ k : ℕ, ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x,
      |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M ∧ |iteratedDeriv k (fun y ↦ u (t, y)) x| ≤ M)
    (hmass : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t = deriv (fun y ↦ u (t, y)) x)
    (hmom : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t +
        deriv (fun y ↦ polytropicPressure γ (v (t, y))) x =
      deriv (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) x)
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u)
    (hE1_bd : ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, (1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) ≤ M_E1) :
    let v_star : ℝ := min v_minus v_plus
    let v_max : ℝ := max v_minus v_plus
    let M_U : ℝ := max |u_minus| |u_plus|
    let K_θ : ℝ := ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ)
    let C_0 : ℝ := K_θ + 1
    let A₂ : ℝ := M_U' + 1 +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V')
    let C_e1 : ℝ := M_U' + 1
    let B₂ : ℝ := (1 / 2) * M_U ^ 2 * C_0 + v_star ^ (-γ) + K_θ +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 +
      γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0)
    let g_ref : ℝ → ℝ := fun y ↦
      deriv (transitionProfile u_minus u_plus) y ^ 2 +
      deriv (transitionProfile v_minus v_plus) y ^ 2 +
      |deriv (transitionProfile u_minus u_plus) y| +
      |deriv (transitionProfile v_minus v_plus) y|
    let e_bd : ℝ × ℝ → ℝ := fun q ↦
      (1 / 2) * (bdEffectiveVelocity γ α 1 v u q - eulerianRefVel u_minus u_plus v u q) ^ 2 +
      relativePotential γ (v q) (eulerianRefVol v_minus v_plus v u q)
    ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, e_bd (t, x)) +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
          γ ^ 2 * v (s, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (s, z)) x ^ 2 ≤
        ((∫ x : ℝ, e_bd (0, x)) +
          (B₂ * (∫ y in (-1 : ℝ)..1, g_ref y) + C_e1 * M_E1) * T) * Real.exp (A₂ * T) := by
  intro v_star v_max M_U K_θ C_0 A₂ C_e1 B₂ g_ref e_bd
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  have hvs_pos : 0 < v_star := lt_min hv_m hv_p
  have hvmax_pos : 0 < v_max := lt_of_lt_of_le hvs_pos min_le_max
  have hMU_nn : 0 ≤ M_U := le_trans (abs_nonneg _) (le_max_left _ _)
  have hKθ_nn : 0 ≤ K_θ := by positivity
  have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; linarith
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hCe1_nn : 0 ≤ C_e1 := by dsimp only [C_e1]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    lt_of_lt_of_le hc_s (hv_bd t ht x).1
  have hV_mem : ∀ q, eulerianRefVol v_minus v_plus v u q ∈ Icc v_star v_max := fun q ↦
    transitionProfile_mem_Icc v_minus v_plus (eulerianCoord v u q)
  have hV_pos : ∀ q, 0 < eulerianRefVol v_minus v_plus v u q := fun q ↦
    lt_of_lt_of_le hvs_pos (hV_mem q).1
  have hU_bd : ∀ q, |eulerianRefVel u_minus u_plus v u q| ≤ M_U := fun q ↦
    abs_transitionProfile_le u_minus u_plus (eulerianCoord v u q)
  have hCs_pos : 0 < C_s := lt_of_lt_of_le hc_s ((hv_bd 0 (left_mem_Icc.2 hT₁.le) 0).1.trans
    (hv_bd 0 (left_mem_Icc.2 hT₁.le) 0).2)
  let a_min : ℝ := min c_s v_star
  have hamin_pos : 0 < a_min := lt_min hc_s hvs_pos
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
  let wt : ℝ × ℝ → ℝ := fun q ↦
    γ * v q ^ (-γ - 1) * iteratedDeriv 1 (fun y ↦ v (q.1, y)) q.2
  have hwt_cd : ContDiffOn ℝ ∞ wt (Icc 0 T₁ ×ˢ univ) := by
    have hv1 := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1
    have hr := contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (-γ - 1)
    exact (contDiffOn_const.mul hr).mul hv1
  have hdt_h : ∀ t ∈ Icc 0 T₁, ∀ x,
      HasDerivWithinAt (fun s ↦ h_eff (s, x)) (wt (t, x)) (Icc 0 T₁) t := by
    intro t ht x
    have hhd := hasDerivWithinAt_bdEffectiveVelocity_slab hγ_pos hα hT₁ hv_cd hu_cd hv_pos
      hmass hmom ht x
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) x) x :=
      (hv_sl.differentiable (by simp) x).hasDerivAt
    have hr := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -γ)).comp x hdv
    have heq : -deriv (fun y ↦ v (t, y) ^ (-γ)) x = wt (t, x) := by
      have hdr : deriv (fun y ↦ v (t, y) ^ (-γ)) x =
          (-γ) * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x := by
        simpa only [Function.comp_def] using hr.deriv
      rw [hdr]
      dsimp only [wt]
      rw [iteratedDeriv_one]
      ring
    rwa [heq] at hhd
  obtain ⟨K_ref, hKref_nn, hKref_bd⟩ :=
    slab_eulerian_ref_memLp hγ hα hT₁ hc_s hv_cd hu_cd hv_bd hu_bd hadm
  obtain ⟨K₁, hK₁_nn, hK₁_bd⟩ := hadm.2 1 le_rfl
  obtain ⟨K₂, hK₂_nn, hK₂_bd⟩ := hadm.2 2 (by omega)
  obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := hM 1
  have hhU_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ h_eff (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (h_eff (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ K :=
    ⟨K_ref, hKref_nn, fun t ht ↦ (hKref_bd t ht).2.2.2.2⟩
  have hwt_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ wt (t, x)) 2 volume ∧ (∫ x : ℝ, wt (t, x) ^ 2) ≤ K := by
    let C_w : ℝ := γ * c_s ^ (-γ - 1)
    have hCw_nn : 0 ≤ C_w := by positivity
    refine ⟨C_w ^ 2 * K₁, by positivity, fun t ht ↦ ?_⟩
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hcont : Continuous (fun x ↦ wt (t, x)) :=
      (continuous_const.mul (hv_sl.continuous.rpow_const fun x ↦
        Or.inl (hv_pos t ht x).ne')).mul
        (by simpa only [iteratedDeriv_one] using (contDiff_infty_iff_deriv.1 hv_sl).2.continuous)
    have hmem : MemLp (fun x ↦ wt (t, x)) 2 volume := by
      refine (((hK₁_bd t ht).1).norm.const_mul C_w).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [wt, C_w]
      rw [abs_mul, abs_mul, abs_of_pos hγ_pos,
        abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)) hγ_pos.le)
        (abs_nonneg _)
    refine ⟨hmem, ?_⟩
    have hint1 : Integrable (fun x ↦ iteratedDeriv 1 (fun y ↦ v (t, y)) x ^ 2) volume :=
      (hK₁_bd t ht).1.integrable_sq
    have hpt_sq : ∀ x, wt (t, x) ^ 2 ≤
        C_w ^ 2 * iteratedDeriv 1 (fun y ↦ v (t, y)) x ^ 2 := fun x ↦ by
      dsimp only [wt, C_w]
      have h1 : γ * v (t, x) ^ (-γ - 1) ≤ γ * c_s ^ (-γ - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)) hγ_pos.le
      have hsq : (γ * v (t, x) ^ (-γ - 1)) ^ 2 ≤ (γ * c_s ^ (-γ - 1)) ^ 2 :=
        pow_le_pow_left₀ (by have := hv_pos t ht x; positivity) h1 2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc
      ∫ x : ℝ, wt (t, x) ^ 2 ≤
          ∫ x : ℝ, C_w ^ 2 * iteratedDeriv 1 (fun y ↦ v (t, y)) x ^ 2 :=
        integral_mono hmem.integrable_sq (hint1.const_mul _) hpt_sq
      _ = C_w ^ 2 * ∫ x : ℝ, iteratedDeriv 1 (fun y ↦ v (t, y)) x ^ 2 := integral_const_mul _ _
      _ ≤ C_w ^ 2 * K₁ := by
        have hK1_v := (integral_mono hint1
          (hint1.add (hK₁_bd t ht).2.1.integrable_sq)
          fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans (hK₁_bd t ht).2.2
        exact mul_le_mul_of_nonneg_left hK1_v (sq_nonneg _)
  let F : ℝ × ℝ → ℝ := fun q ↦
    (eulerianRefVol v_minus v_plus v u q ^ (-γ) - v q ^ (-γ)) *
      (u q - eulerianRefVel u_minus u_plus v u q)
  have hF_hd : ∀ t ∈ Icc 0 T₁, ∀ x,
      HasDerivAt (fun y ↦ F (t, y))
        ((wt (t, x) - γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
            (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x))) *
          (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) +
          (eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
            (deriv (fun z ↦ u (t, z)) x -
              deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * v (t, x)))
        x := by
    intro t ht x
    have hy_x : HasDerivAt (fun y ↦ eulerianCoord v u (t, y)) (v (t, x)) x :=
      hasDerivAt_eulerianCoord_space hv_cd ht x
    have hU_x : HasDerivAt (fun y ↦ eulerianRefVel u_minus u_plus v u (t, y))
        (deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * v (t, x)) x := by
      have hd := ((contDiff_transitionProfile u_minus u_plus).differentiable (by simp)
        (eulerianCoord v u (t, x))).hasDerivAt
      simpa only [Function.comp_def, eulerianRefVel_apply] using hd.comp x hy_x
    have hV_x : HasDerivAt (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y))
        (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x)) x := by
      have hd := ((contDiff_transitionProfile v_minus v_plus).differentiable (by simp)
        (eulerianCoord v u (t, x))).hasDerivAt
      simpa only [Function.comp_def, eulerianRefVol_apply] using hd.comp x hy_x
    have hv_x : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun z ↦ v (t, z)) x) x :=
      ((contDiff_snd_slice_slab hv_cd ht).differentiable (by simp) x).hasDerivAt
    have hu_x : HasDerivAt (fun y ↦ u (t, y)) (deriv (fun z ↦ u (t, z)) x) x :=
      ((contDiff_snd_slice_slab hu_cd ht).differentiable (by simp) x).hasDerivAt
    have hVpow_x : HasDerivAt (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y) ^ (-γ))
        ((-γ) * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x))) x := by
      have hr := Real.hasDerivAt_rpow_const (Or.inl (hV_pos (t, x)).ne') (p := -γ)
      simpa only [Function.comp_def] using hr.comp x hV_x
    have hvpow_x : HasDerivAt (fun y ↦ v (t, y) ^ (-γ))
        ((-γ) * v (t, x) ^ (-γ - 1) * deriv (fun z ↦ v (t, z)) x) x := by
      have hr := Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -γ)
      simpa only [Function.comp_def] using hr.comp x hv_x
    have hdiff_x : HasDerivAt (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y) ^ (-γ) -
        v (t, y) ^ (-γ))
        (wt (t, x) - γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x))) x := by
      refine (hVpow_x.fun_sub hvpow_x).congr_deriv ?_
      dsimp only [wt]; rw [iteratedDeriv_one]; ring
    exact hdiff_x.fun_mul (hu_x.fun_sub hU_x)
  let R_s : ℝ := (T₁ * B_s + 2) / c_s
  have hF_int : ∀ t ∈ Icc 0 T₁,
      Integrable (fun x ↦ F (t, x)) volume ∧
      Integrable (fun x ↦ deriv (fun y ↦ F (t, y)) x) volume := by
    intro t ht
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hy_sl : Continuous (fun x ↦ eulerianCoord v u (t, x)) :=
      (continuousOn_eulerianCoord hT₁ hv_cd hu_cd hmass hu_bd).comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    have hy_bd := eulerianCoord_ge_two_and_le_neg_two hT₁ hc_s hv_cd hu_cd
      (fun s hs y ↦ (hv_bd s hs y).1) hu_bd ht
    have hhy2 : ∀ x, x ∉ Icc (-R_s) R_s → 1 < |eulerianCoord v u (t, x)| := fun x hx ↦ by
      rcases not_and_or.1 hx with h1 | h2
      · push Not at h1
        exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
          (le_abs.2 (Or.inr (by linarith [hy_bd.2 x h1.le])))
      · push Not at h2
        exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
          (le_abs.2 (Or.inl (hy_bd.1 x h2.le)))
    have hV_c : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x)) :=
      (contDiff_transitionProfile v_minus v_plus).continuous.comp hy_sl
    have hpdiff_l2 : MemLp (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) -
        v (t, x) ^ (-γ)) 2 volume := by
      have hcont : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) -
          v (t, x) ^ (-γ)) :=
        (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne').sub
          (hv_sl.continuous.rpow_const fun x ↦ Or.inl (hv_pos t ht x).ne')
      refine (((hKref_bd t ht).1).norm.const_mul (γ * a_min ^ (-γ - 1))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
      simpa only [polytropicPressure_apply] using
        abs_polytropicPressure_sub_le_of_ge hγ_pos hamin_pos
          ((min_le_left _ _).trans (hv_bd t ht x).1)
          ((min_le_right _ _).trans (hV_mem (t, x)).1)
    have hUp_v_l2 : MemLp (fun x ↦ deriv (transitionProfile u_minus u_plus)
        (eulerianCoord v u (t, x)) * v (t, x)) 2 volume :=
      memLp_two_of_support_Icc (R_s := R_s) (C := M_U' * C_s)
        ((((contDiff_infty_iff_deriv.1
          (contDiff_transitionProfile u_minus u_plus)).2).continuous.comp
            hy_sl).mul hv_sl.continuous)
        (fun x _ ↦ by
          rw [abs_mul, abs_of_pos (hv_pos t ht x)]
          exact mul_le_mul (hMU'_bd _) (hv_bd t ht x).2 (hv_pos t ht x).le hMU'_nn)
        (fun x hx ↦ by
          rw [deriv_transitionProfile_eq_zero_of_one_lt_abs _ _ (hhy2 x hx), zero_mul])
    have hVp_v_l2 : MemLp (fun x ↦ γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
        (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x)))
        2 volume :=
      memLp_two_of_support_Icc (R_s := R_s) (C := γ * v_star ^ (-γ - 1) * (M_V' * C_s))
        ((continuous_const.mul (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne')).mul
          ((((contDiff_infty_iff_deriv.1
            (contDiff_transitionProfile v_minus v_plus)).2).continuous.comp
              hy_sl).mul hv_sl.continuous))
        (fun x _ ↦ by
          have hvx_p : 0 < v (t, x) := hv_pos t ht x
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hγ_pos,
            abs_of_pos (Real.rpow_pos_of_pos (hV_pos (t, x)) _), abs_of_pos hvx_p]
          have h1 : γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) ≤
              γ * v_star ^ (-γ - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hvs_pos (hV_mem (t, x)).1 (by linarith)) hγ_pos.le
          have h2 : |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x))| *
              v (t, x) ≤ M_V' * C_s :=
            mul_le_mul (hMV'_bd _) (hv_bd t ht x).2 hvx_p.le hMV'_nn
          exact mul_le_mul h1 h2 (by positivity) (by positivity))
        (fun x hx ↦ by
          rw [deriv_transitionProfile_eq_zero_of_one_lt_abs _ _ (hhy2 x hx), zero_mul, mul_zero])
    have huU_t : MemLp (fun x ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume :=
      (hKref_bd t ht).2.2.1
    have hux_t : MemLp (fun x ↦ deriv (fun z ↦ u (t, z)) x) 2 volume := by
      simpa only [iteratedDeriv_one] using (hK₁_bd t ht).2.1
    obtain ⟨_, _, hwt_mem_all⟩ := hwt_l2
    have hwt_t : MemLp (fun x ↦ wt (t, x)) 2 volume := (hwt_mem_all t ht).1
    refine ⟨hpdiff_l2.integrable_mul huU_t, ?_⟩
    have hderiv_eq : (fun x ↦ deriv (fun y ↦ F (t, y)) x) =
        fun x ↦ (wt (t, x) - γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
            (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x))) *
          (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) +
          (eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
            (deriv (fun z ↦ u (t, z)) x -
              deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
                v (t, x)) := by
      ext x; exact (hF_hd t ht x).deriv
    rw [hderiv_eq]
    exact ((hwt_t.sub hVp_v_l2).integrable_mul huU_t).add
      (hpdiff_l2.integrable_mul (hux_t.sub hUp_v_l2))
  have hD_cont : ContinuousOn (fun t ↦ ∫ x : ℝ,
      γ ^ 2 * v (t, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (t, z)) x ^ 2) (Icc 0 T₁) := by
    have hf_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun z ↦ v (q.1, z)) q.2)
        (Icc 0 T₁ ×ˢ univ) := by
      have h := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1
      simpa only [iteratedDeriv_one] using h
    exact continuousOn_integral_rpow_mul_sq hT₁ hc_s hv_cd hf_cd hv_bd
      (fun t ht x ↦ by
        rw [hmass t ht x, ← iteratedDeriv_one]; exact (hM₁_bd t ht x).2)
      (fun t ht x ↦ by
        rw [← iteratedDeriv_one]; exact (hM₁_bd t ht x).1)
      (fun t ht ↦ by
        have h1 : MemLp (fun x ↦ deriv (fun z ↦ v (t, z)) x) 2 volume := by
          simpa only [iteratedDeriv_one] using (hK₁_bd t ht).1
        refine ⟨h1, ?_⟩
        have h2 := (integral_mono (hK₁_bd t ht).1.integrable_sq
          ((hK₁_bd t ht).1.integrable_sq.add (hK₁_bd t ht).2.1.integrable_sq)
          fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans (hK₁_bd t ht).2.2
        simpa only [iteratedDeriv_one] using h2)
      (fun t ht ↦ by
        have hdt_vx : ∀ x, derivWithin (fun s ↦ deriv (fun z ↦ v (s, z)) x) (Icc 0 T₁) t =
            iteratedDeriv 2 (fun y ↦ u (t, y)) x := fun x ↦ by
          have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1 t ht x
          simp only [iteratedDeriv_one] at hd
          rw [hd.derivWithin (uniqueDiffOn_Icc hT₁ t ht)]
          have heq : (fun y ↦ derivWithin (fun s ↦ v (s, y)) (Icc 0 T₁) t) =
              fun y ↦ deriv (fun z ↦ u (t, z)) y := by ext y; exact hmass t ht y
          rw [heq, iteratedDeriv_succ, iteratedDeriv_one]
        simp_rw [hdt_vx]
        refine ⟨(hK₂_bd t ht).2.1, ?_⟩
        exact (integral_mono (hK₂_bd t ht).2.1.integrable_sq
          ((hK₂_bd t ht).1.integrable_sq.add (hK₂_bd t ht).2.1.integrable_sq)
          fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans (hK₂_bd t ht).2.2)
  have hD_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦
      γ ^ 2 * v (t, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (t, z)) x ^ 2) volume := fun t ht ↦ by
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hcont : Continuous (fun x ↦ γ ^ 2 * v (t, x) ^ (-γ - α - 2) *
        deriv (fun z ↦ v (t, z)) x ^ 2) :=
      (continuous_const.mul (hv_sl.continuous.rpow_const fun x ↦
        Or.inl (hv_pos t ht x).ne')).mul (((contDiff_infty_iff_deriv.1 hv_sl).2).continuous.pow 2)
    have hvx_sq : Integrable (fun x ↦ deriv (fun z ↦ v (t, z)) x ^ 2) volume := by
      simpa only [iteratedDeriv_one] using (hK₁_bd t ht).1.integrable_sq
    refine (hvx_sq.const_mul (γ ^ 2 * c_s ^ (-γ - α - 2))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hvx_p := Real.rpow_pos_of_pos (hv_pos t ht x) (-γ - α - 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)) (by positivity))
      (sq_nonneg _)
  let R : ℝ × ℝ → ℝ := fun q ↦ C_e1 *
    ((1 / 2) * (u q - eulerianRefVel u_minus u_plus v u q) ^ 2 +
      relativePotential γ (v q) (eulerianRefVol v_minus v_plus v u q))
  have hR_int : ∀ t ∈ Icc 0 T₁,
      Integrable (fun x ↦ R (t, x)) volume ∧ (∫ x : ℝ, R (t, x)) ≤ C_e1 * M_E1 := by
    intro t ht
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hy_sl : Continuous (fun x ↦ eulerianCoord v u (t, x)) :=
      (continuousOn_eulerianCoord hT₁ hv_cd hu_cd hmass hu_bd).comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    have hV_c : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x)) :=
      (contDiff_transitionProfile v_minus v_plus).continuous.comp hy_sl
    have hQ_cont : Continuous (fun x ↦
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) := by
      have h1 : Continuous (fun x ↦ v (t, x) ^ (1 - γ) / (γ - 1)) :=
        (hv_sl.continuous.rpow_const fun x ↦ Or.inl (hv_pos t ht x).ne').div_const _
      have h2 : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (1 - γ) /
          (γ - 1)) :=
        (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne').div_const _
      have h3 : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x))) :=
        (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne').mul (hv_sl.continuous.sub hV_c)
      exact (h1.sub h2).add h3
    have hQ_int : Integrable (fun x ↦
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) volume := by
      refine (((hKref_bd t ht).1.integrable_sq).const_mul ((1 / 2) * γ * a_min ^ (-γ - 1))).mono'
        hQ_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (relativePotential_nonneg hγ (hv_pos t ht x)
        (hV_pos (t, x)))]
      exact relativePotential_le_quadratic_of_ge hγ hamin_pos
        ((min_le_left _ _).trans (hv_bd t ht x).1)
        ((min_le_right _ _).trans (hV_mem (t, x)).1)
    have he1_int : Integrable (fun x ↦
        (1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
          relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) volume :=
      ((hKref_bd t ht).2.2.1.integrable_sq.const_mul (1 / 2)).add hQ_int
    refine ⟨he1_int.const_mul C_e1, ?_⟩
    dsimp only [R]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hE1_bd t ht) hCe1_nn
  have hpt : ∀ t ∈ Icc 0 T₁, ∀ x,
      ((h_eff (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
          (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
            u (t, x)) +
        (eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
          deriv (fun z ↦ u (t, z)) x -
        γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x))) -
      deriv (fun y ↦ F (t, y)) x ≤
      -(γ ^ 2 * v (t, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (t, z)) x ^ 2) +
      A₂ * ((1 / 2) * (h_eff (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) +
      B₂ * ((deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) ^ 2 +
        deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) ^ 2 +
        |deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x))| +
        |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x))|) * v (t, x)) +
      R (t, x) := by
    intro t ht x
    rw [(hF_hd t ht x).deriv]
    have hpowQ := rpow_one_sub_le_relativePotential_add_mul hγ hvs_pos (hv_pos t ht x)
      (hV_mem (t, x)).1
    have hbdp := bd_entropy_pointwise (α := α) hγ hvs_pos (hv_pos t ht x) (hV_mem (t, x)).1
      (hV_mem (t, x)).2 (hU_bd (t, x)) (hMU'_bd (eulerianCoord v u (t, x)))
      (hMV'_bd (eulerianCoord v u (t, x)))
      (relativePotential_nonneg hγ (hv_pos t ht x) (hV_pos (t, x))) hpowQ
      (u := u (t, x)) (h := h_eff (t, x)) (vx := deriv (fun z ↦ v (t, z)) x)
    have hhu : h_eff (t, x) - u (t, x) =
        -γ * v (t, x) ^ (-α - 1) * deriv (fun z ↦ v (t, z)) x := by
      have h1 := hh_eq (t, x) ⟨ht, mem_univ x⟩
      rw [iteratedDeriv_one] at h1
      linarith
    have hpow_mul : v (t, x) ^ (-α - 1) * v (t, x) ^ (-γ - 1) = v (t, x) ^ (-γ - α - 2) := by
      rw [← Real.rpow_add (hv_pos t ht x)]
      congr 1; ring
    have hwt_val : wt (t, x) = γ * v (t, x) ^ (-γ - 1) * deriv (fun z ↦ v (t, z)) x := by
      dsimp only [wt]; rw [iteratedDeriv_one]
    have hprod : (h_eff (t, x) - u (t, x)) * wt (t, x) =
        -γ ^ 2 * v (t, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (t, z)) x ^ 2 := by
      rw [hhu, hwt_val, ← hpow_mul]; ring
    set vx := v (t, x)
    set ux := u (t, x)
    set hx := h_eff (t, x)
    set u_x := deriv (fun z ↦ u (t, z)) x
    set v_x := deriv (fun z ↦ v (t, z)) x
    set Vx := eulerianRefVol v_minus v_plus v u (t, x)
    set Ux := eulerianRefVel u_minus u_plus v u (t, x)
    set Up := deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x))
    set Vp := deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x))
    set wtx := wt (t, x)
    set r2 := vx ^ (-γ)
    set r3 := Vx ^ (-γ)
    set r4 := Vx ^ (-γ - 1)
    have hlhs_eq :
        ((hx - Ux) * (wtx - Up * ux) + (r3 - r2) * u_x - γ * r4 * (vx - Vx) * (Vp * ux)) -
        ((wtx - γ * r4 * (Vp * vx)) * (ux - Ux) + (r3 - r2) * (u_x - Up * vx)) =
        (hx - ux) * wtx - (hx - Ux) * (Up * ux) - γ * r4 * (vx - Vx) * (Vp * ux) +
          (Up * vx) * (r3 - r2) + γ * r4 * (ux - Ux) * (Vp * vx) := by
      ring
    change ((hx - Ux) * (wtx - Up * ux) + (r3 - r2) * u_x - γ * r4 * (vx - Vx) * (Vp * ux)) -
        ((wtx - γ * r4 * (Vp * vx)) * (ux - Ux) + (r3 - r2) * (u_x - Up * vx)) ≤ _
    rw [hlhs_eq, hprod]
    dsimp only [R, A₂, C_e1, B₂, C_0, K_θ]
    have hbdp' : -γ ^ 2 * vx ^ (-γ - α - 2) * v_x ^ 2 - (hx - Ux) * (Up * ux) -
        γ * r4 * (vx - Vx) * (Vp * ux) + (Up * vx) * (r3 - r2) +
        γ * r4 * (ux - Ux) * (Vp * vx) ≤ _ := hbdp
    linarith [hbdp']
  exact slab_energy_gronwall_of_flux (D_c := γ ^ 2) (D_p := -γ - α - 2)
    (A := A₂) (B := B₂) (M_R := C_e1 * M_E1) (w := h_eff) (wt := wt) (F := F)
    (f := fun q ↦ deriv (fun z ↦ v (q.1, z)) q.2) (R := R)
    hγ hα hv_m hv_p hT₁ hT₁_le hc_s
    (sq_nonneg γ) hA₂_nn hB₂_nn (mul_nonneg hCe1_nn hME1_nn)
    hv_cd hu_cd hh_cd hwt_cd hv_bd hu_bd hmass hadm hdt_h hhU_l2 hwt_l2
    (fun t ht x ↦ (hF_hd t ht x).differentiableAt) hF_int hD_cont hD_int hR_int hpt

/-- Time-horizon-uniform basic energy and Bresch–Desjardins entropy bounds on any smooth slab
solution `(v, u)` on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`) with admissible initial data `(v₀, u₀)`. -/
theorem uniform_energy_and_bd_bounds
    {γ α v_minus u_minus v_plus u_plus T : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ M_E ≥ 0,
      ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
        0 < T₁ → T₁ ≤ T →
        IsSmoothSlabSolution γ α 0 T₁ v u →
        (∀ x, v (0, x) = v₀ x) →
        (∀ x, u (0, x) = u₀ x) →
        ∀ t ∈ Icc 0 T₁,
          ((∫ x : ℝ, (1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
              relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) +
            (∫ s in (0 : ℝ)..t, ∫ x : ℝ,
              (1 / 2) * γ * v (s, x) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) x ^ 2) ≤ M_E) ∧
          ((∫ x : ℝ, (1 / 2) * (bdEffectiveVelocity γ α 1 v u (t, x) -
                eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
              relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) +
            (∫ s in (0 : ℝ)..t, ∫ x : ℝ,
              γ ^ 2 * v (s, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (s, z)) x ^ 2) ≤ M_E) := by
  rcases hinit with ⟨hv_m, hv_p, hv₀_cd, hu₀_cd, ⟨c₀, hc₀_pos, C₀, _, hv₀_bd⟩,
    hv₀_hl, hu₀_hl, hd₀_lp⟩
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  obtain ⟨M_U', hMU'_nn, hMU'_bd⟩ := exists_bound_deriv_transitionProfile u_minus u_plus
  obtain ⟨M_V', hMV'_nn, hMV'_bd⟩ := exists_bound_deriv_transitionProfile v_minus v_plus
  let v_star : ℝ := min v_minus v_plus
  let v_max : ℝ := max v_minus v_plus
  let M_U : ℝ := max |u_minus| |u_plus|
  let K_θ : ℝ := ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ)
  let C_0 : ℝ := K_θ + 1
  let A₁ : ℝ := 2 * M_U' + 2 +
    2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + (1 / 2) * γ * M_U' ^ 2 + M_U' +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
      γ * v_star ^ (-γ - 1) * M_U * v_max * M_V')
  let B₁ : ℝ := (1 / 2) * M_U ^ 2 * C_0 + (1 / 2) * γ * C_0 + v_star ^ (-γ) + K_θ +
    (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 +
    γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0)
  let A₂ : ℝ := M_U' + 1 +
    2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + M_U' +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
      γ * v_star ^ (-γ - 1) * M_U * v_max * M_V')
  let C_e1 : ℝ := M_U' + 1
  let B₂ : ℝ := (1 / 2) * M_U ^ 2 * C_0 + v_star ^ (-γ) + K_θ +
    (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 +
    γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0)
  let g_ref : ℝ → ℝ := fun y ↦
    deriv (transitionProfile u_minus u_plus) y ^ 2 +
    deriv (transitionProfile v_minus v_plus) y ^ 2 +
    |deriv (transitionProfile u_minus u_plus) y| +
    |deriv (transitionProfile v_minus v_plus) y|
  let y₀ : ℝ → ℝ := fun x ↦ ∫ z in (0 : ℝ)..x, v₀ z
  let U₀ : ℝ → ℝ := fun x ↦ transitionProfile u_minus u_plus (y₀ x)
  let V₀ : ℝ → ℝ := fun x ↦ transitionProfile v_minus v_plus (y₀ x)
  let h₀ : ℝ → ℝ := fun x ↦ u₀ x - γ * v₀ x ^ (-α - 1) * deriv v₀ x
  let E₁₀ : ℝ := ∫ x : ℝ, (1 / 2) * (u₀ x - U₀ x) ^ 2 + relativePotential γ (v₀ x) (V₀ x)
  let E_bd₀ : ℝ := ∫ x : ℝ, (1 / 2) * (h₀ x - U₀ x) ^ 2 + relativePotential γ (v₀ x) (V₀ x)
  let G_int : ℝ := ∫ y in (-1 : ℝ)..1, g_ref y
  let M_E1 : ℝ := (E₁₀ + B₁ * G_int * T) * Real.exp (A₁ * T)
  let M_Ebd : ℝ := (E_bd₀ + (B₂ * G_int + C_e1 * M_E1) * T) * Real.exp (A₂ * T)
  have hvs_pos : 0 < v_star := lt_min hv_m hv_p
  have hvmax_pos : 0 < v_max := lt_of_lt_of_le hvs_pos min_le_max
  have hMU_nn : 0 ≤ M_U := le_trans (abs_nonneg _) (le_max_left _ _)
  have hKθ_nn : 0 ≤ K_θ := by positivity
  have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; linarith
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hCe1_nn : 0 ≤ C_e1 := by dsimp only [C_e1]; positivity
  have hG_nn : 0 ≤ G_int := intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ by
    dsimp only [g_ref]; positivity
  have hv₀_pos : ∀ x, 0 < v₀ x := fun x ↦ lt_of_lt_of_le hc₀_pos (hv₀_bd x).1
  have hV₀_pos : ∀ x, 0 < V₀ x := fun x ↦
    lt_of_lt_of_le hvs_pos (transitionProfile_mem_Icc v_minus v_plus (y₀ x)).1
  have hE₁₀_nn : 0 ≤ E₁₀ := integral_nonneg fun x ↦
    add_nonneg (by positivity) (relativePotential_nonneg hγ (hv₀_pos x) (hV₀_pos x))
  have hEbd₀_nn : 0 ≤ E_bd₀ := integral_nonneg fun x ↦
    add_nonneg (by positivity) (relativePotential_nonneg hγ (hv₀_pos x) (hV₀_pos x))
  have hME1_nn : 0 ≤ M_E1 := by dsimp only [M_E1]; positivity
  have hMEbd_nn : 0 ≤ M_Ebd := by dsimp only [M_Ebd]; positivity
  refine ⟨max M_E1 M_Ebd, le_trans hME1_nn (le_max_left _ _), ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hv0 hu0
  have hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u := by
    refine propagate_slab_admissibility hγ_pos hα hv_m hv_p hT₁ hsol ?_ ?_ ?_
    · simpa only [hv0] using hv₀_hl
    · simpa only [hu0] using hu₀_hl
    · intro k hk
      have hv_eq : (fun y ↦ v (0, y)) = v₀ := funext hv0
      have hu_eq : (fun y ↦ u (0, y)) = u₀ := funext hu0
      rw [hv_eq, hu_eq]
      exact ⟨(hd₀_lp k hk).1, (hd₀_lp k hk).2.2.1⟩
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, hM, hmass, hmom⟩
  obtain ⟨B_s, _, hB_bd⟩ := hM 0
  have hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s := fun t ht x ↦ by
    simpa only [iteratedDeriv_zero] using (hB_bd t ht x).2
  have hy0_eq : ∀ x, eulerianCoord v u (0, x) = y₀ x := fun x ↦ by
    rw [eulerianCoord_apply]
    dsimp only [y₀]
    rw [intervalIntegral.integral_same, add_zero]
    congr 1; ext z; exact hv0 z
  have hU0_eq : ∀ x, eulerianRefVel u_minus u_plus v u (0, x) = U₀ x := fun x ↦ by
    rw [eulerianRefVel_apply, hy0_eq x]
  have hV0_eq : ∀ x, eulerianRefVol v_minus v_plus v u (0, x) = V₀ x := fun x ↦ by
    rw [eulerianRefVol_apply, hy0_eq x]
  have hh0_eq : ∀ x, bdEffectiveVelocity γ α 1 v u (0, x) = h₀ x := fun x ↦ by
    have hv_eq : (fun y ↦ v (0, y)) = v₀ := funext hv0
    have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) (v := v) hγ_pos.ne' hα.ne' u
      (p := (0, x)) (Eventually.of_forall fun y ↦ by dsimp only; rw [hv0 y]; exact hv₀_pos y)
      (by dsimp only; rw [hv_eq]; exact hv₀_cd.differentiable (by simp) x)
    rw [hbd, one_mul, hu0 x, hv0 x, hv_eq]
  have hE1_0 : (∫ x : ℝ, (1 / 2) * (u (0, x) - eulerianRefVel u_minus u_plus v u (0, x)) ^ 2 +
      relativePotential γ (v (0, x)) (eulerianRefVol v_minus v_plus v u (0, x))) = E₁₀ := by
    dsimp only [E₁₀]; congr 1; ext x; rw [hu0 x, hv0 x, hU0_eq x, hV0_eq x]
  have hEbd_0 : (∫ x : ℝ, (1 / 2) * (bdEffectiveVelocity γ α 1 v u (0, x) -
        eulerianRefVel u_minus u_plus v u (0, x)) ^ 2 +
      relativePotential γ (v (0, x)) (eulerianRefVol v_minus v_plus v u (0, x))) = E_bd₀ := by
    dsimp only [E_bd₀]; congr 1; ext x; rw [hh0_eq x, hv0 x, hU0_eq x, hV0_eq x]
  have hE1_all := slab_basic_energy_bound hγ hα hαγ hv_m hv_p hT₁ hT₁_le hc_s
    hMU'_nn hMU'_bd hMV'_nn hMV'_bd hv_cd hu_cd hv_bd hu_bd hM hmass hmom hadm
  have hE1_only : ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, (1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) ≤ M_E1 := by
    intro t ht
    have hle := hE1_all t ht
    rw [hE1_0] at hle
    have hD_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
        (1 / 2) * γ * v (s, x) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) x ^ 2 := by
      refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ integral_nonneg fun x ↦ ?_
      have hvs := lt_of_lt_of_le hc_s (hv_bd s ⟨hs.1, hs.2.trans ht.2⟩ x).1
      positivity
    exact (le_add_of_nonneg_right hD_nn).trans hle
  have hEbd_all := slab_bd_entropy_bound hγ hα hv_m hv_p hT₁ hT₁_le hc_s
    hMU'_nn hMU'_bd hMV'_nn hMV'_bd hME1_nn hv_cd hu_cd hv_bd hu_bd hM hmass hmom hadm hE1_only
  intro t ht
  have h1 := hE1_all t ht
  rw [hE1_0] at h1
  have h2 := hEbd_all t ht
  rw [hEbd_0] at h2
  exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩

end UniformEntropyClosure

end CompressibleNavierStokes
