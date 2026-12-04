/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicPersistence

import PaperLib.Analysis.ODE.GreenParametricContinuity
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Uniform and Parametric Shadowing of Perturbed Hyperbolic Manifolds

Develops parameter-continuous uniform `O(|ε|)` backward and forward shadowing of unperturbed
asymptotic orbit families `w : Λ → ℝ → E` for nonautonomous perturbations
`x'(t) = f (x t) + ε • g (x t) t` around a hyperbolic equilibrium `a` in a real Banach space `E`.

## Main declarations

* `ODE.exists_familyBackwardShadowing_of_dichotomy`, `ODE.exists_familyBackwardShadowing`:
  uniform `O(|ε|)` backward shadowing on `(-∞, P_end]` asymptotic to `a_ε(· + t_shift)` with joint
  continuity in `(t_shift, lam, s) ∈ (univ ×ˢ S) ×ˢ Iic P_end`.
* `ODE.exists_familyForwardShadowing_of_dichotomy`, `ODE.exists_familyForwardShadowing`:
  time-reversed uniform `O(|ε|)` forward shadowing on `[P_start, ∞)` with joint continuity on
  `(univ ×ˢ S) ×ˢ Ici P_start`.
* `ODE.exists_backwardShadowing_of_dichotomy`, `ODE.exists_backwardShadowing`,
  `ODE.exists_forwardShadowing_of_dichotomy`, `ODE.exists_forwardShadowing`:
  single-trajectory corollaries (`Λ = PUnit`).
* `ODE.exists_saddleShadowing_witness`: concrete 2D saddle family shadowing witness on
  `Λ = ℝ`, `S = [-1, 1]`.
-/

public section

open Filter Function MeasureTheory Metric NormedSpace Real Set Topology
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace

namespace ODE

/-! ### 1. Family-Parameterized Backward and Forward Shadowing Theorems -/

section FamilyShadowing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Family-parameterized uniform `O(|ε|)` backward shadowing (exponential-dichotomy form).**
Near an equilibrium `a` (`HasFDerivAt f A a`, `ContDiffAt ℝ 1 f a`) whose linearization `A`
admits an exponential dichotomy `(P, K, α)`, every unperturbed backward orbit family
`w : Λ → ℝ → E` parameterized by `lam ∈ S` (`w lam` solving `w' = f ∘ w` on `(-∞, P_end]` and
converging uniformly on `S` to `a` as `s → -∞`) is shadowed uniformly for `|ε| ≤ ε₀` by a
jointly continuous family `(t_shift, lam, s) ↦ y t_shift lam s` on `(univ ×ˢ S) ×ˢ (-∞, P_end]`
solving `y'(s) = f(y(s)) + ε • g(y(s), s + t_shift)`, satisfying
`‖y t_shift lam s - w lam s‖ ≤ C * |ε|`, and approaching `a_ε(s + t_shift)` as `s → -∞`. -/
theorem exists_familyBackwardShadowing_of_dichotomy [CompleteSpace E]
    {Λ : Type*} [TopologicalSpace Λ] {S : Set Λ}
    {a : E} {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : Λ → ℝ → E} {P_end : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_cont : ContinuousOn (fun q : Λ × ℝ ↦ w q.1 q.2) (S ×ˢ Iic P_end))
    (hw_deriv : ∀ lam ∈ S, ∀ s ≤ P_end, HasDerivWithinAt (w lam) (f (w lam s)) (Iic P_end) s)
    (hw_lim : TendstoUniformlyOn (fun s lam ↦ w lam s) (fun _ ↦ a) atBot S)
    (hw_tube : ∀ lam ∈ S, ∀ s ≤ P_end, closedBall (w lam s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ lam ∈ S, ∀ s ≤ P_end,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ lam ∈ S, ∀ s ≤ P_end, ∀ t : ℝ,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∃ y : ℝ → Λ → ℝ → E,
            ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2) ((univ ×ˢ S) ×ˢ Iic P_end) ∧
            ∀ t_shift : ℝ, ∀ lam ∈ S,
              (∀ s ≤ P_end,
                HasDerivWithinAt (y t_shift lam)
                  (f (y t_shift lam s) + ε • g (y t_shift lam s) (s + t_shift)) (Iic P_end) s) ∧
              (∀ s ≤ P_end, ‖y t_shift lam s - w lam s‖ ≤ C * |ε|) ∧
              (∀ s ≤ P_end, y t_shift lam s ∈ U) ∧
              Tendsto (fun s ↦ y t_shift lam s - a_ε (s + t_shift)) atBot (𝓝 0) := by
  classical
  let M_g_nn : ℝ := max M_g 0
  have hMg_nn : 0 ≤ M_g_nn := le_max_right _ _
  have hg_bdd_nn : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g_nn := fun x hx t ↦
    (hg_bdd x hx t).trans (le_max_left _ _)
  let η : ℝ≥0 := ⟨(α : ℝ) / (16 * ((K : ℝ) + 1)), by positivity⟩
  have hη : 0 < η := by change (0 : ℝ) < (α : ℝ) / (16 * ((K : ℝ) + 1)); positivity
  obtain ⟨r_N, hr_N, hN_lip⟩ := exists_lipschitzOnWith_nonlin hf_diff hf_c1 hη
  let r_dich : ℝ := min r_N (δ₀ / 2)
  have hr_dich : 0 < r_dich := lt_min hr_N (half_pos hδ₀)
  have hr_dich_le : r_dich ≤ δ₀ / 2 := min_le_right _ _
  let N : E → E := fun z ↦ f (a + z) - A z
  have hN_lip_d : LipschitzOnWith η N (closedBall 0 r_dich) :=
    hN_lip.mono (closedBall_subset_closedBall (min_le_left _ _))
  let r_half : ℝ := r_dich / 2
  have hr_half : 0 < r_half := half_pos hr_dich
  have hr_half_δ : r_half ≤ δ₀ := by dsimp only [r_half]; linarith
  obtain ⟨M_w, hM_w⟩ :=
    eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hw_lim r_half hr_half)
  let p_cut : ℝ := min M_w P_end
  have hp_cut_P : p_cut ≤ P_end := min_le_right _ _
  have hw_near : ∀ lam ∈ S, ∀ s ≤ p_cut, ‖w lam s - a‖ ≤ r_half := fun lam hlam s hs_le ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact (hM_w s (hs_le.trans (min_le_left _ _)) lam hlam).le
  let C_half : ℝ := 4 * ((K : ℝ) + 1) * (M_g_nn + 1) / (α : ℝ)
  have hC_half : 0 < C_half := by positivity
  let K_eff : ℝ := 2 * max L_f 0 + 1
  have hK_eff : 0 < K_eff := by positivity
  let C : ℝ := C_half * Real.exp (K_eff * (P_end - p_cut)) +
    (M_g_nn / K_eff) * (Real.exp (K_eff * (P_end - p_cut)) - 1)
  have hC_ge_half : C_half ≤ C := by
    have hexp1 : 1 ≤ Real.exp (K_eff * (P_end - p_cut)) :=
      Real.one_le_exp (mul_nonneg hK_eff.le (sub_nonneg.2 hp_cut_P))
    have hsec : 0 ≤ (M_g_nn / K_eff) * (Real.exp (K_eff * (P_end - p_cut)) - 1) :=
      mul_nonneg (div_nonneg hMg_nn hK_eff.le) (sub_nonneg.2 hexp1)
    dsimp only [C]; linarith [le_mul_of_one_le_right hC_half.le hexp1]
  have hC_pos : 0 < C := lt_of_lt_of_le hC_half hC_ge_half
  let L_g_nn : ℝ := max L_g 0
  have hLg_nn : 0 ≤ L_g_nn := le_max_right _ _
  let ε₀ : ℝ :=
    min (min (r_half / C_half) (δ₀ / (2 * C)))
      ((α : ℝ) / (16 * ((K : ℝ) + 1) * (L_g_nn + 1)))
  have hε₀ : 0 < ε₀ := lt_min (lt_min (div_pos hr_half hC_half) (by positivity)) (by positivity)
  refine ⟨ε₀, hε₀, r_half, hr_half, C, hC_pos, by linarith, fun ε hε a_ε ha_bd ha_deriv ↦ ?_⟩
  have hε_r : C_half * |ε| ≤ r_half := by
    have h1 : |ε| ≤ r_half / C_half := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
    calc C_half * |ε| ≤ C_half * (r_half / C_half) := mul_le_mul_of_nonneg_left h1 hC_half.le
      _ = r_half := mul_div_cancel₀ r_half hC_half.ne'
  have hε_lg : |ε| * L_g_nn ≤ (α : ℝ) / (16 * ((K : ℝ) + 1)) := by
    have h1 : |ε| ≤ (α : ℝ) / (16 * ((K : ℝ) + 1) * (L_g_nn + 1)) := hε.trans (min_le_right _ _)
    have hne : L_g_nn + 1 ≠ 0 := by linarith
    calc |ε| * L_g_nn
        ≤ ((α : ℝ) / (16 * ((K : ℝ) + 1) * (L_g_nn + 1))) * (L_g_nn + 1) :=
          mul_le_mul h1 (le_add_of_nonneg_right zero_le_one) hLg_nn (by positivity)
      _ = (α : ℝ) / (16 * ((K : ℝ) + 1)) := by field_simp [hne]
  have hε_C : C * |ε| ≤ δ₀ / 2 := by
    have h1 : |ε| ≤ δ₀ / (2 * C) := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc C * |ε| ≤ C * (δ₀ / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ = δ₀ / 2 := by field_simp [hC_pos.ne']
  let τ : ℝ → ℝ := fun s ↦ min s p_cut
  have hτ_cont : Continuous τ := Continuous.min continuous_id continuous_const
  have hτ_le_cut (s : ℝ) : τ s ≤ p_cut := min_le_right _ _
  have hτ_le_P (s : ℝ) : τ s ≤ P_end := (hτ_le_cut s).trans hp_cut_P
  let ret : E → E := TauCeti.radialRetraction r_half
  have hret_lip : LipschitzWith 2 ret := TauCeti.lipschitzWith_radialRetraction hr_half.le
  have hret_mem (v : E) : ret v ∈ closedBall 0 r_half :=
    TauCeti.radialRetraction_mem_closedBall hr_half.le v
  have h_wτ_cont : ContinuousOn (fun q : Λ × ℝ ↦ w q.1 (τ q.2)) (S ×ˢ univ) :=
    hw_cont.comp (continuousOn_fst.prodMk (hτ_cont.comp continuous_snd).continuousOn)
      fun ⟨_, r⟩ ⟨hlam, _⟩ ↦ ⟨hlam, hτ_le_P r⟩
  have hw_sub_mem {lam : Λ} (hlam : lam ∈ S) (s : ℝ) : w lam (τ s) - a ∈ closedBall 0 r_dich := by
    rw [mem_closedBall_zero_iff]
    exact (hw_near lam hlam (τ s) (hτ_le_cut s)).trans (by dsimp only [r_half]; linarith)
  have hw_plus_mem {lam : Λ} (hlam : lam ∈ S) (s : ℝ) {z : E} (hz : z ∈ closedBall 0 r_half) :
      (w lam (τ s) - a) + z ∈ closedBall 0 r_dich := by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans
      ((add_le_add (hw_near lam hlam (τ s) (hτ_le_cut s)) (mem_closedBall_zero_iff.1 hz)).trans
        (by dsimp only [r_half]; linarith))
  have hw_tube_mem (lam : Λ) (s : ℝ) {z : E} (hz : z ∈ closedBall 0 r_half) :
      w lam (τ s) + z ∈ closedBall (w lam (τ s)) δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.1 hz).trans hr_half_δ
  let Ψ : (ℝ × Λ) → ℝ → E → E := fun q s z ↦
    N ((w q.2 (τ s) - a) + z) - N (w q.2 (τ s) - a)
  let G : (ℝ × Λ) → ℝ → E → E := fun q s z ↦ g (w q.2 (τ s) + z) (τ s + q.1)
  let F : (ℝ × Λ) → (ℝ →ᵇ E) → ℝ → E := fun q u s ↦
    Ψ q s (ret (u s)) + ε • G q s (ret (u s))
  have hΨ_lip : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)), ∀ s : ℝ,
      ∀ z ∈ closedBall 0 r_half, ∀ z' ∈ closedBall 0 r_half,
      ‖Ψ q s z - Ψ q s z'‖ ≤ (η : ℝ) * ‖z - z'‖ := fun q hq s z hz z' hz' ↦ by
    have hlip := hN_lip_d.norm_sub_le (hw_plus_mem hq.2 s hz) (hw_plus_mem hq.2 s hz')
    simpa only [Ψ, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using hlip
  have hG_lip : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)), ∀ s : ℝ,
      ∀ z ∈ closedBall 0 r_half, ∀ z' ∈ closedBall 0 r_half,
      ‖G q s z - G q s z'‖ ≤ L_g_nn * ‖z - z'‖ := fun q hq s z hz z' hz' ↦ by
    have hgl := hg_lip q.2 hq.2 (τ s) (hτ_le_P s) (τ s + q.1)
      _ (hw_tube_mem q.2 s hz) _ (hw_tube_mem q.2 s hz')
    rw [add_sub_add_left_eq_sub] at hgl
    exact hgl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h_sol : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)),
      ∃ u_star : ℝ →ᵇ E,
        (∀ t : ℝ, u_star t = A.greenIntegral P (F q u_star) t) ∧
        (∀ u : ℝ →ᵇ E, Continuous (F q u)) ∧
        (∀ u : ℝ →ᵇ E, ∀ s : ℝ, ‖F q u s‖ ≤ (η : ℝ) * r_half + |ε| * M_g_nn) ∧
        ‖u_star‖ ≤ C_half * |ε| := by
    rintro ⟨t_shift, lam⟩ ⟨_, hlam⟩
    have hwτ_cont_lam : Continuous fun s ↦ w lam (τ s) :=
      continuousOn_univ.1
        (h_wτ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hlam, mem_univ _⟩)
    obtain ⟨u_star, hu_fp, hFc, hFb, hu_bd, _⟩ :=
      existsUnique_retracted_green_fixedPt hs hu hα hr_half η.coe_nonneg hMg_nn hLg_nn le_rfl
        hε_lg (Ψ := Ψ (t_shift, lam)) (G := G (t_shift, lam)) (fun s ↦ by simp [Ψ])
        (fun u ↦
          (hN_lip_d.continuousOn.comp_continuous
            ((hwτ_cont_lam.sub continuous_const).add (hret_lip.continuous.comp u.continuous))
            fun s ↦ hw_plus_mem hlam s (hret_mem (u s))).sub
          (hN_lip_d.continuousOn.comp_continuous (hwτ_cont_lam.sub continuous_const)
            (hw_sub_mem hlam)))
        (fun s z hz z' hz' ↦ hΨ_lip (t_shift, lam) ⟨mem_univ _, hlam⟩ s z hz z' hz')
        (fun u ↦ hg_cont.comp_continuous
          ((hwτ_cont_lam.add (hret_lip.continuous.comp u.continuous)).prodMk
            (hτ_cont.add continuous_const))
          fun s ↦ ⟨hw_tube lam hlam (τ s) (hτ_le_P s)
            (hw_tube_mem lam s (hret_mem (u s))), mem_univ _⟩)
        (fun s z hz ↦ hg_bdd_nn _ (hw_tube _ hlam (τ s) (hτ_le_P s) (hw_tube_mem lam s hz)) _)
        (fun s z hz z' hz' ↦ hG_lip (t_shift, lam) ⟨mem_univ _, hlam⟩ s z hz z' hz')
    exact ⟨u_star, hu_fp, hFc, hFb, hu_bd⟩
  let u_star : (ℝ × Λ) → (ℝ →ᵇ E) := fun q ↦
    if hq : q ∈ (univ ×ˢ S : Set (ℝ × Λ)) then Classical.choose (h_sol q hq) else 0
  have hu_fp : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)),
      ∀ t : ℝ, u_star q t = A.greenIntegral P (F q (u_star q)) t := fun q hq t ↦ by
    dsimp only [u_star]; rw [dite_eq_left hq]; exact (Classical.choose_spec (h_sol q hq)).1 t
  have hF_cont : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)),
      ∀ u : ℝ →ᵇ E, Continuous (F q u) := fun q hq u ↦
    (Classical.choose_spec (h_sol q hq)).2.1 u
  have hF_bdd : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)), ∀ u : ℝ →ᵇ E,
      ∀ s : ℝ, ‖F q u s‖ ≤ (η : ℝ) * r_half + |ε| * M_g_nn := fun q hq u s ↦
    (Classical.choose_spec (h_sol q hq)).2.2.1 u s
  have hu_norm_bd : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)), ‖u_star q‖ ≤ C_half * |ε| := fun q hq ↦ by
    dsimp only [u_star]; rw [dite_eq_left hq]; exact (Classical.choose_spec (h_sol q hq)).2.2.2
  let L_Φ : ℝ := 2 * ((η : ℝ) + |ε| * L_g_nn)
  have hL_Φ : L_Φ ≤ (α : ℝ) / (4 * ((K : ℝ) + 1)) := by
    have hη_val : (η : ℝ) = (α : ℝ) / (16 * ((K : ℝ) + 1)) := rfl
    dsimp only [L_Φ]
    have hsum : (η : ℝ) + |ε| * L_g_nn ≤ (α : ℝ) / (8 * ((K : ℝ) + 1)) := by
      have h1 : (α : ℝ) / (16 * ((K : ℝ) + 1)) + (α : ℝ) / (16 * ((K : ℝ) + 1)) =
          (α : ℝ) / (8 * ((K : ℝ) + 1)) := by field_simp; ring
      linarith
    calc 2 * ((η : ℝ) + |ε| * L_g_nn)
        ≤ 2 * ((α : ℝ) / (8 * ((K : ℝ) + 1))) := by gcongr
      _ = (α : ℝ) / (4 * ((K : ℝ) + 1)) := by field_simp; ring
  have hF_lip : ∀ q ∈ (univ ×ˢ S : Set (ℝ × Λ)), ∀ u v : ℝ →ᵇ E, ∀ s : ℝ,
      ‖F q u s - F q v s‖ ≤ L_Φ * ‖u s - v s‖ := fun q hq u v s ↦ by
    have h1 : ‖Ψ q s (ret (u s)) - Ψ q s (ret (v s))‖ ≤ (η : ℝ) * ‖ret (u s) - ret (v s)‖ :=
      hΨ_lip q hq s _ (hret_mem (u s)) _ (hret_mem (v s))
    have h2 : ‖ε • G q s (ret (u s)) - ε • G q s (ret (v s))‖ ≤
        (|ε| * L_g_nn) * ‖ret (u s) - ret (v s)‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hG_lip q hq s _ (hret_mem (u s)) _ (hret_mem (v s))) (abs_nonneg ε)
    have hret_uv : ‖ret (u s) - ret (v s)‖ ≤ 2 * ‖u s - v s‖ := by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using hret_lip.dist_le_mul (u s) (v s)
    have hre : F q u s - F q v s = (Ψ q s (ret (u s)) - Ψ q s (ret (v s))) +
        (ε • G q s (ret (u s)) - ε • G q s (ret (v s))) := by dsimp only [F, ret]; abel
    calc ‖F q u s - F q v s‖
        ≤ ‖Ψ q s (ret (u s)) - Ψ q s (ret (v s))‖ +
            ‖ε • G q s (ret (u s)) - ε • G q s (ret (v s))‖ := hre ▸ norm_add_le _ _
      _ ≤ ((η : ℝ) + |ε| * L_g_nn) * ‖ret (u s) - ret (v s)‖ := by linarith
      _ ≤ ((η : ℝ) + |ε| * L_g_nn) * (2 * ‖u s - v s‖) :=
          mul_le_mul_of_nonneg_left hret_uv (by positivity)
      _ = L_Φ * ‖u s - v s‖ := by dsimp only [L_Φ]; ring
  have hF_param : ∀ u : ℝ →ᵇ E,
      ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ F q.1 u q.2) ((univ ×ˢ S) ×ˢ univ) := fun u ↦ by
    have hmap_w : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ w q.1.2 (τ q.2)) ((univ ×ˢ S) ×ˢ univ) :=
      h_wτ_cont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨hq.1.2, mem_univ _⟩
    have hret_u : Continuous fun q : (ℝ × Λ) × ℝ ↦ ret (u q.2) :=
      hret_lip.continuous.comp (u.continuous.comp continuous_snd)
    have hN1 : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ N ((w q.1.2 (τ q.2) - a) + ret (u q.2)))
        ((univ ×ˢ S) ×ˢ univ) :=
      hN_lip_d.continuousOn.comp
        ((hmap_w.sub continuousOn_const).add hret_u.continuousOn)
        fun q hq ↦ hw_plus_mem hq.1.2 q.2 (hret_mem (u q.2))
    have hN2 : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ N (w q.1.2 (τ q.2) - a))
        ((univ ×ˢ S) ×ˢ univ) :=
      hN_lip_d.continuousOn.comp (hmap_w.sub continuousOn_const)
        fun q hq ↦ hw_sub_mem hq.1.2 q.2
    have hG_c : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ G q.1 q.2 (ret (u q.2)))
        ((univ ×ˢ S) ×ˢ univ) :=
      hg_cont.comp
        ((hmap_w.add hret_u.continuousOn).prodMk
          ((hτ_cont.comp continuous_snd).add continuous_fst.fst).continuousOn)
        fun q hq ↦ ⟨hw_tube q.1.2 hq.1.2 (τ q.2) (hτ_le_P q.2)
          (hw_tube_mem q.1.2 q.2 (hret_mem (u q.2))), mem_univ _⟩
    exact (hN1.sub hN2).add (continuousOn_const.smul hG_c)
  have hu_cont : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ u_star q.1 q.2) ((univ ×ˢ S) ×ˢ univ) :=
    continuousOn_retracted_green_fixedPt hs hu hα hL_Φ (by positivity)
      hu_fp hF_cont hF_bdd hF_lip hF_param
  let y_half : ℝ → Λ → ℝ → E := fun t_shift lam s ↦ w lam s + u_star (t_shift, lam) s
  have hy_half_cont : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y_half q.1.1 q.1.2 q.2)
      ((univ ×ˢ S) ×ˢ Iic P_end) :=
    (hw_cont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
      (fun (q : (ℝ × Λ) × ℝ) (hq : q ∈ (univ ×ˢ S) ×ˢ Iic P_end) ↦ ⟨hq.1.2, hq.2⟩)).add
      (hu_cont.mono (prod_mono_right (subset_univ _)))
  have hy_half_bd (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) (s : ℝ) :
      ‖y_half t_shift lam s - w lam s‖ ≤ C_half * |ε| := by
    rw [show y_half t_shift lam s - w lam s = u_star (t_shift, lam) s by
      dsimp only [y_half]; abel]
    exact ((u_star (t_shift, lam)).norm_coe_le_norm s).trans
      (hu_norm_bd (t_shift, lam) ⟨mem_univ _, hlam⟩)
  have hy_half_r (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) (s : ℝ) :
      ‖y_half t_shift lam s - w lam s‖ ≤ r_half :=
    (hy_half_bd t_shift hlam s).trans hε_r
  have hy_half_tube (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) (s : ℝ) :
      y_half t_shift lam s ∈ closedBall (w lam s) δ₀ := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hy_half_r t_shift hlam s).trans hr_half_δ
  have hy_half_within (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) :
      ∀ s ≤ p_cut, HasDerivWithinAt (y_half t_shift lam)
        (f (y_half t_shift lam s) + ε • g (y_half t_shift lam s) (s + t_shift)) (Iic p_cut) s := by
    intro s hs_cut
    have hw_d : HasDerivWithinAt (w lam) (f (w lam s)) (Iic p_cut) s :=
      (hw_deriv lam hlam s (hs_cut.trans hp_cut_P)).mono (Iic_subset_Iic.2 hp_cut_P)
    have hz_d : HasDerivAt (u_star (t_shift, lam))
        (A (u_star (t_shift, lam) s) + F (t_shift, lam) (u_star (t_shift, lam)) s) s := by
      let u_q : ℝ →ᵇ E := u_star (t_shift, lam)
      have hz_eq : (u_q : ℝ → E) = A.greenIntegral P (F (t_shift, lam) u_q) :=
        funext (hu_fp (t_shift, lam) ⟨mem_univ _, hlam⟩)
      have hd := A.hasDerivAt_greenIntegral hs hu hα
        (hF_cont (t_shift, lam) ⟨mem_univ _, hlam⟩ u_q)
        (hF_bdd (t_shift, lam) ⟨mem_univ _, hlam⟩ u_q) s
      rwa [← hz_eq] at hd
    have hret_z : ret (u_star (t_shift, lam) s) = u_star (t_shift, lam) s :=
      TauCeti.radialRetraction_of_norm_le <|
        ((u_star (t_shift, lam)).norm_coe_le_norm s).trans
          ((hu_norm_bd _ ⟨mem_univ _, hlam⟩).trans hε_r)
    refine (hw_d.add hz_d.hasDerivWithinAt).congr_deriv ?_
    dsimp only [F, Ψ, G, y_half, τ]
    rw [min_eq_left hs_cut, hret_z]
    dsimp only [N]
    rw [show a + (w lam s - a + u_star (t_shift, lam) s) = y_half t_shift lam s by
        dsimp only [y_half]; abel,
      show a + (w lam s - a) = w lam s by abel, map_add]
    abel
  have hy_half_at (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) :
      ∀ s < p_cut, HasDerivAt (y_half t_shift lam)
        (f (y_half t_shift lam s) + ε • g (y_half t_shift lam s) (s + t_shift)) s := fun s hs_lt ↦
    (hy_half_within t_shift hlam s hs_lt.le).hasDerivAt (Iic_mem_nhds hs_lt)
  have hy_half_tendsto (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) :
      Tendsto (fun s ↦ y_half t_shift lam s - a_ε (s + t_shift)) atBot (𝓝 0) := by
    let Δ : ℝ → E := fun s ↦ y_half t_shift lam s - a_ε (s + t_shift)
    let R : ℝ → E := fun s ↦
      (N (y_half t_shift lam s - a) - N (a_ε (s + t_shift) - a)) +
        ε • (g (y_half t_shift lam s) (s + t_shift) - g (a_ε (s + t_shift)) (s + t_shift))
    have hy_c : ContinuousOn (y_half t_shift lam) (Iic p_cut) :=
      hy_half_cont.comp (f := fun s : ℝ ↦ ((t_shift, lam), s))
        (continuousOn_const.prodMk continuousOn_id)
        (fun (s : ℝ) (hs : s ∈ Iic p_cut) ↦ ⟨⟨mem_univ t_shift, hlam⟩, hs.trans hp_cut_P⟩)
    have ha_c : Continuous fun s ↦ a_ε (s + t_shift) :=
      (continuous_iff_continuousAt.2 fun t ↦ (ha_deriv t).continuousAt).comp
        (continuous_id.add continuous_const)
    have hy_dich (s : ℝ) (hs_le : s ≤ p_cut) : y_half t_shift lam s - a ∈ closedBall 0 r_dich := by
      rw [mem_closedBall_zero_iff, show y_half t_shift lam s - a =
        (w lam s - a) + (y_half t_shift lam s - w lam s) by abel]
      exact (norm_add_le _ _).trans
        ((add_le_add (hw_near lam hlam s hs_le) (hy_half_r t_shift hlam s)).trans
          (by dsimp only [r_half]; linarith))
    have ha_dich (s : ℝ) : a_ε (s + t_shift) - a ∈ closedBall 0 r_dich := by
      rw [mem_closedBall_zero_iff]; exact (ha_bd _).trans (by dsimp only [r_half]; linarith)
    have ha_tube (s : ℝ) (hs_le : s ≤ p_cut) : a_ε (s + t_shift) ∈ closedBall (w lam s) δ₀ := by
      rw [mem_closedBall, dist_eq_norm,
        show a_ε (s + t_shift) - w lam s = (a_ε (s + t_shift) - a) - (w lam s - a) by abel]
      exact (norm_sub_le _ _).trans
        ((add_le_add (ha_bd _) (hw_near lam hlam s hs_le)).trans
          (by dsimp only [r_half]; linarith))
    have hR_cont : ContinuousOn R (Iic p_cut) := by
      have hN1 := hN_lip_d.continuousOn.comp (hy_c.sub continuousOn_const) hy_dich
      have hN2 := (hN_lip_d.continuousOn.comp_continuous (ha_c.sub continuous_const)
        ha_dich).continuousOn (s := Iic p_cut)
      have hg1 : ContinuousOn (fun s ↦ g (y_half t_shift lam s) (s + t_shift)) (Iic p_cut) :=
        hg_cont.comp (hy_c.prodMk (continuousOn_id.add continuousOn_const))
          fun s hs ↦ ⟨hw_tube lam hlam s (hs.trans hp_cut_P) (hy_half_tube t_shift hlam s),
            mem_univ _⟩
      have hg2 : ContinuousOn (fun s ↦ g (a_ε (s + t_shift)) (s + t_shift)) (Iic p_cut) :=
        hg_cont.comp (ha_c.continuousOn.prodMk (continuousOn_id.add continuousOn_const))
          fun s hs ↦ ⟨hw_tube lam hlam s (hs.trans hp_cut_P) (ha_tube s hs), mem_univ _⟩
      exact (hN1.sub hN2).add (continuousOn_const.smul (hg1.sub hg2))
    have hΔ_deriv : ∀ s < p_cut, HasDerivAt Δ (A (Δ s) + R s) s := fun s hs_lt ↦ by
      have ha_s : HasDerivAt (fun r ↦ a_ε (r + t_shift))
          (f (a_ε (s + t_shift)) + ε • g (a_ε (s + t_shift)) (s + t_shift)) s := by
        simpa only [Function.comp_def, id_eq, one_smul] using
          (ha_deriv (s + t_shift)).scomp s ((hasDerivAt_id s).add_const t_shift)
      refine ((hy_half_at t_shift hlam s hs_lt).sub ha_s).congr_deriv ?_
      simp only [R, N, Δ, add_sub_cancel, smul_sub, map_sub]; abel
    have hΔ_bdd : ∀ s ≤ p_cut, ‖Δ s‖ ≤ r_dich + r_half := fun s hs_le ↦ by
      rw [show Δ s = (y_half t_shift lam s - a) - (a_ε (s + t_shift) - a) by dsimp only [Δ]; abel]
      exact (norm_sub_le _ _).trans
        (add_le_add (mem_closedBall_zero_iff.1 (hy_dich s hs_le)) (ha_bd _))
    let q_lip : ℝ := (η : ℝ) + |ε| * L_g_nn
    have hR_le : ∀ s ≤ p_cut, ‖R s‖ ≤ q_lip * ‖Δ s‖ := fun s hs_le ↦ by
      have hN_est : ‖N (y_half t_shift lam s - a) - N (a_ε (s + t_shift) - a)‖ ≤
          (η : ℝ) * ‖Δ s‖ := by
        simpa only [sub_sub_sub_cancel_right] using
          hN_lip_d.norm_sub_le (hy_dich s hs_le) (ha_dich s)
      have hg_est :
          ‖ε • (g (y_half t_shift lam s) (s + t_shift) - g (a_ε (s + t_shift)) (s + t_shift))‖ ≤
            (|ε| * L_g_nn) * ‖Δ s‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        have hgl := hg_lip lam hlam s (hs_le.trans hp_cut_P) (s + t_shift)
          (y_half t_shift lam s) (hy_half_tube t_shift hlam s)
          (a_ε (s + t_shift)) (ha_tube s hs_le)
        exact mul_le_mul_of_nonneg_left
          (hgl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (abs_nonneg ε)
      exact (norm_add_le _ _).trans ((add_le_add hN_est hg_est).trans_eq (by ring))
    have hq_bd : 2 * (K : ℝ) * q_lip / (α : ℝ) ≤ 1 / 4 := by
      have hα_pos : (0 : ℝ) < α := hα
      have hq_sum : q_lip ≤ (α : ℝ) / (8 * ((K : ℝ) + 1)) := by
        have h1 : (α : ℝ) / (16 * ((K : ℝ) + 1)) + (α : ℝ) / (16 * ((K : ℝ) + 1)) =
            (α : ℝ) / (8 * ((K : ℝ) + 1)) := by field_simp; ring
        have hη_val : (η : ℝ) = (α : ℝ) / (16 * ((K : ℝ) + 1)) := rfl
        have hq_val : q_lip = (η : ℝ) + |ε| * L_g_nn := rfl
        linarith
      calc 2 * (K : ℝ) * q_lip / (α : ℝ)
          ≤ 2 * (K : ℝ) * ((α : ℝ) / (8 * ((K : ℝ) + 1))) / (α : ℝ) := by gcongr
        _ = (K : ℝ) / (4 * ((K : ℝ) + 1)) := by field_simp [hα_pos.ne']; ring
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [K.coe_nonneg]
    exact tendsto_atBot_of_dichotomy_tail hs hu hα hAP (hy_c.sub ha_c.continuousOn)
      hR_cont hΔ_deriv hΔ_bdd hR_le (by positivity) hq_bd
  let F₀ : Λ → ℝ → E → E := fun lam s x ↦ f (TauCeti.centeredRadialRetraction (w lam s) δ₀ x)
  let F_ε : (ℝ × Λ) → ℝ → E → E := fun q s x ↦
    f (TauCeti.centeredRadialRetraction (w q.2 s) δ₀ x) +
      ε • g (TauCeti.centeredRadialRetraction (w q.2 s) δ₀ x) (s + q.1)
  have hret_mem_c (lam : Λ) (s : ℝ) (x : E) :
      TauCeti.centeredRadialRetraction (w lam s) δ₀ x ∈ closedBall (w lam s) δ₀ :=
    TauCeti.centeredRadialRetraction_mem_closedBall hδ₀.le x
  have hret_lip_c (lam : Λ) (s : ℝ) (x y : E) :
      ‖TauCeti.centeredRadialRetraction (w lam s) δ₀ x -
        TauCeti.centeredRadialRetraction (w lam s) δ₀ y‖ ≤ 2 * ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using
      (TauCeti.lipschitzWith_centeredRadialRetraction (x₀ := w lam s) hδ₀.le).dist_le_mul x y
  have hw_Icc {lam : Λ} (hlam : lam ∈ S) : ContinuousOn (w lam) (Icc p_cut P_end) :=
    hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs_Icc ↦ ⟨hlam, hs_Icc.2⟩
  have hret_cont {lam : Λ} (hlam : lam ∈ S) : ContinuousOn
      (fun q : ℝ × E ↦ TauCeti.centeredRadialRetraction (w lam q.1) δ₀ q.2)
      (Icc p_cut P_end ×ˢ univ) := by
    rw [show (fun q : ℝ × E ↦ TauCeti.centeredRadialRetraction (w lam q.1) δ₀ q.2) =
        fun q ↦ w lam q.1 + TauCeti.radialRetraction δ₀ (q.2 - w lam q.1) from
      funext fun q ↦ TauCeti.centeredRadialRetraction_def _ _ _]
    exact ((hw_Icc hlam).comp continuousOn_fst
        (fun (q : ℝ × E) (hq : q ∈ Icc p_cut P_end ×ˢ univ) ↦ hq.1)).add
      ((TauCeti.lipschitzWith_radialRetraction hδ₀.le).continuous.comp_continuousOn
        (continuousOn_snd.sub ((hw_Icc hlam).comp continuousOn_fst
          (fun (q : ℝ × E) (hq : q ∈ Icc p_cut P_end ×ˢ univ) ↦ hq.1))))
  have hF₀_cont {lam : Λ} (hlam : lam ∈ S) :
      ContinuousOn (Function.uncurry (F₀ lam)) (Icc p_cut P_end ×ˢ univ) :=
    hf_cont.comp (hret_cont hlam) fun q hq ↦ hw_tube lam hlam q.1 hq.1.2 (hret_mem_c lam q.1 q.2)
  have hF_ε_cont (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) :
      ContinuousOn (Function.uncurry (F_ε (t_shift, lam))) (Icc p_cut P_end ×ˢ univ) :=
    (hF₀_cont hlam).add (continuousOn_const.smul
      (hg_cont.comp ((hret_cont hlam).prodMk (continuousOn_fst.add continuousOn_const))
        fun q hq ↦ ⟨hw_tube lam hlam q.1 hq.1.2 (hret_mem_c lam q.1 q.2), mem_univ _⟩))
  have hF₀_lip {lam : Λ} (hlam : lam ∈ S) :
      ∀ s ∈ Icc p_cut P_end, ∀ x y, ‖F₀ lam s x - F₀ lam s y‖ ≤ K_eff * ‖x - y‖ :=
    fun s hs_Icc x y ↦
    calc ‖F₀ lam s x - F₀ lam s y‖
        ≤ max L_f 0 * ‖TauCeti.centeredRadialRetraction (w lam s) δ₀ x -
            TauCeti.centeredRadialRetraction (w lam s) δ₀ y‖ :=
          (hf_lip lam hlam s hs_Icc.2 _ (hret_mem_c lam s x) _ (hret_mem_c lam s y)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ ≤ max L_f 0 * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hret_lip_c lam s x y) (le_max_right _ _)
      _ ≤ K_eff * ‖x - y‖ := by dsimp only [K_eff]; nlinarith [norm_nonneg (x - y)]
  have hF_ε_lip (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) :
      ∀ s ∈ Icc p_cut P_end, ∀ x y,
        ‖F_ε (t_shift, lam) s x - F_ε (t_shift, lam) s y‖ ≤
          (K_eff + 2 * |ε| * L_g_nn) * ‖x - y‖ := fun s hs_Icc x y ↦ by
    have hre : F_ε (t_shift, lam) s x - F_ε (t_shift, lam) s y = (F₀ lam s x - F₀ lam s y) +
        ε • (g (TauCeti.centeredRadialRetraction (w lam s) δ₀ x) (s + t_shift) -
          g (TauCeti.centeredRadialRetraction (w lam s) δ₀ y) (s + t_shift)) := by
      dsimp only [F_ε, F₀]; rw [smul_sub]; abel
    calc ‖F_ε (t_shift, lam) s x - F_ε (t_shift, lam) s y‖
        ≤ ‖F₀ lam s x - F₀ lam s y‖ +
            |ε| * ‖g (TauCeti.centeredRadialRetraction (w lam s) δ₀ x) (s + t_shift) -
              g (TauCeti.centeredRadialRetraction (w lam s) δ₀ y) (s + t_shift)‖ := by
          rw [hre, ← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
      _ ≤ K_eff * ‖x - y‖ + |ε| * (L_g_nn * (2 * ‖x - y‖)) := by
          refine add_le_add (hF₀_lip hlam s hs_Icc x y)
            (mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε))
          exact ((hg_lip lam hlam s hs_Icc.2 (s + t_shift) _ (hret_mem_c lam s x) _
            (hret_mem_c lam s y)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hret_lip_c lam s x y) hLg_nn)
      _ = (K_eff + 2 * |ε| * L_g_nn) * ‖x - y‖ := by ring
  let y_fwd : ℝ → Λ → ℝ → E := fun t_shift lam s ↦
    ODE.nonautFlow (F_ε (t_shift, lam)) p_cut P_end p_cut (y_half t_shift lam p_cut) s
  have hw_flow {lam : Λ} (hlam : lam ∈ S) :
      EqOn (w lam) (ODE.nonautFlow (F₀ lam) p_cut P_end p_cut (w lam p_cut))
        (Icc p_cut P_end) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hp_cut_P⟩ (hF₀_cont hlam) (hF₀_lip hlam)
      (hw_Icc hlam) rfl fun s hs_Ioo ↦ ?_
    have hwd := (hw_deriv lam hlam s hs_Ioo.2.le).hasDerivAt (Iic_mem_nhds hs_Ioo.2)
    have hret_w : F₀ lam s (w lam s) = f (w lam s) := by
      dsimp only [F₀]
      rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (mem_closedBall_self hδ₀.le)]
    exact hret_w.symm ▸ hwd
  have hy_fwd_bound (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) {s : ℝ}
      (hs_Icc : s ∈ Icc p_cut P_end) : ‖y_fwd t_shift lam s - w lam s‖ ≤ C * |ε| := by
    rw [hw_flow hlam hs_Icc, ← dist_eq_norm, dist_comm]
    have hpert : ∀ r ∈ Icc p_cut P_end, ∀ x,
        ‖F₀ lam r x - F_ε (t_shift, lam) r x‖ ≤ |ε| * M_g_nn := fun r hr_Icc x ↦ by
      have hre : F₀ lam r x - F_ε (t_shift, lam) r x =
          -(ε • g (TauCeti.centeredRadialRetraction (w lam r) δ₀ x) (r + t_shift)) := by
        dsimp only [F₀, F_ε]; abel
      rw [hre, norm_neg, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (hg_bdd_nn _ (hw_tube lam hlam r hr_Icc.2 (hret_mem_c lam r x)) _) (abs_nonneg ε)
    have hgr := ODE.dist_nonautFlow_le (t₀ := p_cut) ⟨le_rfl, hp_cut_P⟩ hs_Icc
      (hF₀_cont hlam) (hF₀_lip hlam) (hF_ε_cont t_shift hlam) (hF_ε_lip t_shift hlam)
      hpert (w lam p_cut) (y_half t_shift lam p_cut)
    have hdist0 : dist (w lam p_cut) (y_half t_shift lam p_cut) ≤ C_half * |ε| := by
      rw [dist_comm, dist_eq_norm]; exact hy_half_bd t_shift hlam p_cut
    have hexp_le : Real.exp (K_eff * |s - p_cut|) ≤ Real.exp (K_eff * (P_end - p_cut)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK_eff.le)
      rw [abs_of_nonneg (sub_nonneg.2 hs_Icc.1)]; linarith [hs_Icc.2]
    refine hgr.trans ?_
    rw [gronwallBound_of_K_ne_0 hK_eff.ne']
    have hexp_sub_nn : 0 ≤ Real.exp (K_eff * |s - p_cut|) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK_eff.le (abs_nonneg _)))
    calc dist (w lam p_cut) (y_half t_shift lam p_cut) * Real.exp (K_eff * |s - p_cut|) +
            (|ε| * M_g_nn) / K_eff * (Real.exp (K_eff * |s - p_cut|) - 1)
        ≤ (C_half * |ε|) * Real.exp (K_eff * (P_end - p_cut)) +
            (|ε| * M_g_nn) / K_eff * (Real.exp (K_eff * (P_end - p_cut)) - 1) := by gcongr
      _ = C * |ε| := by dsimp only [C]; ring
  have hy_fwd_tube (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) {s : ℝ}
      (hs_Icc : s ∈ Icc p_cut P_end) : y_fwd t_shift lam s ∈ closedBall (w lam s) δ₀ := by
    rw [mem_closedBall, dist_eq_norm]; exact (hy_fwd_bound t_shift hlam hs_Icc).trans (by linarith)
  have hy_fwd_tube_half (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) {s : ℝ}
      (hs_Icc : s ∈ Icc p_cut P_end) :
      y_fwd t_shift lam s ∈ closedBall (w lam s) (δ₀ / 2) := by
    rw [mem_closedBall, dist_eq_norm]; exact (hy_fwd_bound t_shift hlam hs_Icc).trans hε_C
  have hy_fwd_field (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) {s : ℝ}
      (hs_Icc : s ∈ Icc p_cut P_end) :
      F_ε (t_shift, lam) s (y_fwd t_shift lam s) =
        f (y_fwd t_shift lam s) + ε • g (y_fwd t_shift lam s) (s + t_shift) := by
    dsimp only [F_ε]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (hy_fwd_tube t_shift hlam hs_Icc)]
  have hy_fwd_deriv (t_shift : ℝ) {lam : Λ} (hlam : lam ∈ S) {s : ℝ}
      (hs_Icc : s ∈ Icc p_cut P_end) :
      HasDerivWithinAt (y_fwd t_shift lam)
        (f (y_fwd t_shift lam s) + ε • g (y_fwd t_shift lam s) (s + t_shift))
        (Icc p_cut P_end) s := by
    have hd := ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hp_cut_P⟩ (hF_ε_cont t_shift hlam)
      (hF_ε_lip t_shift hlam) (y_half t_shift lam p_cut) hs_Icc
    change HasDerivWithinAt (y_fwd t_shift lam)
      (F_ε (t_shift, lam) s (y_fwd t_shift lam s)) (Icc p_cut P_end) s at hd
    rwa [hy_fwd_field t_shift hlam hs_Icc] at hd
  have hy_fwd_cont : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y_fwd q.1.1 q.1.2 q.2)
      ((univ ×ˢ S) ×ˢ Icc p_cut P_end) := by
    intro ⟨⟨t₀, lam₀⟩, s₀⟩ ⟨⟨_, hlam₀⟩, hs₀⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε_tol hε_tol
    have hy₀_cont : ContinuousOn (y_fwd t₀ lam₀) (Icc p_cut P_end) :=
      ODE.continuousOn_nonautFlow ⟨le_rfl, hp_cut_P⟩ (hF_ε_cont t₀ hlam₀)
        (hF_ε_lip t₀ hlam₀) (y_half t₀ lam₀ p_cut)
    have hs₀_within := Metric.tendsto_nhds.1 (hy₀_cont s₀ hs₀).tendsto
    have hU_s : {s | dist (y_fwd t₀ lam₀ s) (y_fwd t₀ lam₀ s₀) < ε_tol / 2} ∈
        𝓝[Icc p_cut P_end] s₀ := hs₀_within (ε_tol / 2) (half_pos hε_tol)
    let K_gron : ℝ := max L_f 0 + |ε| * L_g_nn + 1
    have hK_gron : 0 < K_gron := by positivity
    have hL_le : max L_f 0 + |ε| * L_g_nn ≤ K_gron := by dsimp only [K_gron]; linarith
    let E_gron : ℝ := Real.exp (K_gron * (P_end - p_cut))
    have hE_gron : 0 < E_gron := Real.exp_pos _
    let η_step : ℝ := (ε_tol / 8) / E_gron
    have hη_step : 0 < η_step := by positivity
    let φ_w : Λ → ℝ → E := fun lam r ↦ w lam r - w lam₀ r
    have hφ_w_cont : ContinuousOn (Function.uncurry φ_w) (S ×ˢ Icc p_cut P_end) :=
      (hw_cont.mono (Set.prod_mono_right Icc_subset_Iic_self)).sub
        (hw_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun (q : Λ × ℝ) (hq : q ∈ S ×ˢ Icc p_cut P_end) ↦ ⟨hlam₀, hq.2.2⟩)
    obtain ⟨W_w, hW_w_mem, hW_w_lt⟩ := exists_nhdsWithin_forall_Icc_norm_lt hlam₀ (half_pos hδ₀)
      hφ_w_cont (fun r _ ↦ sub_self _)
    let φ_g : ℝ → ℝ → E := fun t_shift r ↦
      ε • (g (y_fwd t₀ lam₀ r) (r + t_shift) - g (y_fwd t₀ lam₀ r) (r + t₀))
    have hφ_g_cont : ContinuousOn (Function.uncurry φ_g) (univ ×ˢ Icc p_cut P_end) := by
      have hy_r : ContinuousOn (fun q : ℝ × ℝ ↦ y_fwd t₀ lam₀ q.2) (univ ×ˢ Icc p_cut P_end) :=
        hy₀_cont.comp continuousOn_snd fun _ hq ↦ hq.2
      have hg1 : ContinuousOn (fun q : ℝ × ℝ ↦ g (y_fwd t₀ lam₀ q.2) (q.2 + q.1))
          (univ ×ˢ Icc p_cut P_end) :=
        hg_cont.comp (hy_r.prodMk (continuousOn_snd.add continuousOn_fst))
          fun q hq ↦ ⟨hw_tube lam₀ hlam₀ q.2 hq.2.2 (hy_fwd_tube t₀ hlam₀ hq.2), mem_univ _⟩
      have hg2 : ContinuousOn (fun q : ℝ × ℝ ↦ g (y_fwd t₀ lam₀ q.2) (q.2 + t₀))
          (univ ×ˢ Icc p_cut P_end) :=
        hg_cont.comp (hy_r.prodMk (continuousOn_snd.add continuousOn_const))
          fun q hq ↦ ⟨hw_tube lam₀ hlam₀ q.2 hq.2.2 (hy_fwd_tube t₀ hlam₀ hq.2), mem_univ _⟩
      exact continuousOn_const.smul (hg1.sub hg2)
    obtain ⟨W_t, hW_t_mem, hW_t_lt⟩ := exists_nhdsWithin_forall_Icc_norm_lt (mem_univ t₀)
      hη_step hφ_g_cont (fun r _ ↦ by simp only [φ_g, sub_self, smul_zero])
    rw [nhdsWithin_univ] at hW_t_mem
    have h_init_ct := (hy_half_cont ((t₀, lam₀), p_cut) ⟨⟨mem_univ _, hlam₀⟩, hp_cut_P⟩).tendsto
    rw [nhdsWithin_prod_eq] at h_init_ct
    have h_init_ball := h_init_ct (ball_mem_nhds _ hη_step)
    obtain ⟨W_init, hW_init_mem, B_init, hB_init_mem, h_init_prod⟩ :=
      Filter.mem_prod_iff.1 h_init_ball
    have h_p_cut_mem : p_cut ∈ B_init := mem_of_mem_nhdsWithin hp_cut_P hB_init_mem
    have h_param_mem : (W_t ×ˢ W_w) ∩ W_init ∈ 𝓝[univ ×ˢ S] (t₀, lam₀) := by
      have h1 : W_t ×ˢ W_w ∈ 𝓝[univ ×ˢ S] (t₀, lam₀) := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Filter.prod_mem_prod hW_t_mem hW_w_mem
      exact Filter.inter_mem h1 hW_init_mem
    have h_full_mem : ((W_t ×ˢ W_w) ∩ W_init) ×ˢ {s | dist (y_fwd t₀ lam₀ s)
        (y_fwd t₀ lam₀ s₀) < ε_tol / 2} ∈
        𝓝[(univ ×ˢ S) ×ˢ Icc p_cut P_end] ((t₀, lam₀), s₀) := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod h_param_mem hU_s
    filter_upwards [h_full_mem, self_mem_nhdsWithin] with q hq_mem hq_set
    rcases hq_mem with ⟨⟨⟨htW, hlamW⟩, hinitW⟩, hs_close⟩
    rcases hq_set with ⟨⟨_, hlam⟩, hs_Icc⟩
    let Δ : ℝ → E := fun r ↦ y_fwd q.1.1 q.1.2 r - y_fwd t₀ lam₀ r
    let Δ' : ℝ → E := fun r ↦
      (f (y_fwd q.1.1 q.1.2 r) + ε • g (y_fwd q.1.1 q.1.2 r) (r + q.1.1)) -
        (f (y_fwd t₀ lam₀ r) + ε • g (y_fwd t₀ lam₀ r) (r + t₀))
    have hΔ_cont : ContinuousOn Δ (Icc p_cut P_end) :=
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hp_cut_P⟩ (hF_ε_cont q.1.1 hlam)
        (hF_ε_lip q.1.1 hlam) (y_half q.1.1 q.1.2 p_cut)).sub hy₀_cont
    have hΔ_deriv : ∀ r ∈ Ico p_cut P_end, HasDerivWithinAt Δ (Δ' r) (Ici r) r := by
      intro r hr
      have hr_Icc : r ∈ Icc p_cut P_end := ⟨hr.1, hr.2.le⟩
      have hd1 := hy_fwd_deriv q.1.1 hlam hr_Icc
      have hd2 := hy_fwd_deriv t₀ hlam₀ hr_Icc
      have hsub := hd1.sub hd2
      have hsub' : HasDerivWithinAt Δ (Δ' r) (Icc p_cut P_end ∩ Ici r) r :=
        hsub.mono inter_subset_left
      refine hsub'.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ?_)
      refine ⟨Iio P_end, isOpen_Iio, hr.2, fun x hx ↦ ?_⟩
      exact ⟨⟨hr.1.trans hx.2, hx.1.le⟩, hx.2⟩
    have hΔ_init : ‖Δ p_cut‖ ≤ η_step := by
      have h0 : y_fwd q.1.1 q.1.2 p_cut = y_half q.1.1 q.1.2 p_cut :=
        ODE.nonautFlow_init _ ⟨le_rfl, hp_cut_P⟩ _
      have h1 : y_fwd t₀ lam₀ p_cut = y_half t₀ lam₀ p_cut :=
        ODE.nonautFlow_init _ ⟨le_rfl, hp_cut_P⟩ _
      dsimp only [Δ]; rw [h0, h1, ← dist_eq_norm]
      exact (h_init_prod (mk_mem_prod hinitW h_p_cut_mem)).le
    have hΔ_bd : ∀ r ∈ Ico p_cut P_end, ‖Δ' r‖ ≤ K_gron * ‖Δ r‖ + η_step := by
      intro r hr
      have hr_Icc : r ∈ Icc p_cut P_end := ⟨hr.1, hr.2.le⟩
      have h1_mem : y_fwd q.1.1 q.1.2 r ∈ closedBall (w lam₀ r) δ₀ := by
        rw [mem_closedBall, dist_eq_norm,
          show y_fwd q.1.1 q.1.2 r - w lam₀ r =
            (y_fwd q.1.1 q.1.2 r - w q.1.2 r) + φ_w q.1.2 r by dsimp only [φ_w]; abel]
        have h_half : ‖y_fwd q.1.1 q.1.2 r - w q.1.2 r‖ ≤ δ₀ / 2 :=
          by simpa only [mem_closedBall, dist_eq_norm] using hy_fwd_tube_half q.1.1 hlam hr_Icc
        have h_w : ‖φ_w q.1.2 r‖ < δ₀ / 2 := hW_w_lt q.1.2 hlamW r hr_Icc
        linarith [norm_add_le (y_fwd q.1.1 q.1.2 r - w q.1.2 r) (φ_w q.1.2 r)]
      have h2_mem : y_fwd t₀ lam₀ r ∈ closedBall (w lam₀ r) δ₀ := hy_fwd_tube t₀ hlam₀ hr_Icc
      have hf_bd : ‖f (y_fwd q.1.1 q.1.2 r) - f (y_fwd t₀ lam₀ r)‖ ≤ max L_f 0 * ‖Δ r‖ :=
        (hf_lip lam₀ hlam₀ r hr.2.le _ h1_mem _ h2_mem).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hg_bd1 : ‖ε • (g (y_fwd q.1.1 q.1.2 r) (r + q.1.1) - g (y_fwd t₀ lam₀ r) (r + q.1.1))‖ ≤
          (|ε| * L_g_nn) * ‖Δ r‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hg_lip lam₀ hlam₀ r hr.2.le (r + q.1.1) _ h1_mem _ h2_mem).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (abs_nonneg ε)
      have hg_bd2 : ‖φ_g q.1.1 r‖ ≤ η_step := (hW_t_lt q.1.1 htW r hr_Icc).le
      have h_decomp : Δ' r = (f (y_fwd q.1.1 q.1.2 r) - f (y_fwd t₀ lam₀ r)) +
          ε • (g (y_fwd q.1.1 q.1.2 r) (r + q.1.1) - g (y_fwd t₀ lam₀ r) (r + q.1.1)) +
          φ_g q.1.1 r := by
        dsimp only [Δ', φ_g]; rw [smul_sub, smul_sub]; abel
      rw [h_decomp]
      calc ‖(f (y_fwd q.1.1 q.1.2 r) - f (y_fwd t₀ lam₀ r)) +
              ε • (g (y_fwd q.1.1 q.1.2 r) (r + q.1.1) - g (y_fwd t₀ lam₀ r) (r + q.1.1)) +
              φ_g q.1.1 r‖
          ≤ ‖f (y_fwd q.1.1 q.1.2 r) - f (y_fwd t₀ lam₀ r)‖ +
              ‖ε • (g (y_fwd q.1.1 q.1.2 r) (r + q.1.1) - g (y_fwd t₀ lam₀ r) (r + q.1.1))‖ +
              ‖φ_g q.1.1 r‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ max L_f 0 * ‖Δ r‖ + (|ε| * L_g_nn) * ‖Δ r‖ + η_step :=
            add_le_add (add_le_add hf_bd hg_bd1) hg_bd2
        _ = (max L_f 0 + |ε| * L_g_nn) * ‖Δ r‖ + η_step := by ring
        _ ≤ K_gron * ‖Δ r‖ + η_step := by gcongr
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hΔ_cont hΔ_deriv hΔ_init hΔ_bd
      q.2 hs_Icc
    have h_gron_lt : gronwallBound η_step K_gron η_step (q.2 - p_cut) < ε_tol / 2 := by
      rw [gronwallBound_of_K_ne_0 hK_gron.ne']
      have hexp_s : Real.exp (K_gron * (q.2 - p_cut)) ≤ E_gron :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right hs_Icc.2 p_cut) hK_gron.le)
      have hK_ge1 : 1 ≤ K_gron := by
        dsimp only [K_gron]; linarith [le_max_right L_f 0, mul_nonneg (abs_nonneg ε) hLg_nn]
      have h_sub_le : Real.exp (K_gron * (q.2 - p_cut)) - 1 ≤ E_gron :=
        (sub_le_self _ zero_le_one).trans hexp_s
      have h_part1 : η_step * Real.exp (K_gron * (q.2 - p_cut)) ≤ ε_tol / 8 := by
        calc η_step * Real.exp (K_gron * (q.2 - p_cut))
            ≤ η_step * E_gron := mul_le_mul_of_nonneg_left hexp_s hη_step.le
          _ = ε_tol / 8 := by dsimp only [η_step]; exact div_mul_cancel₀ _ hE_gron.ne'
      have h_part2 : η_step / K_gron * (Real.exp (K_gron * (q.2 - p_cut)) - 1) ≤ ε_tol / 8 := by
        have h1 : η_step / K_gron ≤ η_step := div_le_self hη_step.le hK_ge1
        have h2 : 0 ≤ Real.exp (K_gron * (q.2 - p_cut)) - 1 :=
          sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK_gron.le (sub_nonneg.2 hs_Icc.1)))
        calc η_step / K_gron * (Real.exp (K_gron * (q.2 - p_cut)) - 1)
            ≤ η_step * E_gron := mul_le_mul h1 h_sub_le h2 hη_step.le
          _ = ε_tol / 8 := by dsimp only [η_step]; exact div_mul_cancel₀ _ hE_gron.ne'
      linarith
    rw [dist_eq_norm]
    calc ‖y_fwd q.1.1 q.1.2 q.2 - y_fwd t₀ lam₀ s₀‖
        ≤ ‖Δ q.2‖ + ‖y_fwd t₀ lam₀ q.2 - y_fwd t₀ lam₀ s₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε_tol / 2 + ε_tol / 2 := add_lt_add (hgron.trans_lt h_gron_lt)
          (by simpa [dist_eq_norm] using hs_close)
      _ = ε_tol := add_halves _
  let y : ℝ → Λ → ℝ → E := fun t_shift lam s ↦
    if s ≤ p_cut then y_half t_shift lam s else y_fwd t_shift lam s
  have hy_eq_half (t_shift : ℝ) (lam : Λ) {s : ℝ} (hs_le : s ≤ p_cut) :
      y t_shift lam s = y_half t_shift lam s := by dsimp only [y]; split_ifs; rfl
  have hy_eq_fwd (t_shift : ℝ) (lam : Λ) {s : ℝ} (hs_ge : p_cut ≤ s) :
      y t_shift lam s = y_fwd t_shift lam s := by
    rcases hs_ge.eq_or_lt with rfl | hlt
    · rw [hy_eq_half t_shift lam le_rfl]
      exact (ODE.nonautFlow_init _ ⟨le_rfl, hp_cut_P⟩ _).symm
    · exact ite_eq_right_iff.2 fun h ↦ (not_le.2 hlt h).elim
  have hy_cont : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2)
      ((univ ×ˢ S) ×ˢ Iic P_end) := by
    let D : Set ((ℝ × Λ) × ℝ) := (univ ×ˢ S) ×ˢ Iic P_end
    rw [continuousOn_iff_continuous_domRestrict]
    let B₁ : Set D := {q : D | q.1.2 ≤ p_cut}
    let B₂ : Set D := {q : D | p_cut ≤ q.1.2}
    have hB₁_closed : IsClosed B₁ := isClosed_le (continuous_snd.comp continuous_subtype_val)
      continuous_const
    have hB₂_closed : IsClosed B₂ := isClosed_le continuous_const
      (continuous_snd.comp continuous_subtype_val)
    have hB_cov : B₁ ∪ B₂ = univ := eq_univ_iff_forall.2 fun q ↦ le_total q.1.2 p_cut
    have hc1 : ContinuousOn (D.domRestrict fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2) B₁ :=
      ((continuousOn_iff_continuous_domRestrict.1 hy_half_cont).continuousOn).congr fun q hq ↦
        hy_eq_half q.1.1.1 q.1.1.2 hq
    have hc2 : ContinuousOn (D.domRestrict fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2) B₂ := by
      let j : B₂ → ↑((univ ×ˢ S) ×ˢ Icc p_cut P_end) := fun q ↦
        ⟨q.1.1, ⟨q.1.2.1, ⟨q.2, q.1.2.2⟩⟩⟩
      have hj_cont : Continuous j :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      have hy_r := (continuousOn_iff_continuous_domRestrict.1 hy_fwd_cont).comp hj_cont
      rw [continuousOn_iff_continuous_domRestrict]
      exact hy_r.congr fun q ↦ (hy_eq_fwd q.1.1.1.1 q.1.1.1.2 q.2).symm
    rw [← continuousOn_univ, ← hB_cov]
    exact hc1.union_of_isClosed hc2 hB₁_closed hB₂_closed
  refine ⟨y, hy_cont, fun t_shift lam hlam ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s hs_P
    rcases lt_trichotomy s p_cut with hlt | rfl | hgt
    · have h1 : HasDerivAt (y t_shift lam)
          (f (y_half t_shift lam s) + ε • g (y_half t_shift lam s) (s + t_shift)) s := by
        refine (hy_half_at t_shift hlam s hlt).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with r hr; exact hy_eq_half t_shift lam hr.le
      rw [← hy_eq_half t_shift lam hlt.le] at h1; exact h1.hasDerivWithinAt
    · have hleft : HasDerivWithinAt (y t_shift lam)
          (f (y t_shift lam p_cut) + ε • g (y t_shift lam p_cut) (p_cut + t_shift))
          (Iic p_cut) p_cut := by
        have h0 := (hy_half_within t_shift hlam p_cut le_rfl).congr
          (fun r hr ↦ hy_eq_half t_shift lam hr) (hy_eq_half t_shift lam le_rfl)
        rwa [← hy_eq_half t_shift lam le_rfl] at h0
      have hright : HasDerivWithinAt (y t_shift lam)
          (f (y t_shift lam p_cut) + ε • g (y t_shift lam p_cut) (p_cut + t_shift))
          (Icc p_cut P_end) p_cut := by
        have hd := hy_fwd_deriv t_shift hlam ⟨le_rfl, hp_cut_P⟩
        rw [← hy_eq_fwd t_shift lam le_rfl] at hd
        exact hd.congr (fun r hr ↦ hy_eq_fwd t_shift lam hr.1) (hy_eq_fwd t_shift lam le_rfl)
      have hunion := hleft.union hright
      rwa [Iic_union_Icc_eq_Iic hp_cut_P] at hunion
    · have hs_Icc : s ∈ Icc p_cut P_end := ⟨hgt.le, hs_P⟩
      have hd := hy_fwd_deriv t_shift hlam hs_Icc
      rw [← hy_eq_fwd t_shift lam hgt.le] at hd
      have hd_sub : HasDerivWithinAt (y_fwd t_shift lam)
          (f (y t_shift lam s) + ε • g (y t_shift lam s) (s + t_shift))
          (Ioi p_cut ∩ Iic P_end) s := hd.mono fun r hr ↦ ⟨hr.1.le, hr.2⟩
      have hmem : Ioi p_cut ∩ Iic P_end ∈ 𝓝[Iic P_end] s := by
        rw [inter_comm]; exact inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt)
      exact (hd_sub.congr (fun r hr ↦ hy_eq_fwd t_shift lam hr.1.le)
        (hy_eq_fwd t_shift lam hgt.le)).mono_of_mem_nhdsWithin hmem
  · intro s hs_P
    rcases le_total s p_cut with hs_le | hs_ge
    · rw [hy_eq_half t_shift lam hs_le]
      exact (hy_half_bd t_shift hlam s).trans (mul_le_mul_of_nonneg_right hC_ge_half (abs_nonneg ε))
    · rw [hy_eq_fwd t_shift lam hs_ge]; exact hy_fwd_bound t_shift hlam ⟨hs_ge, hs_P⟩
  · intro s hs_P
    rcases le_total s p_cut with hs_le | hs_ge
    · rw [hy_eq_half t_shift lam hs_le]
      exact hw_tube lam hlam s hs_P (hy_half_tube t_shift hlam s)
    · rw [hy_eq_fwd t_shift lam hs_ge]
      exact hw_tube lam hlam s hs_P (hy_fwd_tube t_shift hlam ⟨hs_ge, hs_P⟩)
  · refine (hy_half_tendsto t_shift hlam).congr' ?_
    filter_upwards [eventually_le_atBot p_cut] with s hs_le
    rw [hy_eq_half t_shift lam hs_le]

/-- **Family-parameterized uniform `O(|ε|)` forward shadowing (exponential-dichotomy form).**
Time-reversal dual of `ODE.exists_familyBackwardShadowing_of_dichotomy` on `[P_start, ∞)`. -/
theorem exists_familyForwardShadowing_of_dichotomy [CompleteSpace E]
    {Λ : Type*} [TopologicalSpace Λ] {S : Set Λ}
    {a : E} {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : Λ → ℝ → E} {P_start : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_cont : ContinuousOn (fun q : Λ × ℝ ↦ w q.1 q.2) (S ×ˢ Ici P_start))
    (hw_deriv : ∀ lam ∈ S, ∀ s ≥ P_start, HasDerivWithinAt (w lam) (f (w lam s)) (Ici P_start) s)
    (hw_lim : TendstoUniformlyOn (fun s lam ↦ w lam s) (fun _ ↦ a) atTop S)
    (hw_tube : ∀ lam ∈ S, ∀ s ≥ P_start, closedBall (w lam s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ lam ∈ S, ∀ s ≥ P_start,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ lam ∈ S, ∀ s ≥ P_start, ∀ t : ℝ,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∃ y : ℝ → Λ → ℝ → E,
            ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2)
              ((univ ×ˢ S) ×ˢ Ici P_start) ∧
            ∀ t_shift : ℝ, ∀ lam ∈ S,
              (∀ s ≥ P_start,
                HasDerivWithinAt (y t_shift lam)
                  (f (y t_shift lam s) + ε • g (y t_shift lam s) (s + t_shift))
                  (Ici P_start) s) ∧
              (∀ s ≥ P_start, ‖y t_shift lam s - w lam s‖ ≤ C * |ε|) ∧
              (∀ s ≥ P_start, y t_shift lam s ∈ U) ∧
              Tendsto (fun s ↦ y t_shift lam s - a_ε (s + t_shift)) atTop (𝓝 0) := by
  let P_rev : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P
  have hAP_rev : Commute (-A) P_rev := by
    have hcomm : Commute A (ContinuousLinearMap.id ℝ E - P) :=
      (Commute.one_right A).sub_right hAP
    simpa only [P_rev] using hcomm.neg_left
  have hs_rev : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖exp (t • (-A)) (P_rev v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ := fun t ht v ↦ by
    simpa only [P_rev, sub_apply, ContinuousLinearMap.id_apply,
      smul_neg, neg_smul, mul_neg, neg_mul] using hu (-t) (neg_nonpos.2 ht) v
  have hu_rev : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖exp (t • (-A)) (v - P_rev v)‖ ≤ K * Real.exp (α * t) * ‖v‖ := fun t ht v ↦ by
    simpa only [P_rev, sub_apply, ContinuousLinearMap.id_apply,
      sub_sub_cancel, smul_neg, neg_smul, mul_neg, neg_neg, neg_mul] using
      hs (-t) (neg_nonneg.2 ht) v
  let f_rev : E → E := -f
  let g_rev : E → ℝ → E := fun x s ↦ -g x (-s)
  let w_rev : Λ → ℝ → E := fun lam s ↦ w lam (-s)
  have hf_rev_diff : HasFDerivAt f_rev (-A) a := hf_diff.neg
  have hf_rev_c1 : ContDiffAt ℝ 1 f_rev a := hf_c1.neg
  have hw_rev_cont : ContinuousOn (fun q : Λ × ℝ ↦ w_rev q.1 q.2) (S ×ˢ Iic (-P_start)) :=
    hw_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
      fun ⟨_, s⟩ ⟨hlam, hs⟩ ↦ ⟨hlam, le_neg.1 hs⟩
  have hw_rev_deriv : ∀ lam ∈ S, ∀ s ≤ -P_start,
      HasDerivWithinAt (w_rev lam) (f_rev (w_rev lam s)) (Iic (-P_start)) s := by
    intro lam hlam s hs_le
    have hmap : MapsTo (fun r : ℝ ↦ -r) (Iic (-P_start)) (Ici P_start) := fun r hr ↦ by
      simp only [mem_Iic] at hr; simp only [mem_Ici]; linarith
    refine ((hw_deriv lam hlam (-s) (le_neg.1 hs_le)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt hmap).congr_deriv ?_
    simp [f_rev, w_rev]
  have hw_rev_lim : TendstoUniformlyOn (fun s lam ↦ w_rev lam s) (fun _ ↦ a) atBot S :=
    fun U_n hU ↦ tendsto_neg_atBot_atTop.eventually (hw_lim U_n hU)
  have hf_rev_cont : ContinuousOn f_rev U := hf_cont.neg
  have hg_rev_cont : ContinuousOn (Function.uncurry g_rev) (U ×ˢ univ) := by
    have hsub : ContinuousOn (fun q : E × ℝ ↦ (q.1, -q.2)) (U ×ˢ univ) :=
      (continuous_fst.prodMk continuous_snd.neg).continuousOn
    exact (hg_cont.comp hsub fun q hq ↦ ⟨hq.1, mem_univ _⟩).neg
  obtain ⟨ε₀, hε₀, r_a, hr_a, C, hC, hr_a_le, hback⟩ :=
    exists_familyBackwardShadowing_of_dichotomy hs_rev hu_rev hα hAP_rev hf_rev_diff hf_rev_c1
      hδ₀ hw_rev_cont hw_rev_deriv hw_rev_lim
      (fun lam hlam s hs_le ↦ hw_tube lam hlam (-s) (le_neg.1 hs_le))
      hf_rev_cont
      (fun lam hlam s hs_le x hx y hy ↦ by
        rw [show f_rev x - f_rev y = -(f x - f y) by simp only [f_rev, Pi.neg_apply]; abel,
          norm_neg]
        exact hf_lip lam hlam (-s) (le_neg.1 hs_le) x hx y hy)
      hg_rev_cont
      (fun x hx t ↦ by simpa only [g_rev, norm_neg] using hg_bdd x hx (-t))
      (fun lam hlam s hs_le t x hx y hy ↦ by
        rw [show g_rev x t - g_rev y t = -(g x (-t) - g y (-t)) by dsimp only [g_rev]; abel,
          norm_neg]
        exact hg_lip lam hlam (-s) (le_neg.1 hs_le) (-t) x hx y hy)
  refine ⟨ε₀, hε₀, r_a, hr_a, C, hC, hr_a_le, fun ε hε a_ε ha_bd ha_deriv ↦ ?_⟩
  let a_rev : ℝ → E := fun t ↦ a_ε (-t)
  have ha_rev_deriv (t : ℝ) : HasDerivAt a_rev (f_rev (a_rev t) + ε • g_rev (a_rev t) t) t := by
    refine ((ha_deriv (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    dsimp only [a_rev, f_rev, g_rev]
    simp only [Pi.neg_apply, neg_smul, one_smul, smul_neg, neg_add_rev]; abel
  obtain ⟨y_rev, hy_rev_cont, hy_rev⟩ :=
    hback ε hε a_rev (fun t ↦ ha_bd (-t)) ha_rev_deriv
  let y : ℝ → Λ → ℝ → E := fun t_shift lam s ↦ y_rev (-t_shift) lam (-s)
  have hy_cont : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2)
      ((univ ×ˢ S) ×ˢ Ici P_start) := by
    have hmap : ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ ((-q.1.1, q.1.2), -q.2))
        ((univ ×ˢ S) ×ˢ Ici P_start) :=
      ((continuous_fst.fst.neg.prodMk continuous_fst.snd).prodMk
        continuous_snd.neg).continuousOn
    exact hy_rev_cont.comp hmap fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, hlam⟩, hs_ge⟩ ↦
      ⟨⟨mem_univ _, hlam⟩, neg_le_neg hs_ge⟩
  refine ⟨y, hy_cont, fun t_shift lam hlam ↦ ?_⟩
  obtain ⟨hy_w, hy_b, hy_U, hy_l⟩ := hy_rev (-t_shift) lam hlam
  refine ⟨fun s hs_ge ↦ ?_, fun s hs_ge ↦ ?_, fun s hs_ge ↦ hy_U (-s) (neg_le_neg hs_ge), ?_⟩
  · have hmap : MapsTo (fun r : ℝ ↦ -r) (Ici P_start) (Iic (-P_start)) := fun r hr ↦ by
      simp only [mem_Ici] at hr; simp only [mem_Iic]; linarith
    refine ((hy_w (-s) (neg_le_neg hs_ge)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt hmap).congr_deriv ?_
    simp only [y, f_rev, g_rev, Pi.neg_apply, smul_neg, neg_smul, one_smul, neg_add_rev, neg_neg,
      show -(-s + -t_shift) = s + t_shift by ring]
    abel
  · simpa only [y, w_rev, neg_neg] using hy_b (-s) (neg_le_neg hs_ge)
  · have heq' : (fun s ↦ y t_shift lam s - a_ε (s + t_shift)) =
        (fun r ↦ y_rev (-t_shift) lam r - a_rev (r + -t_shift)) ∘ fun s ↦ -s := by
      funext s
      simp only [Function.comp_apply, y, a_rev, show -(-s + -t_shift) = s + t_shift by ring]
    rw [heq']
    exact hy_l.comp tendsto_neg_atTop_atBot

end FamilyShadowing

/-! ### 2. Finite-Dimensional Spectrally Hyperbolic Specializations and Single-Orbit Corollaries -/

section FiniteDimensionalAndSingleOrbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Family-parameterized uniform `O(|ε|)` backward shadowing (spectrally hyperbolic form).**
Finite-dimensional specialization of `ODE.exists_familyBackwardShadowing_of_dichotomy` assuming
`A.IsSpectrallyHyperbolic`. -/
theorem exists_familyBackwardShadowing [FiniteDimensional ℝ E]
    {Λ : Type*} [TopologicalSpace Λ] {S : Set Λ}
    {a : E} {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : Λ → ℝ → E} {P_end : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_cont : ContinuousOn (fun q : Λ × ℝ ↦ w q.1 q.2) (S ×ˢ Iic P_end))
    (hw_deriv : ∀ lam ∈ S, ∀ s ≤ P_end, HasDerivWithinAt (w lam) (f (w lam s)) (Iic P_end) s)
    (hw_lim : TendstoUniformlyOn (fun s lam ↦ w lam s) (fun _ ↦ a) atBot S)
    (hw_tube : ∀ lam ∈ S, ∀ s ≤ P_end, closedBall (w lam s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ lam ∈ S, ∀ s ≤ P_end,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ lam ∈ S, ∀ s ≤ P_end, ∀ t : ℝ,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∃ y : ℝ → Λ → ℝ → E,
            ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2) ((univ ×ˢ S) ×ˢ Iic P_end) ∧
            ∀ t_shift : ℝ, ∀ lam ∈ S,
              (∀ s ≤ P_end,
                HasDerivWithinAt (y t_shift lam)
                  (f (y t_shift lam s) + ε • g (y t_shift lam s) (s + t_shift)) (Iic P_end) s) ∧
              (∀ s ≤ P_end, ‖y t_shift lam s - w lam s‖ ≤ C * |ε|) ∧
              (∀ s ≤ P_end, y t_shift lam s ∈ U) ∧
              Tendsto (fun s ↦ y t_shift lam s - a_ε (s + t_shift)) atBot (𝓝 0) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, K, α, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact exists_familyBackwardShadowing_of_dichotomy hs hu hα hAP hf_diff hf_c1 hδ₀
    hw_cont hw_deriv hw_lim hw_tube hf_cont hf_lip hg_cont hg_bdd hg_lip

/-- **Family-parameterized uniform `O(|ε|)` forward shadowing (spectrally hyperbolic form).**
Finite-dimensional specialization of `ODE.exists_familyForwardShadowing_of_dichotomy` assuming
`A.IsSpectrallyHyperbolic`. -/
theorem exists_familyForwardShadowing [FiniteDimensional ℝ E]
    {Λ : Type*} [TopologicalSpace Λ] {S : Set Λ}
    {a : E} {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : Λ → ℝ → E} {P_start : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_cont : ContinuousOn (fun q : Λ × ℝ ↦ w q.1 q.2) (S ×ˢ Ici P_start))
    (hw_deriv : ∀ lam ∈ S, ∀ s ≥ P_start, HasDerivWithinAt (w lam) (f (w lam s)) (Ici P_start) s)
    (hw_lim : TendstoUniformlyOn (fun s lam ↦ w lam s) (fun _ ↦ a) atTop S)
    (hw_tube : ∀ lam ∈ S, ∀ s ≥ P_start, closedBall (w lam s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ lam ∈ S, ∀ s ≥ P_start,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ lam ∈ S, ∀ s ≥ P_start, ∀ t : ℝ,
      ∀ x ∈ closedBall (w lam s) δ₀, ∀ y ∈ closedBall (w lam s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∃ y : ℝ → Λ → ℝ → E,
            ContinuousOn (fun q : (ℝ × Λ) × ℝ ↦ y q.1.1 q.1.2 q.2)
              ((univ ×ˢ S) ×ˢ Ici P_start) ∧
            ∀ t_shift : ℝ, ∀ lam ∈ S,
              (∀ s ≥ P_start,
                HasDerivWithinAt (y t_shift lam)
                  (f (y t_shift lam s) + ε • g (y t_shift lam s) (s + t_shift))
                  (Ici P_start) s) ∧
              (∀ s ≥ P_start, ‖y t_shift lam s - w lam s‖ ≤ C * |ε|) ∧
              (∀ s ≥ P_start, y t_shift lam s ∈ U) ∧
              Tendsto (fun s ↦ y t_shift lam s - a_ε (s + t_shift)) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, K, α, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact exists_familyForwardShadowing_of_dichotomy hs hu hα hAP hf_diff hf_c1 hδ₀
    hw_cont hw_deriv hw_lim hw_tube hf_cont hf_lip hg_cont hg_bdd hg_lip

/-- **Uniform `O(|ε|)`-shadowing of a single backward trajectory (dichotomy form).**
Single-orbit specialization (`Λ = PUnit`) of `ODE.exists_familyBackwardShadowing_of_dichotomy`. -/
theorem exists_backwardShadowing_of_dichotomy [CompleteSpace E]
    {a : E} {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : ℝ → E} {P_end : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_deriv : ∀ s ≤ P_end, HasDerivWithinAt w (f (w s)) (Iic P_end) s)
    (hw_lim : Tendsto w atBot (𝓝 a))
    (hw_tube : ∀ s ≤ P_end, closedBall (w s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ s ≤ P_end, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ s ≤ P_end, ∀ t : ℝ, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∀ t_shift p : ℝ, p ≤ P_end →
            ∃ y : ℝ → E,
              (∀ s ≤ p,
                HasDerivWithinAt y (f (y s) + ε • g (y s) (s + t_shift)) (Iic p) s) ∧
              (∀ s < p, HasDerivAt y (f (y s) + ε • g (y s) (s + t_shift)) s) ∧
              (∀ s ≤ p, ‖y s - w s‖ ≤ C * |ε|) ∧
              (∀ s ≤ p, y s ∈ U) ∧
              Tendsto (fun s ↦ y s - a_ε (s + t_shift)) atBot (𝓝 0) := by
  have hw_cont_w : ContinuousOn w (Iic P_end) := fun s hs_le ↦
    (hw_deriv s hs_le).continuousWithinAt
  have hw_cont : ContinuousOn (fun q : PUnit.{1} × ℝ ↦ w q.2) (univ ×ˢ Iic P_end) :=
    hw_cont_w.comp continuousOn_snd fun _ hq ↦ hq.2
  have hw_lim' : TendstoUniformlyOn (fun s (_ : PUnit.{1}) ↦ w s) (fun _ ↦ a) atBot univ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hw_lim) ε hε] with s hs_lt _ _
    rwa [dist_comm]
  obtain ⟨ε₀, hε₀, r_a, hr_a, C, hC, hr_a_le, hfam⟩ :=
    exists_familyBackwardShadowing_of_dichotomy hs hu hα hAP hf_diff hf_c1 hδ₀ hw_cont
      (fun _ _ s hs_le ↦ hw_deriv s hs_le) hw_lim' (fun _ _ ↦ hw_tube) hf_cont
      (fun _ _ ↦ hf_lip) hg_cont hg_bdd (fun _ _ ↦ hg_lip)
  refine ⟨ε₀, hε₀, r_a, hr_a, C, hC, hr_a_le, fun ε hε a_ε ha_bd ha_deriv t_shift p hp ↦ ?_⟩
  obtain ⟨y, _, hy⟩ := hfam ε hε a_ε ha_bd ha_deriv
  obtain ⟨hy_d, hy_b, hy_U, hy_l⟩ := hy t_shift PUnit.unit (mem_univ _)
  exact ⟨y t_shift PUnit.unit, fun s hs_le ↦ (hy_d s (hs_le.trans hp)).mono (Iic_subset_Iic.2 hp),
    fun s hs_lt ↦ (hy_d s (hs_lt.le.trans hp)).hasDerivAt
      (Iic_mem_nhds (hs_lt.trans_le hp)),
    fun s hs_le ↦ hy_b s (hs_le.trans hp), fun s hs_le ↦ hy_U s (hs_le.trans hp), hy_l⟩

/-- **Uniform `O(|ε|)`-shadowing of a single backward trajectory (spectrally hyperbolic form).**
Single-orbit specialization of `ODE.exists_familyBackwardShadowing`. -/
theorem exists_backwardShadowing [FiniteDimensional ℝ E]
    {a : E} {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : ℝ → E} {P_end : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_deriv : ∀ s ≤ P_end, HasDerivWithinAt w (f (w s)) (Iic P_end) s)
    (hw_lim : Tendsto w atBot (𝓝 a))
    (hw_tube : ∀ s ≤ P_end, closedBall (w s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ s ≤ P_end, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ s ≤ P_end, ∀ t : ℝ, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∀ t_shift p : ℝ, p ≤ P_end →
            ∃ y : ℝ → E,
              (∀ s ≤ p,
                HasDerivWithinAt y (f (y s) + ε • g (y s) (s + t_shift)) (Iic p) s) ∧
              (∀ s < p, HasDerivAt y (f (y s) + ε • g (y s) (s + t_shift)) s) ∧
              (∀ s ≤ p, ‖y s - w s‖ ≤ C * |ε|) ∧
              (∀ s ≤ p, y s ∈ U) ∧
              Tendsto (fun s ↦ y s - a_ε (s + t_shift)) atBot (𝓝 0) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, K, α, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact exists_backwardShadowing_of_dichotomy hs hu hα hAP hf_diff hf_c1 hδ₀ hw_deriv
    hw_lim hw_tube hf_cont hf_lip hg_cont hg_bdd hg_lip

/-- **Uniform `O(|ε|)`-shadowing of a single forward trajectory (dichotomy form).**
Single-orbit specialization (`Λ = PUnit`) of `ODE.exists_familyForwardShadowing_of_dichotomy`. -/
theorem exists_forwardShadowing_of_dichotomy [CompleteSpace E]
    {a : E} {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : ℝ → E} {P_start : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_deriv : ∀ s ≥ P_start, HasDerivWithinAt w (f (w s)) (Ici P_start) s)
    (hw_lim : Tendsto w atTop (𝓝 a))
    (hw_tube : ∀ s ≥ P_start, closedBall (w s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ s ≥ P_start, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ s ≥ P_start, ∀ t : ℝ, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∀ t_shift p : ℝ, P_start ≤ p →
            ∃ y : ℝ → E,
              (∀ s ≥ p,
                HasDerivWithinAt y (f (y s) + ε • g (y s) (s + t_shift)) (Ici p) s) ∧
              (∀ s > p, HasDerivAt y (f (y s) + ε • g (y s) (s + t_shift)) s) ∧
              (∀ s ≥ p, ‖y s - w s‖ ≤ C * |ε|) ∧
              (∀ s ≥ p, y s ∈ U) ∧
              Tendsto (fun s ↦ y s - a_ε (s + t_shift)) atTop (𝓝 0) := by
  have hw_cont_w : ContinuousOn w (Ici P_start) := fun s hs_ge ↦
    (hw_deriv s hs_ge).continuousWithinAt
  have hw_cont : ContinuousOn (fun q : PUnit.{1} × ℝ ↦ w q.2) (univ ×ˢ Ici P_start) :=
    hw_cont_w.comp continuousOn_snd fun _ hq ↦ hq.2
  have hw_lim' : TendstoUniformlyOn (fun s (_ : PUnit.{1}) ↦ w s) (fun _ ↦ a) atTop univ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hw_lim) ε hε] with s hs_lt _ _
    rwa [dist_comm]
  obtain ⟨ε₀, hε₀, r_a, hr_a, C, hC, hr_a_le, hfam⟩ :=
    exists_familyForwardShadowing_of_dichotomy hs hu hα hAP hf_diff hf_c1 hδ₀ hw_cont
      (fun _ _ s hs_ge ↦ hw_deriv s hs_ge) hw_lim' (fun _ _ ↦ hw_tube) hf_cont
      (fun _ _ ↦ hf_lip) hg_cont hg_bdd (fun _ _ ↦ hg_lip)
  refine ⟨ε₀, hε₀, r_a, hr_a, C, hC, hr_a_le, fun ε hε a_ε ha_bd ha_deriv t_shift p hp ↦ ?_⟩
  obtain ⟨y, _, hy⟩ := hfam ε hε a_ε ha_bd ha_deriv
  obtain ⟨hy_d, hy_b, hy_U, hy_l⟩ := hy t_shift PUnit.unit (mem_univ _)
  exact ⟨y t_shift PUnit.unit, fun s hs_ge ↦ (hy_d s (hp.trans hs_ge)).mono (Ici_subset_Ici.2 hp),
    fun s hs_gt ↦ (hy_d s (hp.trans hs_gt.le)).hasDerivAt
      (Ici_mem_nhds (hp.trans_lt hs_gt)),
    fun s hs_ge ↦ hy_b s (hp.trans hs_ge), fun s hs_ge ↦ hy_U s (hp.trans hs_ge), hy_l⟩

/-- **Uniform `O(|ε|)`-shadowing of a single forward trajectory (spectrally hyperbolic form).**
Single-orbit specialization of `ODE.exists_familyForwardShadowing`. -/
theorem exists_forwardShadowing [FiniteDimensional ℝ E]
    {a : E} {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic)
    {f : E → E} (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {w : ℝ → E} {P_start : ℝ} {U : Set E} {δ₀ L_f M_g L_g : ℝ}
    (hδ₀ : 0 < δ₀)
    (hw_deriv : ∀ s ≥ P_start, HasDerivWithinAt w (f (w s)) (Ici P_start) s)
    (hw_lim : Tendsto w atTop (𝓝 a))
    (hw_tube : ∀ s ≥ P_start, closedBall (w s) δ₀ ⊆ U)
    (hf_cont : ContinuousOn f U)
    (hf_lip : ∀ s ≥ P_start, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    (hg_cont : ContinuousOn (Function.uncurry g) (U ×ˢ univ))
    (hg_bdd : ∀ x ∈ U, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ s ≥ P_start, ∀ t : ℝ, ∀ x ∈ closedBall (w s) δ₀, ∀ y ∈ closedBall (w s) δ₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r_a > 0, ∃ C > 0, r_a ≤ δ₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r_a) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          ∀ t_shift p : ℝ, P_start ≤ p →
            ∃ y : ℝ → E,
              (∀ s ≥ p,
                HasDerivWithinAt y (f (y s) + ε • g (y s) (s + t_shift)) (Ici p) s) ∧
              (∀ s > p, HasDerivAt y (f (y s) + ε • g (y s) (s + t_shift)) s) ∧
              (∀ s ≥ p, ‖y s - w s‖ ≤ C * |ε|) ∧
              (∀ s ≥ p, y s ∈ U) ∧
              Tendsto (fun s ↦ y s - a_ε (s + t_shift)) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, K, α, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact exists_forwardShadowing_of_dichotomy hs hu hα hAP hf_diff hf_c1 hδ₀ hw_deriv
    hw_lim hw_tube hf_cont hf_lip hg_cont hg_bdd hg_lip

end FiniteDimensionalAndSingleOrbit

/-! ### 3. Concrete Two-Dimensional Saddle Family Shadowing Witness -/

section Witness

private lemma hasFDerivAt_saddleQuad_sh
    (A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (e₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x ↦ A₂ x + (inner ℝ x e₀ ^ 2) • e₀) A₂ 0 := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x e₀) (innerSL ℝ e₀) 0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x e₀) = innerSL ℝ e₀ :=
      funext fun x ↦ (real_inner_comm x e₀).symm
    rw [heq]; exact (innerSL ℝ e₀).hasFDerivAt
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x e₀ ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [inner_zero_left] using hlin.pow 2
  have h := A₂.hasFDerivAt.add (hsq.smul_const e₀)
  simp only [ContinuousLinearMap.zero_smulRight, add_zero] at h
  exact h

private lemma contDiff_saddleQuad_sh
    (A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (e₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 1 (fun x ↦ A₂ x + (inner ℝ x e₀ ^ 2) • e₀) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ A₂ x + (inner ℝ x e₀ ^ 2) • e₀) =
      fun x ↦ A₂ x + (((innerSL ℝ e₀) x ^ 2) • e₀) :=
    funext fun x ↦ by simp only [innerSL_apply_apply, real_inner_comm]
  rw [heq]
  fun_prop

/-- **2D hyperbolic saddle family backward-shadowing witness.**
On `EuclideanSpace ℝ (Fin 2)` with `A₂ = toEuclideanCLM (diag(-1, 1))`,
`f x = A₂ x + ⟪x, e₀⟫² e₀`, `g x t = cos t • e₀`, and unstable orbit family
`w lam s = (lam * exp s) • e₁` parameterized by `lam ∈ [-1, 1]`, small `ε` yields both the
persisted `2π`-periodic hyperbolic trajectory `a_ε` and a jointly continuous family `y` shadowing
`w lam` uniformly in `O(|ε|)` on `(-∞, 0]` and approaching `a_ε(· + t_shift)` as `s → -∞`. -/
theorem exists_saddleShadowing_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 1])
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ A₂ x + (inner ℝ x e₀ ^ 2) • e₀
    let g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ t ↦ Real.cos t • e₀
    let w : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun lam s ↦ (lam * Real.exp s) • e₁
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∃ a_ε : ℝ → EuclideanSpace ℝ (Fin 2),
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) ∧
          ∃ y : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
            ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ y q.1.1 q.1.2 q.2)
              ((univ ×ˢ Icc (-1 : ℝ) 1) ×ˢ Iic (0 : ℝ)) ∧
            ∀ t_shift : ℝ, ∀ lam ∈ Icc (-1 : ℝ) 1,
              (∀ s ≤ (0 : ℝ),
                HasDerivWithinAt (y t_shift lam)
                  (f (y t_shift lam s) + ε • g (y t_shift lam s) (s + t_shift)) (Iic 0) s) ∧
              (∀ s ≤ (0 : ℝ), ‖y t_shift lam s - w lam s‖ ≤ C * |ε|) ∧
              Tendsto (fun s ↦ y t_shift lam s - a_ε (s + t_shift)) atBot (𝓝 0) := by
  intro e₀ e₁ A₂ f g w
  have hA₂ : A₂.IsSpectrallyHyperbolic := saddleMatrix_isSpectrallyHyperbolic.2
  have he₀_norm : ‖e₀‖ = 1 := by simp only [e₀, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by simp only [e₁, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have he₁_orth : inner ℝ e₁ e₀ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have hA₂_e₁ : A₂ e₁ = e₁ := by
    ext i; fin_cases i
    · simp [A₂, e₁, Matrix.toEuclideanCLM_apply, Matrix.mulVec_diagonal]
    · simp [A₂, e₁, Matrix.toEuclideanCLM_apply, Matrix.mulVec_diagonal]
  have hf_w (lam s : ℝ) : f (w lam s) = w lam s := by
    dsimp only [f, w]
    rw [map_smul, hA₂_e₁, inner_smul_left, he₁_orth, mul_zero, sq, mul_zero, zero_smul, add_zero]
  have hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ Iic 0) :=
    ((continuous_fst.mul (Real.continuous_exp.comp continuous_snd)).smul
      continuous_const).continuousOn
  have hw_deriv : ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ s ≤ (0 : ℝ),
      HasDerivWithinAt (w lam) (f (w lam s)) (Iic 0) s := fun lam _ s _ ↦ by
    rw [hf_w]
    have hd : HasDerivAt (fun r : ℝ ↦ (lam * Real.exp r) • e₁) ((lam * Real.exp s) • e₁) s := by
      simpa only [mul_one] using
        ((Real.hasDerivAt_exp s).const_mul lam).smul_const e₁
    exact hd.hasDerivWithinAt
  have hw_lim : TendstoUniformlyOn (fun s lam ↦ w lam s) (fun _ ↦ 0) atBot (Icc (-1 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Real.tendsto_exp_atBot (Iio_mem_nhds hδ))] with s hs lam hlam
    rw [dist_zero_left, show ‖w lam s‖ = |lam| * Real.exp s by
      simp [w, norm_smul, he₁_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
    have hlam_abs : |lam| ≤ 1 := abs_le.2 hlam
    nlinarith [mem_Iio.1 hs, Real.exp_pos s]
  have hw_tube : ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ s ≤ (0 : ℝ),
      closedBall (w lam s) 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    intro lam hlam s hs x hx
    rw [mem_ball_zero_iff]
    have hx_dist : ‖x - w lam s‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hw_norm : ‖w lam s‖ ≤ 1 := by
      rw [show ‖w lam s‖ = |lam| * Real.exp s by
        simp [w, norm_smul, he₁_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
      have hexp1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.2 hs
      nlinarith [abs_le.2 hlam, Real.exp_pos s]
    have htri : ‖x‖ ≤ ‖x - w lam s‖ + ‖w lam s‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub x (w lam s) 0
    linarith
  have hf_c1 : ContDiff ℝ 1 f := contDiff_saddleQuad_sh A₂ e₀
  obtain ⟨M_Df, hM_Df⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ (hf_c1.continuous_fderiv one_ne_zero).norm.continuousOn
  let L_f : ℝ := max ‖fderiv ℝ f M_Df‖ 0
  have hf_lip : ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ s ≤ (0 : ℝ),
      ∀ x ∈ closedBall (w lam s) 1, ∀ y ∈ closedBall (w lam s) 1,
      ‖f x - f y‖ ≤ L_f * ‖x - y‖ := fun lam hlam s hs x hx y hy ↦ by
    refine (convex_closedBall (w lam s) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf_c1.differentiable one_ne_zero z) (fun z hz ↦ ?_) hy hx
    have hz3 : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 :=
      ball_subset_closedBall (hw_tube lam hlam s hs hz)
    exact (hM_Df.2 hz3).trans (le_max_left _ _)
  have hg_cont : ContinuousOn (Function.uncurry g)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 3 ×ˢ univ) :=
    ((Real.continuous_cos.comp continuous_snd).smul continuous_const).continuousOn
  have hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 3, ∀ t : ℝ, ‖g x t‖ ≤ 1 := fun _ _ t ↦ by
    simp only [g, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]; exact Real.abs_cos_le_one t
  obtain ⟨ε₂, hε₂, r_a, hr_a, C, hC, _, hfam⟩ :=
    exists_familyBackwardShadowing hA₂ (hasFDerivAt_saddleQuad_sh A₂ e₀) hf_c1.contDiffAt
      (δ₀ := 1) (U := ball (0 : EuclideanSpace ℝ (Fin 2)) 3) (P_end := 0) (L_f := L_f) (M_g := 1)
      (L_g := 0) one_pos hw_cont hw_deriv hw_lim hw_tube hf_c1.continuous.continuousOn hf_lip
      hg_cont hg_bdd (fun _ _ _ _ _ _ _ _ _ ↦ by simp [g])
  obtain ⟨ε₃, hε₃, r_p, hr_p, _, _, hr_p_le, ha_pers'⟩ :=
    existsUnique_perturbedHyperbolicTrajectory hA₂
      (by simp only [map_zero, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_smul, add_zero])
      (hasFDerivAt_saddleQuad_sh A₂ e₀) hf_c1.contDiffAt (r₀ := min r_a 1) (M_g := 1) (L_g := 0)
      (lt_min hr_a one_pos) (hg_cont.mono (prod_mono_left fun x hx ↦ by
        rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.1 hx, min_le_right r_a 1]))
      (fun x hx t ↦ hg_bdd x (by
        rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.1 hx, min_le_right r_a 1]) t)
      (fun _ _ _ _ _ ↦ by simp [g])
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨⟨a_ε, ⟨ha_r, ha_deriv⟩, _⟩, _⟩ := ha_pers' ε (hε.trans (min_le_right _ _))
  have ha_ra : ∀ t : ℝ, ‖a_ε t - 0‖ ≤ r_a := fun t ↦ by
    simpa only [sub_zero] using (ha_r t).trans (hr_p_le.trans (min_le_left r_a 1))
  obtain ⟨y, hy_cont, hy_prop⟩ :=
    hfam ε (hε.trans (min_le_left _ _)) a_ε ha_ra ha_deriv
  exact ⟨a_ε, ha_deriv, y, hy_cont, fun t_shift lam hlam ↦
    ⟨(hy_prop t_shift lam hlam).1, (hy_prop t_shift lam hlam).2.1,
      (hy_prop t_shift lam hlam).2.2.2⟩⟩

end Witness

end ODE
