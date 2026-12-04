module

public import PaperLib.Analysis.PDE.StefanProblem.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Moving-Boundary Parabolic Minimum Principle and Stefan Barrier Bounds

Moving-boundary mixed Neumann-Dirichlet parabolic minimum principles, super-melting preservation,
interface monotonicity, explicit temperature barriers, and Neumann-sign sharpness counterexample
for the one-dimensional classical one-phase and two-phase Stefan free-boundary problems:
1. Left-Neumann / right-Dirichlet (`StefanProblem.moving_neumann_dirichlet_min_principle`),
   reflected left-Dirichlet / right-Neumann
   (`StefanProblem.moving_dirichlet_neumann_min_principle`), and piecewise jump-propagated
   (`StefanProblem.moving_neumann_dirichlet_min_principle_piecewise`,
   `StefanProblem.moving_dirichlet_neumann_min_principle_piecewise`) moving-boundary parabolic
   minimum principles via the strict super-solution perturbation
   `ε * exp (2 * α * (t - t₁)) + ε * exp (-x)`.
2. Nonpositivity of the interface spatial derivative, nonnegativity of the interface velocity,
   global monotonicity of `s` on `[0, ∞)`, and super-melting preservation for one-phase classical
   Stefan solutions (`StefanProblem.onePhase_superMelting_and_interface_monotone`).
3. Moving linear upper temperature barrier `K * (s t - x) + T_m` for the one-phase Stefan problem
   (`StefanProblem.onePhase_linear_upper_barrier`) and monotonicity-free stationary harmonic box
   barriers for the two-phase Stefan problem (`StefanProblem.twoPhase_box_barriers`).
4. Explicit smooth heat-polynomial counterexample (`StefanProblem.neumannSignCounterexample`,
   `StefanProblem.neumann_sign_sharpness_counterexample`) demonstrating sharpness of the left
   Neumann sign condition `u_x(0, t) ≤ 0`.

## Main declarations

`StefanProblem.moving_neumann_dirichlet_min_principle`,
`StefanProblem.moving_dirichlet_neumann_min_principle`,
`StefanProblem.moving_neumann_dirichlet_min_principle_piecewise`,
`StefanProblem.moving_dirichlet_neumann_min_principle_piecewise`,
`StefanProblem.IsOnePhaseClassicalSol.derivWithin_interface_nonpos_of_ge_meltingTemp`,
`StefanProblem.IsOnePhaseClassicalSol.monotoneOn_interface_of_ge_meltingTemp`,
`StefanProblem.onePhase_superMelting_and_interface_monotone`,
`StefanProblem.onePhase_linear_upper_barrier`,
`StefanProblem.twoPhase_box_barriers`,
`StefanProblem.neumannSignCounterexample`,
`StefanProblem.neumannSignCounterexample_def`,
`StefanProblem.neumannSignCounterexample_apply`,
`StefanProblem.neumann_sign_sharpness_counterexample`.
-/

@[expose] public section

open Set Filter Topology

namespace StefanProblem

/-! ### 1. Calculus and Compactness Helpers -/

section Helpers

private lemma derivWithin_left_nonneg_of_forall_ge {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hmin : ∀ y ∈ Icc a b, f a ≤ f y) : 0 ≤ derivWithin f (Icc a b) a := by
  by_cases hd : DifferentiableWithinAt ℝ f (Icc a b) a; swap
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd]
  have hacc : AccPt a (𝓟 (Icc a b)) :=
    uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le))
  have hne : (𝓝[Icc a b \ {a}] a).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin y hy.1))
    (sub_pos.mpr (lt_of_le_of_ne hy.1.1 (Ne.symm hy.2))).le

private lemma derivWithin_right_nonpos_of_forall_ge {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hmin : ∀ y ∈ Icc a b, f b ≤ f y) : derivWithin f (Icc a b) b ≤ 0 := by
  by_cases hd : DifferentiableWithinAt ℝ f (Icc a b) b; swap
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd]
  have hacc : AccPt b (𝓟 (Icc a b)) :=
    uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc hab b (right_mem_Icc.mpr hab.le))
  have hne : (𝓝[Icc a b \ {b}] b).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
  refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin y hy.1))
    (sub_neg.mpr (lt_of_le_of_ne hy.1.2 hy.2)).le

private lemma deriv_nonpos_of_eventually_ge_nhdsLT {t₀ : ℝ} {g : ℝ → ℝ}
    (hd : DifferentiableAt ℝ g t₀) (hge : ∀ᶠ r in 𝓝[<] t₀, g t₀ ≤ g r) : deriv g t₀ ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1 ?_
  filter_upwards [self_mem_nhdsWithin, hge] with r hr hgr
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgr) (sub_neg.mpr hr).le

private lemma deriv2_nonneg_of_isMinOn_Icc {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hmin : ∀ y ∈ Icc a b, f x₀ ≤ f y)
    (hf1 : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hf2 : DifferentiableAt ℝ (deriv f) x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  have hloc : IsLocalMin f x₀ :=
    Filter.Eventually.mono (Icc_mem_nhds hx₀.1 hx₀.2) fun y hy ↦ hmin y hy
  have hdf0 : deriv f x₀ = 0 := hloc.deriv_eq_zero
  by_contra! hneg
  obtain ⟨y₁, hy₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    (hasDerivAt_iff_tendsto_slope_left_right.mp hf2.hasDerivAt).2.eventually (Iio_mem_nhds hneg)
  set z := min y₁ ((x₀ + b) / 2)
  have hxz : x₀ < z := lt_min hy₁ (by linarith [hx₀.2])
  have hzb : z < b := lt_of_le_of_lt (min_le_right _ _) (by linarith [hx₀.2])
  have hsub_ab : Icc x₀ z ⊆ Ioo a b := fun y hy ↦
    ⟨lt_of_lt_of_le hx₀.1 hy.1, lt_of_le_of_lt hy.2 hzb⟩
  have hanti : StrictAntiOn f (Icc x₀ z) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₀ z)
      (fun y hy ↦ (hf1 y (hsub_ab hy)).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hsl : (deriv f y - 0) / (y - x₀) < 0 := by
      simpa only [slope_def_field, hdf0, Set.mem_ofPred_eq] using
        hsub₁ ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
    have hypos : 0 < y - x₀ := sub_pos.mpr hy.1
    have hmul := mul_lt_mul_of_pos_right hsl hypos
    rwa [zero_mul, div_mul_cancel₀ _ hypos.ne', sub_zero] at hmul
  have hlt : f z < f x₀ := hanti (left_mem_Icc.mpr hxz.le) (right_mem_Icc.mpr hxz.le) hxz
  linarith [hmin z (Ioo_subset_Icc_self (hsub_ab (right_mem_Icc.mpr hxz.le)))]

private lemma isCompact_movingTrapezoid {t₁ τ : ℝ} {s : ℝ → ℝ} (ht₁τ : t₁ ≤ τ)
    (hs_cont : ContinuousOn s (Icc t₁ τ)) :
    IsCompact {p : ℝ × ℝ | p.2 ∈ Icc t₁ τ ∧ p.1 ∈ Icc 0 (s p.2)} := by
  obtain ⟨tM, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁τ) hs_cont
  set g : ℝ → ℝ := fun t ↦ s (max t₁ (min τ t))
  have hg_cont : Continuous g :=
    hs_cont.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left _ _, max_le ht₁τ (min_le_left _ _)⟩
  have heq : {p : ℝ × ℝ | p.2 ∈ Icc t₁ τ ∧ p.1 ∈ Icc 0 (s p.2)} =
      (Icc 0 (s tM) ×ˢ Icc t₁ τ) ∩ {p : ℝ × ℝ | p.1 ≤ g p.2} := by
    ext p
    have hg_eq : ∀ hp : p.2 ∈ Icc t₁ τ, g p.2 = s p.2 := fun hp ↦ by
      simp only [g, min_eq_right hp.2, max_eq_right hp.1]
    exact ⟨fun ⟨hp2, hp1⟩ ↦ ⟨⟨⟨hp1.1, hp1.2.trans (hmax hp2)⟩, hp2⟩,
        show p.1 ≤ g p.2 by rw [hg_eq hp2]; exact hp1.2⟩,
      fun ⟨⟨⟨hp0, _⟩, hp2⟩, hple⟩ ↦
        ⟨hp2, hp0, show p.1 ≤ s p.2 by rw [← hg_eq hp2]; exact hple⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst (hg_cont.comp continuous_snd))

private lemma propagate_across_jumps {J : Set ℝ}
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {P : ℝ → Prop}
    (h0 : P t₀)
    (hstep : ∀ a b : ℝ, t₀ ≤ a → a < b → Ioo a b ⊆ Ioi 0 \ J → P a → ∀ t ∈ Icc a b, P t) :
    ∀ t ≥ t₀, P t := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hT_gt
  · exact h0
  classical
  let F₀ : Finset ℝ := (hJ T (lt_of_le_of_lt ht₀ hT_gt)).toFinset
  let S : ℝ → Finset ℝ := fun a ↦ F₀.filter fun r ↦ a < r ∧ r < T
  have hmemS : ∀ {a r : ℝ}, t₀ ≤ a → (r ∈ S a ↔ r ∈ J ∧ a < r ∧ r < T) := fun ha ↦ by
    simp only [S, Finset.mem_filter, F₀, Finite.mem_toFinset, mem_inter_iff, mem_Ioc]
    exact ⟨fun ⟨⟨hrJ, _⟩, har, hrT⟩ ↦ ⟨hrJ, har, hrT⟩,
      fun ⟨hrJ, har, hrT⟩ ↦ ⟨⟨hrJ, lt_of_le_of_lt (ht₀.trans ha) har, hrT.le⟩, har, hrT⟩⟩
  suffices hrec : ∀ n : ℕ, ∀ a : ℝ, t₀ ≤ a → a ≤ T → P a → (S a).card = n → P T from
    hrec (S t₀).card t₀ le_rfl hT_gt.le h0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha₀ haT hPa hcard
    rcases eq_or_lt_of_le haT with rfl | ha_lt
    · exact hPa
    rcases (S a).eq_empty_or_nonempty with hemp | hne
    · refine hstep a T ha₀ ha_lt (fun r hr ↦ ⟨lt_of_le_of_lt (ht₀.trans ha₀) hr.1, ?_⟩) hPa T
        (right_mem_Icc.mpr ha_lt.le)
      exact fun hrJ ↦ Finset.notMem_empty r (hemp ▸ (hmemS ha₀).mpr ⟨hrJ, hr.1, hr.2⟩)
    · let tm := (S a).min' hne
      obtain ⟨_, hatm, htmT⟩ := (hmemS ha₀).mp ((S a).min'_mem hne)
      have hsub_atm : Ioo a tm ⊆ Ioi 0 \ J := fun r hr ↦
        ⟨lt_of_le_of_lt (ht₀.trans ha₀) hr.1, fun hrJ ↦
          not_le_of_gt hr.2 ((S a).min'_le r ((hmemS ha₀).mpr ⟨hrJ, hr.1, hr.2.trans htmT⟩))⟩
      have hPtm : P tm := hstep a tm ha₀ hatm hsub_atm hPa tm (right_mem_Icc.mpr hatm.le)
      have hssub : S tm ⊂ S a := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun r hr ↦ by
          obtain ⟨hrJ, htmr, hrT⟩ := (hmemS (ha₀.trans hatm.le)).mp hr
          exact (hmemS ha₀).mpr ⟨hrJ, hatm.trans htmr, hrT⟩,
        fun heq ↦ by
          have hmem : tm ∈ S tm := heq ▸ (S a).min'_mem hne
          exact lt_irrefl tm ((hmemS (ha₀.trans hatm.le)).mp hmem).2.1⟩
      exact ih (S tm).card (hcard ▸ Finset.card_lt_card hssub) tm (ha₀.trans hatm.le) htmT.le
        hPtm rfl

private lemma hasDerivAt_exp_neg_mul (ε y : ℝ) :
    HasDerivAt (fun z ↦ ε * Real.exp (-z)) (-ε * Real.exp (-y)) y := by
  have hc := ((hasDerivAt_neg y).exp).const_mul ε
  have hv : ε * (Real.exp (-y) * -1) = -ε * Real.exp (-y) := by ring
  exact hv ▸ hc

private lemma hasDerivAt_exp_time_mul (α t₁ ε t₀ : ℝ) :
    HasDerivAt (fun r ↦ ε * Real.exp (2 * α * (r - t₁)))
      (2 * α * ε * Real.exp (2 * α * (t₀ - t₁))) t₀ := by
  have hin : HasDerivAt (fun r ↦ 2 * α * (r - t₁)) (2 * α) t₀ := by
    convert ((hasDerivAt_id' t₀).sub_const t₁).const_mul (2 * α) using 1; ring
  convert hin.exp.const_mul ε using 1; ring

private lemma hasDerivAt_affine_combo {f : ℝ → ℝ} {x : ℝ} (a b c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y ↦ a + b * y + c * f y) (b + c * deriv f x) x := by
  have hlin : HasDerivAt (fun y ↦ a + b * y) b x := by
    convert ((hasDerivAt_id' x).const_mul b).const_add a using 1; ring
  exact hlin.add (hf.hasDerivAt.const_mul c)

private lemma hasDerivAt_deriv_affine_combo {l r x : ℝ} {f : ℝ → ℝ} (a b c : ℝ)
    (hx : x ∈ Ioo l r) (hf1 : ∀ y ∈ Ioo l r, DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (deriv (fun y ↦ a + b * y + c * f y)) (c * deriv (deriv f) x) x := by
  have heq : deriv (fun y ↦ a + b * y + c * f y) =ᶠ[𝓝 x] fun y ↦ b + c * deriv f y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_affine_combo a b c (hf1 y hy)).deriv
  exact ((hf2.hasDerivAt.const_mul c).const_add b).congr_of_eventuallyEq heq

private lemma hasDerivWithinAt_affine_combo {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (a b c : ℝ)
    (hf : DifferentiableWithinAt ℝ f s x) :
    HasDerivWithinAt (fun y ↦ a + b * y + c * f y) (b + c * derivWithin f s x) s x := by
  have hlin : HasDerivWithinAt (fun y ↦ a + b * y) b s x := by
    convert (((hasDerivAt_id' x).const_mul b).const_add a).hasDerivWithinAt using 1; ring
  exact hlin.add (hf.hasDerivWithinAt.const_mul c)

end Helpers

/-! ### 2. Moving-Boundary Mixed Parabolic Minimum Principle -/

section MinimumPrinciple

/-- Left-Neumann / right-Dirichlet moving-boundary parabolic minimum principle: on the moving
space-time trapezoid `{(x, t) | t ∈ [t₁, t₂], x ∈ [0, s(t)]}` with continuous positive interface
`s > 0`, any continuous parabolic super-solution `u_t ≥ α * u_{xx}` (`α > 0`) that is nonnegative
at `t = t₁` and along `x = s(t)` and satisfies `u_x(0, t) ≤ 0` for `t ∈ (t₁, t₂)` is nonnegative
everywhere on the closed trapezoid. -/
theorem moving_neumann_dirichlet_min_principle {α t₁ t₂ : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hα : 0 < α) (ht : t₁ < t₂)
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) (hs_pos : ∀ t ∈ Icc t₁ t₂, 0 < s t)
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)})
    (hu_init : ∀ x ∈ Icc 0 (s t₁), 0 ≤ u x t₁)
    (hu_right : ∀ t ∈ Ioc t₁ t₂, 0 ≤ u (s t) t)
    (hu_diff_x : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_diff_xx : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo 0 (s t),
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_diff_t : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun r ↦ u x r) t)
    (hu_pde : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo 0 (s t),
      α * deriv (deriv (fun y ↦ u y t)) x ≤ deriv (fun r ↦ u x r) t)
    (hu_diff_zero : ∀ t ∈ Ioo t₁ t₂, DifferentiableWithinAt ℝ (fun y ↦ u y t) (Icc 0 (s t)) 0)
    (hu_neumann : ∀ t ∈ Ioo t₁ t₂, derivWithin (fun y ↦ u y t) (Icc 0 (s t)) 0 ≤ 0) :
    ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 (s t), 0 ≤ u x t := by
  have htrunc : ∀ τ ∈ Ioo t₁ t₂, ∀ t ∈ Icc t₁ τ, ∀ x ∈ Icc 0 (s t), 0 ≤ u x t := by
    intro τ hτ t ht_mem x hx_mem
    let Qτ : Set (ℝ × ℝ) := {p | p.2 ∈ Icc t₁ τ ∧ p.1 ∈ Icc 0 (s p.2)}
    have hQτ_comp : IsCompact Qτ :=
      isCompact_movingTrapezoid hτ.1.le (hs_cont.mono (Icc_subset_Icc_right hτ.2.le))
    have hQτ_ne : Qτ.Nonempty :=
      ⟨(0, t₁), left_mem_Icc.mpr hτ.1.le,
        left_mem_Icc.mpr (hs_pos t₁ (left_mem_Icc.mpr ht.le)).le⟩
    have hw_pos : ∀ ε > 0,
        0 < u x t + ε * Real.exp (2 * α * (t - t₁)) + ε * Real.exp (-x) := by
      intro ε hε
      let w : ℝ → ℝ → ℝ := fun y r ↦
        u y r + ε * Real.exp (2 * α * (r - t₁)) + ε * Real.exp (-y)
      have hw_cont : ContinuousOn (Function.uncurry w) Qτ := by
        have hQτ_sub : Qτ ⊆ {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)} :=
          fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hτ.2.le⟩, hp.2⟩
        have hp_cont : Continuous fun p : ℝ × ℝ ↦
            ε * Real.exp (2 * α * (p.2 - t₁)) + ε * Real.exp (-p.1) := by fun_prop
        exact ((hu_cont.mono hQτ_sub).add hp_cont.continuousOn).congr fun p _ ↦
          add_assoc (u p.1 p.2) _ _
      obtain ⟨⟨x₀, t₀⟩, hp₀, hmin⟩ := hQτ_comp.exists_isMinOn hQτ_ne hw_cont
      have hmin_pt : ∀ y r : ℝ, r ∈ Icc t₁ τ → y ∈ Icc 0 (s r) → w x₀ t₀ ≤ w y r :=
        fun y r hr hy ↦ @hmin (y, r) ⟨hr, hy⟩
      suffices hpos₀ : 0 < w x₀ t₀ from lt_of_lt_of_le hpos₀ (hmin_pt x t ht_mem hx_mem)
      by_contra! hw_nonpos
      have ht₀_Icc : t₀ ∈ Icc t₁ t₂ := ⟨hp₀.1.1, hp₀.1.2.trans hτ.2.le⟩
      have hexp_t : 0 < ε * Real.exp (2 * α * (t₀ - t₁)) := by positivity
      have hexp_x : 0 < ε * Real.exp (-x₀) := by positivity
      rcases eq_or_lt_of_le hp₀.1.1 with rfl | ht₁_lt
      · dsimp [w] at hw_nonpos; linarith [hu_init x₀ hp₀.2]
      have ht₀_Ioo : t₀ ∈ Ioo t₁ t₂ := ⟨ht₁_lt, lt_of_le_of_lt hp₀.1.2 hτ.2⟩
      rcases eq_or_lt_of_le hp₀.2.2 with hx_eq_s | hx_lt_s
      · have hur := hu_right t₀ ⟨ht₁_lt, ht₀_Ioo.2.le⟩
        rw [← hx_eq_s] at hur; dsimp [w] at hw_nonpos; linarith
      rcases eq_or_lt_of_le hp₀.2.1 with hx_eq_zero | hx_pos
      · subst hx_eq_zero
        have hdw_nonneg : 0 ≤ derivWithin (fun y ↦ w y t₀) (Icc 0 (s t₀)) 0 :=
          derivWithin_left_nonneg_of_forall_ge (hs_pos t₀ ht₀_Icc)
            fun y hy ↦ hmin_pt y t₀ hp₀.1 hy
        have hdw : HasDerivWithinAt (fun y ↦ w y t₀)
            (derivWithin (fun y ↦ u y t₀) (Icc 0 (s t₀)) 0 - ε) (Icc 0 (s t₀)) 0 := by
          convert ((hu_diff_zero t₀ ht₀_Ioo).hasDerivWithinAt.add
            (hasDerivWithinAt_const (0 : ℝ) (Icc 0 (s t₀))
              (ε * Real.exp (2 * α * (t₀ - t₁))))).add
            (hasDerivAt_exp_neg_mul ε 0).hasDerivWithinAt using 1
          simp only [neg_zero, Real.exp_zero, mul_one]; ring
        have hdw_eq := hdw.derivWithin
          (uniqueDiffOn_Icc (hs_pos t₀ ht₀_Icc) 0 (left_mem_Icc.mpr (hs_pos t₀ ht₀_Icc).le))
        linarith [hu_neumann t₀ ht₀_Ioo]
      · have hx₀_Ioo : x₀ ∈ Ioo 0 (s t₀) := ⟨hx_pos, hx_lt_s⟩
        have hw_d1 : ∀ y ∈ Ioo 0 (s t₀), HasDerivAt (fun z ↦ w z t₀)
            (deriv (fun z ↦ u z t₀) y - ε * Real.exp (-y)) y := fun y hy ↦ by
          convert ((hu_diff_x t₀ ht₀_Ioo y hy).hasDerivAt.add
            (hasDerivAt_const y (ε * Real.exp (2 * α * (t₀ - t₁))))).add
            (hasDerivAt_exp_neg_mul ε y) using 1
          ring
        have hw_d2 : HasDerivAt (deriv (fun z ↦ w z t₀))
            (deriv (deriv (fun z ↦ u z t₀)) x₀ + ε * Real.exp (-x₀)) x₀ := by
          have heq : deriv (fun z ↦ w z t₀) =ᶠ[𝓝 x₀]
              fun y ↦ deriv (fun z ↦ u z t₀) y - ε * Real.exp (-y) := by
            filter_upwards [Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2] with y hy
            exact (hw_d1 y hy).deriv
          have hc := (hu_diff_xx t₀ ht₀_Ioo x₀ hx₀_Ioo).hasDerivAt.sub
            (hasDerivAt_exp_neg_mul ε x₀)
          have hv : deriv (deriv (fun z ↦ u z t₀)) x₀ - -ε * Real.exp (-x₀) =
              deriv (deriv (fun z ↦ u z t₀)) x₀ + ε * Real.exp (-x₀) := by ring
          exact (hv ▸ hc).congr_of_eventuallyEq heq
        have hw_xx_nonneg : 0 ≤ deriv (deriv (fun z ↦ u z t₀)) x₀ + ε * Real.exp (-x₀) := by
          rw [← hw_d2.deriv]
          exact deriv2_nonneg_of_isMinOn_Icc hx₀_Ioo (fun y hy ↦ hmin_pt y t₀ hp₀.1 hy)
            (fun y hy ↦ (hw_d1 y hy).differentiableAt) hw_d2.differentiableAt
        have hw_dt : HasDerivAt (fun r ↦ w x₀ r)
            (deriv (fun r ↦ u x₀ r) t₀ + 2 * α * ε * Real.exp (2 * α * (t₀ - t₁))) t₀ := by
          convert ((hu_diff_t t₀ ht₀_Ioo x₀ hx₀_Ioo).hasDerivAt.add
            (hasDerivAt_exp_time_mul α t₁ ε t₀)).add
            (hasDerivAt_const t₀ (ε * Real.exp (-x₀))) using 1
          ring
        have hs_at : ContinuousAt s t₀ :=
          (hs_cont t₀ ht₀_Icc).continuousAt (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
        have hge_left : ∀ᶠ r in 𝓝[<] t₀, w x₀ t₀ ≤ w x₀ r := by
          filter_upwards [Ioo_mem_nhdsLT ht₀_Ioo.1,
            nhdsWithin_le_nhds (hs_at.eventually (Ioi_mem_nhds hx₀_Ioo.2))] with r hr hsr
          exact hmin_pt x₀ r ⟨hr.1.le, hr.2.le.trans hp₀.1.2⟩ ⟨hx₀_Ioo.1.le, hsr.le⟩
        have hw_t_nonpos :
            deriv (fun r ↦ u x₀ r) t₀ + 2 * α * ε * Real.exp (2 * α * (t₀ - t₁)) ≤ 0 := by
          rw [← hw_dt.deriv]
          exact deriv_nonpos_of_eventually_ge_nhdsLT hw_dt.differentiableAt hge_left
        have hexp_gt_one : 1 < Real.exp (2 * α * (t₀ - t₁)) :=
          Real.one_lt_exp_iff.mpr (by nlinarith [ht₀_Ioo.1])
        have hexp_lt_one : Real.exp (-x₀) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [hx₀_Ioo.1])
        nlinarith [hu_pde t₀ ht₀_Ioo x₀ hx₀_Ioo, mul_pos hα hε]
    by_contra! hu_neg
    let C := Real.exp (2 * α * (t - t₁)) + Real.exp (-x)
    have hC : 0 < C := by positivity
    have hspec := hw_pos (-u x t / (2 * C)) (div_pos (neg_pos.mpr hu_neg) (by positivity))
    have hcalc : u x t + (-u x t / (2 * C)) * Real.exp (2 * α * (t - t₁)) +
        (-u x t / (2 * C)) * Real.exp (-x) = u x t / 2 := by
      have hC_ne : C ≠ 0 := hC.ne'
      dsimp [C] at hC_ne ⊢; field_simp; ring
    linarith
  intro t ht_mem x hx_mem
  rcases eq_or_lt_of_le ht_mem.2 with rfl | ht_lt
  · rcases eq_or_lt_of_le hx_mem.2 with rfl | hx_lt
    · exact hu_right t ⟨ht, le_rfl⟩
    · have hs_within : Tendsto s (𝓝[<] t) (𝓝 (s t)) :=
        (hs_cont t (right_mem_Icc.mpr ht.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨nhdsWithin_le_nhds, mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self⟩)
      have hsr_ev : ∀ᶠ r in 𝓝[<] t, x < s r := hs_within.eventually (Ioi_mem_nhds hx_lt)
      have hpair_tendsto :
          Tendsto (fun r ↦ (x, r)) (𝓝[<] t)
            (𝓝[{p : ℝ × ℝ | p.2 ∈ Icc t₁ t ∧ p.1 ∈ Icc 0 (s p.2)}] (x, t)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT ht, hsr_ev] with r hr hsr
        exact ⟨Ioo_subset_Icc_self hr, hx_mem.1, hsr.le⟩
      refine ge_of_tendsto
        ((hu_cont (x, t) ⟨right_mem_Icc.mpr ht.le, hx_mem⟩).tendsto.comp hpair_tendsto) ?_
      filter_upwards [Ioo_mem_nhdsLT ht, hsr_ev] with r hr hsr
      exact htrunc r hr r ⟨hr.1.le, le_rfl⟩ x ⟨hx_mem.1, hsr.le⟩
  · rcases eq_or_lt_of_le ht_mem.1 with rfl | ht₁_lt
    · exact hu_init x hx_mem
    · exact htrunc ((t + t₂) / 2) ⟨by linarith, by linarith⟩ t
        ⟨ht₁_lt.le, by linarith⟩ x hx_mem

/-- Reflected left-Dirichlet / right-Neumann moving-boundary parabolic minimum principle: on the
moving trapezoid `{(x, t) | t ∈ [t₁, t₂], x ∈ [s(t), L]}` with continuous interface `s < L`, any
continuous parabolic super-solution `v_t ≥ α * v_{xx}` (`α > 0`) that is nonnegative at `t = t₁`
and along `x = s(t)` and satisfies `v_x(L, t) ≥ 0` for `t ∈ (t₁, t₂)` is nonnegative everywhere on
the closed trapezoid. -/
theorem moving_dirichlet_neumann_min_principle {α L t₁ t₂ : ℝ} {s : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (ht : t₁ < t₂)
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) (hs_lt : ∀ t ∈ Icc t₁ t₂, s t < L)
    (hv_cont : ContinuousOn (Function.uncurry v)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc (s p.2) L})
    (hv_init : ∀ x ∈ Icc (s t₁) L, 0 ≤ v x t₁)
    (hv_left : ∀ t ∈ Ioc t₁ t₂, 0 ≤ v (s t) t)
    (hv_diff_x : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (s t) L, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_diff_xx : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (s t) L,
      DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hv_diff_t : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (s t) L, DifferentiableAt ℝ (fun r ↦ v x r) t)
    (hv_pde : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (s t) L,
      α * deriv (deriv (fun y ↦ v y t)) x ≤ deriv (fun r ↦ v x r) t)
    (hv_diff_right : ∀ t ∈ Ioo t₁ t₂,
      DifferentiableWithinAt ℝ (fun y ↦ v y t) (Icc (s t) L) L)
    (hv_neumann : ∀ t ∈ Ioo t₁ t₂, 0 ≤ derivWithin (fun y ↦ v y t) (Icc (s t) L) L) :
    ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc (s t) L, 0 ≤ v x t := by
  let s' : ℝ → ℝ := fun t ↦ L - s t
  let u : ℝ → ℝ → ℝ := fun y t ↦ v (L - y) t
  have hrefl_d : ∀ z : ℝ, HasDerivAt (fun y ↦ L - y) (-1) z := fun z ↦
    (hasDerivAt_id' z).const_sub L
  have hu_d1 : ∀ t ∈ Ioo t₁ t₂, ∀ y ∈ Ioo 0 (s' t),
      HasDerivAt (fun z ↦ u z t) (-deriv (fun x ↦ v x t) (L - y)) y := fun t ht_mem y hy ↦ by
    have hLy : L - y ∈ Ioo (s t) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    have hc := (hv_diff_x t ht_mem (L - y) hLy).hasDerivAt.comp y (hrefl_d y)
    have hval : deriv (fun x ↦ v x t) (L - y) * (-1) = -deriv (fun x ↦ v x t) (L - y) := by ring
    exact hval ▸ hc
  have hu_d2 : ∀ t ∈ Ioo t₁ t₂, ∀ y ∈ Ioo 0 (s' t),
      HasDerivAt (deriv (fun z ↦ u z t))
        (deriv (deriv (fun x ↦ v x t)) (L - y)) y := fun t ht_mem y hy ↦ by
    have hLy : L - y ∈ Ioo (s t) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    have heq : deriv (fun z ↦ u z t) =ᶠ[𝓝 y] fun z ↦ -deriv (fun x ↦ v x t) (L - z) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact (hu_d1 t ht_mem z hz).deriv
    have hc := ((hv_diff_xx t ht_mem (L - y) hLy).hasDerivAt.comp y (hrefl_d y)).neg
    have hval : -(deriv (deriv (fun x ↦ v x t)) (L - y) * (-1)) =
        deriv (deriv (fun x ↦ v x t)) (L - y) := by ring
    exact (hval ▸ hc).congr_of_eventuallyEq heq
  have hu_dw0 : ∀ t ∈ Ioo t₁ t₂, HasDerivWithinAt (fun y ↦ u y t)
      (-derivWithin (fun x ↦ v x t) (Icc (s t) L) L) (Icc 0 (s' t)) 0 := fun t ht_mem ↦ by
    have hmaps : MapsTo (fun y ↦ L - y) (Icc 0 (s' t)) (Icc (s t) L) := fun y hy ↦
      ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    have hd := HasDerivWithinAt.comp_of_eq 0 (hv_diff_right t ht_mem).hasDerivWithinAt
      (hrefl_d 0).hasDerivWithinAt hmaps (sub_zero L).symm
    have hval : derivWithin (fun x ↦ v x t) (Icc (s t) L) L * (-1) =
        -derivWithin (fun x ↦ v x t) (Icc (s t) L) L := by ring
    exact hval ▸ hd
  have hu_nonneg : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 (s' t), 0 ≤ u y t := by
    refine moving_neumann_dirichlet_min_principle hα ht (continuousOn_const.sub hs_cont)
      (fun t ht_mem ↦ sub_pos.mpr (hs_lt t ht_mem)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine hv_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (L - p.1, p.2)).continuousOn
        fun p hp ↦ ⟨hp.1, by dsimp [s'] at hp; linarith [hp.2.2], by linarith [hp.2.1]⟩
    · exact fun y hy ↦ hv_init (L - y) ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    · intro t ht_mem; dsimp [u, s']; rw [sub_sub_cancel]; exact hv_left t ht_mem
    · exact fun t ht_mem y hy ↦ (hu_d1 t ht_mem y hy).differentiableAt
    · exact fun t ht_mem y hy ↦ (hu_d2 t ht_mem y hy).differentiableAt
    · exact fun t ht_mem y hy ↦
        hv_diff_t t ht_mem (L - y) ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    · intro t ht_mem y hy
      rw [(hu_d2 t ht_mem y hy).deriv]
      exact hv_pde t ht_mem (L - y) ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    · exact fun t ht_mem ↦ (hu_dw0 t ht_mem).differentiableWithinAt
    · intro t ht_mem
      have hs'_pos : 0 < s' t := sub_pos.mpr (hs_lt t (Ioo_subset_Icc_self ht_mem))
      rw [(hu_dw0 t ht_mem).derivWithin (uniqueDiffOn_Icc hs'_pos 0 (left_mem_Icc.mpr hs'_pos.le))]
      linarith [hv_neumann t ht_mem]
  intro t ht_mem x hx_mem
  have hy_mem : L - x ∈ Icc 0 (s' t) :=
    ⟨sub_nonneg.mpr hx_mem.2, by dsimp [s']; linarith [hx_mem.1]⟩
  dsimp only [u] at hu_nonneg
  simpa only [sub_sub_cancel] using hu_nonneg t ht_mem (L - x) hy_mem

/-- Piecewise jump-propagated left-Neumann / right-Dirichlet moving-boundary parabolic minimum
principle on `closedLiquidDomain s`: if `J ∩ (0, T]` is finite for every `T > 0` and the interior
parabolic inequality `u_t ≥ α * u_{xx}` and left Neumann sign `u_x(0, t) ≤ 0` hold at every
non-jump time `t ∈ (0, ∞) \ J`, then `0 ≤ u(x, t)` for all `t ≥ 0` and `x ∈ [0, s(t)]`. -/
theorem moving_neumann_dirichlet_min_principle_piecewise {α : ℝ} {J : Set ℝ} {s : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hs_cont : ContinuousOn s (Ici 0)) (hs_pos : ∀ t ≥ 0, 0 < s t)
    (hu_cont : ContinuousOn (Function.uncurry u) (closedLiquidDomain s))
    (hu_init : ∀ x ∈ Icc 0 (s 0), 0 ≤ u x 0)
    (hu_right : ∀ t > 0, 0 ≤ u (s t) t)
    (hu_diff_x : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_diff_xx : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo 0 (s t),
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_diff_t : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun r ↦ u x r) t)
    (hu_pde : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo 0 (s t),
      α * deriv (deriv (fun y ↦ u y t)) x ≤ deriv (fun r ↦ u x r) t)
    (hu_diff_zero : ∀ t ∈ Ioi 0 \ J, DifferentiableWithinAt ℝ (fun y ↦ u y t) (Icc 0 (s t)) 0)
    (hu_neumann : ∀ t ∈ Ioi 0 \ J, derivWithin (fun y ↦ u y t) (Icc 0 (s t)) 0 ≤ 0) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), 0 ≤ u x t := by
  refine propagate_across_jumps hJ le_rfl hu_init fun a b ha hab hsub hPa ↦ ?_
  exact moving_neumann_dirichlet_min_principle hα hab
    (hs_cont.mono fun r hr ↦ ha.trans hr.1) (fun r hr ↦ hs_pos r (ha.trans hr.1))
    (hu_cont.mono fun p hp ↦ ⟨ha.trans hp.1.1, hp.2⟩) hPa
    (fun r hr ↦ hu_right r (lt_of_le_of_lt ha hr.1))
    (fun r hr ↦ hu_diff_x r (hsub hr)) (fun r hr ↦ hu_diff_xx r (hsub hr))
    (fun r hr ↦ hu_diff_t r (hsub hr)) (fun r hr ↦ hu_pde r (hsub hr))
    (fun r hr ↦ hu_diff_zero r (hsub hr)) (fun r hr ↦ hu_neumann r (hsub hr))

/-- Piecewise jump-propagated left-Dirichlet / right-Neumann moving-boundary parabolic minimum
principle on `closedSolidDomain L s`: if `J ∩ (0, T]` is finite for every `T > 0` and the interior
parabolic inequality `v_t ≥ α * v_{xx}` and right Neumann sign `v_x(L, t) ≥ 0` hold at every
non-jump time `t ∈ (0, ∞) \ J`, then `0 ≤ v(x, t)` for all `t ≥ 0` and `x ∈ [s(t), L]`. -/
theorem moving_dirichlet_neumann_min_principle_piecewise {α L : ℝ} {J : Set ℝ} {s : ℝ → ℝ}
    {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hs_cont : ContinuousOn s (Ici 0)) (hs_lt : ∀ t ≥ 0, s t < L)
    (hv_cont : ContinuousOn (Function.uncurry v) (closedSolidDomain L s))
    (hv_init : ∀ x ∈ Icc (s 0) L, 0 ≤ v x 0)
    (hv_left : ∀ t > 0, 0 ≤ v (s t) t)
    (hv_diff_x : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo (s t) L, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_diff_xx : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo (s t) L,
      DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hv_diff_t : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo (s t) L, DifferentiableAt ℝ (fun r ↦ v x r) t)
    (hv_pde : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo (s t) L,
      α * deriv (deriv (fun y ↦ v y t)) x ≤ deriv (fun r ↦ v x r) t)
    (hv_diff_right : ∀ t ∈ Ioi 0 \ J,
      DifferentiableWithinAt ℝ (fun y ↦ v y t) (Icc (s t) L) L)
    (hv_neumann : ∀ t ∈ Ioi 0 \ J, 0 ≤ derivWithin (fun y ↦ v y t) (Icc (s t) L) L) :
    ∀ t ≥ 0, ∀ x ∈ Icc (s t) L, 0 ≤ v x t := by
  refine propagate_across_jumps hJ le_rfl hv_init fun a b ha hab hsub hPa ↦ ?_
  exact moving_dirichlet_neumann_min_principle hα hab
    (hs_cont.mono fun r hr ↦ ha.trans hr.1) (fun r hr ↦ hs_lt r (ha.trans hr.1))
    (hv_cont.mono fun p hp ↦ ⟨ha.trans hp.1.1, hp.2⟩) hPa
    (fun r hr ↦ hv_left r (lt_of_le_of_lt ha hr.1))
    (fun r hr ↦ hv_diff_x r (hsub hr)) (fun r hr ↦ hv_diff_xx r (hsub hr))
    (fun r hr ↦ hv_diff_t r (hsub hr)) (fun r hr ↦ hv_pde r (hsub hr))
    (fun r hr ↦ hv_diff_right r (hsub hr)) (fun r hr ↦ hv_neumann r (hsub hr))

private lemma affine_barrier_liquid_nonneg {α b c : ℝ} {J : Set ℝ} {s a : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hs_cont : ContinuousOn s (Ici 0)) (hs_pos : ∀ t ≥ 0, 0 < s t)
    (ha_cont : ContinuousOn a (Ici 0)) (ha_diff : ∀ t ∈ Ioi 0 \ J, DifferentiableAt ℝ a t)
    (hF_cont : ContinuousOn (Function.uncurry F) (closedLiquidDomain s))
    (hF_dx : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun y ↦ F y t) x)
    (hF_dxx : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (deriv (fun y ↦ F y t)) x)
    (hF_dt : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun r ↦ F x r) t)
    (hF_heat : ∀ t > 0, ∀ x ∈ Ioo 0 (s t),
      deriv (fun r ↦ F x r) t = α * deriv (deriv (fun y ↦ F y t)) x)
    (hF_dw0 : ∀ t ∈ Ioi 0 \ J, DifferentiableWithinAt ℝ (fun y ↦ F y t) (Icc 0 (s t)) 0)
    (hinit : ∀ x ∈ Icc 0 (s 0), 0 ≤ a 0 + b * x + c * F x 0)
    (hright : ∀ t > 0, 0 ≤ a t + b * s t + c * F (s t) t)
    (ha_deriv : ∀ t ∈ Ioi 0 \ J, 0 ≤ deriv a t)
    (hneum : ∀ t ∈ Ioi 0 \ J, b + c * derivWithin (fun y ↦ F y t) (Icc 0 (s t)) 0 ≤ 0) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), 0 ≤ a t + b * x + c * F x t := by
  have hu_dt : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo 0 (s t),
      HasDerivAt (fun r ↦ a r + b * x + c * F x r)
        (deriv a t + c * deriv (fun r ↦ F x r) t) t := fun t ht x hx ↦
    ((ha_diff t ht).hasDerivAt.add_const (b * x)).add ((hF_dt t ht.1 x hx).hasDerivAt.const_mul c)
  refine moving_neumann_dirichlet_min_principle_piecewise hα hJ hs_cont hs_pos ?_ hinit hright
    ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ a p.2 + b * p.1) (closedLiquidDomain s) :=
      (ha_cont.comp continuousOn_snd fun p (hp : p ∈ closedLiquidDomain s) ↦ hp.1).add
        (continuousOn_const.mul continuousOn_fst)
    exact (h1.add (continuousOn_const.mul hF_cont)).congr fun _ _ ↦ rfl
  · exact fun t ht x hx ↦
      (hasDerivAt_affine_combo (a t) b c (hF_dx t ht.1 x hx)).differentiableAt
  · exact fun t ht x hx ↦
      (hasDerivAt_deriv_affine_combo (a t) b c hx (hF_dx t ht.1)
        (hF_dxx t ht.1 x hx)).differentiableAt
  · exact fun t ht x hx ↦ (hu_dt t ht x hx).differentiableAt
  · intro t ht x hx
    rw [(hasDerivAt_deriv_affine_combo (a t) b c hx (hF_dx t ht.1) (hF_dxx t ht.1 x hx)).deriv,
      (hu_dt t ht x hx).deriv, hF_heat t ht.1 x hx]
    linarith [ha_deriv t ht]
  · exact fun t ht ↦ (hasDerivWithinAt_affine_combo (a t) b c (hF_dw0 t ht)).differentiableWithinAt
  · intro t ht
    have hs_p := hs_pos t ht.1.le
    rw [(hasDerivWithinAt_affine_combo (a t) b c (hF_dw0 t ht)).derivWithin
      (uniqueDiffOn_Icc hs_p 0 (left_mem_Icc.mpr hs_p.le))]
    exact hneum t ht

private lemma affine_barrier_solid_nonneg {α L a b c : ℝ} {J : Set ℝ} {s : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hs_cont : ContinuousOn s (Ici 0)) (hs_lt : ∀ t ≥ 0, s t < L)
    (hF_cont : ContinuousOn (Function.uncurry F) (closedSolidDomain L s))
    (hF_dx : ∀ t > 0, ∀ x ∈ Ioo (s t) L, DifferentiableAt ℝ (fun y ↦ F y t) x)
    (hF_dxx : ∀ t > 0, ∀ x ∈ Ioo (s t) L, DifferentiableAt ℝ (deriv (fun y ↦ F y t)) x)
    (hF_dt : ∀ t > 0, ∀ x ∈ Ioo (s t) L, DifferentiableAt ℝ (fun r ↦ F x r) t)
    (hF_heat : ∀ t > 0, ∀ x ∈ Ioo (s t) L,
      deriv (fun r ↦ F x r) t = α * deriv (deriv (fun y ↦ F y t)) x)
    (hF_dwL : ∀ t ∈ Ioi 0 \ J, DifferentiableWithinAt ℝ (fun y ↦ F y t) (Icc (s t) L) L)
    (hinit : ∀ x ∈ Icc (s 0) L, 0 ≤ a + b * x + c * F x 0)
    (hleft : ∀ t > 0, 0 ≤ a + b * s t + c * F (s t) t)
    (hneum : ∀ t ∈ Ioi 0 \ J, 0 ≤ b + c * derivWithin (fun y ↦ F y t) (Icc (s t) L) L) :
    ∀ t ≥ 0, ∀ x ∈ Icc (s t) L, 0 ≤ a + b * x + c * F x t := by
  have hv_dt : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Ioo (s t) L,
      HasDerivAt (fun r ↦ a + b * x + c * F x r) (c * deriv (fun r ↦ F x r) t) t := fun t ht x hx ↦
    ((hF_dt t ht.1 x hx).hasDerivAt.const_mul c).const_add (a + b * x)
  refine moving_dirichlet_neumann_min_principle_piecewise hα hJ hs_cont hs_lt ?_ hinit hleft
    ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ a + b * p.1) (closedSolidDomain L s) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_fst)
    exact (h1.add (continuousOn_const.mul hF_cont)).congr fun _ _ ↦ rfl
  · exact fun t ht x hx ↦
      (hasDerivAt_affine_combo a b c (hF_dx t ht.1 x hx)).differentiableAt
  · exact fun t ht x hx ↦
      (hasDerivAt_deriv_affine_combo a b c hx (hF_dx t ht.1)
        (hF_dxx t ht.1 x hx)).differentiableAt
  · exact fun t ht x hx ↦ (hv_dt t ht x hx).differentiableAt
  · intro t ht x hx
    rw [(hasDerivAt_deriv_affine_combo a b c hx (hF_dx t ht.1) (hF_dxx t ht.1 x hx)).deriv,
      (hv_dt t ht x hx).deriv, hF_heat t ht.1 x hx]
    linarith
  · exact fun t ht ↦ (hasDerivWithinAt_affine_combo a b c (hF_dwL t ht)).differentiableWithinAt
  · intro t ht
    have hs_l := hs_lt t ht.1.le
    rw [(hasDerivWithinAt_affine_combo a b c (hF_dwL t ht)).derivWithin
      (uniqueDiffOn_Icc hs_l L (right_mem_Icc.mpr hs_l.le))]
    exact hneum t ht

end MinimumPrinciple

/-! ### 3. Super-Melting Preservation and Interface Monotonicity -/

section InterfaceMonotonicity

namespace IsOnePhaseClassicalSol

/-- If a one-phase classical Stefan solution satisfies the super-melting bound `T ≥ T_m` on
`closedLiquidDomain s`, then at every non-jump time `t ∈ (0, ∞) \ J` the left-hand spatial
derivative at the interface satisfies `T_x(s(t), t) ≤ 0` and the interface velocity satisfies
`0 ≤ deriv s t`. -/
theorem derivWithin_interface_nonpos_of_ge_meltingTemp {M : OnePhaseMaterial} {s₀ : ℝ}
    {T₀ q_c : ℝ → ℝ} {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hT : ∀ p ∈ closedLiquidDomain s, M.meltingTemp ≤ T p.1 p.2)
    {t : ℝ} (ht : t ∈ Ioi 0 \ J) :
    derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ≤ 0 ∧ 0 ≤ deriv s t := by
  have hTx : derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ≤ 0 := by
    refine derivWithin_right_nonpos_of_forall_ge (hsol.interface_pos t ht.1.le) fun y hy ↦ ?_
    rw [hsol.temp_interface t ht.1]
    exact hT (y, t) ⟨ht.1.le, hy⟩
  refine ⟨hTx, ?_⟩
  rw [hsol.deriv_interface_eq ht]
  have hβ := M.stefanCoeff_pos
  nlinarith

/-- If a one-phase classical Stefan solution with locally finite jump set `J` satisfies `T ≥ T_m`
on `closedLiquidDomain s`, then the moving interface `s` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_interface_of_ge_meltingTemp {M : OnePhaseMaterial} {s₀ : ℝ}
    {T₀ q_c : ℝ → ℝ} {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hT : ∀ p ∈ closedLiquidDomain s, M.meltingTemp ≤ T p.1 p.2) :
    MonotoneOn s (Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  refine propagate_across_jumps hJ ht₁ (P := fun t ↦ s t₁ ≤ s t) le_rfl
    (fun a b ha hab hsub hsa t ht_ab ↦ hsa.trans ?_) t₂ ht₁₂
  have hs_mono : MonotoneOn s (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (hsol.interface_continuousOn.mono fun r hr ↦ ht₁.trans (ha.trans hr.1))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      exact (hsol.interface_differentiable_compl r (hsub hr)).differentiableWithinAt
    · rw [interior_Icc] at hr
      exact (hsol.derivWithin_interface_nonpos_of_ge_meltingTemp hT (hsub hr)).2
  exact hs_mono (left_mem_Icc.mpr hab.le) ht_ab ht_ab.1

end IsOnePhaseClassicalSol

/-- Super-melting preservation and interface monotonicity for the 1D one-phase Stefan problem:
if `J ∩ (0, T]` is finite for all `T > 0`, `T₀ ≥ T_m` on `[0, s₀]`, and `q_c(t) ≥ 0` for all
`t ∈ (0, ∞) \ J`, then `T(x, t) ≥ T_m` throughout `closedLiquidDomain s`, `T_x(s(t), t) ≤ 0` and
`0 ≤ deriv s t` on `(0, ∞) \ J`, and `s` is nondecreasing on `[0, ∞)`. -/
theorem onePhase_superMelting_and_interface_monotone {M : OnePhaseMaterial} {s₀ : ℝ}
    {T₀ q_c : ℝ → ℝ} {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hT₀ : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hqc : ∀ t ∈ Ioi 0 \ J, 0 ≤ q_c t) :
    (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ T x t) ∧
      (∀ t ∈ Ioi 0 \ J,
        derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ≤ 0 ∧ 0 ≤ deriv s t) ∧
      MonotoneOn s (Ici 0) := by
  have hraw := affine_barrier_liquid_nonneg (a := fun _ ↦ -M.meltingTemp) (b := 0) (c := 1)
    M.thermalDiffusivity_pos hJ hsol.interface_continuousOn hsol.interface_pos
    continuousOn_const (fun _ _ ↦ differentiableAt_const _)
    hsol.temp_continuousOn hsol.temp_diff_space_interior hsol.temp_diff2_space_interior
    hsol.temp_diff_time_interior hsol.heat_eq
    (fun t ht ↦ hsol.temp_diffOn_space_compl t ht 0
      (left_mem_Icc.mpr (hsol.interface_pos t ht.1.le).le))
    (fun x hx ↦ by rw [hsol.interface_init] at hx; rw [hsol.temp_init x hx]; linarith [hT₀ x hx])
    (fun t ht ↦ by rw [hsol.temp_interface t ht]; linarith)
    (fun _ _ ↦ by rw [deriv_const])
    (fun t ht ↦ by nlinarith [hsol.left_neumann t ht, M.conductivity_pos, hqc t ht])
  have hsuper : ∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ T x t :=
    fun t ht x hx ↦ by linarith [hraw t ht x hx]
  have hdom : ∀ p ∈ closedLiquidDomain s, M.meltingTemp ≤ T p.1 p.2 :=
    fun p hp ↦ hsuper p.2 hp.1 p.1 hp.2
  exact ⟨hsuper, fun t ht ↦ hsol.derivWithin_interface_nonpos_of_ge_meltingTemp hdom ht,
    hsol.monotoneOn_interface_of_ge_meltingTemp hJ hdom⟩

end InterfaceMonotonicity

/-! ### 4. One-Phase and Two-Phase Temperature Barrier Corollaries -/

section BarrierCorollaries

/-- Moving linear upper temperature barrier for the 1D one-phase Stefan problem: if
`T_m ≤ T₀(x) ≤ dT₀ * (1 - x / s₀) + T_m` on `[0, s₀]` and `0 ≤ q_c(t) ≤ qBar` outside the locally
finite jump set `J` for `dT₀, qBar ≥ 0`, then with `K := max (qBar / k) (dT₀ / s₀)`, every
classical solution satisfies `T_m ≤ T(x, t) ≤ K * (s(t) - x) + T_m` for all `t ≥ 0` and
`x ∈ [0, s(t)]`. -/
theorem onePhase_linear_upper_barrier {M : OnePhaseMaterial} {s₀ dT₀ qBar : ℝ}
    {T₀ q_c : ℝ → ℝ} {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hdT₀ : 0 ≤ dT₀) (hqBar : 0 ≤ qBar)
    (hT₀ : ∀ x ∈ Icc 0 s₀,
      M.meltingTemp ≤ T₀ x ∧ T₀ x ≤ dT₀ * (1 - x / s₀) + M.meltingTemp)
    (hqc : ∀ t ∈ Ioi 0 \ J, 0 ≤ q_c t ∧ q_c t ≤ qBar) :
    ∀ t ≥ 0, ∀ x ∈ Icc 0 (s t),
      M.meltingTemp ≤ T x t ∧
        T x t ≤ max (qBar / M.conductivity) (dT₀ / s₀) * (s t - x) + M.meltingTemp := by
  obtain ⟨hsuper, hvel, _⟩ := onePhase_superMelting_and_interface_monotone hsol hJ
    (fun x hx ↦ (hT₀ x hx).1) (fun t ht ↦ (hqc t ht).1)
  let K := max (qBar / M.conductivity) (dT₀ / s₀)
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K]
    rcases max_choice (qBar / M.conductivity) (dT₀ / s₀) with hK | hK <;> rw [hK]
    · exact div_nonneg hqBar M.conductivity_pos.le
    · exact div_nonneg hdT₀ hsol.s₀_pos.le
  have ha_deriv : ∀ t ∈ Ioi 0 \ J, HasDerivAt (fun r ↦ K * s r + M.meltingTemp)
      (K * deriv s t) t := fun t ht ↦
    ((hsol.interface_differentiable_compl t ht).hasDerivAt.const_mul K).add_const M.meltingTemp
  have hraw := affine_barrier_liquid_nonneg
    (a := fun r ↦ K * s r + M.meltingTemp) (b := -K) (c := -1) M.thermalDiffusivity_pos hJ
    hsol.interface_continuousOn hsol.interface_pos
    (((continuousOn_const.mul hsol.interface_continuousOn).add continuousOn_const).congr
      fun _ _ ↦ rfl)
    (fun t ht ↦ (ha_deriv t ht).differentiableAt)
    hsol.temp_continuousOn hsol.temp_diff_space_interior hsol.temp_diff2_space_interior
    hsol.temp_diff_time_interior hsol.heat_eq
    (fun t ht ↦ hsol.temp_diffOn_space_compl t ht 0
      (left_mem_Icc.mpr (hsol.interface_pos t ht.1.le).le))
    (fun x hx ↦ by
      rw [hsol.interface_init] at hx ⊢; rw [hsol.temp_init x hx]
      have hs₀_ne : s₀ ≠ 0 := hsol.s₀_pos.ne'
      have hid : dT₀ * (1 - x / s₀) = (dT₀ / s₀) * (s₀ - x) := by field_simp
      have hleK : (dT₀ / s₀) * (s₀ - x) ≤ K * (s₀ - x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hx.2)
      linarith [(hT₀ x hx).2])
    (fun t ht ↦ by rw [hsol.temp_interface t ht]; linarith)
    (fun t ht ↦ by rw [(ha_deriv t ht).deriv]; exact mul_nonneg hK_nonneg (hvel t ht).2)
    (fun t ht ↦ by
      have hk := M.conductivity_pos
      have hq_le : q_c t ≤ K * M.conductivity := by
        have hmul := mul_le_mul_of_nonneg_right (le_max_left (qBar / M.conductivity) (dT₀ / s₀))
          hk.le
        rw [div_mul_cancel₀ _ hk.ne'] at hmul
        exact (hqc t ht).2.trans hmul
      nlinarith [hsol.left_neumann t ht])
  intro t ht x hx
  exact ⟨hsuper t ht x hx, by dsimp only [K] at hraw; linarith [hraw t ht x hx]⟩

/-- Monotonicity-free stationary harmonic box barriers for the 1D two-phase Stefan problem on
`[0, L]`: if `0 ≤ Tl₀ - T_m ≤ TlBar` on `[0, s₀]`, `0 ≤ T_m - Ts₀ ≤ TsBar` on `[s₀, L]`, and
`0 ≤ q_c ≤ qcBar`, `0 ≤ q_f ≤ qfBar` outside the locally finite jump set `J`, then for all
`t ≥ 0` the liquid temperature satisfies
`0 ≤ Tl(x, t) - T_m ≤ TlBar + (qcBar / k_l) * (L - x)` on `[0, s(t)]` and the solid temperature
satisfies `0 ≤ T_m - Ts(x, t) ≤ TsBar + (qfBar / k_s) * x` on `[s(t), L]`. -/
theorem twoPhase_box_barriers {M : TwoPhaseMaterial} {s₀ TlBar TsBar qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hTlBar : 0 ≤ TlBar) (hTsBar : 0 ≤ TsBar) (hqcBar : 0 ≤ qcBar) (hqfBar : 0 ≤ qfBar)
    (hTl₀ : ∀ x ∈ Icc 0 s₀,
      0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ TlBar)
    (hTs₀ : ∀ x ∈ Icc s₀ M.domainLength,
      0 ≤ M.meltingTemp - Ts₀ x ∧ M.meltingTemp - Ts₀ x ≤ TsBar)
    (hqc : ∀ t ∈ Ioi 0 \ J, 0 ≤ q_c t ∧ q_c t ≤ qcBar)
    (hqf : ∀ t ∈ Ioi 0 \ J, 0 ≤ q_f t ∧ q_f t ≤ qfBar) :
    ∀ t ≥ 0,
      (∀ x ∈ Icc 0 (s t),
        0 ≤ Tl x t - M.meltingTemp ∧
          Tl x t - M.meltingTemp ≤
            TlBar + (qcBar / M.liquidConductivity) * (M.domainLength - x)) ∧
      (∀ x ∈ Icc (s t) M.domainLength,
        0 ≤ M.meltingTemp - Ts x t ∧
          M.meltingTemp - Ts x t ≤
            TsBar + (qfBar / M.solidConductivity) * x) := by
  have hs_pos : ∀ t ≥ 0, 0 < s t := fun t ht ↦ (hsol.interface_mem_Ioo t ht).1
  have hs_lt : ∀ t ≥ 0, s t < M.domainLength := fun t ht ↦ (hsol.interface_mem_Ioo t ht).2
  have hl_dw0 : ∀ t ∈ Ioi 0 \ J, DifferentiableWithinAt ℝ (fun y ↦ Tl y t) (Icc 0 (s t)) 0 :=
    fun t ht ↦ hsol.liquid_diffOn_space_compl t ht 0 (left_mem_Icc.mpr (hs_pos t ht.1.le).le)
  have hs_dwL : ∀ t ∈ Ioi 0 \ J,
      DifferentiableWithinAt ℝ (fun y ↦ Ts y t) (Icc (s t) M.domainLength) M.domainLength :=
    fun t ht ↦ hsol.solid_diffOn_space_compl t ht M.domainLength
      (right_mem_Icc.mpr (hs_lt t ht.1.le).le)
  have hkl_pos := M.liquidConductivity_pos
  have hks_pos := M.solidConductivity_pos
  have hl_lo := affine_barrier_liquid_nonneg (a := fun _ ↦ -M.meltingTemp) (b := 0) (c := 1)
    M.liquidDiffusivity_pos hJ hsol.interface_continuousOn hs_pos
    continuousOn_const (fun _ _ ↦ differentiableAt_const _)
    hsol.liquid_continuousOn hsol.liquid_diff_space_interior hsol.liquid_diff2_space_interior
    hsol.liquid_diff_time_interior hsol.liquid_heat_eq hl_dw0
    (fun x hx ↦ by
      rw [hsol.interface_init] at hx; rw [hsol.liquid_init x hx]; linarith [(hTl₀ x hx).1])
    (fun t ht ↦ by rw [hsol.liquid_interface t ht]; linarith)
    (fun _ _ ↦ by rw [deriv_const])
    (fun t ht ↦ by
      rw [hsol.liquid_left_neumann t ht, neg_div]
      linarith [div_nonneg (hqc t ht).1 hkl_pos.le])
  have hl_hi := affine_barrier_liquid_nonneg
    (a := fun _ ↦ TlBar + (qcBar / M.liquidConductivity) * M.domainLength + M.meltingTemp)
    (b := -(qcBar / M.liquidConductivity)) (c := -1)
    M.liquidDiffusivity_pos hJ hsol.interface_continuousOn hs_pos
    continuousOn_const (fun _ _ ↦ differentiableAt_const _)
    hsol.liquid_continuousOn hsol.liquid_diff_space_interior hsol.liquid_diff2_space_interior
    hsol.liquid_diff_time_interior hsol.liquid_heat_eq hl_dw0
    (fun x hx ↦ by
      rw [hsol.interface_init] at hx; rw [hsol.liquid_init x hx]
      have hLx : 0 ≤ M.domainLength - x := sub_nonneg.mpr (hx.2.trans hsol.s₀_mem_Ioo.2.le)
      linarith [(hTl₀ x hx).2, mul_nonneg (div_nonneg hqcBar hkl_pos.le) hLx])
    (fun t ht ↦ by
      rw [hsol.liquid_interface t ht]
      have hLs : 0 ≤ M.domainLength - s t := sub_nonneg.mpr (hs_lt t ht.le).le
      linarith [mul_nonneg (div_nonneg hqcBar hkl_pos.le) hLs])
    (fun _ _ ↦ by rw [deriv_const])
    (fun t ht ↦ by
      rw [hsol.liquid_left_neumann t ht, neg_div]
      linarith [div_le_div_of_nonneg_right (hqc t ht).2 hkl_pos.le])
  have hs_lo := affine_barrier_solid_nonneg (a := M.meltingTemp) (b := 0) (c := -1)
    M.solidDiffusivity_pos hJ hsol.interface_continuousOn hs_lt
    hsol.solid_continuousOn hsol.solid_diff_space_interior hsol.solid_diff2_space_interior
    hsol.solid_diff_time_interior hsol.solid_heat_eq hs_dwL
    (fun x hx ↦ by
      rw [hsol.interface_init] at hx; rw [hsol.solid_init x hx]; linarith [(hTs₀ x hx).1])
    (fun t ht ↦ by rw [hsol.solid_interface t ht]; linarith)
    (fun t ht ↦ by
      rw [hsol.solid_right_neumann t ht, neg_div]
      linarith [div_nonneg (hqf t ht).1 hks_pos.le])
  have hs_hi := affine_barrier_solid_nonneg (a := TsBar - M.meltingTemp)
    (b := qfBar / M.solidConductivity) (c := 1)
    M.solidDiffusivity_pos hJ hsol.interface_continuousOn hs_lt
    hsol.solid_continuousOn hsol.solid_diff_space_interior hsol.solid_diff2_space_interior
    hsol.solid_diff_time_interior hsol.solid_heat_eq hs_dwL
    (fun x hx ↦ by
      rw [hsol.interface_init] at hx; rw [hsol.solid_init x hx]
      linarith [(hTs₀ x hx).2,
        mul_nonneg (div_nonneg hqfBar hks_pos.le) (hsol.s₀_mem_Ioo.1.le.trans hx.1)])
    (fun t ht ↦ by
      rw [hsol.solid_interface t ht]
      linarith [mul_nonneg (div_nonneg hqfBar hks_pos.le) (hs_pos t ht.le).le])
    (fun t ht ↦ by
      rw [hsol.solid_right_neumann t ht, neg_div]
      linarith [div_le_div_of_nonneg_right (hqf t ht).2 hks_pos.le])
  exact fun t ht ↦ ⟨fun x hx ↦ ⟨by linarith [hl_lo t ht x hx], by linarith [hl_hi t ht x hx]⟩,
    fun x hx ↦ ⟨by linarith [hs_lo t ht x hx], by linarith [hs_hi t ht x hx]⟩⟩

end BarrierCorollaries

/-! ### 5. Hypothesis-Sharpness Counterexample for the Neumann Sign -/

section SharpnessCounterexample

/-- Smooth heat-equation polynomial
`u(x, t) = (1 - x) * (1 - (1 / 2) * (1 - x)^2 - 3 * α * t)` demonstrating sharpness of the left
Neumann sign hypothesis `u_x(0, t) ≤ 0` in the moving-boundary parabolic minimum principle. -/
noncomputable def neumannSignCounterexample (α x t : ℝ) : ℝ :=
  (1 - x) * (1 - (1 / 2 : ℝ) * (1 - x) ^ 2 - 3 * α * t)

theorem neumannSignCounterexample_def (α : ℝ) :
    neumannSignCounterexample α =
      fun x t ↦ (1 - x) * (1 - (1 / 2 : ℝ) * (1 - x) ^ 2 - 3 * α * t) := rfl

@[simp, grind =]
theorem neumannSignCounterexample_apply (α x t : ℝ) :
    neumannSignCounterexample α x t =
      (1 - x) * (1 - (1 / 2 : ℝ) * (1 - x) ^ 2 - 3 * α * t) := rfl

private lemma hasDerivAt_neumannSignCounterexample_space (α x t : ℝ) :
    HasDerivAt (fun y ↦ neumannSignCounterexample α y t)
      (-1 + (3 / 2 : ℝ) * (1 - x) ^ 2 + 3 * α * t) x := by
  have h1x : HasDerivAt (fun y ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hin : HasDerivAt (fun y ↦ 1 - (1 / 2 : ℝ) * (1 - y) ^ 2 - 3 * α * t) (1 - x) x := by
    convert (((h1x.pow 2).const_mul (1 / 2 : ℝ)).const_sub 1).sub_const (3 * α * t) using 1
    ring
  change HasDerivAt (fun y ↦ (1 - y) * (1 - (1 / 2 : ℝ) * (1 - y) ^ 2 - 3 * α * t)) _ x
  convert h1x.mul hin using 1; ring

private lemma hasDerivAt_neumannSignCounterexample_space2 (α x t : ℝ) :
    HasDerivAt (deriv (fun y ↦ neumannSignCounterexample α y t)) (-3 * (1 - x)) x := by
  have heq : deriv (fun y ↦ neumannSignCounterexample α y t) =
      fun y ↦ -1 + (3 / 2 : ℝ) * (1 - y) ^ 2 + 3 * α * t :=
    funext fun y ↦ (hasDerivAt_neumannSignCounterexample_space α y t).deriv
  rw [heq]
  have h1x : HasDerivAt (fun y ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  convert (((h1x.pow 2).const_mul (3 / 2 : ℝ)).const_add (-1)).add_const (3 * α * t) using 1
  ring

private lemma hasDerivAt_neumannSignCounterexample_time (α x t : ℝ) :
    HasDerivAt (fun r ↦ neumannSignCounterexample α x r) (-3 * α * (1 - x)) t := by
  have hin : HasDerivAt (fun r ↦ 1 - (1 / 2 : ℝ) * (1 - x) ^ 2 - 3 * α * r) (-3 * α) t := by
    convert ((hasDerivAt_id' t).const_mul (3 * α)).const_sub
      (1 - (1 / 2 : ℝ) * (1 - x) ^ 2) using 1
    ring
  change HasDerivAt (fun r ↦ (1 - x) * (1 - (1 / 2 : ℝ) * (1 - x) ^ 2 - 3 * α * r)) _ t
  convert hin.const_mul (1 - x) using 1; ring

/-- Sharpness of the left Neumann sign hypothesis `u_x(0, t) ≤ 0`: for every `α > 0`, on the
constant unit interface `s(t) = 1` over `[0, 1 / (3 * α)]`, the smooth heat polynomial
`u := neumannSignCounterexample α` satisfies `u(x, 0) ≥ (1 / 2) * (1 - x) ≥ 0` on `[0, 1]`,
`u(1, t) = 0` for all `t`, and `u_t = α * u_{xx}` everywhere, violates only `u_x(0, t) ≤ 0`
(`derivWithin (u · t) [0, 1] 0 = 1 / 2 + 3 * α * t > 0` for `t ≥ 0`), and becomes strictly
negative at `(0, 1 / (3 * α))` with value `-1 / 2 < 0`. -/
theorem neumann_sign_sharpness_counterexample {α : ℝ} (hα : 0 < α) :
    Continuous (Function.uncurry (neumannSignCounterexample α)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) * (1 - x) ≤ neumannSignCounterexample α x 0 ∧
          0 ≤ neumannSignCounterexample α x 0) ∧
      (∀ t : ℝ, neumannSignCounterexample α 1 t = 0) ∧
      (∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ neumannSignCounterexample α y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ neumannSignCounterexample α y t)) x ∧
          DifferentiableAt ℝ (fun r ↦ neumannSignCounterexample α x r) t ∧
          deriv (fun r ↦ neumannSignCounterexample α x r) t =
            α * deriv (deriv (fun y ↦ neumannSignCounterexample α y t)) x) ∧
      (∀ t : ℝ,
        DifferentiableWithinAt ℝ (fun y ↦ neumannSignCounterexample α y t) (Icc 0 1) 0 ∧
          derivWithin (fun y ↦ neumannSignCounterexample α y t) (Icc 0 1) 0 =
            1 / 2 + 3 * α * t) ∧
      (∀ t ≥ 0, 0 < derivWithin (fun y ↦ neumannSignCounterexample α y t) (Icc 0 1) 0) ∧
      neumannSignCounterexample α 0 (1 / (3 * α)) = -1 / 2 ∧
      neumannSignCounterexample α 0 (1 / (3 * α)) < 0 := by
  have hdw0 : ∀ t : ℝ,
      DifferentiableWithinAt ℝ (fun y ↦ neumannSignCounterexample α y t) (Icc 0 1) 0 ∧
        derivWithin (fun y ↦ neumannSignCounterexample α y t) (Icc 0 1) 0 =
          1 / 2 + 3 * α * t := fun t ↦ by
    have hd := (hasDerivAt_neumannSignCounterexample_space α 0 t).hasDerivWithinAt (s := Icc 0 1)
    refine ⟨hd.differentiableWithinAt, ?_⟩
    rw [hd.derivWithin (uniqueDiffOn_Icc one_pos 0 (left_mem_Icc.mpr zero_le_one))]; ring
  have hval : neumannSignCounterexample α 0 (1 / (3 * α)) = -1 / 2 := by
    rw [neumannSignCounterexample_apply]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, hdw0, ?_, hval, by linarith [hval]⟩
  · have hc : Continuous fun p : ℝ × ℝ ↦
        (1 - p.1) * (1 - (1 / 2 : ℝ) * (1 - p.1) ^ 2 - 3 * α * p.2) := by fun_prop
    exact hc.congr fun p ↦ (neumannSignCounterexample_apply α p.1 p.2).symm
  · intro x hx
    rw [neumannSignCounterexample_apply]
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h2 : 0 ≤ x * (2 - x) := mul_nonneg hx.1 (by linarith [hx.2])
    have hdiff : (1 - x) * (1 - (1 / 2 : ℝ) * (1 - x) ^ 2 - 3 * α * 0) -
        (1 / 2 : ℝ) * (1 - x) = (1 / 2 : ℝ) * (1 - x) * (x * (2 - x)) := by ring
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 - x) * (x * (2 - x)) := by positivity
    exact ⟨by linarith, by linarith⟩
  · exact fun t ↦ by simp only [neumannSignCounterexample_apply, sub_self, zero_mul]
  · intro x t
    refine ⟨(hasDerivAt_neumannSignCounterexample_space α x t).differentiableAt,
      (hasDerivAt_neumannSignCounterexample_space2 α x t).differentiableAt,
      (hasDerivAt_neumannSignCounterexample_time α x t).differentiableAt, ?_⟩
    rw [(hasDerivAt_neumannSignCounterexample_time α x t).deriv,
      (hasDerivAt_neumannSignCounterexample_space2 α x t).deriv]
    ring
  · intro t ht
    rw [(hdw0 t).2]
    nlinarith

end SharpnessCounterexample

end StefanProblem
