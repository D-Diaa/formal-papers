module

public import PaperLib.Probability.BrownianMotion.MovingBoundary.BoundaryVanishing

import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Moving-Boundary Parabolic Uniqueness and Probabilistic Identification

This module establishes the moving-domain parabolic maximum and comparison principles on
`{(t, x) | 0 < t ≤ T ∧ x ≤ F t}` and identifies classical solutions of the moving-boundary heat
problem with `ProbabilityTheory.movingBoundaryKilledDensity`:

1. **Moving-domain parabolic maximum and comparison principles**:
   shifting spatial coordinates `y = x - F t` reduces `∂_t u ≤ (1 / 2) ∂_{xx} u` on
   `{t ∈ [t₀, T], F t - R ≤ x ≤ F t}` to a fixed-cylinder subsolution problem, yielding
   `le_of_movingBoundary_heat_subsolution_Icc`, `le_of_movingBoundary_heat_subsolution`, and
   `eqOn_of_movingBoundary_heat_eq`.
2. **Master probabilistic identification**:
   `eq_movingBoundaryKilledDensity_of_heat_eq` identifies any classical solution of the 1D heat
   equation with zero boundary value on `x = F t`, uniform far-field decay, and `t ↓ 0`
   convergence to `brownianHeatKernel t (x - x₀)` with `movingBoundaryKilledDensity x₀ F W P`.

## Main declarations

* `ProbabilityTheory.le_of_movingBoundary_heat_subsolution_Icc`,
  `ProbabilityTheory.le_of_movingBoundary_heat_subsolution`,
  `ProbabilityTheory.eqOn_of_movingBoundary_heat_eq`.
* `ProbabilityTheory.eq_movingBoundaryKilledDensity_of_heat_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Moving-Domain Parabolic Maximum and Comparison Principles -/

section MovingDomainMaximumPrinciple

/-- **Finite-cylinder moving-boundary parabolic subsolution principle**: if `u` is continuous on
`{(t, x) | t ∈ [t₀, T], F t - R ≤ x ≤ F t}`, jointly differentiable and spatially `C²` on the
open region `{t ∈ (t₀, T), F t - R < x < F t}` with `∂_t u ≤ (1 / 2) ∂_{xx} u`, and `u ≤ m`
on the initial slice `t = t₀` and lateral boundaries `x = F t - R`, `x = F t`, then `u ≤ m` on
the entire closed moving cylinder. -/
theorem le_of_movingBoundary_heat_subsolution_Icc {F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t₀ T R m : ℝ} (ht₀T : t₀ < T) (hR : 0 < R)
    (hF_cont : ContinuousOn F (Icc t₀ T))
    (hF_diff : ∀ t ∈ Ioo t₀ T, DifferentiableAt ℝ F t)
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ T ∧ p.2 ∈ Icc (F p.1 - R) (F p.1)})
    (hu_diff : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ioo (F t - R) (F t),
      DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hu_space : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ioo (F t - R) (F t), ContDiffAt ℝ 2 (u t) x)
    (hu_sub : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ioo (F t - R) (F t),
      deriv (fun s ↦ u s x) t ≤ (1 / 2 : ℝ) * deriv (deriv (u t)) x)
    (hinit : ∀ x ∈ Icc (F t₀ - R) (F t₀), u t₀ x ≤ m)
    (hleft : ∀ t ∈ Icc t₀ T, u t (F t - R) ≤ m)
    (hright : ∀ t ∈ Icc t₀ T, u t (F t) ≤ m) :
    ∀ t ∈ Icc t₀ T, ∀ x ∈ Icc (F t - R) (F t), u t x ≤ m := by
  let L : ℝ := T - t₀
  have hL : 0 < L := sub_pos.mpr ht₀T
  let v : ℝ → ℝ → ℝ := fun s y ↦ u (t₀ + s) (F (t₀ + s) + y)
  let K : Set ℝ := Icc (-R) 0
  have hK : IsCompact K := isCompact_Icc
  have hmap_mem : ∀ s ∈ Icc 0 L, ∀ y ∈ K,
      (t₀ + s, F (t₀ + s) + y) ∈
        {p : ℝ × ℝ | p.1 ∈ Icc t₀ T ∧ p.2 ∈ Icc (F p.1 - R) (F p.1)} := by
    intro s hs y hy
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 L ×ˢ K) := by
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (t₀ + p.1, F (t₀ + p.1) + p.2)
    have hΦ_1 : ContinuousOn (fun p : ℝ × ℝ ↦ t₀ + p.1) (Icc 0 L ×ˢ K) :=
      continuousOn_const.add continuousOn_fst
    have hΦ_F : ContinuousOn (fun p : ℝ × ℝ ↦ F (t₀ + p.1)) (Icc 0 L ×ˢ K) :=
      hF_cont.comp hΦ_1 fun p hp ↦ ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hΦ_cont : ContinuousOn Φ (Icc 0 L ×ˢ K) := hΦ_1.prodMk (hΦ_F.add continuousOn_snd)
    exact hu_cont.comp hΦ_cont fun p hp ↦ hmap_mem p.1 hp.1 p.2 hp.2
  have hv_diff : ∀ ⦃s⦄, s ∈ Ioo 0 L → ∀ ⦃y⦄, y ∈ interior K →
      DifferentiableAt ℝ (fun r ↦ v r y) s := by
    intro s hs y hy
    rw [interior_Icc] at hy
    have hts : t₀ + s ∈ Ioo t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hxs : F (t₀ + s) + y ∈ Ioo (F (t₀ + s) - R) (F (t₀ + s)) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hγ : DifferentiableAt ℝ (fun r ↦ (t₀ + r, F (t₀ + r) + y)) s :=
      (differentiableAt_id.const_add t₀).prodMk
        (((hF_diff (t₀ + s) hts).comp s (differentiableAt_id.const_add t₀)).add_const y)
    exact (hu_diff (t₀ + s) hts (F (t₀ + s) + y) hxs).comp s hγ
  have hv_loc : ∀ ⦃s⦄, s ∈ Ioo 0 L → ∀ ⦃y⦄, y ∈ interior K →
      IsLocalMax (v s) y → m < v s y → deriv (fun r ↦ v r y) s ≤ 0 := by
    intro s hs y hy hmax _
    rw [interior_Icc] at hy
    let t : ℝ := t₀ + s
    let x : ℝ := F t + y
    have hts : t ∈ Ioo t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hxs : x ∈ Ioo (F t - R) (F t) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hmax_u : IsLocalMax (u t) x := by
      rw [IsLocalMax, IsMaxFilter]
      have hsub : ∀ᶠ z in 𝓝 y, u t (F t + z) ≤ u t (F t + y) := hmax
      have htend : Tendsto (fun w : ℝ ↦ w - F t) (𝓝 x) (𝓝 y) := by
        have hc : Continuous (fun w : ℝ ↦ w - F t) := continuous_id.sub continuous_const
        simpa [x] using hc.tendsto x
      filter_upwards [htend.eventually hsub] with w hw
      simpa [x, add_sub_cancel] using hw
    have hu_fd := (hu_diff t hts x hxs).hasFDerivAt
    have hdx0 : fderiv ℝ (Function.uncurry u) (t, x) (0, 1) = 0 := by
      have hu_slice : HasDerivAt (u t) (fderiv ℝ (Function.uncurry u) (t, x) (0, 1)) x := by
        have h1 : HasDerivAt (fun w ↦ (t, w)) (0, 1) x :=
          (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
        exact hu_fd.comp_hasDerivAt x h1
      rw [← hu_slice.deriv]
      exact hmax_u.deriv_eq_zero
    have hdt : HasDerivAt (fun r ↦ u r x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
      have h1 : HasDerivAt (fun r ↦ (r, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact hu_fd.comp_hasDerivAt t h1
    have hFt : HasDerivAt F (deriv F t) t := (hF_diff t hts).hasDerivAt
    have hγ : HasDerivAt (fun r ↦ (t₀ + r, F (t₀ + r) + y)) (1, deriv F t) s := by
      have ht_d : HasDerivAt (fun r ↦ t₀ + r) 1 s := (hasDerivAt_id s).const_add t₀
      have hx_d : HasDerivAt (fun r ↦ F (t₀ + r) + y) (deriv F t) s :=
        ((hFt.comp s ht_d).congr_deriv (mul_one _)).add_const y
      exact ht_d.prodMk hx_d
    have hv_d := hu_fd.comp_hasDerivAt s hγ
    have hlin : fderiv ℝ (Function.uncurry u) (t, x) (1, deriv F t) =
        fderiv ℝ (Function.uncurry u) (t, x) (1, 0) +
          deriv F t • fderiv ℝ (Function.uncurry u) (t, x) (0, 1) := by
      rw [← map_smul, ← map_add]
      congr 1
      ext <;> simp
    change deriv (Function.uncurry u ∘ fun r ↦ (t₀ + r, F (t₀ + r) + y)) s ≤ 0
    rw [hv_d.deriv, hlin, hdx0, smul_zero, add_zero, ← hdt.deriv]
    have hlap : Δ (u t) x ≤ 0 :=
      TauCeti.laplacian_nonpos_of_isLocalMax (hu_space t hts x hxs) hmax_u
    have hlap_eq : Δ (u t) x = deriv (deriv (u t)) x := by
      rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hlap_eq] at hlap
    exact (hu_sub t hts x hxs).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlap)
  have hv_init : ∀ ⦃y⦄, y ∈ K → v 0 y ≤ m := fun y hy ↦ by
    dsimp only [v]
    rw [add_zero]
    exact hinit _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hv_lat : ∀ ⦃s⦄, s ∈ Icc 0 L → ∀ ⦃y⦄, y ∈ frontier K → v s y ≤ m := by
    intro s hs y hy
    rw [frontier_Icc (by linarith : -R ≤ 0)] at hy
    rcases hy with rfl | rfl
    · dsimp only [v]; rw [← sub_eq_add_neg]; exact hleft _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · dsimp only [v]; rw [add_zero]; exact hright _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmax_v := TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary hK hv_cont
    hv_diff hv_loc hv_init hv_lat
  intro t ht x hx
  have hs : t - t₀ ∈ Icc 0 L := ⟨sub_nonneg.mpr ht.1, by dsimp [L]; linarith [ht.2]⟩
  have hy : x - F t ∈ K := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hv_val : v (t - t₀) (x - F t) = u t x := by
    dsimp only [v]; rw [add_sub_cancel, add_sub_cancel]
  exact hv_val ▸ hmax_v hs hy

/-- **Global moving-domain parabolic subsolution principle** on `{(t, x) | 0 < t ≤ T ∧ x ≤ F t}`:
if `u` solves `∂_t u ≤ (1 / 2) ∂_{xx} u` on `{0 < t < T ∧ x < F t}`, `u t (F t) ≤ 0` on
`0 < t ≤ T`, `u t (F t - R)` becomes arbitrarily small uniformly on `[t₀, T]` as `R → ∞`, and
`u t x` becomes arbitrarily small uniformly on `x ≤ F t` as `t ↓ 0`, then `u ≤ 0` everywhere on
`0 < t ≤ T, x ≤ F t`. -/
theorem le_of_movingBoundary_heat_subsolution {F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hF_cont : ContinuousOn F (Icc 0 T))
    (hF_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t)
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1})
    (hu_diff : ∀ t ∈ Ioo 0 T, ∀ x < F t, DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hu_space : ∀ t ∈ Ioo 0 T, ∀ x < F t, ContDiffAt ℝ 2 (u t) x)
    (hu_sub : ∀ t ∈ Ioo 0 T, ∀ x < F t,
      deriv (fun s ↦ u s x) t ≤ (1 / 2 : ℝ) * deriv (deriv (u t)) x)
    (hright : ∀ t ∈ Ioc 0 T, u t (F t) ≤ 0)
    (hneg_inf : ∀ t₀ ∈ Ioo 0 T, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Icc t₀ T,
      u t (F t - R) ≤ ε)
    (hinit : ∀ ε > 0, ∃ t₁ ∈ Ioo 0 T, ∀ t ∈ Ioc 0 t₁, ∀ x ≤ F t, u t x ≤ ε) :
    ∀ t ∈ Ioc 0 T, ∀ x ≤ F t, u t x ≤ 0 := by
  intro t ht x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨t₁, ht₁, ht₁_bd⟩ := hinit ε hε
  rcases le_or_gt t t₁ with hle | hlt
  · exact ht₁_bd t ⟨ht.1, hle⟩ x hx
  · obtain ⟨R₀, hR₀⟩ := hneg_inf t₁ ht₁ ε hε
    let R : ℝ := max (max R₀ (F t - x)) 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hR_ge : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hx_mem : x ∈ Icc (F t - R) (F t) :=
      ⟨by have : F t - x ≤ R := le_trans (le_max_right _ _) (le_max_left _ _); linarith, hx⟩
    have hsub_dom : {p : ℝ × ℝ | p.1 ∈ Icc t₁ T ∧ p.2 ∈ Icc (F p.1 - R) (F p.1)} ⊆
        {p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1} := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact ⟨⟨lt_of_lt_of_le ht₁.1 hs.1, hs.2⟩, hy.2⟩
    refine le_of_movingBoundary_heat_subsolution_Icc (ht₀T := lt_of_lt_of_le hlt ht.2)
      hR_pos (hF_cont.mono (Icc_subset_Icc_left ht₁.1.le))
      (fun s hs ↦ hF_diff s ⟨lt_of_lt_of_le ht₁.1 hs.1.le, hs.2⟩)
      (hu_cont.mono hsub_dom)
      (fun s hs y hy ↦ hu_diff s ⟨lt_of_lt_of_le ht₁.1 hs.1.le, hs.2⟩ y hy.2)
      (fun s hs y hy ↦ hu_space s ⟨lt_of_lt_of_le ht₁.1 hs.1.le, hs.2⟩ y hy.2)
      (fun s hs y hy ↦ hu_sub s ⟨lt_of_lt_of_le ht₁.1 hs.1.le, hs.2⟩ y hy.2)
      (fun y hy ↦ ht₁_bd t₁ ⟨ht₁.1, le_rfl⟩ y hy.2)
      (fun s hs ↦ hR₀ R hR_ge s hs)
      (fun s hs ↦ (hright s ⟨lt_of_lt_of_le ht₁.1 hs.1, hs.2⟩).trans hε.le)
      t ⟨hlt.le, ht.2⟩ x hx_mem

/-- **Moving-domain parabolic uniqueness theorem** on `{(t, x) | 0 < t ≤ T ∧ x ≤ F t}`:
two solutions of the 1D heat equation `∂_t u = (1 / 2) ∂_{xx} u` on `{0 < t < T ∧ x < F t}`
that agree on the moving boundary `x = F t`, vanish uniformly relative to each other as
`x → -∞` on `[t₀, T]` (`0 < t₀ < T`), and satisfy `sup_{x ≤ F t} |u t x - v t x| → 0` as
`t ↓ 0` coincide everywhere on `0 < t ≤ T, x ≤ F t`. -/
theorem eqOn_of_movingBoundary_heat_eq {F : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hF_cont : ContinuousOn F (Icc 0 T))
    (hF_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t)
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1})
    (hv_cont : ContinuousOn (Function.uncurry v)
      {p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1})
    (hu_diff : ∀ t ∈ Ioo 0 T, ∀ x < F t, DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hv_diff : ∀ t ∈ Ioo 0 T, ∀ x < F t, DifferentiableAt ℝ (Function.uncurry v) (t, x))
    (hu_space : ∀ t ∈ Ioo 0 T, ∀ x < F t, ContDiffAt ℝ 2 (u t) x)
    (hv_space : ∀ t ∈ Ioo 0 T, ∀ x < F t, ContDiffAt ℝ 2 (v t) x)
    (hu_heat : ∀ t ∈ Ioo 0 T, ∀ x < F t,
      deriv (fun s ↦ u s x) t = (1 / 2 : ℝ) * deriv (deriv (u t)) x)
    (hv_heat : ∀ t ∈ Ioo 0 T, ∀ x < F t,
      deriv (fun s ↦ v s x) t = (1 / 2 : ℝ) * deriv (deriv (v t)) x)
    (hright : ∀ t ∈ Ioc 0 T, u t (F t) = v t (F t))
    (hneg_inf : ∀ t₀ ∈ Ioo 0 T, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Icc t₀ T,
      |u t (F t - R) - v t (F t - R)| ≤ ε)
    (hinit : ∀ ε > 0, ∃ t₁ ∈ Ioo 0 T, ∀ t ∈ Ioc 0 t₁, ∀ x ≤ F t, |u t x - v t x| ≤ ε) :
    ∀ t ∈ Ioc 0 T, ∀ x ≤ F t, u t x = v t x := by
  have hle : ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry u₁) {p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1} →
      ContinuousOn (Function.uncurry u₂) {p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1} →
      (∀ t ∈ Ioo 0 T, ∀ x < F t, DifferentiableAt ℝ (Function.uncurry u₁) (t, x)) →
      (∀ t ∈ Ioo 0 T, ∀ x < F t, DifferentiableAt ℝ (Function.uncurry u₂) (t, x)) →
      (∀ t ∈ Ioo 0 T, ∀ x < F t, ContDiffAt ℝ 2 (u₁ t) x) →
      (∀ t ∈ Ioo 0 T, ∀ x < F t, ContDiffAt ℝ 2 (u₂ t) x) →
      (∀ t ∈ Ioo 0 T, ∀ x < F t,
        deriv (fun s ↦ u₁ s x) t = (1 / 2 : ℝ) * deriv (deriv (u₁ t)) x) →
      (∀ t ∈ Ioo 0 T, ∀ x < F t,
        deriv (fun s ↦ u₂ s x) t = (1 / 2 : ℝ) * deriv (deriv (u₂ t)) x) →
      (∀ t ∈ Ioc 0 T, u₁ t (F t) = u₂ t (F t)) →
      (∀ t₀ ∈ Ioo 0 T, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Icc t₀ T,
        u₁ t (F t - R) - u₂ t (F t - R) ≤ ε) →
      (∀ ε > 0, ∃ t₁ ∈ Ioo 0 T, ∀ t ∈ Ioc 0 t₁, ∀ x ≤ F t, u₁ t x - u₂ t x ≤ ε) →
      ∀ t ∈ Ioc 0 T, ∀ x ≤ F t, u₁ t x ≤ u₂ t x := by
    intro u₁ u₂ hc₁ hc₂ hd₁ hd₂ hs₁ hs₂ hh₁ hh₂ hr hni hi t ht x hx
    let w : ℝ → ℝ → ℝ := fun s y ↦ u₁ s y - u₂ s y
    have hw_cont : ContinuousOn (Function.uncurry w)
        {p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1} := hc₁.sub hc₂
    have hw_diff : ∀ s ∈ Ioo 0 T, ∀ y < F s, DifferentiableAt ℝ (Function.uncurry w) (s, y) :=
      fun s hs y hy ↦ (hd₁ s hs y hy).sub (hd₂ s hs y hy)
    have hw_sub : ∀ s ∈ Ioo 0 T, ∀ y < F s,
        deriv (fun r ↦ w r y) s ≤ (1 / 2 : ℝ) * deriv (deriv (w s)) y := by
      intro s hs y hy
      have hγ : HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      have hdt₁ : DifferentiableAt ℝ (fun r ↦ u₁ r y) s := by
        change DifferentiableAt ℝ (Function.uncurry u₁ ∘ fun r : ℝ ↦ (r, y)) s
        exact ((hd₁ s hs y hy).hasFDerivAt.comp_hasDerivAt s hγ).differentiableAt
      have hdt₂ : DifferentiableAt ℝ (fun r ↦ u₂ r y) s := by
        change DifferentiableAt ℝ (Function.uncurry u₂ ∘ fun r : ℝ ↦ (r, y)) s
        exact ((hd₂ s hs y hy).hasFDerivAt.comp_hasDerivAt s hγ).differentiableAt
      have hdx1_eq : deriv (u₁ s - u₂ s) =ᶠ[𝓝 y] (deriv (u₁ s) - deriv (u₂ s)) := by
        filter_upwards [(hs₁ s hs y hy).eventually (by norm_num),
          (hs₂ s hs y hy).eventually (by norm_num)] with z hz₁ hz₂
        exact deriv_sub (hz₁.differentiableAt (by norm_num)) (hz₂.differentiableAt (by norm_num))
      have hdd₁ : DifferentiableAt ℝ (deriv (u₁ s)) y := by
        obtain ⟨f', ⟨U, hU, hf'U⟩, hf'_cd⟩ :=
          (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp (hs₁ s hs y hy)
        have hclm : DifferentiableAt ℝ (fun z ↦ f' z 1) y :=
          (hf'_cd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
        exact hclm.congr_of_eventuallyEq (Filter.eventually_of_mem hU fun z hz ↦
          (hf'U z hz).hasDerivAt.deriv)
      have hdd₂ : DifferentiableAt ℝ (deriv (u₂ s)) y := by
        obtain ⟨f', ⟨U, hU, hf'U⟩, hf'_cd⟩ :=
          (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp (hs₂ s hs y hy)
        have hclm : DifferentiableAt ℝ (fun z ↦ f' z 1) y :=
          (hf'_cd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
        exact hclm.congr_of_eventuallyEq (Filter.eventually_of_mem hU fun z hz ↦
          (hf'U z hz).hasDerivAt.deriv)
      have hw_eq_t : deriv (fun r ↦ w r y) s =
          deriv (fun r ↦ u₁ r y) s - deriv (fun r ↦ u₂ r y) s :=
        deriv_fun_sub hdt₁ hdt₂
      have hw_eq_x : deriv (deriv (w s)) y =
          deriv (deriv (u₁ s)) y - deriv (deriv (u₂ s)) y := by
        change deriv (deriv (u₁ s - u₂ s)) y = _
        rw [hdx1_eq.deriv_eq, deriv_sub hdd₁ hdd₂]
      rw [hw_eq_t, hw_eq_x, hh₁ s hs y hy, hh₂ s hs y hy]
      linarith
    have hw_le := le_of_movingBoundary_heat_subsolution hF_cont hF_diff hw_cont hw_diff
      (fun s hs y hy ↦ (hs₁ s hs y hy).sub (hs₂ s hs y hy)) hw_sub
      (fun s hs ↦ sub_nonpos.mpr (hr s hs).le) hni hi t ht x hx
    exact sub_nonpos.mp hw_le
  intro t ht x hx
  apply le_antisymm
  · exact hle hu_cont hv_cont hu_diff hv_diff hu_space hv_space hu_heat hv_heat hright
      (fun t₀ ht₀ ε hε ↦ by
        obtain ⟨R₀, hR₀⟩ := hneg_inf t₀ ht₀ ε hε
        exact ⟨R₀, fun R hR s hs ↦ (le_abs_self _).trans (hR₀ R hR s hs)⟩)
      (fun ε hε ↦ by
        obtain ⟨t₁, ht₁, hbd⟩ := hinit ε hε
        exact ⟨t₁, ht₁, fun s hs y hy ↦ (le_abs_self _).trans (hbd s hs y hy)⟩)
      t ht x hx
  · exact hle hv_cont hu_cont hv_diff hu_diff hv_space hu_space hv_heat hu_heat
      (fun s hs ↦ (hright s hs).symm)
      (fun t₀ ht₀ ε hε ↦ by
        obtain ⟨R₀, hR₀⟩ := hneg_inf t₀ ht₀ ε hε
        exact ⟨R₀, fun R hR s hs ↦ by
          have h := hR₀ R hR s hs
          rw [abs_sub_comm] at h
          exact (le_abs_self _).trans h⟩)
      (fun ε hε ↦ by
        obtain ⟨t₁, ht₁, hbd⟩ := hinit ε hε
        exact ⟨t₁, ht₁, fun s hs y hy ↦ by
          have h := hbd s hs y hy
          rw [abs_sub_comm] at h
          exact (le_abs_self _).trans h⟩)
      t ht x hx

end MovingDomainMaximumPrinciple

/-! ### 2. Master Probabilistic Identification -/

section Identification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Master probabilistic identification of moving-boundary heat solutions**: if `u` is jointly
continuous on `{p : ℝ × ℝ | p.1 ∈ Ioc 0 T ∧ p.2 ≤ F p.1}`, solves `∂_t u = (1 / 2) ∂_{xx} u` on
`{0 < t < T ∧ x < F t}`, vanishes along `x = F t`, decays uniformly to `0` as `x → -∞` on each
`[t₀, T]` (`t₀ ∈ Ioo 0 T`), and satisfies
`sup_{x ≤ F t} |u t x - brownianHeatKernel t (x - x₀)| → 0`
as `t ↓ 0`, then `u t x = movingBoundaryKilledDensity x₀ F W P t x` for all `t ∈ Ioc 0 T` and
`x < F t`. -/
theorem eq_movingBoundaryKilledDensity_of_heat_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {T : ℝ} {K : ℝ≥0} (hT : 0 < T) (hF_lip : LipschitzOnWith K F (Set.Icc 0 T))
    (hF_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ F t) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1})
    (hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hu_space : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, ContDiffAt ℝ 2 (u t) x)
    (hu_heat : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      deriv (fun s ↦ u s x) t = (1 / 2 : ℝ) * deriv (deriv (u t)) x)
    (hright : ∀ t ∈ Set.Ioc (0 : ℝ) T, u t (F t) = 0)
    (hneg_inf : ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Set.Icc t₀ T,
      |u t (F t - R)| ≤ ε)
    (hinit : ∀ ε > 0, ∃ t₁ ∈ Set.Ioo (0 : ℝ) T, ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ x ≤ F t,
      |u t x - brownianHeatKernel t (x - x₀)| ≤ ε) :
    ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x < F t,
      u t x = movingBoundaryKilledDensity x₀ F W P t x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let v : ℝ → ℝ → ℝ :=
    fun t x ↦ if x < F t then movingBoundaryKilledDensity x₀ F W P t x else 0
  have hv_cont : ContinuousOn (Function.uncurry v)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1} :=
    continuousOn_movingBoundaryKilledDensity_ext hW hcont h0 hF hx₀ hT hF_lip
  have hU_open : IsOpen {p : ℝ × ℝ | p.2 < F p.1} :=
    isOpen_lt continuous_snd (hF.comp continuous_fst)
  have hv_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      DifferentiableAt ℝ (Function.uncurry v) (t, x) := by
    intro t ht x hx
    have hfd :=
      (hasFDerivAt_movingBoundaryKilledDensity hW (x₀ := x₀) hF ht.1 hx).differentiableAt
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hx] with q hq
    dsimp only [v, Function.uncurry]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hq)
  have hv_space : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t, ContDiffAt ℝ 2 (v t) x := by
    intro t ht x hx
    have hcd := contDiffAt_movingBoundaryKilledDensity_space hW (x₀ := x₀) hF ht.1 hx
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    dsimp only [v]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.mem_Iio.mp hy))
  have hv_heat : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x < F t,
      deriv (fun s ↦ v s x) t = (1 / 2 : ℝ) * deriv (deriv (v t)) x := by
    intro t ht x hx
    have ht_ev : (fun s ↦ v s x) =ᶠ[𝓝 t] fun s ↦ movingBoundaryKilledDensity x₀ F W P s x := by
      filter_upwards [(isOpen_lt continuous_const hF).mem_nhds hx] with s hs
      dsimp only [v]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)
    have hx_ev : v t =ᶠ[𝓝 x] movingBoundaryKilledDensity x₀ F W P t := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      dsimp only [v]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.mem_Iio.mp hy))
    rw [ht_ev.deriv_eq, hx_ev.deriv.deriv_eq]
    exact movingBoundaryKilledDensity_heat_eq hW hF ht.1 hx
  have hv_right : ∀ t ∈ Set.Ioc (0 : ℝ) T, u t (F t) = v t (F t) := fun t ht ↦ by
    simp [v, hright t ht]
  have hv_neg_inf : ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Set.Icc t₀ T,
      |u t (F t - R) - v t (F t - R)| ≤ ε := by
    intro t₀ ht₀ ε hε
    obtain ⟨R₁, hR₁⟩ := hneg_inf t₀ ht₀ (ε / 2) (half_pos hε)
    obtain ⟨R₂, hR₂⟩ :=
      tendsto_movingBoundaryKilledDensity_far_left x₀ hF.continuousOn W P hT (ε / 2) (half_pos hε)
    refine ⟨max (max R₁ R₂) 1, fun R hR t ht ↦ ?_⟩
    have hR1 : R₁ ≤ R := le_trans (le_max_left R₁ R₂) (le_trans (le_max_left (max R₁ R₂) 1) hR)
    have hR2 : R₂ ≤ R := le_trans (le_max_right R₁ R₂) (le_trans (le_max_left (max R₁ R₂) 1) hR)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right (max R₁ R₂) 1) hR)
    have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) T := ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩
    have h_pk_nn : 0 ≤ movingBoundaryKilledDensity x₀ F W P t (F t - R) := by
      let tnn : ℝ≥0 := ⟨t, ht_Ioc.1.le⟩
      have htnn : 0 < tnn := (NNReal.coe_pos (r := tnn)).mp ht_Ioc.1
      exact movingBoundaryKilledDensity_nonneg hW hcont h0 hF hx₀ htnn (F t - R)
    have h_pk_bd := (hR₂ R hR2 t ht_Ioc).1
    have hv_val : v t (F t - R) = movingBoundaryKilledDensity x₀ F W P t (F t - R) := by
      simp [v, hR_pos]
    have htri := abs_sub_le (u t (F t - R)) 0 (v t (F t - R))
    rw [sub_zero, zero_sub, abs_neg, hv_val, abs_of_nonneg h_pk_nn] at htri
    rw [hv_val]
    exact htri.trans (add_le_add (hR₁ R hR1 t ht) h_pk_bd |>.trans_eq (add_halves ε))
  have hv_init : ∀ ε > 0, ∃ t₁ ∈ Set.Ioo (0 : ℝ) T, ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ x ≤ F t,
      |u t x - v t x| ≤ ε := by
    intro ε hε
    obtain ⟨t₁a, ht₁a, ha⟩ := hinit (ε / 2) (half_pos hε)
    obtain ⟨t₁b, ht₁b, C, hC_nn, hb⟩ :=
      tendsto_movingBoundaryKilledDensity_sub_brownianHeatKernel_zero hW hcont h0 hF hx₀
    let δ : ℝ := (F 0 - x₀) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨t₁c, ht₁c, hc⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := 0)) δ hδ
    let C' : ℝ := 8 / (Real.sqrt (2 * Real.pi) * δ ^ 4)
    have hC'_nn : 0 ≤ C' := by positivity
    let M : ℝ := max C C'
    have hM_nn : 0 ≤ M := le_trans hC_nn (le_max_left _ _)
    let t₁ : ℝ := min 1 (min t₁a (min t₁b (min (t₁c / 2) (min (ε / (2 * (M + 1))) (T / 2)))))
    have ht₁_pos : 0 < t₁ := lt_min one_pos (lt_min ht₁a.1 (lt_min ht₁b (lt_min (half_pos ht₁c)
      (lt_min (by positivity) (half_pos hT)))))
    have ht₁_lt : t₁ < T := ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))).trans_lt (half_lt_self hT)
    refine ⟨t₁, ⟨ht₁_pos, ht₁_lt⟩, fun t ht x hx ↦ ?_⟩
    have ht_le1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
    have ht_a : t ∈ Set.Ioc (0 : ℝ) t₁a :=
      ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have ht_b : t ∈ Set.Ioc (0 : ℝ) t₁b :=
      ⟨ht.1, ht.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have ht_c : t < t₁c := (ht.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))).trans_lt (half_lt_self ht₁c)
    have ht_eps : t ≤ ε / (2 * (M + 1)) := ht.2.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))))
    have hM_t : M * t ≤ ε / 2 := by
      calc M * t ≤ (M + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht.1.le
        _ ≤ (M + 1) * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left ht_eps (by positivity)
        _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
    have hv_G : |v t x - brownianHeatKernel t (x - x₀)| ≤ ε / 2 := by
      rcases lt_or_eq_of_le hx with hx_lt | rfl
      · have h_b := hb t ht_b x
        simp only [v, hx_lt, ↓reduceIte]
        exact h_b.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le).trans hM_t)
      · have hdist : dist t 0 < t₁c := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht_c
        have hF_diff0 : |F t - F 0| < δ := by simpa [Real.dist_eq] using hc hdist
        have hsep : δ ≤ F t - x₀ := by dsimp [δ] at *; linarith [(abs_lt.mp hF_diff0).1]
        have ht_pos : 0 < t := ht.1
        have hG_bd : brownianHeatKernel t (F t - x₀) ≤ C' * t := by
          rw [brownianHeatKernel_eq_of_pos ht_pos]
          let w : ℝ := (F t - x₀) ^ 2 / (2 * t)
          have hw : 0 < w := div_pos (pow_pos (hδ.trans_le hsep) 2) (mul_pos two_pos ht_pos)
          have hsum := Real.sum_le_exp_of_nonneg hw.le 3
          have hterm : w ^ 2 / 2 ≤ Real.exp w := by
            have hs := Finset.single_le_sum (f := fun i ↦ w ^ i / (Nat.factorial i : ℝ))
              (fun i _ ↦ div_nonneg (pow_nonneg hw.le i) (Nat.cast_nonneg _))
              (Finset.mem_range.mpr (by omega : 2 < 3))
            simpa [Nat.factorial] using hs.trans hsum
          have hexp : Real.exp (-(F t - x₀) ^ 2 / (2 * t)) ≤ 8 * t ^ 2 / δ ^ 4 := by
            rw [show -(F t - x₀) ^ 2 / (2 * t) = -w by dsimp [w]; ring, Real.exp_neg]
            have hle : (Real.exp w)⁻¹ ≤ 2 / w ^ 2 := by
              rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos w) (pow_pos hw 2), one_mul]
              linarith [(div_le_iff₀ two_pos).mp hterm]
            have hw2 : δ ^ 4 / (4 * t ^ 2) ≤ w ^ 2 := by
              have h1 : δ ^ 2 / (2 * t) ≤ w := div_le_div_of_nonneg_right
                (pow_le_pow_left₀ hδ.le hsep 2) (mul_pos two_pos ht_pos).le
              have h2 :=
                pow_le_pow_left₀ (div_nonneg (sq_nonneg δ) (mul_pos two_pos ht_pos).le) h1 2
              convert h2 using 1
              ring
            calc (Real.exp w)⁻¹ ≤ 2 / w ^ 2 := hle
              _ ≤ 2 / (δ ^ 4 / (4 * t ^ 2)) :=
                div_le_div_of_nonneg_left two_pos.le (div_pos (pow_pos hδ 4)
                  (mul_pos (by norm_num) (pow_pos ht_pos 2))) hw2
              _ = 8 * t ^ 2 / δ ^ 4 := by field_simp [hδ.ne', ht_pos.ne']; norm_num
          have hsqrt_t : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
            Real.sqrt_mul (by positivity) t
          have hrt_le : t ^ 2 / Real.sqrt t ≤ t := by
            have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
            have hrt_ge : t ≤ Real.sqrt t := by
              nth_rw 1 [← Real.sqrt_sq ht_pos.le]
              exact Real.sqrt_le_sqrt (by nlinarith [ht_pos, ht_le1])
            rw [div_le_iff₀ hrt_pos]
            nlinarith [ht_pos]
          rw [hsqrt_t]
          calc (Real.sqrt (2 * Real.pi) * Real.sqrt t)⁻¹ * Real.exp (-(F t - x₀) ^ 2 / (2 * t))
              ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt t)⁻¹ * (8 * t ^ 2 / δ ^ 4) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = (8 / (Real.sqrt (2 * Real.pi) * δ ^ 4)) * (t ^ 2 / Real.sqrt t) := by
                have hrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
                have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
                  (Real.sqrt_pos.mpr (by positivity)).ne'
                field_simp [hδ.ne', hrt_ne, hpi_ne]
            _ ≤ C' * t := mul_le_mul_of_nonneg_left hrt_le hC'_nn
        simp only [v, lt_irrefl, ↓reduceIte, zero_sub, abs_neg,
          abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact hG_bd.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1.le).trans hM_t)
    refine (abs_sub_le (u t x) (brownianHeatKernel t (x - x₀)) (v t x)).trans ?_
    rw [abs_sub_comm (brownianHeatKernel t (x - x₀)) (v t x)]
    exact (add_le_add (ha t ht_a x hx) hv_G).trans_eq (add_halves ε)
  have h_eq := eqOn_of_movingBoundary_heat_eq hF.continuousOn hF_diff hu_cont hv_cont
    hu_diff hv_diff hu_space hv_space hu_heat hv_heat hv_right hv_neg_inf hv_init
  intro t ht x hx
  simpa [v, hx] using h_eq t ht x hx.le

end Identification

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.eq_movingBoundaryKilledDensity_of_heat_eq`. -/
alias eq_movingBoundaryKilledDensity_of_heat_eq :=
  ProbabilityTheory.eq_movingBoundaryKilledDensity_of_heat_eq

end TauCeti.Probability.IsFilteredPreBrownianReal

end
