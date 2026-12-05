/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import PaperLib.Analysis.PlanarHamiltonian.HomoclinicOrbit
public import PaperLib.Analysis.PlanarHamiltonian.Quadrature
public import PaperLib.Analysis.PlanarHamiltonian.SymmetricModes
public import PaperLib.Analysis.PlanarHamiltonian.PositiveTimeMap

import PaperLib.Analysis.PlanarHamiltonian.Heteroclinic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Complete Classification of Constant and Periodic Orbits of Planar Hamiltonian Systems

Exhaustive classification of constant and periodic classical (`C²`) solutions `ODE.IsAngularODESol`
of `w''(t) + μ w(t) = ε w(t) |w(t)|^{q - 1}` (`ε ∈ {-1, +1}`, `q > 0`, `q ≠ 1`, `μ ∈ ℝ`),
bridging quadrature-constructed global periodic orbits (`ODE.symmPeriodicSol`,
`ODE.asymmPeriodicSol`) with the sign-changing (`ODE.signChangingTimeMap`) and positive-orbit
(`ODE.positiveOrbitTimeMap`) period classifications across all regimes (a)–(g)(ii).
(Zero-energy homoclinic-like orbits in regime (g)(iii) and heteroclinic orbits live in sibling
modules.)

## Main declarations

- **Least positive period API**: `ODE.IsLeastPosPeriod` (`_def`, `_iff`, `.pos`, `.periodic`,
  `.le_of_periodic`, `.exists_ne`, `.eq_of_isLeastPosPeriod`, `.shift`, `.neg`) and
  `ODE.exists_nat_mul_eq_of_isLeastPosPeriod_of_periodic`.
- **Constant solutions, extremum bounds, Case (a), and quadrature bridges**:
  `ODE.const_isAngularODESol_iff`, `ODE.const_isAngularODESol_iff_eq_zero_or_critical`,
  `ODE.exists_min_max_of_isAngularODESol_periodic`,
  `ODE.eq_zero_of_isAngularODESol_periodic_pos_one_nonpos`,
  `ODE.four_mul_quadratureTime_eq_signChangingTimeMap`,
  `ODE.two_mul_quadratureTime_eq_positiveOrbitTimeMap`, and the `symmPeriodicSol` /
  `asymmPeriodicSol` ODE, sign/range, least-period, energy, and shift-uniqueness bridges.
- **Periodic classifications (Cases (b)–(g)(ii)) & witnesses**: qualitative structure, exact
  mode-`k` existence equivalences, shift uniqueness, and `2π`-periodic existence criteria across
  all parameter regimes, together with `ODE.energy_pos_of_signChanging_lt_two_homoclinicPeriod`,
  `ODE.const_of_isAngularODESol_periodic_two_pi_pos_one_of_le_one`, and
  `ODE.classification_witnesses`.
-/

@[expose] public section

namespace ODE

open Filter MeasureTheory Set Topology

/-! ### 1. Least Positive Period API and General Bridge Engines -/

/-- Predicate asserting that `T > 0` is the least positive period of `w : ℝ → ℝ`. -/
def IsLeastPosPeriod (T : ℝ) (w : ℝ → ℝ) : Prop :=
  0 < T ∧ Function.Periodic w T ∧ ∀ P : ℝ, 0 < P → Function.Periodic w P → T ≤ P

theorem isLeastPosPeriod_def (T : ℝ) (w : ℝ → ℝ) :
    IsLeastPosPeriod T w =
      (0 < T ∧ Function.Periodic w T ∧ ∀ P : ℝ, 0 < P → Function.Periodic w P → T ≤ P) := rfl

@[grind =] theorem isLeastPosPeriod_iff (T : ℝ) (w : ℝ → ℝ) :
    IsLeastPosPeriod T w ↔
      0 < T ∧ Function.Periodic w T ∧ ∀ P : ℝ, 0 < P → Function.Periodic w P → T ≤ P := Iff.rfl

theorem IsLeastPosPeriod.pos {T : ℝ} {w : ℝ → ℝ} (h : IsLeastPosPeriod T w) : 0 < T := h.1

theorem IsLeastPosPeriod.periodic {T : ℝ} {w : ℝ → ℝ} (h : IsLeastPosPeriod T w) :
    Function.Periodic w T := h.2.1

theorem IsLeastPosPeriod.le_of_periodic {T P : ℝ} {w : ℝ → ℝ} (h : IsLeastPosPeriod T w)
    (hP : 0 < P) (hper : Function.Periodic w P) : T ≤ P := h.2.2 P hP hper

theorem IsLeastPosPeriod.exists_ne {T : ℝ} {w : ℝ → ℝ} (h : IsLeastPosPeriod T w) :
    ∃ t₁ t₂ : ℝ, w t₁ ≠ w t₂ := by
  by_contra hconst; push Not at hconst
  linarith [h.le_of_periodic (half_pos h.pos) (fun t ↦ hconst (t + T / 2) t), h.pos]

theorem IsLeastPosPeriod.eq_of_isLeastPosPeriod {T₁ T₂ : ℝ} {w : ℝ → ℝ}
    (h₁ : IsLeastPosPeriod T₁ w) (h₂ : IsLeastPosPeriod T₂ w) : T₁ = T₂ :=
  le_antisymm (h₁.le_of_periodic h₂.pos h₂.periodic) (h₂.le_of_periodic h₁.pos h₁.periodic)

theorem IsLeastPosPeriod.shift {T : ℝ} {w : ℝ → ℝ} (h : IsLeastPosPeriod T w) (τ : ℝ) :
    IsLeastPosPeriod T (fun t ↦ w (t + τ)) := by
  refine ⟨h.pos, fun t ↦ by simpa [add_assoc, add_comm τ] using h.periodic (t + τ),
    fun P hP hp ↦ h.le_of_periodic hP fun t ↦ ?_⟩
  simpa [add_assoc, sub_add_cancel] using hp (t - τ)

theorem IsLeastPosPeriod.neg {T : ℝ} {w : ℝ → ℝ} (h : IsLeastPosPeriod T w) :
    IsLeastPosPeriod T (fun t ↦ -w t) :=
  ⟨h.pos, fun t ↦ by simp [h.periodic t],
    fun P hP hp ↦ h.le_of_periodic hP fun t ↦ neg_inj.mp (hp t)⟩

/-- Division algorithm for periods: every positive period `P` of a function with least positive
period `T₀` is a positive integer multiple of `T₀`. -/
theorem exists_nat_mul_eq_of_isLeastPosPeriod_of_periodic {T₀ P : ℝ} {w : ℝ → ℝ}
    (hT : IsLeastPosPeriod T₀ w) (hP : 0 < P) (hper : Function.Periodic w P) :
    ∃ k : ℕ, 1 ≤ k ∧ P = (k : ℝ) * T₀ := by
  let k : ℕ := ⌊P / T₀⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor <| by
    simpa [Nat.cast_one] using (one_le_div hT.pos).mpr (hT.le_of_periodic hP hper)
  have hle := (le_div_iff₀ hT.pos).mp (Nat.floor_le (div_nonneg hP.le hT.pos.le))
  have hlt := (div_lt_iff₀ hT.pos).mp (Nat.lt_floor_add_one (P / T₀))
  have hr_per : Function.Periodic w (P - (k : ℝ) * T₀) := fun t ↦ by
    have h1 := hT.periodic.int_mul (-(k : ℤ)) (t + P)
    rw [show t + P + (-(k : ℤ) : ℤ) * T₀ = t + (P - (k : ℝ) * T₀) by push_cast; ring, hper t] at h1
    exact h1
  refine ⟨k, hk1, sub_eq_zero.mp ((sub_nonneg.mpr hle).eq_or_lt.elim Eq.symm fun hpos ↦ ?_)⟩
  exfalso; linarith [hT.le_of_periodic hpos hr_per]

private lemma exists_shift_of_eq_shift {w w₁ w₂ : ℝ → ℝ}
    (h₁ : ∃ t₁, ∀ t, w₁ t = w (t + t₁)) (h₂ : ∃ t₂, ∀ t, w₂ t = w (t + t₂)) :
    ∃ t₀, ∀ t, w₂ t = w₁ (t + t₀) :=
  let ⟨t₁, ht₁⟩ := h₁; let ⟨t₂, ht₂⟩ := h₂
  ⟨t₂ - t₁, fun t ↦ by rw [ht₂, ht₁]; congr 1; ring⟩

private lemma periodic_two_pi_of_two_pi_div {w : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hper : Function.Periodic w (2 * Real.pi / k)) : Function.Periodic w (2 * Real.pi) := by
  simpa [mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ).mpr hk).ne'] using hper.nat_mul k

private lemma exists_nat_div_eq_of_isLeastPosPeriod_two_pi {T₀ : ℝ} {w : ℝ → ℝ}
    (hT : IsLeastPosPeriod T₀ w) (hper : Function.Periodic w (2 * Real.pi)) :
    ∃ k : ℕ, 1 ≤ k ∧ T₀ = 2 * Real.pi / (k : ℝ) := by
  obtain ⟨k, hk, hk_eq⟩ := exists_nat_mul_eq_of_isLeastPosPeriod_of_periodic hT (by positivity) hper
  exact ⟨k, hk, (eq_div_iff (Nat.cast_pos.mpr hk).ne').mpr (by linarith)⟩

private lemma lt_of_min_max_of_ne {w : ℝ → ℝ} {tmin tmax : ℝ}
    (hbd : ∀ t, w tmin ≤ w t ∧ w t ≤ w tmax) (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) :
    w tmin < w tmax :=
  lt_of_le_of_ne (hbd tmax).1 fun heq ↦ by
    obtain ⟨t₁, t₂, hne'⟩ := hne
    have h1 : w t₁ = w tmin := le_antisymm ((hbd t₁).2.trans heq.symm.le) (hbd t₁).1
    have h2 : w t₂ = w tmin := le_antisymm ((hbd t₂).2.trans heq.symm.le) (hbd t₂).1
    exact hne' (h1.trans h2.symm)

private lemma exists_eq_of_mem_Icc_endpoints {w : ℝ → ℝ} (hw : Continuous w) {a b x : ℝ}
    (hx : x ∈ Icc (w a) (w b)) : ∃ t, w t = x := by
  rcases le_total a b with hle | hle
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hw.continuousOn hx; exact ⟨t, ht⟩
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hle hw.continuousOn hx; exact ⟨t, ht⟩

/-- Algebraic characterization of constant solutions of `w'' + μ w = ε w |w|^{q - 1}`. -/
theorem const_isAngularODESol_iff (μ ε q a : ℝ) :
    IsAngularODESol μ ε q (fun _ ↦ a) ↔ μ * a = ε * signedPow q a := by
  rw [isAngularODESol_const_iff, planarForceQ_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit equilibrium classification for `ε ∈ {-1, +1}` and `q ≠ 1`: constant solutions are
precisely `0` and (when `0 < ε * μ`) `± planarCriticalPoint μ q`. -/
theorem const_isAngularODESol_iff_eq_zero_or_critical {μ ε q : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hq : q ≠ 1) (a : ℝ) :
    IsAngularODESol μ ε q (fun _ ↦ a) ↔
      a = 0 ∨ (0 < ε * μ ∧ (a = planarCriticalPoint μ q ∨ a = -planarCriticalPoint μ q)) := by
  rw [isAngularODESol_const_iff]
  rcases hε with rfl | rfl
  · rcases le_or_gt μ 0 with hμ | hμ
    · rw [planarForceQ_pos_one_eq_zero_iff_of_mu_nonpos hμ]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by linarith⟩
    · rw [planarForceQ_pos_one_eq_zero_iff_of_mu_pos hμ hq]
      exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨by linarith, h'⟩,
        fun h ↦ h.elim Or.inl (Or.inr ·.2)⟩
  · rcases le_or_gt 0 μ with hμ | hμ
    · rw [planarForceQ_neg_one_eq_zero_iff_of_mu_nonneg hμ]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by linarith⟩
    · rw [planarForceQ_neg_one_eq_zero_iff_of_mu_neg hμ hq]
      exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨by linarith, h'⟩,
        fun h ↦ h.elim Or.inl (Or.inr ·.2)⟩

private lemma hasDerivAt_second_nonneg_of_isMin {f f' : ℝ → ℝ} {t₀ d : ℝ}
    (hmin : ∀ t, f t₀ ≤ f t) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' d t₀) : f' t₀ = 0 ∧ 0 ≤ d := by
  have h0 : f' t₀ = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmin) (hf t₀)
  refine ⟨h0, by_contra fun hd ↦ ?_⟩
  push Not at hd
  have hev := (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp hf')).2 (d / 2) (by linarith)
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨δ, hδ, hclose⟩
  have hcont : ContinuousOn f (Icc t₀ (t₀ + δ / 2)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : t₀ < t₀ + δ / 2) hcont (fun u _ ↦ hf u)
  have hsl : (f' ξ - f' t₀) / (ξ - t₀) < 0 := lt_trans (by
    simpa [slope_def_field] using hclose (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]) hξ.1.ne') (by linarith)
  have hlt : f' ξ < 0 := by
    rw [h0, sub_zero, div_neg_iff] at hsl
    rcases hsl with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [linarith [hξ.1]; exact h1]
  have hsub := mul_neg_of_neg_of_pos hlt (show 0 < t₀ + δ / 2 - t₀ by linarith)
  rw [hslope, div_mul_cancel₀ _ (by linarith)] at hsub; linarith [hmin (t₀ + δ / 2)]

private lemma hasDerivAt_second_nonpos_of_isMax {f f' : ℝ → ℝ} {t₀ d : ℝ}
    (hmax : ∀ t, f t ≤ f t₀) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' d t₀) : f' t₀ = 0 ∧ d ≤ 0 := by
  have h := hasDerivAt_second_nonneg_of_isMin (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (d := -d)
    (fun t ↦ neg_le_neg (hmax t)) (fun t ↦ (hf t).neg) hf'.neg
  exact ⟨neg_eq_zero.mp h.1, by linarith [h.2]⟩

private lemma exists_global_min_max_of_periodic {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : Continuous f) (hper : Function.Periodic f T) :
    (∃ tmin : ℝ, ∀ t, f tmin ≤ f t) ∧ (∃ tmax : ℝ, ∀ t, f t ≤ f tmax) := by
  have hred : ∀ t : ℝ, ∃ r ∈ Icc 0 T, f t = f r := fun t ↦ by
    let k : ℤ := ⌊t / T⌋
    refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, ?_⟩
    · linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
    · linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
    · have h1 := hper.int_mul k (t - (k : ℝ) * T)
      rwa [show t - (k : ℝ) * T + (k : ℝ) * T = t by ring] at h1
  obtain ⟨tmin, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hcont.continuousOn
  obtain ⟨tmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hcont.continuousOn
  exact ⟨⟨tmin, fun t ↦ let ⟨r, hr, hfr⟩ := hred t; hfr ▸ hmin hr⟩,
    ⟨tmax, fun t ↦ let ⟨r, hr, hfr⟩ := hred t; hfr ▸ hmax hr⟩⟩

/-- Global extremum, second-derivative force sign, and energy-well bounds for every periodic
classical solution `w` of `w'' + μ w = ε w |w|^{q - 1}` (`0 < q`). -/
theorem exists_min_max_of_isAngularODESol_periodic {μ ε q T : ℝ} {w : ℝ → ℝ} (hq : 0 < q)
    (hw : IsAngularODESol μ ε q w) (hT : 0 < T) (hper : Function.Periodic w T) :
    ∃ tmin tmax : ℝ,
      let m := w tmin; let M := w tmax; let E := planarEnergyE μ ε q (w 0) (deriv w 0)
      (∀ t, m ≤ w t ∧ w t ≤ M) ∧
        (deriv w tmin = 0 ∧ 0 ≤ planarForceQ μ ε q m) ∧
        (deriv w tmax = 0 ∧ planarForceQ μ ε q M ≤ 0) ∧
        (planarPotentialU μ ε q m = E ∧ planarPotentialU μ ε q M = E) ∧
        (∀ x ∈ Icc m M, planarPotentialU μ ε q x ≤ E) ∧
        (∀ t, planarEnergyE μ ε q (w t) (deriv w t) = E) := by
  obtain ⟨⟨tmin, hmin⟩, ⟨tmax, hmax⟩⟩ :=
    exists_global_min_max_of_periodic hT hw.continuous hper
  have hE : ∀ t, planarEnergyE μ ε q (w t) (deriv w t) = planarEnergyE μ ε q (w 0) (deriv w 0) :=
    fun t ↦ planarEnergyE_eq_const_of_isPlanarSystemSol hq hw.isPlanarSystemSol t 0
  have hmin2 := hasDerivAt_second_nonneg_of_isMin hmin hw.hasDerivAt (hw.hasDerivAt_deriv tmin)
  have hmax2 := hasDerivAt_second_nonpos_of_isMax hmax hw.hasDerivAt (hw.hasDerivAt_deriv tmax)
  refine ⟨tmin, tmax, fun t ↦ ⟨hmin t, hmax t⟩, hmin2, hmax2,
    ⟨by have := hE tmin; rw [planarEnergyE_apply, hmin2.1] at this; linarith,
     by have := hE tmax; rw [planarEnergyE_apply, hmax2.1] at this; linarith⟩,
    fun x hx ↦ ?_, hE⟩
  obtain ⟨t, rfl⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous hx
  have hEt := hE t; rw [planarEnergyE_apply] at hEt; nlinarith [sq_nonneg (deriv w t)]

/-- Case (a) (`ε = 1, μ ≤ 0, 0 < q`): `w ≡ 0` is the unique periodic classical solution of any
positive period. -/
theorem eq_zero_of_isAngularODESol_periodic_pos_one_nonpos {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : μ ≤ 0) (hq : 0 < q) (hw : IsAngularODESol μ 1 q w) (hT : 0 < T)
    (hper : Function.Periodic w T) : ∀ t, w t = 0 := by
  obtain ⟨_, ⟨tstar, hmax⟩⟩ := exists_global_min_max_of_periodic (f := fun t ↦ w t ^ 2) hT
    (hw.continuous.pow 2) (fun t ↦ by dsimp only; rw [hper t])
  have hd2 : HasDerivAt (fun s ↦ 2 * w s * deriv w s)
      (2 * deriv w tstar ^ 2 + 2 * (w tstar * planarForceQ μ 1 q (w tstar))) tstar :=
    (((hw.hasDerivAt tstar).const_mul 2).mul (hw.hasDerivAt_deriv tstar)).congr_deriv (by ring)
  have hle := (hasDerivAt_second_nonpos_of_isMax hmax
    (fun t ↦ by simpa [mul_assoc] using (hw.hasDerivAt t).fun_pow 2) hd2).2
  have hQ : w tstar * planarForceQ μ 1 q (w tstar) = -μ * w tstar ^ 2 + |w tstar| ^ (q + 1) := by
    rw [planarForceQ_apply, mul_add, one_mul, mul_signedPow_eq_abs_rpow (by linarith)]; ring
  rw [hQ] at hle
  have hpow : |w tstar| ^ (q + 1) ≤ 0 := by
    nlinarith [sq_nonneg (deriv w tstar), mul_nonneg (neg_nonneg.mpr hμ) (sq_nonneg (w tstar))]
  have hstar0 : w tstar = 0 := by_contra fun hne ↦
    not_le_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr hne) (q + 1)) hpow
  exact fun t ↦ sq_eq_zero_iff.mp (le_antisymm (by simpa [hstar0] using hmax t) (sq_nonneg _))

/-- Exact match between quadrature quarter-period and `ODE.signChangingTimeMap`. -/
theorem four_mul_quadratureTime_eq_signChangingTimeMap (μ ε q b : ℝ) :
    4 * quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q b) 0 b =
      signChangingTimeMap μ ε q b := by
  rw [signChangingTimeMap_apply, quadratureTime_def]

/-- Exact match between quadrature full period and `ODE.positiveOrbitTimeMap`. -/
theorem two_mul_quadratureTime_eq_positiveOrbitTimeMap (μ ε q s : ℝ) :
    2 * quadratureTime (planarPotentialU μ ε q)
        (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
        (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) =
      positiveOrbitTimeMap μ ε q s := by
  rw [positiveOrbitTimeMap_eq_integral_planarPotentialU, quadratureTime_def]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf

section SymmBridge
variable {μ ε q b : ℝ} (hq : 0 < q) (hb : 0 < b)
  (hlt : ∀ x ∈ Ico 0 b, planarPotentialU μ ε q x < planarPotentialU μ ε q b)
  (hQb : planarForceQ μ ε q b < 0)
include hq hb hlt hQb

private lemma symmBridge_hint0 :
    IntervalIntegrable (fun u ↦
      (Real.sqrt (planarPotentialU μ ε q b - planarPotentialU μ ε q u))⁻¹) volume 0 b :=
  intervalIntegrable_inv_sqrt_right_turning hb (hasDerivAt_planarPotentialU μ ε hq) hlt rfl hQb

/-- Every quadrature-constructed symmetric periodic orbit solves `ODE.IsAngularODESol μ ε q`. -/
theorem isAngularODESol_symmPeriodicSol :
    IsAngularODESol μ ε q (symmPeriodicSol (planarPotentialU μ ε q)
      (planarPotentialU μ ε q b) b) :=
  (isAngularODESol_iff_exists_isPlanarSystemSol _ _ _ _).mpr ⟨_,
    symmPeriodicSol_hasDerivAt hb (hasDerivAt_planarPotentialU μ ε hq)
      (planarPotentialU_neg μ ε q) hlt rfl hQb (continuous_planarForceQ_of_pos μ ε hq)⟩

/-- Every quadrature-constructed symmetric periodic orbit is sign-changing. -/
theorem signChanging_symmPeriodicSol :
    (∃ t₁, 0 < symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b t₁) ∧
      (∃ t₂, symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b t₂ < 0) := by
  set U := planarPotentialU μ ε q; set T := quadratureTime U (U b) 0 b
  have hUc := continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)
  have hint := symmBridge_hint0 hq hb hlt hQb
  refine ⟨⟨T, ?_⟩, ⟨-T, ?_⟩⟩
  · rwa [symmPeriodicSol_quarter hb hUc (planarPotentialU_neg μ ε q) hlt hint]
  · rw [symmPeriodicSol_neg hb hUc (planarPotentialU_neg μ ε q) hlt hint,
      symmPeriodicSol_quarter hb hUc (planarPotentialU_neg μ ε q) hlt hint]; linarith

/-- The exact least positive period of `symmPeriodicSol` equals `signChangingTimeMap μ ε q b`. -/
theorem isLeastPosPeriod_symmPeriodicSol :
    IsLeastPosPeriod (signChangingTimeMap μ ε q b)
      (symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b) := by
  have hUc := continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)
  have hint := symmBridge_hint0 hq hb hlt hQb
  rw [← four_mul_quadratureTime_eq_signChangingTimeMap]
  refine ⟨mul_pos (by norm_num) (quadratureTime_pos hb hUc hint
      fun x hx ↦ hlt x ⟨hx.1.le, hx.2⟩),
    symmPeriodicSol_periodic hb hUc (planarPotentialU_neg μ ε q) hlt hint,
    fun P hP hper ↦ (symmPeriodicSol_least_period hb hUc (planarPotentialU_neg μ ε q) hlt
      hint hP hper).1⟩

/-- Constant Hamiltonian energy `planarPotentialU μ ε q b` along `symmPeriodicSol`. -/
theorem planarEnergyE_symmPeriodicSol (t : ℝ) :
    planarEnergyE μ ε q
        (symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b t)
        (deriv (symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b) t) =
      planarPotentialU μ ε q b := by
  have hUc := continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)
  have hint := symmBridge_hint0 hq hb hlt hQb
  have hsol := isAngularODESol_symmPeriodicSol hq hb hlt hQb
  rw [planarEnergyE_eq_const_of_isPlanarSystemSol hq hsol.isPlanarSystemSol t 0,
    planarEnergyE_apply]
  have hd0 := (symmPeriodicSol_hasDerivAt hb (hasDerivAt_planarPotentialU μ ε hq)
    (planarPotentialU_neg μ ε q) hlt rfl hQb (continuous_planarForceQ_of_pos μ ε hq) 0).1.deriv
  rw [hd0, symmPeriodicSolDeriv_zero hb hUc (planarPotentialU_neg μ ε q) hlt hint,
    symmPeriodicSol_zero hb hUc (planarPotentialU_neg μ ε q) hlt hint,
    Real.sq_sqrt (sub_nonneg.mpr (hlt 0 ⟨le_rfl, hb⟩).le)]
  ring

/-- Global amplitude bound `|w(t)| ≤ b` for `symmPeriodicSol`. -/
theorem symmPeriodicSol_mem_Icc (t : ℝ) :
    symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b t ∈ Icc (-b) b := by
  have hint := symmBridge_hint0 hq hb hlt hQb
  have hint_all : IntervalIntegrable
      (fun u ↦ (Real.sqrt (planarPotentialU μ ε q b - planarPotentialU μ ε q u))⁻¹)
      volume (-b) b :=
    (show IntervalIntegrable _ volume (-b) 0 from by
      simpa [planarPotentialU_neg] using (hint.comp_sub_left 0).symm).trans hint
  rw [symmPeriodicSol_def]
  exact asymmPeriodicSol_mem_Icc (by linarith)
    (continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)) hint_all
    (fun x hx ↦ by
      rcases le_or_gt 0 x with h | h
      · exact hlt x ⟨h, hx.2⟩
      · rw [← planarPotentialU_neg]; exact hlt (-x) ⟨by linarith, by linarith [hx.1]⟩) _

/-- Unconditional shift uniqueness for symmetric periodic orbits: every classical solution with
energy `U(b)` entering `[-b, b]` is a time shift of `symmPeriodicSol`. -/
theorem exists_shift_eq_symmPeriodicSol {v : ℝ → ℝ} (hv : IsAngularODESol μ ε q v)
    {t₁ : ℝ} (hE₁ : planarEnergyE μ ε q (v t₁) (deriv v t₁) = planarPotentialU μ ε q b)
    (ht₁ : v t₁ ∈ Icc (-b) b) :
    ∃ t₀ : ℝ, ∀ t, v t =
      symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b (t + t₀) := by
  obtain ⟨_, s, hs⟩ := symmPeriodicSol_unique_shift hb (hasDerivAt_planarPotentialU μ ε hq)
    (planarPotentialU_neg μ ε q) hlt rfl hQb hv.hasDerivAt hv.hasDerivAt_deriv hE₁ ht₁
  exact ⟨-s, fun t ↦ by simpa [sub_eq_add_neg] using hs t⟩

end SymmBridge

section AsymmBridge
variable {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q) (hε : ε * |μ| = μ)
  (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q)
include hμq hq0 hε hs0 hsγ

private lemma asymmBridge_facts :
    let a := lowerTurningBranch μ ε q s
    let b := upperTurningBranch μ ε q s
    let E := planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2
    0 < a ∧ a < b ∧ planarPotentialU μ ε q a = E ∧ planarPotentialU μ ε q b = E ∧
      0 < planarForceQ μ ε q a ∧ planarForceQ μ ε q b < 0 ∧
      (∀ x ∈ Ioo a b, planarPotentialU μ ε q x < E) ∧
      IntervalIntegrable (fun u ↦ (Real.sqrt (E - planarPotentialU μ ε q u))⁻¹) volume a b := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (fun h ↦ by simp [h] at hμq)
  have hy := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  have hz := upperTurningBranch_spec hμq hq0 hε hs0 hsγ
  have hab : lowerTurningBranch μ ε q s < upperTurningBranch μ ε q s := hy.1.2.trans hz.1.1
  set E := planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2
  have hEa : planarPotentialU μ ε q (lowerTurningBranch μ ε q s) = E := by
    have := hy.2; rw [positiveEnergyOffset_apply] at this; linarith
  have hEb : planarPotentialU μ ε q (upperTurningBranch μ ε q s) = E := by
    have := hz.2; rw [positiveEnergyOffset_apply] at this; linarith
  have hQa : 0 < planarForceQ μ ε q (lowerTurningBranch μ ε q s) := by
    linarith [(hasDerivAt_planarPotentialU_of_pos μ ε hq0 hy.1.1).unique
      (hasDerivAt_planarPotentialU μ ε hq0 (lowerTurningBranch μ ε q s)),
      planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hy.1.1 hy.1.2]
  have hQb : planarForceQ μ ε q (upperTurningBranch μ ε q s) < 0 := by
    linarith [(hasDerivAt_planarPotentialU_of_pos μ ε hq0 (hc.trans hz.1.1)).unique
      (hasDerivAt_planarPotentialU μ ε hq0 (upperTurningBranch μ ε q s)),
      planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hz.1.1]
  have hlt : ∀ x ∈ Ioo (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s),
      planarPotentialU μ ε q x < E := fun x hx ↦ by
    have hoff : positiveEnergyOffset μ ε q x < s ^ 2 := by
      rcases lt_trichotomy x (planarCriticalPoint μ q) with hlt' | rfl | hgt
      · rw [← hy.2]; exact strictAntiOn_positiveEnergyOffset hμq hq0 hε
          ⟨hy.1.1.le, hy.1.2.le⟩ ⟨(hy.1.1.trans hx.1).le, hlt'.le⟩ hx.1
      · rw [positiveEnergyOffset_planarCriticalPoint]; exact sq_pos_of_pos hs0
      · rw [← hz.2]; exact strictMonoOn_positiveEnergyOffset hμq hq0 hε hgt.le hz.1.1.le hx.2
    rw [positiveEnergyOffset_apply] at hoff; linarith
  exact ⟨hy.1.1, hab, hEa, hEb, hQa, hQb, hlt,
    intervalIntegrable_inv_sqrt_two_turning hab (hasDerivAt_planarPotentialU μ ε hq0)
      hlt hEa hEb hQa hQb⟩

/-- Every quadrature-constructed asymmetric positive orbit solves `ODE.IsAngularODESol μ ε q`. -/
theorem isAngularODESol_asymmPeriodicSol :
    IsAngularODESol μ ε q
      (asymmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
        (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s)) := by
  obtain ⟨_, hab, hEa, hEb, hQa, hQb, hlt, _⟩ := asymmBridge_facts hμq hq0 hε hs0 hsγ
  exact (isAngularODESol_iff_exists_isPlanarSystemSol _ _ _ _).mpr ⟨_,
    asymmPeriodicSol_hasDerivAt hab (hasDerivAt_planarPotentialU μ ε hq0) hlt hEa hEb
      hQa hQb (continuous_planarForceQ_of_pos μ ε hq0)⟩

/-- Global turning-point confinement `w(t) ∈ [y(s), z(s)]` for `asymmPeriodicSol`. -/
theorem asymmPeriodicSol_mem_Icc_turning (t : ℝ) :
    asymmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
        (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) t ∈
      Icc (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) := by
  obtain ⟨_, hab, _, _, _, _, hlt, hint⟩ := asymmBridge_facts hμq hq0 hε hs0 hsγ
  exact asymmPeriodicSol_mem_Icc hab
    (continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)) hint hlt t

/-- Strict positivity `0 < w(t)` everywhere on `ℝ` for `asymmPeriodicSol`. -/
theorem asymmPeriodicSol_pos (t : ℝ) :
    0 < asymmPeriodicSol (planarPotentialU μ ε q)
      (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
      (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) t :=
  (asymmBridge_facts hμq hq0 hε hs0 hsγ).1.trans_le
    (asymmPeriodicSol_mem_Icc_turning hμq hq0 hε hs0 hsγ t).1

/-- Exact least positive period `positiveOrbitTimeMap μ ε q s` for `asymmPeriodicSol`. -/
theorem isLeastPosPeriod_asymmPeriodicSol :
    IsLeastPosPeriod (positiveOrbitTimeMap μ ε q s)
      (asymmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
        (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s)) := by
  obtain ⟨_, hab, _, _, _, _, hlt, hint⟩ := asymmBridge_facts hμq hq0 hε hs0 hsγ
  have hUc := continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)
  rw [← two_mul_quadratureTime_eq_positiveOrbitTimeMap]
  refine ⟨mul_pos two_pos (quadratureTime_pos hab hUc hint hlt),
    asymmPeriodicSol_periodic (quadratureTime_pos hab hUc hint hlt),
    fun P hP hper ↦ (asymmPeriodicSol_least_period hab hUc hint hlt hP hper).1⟩

/-- Constant Hamiltonian energy `U(c) + s ^ 2` along `asymmPeriodicSol`. -/
theorem planarEnergyE_asymmPeriodicSol (t : ℝ) :
    planarEnergyE μ ε q
        (asymmPeriodicSol (planarPotentialU μ ε q)
          (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
          (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) t)
        (deriv (asymmPeriodicSol (planarPotentialU μ ε q)
          (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
          (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s)) t) =
      planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2 := by
  obtain ⟨_, hab, hEa, hEb, hQa, hQb, hlt, hint⟩ := asymmBridge_facts hμq hq0 hε hs0 hsγ
  have hUc := continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)
  have hd := (asymmPeriodicSol_hasDerivAt hab (hasDerivAt_planarPotentialU μ ε hq0) hlt hEa hEb
    hQa hQb (continuous_planarForceQ_of_pos μ ε hq0) t).1.deriv
  rw [planarEnergyE_apply, hd]
  exact asymmPeriodicSol_energy hab hUc hint hlt hEa hEb t

/-- Unconditional shift uniqueness for asymmetric positive periodic orbits: every classical
solution with energy `U(c) + s ^ 2` entering `[y(s), z(s)]` is a time shift of
`asymmPeriodicSol`. -/
theorem exists_shift_eq_asymmPeriodicSol {v : ℝ → ℝ} (hv : IsAngularODESol μ ε q v)
    {t₁ : ℝ}
    (hE₁ : planarEnergyE μ ε q (v t₁) (deriv v t₁) =
      planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
    (ht₁ : v t₁ ∈ Icc (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s)) :
    ∃ t₀ : ℝ, ∀ t, v t =
      asymmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
        (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) (t + t₀) := by
  obtain ⟨_, hab, hEa, hEb, hQa, hQb, hlt, _⟩ := asymmBridge_facts hμq hq0 hε hs0 hsγ
  obtain ⟨_, r, hr⟩ := asymmPeriodicSol_unique_shift hab (hasDerivAt_planarPotentialU μ ε hq0)
    hlt hEa hEb hQa hQb hv.hasDerivAt hv.hasDerivAt_deriv hE₁ ht₁
  exact ⟨-r, fun t ↦ by simpa [sub_eq_add_neg] using hr t⟩

end AsymmBridge

/-! ### 2. Shared Potential-Well Decomposition & Orbit Construction Engines -/

private lemma symm_shift_and_period {μ ε q b t₁ : ℝ} {w : ℝ → ℝ} (hq : 0 < q) (hb : 0 < b)
    (hlt : ∀ x ∈ Ico 0 b, planarPotentialU μ ε q x < planarPotentialU μ ε q b)
    (hQb : planarForceQ μ ε q b < 0) (hw : IsAngularODESol μ ε q w)
    (hE₁ : planarEnergyE μ ε q (w t₁) (deriv w t₁) = planarPotentialU μ ε q b)
    (ht₁ : w t₁ ∈ Icc (-b) b) :
    IsLeastPosPeriod (signChangingTimeMap μ ε q b) w ∧
      ∃ t₀ : ℝ, ∀ t, w t =
        symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b (t + t₀) := by
  obtain ⟨t₀, ht₀⟩ := exists_shift_eq_symmPeriodicSol hq hb hlt hQb hw hE₁ ht₁
  have h := (isLeastPosPeriod_symmPeriodicSol hq hb hlt hQb).shift t₀
  rw [show (fun t ↦ symmPeriodicSol (planarPotentialU μ ε q)
    (planarPotentialU μ ε q b) b (t + t₀)) = w from funext fun t ↦ (ht₀ t).symm] at h
  exact ⟨h, t₀, ht₀⟩

private lemma neg_one_nonneg_force_and_mono {μ q : ℝ} (hμ : 0 ≤ μ) (hq : 0 < q) :
    (∀ x : ℝ, 0 < x → planarForceQ μ (-1) q x < 0) ∧
      StrictMonoOn (planarPotentialU μ (-1) q) (Ici 0) := by
  have hQneg : ∀ x : ℝ, 0 < x → planarForceQ μ (-1) q x < 0 := fun x hx ↦ by
    rw [planarForceQ_of_pos hx]; nlinarith [Real.rpow_pos_of_pos hx q]
  refine ⟨hQneg, strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (q := q) (by linarith)).continuousOn
    fun x hx ↦ ?_⟩
  rw [interior_Ici] at hx
  rw [(hasDerivAt_planarPotentialU μ (-1) hq x).deriv]; linarith [hQneg x hx]

private lemma neg_one_nonneg_symm_orbit {μ q b : ℝ} (hμ : 0 ≤ μ) (hq : 0 < q) (hb : 0 < b) :
    let w := symmPeriodicSol (planarPotentialU μ (-1) q) (planarPotentialU μ (-1) q b) b
    IsAngularODESol μ (-1) q w ∧ IsLeastPosPeriod (signChangingTimeMap μ (-1) q b) w := by
  obtain ⟨hQneg, hUmono⟩ := neg_one_nonneg_force_and_mono hμ hq
  have hlt : ∀ x ∈ Ico 0 b, planarPotentialU μ (-1) q x < planarPotentialU μ (-1) q b :=
    fun x hx ↦ hUmono hx.1 hb.le hx.2
  exact ⟨isAngularODESol_symmPeriodicSol hq hb hlt (hQneg b hb),
    isLeastPosPeriod_symmPeriodicSol hq hb hlt (hQneg b hb)⟩

private lemma periodic_signChanging_of_neg_one_nonneg {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hq : 0 < q) (hw : IsAngularODESol μ (-1) q w)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ((∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0)) ∧
      (∀ t, 0 < planarEnergyE μ (-1) q (w t) (deriv w t)) ∧
      ∃ b : ℝ, 0 < b ∧ IsLeastPosPeriod (signChangingTimeMap μ (-1) q b) w ∧
        ∃ t₀ : ℝ, ∀ t, w t =
          symmPeriodicSol (planarPotentialU μ (-1) q) (planarPotentialU μ (-1) q b) b (t + t₀) := by
  obtain ⟨tmin, tmax, hbd, ⟨_, hQmin⟩, ⟨_, hQmax⟩, ⟨hUm, hUM⟩, _, hE⟩ :=
    exists_min_max_of_isAngularODESol_periodic hq hw hT hper
  obtain ⟨hQneg, hUmono⟩ := neg_one_nonneg_force_and_mono hμ hq
  set m := w tmin; set M := w tmax
  have hmM : m < M := lt_of_min_max_of_ne hbd hne
  have hm_le : m ≤ 0 := by_contra fun h ↦ not_le_of_gt (hQneg m (lt_of_not_ge h)) hQmin
  have hM_ge : 0 ≤ M := by_contra fun h ↦ by
    have := hQneg (-M) (neg_pos.mpr (lt_of_not_ge h)); rw [planarForceQ_neg] at this; linarith
  have hm_eq : -m = M := hUmono.injOn (neg_nonneg.mpr hm_le) hM_ge
    (by rw [planarPotentialU_neg, hUm, hUM])
  have hM_pos : 0 < M := by linarith
  have hltM : ∀ x ∈ Ico 0 M, planarPotentialU μ (-1) q x < planarPotentialU μ (-1) q M :=
    fun x hx ↦ hUmono hx.1 hM_pos.le hx.2
  have hUM_pos : 0 < planarPotentialU μ (-1) q M := by
    have h0 := hltM 0 ⟨le_rfl, hM_pos⟩; rwa [planarPotentialU_zero (by linarith)] at h0
  obtain ⟨hper_eq, t₀, ht₀⟩ := symm_shift_and_period hq hM_pos hltM (hQneg M hM_pos) hw
    (t₁ := tmax) (by rw [hE tmax, ← hUM]) ⟨by linarith, le_rfl⟩
  exact ⟨⟨⟨tmax, hM_pos⟩, ⟨tmin, by linarith⟩⟩, fun t ↦ by rw [hE t, ← hUM]; exact hUM_pos,
    M, hM_pos, hper_eq, t₀, ht₀⟩

private lemma hill_regime_cases {μ ε q : ℝ} (hμq : 0 < μ * (q - 1)) (hε : ε * |μ| = μ) :
    (ε = 1 ∧ 0 < μ ∧ 1 < q) ∨ (ε = -1 ∧ μ < 0 ∧ q < 1) := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · right; rw [abs_of_neg hμ] at hε; exact ⟨by nlinarith, hμ, by nlinarith⟩
  · simp at hμq
  · left; rw [abs_of_pos hμ] at hε; exact ⟨by nlinarith, hμ, by nlinarith⟩

private lemma hill_force_and_mono {μ ε q : ℝ} (hμq : 0 < μ * (q - 1)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    planarForceQ μ ε q (planarCriticalPoint μ q) = 0 ∧
      (∀ x ∈ Ioo 0 (planarCriticalPoint μ q), planarForceQ μ ε q x < 0) ∧
      (∀ x : ℝ, planarCriticalPoint μ q < x → 0 < planarForceQ μ ε q x) ∧
      StrictMonoOn (planarPotentialU μ ε q) (Icc 0 (planarCriticalPoint μ q)) := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (fun h ↦ by simp [h] at hμq)
  have hfac : ∀ x : ℝ, 0 < x → planarForceQ μ ε q x = x * (-μ + ε * x ^ (q - 1)) := fun x hx ↦ by
    rw [planarForceQ_apply, signedPow_apply, abs_of_pos hx]; ring
  have hQ : planarForceQ μ ε q (planarCriticalPoint μ q) = 0 ∧
      (∀ x ∈ Ioo 0 (planarCriticalPoint μ q), planarForceQ μ ε q x < 0) ∧
      (∀ x : ℝ, planarCriticalPoint μ q < x → 0 < planarForceQ μ ε q x) := by
    rcases hill_regime_cases hμq hε with ⟨rfl, hμp, hq1⟩ | ⟨rfl, hμn, hq1⟩
    · refine ⟨planarForceQ_pos_one_planarCriticalPoint hμp hq1.ne', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have := Real.rpow_lt_rpow hx.1.le hx.2 (sub_pos.mpr hq1)
        rw [planarCriticalPoint_rpow_sub_one μ hq1.ne', abs_of_pos hμp] at this
        rw [hfac x hx.1]; exact mul_neg_of_pos_of_neg hx.1 (by linarith)
      · have := Real.rpow_lt_rpow hc.le hx (sub_pos.mpr hq1)
        rw [planarCriticalPoint_rpow_sub_one μ hq1.ne', abs_of_pos hμp] at this
        rw [hfac x (hc.trans hx)]; exact mul_pos (hc.trans hx) (by linarith)
    · refine ⟨planarForceQ_neg_one_planarCriticalPoint hμn hq1.ne, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have := Real.rpow_lt_rpow_of_neg hx.1 hx.2 (sub_neg.mpr hq1)
        rw [planarCriticalPoint_rpow_sub_one μ hq1.ne, abs_of_neg hμn] at this
        rw [hfac x hx.1]; exact mul_neg_of_pos_of_neg hx.1 (by linarith)
      · have := Real.rpow_lt_rpow_of_neg hc hx (sub_neg.mpr hq1)
        rw [planarCriticalPoint_rpow_sub_one μ hq1.ne, abs_of_neg hμn] at this
        rw [hfac x (hc.trans hx)]; exact mul_pos (hc.trans hx) (by linarith)
  refine ⟨hQ.1, hQ.2.1, hQ.2.2, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)).continuousOn
    fun x hx ↦ ?_⟩
  rw [interior_Icc] at hx
  rw [(hasDerivAt_planarPotentialU μ ε hq0 x).deriv]; linarith [hQ.2.1 x hx]

private lemma hill_symm_orbit {μ ε q b : ℝ} (hμq : 0 < μ * (q - 1)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hb : b ∈ Ioo 0 (planarCriticalPoint μ q)) :
    let w := symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b
    IsAngularODESol μ ε q w ∧ IsLeastPosPeriod (signChangingTimeMap μ ε q b) w := by
  obtain ⟨_, hQneg, _, hUmono⟩ := hill_force_and_mono hμq hq0 hε
  have hlt : ∀ x ∈ Ico 0 b, planarPotentialU μ ε q x < planarPotentialU μ ε q b :=
    fun x hx ↦ hUmono ⟨hx.1, hx.2.le.trans hb.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hx.2
  exact ⟨isAngularODESol_symmPeriodicSol hq0 hb.1 hlt (hQneg b hb),
    isLeastPosPeriod_symmPeriodicSol hq0 hb.1 hlt (hQneg b hb)⟩

private lemma periodic_signChanging_of_hill {μ ε q T : ℝ} {w : ℝ → ℝ}
    (hμq : 0 < μ * (q - 1)) (hq0 : 0 < q) (hε : ε * |μ| = μ)
    (hw : IsAngularODESol μ ε q w) (hne : ∃ t₁ t₂, w t₁ ≠ w t₂)
    (hT : 0 < T) (hper : Function.Periodic w T) :
    ((∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0)) ∧
      (∀ t, 0 < planarEnergyE μ ε q (w t) (deriv w t) ∧
        planarEnergyE μ ε q (w t) (deriv w t) <
          planarPotentialU μ ε q (planarCriticalPoint μ q)) ∧
      (∀ t, |w t| < planarCriticalPoint μ q) ∧
      ∃ b ∈ Ioo 0 (planarCriticalPoint μ q),
        IsLeastPosPeriod (signChangingTimeMap μ ε q b) w ∧
        ∃ t₀ : ℝ, ∀ t, w t =
          symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b (t + t₀) := by
  set c := planarCriticalPoint μ q
  have hc : 0 < c := planarCriticalPoint_pos (fun h ↦ by simp [h] at hμq)
  obtain ⟨hQc, hQneg, hQpos, hUmono⟩ := hill_force_and_mono hμq hq0 hε
  obtain ⟨tmin, tmax, hbd, ⟨_, hQmin⟩, ⟨_, hQmax⟩, ⟨hUm, hUM⟩, _, hE⟩ :=
    exists_min_max_of_isAngularODESol_periodic hq0 hw hT hper
  set m := w tmin; set M := w tmax; have hmM : m < M := lt_of_min_max_of_ne hbd hne
  have hM_le_c : M ≤ c := by_contra fun h ↦ not_le_of_gt (hQpos M (lt_of_not_ge h)) hQmax
  have hm_ge_negc : -c ≤ m := by_contra fun h ↦ by
    have := hQpos (-m) (by linarith [lt_of_not_ge h]); rw [planarForceQ_neg] at this; linarith
  have hm_le_zero : m ≤ 0 := by_contra fun h ↦
    not_le_of_gt (hQneg m ⟨lt_of_not_ge h, hmM.trans_le hM_le_c⟩) hQmin
  have hM_ge_zero : 0 ≤ M := by_contra fun h ↦ by
    have := hQneg (-M) ⟨by linarith [lt_of_not_ge h], by linarith [hm_ge_negc.trans_lt hmM]⟩
    rw [planarForceQ_neg] at this; linarith
  have hm_eq : -m = M := hUmono.injOn ⟨by linarith, by linarith⟩ ⟨hM_ge_zero, hM_le_c⟩
    (by rw [planarPotentialU_neg, hUm, hUM])
  have hM_pos : 0 < M := by linarith
  have hM_lt_c : M < c := lt_of_le_of_ne hM_le_c fun hMc ↦ by
    have hUcE : planarPotentialU μ ε q c = planarEnergyE μ ε q (w 0) (deriv w 0) := hMc ▸ hUM
    have hlt_c : ∀ x ∈ Ico 0 c, planarPotentialU μ ε q x < planarPotentialU μ ε q c :=
      fun x hx ↦ hUmono ⟨hx.1, hx.2.le⟩ ⟨hc.le, le_rfl⟩ hx.2
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := c / 2) (b := c)).exists_bound_of_continuousOn
      (f := fun x : ℝ ↦ -μ + ε * q * |x| ^ (q - 1))
      (continuousOn_const.add (continuousOn_const.mul ((continuous_abs.continuousOn).rpow_const
        fun x hx ↦ Or.inl (abs_pos.mpr (by linarith [hx.1, hc] : x ≠ 0)).ne')))
    have hdiv := tendsto_quadratureTime_atTop_of_abs_le (hasDerivAt_planarPotentialU μ ε hq0)
      hlt_c rfl ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), c / 2,
        ⟨by linarith, by linarith⟩, fun u hu ↦ by
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (planarForceQ μ ε q)
            (fun x ↦ -μ + ε * q * |x| ^ (q - 1)) hu.2
            (continuous_planarForceQ_of_pos μ ε hq0).continuousOn
            (fun x hx ↦ hasDerivAt_planarForceQ_of_ne_zero μ ε
              (by linarith [hu.1, hx.1, hc] : x ≠ 0))
          have hcu : 0 < c - u := sub_pos.mpr hu.2
          have h1 := (div_eq_iff hcu.ne').mp hslope.symm; rw [hQc, zero_sub] at h1
          rw [show planarForceQ μ ε q u = -((-μ + ε * q * |ξ| ^ (q - 1)) * (c - u)) by linarith,
            abs_neg, abs_mul, abs_of_pos hcu]
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs _ ▸ hK ξ ⟨hu.1.trans hξ.1.le, hξ.2.le⟩).trans (le_max_left _ _))
            hcu.le⟩
    obtain ⟨t₀, ht₀⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous
      (show (0 : ℝ) ∈ Icc m M from ⟨hm_le_zero, hM_ge_zero⟩)
    have hsm := strictMono_heteroclinicSol hc
      (continuous_planarPotentialU_of_neg_one_lt μ ε (q := q) (by linarith)) hlt_c hdiv
    obtain ⟨s, hs | hs⟩ := heteroclinicSol_unique_shift hc (hasDerivAt_planarPotentialU μ ε hq0)
      (planarPotentialU_neg μ ε q) hlt_c hdiv hw.hasDerivAt hw.hasDerivAt_deriv
      (by rw [← planarEnergyE_apply, hE t₀, ← hUcE]) (by rw [ht₀]; exact ⟨by linarith, hc⟩)
    · have h1 := hper 0; rw [hs, hs] at h1; exact (hsm (by linarith : 0 - s < 0 + T - s)).ne' h1
    · have h1 := hper 0; rw [hs, hs] at h1; exact (hsm (by linarith : s - (0 + T) < s - 0)).ne h1
  have hltM : ∀ x ∈ Ico 0 M, planarPotentialU μ ε q x < planarPotentialU μ ε q M :=
    fun x hx ↦ hUmono ⟨hx.1, hx.2.le.trans hM_lt_c.le⟩ ⟨hM_pos.le, hM_lt_c.le⟩ hx.2
  have hUM_pos : 0 < planarPotentialU μ ε q M := by
    have h0 := hltM 0 ⟨le_rfl, hM_pos⟩; rwa [planarPotentialU_zero (by linarith)] at h0
  obtain ⟨hper_eq, t₀, ht₀⟩ := symm_shift_and_period hq0 hM_pos hltM (hQneg M ⟨hM_pos, hM_lt_c⟩)
    hw (t₁ := tmax) (by rw [hE tmax, ← hUM]) ⟨by linarith, le_rfl⟩
  exact ⟨⟨⟨tmax, hM_pos⟩, ⟨tmin, by linarith⟩⟩,
    fun t ↦ by
      rw [hE t, ← hUM]
      exact ⟨hUM_pos, hUmono ⟨hM_pos.le, hM_lt_c.le⟩ ⟨hc.le, le_rfl⟩ hM_lt_c⟩,
    fun t ↦ abs_lt.mpr ⟨by linarith [(hbd t).1], (hbd t).2.trans_lt hM_lt_c⟩,
    M, ⟨hM_pos, hM_lt_c⟩, hper_eq, t₀, ht₀⟩

private lemma doubleWell_geom {μ q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q) :
    μ ≠ 0 ∧ q ≠ 1 ∧ 0 < planarCriticalPoint μ q ∧
      planarCriticalPoint μ q < planarZeroIntercept μ q :=
  have hμ : μ ≠ 0 := fun h ↦ by simp [h] at hμq
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hμq
  ⟨hμ, hq1, planarCriticalPoint_pos hμ, planarCriticalPoint_lt_planarZeroIntercept hμ hq0 hq1⟩

private lemma doubleWell_potential_facts {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    (∀ x ∈ Icc 0 (planarZeroIntercept μ q), planarPotentialU μ ε q x ≤ 0) ∧
      StrictMonoOn (planarPotentialU μ ε q) (Ici (planarCriticalPoint μ q)) ∧
      (∀ x : ℝ, planarCriticalPoint μ q < x → planarForceQ μ ε q x < 0) ∧
      (∀ b : ℝ, planarZeroIntercept μ q < b →
        0 < planarPotentialU μ ε q b ∧
        ∀ x ∈ Ico 0 b, planarPotentialU μ ε q x < planarPotentialU μ ε q b) := by
  obtain ⟨hμ, hq1, hc, hcx⟩ := doubleWell_geom hμq hq0
  set c := planarCriticalPoint μ q; set xs := planarZeroIntercept μ q
  have hUxs := planarPotentialU_planarZeroIntercept hμ (by linarith : -1 < q) hq1 hε
  have hU_nonpos : ∀ x ∈ Icc 0 xs, planarPotentialU μ ε q x ≤ 0 := fun x hx ↦ by
    rcases le_total x c with hxc | hcx'
    · have := (strictAntiOn_positiveEnergyOffset hμq hq0 hε).antitoneOn ⟨le_rfl, hc.le⟩
        ⟨hx.1, hxc⟩ hx.1
      rw [positiveEnergyOffset_apply, positiveEnergyOffset_apply,
        planarPotentialU_zero (by linarith)] at this; linarith
    · have := (strictMonoOn_positiveEnergyOffset hμq hq0 hε).monotoneOn hcx' hcx.le hx.2
      rw [positiveEnergyOffset_apply, positiveEnergyOffset_apply, hUxs] at this; linarith
  have hUmono : StrictMonoOn (planarPotentialU μ ε q) (Ici c) := fun x hx y hy hxy ↦ by
    have := strictMonoOn_positiveEnergyOffset hμq hq0 hε hx hy hxy
    rw [positiveEnergyOffset_apply, positiveEnergyOffset_apply] at this; linarith
  have hQ_tail : ∀ x : ℝ, c < x → planarForceQ μ ε q x < 0 := fun x hx ↦ by
    linarith [(hasDerivAt_planarPotentialU_of_pos μ ε hq0 (hc.trans hx)).unique
      (hasDerivAt_planarPotentialU μ ε hq0 x),
      planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hx]
  refine ⟨hU_nonpos, hUmono, hQ_tail, fun b hbx ↦ ?_⟩
  have hUb_pos : 0 < planarPotentialU μ ε q b := hUxs ▸ hUmono hcx.le (hcx.trans hbx).le hbx
  exact ⟨hUb_pos, fun x hx ↦ (le_or_gt x xs).elim
    (fun hle ↦ (hU_nonpos x ⟨hx.1, hle⟩).trans_lt hUb_pos)
    (fun hgt ↦ hUmono (hcx.trans hgt).le (hcx.trans hbx).le hx.2)⟩

private lemma doubleWell_symm_orbit {μ ε q b : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hbx : planarZeroIntercept μ q < b) :
    let w := symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b
    IsAngularODESol μ ε q w ∧ (∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0) ∧
      (∀ t, 0 < planarEnergyE μ ε q (w t) (deriv w t)) ∧
      IsLeastPosPeriod (signChangingTimeMap μ ε q b) w := by
  obtain ⟨_, _, hc, hcx⟩ := doubleWell_geom hμq hq0
  have hb0 : 0 < b := (hc.trans hcx).trans hbx
  obtain ⟨_, _, hQ_tail, hwell⟩ := doubleWell_potential_facts hμq hq0 hε
  obtain ⟨hUb_pos, hlt⟩ := hwell b hbx
  have hQb := hQ_tail b (hcx.trans hbx)
  have hsc := signChanging_symmPeriodicSol hq0 hb0 hlt hQb
  refine ⟨isAngularODESol_symmPeriodicSol hq0 hb0 hlt hQb, hsc.1, hsc.2, fun t ↦ ?_,
    isLeastPosPeriod_symmPeriodicSol hq0 hb0 hlt hQb⟩
  rw [planarEnergyE_symmPeriodicSol hq0 hb0 hlt hQb t]; exact hUb_pos

private lemma periodic_signChanging_of_doubleWell_energy_pos {μ ε q T : ℝ} {w : ℝ → ℝ}
    (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q) (hε : ε * |μ| = μ)
    (hw : IsAngularODESol μ ε q w) (hEpos : ∀ t, 0 < planarEnergyE μ ε q (w t) (deriv w t))
    (hT : 0 < T) (hper : Function.Periodic w T) :
    ((∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0)) ∧
      ∃ b : ℝ, planarZeroIntercept μ q < b ∧
        IsLeastPosPeriod (signChangingTimeMap μ ε q b) w ∧
        ∃ t₀ : ℝ, ∀ t, w t =
          symmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q b) b (t + t₀) := by
  obtain ⟨_, _, hc, hcx⟩ := doubleWell_geom hμq hq0
  set xs := planarZeroIntercept μ q
  obtain ⟨hU_nonpos, hUmono, hQ_tail, hwell⟩ := doubleWell_potential_facts hμq hq0 hε
  obtain ⟨tmin, tmax, _, ⟨_, hQmin⟩, ⟨_, hQmax⟩, ⟨hUm, hUM⟩, _, hE⟩ :=
    exists_min_max_of_isAngularODESol_periodic hq0 hw hT hper
  set m := w tmin; set M := w tmax; set E := planarEnergyE μ ε q (w 0) (deriv w 0)
  have habs_gt : ∀ x : ℝ, planarPotentialU μ ε q x = E → xs < |x| := fun x hUx ↦ by
    by_contra hle; push Not at hle
    have h1 := hU_nonpos |x| ⟨abs_nonneg x, hle⟩
    have hE0 : 0 < E := hEpos 0
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h, hUx] at h1; linarith
    · rw [abs_of_neg h, planarPotentialU_neg, hUx] at h1; linarith
  have hm_abs := habs_gt m hUm; have hM_abs := habs_gt M hUM
  have hM_pos : xs < M := by
    by_contra hle; push Not at hle
    have hlt : M < -xs := by rcases lt_abs.mp hM_abs with h | h <;> linarith
    have := hQ_tail (-M) (hcx.trans (by linarith)); rw [planarForceQ_neg] at this; linarith
  have hm_neg : m < -xs := by
    by_contra hle; push Not at hle
    have hgt : xs < m := by rcases lt_abs.mp hm_abs with h | h <;> linarith
    linarith [hQ_tail m (hcx.trans hgt)]
  have hm_eq : -m = M := hUmono.injOn (hcx.trans (by linarith)).le (hcx.trans hM_pos).le
    (by rw [planarPotentialU_neg, hUm, hUM])
  have hM0 : 0 < M := (hc.trans hcx).trans hM_pos
  obtain ⟨hper_eq, t₀, ht₀⟩ := symm_shift_and_period hq0 hM0 (hwell M hM_pos).2
    (hQ_tail M (hcx.trans hM_pos)) hw (t₁ := tmax) (by rw [hE tmax, ← hUM]) ⟨by linarith, le_rfl⟩
  exact ⟨⟨⟨tmax, hM0⟩, ⟨tmin, by linarith⟩⟩, M, hM_pos, hper_eq, t₀, ht₀⟩

private lemma periodic_pos_of_doubleWell_pos {μ ε q T : ℝ} {w : ℝ → ℝ}
    (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q) (hε : ε * |μ| = μ)
    (hw : IsAngularODESol μ ε q w) (hwpos : ∀ t, 0 < w t)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ∃ s ∈ Ioo 0 (planarThresholdGamma μ ε q),
      IsLeastPosPeriod (positiveOrbitTimeMap μ ε q s) w ∧
      ∃ t₀ : ℝ, ∀ t, w t =
        asymmPeriodicSol (planarPotentialU μ ε q)
          (planarPotentialU μ ε q (planarCriticalPoint μ q) + s ^ 2)
          (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) (t + t₀) := by
  obtain ⟨_, _, hc, hcx⟩ := doubleWell_geom hμq hq0
  set c := planarCriticalPoint μ q; set xs := planarZeroIntercept μ q
  obtain ⟨tmin, tmax, hbd, ⟨_, hQmin⟩, ⟨_, hQmax⟩, ⟨hUm, hUM⟩, _, hE⟩ :=
    exists_min_max_of_isAngularODESol_periodic hq0 hw hT hper
  set m := w tmin; set M := w tmax
  have hm0 : 0 < m := hwpos tmin; have hmM : m < M := lt_of_min_max_of_ne hbd hne
  have hm_le_c : m ≤ c := by_contra fun h ↦ by
    linarith [(hasDerivAt_planarPotentialU_of_pos μ ε hq0 hm0).unique
      (hasDerivAt_planarPotentialU μ ε hq0 m),
      planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε (lt_of_not_ge h)]
  have hc_le_M : c ≤ M := by_contra fun h ↦ by
    linarith [(hasDerivAt_planarPotentialU_of_pos μ ε hq0 (hwpos tmax)).unique
      (hasDerivAt_planarPotentialU μ ε hq0 M),
      planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε (hwpos tmax) (lt_of_not_ge h)]
  have hm_lt_c : m < c := lt_of_le_of_ne hm_le_c fun hmc ↦ by
    have hlt := strictMonoOn_positiveEnergyOffset hμq hq0 hε le_rfl hc_le_M
      (by linarith : c < M)
    rw [positiveEnergyOffset_planarCriticalPoint, positiveEnergyOffset_apply, hUM, ← hUm, hmc]
      at hlt
    linarith
  have hc_lt_M : c < M := lt_of_le_of_ne hc_le_M fun hcM ↦ by
    have hlt := strictAntiOn_positiveEnergyOffset hμq hq0 hε ⟨hm0.le, hm_lt_c.le⟩
      ⟨hc.le, le_rfl⟩ hm_lt_c
    rw [positiveEnergyOffset_planarCriticalPoint, positiveEnergyOffset_apply, hUm, ← hUM, ← hcM]
      at hlt
    linarith
  have hEm_pos := positiveEnergyOffset_pos_of_ne_critical hμq hq0 hε hm0 hm_lt_c.ne
  have hEm_lt : positiveEnergyOffset μ ε q m < planarThresholdGamma μ ε q ^ 2 := by
    rw [← positiveEnergyOffset_zero hμq hq0 hε]
    exact strictAntiOn_positiveEnergyOffset hμq hq0 hε ⟨le_rfl, hc.le⟩ ⟨hm0.le, hm_lt_c.le⟩ hm0
  set s := Real.sqrt (positiveEnergyOffset μ ε q m)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hEm_pos
  have hsγ : s < planarThresholdGamma μ ε q := by
    rw [← Real.sqrt_sq (planarThresholdGamma_pos_of_well hμq hq0 hε).le]
    exact Real.sqrt_lt_sqrt hEm_pos.le hEm_lt
  have hs2 : s ^ 2 = positiveEnergyOffset μ ε q m := Real.sq_sqrt hEm_pos.le
  have hM_lt_xs : M < xs := by_contra fun hle ↦ by
    push Not at hle
    have hge := (strictMonoOn_positiveEnergyOffset hμq hq0 hε).monotoneOn hcx.le
      (hcx.le.trans hle) hle
    rw [positiveEnergyOffset_planarZeroIntercept hμq hq0 hε, positiveEnergyOffset_apply,
      hUM, ← hUm] at hge
    rw [positiveEnergyOffset_apply] at hEm_lt; linarith
  have hm_branch := lowerTurningBranch_eq_of_mem_Ioo hμq hq0 hε hs0 hsγ ⟨hm0, hm_lt_c⟩ hs2.symm
  have hM_branch := upperTurningBranch_eq_of_mem_Ioo hμq hq0 hε hs0 hsγ ⟨hc_lt_M, hM_lt_xs⟩ (by
    rw [hs2, positiveEnergyOffset_apply, positiveEnergyOffset_apply, hUm, hUM])
  obtain ⟨t₀, ht₀⟩ := exists_shift_eq_asymmPeriodicSol hμq hq0 hε hs0 hsγ hw (t₁ := tmin)
    (by rw [hE tmin, hs2, positiveEnergyOffset_apply, hUm]; ring)
    (by rw [hm_branch, hM_branch]; exact ⟨le_rfl, hmM.le⟩)
  have hper_eq := (isLeastPosPeriod_asymmPeriodicSol hμq hq0 hε hs0 hsγ).shift t₀
  rw [show (fun t ↦ asymmPeriodicSol (planarPotentialU μ ε q) (planarPotentialU μ ε q c + s ^ 2)
    (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) (t + t₀)) = w
    from funext fun t ↦ (ht₀ t).symm] at hper_eq
  exact ⟨s, ⟨hs0, hsγ⟩, hper_eq, t₀, ht₀⟩

private lemma exists_pos_two_pi_of_doubleWell_iff {μ ε q : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) :
    (∃ w, IsAngularODESol μ ε q w ∧ (∀ t, 0 < w t) ∧ (∃ t₁ t₂, w t₁ ≠ w t₂) ∧
        Function.Periodic w (2 * Real.pi)) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ ε q) ∧
        positiveOrbitTimeMap μ ε q s = 2 * Real.pi / (k : ℝ) := by
  constructor
  · rintro ⟨w, hw, hwpos, hne, hper⟩
    obtain ⟨s, hs, hTs, _⟩ :=
      periodic_pos_of_doubleWell_pos hμq hq0 hε hw hwpos hne (by positivity) hper
    obtain ⟨k, hk, hTk⟩ := exists_nat_div_eq_of_isLeastPosPeriod_two_pi hTs hper
    exact ⟨k, hk, s, ⟨hs, hTk⟩, fun s' ⟨hs', hTk'⟩ ↦
      (strictMonoOn_positiveOrbitTimeMap hμq hq0 hε).injOn hs' hs (hTk'.trans hTk.symm)⟩
  · rintro ⟨k, hk, s, ⟨hs, heq⟩, _⟩
    have hT : IsLeastPosPeriod (2 * Real.pi / k) _ :=
      heq ▸ isLeastPosPeriod_asymmPeriodicSol hμq hq0 hε hs.1 hs.2
    exact ⟨_, isAngularODESol_asymmPeriodicSol hμq hq0 hε hs.1 hs.2,
      asymmPeriodicSol_pos hμq hq0 hε hs.1 hs.2, hT.exists_ne,
      periodic_two_pi_of_two_pi_div hk hT.periodic⟩

private lemma exists_mode_iff_existsUnique_of_injOn {S : Set ℝ} {τ : ℝ → ℝ} {P : (ℝ → ℝ) → Prop}
    {T : ℝ} (hinj : InjOn τ S)
    (hmp : ∀ w, P w → IsLeastPosPeriod T w → ∃ p ∈ S, IsLeastPosPeriod (τ p) w)
    (hmpr : ∀ p ∈ S, ∃ w, P w ∧ IsLeastPosPeriod (τ p) w) :
    (∃ w, P w ∧ IsLeastPosPeriod T w) ↔ ∃! p : ℝ, p ∈ S ∧ τ p = T := by
  constructor
  · rintro ⟨w, hP, hT⟩
    obtain ⟨p, hp, hTp⟩ := hmp w hP hT
    have heq : τ p = T := hTp.eq_of_isLeastPosPeriod hT
    exact ⟨p, ⟨hp, heq⟩, fun p' ⟨hp', heq'⟩ ↦ hinj hp' hp (heq'.trans heq.symm)⟩
  · rintro ⟨p, ⟨hp, heq⟩, _⟩
    obtain ⟨w, hP, hTp⟩ := hmpr p hp
    exact ⟨w, hP, heq ▸ hTp⟩

private lemma unique_shift_of_injOn {S : Set ℝ} {τ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {T : ℝ} {w₁ w₂ : ℝ → ℝ} (hinj : InjOn τ S)
    (h₁ : ∃ p ∈ S, IsLeastPosPeriod (τ p) w₁ ∧ ∃ t₀, ∀ t, w₁ t = F p (t + t₀))
    (h₂ : ∃ p ∈ S, IsLeastPosPeriod (τ p) w₂ ∧ ∃ t₀, ∀ t, w₂ t = F p (t + t₀))
    (hT₁ : IsLeastPosPeriod T w₁) (hT₂ : IsLeastPosPeriod T w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) := by
  obtain ⟨p₁, hp₁, hTp₁, hs₁⟩ := h₁; obtain ⟨p₂, hp₂, hTp₂, hs₂⟩ := h₂
  have hp : p₁ = p₂ :=
    hinj hp₁ hp₂ ((hTp₁.eq_of_isLeastPosPeriod hT₁).trans (hTp₂.eq_of_isLeastPosPeriod hT₂).symm)
  subst hp; exact exists_shift_of_eq_shift hs₁ hs₂

private lemma exists_pos_mode_iff_existsUnique_timeMap {μ ε q : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (k : ℕ) :
    (∃ w, IsAngularODESol μ ε q w ∧ (∀ t, 0 < w t) ∧ IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      ∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ ε q) ∧
        positiveOrbitTimeMap μ ε q s = 2 * Real.pi / (k : ℝ) := by
  simpa [and_assoc] using exists_mode_iff_existsUnique_of_injOn
    (P := fun w ↦ IsAngularODESol μ ε q w ∧ ∀ t, 0 < w t)
    (strictMonoOn_positiveOrbitTimeMap hμq hq0 hε).injOn
    (fun _ ⟨hw, hpos⟩ hT ↦ let ⟨s, hs, hTs, _⟩ :=
      periodic_pos_of_doubleWell_pos hμq hq0 hε hw hpos hT.exists_ne hT.pos hT.periodic
      ⟨s, hs, hTs⟩)
    (fun _ hs ↦ ⟨_, ⟨isAngularODESol_asymmPeriodicSol hμq hq0 hε hs.1 hs.2,
      asymmPeriodicSol_pos hμq hq0 hε hs.1 hs.2⟩,
      isLeastPosPeriod_asymmPeriodicSol hμq hq0 hε hs.1 hs.2⟩)

private lemma exists_mode_neg_one_nonneg_iff_existsUnique {μ q : ℝ} (hμ : 0 ≤ μ) (hq : 0 < q)
    (hinj : InjOn (signChangingTimeMap μ (-1) q) (Ioi 0)) (k : ℕ) :
    (∃ w, IsAngularODESol μ (-1) q w ∧ IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      ∃! b : ℝ, 0 < b ∧ signChangingTimeMap μ (-1) q b = 2 * Real.pi / k :=
  exists_mode_iff_existsUnique_of_injOn hinj
    (fun _ hw hT ↦ let ⟨_, _, b, hb, hTb, _⟩ :=
      periodic_signChanging_of_neg_one_nonneg hμ hq hw hT.exists_ne hT.pos hT.periodic
      ⟨b, hb, hTb⟩)
    (fun _ hb ↦ ⟨_, neg_one_nonneg_symm_orbit hμ hq hb⟩)

/-! ### 3. Exhaustive Periodic Classification: Cases (b), (c), (d), (e), (f) -/

/-- Case (b) (`ε = -1, 1 < q, 0 ≤ μ`): every nonconstant periodic classical solution is
sign-changing with strictly positive energy. -/
theorem signChanging_and_energy_pos_of_periodic_neg_one_of_one_lt_nonneg {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hq : 1 < q) (hw : IsAngularODESol μ (-1) q w)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ((∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0)) ∧
      ∀ t, 0 < planarEnergyE μ (-1) q (w t) (deriv w t) :=
  let h := periodic_signChanging_of_neg_one_nonneg hμ (zero_lt_one.trans hq) hw hne hT hper
  ⟨h.1, h.2.1⟩

/-- Case (b) (`ε = -1, 1 < q, 0 ≤ μ`): a mode-`k` classical solution exists iff `√μ < k`. -/
theorem exists_isAngularODESol_mode_neg_one_of_one_lt_nonneg_iff {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (∃ w, IsAngularODESol μ (-1) q w ∧ IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      Real.sqrt μ < (k : ℝ) := by
  rw [exists_mode_neg_one_nonneg_iff_existsUnique hμ (zero_lt_one.trans hq)
    (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg hμ hq).injOn k]
  rcases hμ.eq_or_lt with rfl | hμpos
  · rw [Real.sqrt_zero]
    exact ⟨fun _ ↦ Nat.cast_pos.mpr hk,
      fun _ ↦ existsUnique_signChangingTimeMap_zero_neg_one_eq_two_pi_div_of_one_lt hq hk⟩
  · exact existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_one_lt_pos hμpos hq hk

/-- Case (b) (`ε = -1, 1 < q, 0 ≤ μ`): mode-`k` classical solutions are unique up to time shift. -/
theorem unique_shift_isAngularODESol_mode_neg_one_of_one_lt_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ (-1) q w₁) (hw₂ : IsAngularODESol μ (-1) q w₂)
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg hμ hq).injOn
    (periodic_signChanging_of_neg_one_nonneg hμ (zero_lt_one.trans hq)
      hw₁ hT₁.exists_ne hT₁.pos hT₁.periodic).2.2
    (periodic_signChanging_of_neg_one_nonneg hμ (zero_lt_one.trans hq)
      hw₂ hT₂.exists_ne hT₂.pos hT₂.periodic).2.2 hT₁ hT₂

/-- Case (c) (`ε = -1, 1 < q, μ < 0`): no nonconstant periodic classical solution has zero
energy. -/
theorem energy_ne_zero_of_nonconstant_periodic_neg_one_of_one_lt_neg {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : μ < 0) (hq : 1 < q) (hw : IsAngularODESol μ (-1) q w)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ∀ t, planarEnergyE μ (-1) q (w t) (deriv w t) ≠ 0 := by
  obtain ⟨tmin, tmax, hbd, _, _, ⟨hUm, hUM⟩, _, hE⟩ :=
    exists_min_max_of_isAngularODESol_periodic (zero_lt_one.trans hq) hw hT hper
  intro t hEt
  have hE0 : planarEnergyE μ (-1) q (w 0) (deriv w 0) = 0 := by rw [← hE t, hEt]
  have hzero : ∀ s, w s = 0 → False := fun s hws ↦ by
    have hd0 : deriv w s = 0 := by
      have := hE s; rw [hE0, planarEnergyE_apply, hws, planarPotentialU_zero (by linarith)] at this
      exact sq_eq_zero_iff.mp (by linarith)
    have h0 := hw.eq_of_eq_at hq (isAngularODESol_zero μ (-1) q) hws (by simpa using hd0)
    obtain ⟨t₁, t₂, hne'⟩ := hne; exact hne' (by rw [h0 t₁, h0 t₂]; rfl)
  have hUm0 : planarPotentialU μ (-1) q (w tmin) = 0 := hUm.trans hE0
  have hUM0 : planarPotentialU μ (-1) q (w tmax) = 0 := hUM.trans hE0
  rw [planarPotentialU_neg_one_eq_zero_iff_of_mu_neg hμ (by linarith) hq.ne'] at hUm0 hUM0
  have hmM : w tmin < w tmax := lt_of_min_max_of_ne hbd hne
  have hxs : 0 < planarZeroIntercept μ q := planarZeroIntercept_pos hμ.ne (by linarith)
  rcases hUm0 with hm0 | hmxs | hmxs
  · exact hzero tmin hm0
  · rcases hUM0 with hM0 | hMxs | hMxs <;> [exact hzero tmax hM0; linarith; linarith]
  · rcases hUM0 with hM0 | hMxs | hMxs
    · exact hzero tmax hM0
    · obtain ⟨s, hs⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous
        (show (0 : ℝ) ∈ Icc (w tmin) (w tmax) by rw [hmxs, hMxs]; exact ⟨by linarith, hxs.le⟩)
      exact hzero s hs
    · linarith

private lemma energy_pos_of_signChanging_case_c {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : μ < 0) (hq : 1 < q) (hw : IsAngularODESol μ (-1) q w)
    (hpos : ∃ t₁, 0 < w t₁) (hneg : ∃ t₂, w t₂ < 0)
    (hT : 0 < T) (hper : Function.Periodic w T) :
    ∀ t, 0 < planarEnergyE μ (-1) q (w t) (deriv w t) := by
  obtain ⟨t₁, ht₁⟩ := hpos; obtain ⟨t₂, ht₂⟩ := hneg
  obtain ⟨s, hs⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous
    (show (0 : ℝ) ∈ Icc (w t₂) (w t₁) from ⟨ht₂.le, ht₁.le⟩)
  have hEs_nn : 0 ≤ planarEnergyE μ (-1) q (w s) (deriv w s) := by
    rw [planarEnergyE_apply, hs, planarPotentialU_zero (by linarith), add_zero]; exact sq_nonneg _
  intro t
  have heq := planarEnergyE_eq_const_of_isPlanarSystemSol (zero_lt_one.trans hq)
    hw.isPlanarSystemSol t s
  exact lt_of_le_of_ne (heq ▸ hEs_nn)
    (energy_ne_zero_of_nonconstant_periodic_neg_one_of_one_lt_neg hμ hq hw
      ⟨t₁, t₂, (ht₂.trans ht₁).ne'⟩ hT hper t).symm

/-- Case (c)(i) (`ε = -1, 1 < q, μ < 0`): a sign-changing mode-`k` classical solution exists for
every integer `k ≥ 1`. -/
theorem exists_signChanging_isAngularODESol_mode_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃ w, IsAngularODESol μ (-1) q w ∧ (∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0) ∧
      IsLeastPosPeriod (2 * Real.pi / k) w := by
  obtain ⟨b, ⟨hbx, heq⟩, _⟩ :=
    existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_one_lt_neg hμ hq hk
  have h := doubleWell_symm_orbit (ε := -1) (by nlinarith) (zero_lt_one.trans hq)
    (by rw [abs_of_neg hμ]; ring) hbx
  exact ⟨_, h.1, h.2.1, h.2.2.1, heq ▸ h.2.2.2.2⟩

/-- Case (c)(i) (`ε = -1, 1 < q, μ < 0`): sign-changing mode-`k` classical solutions are unique up
to time shift. -/
theorem unique_shift_signChanging_isAngularODESol_mode_neg_one_of_one_lt_neg {μ q : ℝ}
    (hμ : μ < 0) (hq : 1 < q) {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ (-1) q w₁) (hw₂ : IsAngularODESol μ (-1) q w₂)
    (hpos₁ : ∃ t, 0 < w₁ t) (hneg₁ : ∃ t, w₁ t < 0)
    (hpos₂ : ∃ t, 0 < w₂ t) (hneg₂ : ∃ t, w₂ t < 0)
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq).injOn
    (periodic_signChanging_of_doubleWell_energy_pos (by nlinarith) (zero_lt_one.trans hq)
      (by rw [abs_of_neg hμ]; ring) hw₁
      (energy_pos_of_signChanging_case_c hμ hq hw₁ hpos₁ hneg₁ hT₁.pos hT₁.periodic)
      hT₁.pos hT₁.periodic).2
    (periodic_signChanging_of_doubleWell_energy_pos (by nlinarith) (zero_lt_one.trans hq)
      (by rw [abs_of_neg hμ]; ring) hw₂
      (energy_pos_of_signChanging_case_c hμ hq hw₂ hpos₂ hneg₂ hT₂.pos hT₂.periodic)
      hT₂.pos hT₂.periodic).2 hT₁ hT₂

/-- Case (c)(ii) (`ε = -1, 1 < q, μ < 0`): a strictly positive mode-`k` classical solution exists
for `k ≥ 1` (including `k = 1`) iff `k < √(-μ(q - 1))`. -/
theorem exists_pos_isAngularODESol_mode_neg_one_of_one_lt_neg_iff {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (∃ w, IsAngularODESol μ (-1) q w ∧ (∀ t, 0 < w t) ∧ IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      (k : ℝ) < Real.sqrt (-μ * (q - 1)) := by
  rw [exists_pos_mode_iff_existsUnique_timeMap (by nlinarith) (zero_lt_one.trans hq)
    (by rw [abs_of_neg hμ]; ring) k]
  exact existsUnique_positiveOrbitTimeMap_mode_of_neg_one_one_lt_iff hμ hq hk

/-- Case (c)(ii) (`ε = -1, 1 < q, μ < 0`): strictly positive mode-`k` classical solutions are
unique up to time shift. -/
theorem unique_shift_pos_isAngularODESol_mode_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ (-1) q w₁) (hw₂ : IsAngularODESol μ (-1) q w₂)
    (hpos₁ : ∀ t, 0 < w₁ t) (hpos₂ : ∀ t, 0 < w₂ t)
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn (strictMonoOn_positiveOrbitTimeMap (by nlinarith) (zero_lt_one.trans hq)
      (by rw [abs_of_neg hμ]; ring)).injOn
    (periodic_pos_of_doubleWell_pos (by nlinarith) (zero_lt_one.trans hq)
      (by rw [abs_of_neg hμ]; ring) hw₁ hpos₁ hT₁.exists_ne hT₁.pos hT₁.periodic)
    (periodic_pos_of_doubleWell_pos (by nlinarith) (zero_lt_one.trans hq)
      (by rw [abs_of_neg hμ]; ring) hw₂ hpos₂ hT₂.exists_ne hT₂.pos hT₂.periodic) hT₁ hT₂

/-- Case (c)(ii) (`ε = -1, 1 < q, μ < 0`): nonconstant strictly positive `2π`-periodic classical
solutions exist iff `1 < -μ * (q - 1)`. -/
theorem exists_nonconstant_pos_periodic_two_pi_neg_one_of_one_lt_neg_iff {μ q : ℝ}
    (hμ : μ < 0) (hq : 1 < q) :
    (∃ w, IsAngularODESol μ (-1) q w ∧ (∀ t, 0 < w t) ∧ (∃ t₁ t₂, w t₁ ≠ w t₂) ∧
        Function.Periodic w (2 * Real.pi)) ↔
      1 < -μ * (q - 1) := by
  rw [exists_pos_two_pi_of_doubleWell_iff (by nlinarith) (zero_lt_one.trans hq)
    (by rw [abs_of_neg hμ]; ring)]
  constructor
  · rintro ⟨k, hk, hu⟩
    have hlt := (existsUnique_positiveOrbitTimeMap_mode_of_neg_one_one_lt_iff hμ hq hk).mp hu
    have h1 : (1 : ℝ) < Real.sqrt (-μ * (q - 1)) := lt_of_le_of_lt (Nat.one_le_cast.mpr hk) hlt
    nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ -μ * (q - 1))]
  · intro hlt
    refine ⟨1, le_rfl,
      (existsUnique_positiveOrbitTimeMap_mode_of_neg_one_one_lt_iff hμ hq le_rfl).mpr ?_⟩
    rw [Nat.cast_one, Real.lt_sqrt zero_le_one]; linarith

/-- Case (d) (`ε = 1, 1 < q, 0 < μ`): every nonconstant periodic classical solution is
sign-changing with `0 < E < U(c)` and `|w(t)| < c`. -/
theorem signChanging_and_bound_of_periodic_pos_one_of_one_lt {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : 0 < μ) (hq : 1 < q) (hw : IsAngularODESol μ 1 q w)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ((∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0)) ∧
      (∀ t, 0 < planarEnergyE μ 1 q (w t) (deriv w t) ∧
        planarEnergyE μ 1 q (w t) (deriv w t) <
          planarPotentialU μ 1 q (planarCriticalPoint μ q)) ∧
      ∀ t, |w t| < planarCriticalPoint μ q :=
  let h := periodic_signChanging_of_hill (by nlinarith) (zero_lt_one.trans hq)
    (by rw [one_mul, abs_of_pos hμ]) hw hne hT hper
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Case (d) (`ε = 1, 1 < q, 0 < μ`): a mode-`k` classical solution exists iff `k < √μ`. -/
theorem exists_isAngularODESol_mode_pos_one_of_one_lt_iff {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q)
    {k : ℕ} (hk : 1 ≤ k) :
    (∃ w, IsAngularODESol μ 1 q w ∧ IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      (k : ℝ) < Real.sqrt μ := by
  have hμq : 0 < μ * (q - 1) := by nlinarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hε : (1 : ℝ) * |μ| = μ := by rw [one_mul, abs_of_pos hμ]
  rw [← existsUnique_signChangingTimeMap_pos_one_eq_two_pi_div_of_one_lt hμ hq hk]
  exact exists_mode_iff_existsUnique_of_injOn
    (strictMonoOn_signChangingTimeMap_pos_one_of_one_lt hμ hq).injOn
    (fun _ hw hT ↦ let ⟨_, _, _, b, hb, hTb, _⟩ :=
      periodic_signChanging_of_hill hμq hq0 hε hw hT.exists_ne hT.pos hT.periodic
      ⟨b, hb, hTb⟩)
    (fun _ hb ↦ ⟨_, hill_symm_orbit hμq hq0 hε hb⟩)

/-- Case (d) (`ε = 1, 1 < q, 0 < μ`): mode-`k` classical solutions are unique up to time shift. -/
theorem unique_shift_isAngularODESol_mode_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q)
    {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ 1 q w₁) (hw₂ : IsAngularODESol μ 1 q w₂)
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn (strictMonoOn_signChangingTimeMap_pos_one_of_one_lt hμ hq).injOn
    (periodic_signChanging_of_hill (by nlinarith) (zero_lt_one.trans hq)
      (by rw [one_mul, abs_of_pos hμ]) hw₁ hT₁.exists_ne hT₁.pos hT₁.periodic).2.2.2
    (periodic_signChanging_of_hill (by nlinarith) (zero_lt_one.trans hq)
      (by rw [one_mul, abs_of_pos hμ]) hw₂ hT₂.exists_ne hT₂.pos hT₂.periodic).2.2.2 hT₁ hT₂

/-- Case (d) (`ε = 1, 1 < q, 0 < μ`): nonconstant `2π`-periodic classical solutions exist iff
`1 < μ`. -/
theorem exists_nonconstant_periodic_two_pi_pos_one_of_one_lt_iff {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    (∃ w, IsAngularODESol μ 1 q w ∧ (∃ t₁ t₂, w t₁ ≠ w t₂) ∧
        Function.Periodic w (2 * Real.pi)) ↔
      1 < μ := by
  constructor
  · rintro ⟨w, hw, hne, hper⟩
    obtain ⟨_, _, _, _, _, hTb, _⟩ := periodic_signChanging_of_hill (by nlinarith)
      (zero_lt_one.trans hq) (by rw [one_mul, abs_of_pos hμ]) hw hne (by positivity) hper
    obtain ⟨k, hk, hTk⟩ := exists_nat_div_eq_of_isLeastPosPeriod_two_pi hTb hper
    have hlt := (exists_isAngularODESol_mode_pos_one_of_one_lt_iff hμ hq hk).mp ⟨w, hw, hTk ▸ hTb⟩
    have h1 : (1 : ℝ) < Real.sqrt μ := lt_of_le_of_lt (Nat.one_le_cast.mpr hk) hlt
    nlinarith [Real.sq_sqrt hμ.le]
  · intro hμ1
    have h1 : ((1 : ℕ) : ℝ) < Real.sqrt μ := by
      rw [Nat.cast_one, Real.lt_sqrt zero_le_one]; linarith
    obtain ⟨w, hw, hT⟩ :=
      (exists_isAngularODESol_mode_pos_one_of_one_lt_iff hμ hq (k := 1) le_rfl).mpr h1
    exact ⟨w, hw, hT.exists_ne, by simpa using hT.periodic⟩

/-- Case (e) (`ε = -1, 0 < q < 1, 0 ≤ μ`): every nonconstant periodic classical solution is
sign-changing with strictly positive energy. -/
theorem signChanging_and_energy_pos_of_periodic_neg_one_of_lt_one_nonneg {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hq0 : 0 < q) (hw : IsAngularODESol μ (-1) q w)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ((∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0)) ∧
      ∀ t, 0 < planarEnergyE μ (-1) q (w t) (deriv w t) :=
  let h := periodic_signChanging_of_neg_one_nonneg hμ hq0 hw hne hT hper
  ⟨h.1, h.2.1⟩

/-- Case (e) (`ε = -1, 0 < q < 1, 0 ≤ μ`): a mode-`k` classical solution exists iff `√μ < k`. -/
theorem exists_isAngularODESol_mode_neg_one_of_lt_one_nonneg_iff {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃ w, IsAngularODESol μ (-1) q w ∧ IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      Real.sqrt μ < (k : ℝ) := by
  rw [exists_mode_neg_one_nonneg_iff_existsUnique hμ hq0
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg hμ (by linarith) hq1).injOn k]
  rcases hμ.eq_or_lt with rfl | hμpos
  · rw [Real.sqrt_zero]
    exact ⟨fun _ ↦ Nat.cast_pos.mpr hk, fun _ ↦
      existsUnique_signChangingTimeMap_zero_neg_one_eq_two_pi_div_of_lt_one (by linarith) hq1 hk⟩
  · exact existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_lt_one_pos
      hμpos (by linarith) hq1 hk

/-- Case (e) (`ε = -1, 0 < q < 1, 0 ≤ μ`): mode-`k` classical solutions are unique up to time
shift. -/
theorem unique_shift_isAngularODESol_mode_neg_one_of_lt_one_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ (-1) q w₁) (hw₂ : IsAngularODESol μ (-1) q w₂)
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg hμ (by linarith) hq1).injOn
    (periodic_signChanging_of_neg_one_nonneg hμ hq0 hw₁ hT₁.exists_ne hT₁.pos hT₁.periodic).2.2
    (periodic_signChanging_of_neg_one_nonneg hμ hq0 hw₂ hT₂.exists_ne hT₂.pos hT₂.periodic).2.2
    hT₁ hT₂

/-- Case (f) (`ε = -1, 0 < q < 1, μ < 0`): every nonconstant periodic classical solution is
sign-changing with `0 < E < U(c)` and `|w(t)| < c`. -/
theorem signChanging_and_bound_of_periodic_neg_one_of_lt_one_neg {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : μ < 0) (hq0 : 0 < q) (hq1 : q < 1) (hw : IsAngularODESol μ (-1) q w)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ((∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0)) ∧
      (∀ t, 0 < planarEnergyE μ (-1) q (w t) (deriv w t) ∧
        planarEnergyE μ (-1) q (w t) (deriv w t) <
          planarPotentialU μ (-1) q (planarCriticalPoint μ q)) ∧
      ∀ t, |w t| < planarCriticalPoint μ q :=
  let h := periodic_signChanging_of_hill (by nlinarith) hq0
    (by rw [abs_of_neg hμ]; ring) hw hne hT hper
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Case (f) (`ε = -1, 0 < q < 1, μ < 0`): a mode-`k` classical solution exists for every integer
`k ≥ 1`. -/
theorem exists_isAngularODESol_mode_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0) (hq0 : 0 < q)
    (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ w, IsAngularODESol μ (-1) q w ∧ IsLeastPosPeriod (2 * Real.pi / k) w := by
  obtain ⟨b, ⟨hb, heq⟩, _⟩ :=
    existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_lt_one_neg hμ hq0 hq1 hk
  have h := hill_symm_orbit (ε := -1) (by nlinarith) hq0 (by rw [abs_of_neg hμ]; ring) hb
  exact ⟨_, h.1, heq ▸ h.2⟩

/-- Case (f) (`ε = -1, 0 < q < 1, μ < 0`): mode-`k` classical solutions are unique up to time
shift. -/
theorem unique_shift_isAngularODESol_mode_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ (-1) q w₁) (hw₂ : IsAngularODESol μ (-1) q w₂)
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_neg hμ (by linarith) hq1).injOn
    (periodic_signChanging_of_hill (by nlinarith) hq0 (by rw [abs_of_neg hμ]; ring)
      hw₁ hT₁.exists_ne hT₁.pos hT₁.periodic).2.2.2
    (periodic_signChanging_of_hill (by nlinarith) hq0 (by rw [abs_of_neg hμ]; ring)
      hw₂ hT₂.exists_ne hT₂.pos hT₂.periodic).2.2.2 hT₁ hT₂

/-! ### 4. Case (g)(i)–(ii) (`ε = 1, 0 < q < 1, 0 < μ`) and Non-Vacuity Witnesses -/

/-- Case (g)(i) (`ε = 1, 0 < q < 1, 0 < μ`): a positive-energy sign-changing mode-`k` classical
solution exists iff `(1 - q) / 2 * √μ < k < √μ`. -/
theorem exists_signChanging_energy_pos_isAngularODESol_mode_pos_one_of_lt_one_iff {μ q : ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃ w, IsAngularODESol μ 1 q w ∧ (∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0) ∧
        (∀ t, 0 < planarEnergyE μ 1 q (w t) (deriv w t)) ∧
        IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      (1 - q) / 2 * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt μ := by
  have hμq : 0 < μ * (1 - q) := mul_pos hμ (sub_pos.mpr hq1)
  have hε : (1 : ℝ) * |μ| = μ := by rw [one_mul, abs_of_pos hμ]
  rw [← existsUnique_signChangingTimeMap_pos_one_eq_two_pi_div_of_lt_one hμ (by linarith) hq1 hk]
  simpa [and_assoc] using exists_mode_iff_existsUnique_of_injOn
    (P := fun w ↦ IsAngularODESol μ 1 q w ∧ (∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0) ∧
      ∀ t, 0 < planarEnergyE μ 1 q (w t) (deriv w t))
    (strictAntiOn_signChangingTimeMap_pos_one_of_lt_one hμ (by linarith) hq1).injOn
    (fun _ ⟨hw, _, _, hEpos⟩ hT ↦ let ⟨_, b, hb, hTb, _⟩ :=
      periodic_signChanging_of_doubleWell_energy_pos hμq hq0 hε hw hEpos hT.pos hT.periodic
      ⟨b, hb, hTb⟩)
    (fun _ hb ↦ let h := doubleWell_symm_orbit hμq hq0 hε hb
      ⟨_, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩)

/-- Case (g)(i) (`ε = 1, 0 < q < 1, 0 < μ`): positive-energy mode-`k` classical solutions are
unique up to time shift. -/
theorem unique_shift_signChanging_energy_pos_isAngularODESol_mode_pos_one_of_lt_one {μ q : ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ 1 q w₁) (hw₂ : IsAngularODESol μ 1 q w₂)
    (hE₁ : ∀ t, 0 < planarEnergyE μ 1 q (w₁ t) (deriv w₁ t))
    (hE₂ : ∀ t, 0 < planarEnergyE μ 1 q (w₂ t) (deriv w₂ t))
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn
    (strictAntiOn_signChangingTimeMap_pos_one_of_lt_one hμ (by linarith) hq1).injOn
    (periodic_signChanging_of_doubleWell_energy_pos (mul_pos hμ (sub_pos.mpr hq1)) hq0
      (by rw [one_mul, abs_of_pos hμ]) hw₁ hE₁ hT₁.pos hT₁.periodic).2
    (periodic_signChanging_of_doubleWell_energy_pos (mul_pos hμ (sub_pos.mpr hq1)) hq0
      (by rw [one_mul, abs_of_pos hμ]) hw₂ hE₂ hT₂.pos hT₂.periodic).2 hT₁ hT₂

/-- Case (g)(i) (`ε = 1, 0 < q < 1, 0 < μ`): positive-energy sign-changing `2π`-periodic
classical solutions exist iff `1 < μ`. -/
theorem exists_nonconstant_signChanging_energy_pos_two_pi_pos_one_of_lt_one_iff {μ q : ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∃ w, IsAngularODESol μ 1 q w ∧ (∃ t₁, 0 < w t₁) ∧ (∃ t₂, w t₂ < 0) ∧
        (∀ t, 0 < planarEnergyE μ 1 q (w t) (deriv w t)) ∧ Function.Periodic w (2 * Real.pi)) ↔
      1 < μ := by
  rw [← exists_nat_mode_pos_one_of_lt_one_iff hμ hq0 hq1]
  constructor
  · rintro ⟨w, hw, hpos, hneg, hEpos, hper⟩
    obtain ⟨_, _, _, hTb, _⟩ := periodic_signChanging_of_doubleWell_energy_pos
      (mul_pos hμ (sub_pos.mpr hq1)) hq0 (by rw [one_mul, abs_of_pos hμ])
      hw hEpos (by positivity) hper
    obtain ⟨k, hk, hTk⟩ := exists_nat_div_eq_of_isLeastPosPeriod_two_pi hTb hper
    exact ⟨k, hk, (exists_signChanging_energy_pos_isAngularODESol_mode_pos_one_of_lt_one_iff
      hμ hq0 hq1 hk).mp ⟨w, hw, hpos, hneg, hEpos, hTk ▸ hTb⟩⟩
  · rintro ⟨k, hk, hband⟩
    obtain ⟨w, hw, hpos, hneg, hEpos, hT⟩ :=
      (exists_signChanging_energy_pos_isAngularODESol_mode_pos_one_of_lt_one_iff
        hμ hq0 hq1 hk).mpr hband
    exact ⟨w, hw, hpos, hneg, hEpos, periodic_two_pi_of_two_pi_div hk hT.periodic⟩

/-- Case (g)(ii) (`ε = 1, 0 < q < 1, 0 < μ`): a strictly positive mode-`k` classical solution
exists iff `(1 - q) * √μ < k < √(μ * (1 - q))`. -/
theorem exists_pos_isAngularODESol_mode_pos_one_of_lt_one_iff {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃ w, IsAngularODESol μ 1 q w ∧ (∀ t, 0 < w t) ∧ IsLeastPosPeriod (2 * Real.pi / k) w) ↔
      (1 - q) * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt (μ * (1 - q)) := by
  rw [exists_pos_mode_iff_existsUnique_timeMap (mul_pos hμ (sub_pos.mpr hq1)) hq0
    (by rw [one_mul, abs_of_pos hμ]) k]
  exact existsUnique_positiveOrbitTimeMap_mode_of_pos_one_lt_one_iff hμ hq0 hq1 hk

/-- Case (g)(ii) (`ε = 1, 0 < q < 1, 0 < μ`): strictly positive mode-`k` classical solutions are
unique up to time shift. -/
theorem unique_shift_pos_isAngularODESol_mode_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ 1 q w₁) (hw₂ : IsAngularODESol μ 1 q w₂)
    (hpos₁ : ∀ t, 0 < w₁ t) (hpos₂ : ∀ t, 0 < w₂ t)
    (hT₁ : IsLeastPosPeriod (2 * Real.pi / k) w₁) (hT₂ : IsLeastPosPeriod (2 * Real.pi / k) w₂) :
    ∃ t₀ : ℝ, ∀ t, w₂ t = w₁ (t + t₀) :=
  unique_shift_of_injOn (strictMonoOn_positiveOrbitTimeMap (mul_pos hμ (sub_pos.mpr hq1)) hq0
      (by rw [one_mul, abs_of_pos hμ])).injOn
    (periodic_pos_of_doubleWell_pos (mul_pos hμ (sub_pos.mpr hq1)) hq0
      (by rw [one_mul, abs_of_pos hμ]) hw₁ hpos₁ hT₁.exists_ne hT₁.pos hT₁.periodic)
    (periodic_pos_of_doubleWell_pos (mul_pos hμ (sub_pos.mpr hq1)) hq0
      (by rw [one_mul, abs_of_pos hμ]) hw₂ hpos₂ hT₂.exists_ne hT₂.pos hT₂.periodic) hT₁ hT₂

/-- Case (g)(ii) (`ε = 1, 0 < q < 1, 0 < μ`): nonconstant strictly positive `2π`-periodic
classical solutions exist iff the open interval `((1 - q) √μ, √(μ(1 - q)))` contains a positive
integer. -/
theorem exists_nonconstant_pos_periodic_two_pi_pos_one_of_lt_one_iff {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∃ w, IsAngularODESol μ 1 q w ∧ (∀ t, 0 < w t) ∧ (∃ t₁ t₂, w t₁ ≠ w t₂) ∧
        Function.Periodic w (2 * Real.pi)) ↔
      ∃ k : ℕ, 1 ≤ k ∧ (1 - q) * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt (μ * (1 - q)) := by
  rw [exists_pos_two_pi_of_doubleWell_iff (mul_pos hμ (sub_pos.mpr hq1)) hq0
    (by rw [one_mul, abs_of_pos hμ])]
  exact exists_congr fun k ↦ and_congr_right fun hk ↦
    existsUnique_positiveOrbitTimeMap_mode_of_pos_one_lt_one_iff hμ hq0 hq1 hk

/-- In the sublinear focusing regime (`ε = 1, 0 < q < 1, 0 < μ`), any sign-changing `T`-periodic
classical solution with `0 < T < 2 * homoclinicPeriod μ q` necessarily has strictly positive
energy `planarEnergyE μ 1 q (w t) (deriv w t) > 0` everywhere. -/
theorem energy_pos_of_signChanging_lt_two_homoclinicPeriod {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hw : IsAngularODESol μ 1 q w)
    (hpos : ∃ t₁, 0 < w t₁) (hneg : ∃ t₂, w t₂ < 0)
    (hT : 0 < T) (hper : Function.Periodic w T) (hTlt : T < 2 * homoclinicPeriod μ q) :
    ∀ t, 0 < planarEnergyE μ 1 q (w t) (deriv w t) := by
  obtain ⟨s₁, hs₁⟩ := hpos; obtain ⟨s₂, hs₂⟩ := hneg
  obtain ⟨z, hz⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous
    (show (0 : ℝ) ∈ Icc (w s₂) (w s₁) from ⟨hs₂.le, hs₁.le⟩)
  have hEz_nn : 0 ≤ planarEnergyE μ 1 q (w z) (deriv w z) := by
    rw [planarEnergyE_apply, hz, planarPotentialU_zero (by linarith), add_zero]; exact sq_nonneg _
  have hEconst : ∀ t, planarEnergyE μ 1 q (w t) (deriv w t) =
      planarEnergyE μ 1 q (w z) (deriv w z) := fun t ↦
    planarEnergyE_eq_const_of_isPlanarSystemSol hq0 hw.isPlanarSystemSol t z
  have hEne : planarEnergyE μ 1 q (w z) (deriv w z) ≠ 0 := fun hE0 ↦ by
    have hEall : ∀ t, planarEnergyE μ 1 q (w t) (deriv w t) = 0 := fun t ↦ (hEconst t).trans hE0
    have hEneg : ∀ t, planarEnergyE μ 1 q (-w t) (deriv (fun s ↦ -w s) t) = 0 := fun t ↦ by
      rw [show deriv (fun s ↦ -w s) t = -deriv w t from (hw.hasDerivAt t).neg.deriv,
        planarEnergyE_neg_left, planarEnergyE_neg_right]; exact hEall t
    obtain ⟨a, b, _, _, hba, hwa, hwb, hpos_ab, _, _⟩ :=
      exists_pos_lobe_of_zero_energy_periodic hμ hq0 hq1 hw hEall hT hper hz hs₁
    let n : ℤ := ⌊(s₂ - a) / T⌋; let s₂' : ℝ := s₂ - (n : ℝ) * T
    have hs₂'_mem : s₂' ∈ Ico a (a + T) := ⟨by
      linarith [(le_div_iff₀ hT).mp (Int.floor_le ((s₂ - a) / T))],
      by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((s₂ - a) / T))]⟩
    have hws₂' : w s₂' < 0 := by
      have h1 := hper.int_mul n s₂'
      rw [show s₂' + (n : ℝ) * T = s₂ by dsimp [s₂']; ring] at h1; rwa [← h1]
    have hb_lt_s₂' : b < s₂' := by_contra fun hle ↦ by
      rcases eq_or_lt_of_le hs₂'_mem.1 with heq | ha_lt
      · linarith [heq ▸ hwa]
      · rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · linarith [heq ▸ hwb]
        · linarith [hpos_ab s₂' ⟨ha_lt, hlt⟩]
    obtain ⟨c, d, hcs, hsd, hdc, _, _, hneg_cd, _, _⟩ :=
      exists_pos_lobe_of_zero_energy_periodic hμ hq0 hq1 hw.neg hEneg hT
        (fun t ↦ by simp [hper t]) (z := b) (by simp [hwb]) (neg_pos.mpr hws₂')
    have hbc : b ≤ c := by_contra fun hgt ↦ by
      linarith [hneg_cd b ⟨not_le.mp hgt, hb_lt_s₂'.trans hsd⟩]
    have hdaT : d ≤ a + T := by_contra fun hgt ↦ by
      linarith [hneg_cd (a + T) ⟨hcs.trans hs₂'_mem.2, not_le.mp hgt⟩, hper a ▸ hwa]
    linarith
  exact fun t ↦ by rw [hEconst t]; exact lt_of_le_of_ne hEz_nn hEne.symm

/-- Unconditional constancy for focusing (`ε = 1, q > 0, q ≠ 1`) `2π`-periodic classical solutions
whenever `μ ≤ 1`: every `2π`-periodic solution of `w'' + μ w = w |w|^{q - 1}` is constant
(eliminating positive-energy, negative-energy, and zero-energy homoclinic orbits alike). -/
theorem const_of_isAngularODESol_periodic_two_pi_pos_one_of_le_one {μ q : ℝ} {w : ℝ → ℝ}
    (hμ : μ ≤ 1) (hq0 : 0 < q) (hq1 : q ≠ 1) (hw : IsAngularODESol μ 1 q w)
    (hper : Function.Periodic w (2 * Real.pi)) : ∃ c : ℝ, ∀ t, w t = c := by
  refine ⟨w 0, fun θ ↦ ?_⟩
  rcases le_or_gt μ 0 with hμ_le | hμ_pos
  · have h0 := eq_zero_of_isAngularODESol_periodic_pos_one_nonpos hμ_le hq0 hw (by positivity) hper
    exact (h0 θ).trans (h0 0).symm
  · by_contra hne
    have hnc : ∃ t₁ t₂, w t₁ ≠ w t₂ := ⟨θ, 0, hne⟩
    rcases lt_or_gt_of_ne hq1 with hq_lt | hq_gt
    · set E := planarEnergyE μ 1 q (w 0) (deriv w 0)
      have hE : ∀ t, planarEnergyE μ 1 q (w t) (deriv w t) = E := fun t ↦
        planarEnergyE_eq_const_of_isPlanarSystemSol hq0 hw.isPlanarSystemSol t 0
      rcases lt_trichotomy E 0 with hEneg | hEzero | hEpos
      · have hne0 : ∀ t, w t ≠ 0 := fun t h0 ↦ by
          have := hE t; rw [planarEnergyE_apply, h0, planarPotentialU_zero (by linarith),
            add_zero] at this; nlinarith [sq_nonneg (deriv w t)]
        have hbad : ∀ v : ℝ → ℝ, IsAngularODESol μ 1 q v → (∀ t, 0 < v t) →
            (∃ t₁ t₂, v t₁ ≠ v t₂) → Function.Periodic v (2 * Real.pi) → False :=
          fun v hv hvpos hvnc hvper ↦ by
            obtain ⟨k, hk, _, hk_lt⟩ :=
              (exists_nonconstant_pos_periodic_two_pi_pos_one_of_lt_one_iff
                hμ_pos hq0 hq_lt).mp ⟨v, hv, hvpos, hvnc, hvper⟩
            have h1 : (1 : ℝ) < Real.sqrt (μ * (1 - q)) :=
              lt_of_le_of_lt (Nat.one_le_cast.mpr hk) hk_lt
            nlinarith [Real.sq_sqrt (mul_nonneg hμ_pos.le (sub_pos.mpr hq_lt).le)]
        rcases lt_or_gt_of_ne (hne0 0) with hneg | hpos
        · refine hbad (fun t ↦ -w t) hw.neg (fun t ↦ neg_pos.mpr (by_contra fun hle ↦ by
            obtain ⟨z, hz⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous
              (show (0 : ℝ) ∈ Icc (w 0) (w t) from ⟨hneg.le, not_lt.mp hle⟩); exact hne0 z hz))
            ⟨θ, 0, fun h ↦ hne (neg_inj.mp h)⟩ (fun t ↦ by simp [hper t])
        · refine hbad w hw (fun t ↦ by_contra fun hle ↦ by
            obtain ⟨z, hz⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous
              (show (0 : ℝ) ∈ Icc (w t) (w 0) from ⟨not_lt.mp hle, hpos.le⟩); exact hne0 z hz)
            hnc hper
      · have hEall : ∀ t, planarEnergyE μ 1 q (w t) (deriv w t) = 0 := fun t ↦ (hE t).trans hEzero
        have hEneg : ∀ t, planarEnergyE μ 1 q (-w t) (deriv (fun s ↦ -w s) t) = 0 := fun t ↦ by
          rw [show deriv (fun s ↦ -w s) t = -deriv w t from (hw.hasDerivAt t).neg.deriv,
            planarEnergyE_neg_left, planarEnergyE_neg_right]; exact hEall t
        obtain ⟨tmin, tmax, hbd, _, _, ⟨hUm, hUM⟩, _, _⟩ :=
          exists_min_max_of_isAngularODESol_periodic hq0 hw (by positivity) hper
        have hlt : w tmin < w tmax := lt_of_min_max_of_ne hbd hnc
        have hxs : 0 < planarZeroIntercept μ q := planarZeroIntercept_pos hμ_pos.ne' (by linarith)
        have hUm0 := hUm.trans hEzero; have hUM0 := hUM.trans hEzero
        rw [planarPotentialU_pos_one_eq_zero_iff_of_mu_pos hμ_pos (by linarith) hq1] at hUm0 hUM0
        obtain ⟨z, hz⟩ := exists_eq_of_mem_Icc_endpoints hw.continuous
          (show (0 : ℝ) ∈ Icc (w tmin) (w tmax) by
            rcases hUm0 with h1 | h1 | h1 <;> rcases hUM0 with h2 | h2 | h2 <;>
              exact ⟨by linarith, by linarith⟩)
        obtain ⟨s, hs⟩ : ∃ s, w s ≠ 0 := by
          by_cases h1 : w θ = 0; · exact ⟨0, fun h2 ↦ hne (h1.trans h2.symm)⟩
          · exact ⟨θ, h1⟩
        have hper_le : homoclinicPeriod μ q ≤ 2 * Real.pi := by
          rcases lt_or_gt_of_ne hs with hneg | hpos
          · obtain ⟨_, _, _, _, hba, _, _, _, hb_le, _⟩ :=
              exists_pos_lobe_of_zero_energy_periodic (T := 2 * Real.pi) hμ_pos hq0 hq_lt hw.neg
                hEneg (by positivity) (fun t ↦ by simp [hper t]) (z := z) (by simp [hz])
                (neg_pos.mpr hneg)
            linarith
          · obtain ⟨_, _, _, _, hba, _, _, _, hb_le, _⟩ :=
              exists_pos_lobe_of_zero_energy_periodic hμ_pos hq0 hq_lt hw hEall
                (by positivity) hper hz hpos
            linarith
        rw [homoclinicPeriod_apply] at hper_le
        have hden : 0 < (1 - q) * Real.sqrt μ :=
          mul_pos (sub_pos.mpr hq_lt) (Real.sqrt_pos.mpr hμ_pos)
        have hsqrt_le : Real.sqrt μ ≤ 1 := Real.sqrt_le_one.mpr hμ
        have hprod_lt : (1 - q) * Real.sqrt μ < 1 := by nlinarith [Real.sqrt_pos.mpr hμ_pos]
        nlinarith [Real.pi_pos, (div_le_iff₀ hden).mp hper_le]
      · obtain ⟨⟨hpos, hneg⟩, _⟩ := periodic_signChanging_of_doubleWell_energy_pos
          (mul_pos hμ_pos (sub_pos.mpr hq_lt)) hq0 (by rw [one_mul, abs_of_pos hμ_pos]) hw
          (fun t ↦ by rw [hE t]; exact hEpos) (by positivity) hper
        linarith [(exists_nonconstant_signChanging_energy_pos_two_pi_pos_one_of_lt_one_iff
          hμ_pos hq0 hq_lt).mp ⟨w, hw, hpos, hneg, fun t ↦ by rw [hE t]; exact hEpos, hper⟩]
    · linarith [(exists_nonconstant_periodic_two_pi_pos_one_of_one_lt_iff hμ_pos hq_gt).mp
        ⟨w, hw, hnc, hper⟩]

/-- Concrete non-vacuity and sharpness witnesses for the periodic classification:
1. Case (c)(ii) (`μ = -1, ε = -1, q = 3, k = 1`): active strictly positive `2π`-periodic `C²` orbit;
2. Case (d) (`μ = 4, ε = 1, q = 3, k = 2`): non-existence at the sharp boundary `k = √μ = 2`;
3. Case (d) (`μ = 4, ε = 1, q = 3, k = 1`): active sign-changing `2π`-periodic `C²` orbit;
4. Case (g)(ii) (`μ = 3, ε = 1, q = 1/2, k = 1`): active strictly positive `2π`-periodic `C²` orbit;
5. Case (a) (`μ = -1, ε = 1, q = 3`): triviality of all `2π`-periodic classical solutions. -/
theorem classification_witnesses :
    (∃ w, IsAngularODESol (-1) (-1) 3 w ∧ (∀ t, 0 < w t) ∧
        IsLeastPosPeriod (2 * Real.pi / (1 : ℕ)) w) ∧
      (¬ ∃ w, IsAngularODESol 4 1 3 w ∧ IsLeastPosPeriod (2 * Real.pi / (2 : ℕ)) w) ∧
      (∃ w, IsAngularODESol 4 1 3 w ∧ IsLeastPosPeriod (2 * Real.pi / (1 : ℕ)) w) ∧
      (∃ w, IsAngularODESol 3 1 (1 / 2) w ∧ (∀ t, 0 < w t) ∧
        IsLeastPosPeriod (2 * Real.pi / (1 : ℕ)) w) ∧
      (∀ w, IsAngularODESol (-1) 1 3 w → Function.Periodic w (2 * Real.pi) → ∀ t, w t = 0) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, fun w hw hper ↦
    eq_zero_of_isAngularODESol_periodic_pos_one_nonpos (by norm_num) (by norm_num) hw
      (by positivity) hper⟩
  · rw [exists_pos_isAngularODESol_mode_neg_one_of_one_lt_neg_iff (by norm_num) (by norm_num)
      le_rfl, Nat.cast_one, Real.lt_sqrt zero_le_one]; norm_num
  · rw [exists_isAngularODESol_mode_pos_one_of_one_lt_iff (by norm_num) (by norm_num) (by omega),
      hsqrt4]; norm_num
  · rw [exists_isAngularODESol_mode_pos_one_of_one_lt_iff (by norm_num) (by norm_num) le_rfl,
      hsqrt4]; norm_num
  · rw [exists_pos_isAngularODESol_mode_pos_one_of_lt_one_iff (by norm_num) (by norm_num)
      (by norm_num) le_rfl]
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_one]
      have hsq : Real.sqrt 3 / 2 < 1 := by
        rw [div_lt_one two_pos, Real.sqrt_lt' two_pos]; norm_num
      linarith
    · rw [Nat.cast_one, Real.lt_sqrt zero_le_one]; norm_num

end ODE
