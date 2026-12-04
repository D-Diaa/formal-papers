/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Variational Dirichlet Theory for 1D Hamiltonian ODE Systems

Tonelli's direct method and classical `C²` Euler–Lagrange regularity for `m`-component
nonautonomous second-order Hamiltonian Dirichlet boundary value problems on `[-L, L]`:
`u_i''(t) - a(t) ∂_{z_i} V(u(t)) = f_i(t)` on `(-L, L)`, `u(-L) = u(L) = 0`.

Working on the zero-mean `L²` derivative subspace inside
`Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (-L) L))` and reconstructing primitives via
`L²` inner products against `MeasureTheory.indicatorConstLp`, we prove weak sequential continuity
of the potential-forcing integral, norm coercivity under `a(t) V(z) + ∑_i z_i f_i(t) ≥ -f₀(t)`,
existence of a global action minimizer, classical `C²` regularity by first variation and
integration by parts, zero-extension action comparison, and kinetic-energy a priori bounds.

## Main declarations

* `ODE.hamiltonianAction`: the variational action functional on `[-L, L]`, with
  `ODE.hamiltonianAction_def`, `ODE.hamiltonianAction_zero_radius`, `ODE.hamiltonianAction_zero`,
  `ODE.hamiltonianAction_zero_of_map_zero`, and `ODE.hamiltonianAction_congr_Ioo`.
* `ODE.zeroExtendIcc`: zero-extension outside `Set.Icc (-L) L`, with `ODE.zeroExtendIcc_def`,
  `ODE.zeroExtendIcc_of_mem`, `ODE.zeroExtendIcc_of_not_mem`, `ODE.zeroExtendIcc_zero`,
  `ODE.continuous_zeroExtendIcc`, `ODE.hamiltonianAction_zeroExtendIcc_eq_add`, and
  `ODE.hamiltonianAction_zeroExtendIcc_le`.
* `ODE.kineticEnergy_le_of_hamiltonianAction_le`: `L²` kinetic-energy bound from an action bound.
* `ODE.exists_variational_hamiltonianDirichlet_sol`: unconditional existence of a classical `C²`
  minimizing solution of the `m`-component Hamiltonian Dirichlet system on `[-L, L]`.
* `ODE.quadratic_hamiltonianAction_unique_zero_minimizer`,
  `ODE.exists_nonzero_variational_hamiltonianDirichlet_sol`, and
  `ODE.unboundedBelow_quartic_hamiltonianAction_no_minimizer`: uniqueness for a quadratic
  potential, existence of a nonzero minimizer under nonzero forcing, and a sharpness
  counterexample for an unbounded-below quartic potential.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal

namespace ODE

/-! ### Action functional, zero-extension, and kinetic-energy bounds -/

section ActionAndZeroExtend

variable {m : ℕ}

/-- The variational action functional on `[-L, L]` for the `m`-component Hamiltonian ODE system
`u_i''(t) - a(t) ∂_{z_i} V(u(t)) = f_i(t)`:
`J_L(u) = ∫_{-L}^L ((1 / 2) ∑_i (u_i'(t))² + ∑_i u_i(t) f_i(t) + a(t) V(u(t))) dt`. -/
@[expose] def hamiltonianAction (L : ℝ) (a : ℝ → ℝ) (V : (Fin m → ℝ) → ℝ)
    (f : Fin m → ℝ → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in (-L)..L, ((1 / 2 : ℝ) * ∑ i : Fin m, deriv (fun s ↦ u s i) t ^ 2 +
    ∑ i : Fin m, u t i * f i t + a t * V (u t))

/-- Defining formula for `ODE.hamiltonianAction`. -/
theorem hamiltonianAction_def (L : ℝ) (a : ℝ → ℝ) (V : (Fin m → ℝ) → ℝ)
    (f : Fin m → ℝ → ℝ) (u : ℝ → Fin m → ℝ) :
    hamiltonianAction L a V f u =
      ∫ t in (-L)..L, ((1 / 2 : ℝ) * ∑ i : Fin m, deriv (fun s ↦ u s i) t ^ 2 +
        ∑ i : Fin m, u t i * f i t + a t * V (u t)) := rfl

@[simp, grind =]
theorem hamiltonianAction_zero_radius (a : ℝ → ℝ) (V : (Fin m → ℝ) → ℝ)
    (f : Fin m → ℝ → ℝ) (u : ℝ → Fin m → ℝ) :
    hamiltonianAction 0 a V f u = 0 := by simp [hamiltonianAction]

@[simp, grind =]
theorem hamiltonianAction_zero (L : ℝ) (a : ℝ → ℝ) (V : (Fin m → ℝ) → ℝ) (f : Fin m → ℝ → ℝ) :
    hamiltonianAction L a V f 0 = ∫ t in (-L)..L, a t * V 0 := by simp [hamiltonianAction]

/-- When `V 0 = 0`, the action of the zero curve vanishes on every interval `[-L, L]`. -/
theorem hamiltonianAction_zero_of_map_zero (L : ℝ) (a : ℝ → ℝ) {V : (Fin m → ℝ) → ℝ}
    (f : Fin m → ℝ → ℝ) (hV0 : V 0 = 0) :
    hamiltonianAction L a V f 0 = 0 := by simp [hV0]

/-- For `0 ≤ L`, `ODE.hamiltonianAction L a V f u` depends only on `u` on `Set.Ioo (-L) L`. -/
theorem hamiltonianAction_congr_Ioo {L : ℝ} (hL : 0 ≤ L) {a : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ}
    {f : Fin m → ℝ → ℝ} {u₁ u₂ : ℝ → Fin m → ℝ} (h : EqOn u₁ u₂ (Ioo (-L) L)) :
    hamiltonianAction L a V f u₁ = hamiltonianAction L a V f u₂ := by
  have hle : -L ≤ L := by linarith
  rw [hamiltonianAction_def, hamiltonianAction_def, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle, ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hd : ∀ i : Fin m, deriv (fun s ↦ u₁ s i) t = deriv (fun s ↦ u₂ s i) t := fun i ↦
    Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ congr_fun (h hs) i
  simp [h ht, hd]

private abbrev actionIntegrand (a : ℝ → ℝ) (V : (Fin m → ℝ) → ℝ)
    (f : Fin m → ℝ → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, deriv (fun s ↦ u s i) t ^ 2 +
    ∑ i : Fin m, u t i * f i t + a t * V (u t)

private lemma intervalIntegrable_deriv_sq_of_contDiffOn {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    IntervalIntegrable (fun t ↦ deriv g t ^ 2) volume a b := by
  refine (((hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).pow 2)
    |>.intervalIntegrable_of_Icc hab.le).congr_ae ?_
  rw [uIoc_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  dsimp only [Pi.pow_apply]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private lemma intervalIntegrable_potentialForcing_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {acoeff : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ} {u : ℝ → Fin m → ℝ}
    (ha : ContinuousOn acoeff (Icc a b)) (hV : Continuous V)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b)) (hu : ∀ i, ContinuousOn (fun t ↦ u t i) (Icc a b)) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin m, u t i * f i t + acoeff t * V (u t)) volume a b := by
  have hu_pi : ContinuousOn u (Icc a b) := continuousOn_pi.mpr hu
  have hsum : ContinuousOn (fun t ↦ ∑ i : Fin m, u t i * f i t) (Icc a b) := by fun_prop
  exact (hsum.add (ha.mul (hV.comp_continuousOn hu_pi))).intervalIntegrable_of_Icc hab

private lemma hamiltonianAction_eq_add_of_contDiffOn {L : ℝ} (hL : 0 < L)
    {a : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ} {u : ℝ → Fin m → ℝ}
    (ha : ContinuousOn a (Icc (-L) L)) (hV : Continuous V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L) L))
    (hu : ∀ i, ContDiffOn ℝ 1 (fun t ↦ u t i) (Icc (-L) L)) :
    IntervalIntegrable (actionIntegrand a V f u) volume (-L) L ∧
    hamiltonianAction L a V f u =
      (1 / 2 : ℝ) * ∑ i : Fin m, (∫ t in (-L)..L, deriv (fun s ↦ u s i) t ^ 2) +
        ∫ t in (-L)..L, (∑ i : Fin m, u t i * f i t + a t * V (u t)) := by
  have hlt : -L < L := by linarith
  have hk_i : ∀ i, IntervalIntegrable (fun t ↦ deriv (fun s ↦ u s i) t ^ 2) volume (-L) L :=
    fun i ↦ intervalIntegrable_deriv_sq_of_contDiffOn hlt (hu i)
  have hk : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin m, deriv (fun s ↦ u s i) t ^ 2) volume (-L) L := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ fun i _ ↦ hk_i i).const_mul (1 / 2 : ℝ)
  have hp := intervalIntegrable_potentialForcing_of_continuousOn hlt.le ha hV hf
    fun i ↦ (hu i).continuousOn
  have heq : actionIntegrand a V f u = fun t ↦
      (1 / 2 : ℝ) * ∑ i : Fin m, deriv (fun s ↦ u s i) t ^ 2 +
        (∑ i : Fin m, u t i * f i t + a t * V (u t)) := by ext t; ring
  refine ⟨heq ▸ hk.add hp, ?_⟩
  rw [hamiltonianAction_def]
  change (∫ t in (-L)..L, actionIntegrand a V f u t) = _
  rw [heq, intervalIntegral.integral_add hk hp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ ↦ hk_i i]

/-- Zero-extension of a curve `u : ℝ → Fin m → ℝ` outside `Set.Icc (-L) L`. -/
@[expose] def zeroExtendIcc (L : ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  if t ∈ Icc (-L) L then u t else 0

/-- Defining formula for `ODE.zeroExtendIcc`. -/
theorem zeroExtendIcc_def (L : ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) :
    zeroExtendIcc L u t = if t ∈ Icc (-L) L then u t else 0 := rfl

@[simp, grind =]
theorem zeroExtendIcc_of_mem {L t : ℝ} (u : ℝ → Fin m → ℝ) (ht : t ∈ Icc (-L) L) :
    zeroExtendIcc L u t = u t := by simp [zeroExtendIcc, ht]

@[simp, grind =]
theorem zeroExtendIcc_of_not_mem {L t : ℝ} (u : ℝ → Fin m → ℝ) (ht : t ∉ Icc (-L) L) :
    zeroExtendIcc L u t = 0 := by simp [zeroExtendIcc, ht]

@[simp, grind =]
theorem zeroExtendIcc_zero (L t : ℝ) :
    zeroExtendIcc L (0 : ℝ → Fin m → ℝ) t = 0 := by simp [zeroExtendIcc]

/-- If `0 ≤ L`, `u` is continuous on `Set.Icc (-L) L`, and `u (-L) = u L = 0`, then
`ODE.zeroExtendIcc L u` is globally continuous on `ℝ`. -/
theorem continuous_zeroExtendIcc {L : ℝ} (hL : 0 ≤ L) {u : ℝ → Fin m → ℝ}
    (hu : ContinuousOn u (Icc (-L) L)) (hleft : u (-L) = 0) (hright : u L = 0) :
    Continuous (zeroExtendIcc L u) := by
  have hcover : Iic (-L) ∪ Icc (-L) L ∪ Ici L = (univ : Set ℝ) := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_or_gt t (-L) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact (le_or_gt t L).imp (fun h2 ↦ Or.inr ⟨h1.le, h2⟩) le_of_lt
  have h1 : ContinuousOn (zeroExtendIcc L u) (Iic (-L)) :=
    (continuousOn_const (c := (0 : Fin m → ℝ))).congr fun t ht ↦ by
      rcases (mem_Iic.mp ht).lt_or_eq with hlt | rfl
      · exact zeroExtendIcc_of_not_mem u fun hmem ↦ not_le_of_gt hlt hmem.1
      · rw [zeroExtendIcc_of_mem u ⟨le_rfl, by linarith⟩, hleft]
  have h3 : ContinuousOn (zeroExtendIcc L u) (Ici L) :=
    (continuousOn_const (c := (0 : Fin m → ℝ))).congr fun t ht ↦ by
      rcases (mem_Ici.mp ht).lt_or_eq with hgt | hgt
      · exact zeroExtendIcc_of_not_mem u fun hmem ↦ not_le_of_gt hgt hmem.2
      · rw [← hgt, zeroExtendIcc_of_mem u ⟨by linarith, le_rfl⟩, hright]
  rw [← continuousOn_univ, ← hcover]
  exact (h1.union_of_isClosed (hu.congr fun _ ht ↦ zeroExtendIcc_of_mem u ht)
    isClosed_Iic isClosed_Icc).union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma hasDerivAt_zeroExtendIcc_off_endpoints {L₁ s : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : ∀ i, ContDiffOn ℝ 1 (fun t ↦ u t i) (Icc (-L₁) L₁))
    (hs : s ∉ ({-L₁, L₁} : Set ℝ)) (i : Fin m) :
    HasDerivAt (fun r ↦ zeroExtendIcc L₁ u r i)
      (if s ∈ Ioo (-L₁) L₁ then deriv (fun r ↦ u r i) s else 0) s := by
  by_cases hs₁ : s ∈ Ioo (-L₁) L₁
  · simp only [hs₁, ↓reduceIte]
    exact (((hu i s (Ioo_subset_Icc_self hs₁)).differentiableWithinAt one_ne_zero)
      |>.differentiableAt (Icc_mem_nhds hs₁.1 hs₁.2)).hasDerivAt.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₁) fun r hr ↦ by
        simp [zeroExtendIcc_of_mem u (Ioo_subset_Icc_self hr)]
  · simp only [hs₁, ↓reduceIte]
    have hs_not : s ∉ Icc (-L₁) L₁ := fun h ↦ by
      rcases h.1.eq_or_lt with h1 | h1
      · exact hs (Or.inl h1.symm)
      · exact h.2.eq_or_lt.elim (fun h2 ↦ hs (Or.inr h2)) fun h2 ↦ hs₁ ⟨h1, h2⟩
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hs_not) fun r hr ↦ by
        simp [zeroExtendIcc_of_not_mem u hr]

private lemma intervalIntegral_actionDensity_zeroExtendIcc_outside {L₁ c d : ℝ} (hcd : c ≤ d)
    (hdisj : ∀ t ∈ Ioo c d, t ∉ Icc (-L₁) L₁) {a : ℝ → ℝ} (ha : ContinuousOn a (Icc c d))
    (V : (Fin m → ℝ) → ℝ) (f : Fin m → ℝ → ℝ) (u : ℝ → Fin m → ℝ) :
    IntervalIntegrable (actionIntegrand a V f (zeroExtendIcc L₁ u)) volume c d ∧
    (∫ t in c..d, actionIntegrand a V f (zeroExtendIcc L₁ u) t) = ∫ t in c..d, a t * V 0 := by
  have ha0 : IntervalIntegrable (fun t ↦ a t * V 0) volume c d :=
    (ha.mul continuousOn_const).intervalIntegrable_of_Icc hcd
  have hae : (fun t ↦ a t * V 0) =ᶠ[ae (volume.restrict (Ι c d))]
      actionIntegrand a V f (zeroExtendIcc L₁ u) := by
    rw [uIoc_of_le hcd, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hd : ∀ i : Fin m, deriv (fun s ↦ zeroExtendIcc L₁ u s i) t = 0 := fun i ↦ by
      have heq : (fun s ↦ zeroExtendIcc L₁ u s i) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds (hdisj t ht))
          fun s hs ↦ by simp [zeroExtendIcc_of_not_mem u hs]
      simpa using heq.deriv_eq
    simp [actionIntegrand, zeroExtendIcc_of_not_mem u (hdisj t ht), hd]
  refine ⟨ha0.congr_ae hae, ?_⟩
  rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
  exact integral_congr_ae (by simpa only [uIoc_of_le hcd] using hae.symm)

/-- **Action decomposition under zero-extension.** For `0 ≤ L₁ ≤ L₂`, continuous `a` on `[-L₂, L₂]`,
continuous `V`, continuous `f` on `[-L₁, L₁]`, and componentwise `C¹` curve `u` on `[-L₁, L₁]`, the
action of `ODE.zeroExtendIcc L₁ u` on `[-L₂, L₂]` equals the action of `u` on `[-L₁, L₁]` plus the
tail integrals of `t ↦ a t * V 0` on `[-L₂, -L₁]` and `[L₁, L₂]`. -/
theorem hamiltonianAction_zeroExtendIcc_eq_add {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₁₂ : L₁ ≤ L₂)
    {a : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ} {u : ℝ → Fin m → ℝ}
    (ha : ContinuousOn a (Icc (-L₂) L₂)) (hV : Continuous V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L₁) L₁))
    (hu : ∀ i, ContDiffOn ℝ 1 (fun t ↦ u t i) (Icc (-L₁) L₁)) :
    hamiltonianAction L₂ a V f (zeroExtendIcc L₁ u) =
      hamiltonianAction L₁ a V f u +
        (∫ t in (-L₂)..(-L₁), a t * V 0) + ∫ t in L₁..L₂, a t * V 0 := by
  have hleft := intervalIntegral_actionDensity_zeroExtendIcc_outside (L₁ := L₁)
    (c := -L₂) (d := -L₁) (by linarith) (fun t ht hmem ↦ not_lt_of_ge hmem.1 ht.2)
    (ha.mono (Icc_subset_Icc_right (by linarith))) V f u
  have hright := intervalIntegral_actionDensity_zeroExtendIcc_outside (L₁ := L₁)
    (c := L₁) (d := L₂) hL₁₂ (fun t ht hmem ↦ not_lt_of_ge hmem.2 ht.1)
    (ha.mono (Icc_subset_Icc_left (by linarith))) V f u
  have hmid_int : IntervalIntegrable (actionIntegrand a V f (zeroExtendIcc L₁ u))
      volume (-L₁) L₁ := by
    rcases hL₁.eq_or_lt with rfl | hL₁_pos
    · simp
    · refine (hamiltonianAction_eq_add_of_contDiffOn hL₁_pos
        (ha.mono (Icc_subset_Icc (by linarith) hL₁₂)) hV hf hu).1.congr_ae ?_
      rw [uIoc_of_le (by linarith : -L₁ ≤ L₁), ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hne : t ∉ ({-L₁, L₁} : Set ℝ) := by rintro (rfl | rfl) <;> linarith [ht.1, ht.2]
      have hd : ∀ i, deriv (fun s ↦ zeroExtendIcc L₁ u s i) t = deriv (fun s ↦ u s i) t :=
        fun i ↦ by simpa [ht] using (hasDerivAt_zeroExtendIcc_off_endpoints hu hne i).deriv
      simp [actionIntegrand, zeroExtendIcc_of_mem u (Ioo_subset_Icc_self ht), hd]
  have hmid_eq : hamiltonianAction L₁ a V f (zeroExtendIcc L₁ u) = hamiltonianAction L₁ a V f u :=
    hamiltonianAction_congr_Ioo hL₁ fun t ht ↦ zeroExtendIcc_of_mem u (Ioo_subset_Icc_self ht)
  rw [hamiltonianAction_def L₂]
  change (∫ t in (-L₂)..L₂, actionIntegrand a V f (zeroExtendIcc L₁ u) t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hleft.1.trans hmid_int) hright.1,
    ← intervalIntegral.integral_add_adjacent_intervals hleft.1 hmid_int,
    hleft.2, hright.2, ← hamiltonianAction_def L₁, hmid_eq]
  ring

/-- When `a t * V 0 ≤ 0` on `[-L₂, L₂]` (in particular when `V 0 = 0`), zero-extending a `C¹`
curve from `[-L₁, L₁]` to `[-L₂, L₂]` (`0 ≤ L₁ ≤ L₂`) does not increase `ODE.hamiltonianAction`. -/
theorem hamiltonianAction_zeroExtendIcc_le {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₁₂ : L₁ ≤ L₂)
    {a : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ} {u : ℝ → Fin m → ℝ}
    (ha : ContinuousOn a (Icc (-L₂) L₂)) (hV : Continuous V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L₁) L₁))
    (hu : ∀ i, ContDiffOn ℝ 1 (fun t ↦ u t i) (Icc (-L₁) L₁))
    (haV0 : ∀ t ∈ Icc (-L₂) L₂, a t * V 0 ≤ 0) :
    hamiltonianAction L₂ a V f (zeroExtendIcc L₁ u) ≤ hamiltonianAction L₁ a V f u := by
  rw [hamiltonianAction_zeroExtendIcc_eq_add hL₁ hL₁₂ ha hV hf hu]
  have h1 : 0 ≤ ∫ t in (-L₂)..(-L₁), -(a t * V 0) :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
      neg_nonneg.mpr (haV0 t ⟨ht.1, ht.2.trans (by linarith)⟩)
  have h2 : 0 ≤ ∫ t in L₁..L₂, -(a t * V 0) :=
    intervalIntegral.integral_nonneg hL₁₂ fun t ht ↦
      neg_nonneg.mpr (haV0 t ⟨(by linarith : -L₂ ≤ L₁).trans ht.1, ht.2⟩)
  rw [intervalIntegral.integral_neg] at h1 h2; linarith

/-- **`L²` kinetic-energy bound from an action bound.** For `0 < L`, if `u` is componentwise `C¹`
on `[-L, L]`, `a(t) V(z) + ∑_i z_i f_i(t) ≥ -f₀(t)` for all `t ∈ [-L, L]` and `z ∈ ℝ^m` with `f₀`
interval-integrable on `[-L, L]`, and `ODE.hamiltonianAction L a V f u ≤ M`, then
`(1 / 2) ∑_i ∫_{-L}^L (u_i'(t))² dt ≤ M + ∫_{-L}^L f₀(t) dt`. -/
theorem kineticEnergy_le_of_hamiltonianAction_le {L M : ℝ} (hL : 0 < L)
    {a f₀ : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ} {u : ℝ → Fin m → ℝ}
    (ha : ContinuousOn a (Icc (-L) L)) (hV : Continuous V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L) L))
    (hu : ∀ i, ContDiffOn ℝ 1 (fun t ↦ u t i) (Icc (-L) L))
    (hf₀ : IntervalIntegrable f₀ volume (-L) L)
    (hbound : ∀ t ∈ Icc (-L) L, ∀ z : Fin m → ℝ, -f₀ t ≤ a t * V z + ∑ i : Fin m, z i * f i t)
    (hact : hamiltonianAction L a V f u ≤ M) :
    (1 / 2 : ℝ) * ∑ i : Fin m, (∫ t in (-L)..L, deriv (fun s ↦ u s i) t ^ 2) ≤
      M + ∫ t in (-L)..L, f₀ t := by
  have hle : -L ≤ L := by linarith
  have hsplit := (hamiltonianAction_eq_add_of_contDiffOn hL ha hV hf hu).2
  have hpot := intervalIntegrable_potentialForcing_of_continuousOn hle ha hV hf
    fun i ↦ (hu i).continuousOn
  have hpot_ge : -(∫ t in (-L)..L, f₀ t) ≤
      ∫ t in (-L)..L, (∑ i : Fin m, u t i * f i t + a t * V (u t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hle hf₀.neg hpot fun t ht ↦ by
      linarith [hbound t ht (u t)]
  linarith

end ActionAndZeroExtend

/-! ### Hilbert `L²` direct method and classical `C²` Euler–Lagrange regularity -/

section VariationalDirichletExistence

private def clampIcc {α : Type*} {L : ℝ} (hle : -L ≤ L) (g : ℝ → α) (t : ℝ) : α :=
  g (projIcc (-L) L hle t)

private lemma continuous_clampIcc {α : Type*} [TopologicalSpace α] {L : ℝ} (hle : -L ≤ L)
    {g : ℝ → α} (hg : ContinuousOn g (Icc (-L) L)) : Continuous (clampIcc hle g) :=
  hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t ↦ (projIcc (-L) L hle t).2

private lemma clampIcc_of_mem {α : Type*} {L t : ℝ} (hle : -L ≤ L) (g : ℝ → α)
    (ht : t ∈ Icc (-L) L) : clampIcc hle g t = g t := by
  dsimp [clampIcc]; rw [projIcc_of_mem hle ht]

private abbrev derivMeasure (L : ℝ) : Measure ℝ := volume.restrict (Ioo (-L) L)

private instance (L : ℝ) : IsFiniteMeasure (derivMeasure L) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private abbrev DerivLp (m : ℕ) (L : ℝ) : Type :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (derivMeasure L)

private def indicatorSingleLp {m : ℕ} (L t : ℝ) (i : Fin m) : DerivLp m L :=
  indicatorConstLp 2 (s := Ioo (-L) t) measurableSet_Ioo (measure_ne_top (derivMeasure L) _)
    (EuclideanSpace.single i (1 : ℝ))

private def lpAntideriv {m : ℕ} (L : ℝ) (v : DerivLp m L) (t : ℝ) (i : Fin m) : ℝ :=
  ∫ s in (-L)..t, v s i

private lemma integrableOn_coord_Ioo {m : ℕ} {L : ℝ} (v : DerivLp m L) (i : Fin m) :
    IntegrableOn (fun s ↦ v s i) (Ioo (-L) L) volume := by
  simpa only [IntegrableOn, EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
    Integrable.const_inner (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
      ((Lp.memLp v).integrable one_le_two)

private lemma intervalIntegrable_coord {m : ℕ} {L : ℝ} (hL : 0 ≤ L) (v : DerivLp m L) (i : Fin m) :
    IntervalIntegrable (fun s ↦ v s i) volume (-L) L :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr (integrableOn_coord_Ioo v i)

private lemma continuousOn_lpAntideriv {m : ℕ} {L : ℝ} (hL : 0 ≤ L) (v : DerivLp m L) :
    ContinuousOn (lpAntideriv L v) (Icc (-L) L) :=
  continuousOn_pi.mpr fun i ↦
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (integrableOn_coord_Ioo v i) ⟨le_rfl, by linarith⟩

private lemma lpAntideriv_eq_inner {m : ℕ} {L : ℝ} (v : DerivLp m L) {t : ℝ}
    (ht : t ∈ Icc (-L) L) (i : Fin m) :
    lpAntideriv L v t i = ⟪indicatorSingleLp L t i, v⟫_ℝ := by
  rw [indicatorSingleLp, L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2),
    lpAntideriv, intervalIntegral.integral_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
  simp [EuclideanSpace.inner_single_left]

private lemma inner_indicatorSingleLp_le {m : ℕ} {L s t : ℝ} (hs : s ∈ Icc (-L) L)
    (hst : s ≤ t) (j i : Fin m) :
    ⟪indicatorSingleLp L s j, indicatorSingleLp L t i⟫_ℝ = if j = i then s + L else 0 := by
  rw [indicatorSingleLp, indicatorSingleLp, L2.inner_indicatorConstLp_indicatorConstLp,
    inter_eq_left.mpr (Ioo_subset_Ioo_right hst), Measure.real_def,
    Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo_right hs.2),
    ← Measure.real_def, Real.volume_real_Ioo_of_le hs.1]
  by_cases hji : j = i <;> simp [hji, EuclideanSpace.inner_single_left, sub_neg_eq_add]

private lemma abs_lpAntideriv_le {m : ℕ} {L : ℝ} (v : DerivLp m L) {t : ℝ}
    (ht : t ∈ Icc (-L) L) (i : Fin m) :
    |lpAntideriv L v t i| ≤ Real.sqrt (2 * L) * ‖v‖ := by
  rw [lpAntideriv_eq_inner v ht i]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hself := inner_indicatorSingleLp_le ht le_rfl i i
  simp only [↓reduceIte] at hself
  rw [← real_inner_self_eq_norm_sq, hself]; linarith [ht.2]

private lemma norm_sq_derivLp_eq_intervalIntegral {m : ℕ} {L : ℝ} (hL : 0 ≤ L) (v : DerivLp m L) :
    ‖v‖ ^ 2 = ∫ s in (-L)..L, ∑ i : Fin m, v s i ^ 2 := by
  have hle : -L ≤ L := by linarith
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hle,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]

private def lpPotentialForcing {m : ℕ} (L : ℝ) (a : ℝ → ℝ) (V : (Fin m → ℝ) → ℝ)
    (f : Fin m → ℝ → ℝ) (v : DerivLp m L) : ℝ :=
  ∫ t in (-L)..L, (∑ i : Fin m, lpAntideriv L v t i * f i t + a t * V (lpAntideriv L v t))

private def lpAction {m : ℕ} (L : ℝ) (a : ℝ → ℝ) (V : (Fin m → ℝ) → ℝ)
    (f : Fin m → ℝ → ℝ) (v : DerivLp m L) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + lpPotentialForcing L a V f v

private lemma tendsto_lpPotentialForcing_of_weak {m : ℕ} {L : ℝ} (hL : 0 < L)
    {a : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-L) L)) (hV : Continuous V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L) L)) {v : ℕ → DerivLp m L} {v₀ : DerivLp m L}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (DerivLp m L) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (DerivLp m L) v₀))) :
    Tendsto (fun n ↦ lpPotentialForcing L a V f (v n)) atTop
      (𝓝 (lpPotentialForcing L a V f v₀)) := by
  have hle : -L ≤ L := by linarith
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  set R : ℝ := Real.sqrt (2 * L) * max B 0
  let ac := clampIcc hle a
  let fc : Fin m → ℝ → ℝ := fun i ↦ clampIcc hle (f i)
  have hac : Continuous ac := continuous_clampIcc hle ha
  have hfc : ∀ i, Continuous (fc i) := fun i ↦ continuous_clampIcc hle (hf i)
  have hdens :
      Continuous (fun p : ℝ × (Fin m → ℝ) ↦ ∑ i : Fin m, p.2 i * fc i p.1 + ac p.1 * V p.2) := by
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -L) (b := L)).prod
    (isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc (a := -R) (b := R))
    |>.exists_bound_of_continuousOn hdens.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  simp only [lpPotentialForcing, intervalIntegral.integral_of_le hle]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((intervalIntegrable_potentialForcing_of_continuousOn (u := lpAntideriv L (v n))
      hle ha hV hf fun i ↦ (continuous_apply i).comp_continuousOn
        (continuousOn_lpAntideriv hL.le (v n))).1).aestronglyMeasurable)
    (integrable_const M) (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htIcc : t ∈ Icc (-L) L := Ioc_subset_Icc_self ht
    simpa [ac, fc, clampIcc_of_mem hle _ htIcc] using
      hM (t, lpAntideriv L (v n) t) ⟨htIcc, fun i _ ↦ abs_le.mp <|
        (abs_lpAntideriv_le (v n) htIcc i).trans <| mul_le_mul_of_nonneg_left
          ((hB (v n) (mem_range_self n)).trans (le_max_left B 0)) (Real.sqrt_nonneg _)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htIcc : t ∈ Icc (-L) L := Ioc_subset_Icc_self ht
    have hpt : Tendsto (fun n ↦ lpAntideriv L (v n) t) atTop (𝓝 (lpAntideriv L v₀ t)) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        simpa only [innerSL_apply_apply, ← lpAntideriv_eq_inner _ htIcc i] using
          TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
            (innerSL ℝ (indicatorSingleLp L t i))
    exact ((by fun_prop : Continuous fun z : Fin m → ℝ ↦
      ∑ i : Fin m, z i * f i t + a t * V z).tendsto _).comp hpt

private def zeroMeanSet (m : ℕ) (L : ℝ) : Set (DerivLp m L) :=
  ⋂ i : Fin m, {v : DerivLp m L | ⟪indicatorSingleLp L L i, v⟫_ℝ = 0}

private lemma add_smul_mem_zeroMeanSet {m : ℕ} {L : ℝ} {v w : DerivLp m L}
    (hv : v ∈ zeroMeanSet m L) (hw : w ∈ zeroMeanSet m L) (ε : ℝ) :
    v + ε • w ∈ zeroMeanSet m L := by
  simp only [zeroMeanSet, mem_iInter, mem_ofPred_eq] at hv hw ⊢
  intro i; rw [inner_add_right, inner_smul_right, hv i, hw i, mul_zero, add_zero]

private lemma hasDerivAt_lpAction_zero {m : ℕ} {L : ℝ} (hL : 0 < L)
    {a : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-L) L)) (hV : ContDiff ℝ 1 V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L) L)) (v w : DerivLp m L) :
    HasDerivAt (fun ε : ℝ ↦ lpAction L a V f (v + ε • w))
      (⟪v, w⟫_ℝ + ∫ t in (-L)..L,
        ∑ i : Fin m, (a t * fderiv ℝ V (lpAntideriv L v t) (Pi.single i 1) + f i t) *
          lpAntideriv L w t i) 0 := by
  have hle : -L ≤ L := by linarith
  have hnorm : HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * ‖v + ε • w‖ ^ 2) ⟪v, w⟫_ℝ 0 := by
    have hpoly : (fun ε : ℝ ↦ (1 / 2 : ℝ) * ‖v + ε • w‖ ^ 2) =
        fun ε : ℝ ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + ε * ⟪v, w⟫_ℝ + (1 / 2 : ℝ) * ‖w‖ ^ 2 * ε ^ 2 := by
      ext ε
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hpoly]
    convert (((hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * ‖v‖ ^ 2)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪v, w⟫_ℝ)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * ‖w‖ ^ 2))) using 1
    norm_num
  let u₀c := clampIcc hle (lpAntideriv L v)
  let ηc := clampIcc hle (lpAntideriv L w)
  let ac := clampIcc hle a
  let fc : Fin m → ℝ → ℝ := fun i ↦ clampIcc hle (f i)
  have hu₀c : Continuous u₀c := continuous_clampIcc hle (continuousOn_lpAntideriv hL.le v)
  have hηc : Continuous ηc := continuous_clampIcc hle (continuousOn_lpAntideriv hL.le w)
  have hac : Continuous ac := continuous_clampIcc hle ha
  have hfc : ∀ i, Continuous (fc i) := fun i ↦ continuous_clampIcc hle (hf i)
  have hVc : Continuous V := hV.continuous
  have hpart : ∀ i : Fin m, Continuous (fun z : Fin m → ℝ ↦ fderiv ℝ V z (Pi.single i 1)) :=
    fun i ↦ (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set F : ℝ → ℝ → ℝ := fun ε t ↦
    ∑ i : Fin m, (u₀c t i + ε * ηc t i) * fc i t + ac t * V (u₀c t + ε • ηc t)
  set F' : ℝ → ℝ → ℝ := fun ε t ↦
    ∑ i : Fin m, (ac t * fderiv ℝ V (u₀c t + ε • ηc t) (Pi.single i 1) + fc i t) * ηc t i
  have hΨ_eq : (fun ε : ℝ ↦ lpPotentialForcing L a V f (v + ε • w)) =
      fun ε : ℝ ↦ ∫ t in (-L)..L, F ε t := by
    ext ε; refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hle]; intro t ht
    have hlin : lpAntideriv L (v + ε • w) t = u₀c t + ε • ηc t := by
      ext i; simp only [u₀c, ηc, clampIcc_of_mem hle _ ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [lpAntideriv_eq_inner _ ht i, inner_add_right, inner_smul_right,
        ← lpAntideriv_eq_inner v ht i, ← lpAntideriv_eq_inner w ht i]
    simp [F, hlin, u₀c, ηc, ac, fc, clampIcc_of_mem hle _ ht]
  have hF_cont : ∀ ε : ℝ, Continuous (F ε) := fun ε ↦ by dsimp [F]; fun_prop
  have hF'_cont : Continuous (Function.uncurry F') := by dsimp [Function.uncurry, F']; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -L) (b := L)) |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (-L) L → ∀ ε ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun x ↦ F x t) (F' ε t) ε := by
    refine Filter.Eventually.of_forall fun t _ ε _ ↦ ?_
    have hd_lin : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin m, (u₀c t i + x * ηc t i) * fc i t)
        (∑ i : Fin m, ηc t i * fc i t) ε := by
      convert HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (((hasDerivAt_id' ε).mul_const (ηc t i)).const_add (u₀c t i)).mul_const (fc i t) using 1
      simp
    have hd_vec : HasDerivAt (fun x : ℝ ↦ u₀c t + x • ηc t) (ηc t) ε := by
      simpa using ((hasDerivAt_id' ε).smul_const (ηc t)).const_add (u₀c t)
    have hd_V : HasDerivAt (fun x : ℝ ↦ ac t * V (u₀c t + x • ηc t))
        (ac t * fderiv ℝ V (u₀c t + ε • ηc t) (ηc t)) ε :=
      ((hV.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hd_vec).const_mul (ac t)
    have happly : fderiv ℝ V (u₀c t + ε • ηc t) (ηc t) =
        ∑ i : Fin m, ηc t i * fderiv ℝ V (u₀c t + ε • ηc t) (Pi.single i 1) := by
      have hdecomp : ηc t = ∑ i : Fin m, ηc t i • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => arg 2; rw [hdecomp]
      rw [map_sum]; simp
    convert hd_lin.fun_add hd_V using 1
    dsimp only [F']; rw [happly, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hΨ_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun ε ↦ (hF_cont ε).aestronglyMeasurable)
    ((hF_cont 0).intervalIntegrable _ _)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht ε hε ↦
      hM (ε, t) ⟨hε, Ioc_subset_Icc_self (uIoc_of_le hle ▸ ht)⟩)
    intervalIntegrable_const h_diff).2
  have hF'0_eq : ∫ t in (-L)..L, F' 0 t = ∫ t in (-L)..L,
      ∑ i : Fin m, (a t * fderiv ℝ V (lpAntideriv L v t) (Pi.single i 1) + f i t) *
        lpAntideriv L w t i := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hle]; intro t ht
    simp [F', u₀c, ηc, ac, fc, clampIcc_of_mem hle _ ht]
  exact hnorm.fun_add (hΨ_eq ▸ hF'0_eq ▸ hΨ_deriv)

private lemma eq_sum_indicatorSingleLp_of_ortho_zeroMeanSet {m : ℕ} {L : ℝ} (hL : 0 < L)
    {z : DerivLp m L} (hortho : ∀ w ∈ zeroMeanSet m L, ⟪z, w⟫_ℝ = 0) :
    ∃ c : Fin m → ℝ, z = ∑ i : Fin m, c i • indicatorSingleLp L L i := by
  set c : Fin m → ℝ := fun i ↦ (2 * L)⁻¹ * ⟪indicatorSingleLp L L i, z⟫_ℝ
  set p : DerivLp m L := ∑ i : Fin m, c i • indicatorSingleLp L L i
  have hmemL : L ∈ Icc (-L) L := ⟨by linarith, le_rfl⟩
  have hp_eval : ∀ j : Fin m, ⟪indicatorSingleLp L L j, p⟫_ℝ = ⟪indicatorSingleLp L L j, z⟫_ℝ := by
    intro j; rw [inner_sum]
    simp_rw [real_inner_smul_right, inner_indicatorSingleLp_le hmemL le_rfl j]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c]
    have h2L : 2 * L ≠ 0 := by positivity
    field_simp [h2L]; ring
  have hzp_mem : z - p ∈ zeroMeanSet m L := by
    simp only [zeroMeanSet, mem_iInter, mem_ofPred_eq]
    intro j; rw [inner_sub_right, hp_eval j, sub_self]
  have hp_ortho : ⟪p, z - p⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, mem_iInter.mp hzp_mem i, mul_zero]
  have hnorm : ‖z - p‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hortho (z - p) hzp_mem, hp_ortho, sub_zero]
  exact ⟨c, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))⟩

private lemma memLp_continuousTuple {m : ℕ} (L : ℝ) (g : Fin m → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    MemLp (fun s ↦ ∑ i : Fin m, g i s • EuclideanSpace.single i (1 : ℝ)) 2 (derivMeasure L) := by
  have hcont : Continuous (fun s ↦ ∑ i : Fin m, g i s • EuclideanSpace.single i (1 : ℝ)) := by
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc (a := -L) (b := L) |>.exists_bound_of_continuousOn
    hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable M <|
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hM s (Ioo_subset_Icc_self hs)

private def continuousTupleToLp {m : ℕ} (L : ℝ) (g : Fin m → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) : DerivLp m L :=
  (memLp_continuousTuple L g hg).toLp _

private lemma continuousTupleToLp_ae {m : ℕ} {L : ℝ} (g : Fin m → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    ∀ᵐ s ∂derivMeasure L, ∀ i : Fin m, continuousTupleToLp L g hg s i = g i s := by
  filter_upwards [MemLp.coeFn_toLp (memLp_continuousTuple L g hg)] with s hs j
  change (memLp_continuousTuple L g hg).toLp _ s j = g j s; simp [hs, Pi.single_apply]

private lemma competitorDerivLp_exists {m : ℕ} {L L₁ : ℝ} (hL₁ : 0 < L₁) (hL₁L : L₁ ≤ L)
    {w : ℝ → Fin m → ℝ} (hw : ∀ i, ContDiffOn ℝ 1 (fun t ↦ w t i) (Icc (-L₁) L₁))
    (hw_left : w (-L₁) = 0) (hw_right : w L₁ = 0)
    {a : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-L) L)) (hV : Continuous V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L) L)) :
    ∃ wLp ∈ zeroMeanSet m L,
      lpAction L a V f wLp = hamiltonianAction L a V f (zeroExtendIcc L₁ w) := by
  have hlt₁ : -L₁ < L₁ := by linarith
  have hL : 0 < L := hL₁.trans_le hL₁L
  have hle : -L ≤ L := by linarith
  let w' : Fin m → ℝ → ℝ := fun i ↦
    clampIcc hlt₁.le (derivWithin (fun r ↦ w r i) (Icc (-L₁) L₁))
  have hw'_cont : ∀ i, Continuous (w' i) := fun i ↦
    continuous_clampIcc hlt₁.le ((hw i).continuousOn_derivWithin (uniqueDiffOn_Icc hlt₁) le_rfl)
  have hmem : MemLp ((Ioo (-L₁) L₁).indicator fun s ↦
      ∑ i : Fin m, w' i s • EuclideanSpace.single i (1 : ℝ)) 2 (derivMeasure L) :=
    MemLp.indicator measurableSet_Ioo.nullMeasurableSet (memLp_continuousTuple L w' hw'_cont)
  set wLp : DerivLp m L := hmem.toLp _
  have hwLp_ae : ∀ᵐ s ∂derivMeasure L, ∀ i : Fin m,
      wLp s i = if s ∈ Ioo (-L₁) L₁ then deriv (fun r ↦ w r i) s else 0 := by
    filter_upwards [MemLp.coeFn_toLp hmem] with s hs i
    change hmem.toLp _ s i = _; rw [hs]
    by_cases hs₁ : s ∈ Ioo (-L₁) L₁
    · simp [hs₁, w', clampIcc_of_mem hlt₁.le _ (Ioo_subset_Icc_self hs₁),
        derivWithin_of_mem_nhds (Icc_mem_nhds hs₁.1 hs₁.2), Pi.single_apply]
    · simp [hs₁]
  have hw_ext_cont : Continuous (zeroExtendIcc L₁ w) :=
    continuous_zeroExtendIcc hL₁.le (continuousOn_pi.mpr fun i ↦ (hw i).continuousOn)
      hw_left hw_right
  have hantideriv : ∀ t ∈ Icc (-L) L, lpAntideriv L wLp t = zeroExtendIcc L₁ w t := by
    intro t ht; ext i
    have hae_t := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      (hwLp_ae.mono fun s hs ↦ hs i)
    have hsub_uIcc : uIcc (-L) t ⊆ uIcc (-L) L := by
      rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc_right ht.2
    have hint_rhs : IntervalIntegrable
        (fun s ↦ if s ∈ Ioo (-L₁) L₁ then deriv (fun r ↦ w r i) s else 0) volume (-L) t :=
      ((intervalIntegrable_coord hL.le wLp i).mono_set hsub_uIcc).congr_ae
        (by rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]; exact hae_t)
    have hcongr_t : lpAntideriv L wLp t i =
        ∫ s in (-L)..t, (if s ∈ Ioo (-L₁) L₁ then deriv (fun r ↦ w r i) s else 0) := by
      rw [lpAntideriv, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
      exact integral_congr_ae hae_t
    have hleft_val : zeroExtendIcc L₁ w (-L) i = 0 := by
      rcases hL₁L.lt_or_eq with hltL | rfl
      · rw [zeroExtendIcc_of_not_mem w fun h ↦ not_le_of_gt (neg_lt_neg hltL) h.1, Pi.zero_apply]
      · rw [zeroExtendIcc_of_mem w ⟨le_rfl, hle⟩, hw_left, Pi.zero_apply]
    rw [hcongr_t, integral_eq_of_hasDerivAt_off_countable_of_le
      (fun r ↦ zeroExtendIcc L₁ w r i) _ ht.1 (({-L₁, L₁} : Set ℝ).toFinite.countable)
      ((continuous_apply i).comp hw_ext_cont).continuousOn
      (fun s hs ↦ hasDerivAt_zeroExtendIcc_off_endpoints hw hs.2 i) hint_rhs, hleft_val, sub_zero]
  have hwLp_mem : wLp ∈ zeroMeanSet m L := by
    simp only [zeroMeanSet, mem_iInter, mem_ofPred_eq]; intro i
    rw [← lpAntideriv_eq_inner wLp ⟨hle, le_rfl⟩ i, hantideriv L ⟨hle, le_rfl⟩]
    rcases hL₁L.lt_or_eq with hltL | rfl
    · rw [zeroExtendIcc_of_not_mem w fun h ↦ not_le_of_gt hltL h.2, Pi.zero_apply]
    · rw [zeroExtendIcc_of_mem w ⟨hle, le_rfl⟩, hw_right, Pi.zero_apply]
  refine ⟨wLp, hwLp_mem, ?_⟩
  have hkin_int : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * ∑ i : Fin m, wLp s i ^ 2)
      volume (-L) L := by
    have hsq : IntegrableOn (fun s ↦ ∑ i : Fin m, wLp s i ^ 2) (Ioo (-L) L) volume := by
      simpa only [IntegrableOn, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] using
        L2.integrable_inner (𝕜 := ℝ) wLp wLp
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr hsq).const_mul (1 / 2 : ℝ)
  have hpot_int := intervalIntegrable_potentialForcing_of_continuousOn (u := lpAntideriv L wLp)
    hle ha hV hf fun i ↦ (continuous_apply i).comp_continuousOn (continuousOn_lpAntideriv hL.le wLp)
  rw [lpAction, norm_sq_derivLp_eq_intervalIntegral hL.le wLp,
    ← intervalIntegral.integral_const_mul, lpPotentialForcing,
    ← intervalIntegral.integral_add hkin_int hpot_int,
    hamiltonianAction_def, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle, ← restrict_Ioo_eq_restrict_Ioc]
  have hnull : ({-L₁, L₁} : Set ℝ)ᶜ ∈ ae (derivMeasure L) := by
    rw [mem_ae_iff, compl_compl]; exact (({-L₁, L₁} : Set ℝ).toFinite.countable).measure_zero _
  refine integral_congr_ae ?_
  filter_upwards [hwLp_ae, ae_restrict_mem measurableSet_Ioo, hnull] with s hs hsIoo hs_ne
  have hderiv_eq : ∀ i : Fin m, wLp s i = deriv (fun r ↦ zeroExtendIcc L₁ w r i) s := fun i ↦ by
    rw [hs i, (hasDerivAt_zeroExtendIcc_off_endpoints hw hs_ne i).deriv]
  simp [hantideriv s (Ioo_subset_Icc_self hsIoo), hderiv_eq, add_assoc]

/-- **Tonelli variational existence and classical `C²` regularity for 1D Hamiltonian Dirichlet
systems.** Let `0 < L`, `a` be continuous on `[-L, L]`, `V` be `C¹`, and each `f i` be continuous
on `[-L, L]`. Under `-f₀(t) ≤ a(t) V(z) + ∑_i z_i f_i(t)` on `[-L, L] × ℝ^m` with `f₀`
interval-integrable on `[-L, L]`, there exists a componentwise `C²` curve `u` on `[-L, L]` with
`u (-L) = u L = 0` solving `u_i''(t) = a(t) ∂_{z_i} V(u(t)) + f_i(t)` on `(-L, L)` and minimizing
`ODE.hamiltonianAction` among `C¹` Dirichlet competitors on `[-L, L]` as well as zero-extended `C¹`
Dirichlet competitors from every subinterval `[-L₁, L₁]` (`0 < L₁ ≤ L`). -/
theorem exists_variational_hamiltonianDirichlet_sol {m : ℕ} {L : ℝ} (hL : 0 < L)
    {a f₀ : ℝ → ℝ} {V : (Fin m → ℝ) → ℝ} {f : Fin m → ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-L) L)) (hV : ContDiff ℝ 1 V)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-L) L)) (hf₀ : IntervalIntegrable f₀ volume (-L) L)
    (hbound : ∀ t ∈ Icc (-L) L, ∀ z : Fin m → ℝ, -f₀ t ≤ a t * V z + ∑ i : Fin m, z i * f i t) :
    ∃ u : ℝ → Fin m → ℝ,
      (∀ i : Fin m, ContDiffOn ℝ 2 (fun t ↦ u t i) (Icc (-L) L)) ∧
      u (-L) = 0 ∧ u L = 0 ∧
      (∀ t ∈ Ioo (-L) L, ∀ i : Fin m,
        deriv (deriv (fun s ↦ u s i)) t = a t * fderiv ℝ V (u t) (Pi.single i 1) + f i t) ∧
      (∀ w : ℝ → Fin m → ℝ, (∀ i : Fin m, ContDiffOn ℝ 1 (fun t ↦ w t i) (Icc (-L) L)) →
        w (-L) = 0 → w L = 0 → hamiltonianAction L a V f u ≤ hamiltonianAction L a V f w) ∧
      (∀ L₁ : ℝ, 0 < L₁ → L₁ ≤ L → ∀ w : ℝ → Fin m → ℝ,
        (∀ i : Fin m, ContDiffOn ℝ 1 (fun t ↦ w t i) (Icc (-L₁) L₁)) →
        w (-L₁) = 0 → w L₁ = 0 →
        hamiltonianAction L a V f u ≤ hamiltonianAction L₁ a V f w +
          (∫ t in (-L)..(-L₁), a t * V 0) + ∫ t in L₁..L, a t * V 0) := by
  have hle : -L ≤ L := by linarith
  set C := zeroMeanSet m L
  set φ : DerivLp m L → EReal := fun v ↦ (lpAction L a V f v : EReal)
  have hC_closed : TauCeti.IsWeakSeqClosed C :=
    (isClosed_iInter fun i ↦ isClosed_eq (innerSL ℝ (indicatorSingleLp L L i)).continuous
      continuous_const).isWeakSeqClosed_of_convex
      (convex_iInter fun i ↦ (innerSL ℝ (indicatorSingleLp L L i)).toLinearMap.ker.convex)
  have hφ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn φ C := by
    have hnorm_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
        (fun v : DerivLp m L ↦ (((1 / 2 : ℝ) * ‖v‖ ^ 2 : ℝ) : EReal)) := by
      convert (TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm
        (E := DerivLp m L) (p := 2) one_le_two).const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
      ext v; rw [Real.rpow_two, EReal.coe_mul]
    have hpot_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
        (fun v : DerivLp m L ↦ (lpPotentialForcing L a V f v : EReal)) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun v u hlim ↦
        ((continuous_coe_real_ereal.tendsto _).comp
          (tendsto_lpPotentialForcing_of_weak hL ha hV.continuous hf hlim)).liminf_eq.ge
    refine TauCeti.IsWeakSeqLowerSemicontinuous.isWeakSeqLowerSemicontinuousOn ?_ C
    convert hnorm_lsc.add hpot_lsc using 1; ext v; rw [← EReal.coe_add]; rfl
  have hφ_coerc : TauCeti.IsNormCoerciveOn φ C := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := 1 / 2)
      (β := ∫ t in (-L)..L, f₀ t) (p := 2) (by norm_num) one_le_two fun v _ ↦ ?_
    rw [EReal.coe_le_coe_iff, Real.rpow_two, lpAction]
    have hpot_int := intervalIntegrable_potentialForcing_of_continuousOn (u := lpAntideriv L v)
      hle ha hV.continuous hf fun i ↦
        (continuous_apply i).comp_continuousOn (continuousOn_lpAntideriv hL.le v)
    have hpot_ge : -(∫ t in (-L)..L, f₀ t) ≤ lpPotentialForcing L a V f v := by
      rw [← intervalIntegral.integral_neg, lpPotentialForcing]
      exact intervalIntegral.integral_mono_on hle hf₀.neg hpot_int fun t ht ↦ by
        linarith [hbound t ht (lpAntideriv L v t)]
    linarith
  obtain ⟨v₀, hv₀C, hmin, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    ⟨0, by simp [C, zeroMeanSet]⟩ hC_closed hφ_lsc (Or.inr hφ_coerc)
  have hv₀_min : ∀ v ∈ C, lpAction L a V f v₀ ≤ lpAction L a V f v := fun v hv ↦
    EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin v hv)
  set u₀ := lpAntideriv L v₀
  let g₀ : Fin m → ℝ → ℝ := fun i t ↦ a t * fderiv ℝ V (u₀ t) (Pi.single i 1) + f i t
  have hg_cont : ∀ i : Fin m, ContinuousOn (g₀ i) (Icc (-L) L) := fun i ↦
    (ha.mul (((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp_continuousOn
      (continuousOn_lpAntideriv hL.le v₀))).add (hf i)
  let gExt : Fin m → ℝ → ℝ := fun i ↦ clampIcc hle (g₀ i)
  have hgExt_cont : ∀ i : Fin m, Continuous (gExt i) := fun i ↦ continuous_clampIcc hle (hg_cont i)
  set G : Fin m → ℝ → ℝ := fun i t ↦ ∫ s in (-L)..t, gExt i s
  have hG_deriv : ∀ i : Fin m, ∀ t : ℝ, HasDerivAt (G i) (gExt i t) t := fun i t ↦
    intervalIntegral.integral_hasDerivAt_right ((hgExt_cont i).intervalIntegrable (-L) t)
      (hgExt_cont i).aestronglyMeasurable.stronglyMeasurableAtFilter (hgExt_cont i).continuousAt
  have hG_c1 : ∀ i : Fin m, ContDiff ℝ 1 (G i) := fun i ↦
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hG_deriv i t).differentiableAt,
      by simpa [funext fun t ↦ (hG_deriv i t).deriv] using hgExt_cont i⟩
  set GLp : DerivLp m L := continuousTupleToLp L G fun i ↦ (hG_c1 i).continuous
  have hortho : ∀ w ∈ C, ⟪v₀ - GLp, w⟫_ℝ = 0 := by
    intro w hwC
    have hloc : IsLocalMin (fun ε : ℝ ↦ lpAction L a V f (v₀ + ε • w)) 0 :=
      Filter.Eventually.of_forall fun ε ↦ by
        dsimp only; rw [zero_smul, add_zero]
        exact hv₀_min (v₀ + ε • w) (add_smul_mem_zeroMeanSet hv₀C hwC ε)
    have hfirst := hloc.hasDerivAt_eq_zero (hasDerivAt_lpAction_zero hL ha hV hf v₀ w)
    have hibp : (∫ t in (-L)..L, ∑ i : Fin m, g₀ i t * lpAntideriv L w t i) = -⟪GLp, w⟫_ℝ := by
      have hint_term : ∀ i, IntervalIntegrable (fun t ↦ g₀ i t * lpAntideriv L w t i)
          volume (-L) L := fun i ↦
        ((hg_cont i).mul ((continuous_apply i).comp_continuousOn
          (continuousOn_lpAntideriv hL.le w))).intervalIntegrable_of_Icc hle
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_term i]
      have hterm_eq : ∀ i, (∫ t in (-L)..L, g₀ i t * lpAntideriv L w t i) =
          -∫ t in (-L)..L, G i t * w t i := fun i ↦ by
        trans ∫ t in (-L)..L, deriv (G i) t • ∫ s in (-L)..t, w s i
        · refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have htIcc : t ∈ Icc (-L) L := uIcc_of_le hle ▸ ht
          dsimp only; rw [(hG_deriv i t).deriv]; dsimp only [gExt]
          rw [clampIcc_of_mem hle _ htIcc, smul_eq_mul, lpAntideriv]
        · rw [TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
            hle (hG_c1 i) (intervalIntegrable_coord hL.le w i)]
          have hw0 : ∫ s in (-L)..L, w s i = 0 := by
            rw [← lpAntideriv, lpAntideriv_eq_inner w ⟨hle, le_rfl⟩ i]; exact mem_iInter.mp hwC i
          rw [hw0, smul_zero, zero_sub]; rfl
      simp_rw [hterm_eq, Finset.sum_neg_distrib]
      have hGw_int : ∀ i : Fin m, IntervalIntegrable (fun t ↦ G i t * w t i) volume (-L) L :=
        fun i ↦ (intervalIntegrable_coord hL.le w i).continuousOn_mul
          (hG_c1 i).continuous.continuousOn
      rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hGw_int i,
        ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle,
        ← restrict_Ioo_eq_restrict_Ioc, L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [continuousTupleToLp_ae (L := L) G fun i ↦ (hG_c1 i).continuous] with s hs
      have hdecomp : GLp s = ∑ i : Fin m, G i s • EuclideanSpace.single i (1 : ℝ) := by
        ext j; dsimp only [GLp]; simp [hs j, Pi.single_apply]
      rw [hdecomp, sum_inner]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
    change ⟪v₀, w⟫_ℝ + ∫ t in (-L)..L, ∑ i : Fin m, g₀ i t * lpAntideriv L w t i = 0 at hfirst
    rw [hibp] at hfirst; rw [inner_sub_left]; linarith
  obtain ⟨c, hc_eq⟩ := eq_sum_indicatorSingleLp_of_ortho_zeroMeanSet hL hortho
  have hv₀_eq : v₀ = GLp + ∑ i : Fin m, c i • indicatorSingleLp L L i := by
    rw [add_comm]; exact sub_eq_iff_eq_add.mp hc_eq
  have hv₀_ae : ∀ᵐ s ∂derivMeasure L, ∀ i : Fin m, v₀ s i = G i s + c i := by
    have hsum_ae := (Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin m ↦ c i • indicatorSingleLp L L i)).trans <| eventuallyEq_sum fun i _ ↦
        (Lp.coeFn_smul (c i) (indicatorSingleLp L L i)).trans <| by
          dsimp only [indicatorSingleLp]
          filter_upwards [indicatorConstLp_coeFn_mem (p := 2) (s := Ioo (-L) L)
              (hs := measurableSet_Ioo) (hμs := measure_ne_top (derivMeasure L) _)
              (c := EuclideanSpace.single i (1 : ℝ)),
            ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
          change c i • _ = c i • EuclideanSpace.single i (1 : ℝ); rw [hs hsIoo]
    have hv_vec := hv₀_eq ▸ (Lp.coeFn_add GLp _).trans
      ((MemLp.coeFn_toLp (memLp_continuousTuple L G fun i ↦ (hG_c1 i).continuous)).add hsum_ae)
    filter_upwards [hv_vec] with s hs j
    simpa [Pi.single_apply] using congr_arg (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) hs
  set uSol : ℝ → Fin m → ℝ := fun t i ↦ ∫ s in (-L)..t, (G i s + c i)
  have huSol_deriv1 : ∀ i : Fin m, ∀ t : ℝ,
      HasDerivAt (fun s ↦ uSol s i) (G i t + c i) t := fun i t ↦ by
    have hcont_gc : Continuous (fun s ↦ G i s + c i) := (hG_c1 i).continuous.add continuous_const
    exact intervalIntegral.integral_hasDerivAt_right (hcont_gc.intervalIntegrable (-L) t)
      hcont_gc.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_gc.continuousAt
  have huSol_c2 : ∀ i : Fin m, ContDiff ℝ 2 (fun t ↦ uSol t i) := fun i ↦ by
    have hd_eq : deriv (fun t ↦ uSol t i) = fun t ↦ G i t + c i :=
      funext fun t ↦ (huSol_deriv1 i t).deriv
    exact (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun t ↦ (huSol_deriv1 i t).differentiableAt, by simp, hd_eq ▸ (hG_c1 i).add contDiff_const⟩
  have huSol_eq_u₀ : EqOn uSol u₀ (Icc (-L) L) := fun t ht ↦ by
    ext j; dsimp only [uSol, u₀, lpAntideriv]
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← restrict_Ioo_eq_restrict_Ioc]
    exact integral_congr_ae <| ae_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      (hv₀_ae.mono fun s hs ↦ (hs j).symm)
  have huSol_left : uSol (-L) = 0 := by ext i; simp [uSol]
  have huSol_right : uSol L = 0 := by
    rw [huSol_eq_u₀ ⟨hle, le_rfl⟩]; ext i
    dsimp only [u₀]; rw [lpAntideriv_eq_inner v₀ ⟨hle, le_rfl⟩ i]; exact mem_iInter.mp hv₀C i
  have huSol_ode : ∀ t ∈ Ioo (-L) L, ∀ i : Fin m,
      deriv (deriv (fun s ↦ uSol s i)) t = a t * fderiv ℝ V (uSol t) (Pi.single i 1) + f i t := by
    intro t ht i
    have htIcc : t ∈ Icc (-L) L := Ioo_subset_Icc_self ht
    have hd_eq : deriv (fun s ↦ uSol s i) = fun s ↦ G i s + c i :=
      funext fun s ↦ (huSol_deriv1 i s).deriv
    have hd2 : HasDerivAt (fun s ↦ G i s + c i) (gExt i t) t := by
      simpa using (hG_deriv i t).add_const (c i)
    rw [hd_eq, hd2.deriv]; dsimp only [gExt, g₀]
    rw [clampIcc_of_mem hle _ htIcc, huSol_eq_u₀ htIcc]
  have hact_uSol : hamiltonianAction L a V f uSol = lpAction L a V f v₀ := by
    have hkin_i : ∀ i : Fin m,
        IntervalIntegrable (fun s ↦ deriv (fun r ↦ uSol r i) s ^ 2) volume (-L) L :=
      fun i ↦ intervalIntegrable_deriv_sq_of_contDiffOn (by linarith)
        (((huSol_c2 i).of_le (by norm_num)).contDiffOn)
    rw [(hamiltonianAction_eq_add_of_contDiffOn hL ha hV.continuous hf
      fun i ↦ ((huSol_c2 i).of_le (by norm_num)).contDiffOn).2,
      ← intervalIntegral.integral_finsetSum fun i _ ↦ hkin_i i,
      lpAction, norm_sq_derivLp_eq_intervalIntegral hL.le v₀]
    congr 1
    · congr 1
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        ← restrict_Ioo_eq_restrict_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hv₀_ae] with s hs
      simp [fun i ↦ (huSol_deriv1 i s).deriv, hs]
    · rw [lpPotentialForcing]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hle]; intro s hs; simp [huSol_eq_u₀ hs, u₀]
  have hmin_sub : ∀ L₁ : ℝ, 0 < L₁ → L₁ ≤ L → ∀ w : ℝ → Fin m → ℝ,
      (∀ i : Fin m, ContDiffOn ℝ 1 (fun t ↦ w t i) (Icc (-L₁) L₁)) →
      w (-L₁) = 0 → w L₁ = 0 →
      hamiltonianAction L a V f uSol ≤ hamiltonianAction L₁ a V f w +
        (∫ t in (-L)..(-L₁), a t * V 0) + ∫ t in L₁..L, a t * V 0 := by
    intro L₁ hL₁ hL₁L w hw hw_left hw_right
    obtain ⟨wLp, hwLp_mem, hwLp_act⟩ :=
      competitorDerivLp_exists hL₁ hL₁L hw hw_left hw_right ha hV.continuous hf
    rw [hact_uSol, ← hamiltonianAction_zeroExtendIcc_eq_add hL₁.le hL₁L ha hV.continuous
      (fun i ↦ (hf i).mono (Icc_subset_Icc (by linarith) hL₁L)) hw, ← hwLp_act]
    exact hv₀_min wLp hwLp_mem
  refine ⟨uSol, fun i ↦ (huSol_c2 i).contDiffOn, huSol_left, huSol_right, huSol_ode, ?_, hmin_sub⟩
  intro w hw hw_left hw_right
  simpa using hmin_sub L hL le_rfl w hw hw_left hw_right

end VariationalDirichletExistence

/-! ### Examples, nontrivial existence, and sharpness counterexample -/

section WitnessesAndSharpness

/-- **Quadratic-potential uniqueness example.** On the nontrivial state space `Fin m → ℝ`
(`NeZero m`), for `0 < L`, `a = 1`, `f = 0`, and `V(z) = (1 / 2) ∑_i z_i²`, `u = 0` achieves
`hamiltonianAction = 0` and is the unique minimizer on `[-L, L]` among `C¹` curves. -/
theorem quadratic_hamiltonianAction_unique_zero_minimizer {m : ℕ} [NeZero m] {L : ℝ} (hL : 0 < L) :
    Nontrivial (Fin m → ℝ) ∧
    hamiltonianAction L (fun _ ↦ 1) (fun z : Fin m → ℝ ↦ (1 / 2 : ℝ) * ∑ i, z i ^ 2) 0 0 = 0 ∧
    ∀ u : ℝ → Fin m → ℝ,
      (∀ i : Fin m, ContDiffOn ℝ 1 (fun t ↦ u t i) (Icc (-L) L)) →
      (0 ≤ hamiltonianAction L (fun _ ↦ 1)
          (fun z : Fin m → ℝ ↦ (1 / 2 : ℝ) * ∑ i, z i ^ 2) 0 u ∧
        (hamiltonianAction L (fun _ ↦ 1)
            (fun z : Fin m → ℝ ↦ (1 / 2 : ℝ) * ∑ i, z i ^ 2) 0 u ≤ 0 →
          ∀ t ∈ Icc (-L) L, u t = 0)) := by
  have hnt : Nontrivial (Fin m → ℝ) := ⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congr_fun h 0)⟩
  set Vq : (Fin m → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * ∑ i, z i ^ 2
  have hVq_cont : Continuous Vq := by dsimp [Vq]; fun_prop
  refine ⟨hnt, by simp [hamiltonianAction, Vq], fun u hu ↦ ?_⟩
  have hlt : -L < L := by linarith
  have hsplit := (hamiltonianAction_eq_add_of_contDiffOn (a := fun _ ↦ 1) (V := Vq)
    (f := (0 : Fin m → ℝ → ℝ)) hL continuousOn_const hVq_cont
    (fun _ ↦ continuousOn_const) hu).2
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, one_mul] at hsplit
  have hkin_ge : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, ∫ t in (-L)..L, deriv (fun s ↦ u s i) t ^ 2 :=
    mul_nonneg (by norm_num) <| Finset.sum_nonneg fun i _ ↦
      intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
  have hpot_ge : 0 ≤ ∫ t in (-L)..L, Vq (u t) :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨by linarith, fun hle_zero t ht ↦ ?_⟩
  have hpot_cont : ContinuousOn (fun s ↦ Vq (u s)) (Icc (-L) L) :=
    hVq_cont.comp_continuousOn (continuousOn_pi.mpr fun i ↦ (hu i).continuousOn)
  have hae_zero : (fun s ↦ Vq (u s)) =ᵐ[volume.restrict (Ioc (-L) L)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hlt.le
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (hpot_cont.intervalIntegrable_of_Icc hlt.le)).mp (by linarith)
  have hVt : Vq (u t) = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume hlt.ne (by rwa [← restrict_Ioc_eq_restrict_Icc])
      hpot_cont continuousOn_const ht
  have hsum_zero : ∑ i : Fin m, u t i ^ 2 = 0 := by dsimp [Vq] at hVt; linarith
  ext i
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (Finset.mem_univ i))

/-- **Active forced Dirichlet witness.** Instantiating
`ODE.exists_variational_hamiltonianDirichlet_sol` with `m = 1`, `L = 1`, `a = 1`,
`V(z) = (1 / 2) z_0²`, and `f = 1` produces a genuinely nonzero `C²` solution `u` on `[-1, 1]`
satisfying `u(-1) = u(1) = 0` and `u''(t) = u(t) + 1` on `(-1, 1)`. -/
theorem exists_nonzero_variational_hamiltonianDirichlet_sol :
    Nontrivial (Fin 1 → ℝ) ∧
    ∃ u : ℝ → Fin 1 → ℝ,
      ContDiffOn ℝ 2 (fun t ↦ u t 0) (Icc (-1 : ℝ) 1) ∧ u (-1) = 0 ∧ u 1 = 0 ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, deriv (deriv (fun s ↦ u s 0)) t = u t 0 + 1) ∧
      ∃ t ∈ Ioo (-1 : ℝ) 1, u t ≠ 0 := by
  have hnt : Nontrivial (Fin 1 → ℝ) := ⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congr_fun h 0)⟩
  set V : (Fin 1 → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2
  have hV_fderiv : ∀ z : Fin 1 → ℝ, fderiv ℝ V z (Pi.single 0 1) = z 0 := fun z ↦ by
    let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
    have hsq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (z 0) (p0 z) := by
      change HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (z 0) (z 0)
      convert (hasDerivAt_pow 2 (z 0)).const_mul (1 / 2 : ℝ) using 1; norm_num; ring
    have hd : HasFDerivAt V ((z 0) • p0) z := hsq.comp_hasFDerivAt z p0.hasFDerivAt
    simpa [p0] using congr_arg (fun L ↦ L (Pi.single 0 1)) hd.fderiv
  obtain ⟨u, hu_c2, hu_left, hu_right, hu_ode, -, -⟩ :=
    exists_variational_hamiltonianDirichlet_sol (m := 1) (L := 1) zero_lt_one
      (a := fun _ ↦ 1) (f₀ := fun _ ↦ 1 / 2) (V := V) (f := fun _ _ ↦ 1)
      continuousOn_const (by dsimp [V]; fun_prop) (fun _ ↦ continuousOn_const)
      intervalIntegrable_const (fun _ _ z ↦ by simp [V]; nlinarith [sq_nonneg (z 0 + 1)])
  have hode_simp : ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (deriv (fun s ↦ u s 0)) t = u t 0 + 1 :=
    fun t ht ↦ by simpa [hV_fderiv (u t)] using hu_ode t ht 0
  have hne : ∃ t ∈ Ioo (-1 : ℝ) 1, u t ≠ 0 := by
    by_contra! hall
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have heq : (fun s ↦ u s 0) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun s hs ↦ by simp [hall s hs]
    have hd2_0 : deriv (deriv (fun s ↦ u s 0)) 0 = 0 := by simpa using heq.deriv.deriv_eq
    have h_at_0 := hode_simp 0 h0_mem
    rw [hd2_0, hall 0 h0_mem, Pi.zero_apply] at h_at_0; norm_num at h_at_0
  exact ⟨hnt, u, hu_c2 0, hu_left, hu_right, hode_simp, hne⟩

/-- **Sharpness of the lower-bound hypothesis (`V(z) = -z_0⁴` is unbounded below).** Without the
coercivity lower bound `a(t) V(z) + ∑_i z_i f_i(t) ≥ -f₀(t)`, for `m = 1`, `L = 1`, `a = 1`,
`f = 0`, and `V(z) = -z_0⁴`, `ODE.hamiltonianAction` is unbounded below on `C²` curves vanishing
at `±1`, so no global minimizer exists among `C¹` Dirichlet curves on `[-1, 1]`. -/
theorem unboundedBelow_quartic_hamiltonianAction_no_minimizer :
    (∀ B : ℝ, ∃ u : ℝ → Fin 1 → ℝ,
      ContDiff ℝ 2 (fun t ↦ u t 0) ∧ u (-1) = 0 ∧ u 1 = 0 ∧
      hamiltonianAction 1 (fun _ ↦ 1) (fun z : Fin 1 → ℝ ↦ -(z 0 ^ 4)) 0 u < B) ∧
    ¬ ∃ u₀ : ℝ → Fin 1 → ℝ,
      ContDiffOn ℝ 1 (fun t ↦ u₀ t 0) (Icc (-1 : ℝ) 1) ∧ u₀ (-1) = 0 ∧ u₀ 1 = 0 ∧
      ∀ w : ℝ → Fin 1 → ℝ,
        ContDiffOn ℝ 1 (fun t ↦ w t 0) (Icc (-1 : ℝ) 1) → w (-1) = 0 → w 1 = 0 →
        hamiltonianAction 1 (fun _ ↦ 1) (fun z : Fin 1 → ℝ ↦ -(z 0 ^ 4)) 0 u₀ ≤
          hamiltonianAction 1 (fun _ ↦ 1) (fun z : Fin 1 → ℝ ↦ -(z 0 ^ 4)) 0 w := by
  refine (and_iff_left_of_imp fun hunbdd ↦ ?_).mpr fun B ↦ ?_
  · rintro ⟨u₀, -, -, -, hmin⟩
    obtain ⟨w, hw_c2, hw_left, hw_right, hw_lt⟩ :=
      hunbdd (hamiltonianAction 1 (fun _ ↦ 1) (fun z : Fin 1 → ℝ ↦ -(z 0 ^ 4)) 0 u₀)
    exact not_le_of_gt hw_lt (hmin w (hw_c2.of_le (by norm_num)).contDiffOn hw_left hw_right)
  · set R : ℝ := max 3 (|B| + 3)
    set u : ℝ → Fin 1 → ℝ := fun t _ ↦ R * (1 - t ^ 2)
    have hu_c2 : ContDiff ℝ 2 (fun t ↦ u t 0) := by dsimp [u]; fun_prop
    have hderiv_u : ∀ t : ℝ, deriv (fun s ↦ u s 0) t = -2 * R * t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ R * (1 - s ^ 2)) (-2 * R * t) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).const_mul R) using 1
        norm_num; ring
      exact hd.deriv
    let gMaj : ℝ → ℝ := fun t ↦ (2 * R ^ 2 + R ^ 4) * t ^ 2 - (1 / 2 : ℝ) * R ^ 4
    have hP : ∀ t : ℝ, HasDerivAt
        (fun s ↦ ((2 * R ^ 2 + R ^ 4) / 3) * s ^ 3 - (1 / 2 : ℝ) * R ^ 4 * s) (gMaj t) t :=
      fun t ↦ by
        convert (((hasDerivAt_pow 3 t).const_mul ((2 * R ^ 2 + R ^ 4) / 3)).fun_sub
          ((hasDerivAt_id' t).const_mul ((1 / 2 : ℝ) * R ^ 4))) using 1
        dsimp [gMaj]; norm_num; ring
    have heq_int : actionIntegrand (fun _ ↦ 1) (fun z : Fin 1 → ℝ ↦ -(z 0 ^ 4)) 0 u =
        fun t : ℝ ↦ 2 * R ^ 2 * t ^ 2 - R ^ 4 * (1 - t ^ 2) ^ 4 := by
      ext t
      simp only [actionIntegrand, Fin.sum_univ_one, hderiv_u t, Pi.zero_apply, mul_zero,
        add_zero, one_mul, u]
      ring
    have hint_rhs : IntervalIntegrable gMaj volume (-1) 1 :=
      (by dsimp [gMaj]; fun_prop : Continuous gMaj).intervalIntegrable (-1) 1
    have hle_int : hamiltonianAction 1 (fun _ ↦ 1) (fun z : Fin 1 → ℝ ↦ -(z 0 ^ 4)) 0 u ≤
        ∫ t in (-1 : ℝ)..1, gMaj t := by
      rw [hamiltonianAction_def]
      change (∫ t in (-1 : ℝ)..1,
        actionIntegrand (fun _ ↦ 1) (fun z : Fin 1 → ℝ ↦ -(z 0 ^ 4)) 0 u t) ≤ _
      rw [heq_int]
      exact intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable (-1) 1) hint_rhs fun t _ ↦ by
          dsimp [gMaj]
          have hquart : 1 / 2 - t ^ 2 ≤ (1 - t ^ 2) ^ 4 := by
            nlinarith [sq_nonneg (t ^ 4 - 2 * t ^ 2 + 1 / 2), sq_nonneg (t ^ 2 - 1 / 2)]
          have hR4 : 0 ≤ R ^ 4 := by positivity
          nlinarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP t) hint_rhs] at hle_int
    have hR3 : 3 ≤ R := le_max_left _ _
    have hRB : |B| + 3 ≤ R := le_max_right _ _
    have hB_lt : -R < B := by linarith [neg_abs_le B]
    have hR_prod : 0 ≤ R ^ 2 * (R - 3) * (R + 3) := by positivity
    exact ⟨u, hu_c2, by ext i; simp [u], by ext i; simp [u], by nlinarith⟩

end WitnessesAndSharpness

end ODE
