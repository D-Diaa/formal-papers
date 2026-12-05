/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Parameter-Preserving One-Dimensional Transport: Definitions and Moment Evolution

Reusable definitions, compact-support integration by parts, conservation laws, and general moment
time-derivative identities for parameter-preserving one-dimensional nonlocal conservation laws
$\partial_t f(t, \eta, r) + \partial_r(a[f](t, \eta, r)\, f(t, \eta, r)) = 0$ on $I \times P
\times \mathbb{R}$, where $\eta \in P$ lies in a finite-dimensional real normed vector space and
transport acts in the scalar variable $r \in \mathbb{R}$.

## Main declarations

* `KineticTransport.nonlocalDrift`: the nonlocal velocity operator
  $a[f](t, \eta, r) = \int_{P \times \mathbb{R}} \mathcal{K}(\eta, r, \eta', r')\,
  f(t, \eta', r')\, d\eta'\, dr'$.
* `KineticTransport.nonlocalMoment`: weighted observable integral
  $M_\psi[f](t) = \int_{P \times \mathbb{R}} \psi(\eta, r)\, f(t, \eta, r)\, d\eta\, dr$.
* `KineticTransport.IsClassicalNonlocalTransportOn` and
  `KineticTransport.IsGlobalClassicalNonlocalTransport`: classical $C^1$ solutions on a nontrivial
  convex interval $I \ni 0$ (respectively $[0, \infty)$) with locally compact spatial support.
* `KineticTransport.integral_deriv_eq_zero_of_hasCompactSupport` and
  `KineticTransport.integral_mul_deriv_eq_neg_of_hasCompactSupport`: one-dimensional compact-support
  integration by parts on $\mathbb{R}$.
* `KineticTransport.IsClassicalNonlocalTransportOn.hasDerivWithinAt_nonlocalMoment`: master weak
  moment differentiation identity for arbitrary $C^1$ observables $\psi(\eta, r)$.
* `KineticTransport.IsClassicalNonlocalTransportOn.integral_slice_eq_init`,
  `KineticTransport.IsClassicalNonlocalTransportOn.integral_eq_init`,
  `KineticTransport.IsClassicalNonlocalTransportOn.integral_param_mul_eq_init`, and
  `KineticTransport.IsClassicalNonlocalTransportOn.integral_r_mul_eq_init`: slice-wise
  conservation, total mass conservation, general $\eta$-moment conservation, and first $r$-moment
  conservation under antisymmetric interaction kernels.
* `KineticTransport.IsClassicalNonlocalTransportOn.hasDerivWithinAt_secondMomentR` and
  `KineticTransport.IsClassicalNonlocalTransportOn.hasDerivWithinAt_sq_sub_param`: exact and
  antisymmetrized time derivatives of $m_{2,r}(t)$ and the relative energy
  $\int (r - \alpha(\eta))^2 f(t, \eta, r)\, d\eta\, dr$.
-/

@[expose] public section

namespace KineticTransport

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Nonlocal drift, observable moments, and classical solutions -/

section Definitions

variable {P : Type*} [MeasureSpace P]

/-- Nonlocal drift operator
$a[f](t, \eta, r) = \int_{P \times \mathbb{R}} \mathcal{K}(\eta, r, \eta', r')\,
f(t, \eta', r')\, d\eta'\, dr'$. -/
noncomputable def nonlocalDrift (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ)
    (t : ℝ) (η : P) (r : ℝ) : ℝ :=
  ∫ p : P × ℝ, K (η, r) p * f t p.1 p.2

/-- Definitional expansion of `KineticTransport.nonlocalDrift`. -/
theorem nonlocalDrift_def (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ) :
    nonlocalDrift K f = fun t η r ↦ ∫ p : P × ℝ, K (η, r) p * f t p.1 p.2 := rfl

@[simp, grind =]
theorem nonlocalDrift_apply (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ)
    (t : ℝ) (η : P) (r : ℝ) :
    nonlocalDrift K f t η r = ∫ p : P × ℝ, K (η, r) p * f t p.1 p.2 := rfl

/-- The nonlocal drift of the zero density vanishes identically. -/
theorem nonlocalDrift_zero (K : (P × ℝ) → (P × ℝ) → ℝ) (t : ℝ) (η : P) (r : ℝ) :
    nonlocalDrift K (0 : ℝ → P → ℝ → ℝ) t η r = 0 := by
  simp [nonlocalDrift_apply]

/-- Instantaneous observable moment
$M_\psi[f](t) = \int_{P \times \mathbb{R}} \psi(\eta, r)\, f(t, \eta, r)\, d\eta\, dr$. -/
noncomputable def nonlocalMoment (ψ : P → ℝ → ℝ) (f : ℝ → P → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p : P × ℝ, ψ p.1 p.2 * f t p.1 p.2

/-- Definitional expansion of `KineticTransport.nonlocalMoment`. -/
theorem nonlocalMoment_def (ψ : P → ℝ → ℝ) (f : ℝ → P → ℝ → ℝ) :
    nonlocalMoment ψ f = fun t ↦ ∫ p : P × ℝ, ψ p.1 p.2 * f t p.1 p.2 := rfl

@[simp, grind =]
theorem nonlocalMoment_apply (ψ : P → ℝ → ℝ) (f : ℝ → P → ℝ → ℝ) (t : ℝ) :
    nonlocalMoment ψ f t = ∫ p : P × ℝ, ψ p.1 p.2 * f t p.1 p.2 := rfl

/-- The instantaneous observable moment of the zero density vanishes identically. -/
theorem nonlocalMoment_zero (ψ : P → ℝ → ℝ) (t : ℝ) :
    nonlocalMoment ψ (0 : ℝ → P → ℝ → ℝ) t = 0 := by
  simp [nonlocalMoment_apply]

end Definitions

section ClassicalPredicate

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]

/-- Classical $C^1$ solution of the nonlocal parameter-preserving transport PDE
$\partial_t f + \partial_r(a[f] f) = 0$ on a nontrivial convex interval $I \subseteq \mathbb{R}$
containing $0$, with locally uniform compact spatial support on compact time subsets. -/
def IsClassicalNonlocalTransportOn (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ)
    (f₀ : P → ℝ → ℝ) (I : Set ℝ) : Prop :=
  0 ∈ I ∧ I.Nontrivial ∧ Convex ℝ I ∧
    ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) ∧
    (∀ η r, f 0 η r = f₀ η r) ∧
    (∀ J ⊆ I, IsCompact J → ∃ S : Set (P × ℝ), IsCompact S ∧
      ∀ t ∈ J, ∀ η r, (η, r) ∉ S → f t η r = 0) ∧
    (∀ t ∈ I, ∀ η r, ∃ dv : ℝ,
      HasDerivAt (fun y ↦ nonlocalDrift K f t η y * f t η y) dv r ∧
      HasDerivWithinAt (fun s ↦ f s η r) (-dv) I t)

/-- Definitional expansion of `KineticTransport.IsClassicalNonlocalTransportOn`. -/
theorem isClassicalNonlocalTransportOn_def (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ)
    (f₀ : P → ℝ → ℝ) (I : Set ℝ) :
    IsClassicalNonlocalTransportOn K f f₀ I =
      (0 ∈ I ∧ I.Nontrivial ∧ Convex ℝ I ∧
        ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) ∧
        (∀ η r, f 0 η r = f₀ η r) ∧
        (∀ J ⊆ I, IsCompact J → ∃ S : Set (P × ℝ), IsCompact S ∧
          ∀ t ∈ J, ∀ η r, (η, r) ∉ S → f t η r = 0) ∧
        (∀ t ∈ I, ∀ η r, ∃ dv : ℝ,
          HasDerivAt (fun y ↦ nonlocalDrift K f t η y * f t η y) dv r ∧
          HasDerivWithinAt (fun s ↦ f s η r) (-dv) I t)) := rfl

@[simp, grind =]
theorem isClassicalNonlocalTransportOn_iff {K : (P × ℝ) → (P × ℝ) → ℝ} {f : ℝ → P → ℝ → ℝ}
    {f₀ : P → ℝ → ℝ} {I : Set ℝ} :
    IsClassicalNonlocalTransportOn K f f₀ I ↔
      0 ∈ I ∧ I.Nontrivial ∧ Convex ℝ I ∧
        ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) ∧
        (∀ η r, f 0 η r = f₀ η r) ∧
        (∀ J ⊆ I, IsCompact J → ∃ S : Set (P × ℝ), IsCompact S ∧
          ∀ t ∈ J, ∀ η r, (η, r) ∉ S → f t η r = 0) ∧
        (∀ t ∈ I, ∀ η r, ∃ dv : ℝ,
          HasDerivAt (fun y ↦ nonlocalDrift K f t η y * f t η y) dv r ∧
          HasDerivWithinAt (fun s ↦ f s η r) (-dv) I t) := Iff.rfl

/-- Global forward-in-time classical $C^1$ solution on $[0, \infty)$. -/
def IsGlobalClassicalNonlocalTransport (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ)
    (f₀ : P → ℝ → ℝ) : Prop :=
  IsClassicalNonlocalTransportOn K f f₀ (Ici 0)

/-- Definitional expansion of `KineticTransport.IsGlobalClassicalNonlocalTransport`. -/
theorem isGlobalClassicalNonlocalTransport_def (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ)
    (f₀ : P → ℝ → ℝ) :
    IsGlobalClassicalNonlocalTransport K f f₀ =
      IsClassicalNonlocalTransportOn K f f₀ (Ici 0) := rfl

@[simp, grind =]
theorem isGlobalClassicalNonlocalTransport_iff {K : (P × ℝ) → (P × ℝ) → ℝ}
    {f : ℝ → P → ℝ → ℝ} {f₀ : P → ℝ → ℝ} :
    IsGlobalClassicalNonlocalTransport K f f₀ ↔
      IsClassicalNonlocalTransportOn K f f₀ (Ici 0) := Iff.rfl

end ClassicalPredicate

/-! ### 2. One-dimensional compact-support integration by parts -/

section CompactIBP

/-- **Integration by parts (total divergence)**: the integral over $\mathbb{R}$ of the derivative
of a compactly supported $C^1$ function $g \colon \mathbb{R} \to \mathbb{R}$ vanishes. -/
theorem integral_deriv_eq_zero_of_hasCompactSupport {g g' : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (hg_deriv : ∀ r : ℝ, HasDerivAt g (g' r) r)
    (hg'_cont : Continuous g') :
    ∫ r : ℝ, g' r = 0 := by
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hRM : R < M := (le_max_left R 0).trans_lt (lt_add_one _)
  have hg_zero : ∀ r : ℝ, r ∉ Icc (-M) M → g r = 0 := fun r hr ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hts
    have hball := hR hts
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hball
    exact hr ⟨by linarith, by linarith⟩
  have hg'_zero : ∀ r : ℝ, r ∉ Icc (-M) M → g' r = 0 := fun r hr ↦ by
    have hopen : IsOpen (Icc (-M) M)ᶜ := isClosed_Icc.isOpen_compl
    have hev : g =ᶠ[𝓝 r] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hr) fun y hy ↦ hg_zero y hy
    exact ((hasDerivAt_const r 0).congr_of_eventuallyEq hev).unique (hg_deriv r) |>.symm
  have hset : ∫ r : ℝ, g' r = ∫ r in Icc (-M) M, g' r :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hg'_zero).symm
  have hIoc : ∫ r in Icc (-M) M, g' r = ∫ r in (-M)..M, g' r := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hftc : ∫ r in (-M)..M, g' r = g M - g (-M) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg_deriv r)
      (hg'_cont.intervalIntegrable _ _)
  have hM_not : M ∉ tsupport g := fun hm ↦ by
    have hball := hR hm
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos hM_pos] at hball
    linarith
  have hnegM_not : -M ∉ tsupport g := fun hm ↦ by
    have hball := hR hm
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos hM_pos] at hball
    linarith
  rw [hset, hIoc, hftc, image_eq_zero_of_notMem_tsupport hM_not,
    image_eq_zero_of_notMem_tsupport hnegM_not, sub_zero]

/-- **Integration by parts (weighted form)**: for a $C^1$ test function $\varphi$ and a
compactly supported $C^1$ function $g$ on $\mathbb{R}$,
$\int_{\mathbb{R}} \varphi(r)\, g'(r)\, dr = -\int_{\mathbb{R}} \varphi'(r)\, g(r)\, dr$. -/
theorem integral_mul_deriv_eq_neg_of_hasCompactSupport {φ φ' g g' : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r)
    (hg_deriv : ∀ r : ℝ, HasDerivAt g (g' r) r) (hφ_cont : Continuous φ)
    (hφ'_cont : Continuous φ') (hg_cont : Continuous g) (hg'_cont : Continuous g') :
    ∫ r : ℝ, φ r * g' r = -∫ r : ℝ, φ' r * g r := by
  have hprod_supp : HasCompactSupport (fun r ↦ φ r * g r) := hg_supp.mul_left
  have hprod_deriv : ∀ r : ℝ,
      HasDerivAt (fun y ↦ φ y * g y) (φ' r * g r + φ r * g' r) r :=
    fun r ↦ (hφ_deriv r).mul (hg_deriv r)
  have h0 : ∫ r : ℝ, (φ' r * g r + φ r * g' r) = 0 :=
    integral_deriv_eq_zero_of_hasCompactSupport hprod_supp hprod_deriv
      ((hφ'_cont.mul hg_cont).add (hφ_cont.mul hg'_cont))
  have hi1 : Integrable (fun r ↦ φ' r * g r) :=
    (hφ'_cont.mul hg_cont).integrable_of_hasCompactSupport hg_supp.mul_left
  have hg'_supp : HasCompactSupport g' := by
    refine HasCompactSupport.intro hg_supp.isCompact fun r hr ↦ ?_
    have hev : g =ᶠ[𝓝 r] fun _ ↦ 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hr) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
    exact ((hasDerivAt_const r 0).congr_of_eventuallyEq hev).unique (hg_deriv r) |>.symm
  have hi2 : Integrable (fun r ↦ φ r * g' r) :=
    (hφ_cont.mul hg'_cont).integrable_of_hasCompactSupport hg'_supp.mul_left
  rw [integral_add hi1 hi2] at h0
  linarith

end CompactIBP

/-! ### 3. Internal interval and dominated differentiation helpers -/

section Helpers

private lemma compact_convex_nhdsWithin {I : Set ℝ} (hI : Convex ℝ I) {t : ℝ} (ht : t ∈ I) :
    ∃ K₀ ⊆ I, t ∈ K₀ ∧ IsCompact K₀ ∧ Convex ℝ K₀ ∧ K₀ ∈ 𝓝[I] t := by
  by_cases ha : ∃ a ∈ I, a < t <;> by_cases hb : ∃ b ∈ I, t < b
  · obtain ⟨a, haI, hat⟩ := ha; obtain ⟨b, hbI, htb⟩ := hb
    exact ⟨Icc a b, hI.ordConnected.out haI hbI, ⟨hat.le, htb.le⟩, isCompact_Icc, convex_Icc a b,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
  · obtain ⟨a, haI, hat⟩ := ha
    exact ⟨Icc a t, hI.ordConnected.out haI ht, right_mem_Icc.mpr hat.le, isCompact_Icc,
      convex_Icc a t, mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat,
        fun s hs ↦ ⟨hs.1.le, not_lt.mp fun hlt ↦ hb ⟨s, hs.2, hlt⟩⟩⟩⟩
  · obtain ⟨b, hbI, htb⟩ := hb
    exact ⟨Icc t b, hI.ordConnected.out ht hbI, left_mem_Icc.mpr htb.le, isCompact_Icc,
      convex_Icc t b, mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb,
        fun s hs ↦ ⟨not_lt.mp fun hlt ↦ ha ⟨s, hs.2, hlt⟩, hs.1.le⟩⟩⟩
  · exact ⟨{t}, singleton_subset_iff.mpr ht, mem_singleton t, isCompact_singleton,
      convex_singleton t, mem_nhdsWithin.mpr ⟨univ, isOpen_univ, trivial, fun s hs ↦
        mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ hb ⟨s, hs.2, hlt⟩)
          (not_lt.mp fun hlt ↦ ha ⟨s, hs.2, hlt⟩))⟩⟩

private lemma integral_hasDerivWithinAt_of_dominated_nhdsWithin {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F F' : ℝ → α → ℝ} {bound : α → ℝ} {I K : Set ℝ} {t : ℝ} (htK : t ∈ K)
    (hK_conv : Convex ℝ K) (hK_nhds : K ∈ 𝓝[I] t) (hF_meas : ∀ s ∈ K, AEStronglyMeasurable (F s) μ)
    (hF_int : Integrable (F t) μ) (h_bound : ∀ s ∈ K, ∀ a, ‖F' s a‖ ≤ bound a)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ s ∈ K, ∀ a, HasDerivWithinAt (fun r ↦ F r a) (F' s a) K s) :
    HasDerivWithinAt (fun s ↦ ∫ a, F s a ∂μ) (∫ a, F' t a ∂μ) I t := by
  have hlip : ∀ s ∈ K, ∀ a, ‖F s a - F t a‖ ≤ bound a * ‖s - t‖ := fun s hs a ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr ↦ h_diff r hr a)
      (fun r hr ↦ h_bound r hr a) hK_conv htK hs
  let U : Set ℝ := K ∩ ball t 1
  have hU_punct : U ∩ (I \ {t}) ∈ 𝓝[I \ {t}] t := Filter.inter_mem
    (nhdsWithin_mono t sdiff_subset
      (Filter.inter_mem hK_nhds (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t one_pos))))
    self_mem_nhdsWithin
  have hF_int_U : ∀ s ∈ U, Integrable (F s) μ := fun s hs ↦
    integrable_of_norm_sub_le (hF_meas s hs.1) hF_int bound_int <| ae_of_all _ fun a ↦ by
      rw [norm_sub_rev]
      exact (hlip s hs.1 a).trans (mul_le_of_le_one_right
        ((norm_nonneg _).trans (h_bound t htK a)) (mem_ball.mp hs.2).le)
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_congr' (by
    filter_upwards [hU_punct] with s hs
    simp only [slope_def_module, ← integral_sub (hF_int_U s hs.1) hF_int, integral_smul] :
    slope (fun s ↦ ∫ a, F s a ∂μ) t =ᶠ[𝓝[I \ {t}] t] fun s ↦ ∫ a, slope (F · a) t s ∂μ)]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ bound_int (ae_of_all _
    fun a ↦ hasDerivWithinAt_iff_tendsto_slope.mp ((h_diff t htK a).mono_of_mem_nhdsWithin hK_nhds))
  · filter_upwards [hU_punct] with s hs
    exact ((hF_meas s hs.1.1).sub (hF_meas t htK)).const_smul (s - t)⁻¹
  · filter_upwards [hU_punct] with s hs; refine ae_of_all _ fun a ↦ ?_
    have hne : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.2.2)
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← Real.norm_eq_abs (s - t)]
    exact (mul_le_mul_of_nonneg_left (hlip s hs.1.1 a) (inv_nonneg.mpr (norm_nonneg _))).trans_eq
      (by rw [← mul_assoc, mul_comm _ (bound a), mul_assoc, inv_mul_cancel₀ hne, mul_one])

end Helpers

/-! ### 4. Projections, regularity, and conservation / moment theorems -/

namespace IsClassicalNonlocalTransportOn

section BasicProps

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]
variable {K : (P × ℝ) → (P × ℝ) → ℝ} {f : ℝ → P → ℝ → ℝ} {f₀ : P → ℝ → ℝ} {I : Set ℝ}

lemma zero_mem (h : IsClassicalNonlocalTransportOn K f f₀ I) : 0 ∈ I := h.1

lemma nontrivial (h : IsClassicalNonlocalTransportOn K f f₀ I) : I.Nontrivial := h.2.1

lemma convex (h : IsClassicalNonlocalTransportOn K f f₀ I) : Convex ℝ I := h.2.2.1

lemma contDiffOn (h : IsClassicalNonlocalTransportOn K f f₀ I) :
    ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) := h.2.2.2.1

lemma init (h : IsClassicalNonlocalTransportOn K f f₀ I) (η : P) (r : ℝ) :
    f 0 η r = f₀ η r := h.2.2.2.2.1 η r

lemma exists_compact_support (h : IsClassicalNonlocalTransportOn K f f₀ I) {J : Set ℝ}
    (hJI : J ⊆ I) (hJ : IsCompact J) :
    ∃ S : Set (P × ℝ), IsCompact S ∧ ∀ t ∈ J, ∀ η r, (η, r) ∉ S → f t η r = 0 :=
  h.2.2.2.2.2.1 J hJI hJ

lemma hasDerivAt_flux (h : IsClassicalNonlocalTransportOn K f f₀ I) {t : ℝ} (ht : t ∈ I)
    (η : P) (r : ℝ) :
    HasDerivAt (fun y ↦ nonlocalDrift K f t η y * f t η y)
      (deriv (fun y ↦ nonlocalDrift K f t η y * f t η y) r) r := by
  obtain ⟨dv, hdv, _⟩ := h.2.2.2.2.2.2 t ht η r
  simpa only [hdv.deriv] using hdv

lemma hasDerivWithinAt_time (h : IsClassicalNonlocalTransportOn K f f₀ I) {t : ℝ} (ht : t ∈ I)
    (η : P) (r : ℝ) :
    HasDerivWithinAt (fun s ↦ f s η r)
      (-deriv (fun y ↦ nonlocalDrift K f t η y * f t η y) r) I t := by
  obtain ⟨dv, hdv, hdt⟩ := h.2.2.2.2.2.2 t ht η r
  simpa only [hdv.deriv] using hdt

lemma hasCompactSupport_uncurry (h : IsClassicalNonlocalTransportOn K f f₀ I) {t : ℝ}
    (ht : t ∈ I) :
    HasCompactSupport (fun p : P × ℝ ↦ f t p.1 p.2) := by
  obtain ⟨S, hS, hS_zero⟩ := h.exists_compact_support (singleton_subset_iff.mpr ht)
    isCompact_singleton
  exact HasCompactSupport.of_support_subset_isCompact hS fun p hp ↦ by
    by_contra hnot
    exact hp (hS_zero t (mem_singleton t) p.1 p.2 hnot)

lemma hasCompactSupport_slice (h : IsClassicalNonlocalTransportOn K f f₀ I) {t : ℝ}
    (ht : t ∈ I) (η : P) :
    HasCompactSupport (f t η) := by
  obtain ⟨S, hS, hS_zero⟩ := h.exists_compact_support (singleton_subset_iff.mpr ht)
    isCompact_singleton
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : P × ℝ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
    fun r hr ↦ ?_
  by_contra hnot
  apply hr
  refine hS_zero t (mem_singleton t) η r fun hmem ↦ hnot ?_
  have hb := hR hmem
  simp only [mem_closedBall_zero_iff, Prod.norm_def] at hb
  rw [mem_closedBall_zero_iff]
  exact (le_max_right ‖η‖ ‖r‖).trans hb

lemma continuous_slice (h : IsClassicalNonlocalTransportOn K f f₀ I) {t : ℝ} (ht : t ∈ I) :
    Continuous (fun p : P × ℝ ↦ f t p.1 p.2) :=
  h.contDiffOn.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    fun p ↦ ⟨ht, mem_univ p⟩

lemma continuous_slice_r (h : IsClassicalNonlocalTransportOn K f f₀ I) {t : ℝ} (ht : t ∈ I)
    (η : P) :
    Continuous (f t η) :=
  (h.continuous_slice ht).comp (continuous_const.prodMk continuous_id)

lemma integrable_uncurry [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)]
    (h : IsClassicalNonlocalTransportOn K f f₀ I) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun p : P × ℝ ↦ f t p.1 p.2) :=
  (h.continuous_slice ht).integrable_of_hasCompactSupport (h.hasCompactSupport_uncurry ht)

end BasicProps

section EvolutionAndConservation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasureSpace P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)]
  {K : (P × ℝ) → (P × ℝ) → ℝ} {f : ℝ → P → ℝ → ℝ} {f₀ : P → ℝ → ℝ} {I : Set ℝ}

private lemma uniqueDiffOn_of_convex_nontrivial {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hJ_nt : J.Nontrivial) : UniqueDiffOn ℝ J :=
  uniqueDiffOn_convex hJ_conv (hJ_conv.nontrivial_iff_nonempty_interior.mp hJ_nt)

private lemma is_const_of_hasDerivWithinAt_zero {g : ℝ → ℝ} {J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hg : ∀ t ∈ J, HasDerivWithinAt g 0 J t) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    g x = g y := by
  by_cases hJ_nt : J.Nontrivial
  · have hux : UniqueDiffOn ℝ J := uniqueDiffOn_of_convex_nontrivial hJ_conv hJ_nt
    refine hJ_conv.is_const_of_fderivWithin_eq_zero (fun t ht ↦ (hg t ht).differentiableWithinAt)
      (fun t ht ↦ ?_) hx hy
    rw [← toSpanSingleton_derivWithin, (hg t ht).derivWithin (hux t ht),
      ContinuousLinearMap.toSpanSingleton_zero]
  · rw [not_nontrivial_iff] at hJ_nt
    have hxy : x = y := hJ_nt hx hy
    rw [hxy]

omit [FiniteDimensional ℝ P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)] in
private lemma timePartial_eq_neg_deriv_flux (h : IsClassicalNonlocalTransportOn K f f₀ I)
    {t : ℝ} (ht : t ∈ I) (η : P) (r : ℝ) :
    fderivWithin ℝ (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) (t, η, r) (1, 0, 0) =
      -deriv (fun y ↦ nonlocalDrift K f t η y * f t η y) r := by
  have hux : UniqueDiffWithinAt ℝ I t :=
    uniqueDiffOn_of_convex_nontrivial h.convex h.nontrivial t ht
  have hfdw := ((h.contDiffOn.differentiableOn one_ne_zero) (t, η, r)
    ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, η, r)) ((1 : ℝ), (0 : P), (0 : ℝ)) I t :=
    (hasDerivWithinAt_id t I).prodMk
      ((hasDerivWithinAt_const t I η).prodMk (hasDerivWithinAt_const t I r))
  have hcomp : HasDerivWithinAt (fun s ↦ f s η r)
      ((fderivWithin ℝ (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) (t, η, r)) (1, 0, 0))
      I t :=
    (hfdw.comp_hasDerivWithinAt t hline (fun s hs ↦ Set.mk_mem_prod hs (mem_univ (η, r))) :)
  have heq := hux.eq hcomp (h.hasDerivWithinAt_time ht η r)
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq

omit [FiniteDimensional ℝ P] in
private lemma flux_continuous_r (h : IsClassicalNonlocalTransportOn K f f₀ I)
    (hK_cont : Continuous (Function.uncurry K)) {t : ℝ} (ht : t ∈ I) (η : P) :
    Continuous (fun y ↦ nonlocalDrift K f t η y * f t η y) := by
  have hdrift : Continuous (fun y ↦ nonlocalDrift K f t η y) := by
    obtain ⟨S, hS, hS_zero⟩ := h.exists_compact_support (singleton_subset_iff.mpr ht)
      isCompact_singleton
    have hc : Continuous (fun q : ℝ × (P × ℝ) ↦ K (η, q.1) q.2 * f t q.2.1 q.2.2) :=
      (hK_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).mul
        ((h.continuous_slice ht).comp continuous_snd)
    have hcontOn := continuousOn_integral_of_compact_support (μ := (volume : Measure (P × ℝ)))
      (f := fun y p ↦ K (η, y) p * f t p.1 p.2) (s := univ) hS hc.continuousOn
      fun y p _ hp ↦ by simp [hS_zero t (mem_singleton t) p.1 p.2 hp]
    exact continuous_iff_continuousAt.mpr fun y₀ ↦ hcontOn.continuousAt univ_mem
  exact hdrift.mul (h.continuous_slice_r ht η)

omit [FiniteDimensional ℝ P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)] in
private lemma deriv_flux_continuous_r (h : IsClassicalNonlocalTransportOn K f f₀ I)
    {t : ℝ} (ht : t ∈ I) (η : P) :
    Continuous (fun y ↦ deriv (fun z ↦ nonlocalDrift K f t η z * f t η z) y) := by
  have hUnique : UniqueDiffOn ℝ (I ×ˢ (univ : Set (P × ℝ))) :=
    (uniqueDiffOn_of_convex_nontrivial h.convex h.nontrivial).prod uniqueDiffOn_univ
  have hfd : Continuous (fun y : ℝ ↦
      fderivWithin ℝ (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) (t, η, y)) :=
    (h.contDiffOn.continuousOn_fderivWithin hUnique le_rfl).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      fun y ↦ ⟨ht, mem_univ (η, y)⟩
  have hclm : Continuous (fun y : ℝ ↦
      -(fderivWithin ℝ (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) (t, η, y)
        (1, 0, 0))) :=
    (hfd.clm_apply continuous_const).neg
  refine hclm.congr fun y ↦ ?_
  rw [h.timePartial_eq_neg_deriv_flux ht η y, neg_neg]

omit [FiniteDimensional ℝ P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)] in
private lemma deriv_flux_continuous_uncurry (h : IsClassicalNonlocalTransportOn K f f₀ I)
    {t : ℝ} (ht : t ∈ I) :
    Continuous (fun p : P × ℝ ↦ deriv (fun z ↦ nonlocalDrift K f t p.1 z * f t p.1 z) p.2) := by
  have hUnique : UniqueDiffOn ℝ (I ×ˢ (univ : Set (P × ℝ))) :=
    (uniqueDiffOn_of_convex_nontrivial h.convex h.nontrivial).prod uniqueDiffOn_univ
  have hfd : Continuous (fun p : P × ℝ ↦
      fderivWithin ℝ (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) (t, p.1, p.2)) :=
    (h.contDiffOn.continuousOn_fderivWithin hUnique le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) fun p ↦ ⟨ht, mem_univ p⟩
  have hclm : Continuous (fun p : P × ℝ ↦
      -(fderivWithin ℝ (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ) (t, p.1, p.2)
        (1, 0, 0))) :=
    (hfd.clm_apply continuous_const).neg
  refine hclm.congr fun p ↦ ?_
  rw [h.timePartial_eq_neg_deriv_flux ht p.1 p.2, neg_neg]

omit [FiniteDimensional ℝ P] in
private lemma integrable_drift_mul_slice (h : IsClassicalNonlocalTransportOn K f f₀ I)
    (hK_cont : Continuous (Function.uncurry K)) {t : ℝ} (ht : t ∈ I)
    {χ : P → ℝ → ℝ} (hχ : Continuous (Function.uncurry χ)) :
    Integrable (fun p : P × ℝ ↦ χ p.1 p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) := by
  obtain ⟨S, hS, hS_zero⟩ := h.exists_compact_support (singleton_subset_iff.mpr ht)
    isCompact_singleton
  have hdrift_cont : Continuous (fun p : P × ℝ ↦ nonlocalDrift K f t p.1 p.2) := by
    have hc : Continuous (fun q : (P × ℝ) × (P × ℝ) ↦ K q.1 q.2 * f t q.2.1 q.2.2) :=
      (hK_cont.comp (continuous_fst.prodMk continuous_snd)).mul
        ((h.continuous_slice ht).comp continuous_snd)
    have hcontOn := continuousOn_integral_of_compact_support (μ := (volume : Measure (P × ℝ)))
      (f := fun p q ↦ K p q * f t q.1 q.2) (s := univ) hS hc.continuousOn
      fun p q _ hq ↦ by simp [hS_zero t (mem_singleton t) q.1 q.2 hq]
    exact continuous_iff_continuousAt.mpr fun p₀ ↦ hcontOn.continuousAt univ_mem
  have hfull_cont : Continuous
      (fun p : P × ℝ ↦ χ p.1 p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) :=
    (hχ.mul hdrift_cont).mul (h.continuous_slice ht)
  have hsupp : HasCompactSupport
      (fun p : P × ℝ ↦ χ p.1 p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) :=
    (h.hasCompactSupport_uncurry ht).mul_left
  exact hfull_cont.integrable_of_hasCompactSupport hsupp

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] [BorelSpace P]
  [IsFiniteMeasureOnCompacts (volume : Measure P)] in
private lemma deriv_flux_eq_zero_of_notMem {t : ℝ} {S : Set (P × ℝ)} {R : ℝ}
    (hS : ∀ η r, (η, r) ∉ S → f t η r = 0) (hR : S ⊆ closedBall (0 : P × ℝ) R)
    {p : P × ℝ} (hp : p ∉ closedBall (0 : P × ℝ) (max R 0 + 1)) :
    deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2 = 0 := by
  have hnorm : max R 0 + 1 < ‖p‖ := by simpa [mem_closedBall_zero_iff] using hp
  have hev : (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
    by_cases hP : max R 0 < ‖p.1‖
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hnotS : (p.1, y) ∉ S := fun hm ↦ by
        have hb := hR hm
        rw [mem_closedBall_zero_iff, Prod.norm_def] at hb
        linarith [le_max_left ‖p.1‖ ‖y‖, le_max_left R 0]
      simp [hS p.1 y hnotS]
    · have hp2 : max R 0 + 1 < ‖p.2‖ := by
        have : ‖p‖ = max ‖p.1‖ ‖p.2‖ := Prod.norm_def p
        rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith
        · linarith
      have hopen : IsOpen (closedBall (0 : ℝ) (max R 0))ᶜ := isClosed_closedBall.isOpen_compl
      have hmem : p.2 ∈ (closedBall (0 : ℝ) (max R 0))ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff]
        linarith
      filter_upwards [hopen.mem_nhds hmem] with y hy
      rw [mem_compl_iff, mem_closedBall_zero_iff] at hy
      have hnotS : (p.1, y) ∉ S := fun hm ↦ by
        have hb := hR hm
        rw [mem_closedBall_zero_iff, Prod.norm_def] at hb
        exact hy ((le_max_right ‖p.1‖ ‖y‖).trans (hb.trans (le_max_left R 0)))
      simp [hS p.1 y hnotS]
  exact ((hasDerivAt_const p.2 0).congr_of_eventuallyEq hev).deriv

private lemma hasDerivWithinAt_compact_time_integral (h : IsClassicalNonlocalTransportOn K f f₀ I)
    {t : ℝ} (ht : t ∈ I) {ψ : P → ℝ → ℝ} (hψ : Continuous (Function.uncurry ψ)) :
    HasDerivWithinAt (fun s ↦ ∫ p : P × ℝ, ψ p.1 p.2 * f s p.1 p.2)
      (∫ p : P × ℝ,
        ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2)) I t := by
  obtain ⟨K₀, hK₀I, htK₀, hK₀_comp, hK₀_conv, hK₀_nhds⟩ :=
    compact_convex_nhdsWithin h.convex ht
  obtain ⟨S, hS_comp, hS_zero⟩ := h.exists_compact_support hK₀I hK₀_comp
  obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall (0 : P × ℝ)
  set B : Set (P × ℝ) := closedBall (0 : P × ℝ) (max R 0 + 1)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hB_meas : MeasurableSet B := hB_comp.measurableSet
  have hB_fin : volume B < ⊤ := by
    rw [Measure.volume_eq_prod]
    exact hB_comp.measure_lt_top
  have hUnique : UniqueDiffOn ℝ (I ×ˢ (univ : Set (P × ℝ))) :=
    (uniqueDiffOn_of_convex_nontrivial h.convex h.nontrivial).prod uniqueDiffOn_univ
  have hdt_cont : ContinuousOn
      (fun q : ℝ × P × ℝ ↦
        fderivWithin ℝ (fun q' : ℝ × P × ℝ ↦ f q'.1 q'.2.1 q'.2.2) (I ×ˢ univ) q (1, 0, 0))
      (K₀ ×ˢ B) :=
    ((h.contDiffOn.continuousOn_fderivWithin hUnique le_rfl).mono
      (prod_mono hK₀I (subset_univ B))).clm_apply
      (continuousOn_const : ContinuousOn (fun _ : ℝ × P × ℝ ↦ ((1 : ℝ), (0 : P), (0 : ℝ))) _)
  obtain ⟨C_dt, hC_dt⟩ := (hK₀_comp.prod hB_comp).exists_bound_of_continuousOn hdt_cont
  have hψ_cont_B : ContinuousOn (fun p : P × ℝ ↦ ψ p.1 p.2) B := hψ.continuousOn
  obtain ⟨C_ψ, hC_ψ⟩ := hB_comp.exists_bound_of_continuousOn hψ_cont_B
  let G : ℝ → (P × ℝ) → ℝ := fun s p ↦ B.indicator (fun q ↦ ψ q.1 q.2 * f s q.1 q.2) p
  let G' : ℝ → (P × ℝ) → ℝ := fun s p ↦
    B.indicator (fun q ↦ ψ q.1 q.2 * (-deriv (fun y ↦ nonlocalDrift K f s q.1 y * f s q.1 y) q.2)) p
  let bound : (P × ℝ) → ℝ := B.indicator fun _ ↦ max C_ψ 0 * max C_dt 0
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hB_meas]
    exact integrableOn_const hB_fin.ne
  have hG_meas : ∀ s ∈ K₀, AEStronglyMeasurable (G s) volume := fun s hs ↦
    ((hψ.mul (h.continuous_slice (hK₀I hs))).aestronglyMeasurable).indicator hB_meas
  have hG_int : Integrable (G t) volume := by
    refine (((hψ.mul (h.continuous_slice ht)).integrable_of_hasCompactSupport
      (h.hasCompactSupport_uncurry ht).mul_left)).indicator hB_meas
  have h_bound : ∀ s ∈ K₀, ∀ p : P × ℝ, ‖G' s p‖ ≤ bound p := fun s hs p ↦ by
    by_cases hp : p ∈ B
    · simp only [G', bound, indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg]
      have h1 : |ψ p.1 p.2| ≤ max C_ψ 0 := (hC_ψ p hp).trans (le_max_left _ _)
      have h2 : |deriv (fun y ↦ nonlocalDrift K f s p.1 y * f s p.1 y) p.2| ≤ max C_dt 0 := by
        rw [← abs_neg, ← h.timePartial_eq_neg_deriv_flux (hK₀I hs) p.1 p.2]
        exact (hC_dt (s, p) ⟨hs, hp⟩).trans (le_max_left _ _)
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
    · simp [G', bound, indicator_of_notMem hp]
  have h_diff : ∀ s ∈ K₀, ∀ p : P × ℝ, HasDerivWithinAt (fun r ↦ G r p) (G' s p) K₀ s := by
    intro s hs p
    by_cases hp : p ∈ B
    · have heq : (fun r ↦ G r p) = fun r ↦ ψ p.1 p.2 * f r p.1 p.2 :=
        funext fun r ↦ indicator_of_mem hp _
      rw [heq, show G' s p = ψ p.1 p.2 *
          (-deriv (fun y ↦ nonlocalDrift K f s p.1 y * f s p.1 y) p.2) from indicator_of_mem hp _]
      exact ((h.hasDerivWithinAt_time (hK₀I hs) p.1 p.2).const_mul (ψ p.1 p.2)).mono hK₀I
    · have heq : (fun r ↦ G r p) = fun _ ↦ 0 :=
        funext fun r ↦ indicator_of_notMem hp _
      rw [heq, show G' s p = 0 from indicator_of_notMem hp _]
      exact hasDerivWithinAt_const s K₀ 0
  have hraw := integral_hasDerivWithinAt_of_dominated_nhdsWithin htK₀ hK₀_conv hK₀_nhds
    hG_meas hG_int h_bound hbound_int h_diff
  have hcongr_val : ∀ s ∈ K₀, ∫ p : P × ℝ, ψ p.1 p.2 * f s p.1 p.2 = ∫ p : P × ℝ, G s p := by
    intro s hs
    have hpt : ∀ p : P × ℝ, ψ p.1 p.2 * f s p.1 p.2 = G s p := fun p ↦ by
      by_cases hp : p ∈ B
      · exact (indicator_of_mem hp (fun q : P × ℝ ↦ ψ q.1 q.2 * f s q.1 q.2)).symm
      · have hnotS : p ∉ S := fun hm ↦ hp <| by
          have hb := hR hm
          rw [mem_closedBall_zero_iff] at hb ⊢
          linarith [le_max_left R 0]
        change ψ p.1 p.2 * f s p.1 p.2 = B.indicator (fun q ↦ ψ q.1 q.2 * f s q.1 q.2) p
        rw [indicator_of_notMem hp, hS_zero s hs p.1 p.2 hnotS, mul_zero]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hcongr_deriv : ∫ p : P × ℝ, G' t p =
      ∫ p : P × ℝ, ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2) := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ B
    · exact indicator_of_mem hp _
    · change B.indicator (fun q ↦ ψ q.1 q.2 *
          (-deriv (fun y ↦ nonlocalDrift K f t q.1 y * f t q.1 y) q.2)) p =
        ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2)
      rw [indicator_of_notMem hp]
      have hd0 := deriv_flux_eq_zero_of_notMem (K := K) (hS_zero t htK₀) hR hp
      rw [hd0, neg_zero, mul_zero]
  rw [hcongr_deriv] at hraw
  exact hraw.congr_of_eventuallyEq (Eventually.mono hK₀_nhds hcongr_val) (hcongr_val t htK₀)

/-- **Master weak moment evolution identity** (`\label{thm:nt-moment-evolution}`(i)):
for a classical $C^1$ solution $f$ of $\partial_t f + \partial_r(a[f] f) = 0$ on $I$, a continuous
interaction kernel $\mathcal{K}$, and any $C^1$ observable $\psi \colon P \times \mathbb{R} \to
\mathbb{R}$,
\[
  \frac{d}{dt}\Big|_I M_\psi[f](t)
  = \int_{P \times \mathbb{R}} (\partial_r \psi)(\eta, r)\, a[f](t, \eta, r)\,
    f(t, \eta, r)\, d\eta\, dr.
\] -/
theorem hasDerivWithinAt_nonlocalMoment (h : IsClassicalNonlocalTransportOn K f f₀ I)
    (hK_cont : Continuous (Function.uncurry K)) {ψ : P → ℝ → ℝ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (nonlocalMoment ψ f)
      (∫ p : P × ℝ, deriv (fun y ↦ ψ p.1 y) p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2)
      I t := by
  have hψ_cont : Continuous (Function.uncurry ψ) := hψ.continuous
  have hraw := h.hasDerivWithinAt_compact_time_integral ht hψ_cont
  have hψ_r_cont : ∀ η : P, Continuous (fun y ↦ ψ η y) :=
    fun η ↦ hψ_cont.comp (continuous_const.prodMk continuous_id)
  have hψ_hasDeriv : ∀ η r, HasDerivAt (fun y ↦ ψ η y) (deriv (fun y ↦ ψ η y) r) r := by
    intro η r
    have hdiff : DifferentiableAt ℝ (fun y ↦ ψ η y) r :=
      (hψ.differentiable one_ne_zero (η, r)).comp r
        ((differentiableAt_const η).prodMk differentiableAt_id)
    exact hdiff.hasDerivAt
  have hdψ_cont : Continuous (fun p : P × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2) := by
    have hfd : Continuous (fun p : P × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p ((0 : P), (1 : ℝ))) :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hfd.congr fun p ↦ ?_
    have hfdAt := (hψ.differentiable one_ne_zero p).hasFDerivAt
    have hline : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : P), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hfdAt.comp_hasDerivAt p.2 hline).deriv.symm
  have hdψ_r_cont : ∀ η : P, Continuous (fun y ↦ deriv (fun z ↦ ψ η z) y) :=
    fun η ↦ hdψ_cont.comp (continuous_const.prodMk continuous_id)
  have hleft_int : Integrable (fun p : P × ℝ ↦
      ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2)) := by
    have hc : Continuous (fun p : P × ℝ ↦
        ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2)) :=
      hψ_cont.mul (h.deriv_flux_continuous_uncurry ht).neg
    obtain ⟨S, hS, hS_zero⟩ := h.exists_compact_support (singleton_subset_iff.mpr ht)
      isCompact_singleton
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : P × ℝ)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : P × ℝ) (max R 0 + 1)) fun p hp ↦ ?_)
    by_contra hnot
    have hd0 := deriv_flux_eq_zero_of_notMem (K := K) (hS_zero t (mem_singleton t)) hR hnot
    have hp' : ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2) ≠ 0 := hp
    rw [hd0, neg_zero, mul_zero] at hp'
    exact hp' rfl
  have hright_int : Integrable (fun p : P × ℝ ↦
      deriv (fun y ↦ ψ p.1 y) p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) :=
    h.integrable_drift_mul_slice hK_cont ht (χ := fun η r ↦ deriv (fun y ↦ ψ η y) r) hdψ_cont
  have hprod_eq : (∫ p : P × ℝ,
        ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2)) =
      ∫ p : P × ℝ, deriv (fun y ↦ ψ p.1 y) p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2 := by
    have h1 : (∫ p : P × ℝ,
          ψ p.1 p.2 * (-deriv (fun y ↦ nonlocalDrift K f t p.1 y * f t p.1 y) p.2)) =
        ∫ η : P, ∫ r : ℝ,
          ψ η r * (-deriv (fun y ↦ nonlocalDrift K f t η y * f t η y) r) := by
      rw [Measure.volume_eq_prod] at hleft_int ⊢
      exact integral_prod _ hleft_int
    have h2 : (∫ p : P × ℝ,
          deriv (fun y ↦ ψ p.1 y) p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) =
        ∫ η : P, ∫ r : ℝ, deriv (fun y ↦ ψ η y) r * nonlocalDrift K f t η r * f t η r := by
      rw [Measure.volume_eq_prod] at hright_int ⊢
      exact integral_prod _ hright_int
    rw [h1, h2]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have hneg : (∫ r : ℝ, ψ η r * (-deriv (fun y ↦ nonlocalDrift K f t η y * f t η y) r)) =
        -(∫ r : ℝ, ψ η r * deriv (fun y ↦ nonlocalDrift K f t η y * f t η y) r) := by
      simp_rw [mul_neg, integral_neg]
    have hg_supp : HasCompactSupport (fun y ↦ nonlocalDrift K f t η y * f t η y) :=
      (h.hasCompactSupport_slice ht η).mul_left
    have hibp := integral_mul_deriv_eq_neg_of_hasCompactSupport hg_supp
      (hψ_hasDeriv η) (h.hasDerivAt_flux ht η) (hψ_r_cont η) (hdψ_r_cont η)
      (h.flux_continuous_r hK_cont ht η) (h.deriv_flux_continuous_r ht η)
    dsimp only
    rw [hneg, hibp, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)
  simpa only [nonlocalMoment_def, hprod_eq] using hraw

omit [FiniteDimensional ℝ P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)] in
/-- **Pointwise slice-mass conservation** (`\label{thm:nt-moment-evolution}`(ii)):
for every fixed $\eta \in P$ and every $t \in I$, $\int_{\mathbb{R}} f(t, \eta, r)\, dr =
\int_{\mathbb{R}} f_0(\eta, r)\, dr$. -/
theorem integral_slice_eq_init (h : IsClassicalNonlocalTransportOn K f f₀ I)
    (η : P) {t : ℝ} (ht : t ∈ I) :
    ∫ r : ℝ, f t η r = ∫ r : ℝ, f₀ η r := by
  have hconst : ∀ s ∈ I, HasDerivWithinAt (fun u ↦ ∫ r : ℝ, f u η r) 0 I s := by
    intro s hs
    obtain ⟨K₀, hK₀I, hsK₀, hK₀_comp, hK₀_conv, hK₀_nhds⟩ :=
      compact_convex_nhdsWithin h.convex hs
    obtain ⟨S, hS_comp, hS_zero⟩ := h.exists_compact_support hK₀I hK₀_comp
    obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall (0 : P × ℝ)
    set B : Set ℝ := closedBall (0 : ℝ) (max R 0 + 1)
    have hB_comp : IsCompact B := isCompact_closedBall _ _
    have hB_meas : MeasurableSet B := hB_comp.measurableSet
    have hUnique : UniqueDiffOn ℝ (I ×ˢ (univ : Set (P × ℝ))) :=
      (uniqueDiffOn_of_convex_nontrivial h.convex h.nontrivial).prod uniqueDiffOn_univ
    have hdt_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦
          fderivWithin ℝ (fun q' : ℝ × P × ℝ ↦ f q'.1 q'.2.1 q'.2.2) (I ×ˢ univ) (q.1, η, q.2)
            (1, 0, 0))
        (K₀ ×ˢ B) :=
      (((h.contDiffOn.continuousOn_fderivWithin hUnique le_rfl).comp
        ((continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd)) :
          ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, η, q.2)) (K₀ ×ˢ B))
        (fun q hq ↦ ⟨hK₀I hq.1, mem_univ _⟩)).clm_apply
          (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : P), (0 : ℝ))) _))
    obtain ⟨C_dt, hC_dt⟩ := (hK₀_comp.prod hB_comp).exists_bound_of_continuousOn hdt_cont
    let G : ℝ → ℝ → ℝ := fun u r ↦ B.indicator (fun y ↦ f u η y) r
    let G' : ℝ → ℝ → ℝ := fun u r ↦
      B.indicator (fun y ↦ -deriv (fun z ↦ nonlocalDrift K f u η z * f u η z) y) r
    let bound : ℝ → ℝ := B.indicator fun _ ↦ max C_dt 0
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff hB_meas]
      exact integrableOn_const hB_comp.measure_lt_top.ne
    have hG_meas : ∀ u ∈ K₀, AEStronglyMeasurable (G u) volume := fun u hu ↦
      (h.continuous_slice_r (hK₀I hu) η).aestronglyMeasurable.indicator hB_meas
    have hG_int : Integrable (G s) volume :=
      ((h.continuous_slice_r hs η).integrable_of_hasCompactSupport
        (h.hasCompactSupport_slice hs η)).indicator hB_meas
    have h_bound : ∀ u ∈ K₀, ∀ r : ℝ, ‖G' u r‖ ≤ bound r := fun u hu r ↦ by
      by_cases hr : r ∈ B
      · simp only [G', bound, indicator_of_mem hr, Real.norm_eq_abs, abs_neg]
        rw [← abs_neg, ← h.timePartial_eq_neg_deriv_flux (hK₀I hu) η r]
        exact (hC_dt (u, r) ⟨hu, hr⟩).trans (le_max_left _ _)
      · simp [G', bound, indicator_of_notMem hr]
    have h_diff : ∀ u ∈ K₀, ∀ r : ℝ, HasDerivWithinAt (fun v ↦ G v r) (G' u r) K₀ u := by
      intro u hu r
      by_cases hr : r ∈ B
      · have heq : (fun v ↦ G v r) = fun v ↦ f v η r := funext fun v ↦ indicator_of_mem hr _
        rw [heq, show G' u r = -deriv (fun z ↦ nonlocalDrift K f u η z * f u η z) r from
          indicator_of_mem hr _]
        exact (h.hasDerivWithinAt_time (hK₀I hu) η r).mono hK₀I
      · have heq : (fun v ↦ G v r) = fun _ ↦ 0 := funext fun v ↦ indicator_of_notMem hr _
        rw [heq, show G' u r = 0 from indicator_of_notMem hr _]
        exact hasDerivWithinAt_const u K₀ 0
    have hraw := integral_hasDerivWithinAt_of_dominated_nhdsWithin hsK₀ hK₀_conv hK₀_nhds
      hG_meas hG_int h_bound hbound_int h_diff
    have hcongr_val : ∀ u ∈ K₀, ∫ r : ℝ, f u η r = ∫ r : ℝ, G u r := fun u hu ↦ by
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr : r ∈ B
      · exact (indicator_of_mem hr (fun y ↦ f u η y)).symm
      · have hnotS : (η, r) ∉ S := fun hm ↦ by
          have hb := hR hm
          rw [mem_closedBall_zero_iff, Prod.norm_def] at hb
          have hnorm_r : ‖r‖ ≤ max R 0 := (le_max_right ‖η‖ ‖r‖).trans (hb.trans (le_max_left R 0))
          exact hr (by rw [mem_closedBall_zero_iff]; linarith)
        change f u η r = B.indicator (fun y ↦ f u η y) r
        rw [indicator_of_notMem hr, hS_zero u hu η r hnotS]
    have hG'_zero : ∫ r : ℝ, G' s r = 0 := by
      have hcongr_d : ∫ r : ℝ, G' s r =
          ∫ r : ℝ, -deriv (fun z ↦ nonlocalDrift K f s η z * f s η z) r := by
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        by_cases hr : r ∈ B
        · exact indicator_of_mem hr _
        · change B.indicator (fun y ↦ -deriv (fun z ↦ nonlocalDrift K f s η z * f s η z) y) r =
            -deriv (fun z ↦ nonlocalDrift K f s η z * f s η z) r
          rw [indicator_of_notMem hr]
          have hnotB : (η, r) ∉ closedBall (0 : P × ℝ) (max R 0 + 1) := fun hm ↦ hr <| by
            rw [mem_closedBall_zero_iff, Prod.norm_def] at hm
            simpa [B, mem_closedBall_zero_iff] using (le_max_right ‖η‖ ‖r‖).trans hm
          have hd0 := deriv_flux_eq_zero_of_notMem (K := K) (hS_zero s hsK₀) hR hnotB
          rw [hd0, neg_zero]
      rw [hcongr_d, integral_neg, integral_deriv_eq_zero_of_hasCompactSupport
        ((h.hasCompactSupport_slice hs η).mul_left) (h.hasDerivAt_flux hs η)
        (h.deriv_flux_continuous_r hs η), neg_zero]
    rw [hG'_zero] at hraw
    exact hraw.congr_of_eventuallyEq (Eventually.mono hK₀_nhds hcongr_val) (hcongr_val s hsK₀)
  have heq : (∫ r : ℝ, f t η r) = ∫ r : ℝ, f 0 η r :=
    is_const_of_hasDerivWithinAt_zero h.convex hconst ht h.zero_mem
  refine heq.trans (integral_congr_ae (ae_of_all _ fun r ↦ h.init η r))

/-- **Total mass conservation** (`\label{thm:nt-moment-evolution}`(ii)):
$\int_{P \times \mathbb{R}} f(t, \eta, r)\, d\eta\, dr =
\int_{P \times \mathbb{R}} f_0(\eta, r)\, d\eta\, dr$. -/
theorem integral_eq_init (h : IsClassicalNonlocalTransportOn K f f₀ I)
    {t : ℝ} (ht : t ∈ I) :
    ∫ p : P × ℝ, f t p.1 p.2 = ∫ p : P × ℝ, f₀ p.1 p.2 := by
  have hint_t := h.integrable_uncurry ht
  have hint_0 : Integrable (fun p : P × ℝ ↦ f₀ p.1 p.2) := by
    simpa only [← h.init] using h.integrable_uncurry h.zero_mem
  rw [Measure.volume_eq_prod] at hint_t hint_0 ⊢
  rw [integral_prod _ hint_t, integral_prod _ hint_0]
  exact integral_congr_ae (ae_of_all _ fun η ↦ h.integral_slice_eq_init η ht)

/-- **Conservation of arbitrary measurable $\eta$-moments** (`\label{thm:nt-moment-evolution}`(ii)):
for any function $\varphi \colon P \to \mathbb{R}$ such that $(\eta, r) \mapsto \varphi(\eta)\,
f_0(\eta, r)$ is integrable (for instance any continuous $\varphi$),
$\int_{P \times \mathbb{R}} \varphi(\eta)\, f(t, \eta, r)\, d\eta\, dr =
\int_{P \times \mathbb{R}} \varphi(\eta)\, f_0(\eta, r)\, d\eta\, dr$. -/
theorem integral_param_mul_eq_init (h : IsClassicalNonlocalTransportOn K f f₀ I)
    {φ : P → ℝ} (hφ_cont : Continuous φ)
    {t : ℝ} (ht : t ∈ I) :
    ∫ p : P × ℝ, φ p.1 * f t p.1 p.2 = ∫ p : P × ℝ, φ p.1 * f₀ p.1 p.2 := by
  have hint_t : Integrable (fun p : P × ℝ ↦ φ p.1 * f t p.1 p.2) :=
    ((hφ_cont.comp continuous_fst).mul (h.continuous_slice ht)).integrable_of_hasCompactSupport
      (h.hasCompactSupport_uncurry ht).mul_left
  have hint_0 : Integrable (fun p : P × ℝ ↦ φ p.1 * f₀ p.1 p.2) := by
    have h0 : Integrable (fun p : P × ℝ ↦ φ p.1 * f 0 p.1 p.2) :=
      ((hφ_cont.comp continuous_fst).mul
        (h.continuous_slice h.zero_mem)).integrable_of_hasCompactSupport
        (h.hasCompactSupport_uncurry h.zero_mem).mul_left
    exact h0.congr (ae_of_all _ fun p ↦ by dsimp only; rw [h.init p.1 p.2])
  rw [Measure.volume_eq_prod] at hint_t hint_0 ⊢
  rw [integral_prod _ hint_t, integral_prod _ hint_0]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  simp only [integral_const_mul, h.integral_slice_eq_init η ht]

/-- **First $r$-moment conservation** (`\label{thm:nt-moment-evolution}`(iii)):
when $\mathcal{K}$ is antisymmetric ($\mathcal{K}(q, p) = -\mathcal{K}(p, q)$),
$\int_{P \times \mathbb{R}} r\, f(t, \eta, r)\, d\eta\, dr =
\int_{P \times \mathbb{R}} r\, f_0(\eta, r)\, d\eta\, dr$. -/
theorem integral_r_mul_eq_init (h : IsClassicalNonlocalTransportOn K f f₀ I)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_anti : ∀ p q : P × ℝ, K q p = -K p q) {t : ℝ} (ht : t ∈ I) :
    ∫ p : P × ℝ, p.2 * f t p.1 p.2 = ∫ p : P × ℝ, p.2 * f₀ p.1 p.2 := by
  have hderiv_zero : ∀ s ∈ I, HasDerivWithinAt (nonlocalMoment (fun _ r ↦ r) f) 0 I s := by
    intro s hs
    have hψ : ContDiff ℝ 1 (Function.uncurry (fun (_ : P) (r : ℝ) ↦ r)) := contDiff_snd
    have hmom := h.hasDerivWithinAt_nonlocalMoment hK_cont hψ hs
    have hderiv_one : ∀ r : ℝ, deriv (fun y : ℝ ↦ y) r = 1 := fun r ↦ by simp
    have hmom' : HasDerivWithinAt (nonlocalMoment (fun _ r ↦ r) f)
        (∫ p : P × ℝ, nonlocalDrift K f s p.1 p.2 * f s p.1 p.2) I s := by
      have hcongr : (∫ p : P × ℝ,
            deriv (fun y ↦ y) p.2 * nonlocalDrift K f s p.1 p.2 * f s p.1 p.2) =
          ∫ p : P × ℝ, nonlocalDrift K f s p.1 p.2 * f s p.1 p.2 :=
        integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [hderiv_one p.2, one_mul])
      rwa [hcongr] at hmom
    have hfub : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
        K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2) := by
      have hc : Continuous (fun q : (P × ℝ) × (P × ℝ) ↦
          K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2) :=
        ((hK_cont.comp continuous_id).mul ((h.continuous_slice hs).comp continuous_snd)).mul
          ((h.continuous_slice hs).comp continuous_fst)
      have hsupp : HasCompactSupport (fun q : (P × ℝ) × (P × ℝ) ↦
          K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2) := by
        obtain ⟨S, hS, hS_zero⟩ := h.exists_compact_support (singleton_subset_iff.mpr hs)
          isCompact_singleton
        refine HasCompactSupport.of_support_subset_isCompact (hS.prod hS) fun q hq ↦ ?_
        by_contra hnot
        rcases not_and_or.mp hnot with h1 | h2
        · have hfz := hS_zero s (mem_singleton s) q.1.1 q.1.2 h1
          exact hq (by simp [hfz])
        · have hfz := hS_zero s (mem_singleton s) q.2.1 q.2.2 h2
          exact hq (by simp [hfz])
      exact hc.integrable_of_hasCompactSupport hsupp
    have h0 : ∫ p : P × ℝ, nonlocalDrift K f s p.1 p.2 * f s p.1 p.2 = 0 := by
      have hfub_prod : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
          K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2)
          ((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) := by
        simpa only [← Measure.volume_eq_prod] using hfub
      have hfub_swap : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
          K q.2 q.1 * f s q.1.1 q.1.2 * f s q.2.1 q.2.2)
          ((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
        MeasurePreserving.integrable_comp_of_integrable
          (Measure.measurePreserving_swap (μ := (volume : Measure (P × ℝ)))
            (ν := (volume : Measure (P × ℝ)))) hfub_prod
      have hexp : (∫ p : P × ℝ, nonlocalDrift K f s p.1 p.2 * f s p.1 p.2) =
          ∫ q : (P × ℝ) × (P × ℝ), K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2 := by
        calc
          ∫ p : P × ℝ, nonlocalDrift K f s p.1 p.2 * f s p.1 p.2
              = ∫ p : P × ℝ, ∫ p' : P × ℝ, K p p' * f s p'.1 p'.2 * f s p.1 p.2 :=
                  integral_congr_ae (ae_of_all _ fun p ↦ by
                    simp only [nonlocalDrift_apply, integral_mul_const])
          _ = ∫ q : (P × ℝ) × (P × ℝ), K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2
                ∂((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
                  (integral_prod _ hfub_prod).symm
          _ = ∫ q : (P × ℝ) × (P × ℝ), K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2 := by
                  rw [← Measure.volume_eq_prod]
      have hswap : (∫ q : (P × ℝ) × (P × ℝ), K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2) =
          ∫ q : (P × ℝ) × (P × ℝ), K q.2 q.1 * f s q.1.1 q.1.2 * f s q.2.1 q.2.2 := by
        calc
          ∫ q : (P × ℝ) × (P × ℝ), K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2
              = ∫ p : P × ℝ, ∫ p' : P × ℝ, K p p' * f s p'.1 p'.2 * f s p.1 p.2 := by
                  rw [Measure.volume_eq_prod]
                  exact integral_prod _ hfub_prod
          _ = ∫ q : (P × ℝ) × (P × ℝ), K q.2 q.1 * f s q.1.1 q.1.2 * f s q.2.1 q.2.2
                ∂((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
                  (integral_prod_symm (fun q : (P × ℝ) × (P × ℝ) ↦
                    K q.2 q.1 * f s q.1.1 q.1.2 * f s q.2.1 q.2.2) hfub_swap).symm
          _ = ∫ q : (P × ℝ) × (P × ℝ), K q.2 q.1 * f s q.1.1 q.1.2 * f s q.2.1 q.2.2 := by
                  rw [← Measure.volume_eq_prod]
      have hneg : (∫ q : (P × ℝ) × (P × ℝ), K q.2 q.1 * f s q.1.1 q.1.2 * f s q.2.1 q.2.2) =
          -(∫ q : (P × ℝ) × (P × ℝ), K q.1 q.2 * f s q.2.1 q.2.2 * f s q.1.1 q.1.2) := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        rw [hK_anti q.1 q.2]; ring
      rw [hexp]
      linarith
    rwa [h0] at hmom'
  have heq : nonlocalMoment (fun _ r ↦ r) f t = nonlocalMoment (fun _ r ↦ r) f 0 :=
    is_const_of_hasDerivWithinAt_zero h.convex hderiv_zero ht h.zero_mem
  simpa only [nonlocalMoment_apply, h.init] using heq

/-- **Relative energy time-derivative identity** (`\label{thm:nt-moment-evolution}`(iii)):
for an antisymmetric kernel $\mathcal{K}$ and a $C^1$ parameter map $\alpha \colon P \to
\mathbb{R}$,
\[
  \frac{d}{dt}\Big|_I \int_{P \times \mathbb{R}} (r - \alpha(\eta))^2\, f(t, \eta, r)\,
    d\eta\, dr
  = \int_{(P \times \mathbb{R})^2} \bigl((r - \alpha(\eta)) - (r' - \alpha(\eta'))\bigr)\,
    \mathcal{K}(\eta, r, \eta', r')\, f(t, \eta, r)\, f(t, \eta', r')\, d\eta'\, dr'\, d\eta\, dr.
\] -/
theorem hasDerivWithinAt_sq_sub_param (h : IsClassicalNonlocalTransportOn K f f₀ I)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_anti : ∀ p q : P × ℝ, K q p = -K p q) {α : P → ℝ} (hα : ContDiff ℝ 1 α)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (nonlocalMoment (fun η r ↦ (r - α η) ^ 2) f)
      (∫ q : (P × ℝ) × (P × ℝ),
        ((q.1.2 - α q.1.1) - (q.2.2 - α q.2.1)) * K q.1 q.2 *
          f t q.1.1 q.1.2 * f t q.2.1 q.2.2) I t := by
  have hψ : ContDiff ℝ 1 (Function.uncurry fun η r ↦ (r - α η) ^ 2) :=
    (contDiff_snd.sub (hα.comp contDiff_fst)).pow 2
  have hmom := h.hasDerivWithinAt_nonlocalMoment hK_cont hψ ht
  have hderiv_sq : ∀ p : P × ℝ, deriv (fun y : ℝ ↦ (y - α p.1) ^ 2) p.2 = 2 * (p.2 - α p.1) := by
    intro p
    have hd : HasDerivAt (fun y : ℝ ↦ (y - α p.1) ^ 2)
        (((2 : ℕ) : ℝ) * (p.2 - α p.1) ^ (2 - 1) * 1) p.2 :=
      ((hasDerivAt_id p.2).sub_const (α p.1)).fun_pow 2
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using hd.deriv
  have hmom' : HasDerivWithinAt (nonlocalMoment (fun η r ↦ (r - α η) ^ 2) f)
      (∫ p : P × ℝ, 2 * (p.2 - α p.1) * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) I t := by
    have hcongr : (∫ p : P × ℝ,
          deriv (fun y ↦ (y - α p.1) ^ 2) p.2 * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) =
        ∫ p : P × ℝ, 2 * (p.2 - α p.1) * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2 :=
      integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [hderiv_sq p])
    rwa [hcongr] at hmom
  have hfub : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
      (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) := by
    have hc : Continuous (fun q : (P × ℝ) × (P × ℝ) ↦
        (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) :=
      ((((continuous_snd.comp continuous_fst).sub
          (hα.continuous.comp (continuous_fst.comp continuous_fst))).mul
          (hK_cont.comp continuous_id)).mul ((h.continuous_slice ht).comp continuous_fst)).mul
        ((h.continuous_slice ht).comp continuous_snd)
    have hsupp : HasCompactSupport (fun q : (P × ℝ) × (P × ℝ) ↦
        (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) := by
      obtain ⟨S, hS, hS_zero⟩ := h.exists_compact_support (singleton_subset_iff.mpr ht)
        isCompact_singleton
      refine HasCompactSupport.of_support_subset_isCompact (hS.prod hS) fun q hq ↦ ?_
      by_contra hnot
      rcases not_and_or.mp hnot with h1 | h2
      · have hfz := hS_zero t (mem_singleton t) q.1.1 q.1.2 h1
        exact hq (by simp [hfz])
      · have hfz := hS_zero t (mem_singleton t) q.2.1 q.2.2 h2
        exact hq (by simp [hfz])
    exact hc.integrable_of_hasCompactSupport hsupp
  have hfub_prod : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
      (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2)
      ((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) := by
    simpa only [← Measure.volume_eq_prod] using hfub
  have hfub_swap : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
      (q.2.2 - α q.2.1) * K q.2 q.1 * f t q.2.1 q.2.2 * f t q.1.1 q.1.2)
      ((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
    MeasurePreserving.integrable_comp_of_integrable
      (Measure.measurePreserving_swap (μ := (volume : Measure (P × ℝ)))
        (ν := (volume : Measure (P × ℝ)))) hfub_prod
  have hexp : (∫ p : P × ℝ, 2 * (p.2 - α p.1) * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2) =
      2 * ∫ q : (P × ℝ) × (P × ℝ),
        (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2 := by
    rw [← integral_const_mul]
    have hfub2 : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
        2 * (q.1.2 - α q.1.1) * (K q.1 q.2 * f t q.2.1 q.2.2) * f t q.1.1 q.1.2)
        ((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
      (hfub_prod.const_mul 2).congr (ae_of_all _ fun q ↦ by dsimp only; ring)
    calc
      ∫ p : P × ℝ, 2 * (p.2 - α p.1) * nonlocalDrift K f t p.1 p.2 * f t p.1 p.2
          = ∫ p : P × ℝ, ∫ p' : P × ℝ,
              2 * (p.2 - α p.1) * (K p p' * f t p'.1 p'.2) * f t p.1 p.2 :=
              integral_congr_ae (ae_of_all _ fun p ↦ by
                simp only [nonlocalDrift_apply, integral_const_mul, integral_mul_const])
      _ = ∫ q : (P × ℝ) × (P × ℝ),
              2 * (q.1.2 - α q.1.1) * (K q.1 q.2 * f t q.2.1 q.2.2) * f t q.1.1 q.1.2
            ∂((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
              (integral_prod _ hfub2).symm
      _ = ∫ q : (P × ℝ) × (P × ℝ),
              2 * ((q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) := by
              rw [← Measure.volume_eq_prod]
              exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; ring)
  have hswap : (∫ q : (P × ℝ) × (P × ℝ),
        (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) =
      ∫ q : (P × ℝ) × (P × ℝ),
        (-(q.2.2 - α q.2.1)) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2 := by
    have hfub_ord : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
        (q.1.2 - α q.1.1) * (K q.1 q.2 * f t q.2.1 q.2.2) * f t q.1.1 q.1.2)
        ((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
      hfub_prod.congr (ae_of_all _ fun q ↦ by dsimp only; ring)
    have h1 : (∫ q : (P × ℝ) × (P × ℝ),
          (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) =
        ∫ p : P × ℝ, ∫ p' : P × ℝ,
          (p.2 - α p.1) * (K p p' * f t p'.1 p'.2) * f t p.1 p.2 := by
      rw [Measure.volume_eq_prod]
      exact ((integral_congr_ae (ae_of_all _ fun q ↦ by ring)).trans
        (integral_prod _ hfub_ord))
    have h2 : (∫ p : P × ℝ, ∫ p' : P × ℝ,
          (p.2 - α p.1) * (K p p' * f t p'.1 p'.2) * f t p.1 p.2) =
        ∫ q : (P × ℝ) × (P × ℝ),
          (q.2.2 - α q.2.1) * K q.2 q.1 * f t q.2.1 q.2.2 * f t q.1.1 q.1.2
            ∂((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) := by
      have hs := (integral_prod_symm (fun q : (P × ℝ) × (P × ℝ) ↦
        (q.2.2 - α q.2.1) * K q.2 q.1 * f t q.2.1 q.2.2 * f t q.1.1 q.1.2) hfub_swap).symm
      exact (integral_congr_ae (ae_of_all _ fun p ↦ integral_congr_ae (ae_of_all _ fun p' ↦ by
        ring))).trans hs
    have h3 : (∫ q : (P × ℝ) × (P × ℝ),
          (q.2.2 - α q.2.1) * K q.2 q.1 * f t q.2.1 q.2.2 * f t q.1.1 q.1.2
            ∂((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ)))) =
        ∫ q : (P × ℝ) × (P × ℝ),
          (-(q.2.2 - α q.2.1)) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2 := by
      rw [← Measure.volume_eq_prod]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      rw [hK_anti q.1 q.2]; ring
    exact h1.trans (h2.trans h3)
  have hfub_neg : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
      (-(q.2.2 - α q.2.1)) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) := by
    have hsw : Integrable (fun q : (P × ℝ) × (P × ℝ) ↦
        (-(q.2.2 - α q.2.1)) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2)
        ((volume : Measure (P × ℝ)).prod (volume : Measure (P × ℝ))) :=
      hfub_swap.congr (ae_of_all _ fun q ↦ by dsimp only; rw [hK_anti q.1 q.2]; ring)
    simpa only [Measure.volume_eq_prod] using hsw
  have hcomb : (2 * ∫ q : (P × ℝ) × (P × ℝ),
        (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) =
      ∫ q : (P × ℝ) × (P × ℝ),
        ((q.1.2 - α q.1.1) - (q.2.2 - α q.2.1)) * K q.1 q.2 *
          f t q.1.1 q.1.2 * f t q.2.1 q.2.2 := by
    have hadd := integral_add hfub hfub_neg
    have hlin : (fun q : (P × ℝ) × (P × ℝ) ↦
        (q.1.2 - α q.1.1) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2 +
        (-(q.2.2 - α q.2.1)) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) =
        fun q ↦ ((q.1.2 - α q.1.1) - (q.2.2 - α q.2.1)) * K q.1 q.2 *
          f t q.1.1 q.1.2 * f t q.2.1 q.2.2 := by
      ext q; ring
    rw [hlin] at hadd
    linarith [hswap, hadd]
  simpa only [hexp, hcomb] using hmom'

/-- **Second rating moment time-derivative identity** (`\label{thm:nt-moment-evolution}`(iii)):
under an antisymmetric kernel $\mathcal{K}$,
\[
  \frac{d}{dt}\Big|_I \int_{P \times \mathbb{R}} r^2\, f(t, \eta, r)\, d\eta\, dr
  = \int_{(P \times \mathbb{R})^2} (r - r')\, \mathcal{K}(\eta, r, \eta', r')\,
    f(t, \eta, r)\, f(t, \eta', r')\, d\eta'\, dr'\, d\eta\, dr.
\] -/
theorem hasDerivWithinAt_secondMomentR (h : IsClassicalNonlocalTransportOn K f f₀ I)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_anti : ∀ p q : P × ℝ, K q p = -K p q) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (nonlocalMoment (fun _ r ↦ r ^ 2) f)
      (∫ q : (P × ℝ) × (P × ℝ),
        (q.1.2 - q.2.2) * K q.1 q.2 * f t q.1.1 q.1.2 * f t q.2.1 q.2.2) I t := by
  simpa only [sub_zero] using
    h.hasDerivWithinAt_sq_sub_param hK_cont hK_anti (α := fun _ ↦ 0) contDiff_const ht

end EvolutionAndConservation

end IsClassicalNonlocalTransportOn

end KineticTransport
