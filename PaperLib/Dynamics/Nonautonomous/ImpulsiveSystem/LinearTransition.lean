/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.Nonautonomous.ImpulsiveSystem.Basic
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.ODE.Caratheodory

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linear Impulsive Systems: Carathéodory Propagators, Variation of Constants, and Stability

Foundational infrastructure for time-varying linear impulsive differential equations
$\dot{x}(t) = A(t)x(t) + v(t)$ ($t \notin \sigma$), $x(t) = R(t)x(t^-) + w(t)$ ($t \in \sigma$)
on real Banach spaces:

1. **Locally Carathéodory operator families (`PaperLib.Dynamics.IsLocallyCaratheodoryCLM`)**:
   local measurability and norm bounds on $[a, b] \subset [0, \infty)$, Bochner integrability, and
   `Matrix.toEuclideanCLM` specialization
   (`PaperLib.Dynamics.isLocallyCaratheodoryCLM_toEuclideanCLM`).
2. **Continuous-time Carathéodory linear propagator (`PaperLib.Dynamics.continuousPropagator`)**:
   Picard state-transition operator $\Phi(t, s)$ on $E \toL[\mathbb{R}] E$, continuity, integral
   equations, cocycle law, backward derivative, and variation of constants.
3. **Impulsive linear transition operator (`PaperLib.Dynamics.impulsivePropagator`) and variation
   of constants**: ordered-impulse composition, cocycle and jump-step identities, impulsive
   variation of constants (`PaperLib.Dynamics.eq_impulsivePropagator_add_integral_add_sum`),
   homogeneous trajectories, and global existence and uniqueness
   (`PaperLib.Dynamics.existsUnique_global_linearImpulsiveSol`).
4. **Zero-input stability equivalences (`PaperLib.Dynamics.LinearImpulsiveFamily`)**: strong
   (elapsed-time plus jump-count) and weak (elapsed-time) `0`-UAS, `0`-GUAS, `0`-GUES, and
   exponential propagator decay equivalences without `[Nontrivial E]` or `[Nonempty Λ]`.

## Main declarations

* `PaperLib.Dynamics.IsLocallyCaratheodoryCLM`,
  `PaperLib.Dynamics.IsLocallyCaratheodoryCLM.integrableOn_Icc`,
  `PaperLib.Dynamics.isLocallyCaratheodoryCLM_toEuclideanCLM`.
* `PaperLib.Dynamics.continuousPropagator`,
  `PaperLib.Dynamics.continuousOn_continuousPropagator_fst`,
  `PaperLib.Dynamics.continuousOn_continuousPropagator_snd`,
  `PaperLib.Dynamics.norm_continuousPropagator_le`,
  `PaperLib.Dynamics.continuousPropagator_comp`,
  `PaperLib.Dynamics.ae_hasDerivAt_continuousPropagator_snd`,
  `PaperLib.Dynamics.eq_continuousPropagator_add_integral`.
* `PaperLib.Dynamics.impulsivePropagator`, `PaperLib.Dynamics.impulsivePropagator_comp`,
  `PaperLib.Dynamics.impulsivePropagator_jump_right`,
  `PaperLib.Dynamics.impulsivePropagator_eq_comp_leftLim`,
  `PaperLib.Dynamics.eq_impulsivePropagator_add_integral_add_sum`,
  `PaperLib.Dynamics.isImpulsiveSolOn_impulsivePropagator`,
  `PaperLib.Dynamics.existsUnique_global_linearImpulsiveSol`.
* `PaperLib.Dynamics.LinearImpulsiveFamily`, `IsStrongZeroUAS`, `IsStrongZeroGUAS`,
  `IsStrongZeroGUES`, `HasStrongPropagatorDecay`, `IsWeakZeroUAS`, `IsWeakZeroGUAS`,
  `IsWeakZeroGUES`, `HasWeakPropagatorDecay`,
  `PaperLib.Dynamics.LinearImpulsiveFamily.isStrongZeroUAS_iff_hasStrongPropagatorDecay`,
  `PaperLib.Dynamics.LinearImpulsiveFamily.isStrongZeroGUAS_iff_hasStrongPropagatorDecay`,
  `PaperLib.Dynamics.LinearImpulsiveFamily.isStrongZeroGUES_iff_hasStrongPropagatorDecay`,
  `PaperLib.Dynamics.LinearImpulsiveFamily.isWeakZeroUAS_iff_hasWeakPropagatorDecay`,
  `PaperLib.Dynamics.LinearImpulsiveFamily.isWeakZeroGUAS_iff_hasWeakPropagatorDecay`,
  `PaperLib.Dynamics.LinearImpulsiveFamily.isWeakZeroGUES_iff_hasWeakPropagatorDecay`.
* `PaperLib.Dynamics.isLocallyCaratheodoryCLM_zero_finTwo` (along with private concrete
  unit-impulse stabilization witnesses on `EuclideanSpace ℝ (Fin 2)`). -/

public section

open Filter MeasureTheory Set
open scoped Topology
namespace PaperLib.Dynamics
section LocallyCaratheodoryCLM
/-- A time-varying bounded linear operator `A : ℝ → (E →L[ℝ] E)` is **locally Carathéodory** on
`[0, ∞)` if on every compact interval `[a, b]` (`0 ≤ a ≤ b`), `A` is Lebesgue a.e. strongly
measurable and uniformly operator-norm bounded. -/
@[expose] def IsLocallyCaratheodoryCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) : Prop := ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    AEStronglyMeasurable A (volume.restrict (Icc a b)) ∧ ∃ C : ℝ, ∀ t ∈ Icc a b, ‖A t‖ ≤ C
/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyCaratheodoryCLM`. -/
theorem isLocallyCaratheodoryCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) : IsLocallyCaratheodoryCLM A = ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    AEStronglyMeasurable A (volume.restrict (Icc a b)) ∧ ∃ C : ℝ, ∀ t ∈ Icc a b, ‖A t‖ ≤ C := rfl
@[grind =]
theorem isLocallyCaratheodoryCLM_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → (E →L[ℝ] E)} : IsLocallyCaratheodoryCLM A ↔ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    AEStronglyMeasurable A (volume.restrict (Icc a b)) ∧
    ∃ C : ℝ, ∀ t ∈ Icc a b, ‖A t‖ ≤ C := Iff.rfl
namespace IsLocallyCaratheodoryCLM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ → (E →L[ℝ] E)}
/-- Lebesgue a.e. strong measurability of `A` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem aestronglyMeasurable_Icc (hA : IsLocallyCaratheodoryCLM A) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : AEStronglyMeasurable A (volume.restrict (Icc a b)) :=
    (hA a b ha hab).1
/-- Existence of a uniform operator-norm bound for `A` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem exists_bound_Icc (hA : IsLocallyCaratheodoryCLM A) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ‖A t‖ ≤ C := (hA a b ha hab).2

/-- Existence of a nonnegative uniform operator-norm bound for `A` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem exists_nonneg_bound_Icc (hA : IsLocallyCaratheodoryCLM A) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc a b, ‖A t‖ ≤ C := by
  obtain ⟨C, hC⟩ := hA.exists_bound_Icc ha hab
  exact ⟨max C 0, le_max_right C 0, fun t ht ↦ (hC t ht).trans (le_max_left C 0)⟩

/-- Bochner integrability of `A` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem integrableOn_Icc (hA : IsLocallyCaratheodoryCLM A) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn A (Icc a b) := by
  obtain ⟨C, _, hC⟩ := hA.exists_nonneg_bound_Icc ha hab
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
    (hA.aestronglyMeasurable_Icc ha hab) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hC t ht
end IsLocallyCaratheodoryCLM

open scoped Matrix.Norms.L2Operator in
/-- A locally a.e. strongly measurable and locally bounded `n × n` matrix family induces a locally
Carathéodory operator family on `EuclideanSpace ℝ (Fin n)` via `Matrix.toEuclideanCLM`. -/
theorem isLocallyCaratheodoryCLM_toEuclideanCLM {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmeas : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ i j : Fin n, AEStronglyMeasurable (fun t ↦ A t i j)
    (volume.restrict (Icc a b))) (hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ i j : Fin n,
    ∃ C : ℝ, ∀ t ∈ Icc a b, |A t i j| ≤ C) :
    IsLocallyCaratheodoryCLM (fun t ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A t)) := by
  classical
  have hcont : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
    (isometry_iff_dist_eq.mpr fun X Y ↦ by
      simp only [dist_eq_norm, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]).continuous
  intro a b ha hab; let E_basis (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    fun i' j' ↦ if i' = i ∧ j' = j then (1 : ℝ) else 0
  have hA_eq : A = fun t ↦ ∑ i : Fin n, ∑ j : Fin n, A t i j • E_basis i j := by
    funext t; ext i' j'
    have h1 : ∀ M : Fin n → Matrix (Fin n) (Fin n) ℝ,
        (∑ i : Fin n, M i) i' j' = ∑ i : Fin n, M i i' j' := fun M ↦ by simp [Matrix.sum_apply]
    rw [h1]
    simp_rw [h1 (fun j ↦ A t _ j • E_basis _ j), Matrix.smul_apply, smul_eq_mul, E_basis,
      mul_ite, mul_one, mul_zero, ite_and]; simp
  refine ⟨hcont.comp_aestronglyMeasurable (by
    rw [hA_eq]; exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (hmeas a b ha hab i j).smul_const (E_basis i j)), ?_⟩
  choose C hC using hbound a b ha hab; let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, max (C i j) 0
  refine ⟨M, fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_right _ _) fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A t) x
  refine ((sq_le_sq₀ (norm_nonneg y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq]; simpa only [Real.norm_eq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin n ↦ |y.ofLp i|)
        (fun _ _ ↦ abs_nonneg _))).trans
    ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
  have hyi : y.ofLp i = ∑ j : Fin n, A t i j * x.ofLp j := by
    simp [y, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_eq_sum, mul_comm]
  rw [hyi, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); rw [abs_mul]
  exact mul_le_mul ((hC i j t ht).trans (le_max_left _ _))
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _) (le_max_right _ _)
end LocallyCaratheodoryCLM

section ContinuousPropagator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private lemma uIcc_subset_left_of_le {a τ b : ℝ} (haτ : a ≤ τ) (hτb : τ ≤ b) :
    uIcc a τ ⊆ uIcc a b := by
  rw [uIcc_of_le haτ, uIcc_of_le (haτ.trans hτb)]; exact Icc_subset_Icc_right hτb
private lemma uIcc_subset_right_of_le {a τ b : ℝ} (haτ : a ≤ τ) (hτb : τ ≤ b) :
    uIcc τ b ⊆ uIcc a b := by
  rw [uIcc_of_le hτb, uIcc_of_le (haτ.trans hτb)]; exact Icc_subset_Icc_left haτ
private abbrev IsCLMPicardOn (A : ℝ → (E →L[ℝ] E)) (s b : ℝ) (Φ : ℝ → (E →L[ℝ] E)) : Prop :=
    ContinuousOn Φ (Icc s b) ∧ Φ s = ContinuousLinearMap.id ℝ E ∧ ∀ r ∈ Icc s b,
    Φ r = ODE.picard (fun τ Y ↦ ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ) Y + 0)
    s (ContinuousLinearMap.id ℝ E) Φ r
omit [CompleteSpace E] in
private lemma clm_mul_meas_and_bound {A : ℝ → (E →L[ℝ] E)} (hA : IsLocallyCaratheodoryCLM A)
    {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) :
    AEStronglyMeasurable (fun τ ↦ ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ))
    (volume.restrict (Ioo s b)) ∧ ∃ C : ℝ, ∀ᵐ τ ∂volume.restrict (Ioo s b),
    ‖ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ)‖ ≤ C := by
  have hsub : Ioo s b ⊆ Icc 0 b := fun _ hx ↦ ⟨hs.trans hx.1.le, hx.2.le⟩
  obtain ⟨C, hC⟩ := hA.exists_bound_Icc le_rfl (hs.trans hsb)
  refine ⟨(ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous.comp_aestronglyMeasurable
    ((hA.aestronglyMeasurable_Icc le_rfl (hs.trans hsb)).mono_set hsub), C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ (E →L[ℝ] E) (A τ)).trans (hC τ (hsub hτ))
private lemma exists_isCLMPicardOn {A : ℝ → (E →L[ℝ] E)} (hA : IsLocallyCaratheodoryCLM A)
    {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) : ∃ Φ : ℝ → (E →L[ℝ] E), IsCLMPicardOn A s b Φ := by
  obtain ⟨hm, _, hb⟩ := clm_mul_meas_and_bound hA hs hsb
  exact TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard hm hb
    integrableOn_zero (ContinuousLinearMap.id ℝ E)
omit [CompleteSpace E] in
private lemma eqOn_of_clm_picard {A : ℝ → (E →L[ℝ] E)} (hA : IsLocallyCaratheodoryCLM A)
    {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (Y₀ : E →L[ℝ] E) {Φ₁ Φ₂ : ℝ → (E →L[ℝ] E)}
    (h1c : ContinuousOn Φ₁ (Icc s b)) (h2c : ContinuousOn Φ₂ (Icc s b)) (h1p : ∀ r ∈ Icc s b,
    Φ₁ r = ODE.picard (fun τ Y ↦ ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ) Y + 0) s Y₀ Φ₁ r)
    (h2p : ∀ r ∈ Icc s b,
    Φ₂ r = ODE.picard (fun τ Y ↦ ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ) Y + 0) s Y₀ Φ₂ r) :
    EqOn Φ₁ Φ₂ (Icc s b) := by
  obtain ⟨hm, _, hb⟩ := clm_mul_meas_and_bound hA hs hsb
  exact TauCeti.eqOn_of_forall_mem_Icc_eq_picard hm hb integrableOn_zero h1c h2c h1p h2p

/-- The continuous-time linear Carathéodory state-transition operator (propagator) $\Phi(t, s)$
associated with $A : \mathbb{R} \to (E \toL[\mathbb{R}] E)$ from initial time $s$ to target time
$t$ (defaulting to $\mathrm{id}_E$ when no Carathéodory fixed point exists). -/
noncomputable def continuousPropagator (A : ℝ → (E →L[ℝ] E)) (t s : ℝ) : E →L[ℝ] E := by
  classical
  exact if h : ∃ Φ : ℝ → (E →L[ℝ] E),
      ContinuousOn Φ (Icc s (max t s + 1)) ∧ Φ s = ContinuousLinearMap.id ℝ E ∧
      ∀ r ∈ Icc s (max t s + 1),
        Φ r = ODE.picard (fun τ Y ↦ ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ) Y + 0)
          s (ContinuousLinearMap.id ℝ E) Φ r then Classical.choose h t
    else ContinuousLinearMap.id ℝ E
private lemma continuousPropagator_eq_of_isCLMPicardOn {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {Φ : ℝ → (E →L[ℝ] E)} (hΦ : IsCLMPicardOn A s b Φ) : continuousPropagator A t s = Φ t := by
  classical
  have hex : ∃ Ψ : ℝ → (E →L[ℝ] E), IsCLMPicardOn A s (max t s + 1) Ψ :=
    exists_isCLMPicardOn hA hs (by linarith [le_max_right t s])
  have hdef : continuousPropagator A t s = Classical.choose hex t := by
    unfold continuousPropagator; exact dite_eq_left hex
  rw [hdef]; let m := min (max t s + 1) b
  have hsub1 : Icc s m ⊆ Icc s (max t s + 1) := Icc_subset_Icc_right (min_le_left _ _)
  have hsub2 : Icc s m ⊆ Icc s b := Icc_subset_Icc_right (min_le_right _ _)
  exact eqOn_of_clm_picard hA hs (le_min (by linarith [le_max_right t s]) (hst.trans htb))
    (ContinuousLinearMap.id ℝ E) ((Classical.choose_spec hex).1.mono hsub1) (hΦ.1.mono hsub2)
    (fun r hr ↦ (Classical.choose_spec hex).2.2 r (hsub1 hr))
    (fun r hr ↦ hΦ.2.2 r (hsub2 hr)) ⟨hst, le_min (by linarith [le_max_left t s]) htb⟩
omit [CompleteSpace E] in @[simp, grind =]
theorem continuousPropagator_self (A : ℝ → (E →L[ℝ] E)) (s : ℝ) :
    continuousPropagator A s s = ContinuousLinearMap.id ℝ E := by
  classical
  dsimp only [continuousPropagator]; split_ifs with hex
  · exact (Classical.choose_spec hex).2.1
  · rfl
private lemma exists_eqOn_continuousPropagator_Icc {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) :
    ∃ Φ : ℝ → (E →L[ℝ] E), IsCLMPicardOn A s b Φ ∧
    EqOn (fun t ↦ continuousPropagator A t s) Φ (Icc s b) := by
  obtain ⟨Φ, hΦ⟩ := exists_isCLMPicardOn hA hs hsb
  exact ⟨Φ, hΦ, fun _ ht ↦ continuousPropagator_eq_of_isCLMPicardOn hA hs ht.1 ht.2 hΦ⟩

/-- Forward continuity of `t ↦ continuousPropagator A t s` on `[s, ∞)` for `0 ≤ s`. -/
theorem continuousOn_continuousPropagator_fst {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun t ↦ continuousPropagator A t s) (Ici s) := by
  intro t₀ ht₀; obtain ⟨Φ, hΦ, heq⟩ := exists_eqOn_continuousPropagator_Icc hA hs
    (by linarith [show s ≤ t₀ from ht₀] : s ≤ t₀ + 1)
  have hnhds : Icc s (t₀ + 1) ∈ nhdsWithin t₀ (Ici s) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici s)
      (Ioo_mem_nhds (sub_one_lt t₀) (lt_add_one t₀))) fun r hr ↦ ⟨hr.1, hr.2.2.le⟩
  exact ((hΦ.1 t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hnhds heq) (heq ⟨ht₀, by linarith⟩)

/-- Picard integral fixed-point equation for `continuousPropagator A · s` (`0 ≤ s ≤ t`). -/
theorem continuousPropagator_eq_picard {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    continuousPropagator A t s = ODE.picard (fun τ Y ↦ (A τ).comp Y) s (ContinuousLinearMap.id ℝ E)
    (fun τ ↦ continuousPropagator A τ s) t := by
  obtain ⟨Φ, hΦ, heq⟩ := exists_eqOn_continuousPropagator_Icc hA hs hst
  have ht_eq := heq ⟨hst, le_rfl⟩; dsimp only at ht_eq
  rw [ht_eq, hΦ.2.2 t ⟨hst, le_rfl⟩]; simp only [ODE.picard_apply, add_zero]
  refine congrArg (ContinuousLinearMap.id ℝ E + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  have hτ_eq := heq (uIcc_of_le hst ▸ hτ); dsimp only at hτ_eq; rw [hτ_eq]; rfl

/-- Bochner integral equation satisfied by `continuousPropagator A t s` for `0 ≤ s ≤ t`. -/
theorem continuousPropagator_eq_id_add_integral {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    continuousPropagator A t s =
    ContinuousLinearMap.id ℝ E + ∫ τ in s..t, (A τ).comp (continuousPropagator A τ s) := by
  simpa only [ODE.picard_apply] using continuousPropagator_eq_picard hA hs hst
private lemma intervalIntegrable_comp_propagator {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun τ ↦ (A τ).comp (continuousPropagator A τ s)) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  have hcont : ContinuousOn (fun τ ↦ continuousPropagator A τ s) (Icc s t) :=
    (continuousOn_continuousPropagator_fst hA hs).mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hA_int := hA.integrableOn_Icc hs hst; refine (hA_int.norm.mul_const (max M 0)).mono'
    ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).isBoundedBilinearMap.continuous
      |>.comp_aestronglyMeasurable
        (hA_int.aestronglyMeasurable.prodMk (hcont.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact ((A τ).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))

/-- Vector-applied Bochner integral equation for `continuousPropagator A t s x₀` (`0 ≤ s ≤ t`). -/
theorem continuousPropagator_apply_eq_add_integral {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x₀ : E) :
    continuousPropagator A t s x₀ = x₀ + ∫ τ in s..t, A τ (continuousPropagator A τ s x₀) := by
  rw [continuousPropagator_eq_id_add_integral hA hs hst, add_apply, ContinuousLinearMap.id_apply]
  exact congrArg (x₀ + ·) ((ContinuousLinearMap.apply ℝ E x₀).intervalIntegral_comp_comm
    (intervalIntegrable_comp_propagator hA hs hst)).symm

/-- Operator-norm exponential bound `‖continuousPropagator A t s‖ ≤ exp (∫ s..t, ‖A τ‖)`. -/
theorem norm_continuousPropagator_le {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖continuousPropagator A t s‖ ≤ Real.exp (∫ τ in s..t, ‖A τ‖) := by
  have hAnorm := (hA.integrableOn_Icc hs hst).norm
  have hu : ContinuousOn (fun r ↦ ‖continuousPropagator A r s‖) (Icc s t) :=
    ((continuousOn_continuousPropagator_fst hA hs).mono Icc_subset_Ici_self).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hku : IntegrableOn (fun τ ↦ ‖A τ‖ * ‖continuousPropagator A τ s‖)
      (Icc s t) := (hAnorm.mul_const (max M 0)).mono'
    (hAnorm.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc))
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ by
      rw [norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))
  have hint_all := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp
    (intervalIntegrable_comp_propagator hA hs hst)
  have hgr : ∀ r ∈ Icc s t, ‖continuousPropagator A r s‖ ≤
      1 + ∫ τ in s..r, ‖A τ‖ * ‖continuousPropagator A τ s‖ := fun r hr ↦ by
    rw [continuousPropagator_eq_id_add_integral hA hs hr.1]
    refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        (intervalIntegral.integral_mono_ae_restrict hr.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right hr.2))).norm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hku.mono_set (Icc_subset_Icc_right hr.2)))
          (Filter.Eventually.of_forall fun τ ↦ (A τ).opNorm_comp_le _))))
  simpa only [one_mul] using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu hAnorm
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hgr t ⟨hst, le_rfl⟩

/-- **Cocycle (semigroup) identity** for `continuousPropagator`: for `0 ≤ s ≤ r ≤ t`,
`(continuousPropagator A t r).comp (continuousPropagator A r s) = continuousPropagator A t s`. -/
theorem continuousPropagator_comp {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    (continuousPropagator A t r).comp (continuousPropagator A r s) =
      continuousPropagator A t s := by
  have hr : 0 ≤ r := hs.trans hsr; let L_right : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (continuousPropagator A r s)
  exact eqOn_of_clm_picard hA hr hrt (continuousPropagator A r s)
    (L_right.continuous.comp_continuousOn
      ((continuousOn_continuousPropagator_fst hA hr).mono Icc_subset_Ici_self))
    ((continuousOn_continuousPropagator_fst hA hs).mono fun u hu ↦ hsr.trans hu.1) (fun u hu ↦ by
      simp only [ODE.picard_apply, add_zero, Function.comp_apply]
      change L_right (continuousPropagator A u r) = continuousPropagator A r s +
        ∫ τ in r..u, ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)) (A τ))
          (L_right (continuousPropagator A τ r))
      rw [continuousPropagator_eq_id_add_integral hA hr hu.1, map_add,
        show L_right (ContinuousLinearMap.id ℝ E) = continuousPropagator A r s from
          ContinuousLinearMap.id_comp _,
        ← L_right.intervalIntegral_comp_comm (intervalIntegrable_comp_propagator hA hr hu.1)]
      exact congrArg (_ + ·) (intervalIntegral.integral_congr fun τ _ ↦ by
        ext x; simp [L_right, ContinuousLinearMap.mul_def])) (fun u hu ↦ by
      simp only [ODE.picard_apply, add_zero]
      rw [continuousPropagator_eq_id_add_integral hA hs (hsr.trans hu.1),
        continuousPropagator_eq_id_add_integral hA hs hsr, add_assoc]
      have hint_all := intervalIntegrable_comp_propagator hA hs (hsr.trans hu.1)
      exact congrArg (ContinuousLinearMap.id ℝ E + ·)
        (intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_left_of_le hsr hu.1))
        (hint_all.mono_set (uIcc_subset_right_of_le hsr hu.1))).symm) ⟨hrt, le_rfl⟩
omit [CompleteSpace E] in
private lemma isCaratheodoryLipschitzOn_neg_comp_right {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ODE.IsCaratheodoryLipschitzOn (fun r (Y : E →L[ℝ] E) ↦ -(Y.comp (A r))) s t
    (fun r ↦ ‖A r‖) := by
  have hA_int := hA.integrableOn_Icc hs hst
  refine ⟨hst, hA_int.norm, Filter.Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun Y ↦ ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) Y).continuous.comp_aestronglyMeasurable
      hA_int.aestronglyMeasurable).neg, by simp, Filter.Eventually.of_forall fun r Y₁ Y₂ ↦ ?_⟩
  have hsub : -(Y₁.comp (A r)) - -(Y₂.comp (A r)) = (Y₂ - Y₁).comp (A r) := by
    ext x; simp [sub_eq_add_neg]; abel
  rw [hsub]; exact ((Y₂ - Y₁).opNorm_comp_le (A r)).trans (by rw [norm_sub_rev, mul_comm])
private lemma backwardPropagator_eq_snd {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {r : ℝ} (hr : r ∈ Icc s t) : (isCaratheodoryLipschitzOn_neg_comp_right hA hs hst).backwardSol
    (ContinuousLinearMap.id ℝ E) r = continuousPropagator A t r := by
  let hf := isCaratheodoryLipschitzOn_neg_comp_right hA hs hst
  let Φ : ℝ → (E →L[ℝ] E) := fun u ↦ continuousPropagator A u r; have hr0 : 0 ≤ r := hs.trans hr.1
  have hΦ_iff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := Φ) hr.2 ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mp
      (intervalIntegrable_comp_propagator hA hr0 hr.2))).mpr fun u hu ↦ by
    dsimp only [Φ]; rw [continuousPropagator_self]; exact continuousPropagator_eq_id_add_integral
      hA hr0 hu.1
  obtain ⟨C, hC⟩ := ((((hf.absolutelyContinuousOnInterval_backwardSol (ContinuousLinearMap.id ℝ E)
      ).mono (uIcc_subset_right_of_le hr.1 hr.2)).prodMk hΦ_iff.1).comp_of_contDiffAt
      (φ := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ p.1 * p.2) (fun _ _ ↦ contDiff_mul.contDiffAt)
    ).const_of_ae_hasDerivAt_zero (by
      rw [uIcc_of_le hr.2]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hr.1)
          (hf.ae_hasDerivAt_backwardSol (ContinuousLinearMap.id ℝ E))),
        (ae_restrict_iff' measurableSet_Icc).mp hΦ_iff.2] with u huΨ huΦ hu
      exact ((huΨ hu).mul (huΦ hu)).congr_deriv (by ext x; simp [Φ, ContinuousLinearMap.mul_def]))
  simpa only [Function.comp_apply, Φ, hf.backwardSol_terminal, continuousPropagator_self,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using
    (hC r left_mem_uIcc).trans (hC t right_mem_uIcc).symm

/-- Continuity of `r ↦ continuousPropagator A t r` on `[s, t]` (`0 ≤ s ≤ t`). -/
theorem continuousOn_continuousPropagator_snd {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ContinuousOn (fun r ↦ continuousPropagator A t r) (Icc s t) :=
    ((isCaratheodoryLipschitzOn_neg_comp_right hA hs hst).continuousOn_backwardSol
    (ContinuousLinearMap.id ℝ E)).congr fun _ hr ↦ (backwardPropagator_eq_snd hA hs hst hr).symm
/-- Absolute continuity of `r ↦ continuousPropagator A t r` on `[s, t]` (`0 ≤ s ≤ t`). -/
theorem absolutelyContinuousOnInterval_continuousPropagator_snd {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval (fun r ↦ continuousPropagator A t r) s t :=
    ((isCaratheodoryLipschitzOn_neg_comp_right hA hs hst).absolutelyContinuousOnInterval_backwardSol
    (ContinuousLinearMap.id ℝ E)).congr fun _ hr ↦
    backwardPropagator_eq_snd hA hs hst (uIcc_of_le hst ▸ hr)
/-- **Backward propagator derivative identity:** for `0 ≤ s ≤ t`, `r ↦ continuousPropagator A
      t r` has derivative `-(continuousPropagator A t r).comp (A r)` a.e. -/
theorem ae_hasDerivAt_continuousPropagator_snd {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt (fun u ↦ continuousPropagator A t u)
    (-(continuousPropagator A t r).comp (A r)) r := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    ((isCaratheodoryLipschitzOn_neg_comp_right hA hs hst).ae_hasDerivAt_backwardSol
      (ContinuousLinearMap.id ℝ E))] with r hr hr_ioo
  have hr_icc : r ∈ Icc s t := Ioo_subset_Icc_self hr_ioo
  rw [← backwardPropagator_eq_snd hA hs hst hr_icc]
  exact (hr hr_icc).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (Ioo_mem_nhds hr_ioo.1 hr_ioo.2) fun u hu ↦
      (backwardPropagator_eq_snd hA hs hst (Ioo_subset_Icc_self hu)).symm)

/-- Backward Bochner integral identity for `r ↦ continuousPropagator A t r` on `[s, t]`. -/
theorem continuousPropagator_eq_id_add_integral_snd {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ r ∈ Icc s t, continuousPropagator A t r =
    ContinuousLinearMap.id ℝ E + ∫ τ in r..t, (continuousPropagator A t τ).comp (A τ) := by
  intro r hr
  rw [← backwardPropagator_eq_snd hA hs hst hr,
    (isCaratheodoryLipschitzOn_neg_comp_right hA hs hst).backwardSol_eq_sub_intervalIntegral
      (ContinuousLinearMap.id ℝ E) r hr, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  refine congrArg (ContinuousLinearMap.id ℝ E + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  rw [neg_neg, backwardPropagator_eq_snd hA hs hst
    (Icc_subset_Icc_left hr.1 (uIcc_of_le hr.2 ▸ hτ))]
omit [CompleteSpace E] in
private lemma integrableOn_clm_continuousOn_apply {Φ : ℝ → (E →L[ℝ] E)} {v : ℝ → E} {a b : ℝ}
    (hΦ : ContinuousOn Φ (Icc a b)) (hv : IntegrableOn v (Icc a b)) :
    IntegrableOn (fun τ ↦ Φ τ (v τ)) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ
  refine (hv.norm.const_mul (max M 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hΦ.aestronglyMeasurable measurableSet_Icc).prodMk hv.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact ((Φ τ).le_opNorm (v τ)).trans
    (mul_le_mul_of_nonneg_right ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))

/-- Variation-of-constants formula stated directly from interval absolute continuity and a.e.
differentiability on `[s, t]`. -/
theorem eq_continuousPropagator_add_integral_of_ac {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {v x : ℝ → E} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hv : IntegrableOn v (Icc s t)) (hx : AbsolutelyContinuousOnInterval x s t)
    (hderiv : ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt x (A r (x r) + v r) r) :
    x t = continuousPropagator A t s (x s) + ∫ τ in s..t, continuousPropagator A t τ (v τ) := by
  simpa only [Function.comp_apply, continuousPropagator_self, ContinuousLinearMap.id_apply] using
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hst (integrableOn_clm_continuousOn_apply
        (continuousOn_continuousPropagator_snd hA hs hst) hv)).mp
      ⟨((absolutelyContinuousOnInterval_continuousPropagator_snd hA hs hst).prodMk
        hx).comp_of_contDiffAt (φ := fun p : (E →L[ℝ] E) × E ↦ p.1 p.2)
        (fun _ _ ↦ isBoundedBilinearMap_apply.contDiff.contDiffAt), by
        filter_upwards [ae_hasDerivAt_continuousPropagator_snd hA hs hst, hderiv] with τ hτΦ hτx
        exact (hτΦ.clm_apply hτx).congr_deriv (by simp [map_add])⟩ t (right_mem_Icc.mpr hst)

/-- **Continuous linear variation-of-constants formula:** for `0 ≤ s ≤ t`, `v ∈ L¹([s, t], E)`,
and any continuous curve `x` on `[s, t]` solving `x r = x s + ∫ τ in s..r, (A τ (x τ) + v τ)`, `x
t = continuousPropagator A t s (x s) + ∫ τ in s..t, continuousPropagator A t τ (v τ)`. -/
theorem eq_continuousPropagator_add_integral {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {v x : ℝ → E} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hv : IntegrableOn v (Icc s t)) (hx : ContinuousOn x (Icc s t))
    (hsol : ∀ r ∈ Icc s t, x r = x s + ∫ τ in s..r, (A τ (x τ) + v τ)) :
    x t = continuousPropagator A t s (x s) + ∫ τ in s..t, continuousPropagator A t τ (v τ) := by
  have hA_int := hA.integrableOn_Icc hs hst
  have hx_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hst ((ODE.isCaratheodoryLipschitzOn_linear hst hA_int.aestronglyMeasurable
      hA_int.norm hv).integrableOn_comp hx)).mpr hsol
  exact eq_continuousPropagator_add_integral_of_ac hA hs hst hv hx_ac.1 hx_ac.2
private lemma continuousVoC_is_forwardSol {A : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) {v : ℝ → E} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hv : IntegrableOn v (Icc s t)) (x₀ : E) :
    let y : ℝ → E := fun r ↦ continuousPropagator A r s x₀ +
      ∫ τ in s..r, continuousPropagator A r τ (v τ)
    ContinuousOn y (Icc s t) ∧
      ∀ r ∈ Icc s t, y r = x₀ + ∫ τ in s..r, (A τ (y τ) + v τ) := by
  intro y; have hA_int := hA.integrableOn_Icc hs hst
  have hf := ODE.isCaratheodoryLipschitzOn_linear hst hA_int.aestronglyMeasurable hA_int.norm hv
  have heq : EqOn y (hf.forwardSol x₀) (Icc s t) := fun r hr ↦ by
    have hvoc := eq_continuousPropagator_add_integral_of_ac hA hs hr.1
      (hv.mono_set (Icc_subset_Icc_right hr.2))
      ((hf.absolutelyContinuousOnInterval_forwardSol x₀).mono (uIcc_subset_left_of_le hr.1 hr.2))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2)
        (hf.ae_hasDerivAt_forwardSol x₀))
    rw [hf.forwardSol_initial x₀] at hvoc; exact hvoc.symm
  exact ⟨(hf.continuousOn_forwardSol x₀).congr heq, fun r hr ↦ by
    rw [show y r = hf.forwardSol x₀ r from heq hr, hf.forwardSol_eq_add_intervalIntegral x₀ r hr]
    exact congrArg (x₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦
      by rw [heq (Icc_subset_Icc_right hr.2 (uIcc_of_le hr.1 ▸ hτ))])⟩
end ContinuousPropagator

section ImpulsivePropagator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Auxiliary ordered-impulse transition operator along `l : List ℝ` from `s` to `t`. -/
@[expose] noncomputable def impulsivePropagatorAux (A R : ℝ → (E →L[ℝ] E)) (s : ℝ) :
    List ℝ → ℝ → (E →L[ℝ] E)
  | [], t => continuousPropagator A t s
  | τ :: rest, t =>
    (impulsivePropagatorAux A R τ rest t).comp ((R τ).comp (continuousPropagator A τ s))
omit [CompleteSpace E] in
theorem impulsivePropagatorAux_nil (A R : ℝ → (E →L[ℝ] E)) (s t : ℝ) :
    impulsivePropagatorAux A R s [] t = continuousPropagator A t s := rfl
omit [CompleteSpace E] in @[simp]
theorem impulsivePropagatorAux_cons (A R : ℝ → (E →L[ℝ] E)) (s τ : ℝ) (rest : List ℝ) (t : ℝ) :
    impulsivePropagatorAux A R s (τ :: rest) t =
      (impulsivePropagatorAux A R τ rest t).comp ((R τ).comp (continuousPropagator A τ s)) := rfl

/-- The impulsive linear state-transition operator $\Phi_{\mathrm{imp}}(t, s)$ associated with
continuous dynamics $A$, reset operators $R$, and impulse set $\sigma$ from $s$ to $t$. -/
@[expose] noncomputable def impulsivePropagator (A R : ℝ → (E →L[ℝ] E)) (σ : Set ℝ)
    (t s : ℝ) : E →L[ℝ] E :=
  impulsivePropagatorAux A R s (impulsesIn σ s t) t
omit [CompleteSpace E] in
/-- Definitional unfolding of `PaperLib.Dynamics.impulsivePropagator`. -/
theorem impulsivePropagator_def (A R : ℝ → (E →L[ℝ] E)) (σ : Set ℝ) (t s : ℝ) :
    impulsivePropagator A R σ t s = impulsivePropagatorAux A R s (impulsesIn σ s t) t := rfl
omit [CompleteSpace E] in @[simp, grind =]
theorem impulsivePropagator_self (A R : ℝ → (E →L[ℝ] E)) (σ : Set ℝ) (s : ℝ) :
    impulsivePropagator A R σ s s = ContinuousLinearMap.id ℝ E := by
  rw [impulsivePropagator_def, impulsesIn_eq_nil_of_le σ le_rfl,
    impulsivePropagatorAux_nil, continuousPropagator_self]
private lemma impulsesIn_eq_nil_of_disjoint {σ : Set ℝ} {s t : ℝ} (h : Disjoint (Ioc s t) σ) :
    impulsesIn σ s t = [] := by
  have hemp : σ ∩ Ioc s t = ∅ := disjoint_iff_inter_eq_empty.mp h.symm
  have hfin : (σ ∩ Ioc s t).Finite := by rw [hemp]; exact Set.finite_empty
  rw [impulsesIn_eq_sort hfin]; simp [Set.Finite.toFinset_eq_empty.mpr hemp]
private lemma disjoint_Ioc_of_impulsesIn_nil {σ : Set ℝ} (hσ : IsImpulseSet σ) {a b : ℝ}
    (hnil : impulsesIn σ a b = []) : Disjoint (Ioc a b) σ := by
  rw [disjoint_left]; intro r hr hrσ
  have hmem := hσ.mem_impulsesIn_iff.mpr ⟨hrσ, hr.1, hr.2⟩; rw [hnil] at hmem; cases hmem
private lemma impulsesIn_eq_singleton_of_disjoint_Ioo {σ : Set ℝ} (hσ : IsImpulseSet σ)
    {u t : ℝ} (hut : u < t) (hdisj : Disjoint (Ioo u t) σ) (ht : t ∈ σ) :
    impulsesIn σ u t = [t] := by
  classical
  have hfin := hσ.finite_inter_Ioc u t; rw [impulsesIn_eq_sort hfin]
  have hsing : hfin.toFinset = {t} := by
    ext r; simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_Ioc, Finset.mem_singleton]
    exact ⟨fun ⟨hrσ, hur, hrt⟩ ↦ hrt.eq_or_lt.resolve_right (fun hlt ↦
      disjoint_left.mp hdisj ⟨hur, hlt⟩ hrσ), fun h ↦ h.symm ▸ ⟨ht, hut, le_rfl⟩⟩
  simp [hsing]
private lemma impulsesIn_cons_props {σ : Set ℝ} (hσ : IsImpulseSet σ) {a b τ₁ : ℝ}
    {rest : List ℝ} (hlist : impulsesIn σ a b = τ₁ :: rest) :
    τ₁ ∈ σ ∧ a < τ₁ ∧ τ₁ ≤ b ∧ Disjoint (Ioo a τ₁) σ ∧ impulsesIn σ τ₁ b = rest := by
  obtain ⟨hτ₁σ, haτ₁, hτ₁b⟩ := hσ.mem_impulsesIn_iff.mp (hlist ▸ List.mem_cons_self)
  have hrest_gt := (List.pairwise_cons.mp
    (List.isChain_iff_pairwise.mp (hlist ▸ hσ.impulsesIn_chain_lt a b))).1
  have hdisj : Disjoint (Ioo a τ₁) σ := disjoint_left.mpr fun r hr hrσ ↦ by
    have hmem : r ∈ τ₁ :: rest := hlist ▸ hσ.mem_impulsesIn_iff.mpr ⟨hrσ, hr.1, hr.2.le.trans hτ₁b⟩
    rcases List.mem_cons.mp hmem with rfl | h
    · exact lt_irrefl r hr.2
    · exact (hrest_gt r h).not_gt hr.2
  have happ := hσ.impulsesIn_append haτ₁.le hτ₁b
  have hsing := impulsesIn_eq_singleton_of_disjoint_Ioo hσ haτ₁ hdisj hτ₁σ
  rw [hlist, hsing, List.singleton_append] at happ
  exact ⟨hτ₁σ, haτ₁, hτ₁b, hdisj, (List.cons.inj happ).2.symm⟩
omit [CompleteSpace E] in
private lemma leftLim_eq_of_continuousOn_of_eqOn_Ioo {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : ℝ → F} {a τ : ℝ} (haτ : a < τ) (hg : ContinuousOn g (Icc a τ))
    (heq : ∀ r ∈ Ioo a τ, f r = g r) : Function.leftLim f τ = g τ :=
  leftLim_eq_of_tendsto (((hg τ (right_mem_Icc.mpr haτ.le)).tendsto.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset (Ioo_mem_nhdsLT haτ) Ioo_subset_Icc_self))).congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT haτ) fun r hr ↦ (heq r hr).symm))
omit [CompleteSpace E] in
/-- Between impulse times (`Disjoint (Ioc s t) σ`), the impulsive propagator coincides with
the continuous Carathéodory propagator. -/
theorem impulsivePropagator_eq_continuousPropagator_of_disjoint (A R : ℝ → (E →L[ℝ] E))
    {σ : Set ℝ} {s t : ℝ} (h : Disjoint (Ioc s t) σ) :
    impulsivePropagator A R σ t s = continuousPropagator A t s := by
  rw [impulsivePropagator_def, impulsesIn_eq_nil_of_disjoint h, impulsivePropagatorAux_nil]
private lemma impulsivePropagatorAux_append {A R : ℝ → (E →L[ℝ] E)}
    (hA : IsLocallyCaratheodoryCLM A) : ∀ (l₁ l₂ : List ℝ) {s u t : ℝ}, 0 ≤ s → s ≤ u → u ≤ t →
    l₁.Pairwise (· ≤ ·) → (∀ τ ∈ l₁, s ≤ τ ∧ τ ≤ u) → (∀ τ ∈ l₂, u ≤ τ ∧ τ ≤ t) →
    impulsivePropagatorAux A R s (l₁ ++ l₂) t =
      (impulsivePropagatorAux A R u l₂ t).comp (impulsivePropagatorAux A R s l₁ u)
  | [], [], _, _, _, hs, hsu, hut, _, _, _ => by
    simp only [List.nil_append, impulsivePropagatorAux_nil]
    exact (continuousPropagator_comp hA hs hsu hut).symm
  | [], τ :: _, _, _, _, hs, hsu, _, _, _, hl₂ => by
    simp only [List.nil_append, impulsivePropagatorAux_cons, impulsivePropagatorAux_nil,
      ContinuousLinearMap.comp_assoc,
      continuousPropagator_comp hA hs hsu (hl₂ τ List.mem_cons_self).1]
  | τ :: rest, l₂, s, u, t, hs, _, hut, hl₁, hmem₁, hmem₂ => by
    have hτ := hmem₁ τ List.mem_cons_self; rw [List.pairwise_cons] at hl₁
    have hih := impulsivePropagatorAux_append (R := R) hA rest l₂ (hs.trans hτ.1) hτ.2 hut hl₁.2
      (fun r hr ↦ ⟨hl₁.1 r hr, (hmem₁ r (List.mem_cons_of_mem τ hr)).2⟩) hmem₂
    simp only [List.cons_append, impulsivePropagatorAux_cons, hih, ContinuousLinearMap.comp_assoc]

/-- **Impulsive cocycle identity:** for `0 ≤ s ≤ u ≤ t`, `(impulsivePropagator A R σ t u).comp
(impulsivePropagator A R σ u s) = impulsivePropagator A R σ t s`. -/
theorem impulsivePropagator_comp {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) :
    (impulsivePropagator A R σ t u).comp (impulsivePropagator A R σ u s) =
      impulsivePropagator A R σ t s := by
  rw [impulsivePropagator_def, impulsivePropagator_def, impulsivePropagator_def,
    hσ.impulsesIn_append hsu hut]
  exact (impulsivePropagatorAux_append hA (impulsesIn σ s u) (impulsesIn σ u t) hs hsu hut
    ((List.isChain_iff_pairwise.mp (hσ.impulsesIn_chain_lt s u)).imp fun h ↦ h.le)
    (fun τ hτ ↦ by have h := (hσ.mem_impulsesIn_iff.mp hτ).2; exact ⟨h.1.le, h.2⟩)
    (fun τ hτ ↦ by have h := (hσ.mem_impulsesIn_iff.mp hτ).2; exact ⟨h.1.le, h.2⟩)).symm
omit [CompleteSpace E] in
/-- Single-jump formula across an impulse-free open interval `(u, t)` ending at `t ∈ σ`. -/
theorem impulsivePropagator_eq_comp_of_disjoint_Ioo (A R : ℝ → (E →L[ℝ] E))
    {σ : Set ℝ} (hσ : IsImpulseSet σ) {u t : ℝ} (hut : u < t)
    (hdisj : Disjoint (Ioo u t) σ) (ht : t ∈ σ) :
    impulsivePropagator A R σ t u = (R t).comp (continuousPropagator A t u) := by
  rw [impulsivePropagator_def, impulsesIn_eq_singleton_of_disjoint_Ioo hσ hut hdisj ht,
    impulsivePropagatorAux_cons, impulsivePropagatorAux_nil,
    continuousPropagator_self, ContinuousLinearMap.id_comp]

/-- **Right jump-step identity** across `(u, t)` with `t ∈ σ` and `Disjoint (Ioo u t) σ`. -/
theorem impulsivePropagator_jump_right {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u < t)
    (hdisj : Disjoint (Ioo u t) σ) (ht : t ∈ σ) : impulsivePropagator A R σ t s =
    (R t).comp ((continuousPropagator A t u).comp (impulsivePropagator A R σ u s)) := by
  rw [← impulsivePropagator_comp hA hσ hs hsu hut.le,
    impulsivePropagator_eq_comp_of_disjoint_Ioo A R hσ hut hdisj ht, ContinuousLinearMap.comp_assoc]

/-- Left-limit jump identity at any impulse time `t ∈ σ` (`0 ≤ s < t`). -/
theorem impulsivePropagator_eq_comp_leftLim {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ∈ σ) : impulsivePropagator A R σ t s =
    (R t).comp (Function.leftLim (fun r ↦ impulsivePropagator A R σ r s) t) := by
  obtain ⟨a, hat, hdisj_a⟩ := hσ.exists_Ioo_disjoint_left t
  let u := max s a; have hsu : s ≤ u := le_max_left s a; have hut : u < t := max_lt hst hat
  have hdisj : Disjoint (Ioo u t) σ :=
    hdisj_a.mono_left fun _ hx ↦ show _ ∈ Ioo a t from ⟨(le_max_right s a).trans_lt hx.1, hx.2⟩
  let L_right : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (impulsivePropagator A R σ u s)
  rw [leftLim_eq_of_continuousOn_of_eqOn_Ioo hut (L_right.continuous.comp_continuousOn
      ((continuousOn_continuousPropagator_fst hA (hs.trans hsu)).mono Icc_subset_Ici_self))
    (fun r hr ↦ by
      rw [← impulsivePropagator_comp hA hσ hs hsu hr.1.le,
        impulsivePropagator_eq_continuousPropagator_of_disjoint A R
          (hdisj.mono_left fun _ hx ↦ show _ ∈ Ioo u t from ⟨hx.1, hx.2.trans_lt hr.2⟩)]; rfl),
    impulsivePropagator_jump_right hA hσ hs hsu hut hdisj ht]; rfl
omit [CompleteSpace E] in
private lemma integrableOn_clm_apply_add {A : ℝ → (E →L[ℝ] E)} {v x : ℝ → E} {a b : ℝ}
    (hA : IsLocallyCaratheodoryCLM A) (ha : 0 ≤ a) (hab : a ≤ b)
    (hx_meas : AEStronglyMeasurable x (volume.restrict (Icc a b)))
    (hx_bdd : Bornology.IsBounded (x '' Icc a b)) (hv : IntegrableOn v (Icc a b)) :
    IntegrableOn (fun s ↦ A s (x s) + v s) (Icc a b) := by
  have hA_int := hA.integrableOn_Icc ha hab; obtain ⟨Mx, hMx⟩ := hx_bdd.exists_norm_le
  refine ((hA_int.norm.mul_const (max Mx 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hA_int.aestronglyMeasurable.prodMk hx_meas)) ?_).add hv
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ((A s).le_opNorm (x s)).trans
    (mul_le_mul_of_nonneg_left ((hMx (x s) ⟨s, hs, rfl⟩).trans (le_max_left Mx 0)) (norm_nonneg _))
omit [CompleteSpace E] in
private lemma aestronglyMeasurable_and_isBounded_of_eqOn_Ico {F : Type*}
    [NormedAddCommGroup F] {f g : ℝ → F} {a τ₁ : ℝ}
    (hg : ContinuousOn g (Icc a τ₁)) (heq : EqOn f g (Ico a τ₁)) :
    AEStronglyMeasurable f (volume.restrict (Icc a τ₁)) ∧ Bornology.IsBounded (f '' Icc a τ₁) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Icc a τ₁)) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
    exact (hg.aestronglyMeasurable measurableSet_Icc |>.mono_set Ico_subset_Icc_self).congr
      (ae_restrict_of_forall_mem measurableSet_Ico fun r hr ↦ (heq hr).symm)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg).isBounded.exists_norm_le
  refine ⟨hmeas, isBounded_iff_forall_norm_le.mpr ⟨max (max M 0) ‖f τ₁‖, ?_⟩⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact le_max_right _ _
  · rw [heq ⟨hr.1, hlt⟩]; exact ((hM _ ⟨r, hr, rfl⟩).trans (le_max_left M 0)).trans (le_max_left _
    _)
private lemma aestronglyMeasurable_and_bounded_impulsivePropagator_snd
    {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ) :
    ∀ (n : ℕ) {a b t : ℝ}, 0 ≤ a → a ≤ b → b ≤ t → (impulsesIn σ a b).length = n →
      AEStronglyMeasurable (fun τ ↦ impulsivePropagator A R σ t τ) (volume.restrict (Icc a b)) ∧
      ∃ M ≥ (0 : ℝ), ∀ τ ∈ Icc a b, ‖impulsivePropagator A R σ t τ‖ ≤ M
  | 0, a, b, t, ha, hab, hbt, hlen => by
    have hdisj := disjoint_Ioc_of_impulsesIn_nil hσ (List.eq_nil_of_length_eq_zero hlen)
    let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (impulsivePropagator A R σ t b)
    have hcont := L.continuous.comp_continuousOn (continuousOn_continuousPropagator_snd hA ha hab)
    have heq : EqOn (fun τ ↦ impulsivePropagator A R σ t τ)
        (fun τ ↦ L (continuousPropagator A b τ)) (Icc a b) := fun τ hτ ↦ by
      dsimp only
      rw [← impulsivePropagator_comp hA hσ (ha.trans hτ.1) hτ.2 hbt,
        impulsivePropagator_eq_continuousPropagator_of_disjoint A R
          (hdisj.mono_left fun _ hx ↦ show _ ∈ Ioc a b from ⟨hτ.1.trans_lt hx.1, hx.2⟩)]; rfl
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨(hcont.aestronglyMeasurable measurableSet_Icc).congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ (heq hτ).symm),
      max M 0, le_max_right M 0, fun τ hτ ↦ by
        have hτe := heq hτ; dsimp only at hτe; rw [hτe]; exact (hM τ hτ).trans (le_max_left M 0)⟩
  | n + 1, a, b, t, ha, _, hbt, hlen => by
    cases hlist : impulsesIn σ a b with
    | nil => rw [hlist, List.length_nil] at hlen; omega
    | cons τ₁ rest =>
      rw [hlist, List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hτ₁σ, haτ₁, hτ₁b, hdisj_aτ₁, hrest_eq⟩ := impulsesIn_cons_props hσ hlist
      let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
        ContinuousLinearMap.mul ℝ (E →L[ℝ] E) ((impulsivePropagator A R σ t τ₁).comp (R τ₁))
      have heq_l : EqOn (fun τ ↦ impulsivePropagator A R σ t τ)
          (fun τ ↦ L (continuousPropagator A τ₁ τ)) (Ico a τ₁) := fun τ hτ ↦ by
        dsimp only [L]
        rw [← impulsivePropagator_comp hA hσ (ha.trans hτ.1) hτ.2.le (hτ₁b.trans hbt),
          impulsivePropagator_eq_comp_of_disjoint_Ioo A R hσ hτ.2
            (hdisj_aτ₁.mono_left fun _ hx ↦ show _ ∈ Ioo a τ₁ from ⟨hτ.1.trans_lt hx.1, hx.2⟩)
            hτ₁σ]; rfl
      obtain ⟨hmeas_l, hbdd_l⟩ := aestronglyMeasurable_and_isBounded_of_eqOn_Ico
        (L.continuous.comp_continuousOn (continuousOn_continuousPropagator_snd hA ha haτ₁.le)) heq_l
      obtain ⟨M₁, hM₁⟩ := hbdd_l.exists_norm_le
      obtain ⟨hmeas_r, M₂, hM₂_nn, hbound_r⟩ :=
        aestronglyMeasurable_and_bounded_impulsivePropagator_snd (R := R)
          hA hσ n (ha.trans haτ₁.le) hτ₁b hbt (by rw [hrest_eq]; exact hlen)
      exact ⟨(Icc_union_Icc_eq_Icc haτ₁.le hτ₁b) ▸
          (hmeas_l.add_measure hmeas_r).mono_measure (Measure.restrict_union_le _ _),
        max (max M₁ 0) M₂, le_max_of_le_right hM₂_nn, fun τ hτ ↦ (le_total τ τ₁).elim (fun hle ↦ by
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact (hbound_r τ ⟨le_rfl, hτ₁b⟩).trans (le_max_right _ M₂)
            · have hτe := heq_l ⟨hτ.1, hlt⟩
              have hle' : ‖L (continuousPropagator A τ₁ τ)‖ ≤ M₁ := hM₁ _ ⟨τ, ⟨hτ.1, hle⟩, hτe⟩
              dsimp only at hτe; rw [hτe]
              exact (hle'.trans (le_max_left M₁ 0)).trans (le_max_left _ _))
          (fun hge ↦ (hbound_r τ ⟨hge, hτ.2⟩).trans (le_max_right _ M₂))⟩
private lemma integrableOn_impulsivePropagator_apply {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    {v : ℝ → E} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hv : IntegrableOn v (Icc s t)) :
    IntegrableOn (fun τ ↦ impulsivePropagator A R σ t τ (v τ)) (Icc s t) := by
  obtain ⟨hmeas_Φ, M, _, hbound_Φ⟩ := aestronglyMeasurable_and_bounded_impulsivePropagator_snd
    hA hσ (impulsesIn σ s t).length hs hst le_rfl rfl
  refine (hv.norm.const_mul M).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hmeas_Φ.prodMk hv.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact ((impulsivePropagator A R σ t τ).le_opNorm (v τ)).trans
    (mul_le_mul_of_nonneg_right (hbound_Φ τ hτ) (norm_nonneg _))
private lemma eq_continuousVoC_of_disjoint {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} {v w x : ℝ → E}
    {t₀ s t : ℝ} {T_x : WithTop ℝ} {x₀ : E} (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    (hv : IntegrableOn v (Icc s t))
    (hx : IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ + v t) (fun t ξ ↦ R t ξ + w t) t₀ T_x x₀ x)
    (hts : t₀ ≤ s) (hlt : s < t) (ht : t ∈ IcoTop t₀ T_x) (hdisj : Disjoint (Ioc s t) σ) :
    x t = continuousPropagator A t s (x s) + ∫ τ in s..t, continuousPropagator A t τ (v τ) := by
  obtain ⟨b₁, htb₁, hdisj_r⟩ := hσ.exists_Ioo_disjoint_right t
  let b := match T_x with | ⊤ => b₁ | (T : ℝ) => min b₁ T
  have htb : t < b := by
    cases T_x with
    | top => exact htb₁
    | coe T => exact lt_min htb₁ (WithTop.coe_lt_coe.mp ht.2)
  have hb_le : (b : WithTop ℝ) ≤ T_x := by
    cases T_x with | top => exact le_top | coe T => exact WithTop.coe_le_coe.mpr (min_le_right b₁ T)
  have hdisj_sb : Disjoint (Ioo s b) σ := disjoint_left.mpr fun r hr hrσ ↦ by
    rcases lt_trichotomy r t with hrt | rfl | htr
    · exact disjoint_left.mp hdisj ⟨hr.1, hrt.le⟩ hrσ
    · exact disjoint_left.mp hdisj ⟨hlt, le_rfl⟩ hrσ
    · refine disjoint_left.mp hdisj_r ⟨htr, ?_⟩ hrσ
      cases T_x with | top => exact hr.2 | coe T => exact hr.2.trans_le (min_le_left b₁ T)
  have hac := hx.2.2.2.2.1 s b
    (fun r hr ↦ ⟨hts.trans hr.1, (WithTop.coe_lt_coe.mpr hr.2).trans_le hb_le⟩) hdisj_sb t
      ⟨hlt.le, htb⟩
  have hderiv : ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt x (A r (x r) + v r) r := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_of_ae_restrict_of_subset
      (fun r (hr : r ∈ Ioo s t) ↦ by
        have hr' : s < r ∧ r < t := hr
        exact ⟨⟨hts.trans hr'.1.le, (WithTop.coe_lt_coe.mpr hr'.2).trans ht.2⟩,
          fun hrσ ↦ disjoint_left.mp hdisj ⟨hr'.1, hr'.2.le⟩ hrσ⟩) hx.2.2.2.2.2.2.1
  exact eq_continuousPropagator_add_integral_of_ac hA (hx.1.trans hts) hlt.le hv hac hderiv
private lemma impulsivePropagator_jump_step_voc {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    {v : ℝ → E} {s τ₁ t : ℝ} (x_s : E) (hs : 0 ≤ s) (hsτ₁ : s < τ₁) (hτ₁t : τ₁ ≤ t)
    (hv : IntegrableOn v (Icc s τ₁)) (hdisj : Disjoint (Ioo s τ₁) σ) (hτ₁σ : τ₁ ∈ σ) :
    impulsivePropagator A R σ t τ₁ (R τ₁ (continuousPropagator A τ₁ s x_s +
    ∫ τ in s..τ₁, continuousPropagator A τ₁ τ (v τ))) =
    impulsivePropagator A R σ t s x_s + ∫ τ in s..τ₁, impulsivePropagator A R σ t τ (v τ) := by
  rw [map_add, map_add, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (impulsivePropagator A R σ t τ₁) (R τ₁),
    ← ContinuousLinearMap.comp_apply ((impulsivePropagator A R σ t τ₁).comp (R τ₁))
      (continuousPropagator A τ₁ s), ContinuousLinearMap.comp_assoc,
    ← impulsivePropagator_eq_comp_of_disjoint_Ioo A R hσ hsτ₁ hdisj hτ₁σ,
    impulsivePropagator_comp hA hσ hs hsτ₁.le hτ₁t,
    ← ((impulsivePropagator A R σ t τ₁).comp (R τ₁)).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hsτ₁.le).mpr
        (integrableOn_clm_continuousOn_apply (continuousOn_continuousPropagator_snd hA hs hsτ₁.le)
          hv)), intervalIntegral.integral_of_le hsτ₁.le, intervalIntegral.integral_of_le hsτ₁.le,
    Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  refine congrArg (impulsivePropagator A R σ t s x_s + ·)
    (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ico fun τ hτ ↦ ?_))
  dsimp only; rw [← ContinuousLinearMap.comp_apply,
    ← impulsivePropagator_comp hA hσ (hs.trans hτ.1) hτ.2.le hτ₁t,
    impulsivePropagator_eq_comp_of_disjoint_Ioo A R hσ hτ.2
      (hdisj.mono_left fun _ h ↦ show _ ∈ Ioo s τ₁ from ⟨hτ.1.trans_lt h.1, h.2⟩) hτ₁σ]
  simp only [ContinuousLinearMap.comp_assoc]
private lemma eq_impulsivePropagator_add_integral_add_sum_aux
    {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} {v w x : ℝ → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    (hv : ∀ T ∈ IcoTop t₀ T_x, IntegrableOn v (Icc t₀ T))
    (hx : IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ + v t) (fun t ξ ↦ R t ξ + w t) t₀ T_x x₀ x) :
    ∀ (n : ℕ) {s t : ℝ}, t₀ ≤ s → s ≤ t → t ∈ IcoTop t₀ T_x → (impulsesIn σ s t).length = n →
    x t = impulsivePropagator A R σ t s (x s) + (∫ τ in s..t, impulsivePropagator A R σ t τ (v τ)) +
    ((impulsesIn σ s t).map (fun τ ↦ impulsivePropagator A R σ t τ (w τ))).sum
  | 0, s, t, hts, hst, ht, hlen => by
    have hnil : impulsesIn σ s t = [] := List.eq_nil_of_length_eq_zero hlen
    have hdisj := disjoint_Ioc_of_impulsesIn_nil hσ hnil
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp [impulsivePropagator_self, impulsesIn_eq_nil_of_le σ le_rfl]
    · rw [hnil, List.map_nil, List.sum_nil, add_zero,
        impulsivePropagator_eq_continuousPropagator_of_disjoint A R hdisj,
        eq_continuousVoC_of_disjoint hA hσ ((hv t ht).mono_set (Icc_subset_Icc_left hts))
          hx hts hlt ht hdisj]
      exact congrArg (continuousPropagator A t s (x s) + ·) (intervalIntegral.integral_congr fun τ
        hτ ↦ by rw [impulsivePropagator_eq_continuousPropagator_of_disjoint A R (hdisj.mono_left
          fun _ h ↦ show _ ∈ Ioc s t from ⟨(uIcc_of_le hlt.le ▸ hτ).1.trans_lt h.1, h.2⟩)])
  | n + 1, s, t, hts, hst, ht, hlen => by
    cases hlist : impulsesIn σ s t with
    | nil => rw [hlist, List.length_nil] at hlen; omega
    | cons τ₁ rest =>
      rw [hlist, List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hτ₁σ, hsτ₁, hτ₁t, hdisj_sτ₁, hrest_eq⟩ := impulsesIn_cons_props hσ hlist
      have hτ₁_ico : τ₁ ∈ IcoTop t₀ T_x :=
        ⟨hts.trans hsτ₁.le, (WithTop.coe_le_coe.mpr hτ₁t).trans_lt ht.2⟩
      have hvoc_l : Function.leftLim x τ₁ = continuousPropagator A τ₁ s (x s) +
          ∫ τ in s..τ₁, continuousPropagator A τ₁ τ (v τ) :=
        leftLim_eq_of_continuousOn_of_eqOn_Ioo hsτ₁
        (continuousVoC_is_forwardSol hA (hx.1.trans hts) hsτ₁.le
          ((hv τ₁ hτ₁_ico).mono_set (Icc_subset_Icc_left hts)) (x s)).1 fun r hr ↦ by
        have hr_ico : r ∈ IcoTop t₀ T_x :=
          ⟨hts.trans hr.1.le, (WithTop.coe_lt_coe.mpr hr.2).trans hτ₁_ico.2⟩
        exact eq_continuousVoC_of_disjoint hA hσ
          ((hv r hr_ico).mono_set (Icc_subset_Icc_left hts)) hx hts hr.1 hr_ico
          (hdisj_sτ₁.mono_left fun _ h ↦ show _ ∈ Ioo s τ₁ from ⟨h.1, h.2.trans_lt hr.2⟩)
      have hih := eq_impulsivePropagator_add_integral_add_sum_aux hA hσ hv hx n
        (hts.trans hsτ₁.le) hτ₁t ht (by rw [hrest_eq]; exact hlen)
      rw [hrest_eq] at hih
      have hint_v_st := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
        (integrableOn_impulsivePropagator_apply (R := R) hA hσ (hx.1.trans hts) hst
          ((hv t ht).mono_set (Icc_subset_Icc_left hts)))
      rw [hih, hx.2.2.2.2.2.2.2 τ₁ hτ₁_ico (hts.trans_lt hsτ₁) hτ₁σ, hvoc_l, map_add,
        impulsivePropagator_jump_step_voc hA hσ (x s) (hx.1.trans hts) hsτ₁ hτ₁t
          ((hv τ₁ hτ₁_ico).mono_set (Icc_subset_Icc_left hts)) hdisj_sτ₁ hτ₁σ,
        List.map_cons, List.sum_cons, ← intervalIntegral.integral_add_adjacent_intervals
          (hint_v_st.mono_set (uIcc_subset_left_of_le hsτ₁.le hτ₁t))
          (hint_v_st.mono_set (uIcc_subset_right_of_le hsτ₁.le hτ₁t))]; abel

/-- **Impulsive linear variation-of-constants formula:** for any impulsive solution `x` on `[t₀,
T_x)` to $\dot{x} = A(t)x + v(t)$ ($t \notin \sigma$), $x(t) = R(t)x(t^-) + w(t)$ ($t \in \sigma$)
with $x(t_0) = x_0$, and every $t \in [t_0, T_x)$, $$x(t) = \Phi_{\mathrm{imp}}(t, t_0)x_0 +
\int_{t_0}^t \Phi_{\mathrm{imp}}(t, \tau)v(\tau)\,d\tau + \sum_{\tau \in \sigma \cap (t_0, t]}
\Phi_{\mathrm{imp}}(t, \tau)w(\tau).$$ -/
theorem eq_impulsivePropagator_add_integral_add_sum
    {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} {v w x : ℝ → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    (hv : ∀ T ∈ IcoTop t₀ T_x, IntegrableOn v (Icc t₀ T))
    (hx : IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ + v t) (fun t ξ ↦ R t ξ + w t) t₀ T_x x₀ x)
    {t : ℝ} (ht : t ∈ IcoTop t₀ T_x) : x t = impulsivePropagator A R σ t t₀ x₀ +
      (∫ τ in t₀..t, impulsivePropagator A R σ t τ (v τ)) +
      ((impulsesIn σ t₀ t).map (fun τ ↦ impulsivePropagator A R σ t τ (w τ))).sum := by
  simpa only [hx.2.2.1] using eq_impulsivePropagator_add_integral_add_sum_aux
    hA hσ hv hx (impulsesIn σ t₀ t).length le_rfl ht.1 ht rfl

/-- Homogeneous specialization of `eq_impulsivePropagator_add_integral_add_sum`. -/
theorem impulsivePropagator_apply_eq {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} {t₀ : ℝ}
    {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E} (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    (hx : IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ) (fun t ξ ↦ R t ξ) t₀ T_x x₀ x)
    {t : ℝ} (ht : t ∈ IcoTop t₀ T_x) : x t = impulsivePropagator A R σ t t₀ x₀ := by
  have hx' : IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ + (0 : E)) (fun t ξ ↦ R t ξ + (0 : E))
      t₀ T_x x₀ x := by simpa only [add_zero] using hx
  simpa only [map_zero, intervalIntegral.integral_zero, add_zero, List.map_const',
    List.sum_replicate, smul_zero] using
    eq_impulsivePropagator_add_integral_add_sum hA hσ (fun _ _ ↦ integrableOn_zero) hx' ht

private noncomputable def impulsiveVoC (A R : ℝ → (E →L[ℝ] E)) (σ : Set ℝ)
    (v w : ℝ → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E := impulsivePropagator A R σ t t₀ x₀ +
    (∫ τ in t₀..t, impulsivePropagator A R σ t τ (v τ)) +
    ((impulsesIn σ t₀ t).map (fun τ ↦ impulsivePropagator A R σ t τ (w τ))).sum

private lemma impulsiveVoC_decomp
    {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} {v w : ℝ → E} {t₀ a r : ℝ} {x₀ : E}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    (ht₀ : 0 ≤ t₀) (hta : t₀ ≤ a) (har : a ≤ r) (hv : IntegrableOn v (Icc t₀ r)) :
    impulsiveVoC A R σ v w t₀ x₀ r =
      impulsivePropagator A R σ r a (impulsiveVoC A R σ v w t₀ x₀ a) +
        (∫ τ in a..r, impulsivePropagator A R σ r τ (v τ)) +
        ((impulsesIn σ a r).map (fun τ ↦ impulsivePropagator A R σ r τ (w τ))).sum := by
  let Φ_ra := impulsivePropagator A R σ r a
  have hcomp_le : ∀ τ ∈ Icc t₀ a, impulsivePropagator A R σ r τ =
      Φ_ra.comp (impulsivePropagator A R σ a τ) := fun τ hτ ↦
    (impulsivePropagator_comp hA hσ (ht₀.trans hτ.1) hτ.2 har).symm
  have hint_t₀r := (intervalIntegrable_iff_integrableOn_Icc_of_le (hta.trans har)).mpr
    (integrableOn_impulsivePropagator_apply (R := R) hA hσ ht₀ (hta.trans har) hv)
  dsimp only [impulsiveVoC]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_t₀r.mono_set (uIcc_subset_left_of_le hta har))
      (hint_t₀r.mono_set (uIcc_subset_right_of_le hta har)),
    (impulsivePropagator_comp hA hσ ht₀ hta har).symm,
    show (∫ τ in t₀..a, impulsivePropagator A R σ r τ (v τ)) =
      Φ_ra (∫ τ in t₀..a, impulsivePropagator A R σ a τ (v τ)) by
        rw [← Φ_ra.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le
          hta).mpr (integrableOn_impulsivePropagator_apply (R := R) hA hσ ht₀ hta
          (hv.mono_set (Icc_subset_Icc_right har))))]
        exact intervalIntegral.integral_congr (fun τ hτ ↦ by
          rw [hcomp_le τ (uIcc_of_le hta ▸ hτ)]; rfl),
    show ((impulsesIn σ t₀ r).map (fun τ ↦ impulsivePropagator A R σ r τ (w τ))).sum =
      Φ_ra (((impulsesIn σ t₀ a).map (fun τ ↦ impulsivePropagator A R σ a τ (w τ))).sum) +
        ((impulsesIn σ a r).map (fun τ ↦ impulsivePropagator A R σ r τ (w τ))).sum by
        rw [hσ.impulsesIn_append hta har, List.map_append, List.sum_append, map_list_sum,
          List.map_map]
        exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun τ hτ ↦ by
          have h := (hσ.mem_impulsesIn_iff.mp hτ).2; rw [hcomp_le τ ⟨h.1.le, h.2⟩]; rfl))]
  simp only [ContinuousLinearMap.comp_apply, map_add, Φ_ra]; abel

private lemma impulsiveVoC_eq_continuousVoC_of_disjoint
    {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} {v w : ℝ → E} {t₀ a r : ℝ} {x₀ : E}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    (ht₀ : 0 ≤ t₀) (hta : t₀ ≤ a) (har : a ≤ r)
    (hv : IntegrableOn v (Icc t₀ r)) (hdisj : Disjoint (Ioc a r) σ) :
    impulsiveVoC A R σ v w t₀ x₀ r = continuousPropagator A r a (impulsiveVoC A R σ v w t₀ x₀ a) +
      ∫ τ in a..r, continuousPropagator A r τ (v τ) := by
  rw [impulsiveVoC_decomp hA hσ ht₀ hta har hv, impulsesIn_eq_nil_of_disjoint hdisj,
    List.map_nil, List.sum_nil, add_zero,
    impulsivePropagator_eq_continuousPropagator_of_disjoint A R hdisj]
  refine congrArg (continuousPropagator A r a (impulsiveVoC A R σ v w t₀ x₀ a) + ·) ?_
  exact intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [impulsivePropagator_eq_continuousPropagator_of_disjoint A R
      (hdisj.mono_left fun _ h ↦ show _ ∈ Ioc a r from ⟨(uIcc_of_le har ▸ hτ).1.trans_lt h.1, h.2⟩)]

private lemma impulsiveVoC_piecewise_aux
    {A R : ℝ → (E →L[ℝ] E)} {σ : Set ℝ} {v w : ℝ → E} {t₀ : ℝ} {x₀ : E}
    (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ) (ht₀ : 0 ≤ t₀)
    (hv : ∀ T : ℝ, t₀ ≤ T → IntegrableOn v (Icc t₀ T)) :
    let y := impulsiveVoC A R σ v w t₀ x₀
    ∀ (n : ℕ) {a b : ℝ}, t₀ ≤ a → a ≤ b → (impulsesIn σ a b).length = n →
      AEStronglyMeasurable y (volume.restrict (Icc a b)) ∧ Bornology.IsBounded (y '' Icc a b) ∧
      y b = y a + (∫ τ in a..b, (A τ (y τ) + v τ)) +
        ((impulsesIn σ a b).map
          (fun τ ↦ (R τ (Function.leftLim y τ) + w τ) - Function.leftLim y τ)).sum
  | 0, a, b, hta, hab, hlen => by
    let y := impulsiveVoC A R σ v w t₀ x₀
    have hnil : impulsesIn σ a b = [] := List.eq_nil_of_length_eq_zero hlen
    have hz_all := continuousVoC_is_forwardSol hA (ht₀.trans hta) hab
      ((hv b (hta.trans hab)).mono_set (Icc_subset_Icc_left hta)) (y a)
    have heq : EqOn y (fun r ↦ continuousPropagator A r a (y a) +
        ∫ τ in a..r, continuousPropagator A r τ (v τ)) (Icc a b) := fun r hr ↦
      impulsiveVoC_eq_continuousVoC_of_disjoint hA hσ ht₀ hta hr.1
        ((hv b (hta.trans hab)).mono_set (Icc_subset_Icc_right hr.2))
        ((disjoint_Ioc_of_impulsesIn_nil hσ hnil).mono_left
          fun _ h ↦ show _ ∈ Ioc a b from ⟨h.1, h.2.trans hr.2⟩)
    have hy_cont : ContinuousOn y (Icc a b) := hz_all.1.congr heq
    exact ⟨hy_cont.aestronglyMeasurable measurableSet_Icc,
      isCompact_Icc.image_of_continuousOn hy_cont |>.isBounded, by
      have hb_eq := hz_all.2 b (right_mem_Icc.mpr hab); have hyb := heq (right_mem_Icc.mpr hab)
      dsimp only at hb_eq hyb
      change y b = y a + (∫ τ in a..b, (A τ (y τ) + v τ)) +
        ((impulsesIn σ a b).map
          (fun τ ↦ (R τ (Function.leftLim y τ) + w τ) - Function.leftLim y τ)).sum
      rw [hnil, List.map_nil, List.sum_nil, add_zero, hyb, hb_eq]
      exact congrArg (y a + ·) (intervalIntegral.integral_congr (fun τ hτ ↦ by
        have hτe := heq (uIcc_of_le hab ▸ hτ); dsimp only at hτe; rw [← hτe]))⟩
  | n + 1, a, b, hta, hab, hlen => by
    let y := impulsiveVoC A R σ v w t₀ x₀
    cases hlist : impulsesIn σ a b with
    | nil => rw [hlist, List.length_nil] at hlen; omega
    | cons τ₁ rest =>
      rw [hlist, List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hτ₁σ, haτ₁, hτ₁b, hdisj_aτ₁, hrest_eq⟩ := impulsesIn_cons_props hσ hlist
      have hz_all := continuousVoC_is_forwardSol hA (ht₀.trans hta) haτ₁.le
        ((hv b (hta.trans hab)).mono_set (Icc_subset_Icc hta hτ₁b)) (y a)
      have heq_ico : EqOn y (fun r ↦ continuousPropagator A r a (y a) +
          ∫ τ in a..r, continuousPropagator A r τ (v τ)) (Ico a τ₁) := fun r hr ↦
        impulsiveVoC_eq_continuousVoC_of_disjoint hA hσ ht₀ hta hr.1
          ((hv b (hta.trans hab)).mono_set (Icc_subset_Icc_right (hr.2.le.trans hτ₁b)))
          (hdisj_aτ₁.mono_left fun _ h ↦ show _ ∈ Ioo a τ₁ from ⟨h.1, h.2.trans_lt hr.2⟩)
      obtain ⟨hmeas_l, hbdd_l⟩ := aestronglyMeasurable_and_isBounded_of_eqOn_Ico hz_all.1 heq_ico
      obtain ⟨hmeas_r, hbdd_r, hih⟩ := impulsiveVoC_piecewise_aux hA hσ ht₀ hv n
        (hta.trans haτ₁.le) hτ₁b (by rw [hrest_eq]; exact hlen)
      rw [hrest_eq] at hih; have hunion := (Icc_union_Icc_eq_Icc haτ₁.le hτ₁b).symm
      have hmeas_all : AEStronglyMeasurable y (volume.restrict (Icc a b)) :=
        hunion ▸ (hmeas_l.add_measure hmeas_r).mono_measure (Measure.restrict_union_le _ _)
      have hbdd_all : Bornology.IsBounded (y '' Icc a b) :=
        hunion ▸ (image_union y _ _).symm ▸ hbdd_l.union hbdd_r
      have hll :=
        leftLim_eq_of_continuousOn_of_eqOn_Ioo haτ₁ hz_all.1 fun r hr ↦ heq_ico ⟨hr.1.le, hr.2⟩
      have hy_τ₁ : y τ₁ = R τ₁ (Function.leftLim y τ₁) + w τ₁ := by
        have hstep := impulsivePropagator_jump_step_voc (A := A) (R := R) hA hσ (y a)
          (ht₀.trans hta) haτ₁ le_rfl ((hv b (hta.trans hab)).mono_set (Icc_subset_Icc hta hτ₁b))
          hdisj_aτ₁ hτ₁σ
        rw [impulsivePropagator_self, ContinuousLinearMap.id_apply, ← hll] at hstep; dsimp only [y]
        rw [impulsiveVoC_decomp hA hσ ht₀ hta haτ₁.le ((hv b (hta.trans hab)).mono_set
          (Icc_subset_Icc_right hτ₁b)),
          impulsesIn_eq_singleton_of_disjoint_Ioo hσ haτ₁ hdisj_aτ₁ hτ₁σ, List.map_singleton,
          List.sum_singleton, impulsivePropagator_self, ContinuousLinearMap.id_apply, ← hstep]
      have hll_eq : Function.leftLim y τ₁ = y a + ∫ τ in a..τ₁, (A τ (y τ) + v τ) := by
        have hτ₁_eq := hz_all.2 τ₁ (right_mem_Icc.mpr haτ₁.le); dsimp only at hτ₁_eq
        rw [hll, hτ₁_eq, intervalIntegral.integral_of_le haτ₁.le,
          intervalIntegral.integral_of_le haτ₁.le, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
        exact congrArg (y a + ·) (integral_congr_ae
          (ae_restrict_of_forall_mem measurableSet_Ico fun τ hτ ↦ by dsimp only; rw [heq_ico hτ]))
      have hint_ab := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (integrableOn_clm_apply_add hA
        (ht₀.trans hta) hab hmeas_all hbdd_all ((hv b (hta.trans hab)).mono_set
          (Icc_subset_Icc_left hta)))
      dsimp only [y] at hy_τ₁ ⊢
      exact ⟨hmeas_all, hbdd_all, by
        rw [hih, hy_τ₁, List.map_cons, List.sum_cons, ←
          intervalIntegral.integral_add_adjacent_intervals
          (hint_ab.mono_set (uIcc_subset_left_of_le haτ₁.le hτ₁b))
          (hint_ab.mono_set (uIcc_subset_right_of_le haτ₁.le hτ₁b)), hll_eq]; abel⟩

/-- **Global existence and uniqueness for time-varying linear impulsive systems:** for `0 ≤ t₀`,
locally Carathéodory `A`, impulse set `σ`, locally integrable forcing `v`, arbitrary jump forcing
`w`, and initial value `x₀`, there exists a unique global impulsive solution `x` on `[t₀, ∞)`. -/
theorem existsUnique_global_linearImpulsiveSol {A R : ℝ → (E →L[ℝ] E)}
    {σ : Set ℝ} {v w : ℝ → E} {t₀ : ℝ} (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    (hv : ∀ T : ℝ, t₀ ≤ T → IntegrableOn v (Icc t₀ T)) (ht₀ : 0 ≤ t₀) (x₀ : E) :
    ∃ x : ℝ → E, IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ + v t) (fun t ξ ↦ R t ξ + w t) t₀ ⊤ x₀ x ∧
    ∀ y : ℝ → E, IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ + v t) (fun t ξ ↦ R t ξ + w t) t₀ ⊤ x₀ y →
    EqOn y x (Ici t₀) := by
  let x := impulsiveVoC A R σ v w t₀ x₀
  have hx₀ : x t₀ = x₀ := by simp [x, impulsiveVoC, impulsivePropagator_self,
    impulsesIn_eq_nil_of_le σ le_rfl]
  have hint : ∀ T ∈ IcoTop t₀ ⊤, IntegrableOn (fun s ↦ A s (x s) + v s) (Icc t₀ T) := fun T hT ↦ by
    obtain ⟨hmeas_x, hbdd_x, _⟩ := impulsiveVoC_piecewise_aux (R := R) (w := w) (x₀ := x₀)
      hA hσ ht₀ hv (impulsesIn σ t₀ T).length le_rfl hT.1 rfl
    exact integrableOn_clm_apply_add hA ht₀ hT.1 hmeas_x hbdd_x (hv T hT.1)
  refine ⟨x, (isImpulsiveSolOn_iff_piecewise_integral (F := fun t ξ ↦ A t ξ + v t)
    (G := fun t ξ ↦ R t ξ + w t) hσ hint).mpr ⟨ht₀, WithTop.coe_lt_top t₀, fun t ht ↦ ?_⟩,
    fun y hy t ht ↦ eq_impulsivePropagator_add_integral_add_sum hA hσ
      (fun T hT ↦ hv T hT.1) hy (by rw [icoTop_top]; exact ht)⟩
  have hpiece : x t = x t₀ + (∫ τ in t₀..t, (A τ (x τ) + v τ)) +
      ((impulsesIn σ t₀ t).map
        (fun τ ↦ (R τ (Function.leftLim x τ) + w τ) - Function.leftLim x τ)).sum :=
    (impulsiveVoC_piecewise_aux (R := R) (w := w) (x₀ := x₀)
      hA hσ ht₀ hv (impulsesIn σ t₀ t).length le_rfl ht.1 rfl).2.2
  rwa [hx₀] at hpiece

/-- For `0 ≤ t₀` and `x₀ : E`, `t ↦ impulsivePropagator A R σ t t₀ x₀` is a global zero-input
impulsive solution on `[t₀, ∞)`. -/
theorem isImpulsiveSolOn_impulsivePropagator {A R : ℝ → (E →L[ℝ] E)}
    {σ : Set ℝ} (hA : IsLocallyCaratheodoryCLM A) (hσ : IsImpulseSet σ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : E) :
    IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ) (fun t ξ ↦ R t ξ) t₀ ⊤ x₀
    (fun t ↦ impulsivePropagator A R σ t t₀ x₀) := by
  obtain ⟨x, hx_sol, _⟩ := existsUnique_global_linearImpulsiveSol (R := R) (v := fun _ ↦ 0)
    (w := fun _ ↦ 0) hA hσ (fun _ _ ↦ integrableOn_zero) ht₀ x₀
  have hx_hom : IsImpulsiveSolOn σ (fun t ξ ↦ A t ξ) (fun t ξ ↦ R t ξ) t₀ ⊤ x₀ x := by
    simpa only [add_zero] using hx_sol
  exact hx_hom.congr_right fun t ht ↦ impulsivePropagator_apply_eq hA hσ hx_hom ht
end ImpulsivePropagator

section LinearImpulsiveStability
/-- A family of time-varying linear impulsive systems $\dot{x} = A_\nu(t)x$ ($t \notin
\sigma_\nu$), $x(t) = R_\nu(t)x(t^-)$ ($t \in \sigma_\nu$) on a normed space `E`, indexed by `ν :
Λ`. -/
@[ext]
structure LinearImpulsiveFamily (Λ : Type*) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
/-- Continuous-time linear dynamics family $A_\nu : \mathbb{R} \to (E \toL[\mathbb{R}] E)$. -/
  A : Λ → ℝ → (E →L[ℝ] E)
/-- Impulsive reset family $R_\nu : \mathbb{R} \to (E \toL[\mathbb{R}] E)$. -/
  R : Λ → ℝ → (E →L[ℝ] E)
/-- Impulse-time set family $\sigma_\nu \subseteq \mathbb{R}$. -/
  σ : Λ → Set ℝ
namespace LinearImpulsiveFamily
section Predicates
variable {Λ : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Strong zero-input uniform asymptotic stability (`0`-UAS)** in `t - t₀ + N_ν(t₀, t)`. -/
@[expose] def IsStrongZeroUAS (F : LinearImpulsiveFamily Λ E) : Prop :=
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ → ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ < ε) ∧
  (∃ δ₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ₀ →
    ∀ T_x x, IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, T ≤ t - t₀ + (jumpCount (F.σ ν) t₀ t : ℝ) → ‖x t‖ < ε)
@[grind =]
theorem isStrongZeroUAS_iff {F : LinearImpulsiveFamily Λ E} : IsStrongZeroUAS F ↔
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ → ∀ T_x x,
      IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ < ε) ∧
    (∃ δ₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ₀ →
      ∀ T_x x, IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, T ≤ t - t₀ + (jumpCount (F.σ ν) t₀ t : ℝ) → ‖x t‖ < ε) := Iff.rfl

/-- **Strong zero-input global uniform asymptotic stability (`0`-GUAS)** in `t - t₀ + N_ν(t₀, t)`.
-/
@[expose] def IsStrongZeroGUAS (F : LinearImpulsiveFamily Λ E) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
    ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ β ‖x₀‖ (t - t₀ + (jumpCount (F.σ ν) t₀ t : ℝ))
@[grind =]
theorem isStrongZeroGUAS_iff {F : LinearImpulsiveFamily Λ E} : IsStrongZeroGUAS F ↔
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
      IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ β ‖x₀‖ (t - t₀ + (jumpCount (F.σ ν) t₀ t : ℝ)) := Iff.rfl

/-- **Strong zero-input global uniform exponential stability (`0`-GUES)** in
`t - t₀ + N_ν(t₀, t)`. -/
@[expose] def IsStrongZeroGUES (F : LinearImpulsiveFamily Λ E) : Prop :=
  ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
    ∀ t ∈ IcoTop t₀ T_x,
      ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-lam * (t - t₀ + (jumpCount (F.σ ν) t₀ t : ℝ)))
@[grind =]
theorem isStrongZeroGUES_iff {F : LinearImpulsiveFamily Λ E} : IsStrongZeroGUES F ↔
    ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
      IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x,
        ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-lam * (t - t₀ + (jumpCount (F.σ ν) t₀ t : ℝ))) := Iff.rfl

/-- **Strong exponential propagator decay:** `‖Φ_imp(t, s)‖ ≤ K * exp(-λ * (t - s + N_ν(s, t)))`. -/
@[expose] def HasStrongPropagatorDecay (F : LinearImpulsiveFamily Λ E) : Prop :=
  ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤
      K * Real.exp (-lam * (t - s + (jumpCount (F.σ ν) s t : ℝ)))
@[grind =]
theorem hasStrongPropagatorDecay_iff {F : LinearImpulsiveFamily Λ E} :
    HasStrongPropagatorDecay F ↔ ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∀ ν : Λ, ∀ s t : ℝ,
      0 ≤ s → s ≤ t → ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤
        K * Real.exp (-lam * (t - s + (jumpCount (F.σ ν) s t : ℝ))) := Iff.rfl

/-- **Weak zero-input uniform asymptotic stability (`0`-UAS)** in elapsed time `t - t₀`. -/
@[expose] def IsWeakZeroUAS (F : LinearImpulsiveFamily Λ E) : Prop :=
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ → ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ < ε) ∧
  (∃ δ₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ₀ →
    ∀ T_x x, IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, T ≤ t - t₀ → ‖x t‖ < ε)
@[grind =]
theorem isWeakZeroUAS_iff {F : LinearImpulsiveFamily Λ E} : IsWeakZeroUAS F ↔
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ → ∀ T_x x,
      IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ < ε) ∧
    (∃ δ₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ₀ →
      ∀ T_x x, IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, T ≤ t - t₀ → ‖x t‖ < ε) := Iff.rfl

/-- **Weak zero-input global uniform asymptotic stability (`0`-GUAS)** in elapsed time `t - t₀`. -/
@[expose] def IsWeakZeroGUAS (F : LinearImpulsiveFamily Λ E) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
    ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ β ‖x₀‖ (t - t₀)
@[grind =]
theorem isWeakZeroGUAS_iff {F : LinearImpulsiveFamily Λ E} : IsWeakZeroGUAS F ↔
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
      IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ β ‖x₀‖ (t - t₀) := Iff.rfl

/-- **Weak zero-input global uniform exponential stability (`0`-GUES)** in elapsed time `t - t₀`. -/
@[expose] def IsWeakZeroGUES (F : LinearImpulsiveFamily Λ E) : Prop :=
  ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
    ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-lam * (t - t₀))
@[grind =]
theorem isWeakZeroGUES_iff {F : LinearImpulsiveFamily Λ E} : IsWeakZeroGUES F ↔
    ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
      IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-lam * (t - t₀)) := Iff.rfl

/-- **Weak exponential propagator decay:** `‖Φ_imp(t, s)‖ ≤ K * exp(-λ * (t - s))`. -/
@[expose] def HasWeakPropagatorDecay (F : LinearImpulsiveFamily Λ E) : Prop :=
  ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤ K * Real.exp (-lam * (t - s))
@[grind =]
theorem hasWeakPropagatorDecay_iff {F : LinearImpulsiveFamily Λ E} :
    HasWeakPropagatorDecay F ↔ ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤ K * Real.exp (-lam * (t - s)) := Iff.rfl
end Predicates

section Equivalences
variable {Λ : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
private def HasPropagatorDecayWith (F : LinearImpulsiveFamily Λ E) (τ : Λ → ℝ → ℝ → ℝ) : Prop :=
  ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤ K * Real.exp (-lam * τ ν s t)
private def IsZeroGUESWith (F : LinearImpulsiveFamily Λ E) (τ : Λ → ℝ → ℝ → ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
    ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ K * ‖x₀‖ * Real.exp (-lam * τ ν t₀ t)
private def IsZeroGUASWith (F : LinearImpulsiveFamily Λ E) (τ : Λ → ℝ → ℝ → ℝ) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
    ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ ≤ β ‖x₀‖ (τ ν t₀ t)
private def IsZeroUASWith (F : LinearImpulsiveFamily Λ E) (τ : Λ → ℝ → ℝ → ℝ) : Prop :=
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ → ∀ T_x x,
    IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, ‖x t‖ < ε) ∧
  (∃ δ₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ ν t₀, 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ < δ₀ →
    ∀ T_x x, IsImpulsiveSolOn (F.σ ν) (fun t ξ ↦ F.A ν t ξ) (fun t ξ ↦ F.R ν t ξ) t₀ T_x x₀ x →
      ∀ t ∈ IcoTop t₀ T_x, T ≤ τ ν t₀ t → ‖x t‖ < ε)
private lemma hasPropagatorDecayWith_imp_isZeroGUESWith {F : LinearImpulsiveFamily Λ E}
    {τ : Λ → ℝ → ℝ → ℝ} (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν))
    (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) : HasPropagatorDecayWith F τ → IsZeroGUESWith F τ
  | ⟨K, hK, lam, hlam, hbound⟩ =>
    ⟨K, zero_lt_one.trans_le hK, lam, hlam, fun ν t₀ ht₀ x₀ T_x x hx t ht ↦ by
      rw [impulsivePropagator_apply_eq (hA ν) (hσ ν) hx ht]
      exact ((impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t t₀).le_opNorm x₀).trans
        ((mul_le_mul_of_nonneg_right (hbound ν t₀ t ht₀ ht.1) (norm_nonneg x₀)).trans_eq (by ring))⟩
omit [CompleteSpace E] in
private lemma isZeroGUESWith_imp_isZeroGUASWith {F : LinearImpulsiveFamily Λ E}
    {τ : Λ → ℝ → ℝ → ℝ} : IsZeroGUESWith F τ → IsZeroGUASWith F τ
  | ⟨K, hK, lam, hlam, hbound⟩ =>
    ⟨fun r d ↦ K * r * Real.exp (-lam * d), ODE.isClassKL_mul_exp hK hlam, hbound⟩
omit [CompleteSpace E] in
private lemma isZeroGUASWith_imp_isZeroUASWith {F : LinearImpulsiveFamily Λ E}
    {τ : Λ → ℝ → ℝ → ℝ} (hτ_nn : ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 ≤ τ ν s t) :
    IsZeroGUASWith F τ → IsZeroUASWith F τ
  | ⟨β, hβ, hbound⟩ => ⟨fun ε hε ↦ by
      obtain ⟨δ, hδ, hβ_lt⟩ := (hβ.1 0 le_rfl).exists_pos_forall_lt hε
      exact ⟨δ, hδ, fun ν t₀ ht₀ x₀ hx₀ T_x x hx t ht ↦ ((hbound ν t₀ ht₀ x₀ T_x x hx t ht).trans
        ((hβ.2 ‖x₀‖ (norm_nonneg x₀)).1 le_rfl (hτ_nn ν t₀ t ht₀ ht.1)
          (hτ_nn ν t₀ t ht₀ ht.1))).trans_lt (hβ_lt ‖x₀‖ ⟨norm_nonneg x₀, hx₀⟩)⟩,
    ⟨1, zero_lt_one, fun ε hε ↦ by
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((hβ.2 1 zero_le_one).2 (Iio_mem_nhds hε))
      exact ⟨max T₀ 0, le_max_right T₀ 0, fun ν t₀ ht₀ x₀ hx₀ T_x x hx t ht hT_le ↦
        ((hbound ν t₀ ht₀ x₀ T_x x hx t ht).trans ((hβ.1 (τ ν t₀ t)
          (hτ_nn ν t₀ t ht₀ ht.1)).monotoneOn (norm_nonneg x₀) zero_le_one hx₀.le)).trans_lt
          (hT₀ (τ ν t₀ t) ((le_max_left T₀ 0).trans hT_le))⟩⟩⟩
omit [CompleteSpace E] in
private lemma opNorm_le_of_ball_bound {Φ : E →L[ℝ] E} {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) (hball : ∀ x₀ : E, ‖x₀‖ < δ → ‖Φ x₀‖ < B) : ‖Φ‖ ≤ 2 * B / δ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : ‖Φ ((δ / (2 * ‖x‖)) • x)‖ ≤ B := (hball _ (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hx_pos.ne']; linarith)).le
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ‖x‖ / δ)
    have : δ / (2 * ‖x‖) * ‖Φ x‖ * (2 * ‖x‖ / δ) = ‖Φ x‖ := by field_simp [hx_pos.ne', hδ.ne']
    linarith [show B * (2 * ‖x‖ / δ) = 2 * B / δ * ‖x‖ by ring]
private lemma isZeroUASWith_imp_hasPropagatorDecayWith {F : LinearImpulsiveFamily Λ E}
    {τ : Λ → ℝ → ℝ → ℝ} (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν))
    (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) (hτ_nn : ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 ≤ τ ν s t)
    (hτ_add : ∀ ν : Λ, ∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → τ ν s u + τ ν u t = τ ν s t)
    (hτ_step : ∀ ν : Λ, ∀ s t T₁ : ℝ, 0 ≤ s → s ≤ t → 1 ≤ T₁ → T₁ + 1 ≤ τ ν s t →
      ∃ u ∈ Icc s t, T₁ ≤ τ ν s u ∧ τ ν s u ≤ T₁ + 1)
    (huas : IsZeroUASWith F τ) : HasPropagatorDecayWith F τ := by
  obtain ⟨δ₁, hδ₁, hstab⟩ := huas.1 1 zero_lt_one
  let M : ℝ := max (2 / δ₁) 1; have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ 1)
  have hbound_all : ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤ M := fun ν s t hs hst ↦
    (opNorm_le_of_ball_bound hδ₁ zero_le_one fun x₀ hx₀ ↦
      hstab ν s hs x₀ hx₀ ⊤ _ (isImpulsiveSolOn_impulsivePropagator (hA ν) (hσ ν) hs x₀) t
        (by rw [icoTop_top]; exact hst)).trans
      (by simpa only [mul_one] using le_max_left (2 / δ₁) 1)
  obtain ⟨δ₀, hδ₀, hattr⟩ := huas.2; obtain ⟨T, _, hT_bound⟩ := hattr (δ₀ / 4) (by linarith)
  let T₁ : ℝ := max T 1; let P : ℝ := T₁ + 1
  have hP_pos : 0 < P := by dsimp [P, T₁]; linarith [le_max_right T 1]
  have hbound_half : ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → T₁ ≤ τ ν s t →
      ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤ 1 / 2 := fun ν s t hs hst hτ ↦
    (opNorm_le_of_ball_bound hδ₀ (by linarith) fun x₀ hx₀ ↦
      hT_bound ν s hs x₀ hx₀ ⊤ _ (isImpulsiveSolOn_impulsivePropagator (hA ν) (hσ ν) hs x₀) t
        (by rw [icoTop_top]; exact hst) ((le_max_left T 1).trans hτ)).trans_eq
      (by field_simp [hδ₀.ne']; ring)
  have hind : ∀ (k : ℕ) (ν : Λ) (s t : ℝ), 0 ≤ s → s ≤ t → (k : ℝ) * P ≤ τ ν s t →
      ‖impulsivePropagator (F.A ν) (F.R ν) (F.σ ν) t s‖ ≤ M * (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero =>
      exact fun ν s t hs hst _ ↦ by simpa only [pow_zero, mul_one] using hbound_all ν s t hs hst
    | succ k ih =>
      intro ν s t hs hst hτ_ge
      have hcast : ((k + 1 : ℕ) : ℝ) * P = P + (k : ℝ) * P := by push_cast; ring
      have hk_nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hP_pos.le
      obtain ⟨u, hu, hsu_ge, _⟩ := hτ_step ν s t T₁ hs hst (le_max_right T 1)
        (by dsimp [P] at hcast ⊢; linarith)
      have hut_ge : (k : ℝ) * P ≤ τ ν u t := by
        have hadd := hτ_add ν s u t hs hu.1 hu.2; dsimp [P] at hcast ⊢; linarith
      rw [← impulsivePropagator_comp (hA ν) (hσ ν) hs hu.1 hu.2]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        (ih ν u t (hs.trans hu.1) hu.2 hut_ge) (hbound_half ν s u hs hu.1 hsu_ge)
        (norm_nonneg _) (mul_nonneg hM_pos.le (by positivity))).trans_eq (by rw [pow_succ]; ring))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max (2 * M) 1, le_max_right _ 1, Real.log 2 / P, div_pos hlog2 hP_pos,
    fun ν s t hs hst ↦ ?_⟩
  let k : ℕ := ⌊τ ν s t / P⌋₊
  have hk_le := (le_div_iff₀ hP_pos).mp (Nat.floor_le (div_nonneg (hτ_nn ν s t hs hst) hP_pos.le))
  have hk_gt : τ ν s t / P - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one (τ ν s t / P)]
  have hexp_le : (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-(Real.log 2 / P) * τ ν s t) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div], ← Real.exp_nat_mul]
    have hmul := mul_le_mul_of_nonneg_right hk_gt.le hlog2.le
    have hlam : (Real.log 2 / P) * τ ν s t = (τ ν s t / P) * Real.log 2 := by ring
    have hle : (k : ℝ) * -Real.log 2 ≤ Real.log 2 + -(Real.log 2 / P) * τ ν s t := by linarith
    exact (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_add, Real.exp_log zero_lt_two])
  exact (hind k ν s t hs hst hk_le).trans ((mul_le_mul_of_nonneg_left hexp_le hM_pos.le).trans
    ((by ring : M * (2 * Real.exp _) = (2 * M) * Real.exp _).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left (2 * M) 1) (Real.exp_pos _).le)))
private lemma strong_time_step_crossing {σ : Set ℝ} (hσ : IsImpulseSet σ)
    {s t T₁ : ℝ} (hst : s ≤ t) (hT₁ : 1 ≤ T₁) (hstep : T₁ + 1 ≤ t - s + (jumpCount σ s t : ℝ)) :
    ∃ u ∈ Icc s t, T₁ ≤ u - s + (jumpCount σ s u : ℝ) ∧ u - s + (jumpCount σ s u : ℝ) ≤ T₁ + 1 := by
  let τ : ℝ → ℝ := fun u ↦ u - s + (jumpCount σ s u : ℝ)
  let S : Set ℝ := {u ∈ Icc s t | T₁ ≤ τ u}
  have hS_ne : S.Nonempty := ⟨t, ⟨hst, le_rfl⟩, by dsimp [τ]; linarith⟩
  have hS_bdd : BddBelow S := ⟨s, fun _ hu ↦ hu.1.1⟩; let u₁ : ℝ := sInf S
  have hsu₁ : s ≤ u₁ := le_csInf hS_ne fun _ hu ↦ hu.1.1
  have hu₁t : u₁ ≤ t := csInf_le hS_bdd ⟨⟨hst, le_rfl⟩, by dsimp [τ]; linarith⟩
  have hτ_ge : T₁ ≤ τ u₁ := by
    by_cases heq : u₁ = t
    · rw [heq]; dsimp [τ]; linarith
    · have hlt_t : u₁ < t := lt_of_le_of_ne hu₁t heq
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨b, hu₁b, hb_sub⟩ :=
        mem_nhdsGT_iff_exists_Ioo_subset.mp (hσ.eventually_jumpCount_eq_right s u₁)
      obtain ⟨u, huS, hub'⟩ := exists_lt_of_csInf_lt hS_ne
        (lt_min hu₁b (lt_min hlt_t (lt_add_of_pos_right u₁ hη)))
      have hu_eta : u < u₁ + η := hub'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      by_cases heq_u : u = u₁
      · rw [← heq_u]; exact huS.2.trans (le_add_of_nonneg_right hη.le)
      · have hlt_u : u₁ < u := lt_of_le_of_ne (csInf_le hS_bdd huS) (Ne.symm heq_u)
        have hcnt := hb_sub ⟨hlt_u, hub'.trans_le (min_le_left _ _)⟩
        have h1 : T₁ ≤ u - s + (jumpCount σ s u : ℝ) := huS.2; rw [hcnt] at h1
        change T₁ ≤ u₁ - s + (jumpCount σ s u₁ : ℝ) + η; linarith
  have hsu₁_lt : s < u₁ := lt_of_le_of_ne hsu₁ fun heq ↦ by
    rw [← heq] at hτ_ge; dsimp [τ] at hτ_ge
    rw [jumpCount_eq_zero_of_le σ le_rfl] at hτ_ge; simp at hτ_ge; linarith
  refine ⟨u₁, ⟨hsu₁, hu₁t⟩, hτ_ge, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  obtain ⟨a, hau₁, hdisj⟩ := hσ.exists_Ioo_disjoint_left u₁
  let r := max ((max s a + u₁) / 2) (u₁ - η)
  have hmax_lt : max s a < u₁ := max_lt hsu₁_lt hau₁
  have hru₁ : r < u₁ := max_lt (by linarith) (by linarith)
  have hsr : s ≤ r :=
    (le_max_left s a).trans ((by linarith : max s a ≤ (max s a + u₁) / 2).trans (le_max_left _ _))
  have har : a < r := (le_max_right s a).trans_lt
    ((by linarith : max s a < (max s a + u₁) / 2).trans_le (le_max_left _ _))
  have hτr_lt : τ r < T₁ := by
    by_contra! hge; exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hsr, hru₁.le.trans hu₁t⟩, hge⟩) hru₁
  have hcnt_le : (jumpCount σ r u₁ : ℝ) ≤ 1 := by
    exact_mod_cast (by
      rw [jumpCount_def]
      exact (ncard_le_ncard (s := σ ∩ Ioc r u₁) (t := {u₁})
        (fun x ⟨hxσ, hxr, hxu₁⟩ ↦ (eq_or_lt_of_le hxu₁).resolve_right fun hlt ↦
          disjoint_left.mp hdisj ⟨har.trans hxr, hlt⟩ hxσ)
        (finite_singleton u₁)).trans_eq (ncard_singleton u₁) : jumpCount σ r u₁ ≤ 1)
  have hcnt_cast : (jumpCount σ s u₁ : ℝ) ≤ (jumpCount σ s r : ℝ) + 1 := by
    rw [← hσ.jumpCount_add hsr hru₁.le]; push_cast; linarith
  have hu₁r_le : u₁ - r ≤ η := by have : u₁ - η ≤ r := le_max_right _ _; linarith
  dsimp [τ] at hτr_lt ⊢; linarith
private lemma four_way_equiv_with {F : LinearImpulsiveFamily Λ E} {τ : Λ → ℝ → ℝ → ℝ}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν))
    (hτ_nn : ∀ ν : Λ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 ≤ τ ν s t)
    (hτ_add : ∀ ν : Λ, ∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → τ ν s u + τ ν u t = τ ν s t)
    (hτ_step : ∀ ν : Λ, ∀ s t T₁ : ℝ, 0 ≤ s → s ≤ t → 1 ≤ T₁ → T₁ + 1 ≤ τ ν s t →
      ∃ u ∈ Icc s t, T₁ ≤ τ ν s u ∧ τ ν s u ≤ T₁ + 1) :
    (IsZeroUASWith F τ ↔ HasPropagatorDecayWith F τ) ∧
    (IsZeroGUASWith F τ ↔ HasPropagatorDecayWith F τ) ∧
    (IsZeroGUESWith F τ ↔ HasPropagatorDecayWith F τ) := by
  have huas_dec : IsZeroUASWith F τ ↔ HasPropagatorDecayWith F τ :=
    ⟨isZeroUASWith_imp_hasPropagatorDecayWith hA hσ hτ_nn hτ_add hτ_step,
      fun h ↦ isZeroGUASWith_imp_isZeroUASWith hτ_nn
        (isZeroGUESWith_imp_isZeroGUASWith (hasPropagatorDecayWith_imp_isZeroGUESWith hA hσ h))⟩
  have hguas_dec : IsZeroGUASWith F τ ↔ HasPropagatorDecayWith F τ :=
    ⟨fun h ↦ huas_dec.mp (isZeroGUASWith_imp_isZeroUASWith hτ_nn h),
      fun h ↦ isZeroGUESWith_imp_isZeroGUASWith (hasPropagatorDecayWith_imp_isZeroGUESWith hA hσ h)⟩
  exact ⟨huas_dec, hguas_dec, ⟨fun h ↦ hguas_dec.mp (isZeroGUESWith_imp_isZeroGUASWith h),
      hasPropagatorDecayWith_imp_isZeroGUESWith hA hσ⟩⟩
private lemma strong_four_way_equiv {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    (F.IsStrongZeroUAS ↔ F.HasStrongPropagatorDecay) ∧
    (F.IsStrongZeroGUAS ↔ F.HasStrongPropagatorDecay) ∧
    (F.IsStrongZeroGUES ↔ F.HasStrongPropagatorDecay) := four_way_equiv_with hA hσ
    (fun ν s t _ hst ↦ by linarith [Nat.cast_nonneg (α := ℝ) (jumpCount (F.σ ν) s t)])
    (fun ν s u t _ hsu hut ↦ by rw [← (hσ ν).jumpCount_add hsu hut]; push_cast; ring)
    (fun ν s t T₁ _ hst hT₁ hstep ↦ strong_time_step_crossing (hσ ν) hst hT₁ hstep)
private lemma weak_four_way_equiv {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    (F.IsWeakZeroUAS ↔ F.HasWeakPropagatorDecay) ∧ (F.IsWeakZeroGUAS ↔ F.HasWeakPropagatorDecay) ∧
    (F.IsWeakZeroGUES ↔ F.HasWeakPropagatorDecay) :=
  four_way_equiv_with hA hσ (fun _ s t _ hst ↦ sub_nonneg.mpr hst) (fun _ s u t _ _ _ ↦ by ring)
    (fun _ s t T₁ _ _ hT₁ hstep ↦ ⟨s + T₁, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
/-- **Strong 4-way equivalence (`0`-UAS $\iff$ strong propagator decay)** on `[t₀, ∞)`. -/
theorem isStrongZeroUAS_iff_hasStrongPropagatorDecay {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    F.IsStrongZeroUAS ↔ F.HasStrongPropagatorDecay := (strong_four_way_equiv hA hσ).1
/-- **Strong 4-way equivalence (`0`-GUAS $\iff$ strong propagator decay)** on `[t₀, ∞)`. -/
theorem isStrongZeroGUAS_iff_hasStrongPropagatorDecay {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    F.IsStrongZeroGUAS ↔ F.HasStrongPropagatorDecay := (strong_four_way_equiv hA hσ).2.1
/-- **Strong 4-way equivalence (`0`-GUES $\iff$ strong propagator decay)** on `[t₀, ∞)`. -/
theorem isStrongZeroGUES_iff_hasStrongPropagatorDecay {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    F.IsStrongZeroGUES ↔ F.HasStrongPropagatorDecay := (strong_four_way_equiv hA hσ).2.2
/-- **Weak 4-way equivalence (`0`-UAS $\iff$ weak propagator decay)** on `[t₀, ∞)`. -/
theorem isWeakZeroUAS_iff_hasWeakPropagatorDecay {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    F.IsWeakZeroUAS ↔ F.HasWeakPropagatorDecay := (weak_four_way_equiv hA hσ).1
/-- **Weak 4-way equivalence (`0`-GUAS $\iff$ weak propagator decay)** on `[t₀, ∞)`. -/
theorem isWeakZeroGUAS_iff_hasWeakPropagatorDecay {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    F.IsWeakZeroGUAS ↔ F.HasWeakPropagatorDecay := (weak_four_way_equiv hA hσ).2.1
/-- **Weak 4-way equivalence (`0`-GUES $\iff$ weak propagator decay)** on `[t₀, ∞)`. -/
theorem isWeakZeroGUES_iff_hasWeakPropagatorDecay {F : LinearImpulsiveFamily Λ E}
    (hA : ∀ ν : Λ, IsLocallyCaratheodoryCLM (F.A ν)) (hσ : ∀ ν : Λ, IsImpulseSet (F.σ ν)) :
    F.IsWeakZeroGUES ↔ F.HasWeakPropagatorDecay := (weak_four_way_equiv hA hσ).2.2
end Equivalences
end LinearImpulsiveFamily
end LinearImpulsiveStability

section Witnesses
/-- Constant zero `2 × 2` matrix family induces a locally Carathéodory operator family on
`EuclideanSpace ℝ (Fin 2)` via `Matrix.toEuclideanCLM`. -/
theorem isLocallyCaratheodoryCLM_zero_finTwo :
    IsLocallyCaratheodoryCLM (fun _ : ℝ ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 0) :=
  isLocallyCaratheodoryCLM_toEuclideanCLM
    (fun _ _ _ _ _ _ ↦ aestronglyMeasurable_const) (fun _ _ _ _ _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
private lemma norm_impulsivePropagatorAux_zero_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ (l : List ℝ) {s t : ℝ}, 0 ≤ s → s ≤ t → l.Pairwise (· ≤ ·) → (∀ τ ∈ l, s ≤ τ ∧ τ ≤ t) →
      ‖impulsivePropagatorAux (fun _ : ℝ ↦ (0 : E →L[ℝ] E))
        (fun _ : ℝ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) s l t‖ ≤ (1 / 2 : ℝ) ^ l.length
  | [], s, t, hs, hst, _, _ => by
    rw [impulsivePropagatorAux_nil, List.length_nil, pow_zero]
    exact (norm_continuousPropagator_le (A := fun _ : ℝ ↦ (0 : E →L[ℝ] E))
      (fun _ _ _ _ ↦ ⟨aestronglyMeasurable_const, 0, fun _ _ ↦ by simp⟩) hs hst).trans_eq (by simp)
  | τ :: rest, s, t, hs, _, hl, hmem => by
    have hτ := hmem τ List.mem_cons_self; rw [List.pairwise_cons] at hl
    have hih := norm_impulsivePropagatorAux_zero_half (E := E) rest (hs.trans hτ.1) hτ.2 hl.2
      (fun r hr ↦ ⟨hl.1 r hr, (hmem r (List.mem_cons_of_mem τ hr)).2⟩)
    have hstep : ‖((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).comp
        (continuousPropagator (fun _ : ℝ ↦ (0 : E →L[ℝ] E)) τ s)‖ ≤ 1 / 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      have hprop := norm_continuousPropagator_le (A := fun _ : ℝ ↦ (0 : E →L[ℝ] E))
        (fun _ _ _ _ ↦ ⟨aestronglyMeasurable_const, 0, fun _ _ ↦ by simp⟩) hs hτ.1
      simp only [norm_zero, intervalIntegral.integral_zero, Real.exp_zero] at hprop
      nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E),
        norm_nonneg (continuousPropagator (fun _ : ℝ ↦ (0 : E →L[ℝ] E)) τ s)]
    rw [impulsivePropagatorAux_cons, List.length_cons, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hih hstep (norm_nonneg _) (by positivity))
private lemma sub_le_jumpCount_nat_succ_add_one {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t - s ≤ (jumpCount (Set.range (fun n : ℕ ↦ (n + 1 : ℝ))) s t : ℝ) + 1 := by
  have hcard : ⌊t⌋₊ - ⌊s⌋₊ ≤ jumpCount (Set.range (fun n : ℕ ↦ (n + 1 : ℝ))) s t := by
    rw [jumpCount_def, ← Set.Finite.coe_toFinset (isImpulseSet_nat_succ.finite_inter_Ioc s t),
      ncard_coe_finset]
    simpa only [Finset.card_image_of_injective _
        (fun (a b : ℕ) (h : (a + 1 : ℝ) = (b + 1 : ℝ)) ↦ by exact_mod_cast add_right_cancel h),
      Nat.card_Ico] using Finset.card_le_card (s := (Finset.Ico ⌊s⌋₊ ⌊t⌋₊).image
        (fun n : ℕ ↦ (n + 1 : ℝ))) fun x hx ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Ico] at hn
      exact (isImpulseSet_nat_succ.finite_inter_Ioc s t).mem_toFinset.mpr ⟨⟨n, rfl⟩,
        (Nat.lt_floor_add_one s).trans_le (by exact_mod_cast Nat.succ_le_succ hn.1),
        (by exact_mod_cast hn.2 : (n : ℝ) + 1 ≤ (⌊t⌋₊ : ℝ)).trans (Nat.floor_le (hs.trans hst))⟩
  have hcast : (⌊t⌋₊ : ℝ) - (⌊s⌋₊ : ℝ) ≤
      (jumpCount (Set.range (fun n : ℕ ↦ (n + 1 : ℝ))) s t : ℝ) := by
    simpa [Nat.cast_sub (Nat.floor_mono hst)] using Nat.cast_le (α := ℝ).mpr hcard
  linarith [Nat.floor_le hs, Nat.lt_floor_add_one t]

/-- Concrete non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` with unit-spaced impulses
$\sigma = \{1, 2, 3, \dots\}$, $A(t) = 0$, and $R(t) = \frac{1}{2} I_2$: satisfies
`HasStrongPropagatorDecay`. -/
private theorem hasStrongPropagatorDecay_unit_impulse_witness :
    LinearImpulsiveFamily.HasStrongPropagatorDecay (Λ := Unit) (E := EuclideanSpace ℝ (Fin 2))
      { A := fun _ _ ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 0
        R := fun _ _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
        σ := fun _ ↦ Set.range (fun n : ℕ ↦ (n + 1 : ℝ)) } := by
  let σ₀ : Set ℝ := Set.range (fun n : ℕ ↦ (n + 1 : ℝ))
  refine ⟨2, by norm_num, Real.log 2 / 2, by positivity [Real.log_pos one_lt_two],
    fun _ s t hs hst ↦ ?_⟩
  dsimp only; rw [impulsivePropagator_def, show Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 0 = 0
    from map_zero _]
  have hnorm := norm_impulsivePropagatorAux_zero_half
    (E := EuclideanSpace ℝ (Fin 2)) (impulsesIn σ₀ s t) hs hst
    ((List.isChain_iff_pairwise.mp (isImpulseSet_nat_succ.impulsesIn_chain_lt s t)).imp
      fun h ↦ h.le) (fun τ hτ ↦
      by have h := (isImpulseSet_nat_succ.mem_impulsesIn_iff.mp hτ).2; exact ⟨h.1.le, h.2⟩)
  rw [isImpulseSet_nat_succ.length_impulsesIn s t, show (1 / 2 : ℝ) ^ jumpCount σ₀ s t =
    2 * Real.exp (-((jumpCount σ₀ s t : ℝ) + 1) * Real.log 2) by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div], ← Real.exp_nat_mul]
      nth_rw 2 [← Real.exp_log zero_lt_two]; rw [← Real.exp_add]; congr 1; ring] at hnorm
  refine hnorm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hlog2 := Real.log_pos one_lt_two; have hts := sub_le_jumpCount_nat_succ_add_one hs hst
  have hmul : (Real.log 2 / 2) * (t - s + (jumpCount σ₀ s t : ℝ)) ≤
      (Real.log 2 / 2) * (2 * (jumpCount σ₀ s t : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Concrete non-vacuity benchmark: the impulsively stabilized `Fin 2` linear impulsive system
satisfies `IsStrongZeroUAS` (and hence `IsStrongZeroGUAS` and `IsStrongZeroGUES`). -/
private theorem isStrongZeroUAS_unit_impulse_witness : LinearImpulsiveFamily.IsStrongZeroUAS
      (Λ := Unit) (E := EuclideanSpace ℝ (Fin 2))
      { A := fun _ _ ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 0
        R := fun _ _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
        σ := fun _ ↦ Set.range (fun n : ℕ ↦ (n + 1 : ℝ)) } :=
  (LinearImpulsiveFamily.isStrongZeroUAS_iff_hasStrongPropagatorDecay
    (fun _ ↦ isLocallyCaratheodoryCLM_zero_finTwo)
    (fun _ ↦ isImpulseSet_nat_succ)).mpr hasStrongPropagatorDecay_unit_impulse_witness
end Witnesses
end PaperLib.Dynamics
