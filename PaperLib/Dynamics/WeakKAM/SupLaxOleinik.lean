/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.CauchyComparison

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.Topology.VectorBundle.Smul

/-!
# Supremum Lax–Oleinik Semigroup and Negative-Hamiltonian Cauchy Problem

This module defines the forward/supremum Lax–Oleinik semigroup `Dynamics.manifoldSupLaxOleinik`
for a Lagrangian `L : TangentBundle I M → ℝ`, establishes its exact time-reversal duality with
`Dynamics.manifoldLaxOleinik` for `Dynamics.reverseLagrangian I L`, proves the semigroup property,
deduces existence and uniqueness of evolutive Crandall–Lions viscosity solutions for the
negative-Hamiltonian Cauchy problem `∂_t w - fenchelHamiltonian I L (x, d_x w) = 0`, and
supplies a non-vacuity and sharpness witness on the unit circle.

## Main declarations

- `Dynamics.manifoldSupLaxOleinik`, `Dynamics.manifoldSupLaxOleinik_def`,
  `Dynamics.manifoldSupLaxOleinik_of_nonpos`, `Dynamics.manifoldSupLaxOleinik_zero`,
  `Dynamics.manifoldSupLaxOleinik_of_pos`: supremum Lax–Oleinik semigroup `(T_t^+ f)(x)`.
- `Dynamics.minimalAction_reverseLagrangian`,
  `Dynamics.manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik`,
  `Dynamics.manifoldSupLaxOleinik_add`: time-reversal symmetry of minimal action, duality with
  `manifoldLaxOleinik`, and semigroup property on bounded-above data.
- `Dynamics.isEvolutiveHJSubsolution_manifoldSupLaxOleinik`,
  `Dynamics.isEvolutiveHJSupersolution_manifoldSupLaxOleinik`,
  `Dynamics.isEvolutiveHJSolution_manifoldSupLaxOleinik`,
  `Dynamics.eq_manifoldSupLaxOleinik_of_isEvolutiveHJSolution`: existence and uniqueness of
  evolutive viscosity solutions for `∂_t w - fenchelHamiltonian I L (x, d_x w) = 0`.
- `Dynamics.witness_circle_cauchyProblem`: concrete non-vacuity and sharpness witness on the unit
  circle.
-/

public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

/-! ### Forward / supremum Lax–Oleinik semigroup and time-reversal duality -/

section SupLaxOleinikDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- The **supremum Lax–Oleinik semigroup** `(T_t^+ f)(x)` of a Lagrangian
`L : TangentBundle I M → ℝ`: for `t ≤ 0` it equals `f x`, and for `0 < t` it is the supremum
`sSup {r : ℝ | ∃ y : M, r = f y - minimalAction I L t x y}`. -/
def manifoldSupLaxOleinik (L : TangentBundle I M → ℝ) (t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  if t ≤ 0 then f x else sSup {r : ℝ | ∃ y : M, r = f y - minimalAction I L t x y}

/-- Definitional equality for `Dynamics.manifoldSupLaxOleinik`. -/
lemma manifoldSupLaxOleinik_def (L : TangentBundle I M → ℝ) :
    manifoldSupLaxOleinik I L = fun t f x ↦
      if t ≤ 0 then f x else sSup {r : ℝ | ∃ y : M, r = f y - minimalAction I L t x y} := by
  rfl

/-- For `t ≤ 0`, `manifoldSupLaxOleinik I L t f x` equals `f x`. -/
@[simp, grind =]
lemma manifoldSupLaxOleinik_of_nonpos (L : TangentBundle I M → ℝ) {t : ℝ} (ht : t ≤ 0)
    (f : M → ℝ) (x : M) :
    manifoldSupLaxOleinik I L t f x = f x := by
  simp [manifoldSupLaxOleinik_def, ht]

/-- At `t = 0`, `manifoldSupLaxOleinik I L 0 f x` equals `f x`. -/
lemma manifoldSupLaxOleinik_zero (L : TangentBundle I M → ℝ) (f : M → ℝ) (x : M) :
    manifoldSupLaxOleinik I L 0 f x = f x :=
  manifoldSupLaxOleinik_of_nonpos I L le_rfl f x

/-- For `0 < t`, `manifoldSupLaxOleinik I L t f x` equals the variational supremum over terminal
points `y : M`. -/
lemma manifoldSupLaxOleinik_of_pos (L : TangentBundle I M → ℝ) {t : ℝ} (ht : 0 < t)
    (f : M → ℝ) (x : M) :
    manifoldSupLaxOleinik I L t f x =
      sSup {r : ℝ | ∃ y : M, r = f y - minimalAction I L t x y} := by
  simp [manifoldSupLaxOleinik_def, ht.not_ge]

end SupLaxOleinikDefs

section SupLaxOleinikDuality

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

private lemma curveVelocityLift_comp_sub {γ : ℝ → M} (t s : ℝ) :
    curveVelocityLift I (fun τ ↦ γ (t - τ)) s =
      TotalSpace.mk' E (γ (t - s)) (-curveVelocity I γ (t - s)) := by
  rw [curveVelocityLift_apply]
  refine TotalSpace.ext rfl ?_
  have hback : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ ↦ t - τ) (t - s) :=
    (contDiff_const.sub contDiff_id).contMDiff.mdifferentiableAt one_ne_zero
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t - s)
  · have hd : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    exact heq_of_eq ((TauCeti.Manifold.curveVelocity_comp hd hγ).trans (neg_one_smul ℝ _))
  · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ (t - τ)) s := fun hc ↦ by
      have hc' := hc.comp_of_eq (t - s) hback (sub_sub_cancel t s)
      rw [show (fun τ ↦ γ (t - τ)) ∘ (fun τ ↦ t - τ) = γ by ext τ; simp] at hc'; exact hγ hc'
    have h0 : curveVelocity I (fun τ ↦ γ (t - τ)) s = -curveVelocity I γ (t - s) := by
      rw [curveVelocity_apply, curveVelocity_apply,
        mfderiv_zero_of_not_mdifferentiableAt hγ, mfderiv_zero_of_not_mdifferentiableAt hnot]
      exact (zero_apply _).trans (neg_zero.symm.trans (congrArg Neg.neg (zero_apply _).symm))
    exact heq_of_eq h0

private lemma isActionAdmissibleOn_reverse {L : TangentBundle I M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hγ : IsActionAdmissibleOn I L γ 0 t) :
    IsActionAdmissibleOn I (reverseLagrangian I L) (fun s ↦ γ (t - s)) 0 t := by
  refine ⟨?_, ?_⟩
  · have hmap : MapsTo (fun s : ℝ ↦ (-1 : ℝ) * s + t) (uIcc 0 t) (uIcc 0 t) := fun s hs ↦ by
      rcases le_total 0 t with ht | ht
      · rw [uIcc_of_le ht] at hs ⊢; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · rw [uIcc_of_ge ht] at hs ⊢; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [neg_one_mul, add_comm, sub_eq_add_neg, Function.comp_def] using
      hγ.1.comp_affine (-1) t hmap
  · have hint : IntervalIntegrable (fun s ↦ L (curveVelocityLift I γ (t - s))) volume 0 t := by
      simpa only [sub_zero, sub_self] using (hγ.2.comp_sub_left t).symm
    exact hint.congr fun s _ ↦ by
      simp only [reverseLagrangian_apply, curveVelocityLift_comp_sub, neg_neg]
      rw [← curveVelocityLift_apply]

private lemma curveAction_reverse (L : TangentBundle I M → ℝ) (γ : ℝ → M) (t : ℝ) :
    curveAction I (reverseLagrangian I L) (fun s ↦ γ (t - s)) 0 t = curveAction I L γ 0 t := by
  have heq : (fun s ↦ reverseLagrangian I L (curveVelocityLift I (fun τ ↦ γ (t - τ)) s)) =
      fun s ↦ L (curveVelocityLift I γ (t - s)) := by
    ext s; simp only [reverseLagrangian_apply, curveVelocityLift_comp_sub, neg_neg]
    rw [← curveVelocityLift_apply]
  rw [curveAction_apply, curveAction_apply, heq]
  have hsub := intervalIntegral.integral_comp_sub_left (fun s ↦ L (curveVelocityLift I γ s)) t
    (a := (0 : ℝ)) (b := t)
  simpa only [sub_zero, sub_self] using hsub

/-- **Time-reversal symmetry of the minimal action kernel**:
`minimalAction I (reverseLagrangian I L) t y x = minimalAction I L t x y`. -/
theorem minimalAction_reverseLagrangian (L : TangentBundle I M → ℝ) (t : ℝ) (x y : M) :
    minimalAction I (reverseLagrangian I L) t y x = minimalAction I L t x y := by
  rw [minimalAction_apply, minimalAction_apply]
  congr 1; ext a; constructor
  · rintro ⟨γ, hγ, h0, ht_eq, rfl⟩
    refine ⟨fun s ↦ γ (t - s), ?_, by simp [ht_eq], by simp [h0], ?_⟩
    · have hrev := isActionAdmissibleOn_reverse hγ
      have hrr : reverseLagrangian I (reverseLagrangian I L) = L := by
        ext z; simp only [reverseLagrangian_apply, neg_neg]
      rwa [hrr] at hrev
    · have hact := curveAction_reverse (reverseLagrangian I L) γ t
      have hrr : reverseLagrangian I (reverseLagrangian I L) = L := by
        ext z; simp only [reverseLagrangian_apply, neg_neg]
      exact (hrr ▸ hact).symm
  · rintro ⟨γ, hγ, h0, ht_eq, rfl⟩
    exact ⟨fun s ↦ γ (t - s), isActionAdmissibleOn_reverse hγ, by simp [ht_eq], by simp [h0],
      (curveAction_reverse L γ t).symm⟩

/-- **Duality between supremum and infimum Lax–Oleinik semigroups**:
`manifoldSupLaxOleinik I L t f x = -manifoldLaxOleinik I (reverseLagrangian I L) t (-f) x`. -/
theorem manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik (L : TangentBundle I M → ℝ) (t : ℝ)
    (f : M → ℝ) (x : M) :
    manifoldSupLaxOleinik I L t f x =
      -manifoldLaxOleinik I (reverseLagrangian I L) t (-f) x := by
  rcases le_or_gt t 0 with ht | ht
  · simp [manifoldSupLaxOleinik_of_nonpos I L ht, manifoldLaxOleinik_of_nonpos I _ ht]
  · rw [manifoldSupLaxOleinik_of_pos I L ht, manifoldLaxOleinik_of_pos I _ ht, Real.sInf_def,
      neg_neg]
    congr 1; ext r; simp only [Set.mem_neg, mem_ofPred_eq, Pi.neg_apply,
      minimalAction_reverseLagrangian L t]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, by ring⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by linarith⟩

end SupLaxOleinikDuality

section SupLaxOleinikEvolutive

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma continuous_reverseLagrangian {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) :
    Continuous (reverseLagrangian I L) := by
  have hneg : Continuous (fun z : TangentBundle I M ↦
      (TotalSpace.mk' E z.proj (-z.2) : TangentBundle I M)) := by
    have h1 : (fun z : TangentBundle I M ↦
        (TotalSpace.mk' E z.proj (-z.2) : TangentBundle I M)) =
        fun z ↦ TotalSpace.mk' E z.proj ((-1 : ℝ) • z.2) := by
      ext z; · rfl
      · exact heq_of_eq (neg_one_smul ℝ z.2).symm
    rw [h1]
    exact (continuous_const (y := (-1 : ℝ))).smul_totalSpace continuous_id
  rw [reverseLagrangian_def]
  exact hL_cont.comp hneg

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma isFiberConvexLagrangian_reverseLagrangian {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) :
    IsFiberConvexLagrangian I (reverseLagrangian I L) := fun x ↦ by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h1 := (hL_conv x).2 (mem_univ (-u)) (mem_univ (-v)) ha hb hab
  simpa only [reverseLagrangian_apply, neg_add, smul_neg] using h1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma isFiberSuperlinearLagrangian_reverseLagrangian {L : TangentBundle I M → ℝ}
    (hL_sup : IsFiberSuperlinearLagrangian I L) :
    IsFiberSuperlinearLagrangian I (reverseLagrangian I L) := fun K ↦ by
  obtain ⟨R, hR, htail⟩ := hL_sup K
  refine ⟨R, hR, fun z hz ↦ ?_⟩
  have h1 := htail (TotalSpace.mk' E z.proj (-z.2)) (by simpa [norm_neg] using hz)
  simpa [reverseLagrangian_apply, norm_neg] using h1

/-- **Semigroup law** for the supremum Lax–Oleinik operator on bounded-above functions:
`manifoldSupLaxOleinik I L t (manifoldSupLaxOleinik I L s f) x`
`= manifoldSupLaxOleinik I L (t + s) f x` for all `0 ≤ t` and `0 ≤ s`. -/
theorem manifoldSupLaxOleinik_add {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {f : M → ℝ} (hf : BddAbove (range f)) (x : M) :
    manifoldSupLaxOleinik I L t (manifoldSupLaxOleinik I L s f) x =
      manifoldSupLaxOleinik I L (t + s) f x := by
  have hneg_bdd : BddBelow (range (-f)) := by
    obtain ⟨U, hU⟩ := hf
    exact ⟨-U, by rintro _ ⟨y, rfl⟩; exact neg_le_neg (hU (mem_range_self y))⟩
  have heq_inner : -(manifoldSupLaxOleinik I L s f) =
      manifoldLaxOleinik I (reverseLagrangian I L) s (-f) := by
    ext y; simp [manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik]
  rw [manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik, heq_inner,
    manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik]
  congr 1
  exact manifoldLaxOleinik_add (isFiberConvexLagrangian_reverseLagrangian hL_conv)
    (continuous_reverseLagrangian hL_cont) (isFiberSuperlinearLagrangian_reverseLagrangian hL_sup)
    ht hs hneg_bdd x

/-- **Supremum Lax–Oleinik evolutive viscosity subsolution theorem** for
`∂_t w - fenchelHamiltonian I L (x, d_x w) = 0`. -/
theorem isEvolutiveHJSubsolution_manifoldSupLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f) :
    IsEvolutiveHJSubsolution I (fun z ↦ -fenchelHamiltonian I L z)
      (fun p ↦ manifoldSupLaxOleinik I L p.2 f p.1) := by
  rw [isEvolutiveHJSubsolution_neg_iff, ← fenchelHamiltonian_reverseLagrangian]
  have heq : -(fun p : M × ℝ ↦ manifoldSupLaxOleinik I L p.2 f p.1) =
      fun p ↦ manifoldLaxOleinik I (reverseLagrangian I L) p.2 (-f) p.1 := by
    ext p; simp [manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik]
  rw [heq]
  exact isEvolutiveHJSupersolution_manifoldLaxOleinik
    (isFiberConvexLagrangian_reverseLagrangian hL_conv)
    (continuous_reverseLagrangian hL_cont)
    (isFiberSuperlinearLagrangian_reverseLagrangian hL_sup) hf.neg

/-- **Supremum Lax–Oleinik evolutive viscosity supersolution theorem** for
`∂_t w - fenchelHamiltonian I L (x, d_x w) = 0`. -/
theorem isEvolutiveHJSupersolution_manifoldSupLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f) :
    IsEvolutiveHJSupersolution I (fun z ↦ -fenchelHamiltonian I L z)
      (fun p ↦ manifoldSupLaxOleinik I L p.2 f p.1) := by
  have h1 := isEvolutiveHJSubsolution_manifoldLaxOleinik
    (isFiberConvexLagrangian_reverseLagrangian hL_conv)
    (continuous_reverseLagrangian hL_cont)
    (isFiberSuperlinearLagrangian_reverseLagrangian hL_sup) hf.neg
  rw [isEvolutiveHJSupersolution_iff_neg]
  have heq : -(fun p : M × ℝ ↦ manifoldSupLaxOleinik I L p.2 f p.1) =
      fun p ↦ manifoldLaxOleinik I (reverseLagrangian I L) p.2 (-f) p.1 := by
    ext p; simp [manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik]
  rw [heq]
  refine (IsEvolutiveHJSubsolution.congr ?_ (fun _ _ ↦ rfl)).mp h1
  intro z; rw [fenchelHamiltonian_reverseLagrangian]; simp [reverseHamiltonian_apply]

/-- **Supremum Lax–Oleinik evolutive viscosity solution theorem** for
`∂_t w - fenchelHamiltonian I L (x, d_x w) = 0` on `M × [0, ∞)` with initial datum `f`. -/
theorem isEvolutiveHJSolution_manifoldSupLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f) :
    IsEvolutiveHJSolution I (fun z ↦ -fenchelHamiltonian I L z)
      (fun p ↦ manifoldSupLaxOleinik I L p.2 f p.1) := by
  rw [isEvolutiveHJSolution_neg_iff, ← fenchelHamiltonian_reverseLagrangian]
  have heq : -(fun p : M × ℝ ↦ manifoldSupLaxOleinik I L p.2 f p.1) =
      fun p ↦ manifoldLaxOleinik I (reverseLagrangian I L) p.2 (-f) p.1 := by
    ext p; simp [manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik]
  rw [heq]
  exact isEvolutiveHJSolution_manifoldLaxOleinik
    (isFiberConvexLagrangian_reverseLagrangian hL_conv)
    (continuous_reverseLagrangian hL_cont)
    (isFiberSuperlinearLagrangian_reverseLagrangian hL_sup) hf.neg

/-- **Uniqueness of evolutive viscosity solutions for the negative-Hamiltonian Cauchy problem**:
any continuous evolutive viscosity solution `w` of `∂_t w - fenchelHamiltonian I L (x, d_x w) = 0`
on `M × [0, ∞)` with initial datum `w (·, 0) = f` coincides on `M × [0, ∞)` with
`manifoldSupLaxOleinik I L t f x`. -/
theorem eq_manifoldSupLaxOleinik_of_isEvolutiveHJSolution {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f)
    {w : M × ℝ → ℝ} (hw : IsEvolutiveHJSolution I (fun z ↦ -fenchelHamiltonian I L z) w)
    (hinit : ∀ x : M, w (x, 0) = f x) :
    ∀ x : M, ∀ t : ℝ, 0 ≤ t → w (x, t) = manifoldSupLaxOleinik I L t f x := by
  have hw_neg : IsEvolutiveHJSolution I (fenchelHamiltonian I (reverseLagrangian I L)) (-w) := by
    rw [fenchelHamiltonian_reverseLagrangian]
    exact isEvolutiveHJSolution_neg_iff.mp hw
  have heq := eq_manifoldLaxOleinik_of_isEvolutiveHJSolution
    (isFiberConvexLagrangian_reverseLagrangian hL_conv)
    (continuous_reverseLagrangian hL_cont)
    (isFiberSuperlinearLagrangian_reverseLagrangian hL_sup)
    hf.neg hw_neg (fun x ↦ by simp [hinit x])
  intro x t ht
  rw [manifoldSupLaxOleinik_eq_neg_manifoldLaxOleinik, ← heq x t ht]; simp

end SupLaxOleinikEvolutive

/-! ### Non-vacuity and sharpness witness on the unit circle -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness on the unit circle `S¹ ⊆ ℂ` with kinetic Lagrangian
`L (x, v) = (1 / 2) * ‖v‖ ^ 2`: for the non-constant initial datum `f (z) = z.val.re`, the backward
and supremum Lax–Oleinik functions solve `∂_t w + H = 0` and `∂_t w - H = 0` respectively with
distinct values at `t = 0`, whereas `(z, t) ↦ t` fails to be an evolutive viscosity subsolution of
`∂_t w + H = 0`. -/
theorem witness_circle_cauchyProblem :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M) (f : M → ℝ),
      let L : TangentBundle (𝓡 1) M → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
      Continuous f ∧ (∃ x y : M, f x ≠ f y) ∧
      IsEvolutiveHJSolution (𝓡 1) (fenchelHamiltonian (𝓡 1) L)
        (fun p ↦ manifoldLaxOleinik (𝓡 1) L p.2 f p.1) ∧
      IsEvolutiveHJSolution (𝓡 1) (fun z ↦ -fenchelHamiltonian (𝓡 1) L z)
        (fun p ↦ manifoldSupLaxOleinik (𝓡 1) L p.2 f p.1) ∧
      ¬ IsEvolutiveHJSubsolution (𝓡 1) (fenchelHamiltonian (𝓡 1) L) (fun p ↦ p.2) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (IsConnected.isPreconnected (isConnected_sphere hrank (0 : ℂ) zero_le_one))
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    instContRiem.toIsContinuousRiemannianBundle
  have : IsManifold (𝓡 1) ∞ (Metric.sphere (0 : ℂ) 1) := IsManifold.of_le (n := ⊤) le_top
  let L : TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hL_cont : Continuous L := continuous_const.mul
    ((TauCeti.continuous_norm_bundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x)).pow 2)
  have hL_conv : IsFiberConvexLagrangian (𝓡 1) L :=
    isFiberConvexLagrangian_half_norm_sq (I := 𝓡 1)
  have hL_sup : IsFiberSuperlinearLagrangian (𝓡 1) L :=
    isFiberSuperlinearLagrangian_half_norm_sq (I := 𝓡 1)
  let f : Metric.sphere (0 : ℂ) 1 → ℝ := fun z ↦ z.1.re
  have hf_cont : Continuous f := Complex.continuous_re.comp continuous_subtype_val
  let x₁ : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let x₂ : Metric.sphere (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hf_nontriv : ∃ x y : Metric.sphere (0 : ℂ) 1, f x ≠ f y :=
    ⟨x₁, x₂, fun h ↦ by
      have hre := congrArg Complex.re (show ((1 : ℂ) = (-1 : ℂ)) from by
        have h1 : x₁.1.re = x₂.1.re := h
        norm_num [x₁, x₂] at h1)
      norm_num at hre⟩
  have hnot_sub : ¬ IsEvolutiveHJSubsolution (𝓡 1) (fenchelHamiltonian (𝓡 1) L) (fun p ↦ p.2) := by
    intro hsub
    have h0 := (isEvolutiveHJSubsolution_iff.mp hsub) x₁ 1 zero_lt_one (fun p ↦ p.2)
      contMDiffAt_snd (Eventually.of_forall fun p ↦ by simp)
    have hdt : deriv (fun t : ℝ ↦ t) 1 = 1 := deriv_id 1
    have hH0 : 0 ≤ fenchelHamiltonian (𝓡 1) L
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x₁
          (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : Metric.sphere (0 : ℂ) 1 ↦ (1 : ℝ)) x₁)) := by
      rw [fenchelHamiltonian_apply]
      let c1 : TangentSpace (𝓡 1) x₁ →L[ℝ] ℝ :=
        mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : Metric.sphere (0 : ℂ) 1 ↦ (1 : ℝ)) x₁
      have hbdd := bddAbove_fenchelHamiltonian_range hL_cont hL_sup
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x₁ c1)
      have hv0 : (0 : ℝ) ≤ c1 0 - L (TotalSpace.mk' _ x₁ 0) := by
        dsimp only [L]; simp
      exact hv0.trans (le_csSup hbdd ⟨0, rfl⟩)
    change deriv (fun t : ℝ ↦ t) 1 + fenchelHamiltonian (𝓡 1) L
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x₁
          (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : Metric.sphere (0 : ℂ) 1 ↦ (1 : ℝ)) x₁)) ≤ 0 at h0
    rw [hdt] at h0; linarith
  exact ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    instContRiem, inferInstance, inferInstance, f, hf_cont, hf_nontriv,
    isEvolutiveHJSolution_manifoldLaxOleinik hL_conv hL_cont hL_sup hf_cont,
    isEvolutiveHJSolution_manifoldSupLaxOleinik hL_conv hL_cont hL_sup hf_cont, hnot_sub⟩

end Witnesses

end

end Dynamics
