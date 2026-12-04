/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Basic
public import Mathlib.MeasureTheory.Function.LpOrder

import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Energy Hilbert Spaces and Resolvents for Beurling–Deny Dirichlet Forms

Constructs the `\alpha`-energy Hilbert space `Analysis.DirichletEnergyVec` and the
Lax–Milgram `\alpha`-resolvent `Analysis.dirichletResolvent` associated with a Beurling–Deny
Dirichlet form on `MeasureTheory.Lp ℝ 2 μ`, under the standard Lean axioms:

1. **Energy Hilbert space** (`Analysis.DirichletEnergyVec`): equips the Dirichlet form domain `D`
   with the `\alpha`-energy inner product `E u v + α * ⟪u, v⟫_{L²}` (`α > 0`), proves norm
   comparisons (`min_mul_energyOne_le_norm_sq`, `norm_sq_le_max_mul_energyOne`, `norm_toLp_le`),
   completeness (`instCompleteSpace`), and the continuous inclusion `toLpCLM`.
2. **Lax–Milgram `\alpha`-resolvent & Stampacchia Markovianity** (`Analysis.dirichletResolvent`):
   proves the defining variational identity, uniqueness, symmetry, `L²`-contraction
   `α * ‖G_α f‖ ≤ ‖f‖`, Hilbert bound, resolvent identity, variational gap identity
   `resolvent_variational_gap`, Stampacchia sub-Markovianity `0 ≤ᵐ f ≤ᵐ 1 → 0 ≤ᵐ α • G_α f ≤ᵐ 1`,
   positivity, and monotonicity.

## Main declarations

* `Analysis.DirichletEnergyVec`, `Analysis.DirichletEnergyVec.inner_eq`,
  `Analysis.DirichletEnergyVec.norm_sq_eq`, `Analysis.DirichletEnergyVec.toLpCLM`.
* `Analysis.dirichletResolvent`, `Analysis.inner_dirichletResolvent_eq`,
  `Analysis.dirichletResolvent_inner_eq`, `Analysis.eq_dirichletResolvent_of_inner_eq`,
  `Analysis.dirichletResolvent_symm`, `Analysis.norm_dirichletResolvent_le`,
  `Analysis.mul_norm_sq_dirichletResolvent_le`,
  `Analysis.dirichletResolvent_toSub_sub_toSub`,
  `Analysis.dirichletResolvent_sub_dirichletResolvent`,
  `Analysis.resolvent_variational_gap`, `Analysis.dirichletResolvent_ae_nonneg_le_one`,
  `Analysis.dirichletResolvent_nonneg_of_nonneg`, `Analysis.dirichletResolvent_mono`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Analysis

section EnergyHilbertSpace

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}

/-- Wrapper around elements of the domain `D` of a Beurling–Deny Dirichlet form, equipped with
the `α`-energy inner product `E u v + α * ⟪u, v⟫_{L²}` for `α > 0`. -/
@[ext]
structure DirichletEnergyVec (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ} (hα : 0 < α) where
  /-- Underlying element of the Dirichlet form domain `D`. -/
  toSub : D

namespace DirichletEnergyVec

/-- Zero element of `DirichletEnergyVec`. -/
noncomputable instance instZero (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ} (hα : 0 < α) :
    Zero (DirichletEnergyVec hE hα) := ⟨⟨0⟩⟩

/-- Addition on `DirichletEnergyVec`. -/
noncomputable instance instAdd (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ} (hα : 0 < α) :
    Add (DirichletEnergyVec hE hα) := ⟨fun u v ↦ ⟨u.toSub + v.toSub⟩⟩

/-- Negation on `DirichletEnergyVec`. -/
noncomputable instance instNeg (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ} (hα : 0 < α) :
    Neg (DirichletEnergyVec hE hα) := ⟨fun u ↦ ⟨-u.toSub⟩⟩

/-- Subtraction on `DirichletEnergyVec`. -/
noncomputable instance instSub (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ} (hα : 0 < α) :
    Sub (DirichletEnergyVec hE hα) := ⟨fun u v ↦ ⟨u.toSub - v.toSub⟩⟩

/-- Real scalar multiplication on `DirichletEnergyVec`. -/
noncomputable instance instSMul (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ} (hα : 0 < α) :
    SMul ℝ (DirichletEnergyVec hE hα) := ⟨fun c u ↦ ⟨c • u.toSub⟩⟩

/-- Natural-number scalar multiplication on `DirichletEnergyVec`. -/
noncomputable instance instSMulNat (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ}
    (hα : 0 < α) : SMul ℕ (DirichletEnergyVec hE hα) := ⟨fun n u ↦ ⟨n • u.toSub⟩⟩

/-- Integer scalar multiplication on `DirichletEnergyVec`. -/
noncomputable instance instSMulInt (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ}
    (hα : 0 < α) : SMul ℤ (DirichletEnergyVec hE hα) := ⟨fun n u ↦ ⟨n • u.toSub⟩⟩

section InnerProperties

variable {hE : IsBeurlingDenyDirichletForm μ D E} {α : ℝ} {hα : 0 < α}

/-- Injectivity of the coercion `DirichletEnergyVec.toSub` into `D`. -/
theorem toSub_injective : Function.Injective (toSub (hE := hE) (α := α) (hα := hα)) :=
  fun _ _ h ↦ DirichletEnergyVec.ext h

/-- Coercion of a constructed `DirichletEnergyVec` to `D`. -/
theorem toSub_mk (u : D) : (⟨u⟩ : DirichletEnergyVec hE hα).toSub = u := rfl

/-- Coercion of `0 : DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_zero : (0 : DirichletEnergyVec hE hα).toSub = 0 := rfl

/-- Coercion of `u + v` in `DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_add (u v : DirichletEnergyVec hE hα) :
    (u + v).toSub = u.toSub + v.toSub := rfl

/-- Coercion of `-u` in `DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_neg (u : DirichletEnergyVec hE hα) :
    (-u).toSub = -u.toSub := rfl

/-- Coercion of `u - v` in `DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_sub (u v : DirichletEnergyVec hE hα) :
    (u - v).toSub = u.toSub - v.toSub := rfl

/-- Coercion of `c • u` (`c : ℝ`) in `DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_smul (c : ℝ) (u : DirichletEnergyVec hE hα) :
    (c • u).toSub = c • u.toSub := rfl

/-- Coercion of `n • u` (`n : ℕ`) in `DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_nsmul (n : ℕ) (u : DirichletEnergyVec hE hα) :
    (n • u).toSub = n • u.toSub := rfl

/-- Coercion of `n • u` (`n : ℤ`) in `DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_zsmul (n : ℤ) (u : DirichletEnergyVec hE hα) :
    (n • u).toSub = n • u.toSub := rfl

/-- Additive commutative group structure on `DirichletEnergyVec`. -/
noncomputable instance instAddCommGroup (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : AddCommGroup (DirichletEnergyVec hE hα) :=
  fast_instance% toSub_injective.addCommGroup _ toSub_zero toSub_add toSub_neg toSub_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion of a finite sum in `DirichletEnergyVec` to `D`. -/
@[simp, grind =]
theorem toSub_sum {ι : Type*} (s : Finset ι) (f : ι → DirichletEnergyVec hE hα) :
    (∑ i ∈ s, f i).toSub = ∑ i ∈ s, (f i).toSub := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- Real module structure on `DirichletEnergyVec`. -/
noncomputable instance instModule (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : Module ℝ (DirichletEnergyVec hE hα) :=
  fast_instance% toSub_injective.module ℝ
    { toFun := toSub, map_zero' := toSub_zero, map_add' := toSub_add } toSub_smul

/-- Inner product space core for `DirichletEnergyVec` with `E u v + α * ⟪u, v⟫_{L²}`. -/
noncomputable abbrev energyCore (hE : IsBeurlingDenyDirichletForm μ D E) {α : ℝ} (hα : 0 < α) :
    InnerProductSpace.Core ℝ (DirichletEnergyVec hE hα) where
  inner u v := E u.toSub v.toSub + α * ⟪(u.toSub : Lp ℝ 2 μ), (v.toSub : Lp ℝ 2 μ)⟫_ℝ
  conj_inner_symm u v := by
    simp only [conj_trivial, hE.symm v.toSub u.toSub,
      real_inner_comm (v.toSub : Lp ℝ 2 μ) (u.toSub : Lp ℝ 2 μ)]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
    exact add_nonneg (hE.nonneg u.toSub) (mul_nonneg hα.le (sq_nonneg _))
  add_left u v w := by
    simp only [toSub_add, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]
    ring
  smul_left u v c := by
    simp only [toSub_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Submodule.coe_smul,
      inner_smul_left, conj_trivial]
    ring
  definite u hu := by
    simp only [real_inner_self_eq_norm_sq] at hu
    have hE0 : 0 ≤ E u.toSub u.toSub := hE.nonneg u.toSub
    have hL0 : 0 ≤ α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
    have hLzero : α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 = 0 := by linarith
    have hnorm : ‖(u.toSub : Lp ℝ 2 μ)‖ = 0 := by
      rcases mul_eq_zero.mp hLzero with h | h
      · exact False.elim (hα.ne' h)
      · exact sq_eq_zero_iff.mp h
    exact DirichletEnergyVec.ext (Subtype.ext (norm_eq_zero.mp hnorm))

/-- Normed additive commutative group structure on `DirichletEnergyVec`. -/
noncomputable instance instNormedAddCommGroup (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : NormedAddCommGroup (DirichletEnergyVec hE hα) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := energyCore hE hα)

/-- Real inner product space structure on `DirichletEnergyVec`. -/
noncomputable instance instInnerProductSpace (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : InnerProductSpace ℝ (DirichletEnergyVec hE hα) :=
  fast_instance% InnerProductSpace.ofCore (energyCore hE hα).toCore

/-- The inner product on `DirichletEnergyVec` equals `E u v + α * ⟪u, v⟫_{L²}`. -/
@[simp, grind =]
theorem inner_eq (u v : DirichletEnergyVec hE hα) :
    ⟪u, v⟫_ℝ = E u.toSub v.toSub + α * ⟪(u.toSub : Lp ℝ 2 μ), (v.toSub : Lp ℝ 2 μ)⟫_ℝ :=
  rfl

/-- The squared norm on `DirichletEnergyVec` equals `E u u + α * ‖u‖_{L²}^2`. -/
@[simp, grind =]
theorem norm_sq_eq (u : DirichletEnergyVec hE hα) :
    ‖u‖ ^ 2 = E u.toSub u.toSub + α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq]

/-- Lower comparison between the `E_α`-norm squared and the `E_1`-energy. -/
theorem min_mul_energyOne_le_norm_sq (u : DirichletEnergyVec hE hα) :
    min 1 α * (‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 + E u.toSub u.toSub) ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  have h1 : min 1 α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 ≤ α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h2 : min 1 α * E u.toSub u.toSub ≤ 1 * E u.toSub u.toSub :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (hE.nonneg u.toSub)
  linarith

/-- Upper comparison between the `E_α`-norm squared and the `E_1`-energy. -/
theorem norm_sq_le_max_mul_energyOne (u : DirichletEnergyVec hE hα) :
    ‖u‖ ^ 2 ≤ max 1 α * (‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 + E u.toSub u.toSub) := by
  rw [norm_sq_eq]
  have h1 : α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 ≤ max 1 α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have h2 : 1 * E u.toSub u.toSub ≤ max 1 α * E u.toSub u.toSub :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hE.nonneg u.toSub)
  linarith

/-- The weighted `L²`-norm squared `α * ‖u‖²` is bounded by `‖u‖_{E_α}²`. -/
theorem mul_lp_norm_sq_le_norm_sq (u : DirichletEnergyVec hE hα) :
    α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  linarith [hE.nonneg u.toSub]

/-- The Dirichlet energy `E u u` is bounded by `‖u‖_{E_α}²`. -/
theorem energy_le_norm_sq (u : DirichletEnergyVec hE hα) :
    E u.toSub u.toSub ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  linarith [mul_nonneg hα.le (sq_nonneg ‖(u.toSub : Lp ℝ 2 μ)‖)]

/-- The `L²`-norm of `u` is bounded by `(1 / √α) * ‖u‖_{E_α}`. -/
theorem norm_toLp_le (u : DirichletEnergyVec hE hα) :
    ‖(u.toSub : Lp ℝ 2 μ)‖ ≤ (1 / Real.sqrt α) * ‖u‖ := by
  have hsq : ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 ≤ ((1 / Real.sqrt α) * ‖u‖) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hα.le, inv_mul_eq_div, le_div_iff₀ hα]
    linarith [mul_lp_norm_sq_le_norm_sq u]
  have h1 : 0 ≤ (1 / Real.sqrt α) * ‖u‖ :=
    mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg α)) (norm_nonneg u)
  nlinarith [norm_nonneg (u.toSub : Lp ℝ 2 μ), h1]

/-- Completeness of the `α`-energy Hilbert space `DirichletEnergyVec hE hα`. -/
noncomputable instance instCompleteSpace (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : CompleteSpace (DirichletEnergyVec hE hα) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hc : 0 < min 1 α := lt_min zero_lt_one hα
  have hM : 0 < max 1 α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖((s m).toSub - (s n).toSub : Lp ℝ 2 μ)‖ ^ 2 +
        E ((s m).toSub - (s n).toSub) ((s m).toSub - (s n).toSub) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs (Real.sqrt (min 1 α * ε))
      (Real.sqrt_pos.mpr (mul_pos hc hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : ‖s m - s n‖ < Real.sqrt (min 1 α * ε) := by
      simpa [dist_eq_norm] using hN m hm n hn
    have hsq : ‖s m - s n‖ ^ 2 < min 1 α * ε := by
      have h1 : ‖s m - s n‖ ^ 2 < (Real.sqrt (min 1 α * ε)) ^ 2 := by
        nlinarith [norm_nonneg (s m - s n), Real.sqrt_nonneg (min 1 α * ε)]
      rwa [Real.sq_sqrt (mul_pos hc hε).le] at h1
    have hlow := min_mul_energyOne_le_norm_sq (s m - s n)
    simp only [toSub_sub, Submodule.coe_sub] at hlow
    have hlt : min 1 α * (‖((s m).toSub : Lp ℝ 2 μ) - ((s n).toSub : Lp ℝ 2 μ)‖ ^ 2 +
        E ((s m).toSub - (s n).toSub) ((s m).toSub - (s n).toSub)) < min 1 α * ε :=
      lt_of_le_of_lt hlow hsq
    exact (mul_lt_mul_iff_right₀ hc).mp hlt
  obtain ⟨u, hu⟩ := hE.complete (fun n ↦ (s n).toSub) hcauchy
  refine ⟨⟨u⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε ^ 2 / max 1 α) (div_pos (sq_pos_of_pos hε) hM)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hup := norm_sq_le_max_mul_energyOne (s n - ⟨u⟩)
  simp only [toSub_sub, Submodule.coe_sub] at hup
  have hlt_n : ‖((s n).toSub : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 +
      E ((s n).toSub - u) ((s n).toSub - u) < ε ^ 2 / max 1 α := by
    have hn' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (hE.nonneg _))] at hn'
    exact hn'
  have hlt : ‖s n - ⟨u⟩‖ ^ 2 < ε ^ 2 := by
    calc ‖s n - ⟨u⟩‖ ^ 2
        ≤ max 1 α * (‖((s n).toSub : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 +
            E ((s n).toSub - u) ((s n).toSub - u)) := hup
      _ < max 1 α * (ε ^ 2 / max 1 α) := mul_lt_mul_of_pos_left hlt_n hM
      _ = ε ^ 2 := mul_div_cancel₀ _ hM.ne'
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (s n - ⟨u⟩), hε]

variable (hE) {α : ℝ} (hα : 0 < α) in
/-- Continuous linear inclusion of `DirichletEnergyVec hE hα` into `Lp ℝ 2 μ`. -/
noncomputable def toLpCLM : DirichletEnergyVec hE hα →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.toSub : Lp ℝ 2 μ)
      map_add' := fun u v ↦ by simp only [toSub_add, Submodule.coe_add]
      map_smul' := fun c u ↦ by simp only [toSub_smul, Submodule.coe_smul, RingHom.id_apply] }
    (1 / Real.sqrt α) (fun u ↦ u.norm_toLp_le)

/-- Application formula for `DirichletEnergyVec.toLpCLM`. -/
@[simp, grind =]
theorem toLpCLM_apply (u : DirichletEnergyVec hE hα) :
    toLpCLM hE hα u = (u.toSub : Lp ℝ 2 μ) := by rfl

/-- Operator-norm bound `‖toLpCLM‖ ≤ 1 / √α`. -/
theorem toLpCLM_norm_le : ‖toLpCLM hE hα‖ ≤ 1 / Real.sqrt α :=
  LinearMap.mkContinuous_norm_le _ (div_nonneg zero_le_one (Real.sqrt_nonneg α)) _

end InnerProperties

end DirichletEnergyVec

end EnergyHilbertSpace

section Resolvent

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}

private noncomputable def resolventForcingCLM (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : Lp ℝ 2 μ →L[ℝ] StrongDual ℝ (DirichletEnergyVec hE hα) :=
  (ContinuousLinearMap.precomp ℝ (DirichletEnergyVec.toLpCLM hE hα)).comp
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma isCoercive_energyInner (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : IsCoercive (innerSL ℝ : DirichletEnergyVec hE hα →L[ℝ] _ →L[ℝ] ℝ) :=
  ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq, sq]⟩

/-- The `α`-resolvent operator `G_α : Lp ℝ 2 μ →L[ℝ] DirichletEnergyVec hE hα` associated with a
Beurling–Deny Dirichlet form for `α > 0`, constructed via Lax–Milgram / Riesz representation. -/
noncomputable def dirichletResolvent (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) : Lp ℝ 2 μ →L[ℝ] DirichletEnergyVec hE hα :=
  (isCoercive_energyInner hE hα).solutionOfFunctional.comp (resolventForcingCLM hE hα)

/-- Defining variational identity for `dirichletResolvent` in `DirichletEnergyVec`. -/
theorem inner_dirichletResolvent_eq (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 μ) (v : DirichletEnergyVec hE hα) :
    ⟪dirichletResolvent hE hα f, v⟫_ℝ = ⟪f, (v.toSub : Lp ℝ 2 μ)⟫_ℝ := by
  change (innerSL ℝ (E := DirichletEnergyVec hE hα))
    ((isCoercive_energyInner hE hα).solutionOfFunctional (resolventForcingCLM hE hα f)) v = _
  rw [IsCoercive.apply_solutionOfFunctional_eq]
  rfl

/-- Defining variational identity for `dirichletResolvent`:
`E (G_α f) v + α * ⟪G_α f, v⟫_{L²} = ⟪f, v⟫_{L²}` for all `v : D`. -/
theorem dirichletResolvent_inner_eq (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 μ) (v : D) :
    E (dirichletResolvent hE hα f).toSub v +
      α * ⟪((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ), (v : Lp ℝ 2 μ)⟫_ℝ =
      ⟪f, (v : Lp ℝ 2 μ)⟫_ℝ := by
  simpa [DirichletEnergyVec.inner_eq] using
    inner_dirichletResolvent_eq hE hα f (⟨v⟩ : DirichletEnergyVec hE hα)

/-- Uniqueness of the `α`-resolvent solution from its variational identity. -/
theorem eq_dirichletResolvent_of_inner_eq (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) {f : Lp ℝ 2 μ} {u : DirichletEnergyVec hE hα}
    (hu : ∀ v : D, E u.toSub v + α * ⟪(u.toSub : Lp ℝ 2 μ), (v : Lp ℝ 2 μ)⟫_ℝ =
      ⟪f, (v : Lp ℝ 2 μ)⟫_ℝ) :
    u = dirichletResolvent hE hα f := by
  apply IsCoercive.eq_solutionOfFunctional (isCoercive_energyInner hE hα)
  intro v
  change ⟪u, v⟫_ℝ = ⟪f, (v.toSub : Lp ℝ 2 μ)⟫_ℝ
  rw [DirichletEnergyVec.inner_eq]
  exact hu v.toSub

/-- Symmetry of the `α`-resolvent in `Lp ℝ 2 μ`: `⟪G_α f, g⟫_{L²} = ⟪f, G_α g⟫_{L²}`. -/
theorem dirichletResolvent_symm (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) (f g : Lp ℝ 2 μ) :
    ⟪((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ), g⟫_ℝ =
      ⟪f, ((dirichletResolvent hE hα g).toSub : Lp ℝ 2 μ)⟫_ℝ := by
  calc ⟪((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ), g⟫_ℝ
      = ⟪g, ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ)⟫_ℝ := real_inner_comm _ _
    _ = ⟪dirichletResolvent hE hα g, dirichletResolvent hE hα f⟫_ℝ :=
        (inner_dirichletResolvent_eq hE hα g (dirichletResolvent hE hα f)).symm
    _ = ⟪dirichletResolvent hE hα f, dirichletResolvent hE hα g⟫_ℝ := real_inner_comm _ _
    _ = ⟪f, ((dirichletResolvent hE hα g).toSub : Lp ℝ 2 μ)⟫_ℝ :=
        inner_dirichletResolvent_eq hE hα f (dirichletResolvent hE hα g)

/-- Resolvent `L²`-contraction bound: `α * ‖G_α f‖_{L²} ≤ ‖f‖_{L²}`. -/
theorem norm_dirichletResolvent_le (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 μ) :
    α * ‖((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ)‖ ≤ ‖f‖ := by
  set u := dirichletResolvent hE hα f
  have h1 : α * ‖(u.toSub : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖u‖ ^ 2 := u.mul_lp_norm_sq_le_norm_sq
  have h2 : ‖u‖ ^ 2 = ⟪f, (u.toSub : Lp ℝ 2 μ)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletResolvent_eq]
  have h3 : ⟪f, (u.toSub : Lp ℝ 2 μ)⟫_ℝ ≤ ‖f‖ * ‖(u.toSub : Lp ℝ 2 μ)‖ :=
    real_inner_le_norm _ _
  by_cases hu : ‖(u.toSub : Lp ℝ 2 μ)‖ = 0
  · rw [hu, mul_zero]; exact norm_nonneg f
  · have hpos : 0 < ‖(u.toSub : Lp ℝ 2 μ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    have hmul : α * ‖(u.toSub : Lp ℝ 2 μ)‖ * ‖(u.toSub : Lp ℝ 2 μ)‖ ≤
        ‖f‖ * ‖(u.toSub : Lp ℝ 2 μ)‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- Hilbert-norm bound on `G_α f`: `α * ‖G_α f‖_{E_α}^2 ≤ ‖f‖_{L²}^2`. -/
theorem mul_norm_sq_dirichletResolvent_le (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 μ) :
    α * ‖dirichletResolvent hE hα f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  set u := dirichletResolvent hE hα f
  have h2 : ‖u‖ ^ 2 = ⟪f, (u.toSub : Lp ℝ 2 μ)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletResolvent_eq]
  have h3 : ‖u‖ ^ 2 ≤ ‖f‖ * ‖(u.toSub : Lp ℝ 2 μ)‖ := h2 ▸ real_inner_le_norm _ _
  have h4 := norm_dirichletResolvent_le hE hα f
  nlinarith [norm_nonneg f, norm_nonneg (u.toSub : Lp ℝ 2 μ)]

/-- The resolvent identity in `D`:
`G_α f - G_β f = (β - α) • G_α (G_β f)`. -/
theorem dirichletResolvent_toSub_sub_toSub (hE : IsBeurlingDenyDirichletForm μ D E)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    (dirichletResolvent hE hα f).toSub - (dirichletResolvent hE hβ f).toSub =
      (β - α) •
        (dirichletResolvent hE hα ((dirichletResolvent hE hβ f).toSub : Lp ℝ 2 μ)).toSub := by
  have h1 : (⟨(dirichletResolvent hE hα f).toSub - (dirichletResolvent hE hβ f).toSub⟩ :
      DirichletEnergyVec hE hα) =
      dirichletResolvent hE hα ((β - α) • ((dirichletResolvent hE hβ f).toSub : Lp ℝ 2 μ)) := by
    refine eq_dirichletResolvent_of_inner_eq hE hα fun v ↦ ?_
    simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left,
      inner_smul_left, conj_trivial]
    have ha := dirichletResolvent_inner_eq hE hα f v
    have hb := dirichletResolvent_inner_eq hE hβ f v
    linarith
  rw [map_smul] at h1
  simpa using congrArg DirichletEnergyVec.toSub h1

/-- The resolvent identity in `Lp ℝ 2 μ`:
`G_α f - G_β f = (β - α) • G_α (G_β f)`. -/
theorem dirichletResolvent_sub_dirichletResolvent (hE : IsBeurlingDenyDirichletForm μ D E)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) -
      ((dirichletResolvent hE hβ f).toSub : Lp ℝ 2 μ) =
      (β - α) •
        ((dirichletResolvent hE hα ((dirichletResolvent hE hβ f).toSub : Lp ℝ 2 μ)).toSub :
          Lp ℝ 2 μ) := by
  have h := congrArg (fun u : D ↦ (u : Lp ℝ 2 μ)) (dirichletResolvent_toSub_sub_toSub hE hα hβ f)
  simpa using h

/-- Exact variational quadratic gap around the scaled resolvent minimizer `u = α • G_α f`:
`J_α(v) - J_α(u) = ‖v - u‖_{E_α}²` where `J_α(v) = E v v + α * ‖v - f‖_{L²}²`. -/
theorem resolvent_variational_gap (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 μ) (v : D) :
    let u := (α • dirichletResolvent hE hα f).toSub
    (E v v + α * ‖(v : Lp ℝ 2 μ) - f‖ ^ 2) - (E u u + α * ‖(u : Lp ℝ 2 μ) - f‖ ^ 2) =
      ‖(⟨v⟩ : DirichletEnergyVec hE hα) - α • dirichletResolvent hE hα f‖ ^ 2 := by
  intro u
  set uVec : DirichletEnergyVec hE hα := α • dirichletResolvent hE hα f
  set vVec : DirichletEnergyVec hE hα := ⟨v⟩
  have hEexp : E v v - E u u = E (v - u) (v - u) + 2 * E u (v - u) := by
    have hv : v = (v - u) + u := by abel
    conv_lhs => rw [hv]
    simp only [map_add, LinearMap.add_apply, hE.symm (v - u) u]
    ring
  have hLexp : ‖(v : Lp ℝ 2 μ) - f‖ ^ 2 - ‖(u : Lp ℝ 2 μ) - f‖ ^ 2 =
      ‖(v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 +
        2 * ⟪(u : Lp ℝ 2 μ) - f, (v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)⟫_ℝ := by
    have hv : (v : Lp ℝ 2 μ) - f = ((v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)) + ((u : Lp ℝ 2 μ) - f) := by
      abel
    rw [hv, norm_add_sq_real, real_inner_comm ((v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)) _]
    ring
  have hEuler : E u (v - u) + α * ⟪(u : Lp ℝ 2 μ) - f, (v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)⟫_ℝ = 0 := by
    have hE_u : E u (v - u) = α * E (dirichletResolvent hE hα f).toSub (v - u) := by
      change E (α • (dirichletResolvent hE hα f).toSub) (v - u) = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hL_u : ⟪(u : Lp ℝ 2 μ) - f, (v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)⟫_ℝ =
        α * ⟪((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ),
          ((v - u : D) : Lp ℝ 2 μ)⟫_ℝ - ⟪f, ((v - u : D) : Lp ℝ 2 μ)⟫_ℝ := by
      rw [inner_sub_left, ← show ((v - u : D) : Lp ℝ 2 μ) = (v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ) from
        Submodule.coe_sub D v u]
      change ⟪α • ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ), _⟫_ℝ - _ = _
      rw [inner_smul_left, conj_trivial]
    have hres := dirichletResolvent_inner_eq hE hα f (v - u)
    rw [hE_u, hL_u]
    linear_combination α * hres
  have hnorm : ‖vVec - uVec‖ ^ 2 =
      E (v - u) (v - u) + α * ‖(v : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 := by
    rw [DirichletEnergyVec.norm_sq_eq, DirichletEnergyVec.toSub_sub, DirichletEnergyVec.toSub_mk,
      Submodule.coe_sub]
  linear_combination hEexp + α * hLexp + 2 * hEuler - hnorm

/-- **Stampacchia Markovianity**: if `0 ≤ᵐ[μ] f ≤ᵐ[μ] 1`, then `0 ≤ᵐ[μ] α • G_α f ≤ᵐ[μ] 1`. -/
theorem dirichletResolvent_ae_nonneg_le_one (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) {f : Lp ℝ 2 μ}
    (hf0 : (0 : X → ℝ) ≤ᵐ[μ] f) (hf1 : (f : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ)) :
    (0 : X → ℝ) ≤ᵐ[μ] ((α • ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) : Lp ℝ 2 μ) :
        X → ℝ) ∧
      ((α • ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) : Lp ℝ 2 μ) : X → ℝ) ≤ᵐ[μ]
        (1 : X → ℝ) := by
  set uVec : DirichletEnergyVec hE hα := α • dirichletResolvent hE hα f
  set u : D := uVec.toSub
  obtain ⟨u_star, hu_ae, hu_le⟩ := hE.markov u
  have h_l2_le : ‖(u_star : Lp ℝ 2 μ) - f‖ ^ 2 ≤ ‖(u : Lp ℝ 2 μ) - f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [hu_ae, hf0, hf1, Lp.coeFn_sub (u_star : Lp ℝ 2 μ) f,
      Lp.coeFn_sub (u : Lp ℝ 2 μ) f] with x hstar hx0 hx1 hs1 hs2
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hs1, hs2, Pi.sub_apply,
      hstar]
    have hx0' : 0 ≤ f x := hx0
    have hx1' : f x ≤ 1 := hx1
    have hcut : unitCutoff (f x) = f x := unitCutoff_of_mem_Icc ⟨hx0', hx1'⟩
    have habs : |unitCutoff ((u : Lp ℝ 2 μ) x) - f x| ≤ |(u : Lp ℝ 2 μ) x - f x| := by
      simpa only [hcut] using abs_unitCutoff_sub_le ((u : Lp ℝ 2 μ) x) (f x)
    nlinarith [sq_abs (unitCutoff ((u : Lp ℝ 2 μ) x) - f x), sq_abs ((u : Lp ℝ 2 μ) x - f x),
      abs_nonneg (unitCutoff ((u : Lp ℝ 2 μ) x) - f x), abs_nonneg ((u : Lp ℝ 2 μ) x - f x)]
  have hgap := resolvent_variational_gap hE hα f u_star
  have hJ_le : E u_star u_star + α * ‖(u_star : Lp ℝ 2 μ) - f‖ ^ 2 ≤
      E u u + α * ‖(u : Lp ℝ 2 μ) - f‖ ^ 2 := by
    have : α * ‖(u_star : Lp ℝ 2 μ) - f‖ ^ 2 ≤ α * ‖(u : Lp ℝ 2 μ) - f‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h_l2_le hα.le
    linarith
  have hdiff0 : ‖(⟨u_star⟩ : DirichletEnergyVec hE hα) - uVec‖ ^ 2 ≤ 0 := by
    change ‖(⟨u_star⟩ : DirichletEnergyVec hE hα) - α • dirichletResolvent hE hα f‖ ^ 2 ≤ 0
    linarith [hgap]
  have hdiff_eq : (⟨u_star⟩ : DirichletEnergyVec hE hα) = uVec := by
    have hnorm0 : ‖(⟨u_star⟩ : DirichletEnergyVec hE hα) - uVec‖ = 0 := by
      nlinarith [norm_nonneg ((⟨u_star⟩ : DirichletEnergyVec hE hα) - uVec)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hu_eq : (u_star : Lp ℝ 2 μ) = (u : Lp ℝ 2 μ) := by
    have := congrArg (fun v : DirichletEnergyVec hE hα ↦ (v.toSub : Lp ℝ 2 μ)) hdiff_eq
    simpa [u] using this
  have hcoe : ((α • ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x) := by
    have hu_lp : α • ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) = (u : Lp ℝ 2 μ) := by
      simp [u, uVec]
    rw [hu_lp]
    exact hu_eq.symm ▸ hu_ae
  constructor
  · filter_upwards [hcoe] with x hx
    change (0 : ℝ) ≤ ((α • ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) : Lp ℝ 2 μ) :
      X → ℝ) x
    rw [hx]
    exact unitCutoff_nonneg _
  · filter_upwards [hcoe] with x hx
    change ((α • ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) : Lp ℝ 2 μ) : X → ℝ) x ≤ 1
    rw [hx]
    exact unitCutoff_le_one _

/-- Positivity preservation of the `α`-resolvent: if `0 ≤ f` in `Lp`, then `0 ≤ G_α f`. -/
theorem dirichletResolvent_nonneg_of_nonneg (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    0 ≤ ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) := by
  let clamp : ℕ → ℝ → ℝ := fun n r ↦ min (max r 0) ((n : ℝ) + 1)
  have hlip (n : ℕ) : LipschitzWith 1 (clamp n) :=
    (LipschitzWith.id.max_const 0).min_const ((n : ℝ) + 1)
  have hzero (n : ℕ) : clamp n 0 = 0 := by
    simp [clamp, le_of_lt (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  let f_n : ℕ → Lp ℝ 2 μ := fun n ↦ (hlip n).compLp (hzero n) f
  have hf_nonneg : ∀ n, 0 ≤ ((dirichletResolvent hE hα (f_n n)).toSub : Lp ℝ 2 μ) := by
    intro n
    set c : ℝ := (n : ℝ) + 1
    have hc : 0 < c := by positivity
    have h0 : (0 : X → ℝ) ≤ᵐ[μ] ((c⁻¹ • f_n n : Lp ℝ 2 μ) : X → ℝ) := by
      filter_upwards [(hlip n).coeFn_compLp (hzero n) f, Lp.coeFn_smul c⁻¹ (f_n n)] with x hx hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul, hx, Function.comp_apply]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (le_min (le_max_right _ _) hc.le)
    have h1 : ((c⁻¹ • f_n n : Lp ℝ 2 μ) : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) := by
      filter_upwards [(hlip n).coeFn_compLp (hzero n) f, Lp.coeFn_smul c⁻¹ (f_n n)] with x hx hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul, hx, Function.comp_apply]
      change c⁻¹ * clamp n (f x) ≤ 1
      have hle : clamp n (f x) ≤ c := min_le_right _ _
      calc c⁻¹ * clamp n (f x) ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
        _ = 1 := inv_mul_cancel₀ hc.ne'
    have hmark := (dirichletResolvent_ae_nonneg_le_one hE hα h0 h1).1
    have hpos : (0 : Lp ℝ 2 μ) ≤
        (α * c⁻¹) • ((dirichletResolvent hE hα (f_n n)).toSub : Lp ℝ 2 μ) := by
      rw [← Lp.coeFn_nonneg]
      have hsm_lp : (α * c⁻¹) • ((dirichletResolvent hE hα (f_n n)).toSub : Lp ℝ 2 μ) =
          α • ((dirichletResolvent hE hα (c⁻¹ • f_n n)).toSub : Lp ℝ 2 μ) := by
        rw [map_smul, DirichletEnergyVec.toSub_smul, Submodule.coe_smul, smul_smul]
      rw [hsm_lp]
      exact hmark
    rw [← Lp.coeFn_nonneg] at hpos ⊢
    filter_upwards [hpos, Lp.coeFn_smul (α * c⁻¹)
      ((dirichletResolvent hE hα (f_n n)).toSub : Lp ℝ 2 μ)] with x hx hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul] at hx
    exact nonneg_of_mul_nonneg_right hx (mul_pos hα (inv_pos.mpr hc))
  have hf_tendsto : Tendsto f_n atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f_n n x - f x) atTop (𝓝 0) := by
      have h_all : ∀ n, f_n n =ᵐ[μ] fun x ↦ clamp n (f x) :=
        fun n ↦ (hlip n).coeFn_compLp (hzero n) f
      filter_upwards [ae_all_iff.mpr h_all, (Lp.coeFn_nonneg f).mpr hf] with x hx hfx
      have hfx' : 0 ≤ f x := hfx
      obtain ⟨N, hN⟩ := exists_nat_gt (f x)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hle : f x ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      change (0 : ℝ) = f_n n x - f x
      rw [hx n, show clamp n (f x) = f x by simp [clamp, max_eq_left hfx', min_eq_left hle],
        sub_self]
    have hsq_lim : Tendsto (fun n ↦ ‖f_n n - f‖ ^ 2) atTop (𝓝 0) := by
      have h_eq (n : ℕ) : ‖f_n n - f‖ ^ 2 = ∫ x, (f_n n x - f x) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (f_n n) f] with x hx
        rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      simp_rw [h_eq]
      have hint : Tendsto (fun n ↦ ∫ x, (f_n n x - f x) ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ (f x) ^ 2)
          (fun n ↦ ((Lp.aestronglyMeasurable (f_n n)).sub (Lp.aestronglyMeasurable f)).pow 2)
          (Lp.memLp f).integrable_sq (fun n ↦ ?_) ?_
        · have h_all : f_n n =ᵐ[μ] fun x ↦ clamp n (f x) :=
            (hlip n).coeFn_compLp (hzero n) f
          filter_upwards [h_all, (Lp.coeFn_nonneg f).mpr hf] with x hx hfx
          have hfx' : 0 ≤ f x := hfx
          rw [Real.norm_of_nonneg (sq_nonneg _), hx]
          have h0 : 0 ≤ clamp n (f x) := le_min (le_max_right _ _) (by positivity)
          have hle : clamp n (f x) ≤ f x := (min_le_left _ _).trans (by rw [max_eq_left hfx'])
          nlinarith
        · filter_upwards [h_ae] with x hx
          simpa using (hx.pow 2)
      simpa using hint
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖f_n n - f‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hres_tendsto : Tendsto (fun n ↦ ((dirichletResolvent hE hα (f_n n)).toSub : Lp ℝ 2 μ))
      atTop (𝓝 ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ)) := by
    have hcont := ((DirichletEnergyVec.toLpCLM hE hα).comp (dirichletResolvent hE hα)).continuous
    exact (hcont.tendsto _).comp hf_tendsto
  exact (isClosed_Ici (a := (0 : Lp ℝ 2 μ))).mem_of_tendsto hres_tendsto
    (Eventually.of_forall hf_nonneg)

/-- Monotonicity of the `α`-resolvent: `f ≤ g → G_α f ≤ G_α g` in `Lp ℝ 2 μ`. -/
theorem dirichletResolvent_mono (hE : IsBeurlingDenyDirichletForm μ D E)
    {α : ℝ} (hα : 0 < α) {f g : Lp ℝ 2 μ} (hfg : f ≤ g) :
    ((dirichletResolvent hE hα f).toSub : Lp ℝ 2 μ) ≤
      ((dirichletResolvent hE hα g).toSub : Lp ℝ 2 μ) := by
  have hnn := dirichletResolvent_nonneg_of_nonneg hE hα (sub_nonneg.mpr hfg)
  simp only [map_sub, DirichletEnergyVec.toSub_sub, Submodule.coe_sub, sub_nonneg] at hnn
  exact hnn

end Resolvent

end Analysis
