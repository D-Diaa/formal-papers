/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.JumpDirichletHeatKernel.DirichletForm
public import PaperLib.Probability.MarkovProcess.DirichletContraction
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Fukushima Symmetric Dirichlet Forms, Hunt Capacities, and Quasi-Continuity

Develops the theory of symmetric Dirichlet forms (`ProbabilityTheory.SymmetricDirichletForm`),
their associated semigroups, Hunt 1-capacities, equilibrium potentials, and quasi-continuous
modifications (Fukushima–Oshima–Takeda Chapters 1–2) under standard Lean axioms. For Hunt process
association (Fukushima–Oshima–Takeda Theorem 7.2.1) and standard-axiom witnesses, see
`PaperLib.Probability.MarkovProcess.DirichletHunt`.

## Main declarations

* `ProbabilityTheory.SymmetricDirichletForm`, `.innerOne`, `.resolvent`, `.normalContraction_le`,
  `.IsRegular`, `.ofMarkovianSemigroup`.
* `ProbabilityTheory.SymmetricDirichletForm.openCap`, `.cap`, `.equilibriumPotential`,
  `.cap_strongly_subadditive`, `.cap_countable_subadditive`, `.chebyshev_cap_le`.
* `ProbabilityTheory.SymmetricDirichletForm.IsPolarZero`, `.IsQuasiContinuous`,
  `.exists_quasiContinuous_modification`, `.open_nonempty_not_isPolarZero`,
  `.isPolarZero_eq_of_ae_eq`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology CompactlySupported

namespace ProbabilityTheory

private lemma lp_norm_sq_eq_integral {E : Type*} [MeasurableSpace E] {m : Measure E}
    (u : Lp ℝ 2 m) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all m fun x ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

section CoreDirichletForm

variable {E : Type*} [MeasurableSpace E]

/-- A symmetric Beurling–Deny Dirichlet form on `L²(E, m)`, bundling its dense domain, bilinear
form, and Beurling–Deny axioms. -/
structure SymmetricDirichletForm (m : Measure E) where
  /-- Linear domain `D ⊆ L²(E, m)`. -/
  domain : Submodule ℝ (Lp ℝ 2 m)
  /-- Symmetric nonnegative-definite bilinear form on `domain`. -/
  form : domain →ₗ[ℝ] domain →ₗ[ℝ] ℝ
  /-- Proof that `(domain, form)` is a Beurling–Deny Dirichlet form. -/
  isBeurlingDeny : Analysis.IsBeurlingDenyDirichletForm m domain form

namespace SymmetricDirichletForm

variable {m : Measure E}

/-- The `1`-energy inner product `ℰ₁(u, v) = ℰ(u, v) + ⟪u, v⟫_{L²(m)}` on `ℰ.domain`. -/
noncomputable def innerOne (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) : ℝ :=
  ℰ.form u v + @inner ℝ (Lp ℝ 2 m) _ (u : Lp ℝ 2 m) (v : Lp ℝ 2 m)

/-- Definitional unfolding of `SymmetricDirichletForm.innerOne`. -/
theorem innerOne_def (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne u v = ℰ.form u v + ⟪(u : Lp ℝ 2 m), (v : Lp ℝ 2 m)⟫_ℝ := by rfl

/-- Evaluation formula for `SymmetricDirichletForm.innerOne`. -/
@[simp, grind =]
theorem innerOne_apply (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne u v = ℰ.form u v + ⟪(u : Lp ℝ 2 m), (v : Lp ℝ 2 m)⟫_ℝ := by rfl

/-- Symmetry of `SymmetricDirichletForm.innerOne`. -/
theorem innerOne_symm (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne u v = ℰ.innerOne v u := by
  simp only [innerOne_apply, ℰ.isBeurlingDeny.symm u v,
    real_inner_comm (u : Lp ℝ 2 m) (v : Lp ℝ 2 m)]

/-- Nonnegativity of the `1`-energy `ℰ.innerOne u u`. -/
theorem innerOne_nonneg (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) : 0 ≤ ℰ.innerOne u u := by
  rw [innerOne_apply, real_inner_self_eq_norm_sq]
  exact add_nonneg (ℰ.isBeurlingDeny.nonneg u) (sq_nonneg _)

/-- The `L²`-norm squared is bounded by `ℰ.innerOne u u`. -/
theorem lp_norm_sq_le_innerOne (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) :
    ‖(u : Lp ℝ 2 m)‖ ^ 2 ≤ ℰ.innerOne u u := by
  rw [innerOne_apply, real_inner_self_eq_norm_sq]; linarith [ℰ.isBeurlingDeny.nonneg u]

/-- The Dirichlet energy `ℰ.form u u` is bounded by `ℰ.innerOne u u`. -/
theorem form_le_innerOne (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) :
    ℰ.form u u ≤ ℰ.innerOne u u := by
  rw [innerOne_apply, real_inner_self_eq_norm_sq]; linarith [sq_nonneg ‖(u : Lp ℝ 2 m)‖]

/-- Agreement of `ℰ.innerOne` with the inner product on `Analysis.DirichletEnergyVec`. -/
theorem innerOne_eq_energyOneVec_inner (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne u v =
      ⟪(⟨u⟩ : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one), ⟨v⟩⟫_ℝ := by
  simp [Analysis.DirichletEnergyVec.inner_eq]

/-- Squared Hilbert norm on `Analysis.DirichletEnergyVec` equals `ℰ.innerOne u u`. -/
theorem innerOne_self_eq_energyOneVec_norm_sq (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) :
    ℰ.innerOne u u =
      ‖(⟨u⟩ : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one)‖ ^ 2 := by
  rw [innerOne_eq_energyOneVec_inner, real_inner_self_eq_norm_sq]

/-- Left additivity of `ℰ.innerOne`. -/
theorem innerOne_add_left (ℰ : SymmetricDirichletForm m) (u v w : ℰ.domain) :
    ℰ.innerOne (u + v) w = ℰ.innerOne u w + ℰ.innerOne v w := by
  simp only [innerOne_apply, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]
  ring

/-- Left scalar multiplication of `ℰ.innerOne`. -/
theorem innerOne_smul_left (ℰ : SymmetricDirichletForm m) (c : ℝ) (u v : ℰ.domain) :
    ℰ.innerOne (c • u) v = c * ℰ.innerOne u v := by
  simp only [innerOne_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Submodule.coe_smul,
    inner_smul_left, conj_trivial]; ring

/-- Right scalar multiplication of `ℰ.innerOne`. -/
theorem innerOne_smul_right (ℰ : SymmetricDirichletForm m) (c : ℝ) (u v : ℰ.domain) :
    ℰ.innerOne u (c • v) = c * ℰ.innerOne u v := by
  rw [innerOne_symm, innerOne_smul_left, innerOne_symm]

private lemma innerOne_sub_self (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne (u - v) (u - v) = ℰ.innerOne u u + ℰ.innerOne v v - 2 * ℰ.innerOne v u := by
  simp only [innerOne_apply, map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left,
    inner_sub_right, ℰ.isBeurlingDeny.symm u v, real_inner_comm (u : Lp ℝ 2 m) (v : Lp ℝ 2 m)]
  ring

private lemma innerOne_parallelogram (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne (u + v) (u + v) + ℰ.innerOne (u - v) (u - v) =
      2 * ℰ.innerOne u u + 2 * ℰ.innerOne v v := by
  simp only [innerOne_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    Submodule.coe_add, Submodule.coe_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, ℰ.isBeurlingDeny.symm u v, real_inner_comm (u : Lp ℝ 2 m) (v : Lp ℝ 2 m)]
  ring

/-- Lattice submodularity for `ℰ.innerOne`:
`ℰ₁(u ⊔ v, u ⊔ v) + ℰ₁(u ⊓ v, u ⊓ v) ≤ ℰ₁(u, u) + ℰ₁(v, v)`. -/
theorem innerOne_sup_add_inf_le (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne ⟨(u : Lp ℝ 2 m) ⊔ (v : Lp ℝ 2 m), ℰ.isBeurlingDeny.sup_mem u v⟩
        ⟨(u : Lp ℝ 2 m) ⊔ (v : Lp ℝ 2 m), ℰ.isBeurlingDeny.sup_mem u v⟩ +
      ℰ.innerOne ⟨(u : Lp ℝ 2 m) ⊓ (v : Lp ℝ 2 m), ℰ.isBeurlingDeny.inf_mem u v⟩
        ⟨(u : Lp ℝ 2 m) ⊓ (v : Lp ℝ 2 m), ℰ.isBeurlingDeny.inf_mem u v⟩ ≤
      ℰ.innerOne u u + ℰ.innerOne v v := by
  simpa only [innerOne_apply, real_inner_self_eq_norm_sq] using
    ℰ.isBeurlingDeny.energyOne_sup_add_inf_le u v

/-- The `α`-resolvent `G_α : Lp ℝ 2 m →L[ℝ] ℰ.domain` associated with `ℰ` for `α > 0`. -/
noncomputable def resolvent (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) :
    Lp ℝ 2 m →L[ℝ] ℰ.domain :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (Analysis.dirichletResolvent ℰ.isBeurlingDeny hα f).toSub
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp } (1 / α) fun f ↦ by
    change ‖((Analysis.dirichletResolvent ℰ.isBeurlingDeny hα f).toSub : Lp ℝ 2 m)‖ ≤ _
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]
    linarith [Analysis.norm_dirichletResolvent_le ℰ.isBeurlingDeny hα f]

/-- Definitional unfolding of `SymmetricDirichletForm.resolvent`. -/
theorem resolvent_def (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 m) :
    ℰ.resolvent hα f = (Analysis.dirichletResolvent ℰ.isBeurlingDeny hα f).toSub := by rfl

/-- Evaluation formula for `SymmetricDirichletForm.resolvent`. -/
@[simp, grind =]
theorem resolvent_apply (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 m) :
    ℰ.resolvent hα f = (Analysis.dirichletResolvent ℰ.isBeurlingDeny hα f).toSub := by rfl

/-- Variational identity characterizing `ℰ.resolvent`. -/
theorem resolvent_inner_eq (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 m) (v : ℰ.domain) :
    ℰ.form (ℰ.resolvent hα f) v + α * ⟪(ℰ.resolvent hα f : Lp ℝ 2 m), (v : Lp ℝ 2 m)⟫_ℝ =
      ⟪f, (v : Lp ℝ 2 m)⟫_ℝ :=
  Analysis.dirichletResolvent_inner_eq ℰ.isBeurlingDeny hα f v

/-- `L²`-symmetry of `ℰ.resolvent`. -/
theorem resolvent_symm (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) (f g : Lp ℝ 2 m) :
    ⟪(ℰ.resolvent hα f : Lp ℝ 2 m), g⟫_ℝ = ⟪f, (ℰ.resolvent hα g : Lp ℝ 2 m)⟫_ℝ :=
  Analysis.dirichletResolvent_symm ℰ.isBeurlingDeny hα f g

/-- `L²`-contraction estimate `α * ‖G_α f‖_{L²} ≤ ‖f‖_{L²}` for `ℰ.resolvent`. -/
theorem norm_resolvent_le (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 m) :
    α * ‖(ℰ.resolvent hα f : Lp ℝ 2 m)‖ ≤ ‖f‖ :=
  Analysis.norm_dirichletResolvent_le ℰ.isBeurlingDeny hα f

/-- Sub-Markovianity of `ℰ.resolvent`: `0 ≤ᵐ f ≤ᵐ 1 → 0 ≤ᵐ α • G_α f ≤ᵐ 1`. -/
theorem resolvent_isMarkovian (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α)
    {f : Lp ℝ 2 m} (hf0 : (0 : E → ℝ) ≤ᵐ[m] f) (hf1 : (f : E → ℝ) ≤ᵐ[m] (1 : E → ℝ)) :
    (0 : E → ℝ) ≤ᵐ[m] ((α • (ℰ.resolvent hα f : Lp ℝ 2 m) : Lp ℝ 2 m) : E → ℝ) ∧
      ((α • (ℰ.resolvent hα f : Lp ℝ 2 m) : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] (1 : E → ℝ) :=
  Analysis.dirichletResolvent_ae_nonneg_le_one ℰ.isBeurlingDeny hα hf0 hf1

/-- Resolvent identity `G_α f - G_β f = (β - α) • G_α (G_β f)`. -/
theorem resolvent_identity (ℰ : SymmetricDirichletForm m) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (f : Lp ℝ 2 m) :
    ℰ.resolvent hα f - ℰ.resolvent hβ f =
      (β - α) • ℰ.resolvent hα (ℰ.resolvent hβ f : Lp ℝ 2 m) :=
  Analysis.dirichletResolvent_toSub_sub_toSub ℰ.isBeurlingDeny hα hβ f

/-- Strong `L²`-continuity of `α • G_α f → f` as `α → ∞` for all `f ∈ L²(m)`. -/
theorem resolvent_strongCont (ℰ : SymmetricDirichletForm m) (f : Lp ℝ 2 m) :
    Tendsto (fun α : ℝ ↦
        if hα : 0 < α then α • ((ℰ.resolvent hα f : ℰ.domain) : Lp ℝ 2 m) else 0)
      atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨u, hdu, hu⟩ := Metric.dense_iff.mp ℰ.isBeurlingDeny.dense f (ε / 3) (by positivity)
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp
    (((Analysis.DirichletEnergyVec.toLpCLM ℰ.isBeurlingDeny zero_lt_one).continuous.tendsto
      ⟨⟨u, hu⟩⟩).comp (Analysis.tendsto_resolvent_energyOne ℰ.isBeurlingDeny ⟨u, hu⟩))
    (ε / 3) (by positivity)
  refine ⟨max B 1, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hα)
  rw [dite_eq_left hα0, dist_eq_norm]
  have h1 : ‖α • ((ℰ.resolvent hα0 f : ℰ.domain) : Lp ℝ 2 m) -
      α • ((ℰ.resolvent hα0 u : ℰ.domain) : Lp ℝ 2 m)‖ ≤ ‖f - u‖ := by
    rw [← smul_sub, ← Submodule.coe_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hα0.le]
    exact ℰ.norm_resolvent_le hα0 (f - u)
  have h2 : ‖α • ((ℰ.resolvent hα0 u : ℰ.domain) : Lp ℝ 2 m) - u‖ < ε / 3 := by
    have hB' := hB α ((le_max_left _ _).trans hα)
    dsimp only [Function.comp_def] at hB'; rw [dite_eq_left hα0] at hB'
    simpa [Analysis.DirichletEnergyVec.toLpCLM_apply, Submodule.coe_smul, dist_eq_norm] using hB'
  rw [Metric.mem_ball, dist_eq_norm] at hdu
  rw [norm_sub_rev f u] at h1
  calc ‖α • ((ℰ.resolvent hα0 f : ℰ.domain) : Lp ℝ 2 m) - f‖
      ≤ ‖α • ((ℰ.resolvent hα0 f : ℰ.domain) : Lp ℝ 2 m) -
          α • ((ℰ.resolvent hα0 u : ℰ.domain) : Lp ℝ 2 m)‖ +
        ‖α • ((ℰ.resolvent hα0 u : ℰ.domain) : Lp ℝ 2 m) - u‖ + ‖u - f‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (α • ((ℰ.resolvent hα0 f : ℰ.domain) : Lp ℝ 2 m))
          (α • ((ℰ.resolvent hα0 u : ℰ.domain) : Lp ℝ 2 m)) f,
          norm_sub_le_norm_sub_add_norm_sub (α • ((ℰ.resolvent hα0 u : ℰ.domain) : Lp ℝ 2 m)) u f]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Normal contraction theorem in `Lp` equality form for `SymmetricDirichletForm`. -/
theorem normalContraction_lp (ℰ : SymmetricDirichletForm m) {φ : ℝ → ℝ}
    (hφ : IsNormalContraction φ) (u : ℰ.domain) :
    ∃ v : ℰ.domain, (v : Lp ℝ 2 m) = hφ.2.compLp hφ.1 (u : Lp ℝ 2 m) ∧
      ℰ.form v v ≤ ℰ.form u u :=
  ℰ.isBeurlingDeny.normalContraction_lp hφ u

/-- **Fukushima's Normal Contraction Theorem** for `SymmetricDirichletForm`: for every normal
contraction `φ` and `u ∈ ℰ.domain`, `φ ∘ u ∈ ℰ.domain` and `ℰ(φ ∘ u, φ ∘ u) ≤ ℰ(u, u)`. -/
theorem normalContraction_le (ℰ : SymmetricDirichletForm m) {φ : ℝ → ℝ}
    (hφ : IsNormalContraction φ) (u : ℰ.domain) :
    ∃ v : ℰ.domain, (v : Lp ℝ 2 m) =ᵐ[m] (fun x ↦ φ ((u : E → ℝ) x)) ∧
      ℰ.form v v ≤ ℰ.form u u :=
  ℰ.isBeurlingDeny.normalContraction hφ u

/-- Regularity of a symmetric Dirichlet form on a topological space `E`: compactly supported
continuous representatives in `ℰ.domain` are dense in `(ℰ.domain, ℰ₁)` and uniformly dense in
`C_c(E, ℝ)`. -/
def IsRegular [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) : Prop :=
  (∀ u : ℰ.domain, ∀ ε : ℝ, 0 < ε → ∃ v : ℰ.domain, ∃ f : C_c(E, ℝ),
      (v : E → ℝ) =ᵐ[m] f ∧ ℰ.innerOne (v - u) (v - u) < ε) ∧
  (∀ f : C_c(E, ℝ), ∀ ε : ℝ, 0 < ε → ∃ v : ℰ.domain, ∃ g : C_c(E, ℝ),
      (v : E → ℝ) =ᵐ[m] g ∧ ∀ x : E, |g x - f x| < ε)

/-- Definitional unfolding of `SymmetricDirichletForm.IsRegular`. -/
theorem isRegular_def [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) :
    ℰ.IsRegular =
      ((∀ u : ℰ.domain, ∀ ε : ℝ, 0 < ε → ∃ v : ℰ.domain, ∃ f : C_c(E, ℝ),
          (v : E → ℝ) =ᵐ[m] f ∧ ℰ.innerOne (v - u) (v - u) < ε) ∧
      (∀ f : C_c(E, ℝ), ∀ ε : ℝ, 0 < ε → ∃ v : ℰ.domain, ∃ g : C_c(E, ℝ),
          (v : E → ℝ) =ᵐ[m] g ∧ ∀ x : E, |g x - f x| < ε)) := by rfl

/-- Equivalence characterization of `SymmetricDirichletForm.IsRegular`. -/
theorem isRegular_iff [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) :
    ℰ.IsRegular ↔
      (∀ u : ℰ.domain, ∀ ε : ℝ, 0 < ε → ∃ v : ℰ.domain, ∃ f : C_c(E, ℝ),
          (v : E → ℝ) =ᵐ[m] f ∧ ℰ.innerOne (v - u) (v - u) < ε) ∧
      (∀ f : C_c(E, ℝ), ∀ ε : ℝ, 0 < ε → ∃ v : ℰ.domain, ∃ g : C_c(E, ℝ),
          (v : E → ℝ) =ᵐ[m] g ∧ ∀ x : E, |g x - f x| < ε) := Iff.rfl

end SymmetricDirichletForm

end CoreDirichletForm

section MarkovianSemigroup

variable {E : Type*} [MeasurableSpace E] {m : Measure E}

section
variable (P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 m))
  (hSymm : ∀ (t : ℝ≥0) (f g : Lp ℝ 2 m), ⟪P t f, g⟫_ℝ = ⟪f, P t g⟫_ℝ)
include P hSymm

private lemma realOperator_symm (t : ℝ) (f g : Lp ℝ 2 m) :
    ⟪P.realOperator t f, g⟫_ℝ = ⟪f, P.realOperator t g⟫_ℝ := by
  rw [P.toStronglyContinuousSemigroup.realOperator_def]; exact hSymm _ f g

private lemma realOperator_inner_half (u : Lp ℝ 2 m) {x : ℝ} (hx : 0 ≤ x) :
    ⟪P.realOperator x u, u⟫_ℝ = ‖P.realOperator (x / 2) u‖ ^ 2 := by
  conv_lhs => rw [show x = x / 2 + x / 2 by ring]
  rw [P.realOperator_add_apply (x / 2) (x / 2) (by positivity) (by positivity),
    realOperator_symm P hSymm, real_inner_self_eq_norm_sq]

private lemma semigroup_inner_antitone (u : Lp ℝ 2 m) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ⟪P.realOperator t u, u⟫_ℝ ≤ ⟪P.realOperator s u, u⟫_ℝ := by
  have hlhs : ⟪P.realOperator t u, u⟫_ℝ =
      ⟪P.realOperator (t - s) (P.realOperator (s / 2) u), P.realOperator (s / 2) u⟫_ℝ := by
    conv_lhs => rw [show t = s / 2 + ((t - s) + s / 2) by ring]
    rw [P.realOperator_add_apply (s / 2) _ (by positivity) (by linarith),
      P.realOperator_add_apply (t - s) (s / 2) (sub_nonneg.mpr hst) (by positivity),
      realOperator_symm P hSymm]
  rw [hlhs, realOperator_inner_half P hSymm u hs, sq]
  refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact ((P.realOperator (t - s)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (P.contracting_real _))

private lemma semigroup_inner_midpoint (u : Lp ℝ 2 m) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⟪P.realOperator ((x + y) / 2) u, u⟫_ℝ ≤
      (⟪P.realOperator x u, u⟫_ℝ + ⟪P.realOperator y u, u⟫_ℝ) / 2 := by
  have hm : ⟪P.realOperator ((x + y) / 2) u, u⟫_ℝ =
      ⟪P.realOperator (x / 2) u, P.realOperator (y / 2) u⟫_ℝ := by
    rw [show (x + y) / 2 = x / 2 + y / 2 by ring, P.realOperator_add_apply (x / 2) (y / 2)
      (by positivity) (by positivity), realOperator_symm P hSymm, real_inner_comm]
  have hsq := sq_nonneg ‖P.realOperator (x / 2) u - P.realOperator (y / 2) u‖
  rw [norm_sub_sq_real] at hsq
  rw [realOperator_inner_half P hSymm u hx, realOperator_inner_half P hSymm u hy, hm]; linarith

omit hSymm in
private noncomputable def semigroupApprox (t : ℝ) (u v : Lp ℝ 2 m) : ℝ :=
  t⁻¹ * ⟪u - P.realOperator t u, v⟫_ℝ

private lemma semigroupApprox_symm (t : ℝ) (u v : Lp ℝ 2 m) :
    semigroupApprox P t u v = semigroupApprox P t v u := by
  dsimp [semigroupApprox]; congr 1
  rw [inner_sub_left, inner_sub_left, real_inner_comm u v, realOperator_symm P hSymm t u v,
    real_inner_comm u (P.realOperator t v)]

private lemma semigroupApprox_nonneg {t : ℝ} (ht : 0 < t) (u : Lp ℝ 2 m) :
    0 ≤ semigroupApprox P t u u := by
  have hle := semigroup_inner_antitone P hSymm u le_rfl ht.le
  rw [P.realOperator_zero, ContinuousLinearMap.id_apply] at hle
  rw [semigroupApprox, inner_sub_left]; exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)

private lemma semigroupApprox_antitone (u : Lp ℝ 2 m) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    semigroupApprox P t u u ≤ semigroupApprox P s u u := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  let φ : ℝ → ℝ := fun r ↦ ⟪P.realOperator r u, u⟫_ℝ
  have hstep {h : ℝ} (hh : 0 ≤ h) {M N : ℕ} (hMN : M ≤ N) :
      (M : ℝ) * (φ 0 - φ (N * h)) ≤ (N : ℝ) * (φ 0 - φ (M * h)) := by
    let δ : ℕ → ℝ := fun k ↦ φ (k * h) - φ ((k + 1 : ℕ) * h)
    have hδ : Antitone δ := antitone_nat_of_succ_le fun k ↦ by
      have hm := semigroup_inner_midpoint P hSymm u (by positivity : 0 ≤ (k : ℝ) * h)
        (by positivity : 0 ≤ ((k + 2 : ℕ) : ℝ) * h)
      rw [show ((k : ℝ) * h + ((k + 2 : ℕ) : ℝ) * h) / 2 = ((k + 1 : ℕ) : ℝ) * h by
        push_cast; ring] at hm
      dsimp only [δ]
      rw [show (((k + 1 : ℕ) + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring]
      linarith [show φ (((k + 1 : ℕ) : ℝ) * h) ≤
        (φ (k * h) + φ (((k + 2 : ℕ) : ℝ) * h)) / 2 from hm]
    have htel (n : ℕ) : φ 0 - φ (n * h) = ∑ k ∈ Finset.range n, δ k := by
      simpa [δ] using (Finset.sum_range_sub' (fun k ↦ φ ((k : ℝ) * h)) n).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
    rw [htel (M + d), htel M, Finset.sum_range_add, mul_add, Nat.cast_add, add_mul]
    have h1 := (Finset.sum_le_sum (s := Finset.range d) fun k _ ↦
      hδ (Nat.le_add_right M k)).trans (by simp : (∑ _ ∈ Finset.range d, δ M) ≤ (d : ℝ) * δ M)
    have h2 : (M : ℝ) * δ M ≤ ∑ k ∈ Finset.range M, δ k := by
      simpa using Finset.sum_le_sum fun k hk ↦ hδ (Finset.mem_range.mp hk).le
    nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) d]
  let M : ℕ → ℕ := fun N ↦ Nat.floor ((s / t) * ((N : ℝ) + 1))
  let r : ℕ → ℝ := fun N ↦ (M N : ℝ) / ((N : ℝ) + 1)
  have hr_lim : Tendsto r atTop (𝓝 (s / t)) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds (fun N ↦ by
      have hN : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
      dsimp [r, M]; rw [le_div_iff₀ hN, sub_mul, ← one_div, one_div_mul_cancel hN.ne']
      linarith [Nat.sub_one_lt_floor ((s / t) * ((N : ℝ) + 1))])
    (fun N ↦ (div_le_iff₀ (Nat.cast_add_one_pos N)).mpr (Nat.floor_le (by positivity)))
  have hineq := le_of_tendsto_of_tendsto (hr_lim.mul (tendsto_const_nhds (x := φ 0 - φ t)))
    ((tendsto_const_nhds (x := φ 0)).sub (((P.continuous_realOperator_apply u).inner
      (continuous_const (y := u))).continuousAt.tendsto.comp (by
      simpa [div_mul_cancel₀ s ht.ne'] using hr_lim.mul (tendsto_const_nhds (x := t)))))
    (Eventually.of_forall fun N ↦ by
      have hN : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
      have hMN : M N ≤ N + 1 := by
        rw [← @Nat.cast_le ℝ]; push_cast
        exact (Nat.floor_le (by positivity)).trans
          (mul_le_of_le_one_left hN.le ((div_le_one ht).mpr hst))
      have hst_n := hstep (div_nonneg ht.le hN.le) hMN
      rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ t hN.ne',
        show (M N : ℝ) * (t / ((N : ℝ) + 1)) = r N * t by dsimp [r]; ring] at hst_n
      change r N * (φ 0 - φ t) ≤ φ 0 - φ (r N * t)
      rw [show r N * (φ 0 - φ t) = ((M N : ℝ) * (φ 0 - φ t)) / ((N : ℝ) + 1) by
        dsimp [r]; ring, div_le_iff₀ hN]; linarith)
  dsimp [φ] at hineq; rw [P.realOperator_zero, ContinuousLinearMap.id_apply] at hineq
  dsimp [semigroupApprox]; rw [inner_sub_left, inner_sub_left, show t⁻¹ * (⟪u, u⟫_ℝ -
    ⟪P.realOperator t u, u⟫_ℝ) = s⁻¹ * ((s / t) * (⟪u, u⟫_ℝ - ⟪P.realOperator t u, u⟫_ℝ)) by
      field_simp [hs.ne', ht.ne']]
  exact mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hs.le)

private noncomputable def semigroupDomain : Submodule ℝ (Lp ℝ 2 m) where
  carrier := {u | BddAbove (Set.range (fun t : {t : ℝ // 0 < t} ↦ semigroupApprox P t.1 u u))}
  zero_mem' := ⟨0, by rintro _ ⟨⟨t, _⟩, rfl⟩; simp [semigroupApprox]⟩
  add_mem' {u v} hu hv := by
    obtain ⟨Mu, hMu⟩ := hu; obtain ⟨Mv, hMv⟩ := hv
    refine ⟨2 * Mu + 2 * Mv, fun _ ⟨⟨t, ht⟩, h⟩ ↦ h ▸ ?_⟩
    have hpara : semigroupApprox P t (u + v) (u + v) + semigroupApprox P t (u - v) (u - v) =
        2 * semigroupApprox P t u u + 2 * semigroupApprox P t v v := by
      dsimp [semigroupApprox]; simp only [map_add, map_sub, add_sub_add_comm, sub_sub_sub_comm,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring
    linarith [semigroupApprox_nonneg P hSymm ht (u - v), hMu ⟨⟨t, ht⟩, rfl⟩, hMv ⟨⟨t, ht⟩, rfl⟩]
  smul_mem' c {u} hu := by
    obtain ⟨Mu, hMu⟩ := hu; refine ⟨c ^ 2 * Mu, fun _ ⟨⟨t, ht⟩, h⟩ ↦ h ▸ ?_⟩
    dsimp only
    rw [show semigroupApprox P t (c • u) (c • u) = c ^ 2 * semigroupApprox P t u u by
      dsimp [semigroupApprox]; rw [map_smul, ← smul_sub, inner_smul_left, inner_smul_right,
        conj_trivial]; ring]
    exact mul_le_mul_of_nonneg_left (hMu ⟨⟨t, ht⟩, rfl⟩) (sq_nonneg c)

omit hSymm in
private noncomputable def semigroupEnergyDiag (u : Lp ℝ 2 m) : ℝ :=
  ⨆ t : {t : ℝ // 0 < t}, semigroupApprox P t.1 u u

private lemma tendsto_semigroupApprox_self {u : Lp ℝ 2 m} (hu : u ∈ semigroupDomain P hSymm) :
    Tendsto (fun n : ℕ ↦ semigroupApprox P (((n : ℝ) + 1)⁻¹) u u) atTop
      (𝓝 (semigroupEnergyDiag P u)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨⟨t₀, ht₀⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
    (sub_lt_self (semigroupEnergyDiag P u) hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht₀; refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos n)
  have hle_t₀ : ((n : ℝ) + 1)⁻¹ ≤ t₀ := by
    simpa only [one_div] using (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  have h1 := semigroupApprox_antitone P hSymm u hn_pos hle_t₀
  have h2 := le_ciSup hu ⟨((n : ℝ) + 1)⁻¹, hn_pos⟩
  dsimp only at hlt h2; change _ ≤ semigroupEnergyDiag P u at h2
  rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith

private lemma tendsto_semigroupApprox_bilin (u v : semigroupDomain P hSymm) :
    Tendsto (fun n : ℕ ↦ semigroupApprox P (((n : ℝ) + 1)⁻¹) (u : Lp ℝ 2 m) (v : Lp ℝ 2 m))
      atTop (𝓝 ((semigroupEnergyDiag P (u + v : Lp ℝ 2 m) -
        semigroupEnergyDiag P (u - v : Lp ℝ 2 m)) / 4)) := by
  have hpol (t : ℝ) : semigroupApprox P t (u : Lp ℝ 2 m) (v : Lp ℝ 2 m) =
      (semigroupApprox P t (u + v : Lp ℝ 2 m) (u + v : Lp ℝ 2 m) -
        semigroupApprox P t (u - v : Lp ℝ 2 m) (u - v : Lp ℝ 2 m)) / 4 := by
    dsimp [semigroupApprox]; simp only [map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    rw [show ⟪P.realOperator t (u : Lp ℝ 2 m), (v : Lp ℝ 2 m)⟫_ℝ =
        ⟪P.realOperator t (v : Lp ℝ 2 m), (u : Lp ℝ 2 m)⟫_ℝ by
      rw [realOperator_symm P hSymm, real_inner_comm],
      real_inner_comm (u : Lp ℝ 2 m) (v : Lp ℝ 2 m)]; ring
  exact Tendsto.congr (fun n ↦ (hpol _).symm)
    (((tendsto_semigroupApprox_self P hSymm ((semigroupDomain P hSymm).add_mem u.2 v.2)).sub
      (tendsto_semigroupApprox_self P hSymm
        ((semigroupDomain P hSymm).sub_mem u.2 v.2))).div_const 4)

private noncomputable def semigroupBilin :
    semigroupDomain P hSymm →ₗ[ℝ] semigroupDomain P hSymm →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (semigroupEnergyDiag P (u + v : Lp ℝ 2 m) -
      semigroupEnergyDiag P (u - v : Lp ℝ 2 m)) / 4)
    (fun u₁ u₂ v ↦ tendsto_nhds_unique (by
      convert tendsto_semigroupApprox_bilin P hSymm (u₁ + u₂) v using 2 with n
      simp [semigroupApprox, add_sub_add_comm, inner_add_left, mul_add])
      ((tendsto_semigroupApprox_bilin P hSymm u₁ v).add
        (tendsto_semigroupApprox_bilin P hSymm u₂ v)))
    (fun c u v ↦ tendsto_nhds_unique (by
      convert tendsto_semigroupApprox_bilin P hSymm (c • u) v using 2 with n
      simp [semigroupApprox, ← smul_sub, inner_smul_left]; ring)
      ((tendsto_semigroupApprox_bilin P hSymm u v).const_mul c))
    (fun u v₁ v₂ ↦ tendsto_nhds_unique (by
      convert tendsto_semigroupApprox_bilin P hSymm u (v₁ + v₂) using 2 with n
      simp [semigroupApprox, inner_add_right, mul_add])
      ((tendsto_semigroupApprox_bilin P hSymm u v₁).add
        (tendsto_semigroupApprox_bilin P hSymm u v₂)))
    (fun c u v ↦ tendsto_nhds_unique (by
      convert tendsto_semigroupApprox_bilin P hSymm u (c • v) using 2 with n
      simp [semigroupApprox, inner_smul_right]; ring)
      ((tendsto_semigroupApprox_bilin P hSymm u v).const_mul c))

private lemma semigroupBilin_self_eq (u : semigroupDomain P hSymm) :
    semigroupBilin P hSymm u u = semigroupEnergyDiag P (u : Lp ℝ 2 m) := by
  have h2u : semigroupEnergyDiag P ((2 : ℝ) • (u : Lp ℝ 2 m)) =
      4 * semigroupEnergyDiag P (u : Lp ℝ 2 m) := tendsto_nhds_unique (by
    convert tendsto_semigroupApprox_self P hSymm ((semigroupDomain P hSymm).smul_mem 2 u.2)
      using 2 with n
    simp [semigroupApprox, ← smul_sub, inner_smul_left, inner_smul_right]; ring)
    ((tendsto_semigroupApprox_self P hSymm u.2).const_mul 4)
  have h0 : semigroupEnergyDiag P (0 : Lp ℝ 2 m) = 0 := by
    simp [semigroupEnergyDiag, semigroupApprox]
  change (semigroupEnergyDiag P ((u : Lp ℝ 2 m) + u) -
    semigroupEnergyDiag P ((u : Lp ℝ 2 m) - u)) / 4 = semigroupEnergyDiag P u
  rw [← two_smul ℝ (u : Lp ℝ 2 m), sub_self, h0, sub_zero, h2u]; ring

private lemma semigroupApprox_le_semigroupBilin (u : semigroupDomain P hSymm) {t : ℝ}
    (ht : 0 < t) :
    semigroupApprox P t (u : Lp ℝ 2 m) (u : Lp ℝ 2 m) ≤ semigroupBilin P hSymm u u := by
  rw [semigroupBilin_self_eq]; exact le_ciSup u.2 ⟨t, ht⟩

end

namespace SymmetricDirichletForm

/-- **Dirichlet form associated with a symmetric Markovian contraction semigroup**:
given a symmetric `C₀`-contraction semigroup `P` on `L²(E, m)` preserving `[0, 1]` `m`-a.e.,
construct the canonical `SymmetricDirichletForm m` with domain
`{u ∈ L²(m) | sup_{t > 0} t⁻¹ ⟪u - P_t u, u⟫ < ∞}` and
`ℰ(u, u) = sup_{t > 0} t⁻¹ ⟪u - P_t u, u⟫`. -/
noncomputable def ofMarkovianSemigroup
    (P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 m))
    (hSymm : ∀ (t : ℝ≥0) (f g : Lp ℝ 2 m), ⟪P t f, g⟫_ℝ = ⟪f, P t g⟫_ℝ)
    (hMarkov : ∀ (t : ℝ≥0) (f : Lp ℝ 2 m), (0 : E → ℝ) ≤ᵐ[m] f →
      (f : E → ℝ) ≤ᵐ[m] (1 : E → ℝ) →
      (0 : E → ℝ) ≤ᵐ[m] (P t f : E → ℝ) ∧ (P t f : E → ℝ) ≤ᵐ[m] (1 : E → ℝ)) :
    SymmetricDirichletForm m where
  domain := semigroupDomain P hSymm
  form := semigroupBilin P hSymm
  isBeurlingDeny := by
    rw [Analysis.isBeurlingDenyDirichletForm_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Metric.dense_iff]; intro f ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
        (P.realOperator_continuousAt_zero f) (ε / 2) (half_pos hε)
      set s : ℝ := δ / 2; have hs : 0 < s := half_pos hδ
      set I_s : Lp ℝ 2 m := ∫ t in (0 : ℝ)..s, P.realOperator t f
      have hi (a b : ℝ) : IntervalIntegrable (fun t ↦ P.realOperator t f) volume a b :=
        (P.continuous_realOperator_apply f).intervalIntegrable a b
      have hbnd (a b : ℝ) (hab : a ≤ b) : ‖∫ t in a..b, P.realOperator t f‖ ≤ ‖f‖ * (b - a) :=
        (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
          ((P.realOperator t).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _)
            (P.contracting_real t))).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
      have hI_mem : I_s ∈ semigroupDomain P hSymm := by
        refine ⟨2 * ‖f‖ * ‖I_s‖, fun _ ⟨⟨h, hh⟩, h_eq⟩ ↦ h_eq ▸ ?_⟩
        have hcomp : P.realOperator h I_s = ∫ t in h..(s + h), P.realOperator t f := calc
          P.realOperator h I_s
            = ∫ t in (0 : ℝ)..s, P.realOperator h (P.realOperator t f) :=
              ((P.realOperator h).intervalIntegral_comp_comm (hi 0 s)).symm
          _ = ∫ t in (0 : ℝ)..s, P.realOperator (t + h) f :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [Set.uIcc_of_le hs.le] at ht
                rw [← P.realOperator_add_apply h t hh.le ht.1 f, add_comm]
          _ = ∫ t in h..(s + h), P.realOperator t f := by
              simpa using intervalIntegral.integral_comp_add_right
                (fun t : ℝ ↦ P.realOperator t f) h (a := 0) (b := s)
        have hdiff : I_s - P.realOperator h I_s =
            (∫ t in (0 : ℝ)..h, P.realOperator t f) -
              (∫ t in s..(s + h), P.realOperator t f) := by
          rw [hcomp]; exact sub_eq_sub_iff_add_eq_add.mpr
            ((intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (s + h))).trans
              (intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h (s + h))).symm)
        have hnorm : ‖I_s - P.realOperator h I_s‖ ≤ 2 * ‖f‖ * h := by
          have hA := hbnd 0 h hh.le; have hB := hbnd s (s + h) (by linarith)
          rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
        dsimp [semigroupApprox]
        exact (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
          (inv_nonneg.mpr hh.le)).trans_eq (by field_simp [hh.ne'])
      refine ⟨s⁻¹ • I_s, ?_, (semigroupDomain P hSymm).smul_mem s⁻¹ hI_mem⟩
      rw [Metric.mem_ball, dist_eq_norm, show s⁻¹ • I_s - f =
          s⁻¹ • ∫ t in (0 : ℝ)..s, (P.realOperator t f - f) by
        rw [intervalIntegral.integral_sub (hi 0 s) (continuous_const.intervalIntegrable 0 s),
          smul_sub, intervalIntegral.integral_const, sub_zero, smul_smul,
          inv_mul_cancel₀ hs.ne', one_smul],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      have hn : ‖∫ t in (0 : ℝ)..s, (P.realOperator t f - f)‖ ≤ (ε / 2) * |s - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Set.uIoc_of_le hs.le] at ht
          have hbf := hball (show dist t 0 < δ by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_lt (half_lt_self hδ))
          simpa [P.realOperator_zero, dist_eq_norm] using hbf.le
      rw [sub_zero, abs_of_pos hs] at hn
      exact ((mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hs.le)).trans_eq
        (by field_simp [hs.ne'])).trans_lt (half_lt_self hε)
    · intro u v
      have heq : (semigroupEnergyDiag P ((u : Lp ℝ 2 m) + v) -
          semigroupEnergyDiag P ((u : Lp ℝ 2 m) - v)) / 4 =
          (semigroupEnergyDiag P ((v : Lp ℝ 2 m) + u) -
          semigroupEnergyDiag P ((v : Lp ℝ 2 m) - u)) / 4 :=
        tendsto_nhds_unique (by
          simpa only [semigroupApprox_symm P hSymm] using
            tendsto_semigroupApprox_bilin P hSymm u v)
          (tendsto_semigroupApprox_bilin P hSymm v u)
      exact heq
    · intro u; exact (semigroupApprox_nonneg P hSymm zero_lt_one _).trans
        (semigroupApprox_le_semigroupBilin P hSymm u zero_lt_one)
    · intro s hs
      have hnonneg (w : semigroupDomain P hSymm) := (semigroupApprox_nonneg P hSymm
        zero_lt_one (w : Lp ℝ 2 m)).trans (semigroupApprox_le_semigroupBilin P hSymm w zero_lt_one)
      have hcs : CauchySeq (fun n ↦ (s n : Lp ℝ 2 m)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨N, fun k hk l hl ↦ ?_⟩
        rw [dist_eq_norm]
        nlinarith [hN k hk l hl, hnonneg (s k - s l),
          norm_nonneg ((s k : Lp ℝ 2 m) - (s l : Lp ℝ 2 m)), hε]
      obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hcs
      have htail {δ : ℝ} {n : ℕ} (hb : ∀ k ≥ n, ‖(s k : Lp ℝ 2 m) - (s n : Lp ℝ 2 m)‖ ^ 2 +
          semigroupBilin P hSymm (s k - s n) (s k - s n) < δ) :
          u - (s n : Lp ℝ 2 m) ∈ semigroupDomain P hSymm ∧ ∀ t : {t : ℝ // 0 < t},
            semigroupApprox P t.1 (u - (s n : Lp ℝ 2 m)) (u - (s n : Lp ℝ 2 m)) ≤ δ :=
        have hle (t : {t : ℝ // 0 < t}) :
            semigroupApprox P t.1 (u - (s n : Lp ℝ 2 m)) (u - (s n : Lp ℝ 2 m)) ≤ δ :=
          le_of_tendsto ((show Continuous (fun x : Lp ℝ 2 m ↦ semigroupApprox P t.1 x x) from
              continuous_const.mul ((continuous_id.sub (P.realOperator t.1).continuous).inner
                continuous_id)).continuousAt.tendsto.comp (hu_lim.sub tendsto_const_nhds))
            (eventually_atTop.mpr ⟨n, fun k hk ↦ by
              have h1 := semigroupApprox_le_semigroupBilin P hSymm (s k - s n) t.2
              rw [Submodule.coe_sub] at h1; dsimp only [Function.comp_def]
              linarith [hb k hk, sq_nonneg ‖(s k : Lp ℝ 2 m) - (s n : Lp ℝ 2 m)‖]⟩)
        ⟨⟨δ, fun _ ⟨t, h⟩ ↦ h ▸ hle t⟩, hle⟩
      have hu_mem : u ∈ semigroupDomain P hSymm := by
        obtain ⟨N, hN⟩ := hs 1 zero_lt_one
        simpa using (semigroupDomain P hSymm).add_mem
          (htail (n := N) fun k hk ↦ hN k hk N le_rfl).1 (s N).2
      refine ⟨⟨u, hu_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hs (ε / 3) (by positivity); refine ⟨N, fun n hn ↦ ?_⟩
      have hle_lp : ‖(s n : Lp ℝ 2 m) - u‖ ^ 2 ≤ ε / 3 :=
        le_of_tendsto ((continuous_norm.pow 2).continuousAt.tendsto.comp
          (tendsto_const_nhds.sub hu_lim)) (eventually_atTop.mpr ⟨N, fun k hk ↦ by
            dsimp only [Function.comp_def, Pi.pow_apply]
            linarith [hN n hn k hk, hnonneg (s n - s k)]⟩)
      have hle_E : semigroupBilin P hSymm (s n - ⟨u, hu_mem⟩) (s n - ⟨u, hu_mem⟩) ≤ ε / 3 := by
        rw [show semigroupBilin P hSymm (s n - ⟨u, hu_mem⟩) (s n - ⟨u, hu_mem⟩) =
            semigroupBilin P hSymm (⟨u, hu_mem⟩ - s n) (⟨u, hu_mem⟩ - s n) by
          simp only [← neg_sub (⟨u, hu_mem⟩ : semigroupDomain P hSymm) (s n), map_neg,
            LinearMap.neg_apply, neg_neg], semigroupBilin_self_eq]
        exact ciSup_le (htail (n := n) fun k hk ↦ hN k (hn.trans hk) n hn).2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (hnonneg _))]
      change ‖(s n : Lp ℝ 2 m) - u‖ ^ 2 +
        semigroupBilin P hSymm (s n - ⟨u, hu_mem⟩) (s n - ⟨u, hu_mem⟩) < ε; linarith
    · intro u
      let u_star := Analysis.lipschitzWith_unitCutoff.compLp Analysis.unitCutoff_zero
        (u : Lp ℝ 2 m)
      have hle (t : {t : ℝ // 0 < t}) :
          semigroupApprox P t.1 u_star u_star ≤ semigroupBilin P hSymm u u :=
        (by dsimp [semigroupApprox]; rw [P.toStronglyContinuousSemigroup.realOperator_def]
            exact mul_le_mul_of_nonneg_left (Analysis.submarkovian_contraction_le
              (P t.1.toNNReal) (hSymm t.1.toNNReal) (hMarkov t.1.toNNReal)
              Analysis.isNormalContraction_unitCutoff u)
              (inv_nonneg.mpr t.2.le) :
          semigroupApprox P t.1 u_star u_star ≤ semigroupApprox P t.1 u u).trans
            (semigroupApprox_le_semigroupBilin P hSymm u t.2)
      refine ⟨⟨u_star, semigroupBilin P hSymm u u, fun _ ⟨t, h⟩ ↦ h ▸ hle t⟩,
        Analysis.lipschitzWith_unitCutoff.coeFn_compLp Analysis.unitCutoff_zero _, ?_⟩
      rw [semigroupBilin_self_eq]; exact ciSup_le hle

/-- Characterization of membership in the domain of `ofMarkovianSemigroup`. -/
theorem ofMarkovianSemigroup_mem_iff
    (P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 m))
    (hSymm : ∀ (t : ℝ≥0) (f g : Lp ℝ 2 m), ⟪P t f, g⟫_ℝ = ⟪f, P t g⟫_ℝ)
    (hMarkov : ∀ (t : ℝ≥0) (f : Lp ℝ 2 m), (0 : E → ℝ) ≤ᵐ[m] f →
      (f : E → ℝ) ≤ᵐ[m] (1 : E → ℝ) →
      (0 : E → ℝ) ≤ᵐ[m] (P t f : E → ℝ) ∧ (P t f : E → ℝ) ≤ᵐ[m] (1 : E → ℝ))
    (u : Lp ℝ 2 m) :
    u ∈ (ofMarkovianSemigroup P hSymm hMarkov).domain ↔
      BddAbove (Set.range (fun t : {t : ℝ // 0 < t} ↦
        t.1⁻¹ * ⟪u - P.realOperator t.1 u, u⟫_ℝ)) := by rfl

/-- Diagonal formula for `ofMarkovianSemigroup`: `ℰ(u, u) = sup_{t > 0} t⁻¹ ⟪u - P_t u, u⟫`. -/
theorem ofMarkovianSemigroup_form_self_eq_iSup
    (P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 m))
    (hSymm : ∀ (t : ℝ≥0) (f g : Lp ℝ 2 m), ⟪P t f, g⟫_ℝ = ⟪f, P t g⟫_ℝ)
    (hMarkov : ∀ (t : ℝ≥0) (f : Lp ℝ 2 m), (0 : E → ℝ) ≤ᵐ[m] f →
      (f : E → ℝ) ≤ᵐ[m] (1 : E → ℝ) →
      (0 : E → ℝ) ≤ᵐ[m] (P t f : E → ℝ) ∧ (P t f : E → ℝ) ≤ᵐ[m] (1 : E → ℝ))
    (u : (ofMarkovianSemigroup P hSymm hMarkov).domain) :
    (ofMarkovianSemigroup P hSymm hMarkov).form u u =
      ⨆ t : {t : ℝ // 0 < t}, t.1⁻¹ * ⟪(u : Lp ℝ 2 m) - P.realOperator t.1 u, u⟫_ℝ :=
  semigroupBilin_self_eq P hSymm u

end SymmetricDirichletForm

end MarkovianSemigroup

section CapacityAndQuasiContinuity

variable {E : Type*} [MeasurableSpace E] {m : Measure E}

namespace SymmetricDirichletForm

private lemma isClosed_admissible_set (ℰ : SymmetricDirichletForm m) (U : Set E) :
    IsClosed {v : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one |
      ∀ᵐ x ∂m, x ∈ U → 1 ≤ (v.toSub : E → ℝ) x} := by
  have hS : IsClosed {f : Lp ℝ 2 m | ∀ᵐ x ∂m, x ∈ U → 1 ≤ (f : E → ℝ) x} := by
    rw [← isSeqClosed_iff_isClosed]; intro f g hf hlim
    obtain ⟨σ, -, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.mpr fun k ↦ hf (σ k), hσ] with x hx hxlim hxU
    exact ge_of_tendsto hxlim (Eventually.of_forall fun k ↦ hx k hxU)
  convert hS.preimage
    (Analysis.DirichletEnergyVec.toLpCLM ℰ.isBeurlingDeny zero_lt_one).continuous using 1
  ext v; simp [Analysis.DirichletEnergyVec.toLpCLM_apply]

/-- Hunt 1-capacity `Cap(U)` of a subset (canonically open `U`) with respect to `ℰ`:
`inf { ENNReal.ofReal (ℰ₁(u, u)) | u ∈ ℰ.domain, u ≥ 1 m-a.e. on U }`. -/
noncomputable def openCap (ℰ : SymmetricDirichletForm m) (U : Set E) : ℝ≥0∞ :=
  ⨅ u ∈ {u : ℰ.domain | ∀ᵐ x ∂m, x ∈ U → 1 ≤ (u : E → ℝ) x}, ENNReal.ofReal (ℰ.innerOne u u)

/-- Definitional unfolding of `SymmetricDirichletForm.openCap`. -/
theorem openCap_def (ℰ : SymmetricDirichletForm m) (U : Set E) :
    ℰ.openCap U = ⨅ u ∈ {u : ℰ.domain | ∀ᵐ x ∂m, x ∈ U → 1 ≤ (u : E → ℝ) x},
      ENNReal.ofReal (ℰ.innerOne u u) := by rfl

/-- Evaluation formula for `SymmetricDirichletForm.openCap`. -/
@[grind =]
theorem openCap_apply (ℰ : SymmetricDirichletForm m) (U : Set E) :
    ℰ.openCap U = ⨅ u ∈ {u : ℰ.domain | ∀ᵐ x ∂m, x ∈ U → 1 ≤ (u : E → ℝ) x},
      ENNReal.ofReal (ℰ.innerOne u u) := by rfl

/-- Upper bound on `ℰ.openCap U` from any admissible `u ∈ ℰ.domain`. -/
theorem openCap_le_of_ae (ℰ : SymmetricDirichletForm m) {U : Set E}
    {u : ℰ.domain} (hu : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (u : E → ℝ) x) :
    ℰ.openCap U ≤ ENNReal.ofReal (ℰ.innerOne u u) := by
  rw [openCap_apply]; exact iInf₂_le u hu

/-- Monotonicity of `openCap`. -/
theorem openCap_mono (ℰ : SymmetricDirichletForm m) {U V : Set E}
    (hUV : U ⊆ V) : ℰ.openCap U ≤ ℰ.openCap V := by
  rw [openCap_apply, openCap_apply]
  exact le_iInf₂ fun u (hu : ∀ᵐ x ∂m, x ∈ V → 1 ≤ (u : E → ℝ) x) ↦
    iInf₂_le u (hu.mono fun _ hx hxU ↦ hx (hUV hxU))

/-- `ℰ.openCap ∅ = 0`. -/
@[simp]
theorem openCap_empty (ℰ : SymmetricDirichletForm m) : ℰ.openCap ∅ = 0 :=
  le_antisymm ((ℰ.openCap_le_of_ae (u := (0 : ℰ.domain))
    (ae_of_all m fun _ h ↦ False.elim h)).trans_eq (by simp)) bot_le

/-- Measure domination by open capacity: `m U ≤ ℰ.openCap U` for every measurable `U`. -/
theorem measure_le_openCap (ℰ : SymmetricDirichletForm m) {U : Set E}
    (hU : MeasurableSet U) : m U ≤ ℰ.openCap U := by
  rw [openCap_apply]; refine le_iInf₂ fun u hu ↦ ?_
  have hint := lintegral_mono_ae (hu.mono fun x hx ↦ by
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]; exact ENNReal.one_le_ofReal.mpr (by nlinarith [hx hxU])
    · rw [Set.indicator_of_notMem hxU]; exact bot_le :
      (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤ᵐ[m] fun x ↦ ENNReal.ofReal ((u : E → ℝ) x ^ 2)))
  rw [lintegral_indicator hU, setLIntegral_one, ← ofReal_integral_eq_lintegral_ofReal
    (Lp.memLp (u : Lp ℝ 2 m)).integrable_sq (ae_of_all m fun _ ↦ sq_nonneg _),
    ← lp_norm_sq_eq_integral] at hint
  exact hint.trans (ENNReal.ofReal_le_ofReal (ℰ.lp_norm_sq_le_innerOne u))

/-- Hunt outer 1-capacity of an arbitrary set `A ⊆ E`:
`Cap(A) = inf { openCap(U) | U open, A ⊆ U }`. -/
noncomputable def cap [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) (A : Set E) : ℝ≥0∞ :=
  ⨅ U ∈ {U : Set E | IsOpen U ∧ A ⊆ U}, ℰ.openCap U

/-- Definitional unfolding of `SymmetricDirichletForm.cap`. -/
theorem cap_def [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) (A : Set E) :
    ℰ.cap A = ⨅ U ∈ {U : Set E | IsOpen U ∧ A ⊆ U}, ℰ.openCap U := by rfl

/-- Evaluation formula for `SymmetricDirichletForm.cap`. -/
@[grind =]
theorem cap_apply [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) (A : Set E) :
    ℰ.cap A = ⨅ U ∈ {U : Set E | IsOpen U ∧ A ⊆ U}, ℰ.openCap U := by rfl

/-- On open sets, `ℰ.cap U = ℰ.openCap U`. -/
theorem cap_eq_openCap [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) {U : Set E}
    (hU : IsOpen U) : ℰ.cap U = ℰ.openCap U := by
  rw [cap_apply]
  exact le_antisymm (iInf₂_le U ⟨hU, Subset.rfl⟩) (le_iInf₂ fun _ hV ↦ ℰ.openCap_mono hV.2)

/-- Monotonicity of Hunt 1-capacity `ℰ.cap`. -/
theorem cap_mono [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) {A B : Set E}
    (hAB : A ⊆ B) : ℰ.cap A ≤ ℰ.cap B := by
  rw [cap_apply, cap_apply]; exact le_iInf₂ fun U hU ↦ iInf₂_le U ⟨hU.1, hAB.trans hU.2⟩

/-- `ℰ.cap ∅ = 0`. -/
@[simp]
theorem cap_empty [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) :
    ℰ.cap ∅ = 0 := by rw [cap_eq_openCap _ isOpen_empty, openCap_empty]

/-- Measure domination by capacity for open sets (`m U ≤ ℰ.cap U`). -/
theorem measure_le_cap [TopologicalSpace E] [OpensMeasurableSpace E]
    (ℰ : SymmetricDirichletForm m) {U : Set E} (hU : IsOpen U) : m U ≤ ℰ.cap U := by
  rw [ℰ.cap_eq_openCap hU]; exact ℰ.measure_le_openCap hU.measurableSet

private lemma convex_admissible_set (ℰ : SymmetricDirichletForm m) (U : Set E) :
    Convex ℝ {v : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one |
      ∀ᵐ x ∂m, x ∈ U → 1 ≤ (v.toSub : E → ℝ) x} := fun u hu v hv a b ha hb hab ↦ by
  filter_upwards [hu, hv, Lp.coeFn_add (a • (u.toSub : Lp ℝ 2 m)) (b • (v.toSub : Lp ℝ 2 m)),
    Lp.coeFn_smul a (u.toSub : Lp ℝ 2 m), Lp.coeFn_smul b (v.toSub : Lp ℝ 2 m)]
    with x hux hvx hadd hsm1 hsm2 hxU
  change 1 ≤ ((a • u.toSub + b • v.toSub : ℰ.domain) : E → ℝ) x
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hadd, Pi.add_apply,
    hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  nlinarith [hux hxU, hvx hxU]

private lemma exists_equilibrium_vec (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) :
    ∃ e : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one,
      (∀ᵐ x ∂m, x ∈ U → 1 ≤ (e.toSub : E → ℝ) x) ∧
      ‖(0 : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one) - e‖ =
        ⨅ w : {v : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one |
          ∀ᵐ x ∂m, x ∈ U → 1 ≤ (v.toSub : E → ℝ) x},
          ‖(0 : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one) - (w : _)‖ := by
  refine exists_norm_eq_iInf_of_complete_convex ?_
    (isClosed_admissible_set ℰ U).isComplete (convex_admissible_set ℰ U) 0
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; apply hU.ne; rw [openCap_apply]
  have hempty : {u : ℰ.domain | ∀ᵐ x ∂m, x ∈ U → 1 ≤ (u : E → ℝ) x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ Set.eq_empty_iff_forall_notMem.mp hne ⟨u⟩ hu
  simp [hempty]

/-- The `1`-equilibrium potential `e_U ∈ ℰ.domain` of a set `U` with `ℰ.openCap U < ⊤`. -/
noncomputable def equilibriumPotential (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) : ℰ.domain :=
  (exists_equilibrium_vec ℰ hU).choose.toSub

private lemma equilibriumPotential_inner_le (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) {w : ℰ.domain}
    (hw : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (w : E → ℝ) x) :
    ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.equilibriumPotential hU) ≤
      ℰ.innerOne (ℰ.equilibriumPotential hU) w := by
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero (convex_admissible_set ℰ U)
    (exists_equilibrium_vec ℰ hU).choose_spec.1).mp (exists_equilibrium_vec ℰ hU).choose_spec.2
    (⟨w⟩ : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one) hw
  rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right] at hvar
  simpa only [ℰ.innerOne_eq_energyOneVec_inner, equilibriumPotential] using
    sub_nonneg.mp hvar

/-- Energy identity for the equilibrium potential: `ℰ₁(e_U, e_U) = (ℰ.openCap U).toReal`. -/
theorem equilibriumPotential_innerOne (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) :
    ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.equilibriumPotential hU) =
      (ℰ.openCap U).toReal := by
  have hup := ℰ.openCap_le_of_ae (exists_equilibrium_vec ℰ hU).choose_spec.1
  have hlow : ENNReal.ofReal (ℰ.innerOne (ℰ.equilibriumPotential hU)
      (ℰ.equilibriumPotential hU)) ≤ ℰ.openCap U := by
    rw [openCap_apply]; exact le_iInf₂ fun w hw ↦ ENNReal.ofReal_le_ofReal (by
      linarith [ℰ.equilibriumPotential_inner_le hU hw,
        ℰ.innerOne_nonneg (w - ℰ.equilibriumPotential hU),
        ℰ.innerOne_sub_self w (ℰ.equilibriumPotential hU)])
  rw [← le_antisymm hlow hup, ENNReal.toReal_ofReal (ℰ.innerOne_nonneg _)]

/-- Uniqueness of the equilibrium potential: any admissible `w` with
`ℰ₁(w, w) ≤ (ℰ.openCap U).toReal` equals `ℰ.equilibriumPotential hU`. -/
theorem equilibriumPotential_unique (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) {w : ℰ.domain}
    (hw : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (w : E → ℝ) x)
    (hw_en : ℰ.innerOne w w ≤ (ℰ.openCap U).toReal) :
    w = ℰ.equilibriumPotential hU := by
  have hdiff : ℰ.innerOne (w - ℰ.equilibriumPotential hU)
      (w - ℰ.equilibriumPotential hU) ≤ 0 := by
    linarith [ℰ.equilibriumPotential_inner_le hU hw, ℰ.equilibriumPotential_innerOne hU,
      ℰ.innerOne_sub_self w (ℰ.equilibriumPotential hU)]
  exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm ((ℰ.lp_norm_sq_le_innerOne _).trans hdiff) (sq_nonneg _)))))

/-- Pointwise a.e. properties of the equilibrium potential: `0 ≤ᵐ e_U ≤ᵐ 1` and
`e_U = 1` `m`-a.e. on `U`. -/
theorem equilibriumPotential_ae_properties (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) :
    ((0 : E → ℝ) ≤ᵐ[m] (ℰ.equilibriumPotential hU : E → ℝ)) ∧
      ((ℰ.equilibriumPotential hU : E → ℝ) ≤ᵐ[m] (1 : E → ℝ)) ∧
      (∀ᵐ x ∂m, x ∈ U → (ℰ.equilibriumPotential hU : E → ℝ) x = 1) := by
  let e := ℰ.equilibriumPotential hU
  have he_adm : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (e : E → ℝ) x := (exists_equilibrium_vec ℰ hU).choose_spec.1
  obtain ⟨u_star, hu_ae, hu_le⟩ := ℰ.isBeurlingDeny.markov e
  have hu_lp : ‖(u_star : Lp ℝ 2 m)‖ ^ 2 ≤ ‖(e : Lp ℝ 2 m)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
    refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq
      (hu_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; have habs := Analysis.abs_unitCutoff_sub_le ((e : Lp ℝ 2 m) x) 0
    rw [Analysis.unitCutoff_zero, sub_zero, sub_zero] at habs; exact sq_le_sq.mpr habs
  have hu_en : ℰ.innerOne u_star u_star ≤ (ℰ.openCap U).toReal := by
    rw [← ℰ.equilibriumPotential_innerOne hU]
    simp only [innerOne_apply, real_inner_self_eq_norm_sq]; linarith
  have hcoe : (e : E → ℝ) =ᵐ[m] fun x ↦ Analysis.unitCutoff ((e : E → ℝ) x) := by
    change (ℰ.equilibriumPotential hU : E → ℝ) =ᵐ[m] _
    rw [← ℰ.equilibriumPotential_unique hU (by
      filter_upwards [hu_ae, he_adm] with x h1 h2 hxU
      rw [h1, Analysis.unitCutoff_of_one_le (h2 hxU)]) hu_en]; exact hu_ae
  refine ⟨hcoe.mono fun x hx ↦ ?_, hcoe.mono fun x hx ↦ ?_, ?_⟩
  · change (0 : ℝ) ≤ (e : E → ℝ) x; rw [hx]; exact Analysis.unitCutoff_nonneg _
  · change (e : E → ℝ) x ≤ 1; rw [hx]; exact Analysis.unitCutoff_le_one _
  · filter_upwards [hcoe, he_adm] with x h1 h2 hxU; rw [h1, Analysis.unitCutoff_of_one_le (h2 hxU)]

/-- **Strong subadditivity** of Hunt 1-capacity on open sets:
`Cap(U ∪ V) + Cap(U ∩ V) ≤ Cap(U) + Cap(V)`. -/
theorem cap_strongly_subadditive [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) :
    ℰ.cap (U ∪ V) + ℰ.cap (U ∩ V) ≤ ℰ.cap U + ℰ.cap V := by
  rw [ℰ.cap_eq_openCap (hU.union hV), ℰ.cap_eq_openCap (hU.inter hV),
    ℰ.cap_eq_openCap hU, ℰ.cap_eq_openCap hV]
  by_cases hUtop : ℰ.openCap U = ⊤; · rw [hUtop, top_add]; exact le_top
  by_cases hVtop : ℰ.openCap V = ⊤; · rw [hVtop, add_top]; exact le_top
  have hUf := lt_top_iff_ne_top.mpr hUtop; have hVf := lt_top_iff_ne_top.mpr hVtop
  let eU := ℰ.equilibriumPotential hUf; let eV := ℰ.equilibriumPotential hVf
  let s : ℰ.domain := ⟨(eU : Lp ℝ 2 m) ⊔ (eV : Lp ℝ 2 m), ℰ.isBeurlingDeny.sup_mem eU eV⟩
  let t : ℰ.domain := ⟨(eU : Lp ℝ 2 m) ⊓ (eV : Lp ℝ 2 m), ℰ.isBeurlingDeny.inf_mem eU eV⟩
  have hs_adm : ∀ᵐ x ∂m, x ∈ U ∪ V → 1 ≤ (s : E → ℝ) x := by
    filter_upwards [(ℰ.equilibriumPotential_ae_properties hUf).2.2,
      (ℰ.equilibriumPotential_ae_properties hVf).2.2,
      Lp.coeFn_sup (eU : Lp ℝ 2 m) (eV : Lp ℝ 2 m)] with x hxU hxV hsup hx
    change 1 ≤ ((eU : Lp ℝ 2 m) ⊔ (eV : Lp ℝ 2 m)) x; rw [hsup, Pi.sup_apply]
    exact hx.elim (fun h ↦ (hxU h).symm.le.trans (le_max_left _ _))
      (fun h ↦ (hxV h).symm.le.trans (le_max_right _ _))
  have ht_adm : ∀ᵐ x ∂m, x ∈ U ∩ V → 1 ≤ (t : E → ℝ) x := by
    filter_upwards [(ℰ.equilibriumPotential_ae_properties hUf).2.2,
      (ℰ.equilibriumPotential_ae_properties hVf).2.2,
      Lp.coeFn_inf (eU : Lp ℝ 2 m) (eV : Lp ℝ 2 m)] with x hxU hxV hinf hx
    change 1 ≤ ((eU : Lp ℝ 2 m) ⊓ (eV : Lp ℝ 2 m)) x; rw [hinf, Pi.inf_apply]
    exact le_min (hxU hx.1).symm.le (hxV hx.2).symm.le
  calc ℰ.openCap (U ∪ V) + ℰ.openCap (U ∩ V)
      ≤ ENNReal.ofReal (ℰ.innerOne s s + ℰ.innerOne t t) :=
        (add_le_add (ℰ.openCap_le_of_ae hs_adm) (ℰ.openCap_le_of_ae ht_adm)).trans_eq
          (ENNReal.ofReal_add (ℰ.innerOne_nonneg s) (ℰ.innerOne_nonneg t)).symm
    _ ≤ ENNReal.ofReal (ℰ.innerOne eU eU + ℰ.innerOne eV eV) :=
        ENNReal.ofReal_le_ofReal (ℰ.innerOne_sup_add_inf_le eU eV)
    _ = ℰ.openCap U + ℰ.openCap V := by
        rw [ENNReal.ofReal_add (ℰ.innerOne_nonneg eU) (ℰ.innerOne_nonneg eV),
          ℰ.equilibriumPotential_innerOne hUf, ℰ.equilibriumPotential_innerOne hVf,
          ENNReal.ofReal_toReal hUtop, ENNReal.ofReal_toReal hVtop]

/-- Finite subadditivity of `cap` on open sets. -/
theorem cap_union_le [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) : ℰ.cap (U ∪ V) ≤ ℰ.cap U + ℰ.cap V :=
  le_self_add.trans (ℰ.cap_strongly_subadditive hU hV)

private lemma cap_iUnion_open_le [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    (U : ℕ → Set E) (hU : ∀ n, IsOpen (U n)) :
    ℰ.openCap (⋃ n, U n) ≤ ∑' n, ℰ.openCap (U n) := by
  by_cases htop : ∑' n, ℰ.openCap (U n) = ⊤; · rw [htop]; exact le_top
  let W : ℕ → Set E := fun n ↦ ⋃ k ∈ Finset.range n, U k
  have hW_open (n : ℕ) : IsOpen (W n) := isOpen_biUnion fun k _ ↦ hU k
  have hW_mono : Monotone W := fun _ _ hmn ↦ biUnion_subset_biUnion_left (Finset.range_mono hmn)
  have hW_cap_le (n : ℕ) : ℰ.openCap (W n) ≤ ∑ k ∈ Finset.range n, ℰ.openCap (U k) := by
    induction n with
    | zero => rw [show W 0 = ∅ by simp [W], openCap_empty]; simp
    | succ n ih =>
      have hWeq : W (n + 1) = W n ∪ U n := by
        ext x; simp only [W, mem_union, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ hi.lt_or_eq.elim
            (fun h ↦ Or.inl ⟨i, h, hx⟩) (fun h ↦ Or.inr (h ▸ hx)),
          fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, hi.le, hx⟩) (fun hx ↦ ⟨n, le_rfl, hx⟩)⟩
      have hsub := ℰ.cap_union_le (hW_open n) (hU n)
      rw [ℰ.cap_eq_openCap ((hW_open n).union (hU n)), ℰ.cap_eq_openCap (hW_open n),
        ℰ.cap_eq_openCap (hU n), ← hWeq] at hsub
      exact hsub.trans ((add_le_add ih le_rfl).trans_eq (Finset.sum_range_succ _ n).symm)
  have hsum_lt (n : ℕ) : ∑ k ∈ Finset.range n, ℰ.openCap (U k) ≤ ∑' k, ℰ.openCap (U k) :=
    CompleteLattice.summable.sum_le_tsum _ fun _ _ ↦ bot_le
  have hW_fin (n : ℕ) : ℰ.openCap (W n) < ⊤ :=
    (hW_cap_le n).trans_lt ((hsum_lt n).trans_lt (lt_top_iff_ne_top.mpr htop))
  let e : ℕ → Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one :=
    fun n ↦ ⟨ℰ.equilibriumPotential (hW_fin n)⟩
  let c : ℕ → ℝ := fun n ↦ (ℰ.openCap (W n)).toReal
  have hc_eq (n : ℕ) : ‖e n‖ ^ 2 = c n := by
    dsimp [e, c]; rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, ℰ.equilibriumPotential_innerOne]
  have hc_mono : Monotone c := fun _ n hmn ↦
    ENNReal.toReal_mono (hW_fin n).ne (ℰ.openCap_mono (hW_mono hmn))
  have hc_bdd : BddAbove (Set.range c) := ⟨(∑' n, ℰ.openCap (U n)).toReal, by
    rintro _ ⟨n, rfl⟩; exact ENNReal.toReal_mono htop ((hW_cap_le n).trans (hsum_lt n))⟩
  have he_cauchy : CauchySeq e := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_atTop_ciSup hc_mono hc_bdd).cauchySeq
      (ε ^ 2) (sq_pos_of_pos hε)
    have hbound {k n : ℕ} (hnk : n ≤ k) (hk : N ≤ k) (hn : N ≤ n) : dist (e k) (e n) < ε := by
      have hvar := ℰ.equilibriumPotential_inner_le (hW_fin n)
        (((ℰ.equilibriumPotential_ae_properties (hW_fin k)).2.2).mono fun _ hx hxn ↦
          le_of_eq (hx (hW_mono hnk hxn)).symm)
      have hdiff_sq : ‖e k - e n‖ ^ 2 ≤ c k - c n := by
        rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
        have hsub := ℰ.innerOne_sub_self (e k).toSub (e n).toSub
        rw [ℰ.equilibriumPotential_innerOne, ℰ.equilibriumPotential_innerOne] at hsub
        rw [ℰ.equilibriumPotential_innerOne (hW_fin n)] at hvar
        change ℰ.innerOne (e k - e n).toSub (e k - e n).toSub =
          c k + c n - 2 * ℰ.innerOne (e n).toSub (e k).toSub at hsub
        change c n ≤ ℰ.innerOne (e n).toSub (e k).toSub at hvar; linarith
      have hckn := hN k hk n hn
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hc_mono hnk))] at hckn
      rw [dist_eq_norm]; nlinarith [norm_nonneg (e k - e n), hε]
    exact ⟨N, fun k hk n hn ↦ (le_total n k).elim (fun h ↦ hbound h hk hn)
      (fun h ↦ by rw [dist_comm]; exact hbound h hn hk)⟩
  obtain ⟨e_lim, he_lim⟩ := cauchySeq_tendsto_of_complete he_cauchy
  have hadm_k (k : ℕ) : ∀ᵐ x ∂m, x ∈ U k → 1 ≤ (e_lim.toSub : E → ℝ) x :=
    (isClosed_admissible_set ℰ (U k)).mem_of_tendsto he_lim
      (eventually_atTop.mpr ⟨k + 1, fun n hn ↦
        ((ℰ.equilibriumPotential_ae_properties (hW_fin n)).2.2).mono fun _ hx hxk ↦
          le_of_eq (hx (subset_biUnion_of_mem (Finset.mem_range.mpr (by omega)) hxk)).symm⟩)
  have hcap_le : ℰ.openCap (⋃ n, U n) ≤ ENNReal.ofReal (‖e_lim‖ ^ 2) := by
    have hle := ℰ.openCap_le_of_ae ((ae_all_iff.mpr hadm_k).mono fun _ hx hxu ↦
      let ⟨k, hxk⟩ := mem_iUnion.mp hxu; hx k hxk)
    rwa [ℰ.innerOne_self_eq_energyOneVec_norm_sq e_lim.toSub] at hle
  refine hcap_le.trans (le_of_tendsto
    (((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt.tendsto).comp he_lim)
    (Eventually.of_forall fun n ↦ ?_))
  dsimp only [Function.comp_def, Pi.pow_apply]; rw [hc_eq n, ENNReal.ofReal_toReal (hW_fin n).ne]
  exact (hW_cap_le n).trans (hsum_lt n)

/-- **Countable subadditivity** of Hunt 1-capacity on arbitrary subsets `A : ℕ → Set E`:
`Cap(⋃ n, A n) ≤ ∑' n, Cap(A n)`. -/
theorem cap_countable_subadditive [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    (A : ℕ → Set E) : ℰ.cap (⋃ n, A n) ≤ ∑' n, ℰ.cap (A n) := by
  by_cases htop : ∑' n, ℰ.cap (A n) = ⊤; · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hpick (n : ℕ) : ∃ U : Set E, IsOpen U ∧ A n ⊆ U ∧
      ℰ.openCap U ≤ ℰ.cap (A n) + (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    have hlt := ENNReal.lt_add_right ((le_tsum (fun k ↦ ℰ.cap (A k)) n).trans_lt
      (lt_top_iff_ne_top.mpr htop)).ne (ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne'
      (pow_ne_zero (n + 1) (by simp : (1 / 2 : ℝ≥0∞) ≠ 0))).ne'
    rw [cap_apply] at hlt; simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨U, hU, hUlt⟩ := hlt; exact ⟨U, hU.1, hU.2, hUlt.le⟩
  choose U hU_open hAU hU_cap using hpick
  have hsum_geo : ∑' n : ℕ, (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) = ε := by
    have hgeom : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) = 1 := by
      simp_rw [pow_succ']; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [ENNReal.tsum_mul_left, hgeom, mul_one]
  calc ℰ.cap (⋃ n, A n) ≤ ℰ.cap (⋃ n, U n) := ℰ.cap_mono (iUnion_mono hAU)
    _ = ℰ.openCap (⋃ n, U n) := ℰ.cap_eq_openCap (isOpen_iUnion hU_open)
    _ ≤ ∑' n, ℰ.openCap (U n) := ℰ.cap_iUnion_open_le U hU_open
    _ ≤ ∑' n, (ℰ.cap (A n) + (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1)) := tsum_le_tsum hU_cap
    _ = (∑' n, ℰ.cap (A n)) + ε := by rw [tsum_add, hsum_geo]

/-- **Capacity Chebyshev inequality**: if `u ∈ ℰ.domain` has continuous representative `f`, then
for every `λ > 0`, `Cap({x | λ < |f x|}) ≤ ENNReal.ofReal (ℰ₁(u, u) / λ²)`. -/
theorem chebyshev_cap_le [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    {u : ℰ.domain} {f : E → ℝ} (hf_cont : Continuous f) (hf_ae : f =ᵐ[m] (u : E → ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    ℰ.cap {x | lam < |f x|} ≤ ENNReal.ofReal (ℰ.innerOne u u / lam ^ 2) := by
  rw [ℰ.cap_eq_openCap (isOpen_lt continuous_const hf_cont.abs)]
  let u_abs : ℰ.domain := ⟨|(u : Lp ℝ 2 m)|, ℰ.isBeurlingDeny.abs_mem u⟩
  have hv_adm : ∀ᵐ x ∂m, x ∈ {x : E | lam < |f x|} →
      1 ≤ ((lam⁻¹ • u_abs : ℰ.domain) : E → ℝ) x := by
    filter_upwards [hf_ae, Lp.coeFn_smul lam⁻¹ (u_abs : Lp ℝ 2 m),
      Lp.coeFn_abs (u : Lp ℝ 2 m)] with x hfx hsm habs hmem
    change 1 ≤ (lam⁻¹ • (u_abs : Lp ℝ 2 m)) x; rw [hsm, Pi.smul_apply, smul_eq_mul]
    change 1 ≤ lam⁻¹ * (|(u : Lp ℝ 2 m)|) x
    rw [habs, ← hfx, ← div_eq_inv_mul, one_le_div hlam]; exact hmem.le
  refine (ℰ.openCap_le_of_ae hv_adm).trans (ENNReal.ofReal_le_ofReal ?_)
  have hu_abs_lp : ‖(u_abs : Lp ℝ 2 m)‖ ^ 2 = ‖(u : Lp ℝ 2 m)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
    exact integral_congr_ae ((Lp.coeFn_abs (u : Lp ℝ 2 m)).mono fun x habs ↦ by
      change (|(u : Lp ℝ 2 m)| x) ^ 2 = ((u : Lp ℝ 2 m) x) ^ 2; rw [habs, sq_abs])
  have hu_abs_en : ℰ.innerOne u_abs u_abs ≤ ℰ.innerOne u u := by
    simp only [innerOne_apply, real_inner_self_eq_norm_sq, hu_abs_lp]
    exact add_le_add (ℰ.isBeurlingDeny.energy_abs_le u) le_rfl
  calc ℰ.innerOne (lam⁻¹ • u_abs) (lam⁻¹ • u_abs) = lam⁻¹ ^ 2 * ℰ.innerOne u_abs u_abs := by
        rw [innerOne_smul_left, innerOne_smul_right]; ring
    _ ≤ lam⁻¹ ^ 2 * ℰ.innerOne u u := mul_le_mul_of_nonneg_left hu_abs_en (sq_nonneg _)
    _ = ℰ.innerOne u u / lam ^ 2 := by rw [inv_pow, div_eq_mul_inv, mul_comm]

/-- A set `A ⊆ E` is polar (capacity zero) for `ℰ` when `ℰ.cap A = 0`. -/
def IsPolarZero [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) (A : Set E) : Prop :=
  ℰ.cap A = 0

/-- Definitional unfolding of `SymmetricDirichletForm.IsPolarZero`. -/
theorem isPolarZero_def [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) (A : Set E) :
    ℰ.IsPolarZero A = (ℰ.cap A = 0) := by rfl

/-- Characterization of `SymmetricDirichletForm.IsPolarZero`. -/
@[simp, grind =]
theorem isPolarZero_iff [TopologicalSpace E] (ℰ : SymmetricDirichletForm m) (A : Set E) :
    ℰ.IsPolarZero A ↔ ℰ.cap A = 0 := Iff.rfl

/-- Subset monotonicity of `IsPolarZero`. -/
theorem IsPolarZero.mono [TopologicalSpace E] {ℰ : SymmetricDirichletForm m} {A B : Set E}
    (hB : ℰ.IsPolarZero B) (hAB : A ⊆ B) : ℰ.IsPolarZero A :=
  le_antisymm ((ℰ.cap_mono hAB).trans hB.le) bot_le

/-- Countable unions of polar sets are polar. -/
theorem isPolarZero_iUnion [TopologicalSpace E] {ℰ : SymmetricDirichletForm m} {A : ℕ → Set E}
    (hA : ∀ n, ℰ.IsPolarZero (A n)) : ℰ.IsPolarZero (⋃ n, A n) := by
  rw [isPolarZero_iff]; have h0 (n) : ℰ.cap (A n) = 0 := (ℰ.isPolarZero_iff _).mp (hA n)
  exact le_antisymm ((ℰ.cap_countable_subadditive A).trans (by simp_rw [h0]; simp)) bot_le

/-- Under full support `[m.IsOpenPosMeasure]`, no nonempty open set has zero capacity. -/
theorem open_nonempty_not_isPolarZero [TopologicalSpace E] [OpensMeasurableSpace E]
    {m : Measure E} [m.IsOpenPosMeasure] (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) : ¬ ℰ.IsPolarZero U := by
  rw [isPolarZero_iff]; exact ne_of_gt ((hU.measure_pos m hne).trans_le (ℰ.measure_le_cap hU))

/-- Under full support `[m.IsOpenPosMeasure]`, two continuous functions that are `m`-a.e. equal
agree everywhere on `E`. -/
theorem eq_of_continuous_of_ae_eq [TopologicalSpace E]
    {m : Measure E} [m.IsOpenPosMeasure] {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hae : f =ᵐ[m] g) : f = g :=
  m.eq_of_ae_eq hae hf hg

/-- A function `u_tilde : E → ℝ` is `ℰ`-quasi-continuous if for every `ε > 0` there is an open
set `G` with `ℰ.cap G < ε` such that `u_tilde` is continuous on `Gᶜ`. -/
def IsQuasiContinuous [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    (u_tilde : E → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set E, IsOpen G ∧ ℰ.cap G < ε ∧ ContinuousOn u_tilde Gᶜ

/-- Definitional unfolding of `SymmetricDirichletForm.IsQuasiContinuous`. -/
theorem isQuasiContinuous_def [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    (u_tilde : E → ℝ) : ℰ.IsQuasiContinuous u_tilde =
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set E, IsOpen G ∧ ℰ.cap G < ε ∧ ContinuousOn u_tilde Gᶜ) := by rfl

/-- Characterization of `SymmetricDirichletForm.IsQuasiContinuous`. -/
@[simp, grind =]
theorem isQuasiContinuous_iff [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    (u_tilde : E → ℝ) : ℰ.IsQuasiContinuous u_tilde ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set E, IsOpen G ∧ ℰ.cap G < ε ∧ ContinuousOn u_tilde Gᶜ :=
  Iff.rfl

/-- Every continuous function is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.of_continuous [TopologicalSpace E] {ℰ : SymmetricDirichletForm m}
    {f : E → ℝ} (hf : Continuous f) : ℰ.IsQuasiContinuous f := fun _ hε ↦
  ⟨∅, isOpen_empty, by rw [ℰ.cap_empty]; exact hε, hf.continuousOn⟩

/-- Quasi-continuous `m`-a.e. equal functions agree outside a polar set (`IsPolarZero`). -/
theorem isPolarZero_eq_of_ae_eq [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    {u₁ u₂ : E → ℝ} (hu₁ : ℰ.IsQuasiContinuous u₁) (hu₂ : ℰ.IsQuasiContinuous u₂)
    (hae : u₁ =ᵐ[m] u₂) : ℰ.IsPolarZero {x | u₁ x ≠ u₂ x} := by
  classical
  rw [isPolarZero_iff]; by_contra hne
  obtain ⟨ε, hε0, hle_self⟩ : ∃ ε : ℝ≥0∞, 0 < ε ∧ ε ≤ ℰ.cap {x | u₁ x ≠ u₂ x} :=
    if htop : ℰ.cap {x | u₁ x ≠ u₂ x} = ⊤ then ⟨1, zero_lt_one, htop ▸ le_top⟩
    else ⟨_, pos_iff_ne_zero.mpr hne, le_rfl⟩
  obtain ⟨G₁, hG₁o, hG₁c, hG₁u⟩ := hu₁ (ε / 2) (ENNReal.half_pos hε0.ne')
  obtain ⟨G₂, hG₂o, hG₂c, hG₂u⟩ := hu₂ (ε / 2) (ENNReal.half_pos hε0.ne')
  let G : Set E := G₁ ∪ G₂; have hGo : IsOpen G := hG₁o.union hG₂o
  have hGc : ℰ.cap G < ε := (ℰ.cap_union_le hG₁o hG₂o).trans_lt
    ((ENNReal.add_lt_add hG₁c hG₂c).trans_eq (ENNReal.add_halves ε))
  have hcont_diff : ContinuousOn (fun x ↦ u₁ x - u₂ x) Gᶜ :=
    (hG₁u.mono (compl_subset_compl.mpr subset_union_left)).sub
      (hG₂u.mono (compl_subset_compl.mpr subset_union_right))
  obtain ⟨W, hWo, hWeq⟩ := isOpen_induced_iff.mp
    (hcont_diff.domRestrict.isOpen_preimage ({0} : Set ℝ)ᶜ isClosed_singleton.isOpen_compl)
  have hWG {x : E} (hxG : x ∉ G) : x ∈ W ↔ u₁ x ≠ u₂ x := by
    simpa [sub_ne_zero] using Set.ext_iff.mp hWeq ⟨x, hxG⟩
  have hadm_WG : ∀ᵐ x ∂m, x ∈ W → x ∈ G :=
    hae.mono fun x hx hxW ↦ by_contra fun hxG ↦ (hWG hxG).mp hxW hx
  have hcap_WG : ℰ.openCap (W ∪ G) ≤ ℰ.openCap G := by
    rw [openCap_apply, openCap_apply]; refine le_iInf₂ fun w hw ↦ iInf₂_le w ?_
    filter_upwards [hw, hadm_WG] with x hwx hxWG hmem
    exact hmem.elim (fun h ↦ hwx (hxWG h)) hwx
  exact (hle_self.trans_lt ((ℰ.cap_mono fun x hx ↦
    if hxG : x ∈ G then Or.inr hxG else Or.inl ((hWG hxG).mpr hx)).trans_lt
    ((ℰ.cap_eq_openCap (hWo.union hGo)).symm ▸
      hcap_WG.trans_lt ((ℰ.cap_eq_openCap hGo).symm ▸ hGc)))).false

end SymmetricDirichletForm

end CapacityAndQuasiContinuity

namespace SymmetricDirichletForm

/-- **Existence of quasi-continuous modification**: for any regular symmetric Dirichlet form `ℰ`
on a topological space `(E, m)` with open sets measurable (no `IsOpenPosMeasure` needed), every
`u ∈ ℰ.domain` admits an `ℰ`-quasi-continuous representative `u_tilde =ᵐ[m] u`. -/
theorem exists_quasiContinuous_modification
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) (hReg : ℰ.IsRegular)
    (u : ℰ.domain) :
    ∃ u_tilde : E → ℝ, ℰ.IsQuasiContinuous u_tilde ∧ u_tilde =ᵐ[m] (u : E → ℝ) := by
  choose v f hvf_ae hvu_en using fun n : ℕ ↦ hReg.1 u ((1 / 16 : ℝ) ^ (n + 1)) (by positivity)
  have hdiff_en (n : ℕ) :
      ℰ.innerOne (v (n + 1) - v n) (v (n + 1) - v n) ≤ (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ n := by
    have hpar := ℰ.innerOne_parallelogram (v (n + 1) - u) (v n - u)
    have hpos := ℰ.innerOne_nonneg ((v (n + 1) - u) + (v n - u))
    have hpow1 : (1 / 16 : ℝ) ^ (n + 1 + 1) ≤ (1 / 16 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow2 : 4 * (1 / 16 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ n := by
      rw [pow_succ']; ring
    rw [show v (n + 1) - v n = (v (n + 1) - u) - (v n - u) by abel]
    linarith [(hvu_en (n + 1)).le, (hvu_en n).le]
  let G : ℕ → Set E := fun n ↦ {x : E | (1 / 2 : ℝ) ^ (n + 1) < |f (n + 1) x - f n x|}
  have hG_open (n : ℕ) : IsOpen (G n) :=
    isOpen_lt continuous_const ((f (n + 1)).continuous.sub (f n).continuous).abs
  have hG_cap (n : ℕ) : ℰ.cap (G n) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
    have hae : (fun x ↦ f (n + 1) x - f n x) =ᵐ[m] ((v (n + 1) - v n : ℰ.domain) : E → ℝ) := by
      filter_upwards [hvf_ae (n + 1), hvf_ae n,
        Lp.coeFn_sub (v (n + 1) : Lp ℝ 2 m) (v n : Lp ℝ 2 m)] with x hx1 hx2 hsub
      change f (n + 1) x - f n x = ((v (n + 1) : Lp ℝ 2 m) - (v n : Lp ℝ 2 m)) x
      rw [hsub, Pi.sub_apply, hx1, hx2]
    refine (ℰ.chebyshev_cap_le ((f (n + 1)).continuous.sub (f n).continuous) hae
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))).trans (ENNReal.ofReal_le_ofReal ?_)
    have hden : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num; rw [pow_succ']
    have hsq : (1 / 16 : ℝ) ^ n = (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [hden, div_le_iff₀ (by positivity)]; linarith [hdiff_en n]
  let U : ℕ → Set E := fun k ↦ ⋃ n, G (k + n)
  have hU_open (k : ℕ) : IsOpen (U k) := isOpen_iUnion fun n ↦ hG_open (k + n)
  have hU_cap (k : ℕ) : ℰ.cap (U k) ≤ ENNReal.ofReal ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k) := by
    have hsum : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (k + n)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        fun _ _ h ↦ by omega
    calc ℰ.cap (U k) ≤ ∑' n, ℰ.cap (G (k + n)) := ℰ.cap_countable_subadditive (fun n ↦ G (k + n))
      _ ≤ ∑' n, ENNReal.ofReal ((1 / 4 : ℝ) ^ (k + n)) := tsum_le_tsum fun n ↦ hG_cap (k + n)
      _ = ENNReal.ofReal (∑' n, (1 / 4 : ℝ) ^ (k + n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
      _ = ENNReal.ofReal ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k) := by
          simp_rw [pow_add]
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          congr 1; norm_num; ring
  let u_tilde : E → ℝ := fun x ↦ limUnder atTop (fun n ↦ f n x)
  have hnot (k : ℕ) {x : E} (hx : x ∈ (U k)ᶜ) (j : ℕ) (hj : k ≤ j) :
      |f (j + 1) x - f j x| ≤ (1 / 2 : ℝ) ^ (j + 1) :=
    le_of_not_gt fun hlt ↦ hx (mem_iUnion.mpr ⟨j - k, by rwa [show k + (j - k) = j by omega]⟩)
  have hconv_Uk (k : ℕ) (x : E) (hx : x ∈ (U k)ᶜ) :
      Tendsto (fun n ↦ f n x) atTop (𝓝 (u_tilde x)) := by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 1
      (by norm_num) (f := fun j ↦ f (k + j) x) fun j ↦ by
        rw [Real.dist_eq, one_mul, ← add_assoc, abs_sub_comm]
        exact (hnot k hx (k + j) (by omega)).trans
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)))
    exact tendsto_nhds_limUnder
      ⟨L, (tendsto_add_atTop_iff_nat k).mp (by simpa [add_comm k] using hL)⟩
  have hu_unif (k : ℕ) : TendstoUniformlyOn (fun n x ↦ f n x) u_tilde atTop (U k)ᶜ := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨max k N, fun n hn x hx ↦ ?_⟩
    have htail (m : ℕ) : |f (n + m) x - f n x| ≤ (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have htri := abs_sub_le (f (n + (m + 1)) x) (f (n + m) x) (f n x)
        have hstep := hnot k hx (n + m) (by omega)
        have hhalf : (1 / 2 : ℝ) ^ (n + m) = 2 * (1 / 2 : ℝ) ^ (n + m + 1) := by
          rw [pow_succ']; ring
        rw [show n + (m + 1) = n + m + 1 by omega] at htri ⊢; linarith
    have hle := le_of_tendsto (by
      simp_rw [add_comm n]
      exact (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
        ((tendsto_add_atTop_iff_nat n).mpr (hconv_Uk k x hx)) :
      Tendsto (fun m ↦ |f (n + m) x - f n x|) atTop (𝓝 |u_tilde x - f n x|))
      (Eventually.of_forall fun m ↦ (htail m).trans (sub_le_self _ (by positivity)))
    rw [Real.dist_eq]; exact hle.trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num)
      ((le_max_right k N).trans hn)).trans_lt hN)
  have hcap_tendsto : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by
      simpa using (tendsto_const_nhds (x := (4 / 3 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)))
  refine ⟨u_tilde, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (hcap_tendsto.eventually (eventually_lt_nhds hε)).exists
    exact ⟨U k, hU_open k, (hU_cap k).trans_lt hk,
      (hu_unif k).continuousOn (Frequently.of_forall fun n ↦ (f n).continuous.continuousOn)⟩
  · have hlim_lp : Tendsto (fun n ↦ (v n : Lp ℝ 2 m)) atTop (𝓝 (u : Lp ℝ 2 m)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ :=
        exists_pow_lt_of_lt_one (sq_pos_of_pos hε) (by norm_num : (1 / 16 : ℝ) < 1)
      refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, ← Submodule.coe_sub]
      have h1 := (ℰ.lp_norm_sq_le_innerOne (v n - u)).trans_lt (hvu_en n)
      have h2 := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 16 : ℝ) ≤ 1)
        (by omega : N ≤ n + 1)
      nlinarith [norm_nonneg ((v n - u : ℰ.domain) : Lp ℝ 2 m)]
    obtain ⟨σ, hσ_mono, hσ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim_lp).exists_seq_tendsto_ae
    have hnot_Z : ∀ᵐ x ∂m, x ∉ ⋂ k : ℕ, U k := ae_iff.mpr (by
      simpa only [not_not, Set.ofPred_mem_eq] using le_antisymm (le_of_tendsto_of_tendsto'
        tendsto_const_nhds hcap_tendsto fun k ↦ (measure_mono (iInter_subset U k)).trans
          ((ℰ.measure_le_cap (hU_open k)).trans (hU_cap k))) bot_le)
    filter_upwards [hσ_ae, hnot_Z, ae_all_iff.mpr hvf_ae] with x hxσ hxZ hfx
    obtain ⟨k, hxk⟩ := by simpa [mem_iInter, not_forall] using hxZ
    exact tendsto_nhds_unique ((hconv_Uk k x hxk).comp hσ_mono.tendsto_atTop)
      (hxσ.congr fun i ↦ hfx (σ i))

end SymmetricDirichletForm

end ProbabilityTheory
