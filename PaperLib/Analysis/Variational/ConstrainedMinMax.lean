/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.UnitInterval

import PaperLib.Analysis.Variational.SzulkinMinMax
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Constrained Critical-Point Theory: Banach Lagrange Multipliers and Sphere Minimax

This module establishes two classical constrained variational principles in infinite-dimensional
real normed and Banach spaces under standard Lean axioms:

1. **Chang's Banach Lagrange Multiplier Theorem**
   (`Variational.exists_lagrange_multipliers_of_isLocalMinOn`,
   `Variational.exists_lagrange_multipliers_of_isLocalMaxOn`,
   `Variational.exists_lagrange_multipliers_of_isMinOn`,
   `Variational.exists_lagrange_multipliers_of_isMaxOn`):
   for a Fréchet-differentiable objective `h : X → ℝ` and finitely many strictly
   Fréchet-differentiable equality constraints `g : Fin m → X → ℝ` with linearly independent
   derivatives at a local or global extremum `x₀`, there exist real multipliers `lam : Fin m → ℝ`
   such that `h' + ∑ i, lam i • g' i = 0`.

2. **Homotopy-Stable Families and Ghoussoub's Minimax Principle on Normed Spheres**
   (`Variational.normSphere`, `Variational.sphereTangent`, `Variational.IsHomotopyStableFamily`,
   `Variational.constrainedDerivNorm`, `Variational.exists_constrained_ps_seq_of_homotopyStable`,
   `Variational.exists_constrained_ps_seq_of_homotopyStable_radial`,
   `Variational.exists_constrained_ps_seq_of_homotopyStable_tangent`,
   `Variational.exists_constrained_ps_seq_of_homotopyStable_empty`):
   for a real Banach space `X`, a real Hilbert space `Y`, a continuous linear map `Q : X →L[ℝ] Y`,
   and a `C¹` functional `Ψ` bounded below on the sphere `S_a = {u : X | ‖Q u‖ = a}` (`a > 0`),
   any minimizing sequence `D : ℕ → Set X` for a homotopy-stable family `ℱ` on `S_a` with closed
   boundary `B ⊆ S_a` satisfying `sup_B Ψ < c` yields a constrained Palais–Smale sequence
   `u : ℕ → X` on `S_a` with `Ψ (u n) → c`, `infDist (u n) (D n) → 0`, and vanishing tangential
   derivative norm.

3. **Concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**
   (`Variational.lagrange_multipliers_euclidean2_witness`,
   `Variational.constrained_minmax_circle_witness`).

## Main declarations

* `Variational.exists_lagrange_multipliers_of_isLocalMinOn`,
  `Variational.exists_lagrange_multipliers_of_isLocalMaxOn`,
  `Variational.exists_lagrange_multipliers_of_isMinOn`,
  `Variational.exists_lagrange_multipliers_of_isMaxOn`.
* `Variational.normSphere`, `Variational.sphereTangent`, `Variational.IsHomotopyStableFamily`,
  `Variational.constrainedDerivNorm`, `Variational.tendsto_constrainedDerivNorm_zero_iff`,
  `Variational.constrainedDerivNorm_fderiv_radial_eq`.
* `Variational.exists_constrained_ps_seq_of_homotopyStable_radial`,
  `Variational.exists_constrained_ps_seq_of_homotopyStable`,
  `Variational.exists_constrained_ps_seq_of_homotopyStable_tangent`,
  `Variational.exists_constrained_ps_seq_of_homotopyStable_empty`.
* `Variational.lagrange_multipliers_euclidean2_witness`,
  `Variational.constrained_minmax_circle_witness`.
-/

public section

noncomputable section

open Filter Set Topology Metric
open scoped InnerProductSpace BigOperators

namespace Variational

/-! ## Section 1: Chang's Banach Lagrange Multiplier Theorem -/

section LagrangeMultipliers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_dual_basis_of_linearIndependent {m : ℕ}
    {g' : Fin m → StrongDual ℝ X} (hlin : LinearIndependent ℝ g') :
    ∃ v : Fin m → X, ∀ i j, g' i (v j) = if i = j then 1 else 0 := by
  let T : X →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i ↦ g' i x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ_ne, hker⟩ :=
      (LinearMap.range T).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let e : Fin m → (Fin m → ℝ) := fun j i ↦ if i = j then 1 else 0
    let c : Fin m → ℝ := fun i ↦ φ (e i)
    have hsum_zero : ∑ i, c i • g' i = 0 := by
      ext x
      have hTx : φ (T x) = 0 := hker ⟨x, rfl⟩
      have hdecomp : T x = ∑ i, (g' i x) • e i := by
        ext j; simp [T, e, Finset.sum_apply]
      rw [hdecomp, map_sum] at hTx
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, zero_apply]
      simpa [c, map_smul, smul_eq_mul, mul_comm] using hTx
    have hc_zero : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hlin c hsum_zero
    apply hφ_ne
    apply LinearMap.ext
    intro y
    have hy : y = ∑ i, y i • e i := by ext j; simp [e, Finset.sum_apply]
    rw [hy, map_sum]
    simp [c, hc_zero]
  choose v hv using fun j : Fin m ↦ hsurj (fun i ↦ if i = j then 1 else 0)
  exact ⟨v, fun i j ↦ congrArg (fun f ↦ f i) (hv j)⟩

/-- **Chang's Banach Lagrange Multiplier Theorem** (local minimum form): if `h : X → ℝ` has Fréchet
derivative `h'` at `x₀ ∈ U` (`U` open), `g : Fin m → X → ℝ` vanishes at `x₀` with linearly
independent strict Fréchet derivatives `g' i` at `x₀`, and `x₀` is a local minimizer of `h` on
`{x ∈ U | ∀ i, g i x = 0}`, then there exist multipliers `lam : Fin m → ℝ` such that
`h' + ∑ i, lam i • g' i = 0`. -/
theorem exists_lagrange_multipliers_of_isLocalMinOn
    {U : Set X} (hU : IsOpen U) {m : ℕ}
    {h : X → ℝ} {g : Fin m → X → ℝ} {x₀ : X}
    (hx₀U : x₀ ∈ U) (hx₀g : ∀ i, g i x₀ = 0)
    {h' : StrongDual ℝ X} {g' : Fin m → StrongDual ℝ X}
    (hh' : HasFDerivAt h h' x₀)
    (hg' : ∀ i, HasStrictFDerivAt (g i) (g' i) x₀)
    (hlin : LinearIndependent ℝ g')
    (hmin : IsLocalMinOn h {x ∈ U | ∀ i, g i x = 0} x₀) :
    ∃ lam : Fin m → ℝ, h' + ∑ i, lam i • g' i = 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_dual_basis_of_linearIndependent hlin
  have hker : ∀ w : X, (∀ i, g' i w = 0) → h' w = 0 := by
    intro w hw
    let L : (ℝ × (Fin m → ℝ)) →L[ℝ] X :=
      (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight w +
        ∑ j : Fin m, ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))).smulRight (v j)
    let A : ℝ × (Fin m → ℝ) → X := fun p ↦ x₀ + L p
    let F : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun p ↦ (p.1, fun i ↦ g i (A p))
    have hA0 : A (0, 0) = x₀ := by simp [A, L]
    have hF0 : F (0, 0) = (0, 0) := Prod.ext rfl (funext fun i ↦ by simp [F, hA0, hx₀g])
    have hA_deriv : HasStrictFDerivAt A L (0, 0) := by
      simpa [A] using L.hasStrictFDerivAt.const_add x₀
    have hgA_deriv : ∀ i : Fin m,
        HasStrictFDerivAt (fun p ↦ g i (A p))
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))) (0, 0) := by
      intro i
      have hg'A : HasStrictFDerivAt (g i) (g' i) (A (0, 0)) := by rw [hA0]; exact hg' i
      have heq : (g' i).comp L =
          (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) := by
        apply ContinuousLinearMap.ext
        rintro ⟨t, s⟩
        simp [L, hw i, hv i]
      exact heq ▸ hg'A.comp (0, 0) hA_deriv
    have hF_deriv : HasStrictFDerivAt F
        ((ContinuousLinearEquiv.refl ℝ (ℝ × (Fin m → ℝ)) :
          (ℝ × (Fin m → ℝ)) →L[ℝ] (ℝ × (Fin m → ℝ)))) (0, 0) := by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).hasStrictFDerivAt (x := (0, 0))
      have h2 := hasStrictFDerivAt_pi'' hgA_deriv
      have heq : (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).prod
            (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) =
          (ContinuousLinearEquiv.refl ℝ (ℝ × (Fin m → ℝ)) :
            (ℝ × (Fin m → ℝ)) →L[ℝ] (ℝ × (Fin m → ℝ))) := by
        apply ContinuousLinearMap.ext
        rintro ⟨t, s⟩
        rfl
      exact heq ▸ h1.prodMk h2
    let F_inv := hF_deriv.localInverse F (ContinuousLinearEquiv.refl ℝ (ℝ × (Fin m → ℝ))) (0, 0)
    have hFinv_0 : F_inv (0, 0) = (0, 0) := by simpa [hF0] using hF_deriv.localInverse_apply_image
    have hFinv_deriv : HasStrictFDerivAt F_inv
        (ContinuousLinearEquiv.refl ℝ (ℝ × (Fin m → ℝ)) :
          (ℝ × (Fin m → ℝ)) →L[ℝ] (ℝ × (Fin m → ℝ))) (0, 0) := by
      simpa [hF0] using hF_deriv.to_localInverse
    have hFinv_right : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : Fin m → ℝ)), F (F_inv y) = y := by
      simpa [hF0] using hF_deriv.eventually_right_inverse
    let α : ℝ → ℝ × (Fin m → ℝ) := fun t ↦ F_inv (t, 0)
    let c : ℝ → X := fun t ↦ A (α t)
    have hc0 : c 0 = x₀ := by simp [c, α, hFinv_0, hA0]
    have hα_deriv : HasDerivAt α ((1 : ℝ), (0 : Fin m → ℝ)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ (t, (0 : Fin m → ℝ))) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : Fin m → ℝ))
      change HasDerivAt (F_inv ∘ fun t : ℝ ↦ (t, (0 : Fin m → ℝ))) (1, 0) 0
      simpa using hFinv_deriv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have hc_deriv : HasDerivAt c w 0 := by
      have hLw : L (1, 0) = w := by simp [L]
      have hA_α : HasFDerivAt A L (α 0) := by
        rw [show α 0 = (0, 0) from hFinv_0]
        exact hA_deriv.hasFDerivAt
      change HasDerivAt (A ∘ α) w 0
      simpa [hLw] using hA_α.comp_hasDerivAt (0 : ℝ) hα_deriv
    have hhc_deriv : HasDerivAt (h ∘ c) (h' w) 0 := by
      have hh'_c : HasFDerivAt h h' (c 0) := by rw [hc0]; exact hh'
      exact hh'_c.comp_hasDerivAt (0 : ℝ) hc_deriv
    have hc_mem_S : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ {x ∈ U | ∀ i, g i x = 0} := by
      have hline_tend : Tendsto (fun t : ℝ ↦ (t, (0 : Fin m → ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto
      have hg_zero : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, g i (c t) = 0 := by
        filter_upwards [hline_tend.eventually hFinv_right] with t ht i
        simpa [F, c, α] using congrArg (fun p : ℝ × (Fin m → ℝ) ↦ p.2 i) ht
      have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
        (hc0 ▸ hc_deriv.continuousAt.tendsto).eventually (hU.mem_nhds hx₀U)
      filter_upwards [hU_ev, hg_zero] with t htU htg
      exact ⟨htU, htg⟩
    have hc_min : IsLocalMin (h ∘ c) 0 := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
      filter_upwards [(hc0 ▸ hc_deriv.continuousAt.tendsto).eventually hmin, hc_mem_S]
        with t ht htS
      simpa [Function.comp_apply, hc0] using ht htS
    exact hc_min.hasDerivAt_eq_zero hhc_deriv
  refine ⟨fun i ↦ -h' (v i), ?_⟩
  ext x
  let w : X := x - ∑ j : Fin m, (g' j x) • v j
  have hw : ∀ i, g' i w = 0 := fun i ↦ by simp [w, map_sum, hv i]
  have hhw := hker w hw
  simp only [w, map_sub, map_sum, map_smul, smul_eq_mul] at hhw
  simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, zero_apply]
  have hrew : ∑ i : Fin m, -h' (v i) * g' i x = -∑ i : Fin m, g' i x * h' (v i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Local maximum form of Chang's Banach Lagrange Multiplier Theorem. -/
theorem exists_lagrange_multipliers_of_isLocalMaxOn
    {U : Set X} (hU : IsOpen U) {m : ℕ}
    {h : X → ℝ} {g : Fin m → X → ℝ} {x₀ : X}
    (hx₀U : x₀ ∈ U) (hx₀g : ∀ i, g i x₀ = 0)
    {h' : StrongDual ℝ X} {g' : Fin m → StrongDual ℝ X}
    (hh' : HasFDerivAt h h' x₀)
    (hg' : ∀ i, HasStrictFDerivAt (g i) (g' i) x₀)
    (hlin : LinearIndependent ℝ g')
    (hmax : IsLocalMaxOn h {x ∈ U | ∀ i, g i x = 0} x₀) :
    ∃ lam : Fin m → ℝ, h' + ∑ i, lam i • g' i = 0 := by
  obtain ⟨lam, hlam⟩ :=
    exists_lagrange_multipliers_of_isLocalMinOn hU hx₀U hx₀g hh'.neg hg' hlin hmax.neg
  refine ⟨-lam, neg_eq_zero.mp (Eq.trans ?_ hlam)⟩
  ext x
  simp [Finset.sum_neg_distrib]
  ring

/-- Global minimum form of Chang's Banach Lagrange Multiplier Theorem. -/
theorem exists_lagrange_multipliers_of_isMinOn
    {U : Set X} (hU : IsOpen U) {m : ℕ}
    {h : X → ℝ} {g : Fin m → X → ℝ} {x₀ : X}
    (hx₀U : x₀ ∈ U) (hx₀g : ∀ i, g i x₀ = 0)
    {h' : StrongDual ℝ X} {g' : Fin m → StrongDual ℝ X}
    (hh' : HasFDerivAt h h' x₀)
    (hg' : ∀ i, HasStrictFDerivAt (g i) (g' i) x₀)
    (hlin : LinearIndependent ℝ g')
    (hmin : IsMinOn h {x ∈ U | ∀ i, g i x = 0} x₀) :
    ∃ lam : Fin m → ℝ, h' + ∑ i, lam i • g' i = 0 :=
  exists_lagrange_multipliers_of_isLocalMinOn hU hx₀U hx₀g hh' hg' hlin hmin.isLocalMinOn

/-- Global maximum form of Chang's Banach Lagrange Multiplier Theorem. -/
theorem exists_lagrange_multipliers_of_isMaxOn
    {U : Set X} (hU : IsOpen U) {m : ℕ}
    {h : X → ℝ} {g : Fin m → X → ℝ} {x₀ : X}
    (hx₀U : x₀ ∈ U) (hx₀g : ∀ i, g i x₀ = 0)
    {h' : StrongDual ℝ X} {g' : Fin m → StrongDual ℝ X}
    (hh' : HasFDerivAt h h' x₀)
    (hg' : ∀ i, HasStrictFDerivAt (g i) (g' i) x₀)
    (hlin : LinearIndependent ℝ g')
    (hmax : IsMaxOn h {x ∈ U | ∀ i, g i x = 0} x₀) :
    ∃ lam : Fin m → ℝ, h' + ∑ i, lam i • g' i = 0 :=
  exists_lagrange_multipliers_of_isLocalMaxOn hU hx₀U hx₀g hh' hg' hlin hmax.isLocalMaxOn

end LagrangeMultipliers

/-! ## Section 2: Normed Spheres, Tangent Spaces, and Homotopy-Stable Families -/

section SphereDefs

variable {X Y : Type*}

section NormSphere

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `Q`-sphere of radius `a` in `X`, defined by `{u : X | ‖Q u‖ = a}`. -/
def normSphere (Q : X →L[ℝ] Y) (a : ℝ) : Set X := {u : X | ‖Q u‖ = a}

/-- Definitional formula for `Variational.normSphere`. -/
theorem normSphere_def (Q : X →L[ℝ] Y) (a : ℝ) :
    normSphere Q a = {u : X | ‖Q u‖ = a} := by rw [normSphere]

@[simp, grind =]
theorem mem_normSphere_iff {Q : X →L[ℝ] Y} {a : ℝ} {u : X} :
    u ∈ normSphere Q a ↔ ‖Q u‖ = a := by rw [normSphere_def]; rfl

/-- Every `Q`-sphere `normSphere Q a` is closed in `X`. -/
theorem isClosed_normSphere (Q : X →L[ℝ] Y) (a : ℝ) : IsClosed (normSphere Q a) := by
  rw [normSphere_def]
  exact isClosed_eq (continuous_norm.comp Q.continuous) continuous_const

end NormSphere

section SphereTangent

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The tangent space to the `Q`-sphere at `u`, namely `{v : X | ⟪Q u, Q v⟫_ℝ = 0}`. -/
def sphereTangent (Q : X →L[ℝ] Y) (u : X) : Submodule ℝ X where
  carrier := {v : X | ⟪Q u, Q v⟫_ℝ = 0}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, map_add, inner_add_right] at hv hw ⊢
    linarith
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq, map_smul, real_inner_smul_right] at hv ⊢
    simp [hv]

/-- Carrier formula for `Variational.sphereTangent`. -/
theorem coe_sphereTangent (Q : X →L[ℝ] Y) (u : X) :
    (sphereTangent Q u : Set X) = {v : X | ⟪Q u, Q v⟫_ℝ = 0} := by rw [sphereTangent]; rfl

@[simp, grind =]
theorem mem_sphereTangent_iff {Q : X →L[ℝ] Y} {u v : X} :
    v ∈ sphereTangent Q u ↔ ⟪Q u, Q v⟫_ℝ = 0 := by
  rw [← SetLike.mem_coe, coe_sphereTangent]; rfl

/-- The tangent space `sphereTangent Q u` is closed in `X`. -/
theorem isClosed_sphereTangent (Q : X →L[ℝ] Y) (u : X) :
    IsClosed (sphereTangent Q u : Set X) := by
  rw [coe_sphereTangent]
  exact isClosed_eq ((innerSL ℝ (Q u)).continuous.comp Q.continuous) continuous_const

/-- Scaling `u` by a nonzero real scalar leaves `sphereTangent Q u` unchanged. -/
theorem sphereTangent_smul (Q : X →L[ℝ] Y) {c : ℝ} (hc : c ≠ 0) (u : X) :
    sphereTangent Q (c • u) = sphereTangent Q u := by
  ext v; simp [map_smul, real_inner_smul_left, hc]

/-- The constrained tangential derivative norm `‖L|_{T_u S}‖ = ‖L ∘ (sphereTangent Q u).subtypeL‖`
of a continuous linear functional `L : StrongDual ℝ X` at `u`. -/
def constrainedDerivNorm (Q : X →L[ℝ] Y) (L : StrongDual ℝ X) (u : X) : ℝ :=
  ‖L.comp (sphereTangent Q u).subtypeL‖

/-- Definitional formula for `Variational.constrainedDerivNorm`. -/
theorem constrainedDerivNorm_def (Q : X →L[ℝ] Y) (L : StrongDual ℝ X) (u : X) :
    constrainedDerivNorm Q L u = ‖L.comp (sphereTangent Q u).subtypeL‖ := by
  rw [constrainedDerivNorm]

/-- `Variational.constrainedDerivNorm` is always nonnegative. -/
theorem constrainedDerivNorm_nonneg (Q : X →L[ℝ] Y) (L : StrongDual ℝ X) (u : X) :
    0 ≤ constrainedDerivNorm Q L u := by
  rw [constrainedDerivNorm_def]; exact norm_nonneg _

/-- Pointwise tangential bound `|L v| ≤ constrainedDerivNorm Q L u * ‖v‖` for `v ∈ T_u S`. -/
theorem abs_apply_le_constrainedDerivNorm (Q : X →L[ℝ] Y) (L : StrongDual ℝ X) {u v : X}
    (hv : v ∈ sphereTangent Q u) :
    |L v| ≤ constrainedDerivNorm Q L u * ‖v‖ := by
  simpa [constrainedDerivNorm_def, Real.norm_eq_abs] using
    (L.comp (sphereTangent Q u).subtypeL).le_opNorm ⟨v, hv⟩

/-- Operator-norm characterization of `Variational.constrainedDerivNorm`. -/
theorem constrainedDerivNorm_le_iff (Q : X →L[ℝ] Y) (L : StrongDual ℝ X) (u : X) {C : ℝ}
    (hC : 0 ≤ C) :
    constrainedDerivNorm Q L u ≤ C ↔ ∀ v ∈ sphereTangent Q u, |L v| ≤ C * ‖v‖ := by
  rw [constrainedDerivNorm_def, ContinuousLinearMap.opNorm_le_iff hC]
  exact ⟨fun h v hv ↦ by simpa [Real.norm_eq_abs] using h ⟨v, hv⟩,
    fun h ⟨v, hv⟩ ↦ by simpa [Real.norm_eq_abs] using h v hv⟩

/-- The constrained derivative norm never exceeds the full dual norm `‖L‖`. -/
theorem constrainedDerivNorm_le_norm (Q : X →L[ℝ] Y) (L : StrongDual ℝ X) (u : X) :
    constrainedDerivNorm Q L u ≤ ‖L‖ :=
  (constrainedDerivNorm_le_iff Q L u (norm_nonneg L)).mpr fun v _ ↦ by
    simpa [Real.norm_eq_abs] using L.le_opNorm v

/-- Nonzero radial scaling of the basepoint leaves `Variational.constrainedDerivNorm` invariant. -/
theorem constrainedDerivNorm_smul (Q : X →L[ℝ] Y) (L : StrongDual ℝ X) {c : ℝ} (hc : c ≠ 0)
    (u : X) : constrainedDerivNorm Q L (c • u) = constrainedDerivNorm Q L u := by
  refine le_antisymm ?_ ?_
  · rw [constrainedDerivNorm_le_iff Q L (c • u) (constrainedDerivNorm_nonneg Q L u)]
    intro v hv; rw [sphereTangent_smul Q hc] at hv
    exact abs_apply_le_constrainedDerivNorm Q L hv
  · rw [constrainedDerivNorm_le_iff Q L u (constrainedDerivNorm_nonneg Q L (c • u))]
    intro v hv; rw [← sphereTangent_smul Q hc] at hv
    exact abs_apply_le_constrainedDerivNorm Q L hv

/-- Equivalence between `constrainedDerivNorm → 0` and uniform tangential vanishing. -/
theorem tendsto_constrainedDerivNorm_zero_iff (Q : X →L[ℝ] Y) (L : ℕ → StrongDual ℝ X)
    (u : ℕ → X) :
    Tendsto (fun n ↦ constrainedDerivNorm Q (L n) (u n)) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ v ∈ sphereTangent Q (u n), |L n v| ≤ ε * ‖v‖ := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro ht ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    filter_upwards [eventually_ge_atTop N] with n hn v hv
    have hlt : constrainedDerivNorm Q (L n) (u n) < ε := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (constrainedDerivNorm_nonneg Q (L n) (u n))] at hd
    exact (abs_apply_le_constrainedDerivNorm Q (L n) hv).trans
      (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg v))
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (constrainedDerivNorm_nonneg Q (L n) (u n))]
    have hle := (constrainedDerivNorm_le_iff Q (L n) (u n) (half_pos hε).le).mpr (hN n hn)
    linarith

private lemma fderiv_norm_comp_tangent (Q : X →L[ℝ] Y) {x v : X} (hx : Q x ≠ 0)
    (hv : v ∈ sphereTangent Q x) : fderiv ℝ (fun z ↦ ‖Q z‖) x v = 0 := by
  have hsq : HasFDerivAt (fun z ↦ ‖Q z‖ ^ 2) (2 • (innerSL ℝ (Q x)).comp Q) x :=
    Q.hasFDerivAt.norm_sq
  have hnd : DifferentiableAt ℝ (fun z ↦ ‖Q z‖) x := Q.differentiableAt.norm ℝ hx
  have hsq2 : HasFDerivAt (fun z ↦ ‖Q z‖ ^ 2)
      ((2 * ‖Q x‖) • fderiv ℝ (fun z ↦ ‖Q z‖) x) x := by
    simpa [pow_one, mul_comm] using hnd.hasFDerivAt.pow 2
  have heq := congrArg (fun L : StrongDual ℝ X ↦ L v) (hsq2.unique hsq)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    mem_sphereTangent_iff.mp hv, smul_zero, smul_eq_mul] at heq
  exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hx))

/-- On `normSphere Q a` (`a > 0`), the radial extension `x ↦ Ψ ((a / ‖Q x‖) • x)` has the same
constrained derivative norm as `Ψ`. -/
theorem constrainedDerivNorm_fderiv_radial_eq (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {Ψ : X → ℝ} {L : StrongDual ℝ X} {u : X} (hu : u ∈ normSphere Q a)
    (hΨ : HasFDerivAt Ψ L u) :
    constrainedDerivNorm Q (fderiv ℝ (fun x ↦ Ψ ((a / ‖Q x‖) • x)) u) u =
      constrainedDerivNorm Q L u := by
  have hQu_norm : ‖Q u‖ = a := mem_normSphere_iff.mp hu
  have hQu_ne : Q u ≠ 0 := norm_ne_zero_iff.mp (hQu_norm.trans_ne ha.ne')
  have hnd : DifferentiableAt ℝ (fun z ↦ ‖Q z‖) u := Q.differentiableAt.norm ℝ hQu_ne
  have hdiv_1d : HasDerivAt (fun r : ℝ ↦ a / r) (-a / ‖Q u‖ ^ 2) ‖Q u‖ := by
    simpa [zero_mul, zero_sub, mul_one] using
      (hasDerivAt_const ‖Q u‖ a).fun_div (hasDerivAt_id ‖Q u‖) (hQu_norm.trans_ne ha.ne')
  have hs_deriv : HasFDerivAt (fun z ↦ a / ‖Q z‖)
      ((-a / ‖Q u‖ ^ 2) • fderiv ℝ (fun z ↦ ‖Q z‖) u) u :=
    hdiv_1d.comp_hasFDerivAt u hnd.hasFDerivAt
  let π : X → X := fun z ↦ (a / ‖Q z‖) • z
  have hπ_diff : HasFDerivAt π
      ((a / ‖Q u‖) • ContinuousLinearMap.id ℝ X +
        ((-a / ‖Q u‖ ^ 2) • fderiv ℝ (fun z ↦ ‖Q z‖) u).smulRight u) u := by
    simpa [π, add_comm] using hs_deriv.fun_smul (hasFDerivAt_id u)
  have hπu : π u = u := by simp [π, hQu_norm, div_self ha.ne']
  have hΨ_π : HasFDerivAt Ψ L (π u) := by rwa [hπu]
  have hcomp := hΨ_π.comp u hπ_diff
  have htan_eq : ∀ v ∈ sphereTangent Q u,
      fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z)) u v = L v := fun v hv ↦ by
    change fderiv ℝ (Ψ ∘ π) u v = L v
    rw [hcomp.fderiv]
    simp [hQu_norm, div_self ha.ne', fderiv_norm_comp_tangent Q hQu_ne hv]
  refine le_antisymm ?_ ?_
  · rw [constrainedDerivNorm_le_iff Q _ u (constrainedDerivNorm_nonneg Q L u)]
    intro v hv; rw [htan_eq v hv]; exact abs_apply_le_constrainedDerivNorm Q L hv
  · rw [constrainedDerivNorm_le_iff Q _ u (constrainedDerivNorm_nonneg Q _ u)]
    intro v hv; rw [← htan_eq v hv]; exact abs_apply_le_constrainedDerivNorm Q _ hv

end SphereTangent

section HomotopyStable

variable [TopologicalSpace X]

/-- A family `ℱ` of subsets of `X` is *homotopy-stable* on `Yset` with boundary `B` if every
`A ∈ ℱ` is compact with `B ⊆ A ⊆ Yset`, and `ℱ` is preserved by every homotopy
`η : unitInterval × X → X` continuous on `Set.univ ×ˢ Yset` that starts at the identity on `Yset`,
fixes `B`, and maps `Set.univ ×ˢ Yset` into `Yset`. -/
def IsHomotopyStableFamily (Yset B : Set X) (ℱ : Set (Set X)) : Prop :=
  (∀ A ∈ ℱ, IsCompact A ∧ A ⊆ Yset ∧ B ⊆ A) ∧
  (∀ A ∈ ℱ, ∀ η : unitInterval × X → X,
    ContinuousOn η (Set.univ ×ˢ Yset) →
    (∀ x ∈ Yset, η (0, x) = x) →
    (∀ t : unitInterval, ∀ b ∈ B, η (t, b) = b) →
    (∀ t : unitInterval, ∀ x ∈ Yset, η (t, x) ∈ Yset) →
    (fun x ↦ η (1, x)) '' A ∈ ℱ)

/-- Definitional formula for `Variational.IsHomotopyStableFamily`. -/
theorem isHomotopyStableFamily_def (Yset B : Set X) (ℱ : Set (Set X)) :
    IsHomotopyStableFamily Yset B ℱ =
      ((∀ A ∈ ℱ, IsCompact A ∧ A ⊆ Yset ∧ B ⊆ A) ∧
      (∀ A ∈ ℱ, ∀ η : unitInterval × X → X,
        ContinuousOn η (Set.univ ×ˢ Yset) →
        (∀ x ∈ Yset, η (0, x) = x) →
        (∀ t : unitInterval, ∀ b ∈ B, η (t, b) = b) →
        (∀ t : unitInterval, ∀ x ∈ Yset, η (t, x) ∈ Yset) →
        (fun x ↦ η (1, x)) '' A ∈ ℱ)) := by rw [IsHomotopyStableFamily]

@[simp, grind =]
theorem isHomotopyStableFamily_iff {Yset B : Set X} {ℱ : Set (Set X)} :
    IsHomotopyStableFamily Yset B ℱ ↔
      (∀ A ∈ ℱ, IsCompact A ∧ A ⊆ Yset ∧ B ⊆ A) ∧
      (∀ A ∈ ℱ, ∀ η : unitInterval × X → X,
        ContinuousOn η (Set.univ ×ˢ Yset) →
        (∀ x ∈ Yset, η (0, x) = x) →
        (∀ t : unitInterval, ∀ b ∈ B, η (t, b) = b) →
        (∀ t : unitInterval, ∀ x ∈ Yset, η (t, x) ∈ Yset) →
        (fun x ↦ η (1, x)) '' A ∈ ℱ) := by rw [isHomotopyStableFamily_def]

end HomotopyStable

end SphereDefs

/-! ## Section 3: Ghoussoub's Minimax Principle on Normed Spheres -/

section GhoussoubSphereMinMax

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private def spherePenalty (a r : ℝ) : ℝ := (r - a) ^ 2 / (r - a / 2)

private lemma spherePenalty_nonneg {a r : ℝ} (hr : a / 2 < r) : 0 ≤ spherePenalty a r :=
  div_nonneg (sq_nonneg _) (sub_pos.mpr hr).le

private lemma hasDerivAt_spherePenalty {a r : ℝ} (hr : a / 2 < r) :
    HasDerivAt (spherePenalty a) (r * (r - a) / (r - a / 2) ^ 2) r := by
  have hden : r - a / 2 ≠ 0 := (sub_pos.mpr hr).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (r - a)) r := by
    simpa [pow_one] using ((hasDerivAt_id r).sub_const a).fun_pow 2
  have h2 : HasDerivAt (fun t : ℝ ↦ t - a / 2) 1 r := (hasDerivAt_id r).sub_const (a / 2)
  refine (h1.fun_div h2 hden).congr_deriv ?_
  field_simp [hden]; ring

private lemma contDiffOn_penalized (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a) (K : ℝ)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 (fun x ↦ Ψ ((a / ‖Q x‖) • x)) {x : X | 0 < ‖Q x‖}) :
    ContDiffOn ℝ 1 (fun x ↦ Ψ ((a / ‖Q x‖) • x) + K * spherePenalty a ‖Q x‖)
      {x : X | a / 2 < ‖Q x‖} := by
  have hsub : {x : X | a / 2 < ‖Q x‖} ⊆ {x : X | 0 < ‖Q x‖} := fun _ hx ↦ lt_trans (half_pos ha) hx
  have hnorm : ContDiffOn ℝ 1 (fun x ↦ ‖Q x‖) {x : X | a / 2 < ‖Q x‖} :=
    Q.contDiff.contDiffOn.norm ℝ fun _ hx ↦ norm_pos_iff.mp (hsub hx)
  have hpen : ContDiffOn ℝ 1 (fun x ↦ spherePenalty a ‖Q x‖) {x : X | a / 2 < ‖Q x‖} :=
    ((hnorm.sub contDiffOn_const).pow 2).div (hnorm.sub contDiffOn_const) fun _ hx ↦
      (sub_pos.mpr hx).ne'
  exact (hΨ.mono hsub).add (contDiffOn_const.mul hpen)

private def sphereSzulkinFunctional (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a) {K : ℝ} (hK : 0 < K)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 (fun x ↦ Ψ ((a / ‖Q x‖) • x)) {x : X | 0 < ‖Q x‖})
    {m₀ : ℝ} (hm₀ : ∀ u ∈ normSphere Q a, m₀ ≤ Ψ u)
    (hne : ({x : X | a / 2 < ‖Q x‖}).Nonempty) :
    TauCeti.SzulkinFunctional X where
  psi := 0
  phiFun x := Ψ ((a / ‖Q x‖) • x) + K * spherePenalty a ‖Q x‖
  domPhi := {x : X | a / 2 < ‖Q x‖}
  isOpen_domPhi := isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
  nonempty_dom := let ⟨x₀, hx₀⟩ := hne; ⟨x₀, by simp, hx₀⟩
  psi_ne_bot _ := EReal.zero_ne_bot
  convex_epigraph_psi := by
    intro p hp q hq s t hs ht _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
    change 0 ≤ s * p.2 + t * q.2; positivity
  lowerSemicontinuous_psi := lowerSemicontinuous_const
  continuousOn_psi_of_isCompact _ _ _ := continuousOn_const
  locallyLipschitzOn_phiFun := by
    have hU : IsOpen {x : X | a / 2 < ‖Q x‖} :=
      isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
    intro x hx
    obtain ⟨L, t, ht, hlip⟩ :=
      ((contDiffOn_penalized Q ha K hΨ).contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hlip⟩
  tendsto_boundary := by
    intro x hx htend
    have hU : IsOpen {z : X | a / 2 < ‖Q z‖} :=
      isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
    have hfr_norm : ∀ y ∈ frontier {z : X | a / 2 < ‖Q z‖}, ‖Q y‖ = a / 2 := fun y hy ↦ by
      have hcl_sub : closure {z : X | a / 2 < ‖Q z‖} ⊆ {z : X | a / 2 ≤ ‖Q z‖} :=
        closure_minimal (fun _ hz ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz)))
          (isClosed_le continuous_const (continuous_norm.comp Q.continuous))
      have hcl : a / 2 ≤ ‖Q y‖ := hcl_sub hy.1
      have hnot : ¬ a / 2 < ‖Q y‖ := by
        have h2 := hy.2; rwa [hU.interior_eq] at h2
      linarith
    have hnorm_tend : Tendsto (fun n ↦ ‖Q (x n)‖) atTop (𝓝 (a / 2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpos : (0 : ENNReal) < ENNReal.ofReal (ε / (‖Q‖ + 1)) :=
        ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨y, hy_fr, hy_edist⟩ := Metric.infEDist_lt_iff.mp (hN n hn)
      have hdist_lt : dist (x n) y < ε / (‖Q‖ + 1) := by
        rw [edist_dist] at hy_edist
        exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hε (by positivity))).mp hy_edist
      rw [Real.dist_eq, ← hfr_norm y hy_fr]
      calc |‖Q (x n)‖ - ‖Q y‖| ≤ ‖Q (x n - y)‖ := by rw [map_sub]; exact abs_norm_sub_norm_le _ _
        _ ≤ ‖Q‖ * dist (x n) y := by rw [dist_eq_norm]; exact Q.le_opNorm _
        _ ≤ ‖Q‖ * (ε / (‖Q‖ + 1)) := mul_le_mul_of_nonneg_left hdist_lt.le (norm_nonneg Q)
        _ < (‖Q‖ + 1) * (ε / (‖Q‖ + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hphi_atTop :
        Tendsto (fun n ↦ Ψ ((a / ‖Q (x n)‖) • x n) + K * spherePenalty a ‖Q (x n)‖)
          atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      have hnum_tend : Tendsto (fun n ↦ (‖Q (x n)‖ - a) ^ 2) atTop (𝓝 (a ^ 2 / 4)) := by
        convert (hnorm_tend.sub_const a).pow 2 using 2; ring
      have hden_tend : Tendsto (fun n ↦ ‖Q (x n)‖ - a / 2) atTop (𝓝 0) := by
        simpa using hnorm_tend.sub_const (a / 2)
      let B : ℝ := max 1 (M - m₀)
      have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
      have ha8 : a ^ 2 / 8 < a ^ 2 / 4 := by linarith [sq_pos_of_pos ha]
      filter_upwards [hnum_tend.eventually (lt_mem_nhds ha8),
        hden_tend.eventually (gt_mem_nhds (by positivity : 0 < K * (a ^ 2 / 8) / B))]
        with n hnum hden
      have hQn_pos : 0 < ‖Q (x n)‖ := lt_trans (half_pos ha) (hx n).2
      have hπ_mem : (a / ‖Q (x n)‖) • x n ∈ normSphere Q a := by
        rw [mem_normSphere_iff, map_smul, norm_smul,
          Real.norm_of_nonneg (div_nonneg ha.le hQn_pos.le)]
        exact div_mul_cancel₀ a hQn_pos.ne'
      have hpen_ge : B ≤ K * spherePenalty a ‖Q (x n)‖ := by
        rw [spherePenalty, mul_div_assoc', le_div_iff₀ (sub_pos.mpr (hx n).2)]
        have h1 : B * (‖Q (x n)‖ - a / 2) ≤ K * (a ^ 2 / 8) := by
          have hlt := mul_lt_mul_of_pos_left hden hB_pos
          rw [mul_div_cancel₀ _ hB_pos.ne'] at hlt
          exact hlt.le
        exact h1.trans (mul_le_mul_of_nonneg_left hnum.le hK.le)
      linarith [hm₀ _ hπ_mem, le_max_right (1 : ℝ) (M - m₀)]
    simpa using EReal.tendsto_coe_nhds_top_iff.mpr hphi_atTop

omit [NormedSpace ℝ X] in
private lemma homotopy_concat {U B A₀ : Set X} {γ η : unitInterval × X → X}
    (hγ_cont : Continuous γ) (hγ_0 : ∀ x, γ (0, x) = x)
    (hγ_B : ∀ t : unitInterval, ∀ b ∈ B, γ (t, b) = b)
    (hγ_U : ∀ t : unitInterval, ∀ x ∈ A₀, γ (t, x) ∈ U)
    (hη_cont : Continuous η) (hη_0 : ∀ x, η (0, x) = x)
    (hη_B : ∀ t : unitInterval, ∀ b ∈ B, η (t, b) = b)
    (hη_U : ∀ t : unitInterval, ∀ y ∈ (fun x ↦ γ (1, x)) '' A₀, η (t, y) ∈ U) :
    ∃ θ : unitInterval × X → X, Continuous θ ∧ (∀ x, θ (0, x) = x) ∧
      (∀ t : unitInterval, ∀ b ∈ B, θ (t, b) = b) ∧
      (∀ t : unitInterval, ∀ x ∈ A₀, θ (t, x) ∈ U) ∧
      (fun x ↦ θ (1, x)) '' A₀ = (fun y ↦ η (1, y)) '' ((fun x ↦ γ (1, x)) '' A₀) := by
  let s₁ : unitInterval → unitInterval := fun t ↦
    ⟨min 1 (2 * (t : ℝ)), ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩⟩
  let s₂ : unitInterval → unitInterval := fun t ↦
    ⟨max 0 (2 * (t : ℝ) - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩⟩
  have hs₁_cont : Continuous s₁ :=
    (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hs₂_cont : Continuous s₂ :=
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub
      continuous_const)).subtype_mk _
  let θ : unitInterval × X → X := fun p ↦
    if (p.1 : ℝ) ≤ 1 / 2 then γ (s₁ p.1, p.2) else η (s₂ p.1, γ (1, p.2))
  have hθ_cont : Continuous θ := by
    refine Continuous.if_le
      (hγ_cont.comp ((hs₁_cont.comp continuous_fst).prodMk continuous_snd))
      (hη_cont.comp ((hs₂_cont.comp continuous_fst).prodMk
        (hγ_cont.comp (continuous_const.prodMk continuous_snd))))
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro ⟨t, x⟩ htx
    dsimp only at htx
    have h1 : s₁ t = 1 := Subtype.ext (by simp [s₁]; linarith)
    have h2 : s₂ t = 0 := Subtype.ext (by simp [s₂]; linarith)
    simp [h1, h2, hη_0]
  refine ⟨θ, hθ_cont, ?_, ?_, ?_, ?_⟩
  · intro x
    have h0 : s₁ 0 = 0 := Subtype.ext (by simp [s₁])
    simp [θ, h0, hγ_0]
  · intro t b hb
    dsimp [θ]; split_ifs
    · exact hγ_B (s₁ t) b hb
    · rw [hγ_B 1 b hb, hη_B (s₂ t) b hb]
  · intro t x hx
    dsimp [θ]; split_ifs
    · exact hγ_U (s₁ t) x hx
    · exact hη_U (s₂ t) (γ (1, x)) (mem_image_of_mem _ hx)
  · have h2_one : s₂ 1 = 1 := Subtype.ext (by simp [s₂]; norm_num)
    rw [Set.image_image]
    refine Set.image_congr fun x _ ↦ ?_
    simp only [θ, Set.Icc.coe_one, h2_one]
    split_ifs with hle
    · norm_num at hle
    · rfl

private lemma radial_image_mem_of_homotopy (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {B : Set X} {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily (normSphere Q a) B ℱ)
    {A₀ : Set X} (hA₀ : A₀ ∈ ℱ) (hA₀_ne : A₀.Nonempty)
    {γ : unitInterval × X → X} (hγ_cont : Continuous γ) (hγ_0 : ∀ x, γ (0, x) = x)
    (hγ_B : ∀ t : unitInterval, ∀ b ∈ B, γ (t, b) = b)
    (hγ_U : ∀ t : unitInterval, ∀ x ∈ A₀, γ (t, x) ∈ {z : X | a / 2 < ‖Q z‖}) :
    (fun x ↦ (a / ‖Q (γ (1, x))‖) • γ (1, x)) '' A₀ ∈ ℱ := by
  let U : Set X := {z : X | a / 2 < ‖Q z‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
  have hA₀_comp : IsCompact A₀ := (hℱ.1 A₀ hA₀).1
  have hA₀_sub : A₀ ⊆ normSphere Q a := (hℱ.1 A₀ hA₀).2.1
  obtain ⟨W₁, W, _, hW_open, hW₁_univ, hA₀W, hUW⟩ :=
    generalized_tube_lemma isCompact_univ hA₀_comp (hU_open.preimage hγ_cont)
      (fun p hp ↦ hγ_U p.1 p.2 hp.2)
  obtain ⟨δ, hδ_pos, hthick⟩ := hA₀_comp.exists_thickening_subset_open hW_open hA₀W
  let χ : X → ℝ := fun x ↦ max 0 (1 - Metric.infDist x A₀ / δ)
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt A₀).div_const δ))
  have hχ_mem : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _,
      max_le zero_le_one (sub_le_self _ (div_nonneg Metric.infDist_nonneg hδ_pos.le))⟩
  have hχ_A₀ : ∀ x ∈ A₀, χ x = 1 := fun x hx ↦ by simp [χ, Metric.infDist_zero_of_mem hx]
  have hχ_notW : ∀ x, x ∉ W → χ x = 0 := fun x hx ↦ by
    have hge : δ ≤ Metric.infDist x A₀ := by
      by_contra hlt; push Not at hlt
      exact hx (hthick ((Metric.mem_thickening_iff_infDist_lt hA₀_ne).mpr hlt))
    exact max_eq_left (by rw [sub_nonpos, one_le_div hδ_pos]; exact hge)
  let τ : unitInterval × X → unitInterval := fun p ↦
    ⟨(p.1 : ℝ) * χ p.2, ⟨mul_nonneg p.1.2.1 (hχ_mem p.2).1,
      (mul_le_mul_of_nonneg_left (hχ_mem p.2).2 p.1.2.1).trans (by simpa using p.1.2.2)⟩⟩
  have hτ_cont : Continuous τ :=
    ((continuous_subtype_val.comp continuous_fst).mul (hχ_cont.comp continuous_snd)).subtype_mk _
  let γ' : unitInterval × X → X := fun p ↦ γ (τ p, p.2)
  have hγ'_cont : Continuous γ' := hγ_cont.comp (hτ_cont.prodMk continuous_snd)
  have hγ'_U : ∀ p : unitInterval × X, p.2 ∈ normSphere Q a → γ' p ∈ U := fun p hp ↦ by
    by_cases hpW : p.2 ∈ W
    · exact hUW ⟨hW₁_univ (Set.mem_univ _), hpW⟩
    · have hτ0 : τ p = 0 := Subtype.ext (by simp [τ, hχ_notW p.2 hpW])
      change γ (τ p, p.2) ∈ U; rw [hτ0, hγ_0]
      change a / 2 < ‖Q p.2‖; rw [mem_normSphere_iff.mp hp]; linarith
  let π : X → X := fun z ↦ (a / ‖Q z‖) • z
  have hπ_contOn : ContinuousOn π U :=
    (continuousOn_const.div (continuous_norm.comp Q.continuous).continuousOn
      (fun _ hz ↦ (lt_trans (half_pos ha) hz).ne')).smul continuousOn_id
  let eta : unitInterval × X → X := fun p ↦ π (γ' p)
  have heta_mem := hℱ.2 A₀ hA₀ eta
    (hπ_contOn.comp hγ'_cont.continuousOn fun p hp ↦ hγ'_U p hp.2)
    (fun x hx ↦ by
      have hτ0 : τ (0, x) = 0 := Subtype.ext (by simp [τ])
      change π (γ (τ (0, x), x)) = x; rw [hτ0, hγ_0]
      simp [π, mem_normSphere_iff.mp hx, div_self ha.ne'])
    (fun t b hb ↦ by
      have hbS : b ∈ normSphere Q a := hA₀_sub ((hℱ.1 A₀ hA₀).2.2 hb)
      change π (γ (τ (t, b), b)) = b; rw [hγ_B (τ (t, b)) b hb]
      simp [π, mem_normSphere_iff.mp hbS, div_self ha.ne'])
    (fun t x hx ↦ by
      have hQn_pos : 0 < ‖Q (γ' (t, x))‖ := lt_trans (half_pos ha) (hγ'_U (t, x) hx)
      change ‖Q ((a / ‖Q (γ' (t, x))‖) • γ' (t, x))‖ = a
      rw [map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hQn_pos.le)]
      exact div_mul_cancel₀ a hQn_pos.ne')
  convert heta_mem using 1
  refine Set.image_congr fun x hx ↦ ?_
  have hτ1 : τ (1, x) = 1 := Subtype.ext (by simp [τ, hχ_A₀ x hx])
  change π (γ (1, x)) = π (γ (τ (1, x), x)); rw [hτ1]

private lemma fderiv_radial_smul_eq (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a) {Ψ : X → ℝ}
    (hΨ : ContDiffOn ℝ 1 (fun z ↦ Ψ ((a / ‖Q z‖) • z)) {z : X | 0 < ‖Q z‖})
    {x : X} (hx : 0 < ‖Q x‖) (v : X) :
    fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z)) ((a / ‖Q x‖) • x) v =
      (‖Q x‖ / a) * fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z)) x v := by
  let Φ : X → ℝ := fun z ↦ Ψ ((a / ‖Q z‖) • z)
  let c : ℝ := a / ‖Q x‖
  have hc_pos : 0 < c := div_pos ha hx
  have hopen : IsOpen {z : X | 0 < ‖Q z‖} :=
    isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
  have hcx_mem : c • x ∈ {z : X | 0 < ‖Q z‖} := by
    change 0 < ‖Q (c • x)‖
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ a hx.ne']
    exact ha
  have hΦ_x : DifferentiableAt ℝ Φ x :=
    (hΨ.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero
  have hΦ_cx : DifferentiableAt ℝ Φ (c • x) :=
    (hΨ.contDiffAt (hopen.mem_nhds hcx_mem)).differentiableAt one_ne_zero
  have hev : (fun z ↦ Φ (c • z)) =ᶠ[𝓝 x] Φ := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    change Ψ ((a / ‖Q (c • z)‖) • (c • z)) = Ψ ((a / ‖Q z‖) • z)
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, smul_smul]
    congr 2; field_simp [hc_pos.ne', hz.ne']
  have hcomp : HasFDerivAt (fun z ↦ Φ (c • z)) (c • fderiv ℝ Φ (c • x)) x := by
    have h1 := hΦ_cx.hasFDerivAt.comp x (c • ContinuousLinearMap.id ℝ X).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext w; simp
  have hv := congrArg (fun L : StrongDual ℝ X ↦ L v)
    ((hcomp.congr_of_eventuallyEq hev.symm).unique hΦ_x.hasFDerivAt)
  simp only [smul_apply, smul_eq_mul] at hv
  have hmul : ‖Q x‖ / a * (c * fderiv ℝ Φ (c • x) v) = fderiv ℝ Φ (c • x) v := by
    dsimp [c]; field_simp [ha.ne', hx.ne']
  rw [← hmul, hv]

private lemma fderiv_penalized_tangent_eq (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a) (K : ℝ) {Ψ : X → ℝ}
    (hΨ : ContDiffOn ℝ 1 (fun z ↦ Ψ ((a / ‖Q z‖) • z)) {z : X | 0 < ‖Q z‖})
    {x : X} (hx : a / 2 < ‖Q x‖) {v : X} (hv : v ∈ sphereTangent Q x) :
    fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z) + K * spherePenalty a ‖Q z‖) x v =
      fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z)) x v := by
  have hopen : IsOpen {z : X | 0 < ‖Q z‖} :=
    isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
  have hx_pos : 0 < ‖Q x‖ := lt_trans (half_pos ha) hx
  have hQx_ne : Q x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  have hΦ_diff : DifferentiableAt ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z)) x :=
    (hΨ.contDiffAt (hopen.mem_nhds hx_pos)).differentiableAt one_ne_zero
  have hnd : DifferentiableAt ℝ (fun z ↦ ‖Q z‖) x := Q.differentiableAt.norm ℝ hQx_ne
  let q : ℝ → ℝ := fun r ↦ K * spherePenalty a r
  have hq : HasDerivAt q (K * (‖Q x‖ * (‖Q x‖ - a) / (‖Q x‖ - a / 2) ^ 2)) ‖Q x‖ :=
    (hasDerivAt_spherePenalty hx).const_mul K
  have hpen_deriv : HasFDerivAt (fun z ↦ K * spherePenalty a ‖Q z‖)
      ((K * (‖Q x‖ * (‖Q x‖ - a) / (‖Q x‖ - a / 2) ^ 2)) • fderiv ℝ (fun z ↦ ‖Q z‖) x) x := by
    simpa [q, Function.comp_def] using hq.comp_hasFDerivAt x hnd.hasFDerivAt
  rw [(hΦ_diff.hasFDerivAt.fun_add hpen_deriv).fderiv]
  simp [fderiv_norm_comp_tangent Q hQx_ne hv]

private lemma fderiv_penalized_radial_self (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a) (K : ℝ) {Ψ : X → ℝ}
    (hΨ : ContDiffOn ℝ 1 (fun z ↦ Ψ ((a / ‖Q z‖) • z)) {z : X | 0 < ‖Q z‖})
    {x : X} (hx : a / 2 < ‖Q x‖) :
    fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z) + K * spherePenalty a ‖Q z‖) x x =
      K * (‖Q x‖ ^ 2 * (‖Q x‖ - a) / (‖Q x‖ - a / 2) ^ 2) := by
  let phi : X → ℝ := fun z ↦ Ψ ((a / ‖Q z‖) • z) + K * spherePenalty a ‖Q z‖
  have hU_open : IsOpen {z : X | a / 2 < ‖Q z‖} :=
    isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
  have hphi_diff : DifferentiableAt ℝ phi x :=
    ((contDiffOn_penalized Q ha K hΨ).contDiffAt (hU_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ phi (t • x)) (fderiv ℝ phi x x) 1 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hphi1 : HasFDerivAt phi (fderiv ℝ phi x) ((1 : ℝ) • x) := by
      simpa [one_smul] using hphi_diff.hasFDerivAt
    exact hphi1.comp_hasDerivAt 1 hsmul
  have hx_pos : 0 < ‖Q x‖ := lt_trans (half_pos ha) hx
  have hev : (fun t : ℝ ↦ phi (t • x)) =ᶠ[𝓝 (1 : ℝ)]
      (fun t : ℝ ↦ Ψ ((a / ‖Q x‖) • x) + K * spherePenalty a (t * ‖Q x‖)) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have ht_pos : 0 < t := ht
    dsimp [phi]
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, smul_smul]
    congr 3; field_simp [ht_pos.ne', hx_pos.ne']
  have h1d : HasDerivAt (fun t : ℝ ↦ Ψ ((a / ‖Q x‖) • x) + K * spherePenalty a (t * ‖Q x‖))
      (K * (‖Q x‖ ^ 2 * (‖Q x‖ - a) / (‖Q x‖ - a / 2) ^ 2)) 1 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * ‖Q x‖) ‖Q x‖ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖Q x‖
    have hcomp := (hasDerivAt_spherePenalty (by simpa using hx)).comp 1 hmul
    exact ((hcomp.const_mul K).const_add (Ψ ((a / ‖Q x‖) • x))).congr_deriv (by ring)
  exact hline_deriv.unique (h1d.congr_of_eventuallyEq hev)

private lemma sphereSzulkinFunctional_dom_ball (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 (fun x ↦ Ψ ((a / ‖Q x‖) • x)) {x : X | 0 < ‖Q x‖})
    {m₀ c : ℝ} (hm₀ : ∀ u ∈ normSphere Q a, m₀ ≤ Ψ u)
    (hne : ({x : X | a / 2 < ‖Q x‖}).Nonempty) :
    ∃ δ₀ > 0, ∀ (K : ℝ) (hK1 : 1 ≤ K) (y : X),
      (sphereSzulkinFunctional Q ha (lt_of_lt_of_le one_pos hK1) hΨ hm₀ hne).action y ≤
        ((c + 1 : ℝ) : EReal) →
      Metric.closedBall y δ₀ ⊆ {x : X | a / 2 < ‖Q x‖} := by
  let η₀ : ℝ := min (a / 4) (a ^ 2 / (16 * max 1 (c + 1 - m₀)))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  let δ₀ : ℝ := η₀ / (2 * (‖Q‖ + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos hη₀_pos (by positivity)
  refine ⟨δ₀, hδ₀_pos, fun K hK1 y hy_le z hz ↦ ?_⟩
  let F := sphereSzulkinFunctional Q ha (lt_of_lt_of_le one_pos hK1) hΨ hm₀ hne
  have hyU : a / 2 < ‖Q y‖ := (F.mem_domAction_of_action_le hy_le).2
  have hact_y : F.action y = ((Ψ ((a / ‖Q y‖) • y) + K * spherePenalty a ‖Q y‖ : ℝ) : EReal) := by
    simpa [F, sphereSzulkinFunctional] using F.action_of_mem hyU
  rw [hact_y, EReal.coe_le_coe_iff] at hy_le
  have hQy_pos : 0 < ‖Q y‖ := lt_trans (half_pos ha) hyU
  have hπy : (a / ‖Q y‖) • y ∈ normSphere Q a := by
    rw [mem_normSphere_iff, map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hQy_pos.le)]
    exact div_mul_cancel₀ a hQy_pos.ne'
  have hpen_le : spherePenalty a ‖Q y‖ ≤ max 1 (c + 1 - m₀) := by
    have h1 : K * spherePenalty a ‖Q y‖ ≤ c + 1 - m₀ := by linarith [hm₀ _ hπy]
    exact ((le_mul_of_one_le_left (spherePenalty_nonneg hyU) hK1).trans h1).trans (le_max_right _ _)
  have hQy_margin : η₀ ≤ ‖Q y‖ - a / 2 := by
    by_cases hbig : 3 * a / 4 ≤ ‖Q y‖
    · exact (min_le_left _ _).trans (by linarith)
    · push Not at hbig
      have hsq_ge : a ^ 2 / 16 ≤ (‖Q y‖ - a) ^ 2 := by nlinarith
      have hmul : a ^ 2 / 16 ≤ max 1 (c + 1 - m₀) * (‖Q y‖ - a / 2) := by
        have := (div_le_iff₀ (sub_pos.mpr hyU)).mp hpen_le
        linarith
      have hdiv : a ^ 2 / (16 * max 1 (c + 1 - m₀)) ≤ ‖Q y‖ - a / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      exact (min_le_right _ _).trans hdiv
  have hdist_zy : ‖Q z - Q y‖ ≤ η₀ / 2 := by
    calc ‖Q z - Q y‖ = ‖Q (z - y)‖ := by rw [map_sub]
      _ ≤ ‖Q‖ * dist z y := by rw [dist_eq_norm]; exact Q.le_opNorm _
      _ ≤ (‖Q‖ + 1) * δ₀ := by
          exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) (norm_nonneg Q)).trans
            (mul_le_mul_of_nonneg_right (by linarith) hδ₀_pos.le)
      _ = η₀ / 2 := by dsimp [δ₀]; field_simp [show (0 : ℝ) < ‖Q‖ + 1 by positivity]
  have hrev : ‖Q y‖ - ‖Q z‖ ≤ ‖Q z - Q y‖ := by
    simpa [norm_sub_rev] using
      (le_abs_self (‖Q y‖ - ‖Q z‖)).trans (abs_norm_sub_norm_le (Q y) (Q z))
  change a / 2 < ‖Q z‖; linarith

private lemma sphere_approx_ps_step [CompleteSpace X] (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 (fun x ↦ Ψ ((a / ‖Q x‖) • x)) {x : X | 0 < ‖Q x‖})
    {B : Set X} (hB_cl : IsClosed B) (hB_sub : B ⊆ normSphere Q a)
    {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily (normSphere Q a) B ℱ)
    {c M m₀ δ₀ ε : ℝ} (hc_le : ∀ A ∈ ℱ, A.Nonempty ∧ c ≤ sSup (Ψ '' A))
    (hBM : ∀ b ∈ B, Ψ b ≤ M) (hm₀ : ∀ u ∈ normSphere Q a, m₀ ≤ Ψ u)
    (hU_ne : ({x : X | a / 2 < ‖Q x‖}).Nonempty)
    (hdom_ball : ∀ (K : ℝ) (hK1 : 1 ≤ K) (y : X),
      (sphereSzulkinFunctional Q ha (lt_of_lt_of_le one_pos hK1) hΨ hm₀ hU_ne).action y ≤
        ((c + 1 : ℝ) : EReal) →
      Metric.closedBall y δ₀ ⊆ {x : X | a / 2 < ‖Q x‖})
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hε_dom : ε ≤ δ₀) (hM_eps : M + ε ^ 2 < c)
    {A : Set X} (hA_mem : A ∈ ℱ) (hA_sub : ∀ x ∈ A, Ψ x ≤ c + ε ^ 2 / 16) :
    ∃ u : X, u ∈ normSphere Q a ∧
      c - 3 * ε ^ 2 / 2 ≤ Ψ u ∧ Ψ u ≤ c + ε ^ 2 / 8 ∧
      Metric.infDist u A ≤ 3 * ε / 2 ∧
      constrainedDerivNorm Q (fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z)) u) u ≤ 3 * ε / 2 := by
  classical
  let U : Set X := {x : X | a / 2 < ‖Q x‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
  have hS_sub_U : normSphere Q a ⊆ U := fun _ hx ↦ by
    change a / 2 < ‖Q _‖; rw [mem_normSphere_iff.mp hx]; linarith
  have hA_comp : IsCompact A := (hℱ.1 A hA_mem).1
  obtain ⟨R₀, hR₀⟩ := hA_comp.isBounded.subset_closedBall (0 : X)
  let R : ℝ := max 1 R₀
  have hA_norm : ∀ d ∈ A, ‖d‖ ≤ R := fun d hd ↦
    (show ‖d‖ ≤ R₀ by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hd).trans
      (le_max_right _ _)
  let C₀ : ℝ := max 0 (c + 1 - m₀) * (a / 2 + ‖Q‖)
  let K : ℝ := max 1 (C₀ * (2 * (R + 1) / (a * ε)) ^ 2)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK_ge1
  let F := sphereSzulkinFunctional Q ha hK_pos hΨ hm₀ hU_ne
  let M' : ℝ := (M + c) / 2
  have hMc : M < c := by nlinarith
  have hM'c : M' < c := by dsimp [M']; linarith
  let E : Set X := {x : X | x ∈ U ∧ M' ≤ F.phiFun x}
  let ℱ_hat : Set (Set X) :=
    {S : Set X | IsCompact S ∧ S ⊆ U ∧ B ⊆ S ∧
      ∃ A₀ ∈ ℱ, ∃ γ : unitInterval × X → X, Continuous γ ∧ (∀ x, γ (0, x) = x) ∧
        (∀ t : unitInterval, ∀ b ∈ B, γ (t, b) = b) ∧
        (∀ t : unitInterval, ∀ x ∈ A₀, γ (t, x) ∈ U) ∧ (fun x ↦ γ (1, x)) '' A₀ = S}
  have hℱ_hat_stab : ∀ S ∈ ℱ_hat, ∀ η : unitInterval × X → X, Continuous η →
      (∀ x : X, η (0, x) = x) → (∀ t : unitInterval, ∀ b ∈ B, η (t, b) = b) →
      (∀ t : unitInterval, ∀ x ∈ S, η (t, x) ∈ U) → (fun x ↦ η (1, x)) '' S ∈ ℱ_hat := by
    rintro S ⟨hS_comp, _, hBS, A₀, hA₀, γ, hγ_cont, hγ_0, hγ_B, hγ_U, rfl⟩ η hη_cont hη_0 hη_B hη_U
    obtain ⟨θ, hθ_cont, hθ_0, hθ_B, hθ_U, hθ_eq⟩ :=
      homotopy_concat hγ_cont hγ_0 hγ_B hγ_U hη_cont hη_0 hη_B hη_U
    exact ⟨hS_comp.image (hη_cont.comp (continuous_const.prodMk continuous_id)),
      by rintro _ ⟨y, hy, rfl⟩; exact hη_U 1 y hy,
      fun b hb ↦ ⟨b, hBS hb, hη_B 1 b hb⟩, A₀, hA₀, θ, hθ_cont, hθ_0, hθ_B, hθ_U, hθ_eq⟩
  have hπ_mem : ∀ S ∈ ℱ_hat, (fun x ↦ (a / ‖Q x‖) • x) '' S ∈ ℱ := by
    rintro S ⟨_, _, _, A₀, hA₀, γ, hγ_cont, hγ_0, hγ_B, hγ_U, rfl⟩
    rw [Set.image_image]
    exact radial_image_mem_of_homotopy Q ha hℱ hA₀ (hc_le A₀ hA₀).1 hγ_cont hγ_0 hγ_B hγ_U
  have hF_act : ∀ x ∈ U, F.action x = (F.phiFun x : EReal) := fun x hx ↦ by
    simpa [F, sphereSzulkinFunctional] using F.action_of_mem hx
  have hF_on_S : ∀ u ∈ normSphere Q a, F.phiFun u = Ψ u := fun u hu ↦ by
    simp [F, sphereSzulkinFunctional, spherePenalty, mem_normSphere_iff.mp hu, div_self ha.ne']
  have hc_le_F : ∀ S ∈ ℱ_hat, (c : EReal) ≤ sSup (F.action '' S) := fun S hS ↦ by
    have hπS := hπ_mem S hS
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    cases r with
    | bot => exact bot_le
    | top => exact False.elim (not_top_lt hr)
    | coe r₀ =>
      rw [EReal.coe_lt_coe_iff] at hr
      obtain ⟨_, ⟨_, ⟨x, hxS, rfl⟩, rfl⟩, hrx⟩ :=
        exists_lt_of_lt_csSup ((hc_le _ hπS).1.image Ψ) (hr.trans_le (hc_le _ hπS).2)
      have hxU : x ∈ U := hS.2.1 hxS
      have hle : (r₀ : EReal) ≤ F.action x := by
        rw [hF_act x hxU, EReal.coe_le_coe_iff]
        change r₀ ≤ Ψ ((a / ‖Q x‖) • x) + K * spherePenalty a ‖Q x‖
        linarith [mul_nonneg hK_pos.le (spherePenalty_nonneg hxU)]
      exact hle.trans (le_sSup (mem_image_of_mem _ hxS))
  have hdual : ∀ S ∈ ℱ_hat, ((S ∩ E) \ B).Nonempty := fun S hS ↦ by
    have hπS := hπ_mem S hS
    obtain ⟨_, ⟨_, ⟨x, hxS, rfl⟩, rfl⟩, hMx⟩ :=
      exists_lt_of_lt_csSup ((hc_le _ hπS).1.image Ψ) (hM'c.trans_le (hc_le _ hπS).2)
    have hxU : x ∈ U := hS.2.1 hxS
    refine ⟨x, ⟨hxS, hxU, ?_⟩, fun hxB ↦ ?_⟩
    · change M' ≤ Ψ ((a / ‖Q x‖) • x) + K * spherePenalty a ‖Q x‖
      linarith [mul_nonneg hK_pos.le (spherePenalty_nonneg hxU)]
    · have hQu : ‖Q x‖ = a := mem_normSphere_iff.mp (hB_sub hxB)
      dsimp only at hMx
      rw [hQu, div_self ha.ne', one_smul] at hMx
      have hMM' : M < M' := by dsimp [M']; linarith
      linarith [hBM x hxB]
  have hA_hat : A ∈ ℱ_hat := by
    obtain ⟨hcomp, hsub, hB⟩ := hℱ.1 A hA_mem
    exact ⟨hcomp, hsub.trans hS_sub_U, hB, A, hA_mem, Prod.snd, continuous_snd,
      fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ x hx ↦ hS_sub_U (hsub hx), by simp⟩
  obtain ⟨x, hx_dom, hx_ge, hx_le, ⟨d, hdA, hxd⟩, -, hx_clarke⟩ :=
    TauCeti.exists_szulkin_approx_critical_of_homotopyStable F hB_cl hℱ_hat_stab
      (hdom_ball K hK_ge1) hε_pos hε_le1 hε_dom hc_le_F hdual
      (fun b hb ↦ by
        rw [hF_act b (hS_sub_U (hB_sub hb)), hF_on_S b (hB_sub hb), EReal.coe_le_coe_iff]
        exact (hBM b hb).trans hMc.le)
      (Or.inr ⟨M, hM_eps, fun b hb ↦ by
        rw [hF_act b (hS_sub_U (hB_sub hb)), hF_on_S b (hB_sub hb), EReal.coe_le_coe_iff]
        exact hBM b hb⟩)
      hA_hat hA_comp (fun z hz ↦ by
        have hzS := (hℱ.1 A hA_mem).2.1 hz
        rw [hF_act z (hS_sub_U hzS), hF_on_S z hzS, EReal.coe_le_coe_iff]
        exact hA_sub z hz)
  have hxU : x ∈ U := hx_dom.2
  have hQx_pos : 0 < ‖Q x‖ := lt_trans (half_pos ha) hxU
  have hx_ge_r : c - ε ^ 2 / 2 ≤ F.phiFun x := by rwa [hF_act x hxU, EReal.coe_le_coe_iff] at hx_ge
  have hx_le_r : F.phiFun x ≤ c + ε ^ 2 / 8 := by rwa [hF_act x hxU, EReal.coe_le_coe_iff] at hx_le
  let u : X := (a / ‖Q x‖) • x
  have huS : u ∈ normSphere Q a := by
    rw [mem_normSphere_iff, map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hQx_pos.le)]
    exact div_mul_cancel₀ a hQx_pos.ne'
  have hnorm_x : ‖x‖ ≤ R + 1 := by
    have h1 : ‖x - d‖ ≤ ε / 2 := by rwa [← dist_eq_norm]
    have h2 : ‖x‖ ≤ ‖d‖ + ‖x - d‖ := by simpa [sub_add_cancel] using norm_add_le d (x - d)
    linarith [hA_norm d hdA]
  have hQx_upper : ‖Q x‖ - a / 2 ≤ a / 2 + ‖Q‖ := by
    have hdS : d ∈ normSphere Q a := (hℱ.1 A hA_mem).2.1 hdA
    have h1 : ‖Q x‖ - a ≤ ‖Q (x - d)‖ := by
      rw [← mem_normSphere_iff.mp hdS, map_sub]
      exact (le_abs_self _).trans (abs_norm_sub_norm_le (Q x) (Q d))
    have h2 : ‖Q (x - d)‖ ≤ ‖Q‖ * (ε / 2) :=
      (Q.le_opNorm _).trans (by
        rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hxd (norm_nonneg Q))
    nlinarith [norm_nonneg Q]
  have hK_sq : K * (‖Q x‖ - a) ^ 2 ≤ C₀ := by
    have hpen_bd : K * spherePenalty a ‖Q x‖ ≤ max 0 (c + 1 - m₀) := by
      have h1 : Ψ u + K * spherePenalty a ‖Q x‖ ≤ c + 1 := by
        change F.phiFun x ≤ c + 1; nlinarith
      exact (show K * spherePenalty a ‖Q x‖ ≤ c + 1 - m₀ by linarith [hm₀ u huS]).trans
        (le_max_right _ _)
    have hmul : K * (‖Q x‖ - a) ^ 2 ≤ max 0 (c + 1 - m₀) * (‖Q x‖ - a / 2) := by
      have hrew : K * (‖Q x‖ - a) ^ 2 / (‖Q x‖ - a / 2) = K * spherePenalty a ‖Q x‖ := by
        rw [spherePenalty, mul_div_assoc']
      rwa [← hrew, div_le_iff₀ (sub_pos.mpr hxU)] at hpen_bd
    exact hmul.trans (mul_le_mul_of_nonneg_left hQx_upper (le_max_left _ _))
  have hdist_factor : (2 * (R + 1) / a) * |‖Q x‖ - a| ≤ ε := by
    have hsq_le : ((2 * (R + 1) / a) * |‖Q x‖ - a|) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow, sq_abs]
      have hK_right : C₀ * (2 * (R + 1) / (a * ε)) ^ 2 ≤ K := le_max_right _ _
      have heq : (2 * (R + 1) / (a * ε)) ^ 2 = (2 * (R + 1) / a) ^ 2 / ε ^ 2 := by
        field_simp [ha.ne', hε_pos.ne']
      rw [heq, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hε_pos)] at hK_right
      have h1 := mul_le_mul_of_nonneg_left hK_sq (sq_nonneg (2 * (R + 1) / a))
      exact le_of_mul_le_mul_left (by linarith) hK_pos
    have hnn : 0 ≤ (2 * (R + 1) / a) * |‖Q x‖ - a| := by positivity
    nlinarith
  have hdist_ux : dist u x ≤ ε := by
    rw [dist_eq_norm, show u - x = (a / ‖Q x‖ - 1) • x by simp [u, sub_smul], norm_smul,
      Real.norm_eq_abs, show a / ‖Q x‖ - 1 = -(‖Q x‖ - a) / ‖Q x‖ by field_simp [hQx_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos hQx_pos]
    calc |‖Q x‖ - a| / ‖Q x‖ * ‖x‖ ≤ |‖Q x‖ - a| / (a / 2) * (R + 1) := by gcongr; exact hxU.le
      _ = (2 * (R + 1) / a) * |‖Q x‖ - a| := by field_simp [ha.ne']
      _ ≤ ε := hdist_factor
  have hfderiv_bd : ∀ v : X, |fderiv ℝ F.phiFun x v| ≤ ε * ‖v‖ := by
    have hcd_x : ContDiffAt ℝ 1 F.phiFun x :=
      (contDiffOn_penalized Q ha K hΨ).contDiffAt (hU_open.mem_nhds hxU)
    have hpsi0 : ∀ z, F.psi z = 0 := fun _ ↦ rfl
    have hge_neg : ∀ v : X, -(ε * ‖v‖) ≤ fderiv ℝ F.phiFun x v := fun v ↦ by
      have hzv := hx_clarke (x + v)
      simp only [hpsi0, add_zero, add_sub_cancel_left, ← EReal.coe_add, EReal.coe_nonneg] at hzv
      rw [TauCeti.clarkeDirDeriv_eq_fderiv_of_contDiffAt hcd_x v] at hzv
      linarith
    intro v; rw [abs_le]
    have hneg := hge_neg (-v); rw [map_neg, norm_neg] at hneg
    exact ⟨hge_neg v, by linarith⟩
  have hpen_small : K * spherePenalty a ‖Q x‖ ≤ ε ^ 2 := by
    have hrad_bd : K * (‖Q x‖ ^ 2 * |‖Q x‖ - a| / (‖Q x‖ - a / 2) ^ 2) ≤ ε * ‖x‖ := by
      have h1 := hfderiv_bd x
      change |fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z) + K * spherePenalty a ‖Q z‖) x x| ≤
        ε * ‖x‖ at h1
      rwa [fderiv_penalized_radial_self Q ha K hΨ hxU, abs_mul, abs_of_pos hK_pos, abs_div,
        abs_mul, abs_of_nonneg (sq_nonneg ‖Q x‖), abs_of_nonneg (sq_nonneg (‖Q x‖ - a / 2))] at h1
    have hden_pos : 0 < ‖Q x‖ - a / 2 := sub_pos.mpr hxU
    have hfact_eq : K * spherePenalty a ‖Q x‖ =
        (K * (‖Q x‖ ^ 2 * |‖Q x‖ - a| / (‖Q x‖ - a / 2) ^ 2)) *
          (|‖Q x‖ - a| * (‖Q x‖ - a / 2) / ‖Q x‖ ^ 2) := by
      rw [spherePenalty]
      field_simp [hQx_pos.ne', hden_pos.ne']
      rw [sq_abs]
    have hfrac_le : (‖Q x‖ - a / 2) / ‖Q x‖ ^ 2 ≤ 2 / a := by
      calc (‖Q x‖ - a / 2) / ‖Q x‖ ^ 2 ≤ ‖Q x‖ / ‖Q x‖ ^ 2 := by gcongr; linarith
        _ = 1 / ‖Q x‖ := by field_simp [hQx_pos.ne']
        _ ≤ 1 / (a / 2) := by gcongr; exact hxU.le
        _ = 2 / a := by field_simp [ha.ne']
    have hfac2 : |‖Q x‖ - a| * (‖Q x‖ - a / 2) / ‖Q x‖ ^ 2 ≤ |‖Q x‖ - a| * (2 / a) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
    rw [hfact_eq]
    calc _ ≤ (ε * ‖x‖) * (|‖Q x‖ - a| * (2 / a)) :=
          mul_le_mul hrad_bd hfac2 (by positivity) (by positivity)
      _ ≤ (ε * (R + 1)) * (|‖Q x‖ - a| * (2 / a)) := by gcongr
      _ = ε * ((2 * (R + 1) / a) * |‖Q x‖ - a|) := by ring
      _ ≤ ε * ε := mul_le_mul_of_nonneg_left hdist_factor hε_pos.le
      _ = ε ^ 2 := by ring
  have hQx_div_a : ‖Q x‖ / a ≤ 3 / 2 := by
    have hR1 : (1 : ℝ) ≤ R := le_max_left _ _
    have hR2 : 2 / a ≤ 2 * (R + 1) / a := by gcongr; linarith
    have h1 : (2 / a) * |‖Q x‖ - a| ≤ ε :=
      (mul_le_mul_of_nonneg_right hR2 (abs_nonneg _)).trans hdist_factor
    rw [div_mul_eq_mul_div, div_le_iff₀ ha] at h1
    have hle : ‖Q x‖ - a ≤ a / 2 := by
      calc ‖Q x‖ - a ≤ |‖Q x‖ - a| := le_abs_self _
        _ ≤ a / 2 * ε := by linarith
        _ ≤ a / 2 * 1 := mul_le_mul_of_nonneg_left hε_le1 (by positivity)
        _ = a / 2 := mul_one _
    rw [div_le_iff₀ ha]; linarith
  refine ⟨u, huS, ?_, ?_, ?_, ?_⟩
  · change c - ε ^ 2 / 2 ≤ Ψ u + K * spherePenalty a ‖Q x‖ at hx_ge_r; linarith
  · change Ψ u + K * spherePenalty a ‖Q x‖ ≤ c + ε ^ 2 / 8 at hx_le_r
    linarith [mul_nonneg hK_pos.le (spherePenalty_nonneg hxU)]
  · calc Metric.infDist u A ≤ dist u d := Metric.infDist_le_dist_of_mem hdA
      _ ≤ dist u x + dist x d := dist_triangle u x d
      _ ≤ ε + ε / 2 := add_le_add hdist_ux hxd
      _ = 3 * ε / 2 := by ring
  · rw [constrainedDerivNorm_le_iff Q _ u (by positivity)]
    intro v hv
    have hvx : v ∈ sphereTangent Q x := by rwa [sphereTangent_smul Q (div_pos ha hQx_pos).ne'] at hv
    rw [fderiv_radial_smul_eq Q ha hΨ hQx_pos v,
      ← fderiv_penalized_tangent_eq Q ha K hΨ hxU hvx,
      abs_mul, abs_of_pos (div_pos hQx_pos ha)]
    calc (‖Q x‖ / a) * |fderiv ℝ F.phiFun x v| ≤ (3 / 2) * (ε * ‖v‖) :=
          mul_le_mul hQx_div_a (hfderiv_bd v) (abs_nonneg _) (by positivity)
      _ = 3 * ε / 2 * ‖v‖ := by ring

/-- **Ghoussoub's Minimax Principle on Normed Spheres** (radial `C¹` formulation): given `a > 0`,
a functional `Ψ : X → ℝ` bounded below on `normSphere Q a` whose radial extension
`x ↦ Ψ ((a / ‖Q x‖) • x)` is `C¹` on `{x | 0 < ‖Q x‖}`, a closed boundary `B ⊆ normSphere Q a`,
a homotopy-stable family `ℱ` on `normSphere Q a` with boundary `B`, level `c` strictly above
`sup_B Ψ`, and a minimizing sequence `D : ℕ → Set X` in `ℱ`, there exists a sequence `u : ℕ → X`
on `normSphere Q a` with `Ψ (u n) → c`, `infDist (u n) (D n) → 0`, and vanishing constrained
tangential derivative norm of the radial extension. -/
theorem exists_constrained_ps_seq_of_homotopyStable_radial
    [CompleteSpace X] (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 (fun x ↦ Ψ ((a / ‖Q x‖) • x)) {x : X | 0 < ‖Q x‖})
    {B : Set X} (hB_cl : IsClosed B) (hB_sub : B ⊆ normSphere Q a)
    {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily (normSphere Q a) B ℱ)
    {c : ℝ} (hc_le : ∀ A ∈ ℱ, A.Nonempty ∧ c ≤ sSup (Ψ '' A))
    (hB_sep : ∃ M < c, ∀ b ∈ B, Ψ b ≤ M)
    {D : ℕ → Set X} (hD_mem : ∀ n, D n ∈ ℱ)
    (hD_sup : Tendsto (fun n ↦ sSup (Ψ '' D n)) atTop (𝓝 c))
    (hm₀ : ∃ m₀ : ℝ, ∀ u ∈ normSphere Q a, m₀ ≤ Ψ u) :
    ∃ u : ℕ → X, (∀ n, u n ∈ normSphere Q a) ∧
      Tendsto (fun n ↦ Ψ (u n)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ Metric.infDist (u n) (D n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        constrainedDerivNorm Q (fderiv ℝ (fun x ↦ Ψ ((a / ‖Q x‖) • x)) (u n)) (u n))
        atTop (𝓝 0) := by
  classical
  obtain ⟨M, hMc, hBM⟩ := hB_sep
  obtain ⟨m₀, hm₀_le⟩ := hm₀
  have hU_ne : ({x : X | a / 2 < ‖Q x‖}).Nonempty := by
    obtain ⟨d₀, hd₀⟩ := (hc_le (D 0) (hD_mem 0)).1
    exact ⟨d₀, by
      change a / 2 < ‖Q d₀‖
      rw [mem_normSphere_iff.mp ((hℱ.1 _ (hD_mem 0)).2.1 hd₀)]
      linarith⟩
  obtain ⟨δ₀, hδ₀_pos, hdom_ball⟩ := sphereSzulkinFunctional_dom_ball Q ha hΨ hm₀_le hU_ne (c := c)
  let ε_max : ℝ := min (min 1 δ₀) (Real.sqrt ((c - M) / 2))
  have hε_max_pos : 0 < ε_max :=
    lt_min (lt_min one_pos hδ₀_pos) (Real.sqrt_pos.mpr (by linarith))
  let eps_tail : ℕ → ℝ := fun n ↦
    max (1 / ((n : ℝ) + 1)) (Real.sqrt (16 * (sSup (Ψ '' D n) - c)))
  have heps_tend : Tendsto eps_tail atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht2 : Tendsto (fun n ↦ Real.sqrt (16 * (sSup (Ψ '' D n) - c))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = Real.sqrt (16 * (c - c)) := by simp
      rw [h0]
      exact (Real.continuous_sqrt.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousAt.tendsto.comp hD_sup
    simpa [eps_tail] using ht1.max ht2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (heps_tend.eventually (Iic_mem_nhds hε_max_pos))
  have hstep : ∀ n ≥ N₀, ∃ u : X, u ∈ normSphere Q a ∧
      c - 3 * eps_tail n ^ 2 / 2 ≤ Ψ u ∧ Ψ u ≤ c + eps_tail n ^ 2 / 8 ∧
      Metric.infDist u (D n) ≤ 3 * eps_tail n / 2 ∧
      constrainedDerivNorm Q (fderiv ℝ (fun z ↦ Ψ ((a / ‖Q z‖) • z)) u) u ≤
        3 * eps_tail n / 2 := fun n hn ↦ by
    have hε_pos : 0 < eps_tail n :=
      lt_of_lt_of_le (one_div_pos.mpr (by positivity)) (le_max_left _ _)
    have hε_max : eps_tail n ≤ ε_max := hN₀ n hn
    have hM_eps : M + eps_tail n ^ 2 < c := by
      have hsq : eps_tail n ^ 2 ≤ (c - M) / 2 := by
        calc eps_tail n ^ 2 ≤ (Real.sqrt ((c - M) / 2)) ^ 2 := by
              gcongr; exact hε_max.trans (min_le_right _ _)
          _ = (c - M) / 2 := Real.sq_sqrt (by linarith)
      linarith
    refine sphere_approx_ps_step Q ha hΨ hB_cl hB_sub hℱ hc_le hBM hm₀_le hU_ne hdom_ball
      hε_pos (hε_max.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hε_max.trans ((min_le_left _ _).trans (min_le_right _ _))) hM_eps (hD_mem n) fun x hx ↦ ?_
    have hcont_Ψ : ContinuousOn Ψ (D n) := by
      refine (hΨ.continuousOn.mono fun z hz ↦ by
        change 0 < ‖Q z‖; rw [mem_normSphere_iff.mp ((hℱ.1 _ (hD_mem n)).2.1 hz)]; exact ha).congr
          fun z hz ↦ ?_
      dsimp only
      rw [mem_normSphere_iff.mp ((hℱ.1 _ (hD_mem n)).2.1 hz), div_self ha.ne', one_smul]
    have hx_le := le_csSup ((hℱ.1 _ (hD_mem n)).1.image_of_continuousOn hcont_Ψ).bddAbove
      (mem_image_of_mem _ hx)
    have hsq : 16 * (sSup (Ψ '' D n) - c) ≤ eps_tail n ^ 2 := by
      calc 16 * (sSup (Ψ '' D n) - c)
          = (Real.sqrt (16 * (sSup (Ψ '' D n) - c))) ^ 2 :=
            (Real.sq_sqrt (by linarith [(hc_le (D n) (hD_mem n)).2])).symm
        _ ≤ eps_tail n ^ 2 := by gcongr; exact le_max_right _ _
    linarith
  choose u_tail hu_tail using hstep
  let u : ℕ → X := fun n ↦ if hn : n ≥ N₀ then u_tail n hn else u_tail N₀ le_rfl
  refine ⟨u, fun n ↦ by dsimp [u]; split_ifs with hn <;> exact (hu_tail _ _).1, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (((heps_tend.pow 2).const_mul 3).div_const 2))
      (by simpa using tendsto_const_nhds.add ((heps_tend.pow 2).div_const 8)) ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with n hn
      simp only [u, hn, ↓reduceDIte]; exact (hu_tail n hn).2.1
    · filter_upwards [eventually_ge_atTop N₀] with n hn
      simp only [u, hn, ↓reduceDIte]; exact (hu_tail n hn).2.2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (heps_tend.const_mul 3).div_const 2)
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [u, hn, ↓reduceDIte]; exact (hu_tail n hn).2.2.2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (heps_tend.const_mul 3).div_const 2)
      (Eventually.of_forall fun n ↦ constrainedDerivNorm_nonneg Q _ (u n)) ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [u, hn, ↓reduceDIte]; exact (hu_tail n hn).2.2.2.2

/-- **Ghoussoub's Minimax Principle on Normed Spheres** (`C¹` functional on `{x | 0 < ‖Q x‖}`):
produces a constrained Palais–Smale sequence `u : ℕ → X` on `normSphere Q a` with `Ψ (u n) → c`,
`infDist (u n) (D n) → 0`, and `constrainedDerivNorm Q (fderiv ℝ Ψ (u n)) (u n) → 0`. -/
theorem exists_constrained_ps_seq_of_homotopyStable
    [CompleteSpace X] (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ {x : X | 0 < ‖Q x‖})
    {B : Set X} (hB_cl : IsClosed B) (hB_sub : B ⊆ normSphere Q a)
    {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily (normSphere Q a) B ℱ)
    {c : ℝ} (hc_le : ∀ A ∈ ℱ, A.Nonempty ∧ c ≤ sSup (Ψ '' A))
    (hB_sep : ∃ M < c, ∀ b ∈ B, Ψ b ≤ M)
    {D : ℕ → Set X} (hD_mem : ∀ n, D n ∈ ℱ)
    (hD_sup : Tendsto (fun n ↦ sSup (Ψ '' D n)) atTop (𝓝 c))
    (hm₀ : ∃ m₀ : ℝ, ∀ u ∈ normSphere Q a, m₀ ≤ Ψ u) :
    ∃ u : ℕ → X, (∀ n, u n ∈ normSphere Q a) ∧
      Tendsto (fun n ↦ Ψ (u n)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ Metric.infDist (u n) (D n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ constrainedDerivNorm Q (fderiv ℝ Ψ (u n)) (u n)) atTop (𝓝 0) := by
  have hπ_cd : ContDiffOn ℝ 1 (fun x ↦ (a / ‖Q x‖) • x) {x : X | 0 < ‖Q x‖} :=
    (contDiffOn_const.div (Q.contDiff.contDiffOn.norm ℝ fun _ (hx : 0 < ‖Q _‖) ↦ norm_pos_iff.mp hx)
      fun _ (hx : 0 < ‖Q _‖) ↦ hx.ne').smul contDiffOn_id
  have hmaps : Set.MapsTo (fun x ↦ (a / ‖Q x‖) • x) {x : X | 0 < ‖Q x‖} {x : X | 0 < ‖Q x‖} := by
    intro x hx
    change 0 < ‖Q ((a / ‖Q x‖) • x)‖
    rw [map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hx.le), div_mul_cancel₀ a hx.ne']
    exact ha
  obtain ⟨u, huS, hΨu, hinf, hcdn_rad⟩ :=
    exists_constrained_ps_seq_of_homotopyStable_radial Q ha (hΨ.comp hπ_cd hmaps) hB_cl hB_sub
      hℱ hc_le hB_sep hD_mem hD_sup hm₀
  have hopen : IsOpen {x : X | 0 < ‖Q x‖} :=
    isOpen_lt continuous_const (continuous_norm.comp Q.continuous)
  refine ⟨u, huS, hΨu, hinf, hcdn_rad.congr fun n ↦ ?_⟩
  have hun_pos : 0 < ‖Q (u n)‖ := by rw [mem_normSphere_iff.mp (huS n)]; exact ha
  exact constrainedDerivNorm_fderiv_radial_eq Q ha (huS n)
    ((hΨ.contDiffAt (hopen.mem_nhds hun_pos)).differentiableAt one_ne_zero).hasFDerivAt

/-- Direct tangential-vanishing form of `Variational.exists_constrained_ps_seq_of_homotopyStable`.
-/
theorem exists_constrained_ps_seq_of_homotopyStable_tangent
    [CompleteSpace X] (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ {x : X | 0 < ‖Q x‖})
    {B : Set X} (hB_cl : IsClosed B) (hB_sub : B ⊆ normSphere Q a)
    {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily (normSphere Q a) B ℱ)
    {c : ℝ} (hc_le : ∀ A ∈ ℱ, A.Nonempty ∧ c ≤ sSup (Ψ '' A))
    (hB_sep : ∃ M < c, ∀ b ∈ B, Ψ b ≤ M)
    {D : ℕ → Set X} (hD_mem : ∀ n, D n ∈ ℱ)
    (hD_sup : Tendsto (fun n ↦ sSup (Ψ '' D n)) atTop (𝓝 c))
    (hm₀ : ∃ m₀ : ℝ, ∀ u ∈ normSphere Q a, m₀ ≤ Ψ u) :
    ∃ u : ℕ → X, (∀ n, u n ∈ normSphere Q a) ∧
      Tendsto (fun n ↦ Ψ (u n)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ Metric.infDist (u n) (D n)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ v ∈ sphereTangent Q (u n),
        |fderiv ℝ Ψ (u n) v| ≤ ε * ‖v‖ := by
  obtain ⟨u, huS, hΨu, hinf, hcdn⟩ :=
    exists_constrained_ps_seq_of_homotopyStable Q ha hΨ hB_cl hB_sub hℱ hc_le hB_sep
      hD_mem hD_sup hm₀
  exact ⟨u, huS, hΨu, hinf, (tendsto_constrainedDerivNorm_zero_iff Q _ u).mp hcdn⟩

/-- Specialization of `Variational.exists_constrained_ps_seq_of_homotopyStable` to empty boundary
`B = ∅`. -/
theorem exists_constrained_ps_seq_of_homotopyStable_empty
    [CompleteSpace X] (Q : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    {Ψ : X → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ {x : X | 0 < ‖Q x‖})
    {ℱ : Set (Set X)} (hℱ : IsHomotopyStableFamily (normSphere Q a) ∅ ℱ)
    {c : ℝ} (hc_le : ∀ A ∈ ℱ, A.Nonempty ∧ c ≤ sSup (Ψ '' A))
    {D : ℕ → Set X} (hD_mem : ∀ n, D n ∈ ℱ)
    (hD_sup : Tendsto (fun n ↦ sSup (Ψ '' D n)) atTop (𝓝 c))
    (hm₀ : ∃ m₀ : ℝ, ∀ u ∈ normSphere Q a, m₀ ≤ Ψ u) :
    ∃ u : ℕ → X, (∀ n, u n ∈ normSphere Q a) ∧
      Tendsto (fun n ↦ Ψ (u n)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ Metric.infDist (u n) (D n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ constrainedDerivNorm Q (fderiv ℝ Ψ (u n)) (u n)) atTop (𝓝 0) :=
  exists_constrained_ps_seq_of_homotopyStable Q ha hΨ isClosed_empty (Set.empty_subset _) hℱ
    hc_le ⟨c - 1, by linarith, fun _ h ↦ h.elim⟩ hD_mem hD_sup hm₀

end GhoussoubSphereMinMax

/-! ## Section 4: Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness for Chang's Lagrange Multiplier Theorem on `EuclideanSpace ℝ (Fin 2)`:
minimizing `h(x) = x 0` subject to `g(x) = ‖x‖² - 1 = 0` at `x₀ = (-1, 0)` yields a unique
multiplier `lam 0 = 1 / 2`. -/
theorem lagrange_multipliers_euclidean2_witness :
    ∃ lam : Fin 1 → ℝ,
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ∑ i : Fin 1, lam i • (2 • innerSL ℝ (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0 ∧
      lam 0 = 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x₀ : E := -e₀
  let h : E → ℝ := fun x ↦ x 0
  let g : Fin 1 → E → ℝ := fun _ x ↦ ‖x‖ ^ 2 - 1
  let h' : StrongDual ℝ E := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let g' : Fin 1 → StrongDual ℝ E := fun _ ↦ 2 • innerSL ℝ x₀
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [norm_neg]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hx₀0 : x₀ 0 = -1 := by
    change (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = -1
    simp [EuclideanSpace.single]
  have hx₀g : ∀ i : Fin 1, g i x₀ = 0 := fun _ ↦ by simp [g, hx₀_norm]
  have hh' : HasFDerivAt h h' x₀ := h'.hasFDerivAt
  have hg' : ∀ i : Fin 1, HasStrictFDerivAt (g i) (g' i) x₀ := fun _ ↦
    (hasStrictFDerivAt_norm_sq x₀).sub_const 1
  have hlin : LinearIndependent ℝ g' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    change c 0 = 0
    have h0 := congrArg (fun L : StrongDual ℝ E ↦ L x₀) hc
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_apply, g',
      innerSL_apply_apply, real_inner_self_eq_norm_sq, hx₀_norm, one_pow, nsmul_eq_mul,
      smul_eq_mul, Nat.cast_ofNat, zero_apply] at h0
    linarith
  have hmin : IsMinOn h {x ∈ Set.univ | ∀ i : Fin 1, g i x = 0} x₀ := fun x hx ↦ by
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := sub_eq_zero.mp (hx.2 0)
      nlinarith [norm_nonneg x]
    have hle : |x 0| ≤ 1 := by
      have := PiLp.norm_apply_le x (0 : Fin 2)
      rwa [hx_norm, Real.norm_eq_abs] at this
    change x₀ 0 ≤ x 0
    rw [hx₀0]; exact (abs_le.mp hle).1
  obtain ⟨lam, hlam⟩ :=
    exists_lagrange_multipliers_of_isMinOn isOpen_univ (Set.mem_univ x₀) hx₀g hh' hg' hlin hmin
  refine ⟨lam, hlam, ?_⟩
  have heval := congrArg (fun L : StrongDual ℝ E ↦ L x₀) hlam
  simp only [add_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_apply,
    h', g', innerSL_apply_apply, real_inner_self_eq_norm_sq, hx₀_norm, one_pow, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, zero_apply] at heval
  have hproj : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x₀ = -1 := hx₀0
  rw [hproj] at heval
  linarith

/-- Non-vacuity mountain-pass witness for Ghoussoub's Minimax Principle on the unit circle
`S¹ ⊆ EuclideanSpace ℝ (Fin 2)` with nonempty boundary `B = {(1, 0), (-1, 0)}` and functional
`Ψ(u) = (u 1)²`: yields a constrained Palais–Smale sequence `u` on `S¹` with `Ψ (u n) → 1` and
vanishing tangential derivative norm. -/
theorem constrained_minmax_circle_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let Ψ : E → ℝ := fun u ↦ (u 1) ^ 2
    ∃ u : ℕ → E, (∀ n, u n ∈ normSphere Q 1) ∧
      Tendsto (fun n ↦ Ψ (u n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ constrainedDerivNorm Q (fderiv ℝ Ψ (u n)) (u n)) atTop (𝓝 0) := by
  intro E Q Ψ
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let S : Set E := normSphere Q 1
  have hS_eq : S = Metric.sphere (0 : E) 1 := by ext u; simp [S, Q, normSphere_def]
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₀S : e₀ ∈ S := by simp [S, Q, he₀_norm]
  have hne₀S : -e₀ ∈ S := by simp [S, Q, he₀_norm]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have hne₀_0 : (-e₀) 0 = -1 := by rw [WithLp.ofLp_neg]; simp [he₀_0]
  have hne₀_1 : (-e₀) 1 = 0 := by rw [WithLp.ofLp_neg]; simp [he₀_1]
  let B : Set E := {e₀, -e₀}
  have hB_cl : IsClosed B := (Set.toFinite B).isClosed
  have hB_sub : B ⊆ S := fun b hb ↦ by rcases hb with rfl | rfl; exacts [he₀S, hne₀S]
  let ℱ : Set (Set E) := {A : Set E | IsCompact A ∧ A ⊆ S ∧ B ⊆ A ∧ IsConnected A}
  have hℱ : IsHomotopyStableFamily S B ℱ := by
    refine ⟨fun A hA ↦ ⟨hA.1, hA.2.1, hA.2.2.1⟩, fun A hA η hη_cont _ hη_B hη_S ↦ ?_⟩
    have hη1_cont : ContinuousOn (fun x ↦ η (1, x)) A :=
      hη_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨Set.mem_univ _, hA.2.1 hx⟩
    exact ⟨hA.1.image_of_continuousOn hη1_cont,
      by rintro _ ⟨x, hx, rfl⟩; exact hη_S 1 x (hA.2.1 hx),
      fun b hb ↦ ⟨b, hA.2.2.1 hb, hη_B 1 b hb⟩, hA.2.2.2.image _ hη1_cont⟩
  have hΨ_cd : ContDiffOn ℝ 1 Ψ {x : E | 0 < ‖Q x‖} :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2).contDiffOn
  have hΨ_le1 : ∀ u ∈ S, Ψ u ≤ 1 := fun u hu ↦ by
    have hnorm : ‖u‖ = 1 := mem_normSphere_iff.mp hu
    have h1 : |u 1| ≤ 1 := by
      have := PiLp.norm_apply_le u (1 : Fin 2)
      rwa [hnorm, Real.norm_eq_abs] at this
    change (u 1) ^ 2 ≤ 1; nlinarith [abs_le.mp h1]
  have hc_le : ∀ A ∈ ℱ, A.Nonempty ∧ (1 : ℝ) ≤ sSup (Ψ '' A) := fun A hA ↦ by
    refine ⟨hA.2.2.2.nonempty, ?_⟩
    have hproj0 : ContinuousOn (fun x : E ↦ x 0) A :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc ((-e₀) 0) (e₀ 0) := by
      rw [hne₀_0, he₀_0]; norm_num
    obtain ⟨w, hwA, hw0⟩ := hA.2.2.2.isPreconnected.intermediate_value
      (hA.2.2.1 (Or.inr rfl)) (hA.2.2.1 (Or.inl rfl)) hproj0 h0_mem
    dsimp only at hw0
    have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by
      have hnorm : ‖w‖ = 1 := mem_normSphere_iff.mp (hA.2.1 hwA)
      have hsum := EuclideanSpace.norm_sq_eq w
      rw [hnorm, one_pow, Fin.sum_univ_two] at hsum
      simpa [Real.norm_eq_abs, sq_abs] using hsum.symm
    have hΨw : Ψ w = 1 := by change (w 1) ^ 2 = 1; rw [hw0] at hw_sq; linarith
    have hbdd : BddAbove (Ψ '' A) := ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact hΨ_le1 u (hA.2.1 hu)⟩
    rw [← hΨw]; exact le_csSup hbdd (mem_image_of_mem _ hwA)
  have hS_mem : S ∈ ℱ := by
    have hrank : 1 < Module.rank ℝ E := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    exact ⟨hS_eq ▸ isCompact_sphere (0 : E) 1, Subset.rfl, hB_sub,
      hS_eq ▸ isConnected_sphere hrank (0 : E) zero_le_one⟩
  have hS_sup : sSup (Ψ '' S) = 1 :=
    le_antisymm (csSup_le ((hc_le S hS_mem).1.image Ψ) fun _ ⟨u, hu, h⟩ ↦ h ▸ hΨ_le1 u hu)
      (hc_le S hS_mem).2
  have hB_sep : ∃ M < (1 : ℝ), ∀ b ∈ B, Ψ b ≤ M := ⟨0, zero_lt_one, fun b hb ↦ by
    rcases hb with rfl | rfl
    · change (e₀ 1) ^ 2 ≤ 0; rw [he₀_1]; norm_num
    · change ((-e₀) 1) ^ 2 ≤ 0; rw [hne₀_1]; norm_num⟩
  obtain ⟨u, huS, hΨu, _, hcdn⟩ :=
    exists_constrained_ps_seq_of_homotopyStable Q zero_lt_one hΨ_cd hB_cl hB_sub hℱ hc_le hB_sep
      (D := fun _ ↦ S) (fun _ ↦ hS_mem) (by simp [hS_sup]) ⟨0, fun u _ ↦ sq_nonneg (u 1)⟩
  exact ⟨u, huS, hΨu, hcdn⟩

end Witnesses

end Variational
