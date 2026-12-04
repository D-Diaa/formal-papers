/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.PowerSeriesAutomorphism
public import PaperLib.NumberTheory.NumericalSemigroup.MaximalGenerator

import Mathlib.Tactic.FinCases

/-!
# Curve Parametrizations, Gorenstein Symmetry, and Finite Determinacy

This module develops local parametrizations `φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` of
unibranch curve singularities over an arbitrary field `k`, their value semigroups
`valueSemigroup φ`, conductor submodules `conductorSubmodule φ`, the Kunz–Rosenlicht–Serre
symmetry theorem for Gorenstein curve parametrizations, and finite left- and left-right
determinacy up to `c - 1` when the multiplicity is at least `3`. All declarations in this file
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.CurveParametrization.IsLocalParam`: local parametrization predicate
  asserting `PowerSeries.constantCoeff (φ (MvPowerSeries.X i)) = 0` for all `i : Fin n`.
* `PaperLib.AlgebraicGeometry.CurveParametrization.valueSemigroup`: additive submonoid of orders
  of nonzero elements in `φ.range`.
* `PaperLib.AlgebraicGeometry.CurveParametrization.conductorSubmodule`: conductor of `φ.range`
  inside `PowerSeries k` as a `k`-submodule.
* `PaperLib.AlgebraicGeometry.CurveParametrization.IsGorensteinCurveParam`: nontrivial conductor
  together with the Rosenlicht–Serre codimension equality
  `finrank k (PowerSeries k ⧸ φ.range.toSubmodule) = finrank k (φ.range.toSubmodule ⧸ C)`.
* `PaperLib.AlgebraicGeometry.CurveParametrization.IsLeftEquiv`,
  `PaperLib.AlgebraicGeometry.CurveParametrization.IsLeftRightEquiv`,
  `PaperLib.AlgebraicGeometry.CurveParametrization.IsLeftDetermined`,
  `PaperLib.AlgebraicGeometry.CurveParametrization.IsLeftRightDetermined`: left and left-right
  equivalence and finite jet determinacy for formal curve parametrizations.
* `PaperLib.AlgebraicGeometry.CurveParametrization.cuspParam34`: explicit `(3, 4)`-cusp
  parametrization `ℚ⟦X₀, X₁⟧ →ₐ[ℚ] ℚ⟦T⟧` sending `X₀ ↦ T³` and `X₁ ↦ T⁴`.

## Main results

* `IsGorensteinCurveParam.isNumericalSemigroup_valueSemigroup`,
  `IsGorensteinCurveParam.conductorSubmodule_eq`,
  `IsGorensteinCurveParam.isSymmetricNumerical_valueSemigroup`: `valueSemigroup φ` is a symmetric
  numerical semigroup and `conductorSubmodule φ` consists of all series vanishing below its
  numerical conductor `c`.
* `IsGorensteinCurveParam.isLeftDetermined_conductor_sub_one`,
  `IsGorensteinCurveParam.isLeftRightDetermined_conductor_sub_one`: a local Gorenstein
  parametrization of multiplicity at least `3` is `(c - 1)`-left-determined and
  `(c - 1)`-left-right-determined.
* `cuspParam34_apply`, `isLeftDetermined_five_cuspParam34`,
  `not_isLeftDetermined_four_cuspParam34`: substitution formula for `cuspParam34`, which has
  multiplicity `3` and conductor `6`, is `5`-left-determined, and is not `4`-left-determined.

## Implementation notes

The finite determinacy theorem builds on two ingredients: first, in a symmetric numerical semigroup
of multiplicity `≥ 3`, every integer `d ≥ c` decomposes into a sum of two positive semigroup
elements, giving degree-`≥ 2` preimages in `MvPowerSeries (Fin n) k` of arbitrarily high order
(`exists_order_ge_two_basis`); second, an adic elimination recursion (`adicStep`) lifts
any perturbation vanishing below degree `c` to an order-`≥ 2` correction, which is inverted via
the formal inverse function theorem (`substAlgEquivOfOrderGeTwo`).

## References

* E. Kunz, *The value-semigroup of a one-dimensional Gorenstein ring*, Proc. Amer. Math. Soc.
  **25** (1970), no. 4, 748–751, doi:10.1090/s0002-9939-1970-0265353-7.
* V. Barucci, M. D'Anna, and R. Fröberg, *Analytically unramified one-dimensional semilocal
  rings and their value semigroups*, J. Pure Appl. Algebra **147** (2000), no. 3, 215–254,
  doi:10.1016/s0022-4049(98)00160-1.
* G.-M. Greuel, C. Lossen, and E. Shustin, *Introduction to Singularities and Deformations*,
  Springer Monographs in Mathematics, Springer, 2007, ISBN 978-3-540-28380-5,
  doi:10.1007/3-540-28419-2.
* C. T. C. Wall, *Singular Points of Plane Curves*, London Mathematical Society Student Texts 63,
  Cambridge University Press, 2004, ISBN 0-521-83904-1, doi:10.1017/cbo9780511617560.
* J. C. Rosales and P. A. García-Sánchez, *Numerical Semigroups*, Developments in Mathematics
  **20**, Springer, 2009, ISBN 978-1-4419-0159-0, doi:10.1007/978-1-4419-0160-6.

## Tags

algebraic geometry, curve singularity, parametrization, Gorenstein, numerical semigroup,
finite determinacy
-/

public section

namespace PaperLib.AlgebraicGeometry.CurveParametrization

open _root_.AlgebraicGeometry.CurveParametrization

section Definitions

variable {n : ℕ} {k : Type*} [Field k]

/-- A `k`-algebra homomorphism `MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` is a *local
parametrization* if every indeterminate `MvPowerSeries.X i` maps to a power series with zero
constant coefficient. -/
def IsLocalParam (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : Prop :=
  ∀ i : Fin n, PowerSeries.constantCoeff (φ (MvPowerSeries.X i)) = 0

/-- Definitional characterization of `IsLocalParam`. -/
theorem isLocalParam_def (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) :
    IsLocalParam φ ↔ ∀ i : Fin n, PowerSeries.constantCoeff (φ (MvPowerSeries.X i)) = 0 :=
  Iff.rfl

/-- The value semigroup of `φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k`, consisting of all
orders of nonzero elements in the image subalgebra `φ.range`. -/
noncomputable def valueSemigroup
    (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : AddSubmonoid ℕ where
  carrier := {d : ℕ | ∃ f ∈ φ.range, f ≠ 0 ∧ f.order = (d : ℕ∞)}
  zero_mem' := ⟨1, φ.range.one_mem, one_ne_zero, PowerSeries.order_one⟩
  add_mem' := by
    rintro d₁ d₂ ⟨f, hfR, hf0, hford⟩ ⟨g, hgR, hg0, hgord⟩
    refine ⟨f * g, φ.range.mul_mem hfR hgR, mul_ne_zero hf0 hg0, ?_⟩
    rw [PowerSeries.order_mul, hford, hgord, Nat.cast_add]

/-- Membership characterization of `valueSemigroup`. -/
theorem mem_valueSemigroup_iff {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} {d : ℕ} :
    d ∈ valueSemigroup φ ↔ ∃ f ∈ φ.range, f ≠ 0 ∧ f.order = (d : ℕ∞) :=
  Iff.rfl

/-- The conductor of `φ.range` inside `PowerSeries k`, viewed as a `k`-submodule of
`PowerSeries k`. -/
def conductorSubmodule
    (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : Submodule k (PowerSeries k) where
  carrier := {x : PowerSeries k | ∀ y : PowerSeries k, x * y ∈ φ.range}
  add_mem' hx hy y := by rw [add_mul]; exact φ.range.add_mem (hx y) (hy y)
  zero_mem' y := by rw [zero_mul]; exact φ.range.zero_mem
  smul_mem' c x hx y := by rw [smul_mul_assoc]; exact φ.range.smul_mem (hx y) c

/-- Membership characterization of `conductorSubmodule`. -/
theorem mem_conductorSubmodule_iff {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    {x : PowerSeries k} :
    x ∈ conductorSubmodule φ ↔ ∀ y : PowerSeries k, x * y ∈ φ.range :=
  Iff.rfl

/-- A parametrization `φ` is a *Gorenstein curve parametrization* if its conductor is nontrivial
and the Rosenlicht–Serre codimension equality holds:
`finrank k (PowerSeries k ⧸ φ.range.toSubmodule) =`
`finrank k (φ.range.toSubmodule ⧸ (conductorSubmodule φ).comap φ.range.toSubmodule.subtype)`. -/
def IsGorensteinCurveParam (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : Prop :=
  conductorSubmodule φ ≠ ⊥ ∧
    Module.finrank k (PowerSeries k ⧸ φ.range.toSubmodule) =
      Module.finrank k
        (φ.range.toSubmodule ⧸ (conductorSubmodule φ).comap φ.range.toSubmodule.subtype)

/-- Definitional characterization of `IsGorensteinCurveParam`. -/
theorem isGorensteinCurveParam_def (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) :
    IsGorensteinCurveParam φ ↔
      conductorSubmodule φ ≠ ⊥ ∧
        Module.finrank k (PowerSeries k ⧸ φ.range.toSubmodule) =
          Module.finrank k
            (φ.range.toSubmodule ⧸ (conductorSubmodule φ).comap φ.range.toSubmodule.subtype) :=
  Iff.rfl

/-- Left equivalence (`L`-equivalence) of parametrizations `φ, ψ`: there exists a `k`-algebra
automorphism `σ` of `MvPowerSeries (Fin n) k` with `φ.comp σ.toAlgHom = ψ`. -/
def IsLeftEquiv (φ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : Prop :=
  ∃ σ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k, φ.comp σ.toAlgHom = ψ

/-- Definitional characterization of `IsLeftEquiv`. -/
theorem isLeftEquiv_def (φ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) :
    IsLeftEquiv φ ψ ↔
      ∃ σ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k, φ.comp σ.toAlgHom = ψ :=
  Iff.rfl

/-- Left equivalence is reflexive. -/
theorem IsLeftEquiv.refl (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : IsLeftEquiv φ φ :=
  ⟨AlgEquiv.refl, AlgHom.comp_id φ⟩

/-- Left equivalence is symmetric. -/
theorem IsLeftEquiv.symm {φ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (h : IsLeftEquiv φ ψ) : IsLeftEquiv ψ φ := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ.symm, AlgHom.ext fun x ↦ congrArg φ (σ.apply_symm_apply x)⟩

/-- Left equivalence is transitive. -/
theorem IsLeftEquiv.trans {φ ψ χ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (h₁ : IsLeftEquiv φ ψ) (h₂ : IsLeftEquiv ψ χ) : IsLeftEquiv φ χ := by
  obtain ⟨σ₁, rfl⟩ := h₁
  obtain ⟨σ₂, rfl⟩ := h₂
  exact ⟨σ₂.trans σ₁, AlgHom.ext fun _ ↦ rfl⟩

/-- Left-right equivalence (`A`-equivalence) of parametrizations `φ, ψ`: there exist
`k`-algebra automorphisms `σ` of `MvPowerSeries (Fin n) k` and `τ` of `PowerSeries k` with
`τ.toAlgHom.comp (φ.comp σ.toAlgHom) = ψ`. -/
def IsLeftRightEquiv (φ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : Prop :=
  ∃ (σ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k)
    (τ : PowerSeries k ≃ₐ[k] PowerSeries k),
    τ.toAlgHom.comp (φ.comp σ.toAlgHom) = ψ

/-- Definitional characterization of `IsLeftRightEquiv`. -/
theorem isLeftRightEquiv_def (φ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) :
    IsLeftRightEquiv φ ψ ↔
      ∃ (σ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k)
        (τ : PowerSeries k ≃ₐ[k] PowerSeries k),
        τ.toAlgHom.comp (φ.comp σ.toAlgHom) = ψ :=
  Iff.rfl

/-- Left-right equivalence is reflexive. -/
theorem IsLeftRightEquiv.refl (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) :
    IsLeftRightEquiv φ φ :=
  ⟨AlgEquiv.refl, AlgEquiv.refl, AlgHom.ext fun _ ↦ rfl⟩

/-- Left-right equivalence is symmetric. -/
theorem IsLeftRightEquiv.symm {φ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (h : IsLeftRightEquiv φ ψ) : IsLeftRightEquiv ψ φ := by
  obtain ⟨σ, τ, rfl⟩ := h
  refine ⟨σ.symm, τ.symm, AlgHom.ext fun x ↦ ?_⟩
  change τ.symm (τ (φ (σ (σ.symm x)))) = φ x
  rw [σ.apply_symm_apply, τ.symm_apply_apply]

/-- Left-right equivalence is transitive. -/
theorem IsLeftRightEquiv.trans {φ ψ χ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (h₁ : IsLeftRightEquiv φ ψ) (h₂ : IsLeftRightEquiv ψ χ) : IsLeftRightEquiv φ χ := by
  obtain ⟨σ₁, τ₁, rfl⟩ := h₁
  obtain ⟨σ₂, τ₂, rfl⟩ := h₂
  exact ⟨σ₂.trans σ₁, τ₁.trans τ₂, AlgHom.ext fun _ ↦ rfl⟩

/-- A parametrization `φ` is *`N`-left-determined* if every parametrization `ψ` whose components
`ψ (X i)` agree with `φ (X i)` up to degree `N` is left-equivalent to `φ`. -/
def IsLeftDetermined (N : ℕ) (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : Prop :=
  ∀ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k,
    (∀ i : Fin n, ∀ m ≤ N,
      (ψ (MvPowerSeries.X i)).coeff m = (φ (MvPowerSeries.X i)).coeff m) →
    IsLeftEquiv φ ψ

/-- Definitional characterization of `IsLeftDetermined`. -/
theorem isLeftDetermined_def (N : ℕ) (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) :
    IsLeftDetermined N φ ↔
      ∀ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k,
        (∀ i : Fin n, ∀ m ≤ N,
          (ψ (MvPowerSeries.X i)).coeff m = (φ (MvPowerSeries.X i)).coeff m) →
        IsLeftEquiv φ ψ :=
  Iff.rfl

/-- Left-determinacy is monotone in the degree bound `N`. -/
theorem IsLeftDetermined.mono {M N : ℕ} {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (hMN : M ≤ N) (h : IsLeftDetermined M φ) : IsLeftDetermined N φ :=
  fun ψ hψ ↦ h ψ fun i m hm ↦ hψ i m (hm.trans hMN)

/-- A parametrization `φ` is *`N`-left-right-determined* if every parametrization `ψ` whose
components `ψ (X i)` agree with `φ (X i)` up to degree `N` is left-right-equivalent to `φ`. -/
def IsLeftRightDetermined (N : ℕ) (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) : Prop :=
  ∀ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k,
    (∀ i : Fin n, ∀ m ≤ N,
      (ψ (MvPowerSeries.X i)).coeff m = (φ (MvPowerSeries.X i)).coeff m) →
    IsLeftRightEquiv φ ψ

/-- Definitional characterization of `IsLeftRightDetermined`. -/
theorem isLeftRightDetermined_def (N : ℕ) (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) :
    IsLeftRightDetermined N φ ↔
      ∀ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k,
        (∀ i : Fin n, ∀ m ≤ N,
          (ψ (MvPowerSeries.X i)).coeff m = (φ (MvPowerSeries.X i)).coeff m) →
        IsLeftRightEquiv φ ψ :=
  Iff.rfl

/-- Left-right determinacy is monotone in the degree bound `N`. -/
theorem IsLeftRightDetermined.mono {M N : ℕ} {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (hMN : M ≤ N) (h : IsLeftRightDetermined M φ) : IsLeftRightDetermined N φ :=
  fun ψ hψ ↦ h ψ fun i m hm ↦ hψ i m (hm.trans hMN)

/-- Left-determinacy implies left-right-determinacy at the same degree bound. -/
theorem IsLeftDetermined.isLeftRightDetermined {N : ℕ}
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (h : IsLeftDetermined N φ) :
    IsLeftRightDetermined N φ := by
  intro ψ hψ
  obtain ⟨σ, hσ⟩ := h ψ hψ
  exact ⟨σ, AlgEquiv.refl, AlgHom.ext fun x ↦ congrArg (fun α ↦ α x) hσ⟩

end Definitions

section ConductorAndSymmetry

variable {n : ℕ} {k : Type*} [Field k]

private theorem X_pow_order_mem_conductor
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    {x : PowerSeries k} (hx : x ∈ conductorSubmodule φ) (hx0 : x ≠ 0) :
    PowerSeries.X ^ x.order.toNat ∈ conductorSubmodule φ := by
  rw [mem_conductorSubmodule_iff]
  intro y
  have hmul : PowerSeries.X ^ x.order.toNat =
      x * PowerSeries.Inv_divided_by_X_pow_order hx0 := by
    calc
      PowerSeries.X ^ x.order.toNat =
          (PowerSeries.X ^ x.order.toNat * PowerSeries.divXPowOrder x) *
            PowerSeries.Inv_divided_by_X_pow_order hx0 := by
          rw [mul_assoc, PowerSeries.Inv_divided_by_X_pow_order_rightInv hx0, mul_one]
      _ = x * PowerSeries.Inv_divided_by_X_pow_order hx0 := by
          rw [PowerSeries.X_pow_order_mul_divXPowOrder]
  rw [hmul, mul_assoc]
  exact (mem_conductorSubmodule_iff.mp hx) _

private theorem exists_X_pow_mem_conductorSubmodule
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hne : conductorSubmodule φ ≠ ⊥) :
    ∃ c₀ : ℕ, PowerSeries.X ^ c₀ ∈ conductorSubmodule φ := by
  obtain ⟨f, hf_mem, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨f.order.toNat, X_pow_order_mem_conductor hf_mem hf0⟩

private theorem isNumericalSemigroup_valueSemigroup_of_ne_bot
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hne : conductorSubmodule φ ≠ ⊥) :
    (valueSemigroup φ).IsNumericalSemigroup := by
  obtain ⟨c₀, hc₀⟩ := exists_X_pow_mem_conductorSubmodule hne
  have hc_mem : c₀ ∈ valueSemigroup φ :=
    ⟨PowerSeries.X ^ c₀, by simpa only [mul_one] using (mem_conductorSubmodule_iff.mp hc₀) 1,
      pow_ne_zero c₀ PowerSeries.X_ne_zero, PowerSeries.order_X_pow c₀⟩
  have hc1_mem : c₀ + 1 ∈ valueSemigroup φ :=
    ⟨PowerSeries.X ^ (c₀ + 1),
      by simpa only [pow_succ] using (mem_conductorSubmodule_iff.mp hc₀) PowerSeries.X,
      pow_ne_zero (c₀ + 1) PowerSeries.X_ne_zero, PowerSeries.order_X_pow (c₀ + 1)⟩
  rw [AddSubmonoid.isNumericalSemigroup_iff_setGcd]
  exact Nat.dvd_one.mp
    ((Nat.dvd_add_iff_right (Nat.setGcd_dvd_of_mem hc_mem)).mpr (Nat.setGcd_dvd_of_mem hc1_mem))

/-- For a Gorenstein curve parametrization `φ`, `valueSemigroup φ` is a numerical semigroup. -/
theorem IsGorensteinCurveParam.isNumericalSemigroup_valueSemigroup
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hgor : IsGorensteinCurveParam φ) :
    (valueSemigroup φ).IsNumericalSemigroup :=
  isNumericalSemigroup_valueSemigroup_of_ne_bot hgor.1

private theorem exists_monic_range_of_mem_valueSemigroup
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} {d : ℕ} (hd : d ∈ valueSemigroup φ) :
    ∃ r : φ.range.toSubmodule,
      (r : PowerSeries k).coeff d = 1 ∧ ∀ m < d, (r : PowerSeries k).coeff m = 0 := by
  obtain ⟨f, hfR, _, hford⟩ := (mem_valueSemigroup_iff).mp hd
  have hfcoeff : f.coeff d ≠ 0 := (PowerSeries.order_eq_nat.mp hford).1
  refine ⟨(f.coeff d)⁻¹ • ⟨f, hfR⟩, ?_, fun m hm ↦ ?_⟩
  · simp only [Submodule.coe_smul_of_tower, PowerSeries.coeff_smul, smul_eq_mul,
      inv_mul_cancel₀ hfcoeff]
  · simp only [Submodule.coe_smul_of_tower, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_of_lt_order m (hford ▸ Nat.cast_lt.mpr hm), mul_zero]

private theorem exists_sub_mem_range_coeff_eq_zero_add
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hV : (valueSemigroup φ).IsNumericalSemigroup)
    {z : PowerSeries k}
    (hz : ∀ m < (valueSemigroup φ).numericalConductor, z.coeff m = 0) :
    ∀ t : ℕ, ∃ s ∈ φ.range,
      ∀ m < (valueSemigroup φ).numericalConductor + t, (z - s).coeff m = 0 := by
  set c := (valueSemigroup φ).numericalConductor
  intro t
  induction t with
  | zero => exact ⟨0, φ.range.zero_mem, fun m hm ↦ by rw [sub_zero]; exact hz m (by omega)⟩
  | succ t ih =>
    obtain ⟨s, hsR, hs⟩ := ih
    obtain ⟨r, hr1, hrlt⟩ := exists_monic_range_of_mem_valueSemigroup
      (AddSubmonoid.mem_of_numericalConductor_le hV (Nat.le_add_right _ t))
    let a : k := (z - s).coeff (c + t)
    refine ⟨s + a • (r : PowerSeries k), φ.range.add_mem hsR (φ.range.smul_mem r.2 a),
      fun m hm ↦ ?_⟩
    rw [show z - (s + a • (r : PowerSeries k)) = (z - s) - a • (r : PowerSeries k) by ring,
      map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    by_cases hlt : m < c + t
    · rw [hs m hlt, hrlt m hlt, mul_zero, sub_zero]
    · rw [show m = c + t by omega, hr1, mul_one, sub_self]

private theorem conductorSubmodule_eq_of_ne_bot
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hne : conductorSubmodule φ ≠ ⊥)
    (x : PowerSeries k) :
    x ∈ conductorSubmodule φ ↔
      ∀ m < (valueSemigroup φ).numericalConductor, x.coeff m = 0 := by
  have hV : (valueSemigroup φ).IsNumericalSemigroup :=
    isNumericalSemigroup_valueSemigroup_of_ne_bot hne
  set c := (valueSemigroup φ).numericalConductor
  constructor
  · -- Step 1: Any nonzero `x ∈ conductorSubmodule φ` of order `d` puts `T^q ∈ φ.range` for `q ≥ d`.
    intro hx
    by_contra! ⟨m, hm, hxm⟩
    have hx0 : x ≠ 0 := fun h ↦ by simp only [h, map_zero, ne_eq, not_true_eq_false] at hxm
    let d := x.order.toNat
    have hd_le : (d : ℕ∞) ≤ m := by
      rw [PowerSeries.coe_toNat_order hx0]
      exact PowerSeries.order_le m hxm
    have hXd : PowerSeries.X ^ d ∈ conductorSubmodule φ := X_pow_order_mem_conductor hx hx0
    have hc_le_d : c ≤ d := by
      refine (AddSubmonoid.numericalConductor_le_iff hV).mpr fun q hq ↦ ?_
      have hXq : (PowerSeries.X : PowerSeries k) ^ q ∈ φ.range := by
        rw [show (PowerSeries.X : PowerSeries k) ^ q = PowerSeries.X ^ d * PowerSeries.X ^ (q - d)
          by rw [← pow_add, Nat.add_sub_cancel' hq]]
        exact (mem_conductorSubmodule_iff.mp hXd) _
      exact ⟨PowerSeries.X ^ q, hXq, pow_ne_zero q PowerSeries.X_ne_zero, PowerSeries.order_X_pow q⟩
    rw [Nat.cast_le] at hd_le
    omega
  · -- Step 2: Vanishing below `c` puts `x * y` in `φ.range + (T^c₀) ⊆ φ.range`.
    intro hx y
    obtain ⟨c₀, hc₀⟩ := exists_X_pow_mem_conductorSubmodule hne
    have hxy_ord : (c : ℕ∞) ≤ (x * y).order :=
      le_trans (le_trans (PowerSeries.nat_le_order x c hx) le_self_add)
        (PowerSeries.le_order_mul x y)
    have hxy_coeff : ∀ m < c, (x * y).coeff m = 0 := fun m hm ↦
      PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (Nat.cast_lt.mpr hm) hxy_ord)
    obtain ⟨s, hsR, hs_coeff⟩ := exists_sub_mem_range_coeff_eq_zero_add hV hxy_coeff c₀
    have hdvd : PowerSeries.X ^ c₀ ∣ x * y - s :=
      PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ hs_coeff m (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hrem : x * y - s ∈ φ.range := by
      rw [hq]
      exact (mem_conductorSubmodule_iff.mp hc₀) q
    rw [show x * y = s + (x * y - s) by ring]
    exact φ.range.add_mem hsR hrem

/-- Under `IsGorensteinCurveParam φ`, the conductor submodule consists exactly of all power series
whose coefficients of degree strictly below `(valueSemigroup φ).numericalConductor` vanish. -/
theorem IsGorensteinCurveParam.conductorSubmodule_eq
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hgor : IsGorensteinCurveParam φ)
    (x : PowerSeries k) :
    x ∈ conductorSubmodule φ ↔
      ∀ m < (valueSemigroup φ).numericalConductor, x.coeff m = 0 :=
  conductorSubmodule_eq_of_ne_bot hgor.1 x

private noncomputable def quotConductorEquivFinFun
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hne : conductorSubmodule φ ≠ ⊥) :
    (PowerSeries k ⧸ conductorSubmodule φ) ≃ₗ[k]
      (Fin (valueSemigroup φ).numericalConductor → k) := by
  set c := (valueSemigroup φ).numericalConductor
  let L : PowerSeries k →ₗ[k] (Fin c → k) :=
    { toFun := fun f i ↦ f.coeff i.val
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [map_add, Pi.add_apply]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [PowerSeries.coeff_smul, RingHom.id_apply, Pi.smul_apply] }
  have hker : LinearMap.ker L = conductorSubmodule φ := by
    ext x
    rw [LinearMap.mem_ker, funext_iff, conductorSubmodule_eq_of_ne_bot hne x]
    exact ⟨fun h m hm ↦ h ⟨m, hm⟩, fun h i ↦ h i.val i.isLt⟩
  have hsurj : Function.Surjective L := fun v ↦ by
    refine ⟨PowerSeries.mk fun m ↦ if hm : m < c then v ⟨m, hm⟩ else 0, funext fun i ↦ ?_⟩
    dsimp only [L]
    rw [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, dite_eq_left i.isLt]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)

private theorem finrank_quotient_conductorSubmodule_of_ne_bot
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hne : conductorSubmodule φ ≠ ⊥) :
    Module.finrank k (PowerSeries k ⧸ conductorSubmodule φ) =
      (valueSemigroup φ).numericalConductor := by
  rw [(quotConductorEquivFinFun hne).finrank_eq, Module.finrank_fin_fun]

private theorem eq_zero_of_sum_smul_coeff_eq_zero {c : ℕ} {S : Finset ℕ}
    (hS : ∀ d : S, d.1 < c) (r : S → PowerSeries k)
    (hr1 : ∀ d : S, (r d).coeff d.1 = 1) (hrlt : ∀ d : S, ∀ m < d.1, (r d).coeff m = 0)
    (a : S → k) (ha : ∀ m < c, (∑ d : S, a d • r d).coeff m = 0) :
    a = 0 := by
  classical
  by_contra ha0
  obtain ⟨d₁, hd₁⟩ := Function.ne_iff.mp ha0
  have hne_supp : (Finset.univ.filter fun d : S ↦ a d ≠ 0).Nonempty :=
    ⟨d₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₁⟩⟩
  let vals := (Finset.univ.filter fun d : S ↦ a d ≠ 0).image Subtype.val
  have hvals_ne : vals.Nonempty := hne_supp.image Subtype.val
  obtain ⟨d₀, hd₀_filt, hd₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
  have ha_d₀ : a d₀ ≠ 0 := (Finset.mem_filter.mp hd₀_filt).2
  have hcoeff0 := ha d₀.1 (hS d₀)
  rw [map_sum] at hcoeff0
  have hsum : (∑ d : S, (a d • r d).coeff d₀.1) = a d₀ := by
    rw [Finset.sum_eq_single d₀]
    · simp only [PowerSeries.coeff_smul, smul_eq_mul, hr1 d₀, mul_one]
    · intro d _ hdd₀
      simp only [PowerSeries.coeff_smul, smul_eq_mul]
      rcases lt_trichotomy d.1 d₀.1 with hlt | heq | hgt
      · have had : a d = 0 := by
          by_contra hne_a
          have hle := Finset.min'_le vals d.1
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hne_a⟩))
          omega
        rw [had, zero_mul]
      · exact absurd (Subtype.ext heq) hdd₀
      · rw [hrlt d d₀.1 hgt, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ d₀) hnot
  exact ha_d₀ (hsum.symm.trans hcoeff0)

private theorem exists_coeffs_sub_eq_zero_of_lt
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    {c : ℕ} {S : Finset ℕ} (hS : ∀ m < c, m ∈ valueSemigroup φ → m ∈ S)
    (r : S → φ.range.toSubmodule)
    (hr1 : ∀ d : S, (r d : PowerSeries k).coeff d.1 = 1)
    (hrlt : ∀ d : S, ∀ m < d.1, (r d : PowerSeries k).coeff m = 0)
    (y : φ.range.toSubmodule) :
    ∀ N ≤ c, ∃ a : S → k,
      ∀ m < N, ((y : PowerSeries k) - ∑ d : S, a d • (r d : PowerSeries k)).coeff m = 0 := by
  classical
  intro N
  induction N with
  | zero => exact fun _ ↦ ⟨0, fun m hm ↦ by omega⟩
  | succ N ih =>
    intro hNc
    obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hNc)
    set y' : PowerSeries k := (y : PowerSeries k) - ∑ d : S, a d • (r d : PowerSeries k)
    have hy'_mem : y' ∈ φ.range :=
      φ.range.sub_mem y.2 (φ.range.sum_mem fun d _ ↦ φ.range.smul_mem (r d).2 (a d))
    by_cases hy'N : y'.coeff N = 0
    · refine ⟨a, fun m hm ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · exact ha m hlt
      · exact hy'N
    · have hy'ord : y'.order = (N : ℕ∞) :=
        PowerSeries.order_eq_nat.mpr ⟨hy'N, fun m hm ↦ ha m hm⟩
      have hy'0 : y' ≠ 0 := fun h ↦ by simp only [h, map_zero, not_true_eq_false] at hy'N
      let dN : S := ⟨N, hS N hNc ⟨y', hy'_mem, hy'0, hy'ord⟩⟩
      let a' : S → k := fun d ↦ a d + if d = dN then y'.coeff N else 0
      refine ⟨a', fun m hm ↦ ?_⟩
      have hsum' : (∑ d : S, a' d • (r d : PowerSeries k)) =
          (∑ d : S, a d • (r d : PowerSeries k)) + y'.coeff N • (r dN : PowerSeries k) := by
        simp only [a', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdiff : (y : PowerSeries k) - ∑ d : S, a' d • (r d : PowerSeries k) =
          y' - y'.coeff N • (r dN : PowerSeries k) := by
        rw [hsum']
        dsimp only [y']
        ring
      rw [hdiff, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · rw [ha m hlt, hrlt dN m hlt, mul_zero, sub_zero]
      · rw [hr1 dN, mul_one, sub_self]

private theorem finrank_range_quotient_conductor_of_ne_bot
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hne : conductorSubmodule φ ≠ ⊥) :
    Module.finrank k
        (φ.range.toSubmodule ⧸ (conductorSubmodule φ).comap φ.range.toSubmodule.subtype) =
      (valueSemigroup φ).numericalConductor - (valueSemigroup φ).numericalGenus := by
  classical
  have hV : (valueSemigroup φ).IsNumericalSemigroup :=
    isNumericalSemigroup_valueSemigroup_of_ne_bot hne
  let c := (valueSemigroup φ).numericalConductor
  let S : Finset ℕ := (Finset.range c).filter (· ∈ valueSemigroup φ)
  have hS_coe : (S : Set ℕ) = (valueSemigroup φ : Set ℕ) ∩ Set.Iio c := by
    ext x
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_Iio, Set.mem_ofPred_eq, and_comm]
  have hS_lt : ∀ d : S, d.1 < c := fun d ↦ Finset.mem_range.mp (Finset.mem_filter.mp d.2).1
  have hS_mem : ∀ m < c, m ∈ valueSemigroup φ → m ∈ S := fun m hm hV' ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hV'⟩
  choose r hr1 hrlt using fun d : S ↦
    exists_monic_range_of_mem_valueSemigroup (Finset.mem_filter.mp d.2).2
  let C_R := (conductorSubmodule φ).comap φ.range.toSubmodule.subtype
  let Φ : (S → k) →ₗ[k] (φ.range.toSubmodule ⧸ C_R) :=
    { toFun := fun a ↦ C_R.mkQ (∑ d : S, a d • r d)
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun s a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, ← Finset.smul_sum,
          map_smul] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    dsimp only [Φ] at ha
    rw [LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sum,
      conductorSubmodule_eq_of_ne_bot hne] at ha
    refine eq_zero_of_sum_smul_coeff_eq_zero hS_lt (fun d ↦ (r d : PowerSeries k)) hr1 hrlt a
      fun m hm ↦ ?_
    simpa only [Submodule.coe_smul_of_tower] using ha m hm
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨z, rfl⟩ := C_R.mkQ_surjective q
    obtain ⟨a, ha⟩ := exists_coeffs_sub_eq_zero_of_lt hS_mem r hr1 hrlt z c le_rfl
    refine ⟨a, ?_⟩
    dsimp only [Φ]
    rw [LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      Submodule.coe_sum, conductorSubmodule_eq_of_ne_bot hne]
    intro m hm
    have hcoeff := ha m hm
    simp only [Submodule.coe_smul_of_tower, map_sub, sub_eq_zero] at hcoeff ⊢
    exact hcoeff.symm
  have hfr : Module.finrank k
      (φ.range.toSubmodule ⧸ (conductorSubmodule φ).comap φ.range.toSubmodule.subtype) =
      S.card := by
    rw [← (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hcard : S.card =
      ((valueSemigroup φ : Set ℕ) ∩ Set.Iio (valueSemigroup φ).numericalConductor).ncard := by
    rw [← Set.ncard_coe_finset S, hS_coe]
  have hpart := AddSubmonoid.numericalConductor_eq_numericalGenus_add_ncard hV
  rw [hfr, hcard]
  omega

private theorem finrank_quotient_range_of_ne_bot
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hne : conductorSubmodule φ ≠ ⊥) :
    Module.finrank k (PowerSeries k ⧸ φ.range.toSubmodule) =
      (valueSemigroup φ).numericalGenus := by
  have hV : (valueSemigroup φ).IsNumericalSemigroup :=
    isNumericalSemigroup_valueSemigroup_of_ne_bot hne
  let C := conductorSubmodule φ
  let R := φ.range.toSubmodule
  have hCR : C ≤ R := fun x hx ↦ by
    change x ∈ φ.range
    simpa only [mul_one] using (mem_conductorSubmodule_iff.mp hx) 1
  have : Module.Finite k (PowerSeries k ⧸ C) :=
    Module.Finite.equiv (quotConductorEquivFinFun hne).symm
  have hadd := Submodule.finrank_quotient_add_finrank (R.map C.mkQ)
  have e1 : ((PowerSeries k ⧸ C) ⧸ R.map C.mkQ) ≃ₗ[k] (PowerSeries k ⧸ R) :=
    Submodule.quotientQuotientEquivQuotient C R hCR
  have hker : LinearMap.ker (C.mkQ.domRestrict R) = C.comap R.subtype := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
  have hrange : LinearMap.range (C.mkQ.domRestrict R) = R.map C.mkQ := by
    rw [LinearMap.range_domRestrict]
  have e2 : (R ⧸ C.comap R.subtype) ≃ₗ[k] R.map C.mkQ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((C.mkQ.domRestrict R).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
  have hsum : Module.finrank k (PowerSeries k ⧸ R) +
      Module.finrank k (R ⧸ C.comap R.subtype) = Module.finrank k (PowerSeries k ⧸ C) := by
    rw [← e1.finrank_eq, e2.finrank_eq]
    exact hadd
  rw [finrank_range_quotient_conductor_of_ne_bot hne,
    finrank_quotient_conductorSubmodule_of_ne_bot hne] at hsum
  have hpart := AddSubmonoid.numericalConductor_eq_numericalGenus_add_ncard hV
  change Module.finrank k (PowerSeries k ⧸ R) = (valueSemigroup φ).numericalGenus
  omega

/-- **Kunz–Rosenlicht–Serre symmetry theorem**: for a Gorenstein curve parametrization `φ`,
the value semigroup `valueSemigroup φ` is a symmetric numerical semigroup (`c = 2 * g`). -/
theorem IsGorensteinCurveParam.isSymmetricNumerical_valueSemigroup
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hgor : IsGorensteinCurveParam φ) :
    (valueSemigroup φ).IsSymmetricNumerical := by
  have hV := hgor.isNumericalSemigroup_valueSemigroup
  have h1 := finrank_quotient_range_of_ne_bot hgor.1
  have h2 := finrank_range_quotient_conductor_of_ne_bot hgor.1
  have hpart := AddSubmonoid.numericalConductor_eq_numericalGenus_add_ncard hV
  have heq : (valueSemigroup φ).numericalGenus =
      (valueSemigroup φ).numericalConductor - (valueSemigroup φ).numericalGenus := by
    nth_rw 1 [← h1]
    rw [← h2]
    exact hgor.2
  rw [AddSubmonoid.isSymmetricNumerical_iff]
  exact ⟨hV, by omega⟩

end ConductorAndSymmetry

section FiniteDeterminacy

variable {n : ℕ} {k : Type*} [Field k]

private theorem constantCoeff_eq_zero_of_one_le_order
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k} (hloc : IsLocalParam φ)
    {p : MvPowerSeries (Fin n) k} (hord : (1 : ℕ∞) ≤ (φ p).order) :
    p.constantCoeff = 0 := by
  let p₀ : MvPowerSeries (Fin n) k := p - MvPowerSeries.C p.constantCoeff
  have hp₀ : p₀ ∈ RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) k →+* k) := by
    rw [RingHom.mem_ker, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  have hmap := map_ker_constantCoeff_pow_le φ hloc 1
  rw [pow_one, pow_one] at hmap
  have hmem := hmap (Ideal.mem_map_of_mem φ hp₀)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hmem
  have hconst_p₀ : PowerSeries.constantCoeff (φ p₀) =
      PowerSeries.constantCoeff (φ p) - p.constantCoeff := by
    dsimp only [p₀]
    have hφC : φ (MvPowerSeries.C p.constantCoeff) = PowerSeries.C p.constantCoeff :=
      φ.commutes p.constantCoeff
    rw [map_sub, hφC, map_sub, PowerSeries.constantCoeff_C]
  have hconst_p := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp hord
  rw [hmem, hconst_p, zero_sub] at hconst_p₀
  exact neg_eq_zero.mp hconst_p₀.symm

private theorem six_le_numericalConductor_of_symm
    {V : AddSubmonoid ℕ} (hsym : V.IsSymmetricNumerical) (hm : 3 ≤ V.numericalMultiplicity) :
    6 ≤ V.numericalConductor := by
  have hV := (AddSubmonoid.isSymmetricNumerical_iff V).mp hsym |>.1
  have hc_eq := (AddSubmonoid.isSymmetricNumerical_iff V).mp hsym |>.2
  have h1_not : 1 ∉ V := fun h ↦ by
    have := AddSubmonoid.numericalMultiplicity_le h (by omega); omega
  have h2_not : 2 ∉ V := fun h ↦ by
    have := AddSubmonoid.numericalMultiplicity_le h (by omega); omega
  have hsub : {1, 2} ⊆ V.numericalGaps := by
    intro x hx
    rw [AddSubmonoid.mem_numericalGaps]
    rcases hx with rfl | rfl <;> assumption
  have h2_le_g : 2 ≤ V.numericalGenus := by
    rw [AddSubmonoid.numericalGenus_def, ← Set.ncard_pair (by decide : (1 : ℕ) ≠ 2)]
    exact Set.ncard_le_ncard hsub hV.finite_numericalGaps
  have hc3_mem : V.numericalConductor - 3 ∈ V := by
    have hrefl := (AddSubmonoid.isSymmetricNumerical_iff_forall_mem_iff_notMem hV).mp hsym 2
      (by omega)
    rw [show V.numericalConductor - 1 - 2 = V.numericalConductor - 3 by omega] at hrefl
    exact not_not.mp (hrefl.not.mp h2_not)
  have hm_le := AddSubmonoid.numericalMultiplicity_le hc3_mem (by omega)
  omega

private theorem exists_order_ge_two_basis
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (hloc : IsLocalParam φ) (hgor : IsGorensteinCurveParam φ)
    (hm : 3 ≤ (valueSemigroup φ).numericalMultiplicity) :
    ∀ d : ℕ, (valueSemigroup φ).numericalConductor ≤ d →
      ∃ v : MvPowerSeries (Fin n) k,
        (∀ β : Fin n →₀ ℕ,
          β.degree < 2 * ((d - (valueSemigroup φ).numericalConductor) /
            (valueSemigroup φ).numericalConductor + 1) → v.coeff β = 0) ∧
          φ v ≠ 0 ∧ (φ v).order = (d : ℕ∞) := by
  have hsym := hgor.isSymmetricNumerical_valueSemigroup
  have hV := hgor.isNumericalSemigroup_valueSemigroup
  set V := valueSemigroup φ
  set c := V.numericalConductor
  have hc6 : 6 ≤ c := six_le_numericalConductor_of_symm hsym hm
  -- Step 1: Decompose every `d ≥ c` into two positive semigroup elements to get order-`≥ 2` lifts.
  have hw : ∀ d : ℕ, c ≤ d →
      ∃ w : MvPowerSeries (Fin n) k,
        (2 : ℕ∞) ≤ w.order ∧ φ w ≠ 0 ∧ (φ w).order = (d : ℕ∞) := by
    intro d hd
    have hd_not_min : d ∉ V.minimalGenerators := fun hmin ↦ by
      have hlt := hsym.lt_numericalFrobenius_of_mem_minimalGenerators hm hmin
      have hf := AddSubmonoid.numericalFrobenius_add_one V
      omega
    rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff] at hd_not_min
    push Not at hd_not_min
    obtain ⟨d₁, hd₁V, d₂, hd₂V, hd₁pos, hd₂pos, rfl⟩ :=
      hd_not_min (AddSubmonoid.mem_of_numericalConductor_le hV hd) (by omega)
    obtain ⟨f₁, ⟨p₁, hp₁⟩, hf₁0, hf₁ord⟩ := (mem_valueSemigroup_iff).mp hd₁V
    obtain ⟨f₂, ⟨p₂, hp₂⟩, hf₂0, hf₂ord⟩ := (mem_valueSemigroup_iff).mp hd₂V
    change φ p₁ = f₁ at hp₁
    change φ p₂ = f₂ at hp₂
    subst hp₁ hp₂
    have ho₁ : (1 : ℕ∞) ≤ p₁.order := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
      (constantCoeff_eq_zero_of_one_le_order hloc (hf₁ord ▸ Nat.one_le_cast.mpr hd₁pos))
    have ho₂ : (1 : ℕ∞) ≤ p₂.order := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
      (constantCoeff_eq_zero_of_one_le_order hloc (hf₂ord ▸ Nat.one_le_cast.mpr hd₂pos))
    refine ⟨p₁ * p₂, ?_, ?_, ?_⟩
    · calc
        (2 : ℕ∞) = (1 : ℕ∞) + 1 := by norm_num
        _ ≤ p₁.order + p₂.order := add_le_add ho₁ ho₂
        _ ≤ (p₁ * p₂).order := MvPowerSeries.le_order_mul
    · rw [map_mul]
      exact mul_ne_zero hf₁0 hf₂0
    · rw [map_mul, PowerSeries.order_mul, hf₁ord, hf₂ord, Nat.cast_add]
  choose w hword hw0 hword_phi using hw
  -- Step 2: Scale by `w_c^q` to boost multivariate order linearly in `(d - c) / c`.
  intro d hd
  let q := (d - c) / c
  let r := c + (d - c) % c
  have hr_ge : c ≤ r := Nat.le_add_right c _
  have hqr : q * c + r = d := by
    have hdm := Nat.div_add_mod (d - c) c
    have hmul : q * c + (d - c) % c = d - c := by dsimp only [q]; rw [mul_comm]; exact hdm
    omega
  refine ⟨w c le_rfl ^ q * w r hr_ge, ?_, ?_, ?_⟩
  · intro β hβ
    have hord_v : ((2 * (q + 1) : ℕ) : ℕ∞) ≤ (w c le_rfl ^ q * w r hr_ge).order := by
      have ho1 : (q • (2 : ℕ∞)) ≤ (w c le_rfl ^ q).order :=
        le_trans (nsmul_le_nsmul_right (hword c le_rfl) q) (MvPowerSeries.le_order_pow q)
      calc
        ((2 * (q + 1) : ℕ) : ℕ∞) = q • (2 : ℕ∞) + 2 := by
          simp only [nsmul_eq_mul, mul_add, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          ring
        _ ≤ (w c le_rfl ^ q).order + (w r hr_ge).order := add_le_add ho1 (hword r hr_ge)
        _ ≤ (w c le_rfl ^ q * w r hr_ge).order := MvPowerSeries.le_order_mul
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hβ) hord_v)
  · rw [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero q (hw0 c le_rfl)) (hw0 r hr_ge)
  · rw [map_mul, map_pow, PowerSeries.order_mul, PowerSeries.order_pow, hword_phi c le_rfl,
      hword_phi r hr_ge, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, hqr]

private noncomputable def adicStep
    (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) (c : ℕ)
    (wSeq : ℕ → MvPowerSeries (Fin n) k) (u : PowerSeries k) : ℕ → k × PowerSeries k
  | 0 =>
    let a := u.coeff c / (φ (wSeq 0)).coeff c
    (a, u - a • φ (wSeq 0))
  | t + 1 =>
    let rem := (adicStep φ c wSeq u t).2
    let a := rem.coeff (c + (t + 1)) / (φ (wSeq (t + 1))).coeff (c + (t + 1))
    (a, rem - a • φ (wSeq (t + 1)))

private theorem adicStep_rem_eq
    (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) (c : ℕ)
    (wSeq : ℕ → MvPowerSeries (Fin n) k) (u : PowerSeries k) (t : ℕ) :
    (adicStep φ c wSeq u t).2 =
      u - ∑ j ∈ Finset.range (t + 1), (adicStep φ c wSeq u j).1 • φ (wSeq j) := by
  induction t with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, adicStep]
  | succ t ih =>
    have hstep : (adicStep φ c wSeq u (t + 1)).2 =
        (adicStep φ c wSeq u t).2 - (adicStep φ c wSeq u (t + 1)).1 • φ (wSeq (t + 1)) := by
      rw [adicStep]
    rw [hstep, ih, sub_sub, ← Finset.sum_range_succ
      (fun j ↦ (adicStep φ c wSeq u j).1 • φ (wSeq j)) (t + 1)]

private theorem adicStep_rem_zero
    (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k) (c : ℕ)
    (wSeq : ℕ → MvPowerSeries (Fin n) k)
    (hv_coeff : ∀ t : ℕ, (φ (wSeq t)).coeff (c + t) ≠ 0)
    (hv_lt : ∀ t m : ℕ, m < c + t → (φ (wSeq t)).coeff m = 0)
    {u : PowerSeries k} (hu : ∀ m < c, u.coeff m = 0) :
    ∀ t m : ℕ, m < c + t + 1 → ((adicStep φ c wSeq u t).2).coeff m = 0 := by
  intro t
  induction t with
  | zero =>
    intro m hm
    rw [adicStep, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    by_cases hlt : m < c
    · rw [hu m hlt, hv_lt 0 m (by omega), mul_zero, sub_zero]
    · rw [show m = c by omega,
        div_mul_cancel₀ _ (by simpa only [Nat.add_zero] using hv_coeff 0), sub_self]
  | succ t ih =>
    intro m hm
    have hrem : (adicStep φ c wSeq u (t + 1)).2 =
        (adicStep φ c wSeq u t).2 -
          (adicStep φ c wSeq u (t + 1)).1 • φ (wSeq (t + 1)) := by rw [adicStep]
    rw [hrem, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    by_cases hlt : m < c + t + 1
    · rw [ih m hlt, hv_lt (t + 1) m hlt, mul_zero, sub_zero]
    · have h1 : (adicStep φ c wSeq u (t + 1)).1 =
          ((adicStep φ c wSeq u t).2).coeff (c + (t + 1)) /
            (φ (wSeq (t + 1))).coeff (c + (t + 1)) := by rw [adicStep]
      rw [show m = c + (t + 1) by omega, h1, div_mul_cancel₀ _ (hv_coeff (t + 1)), sub_self]

private theorem exists_preimage_of_mem_conductor
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (hloc : IsLocalParam φ) (hgor : IsGorensteinCurveParam φ)
    (hm : 3 ≤ (valueSemigroup φ).numericalMultiplicity)
    {u : PowerSeries k}
    (hu : ∀ m < (valueSemigroup φ).numericalConductor, u.coeff m = 0) :
    ∃ h : MvPowerSeries (Fin n) k,
      (∀ β : Fin n →₀ ℕ, β.degree < 2 → h.coeff β = 0) ∧ φ h = u := by
  classical
  have hsym := hgor.isSymmetricNumerical_valueSemigroup
  set c := (valueSemigroup φ).numericalConductor
  have hc6 : 6 ≤ c := six_le_numericalConductor_of_symm hsym hm
  have hc_pos : 0 < c := by omega
  -- Step 1: Build basis sequence `wSeq t` of multivariate order growing with `t / c`.
  choose v hv_deg _ hv_ord using fun d (hd : c ≤ d) ↦ exists_order_ge_two_basis hloc hgor hm d hd
  let wSeq : ℕ → MvPowerSeries (Fin n) k := fun t ↦ v (c + t) (Nat.le_add_right c t)
  have hv_coeff : ∀ t : ℕ, (φ (wSeq t)).coeff (c + t) ≠ 0 := fun t ↦
    (PowerSeries.order_eq_nat.mp (hv_ord (c + t) (Nat.le_add_right c t))).1
  have hv_lt : ∀ t m : ℕ, m < c + t → (φ (wSeq t)).coeff m = 0 := fun t m hm ↦
    PowerSeries.coeff_of_lt_order m
      ((hv_ord (c + t) (Nat.le_add_right c t)) ▸ Nat.cast_lt.mpr hm)
  let coeffSeq : ℕ → k := fun t ↦ (adicStep φ c wSeq u t).1
  -- Step 2: Assemble `h` via finite coefficientwise sums truncated at `(β.degree / 2 + 1) * c`.
  let h : MvPowerSeries (Fin n) k := fun β ↦
    ∑ t ∈ Finset.range ((β.degree / 2 + 1) * c), coeffSeq t * (wSeq t).coeff β
  have hv_vanish : ∀ (β : Fin n →₀ ℕ) (t : ℕ), (β.degree / 2 + 1) * c ≤ t →
      (wSeq t).coeff β = 0 := fun β t ht ↦ by
    apply hv_deg (c + t) (Nat.le_add_right c t) β
    have hdiv : β.degree / 2 + 1 ≤ t / c := (Nat.le_div_iff_mul_le hc_pos).mpr ht
    rw [Nat.add_sub_cancel_left]
    dsimp only [c] at hdiv ⊢
    omega
  refine ⟨h, fun β hβ ↦ ?_, ?_⟩
  · change (∑ t ∈ Finset.range ((β.degree / 2 + 1) * c), coeffSeq t * (wSeq t).coeff β) = 0
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hlt : β.degree < 2 * ((c + t - c) / c + 1) := by
      rw [Nat.add_sub_cancel_left]
      exact lt_of_lt_of_le hβ (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _))
    rw [hv_deg (c + t) (Nat.le_add_right c t) β hlt, mul_zero]
  · -- Step 3: Compare `φ h` and `u` at degree `m` via truncation `s` of length `(m + 2) * c`.
    ext m
    set N := m + 1
    set M := (N + 1) * c
    have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.succ_pos N) hc_pos
    let s : MvPowerSeries (Fin n) k := ∑ t ∈ Finset.range M, coeffSeq t • wSeq t
    have hrem_deg : ∀ β : Fin n →₀ ℕ, β.degree < N → (h - s).coeff β = 0 := by
      intro β hβ
      rw [map_sub, sub_eq_zero]
      have hsub_range : Finset.range ((β.degree / 2 + 1) * c) ⊆ Finset.range M :=
        Finset.range_mono (Nat.mul_le_mul_right c
          (Nat.succ_le_succ (le_trans (Nat.div_le_self _ _) (Nat.le_of_lt hβ))))
      change (∑ t ∈ Finset.range ((β.degree / 2 + 1) * c), coeffSeq t * (wSeq t).coeff β) =
        (∑ t ∈ Finset.range M, coeffSeq t • wSeq t).coeff β
      rw [map_sum]
      refine Finset.sum_subset hsub_range fun t _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [hv_vanish β t hnot, mul_zero]
    have hmem_diff := map_mem_span_X_pow_of_coeff_eq_zero φ hloc hrem_deg
    have hdiff_coeff : (φ h - φ s).coeff m = 0 := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff,
        map_sub] at hmem_diff
      exact hmem_diff m (Nat.lt_succ_self m)
    have hφs : u - φ s = (adicStep φ c wSeq u (M - 1)).2 := by
      rw [adicStep_rem_eq, Nat.sub_add_cancel hM_pos]
      dsimp only [s, coeffSeq]
      rw [map_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ ↦ map_smul φ (adicStep φ c wSeq u t).1 (wSeq t)
    have hrem_m : (u - φ s).coeff m = 0 := by
      rw [hφs]
      apply adicStep_rem_zero φ c wSeq hv_coeff hv_lt hu (M - 1) m
      have hMN : N ≤ M := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) hc_pos)
      omega
    rw [map_sub, sub_eq_zero] at hdiff_coeff hrem_m
    exact hdiff_coeff.trans hrem_m.symm

/-- A local Gorenstein curve parametrization `φ` whose value semigroup has multiplicity at least
`3` is `(c - 1)`-left-determined, where `c = (valueSemigroup φ).numericalConductor`. -/
theorem IsGorensteinCurveParam.isLeftDetermined_conductor_sub_one
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (hgor : IsGorensteinCurveParam φ) (hloc : IsLocalParam φ)
    (hm : 3 ≤ (valueSemigroup φ).numericalMultiplicity) :
    IsLeftDetermined ((valueSemigroup φ).numericalConductor - 1) φ := by
  have hsym := hgor.isSymmetricNumerical_valueSemigroup
  set c := (valueSemigroup φ).numericalConductor
  have hc6 : 6 ≤ c := six_le_numericalConductor_of_symm hsym hm
  intro ψ hψ
  have hψ_loc : IsLocalParam ψ := fun i ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hψ i 0 (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hloc i]
  have hu_ex : ∀ i : Fin n, ∃ h : MvPowerSeries (Fin n) k,
      (∀ β : Fin n →₀ ℕ, β.degree < 2 → h.coeff β = 0) ∧
        φ h = ψ (MvPowerSeries.X i) - φ (MvPowerSeries.X i) := fun i ↦ by
    refine exists_preimage_of_mem_conductor hloc hgor hm fun m hm_lt ↦ ?_
    rw [map_sub, hψ i m (by omega), sub_self]
  choose h hh_deg hh_eq using hu_ex
  obtain ⟨σ, hσ⟩ := substAlgEquivOfOrderGeTwo hh_deg
  refine ⟨σ.symm, algHom_eq_of_eqOn_X (fun i ↦ ?_) hψ_loc fun i ↦ ?_⟩
  · change PowerSeries.constantCoeff (φ (σ.symm (MvPowerSeries.X i))) = 0
    rw [hσ i, map_add, hh_eq i, add_sub_cancel]
    exact hψ_loc i
  · change φ (σ.symm (MvPowerSeries.X i)) = ψ (MvPowerSeries.X i)
    rw [hσ i, map_add, hh_eq i, add_sub_cancel]

/-- A local Gorenstein curve parametrization `φ` whose value semigroup has multiplicity at least
`3` is `(c - 1)`-left-right-determined, where `c = (valueSemigroup φ).numericalConductor`. -/
theorem IsGorensteinCurveParam.isLeftRightDetermined_conductor_sub_one
    {φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (hgor : IsGorensteinCurveParam φ) (hloc : IsLocalParam φ)
    (hm : 3 ≤ (valueSemigroup φ).numericalMultiplicity) :
    IsLeftRightDetermined ((valueSemigroup φ).numericalConductor - 1) φ :=
  (hgor.isLeftDetermined_conductor_sub_one hloc hm).isLeftRightDetermined

end FiniteDeterminacy

section Witnesses

private theorem const_cuspVec :
    ∀ i : Fin 2, PowerSeries.constantCoeff
      ((![PowerSeries.X ^ 3, PowerSeries.X ^ 4] : Fin 2 → PowerSeries ℚ) i) = 0 := fun i ↦ by
  fin_cases i <;> simp

private lemma coeff_cuspParam34 (p : MvPowerSeries (Fin 2) ℚ) (m : ℕ) :
    (algHomOfLocalParam const_cuspVec p).coeff m =
      finsum fun β : Fin 2 →₀ ℕ ↦
        p.coeff β • if m = 3 * β 0 + 4 * β 1 then (1 : ℚ) else 0 := by
  classical
  rw [algHomOfLocalParam_apply]
  have hcoe :
      (PowerSeries.coeff m)
        (MvPowerSeries.subst
          (![PowerSeries.X ^ 3, PowerSeries.X ^ 4] : Fin 2 → PowerSeries ℚ) p) =
      MvPowerSeries.coeff (Finsupp.single () m)
        (MvPowerSeries.subst
          (![PowerSeries.X ^ 3, PowerSeries.X ^ 4] : Fin 2 → PowerSeries ℚ) p) := rfl
  rw [hcoe, MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero const_cuspVec)]
  refine finsum_congr fun β ↦ ?_
  have hprod :
      (β.prod fun s e ↦ (![PowerSeries.X ^ 3, PowerSeries.X ^ 4] s : PowerSeries ℚ) ^ e) =
        PowerSeries.X ^ (3 * β 0 + 4 * β 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul, ← pow_add]
  rw [hprod, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow]

/-- Canonical `E₆` cusp parametrization `ℚ⟦X₀, X₁⟧ →ₐ[ℚ] ℚ⟦T⟧` sending `X₀ ↦ T³` and `X₁ ↦ T⁴`.
-/
noncomputable def cuspParam34 : MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] PowerSeries ℚ :=
  algHomOfLocalParam const_cuspVec

/-- Evaluation of `cuspParam34` on arbitrary `p : MvPowerSeries (Fin 2) ℚ` as substitution. -/
theorem cuspParam34_apply (p : MvPowerSeries (Fin 2) ℚ) :
    cuspParam34 p = MvPowerSeries.subst ![PowerSeries.X ^ 3, PowerSeries.X ^ 4] p :=
  algHomOfLocalParam_apply const_cuspVec p

/-- Evaluation of `cuspParam34` on the indeterminates `MvPowerSeries.X i`. -/
@[simp]
theorem cuspParam34_X (i : Fin 2) :
    cuspParam34 (MvPowerSeries.X i) = ![PowerSeries.X ^ 3, PowerSeries.X ^ 4] i :=
  algHomOfLocalParam_X _ i

/-- `cuspParam34` is a local parametrization. -/
theorem isLocalParam_cuspParam34 : IsLocalParam cuspParam34 := fun i ↦ by
  rw [cuspParam34_X]
  exact const_cuspVec i

/-- The value semigroup of `cuspParam34` is `AddSubmonoid.closure {3, 4}`. -/
theorem valueSemigroup_cuspParam34 :
    valueSemigroup cuspParam34 = AddSubmonoid.closure ({3, 4} : Set ℕ) := by
  apply le_antisymm
  · intro d hd
    obtain ⟨f, ⟨p, hp⟩, _, hford⟩ := (mem_valueSemigroup_iff).mp hd
    change cuspParam34 p = f at hp
    subst hp
    have hcoeff : (cuspParam34 p).coeff d ≠ 0 := (PowerSeries.order_eq_nat.mp hford).1
    change (algHomOfLocalParam const_cuspVec p).coeff d ≠ 0 at hcoeff
    rw [coeff_cuspParam34] at hcoeff
    by_contra hnot
    apply hcoeff
    refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
    have hmem : 3 * β 0 + 4 * β 1 ∈ AddSubmonoid.closure ({3, 4} : Set ℕ) := by
      rw [AddSubmonoid.mem_closure_pair]
      exact ⟨β 0, β 1, by simp only [smul_eq_mul]; ring⟩
    have hne : d ≠ 3 * β 0 + 4 * β 1 := fun h ↦ hnot (h ▸ hmem)
    rw [ite_eq_right hne, smul_zero]
  · rw [AddSubmonoid.closure_le]
    intro d hd
    rcases hd with rfl | rfl
    · refine ⟨PowerSeries.X ^ 3, ⟨MvPowerSeries.X 0, ?_⟩, pow_ne_zero 3 PowerSeries.X_ne_zero,
        PowerSeries.order_X_pow 3⟩
      change cuspParam34 (MvPowerSeries.X 0) = PowerSeries.X ^ 3
      rw [cuspParam34_X]; rfl
    · refine ⟨PowerSeries.X ^ 4, ⟨MvPowerSeries.X 1, ?_⟩, pow_ne_zero 4 PowerSeries.X_ne_zero,
        PowerSeries.order_X_pow 4⟩
      change cuspParam34 (MvPowerSeries.X 1) = PowerSeries.X ^ 4
      rw [cuspParam34_X]; rfl

private theorem X_pow_six_mem_conductorSubmodule_cuspParam34 :
    (PowerSeries.X ^ 6 : PowerSeries ℚ) ∈ conductorSubmodule cuspParam34 := by
  rw [mem_conductorSubmodule_iff]
  intro y
  let P : Fin 3 → MvPowerSeries (Fin 2) ℚ := fun j β ↦
    if β 1 = 0 then y.coeff (3 * β 0 + j.val) else 0
  let p : MvPowerSeries (Fin 2) ℚ :=
    MvPowerSeries.X 0 ^ 2 * P 0 + MvPowerSeries.X 0 * MvPowerSeries.X 1 * P 1 +
      MvPowerSeries.X 1 ^ 2 * P 2
  refine ⟨p, ?_⟩
  change cuspParam34 p = PowerSeries.X ^ 6 * y
  have hP : ∀ (j : Fin 3) (m : ℕ),
      (cuspParam34 (P j)).coeff m = if 3 ∣ m then y.coeff (m + j.val) else 0 := by
    intro j m
    change (algHomOfLocalParam const_cuspVec (P j)).coeff m = _
    rw [coeff_cuspParam34]
    by_cases hm3 : 3 ∣ m
    · rw [ite_eq_left hm3]
      obtain ⟨q, rfl⟩ := hm3
      rw [finsum_eq_single _ (Finsupp.single 0 q)]
      · have h0 : (Finsupp.single (0 : Fin 2) q) 1 = 0 :=
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)
        have h00 : (Finsupp.single (0 : Fin 2) q) 0 = q := Finsupp.single_eq_same
        have hP0 : (P j).coeff (Finsupp.single 0 q) = y.coeff (3 * q + j.val) := by
          rw [MvPowerSeries.coeff_apply]
          dsimp only [P]
          rw [ite_eq_left h0, h00]
        rw [hP0, h0, h00, mul_zero, add_zero, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro β hβ
        by_cases hβ1 : β 1 = 0
        · have hβ0 : β 0 ≠ q := fun hq ↦ hβ (by
            ext1 i
            fin_cases i
            · exact hq.trans Finsupp.single_eq_same.symm
            · exact hβ1.trans (Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)).symm)
          rw [ite_eq_right (by omega : 3 * q ≠ 3 * β 0 + 4 * β 1), smul_zero]
        · have hP0 : (P j).coeff β = 0 := by
            rw [MvPowerSeries.coeff_apply]
            dsimp only [P]
            exact ite_eq_right hβ1
          rw [hP0, zero_smul]
    · rw [ite_eq_right hm3]
      refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
      by_cases hβ1 : β 1 = 0
      · rw [ite_eq_right (fun heq ↦ hm3 ⟨β 0, by omega⟩ : m ≠ 3 * β 0 + 4 * β 1), smul_zero]
      · have hP0 : (P j).coeff β = 0 := by
          rw [MvPowerSeries.coeff_apply]
          dsimp only [P]
          exact ite_eq_right hβ1
        rw [hP0, zero_smul]
  have hphi : cuspParam34 p = PowerSeries.X ^ 6 *
      (cuspParam34 (P 0) + PowerSeries.X ^ 1 * cuspParam34 (P 1) +
        PowerSeries.X ^ 2 * cuspParam34 (P 2)) := by
    dsimp only [p]
    simp only [map_add, map_mul, map_pow, cuspParam34_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hsum_y : cuspParam34 (P 0) + PowerSeries.X ^ 1 * cuspParam34 (P 1) +
      PowerSeries.X ^ 2 * cuspParam34 (P 2) = y := by
    ext m
    simp only [map_add, PowerSeries.coeff_X_pow_mul', hP, Fin.val_zero, Fin.val_one, Fin.val_two]
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hd0 : 3 ∣ m := Nat.dvd_of_mod_eq_zero h0
      have hterm1 : (if 1 ≤ m then if 3 ∣ m - 1 then y.coeff (m - 1 + 1) else 0 else 0) = 0 := by
        split_ifs with hm1 hd1
        · rw [Nat.dvd_iff_mod_eq_zero] at hd1; omega
        · rfl
        · rfl
      have hterm2 : (if 2 ≤ m then if 3 ∣ m - 2 then y.coeff (m - 2 + 2) else 0 else 0) = 0 := by
        split_ifs with hm2 hd2
        · rw [Nat.dvd_iff_mod_eq_zero] at hd2; omega
        · rfl
        · rfl
      rw [ite_eq_left hd0, hterm1, hterm2, add_zero, add_zero, add_zero]
    · have hm1 : 1 ≤ m := by omega
      have hd0 : ¬ 3 ∣ m := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      have hd1 : 3 ∣ m - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hterm2 : (if 2 ≤ m then if 3 ∣ m - 2 then y.coeff (m - 2 + 2) else 0 else 0) = 0 := by
        split_ifs with hm2 hd2
        · rw [Nat.dvd_iff_mod_eq_zero] at hd2; omega
        · rfl
        · rfl
      rw [ite_eq_right hd0, ite_eq_left hm1, ite_eq_left hd1, zero_add, hterm2, add_zero,
        show m - 1 + 1 = m by omega]
    · have hm1 : 1 ≤ m := by omega
      have hm2 : 2 ≤ m := by omega
      have hd0 : ¬ 3 ∣ m := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      have hd1 : ¬ 3 ∣ m - 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      have hd2 : 3 ∣ m - 2 := Nat.dvd_of_mod_eq_zero (by omega)
      rw [ite_eq_right hd0, ite_eq_left hm1, ite_eq_right hd1, ite_eq_left hm2, ite_eq_left hd2,
        zero_add, zero_add, show m - 2 + 2 = m by omega]
  rw [hphi, hsum_y]

/-- `cuspParam34` is a Gorenstein curve parametrization. -/
theorem isGorensteinCurveParam_cuspParam34 : IsGorensteinCurveParam cuspParam34 := by
  have hne : conductorSubmodule cuspParam34 ≠ ⊥ := fun hbot ↦ by
    have hmem : (PowerSeries.X ^ 6 : PowerSeries ℚ) ∈ (⊥ : Submodule ℚ (PowerSeries ℚ)) :=
      hbot ▸ X_pow_six_mem_conductorSubmodule_cuspParam34
    rw [Submodule.mem_bot] at hmem
    exact pow_ne_zero 6 PowerSeries.X_ne_zero hmem
  refine ⟨hne, ?_⟩
  rw [finrank_quotient_range_of_ne_bot hne, finrank_range_quotient_conductor_of_ne_bot hne,
    valueSemigroup_cuspParam34, AddSubmonoid.numericalConductor_closure_three_four,
    AddSubmonoid.numericalGenus_closure_three_four]

/-- The multiplicity of `valueSemigroup cuspParam34` is `3`. -/
theorem numericalMultiplicity_valueSemigroup_cuspParam34 :
    (valueSemigroup cuspParam34).numericalMultiplicity = 3 := by
  rw [valueSemigroup_cuspParam34]
  have hV : (AddSubmonoid.closure ({3, 4} : Set ℕ)).IsNumericalSemigroup :=
    ((AddSubmonoid.isSymmetricNumerical_iff _).mp
      AddSubmonoid.isSymmetricNumerical_closure_three_four).1
  refine le_antisymm
    (AddSubmonoid.numericalMultiplicity_le (AddSubmonoid.subset_closure (Set.mem_insert 3 {4}))
      (by decide)) ?_
  have hmem := AddSubmonoid.numericalMultiplicity_mem hV
  have hpos := AddSubmonoid.numericalMultiplicity_pos hV
  rw [AddSubmonoid.mem_closure_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  simp only [smul_eq_mul] at hab
  rcases eq_or_ne a 0 with rfl | _ <;> rcases eq_or_ne b 0 with rfl | _ <;> omega

/-- The conductor of `valueSemigroup cuspParam34` is `6`. -/
theorem numericalConductor_valueSemigroup_cuspParam34 :
    (valueSemigroup cuspParam34).numericalConductor = 6 := by
  rw [valueSemigroup_cuspParam34, AddSubmonoid.numericalConductor_closure_three_four]

/-- `cuspParam34` is `5`-left-determined. -/
theorem isLeftDetermined_five_cuspParam34 : IsLeftDetermined 5 cuspParam34 := by
  have h5 : 5 = (valueSemigroup cuspParam34).numericalConductor - 1 := by
    rw [numericalConductor_valueSemigroup_cuspParam34]
  rw [h5]
  refine isGorensteinCurveParam_cuspParam34.isLeftDetermined_conductor_sub_one
    isLocalParam_cuspParam34 ?_
  rw [numericalMultiplicity_valueSemigroup_cuspParam34]

private theorem const_perturbedVec :
    ∀ i : Fin 2, PowerSeries.constantCoeff
      ((![PowerSeries.X ^ 3 + PowerSeries.X ^ 5, PowerSeries.X ^ 4] :
        Fin 2 → PowerSeries ℚ) i) = 0 := fun i ↦ by
  fin_cases i <;> simp

/-- `cuspParam34` is not `4`-left-determined, as witnessed by `X₀ ↦ T³ + T⁵, X₁ ↦ T⁴`. -/
theorem not_isLeftDetermined_four_cuspParam34 : ¬ IsLeftDetermined 4 cuspParam34 := by
  intro hdet
  let ψ : MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] PowerSeries ℚ := algHomOfLocalParam const_perturbedVec
  have hagree : ∀ i : Fin 2, ∀ m ≤ 4,
      (ψ (MvPowerSeries.X i)).coeff m = (cuspParam34 (MvPowerSeries.X i)).coeff m := by
    intro i m hm
    rw [algHomOfLocalParam_X const_perturbedVec i, cuspParam34_X]
    fin_cases i
    · change (PowerSeries.coeff m) (PowerSeries.X ^ 3 + PowerSeries.X ^ 5) =
          (PowerSeries.coeff m) (PowerSeries.X ^ 3)
      rw [map_add, PowerSeries.coeff_X_pow m 5, ite_eq_right (by omega : m ≠ 5), add_zero]
    · rfl
  obtain ⟨σ, hσ⟩ := hdet ψ hagree
  have h0 := congrArg (fun (α : MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] PowerSeries ℚ) ↦
    (α (MvPowerSeries.X 0)).coeff 5) hσ
  have hψ5 : (ψ (MvPowerSeries.X 0)).coeff 5 = 1 := by
    rw [algHomOfLocalParam_X const_perturbedVec 0]
    change (PowerSeries.coeff 5) (PowerSeries.X ^ 3 + PowerSeries.X ^ 5) = 1
    rw [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    norm_num
  have hφ5 : (cuspParam34 (σ (MvPowerSeries.X 0))).coeff 5 = 0 := by
    change (algHomOfLocalParam const_cuspVec (σ (MvPowerSeries.X 0))).coeff 5 = 0
    rw [coeff_cuspParam34]
    refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
    rw [ite_eq_right (by omega : (5 : ℕ) ≠ 3 * β 0 + 4 * β 1), smul_zero]
  have hcomp : (cuspParam34.comp σ.toAlgHom (MvPowerSeries.X 0)).coeff 5 =
      (cuspParam34 (σ (MvPowerSeries.X 0))).coeff 5 := rfl
  rw [hcomp, hφ5, hψ5] at h0
  exact zero_ne_one h0

end Witnesses

end PaperLib.AlgebraicGeometry.CurveParametrization
