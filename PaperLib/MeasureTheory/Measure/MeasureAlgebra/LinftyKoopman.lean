/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra.KoopmanLp

import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

/-!
# Integral-Preserving `L^∞` Algebra Automorphisms and Strong Operator Topology

For a finite measure space `(X, μ)`, this file proves the converse Koopman correspondence
identifying `MeasurePreservingAlgebraAut μ` with unital multiplicative integral-preserving
`ℝ`-linear automorphisms `PaperLib.MeasureTheory.LinftyIntegralAut μ` of `Lp ℝ ∞ μ`, and
establishes the topological group isomorphism between the weak topology on
`MeasurePreservingAlgebraAut μ` and the `L¹`/`L²`-induced strong operator topology on the closed
unit ball of `L^∞(μ)`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.LinftyIntegralAut`: unital multiplicative integral-preserving `ℝ`-linear
  automorphisms of `Lp ℝ ∞ μ` (using Mathlib's canonical pointwise product `(f • g : Lp ℝ ∞ μ)`),
  equipped with the `L¹`-strong operator topology on the `L^∞` closed unit ball.
* `PaperLib.MeasureTheory.LinftyIntegralAut.toMeasurePreservingAlgebraAut` and
  `PaperLib.MeasureTheory.MeasurePreservingAlgebraAut.toLinftyIntegralAut`: inverse constructions
  between `LinftyIntegralAut μ` and `MeasurePreservingAlgebraAut μ`.
* `PaperLib.MeasureTheory.MeasurePreservingAlgebraAut.mulEquivLinftyIntegralAut` and
  `PaperLib.MeasureTheory.MeasurePreservingAlgebraAut.homeomorphLinftyIntegralAut`: canonical group
  and topological group isomorphism `MeasurePreservingAlgebraAut μ ≃ LinftyIntegralAut μ`.

## Main results

* `PaperLib.MeasureTheory.LinftyIntegralAut.nonneg_map_of_nonneg`,
  `PaperLib.MeasureTheory.LinftyIntegralAut.map_le_map_iff`,
  `PaperLib.MeasureTheory.LinftyIntegralAut.norm_map`,
  `PaperLib.MeasureTheory.LinftyIntegralAut.continuous`: every purely algebraic
  `U : LinftyIntegralAut μ` is automatically an order automorphism and an `L^∞`-isometry.
* `PaperLib.MeasureTheory.existsUnique_measurePreservingAlgebraAut_of_linftyAut`: every unital
  multiplicative integral-preserving `ℝ`-linear automorphism of `Lp ℝ ∞ μ` arises uniquely from a
  `MeasurePreservingAlgebraAut μ`.
* `PaperLib.MeasureTheory.MeasurePreservingAlgebraAut.tendsto_tfae_strongLp`,
  `PaperLib.MeasureTheory.MeasurePreservingAlgebraAut.tendsto_iff_strongL1_unitBall`,
  `PaperLib.MeasureTheory.MeasurePreservingAlgebraAut.tendsto_iff_strongL2_unitBall`: TFAE
  equivalence between weak convergence in `MeasurePreservingAlgebraAut μ` and `L^p`-strong operator
  convergence on the closed `L^∞` unit ball, on all of `Lp ℝ ∞ μ`, and on all of `Lp ℝ p μ`
  (`1 ≤ p < ∞`).
* `PaperLib.MeasureTheory.LinftyIntegralAut.instIsTopologicalGroup`,
  `PaperLib.MeasureTheory.LinftyIntegralAut.instPolishSpace`: `LinftyIntegralAut μ` is a Hausdorff
  topological group, and Polish whenever `MeasureAlgebra μ` is separable.
* `PaperLib.MeasureTheory.exists_nontrivial_linftyIntegralAut`: existence of a nontrivial
  involution in `LinftyIntegralAut μ` on an atomless standard Borel probability space.

## References

* D. H. Fremlin, *Measure Theory, Vol. 3: Measure Algebras* (2004), Torres Fremlin, Colchester,
  Ch. 36.
* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag New York, Ch. VIII,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

measure algebra, Koopman operator, L-infinity automorphism, strong operator topology, Polish group
-/

public section

open Filter Set Topology TopologicalSpace
open _root_.MeasureTheory
open scoped ENNReal symmDiff

namespace PaperLib.MeasureTheory

/-! ### Converse correspondence: integral-preserving `L^∞` algebra automorphisms -/

section LinftyIntegralAut

/-- A unital, multiplicative, integral-preserving `ℝ`-linear automorphism of `Lp ℝ ∞ μ` (using
Mathlib's canonical pointwise product `(f • g : Lp ℝ ∞ μ)` via `HolderTriple.instInfty`).
No continuity, isometry, or order-preservation assumption is included: all three follow
automatically. -/
structure LinftyIntegralAut {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] where
  /-- The underlying `ℝ`-linear equivalence of `Lp ℝ ∞ μ`. -/
  toLinearEquiv : Lp ℝ ∞ μ ≃ₗ[ℝ] Lp ℝ ∞ μ
  /-- Preservation of the constant-one unit in `Lp ℝ ∞ μ`. -/
  map_one' : toLinearEquiv (MeasureAlgebra.linftyOne μ) = MeasureAlgebra.linftyOne μ
  /-- Preservation of pointwise `L^∞` multiplication. -/
  map_mul' : ∀ f g : Lp ℝ ∞ μ, toLinearEquiv (f • g) = toLinearEquiv f • toLinearEquiv g
  /-- Preservation of the Bochner integral. -/
  integral_map' : ∀ f : Lp ℝ ∞ μ, ∫ x, (toLinearEquiv f) x ∂μ = ∫ x, f x ∂μ

namespace LinftyIntegralAut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

instance instEquivLike : EquivLike (LinftyIntegralAut μ) (Lp ℝ ∞ μ) (Lp ℝ ∞ μ) where
  coe U := U.toLinearEquiv
  inv U := U.toLinearEquiv.symm
  left_inv U := U.toLinearEquiv.left_inv
  right_inv U := U.toLinearEquiv.right_inv
  coe_injective' U V h _ := by
    cases U; cases V
    congr 1
    exact LinearEquiv.ext (congrFun h)

instance instLinearEquivClass :
    LinearEquivClass (LinftyIntegralAut μ) ℝ (Lp ℝ ∞ μ) (Lp ℝ ∞ μ) where
  map_add U := U.toLinearEquiv.map_add
  map_smulₛₗ U := U.toLinearEquiv.map_smul

/-- Two elements of `LinftyIntegralAut μ` are equal iff they agree pointwise on `Lp ℝ ∞ μ`. -/
@[ext]
theorem ext {U V : LinftyIntegralAut μ} (h : ∀ f : Lp ℝ ∞ μ, U f = V f) : U = V :=
  DFunLike.ext U V h

@[simp]
theorem map_one (U : LinftyIntegralAut μ) :
    U (MeasureAlgebra.linftyOne μ) = MeasureAlgebra.linftyOne μ :=
  U.map_one'

/-- `U` preserves the pointwise `L^∞` product `(f • g)`. -/
theorem map_smul_lp (U : LinftyIntegralAut μ) (f g : Lp ℝ ∞ μ) :
    U (f • g) = U f • U g :=
  U.map_mul' f g

@[simp]
theorem integral_map (U : LinftyIntegralAut μ) (f : Lp ℝ ∞ μ) :
    ∫ x, (U f) x ∂μ = ∫ x, f x ∂μ :=
  U.integral_map' f

instance instOne : One (LinftyIntegralAut μ) where
  one :=
    { toLinearEquiv := LinearEquiv.refl ℝ (Lp ℝ ∞ μ)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      integral_map' := fun _ ↦ rfl }

/-- Multiplication uses pullback order `(U * V) f = V (U f)`, matching
`MeasurePreservingAlgebraAut`. -/
instance instMul : Mul (LinftyIntegralAut μ) where
  mul U V :=
    { toLinearEquiv := U.toLinearEquiv.trans V.toLinearEquiv
      map_one' := by
        change V (U (MeasureAlgebra.linftyOne μ)) = MeasureAlgebra.linftyOne μ
        rw [U.map_one, V.map_one]
      map_mul' := fun f g ↦ by
        change V (U (f • g)) = V (U f) • V (U g)
        rw [U.map_smul_lp, V.map_smul_lp]
      integral_map' := fun f ↦ by
        change ∫ x, (V (U f)) x ∂μ = ∫ x, f x ∂μ
        rw [V.integral_map, U.integral_map] }

instance instInv : Inv (LinftyIntegralAut μ) where
  inv U :=
    { toLinearEquiv := U.toLinearEquiv.symm
      map_one' := by
        apply U.toLinearEquiv.injective
        exact (U.toLinearEquiv.apply_symm_apply _).trans U.map_one.symm
      map_mul' := fun f g ↦ by
        apply U.toLinearEquiv.injective
        change U (U.toLinearEquiv.symm (f • g)) =
          U (U.toLinearEquiv.symm f • U.toLinearEquiv.symm g)
        rw [U.map_smul_lp]
        exact (U.toLinearEquiv.apply_symm_apply _).trans
          (congrArg₂ (· • ·) (U.toLinearEquiv.apply_symm_apply f).symm
            (U.toLinearEquiv.apply_symm_apply g).symm)
      integral_map' := fun f ↦ by
        have h := U.integral_map (U.toLinearEquiv.symm f)
        change ∫ x, (U.toLinearEquiv (U.toLinearEquiv.symm f)) x ∂μ =
          ∫ x, (U.toLinearEquiv.symm f) x ∂μ at h
        rw [U.toLinearEquiv.apply_symm_apply] at h
        exact h.symm }

@[simp]
theorem one_apply (f : Lp ℝ ∞ μ) : (1 : LinftyIntegralAut μ) f = f := rfl

@[simp]
theorem mul_apply (U V : LinftyIntegralAut μ) (f : Lp ℝ ∞ μ) : (U * V) f = V (U f) := rfl

/-- Pointwise evaluation of the inverse `U⁻¹` in `LinftyIntegralAut μ`. -/
theorem inv_apply (U : LinftyIntegralAut μ) (f : Lp ℝ ∞ μ) :
    U⁻¹ f = U.toLinearEquiv.symm f := rfl

@[simp]
theorem inv_apply_apply (U : LinftyIntegralAut μ) (f : Lp ℝ ∞ μ) : U⁻¹ (U f) = f :=
  U.toLinearEquiv.left_inv f

@[simp]
theorem apply_inv_apply (U : LinftyIntegralAut μ) (f : Lp ℝ ∞ μ) : U (U⁻¹ f) = f :=
  U.toLinearEquiv.right_inv f

instance instGroup : Group (LinftyIntegralAut μ) where
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel U := ext fun f ↦ U.apply_inv_apply f

/-- Automatic positivity: every multiplicative `ℝ`-linear automorphism of `Lp ℝ ∞ μ` maps
nonnegative elements to nonnegative elements (via real square roots). -/
theorem nonneg_map_of_nonneg (U : LinftyIntegralAut μ) {f : Lp ℝ ∞ μ} (hf : 0 ≤ f) :
    0 ≤ U f := by
  obtain ⟨h, rfl⟩ := Lp.nonneg_iff_exists_mul_self.mp hf
  have hsq : U (h * h) = U h * U h := U.map_smul_lp h h
  rw [hsq]
  exact Lp.nonneg_iff_exists_mul_self.mpr ⟨U h, rfl⟩

/-- Automatic order isomorphism: every `U : LinftyIntegralAut μ` preserves and reflects the order
on `Lp ℝ ∞ μ`. -/
@[simp]
theorem map_le_map_iff (U : LinftyIntegralAut μ) {f g : Lp ℝ ∞ μ} :
    U f ≤ U g ↔ f ≤ g := by
  constructor
  · intro h
    have hsub : 0 ≤ U⁻¹ (U g - U f) := U⁻¹.nonneg_map_of_nonneg (sub_nonneg.mpr h)
    rw [map_sub, inv_apply_apply, inv_apply_apply, sub_nonneg] at hsub
    exact hsub
  · intro h
    have hsub : 0 ≤ U (g - f) := U.nonneg_map_of_nonneg (sub_nonneg.mpr h)
    rwa [map_sub, sub_nonneg] at hsub

private lemma linftyOne_eq_one : MeasureAlgebra.linftyOne μ = (1 : Lp ℝ ∞ μ) :=
  Lp.ext ((MeasureAlgebra.coeFn_linftyOne μ).trans Lp.coeFn_one.symm)

/-- Automatic `L^∞`-isometry: every purely algebraic `U : LinftyIntegralAut μ` preserves the
`Lp ℝ ∞ μ` norm. -/
@[simp]
theorem norm_map (U : LinftyIntegralAut μ) (f : Lp ℝ ∞ μ) : ‖U f‖ = ‖f‖ := by
  have hle : ∀ (V : LinftyIntegralAut μ) (g : Lp ℝ ∞ μ), ‖V g‖ ≤ ‖g‖ := fun V g ↦ by
    have hlo : -(‖g‖ • MeasureAlgebra.linftyOne μ) ≤ g := by
      rw [linftyOne_eq_one, neg_le, ← norm_neg g]
      exact Lp.le_norm_smul_one (-g)
    have hhi : g ≤ ‖g‖ • MeasureAlgebra.linftyOne μ := by
      rw [linftyOne_eq_one]
      exact Lp.le_norm_smul_one g
    have hlo' : -(‖g‖ • (1 : Lp ℝ ∞ μ)) ≤ V g := by
      have h : -(‖g‖ • MeasureAlgebra.linftyOne μ) ≤ V g := by
        simpa only [map_neg, map_smul, V.map_one] using (V.map_le_map_iff).mpr hlo
      rwa [linftyOne_eq_one] at h
    have hhi' : V g ≤ ‖g‖ • (1 : Lp ℝ ∞ μ) := by
      have h : V g ≤ ‖g‖ • MeasureAlgebra.linftyOne μ := by
        simpa only [map_smul, V.map_one] using (V.map_le_map_iff).mpr hhi
      rwa [linftyOne_eq_one] at h
    refine Lp.norm_top_le_of_ae_bound (norm_nonneg g) ?_
    filter_upwards [(Lp.coeFn_le _ _).mpr hlo', (Lp.coeFn_le _ _).mpr hhi',
      Lp.coeFn_neg (‖g‖ • (1 : Lp ℝ ∞ μ)), Lp.coeFn_smul ‖g‖ (1 : Lp ℝ ∞ μ),
      Lp.coeFn_one (E := ℝ) (μ := μ)] with x h1 h2 hneg hsmul hone
    rw [hneg, Pi.neg_apply, hsmul, Pi.smul_apply, hone, Pi.one_apply, smul_eq_mul, mul_one] at h1
    rw [hsmul, Pi.smul_apply, hone, Pi.one_apply, smul_eq_mul, mul_one] at h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h1, h2⟩
  refine le_antisymm (hle U f) ?_
  simpa using hle U⁻¹ (U f)

/-- Every `U : LinftyIntegralAut μ` is automatically norm-continuous on `Lp ℝ ∞ μ`. -/
@[fun_prop]
theorem continuous (U : LinftyIntegralAut μ) : Continuous (U : Lp ℝ ∞ μ → Lp ℝ ∞ μ) := by
  refine Isometry.continuous (Isometry.of_dist_eq fun f g ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, U.norm_map]

private lemma existsUnique_indicatorLp_map (U : LinftyIntegralAut μ) (a : MeasureAlgebra μ) :
    ∃! b : MeasureAlgebra μ, U (a.indicatorLp ∞) = b.indicatorLp ∞ := by
  rw [← MeasureAlgebra.idempotent_linfty_iff, ← U.map_smul_lp,
    ← MeasureAlgebra.indicatorLp_inf_eq_smul, inf_idem]

/-- Extract the unique `MeasurePreservingAlgebraAut μ` induced by `U : LinftyIntegralAut μ` via
its action on idempotent indicator classes in `Lp ℝ ∞ μ`. -/
noncomputable def toMeasurePreservingAlgebraAut (U : LinftyIntegralAut μ) :
    MeasurePreservingAlgebraAut μ := by
  let f : MeasureAlgebra μ → MeasureAlgebra μ :=
    fun a ↦ Classical.choose (existsUnique_indicatorLp_map U a)
  let g : MeasureAlgebra μ → MeasureAlgebra μ :=
    fun a ↦ Classical.choose (existsUnique_indicatorLp_map U⁻¹ a)
  have hf : ∀ a, U (a.indicatorLp ∞) = (f a).indicatorLp ∞ := fun a ↦
    (Classical.choose_spec (existsUnique_indicatorLp_map U a)).1
  have hg : ∀ a, U⁻¹ (a.indicatorLp ∞) = (g a).indicatorLp ∞ := fun a ↦
    (Classical.choose_spec (existsUnique_indicatorLp_map U⁻¹ a)).1
  refine
    { toBoundedLatticeHom :=
        { toFun := f
          map_sup' := fun a b ↦ by
            apply MeasureAlgebra.indicatorLp_injective ∞
            have hinf : f (a ⊓ b) = f a ⊓ f b := by
              apply MeasureAlgebra.indicatorLp_injective ∞
              rw [← hf (a ⊓ b), MeasureAlgebra.indicatorLp_inf_eq_smul, U.map_smul_lp, hf a, hf b,
                ← MeasureAlgebra.indicatorLp_inf_eq_smul]
            have hsum : (f (a ⊔ b)).indicatorLp ∞ + (f (a ⊓ b)).indicatorLp ∞ =
                (f a ⊔ f b).indicatorLp ∞ + (f (a ⊓ b)).indicatorLp ∞ := by
              rw [← hf (a ⊔ b), ← hf (a ⊓ b), ← map_add, MeasureAlgebra.indicatorLp_sup_add_inf,
                map_add, hf a, hf b, ← MeasureAlgebra.indicatorLp_sup_add_inf, hf (a ⊓ b), hinf]
            exact add_right_cancel hsum
          map_inf' := fun a b ↦ by
            apply MeasureAlgebra.indicatorLp_injective ∞
            rw [← hf (a ⊓ b), MeasureAlgebra.indicatorLp_inf_eq_smul, U.map_smul_lp, hf a, hf b,
              ← MeasureAlgebra.indicatorLp_inf_eq_smul]
          map_top' := by
            apply MeasureAlgebra.indicatorLp_injective ∞
            rw [← hf ⊤, ← MeasureAlgebra.linftyOne_def, U.map_one]
          map_bot' := by
            apply MeasureAlgebra.indicatorLp_injective ∞
            rw [← hf ⊥, MeasureAlgebra.indicatorLp_bot, map_zero] }
      measure_map := fun a ↦ by
        have htr : (f a).measure.toReal = a.measure.toReal := by
          rw [← MeasureAlgebra.integral_indicatorLp ∞ (f a), ← hf a, U.integral_map,
            MeasureAlgebra.integral_indicatorLp]
        exact (ENNReal.toReal_eq_toReal_iff' (MeasureAlgebra.measure_ne_top _)
          (MeasureAlgebra.measure_ne_top _)).mp htr
      invFun := g
      left_inv := fun a ↦ by
        apply MeasureAlgebra.indicatorLp_injective ∞
        rw [← hg (f a), ← hf a, U.inv_apply_apply]
      right_inv := fun a ↦ by
        apply MeasureAlgebra.indicatorLp_injective ∞
        rw [← hf (g a), ← hg a, U.apply_inv_apply] }

@[simp]
theorem indicatorLp_toMeasurePreservingAlgebraAut (U : LinftyIntegralAut μ)
    (a : MeasureAlgebra μ) :
    (U.toMeasurePreservingAlgebraAut a).indicatorLp ∞ = U (a.indicatorLp ∞) :=
  (Classical.choose_spec (existsUnique_indicatorLp_map U a)).1.symm

/-- Every `U : LinftyIntegralAut μ` coincides on all of `Lp ℝ ∞ μ` with the Koopman operator of
`U.toMeasurePreservingAlgebraAut`. -/
theorem koopmanLinfty_toMeasurePreservingAlgebraAut (U : LinftyIntegralAut μ) (f : Lp ℝ ∞ μ) :
    U.toMeasurePreservingAlgebraAut.koopmanLinfty f = U f := by
  refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) ∞).induction_on f ?_ ?_
  · exact isClosed_eq U.toMeasurePreservingAlgebraAut.koopmanLinfty.continuous U.continuous
  · intro sf
    change U.toMeasurePreservingAlgebraAut.koopmanLinfty (sf : Lp ℝ ∞ μ) = U (sf : Lp ℝ ∞ μ)
    rw [MeasureAlgebra.simpleFunc_eq_sum_indicatorLp ∞ sf]
    simp only [map_sum, map_smul, MeasurePreservingAlgebraAut.koopmanLinfty_indicatorLp,
      indicatorLp_toMeasurePreservingAlgebraAut]

end LinftyIntegralAut

namespace MeasurePreservingAlgebraAut

section LinftyAutConversion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- View `Φ.koopmanLinfty` as an element of `LinftyIntegralAut μ`. -/
noncomputable def toLinftyIntegralAut
    (Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ) :
    LinftyIntegralAut μ where
  toLinearEquiv := Φ.koopmanLinfty.toLinearEquiv
  map_one' := Φ.koopmanLinfty_linftyOne
  map_mul' := Φ.koopmanLinfty_smul_lp
  integral_map' := Φ.integral_koopmanLinfty

@[simp]
theorem toLinftyIntegralAut_apply
    (Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ) (f : Lp ℝ ∞ μ) :
    toLinftyIntegralAut Φ f = Φ.koopmanLinfty f := by rfl

/-- Left-inverse law between `toLinftyIntegralAut` and `toMeasurePreservingAlgebraAut`. -/
@[simp]
theorem toMeasurePreservingAlgebraAut_toLinftyIntegralAut
    (Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ) :
    (toLinftyIntegralAut Φ).toMeasurePreservingAlgebraAut = Φ := by
  ext a
  apply MeasureAlgebra.indicatorLp_injective ∞
  rw [LinftyIntegralAut.indicatorLp_toMeasurePreservingAlgebraAut, toLinftyIntegralAut_apply,
    _root_.MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_indicatorLp]

/-- Right-inverse law between `toLinftyIntegralAut` and `toMeasurePreservingAlgebraAut`. -/
@[simp]
theorem toLinftyIntegralAut_toMeasurePreservingAlgebraAut (U : LinftyIntegralAut μ) :
    toLinftyIntegralAut U.toMeasurePreservingAlgebraAut = U :=
  LinftyIntegralAut.ext U.koopmanLinfty_toMeasurePreservingAlgebraAut

end LinftyAutConversion

/-- Canonical group isomorphism `MeasurePreservingAlgebraAut μ ≃* LinftyIntegralAut μ`. -/
noncomputable def mulEquivLinftyIntegralAut {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    _root_.MeasureTheory.MeasurePreservingAlgebraAut μ ≃* LinftyIntegralAut μ where
  toFun := toLinftyIntegralAut
  invFun := LinftyIntegralAut.toMeasurePreservingAlgebraAut
  left_inv := toMeasurePreservingAlgebraAut_toLinftyIntegralAut
  right_inv := toLinftyIntegralAut_toMeasurePreservingAlgebraAut
  map_mul' Φ Ψ := LinftyIntegralAut.ext fun f ↦ Φ.koopmanLinfty_mul Ψ f

@[simp]
theorem mulEquivLinftyIntegralAut_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ) :
    mulEquivLinftyIntegralAut μ Φ = toLinftyIntegralAut Φ := by rfl

@[simp]
theorem mulEquivLinftyIntegralAut_symm_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (U : LinftyIntegralAut μ) :
    (mulEquivLinftyIntegralAut μ).symm U = U.toMeasurePreservingAlgebraAut := by rfl

end MeasurePreservingAlgebraAut

/-- **Converse Koopman correspondence (unbundled)**: for any finite measure `μ`, every unital
multiplicative integral-preserving `ℝ`-linear equivalence `U : Lp ℝ ∞ μ ≃ₗ[ℝ] Lp ℝ ∞ μ` arises
from a unique `Φ : MeasurePreservingAlgebraAut μ` via `Φ.koopmanLinfty`. -/
theorem existsUnique_measurePreservingAlgebraAut_of_linftyAut
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (U : Lp ℝ ∞ μ ≃ₗ[ℝ] Lp ℝ ∞ μ)
    (hone : U (MeasureAlgebra.linftyOne μ) = MeasureAlgebra.linftyOne μ)
    (hmul : ∀ f g : Lp ℝ ∞ μ, U (f • g) = U f • U g)
    (hint : ∀ f : Lp ℝ ∞ μ, ∫ x, (U f) x ∂μ = ∫ x, f x ∂μ) :
    ∃! Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ,
      ∀ f : Lp ℝ ∞ μ, Φ.koopmanLinfty f = U f := by
  let U' : LinftyIntegralAut μ := ⟨U, hone, hmul, hint⟩
  refine ⟨U'.toMeasurePreservingAlgebraAut, U'.koopmanLinfty_toMeasurePreservingAlgebraAut,
    fun Ψ hΨ ↦ ?_⟩
  ext a
  apply MeasureAlgebra.indicatorLp_injective ∞
  rw [LinftyIntegralAut.indicatorLp_toMeasurePreservingAlgebraAut]
  exact (_root_.MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_indicatorLp Ψ a).symm.trans
    (hΨ (a.indicatorLp ∞))

end LinftyIntegralAut

/-! ### Strong operator topology compatibility (`L¹` / `L²` / `L^p` on unit balls) -/

section StrongOperatorTopology

section StrongLpTFAE

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

namespace MeasurePreservingAlgebraAut

/-- For any finite measure `μ` and `1 ≤ p < ∞`, convergence of a filter of automorphisms in the
weak topology on `MeasurePreservingAlgebraAut μ` is equivalent to `L^p`-strong operator convergence
on the closed `L^∞` unit ball, on all of `Lp ℝ ∞ μ`, and on all of `Lp ℝ p μ`. -/
theorem tendsto_tfae_strongLp {ι : Type*} {l : Filter ι}
    {Φs : ι → _root_.MeasureTheory.MeasurePreservingAlgebraAut μ}
    {Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ}
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    List.TFAE
      [ Tendsto Φs l (𝓝 Φ),
        ∀ f : Lp ℝ ∞ μ, ‖f‖ ≤ 1 →
          Tendsto (fun i ↦ MeasureAlgebra.linftyToLp p ((Φs i).koopmanLinfty f)) l
            (𝓝 (MeasureAlgebra.linftyToLp p (Φ.koopmanLinfty f))),
        ∀ f : Lp ℝ ∞ μ,
          Tendsto (fun i ↦ MeasureAlgebra.linftyToLp p ((Φs i).koopmanLinfty f)) l
            (𝓝 (MeasureAlgebra.linftyToLp p (Φ.koopmanLinfty f))),
        ∀ f : Lp ℝ p μ,
          Tendsto (fun i ↦ (Φs i).koopmanLp p f) l (𝓝 (Φ.koopmanLp p f)) ] := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.elim).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  tfae_have 1 → 4 := by
    intro hweak f
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨sf, hsf⟩ := Metric.denseRange_iff.mp
      (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p) f (ε / 3) (by positivity)
    let s := Lp.simpleFunc.toSimpleFunc sf
    have hsf_tend : Tendsto (fun i ↦ (Φs i).koopmanLp p (sf : Lp ℝ p μ)) l
        (𝓝 (Φ.koopmanLp p (sf : Lp ℝ p μ))) := by
      rw [MeasureAlgebra.simpleFunc_eq_sum_indicatorLp p sf]
      simp only [map_sum, map_smul,
        _root_.MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_indicatorLp]
      refine tendsto_finsetSum _ fun c _ ↦ ?_
      let a := MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)
      refine Tendsto.const_smul ?_ c
      rw [tendsto_iff_dist_tendsto_zero]
      have hdist_eq : (fun i ↦ dist ((Φs i a).indicatorLp p) ((Φ a).indicatorLp p)) =
          fun i ↦ (dist (Φs i a) (Φ a)) ^ (1 / p.toReal) := by
        funext i
        rw [dist_eq_norm, MeasureAlgebra.norm_indicatorLp_sub p hp_top]
      rw [hdist_eq]
      have ha : Tendsto (fun i ↦ dist (Φs i a) (Φ a)) l (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp
          ((_root_.MeasureTheory.MeasurePreservingAlgebraAut.tendsto_iff_forall_eval.mp hweak) a)
      have hrpow :=
        ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p.toReal)).tendsto 0).comp ha
      exact hrpow.trans_eq (by rw [one_div, Real.zero_rpow (inv_ne_zero hp_pos.ne')])
    filter_upwards [Metric.tendsto_nhds.mp hsf_tend (ε / 3) (by positivity)] with i hi
    have h1 : dist ((Φs i).koopmanLp p f) ((Φs i).koopmanLp p (sf : Lp ℝ p μ)) =
        dist f (sf : Lp ℝ p μ) :=
      ((Φs i).koopmanLp p).isometry.dist_eq f (sf : Lp ℝ p μ)
    have h2 : dist (Φ.koopmanLp p (sf : Lp ℝ p μ)) (Φ.koopmanLp p f) =
        dist (sf : Lp ℝ p μ) f :=
      (Φ.koopmanLp p).isometry.dist_eq (sf : Lp ℝ p μ) f
    have hsf' : dist (sf : Lp ℝ p μ) f < ε / 3 := by
      rw [dist_comm]
      exact hsf
    calc dist ((Φs i).koopmanLp p f) (Φ.koopmanLp p f)
        ≤ dist ((Φs i).koopmanLp p f) ((Φs i).koopmanLp p (sf : Lp ℝ p μ)) +
            dist ((Φs i).koopmanLp p (sf : Lp ℝ p μ)) (Φ.koopmanLp p f) := dist_triangle _ _ _
      _ ≤ dist ((Φs i).koopmanLp p f) ((Φs i).koopmanLp p (sf : Lp ℝ p μ)) +
            (dist ((Φs i).koopmanLp p (sf : Lp ℝ p μ)) (Φ.koopmanLp p (sf : Lp ℝ p μ)) +
              dist (Φ.koopmanLp p (sf : Lp ℝ p μ)) (Φ.koopmanLp p f)) :=
          add_le_add_right (dist_triangle _ _ _) _
      _ = dist (sf : Lp ℝ p μ) f +
            (dist ((Φs i).koopmanLp p (sf : Lp ℝ p μ)) (Φ.koopmanLp p (sf : Lp ℝ p μ)) +
              dist (sf : Lp ℝ p μ) f) := by
          rw [h1, h2, dist_comm f (sf : Lp ℝ p μ)]
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hsf' (add_lt_add hi hsf')
      _ = ε := by ring
  tfae_have 4 → 3 := fun h4 f ↦ by
    simpa only [_root_.MeasureTheory.MeasurePreservingAlgebraAut.linftyToLp_koopmanLinfty] using
      h4 (MeasureAlgebra.linftyToLp p f)
  tfae_have 3 → 2 := fun h3 f _ ↦ h3 f
  tfae_have 2 → 1 := by
    intro h2
    rw [_root_.MeasureTheory.MeasurePreservingAlgebraAut.tendsto_iff_forall_eval]
    intro a
    have ha := h2 (a.indicatorLp ∞) (MeasureAlgebra.norm_indicatorLp_top_le_one a)
    simp only [_root_.MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_indicatorLp,
      MeasureAlgebra.linftyToLp_indicatorLp] at ha
    rw [tendsto_iff_dist_tendsto_zero] at ha ⊢
    have hpow : (fun i ↦ dist (Φs i a) (Φ a)) =
        fun i ↦ (dist ((Φs i a).indicatorLp p) ((Φ a).indicatorLp p)) ^ p.toReal := by
      funext i
      rw [dist_eq_norm, MeasureAlgebra.norm_indicatorLp_sub p hp_top,
        ← Real.rpow_mul dist_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hpow]
    have hcont := ((Real.continuous_rpow_const hp_pos.le).tendsto 0).comp ha
    exact hcont.trans_eq (by simp [Real.zero_rpow hp_pos.ne'])
  tfae_finish

/-- Weak convergence in `MeasurePreservingAlgebraAut μ` is equivalent to `L¹`-strong operator
convergence on the closed unit ball of `Lp ℝ ∞ μ`. -/
theorem tendsto_iff_strongL1_unitBall {ι : Type*} {l : Filter ι}
    {Φs : ι → _root_.MeasureTheory.MeasurePreservingAlgebraAut μ}
    {Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ} :
    Tendsto Φs l (𝓝 Φ) ↔
      ∀ f : Lp ℝ ∞ μ, ‖f‖ ≤ 1 →
        Tendsto (fun i ↦ MeasureAlgebra.linftyToLp 1 ((Φs i).koopmanLinfty f)) l
          (𝓝 (MeasureAlgebra.linftyToLp 1 (Φ.koopmanLinfty f))) :=
  (tendsto_tfae_strongLp (l := l) (Φs := Φs) (Φ := Φ) 1 ENNReal.one_ne_top).out 1 2

/-- Weak convergence in `MeasurePreservingAlgebraAut μ` is equivalent to `L²`-strong operator
convergence on the closed unit ball of `Lp ℝ ∞ μ`. -/
theorem tendsto_iff_strongL2_unitBall {ι : Type*} {l : Filter ι}
    {Φs : ι → _root_.MeasureTheory.MeasurePreservingAlgebraAut μ}
    {Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ} :
    Tendsto Φs l (𝓝 Φ) ↔
      ∀ f : Lp ℝ ∞ μ, ‖f‖ ≤ 1 →
        Tendsto (fun i ↦ MeasureAlgebra.linftyToLp 2 ((Φs i).koopmanLinfty f)) l
          (𝓝 (MeasureAlgebra.linftyToLp 2 (Φ.koopmanLinfty f))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact (tendsto_tfae_strongLp (l := l) (Φs := Φs) (Φ := Φ) 2 (by norm_num)).out 1 2

end MeasurePreservingAlgebraAut

namespace LinftyIntegralAut

/-- The strong operator topology on `LinftyIntegralAut μ`: the topology induced by `L¹`-strong
convergence on the closed unit ball of `Lp ℝ ∞ μ` (which agrees with `L^p`-strong operator
convergence on the unit ball and on all of `Lp ℝ ∞ μ` for every `1 ≤ p < ∞`, including `L²`). -/
noncomputable instance instTopologicalSpace : TopologicalSpace (LinftyIntegralAut μ) :=
  TopologicalSpace.induced
    (fun U : LinftyIntegralAut μ ↦
      fun f : Metric.closedBall (0 : Lp ℝ ∞ μ) 1 ↦
        MeasureAlgebra.linftyToLp (μ := μ) 1 (U f.1))
    Pi.topologicalSpace

/-- The canonical evaluation on the closed `L^∞` unit ball into `L¹(μ)` is an inducing map for
the strong operator topology on `LinftyIntegralAut μ`. -/
theorem isInducing_strongL1_unitBall :
    Topology.IsInducing
      (fun U : LinftyIntegralAut μ ↦
        fun f : Metric.closedBall (0 : Lp ℝ ∞ μ) 1 ↦
          MeasureAlgebra.linftyToLp (μ := μ) 1 (U f.1)) :=
  ⟨rfl⟩

/-- Convergence in `LinftyIntegralAut μ` is equivalent to `L¹`-strong operator convergence on the
closed `L^∞` unit ball. -/
theorem tendsto_iff_strongL1_unitBall {ι : Type*} {l : Filter ι}
    {Us : ι → LinftyIntegralAut μ} {U : LinftyIntegralAut μ} :
    Tendsto Us l (𝓝 U) ↔
      ∀ f : Lp ℝ ∞ μ, ‖f‖ ≤ 1 →
        Tendsto (fun i ↦ MeasureAlgebra.linftyToLp 1 (Us i f)) l
          (𝓝 (MeasureAlgebra.linftyToLp 1 (U f))) := by
  rw [isInducing_strongL1_unitBall.tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro h f hf
    exact h ⟨f, by simpa only [Metric.mem_closedBall, dist_zero_right] using hf⟩
  · rintro h ⟨f, hf⟩
    exact h f (by simpa only [Metric.mem_closedBall, dist_zero_right] using hf)

/-- Convergence in `LinftyIntegralAut μ` is equivalent to `L^p`-strong operator convergence on the
closed `L^∞` unit ball for every `1 ≤ p < ∞` (in particular `L¹` and `L²`). -/
theorem tendsto_iff_strongLp_unitBall {ι : Type*} {l : Filter ι}
    {Us : ι → LinftyIntegralAut μ} {U : LinftyIntegralAut μ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Tendsto Us l (𝓝 U) ↔
      ∀ f : Lp ℝ ∞ μ, ‖f‖ ≤ 1 →
        Tendsto (fun i ↦ MeasureAlgebra.linftyToLp p (Us i f)) l
          (𝓝 (MeasureAlgebra.linftyToLp p (U f))) := by
  have hL1 := tendsto_iff_strongL1_unitBall (l := l) (Us := Us) (U := U)
  have h1 := MeasurePreservingAlgebraAut.tendsto_iff_strongL1_unitBall
    (l := l) (Φs := fun i ↦ (Us i).toMeasurePreservingAlgebraAut)
    (Φ := U.toMeasurePreservingAlgebraAut)
  have hp := (MeasurePreservingAlgebraAut.tendsto_tfae_strongLp
    (l := l) (Φs := fun i ↦ (Us i).toMeasurePreservingAlgebraAut)
    (Φ := U.toMeasurePreservingAlgebraAut) p hp_top).out 1 2
  simp only [koopmanLinfty_toMeasurePreservingAlgebraAut] at h1 hp
  exact hL1.trans (h1.symm.trans hp)

/-- Convergence in `LinftyIntegralAut μ` is equivalent to `L^p`-strong operator convergence on all
of `Lp ℝ ∞ μ` for every `1 ≤ p < ∞`. -/
theorem tendsto_iff_strongLp {ι : Type*} {l : Filter ι}
    {Us : ι → LinftyIntegralAut μ} {U : LinftyIntegralAut μ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Tendsto Us l (𝓝 U) ↔
      ∀ f : Lp ℝ ∞ μ,
        Tendsto (fun i ↦ MeasureAlgebra.linftyToLp p (Us i f)) l
          (𝓝 (MeasureAlgebra.linftyToLp p (U f))) := by
  have h1 := MeasurePreservingAlgebraAut.tendsto_iff_strongL1_unitBall
    (l := l) (Φs := fun i ↦ (Us i).toMeasurePreservingAlgebraAut)
    (Φ := U.toMeasurePreservingAlgebraAut)
  have hp := (MeasurePreservingAlgebraAut.tendsto_tfae_strongLp
    (l := l) (Φs := fun i ↦ (Us i).toMeasurePreservingAlgebraAut)
    (Φ := U.toMeasurePreservingAlgebraAut) p hp_top).out 1 3
  simp only [koopmanLinfty_toMeasurePreservingAlgebraAut] at h1 hp
  exact (tendsto_iff_strongL1_unitBall (l := l) (Us := Us) (U := U)).trans (h1.symm.trans hp)

end LinftyIntegralAut

end StrongLpTFAE

namespace MeasurePreservingAlgebraAut

/-- Canonical homeomorphism `MeasurePreservingAlgebraAut μ ≃ₜ LinftyIntegralAut μ` identifying
the weak topology on `MeasurePreservingAlgebraAut μ` with the `L¹`/`L²`-induced strong operator
topology on the closed `L^∞` unit ball. -/
noncomputable def homeomorphLinftyIntegralAut {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    _root_.MeasureTheory.MeasurePreservingAlgebraAut μ ≃ₜ LinftyIntegralAut μ where
  toFun := toLinftyIntegralAut
  invFun := LinftyIntegralAut.toMeasurePreservingAlgebraAut
  left_inv := toMeasurePreservingAlgebraAut_toLinftyIntegralAut
  right_inv := toLinftyIntegralAut_toMeasurePreservingAlgebraAut
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro Φ
    rw [ContinuousAt, LinftyIntegralAut.tendsto_iff_strongL1_unitBall]
    exact tendsto_iff_strongL1_unitBall.mp tendsto_id
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro U
    rw [ContinuousAt, tendsto_iff_strongL1_unitBall]
    have h := (LinftyIntegralAut.tendsto_iff_strongL1_unitBall
      (l := 𝓝 U) (Us := fun V : LinftyIntegralAut μ ↦ V) (U := U)).mp tendsto_id
    intro f hf
    simpa only [LinftyIntegralAut.koopmanLinfty_toMeasurePreservingAlgebraAut] using h f hf

@[simp]
theorem homeomorphLinftyIntegralAut_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ) :
    homeomorphLinftyIntegralAut μ Φ = toLinftyIntegralAut Φ := by rfl

@[simp]
theorem homeomorphLinftyIntegralAut_symm_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (U : LinftyIntegralAut μ) :
    (homeomorphLinftyIntegralAut μ).symm U = U.toMeasurePreservingAlgebraAut := by rfl

end MeasurePreservingAlgebraAut

namespace LinftyIntegralAut

section TopologicalGroup

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

instance instIsTopologicalGroup : IsTopologicalGroup (LinftyIntegralAut μ) where
  continuous_mul := by
    let e := MeasurePreservingAlgebraAut.homeomorphLinftyIntegralAut μ
    have h := e.continuous.comp
      (continuous_mul.comp (e.symm.continuous.prodMap e.symm.continuous))
    have heq : (fun p : LinftyIntegralAut μ × LinftyIntegralAut μ ↦ p.1 * p.2) =
        fun p ↦ e (e.symm p.1 * e.symm p.2) := by
      funext ⟨U, V⟩
      change U * V = (MeasurePreservingAlgebraAut.mulEquivLinftyIntegralAut μ)
        ((MeasurePreservingAlgebraAut.mulEquivLinftyIntegralAut μ).symm U *
          (MeasurePreservingAlgebraAut.mulEquivLinftyIntegralAut μ).symm V)
      rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rwa [heq]
  continuous_inv := by
    let e := MeasurePreservingAlgebraAut.homeomorphLinftyIntegralAut μ
    have h := e.continuous.comp (continuous_inv.comp e.symm.continuous)
    have heq : (fun U : LinftyIntegralAut μ ↦ U⁻¹) = fun U ↦ e (e.symm U)⁻¹ := by
      funext U
      change U⁻¹ = (MeasurePreservingAlgebraAut.mulEquivLinftyIntegralAut μ)
        ((MeasurePreservingAlgebraAut.mulEquivLinftyIntegralAut μ).symm U)⁻¹
      rw [map_inv, MulEquiv.apply_symm_apply]
    rwa [heq]

instance instT2Space : T2Space (LinftyIntegralAut μ) :=
  (MeasurePreservingAlgebraAut.homeomorphLinftyIntegralAut μ).symm.isEmbedding.t2Space

instance instPolishSpace [SeparableSpace (MeasureAlgebra μ)] :
    PolishSpace (LinftyIntegralAut μ) :=
  (MeasurePreservingAlgebraAut.homeomorphLinftyIntegralAut μ).symm.isClosedEmbedding.polishSpace

end TopologicalGroup

end LinftyIntegralAut

end StrongOperatorTopology

/-! ### Existence of a nontrivial involution -/

section Examples

/-- Existence of a nontrivial involution in `LinftyIntegralAut μ` on an atomless standard Borel
probability space: the reflection involution on `[-1, 1]` induces `U : LinftyIntegralAut μ`
with `U ≠ 1` and `U * U = 1`, realized by a nontrivial `Φ : MeasurePreservingAlgebraAut μ`. -/
theorem exists_nontrivial_linftyIntegralAut :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (Φ : _root_.MeasureTheory.MeasurePreservingAlgebraAut μ)
      (U : LinftyIntegralAut μ),
      U = MeasurePreservingAlgebraAut.toLinftyIntegralAut Φ ∧ U ≠ 1 ∧ U * U = 1 := by
  obtain ⟨μ, hprob, Φ, hne, hsq⟩ := exists_nontrivial_measurePreservingAlgebraAut
  refine ⟨μ, hprob, Φ, MeasurePreservingAlgebraAut.toLinftyIntegralAut Φ, rfl, ?_, ?_⟩
  · intro h1
    apply hne
    have h := congrArg LinftyIntegralAut.toMeasurePreservingAlgebraAut h1
    rw [MeasurePreservingAlgebraAut.toMeasurePreservingAlgebraAut_toLinftyIntegralAut] at h
    rw [h]
    ext a
    apply MeasureAlgebra.indicatorLp_injective ∞
    simp only [LinftyIntegralAut.indicatorLp_toMeasurePreservingAlgebraAut,
      LinftyIntegralAut.one_apply,
      _root_.MeasureTheory.MeasurePreservingAlgebraAut.one_apply]
  · refine LinftyIntegralAut.ext fun f ↦ ?_
    rw [LinftyIntegralAut.mul_apply, MeasurePreservingAlgebraAut.toLinftyIntegralAut_apply,
      MeasurePreservingAlgebraAut.toLinftyIntegralAut_apply,
      ← _root_.MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_mul, hsq,
      _root_.MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_one,
      LinftyIntegralAut.one_apply]

end Examples

end PaperLib.MeasureTheory
