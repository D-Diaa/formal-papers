/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.TwistedTheta
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Volume
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Global Hecke Mellin Kernel for Primitive Ray Class Characters

This module constructs the averaged global theta kernel `heckeKernel ψ u` (`u > 0`) for any
primitive ray class character `ψ` of a number field `K`, establishing every analytic and
functional property needed to instantiate Mathlib's `WeakFEPair` / `IsStrongFEPair` in the
analytic continuation of Hecke L-functions.

## Main definitions

* `TauCeti.LFunctions.UnitModTorsion`: the unit group `(𝓞 K)ˣ` modulo roots of unity, acting
  freely and measure-preservingly on `normOneSurface K` via `unitScale`.
* `TauCeti.LFunctions.classScale`: the radial scaling factor
  `N(𝔟) * 2^(-r₂) * √(N(𝔣₀) * |d_K|)` for an ideal `𝔟` prime to `ψ.conductor`.
* `TauCeti.LFunctions.classKernel`: the surface-averaged twisted theta kernel for a single ideal
  class representative `𝔟` over a unit fundamental domain `D`.
* `TauCeti.LFunctions.heckeKernel`: the global Hecke Mellin kernel summed over the class group
  `ClassGroup (𝓞 K)`.
* `TauCeti.LFunctions.heckeKernelConst`: the constant term of `heckeKernel ψ` (`0` for `ψ ≠ 1`,
  and `h_K * 2^(r₁ + r₂ - 1) * R_K / w_K` for `ψ = 1`).

## Main results

* `TauCeti.LFunctions.isFundamentalDomain_of_isUnitFundamentalDomain`: every
  `IsUnitFundamentalDomain K D` pulls back to an `IsFundamentalDomain` of `UnitModTorsion K` on
  `(normOneSurface K, surfaceHaar K)`.
* `TauCeti.LFunctions.setIntegral_eq_of_isUnitFundamentalDomain`: integrals of unit-invariant
  functions over any two unit fundamental domains are equal.
* `TauCeti.LFunctions.classKernel_eq_of_classGroup_eq`: `classKernel ψ D 𝔟 u` depends only on
  the ideal class of `𝔟` in `ClassGroup (𝓞 K)`.
* `TauCeti.LFunctions.heckeKernel_inv`: exact functional equation
  `heckeKernel ψ u⁻¹ = rootNumber ψ * √u * heckeKernel ψ⁻¹ u` (`0 < u`).
* `TauCeti.LFunctions.continuousOn_heckeKernel`: `heckeKernel ψ` is continuous on `(0, ∞)`.
* `TauCeti.LFunctions.exists_norm_heckeKernel_sub_const_le` and
  `TauCeti.LFunctions.isBigO_heckeKernel_sub_const_rpow`: uniform stretched-exponential and
  rapid polynomial decay of `heckeKernel ψ u - heckeKernelConst ψ` as `u → ∞`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding
open scoped Pointwise Real nonZeroDivisors Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K]

/-! ### 1. Unit quotient action and fundamental domains on `normOneSurface K` -/

variable (K) in
/-- The unit group `(𝓞 K)ˣ` modulo roots of unity `NumberField.Units.torsion K`, bundled as a
distinct type so its measure-preserving action on `normOneSurface K` incurs no instance diamonds. -/
@[ext]
structure UnitModTorsion where
  /-- The underlying coset in `(𝓞 K)ˣ ⧸ torsion K`. -/
  val : (𝓞 K)ˣ ⧸ NumberField.Units.torsion K

namespace UnitModTorsion

/-- Constructor from a unit of `𝓞 K`. -/
def mkUnit (u : (𝓞 K)ˣ) : UnitModTorsion K :=
  ⟨QuotientGroup.mk u⟩

instance : CommGroup (UnitModTorsion K) where
  mul a b := ⟨a.val * b.val⟩
  mul_assoc a b c := UnitModTorsion.ext (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul a := UnitModTorsion.ext (one_mul _)
  mul_one a := UnitModTorsion.ext (mul_one _)
  inv a := ⟨a.val⁻¹⟩
  inv_mul_cancel a := UnitModTorsion.ext (inv_mul_cancel _)
  mul_comm a b := UnitModTorsion.ext (mul_comm _ _)

@[simp]
theorem val_one : ((1 : UnitModTorsion K).val) = 1 := rfl

@[simp]
theorem val_mul (a b : UnitModTorsion K) : (a * b).val = a.val * b.val := rfl

@[simp]
theorem val_inv (a : UnitModTorsion K) : (a⁻¹).val = a.val⁻¹ := rfl

@[simp]
theorem mkUnit_one : mkUnit (1 : (𝓞 K)ˣ) = (1 : UnitModTorsion K) := by
  apply UnitModTorsion.ext
  exact QuotientGroup.mk_one _

@[simp]
theorem mkUnit_mul (u v : (𝓞 K)ˣ) :
    mkUnit (u * v) = mkUnit u * mkUnit v := by
  apply UnitModTorsion.ext
  exact QuotientGroup.mk_mul _ u v

@[simp]
theorem mkUnit_inv (u : (𝓞 K)ˣ) :
    mkUnit u⁻¹ = (mkUnit u)⁻¹ := by
  apply UnitModTorsion.ext
  exact QuotientGroup.mk_inv _ u

theorem mkUnit_surjective : Function.Surjective (mkUnit (K := K)) := fun g ↦ by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective g.val
  exact ⟨u, UnitModTorsion.ext hu⟩

theorem mkUnit_eq_iff (u v : (𝓞 K)ˣ) :
    mkUnit u = mkUnit v ↔ u⁻¹ * v ∈ NumberField.Units.torsion K := by
  simp only [mkUnit, UnitModTorsion.ext_iff, QuotientGroup.eq]

variable [NumberField K]

instance : Countable (UnitModTorsion K) := by
  have : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  have : Countable (𝓞 K)ˣ := Units.val_injective.countable
  exact mkUnit_surjective.countable

instance : MulAction (UnitModTorsion K) (normOneSurface K) where
  smul g x :=
    Quotient.liftOn' g.val
      (fun u ↦ ⟨unitScale u (x : realSpace K), (unitScale_mem_normOneSurface u).mpr x.2⟩)
      fun u v h ↦ by
        apply Subtype.ext
        have htor : u⁻¹ * v ∈ NumberField.Units.torsion K := QuotientGroup.leftRel_apply.mp h
        have hfix : unitScale (u⁻¹ * v) (x : realSpace K) = (x : realSpace K) :=
          (unitScale_eq_self_iff (fun w ↦ ((mem_normOneSurface.mp x.2).1 w).ne') _).mpr htor
        calc unitScale u (x : realSpace K)
            = unitScale u (unitScale (u⁻¹ * v) (x : realSpace K)) := by rw [hfix]
          _ = unitScale v (x : realSpace K) := by rw [unitScale_unitScale, mul_inv_cancel_left]
  one_smul x := Subtype.ext (unitScale_one (x : realSpace K))
  mul_smul g₁ g₂ x := by
    obtain ⟨u₁, rfl⟩ := mkUnit_surjective g₁
    obtain ⟨u₂, rfl⟩ := mkUnit_surjective g₂
    exact Subtype.ext (unitScale_unitScale u₁ u₂ (x : realSpace K)).symm

@[simp]
theorem mkUnit_smul (u : (𝓞 K)ˣ) (x : normOneSurface K) :
    ((mkUnit u • x : normOneSurface K) : realSpace K) = unitScale u (x : realSpace K) := by
  change ((Quotient.liftOn' (QuotientGroup.mk u) _ _ : normOneSurface K) : realSpace K) = _
  rfl

private theorem smul_eq_surfaceMul (g : UnitModTorsion K) :
    ∃ c : normOneSurface K, ∀ x : normOneSurface K, g • x = surfaceMul c x := by
  obtain ⟨u, rfl⟩ := mkUnit_surjective g
  have h1 : (1 : realSpace K) ∈ normOneSurface K :=
    mem_normOneSurface.mpr ⟨fun _ ↦ zero_lt_one, by simp⟩
  refine ⟨⟨unitScale u 1, (unitScale_mem_normOneSurface u).mpr h1⟩, fun x ↦ Subtype.ext ?_⟩
  rw [mkUnit_smul]
  ext w
  simp [unitScale_apply, surfaceMul_apply]

instance : MeasurableConstSMul (UnitModTorsion K) (normOneSurface K) where
  measurable_const_smul g := by
    obtain ⟨c, hc⟩ := smul_eq_surfaceMul g
    rw [show (fun x : normOneSurface K ↦ g • x) = surfaceMul c from funext hc]
    exact (surfaceMul c).continuous.measurable

instance : SMulInvariantMeasure (UnitModTorsion K) (normOneSurface K) (surfaceHaar K) where
  measure_preimage_smul g s hs := by
    obtain ⟨c, hc⟩ := smul_eq_surfaceMul g
    have hpre : (fun x ↦ g • x) ⁻¹' s = (surfaceMul c) ⁻¹' s := by
      ext x
      simp [hc x]
    rw [hpre, ← Measure.map_apply (surfaceMul c).continuous.measurable hs,
      (measurePreserving_surfaceMul c).map_eq]

end UnitModTorsion

variable [NumberField K]

/-- **Every unit fundamental domain `D` pulls back to a `MeasureTheory.IsFundamentalDomain`** for
the action of `UnitModTorsion K` on `(normOneSurface K, surfaceHaar K)`. -/
theorem isFundamentalDomain_of_isUnitFundamentalDomain {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    IsFundamentalDomain (UnitModTorsion K) (Subtype.val ⁻¹' D) (surfaceHaar K) := by
  refine IsFundamentalDomain.mk' (measurable_subtype_coe hD.measurableSet).nullMeasurableSet
    fun x ↦ ?_
  obtain ⟨u, hu⟩ := hD.exists_unitScale_mem x.1 x.2
  refine ⟨UnitModTorsion.mkUnit u, by simpa only [Set.mem_preimage, UnitModTorsion.mkUnit_smul]
    using hu, fun g hg ↦ ?_⟩
  obtain ⟨v, rfl⟩ := UnitModTorsion.mkUnit_surjective g
  rw [UnitModTorsion.mkUnit_eq_iff]
  have hv : unitScale v x.1 ∈ D := by
    simpa only [Set.mem_preimage, UnitModTorsion.mkUnit_smul] using hg
  have hmem : unitScale (v * u⁻¹) (unitScale u x.1) ∈ D := by
    rwa [unitScale_unitScale, inv_mul_cancel_right]
  have htor : v * u⁻¹ ∈ NumberField.Units.torsion K := (hD.unitScale_mem_iff _ hu _).mp hmem
  simpa only [mul_inv_rev, inv_inv, mul_comm] using (NumberField.Units.torsion K).inv_mem htor

/-- **Fundamental-domain invariance of surface integrals**: a `unitScale`-invariant function on
`normOneSurface K` has the same `surfaceHaar K`-integral over any two unit fundamental domains. -/
theorem setIntegral_eq_of_isUnitFundamentalDomain {D₁ D₂ : Set (realSpace K)}
    (hD₁ : IsUnitFundamentalDomain K D₁) (hD₂ : IsUnitFundamentalDomain K D₂)
    {f : normOneSurface K → ℂ}
    (hf : ∀ (u : (𝓞 K)ˣ) (x : normOneSurface K),
      f ⟨unitScale u (x : realSpace K), (unitScale_mem_normOneSurface u).mpr x.2⟩ = f x) :
    ∫ x in Subtype.val ⁻¹' D₁, f x ∂surfaceHaar K =
      ∫ x in Subtype.val ⁻¹' D₂, f x ∂surfaceHaar K := by
  refine (isFundamentalDomain_of_isUnitFundamentalDomain hD₁).setIntegral_eq
    (isFundamentalDomain_of_isUnitFundamentalDomain hD₂) fun g x ↦ ?_
  obtain ⟨u, rfl⟩ := UnitModTorsion.mkUnit_surjective g
  have heq : UnitModTorsion.mkUnit u • x =
      ⟨unitScale u (x : realSpace K), (unitScale_mem_normOneSurface u).mpr x.2⟩ :=
    Subtype.ext (UnitModTorsion.mkUnit_smul u x)
  rw [heq]
  exact hf u x

/-! ### 2. Ideal class radial scale and class kernel -/

/-- The radial scaling parameter `V(ψ, 𝔟) = N(𝔟) * 2^(-r₂) * √(N(𝔣₀) * |d_K|)` attached to an
ideal `𝔟` prime to the conductor `ψ.conductor`. -/
def classScale (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) : ℝ :=
  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
    √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|)

theorem classScale_def (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) :
    classScale ψ 𝔟 = (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
      √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|) := (rfl)

theorem classScale_pos (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) : 0 < classScale ψ 𝔟 := by
  have h𝔟 : 0 < (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).1)
  have h𝔣 : 0 < (Ideal.absNorm ψ.conductor.finitePart : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [classScale_def]
  positivity

/-- For any complementary triple `(𝔟, 𝔠, δ)`, the product of scales satisfies
`classScale ψ 𝔟 * classScale ψ⁻¹ 𝔠 = |N_{K/ℚ}(δ)| * 4^(-r₂)`. -/
theorem classScale_mul_of_isComplementaryTriple (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) :
    classScale ψ 𝔟 * classScale ψ⁻¹ 𝔠 =
      |(Algebra.norm ℚ (δ : K) : ℝ)| * (4⁻¹ : ℝ) ^ nrComplexPlaces K := by
  have hspan := congrArg Ideal.absNorm hT.2.2
  simp only [map_mul, Ideal.absNorm_span_singleton, NumberField.absNorm_differentIdeal K (𝓞 K)]
    at hspan
  have hnorm : |(Algebra.norm ℚ (δ : K) : ℝ)| = ((Algebra.norm ℤ δ).natAbs : ℝ) := by
    have hq : Algebra.norm ℚ (δ : K) = ((Algebra.norm ℤ δ : ℤ) : ℚ) :=
      (Algebra.coe_norm_int δ).symm
    rw [hq, Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hreal : |(Algebra.norm ℚ (δ : K) : ℝ)| =
      (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (Ideal.absNorm ψ.conductor.finitePart : ℝ) *
        |(NumberField.discr K : ℝ)| * (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ) := by
    rw [hnorm, hspan]
    push_cast
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h4 : (2⁻¹ : ℝ) ^ nrComplexPlaces K * (2⁻¹ : ℝ) ^ nrComplexPlaces K =
      (4⁻¹ : ℝ) ^ nrComplexPlaces K := by
    rw [← mul_pow]
    norm_num
  have hsq : √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|) *
      √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|) =
      (Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)| :=
    Real.mul_self_sqrt (by positivity)
  rw [classScale_def, classScale_def]
  change (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
      √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|) *
      ((Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
        √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|)) = _
  calc (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
        √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|) *
        ((Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
          √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|))
      = (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ) *
          ((2⁻¹ : ℝ) ^ nrComplexPlaces K * (2⁻¹ : ℝ) ^ nrComplexPlaces K) *
          (√((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|) *
            √((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|)) := by
          ring
    _ = (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ) *
          (4⁻¹ : ℝ) ^ nrComplexPlaces K *
          ((Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)|) := by
          rw [h4, hsq]
    _ = |(Algebra.norm ℚ (δ : K) : ℝ)| * (4⁻¹ : ℝ) ^ nrComplexPlaces K := by
          rw [hreal]; ring

/-- If `(γ) = 𝔟₂ * 𝔟₁⁻¹` as fractional ideals, then `classScale ψ 𝔟₂ = |N(γ)| * classScale ψ 𝔟₁`. -/
theorem classScale_eq_mul_of_principal (ψ : PrimitiveRayClassCharacter K)
    {𝔟₁ 𝔟₂ : integralIdealsPrimeTo ψ.conductor} {γ : Kˣ}
    (hγ : (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) =
      ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) :
    classScale ψ 𝔟₂ = |(Algebra.norm ℚ (γ : K) : ℝ)| * classScale ψ 𝔟₁ := by
  obtain ⟨a, b, hb, hγ_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (γ : K)
  have hbK : ((b : 𝓞 K) : K) ≠ 0 := by
    exact (RingOfIntegers.coe_ne_zero_iff (x := b)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have haK : ((a : 𝓞 K) : K) ≠ 0 := by
    intro h0
    have h0' : (γ : K) = 0 := by rw [← hγ_eq, show algebraMap (𝓞 K) K a = 0 from h0, zero_div]
    exact γ.ne_zero h0'
  have h𝔟₁ne : (((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟₁.2)).1
  have hideal_frac :
      ((Ideal.span {a} * (𝔟₁ : Ideal (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.span {b} * (𝔟₂ : Ideal (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    have hγ' : (FractionalIdeal.spanSingleton (𝓞 K)⁰ (γ : K)) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) *
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K))⁻¹ := by
      rw [← hγ_eq, div_eq_mul_inv, map_mul, ← FractionalIdeal.spanSingleton_inv]
    have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) *
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K))⁻¹ =
        ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      rw [← hγ', ← coe_toPrincipalIdeal, hγ]
    have hb_ne : FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hbK
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) *
            ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        = FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) *
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K))⁻¹) *
            ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [mul_left_comm (FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K)),
              mul_inv_cancel₀ hb_ne, mul_one]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) *
            (((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
              ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
            ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by rw [hspan]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) *
            ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [mul_assoc, mul_assoc, inv_mul_cancel₀ h𝔟₁ne, mul_one]
  have hideal : Ideal.span {a} * (𝔟₁ : Ideal (𝓞 K)) = Ideal.span {b} * (𝔟₂ : Ideal (𝓞 K)) :=
    FractionalIdeal.coeIdeal_injective hideal_frac
  have habs := congrArg Ideal.absNorm hideal
  simp only [map_mul, Ideal.absNorm_span_singleton] at habs
  have hnorm_a : |(Algebra.norm ℚ (a : K) : ℝ)| = ((Algebra.norm ℤ a).natAbs : ℝ) := by
    rw [← Algebra.coe_norm_int a, Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  have hnorm_b : |(Algebra.norm ℚ (b : K) : ℝ)| = ((Algebra.norm ℤ b).natAbs : ℝ) := by
    rw [← Algebra.coe_norm_int b, Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  have hnorm_b_ne : |(Algebra.norm ℚ (b : K) : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hbK))
  have hnorm_γ : |(Algebra.norm ℚ (γ : K) : ℝ)| =
      |(Algebra.norm ℚ (a : K) : ℝ)| / |(Algebra.norm ℚ (b : K) : ℝ)| := by
    have hq : Algebra.norm ℚ (γ : K) = Algebra.norm ℚ (a : K) / Algebra.norm ℚ (b : K) := by
      refine eq_div_of_mul_eq (Algebra.norm_ne_zero_iff.mpr hbK) ?_
      rw [← map_mul, ← hγ_eq]
      change Algebra.norm ℚ (((a : K) / (b : K)) * (b : K)) = _
      rw [div_mul_cancel₀ _ hbK]
    rw [hq, Rat.cast_div, abs_div]
  have hratio : (Ideal.absNorm (𝔟₂ : Ideal (𝓞 K)) : ℝ) =
      |(Algebra.norm ℚ (γ : K) : ℝ)| * (Ideal.absNorm (𝔟₁ : Ideal (𝓞 K)) : ℝ) := by
    have hreal : |(Algebra.norm ℚ (a : K) : ℝ)| * (Ideal.absNorm (𝔟₁ : Ideal (𝓞 K)) : ℝ) =
        |(Algebra.norm ℚ (b : K) : ℝ)| * (Ideal.absNorm (𝔟₂ : Ideal (𝓞 K)) : ℝ) := by
      rw [hnorm_a, hnorm_b]
      exact_mod_cast habs
    rw [hnorm_γ]
    field_simp [hnorm_b_ne]
    linarith
  rw [classScale_def, classScale_def, hratio]
  ring

/-- The **class-level Hecke Mellin kernel** for an ideal `𝔟` prime to `ψ.conductor`, integrated
over a subset `D` of the norm-one hypersurface. -/
def classKernel (ψ : PrimitiveRayClassCharacter K) (D : Set (realSpace K))
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (u : ℝ) : ℂ :=
  (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
    (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
    ∫ x in Subtype.val ⁻¹' D,
      twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / classScale ψ 𝔟 ^ 2))
        ∂surfaceHaar K

theorem classKernel_def (ψ : PrimitiveRayClassCharacter K) (D : Set (realSpace K))
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (u : ℝ) :
    classKernel ψ D 𝔟 u =
      (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
        ∫ x in Subtype.val ⁻¹' D,
          twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / classScale ψ 𝔟 ^ 2))
            ∂surfaceHaar K := (rfl)

/-- `classKernel ψ D 𝔟 u` is independent of the choice of unit fundamental domain `D`. -/
theorem classKernel_eq_of_isUnitFundamentalDomain (ψ : PrimitiveRayClassCharacter K)
    {D₁ D₂ : Set (realSpace K)} (hD₁ : IsUnitFundamentalDomain K D₁)
    (hD₂ : IsUnitFundamentalDomain K D₂)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (u : ℝ) :
    classKernel ψ D₁ 𝔟 u = classKernel ψ D₂ 𝔟 u := by
  rw [classKernel_def, classKernel_def]
  congr 1
  refine setIntegral_eq_of_isUnitFundamentalDomain hD₁ hD₂ fun w x ↦ ?_
  dsimp only
  rw [surfaceScale_unitScale, twistedTheta_unitScale]

/-- **Change-of-ideal identity for `twistedTheta`**: if `(γ) = 𝔟₂ * 𝔟₁⁻¹`, then
`twistedTheta ψ 𝔟₂ y = ψ(𝔟₂) * ψ(𝔟₁)⁻¹ * twistedTheta ψ 𝔟₁ (placeSq γ * y)`. -/
theorem twistedTheta_of_principal_ratio (ψ : PrimitiveRayClassCharacter K)
    {𝔟₁ 𝔟₂ : integralIdealsPrimeTo ψ.conductor} {γ : Kˣ}
    (hγ : (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) =
      ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
    (y : realSpace K) :
    twistedTheta ψ 𝔟₂ y =
      (ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔟₁ : ℂ)⁻¹ *
        twistedTheta ψ 𝔟₁ (placeSq (γ : K) * y) := by
  have hγ_mem : γ ∈ primeToSubgroup ψ.conductor := by
    rw [← NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff]
    have hprod : toPrincipalIdeal (𝓞 K) K γ =
        (NumberFieldArithmetic.integralIdealsAwayHom K ψ.conductor.support 𝔟₂ :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
          (NumberFieldArithmetic.integralIdealsAwayHom K ψ.conductor.support 𝔟₁ :
            (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      simpa only [NumberFieldArithmetic.coe_integralIdealsAwayHom] using hγ
    rw [hprod]
    exact Subgroup.mul_mem _
      (NumberFieldArithmetic.integralIdealsAwayHom K ψ.conductor.support 𝔟₂).2
      (Subgroup.inv_mem _
        (NumberFieldArithmetic.integralIdealsAwayHom K ψ.conductor.support 𝔟₁).2)
  let γ' : primeToSubgroup ψ.conductor := ⟨γ, hγ_mem⟩
  have hγ_class : principalRayClass ψ.conductor γ' =
      idealClass ψ.conductor 𝔟₂ * (idealClass ψ.conductor 𝔟₁)⁻¹ := by
    rw [principalRayClass_apply, idealClass_apply, idealClass_apply, ← map_inv, ← map_mul]
    congr 1
    apply Subtype.ext
    apply Units.ext
    rw [NumberFieldArithmetic.coe_principalIdealAway, Subgroup.coe_mul, Subgroup.coe_inv,
      Units.val_mul, Units.val_inv_eq_inv_val]
    simpa only [NumberFieldArithmetic.coe_integralIdealsAwayHom] using hγ
  have hchar : (finiteChar ψ (residueHom ψ.conductor γ') : ℂ) *
      (archSign ψ.conductor.infinitePart (γ : K) : ℂ) =
      (ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔟₁ : ℂ)⁻¹ := by
    have h := character_principalRayClass ψ γ'
    rw [hγ_class, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at h
    simpa only [RayClassCharacter.onIdeals_apply] using h.symm
  -- Bijection `e : 𝔟₁ ≃ 𝔟₂` given by multiplication by `γ`.
  have h𝔟₁ne : ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟₁.2)).1
  have h𝔟₂ne : ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟₂.2)).1
  have hmul_mem (a₁ : (𝔟₁ : Ideal (𝓞 K))) :
      (γ : K) * ((a₁ : 𝓞 K) : K) ∈ ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (γ : K))
      (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ a₁.2)
    rw [← coe_toPrincipalIdeal, hγ, mul_assoc, inv_mul_cancel₀ h𝔟₁ne, mul_one] at h
    exact h
  have hinv_mem (a₂ : (𝔟₂ : Ideal (𝓞 K))) :
      ((γ⁻¹ : Kˣ) : K) * ((a₂ : 𝓞 K) : K) ∈ ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    have hγinv : (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((γ⁻¹ : Kˣ) : K)) =
        ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, ← coe_toPrincipalIdeal,
        hγ, mul_inv, inv_inv, mul_comm]
    have h := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((γ⁻¹ : Kˣ) : K))
      (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ a₂.2)
    rw [hγinv, mul_assoc, inv_mul_cancel₀ h𝔟₂ne, mul_one] at h
    exact h
  let e : ↥(𝔟₁ : Ideal (𝓞 K)) ≃ ↥(𝔟₂ : Ideal (𝓞 K)) :=
    { toFun := fun a₁ ↦
        let h := (FractionalIdeal.mem_coeIdeal _).mp (hmul_mem a₁)
        ⟨h.choose, h.choose_spec.1⟩
      invFun := fun a₂ ↦
        let h := (FractionalIdeal.mem_coeIdeal _).mp (hinv_mem a₂)
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun a₁ ↦ by
        ext
        have h1 := ((FractionalIdeal.mem_coeIdeal _).mp (hmul_mem a₁)).choose_spec
        have h2 := ((FractionalIdeal.mem_coeIdeal _).mp
          (hinv_mem ⟨((FractionalIdeal.mem_coeIdeal _).mp (hmul_mem a₁)).choose,
            h1.1⟩)).choose_spec
        change (algebraMap (𝓞 K) K _) = ((a₁ : 𝓞 K) : K)
        rw [h2.2]
        change ((γ⁻¹ : Kˣ) : K) * algebraMap (𝓞 K) K _ = _
        rw [h1.2, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun a₂ ↦ by
        ext
        have h1 := ((FractionalIdeal.mem_coeIdeal _).mp (hinv_mem a₂)).choose_spec
        have h2 := ((FractionalIdeal.mem_coeIdeal _).mp
          (hmul_mem ⟨((FractionalIdeal.mem_coeIdeal _).mp (hinv_mem a₂)).choose,
            h1.1⟩)).choose_spec
        change (algebraMap (𝓞 K) K _) = ((a₂ : 𝓞 K) : K)
        rw [h2.2]
        change (γ : K) * algebraMap (𝓞 K) K _ = _
        rw [h1.2, ← mul_assoc, Units.mul_inv, one_mul] }
  have he_coe (a₁ : (𝔟₁ : Ideal (𝓞 K))) :
      ((e a₁ : 𝓞 K) : K) = (γ : K) * ((a₁ : 𝓞 K) : K) :=
    ((FractionalIdeal.mem_coeIdeal _).mp (hmul_mem a₁)).choose_spec.2
  -- Relate `finiteCharExt ψ (e a₁)` to `finiteCharExt ψ a₁`.
  obtain ⟨r, s, hs_sub, hrs⟩ :=
    ψ.conductor.finitePart.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
      (fun w hw ↦ (mem_primeToSubgroup.mp hγ_mem w (by simpa using hw)).le)
  have hs_mk : Ideal.Quotient.mk ψ.conductor.finitePart s = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk ψ.conductor.finitePart), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs_sub
  have hr_mk : Ideal.Quotient.mk ψ.conductor.finitePart r =
      (residueHom ψ.conductor γ' : 𝓞 K ⧸ ψ.conductor.finitePart) := by
    rw [← residue_eq γ' hs_sub hrs, coe_residueHom]
  have hfin_eq (a₁ : (𝔟₁ : Ideal (𝓞 K))) :
      finiteCharExt ψ (e a₁ : 𝓞 K) =
        (finiteChar ψ (residueHom ψ.conductor γ') : ℂ) * finiteCharExt ψ (a₁ : 𝓞 K) := by
    have hO : s * (e a₁ : 𝓞 K) = r * (a₁ : 𝓞 K) := by
      apply Subtype.ext
      change ((s : 𝓞 K) : K) * ((e a₁ : 𝓞 K) : K) = ((r : 𝓞 K) : K) * ((a₁ : 𝓞 K) : K)
      rw [he_coe, show ((r : 𝓞 K) : K) = ((s : 𝓞 K) : K) * (γ : K) from hrs, mul_assoc]
    have hmk : Ideal.Quotient.mk ψ.conductor.finitePart (e a₁ : 𝓞 K) =
        (residueHom ψ.conductor γ' : 𝓞 K ⧸ ψ.conductor.finitePart) *
          Ideal.Quotient.mk ψ.conductor.finitePart (a₁ : 𝓞 K) := by
      have := congrArg (Ideal.Quotient.mk ψ.conductor.finitePart) hO
      simpa only [map_mul, hs_mk, one_mul, hr_mk] using this
    by_cases hu : IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart (a₁ : 𝓞 K))
    · have hu' : Ideal.Quotient.mk ψ.conductor.finitePart (e a₁ : 𝓞 K) =
          ((residueHom ψ.conductor γ' * hu.unit : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ) :
            𝓞 K ⧸ ψ.conductor.finitePart) := by
        rw [hmk, Units.val_mul, IsUnit.unit_spec]
      rw [finiteCharExt_of_isUnit ψ hu', finiteCharExt_of_isUnit ψ hu.unit_spec.symm,
        map_mul, Units.val_mul]
    · have hnu' : ¬IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart (e a₁ : 𝓞 K)) := by
        rw [hmk]
        intro h
        exact hu (isUnit_of_mul_isUnit_right h)
      rw [finiteCharExt_of_not_isUnit ψ hnu', finiteCharExt_of_not_isUnit ψ hu, mul_zero]
  rw [twistedTheta_def, twistedTheta_def, ← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun a₁ ↦ ?_
  rw [hfin_eq a₁, he_coe, map_mul, twistedArchGaussian_mul_mixedEmbedding]
  calc (finiteChar ψ (residueHom ψ.conductor γ') : ℂ) * finiteCharExt ψ (a₁ : 𝓞 K) *
        ((archSign ψ.conductor.infinitePart (γ : K) : ℂ) *
          twistedArchGaussian ψ.conductor.infinitePart (placeSq (γ : K) * y)
            (mixedEmbedding K ((a₁ : 𝓞 K) : K)))
      = ((finiteChar ψ (residueHom ψ.conductor γ') : ℂ) *
          (archSign ψ.conductor.infinitePart (γ : K) : ℂ)) *
          (finiteCharExt ψ (a₁ : 𝓞 K) *
            twistedArchGaussian ψ.conductor.infinitePart (placeSq (γ : K) * y)
              (mixedEmbedding K ((a₁ : 𝓞 K) : K))) := by ring
    _ = _ := by rw [hchar]

/-- **Class invariance of `classKernel`**: ideals `𝔟₁, 𝔟₂` in the same ideal class of
`ClassGroup (𝓞 K)` produce the exact same `classKernel`. -/
theorem classKernel_eq_of_classGroup_eq (ψ : PrimitiveRayClassCharacter K)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {𝔟₁ 𝔟₂ : integralIdealsPrimeTo ψ.conductor}
    (hcls : ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔟₁) =
      ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔟₂))
    {u : ℝ} (hu : 0 < u) :
    classKernel ψ D 𝔟₂ u = classKernel ψ D 𝔟₁ u := by
  have h1 : ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔟₂ * (fractionalIdealOfPrimeTo 𝔟₁)⁻¹) =
      1 := by
    rw [map_mul, map_inv, hcls, mul_inv_cancel]
  obtain ⟨γ, hγu⟩ := ClassGroup.mk_eq_one_iff_exists.mp h1
  have hγ : (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) =
      ((𝔟₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((𝔟₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    have := congrArg Units.val hγu
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val, coe_fractionalIdealOfPrimeTo] using this
  have hpos_γ : ∀ w : InfinitePlace K, 0 < placeSq (γ : K) w := placeSq_pos γ.ne_zero
  set c : normOneSurface K :=
    ⟨surfacePart (placeSq (γ : K)), surfacePart_mem_normOneSurface hpos_γ⟩
  have hscale_γ : ∀ x : normOneSurface K,
      placeSq (γ : K) * surfaceScale (x : realSpace K) (u / classScale ψ 𝔟₂ ^ 2) =
        surfaceScale (surfaceMul c x : realSpace K) (u / classScale ψ 𝔟₁ ^ 2) := fun x ↦ by
    have hV₁ : 0 < classScale ψ 𝔟₁ := classScale_pos ψ 𝔟₁
    have hN : 0 < archNorm (placeSq (γ : K)) := archNorm_pos hpos_γ
    have hN_eq : archNorm (placeSq (γ : K)) = |(Algebra.norm ℚ (γ : K) : ℝ)| ^ 2 := by
      rw [archNorm_placeSq (γ : K), Rat.cast_abs]
    have hrad : archNorm (placeSq (γ : K)) * (u / classScale ψ 𝔟₂ ^ 2) =
        u / classScale ψ 𝔟₁ ^ 2 := by
      rw [hN_eq, classScale_eq_mul_of_principal ψ hγ]
      have hna : |(Algebra.norm ℚ (γ : K) : ℝ)| ≠ 0 :=
        abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr γ.ne_zero))
      field_simp [hna, hV₁.ne']
    ext w
    simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, c,
      surfacePart_apply _ hN.le, ← hrad, Real.mul_rpow hN.le (div_nonneg hu.le (sq_nonneg _))]
    have hr : (archNorm (placeSq (γ : K))) ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hN _).ne'
    field_simp [hr]
  have hpre : surfaceMul c ⁻¹' (Subtype.val ⁻¹' (((c : realSpace K) * ·) '' D)) =
      Subtype.val ⁻¹' D := by
    ext x
    simp only [Set.mem_preimage, surfaceMul_apply]
    refine Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦ ?_
    exact mul_left_cancel₀ ((mem_normOneSurface.mp c.2).1 w).ne' (congrFun hab w)
  have hcancel : (ψ.character.onIdeals 𝔟₂ : ℂ)⁻¹ *
      ((ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔟₁ : ℂ)⁻¹) =
      (ψ.character.onIdeals 𝔟₁ : ℂ)⁻¹ := by
    rw [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  rw [classKernel_def]
  have hcongr : ∀ x : normOneSurface K,
      twistedTheta ψ 𝔟₂ (surfaceScale (x : realSpace K) (u / classScale ψ 𝔟₂ ^ 2)) =
        ((ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔟₁ : ℂ)⁻¹) *
          twistedTheta ψ 𝔟₁
            (surfaceScale (surfaceMul c x : realSpace K) (u / classScale ψ 𝔟₁ ^ 2)) :=
    fun x ↦ by rw [twistedTheta_of_principal_ratio ψ hγ, hscale_γ x]
  simp_rw [hcongr, integral_const_mul]
  rw [← hpre, (measurePreserving_surfaceMul c).setIntegral_preimage_emb
    (surfaceMul c).measurableEmbedding (fun y : normOneSurface K ↦
      twistedTheta ψ 𝔟₁ (surfaceScale (y : realSpace K) (u / classScale ψ 𝔟₁ ^ 2)))]
  have h_eq : (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
      (ψ.character.onIdeals 𝔟₂ : ℂ)⁻¹ *
      (((ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔟₁ : ℂ)⁻¹) *
        ∫ y in Subtype.val ⁻¹' (((c : realSpace K) * ·) '' D),
          twistedTheta ψ 𝔟₁ (surfaceScale (y : realSpace K) (u / classScale ψ 𝔟₁ ^ 2))
            ∂surfaceHaar K) =
      classKernel ψ (((c : realSpace K) * ·) '' D) 𝔟₁ u := by
    rw [classKernel_def, ← mul_assoc, mul_assoc ((2 : ℂ) ^ nrComplexPlaces K / _), hcancel]
  rw [h_eq]
  exact classKernel_eq_of_isUnitFundamentalDomain ψ (hD.mul c.2) hD 𝔟₁ u

/-- **Class-level inversion law**: for any complementary triple `(𝔟, 𝔠, δ)` and any unit
fundamental domain `D`,
`classKernel ψ D 𝔟 u⁻¹ = rootNumber ψ * √u * classKernel ψ⁻¹ D 𝔠 u` (`0 < u`). -/
theorem classKernel_inv (ψ : PrimitiveRayClassCharacter K)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) {u : ℝ} (hu : 0 < u) :
    classKernel ψ D 𝔟 u⁻¹ =
      rootNumber ψ * (√u : ℂ) * classKernel ψ⁻¹ D 𝔠 u := by
  have hV𝔟 : 0 < classScale ψ 𝔟 := classScale_pos ψ 𝔟
  have hV𝔠 : 0 < classScale ψ⁻¹ 𝔠 := classScale_pos ψ⁻¹ 𝔠
  have hδK : (δ : K) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff (x := δ)).mpr hT.1
  have hm : ∀ w : InfinitePlace K, (0 : ℝ) < (mult w : ℝ) ^ 2 := fun w ↦
    pow_pos (zero_lt_one.trans_le one_le_mult) 2
  have hα_pos : ∀ w : InfinitePlace K,
      0 < ((fun v : InfinitePlace K ↦ (mult v : ℝ) ^ 2) * (placeSq (δ : K))⁻¹) w := fun w ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply]
    exact mul_pos (hm w) (inv_pos.mpr (placeSq_pos hδK w))
  set α : realSpace K := (fun v : InfinitePlace K ↦ (mult v : ℝ) ^ 2) * (placeSq (δ : K))⁻¹
  set c : normOneSurface K := ⟨surfacePart α, surfacePart_mem_normOneSurface hα_pos⟩
  have hNα : 0 < archNorm α := archNorm_pos hα_pos
  have hNα_eq : archNorm α =
      (16 : ℝ) ^ nrComplexPlaces K * (|(Algebra.norm ℚ (δ : K) : ℝ)| ^ 2)⁻¹ := by
    rw [show α = (fun v : InfinitePlace K ↦ (mult v : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ from rfl,
      map_mul, archNorm_mult_sq, archNorm_inv, archNorm_placeSq, Rat.cast_abs]
  -- Radial parameter matching.
  have hrad : archNorm α * (u⁻¹ / classScale ψ 𝔟 ^ 2)⁻¹ = u / classScale ψ⁻¹ 𝔠 ^ 2 := by
    have hprod := classScale_mul_of_isComplementaryTriple ψ hT
    have h16 : (16 : ℝ) ^ nrComplexPlaces K * ((4⁻¹ : ℝ) ^ nrComplexPlaces K) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, ← mul_pow]
      norm_num
    have hna : |(Algebra.norm ℚ (δ : K) : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hδK))
    have hsq : classScale ψ 𝔟 ^ 2 * classScale ψ⁻¹ 𝔠 ^ 2 =
        |(Algebra.norm ℚ (δ : K) : ℝ)| ^ 2 * ((4⁻¹ : ℝ) ^ nrComplexPlaces K) ^ 2 := by
      rw [← mul_pow, hprod, mul_pow]
    rw [hNα_eq]
    have hstep : (16 : ℝ) ^ nrComplexPlaces K * (|(Algebra.norm ℚ (δ : K) : ℝ)| ^ 2)⁻¹ *
        (u⁻¹ / classScale ψ 𝔟 ^ 2)⁻¹ * classScale ψ⁻¹ 𝔠 ^ 2 = u := by
      calc (16 : ℝ) ^ nrComplexPlaces K * (|(Algebra.norm ℚ (δ : K) : ℝ)| ^ 2)⁻¹ *
            (u⁻¹ / classScale ψ 𝔟 ^ 2)⁻¹ * classScale ψ⁻¹ 𝔠 ^ 2
          = u * ((16 : ℝ) ^ nrComplexPlaces K * (|(Algebra.norm ℚ (δ : K) : ℝ)| ^ 2)⁻¹ *
              (classScale ψ 𝔟 ^ 2 * classScale ψ⁻¹ 𝔠 ^ 2)) := by
              field_simp [hu.ne', hV𝔟.ne', hna]
        _ = u * ((16 : ℝ) ^ nrComplexPlaces K * ((4⁻¹ : ℝ) ^ nrComplexPlaces K) ^ 2 *
              ((|(Algebra.norm ℚ (δ : K) : ℝ)| ^ 2)⁻¹ *
                |(Algebra.norm ℚ (δ : K) : ℝ)| ^ 2)) := by
              rw [hsq]; ring
        _ = u := by rw [h16, inv_mul_cancel₀ (pow_ne_zero 2 hna), mul_one, mul_one]
    exact eq_div_of_mul_eq (pow_ne_zero 2 hV𝔠.ne') hstep
  have hparam (x : normOneSurface K) :
      α * (surfaceScale (x : realSpace K) (u⁻¹ / classScale ψ 𝔟 ^ 2))⁻¹ =
        surfaceScale (surfaceMul c (surfaceInv K x) : realSpace K)
          (u / classScale ψ⁻¹ 𝔠 ^ 2) := by
    have ht : 0 ≤ u⁻¹ / classScale ψ 𝔟 ^ 2 := by positivity
    rw [surfaceScale_inv _ ht]
    ext w
    simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, surfaceInv_apply, c,
      surfacePart_apply _ hNα.le, ← hrad, Real.mul_rpow hNα.le (inv_nonneg.mpr ht)]
    have hr : (archNorm α) ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hNα _).ne'
    field_simp [hr]
  -- Simplify the scalar constant produced by `twistedTheta_inv`.
  have hconst : (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
      (((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
          (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| : ℂ)⁻¹ *
        (-I) ^ ψ.conductor.infinitePart.card *
        (((√(u⁻¹ / classScale ψ 𝔟 ^ 2))⁻¹ : ℝ) : ℂ) *
        primitiveGaussSum ψ hT) =
      rootNumber ψ * (√u : ℂ) * (ψ⁻¹.character.onIdeals 𝔠 : ℂ)⁻¹ := by
    have hsqrt : ((√(u⁻¹ / classScale ψ 𝔟 ^ 2))⁻¹ : ℝ) = √u * classScale ψ 𝔟 := by
      rw [Real.sqrt_div (inv_nonneg.mpr hu.le), Real.sqrt_inv, Real.sqrt_sq hV𝔟.le]
      field_simp [(Real.sqrt_pos.mpr hu).ne', hV𝔟.ne']
    have h𝔣_pos : (0 : ℝ) < Ideal.absNorm ψ.conductor.finitePart := by
      exact_mod_cast Nat.pos_of_ne_zero
        (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)
    have h𝔟_pos : (0 : ℝ) < Ideal.absNorm (𝔟 : Ideal (𝓞 K)) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).1)
    have hd_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hV_div : (classScale ψ 𝔟 : ℂ) *
        ((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
          (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| : ℂ)⁻¹ =
        (√(Ideal.absNorm ψ.conductor.finitePart : ℝ) : ℂ)⁻¹ := by
      have hR : classScale ψ 𝔟 /
          ((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
            (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) =
          (√(Ideal.absNorm ψ.conductor.finitePart : ℝ))⁻¹ := by
        rw [classScale_def, map_mul, Nat.cast_mul, Real.sqrt_mul h𝔣_pos.le]
        have hsq : √(Ideal.absNorm ψ.conductor.finitePart : ℝ) *
            √(Ideal.absNorm ψ.conductor.finitePart : ℝ) =
            (Ideal.absNorm ψ.conductor.finitePart : ℝ) := Real.mul_self_sqrt h𝔣_pos.le
        have h2 : ((2⁻¹ : ℝ) ^ nrComplexPlaces K) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h𝔟_pos.ne', h𝔣_pos.ne', h2, (Real.sqrt_pos.mpr hd_pos).ne',
          (Real.sqrt_pos.mpr h𝔣_pos).ne']
        nlinarith [hsq]
      simpa only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_pow] using congrArg ((↑) : ℝ → ℂ) hR
    have hχc : (ψ⁻¹.character.onIdeals 𝔠 : ℂ)⁻¹ = (ψ.character.onIdeals 𝔠 : ℂ) := by
      simp only [RayClassCharacter.onIdeals_apply, PrimitiveRayClassCharacter.character_inv,
        MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
      rfl
    rw [hsqrt, Complex.ofReal_mul, rootNumber_eq_of_isComplementaryTriple ψ hT, hχc]
    have h1 : (ψ.character.onIdeals 𝔟 : ℂ) ≠ 0 := Units.ne_zero _
    have h2 : (ψ.character.onIdeals 𝔠 : ℂ) ≠ 0 := Units.ne_zero _
    have h3 : (√(Ideal.absNorm ψ.conductor.finitePart : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h𝔣_pos).ne'
    calc (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
          (((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
              (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| : ℂ)⁻¹ *
            (-I) ^ ψ.conductor.infinitePart.card * ((√u : ℂ) * (classScale ψ 𝔟 : ℂ)) *
            primitiveGaussSum ψ hT)
        = (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
            ((classScale ψ 𝔟 : ℂ) *
              ((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
                (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| : ℂ)⁻¹) *
            (-I) ^ ψ.conductor.infinitePart.card * (√u : ℂ) * primitiveGaussSum ψ hT := by ring
      _ = (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
            (√(Ideal.absNorm ψ.conductor.finitePart : ℝ) : ℂ)⁻¹ *
            (-I) ^ ψ.conductor.infinitePart.card * (√u : ℂ) * primitiveGaussSum ψ hT := by
            rw [hV_div]
      _ = (-I) ^ ψ.conductor.infinitePart.card * primitiveGaussSum ψ hT /
            ((√(Ideal.absNorm ψ.conductor.finitePart : ℝ) : ℂ) *
              ((ψ.character.onIdeals 𝔟 : ℂ) * (ψ.character.onIdeals 𝔠 : ℂ))) *
            (√u : ℂ) * (ψ.character.onIdeals 𝔠 : ℂ) := by
            field_simp [h1, h2, h3]
  -- Rewrite the integrand using `twistedTheta_inv` and change variables via `surfaceInv` / `Mul`.
  rw [classKernel_def]
  have hpt (x : normOneSurface K) :
      twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u⁻¹ / classScale ψ 𝔟 ^ 2)) =
        (((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
            (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| : ℂ)⁻¹ *
          (-I) ^ ψ.conductor.infinitePart.card *
          (((√(u⁻¹ / classScale ψ 𝔟 ^ 2))⁻¹ : ℝ) : ℂ) *
          primitiveGaussSum ψ hT) *
        twistedTheta ψ⁻¹ 𝔠
          (surfaceScale (surfaceMul c (surfaceInv K x) : realSpace K)
            (u / classScale ψ⁻¹ 𝔠 ^ 2)) := by
    have hy : ∀ w, 0 < surfaceScale (x : realSpace K) (u⁻¹ / classScale ψ 𝔟 ^ 2) w :=
      surfaceScale_pos (mem_normOneSurface.mp x.2).1 (by positivity)
    rw [twistedTheta_inv ψ hT hy,
      archNorm_surfaceScale_of_mem_normOneSurface x.2 (by positivity),
      ← hparam x]
  simp_rw [hpt, integral_const_mul]
  -- Push the integral through `surfaceInv` then `surfaceMul c`.
  have hpre_inv : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by
    ext x; simp
  have hpre_mul : surfaceMul c ⁻¹' (Subtype.val ⁻¹' (((c : realSpace K) * ·) '' D⁻¹)) =
      Subtype.val ⁻¹' D⁻¹ := by
    ext x
    simp only [Set.mem_preimage, surfaceMul_apply]
    refine Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦ ?_
    exact mul_left_cancel₀ ((mem_normOneSurface.mp c.2).1 w).ne' (congrFun hab w)
  have hint :
      (∫ x in Subtype.val ⁻¹' D,
        twistedTheta ψ⁻¹ 𝔠
          (surfaceScale (surfaceMul c (surfaceInv K x) : realSpace K)
            (u / classScale ψ⁻¹ 𝔠 ^ 2)) ∂surfaceHaar K) =
      ∫ y in Subtype.val ⁻¹' (((c : realSpace K) * ·) '' D⁻¹),
        twistedTheta ψ⁻¹ 𝔠
          (surfaceScale (y : realSpace K) (u / classScale ψ⁻¹ 𝔠 ^ 2)) ∂surfaceHaar K := by
    rw [← hpre_inv, measurePreserving_surfaceInv.setIntegral_preimage_emb
      (surfaceInv K).measurableEmbedding (fun z : normOneSurface K ↦
        twistedTheta ψ⁻¹ 𝔠
          (surfaceScale (surfaceMul c z : realSpace K) (u / classScale ψ⁻¹ 𝔠 ^ 2))),
      ← hpre_mul, (measurePreserving_surfaceMul c).setIntegral_preimage_emb
        (surfaceMul c).measurableEmbedding (fun y : normOneSurface K ↦
          twistedTheta ψ⁻¹ 𝔠 (surfaceScale (y : realSpace K) (u / classScale ψ⁻¹ 𝔠 ^ 2)))]
  rw [hint]
  have hreg :
      (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
        ((((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
            (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| : ℂ)⁻¹ *
          (-I) ^ ψ.conductor.infinitePart.card *
          (((√(u⁻¹ / classScale ψ 𝔟 ^ 2))⁻¹ : ℝ) : ℂ) *
          primitiveGaussSum ψ hT) *
          ∫ y in Subtype.val ⁻¹' (((c : realSpace K) * ·) '' D⁻¹),
            twistedTheta ψ⁻¹ 𝔠 (surfaceScale (y : realSpace K) (u / classScale ψ⁻¹ 𝔠 ^ 2))
              ∂surfaceHaar K) =
      rootNumber ψ * (√u : ℂ) * classKernel ψ⁻¹ (((c : realSpace K) * ·) '' D⁻¹) 𝔠 u := by
    rw [classKernel_def, ← mul_assoc, mul_assoc ((2 : ℂ) ^ nrComplexPlaces K / _), hconst]
    ring
  rw [hreg, classKernel_eq_of_isUnitFundamentalDomain ψ⁻¹ (hD.inv.mul c.2) hD 𝔠 u]

/-! ### 3. Global Hecke kernel, constant term, functional equation, continuity, and decay -/

/-- For every ideal class `κ : ClassGroup (𝓞 K)` and every modulus `𝔪`, there exists an integral
ideal prime to `𝔪` representing `κ`. -/
theorem exists_repIdeal (𝔪 : Modulus K) (κ : ClassGroup (𝓞 K)) :
    ∃ 𝔟 : integralIdealsPrimeTo 𝔪, ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔟) = κ := by
  obtain ⟨c, rfl⟩ := rayClassToClassGroup_surjective 𝔪 κ
  obtain ⟨𝔟, rfl⟩ := idealClass_surjective 𝔪 c
  refine ⟨𝔟, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk]
  congr 1
  apply Units.ext
  simp [coe_fractionalIdealOfPrimeTo, NumberFieldArithmetic.coe_integralIdealsAwayHom]

/-- A chosen integral ideal representative prime to `ψ.conductor` in ideal class `κ`. -/
def repIdeal (ψ : PrimitiveRayClassCharacter K) (κ : ClassGroup (𝓞 K)) :
    integralIdealsPrimeTo ψ.conductor :=
  (exists_repIdeal ψ.conductor κ).choose

@[simp]
theorem classGroup_mk_repIdeal (ψ : PrimitiveRayClassCharacter K) (κ : ClassGroup (𝓞 K)) :
    ClassGroup.mk K (fractionalIdealOfPrimeTo (repIdeal ψ κ)) = κ :=
  (exists_repIdeal ψ.conductor κ).choose_spec

/-- **The global Hecke Mellin kernel** of a primitive ray class character `ψ`, summed over all
ideal classes `κ : ClassGroup (𝓞 K)`. -/
def heckeKernel (ψ : PrimitiveRayClassCharacter K) (u : ℝ) : ℂ :=
  ∑' κ : ClassGroup (𝓞 K), classKernel ψ (unitFundamentalDomain K) (repIdeal ψ κ) u

theorem heckeKernel_def (ψ : PrimitiveRayClassCharacter K) (u : ℝ) :
    heckeKernel ψ u =
      ∑' κ : ClassGroup (𝓞 K), classKernel ψ (unitFundamentalDomain K) (repIdeal ψ κ) u := (rfl)

/-- **Global functional equation of the Hecke Mellin kernel**:
`heckeKernel ψ u⁻¹ = rootNumber ψ * √u * heckeKernel ψ⁻¹ u` for every `0 < u`. -/
theorem heckeKernel_inv (ψ : PrimitiveRayClassCharacter K) {u : ℝ} (hu : 0 < u) :
    heckeKernel ψ u⁻¹ = rootNumber ψ * (√u : ℂ) * heckeKernel ψ⁻¹ u := by
  classical
  cases nonempty_fintype (ClassGroup (𝓞 K))
  obtain ⟨𝔠₀, δ₀, hT₀⟩ := exists_isComplementaryTriple ψ.conductor 1
  set κ₀ : ClassGroup (𝓞 K) := ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔠₀)
  let e : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
    { toFun := fun κ ↦ κ₀ * κ⁻¹
      invFun := fun κ ↦ κ₀ * κ⁻¹
      left_inv := fun κ ↦ by
        dsimp only; rw [mul_inv, inv_inv, mul_left_comm, inv_mul_cancel_left]
      right_inv := fun κ ↦ by
        dsimp only; rw [mul_inv, inv_inv, mul_left_comm, inv_mul_cancel_left] }
  rw [heckeKernel_def, heckeKernel_def, tsum_fintype, tsum_fintype, Finset.mul_sum,
    ← Equiv.sum_comp e (fun κ ↦
      rootNumber ψ * (√u : ℂ) * classKernel ψ⁻¹ (unitFundamentalDomain K) (repIdeal ψ⁻¹ κ) u)]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  obtain ⟨𝔠, δ, hT⟩ := exists_isComplementaryTriple ψ.conductor (repIdeal ψ κ)
  rw [classKernel_inv ψ isUnitFundamentalDomain_unitFundamentalDomain hT hu]
  congr 1
  -- Show `ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔠) = e κ`.
  have hcls : ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔠) =
      ClassGroup.mk K (fractionalIdealOfPrimeTo (repIdeal ψ⁻¹ (e κ))) := by
    rw [classGroup_mk_repIdeal]
    have hδK : (δ : K) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff (x := δ)).mpr hT.1
    have hδ₀K : (δ₀ : K) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff (x := δ₀)).mpr hT₀.1
    have hfd_ne : (((ψ.conductor.finitePart : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 := by
      rw [← FractionalIdeal.coeIdeal_mul, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
      exact mul_ne_zero ψ.conductor.finitePart_ne_bot differentIdeal_ne_bot
    let γ : Kˣ := Units.mk0 ((δ : K) / (δ₀ : K)) (div_ne_zero hδK hδ₀K)
    have hspan_eq : ∀ (𝔟' 𝔠' : integralIdealsPrimeTo ψ.conductor) (δ' : 𝓞 K),
        IsComplementaryTriple ψ.conductor 𝔟' 𝔠' δ' →
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ' : K) =
          (((𝔟' : Ideal (𝓞 K)) * (𝔠' : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
            FractionalIdeal (𝓞 K)⁰ K) *
            ((ψ.conductor.finitePart * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) :
              FractionalIdeal (𝓞 K)⁰ K) := fun 𝔟' 𝔠' δ' hT' ↦ by
      rw [← FractionalIdeal.coeIdeal_span_singleton, hT'.2.2, ← FractionalIdeal.coeIdeal_mul]
      congr 1
      ring
    have hγ : toPrincipalIdeal (𝓞 K) K γ =
        fractionalIdealOfPrimeTo (repIdeal ψ κ) * fractionalIdealOfPrimeTo 𝔠 *
          (fractionalIdealOfPrimeTo 𝔠₀)⁻¹ := by
      apply Units.ext
      rw [coe_toPrincipalIdeal, Units.val_mk0, div_eq_mul_inv, map_mul,
        ← FractionalIdeal.spanSingleton_inv, hspan_eq _ _ _ hT, hspan_eq _ _ _ hT₀, mul_inv]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, coe_fractionalIdealOfPrimeTo,
        FractionalIdeal.coeIdeal_mul, Submonoid.coe_one, Ideal.one_eq_top,
        FractionalIdeal.coeIdeal_top, one_mul]
      calc (((repIdeal ψ κ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
              ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) *
            (((ψ.conductor.finitePart : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
              ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) *
            (((𝔠₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
              (((ψ.conductor.finitePart : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
                ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹)
          = (((repIdeal ψ κ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
              ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) *
            (((((ψ.conductor.finitePart : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
                ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) *
              (((ψ.conductor.finitePart : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
                ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹) *
              ((𝔠₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hfd_ne, one_mul, mul_assoc]
    have hmk1 : ClassGroup.mk K (fractionalIdealOfPrimeTo (repIdeal ψ κ) *
        fractionalIdealOfPrimeTo 𝔠 * (fractionalIdealOfPrimeTo 𝔠₀)⁻¹) = 1 := by
      rw [← hγ]
      exact ClassGroup.mk_toPrincipalIdeal γ
    simp only [map_mul, map_inv, classGroup_mk_repIdeal] at hmk1
    change ClassGroup.mk K (fractionalIdealOfPrimeTo 𝔠) = κ₀ * κ⁻¹
    exact eq_mul_inv_of_mul_eq (by rw [mul_comm]; exact mul_inv_eq_one.mp hmk1)
  exact classKernel_eq_of_classGroup_eq ψ⁻¹ isUnitFundamentalDomain_unitFundamentalDomain
    hcls.symm hu

/-- **Constant term of the global Hecke Mellin kernel**: equals
`h_K * 2^(r₁ + r₂ - 1) * R_K / w_K` for the trivial character `ψ = 1`, and `0` for every
nontrivial primitive character `ψ ≠ 1`. -/
def heckeKernelConst (ψ : PrimitiveRayClassCharacter K) : ℂ :=
  @ite ℂ (ψ = 1) (Classical.propDecidable _)
    ((Nat.card (ClassGroup (𝓞 K)) : ℝ) *
      (2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * NumberField.Units.regulator K /
        (Units.torsionOrder K : ℝ)) : ℂ)
    0

theorem heckeKernelConst_of_ne_one {ψ : PrimitiveRayClassCharacter K} (hψ : ψ ≠ 1) :
    heckeKernelConst ψ = 0 := by
  simp only [heckeKernelConst, hψ, ↓reduceIte]

@[simp]
theorem heckeKernelConst_one :
    heckeKernelConst (1 : PrimitiveRayClassCharacter K) =
      ((Nat.card (ClassGroup (𝓞 K)) : ℝ) *
        (2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * NumberField.Units.regulator K /
          (Units.torsionOrder K : ℝ)) : ℂ) := by
  simp only [heckeKernelConst, ↓reduceIte]

private theorem sum_inv_onIdeals_eq_zero_of_conductor_eq_one
    {𝔪 : Modulus K} (hcond : 𝔪 = Modulus.one K) {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1)
    [Fintype (ClassGroup (𝓞 K))] (rep : ClassGroup (𝓞 K) → integralIdealsPrimeTo 𝔪)
    (hrep : ∀ κ, ClassGroup.mk K (fractionalIdealOfPrimeTo (rep κ)) = κ) :
    ∑ κ : ClassGroup (𝓞 K), (χ.onIdeals (rep κ) : ℂ)⁻¹ = 0 := by
  subst hcond
  let e : RayClassGroup (Modulus.one K) ≃* ClassGroup (𝓞 K) := oneEquivClassGroup
  let φ : ClassGroup (𝓞 K) →* ℂˣ := (χ⁻¹).comp e.symm.toMonoidHom
  have hφ_eq (κ : ClassGroup (𝓞 K)) : (χ.onIdeals (rep κ) : ℂ)⁻¹ = (φ κ : ℂ) := by
    have hcls_eq : e (idealClass (Modulus.one K) (rep κ)) = κ := by
      have hrc : rayClassToClassGroup (Modulus.one K) (idealClass (Modulus.one K) (rep κ)) = κ := by
        rw [idealClass_apply, rayClassToClassGroup_rayClassMk]
        have heq := hrep κ
        convert heq using 2
        apply Units.ext
        simp [coe_fractionalIdealOfPrimeTo, NumberFieldArithmetic.coe_integralIdealsAwayHom]
      rw [rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap] at hrc
      simpa [e, classMap_refl] using hrc
    have hsymm : e.symm κ = idealClass (Modulus.one K) (rep κ) :=
      (MulEquiv.symm_apply_eq e).mpr hcls_eq.symm
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hsymm,
      MonoidHom.inv_apply, Units.val_inv_eq_inv_val, RayClassCharacter.onIdeals_apply]
  have hφ_ne : φ ≠ 1 := by
    intro h1
    apply hχ
    apply MonoidHom.ext
    intro c
    have hinv : (χ⁻¹) c = 1 := by
      have := DFunLike.congr_fun h1 (e c)
      simpa [φ] using this
    simpa using hinv
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ClassGroup (𝓞 K), φ κ₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hφ_ne (MonoidHom.ext hall)
  simp_rw [hφ_eq]
  have hmul : (φ κ₀ : ℂ) * ∑ κ : ClassGroup (𝓞 K), (φ κ : ℂ) =
      ∑ κ : ClassGroup (𝓞 K), (φ κ : ℂ) := by
    rw [Finset.mul_sum]
    calc ∑ κ : ClassGroup (𝓞 K), (φ κ₀ : ℂ) * (φ κ : ℂ)
        = ∑ κ : ClassGroup (𝓞 K), (φ (κ₀ * κ) : ℂ) := by
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            rw [map_mul, Units.val_mul]
      _ = ∑ κ : ClassGroup (𝓞 K), (φ κ : ℂ) :=
            Equiv.sum_comp (Equiv.mulLeft κ₀) (fun κ ↦ (φ κ : ℂ))
  have hne1 : (φ κ₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hκ₀ (Units.ext h)
  have hzero : ((φ κ₀ : ℂ) - 1) * ∑ κ : ClassGroup (𝓞 K), (φ κ : ℂ) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hne1

/-- The classwise constant terms sum to `heckeKernelConst ψ` for every primitive character `ψ`. -/
theorem sum_classConst_eq_heckeKernelConst (ψ : PrimitiveRayClassCharacter K)
    [Fintype (ClassGroup (𝓞 K))] :
    (∑ κ : ClassGroup (𝓞 K),
      (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
        (twistedThetaConst ψ *
          (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal)) =
      heckeKernelConst ψ := by
  have hvol : (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal =
      2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * NumberField.Units.regulator K /
        2 ^ nrComplexPlaces K := by
    rw [surfaceHaar_of_isUnitFundamentalDomain isUnitFundamentalDomain_unitFundamentalDomain,
      ENNReal.toReal_ofReal (div_nonneg
        (mul_nonneg (by positivity) (NumberField.Units.regulator_pos K).le) (by positivity))]
  by_cases hψ : ψ = 1
  · subst hψ
    rw [heckeKernelConst_one]
    have hterm (κ : ClassGroup (𝓞 K)) :
        (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          ((1 : PrimitiveRayClassCharacter K).character.onIdeals (repIdeal 1 κ) : ℂ)⁻¹ *
          (twistedThetaConst (1 : PrimitiveRayClassCharacter K) *
            ((surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal : ℂ)) =
        ((2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * NumberField.Units.regulator K /
          (Units.torsionOrder K : ℝ) : ℝ) : ℂ) := by
      rw [hvol, twistedThetaConst_one, one_mul]
      simp only [PrimitiveRayClassCharacter.character_one, RayClassCharacter.onIdeals_apply,
        MonoidHom.one_apply, Units.val_one, inv_one, mul_one]
      push_cast
      have h2 : (2 : ℂ) ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    push_cast
    ring
  · rw [heckeKernelConst_of_ne_one hψ]
    by_cases hcond : ψ.conductor = Modulus.one K
    · have hχ : ψ.character ≠ 1 := fun h1 ↦ hψ (by
        rw [← PrimitiveRayClassCharacter.of_character ψ, h1, PrimitiveRayClassCharacter.of_one])
      have hsum_zero : ∑ κ : ClassGroup (𝓞 K), (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ = 0 :=
        sum_inv_onIdeals_eq_zero_of_conductor_eq_one hcond hχ (repIdeal ψ)
          (classGroup_mk_repIdeal ψ)
      calc (∑ κ : ClassGroup (𝓞 K),
            (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
              (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
              (twistedThetaConst ψ *
                (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal))
          = ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
              (twistedThetaConst ψ *
                (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal)) *
              ∑ κ : ClassGroup (𝓞 K), (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun κ _ ↦ by ring
        _ = 0 := by rw [hsum_zero, mul_zero]
    · have hconst0 : twistedThetaConst ψ = 0 := by
        simp only [twistedThetaConst_eq_ite, hcond, ↓reduceIte]
      simp [hconst0]

private lemma isFiniteMeasure_surfaceHaar_unitFundamentalDomain :
    IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' unitFundamentalDomain K)) := by
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  exact isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD.isBounded).ne

/-- Expression for `heckeKernel ψ u - heckeKernelConst ψ` as a sum of subtracted surface
integrals. -/
theorem heckeKernel_sub_const_eq_sum (ψ : PrimitiveRayClassCharacter K)
    [Fintype (ClassGroup (𝓞 K))] {u : ℝ} (hu : 0 < u) :
    heckeKernel ψ u - heckeKernelConst ψ =
      ∑ κ : ClassGroup (𝓞 K),
        (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
          ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
            (twistedTheta ψ (repIdeal ψ κ)
              (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
              twistedThetaConst ψ) ∂surfaceHaar K := by
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  have hfm := isFiniteMeasure_surfaceHaar_unitFundamentalDomain (K := K)
  rw [heckeKernel_def, tsum_fintype, ← sum_classConst_eq_heckeKernelConst ψ,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [classKernel_def, ← mul_sub]
  congr 1
  set 𝔟 := repIdeal ψ κ
  set V := classScale ψ 𝔟
  have hV : 0 < V := classScale_pos ψ 𝔟
  obtain ⟨C, hC1, hC⟩ := exists_forall_mem_Icc_of_isBounded hD.isBounded
  set δ := C⁻¹ * (u / V ^ 2) ^ (1 / (Module.finrank ℚ K : ℝ))
  have hδ : 0 < δ := by positivity
  have hint_theta : IntegrableOn
      (fun x : normOneSurface K ↦
        twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)))
      (Subtype.val ⁻¹' unitFundamentalDomain K) (surfaceHaar K) := by
    have hcont : Continuous fun x : normOneSurface K ↦
        twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      have hscale : Continuous fun z : normOneSurface K ↦
          surfaceScale (z : realSpace K) (u / V ^ 2) :=
        continuous_surfaceScale.comp (continuous_subtype_val.prodMk continuous_const)
      have hy : ∀ w, 0 < surfaceScale (x : realSpace K) (u / V ^ 2) w :=
        surfaceScale_pos (mem_normOneSurface.mp x.2).1 (by positivity)
      exact (continuousAt_twistedTheta ψ 𝔟 hy).comp
        (f := fun z : normOneSurface K ↦ surfaceScale (z : realSpace K) (u / V ^ 2))
        hscale.continuousAt
    refine Integrable.mono'
      (integrable_const ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
        ((1 / 2 : ℝ) • fun _ ↦ δ)‖)
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurable_subtype_coe hD.measurableSet)] with x hx
    exact norm_twistedTheta_le_latticeTheta ψ 𝔟 (fun _ ↦ hδ) fun w ↦ by
      simp only [surfaceScale_apply]
      exact mul_le_mul_of_nonneg_right (hC x hx x.2 w).1 (by positivity)
  have hint_const : IntegrableOn (fun _ : normOneSurface K ↦ twistedThetaConst ψ)
      (Subtype.val ⁻¹' unitFundamentalDomain K) (surfaceHaar K) := integrable_const _
  rw [integral_sub hint_theta hint_const, setIntegral_const, Measure.real_def,
    Complex.real_smul, mul_comm]

/-- **Continuity of the global Hecke Mellin kernel** on `(0, ∞)`. -/
theorem continuousOn_heckeKernel (ψ : PrimitiveRayClassCharacter K) :
    ContinuousOn (heckeKernel ψ) (Set.Ioi 0) := by
  classical
  cases nonempty_fintype (ClassGroup (𝓞 K))
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  have hfm := isFiniteMeasure_surfaceHaar_unitFundamentalDomain (K := K)
  have hclass_cont (κ : ClassGroup (𝓞 K)) :
      ContinuousOn (fun u ↦ classKernel ψ (unitFundamentalDomain K) (repIdeal ψ κ) u)
        (Set.Ioi 0) := fun u₀ hu₀ ↦ by
    replace hu₀ : 0 < u₀ := hu₀
    refine ContinuousAt.continuousWithinAt ?_
    set 𝔟 := repIdeal ψ κ
    set V := classScale ψ 𝔟
    have hV : 0 < V := classScale_pos ψ 𝔟
    set F : ℝ → normOneSurface K → ℂ := fun u x ↦
      twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2))
    obtain ⟨C, hC1, hC⟩ := exists_forall_mem_Icc_of_isBounded hD.isBounded
    set δ := C⁻¹ * (u₀ / 2 / V ^ 2) ^ (1 / (Module.finrank ℚ K : ℝ))
    have hδ : 0 < δ := by positivity
    have hmeas : ∀ᶠ u in nhds u₀, AEStronglyMeasurable (F u)
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' unitFundamentalDomain K)) := by
      filter_upwards [Ioi_mem_nhds hu₀] with u (hu : 0 < u)
      refine (continuous_iff_continuousAt.mpr fun x : normOneSurface K ↦ ?_).aestronglyMeasurable
      have hscale : Continuous fun z : normOneSurface K ↦
          surfaceScale (z : realSpace K) (u / V ^ 2) :=
        continuous_surfaceScale.comp (continuous_subtype_val.prodMk continuous_const)
      have hy : ∀ w, 0 < surfaceScale (x : realSpace K) (u / V ^ 2) w :=
        surfaceScale_pos (mem_normOneSurface.mp x.2).1 (by positivity)
      exact (continuousAt_twistedTheta ψ 𝔟 hy).comp
        (f := fun z : normOneSurface K ↦ surfaceScale (z : realSpace K) (u / V ^ 2))
        hscale.continuousAt
    have hbound : ∀ᶠ u in nhds u₀,
        ∀ᵐ x ∂(surfaceHaar K).restrict (Subtype.val ⁻¹' unitFundamentalDomain K),
          ‖F u x‖ ≤ ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
            ((1 / 2 : ℝ) • fun _ ↦ δ)‖ := by
      filter_upwards [Ioi_mem_nhds (half_lt_self hu₀)] with u (hu : u₀ / 2 < u)
      filter_upwards [ae_restrict_mem (measurable_subtype_coe hD.measurableSet)] with x hx
      have hu_pos : 0 < u := lt_trans (by positivity) hu
      exact norm_twistedTheta_le_latticeTheta ψ 𝔟 (fun _ ↦ hδ) fun w ↦ by
        simp only [surfaceScale_apply]
        exact mul_le_mul (hC x hx x.2 w).1
          (Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right hu.le (sq_nonneg V)) (by positivity))
          (by positivity) ((mem_normOneSurface.mp x.2).1 w).le
    have hint : Integrable
        (fun _ ↦ ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
          ((1 / 2 : ℝ) • fun _ ↦ δ)‖)
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' unitFundamentalDomain K)) :=
      integrable_const _
    have hcont : ∀ᵐ x ∂(surfaceHaar K).restrict (Subtype.val ⁻¹' unitFundamentalDomain K),
        ContinuousAt (fun u ↦ F u x) u₀ := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hscale : Continuous fun u : ℝ ↦ surfaceScale (x : realSpace K) (u / V ^ 2) :=
        continuous_surfaceScale.comp (continuous_const.prodMk (continuous_id.div_const _))
      have hy : ∀ w, 0 < surfaceScale (x : realSpace K) (u₀ / V ^ 2) w :=
        surfaceScale_pos (mem_normOneSurface.mp x.2).1 (by positivity)
      exact (continuousAt_twistedTheta ψ 𝔟 hy).comp
        (f := fun u : ℝ ↦ surfaceScale (x : realSpace K) (u / V ^ 2)) hscale.continuousAt
    rw [show (fun u ↦ classKernel ψ (unitFundamentalDomain K) 𝔟 u) = fun u ↦
        ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (ψ.character.onIdeals 𝔟 : ℂ)⁻¹) *
        ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K, F u x ∂surfaceHaar K from
      funext fun u ↦ classKernel_def ψ _ 𝔟 u]
    exact continuousAt_const.mul (continuousAt_of_dominated hmeas hbound hint hcont)
  rw [show heckeKernel ψ = fun u ↦ ∑ κ : ClassGroup (𝓞 K),
      classKernel ψ (unitFundamentalDomain K) (repIdeal ψ κ) u from
    funext fun u ↦ by rw [heckeKernel_def, tsum_fintype]]
  have hsum : ∀ s : Finset (ClassGroup (𝓞 K)),
      ContinuousOn (fun u ↦ ∑ κ ∈ s, classKernel ψ (unitFundamentalDomain K) (repIdeal ψ κ) u)
        (Set.Ioi 0) := fun s ↦
    Finset.induction_on s (by simpa using continuousOn_const) fun a s ha ih ↦ by
      have heq : (fun u ↦ ∑ κ ∈ insert a s,
            classKernel ψ (unitFundamentalDomain K) (repIdeal ψ κ) u) =
          (fun u ↦ classKernel ψ (unitFundamentalDomain K) (repIdeal ψ a) u) +
            (fun u ↦ ∑ κ ∈ s, classKernel ψ (unitFundamentalDomain K) (repIdeal ψ κ) u) :=
        funext fun u ↦ Finset.sum_insert ha
      rw [heq]
      exact (hclass_cont a).add ih
  exact hsum Finset.univ

/-- **Uniform stretched-exponential decay** of `heckeKernel ψ u - heckeKernelConst ψ` as `u → ∞`. -/
theorem exists_norm_heckeKernel_sub_const_le (ψ : PrimitiveRayClassCharacter K) :
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ u : ℝ in atTop,
      ‖heckeKernel ψ u - heckeKernelConst ψ‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  cases nonempty_fintype (ClassGroup (𝓞 K))
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  have hfm := isFiniteMeasure_surfaceHaar_unitFundamentalDomain (K := K)
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hclass (κ : ClassGroup (𝓞 K)) :
      ∃ c > 0, ∃ C ≥ 0, ∀ᶠ u : ℝ in atTop,
        ‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
          ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
            (twistedTheta ψ (repIdeal ψ κ)
              (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
              twistedThetaConst ψ) ∂surfaceHaar K‖ ≤
          C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
    set 𝔟 := repIdeal ψ κ
    set V := classScale ψ 𝔟
    have hV : 0 < V := classScale_pos ψ 𝔟
    obtain ⟨c₀, hc₀, C₀, hC₀, hdec⟩ := exists_norm_latticeTheta_surfaceScale_sub_one_le
      (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) hD.isBounded hD.subset
    set α : ℝ := ((2 : ℝ) ^ Module.finrank ℚ K * V ^ 2)⁻¹
    have hα : 0 < α := by positivity
    set c₁ : ℝ := c₀ * α ^ (Module.finrank ℚ K : ℝ)⁻¹
    have hc₁ : 0 < c₁ := by positivity
    set M : ℝ := ‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
      (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal * C₀
    refine ⟨c₁, hc₁, M, by positivity, ?_⟩
    have htend : Tendsto (fun u : ℝ ↦ α * u) atTop atTop :=
      tendsto_id.const_mul_atTop hα
    filter_upwards [htend.eventually hdec, eventually_gt_atTop (0 : ℝ)] with u hu_dec hu
    have hhalf_eq (x : realSpace K) :
        (1 / 2 : ℝ) • surfaceScale x (u / V ^ 2) = surfaceScale x (α * u) := by
      ext w
      simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply, one_div]
      have h2pow : ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹ ^ (Module.finrank ℚ K : ℝ)⁻¹ = 2⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      have hα_rpow : (α * u) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
          2⁻¹ * (u / V ^ 2) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
        rw [show α * u = ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹ * (u / V ^ 2) by
            simp only [α]; field_simp [hV.ne'],
          Real.mul_rpow (by positivity) (by positivity), h2pow]
      rw [hα_rpow]
      ring
    have hint_le :
        ‖∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K‖ ≤
        (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal *
          (C₀ * Real.exp (-c₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
      refine (norm_setIntegral_le_of_norm_le_const (surfaceHaar_preimage_lt_top hD.isBounded)
        (C := C₀ * Real.exp (-c₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) fun x hx ↦ ?_).trans_eq
        (by rw [Measure.real_def, mul_comm])
      calc ‖twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
              twistedThetaConst ψ‖
          ≤ ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
              ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) (u / V ^ 2)) - 1‖ :=
            norm_twistedTheta_sub_const_le ψ 𝔟
              (surfaceScale_pos (mem_normOneSurface.mp x.2).1 (by positivity))
        _ = ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
              (surfaceScale (x : realSpace K) (α * u)) - 1‖ := by rw [hhalf_eq]
        _ ≤ C₀ * Real.exp (-c₀ * (α * u) ^ (Module.finrank ℚ K : ℝ)⁻¹) := hu_dec x.1 hx
        _ = C₀ * Real.exp (-c₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
            rw [Real.mul_rpow hα.le hu.le]
            congr 2
            simp only [c₁]
            ring
    rw [norm_mul, norm_mul, norm_inv, RayClassCharacter.onIdeals_apply,
      norm_rayClassCharacter_eq_one, inv_one, mul_one]
    calc ‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
          ‖∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
            (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
              twistedThetaConst ψ) ∂surfaceHaar K‖
        ≤ ‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
            ((surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal *
              (C₀ * Real.exp (-c₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹))) :=
          mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
      _ = M * Real.exp (-c₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by ring
  choose c hc C hC hbound using hclass
  have hne : (Finset.univ : Finset (ClassGroup (𝓞 K))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  set c_min : ℝ := Finset.univ.inf' hne c
  have hc_min : 0 < c_min := (Finset.lt_inf'_iff hne).mpr fun κ _ ↦ hc κ
  refine ⟨c_min, hc_min, ∑ κ : ClassGroup (𝓞 K), C κ,
    Finset.sum_nonneg fun κ _ ↦ hC κ, ?_⟩
  have hall : ∀ᶠ u : ℝ in atTop, ∀ κ : ClassGroup (𝓞 K),
      ‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
        ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ (repIdeal ψ κ)
            (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K‖ ≤
        C κ * Real.exp (-c κ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
    Filter.eventually_all.mpr hbound
  filter_upwards [hall, eventually_gt_atTop (0 : ℝ)] with u hu_all hu
  rw [heckeKernel_sub_const_eq_sum ψ hu]
  calc ‖∑ κ : ClassGroup (𝓞 K), _‖
      ≤ ∑ κ : ClassGroup (𝓞 K),
          ‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
            (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
            ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
              (twistedTheta ψ (repIdeal ψ κ)
                (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
                twistedThetaConst ψ) ∂surfaceHaar K‖ := norm_sum_le _ _
    _ ≤ ∑ κ : ClassGroup (𝓞 K), C κ * Real.exp (-c_min * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun κ _ ↦ (hu_all κ).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hC κ)
        have hle : c_min ≤ c κ := Finset.inf'_le c (Finset.mem_univ κ)
        exact mul_le_mul_of_nonneg_right (neg_le_neg hle) (Real.rpow_nonneg hu.le _)
    _ = (∑ κ : ClassGroup (𝓞 K), C κ) * Real.exp (-c_min * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
        rw [Finset.sum_mul]

/-- **Superpolynomial decay** of `heckeKernel ψ u - heckeKernelConst ψ`: it is `O(u^r)` for
every real `r` as `u → ∞`. -/
theorem isBigO_heckeKernel_sub_const_rpow (ψ : PrimitiveRayClassCharacter K) (r : ℝ) :
    (fun u ↦ heckeKernel ψ u - heckeKernelConst ψ) =O[atTop] (fun u ↦ u ^ r) := by
  obtain ⟨c, hc, C, _, h⟩ := exists_norm_heckeKernel_sub_const_le ψ
  apply TauCeti.isBigO_rpow_of_isBigO_exp_neg hc
    (inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))))
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [h] with u hu
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hu

end TauCeti.LFunctions
