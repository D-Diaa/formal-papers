module

public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Real-Multiplication Polarization Modules and Narrow Ideal Classes

Theory of real-multiplication (RM) polarization modules over `𝓞 F` for a number field `F`,
under standard Lean axioms: `RMPolarizationModule`, cone closure and nonemptiness, module-theoretic
invariants (`𝓞 F`-projective of rank `1`, `ℤ`-free of rank `[F : ℚ]`, `ℚ ⊗[ℤ] M ≃ₗ[ℚ] F`),
isomorphism classes `RMPolarizationModuleClass`, the canonical bijection
`narrowClassGroupEquivRMPolarizationModuleClass : NarrowClassGroup F ≃ RMPolarizationModuleClass F`,
and sharpness witnesses over `ℚ` and `QuadraticAlgebra ℚ 2 0`.
-/

public section

open Module NumberField FractionalIdeal
open scoped NumberField nonZeroDivisors TensorProduct

namespace AlgebraicGeometry.RMRosatiSerreTate

universe u

noncomputable section

section RMPolarizationModuleSection

/-- A **real-multiplication polarization module** over `𝓞 F` is an `𝓞 F`-module `carrier` with a
positive cone `posCone` realized by an invertible fractional ideal `(I, I ∩ F⁺)`. -/
structure RMPolarizationModule (F : Type u) [Field F] [NumberField F] : Type (u + 1) where
  /-- The underlying `𝓞 F`-module. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `𝓞 F`-module structure on `carrier`. -/
  [module : Module (𝓞 F) carrier]
  /-- The cone of positive elements inside `carrier`. -/
  posCone : Set carrier
  /-- Realization of `(carrier, posCone)` by an invertible fractional ideal `(I, I ∩ F⁺)`. -/
  exists_fractionalIdeal_iso :
    ∃ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
      (e : carrier ≃ₗ[𝓞 F] ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)),
      ∀ x : carrier, x ∈ posCone ↔ NumberField.IsTotallyPositive (e x : F)

attribute [instance] RMPolarizationModule.addCommGroup RMPolarizationModule.module

namespace RMPolarizationModule
section Basic
variable {F : Type u} [Field F] [NumberField F]

/-- Canonical `RMPolarizationModule F` attached to an invertible fractional ideal `I`. -/
def ofFractionalIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : RMPolarizationModule F where
  carrier := ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
  posCone := {x | NumberField.IsTotallyPositive (x : F)}
  exists_fractionalIdeal_iso := ⟨I, LinearEquiv.refl (𝓞 F) _, fun _ ↦ Iff.rfl⟩

/-- Canonical `𝓞 F`-linear equivalence `(ofFractionalIdeal I).carrier ≃ₗ[𝓞 F] I`. -/
def ofFractionalIdealEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (ofFractionalIdeal I).carrier ≃ₗ[𝓞 F] ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
  LinearEquiv.refl (𝓞 F) _

/-- Definitional characterization of `(ofFractionalIdeal I).posCone`. -/
theorem ofFractionalIdeal_def (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (ofFractionalIdeal I).posCone =
      {x | NumberField.IsTotallyPositive (ofFractionalIdealEquiv I x : F)} := by
  unfold ofFractionalIdeal ofFractionalIdealEquiv; rfl

/-- Membership characterization for `(ofFractionalIdeal I).posCone`. -/
@[simp, grind =] theorem mem_ofFractionalIdeal_posCone (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : (ofFractionalIdeal I).carrier) :
    x ∈ (ofFractionalIdeal I).posCone ↔
      NumberField.IsTotallyPositive (ofFractionalIdealEquiv I x : F) := by
  rw [ofFractionalIdeal_def]; rfl

private theorem isTotallyPositive_add {x y : F} (hx : NumberField.IsTotallyPositive x)
    (hy : NumberField.IsTotallyPositive y) : NumberField.IsTotallyPositive (x + y) :=
  NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
    rw [map_add]
    exact add_pos (NumberField.isTotallyPositive_iff.mp hx w hw)
      (NumberField.isTotallyPositive_iff.mp hy w hw)

omit [NumberField F] in
private theorem isTotallyPositive_pos_natCast {n : ℕ} (hn : 0 < n) :
    NumberField.IsTotallyPositive ((n : ℕ) : F) := by
  simpa using NumberField.isTotallyPositive_intCast (K := F) (n := (n : ℤ))
    (Int.natCast_pos.mpr hn)

/-- The positive cone of any `M : RMPolarizationModule F` is closed under addition. -/
theorem add_mem (M : RMPolarizationModule F) {x y : M.carrier}
    (hx : x ∈ M.posCone) (hy : y ∈ M.posCone) : x + y ∈ M.posCone := by
  obtain ⟨_, e, he⟩ := M.exists_fractionalIdeal_iso
  rw [he, map_add, Submodule.coe_add]
  exact isTotallyPositive_add ((he x).mp hx) ((he y).mp hy)

/-- The positive cone of `M` is closed under scaling by totally positive `a : 𝓞 F`. -/
theorem totallyPositive_smul_mem (M : RMPolarizationModule F) {a : 𝓞 F}
    (ha : NumberField.IsTotallyPositive (a : F)) {x : M.carrier} (hx : x ∈ M.posCone) :
    a • x ∈ M.posCone := by
  obtain ⟨_, e, he⟩ := M.exists_fractionalIdeal_iso
  rw [he, map_smul]; exact ha.mul ((he x).mp hx)

/-- The positive cone of `M` is closed under positive `ℕ`-scaling. -/
theorem natCast_smul_mem (M : RMPolarizationModule F) {n : ℕ} (hn : 0 < n) {x : M.carrier}
    (hx : x ∈ M.posCone) : (n : 𝓞 F) • x ∈ M.posCone :=
  M.totallyPositive_smul_mem (by simpa using isTotallyPositive_pos_natCast (F := F) hn) hx

/-- Whenever `F` has at least one real infinite place, `0 ∉ M.posCone`. -/
theorem zero_notMem_of_exists_isReal (M : RMPolarizationModule F)
    (hw : ∃ w : NumberField.InfinitePlace F, w.IsReal) : (0 : M.carrier) ∉ M.posCone := by
  obtain ⟨_, e, he⟩ := M.exists_fractionalIdeal_iso; obtain ⟨w, hwr⟩ := hw; intro h0
  have hpos := NumberField.isTotallyPositive_iff.mp ((he 0).mp h0) w hwr
  rw [map_zero, ZeroMemClass.coe_zero, map_zero] at hpos; exact lt_irrefl 0 hpos

/-- For any totally real number field `F`, `0 ∉ M.posCone`. -/
theorem zero_notMem [NumberField.IsTotallyReal F] (M : RMPolarizationModule F) :
    (0 : M.carrier) ∉ M.posCone :=
  let ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  M.zero_notMem_of_exists_isReal ⟨w, NumberField.IsTotallyReal.isReal w⟩

/-- For any totally real number field `F`, `x ∈ M.posCone → -x ∉ M.posCone`. -/
theorem neg_notMem_of_mem [NumberField.IsTotallyReal F] (M : RMPolarizationModule F)
    {x : M.carrier} (hx : x ∈ M.posCone) : -x ∉ M.posCone := fun hnx ↦
  M.zero_notMem (by simpa using M.add_mem hx hnx)

private theorem exists_pos_nat_mul_mem_ringOfIntegers (z : F) :
    ∃ (n : ℕ) (u : 𝓞 F), 0 < n ∧ algebraMap (𝓞 F) F u = (n : F) * z := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 F) z
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have : Finite (𝓞 F ⧸ Ideal.span {b}) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp hb0)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {b}))
  refine ⟨Ideal.absNorm (Ideal.span {b}), a * q,
    Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff (Ideal.span {b})).mpr inferInstance), ?_⟩
  have hbF : (b : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
  have hqF : ((Ideal.absNorm (Ideal.span {b}) : ℕ) : F) = (b : F) * (q : F) := by
    simpa only [map_natCast, map_mul] using congrArg (algebraMap (𝓞 F) F) hq
  rw [hqF, ← hab]; change (a : F) * (q : F) = (b : F) * (q : F) * ((a : F) / (b : F))
  field_simp [hbF]

private theorem exists_unit_smul_sq_in_posCone (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {z : (ofFractionalIdeal I).carrier} (hz : z ≠ 0) :
    ∃ (u : 𝓞 F) (n : ℕ), 0 < n ∧
      (ofFractionalIdealEquiv I (u • z) : F) = (n : F) * (ofFractionalIdealEquiv I z : F) ^ 2 ∧
      u • z ∈ (ofFractionalIdeal I).posCone := by
  obtain ⟨n, u, hn, huF⟩ :=
    exists_pos_nat_mul_mem_ringOfIntegers (ofFractionalIdealEquiv I z : F)
  have hsmul : (ofFractionalIdealEquiv I (u • z) : F) =
      (n : F) * (ofFractionalIdealEquiv I z : F) ^ 2 := by
    rw [map_smul, SetLike.val_smul, Algebra.smul_def, huF, sq, mul_assoc]
  have hzF : (ofFractionalIdealEquiv I z : F) ≠ 0 := fun h0 ↦
    hz ((ofFractionalIdealEquiv I).injective (Subtype.ext h0))
  exact ⟨u, n, hn, hsmul, (mem_ofFractionalIdeal_posCone I _).mpr <|
    hsmul ▸ (isTotallyPositive_pos_natCast (F := F) hn).mul (NumberField.isTotallyPositive_sq hzF)⟩

/-- Every `RMPolarizationModule F` has a nonempty positive cone. -/
theorem nonempty_posCone (M : RMPolarizationModule F) : M.posCone.Nonempty := by
  obtain ⟨I, e, he⟩ := M.exists_fractionalIdeal_iso
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt FractionalIdeal.coeToSubmodule_eq_bot.mp I.ne_zero)
  let z : (ofFractionalIdeal I).carrier := (ofFractionalIdealEquiv I).symm ⟨x, hxI⟩
  obtain ⟨u, -, -, -, hpos⟩ := exists_unit_smul_sq_in_posCone I (z := z) fun h ↦
    hx0 (by simpa [z] using congrArg (fun t ↦ (ofFractionalIdealEquiv I t : F)) h)
  exact ⟨e.symm (ofFractionalIdealEquiv I (u • z)), by
    rw [he, LinearEquiv.apply_symm_apply]; exact (mem_ofFractionalIdeal_posCone I _).mp hpos⟩

/-- An isomorphism of `RMPolarizationModule F` is an `𝓞 F`-linear equivalence preserving
`posCone`. -/
structure Equiv (M₁ M₂ : RMPolarizationModule F) : Type u where
  /-- Underlying `𝓞 F`-linear equivalence. -/
  toLinearEquiv : M₁.carrier ≃ₗ[𝓞 F] M₂.carrier
  /-- Compatibility with the positive cones. -/
  map_mem_posCone_iff : ∀ x : M₁.carrier, toLinearEquiv x ∈ M₂.posCone ↔ x ∈ M₁.posCone

namespace Equiv
/-- Extensionality for `RMPolarizationModule.Equiv`. -/
@[ext] theorem ext {M₁ M₂ : RMPolarizationModule F} {e₁ e₂ : Equiv M₁ M₂}
    (h : ∀ x : M₁.carrier, e₁.toLinearEquiv x = e₂.toLinearEquiv x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr 1; exact LinearEquiv.ext h

/-- Reflexivity of `RMPolarizationModule.Equiv`. -/
def refl (M : RMPolarizationModule F) : Equiv M M :=
  ⟨LinearEquiv.refl (𝓞 F) M.carrier, fun _ ↦ Iff.rfl⟩

/-- Underlying linear equivalence of `Equiv.refl`. -/
@[simp] theorem refl_toLinearEquiv (M : RMPolarizationModule F) :
    (refl M).toLinearEquiv = LinearEquiv.refl (𝓞 F) M.carrier := by
  unfold refl; rfl

/-- Symmetry of `RMPolarizationModule.Equiv`. -/
def symm {M₁ M₂ : RMPolarizationModule F} (e : Equiv M₁ M₂) : Equiv M₂ M₁ :=
  ⟨e.toLinearEquiv.symm, fun y ↦ by
    simpa [LinearEquiv.apply_symm_apply] using
      (e.map_mem_posCone_iff (e.toLinearEquiv.symm y)).symm⟩

/-- Underlying linear equivalence of `Equiv.symm`. -/
@[simp] theorem symm_toLinearEquiv {M₁ M₂ : RMPolarizationModule F} (e : Equiv M₁ M₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by
  unfold symm; rfl

/-- Transitivity of `RMPolarizationModule.Equiv`. -/
def trans {M₁ M₂ M₃ : RMPolarizationModule F} (e₁ : Equiv M₁ M₂) (e₂ : Equiv M₂ M₃) :
    Equiv M₁ M₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun x ↦
    (e₂.map_mem_posCone_iff (e₁.toLinearEquiv x)).trans (e₁.map_mem_posCone_iff x)⟩

/-- Underlying linear equivalence of `Equiv.trans`. -/
@[simp] theorem trans_toLinearEquiv {M₁ M₂ M₃ : RMPolarizationModule F}
    (e₁ : Equiv M₁ M₂) (e₂ : Equiv M₂ M₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by
  unfold trans; rfl
end Equiv

private theorem equiv_ofFractionalIdeal_of_mk_eq {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hIJ : NumberField.NarrowClassGroup.mk I = NumberField.NarrowClassGroup.mk J) :
    Nonempty (Equiv (ofFractionalIdeal I) (ofFractionalIdeal J)) := by
  obtain ⟨z, hz, hIz⟩ := NumberField.NarrowClassGroup.mk_eq_mk_iff.mp hIJ
  obtain ⟨c, hcpos, rfl⟩ := NumberField.mem_narrowPrincipalSubgroup.mp hz
  have hmul : (I : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (c : F) =
      (J : FractionalIdeal (𝓞 F)⁰ F) := by
    have hval := congrArg Units.val hIz; rwa [Units.val_mul, coe_toPrincipalIdeal] at hval
  have hmul' : (J : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (c⁻¹ : F) =
      (I : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← hmul, mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, mul_one]
  let φ0 : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≃ₗ[𝓞 F]
      ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    { toFun := fun x ↦ ⟨(c : F) * (x : F), by
        rw [← hmul, mul_comm]; exact FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self _ _) x.2⟩
      invFun := fun y ↦ ⟨(c : F)⁻¹ * (y : F), by
        rw [← hmul', mul_comm]; exact FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self _ _) y.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [c.ne_zero])
      right_inv := fun _ ↦ Subtype.ext (by simp [c.ne_zero])
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r x ↦ Subtype.ext (by
        change (c : F) * ((r : F) * (x : F)) = (r : F) * ((c : F) * (x : F)); ring) }
  refine ⟨⟨(ofFractionalIdealEquiv I).trans (φ0.trans (ofFractionalIdealEquiv J).symm), fun x ↦ ?_⟩⟩
  simp only [mem_ofFractionalIdeal_posCone]
  change NumberField.IsTotallyPositive ((c : F) * (ofFractionalIdealEquiv I x : F)) ↔ _
  exact ⟨fun hcx ↦ by simpa [← mul_assoc, inv_mul_cancel₀ c.ne_zero] using hcpos.inv.mul hcx,
    hcpos.mul⟩

private theorem mk_eq_of_equiv_ofFractionalIdeal {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (e : Equiv (ofFractionalIdeal I) (ofFractionalIdeal J)) :
    NumberField.NarrowClassGroup.mk I = NumberField.NarrowClassGroup.mk J := by
  obtain ⟨z₀_val, hz₀I, hz₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt FractionalIdeal.coeToSubmodule_eq_bot.mp I.ne_zero)
  let z₀ : (ofFractionalIdeal I).carrier := (ofFractionalIdealEquiv I).symm ⟨z₀_val, hz₀I⟩
  obtain ⟨u, n, hn, hsmul_val, hw_pos⟩ := exists_unit_smul_sq_in_posCone I (z := z₀) fun h ↦
    hz₀0 (by simpa [z₀] using congrArg (fun t ↦ (ofFractionalIdealEquiv I t : F)) h)
  let w : (ofFractionalIdeal I).carrier := u • z₀
  have hwF_ne : (ofFractionalIdealEquiv I w : F) ≠ 0 :=
    hsmul_val ▸ mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero 2 hz₀0)
  have hew_pos :
      NumberField.IsTotallyPositive (ofFractionalIdealEquiv J (e.toLinearEquiv w) : F) :=
    (mem_ofFractionalIdeal_posCone J _).mp ((e.map_mem_posCone_iff w).mpr hw_pos)
  have hew_ne : (ofFractionalIdealEquiv J (e.toLinearEquiv w) : F) ≠ 0 := fun h0 ↦ hwF_ne <| by
    have h0' := e.toLinearEquiv.injective
      ((ofFractionalIdealEquiv J).injective (Subtype.ext h0) |>.trans (map_zero _).symm)
    rw [h0', map_zero, ZeroMemClass.coe_zero]
  let c : F :=
    (ofFractionalIdealEquiv J (e.toLinearEquiv w) : F) / (ofFractionalIdealEquiv I w : F)
  have hc_ne : c ≠ 0 := div_ne_zero hew_ne hwF_ne
  have hc_pos : NumberField.IsTotallyPositive c := by
    change NumberField.IsTotallyPositive (_ / _); rw [div_eq_mul_inv]
    exact hew_pos.mul ((mem_ofFractionalIdeal_posCone I w).mp hw_pos).inv
  have hformula : ∀ y : (ofFractionalIdeal I).carrier,
      (ofFractionalIdealEquiv J (e.toLinearEquiv y) : F) =
        c * (ofFractionalIdealEquiv I y : F) := fun y ↦ by
    obtain ⟨m, v, hm, hvF⟩ :=
      exists_pos_nat_mul_mem_ringOfIntegers (ofFractionalIdealEquiv I y : F)
    obtain ⟨k, uw, hk, huw⟩ :=
      exists_pos_nat_mul_mem_ringOfIntegers (ofFractionalIdealEquiv I w : F)
    have hlin : ((k : 𝓞 F) * v) • w = ((m : 𝓞 F) * uw) • y :=
      (ofFractionalIdealEquiv I).injective <| Subtype.ext <| by
        simp only [map_smul, SetLike.val_smul, Algebra.smul_def, map_mul, map_natCast, hvF, huw]
        ring
    have hmap := congrArg (fun t ↦ (ofFractionalIdealEquiv J (e.toLinearEquiv t) : F)) hlin
    simp only [map_smul, SetLike.val_smul, Algebra.smul_def, map_mul, map_natCast, hvF, huw] at hmap
    apply mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr hm.ne')) hwF_ne)
    have hmul_eq : (k : F) * (m : F) * (ofFractionalIdealEquiv I w : F) *
          (ofFractionalIdealEquiv J (e.toLinearEquiv y) : F) =
        (k : F) * (m : F) * (ofFractionalIdealEquiv J (e.toLinearEquiv w) : F) *
          (ofFractionalIdealEquiv I y : F) := by linear_combination -hmap
    rw [hmul_eq]; dsimp only [c]; field_simp [hwF_ne]
  have hJ_eq : (I : FractionalIdeal (𝓞 F)⁰ F) *
      (toPrincipalIdeal (𝓞 F) F (Units.mk0 c hc_ne) : FractionalIdeal (𝓞 F)⁰ F) =
      (J : FractionalIdeal (𝓞 F)⁰ F) := le_antisymm
    (by
      rw [coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.mul_le]
      intro a ha b hb; obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hb
      let a' : (ofFractionalIdeal I).carrier := (ofFractionalIdealEquiv I).symm ⟨a, ha⟩
      have hrc : a * (r • c) = (ofFractionalIdealEquiv J (r • e.toLinearEquiv a') : F) := by
        rw [map_smul, SetLike.val_smul, Algebra.smul_def, hformula a', Algebra.smul_def,
          show (ofFractionalIdealEquiv I a' : F) = a by simp [a']]; ring
      exact hrc ▸ (ofFractionalIdealEquiv J (r • e.toLinearEquiv a')).2)
    (fun t ht ↦ by
      let t' : (ofFractionalIdeal J).carrier := (ofFractionalIdealEquiv J).symm ⟨t, ht⟩
      have hinv := hformula (e.toLinearEquiv.symm t')
      rw [LinearEquiv.apply_symm_apply, show (ofFractionalIdealEquiv J t' : F) = t by simp [t']]
        at hinv
      have hmem : c⁻¹ * t ∈ (I : FractionalIdeal (𝓞 F)⁰ F) :=
        (show c⁻¹ * t = (ofFractionalIdealEquiv I (e.toLinearEquiv.symm t') : F) by
          rw [hinv, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]) ▸
            (ofFractionalIdealEquiv I (e.toLinearEquiv.symm t')).2
      rw [coe_toPrincipalIdeal, Units.val_mk0,
        show t = (c⁻¹ * t) * c by rw [mul_comm c⁻¹ t, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]]
      exact FractionalIdeal.mul_mem_mul hmem (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ c))
  exact NumberField.NarrowClassGroup.mk_eq_mk_iff.mpr
    ⟨toPrincipalIdeal (𝓞 F) F (Units.mk0 c hc_ne),
      NumberField.mem_narrowPrincipalSubgroup.mpr ⟨Units.mk0 c hc_ne, hc_pos, rfl⟩,
      Units.ext hJ_eq⟩

private theorem exists_integralIdeal_iso (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ (J : Ideal (𝓞 F)), J ≠ ⊥ ∧
      Nonempty (((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≃ₗ[𝓞 F] J) := by
  obtain ⟨a, J, ha0, hIJ⟩ :=
    FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 F)⁰ F)
  have haF : algebraMap (𝓞 F) F a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha0
  let φ : J →ₗ[𝓞 F] ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    { toFun := fun r ↦ ⟨(algebraMap (𝓞 F) F a)⁻¹ * algebraMap (𝓞 F) F r.1,
        hIJ ▸ FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
          (FractionalIdeal.mem_coeIdeal_of_mem _ r.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun r x ↦ Subtype.ext (by
        change (algebraMap (𝓞 F) F a)⁻¹ * algebraMap (𝓞 F) F (r * x.1) =
          (algebraMap (𝓞 F) F r) * ((algebraMap (𝓞 F) F a)⁻¹ * algebraMap (𝓞 F) F x.1)
        rw [map_mul]; ring) }
  refine ⟨J, fun hb ↦ I.ne_zero (by rw [hIJ, hb, FractionalIdeal.coeIdeal_bot, mul_zero]),
    ⟨(LinearEquiv.ofBijective φ ⟨fun _ _ h ↦ Subtype.ext <| IsFractionRing.injective (𝓞 F) F <|
        mul_left_cancel₀ (inv_ne_zero haF) (congrArg Subtype.val h), fun x ↦ by
      have hsub : FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F a) *
          (I : FractionalIdeal (𝓞 F)⁰ F) = (J : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hIJ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ haF, map_one, one_mul]
      obtain ⟨r, hrJ, hr⟩ := (FractionalIdeal.mem_coeIdeal _).mp <| hsub ▸
        FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) x.2
      exact ⟨⟨r, hrJ⟩, Subtype.ext <| by
        change (algebraMap (𝓞 F) F a)⁻¹ * algebraMap (𝓞 F) F r = x.1
        rw [hr, ← mul_assoc, inv_mul_cancel₀ haF, one_mul]⟩⟩).symm⟩⟩

/-- Every `M : RMPolarizationModule F` is finitely generated over `𝓞 F`. -/
theorem finite_integers (M : RMPolarizationModule F) : Module.Finite (𝓞 F) M.carrier := by
  obtain ⟨I, e, -⟩ := M.exists_fractionalIdeal_iso
  obtain ⟨J, -, ⟨φ⟩⟩ := exists_integralIdeal_iso I
  have : Module.Finite (𝓞 F) J := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
  exact Module.Finite.equiv (e.trans φ).symm

/-- Every `M : RMPolarizationModule F` is projective over `𝓞 F`. -/
theorem projective_integers (M : RMPolarizationModule F) : Module.Projective (𝓞 F) M.carrier := by
  obtain ⟨I, e, -⟩ := M.exists_fractionalIdeal_iso
  have hmul : (I : FractionalIdeal (𝓞 F)⁰ F) *
      ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : (1 : F) ∈ ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) *
      (((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F) := by
    rw [← FractionalIdeal.coeToSubmodule_mul, hmul]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  obtain ⟨n, a, b, h1eq⟩ : ∃ (n : ℕ)
      (a : Fin n → ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F))
      (b : Fin n → (((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F)), (1 : F) = ∑ i, (a i : F) * (b i : F) :=
    Submodule.mul_induction_on h1
      (fun x hx y hy ↦ ⟨1, fun _ ↦ ⟨x, hx⟩, fun _ ↦ ⟨y, hy⟩, by simp⟩)
      (fun _ _ ⟨n, a, b, h₁⟩ ⟨m, a', b', h₂⟩ ↦ ⟨n + m, Fin.append a a', Fin.append b b', by
        simp [h₁, h₂, Fin.sum_univ_add, Fin.append_left, Fin.append_right]⟩)
  have : Module.Projective (𝓞 F) ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
    rw [Module.projective_def']
    have hmul_sub : ∀ (x : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) (i : Fin n),
        ∃ c : 𝓞 F, algebraMap (𝓞 F) F c = (x : F) * (b i : F) := fun x i ↦
      (FractionalIdeal.mem_one_iff _).mp (hmul ▸ FractionalIdeal.mul_mem_mul x.2 (b i).2)
    let c : Fin n → ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) →ₗ[𝓞 F] 𝓞 F := fun i ↦
      { toFun := fun x ↦ (hmul_sub x i).choose
        map_add' := fun x y ↦ IsFractionRing.injective (𝓞 F) F (by
          rw [map_add, (hmul_sub _ i).choose_spec, (hmul_sub x i).choose_spec,
            (hmul_sub y i).choose_spec, Submodule.coe_add, add_mul])
        map_smul' := fun r x ↦ IsFractionRing.injective (𝓞 F) F (by
          rw [RingHom.id_apply, smul_eq_mul, map_mul, (hmul_sub _ i).choose_spec,
            (hmul_sub x i).choose_spec, SetLike.val_smul, Algebra.smul_def, mul_assoc]) }
    refine ⟨∑ i : Fin n, Finsupp.lsingle (a i) ∘ₗ c i, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, map_sum,
      Finsupp.linearCombination_single, id_eq, Submodule.coe_sum]
    have hterm : ∀ i : Fin n, ((c i x • a i :
        ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) : F) =
        (x : F) * ((a i : F) * (b i : F)) := fun i ↦ by
      rw [SetLike.val_smul, Algebra.smul_def,
        show algebraMap (𝓞 F) F (c i x) = (x : F) * (b i : F) from (hmul_sub x i).choose_spec]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, ← h1eq, mul_one]
  exact Module.Projective.of_equiv e.symm

/-- Every `M : RMPolarizationModule F` has `Module.rank (𝓞 F) M.carrier = 1`. -/
theorem rank_integers_eq_one (M : RMPolarizationModule F) : Module.rank (𝓞 F) M.carrier = 1 := by
  obtain ⟨I, e, -⟩ := M.exists_fractionalIdeal_iso
  obtain ⟨J, hJ0, ⟨φ⟩⟩ := exists_integralIdeal_iso I; rw [(e.trans φ).rank_eq]
  apply le_antisymm (J.rank_le.trans_eq (Module.rank_self (𝓞 F)))
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  have hv : LinearIndependent (𝓞 F) (fun _ : ULift.{u} (Fin 1) ↦ (⟨x, hxJ⟩ : J)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fintype.sum_unique] at hg
    exact (mul_eq_zero.mp (congrArg Subtype.val hg)).resolve_right hx0
      |> (Subsingleton.elim i default ▸ ·)
  simpa using hv.cardinal_le_rank

/-- Every `M : RMPolarizationModule F` has `Module.finrank (𝓞 F) M.carrier = 1`. -/
theorem finrank_integers_eq_one (M : RMPolarizationModule F) :
    Module.finrank (𝓞 F) M.carrier = 1 := by
  simpa [Module.finrank] using congrArg Cardinal.toNat (rank_integers_eq_one M)

/-- Every `M : RMPolarizationModule F` is finite as a `ℤ`-module. -/
theorem finite_int (M : RMPolarizationModule F) : Module.Finite ℤ M.carrier := by
  obtain ⟨I, e, -⟩ := M.exists_fractionalIdeal_iso
  have :=
    Module.Finite.of_basis (NumberField.fractionalIdealBasis F (I : FractionalIdeal (𝓞 F)⁰ F))
  exact Module.Finite.equiv (e.restrictScalars ℤ).symm

/-- Every `M : RMPolarizationModule F` is free as a `ℤ`-module. -/
theorem free_int (M : RMPolarizationModule F) : Module.Free ℤ M.carrier := by
  obtain ⟨I, e, -⟩ := M.exists_fractionalIdeal_iso
  have := Module.Free.of_basis (NumberField.fractionalIdealBasis F (I : FractionalIdeal (𝓞 F)⁰ F))
  exact Module.Free.of_equiv (e.restrictScalars ℤ).symm

/-- The `ℤ`-rank of any `M : RMPolarizationModule F` equals `Module.finrank ℤ (𝓞 F)`. -/
theorem finrank_int_eq (M : RMPolarizationModule F) :
    Module.finrank ℤ M.carrier = Module.finrank ℤ (𝓞 F) := by
  obtain ⟨I, e, -⟩ := M.exists_fractionalIdeal_iso
  rw [(e.restrictScalars ℤ).finrank_eq, NumberField.fractionalIdeal_rank F I]

/-- Every `M : RMPolarizationModule F` satisfies `ℚ ⊗[ℤ] M.carrier ≃ₗ[ℚ] F`. -/
theorem ratTensorEquiv (M : RMPolarizationModule F) : Nonempty (ℚ ⊗[ℤ] M.carrier ≃ₗ[ℚ] F) := by
  obtain ⟨I, e, -⟩ := M.exists_fractionalIdeal_iso
  let eSub : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≃ₗ[ℤ]
      (I : FractionalIdeal (𝓞 F)⁰ F) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
      ((e.restrictScalars ℤ).trans eSub)).trans
    (((NumberField.fractionalIdealBasis F (I : FractionalIdeal (𝓞 F)⁰ F)).baseChange ℚ).equiv
      (NumberField.basisOfFractionalIdeal F I) (Fintype.equivOfCardEq rfl))⟩

/-- For every `M : RMPolarizationModule F`, `ℚ ⊗[ℤ] M.carrier` is free of `ℚ`-rank `[F : ℚ]`. -/
theorem free_ratTensor (M : RMPolarizationModule F) :
    Module.Free ℚ (ℚ ⊗[ℤ] M.carrier) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] M.carrier) = Module.finrank ℚ F :=
  let ⟨eQ⟩ := ratTensorEquiv M; ⟨Module.Free.of_equiv eQ.symm, eQ.finrank_eq⟩
end Basic

/-- Setoid on `RMPolarizationModule F` given by existence of an `RMPolarizationModule.Equiv`. -/
def setoid (F : Type u) [Field F] [NumberField F] : Setoid (RMPolarizationModule F) where
  r M₁ M₂ := Nonempty (Equiv M₁ M₂)
  iseqv := ⟨fun M ↦ ⟨Equiv.refl M⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩
end RMPolarizationModule

/-- Isomorphism classes of `RMPolarizationModule F`. -/
@[expose] def RMPolarizationModuleClass (F : Type u) [Field F] [NumberField F] : Type (u + 1) :=
  Quotient (RMPolarizationModule.setoid F)

namespace RMPolarizationModuleClass
variable {F : Type u} [Field F] [NumberField F]

/-- Canonical class of an `RMPolarizationModule F` in `RMPolarizationModuleClass F`. -/
def mk (M : RMPolarizationModule F) : RMPolarizationModuleClass F :=
  Quotient.mk (RMPolarizationModule.setoid F) M

/-- Definitional formula for `RMPolarizationModuleClass.mk`. -/
theorem mk_def (M : RMPolarizationModule F) :
    mk M = Quotient.mk (RMPolarizationModule.setoid F) M := by rw [mk]

/-- Surjectivity of `RMPolarizationModuleClass.mk`. -/
theorem mk_surjective : Function.Surjective (mk (F := F)) := Quotient.mk_surjective

/-- Equivalence criterion in `RMPolarizationModuleClass F`. -/
@[simp, grind =] theorem mk_eq_mk_iff {M₁ M₂ : RMPolarizationModule F} :
    mk M₁ = mk M₂ ↔ Nonempty (RMPolarizationModule.Equiv M₁ M₂) := by
  rw [mk_def, mk_def]; exact Quotient.eq

/-- Canonical class attached to an invertible fractional ideal `I`. -/
def ofFractionalIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : RMPolarizationModuleClass F :=
  mk (RMPolarizationModule.ofFractionalIdeal I)

/-- Definitional formula for `RMPolarizationModuleClass.ofFractionalIdeal`. -/
theorem ofFractionalIdeal_def (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ofFractionalIdeal I = mk (RMPolarizationModule.ofFractionalIdeal I) := by rw [ofFractionalIdeal]

/-- Quotient class of `RMPolarizationModule.ofFractionalIdeal I` equals `ofFractionalIdeal I`. -/
@[simp, grind =] theorem mk_ofFractionalIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    mk (RMPolarizationModule.ofFractionalIdeal I) = ofFractionalIdeal I :=
  (ofFractionalIdeal_def I).symm

end RMPolarizationModuleClass

private def narrowClassToRMClass (F : Type u) [Field F] [NumberField F]
    (c : NumberField.NarrowClassGroup F) : RMPolarizationModuleClass F :=
  RMPolarizationModuleClass.ofFractionalIdeal (NumberField.NarrowClassGroup.mk_surjective c).choose

private theorem narrowClassToRMClass_mk {F : Type u} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    narrowClassToRMClass F (NumberField.NarrowClassGroup.mk I) =
      RMPolarizationModuleClass.ofFractionalIdeal I := by
  unfold narrowClassToRMClass
  simp only [RMPolarizationModuleClass.ofFractionalIdeal_def,
    RMPolarizationModuleClass.mk_eq_mk_iff]
  exact RMPolarizationModule.equiv_ofFractionalIdeal_of_mk_eq
    (NumberField.NarrowClassGroup.mk_surjective (NumberField.NarrowClassGroup.mk I)).choose_spec

/-- Canonical bijection `NumberField.NarrowClassGroup F ≃ RMPolarizationModuleClass F` sending
`[I]` to the isomorphism class of `(I, I ∩ F⁺)`. -/
def narrowClassGroupEquivRMPolarizationModuleClass (F : Type u) [Field F] [NumberField F] :
    NumberField.NarrowClassGroup F ≃ RMPolarizationModuleClass F :=
  Equiv.ofBijective (narrowClassToRMClass F)
    ⟨fun c₁ c₂ h ↦ by
      obtain ⟨I, rfl⟩ := NumberField.NarrowClassGroup.mk_surjective c₁
      obtain ⟨J, rfl⟩ := NumberField.NarrowClassGroup.mk_surjective c₂
      simp only [narrowClassToRMClass_mk, RMPolarizationModuleClass.ofFractionalIdeal_def,
        RMPolarizationModuleClass.mk_eq_mk_iff] at h
      exact RMPolarizationModule.mk_eq_of_equiv_ofFractionalIdeal h.some,
    fun q ↦ by
      obtain ⟨M, rfl⟩ := RMPolarizationModuleClass.mk_surjective q
      obtain ⟨I, e, he⟩ := M.exists_fractionalIdeal_iso
      refine ⟨NumberField.NarrowClassGroup.mk I, ?_⟩
      simp only [narrowClassToRMClass_mk, RMPolarizationModuleClass.ofFractionalIdeal_def,
        RMPolarizationModuleClass.mk_eq_mk_iff]
      exact ⟨⟨(RMPolarizationModule.ofFractionalIdealEquiv I).trans e.symm, fun y ↦ by
        rw [RMPolarizationModule.mem_ofFractionalIdeal_posCone]
        simpa using he (e.symm (RMPolarizationModule.ofFractionalIdealEquiv I y))⟩⟩⟩

/-- Evaluation formula for `narrowClassGroupEquivRMPolarizationModuleClass`. -/
@[simp, grind =]
theorem narrowClassGroupEquivRMPolarizationModuleClass_mk {F : Type u} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    narrowClassGroupEquivRMPolarizationModuleClass F (NumberField.NarrowClassGroup.mk I) =
      RMPolarizationModuleClass.ofFractionalIdeal I := by
  unfold narrowClassGroupEquivRMPolarizationModuleClass
  exact narrowClassToRMClass_mk I

/-- Positive and negative sharpness witnesses for `RMPolarizationModule` over `ℚ` and real quadratic
`QuadraticAlgebra ℚ 2 0`. -/
theorem exists_rmPolarizationModule_witnesses :
    (∃ M : RMPolarizationModule ℚ, M.posCone.Nonempty ∧ (0 : M.carrier) ∉ M.posCone ∧
      ∃ x : M.carrier, x ∈ M.posCone ∧ (-1 : 𝓞 ℚ) • x ∉ M.posCone) ∧
    (∃ hfact : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r),
      let _ := hfact
      NumberField.IsTotallyReal (QuadraticAlgebra ℚ 2 0) ∧
      (0 : (RMPolarizationModule.ofFractionalIdeal
        (1 : (FractionalIdeal (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 2 0))⁰
          (QuadraticAlgebra ℚ 2 0))ˣ)).carrier) ∉
        (RMPolarizationModule.ofFractionalIdeal
          (1 : (FractionalIdeal (NumberField.RingOfIntegers (QuadraticAlgebra ℚ 2 0))⁰
            (QuadraticAlgebra ℚ 2 0))ˣ)).posCone) := by
  obtain ⟨x, hx⟩ := RMPolarizationModule.nonempty_posCone (RMPolarizationModule.ofFractionalIdeal
    (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ))
  refine ⟨⟨_, ⟨x, hx⟩, RMPolarizationModule.zero_notMem _,
    ⟨x, hx, by simpa using RMPolarizationModule.neg_notMem_of_mem _ hx⟩⟩, ?_⟩
  have hfact : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) := ⟨fun r hr ↦ by
    have hmul : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      have hsq : r ^ 2 = 2 := by simpa using hr
      rwa [← Rat.num_div_den r, div_pow,
        div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz))] at hsq
    have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by zify; rw [sq_abs]; exact_mod_cast hmul
    obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨r.den ^ 2, hnat⟩
    have hden : r.den ^ 2 = 2 * k ^ 2 := by
      nlinarith [show r.num.natAbs ^ 2 = 4 * k ^ 2 by rw [hk]; ring]
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, ⟨k, hk⟩,
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden⟩⟩) r.reduced⟩
  let _ := hfact
  have htr : NumberField.IsTotallyReal (QuadraticAlgebra ℚ 2 0) := ⟨fun w ↦ by
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]; ext y
    have hω : (w.embedding ⟨0, 1⟩) ^ 2 = 2 := by
      simpa [map_ofNat] using congrArg w.embedding (by ext <;> simp [sq] :
        (⟨0, 1⟩ : QuadraticAlgebra ℚ 2 0) ^ 2 = (2 : ℚ))
    have him : (w.embedding ⟨0, 1⟩).im = 0 := by
      have him0 := congrArg Complex.im hω; have hre0 := congrArg Complex.re hω
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
        at him0 hre0
      rcases mul_eq_zero.mp (by linarith : (w.embedding ⟨0, 1⟩).re * (w.embedding ⟨0, 1⟩).im = 0)
        with hre | him
      · rw [hre] at hre0; nlinarith [sq_nonneg (w.embedding ⟨0, 1⟩).im]
      · exact him
    have hy_eq : y = (y.re : QuadraticAlgebra ℚ 2 0) +
        (y.im : QuadraticAlgebra ℚ 2 0) * ⟨0, 1⟩ := by
      ext <;> simp
    change (starRingEnd ℂ) (w.embedding y) = w.embedding y
    rw [hy_eq, map_add, map_mul, map_ratCast, map_ratCast]
    exact Complex.conj_eq_iff_im.mpr (by simp [him])⟩
  let _ := htr
  exact ⟨hfact, htr, RMPolarizationModule.zero_notMem _⟩

end RMPolarizationModuleSection

end

end AlgebraicGeometry.RMRosatiSerreTate
