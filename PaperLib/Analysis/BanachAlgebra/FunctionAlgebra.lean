/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Algebra.Character.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Banach Function Algebras, Choquet Boundary, and Bishop's Lemma

This module formalizes commutative unital Banach function algebras on compact Hausdorff spaces,
their uniform closures, naturality, the Choquet boundary, strong boundary points, peak points,
Browder's identification of the strong boundary with the Choquet boundary for uniform algebras,
and the Hatori–Miura–Takagi multiplicative Bishop lemma.

## Main declarations

* `BanachFunctionAlgebra`: a point-separating unital complex subalgebra of `C(X, ℂ)` equipped
  with a complete normed commutative `ℂ`-algebra structure.
* `BanachFunctionAlgebra.supNorm_le_norm`: the supremum norm on `C(X, ℂ)` is bounded above by the
  Banach algebra norm.
* `BanachFunctionAlgebra.IsUniformAlgebra`, `BanachFunctionAlgebra.uniformClosure`: uniform
  algebras and the uniform closure of a Banach function algebra in `C(X, ℂ)`.
* `BanachFunctionAlgebra.IsNatural`, `BanachFunctionAlgebra.nonempty_of_isNatural`: naturality of
  a Banach function algebra (every character is a point evaluation).
* `BanachFunctionAlgebra.choquetBoundary`, `BanachFunctionAlgebra.strongBoundary`,
  `BanachFunctionAlgebra.peakingFunctionsAt`, `BanachFunctionAlgebra.isPeakPoint`: boundary
  notions and peaking functions.
* `BanachFunctionAlgebra.strongBoundary_subset_choquetBoundary`,
  `BanachFunctionAlgebra.isPeakPoint_mem_strongBoundary`,
  `BanachFunctionAlgebra.choquetBoundary_uniformClosure`: general inclusions and invariance under
  uniform closure.
* `BanachFunctionAlgebra.IsUniformAlgebra.strongBoundary_eq_choquetBoundary`: Browder's theorem
  that the strong boundary coincides with the Choquet boundary for uniform algebras.
* `BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking`: the
  Hatori–Miura–Takagi multiplicative Bishop lemma producing a peaking exponential factor.

## References

* A. Browder, *Introduction to Function Algebras*, W. A. Benjamin, New York, 1969,
  Theorems 2.2.1 and 2.3.4.
* O. Hatori, T. Miura, and H. Takagi, *Characterizations of isometric isomorphisms between
  non-selfadjoint operator algebras*, J. Math. Anal. Appl. 326 (2007), 281–296, p. 283.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexOrder Topology

universe u

/-- A **Banach function algebra** on a compact Hausdorff space `X` is a point-separating unital
complex subalgebra of `C(X, ℂ)` endowed with a complete normed commutative `ℂ`-algebra structure. -/
@[ext]
structure BanachFunctionAlgebra (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] where
  /-- The underlying unital complex subalgebra of `C(X, ℂ)`. -/
  carrier : Subalgebra ℂ C(X, ℂ)
  /-- The subalgebra separates points of `X`. -/
  separatesPoints : ∀ x y : X, x ≠ y → ∃ f ∈ carrier, f x ≠ f y
  /-- The normed commutative ring structure on `carrier`. -/
  normedCommRing : NormedCommRing carrier
  /-- Compatibility of `normedCommRing` with the subalgebra ring operations on `carrier`. -/
  toCommRing_eq : normedCommRing.toCommRing = (inferInstance : CommRing carrier) := by rfl
  /-- Compatibility of the norm with complex scalar multiplication. -/
  normedAlgebra : @NormedAlgebra ℂ carrier _ normedCommRing.toSeminormedRing
  /-- Compatibility of `normedAlgebra` with the subalgebra scalar action on `carrier`. -/
  toSMul_eq : normedAlgebra.toSMul = (inferInstance : SMul ℂ carrier) := by rfl
  /-- Norm completeness of `carrier`. -/
  completeSpace : @CompleteSpace carrier normedCommRing.toUniformSpace

namespace BanachFunctionAlgebra

section Basic

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- An element of a Banach function algebra `A`, wrapped as a distinct type so that its
normed algebra and completeness instances use `A.normedCommRing` rather than the ambient
supremum norm on `A.carrier`. -/
@[ext]
structure Elem (A : BanachFunctionAlgebra X) : Type u where
  /-- The underlying element of `A.carrier`. -/
  val : A.carrier

instance instCoeSort : CoeSort (BanachFunctionAlgebra X) (Type u) := ⟨Elem⟩

instance instCommRing (A : BanachFunctionAlgebra X) : CommRing A :=
  let _ := A.normedCommRing
  { add f g := ⟨f.val + g.val⟩, add_assoc _ _ _ := Elem.ext (add_assoc _ _ _), zero := ⟨0⟩,
    zero_add _ := Elem.ext (zero_add _), add_zero _ := Elem.ext (add_zero _),
    nsmul n f := ⟨n • f.val⟩, nsmul_zero f := Elem.ext (zero_nsmul f.val),
    nsmul_succ n f := Elem.ext (AddMonoid.nsmul_succ n f.val),
    neg f := ⟨-f.val⟩, sub f g := ⟨f.val - g.val⟩,
    sub_eq_add_neg _ _ := Elem.ext (sub_eq_add_neg _ _), zsmul z f := ⟨z • f.val⟩,
    zsmul_zero' f := Elem.ext (SubNegMonoid.zsmul_zero' f.val),
    zsmul_succ' n f := Elem.ext (SubNegMonoid.zsmul_succ' n f.val),
    zsmul_neg' n f := Elem.ext (SubNegMonoid.zsmul_neg' n f.val),
    neg_add_cancel _ := Elem.ext (neg_add_cancel _), add_comm _ _ := Elem.ext (add_comm _ _),
    mul f g := ⟨f.val * g.val⟩, left_distrib _ _ _ := Elem.ext (left_distrib _ _ _),
    right_distrib _ _ _ := Elem.ext (right_distrib _ _ _), zero_mul _ := Elem.ext (zero_mul _),
    mul_zero _ := Elem.ext (mul_zero _), mul_assoc _ _ _ := Elem.ext (mul_assoc _ _ _),
    one := ⟨1⟩, one_mul _ := Elem.ext (one_mul _), mul_one _ := Elem.ext (mul_one _),
    natCast n := ⟨n⟩, natCast_zero := Elem.ext Nat.cast_zero,
    natCast_succ _ := Elem.ext (Nat.cast_succ _), intCast z := ⟨z⟩,
    intCast_ofNat _ := Elem.ext (Int.cast_natCast _),
    intCast_negSucc _ := Elem.ext (Int.cast_negSucc _), mul_comm _ _ := Elem.ext (mul_comm _ _) }

@[simp] theorem val_add {A : BanachFunctionAlgebra X} (f g : A) : (f + g).val = f.val + g.val := rfl
@[simp] theorem val_neg {A : BanachFunctionAlgebra X} (f : A) : (-f).val = -f.val := rfl
@[simp] theorem val_sub {A : BanachFunctionAlgebra X} (f g : A) : (f - g).val = f.val - g.val := rfl
@[simp] theorem val_mul {A : BanachFunctionAlgebra X} (f g : A) : (f * g).val = f.val * g.val := rfl
@[simp] theorem val_one {A : BanachFunctionAlgebra X} : (1 : A).val = 1 := rfl
@[simp] theorem val_pow {A : BanachFunctionAlgebra X} (f : A) (n : ℕ) :
    (f ^ n).val = f.val ^ n := by
  induction n with | zero => rfl | succ n ih => simp [pow_succ, ih]

instance instNormedCommRing (A : BanachFunctionAlgebra X) : NormedCommRing A :=
  let _ := A.normedCommRing
  { norm f := @norm _ A.normedCommRing.toNorm f.val,
    dist f g := @dist _ A.normedCommRing.toDist f.val g.val,
    dist_self f := @dist_self _ A.normedCommRing.toPseudoMetricSpace f.val,
    dist_comm f g := @dist_comm _ A.normedCommRing.toPseudoMetricSpace f.val g.val,
    dist_triangle f g h := @dist_triangle _ A.normedCommRing.toPseudoMetricSpace f.val g.val h.val,
    edist_dist f g := @edist_dist _ A.normedCommRing.toPseudoMetricSpace f.val g.val,
    eq_of_dist_eq_zero h := Elem.ext (@eq_of_dist_eq_zero _ A.normedCommRing.toMetricSpace _ _ h),
    dist_eq f g := by
      have hneg : @Neg.neg _ A.normedCommRing.toNonUnitalNormedRing.toNormedAddCommGroup.toNeg
          f.val = -f.val :=
        congrFun (congrArg (fun (R : CommRing A.carrier) ↦ @Neg.neg _ R.toNeg)
          A.toCommRing_eq) f.val
      have hadd : ∀ a b : A.carrier,
          @HAdd.hAdd _ _ _ (@instHAdd _ A.normedCommRing.toAdd) a b = a + b := fun a b ↦
        congrFun₂ (congrArg (fun (R : CommRing A.carrier) ↦ @HAdd.hAdd _ _ _ (@instHAdd _ R.toAdd))
          A.toCommRing_eq) a b
      have h0 := @NormedAddCommGroup.dist_eq _
        A.normedCommRing.toNonUnitalNormedRing.toNormedAddCommGroup f.val g.val
      rw [hadd, hneg] at h0; exact h0,
    norm_mul_le f g := by
      have hmul : ∀ a b : A.carrier,
          @HMul.hMul _ _ _ (@instHMul _ A.normedCommRing.toMul) a b = a * b := fun a b ↦
        congrFun₂ (congrArg (fun (R : CommRing A.carrier) ↦ @HMul.hMul _ _ _ (@instHMul _ R.toMul))
          A.toCommRing_eq) a b
      have h0 := @norm_mul_le _
        A.normedCommRing.toSeminormedRing.toNonUnitalSeminormedRing f.val g.val
      rw [hmul] at h0; exact h0 }

instance instSMul (A : BanachFunctionAlgebra X) : SMul ℂ A :=
  let _ := A.normedCommRing
  let _ := A.normedAlgebra
  ⟨fun c f ↦ ⟨c • f.val⟩⟩

instance instNormedAlgebra (A : BanachFunctionAlgebra X) : NormedAlgebra ℂ A :=
  { algebraMap :=
      { toFun c := ⟨algebraMap ℂ A.carrier c⟩, map_one' := Elem.ext (map_one _),
        map_mul' c₁ c₂ := Elem.ext (map_mul (algebraMap ℂ A.carrier) c₁ c₂),
        map_zero' := Elem.ext (map_zero _),
        map_add' c₁ c₂ := Elem.ext (map_add (algebraMap ℂ A.carrier) c₁ c₂) },
    commutes' _ _ := Elem.ext (Algebra.commutes' _ _),
    smul_def' _ _ := Elem.ext (Algebra.smul_def' _ _),
    norm_smul_le c f := by
      have hsmul : @SMul.smul ℂ A.carrier A.normedAlgebra.toSMul c f.val = (c • f).val :=
        congrFun₂ (congrArg (@SMul.smul ℂ A.carrier) A.toSMul_eq) c f.val
      dsimp only [norm]; rw [← hsmul]
      exact ((@NormedSpace.toNormSMulClass ℂ A.carrier _
        A.normedCommRing.toSeminormedRing.toNonUnitalSeminormedRing.toSeminormedAddCommGroup
        (@NormedAlgebra.toNormedSpace ℂ A.carrier _ A.normedCommRing.toSeminormedRing
          A.normedAlgebra)).1 c f.val).le }

instance instCompleteSpace (A : BanachFunctionAlgebra X) : CompleteSpace A :=
  let _ := A.normedCommRing
  ⟨fun {f} hf ↦ by
    have huc : @UniformContinuous A A.carrier _ A.normedCommRing.toUniformSpace Elem.val :=
      (@Metric.uniformContinuous_iff _ _ _ A.normedCommRing.toPseudoMetricSpace).mpr
        fun ε hε ↦ ⟨ε, hε, fun {a b} h ↦ h⟩
    obtain ⟨x, hx⟩ := @CompleteSpace.complete A.carrier A.normedCommRing.toUniformSpace
      A.completeSpace _
        (@Cauchy.map A A.carrier _ A.normedCommRing.toUniformSpace f Elem.val hf huc)
    exact ⟨⟨x⟩, Metric.tendsto_nhds.mpr fun ε hε ↦
      (@Metric.tendsto_nhds _ _ A.normedCommRing.toPseudoMetricSpace).mp hx ε hε⟩⟩

@[simp] theorem val_smul {A : BanachFunctionAlgebra X} (c : ℂ) (f : A) :
    (c • f).val = c • f.val := rfl
@[simp] theorem val_real_smul {A : BanachFunctionAlgebra X} (r : ℝ) (f : A) :
    (r • f).val = r • f.val := rfl

/-- The canonical embedding of a Banach function algebra `A` into `C(X, ℂ)`. -/
def toContinuousMap (A : BanachFunctionAlgebra X) : A →ₐ[ℂ] C(X, ℂ) where
  toFun f := (f.val : C(X, ℂ))
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

theorem toContinuousMap_def (A : BanachFunctionAlgebra X) : A.toContinuousMap =
    { toFun := fun f ↦ (f.val : C(X, ℂ)), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl } := rfl
@[simp, grind =] theorem toContinuousMap_apply (A : BanachFunctionAlgebra X) (f : A) :
    A.toContinuousMap f = (f.val : C(X, ℂ)) := rfl
@[simp] theorem toContinuousMap_mk {A : BanachFunctionAlgebra X} (f : A.carrier) :
    A.toContinuousMap ⟨f⟩ = (f : C(X, ℂ)) := rfl
theorem toContinuousMap_injective (A : BanachFunctionAlgebra X) :
    Function.Injective A.toContinuousMap := fun _ _ h ↦ Elem.ext (Subtype.val_injective h)

/-- Point evaluation at `x : X` as a complex character `A →ₐ[ℂ] ℂ`. -/
def evalAlgHom (A : BanachFunctionAlgebra X) (x : X) : A →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ x).comp A.toContinuousMap
theorem evalAlgHom_def (A : BanachFunctionAlgebra X) (x : X) :
    A.evalAlgHom x = (ContinuousMap.evalAlgHom ℂ ℂ x).comp A.toContinuousMap := rfl
@[simp, grind =] theorem evalAlgHom_apply (A : BanachFunctionAlgebra X) (x : X) (f : A) :
    A.evalAlgHom x f = A.toContinuousMap f x := rfl

/-- Every element of a Banach function algebra has supremum norm bounded above by its Banach
algebra norm, since point evaluations are characters and hence contractive. -/
theorem supNorm_le_norm (A : BanachFunctionAlgebra X) (f : A) : ‖A.toContinuousMap f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
    NonUnitalAlgHom.norm_apply_le_self (A.evalAlgHom x).toNonUnitalAlgHom f

/-- A Banach function algebra is a **uniform algebra** if its norm coincides with the supremum
norm on `C(X, ℂ)`. -/
def IsUniformAlgebra (A : BanachFunctionAlgebra X) : Prop := ∀ f : A, ‖f‖ = ‖A.toContinuousMap f‖
theorem isUniformAlgebra_def (A : BanachFunctionAlgebra X) :
    A.IsUniformAlgebra ↔ ∀ f : A, ‖f‖ = ‖A.toContinuousMap f‖ := Iff.rfl
@[simp, grind =] theorem isUniformAlgebra_iff (A : BanachFunctionAlgebra X) :
    A.IsUniformAlgebra ↔ ∀ f : A, ‖f‖ = ‖A.toContinuousMap f‖ := Iff.rfl

/-- The **uniform closure** of a Banach function algebra `A`, obtained by taking the norm closure
of `A.carrier` in `C(X, ℂ)` with the induced supremum norm. -/
def uniformClosure (A : BanachFunctionAlgebra X) : BanachFunctionAlgebra X where
  carrier := A.carrier.topologicalClosure
  separatesPoints x y hxy := by
    obtain ⟨f, hf, hne⟩ := A.separatesPoints x y hxy
    exact ⟨f, Subalgebra.le_topologicalClosure A.carrier hf, hne⟩
  normedCommRing := inferInstance; normedAlgebra := inferInstance
  completeSpace := (Subalgebra.isClosed_topologicalClosure A.carrier).completeSpace_coe

@[simp, grind =] theorem uniformClosure_carrier (A : BanachFunctionAlgebra X) :
    A.uniformClosure.carrier = A.carrier.topologicalClosure := rfl

/-- The uniform closure of any Banach function algebra is a uniform algebra. -/
theorem isUniformAlgebra_uniformClosure (A : BanachFunctionAlgebra X) :
    A.uniformClosure.IsUniformAlgebra := fun _ ↦ rfl

/-- A Banach function algebra `A` on `X` is **natural** if every complex algebra homomorphism
`A →ₐ[ℂ] ℂ` is point evaluation at some point of `X`. -/
def IsNatural (A : BanachFunctionAlgebra X) : Prop :=
  ∀ ψ : A →ₐ[ℂ] ℂ, ∃ x : X, ∀ f : A, ψ f = A.toContinuousMap f x

theorem isNatural_def (A : BanachFunctionAlgebra X) :
    A.IsNatural ↔ ∀ ψ : A →ₐ[ℂ] ℂ, ∃ x : X, ∀ f : A, ψ f = A.toContinuousMap f x := Iff.rfl
@[simp, grind =] theorem isNatural_iff (A : BanachFunctionAlgebra X) :
    A.IsNatural ↔ ∀ ψ : A →ₐ[ℂ] ℂ, ∃ x : X, ∀ f : A, ψ f = A.toContinuousMap f x := Iff.rfl

/-- Because `A` separates points of `X`, the point representing a character of `A` is unique. -/
theorem IsNatural.unique_point (A : BanachFunctionAlgebra X) (ψ : A →ₐ[ℂ] ℂ) {x y : X}
    (hx : ∀ f : A, ψ f = A.toContinuousMap f x) (hy : ∀ f : A, ψ f = A.toContinuousMap f y) :
    x = y := by
  by_contra hxy
  obtain ⟨f, hf, hne⟩ := A.separatesPoints x y hxy
  exact hne ((hx ⟨⟨f, hf⟩⟩).symm.trans (hy ⟨⟨f, hf⟩⟩))

/-- If a nontrivial Banach function algebra on `X` is natural, then `X` is nonempty. -/
theorem nonempty_of_isNatural (A : BanachFunctionAlgebra X) [Nontrivial A] (_hA : A.IsNatural) :
    Nonempty X := by
  by_contra hX; rw [not_nonempty_iff] at hX; have : Subsingleton C(X, ℂ) := inferInstance
  exact one_ne_zero (A.toContinuousMap_injective (Subsingleton.elim (1 : C(X, ℂ)) 0))

/-- Point evaluation at `x : X` as a continuous `ℂ`-linear functional on `A.carrier.toSubmodule`
equipped with the supremum norm. -/
def evalDual (A : BanachFunctionAlgebra X) (x : X) : StrongDual ℂ A.carrier.toSubmodule :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f : C(X, ℂ)) x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm (f : C(X, ℂ)) x
theorem evalDual_def (A : BanachFunctionAlgebra X) (x : X) (f : A.carrier.toSubmodule) :
    A.evalDual x f = (f : C(X, ℂ)) x := rfl
@[simp, grind =] theorem evalDual_apply (A : BanachFunctionAlgebra X) (x : X)
    (f : A.carrier.toSubmodule) : A.evalDual x f = (f : C(X, ℂ)) x := rfl
theorem norm_evalDual_le_one (A : BanachFunctionAlgebra X) (x : X) : ‖A.evalDual x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
theorem evalDual_mem_closedBall (A : BanachFunctionAlgebra X) (x : X) :
    A.evalDual x ∈ Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1 := by
  simp [Metric.mem_closedBall, dist_zero_right, A.norm_evalDual_le_one x]

/-- The **Choquet boundary** of `A`: the set of points `x ∈ X` whose evaluation functional is a
complex extreme point of the closed unit ball of the dual of `A.carrier` (supremum norm). -/
def choquetBoundary (A : BanachFunctionAlgebra X) : Set X :=
  {x : X | A.evalDual x ∈
    Set.extremePoints ℂ (Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1)}
theorem choquetBoundary_def (A : BanachFunctionAlgebra X) :
    A.choquetBoundary = {x : X | A.evalDual x ∈
      Set.extremePoints ℂ (Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1)} := rfl
@[simp, grind =] theorem mem_choquetBoundary_iff (A : BanachFunctionAlgebra X) (x : X) :
    x ∈ A.choquetBoundary ↔ A.evalDual x ∈
      Set.extremePoints ℂ (Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1) := Iff.rfl

/-- The **strong boundary** of `A`: the set of points `x₀ ∈ X` such that for every neighborhood `U`
of `x₀` and every `ε > 0`, there exists `f : A` with `f x₀ = 1`, `‖f‖_∞ = 1`, and `‖f x‖ ≤ ε`
outside `U`. -/
def strongBoundary (A : BanachFunctionAlgebra X) : Set X :=
  {x₀ : X | ∀ U ∈ 𝓝 x₀, ∀ ε > 0, ∃ f : A,
    A.toContinuousMap f x₀ = 1 ∧ ‖A.toContinuousMap f‖ = 1 ∧ ∀ x ∉ U, ‖A.toContinuousMap f x‖ ≤ ε}
theorem strongBoundary_def (A : BanachFunctionAlgebra X) : A.strongBoundary = {x₀ : X |
    ∀ U ∈ 𝓝 x₀, ∀ ε > 0, ∃ f : A, A.toContinuousMap f x₀ = 1 ∧ ‖A.toContinuousMap f‖ = 1 ∧
      ∀ x ∉ U, ‖A.toContinuousMap f x‖ ≤ ε} := rfl
@[simp, grind =] theorem mem_strongBoundary_iff (A : BanachFunctionAlgebra X) (x₀ : X) :
    x₀ ∈ A.strongBoundary ↔ ∀ U ∈ 𝓝 x₀, ∀ ε > 0, ∃ f : A, A.toContinuousMap f x₀ = 1 ∧
      ‖A.toContinuousMap f‖ = 1 ∧ ∀ x ∉ U, ‖A.toContinuousMap f x‖ ≤ ε := Iff.rfl

/-- The set of **peaking functions** of `A` at `x₀`: elements `f : A` satisfying `f x₀ = 1` and
`f x ∈ B(0, 1) ∪ {1}` for every `x ∈ X`. -/
def peakingFunctionsAt (A : BanachFunctionAlgebra X) (x₀ : X) : Set A :=
  {f : A | A.toContinuousMap f x₀ = 1 ∧
    ∀ x : X, A.toContinuousMap f x ∈ Metric.ball (0 : ℂ) 1 ∪ {1}}
theorem peakingFunctionsAt_def (A : BanachFunctionAlgebra X) (x₀ : X) : A.peakingFunctionsAt x₀ =
    {f : A | A.toContinuousMap f x₀ = 1 ∧
      ∀ x : X, A.toContinuousMap f x ∈ Metric.ball (0 : ℂ) 1 ∪ {1}} := rfl
@[simp, grind =] theorem mem_peakingFunctionsAt_iff (A : BanachFunctionAlgebra X) (x₀ : X)
    (f : A) : f ∈ A.peakingFunctionsAt x₀ ↔
      A.toContinuousMap f x₀ = 1 ∧ ∀ x : X, A.toContinuousMap f x ∈ Metric.ball (0 : ℂ) 1 ∪ {1} :=
  Iff.rfl

/-- A point `x₀ ∈ X` is a **peak point** of `A` if there exists a peaking function `f` at `x₀`
whose modulus/value equals `1` only at `x₀`. -/
def isPeakPoint (A : BanachFunctionAlgebra X) (x₀ : X) : Prop :=
  ∃ f ∈ A.peakingFunctionsAt x₀, ∀ x : X, A.toContinuousMap f x = 1 → x = x₀
theorem isPeakPoint_def (A : BanachFunctionAlgebra X) (x₀ : X) : A.isPeakPoint x₀ ↔
    ∃ f ∈ A.peakingFunctionsAt x₀, ∀ x : X, A.toContinuousMap f x = 1 → x = x₀ := Iff.rfl
@[simp, grind =] theorem isPeakPoint_iff (A : BanachFunctionAlgebra X) (x₀ : X) :
    A.isPeakPoint x₀ ↔
      ∃ f ∈ A.peakingFunctionsAt x₀, ∀ x : X, A.toContinuousMap f x = 1 → x = x₀ := Iff.rfl

end Basic

section Helpers

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

private lemma openSegment_complex_eq_real {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x y : E) : openSegment ℂ x y = openSegment ℝ x y := by
  ext z; simp only [openSegment, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, b, ha, hb, hab, h⟩ ↦ ?_, fun ⟨a, b, ha, hb, hab, h⟩ ↦ ?_⟩
  · rw [Complex.lt_def] at ha hb
    have ha' : (a.re : ℂ) = a := Complex.ext rfl ha.2
    have hb' : (b.re : ℂ) = b := Complex.ext rfl hb.2
    refine ⟨a.re, b.re, by simpa using ha.1, by simpa using hb.1,
      by exact_mod_cast congrArg Complex.re hab, ?_⟩
    rw [← h, ← Complex.coe_smul, ← Complex.coe_smul, ha', hb']
  · refine ⟨(a : ℂ), (b : ℂ), Complex.lt_def.mpr ⟨ha, rfl⟩, Complex.lt_def.mpr ⟨hb, rfl⟩,
      by exact_mod_cast hab, by simpa [Complex.coe_smul] using h⟩

private lemma extremePoints_complex_eq_real {E : Type*} [AddCommGroup E] [Module ℂ E]
    (s : Set E) : Set.extremePoints ℂ s = Set.extremePoints ℝ s := by
  ext x; simp only [Set.extremePoints, Set.mem_ofPred_eq, openSegment_complex_eq_real]

private lemma convex_combination_re_eq_one {z₁ z₂ : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) (hsum : a * z₁.re + b * z₂.re = 1) :
    z₁.re = 1 ∧ z₂.re = 1 := by
  have h1 : z₁.re ≤ 1 := (Complex.re_le_norm z₁).trans hz₁
  have h2 : z₂.re ≤ 1 := (Complex.re_le_norm z₂).trans hz₂
  constructor <;> nlinarith

private lemma norm_le_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re = 1) : z = 1 := by
  have him0 : z.im = 0 := by
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him0

private lemma continuous_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    {g : X → E} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma state_nonneg_of_norm_le_one (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1)
    (hLnorm : ∀ h : C(X, ℝ), |L h| ≤ ‖h‖) {h : C(X, ℝ)} (hh : ∀ x : X, 0 ≤ h x) : 0 ≤ L h := by
  set M := ‖h‖
  have hbound : ‖M • (1 : C(X, ℝ)) - (2 : ℝ) • h‖ ≤ M := by
    refine (ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun x ↦ ?_
    have hx0 : 0 ≤ h x := hh x
    have hxM : h x ≤ M := (Real.le_norm_self (h x)).trans (ContinuousMap.norm_coe_le_norm h x)
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith
  have h1 : L (M • (1 : C(X, ℝ)) - (2 : ℝ) • h) ≤ M :=
    (le_abs_self _).trans ((hLnorm _).trans hbound)
  rw [map_sub, map_smul, map_smul, hL1, smul_eq_mul, smul_eq_mul, mul_one] at h1; linarith

private def reCLM : C(X, ℂ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp } 1 fun f ↦ by
    rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
      (Complex.abs_re_le_norm (f x)).trans (ContinuousMap.norm_coe_le_norm f x)

private def imCLM : C(X, ℂ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp } 1 fun f ↦ by
    rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
      (Complex.abs_im_le_norm (f x)).trans (ContinuousMap.norm_coe_le_norm f x)

private def ofRealCLM : C(X, ℝ) →L[ℝ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp } 1 fun f ↦ by
    rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
      simpa using ContinuousMap.norm_coe_le_norm f x

private lemma complex_state_im_ofReal_eq_zero (Φ : StrongDual ℂ C(X, ℂ))
    (hΦnorm : ‖Φ‖ ≤ 1) (hΦ1 : Φ 1 = 1) (h : C(X, ℝ)) : (Φ (ofRealCLM h)).im = 0 := by
  set z := Φ (ofRealCLM h)
  have hquad : ∀ t : ℝ, 2 * t * z.im + z.im ^ 2 ≤ ‖h‖ ^ 2 := fun t ↦ by
    have hnorm_fn : ‖ofRealCLM h + ((t : ℂ) * Complex.I) • (1 : C(X, ℂ))‖ ≤
        Real.sqrt (‖h‖ ^ 2 + t ^ 2) := by
      refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
      have hx := abs_le.mp (Real.norm_eq_abs (h x) ▸ ContinuousMap.norm_coe_le_norm h x)
      have hsq : ‖(ofRealCLM h + ((t : ℂ) * Complex.I) • (1 : C(X, ℂ))) x‖ ^ 2 ≤
          ‖h‖ ^ 2 + t ^ 2 := by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          ofRealCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousMap.coe_mk, smul_eq_mul, mul_one, Complex.sq_norm, Complex.normSq_apply,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        nlinarith [sq_nonneg (h x), sq_nonneg ‖h‖]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hval : Φ (ofRealCLM h + ((t : ℂ) * Complex.I) • (1 : C(X, ℂ))) =
        z + (t : ℂ) * Complex.I := by rw [map_add, map_smul, hΦ1, smul_eq_mul, mul_one]
    have hle : ‖z + (t : ℂ) * Complex.I‖ ≤ Real.sqrt (‖h‖ ^ 2 + t ^ 2) :=
      hval ▸ (Φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hΦnorm).trans hnorm_fn)
    have hsq2 : ‖z + (t : ℂ) * Complex.I‖ ^ 2 ≤ ‖h‖ ^ 2 + t ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
        (Real.sq_sqrt (by positivity : 0 ≤ ‖h‖ ^ 2 + t ^ 2)).le
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.add_im, Complex.mul_im] at hsq2
    nlinarith [sq_nonneg z.re]
  by_contra him; have hne : 2 * z.im ≠ 0 := mul_ne_zero two_ne_zero him
  have := hquad ((‖h‖ ^ 2 + 1) / (2 * z.im)); field_simp [hne] at this; nlinarith [sq_nonneg z.im]

end Helpers

section Boundary

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Every strong boundary point of a Banach function algebra belongs to its Choquet boundary. -/
theorem strongBoundary_subset_choquetBoundary (A : BanachFunctionAlgebra X) :
    A.strongBoundary ⊆ A.choquetBoundary := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  intro x₀ hx₀; rw [mem_choquetBoundary_iff, extremePoints_complex_eq_real, mem_extremePoints]
  refine ⟨A.evalDual_mem_closedBall x₀, fun φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_⟩
  simp only [openSegment, Set.mem_ofPred_eq] at hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hφ₁_norm : ‖φ₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hφ₁
  have hφ₂_norm : ‖φ₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hφ₂
  let oneA : A.carrier.toSubmodule := ⟨1, A.carrier.one_mem⟩
  have h1_norm : ‖oneA‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by
    change ‖(1 : ℂ)‖ ≤ 1; simp
  have hφ₁_1_le : ‖φ₁ oneA‖ ≤ 1 := (φ₁.le_opNorm oneA).trans
    ((mul_le_mul hφ₁_norm h1_norm (norm_nonneg _) zero_le_one).trans (by norm_num))
  have hφ₂_1_le : ‖φ₂ oneA‖ ≤ 1 := (φ₂.le_opNorm oneA).trans
    ((mul_le_mul hφ₂_norm h1_norm (norm_nonneg _) zero_le_one).trans (by norm_num))
  have hcomb1 : a * (φ₁ oneA).re + b * (φ₂ oneA).re = 1 := by
    have h := congrArg (fun φ : StrongDual ℂ A.carrier.toSubmodule ↦ (φ oneA).re) hcomb
    simpa [add_apply, smul_apply, oneA] using h
  obtain ⟨hφ₁_1_re, _⟩ := convex_combination_re_eq_one ha hb hab hφ₁_1_le hφ₂_1_le hcomb1
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq A.carrier.toSubmodule φ₁
  have hΦ_norm' : ‖Φ‖ ≤ 1 := hΦ_norm.le.trans hφ₁_norm
  have hΦ1 : Φ 1 = 1 := (hΦ_ext oneA).trans (norm_le_one_of_re_eq_one hφ₁_1_le hφ₁_1_re)
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ (Φ (ofRealCLM h)).re, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  have hL1 : L 1 = 1 := by
    have h1 : ofRealCLM 1 = (1 : C(X, ℂ)) := by ext x; simp [ofRealCLM]
    change (Φ (ofRealCLM 1)).re = 1; rw [h1, hΦ1]; simp
  have hLnorm : ∀ h : C(X, ℝ), |L h| ≤ ‖h‖ := fun h ↦ by
    refine (Complex.abs_re_le_norm _).trans ((Φ.le_opNorm _).trans ?_)
    have hof : ‖ofRealCLM h‖ ≤ ‖h‖ := (ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun x ↦ by
      simpa [ofRealCLM] using ContinuousMap.norm_coe_le_norm h x
    exact (mul_le_of_le_one_left (norm_nonneg _) hΦ_norm').trans hof
  obtain ⟨ν, hprob, _, hint⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    L (by rw [hL1]; exact zero_lt_one) fun h hh ↦
      state_nonneg_of_norm_le_one L hL1 hLnorm fun x ↦ hh x
  have hΦ_ofReal : ∀ h : C(X, ℝ), Φ (ofRealCLM h) = ((∫ x, h x ∂ν : ℝ) : ℂ) := fun h ↦
    Complex.ext (by rw [hint h, hL1, div_one]; rfl)
      (complex_state_im_ofReal_eq_zero Φ hΦ_norm' hΦ1 h)
  have hΦ_int : ∀ g : C(X, ℂ), Φ g = ∫ x, g x ∂ν := by
    intro g
    have hg_decomp : g = ofRealCLM (reCLM g) + Complex.I • ofRealCLM (imCLM g) := by
      ext x; simp [ofRealCLM, reCLM, imCLM, mul_comm Complex.I]
    have hg := continuous_integrable ν g.continuous
    have hre_int : (∫ x, (reCLM g) x ∂ν) = (∫ x, g x ∂ν).re := Complex.reCLM.integral_comp_comm hg
    have him_int : (∫ x, (imCLM g) x ∂ν) = (∫ x, g x ∂ν).im := Complex.imCLM.integral_comp_comm hg
    calc Φ g = Φ (ofRealCLM (reCLM g)) + Complex.I * Φ (ofRealCLM (imCLM g)) := by
          conv_lhs => rw [hg_decomp]
          rw [map_add, map_smul, smul_eq_mul]
      _ = ((∫ x, g x ∂ν).re : ℂ) + Complex.I * ((∫ x, g x ∂ν).im : ℂ) := by
          rw [hΦ_ofReal, hΦ_ofReal, hre_int, him_int]
      _ = ∫ x, g x ∂ν := by rw [mul_comm Complex.I]; exact Complex.re_add_im _
  have hφ₁_int : ∀ f : A.carrier.toSubmodule, φ₁ f = ∫ x, (f : C(X, ℂ)) x ∂ν := fun f ↦
    (hΦ_ext f).symm.trans (hΦ_int (f : C(X, ℂ)))
  have hsupp : ∀ U : Set X, IsOpen U → x₀ ∈ U → ν Uᶜ = 0 := by
    intro U hU hx₀U
    obtain ⟨f, hfx₀, hfnorm, hfU⟩ := hx₀ U (hU.mem_nhds hx₀U) (1 / 2) (by norm_num)
    let f' : A.carrier.toSubmodule := f.val
    have hf'_norm : ‖f'‖ ≤ 1 := by change ‖A.toContinuousMap f‖ ≤ 1; rw [hfnorm]
    have hfx₀' : (f' : C(X, ℂ)) x₀ = 1 := hfx₀
    have hcombf : a * (φ₁ f').re + b * (φ₂ f').re = 1 := by
      have h := congrArg (fun φ : StrongDual ℂ A.carrier.toSubmodule ↦ (φ f').re) hcomb
      change (a • φ₁ f' + b • φ₂ f').re = (A.evalDual x₀ f').re at h
      simpa [smul_eq_mul, evalDual_apply, f', hfx₀', Complex.one_re] using h
    obtain ⟨hφ₁_f_re, _⟩ := convex_combination_re_eq_one ha hb hab
      ((φ₁.le_opNorm f').trans
        ((mul_le_mul hφ₁_norm hf'_norm (norm_nonneg _) zero_le_one).trans (by norm_num)))
      ((φ₂.le_opNorm f').trans
        ((mul_le_mul hφ₂_norm hf'_norm (norm_nonneg _) zero_le_one).trans (by norm_num))) hcombf
    let h : C(X, ℝ) := ⟨fun x ↦ 1 - (A.toContinuousMap f x).re,
      continuous_const.sub (Complex.continuous_re.comp (A.toContinuousMap f).continuous)⟩
    have hh_nonneg : ∀ x : X, 0 ≤ h x := fun x ↦ by
      have hle : (A.toContinuousMap f x).re ≤ 1 := (Complex.re_le_norm _).trans
        ((ContinuousMap.norm_coe_le_norm (A.toContinuousMap f) x).trans (by rw [hfnorm]))
      change 0 ≤ 1 - (A.toContinuousMap f x).re; linarith
    have hint_zero : ∫ x, h x ∂ν = 0 := by
      have hf_int := continuous_integrable ν (A.toContinuousMap f).continuous
      have h2 : ∫ x, (A.toContinuousMap f x).re ∂ν = 1 := by
        have hre : ∫ x, ((f' : C(X, ℂ)) x).re ∂ν = (∫ x, (f' : C(X, ℂ)) x ∂ν).re :=
          Complex.reCLM.integral_comp_comm hf_int
        have hφ : (∫ x, (f' : C(X, ℂ)) x ∂ν).re = 1 := by
          rw [← congrArg Complex.re (hφ₁_int f'), hφ₁_f_re]
        exact hre.trans hφ
      have hsub : ∫ x, ((1 : ℝ) - (A.toContinuousMap f x).re) ∂ν =
          (∫ _ : X, (1 : ℝ) ∂ν) - ∫ x, (A.toContinuousMap f x).re ∂ν :=
        integral_sub (integrable_const (1 : ℝ))
          (continuous_integrable ν (Complex.continuous_re.comp (A.toContinuousMap f).continuous))
      change ∫ x, ((1 : ℝ) - (A.toContinuousMap f x).re) ∂ν = 0; rw [hsub, h2]; simp
    refine measure_mono_null (fun x hx ↦ ?_)
      ((integral_eq_zero_iff_of_nonneg hh_nonneg
        (continuous_integrable ν h.continuous)).mp hint_zero)
    have hxle : (A.toContinuousMap f x).re ≤ 1 / 2 := (Complex.re_le_norm _).trans (hfU x hx)
    change 1 - (A.toContinuousMap f x).re ≠ 0; linarith
  suffices hφ₁_eq : φ₁ = A.evalDual x₀ by
    refine ⟨hφ₁_eq, ?_⟩
    have h1 : a • A.evalDual x₀ + b • φ₂ = a • A.evalDual x₀ + b • A.evalDual x₀ := by
      rw [hφ₁_eq] at hcomb; rw [hcomb, ← add_smul, hab, one_smul]
    exact smul_right_injective _ hb.ne' (add_left_cancel h1)
  ext g
  simp only [evalDual_apply]
  suffices hdist : ∀ ε > 0, ‖φ₁ g - (g : C(X, ℂ)) x₀‖ ≤ ε by
    by_contra hne
    have hpos : 0 < ‖φ₁ g - (g : C(X, ℂ)) x₀‖ := norm_sub_pos_iff.mpr hne
    linarith [hdist (‖φ₁ g - (g : C(X, ℂ)) x₀‖ / 2) (by linarith)]
  intro ε hε
  let U : Set X := {x : X | ‖(g : C(X, ℂ)) x - (g : C(X, ℂ)) x₀‖ < ε}
  have hνUc : ν Uᶜ = 0 := hsupp U
    (isOpen_lt ((g : C(X, ℂ)).continuous.sub continuous_const).norm continuous_const)
    (by simp [U, hε])
  have hint_g := continuous_integrable ν (g : C(X, ℂ)).continuous
  have hdiff : φ₁ g - (g : C(X, ℂ)) x₀ = ∫ x, ((g : C(X, ℂ)) x - (g : C(X, ℂ)) x₀) ∂ν := by
    rw [hφ₁_int g, integral_sub hint_g (integrable_const _)]; simp
  rw [hdiff]
  have hae_le : ∀ᵐ x ∂ν, ‖(g : C(X, ℂ)) x - (g : C(X, ℂ)) x₀‖ ≤ ε := by
    rw [Filter.Eventually, mem_ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hνUc
    exact fun hlt : ‖(g : C(X, ℂ)) x - (g : C(X, ℂ)) x₀‖ < ε ↦ hx hlt.le
  calc ‖∫ x, ((g : C(X, ℂ)) x - (g : C(X, ℂ)) x₀) ∂ν‖
      ≤ ∫ x, ‖(g : C(X, ℂ)) x - (g : C(X, ℂ)) x₀‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, ε ∂ν :=
        integral_mono_ae (hint_g.sub (integrable_const _)).norm (integrable_const _) hae_le
    _ = ε := by simp

/-- Every peak point of a Banach function algebra is a strong boundary point. -/
theorem isPeakPoint_mem_strongBoundary (A : BanachFunctionAlgebra X) {x₀ : X}
    (hx₀ : A.isPeakPoint x₀) : x₀ ∈ A.strongBoundary := by
  obtain ⟨f, ⟨hfx₀, hfball⟩, hfuniq⟩ := hx₀
  have hfx₀' : (f.val : C(X, ℂ)) x₀ = 1 := hfx₀
  rw [mem_strongBoundary_iff]; intro U hU ε hε; obtain ⟨V, hVU, hVopen, hx₀V⟩ := mem_nhds_iff.mp hU
  have hfall : ∀ x : X, ‖A.toContinuousMap f x‖ ≤ 1 := fun x ↦ by
    rcases hfball x with hlt | heq
    · rw [Metric.mem_ball, dist_zero_right] at hlt; exact hlt.le
    · rw [mem_singleton_iff] at heq; rw [heq, norm_one]
  by_cases hVc : Vᶜ = ∅
  · refine ⟨f, hfx₀, le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr hfall) ?_,
      fun x hxU ↦ ?_⟩
    · calc (1 : ℝ) = ‖A.toContinuousMap f x₀‖ := by rw [hfx₀, norm_one]
        _ ≤ ‖A.toContinuousMap f‖ := ContinuousMap.norm_coe_le_norm _ x₀
    · have hxVc : x ∈ Vᶜ := fun hxV ↦ hxU (hVU hxV); rw [hVc] at hxVc; exact hxVc.elim
  · obtain ⟨x₁, hx₁Vc, hx₁max⟩ := (isClosed_compl_iff.mpr hVopen).isCompact.exists_isMaxOn
      (Set.nonempty_iff_ne_empty.mpr hVc) (A.toContinuousMap f).continuous.norm.continuousOn
    set r := ‖A.toContinuousMap f x₁‖
    have hr1 : r < 1 := by
      have hne : x₁ ≠ x₀ := fun h ↦ hx₁Vc (h ▸ hx₀V)
      rcases hfball x₁ with hlt | heq
      · simpa [r] using hlt
      · exfalso; rw [mem_singleton_iff] at heq; exact hne (hfuniq x₁ heq)
    obtain ⟨n, hrn⟩ : ∃ n : ℕ, r ^ n ≤ ε := by
      rcases eq_or_lt_of_le (norm_nonneg (A.toContinuousMap f x₁)) with hr_eq | hr_pos
      · exact ⟨1, by rw [show r = 0 from hr_eq.symm, zero_pow one_ne_zero]; exact hε.le⟩
      · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr1; exact ⟨k, hk.le⟩
    refine ⟨f ^ n, by simp [hfx₀'], le_antisymm
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
        simp only [map_pow, ContinuousMap.coe_pow, Pi.pow_apply, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hfall x)) ?_, fun x hxU ↦ ?_⟩
    · calc (1 : ℝ) = ‖A.toContinuousMap (f ^ n) x₀‖ := by simp [hfx₀']
        _ ≤ ‖A.toContinuousMap (f ^ n)‖ := ContinuousMap.norm_coe_le_norm _ x₀
    · simp only [map_pow, ContinuousMap.coe_pow, Pi.pow_apply, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hx₁max fun hxV ↦ hxU (hVU hxV)) n).trans hrn

/-- The Choquet boundary of a Banach function algebra coincides with the Choquet boundary of its
uniform closure. -/
theorem choquetBoundary_uniformClosure (A : BanachFunctionAlgebra X) :
    A.uniformClosure.choquetBoundary = A.choquetBoundary := by
  let E := A.carrier.toSubmodule; let Ebar := A.uniformClosure.carrier.toSubmodule
  let ι : E →ₗ[ℂ] Ebar :=
    { toFun := fun f ↦ ⟨f.1, Subalgebra.le_topologicalClosure A.carrier f.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hι_dense : DenseRange ι := by
    rw [denseRange_iff_closure_range]; ext ⟨g, hg⟩; simp only [mem_univ, iff_true]
    change g ∈ closure (A.carrier : Set C(X, ℂ)) at hg; rw [Metric.mem_closure_iff] at hg ⊢
    intro ε hε; obtain ⟨f, hfA, hdist⟩ := hg ε hε; exact ⟨ι ⟨f, hfA⟩, ⟨⟨f, hfA⟩, rfl⟩, hdist⟩
  let extFn : StrongDual ℂ E → StrongDual ℂ Ebar := fun φ ↦ φ.toLinearMap.extendOfNorm ι
  have hext_eq : ∀ (φ : StrongDual ℂ E) (f : E), extFn φ (ι f) = φ f := fun φ f ↦
    LinearMap.extendOfNorm_eq hι_dense ⟨‖φ‖, fun g ↦ φ.le_opNorm g⟩ f
  have hext_norm : ∀ φ : StrongDual ℂ E, ‖extFn φ‖ = ‖φ‖ := fun φ ↦
    le_antisymm (LinearMap.opNorm_extendOfNorm_le hι_dense (norm_nonneg φ) fun g ↦ φ.le_opNorm g)
      (ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg (extFn φ)) fun f ↦ by
        rw [← hext_eq φ f]; exact (extFn φ).le_opNorm (ι f))
  have h_dense_eq : ∀ (ψ₁ ψ₂ : StrongDual ℂ Ebar), (∀ f : E, ψ₁ (ι f) = ψ₂ (ι f)) → ψ₁ = ψ₂ :=
    fun ψ₁ ψ₂ h ↦ ContinuousLinearMap.ext fun y ↦
      hι_dense.induction_on y (isClosed_eq ψ₁.continuous ψ₂.continuous) h
  let Φ : StrongDual ℂ E ≃ₗᵢ[ℂ] StrongDual ℂ Ebar :=
    { toFun := extFn, invFun := fun ψ ↦ ψ.comp (ι.mkContinuous 1 fun f ↦ by rw [one_mul]; rfl),
      left_inv := fun φ ↦ by ext f; exact hext_eq φ f,
      right_inv := fun ψ ↦ h_dense_eq _ _ fun f ↦ hext_eq _ f,
      map_add' := fun φ₁ φ₂ ↦ h_dense_eq _ _ fun f ↦ by simp only [add_apply, hext_eq],
      map_smul' := fun c φ ↦ h_dense_eq _ _ fun f ↦ by
        simp only [smul_apply, hext_eq, RingHom.id_apply],
      norm_map' := hext_norm }
  have hΦ_eval : ∀ x : X, Φ (A.evalDual x) = A.uniformClosure.evalDual x := fun x ↦
    h_dense_eq _ _ fun f ↦ hext_eq (A.evalDual x) f
  have hball : Φ '' Metric.closedBall (0 : StrongDual ℂ E) 1 =
      Metric.closedBall (0 : StrongDual ℂ Ebar) 1 := by
    ext ψ; simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨φ, hφ, heq⟩ ↦ by rw [← heq, Φ.norm_map]; exact hφ,
      fun hψ ↦ ⟨Φ.symm ψ, by rwa [Φ.symm.norm_map], Φ.apply_symm_apply ψ⟩⟩
  ext x; simp only [mem_choquetBoundary_iff]
  rw [← hΦ_eval x, ← hball, ← image_extremePoints Φ]; exact Φ.injective.mem_set_image

end Boundary

section Browder

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private def weightedState [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] (w : C(X, ℝ))
    (hw : ∀ x : X, 0 ≤ w x) (ht : 0 < ∫ x, w x ∂ν) : StrongDual ℝ C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (∫ x, h x * w x ∂ν) / (∫ x, w x ∂ν)
      map_add' := fun h₁ h₂ ↦ by
        have hadd_int : ∫ x, (h₁ x * w x + h₂ x * w x) ∂ν =
            (∫ x, h₁ x * w x ∂ν) + ∫ x, h₂ x * w x ∂ν :=
          integral_add (continuous_integrable ν (h₁.continuous.mul w.continuous))
            (continuous_integrable ν (h₂.continuous.mul w.continuous))
        change (∫ x, (h₁ x + h₂ x) * w x ∂ν) / ∫ x, w x ∂ν =
          (∫ x, h₁ x * w x ∂ν) / ∫ x, w x ∂ν + (∫ x, h₂ x * w x ∂ν) / ∫ x, w x ∂ν
        simp only [add_mul]; rw [hadd_int, add_div]
      map_smul' := fun c h ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        rw [integral_const_mul, mul_div_assoc] } 1
    fun h ↦ by
      rw [one_mul]; change ‖(∫ x, h x * w x ∂ν) / ∫ x, w x ∂ν‖ ≤ ‖h‖
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        (continuous_integrable ν (h.continuous.mul w.continuous)).norm
        ((continuous_integrable ν w.continuous).const_mul ‖h‖) fun x ↦ ?_).trans
        (integral_const_mul _ _).le)
      change |h x * w x| ≤ ‖h‖ * w x; rw [abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm h x) (hw x)

private lemma arens_kelley_real (Λ : StrongDual ℝ C(X, ℝ))
    (hΛext : Λ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1))
    (hΛ1 : Λ 1 = 1) : ∃ y : X, ∀ h : C(X, ℝ), Λ h = h y := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have hΛnorm : ∀ h : C(X, ℝ), |Λ h| ≤ ‖h‖ := fun h ↦ by
    have h1 : ‖Λ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΛext.1
    rw [← Real.norm_eq_abs]; exact (Λ.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) h1)
  obtain ⟨ν, hprob, _, hint⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    Λ.toLinearMap (by change 0 < Λ 1; rw [hΛ1]; exact zero_lt_one)
    fun h hh ↦ state_nonneg_of_norm_le_one Λ.toLinearMap hΛ1 hΛnorm fun x ↦ hh x
  have hint' : ∀ h : C(X, ℝ), ∫ x, h x ∂ν = Λ h := fun h ↦ by
    have := hint h; change ∫ x, h x ∂ν = Λ h / Λ 1 at this; rw [this, hΛ1, div_one]
  have hvar : ∀ g : C(X, ℝ), (∀ x : X, 0 ≤ g x ∧ g x ≤ 1) → ∫ x, (g x - Λ g) ^ 2 ∂ν = 0 := by
    intro g hg; set t := Λ g; have ht_eq : ∫ x, g x ∂ν = t := hint' g
    have hint_g := continuous_integrable ν g.continuous
    have hint_1 : Integrable (fun _ : X ↦ (1 : ℝ)) ν := integrable_const (1 : ℝ)
    have ht0 : 0 ≤ t := state_nonneg_of_norm_le_one Λ.toLinearMap hΛ1 hΛnorm fun x ↦ (hg x).1
    have ht1 : t ≤ 1 := by
      have := state_nonneg_of_norm_le_one Λ.toLinearMap hΛ1 hΛnorm (h := 1 - g)
        fun x ↦ by simp [(hg x).2]
      change 0 ≤ Λ (1 - g) at this; rw [map_sub, hΛ1] at this; linarith
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · refine integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg
        (fun x ↦ (hg x).1) hint_g).mp (ht_eq.trans ht_zero.symm)).mono fun x hx ↦ ?_)
      simp [hx, ← ht_zero]
    · rcases eq_or_lt_of_le ht1 with ht_one | ht_lt_one
      · have hsub0 : ∫ x, ((1 : ℝ) - g x) ∂ν = 0 := by
          rw [integral_sub hint_1 hint_g, ht_eq, ht_one]; simp
        refine integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg
          (fun x ↦ sub_nonneg.mpr (hg x).2) (hint_1.sub hint_g)).mp hsub0).mono fun x hx ↦ ?_)
        have hgx1 : g x = 1 := (sub_eq_zero.mp hx).symm; simp [hgx1, ht_one]
      · have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt_one
        have ht1g : ∫ x, (1 - g) x ∂ν = 1 - t := by
          change ∫ x, ((1 : ℝ) - g x) ∂ν = 1 - t; rw [integral_sub hint_1 hint_g, ht_eq]; simp
        let Λ₁ := weightedState ν g (fun x ↦ (hg x).1) (ht_eq.symm ▸ ht_pos)
        let Λ₂ := weightedState ν (1 - g) (fun x ↦ sub_nonneg.mpr (hg x).2) (ht1g.symm ▸ h1mt)
        have hcomb : t • Λ₁ + (1 - t) • Λ₂ = Λ := by
          ext h
          have h1 : Λ₁ h = (∫ x, h x * g x ∂ν) / t := congrArg ((∫ x, h x * g x ∂ν) / ·) ht_eq
          have h2 : Λ₂ h = (∫ x, h x * (1 - g x) ∂ν) / (1 - t) := by
            have h2' : Λ₂ h = (∫ x, h x * (1 - g) x ∂ν) / ∫ x, (1 - g) x ∂ν := rfl
            rw [ht1g] at h2'; simpa [ContinuousMap.sub_apply, ContinuousMap.one_apply] using h2'
          have hadd_int : (∫ x, h x * g x ∂ν) + ∫ x, h x * (1 - g x) ∂ν =
              ∫ x, (h x * g x + h x * (1 - g x)) ∂ν :=
            (integral_add (continuous_integrable ν (h.continuous.mul g.continuous))
              (continuous_integrable ν (h.continuous.mul (continuous_const.sub g.continuous)))).symm
          simp only [add_apply, smul_apply, smul_eq_mul, h1, h2]
          rw [mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ h1mt.ne', hadd_int, ← hint' h]
          congr 1 with x; ring
        have hΛ₁_eq : Λ₁ = Λ := hΛext.2
          (by simp only [Metric.mem_closedBall, dist_zero_right]
              exact LinearMap.mkContinuous_norm_le _ zero_le_one _)
          (by simp only [Metric.mem_closedBall, dist_zero_right]
              exact LinearMap.mkContinuous_norm_le _ zero_le_one _)
          ⟨t, 1 - t, ht_pos, h1mt, add_sub_cancel t 1, hcomb⟩
        have hg2 : ∫ x, g x ^ 2 ∂ν = t ^ 2 := by
          have h := congrArg (fun φ : StrongDual ℝ C(X, ℝ) ↦ φ g) hΛ₁_eq
          change (∫ x, g x * g x ∂ν) / (∫ x, g x ∂ν) = t at h
          rw [ht_eq, div_eq_iff ht_pos.ne'] at h; simpa [sq] using h
        have hint_g2 : Integrable (fun x ↦ g x ^ 2) ν :=
          continuous_integrable ν (g.continuous.pow 2)
        have hexp : ∫ x, (g x - t) ^ 2 ∂ν = ∫ x, ((g x ^ 2 - 2 * t * g x) + t ^ 2) ∂ν := by
          congr 1 with x; ring
        have hlin1 : ∫ x, ((g x ^ 2 - 2 * t * g x) + t ^ 2) ∂ν =
            (∫ x, (g x ^ 2 - 2 * t * g x) ∂ν) + ∫ _ : X, t ^ 2 ∂ν :=
          integral_add (hint_g2.sub (hint_g.const_mul (2 * t))) (integrable_const _)
        have hlin2 : ∫ x, (g x ^ 2 - 2 * t * g x) ∂ν =
            (∫ x, g x ^ 2 ∂ν) - 2 * t * (∫ x, g x ∂ν) := by
          rw [integral_sub hint_g2 (hint_g.const_mul (2 * t)), integral_const_mul]
        rw [hexp, hlin1, hlin2, hg2, ht_eq]
        simp only [integral_const, probReal_univ, smul_eq_mul]; ring
  by_contra hno; push Not at hno; choose h_y hh_y using hno
  let U : X → Set X := fun y ↦ {x : X | h_y y x ≠ Λ (h_y y)}
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U fun y ↦
    (isOpen_ne.preimage (h_y y).continuous).mem_nhds (hh_y y).symm
  have hU_null : ∀ y : X, ν (U y) = 0 := by
    intro y; set c := ‖h_y y‖ + 1; have hc : 0 < c := by positivity
    let g : C(X, ℝ) := ⟨fun x ↦ (h_y y x + c) / (2 * c),
      ((h_y y).continuous.add continuous_const).div_const _⟩
    have hg_bounds : ∀ x : X, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦ by
      have hx := abs_le.mp (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (h_y y) x)
      exact ⟨div_nonneg (by linarith) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith)⟩
    have hΛg : Λ g = (Λ (h_y y) + c) / (2 * c) := by
      have hg_eq : g = (1 / (2 * c)) • (h_y y + c • (1 : C(X, ℝ))) := by
        ext x; dsimp [g]; field_simp [hc.ne']
      rw [hg_eq, map_smul, map_add, map_smul, hΛ1, smul_eq_mul, smul_eq_mul, mul_one]; ring
    refine measure_mono_null (fun x hx ↦ ?_) ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (continuous_integrable ν ((g.continuous.sub continuous_const).pow 2))).mp (hvar g hg_bounds))
    intro h0; have hxeq : g x = Λ g := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    change (h_y y x + c) / (2 * c) = _ at hxeq; rw [hΛg] at hxeq
    have h2c : 2 * c ≠ 0 := by positivity
    have hmul := congrArg (· * (2 * c)) hxeq
    rw [div_mul_cancel₀ _ h2c, div_mul_cancel₀ _ h2c] at hmul; exact hx (by linarith)
  have huniv : ν Set.univ = 0 := by
    rw [Set.top_eq_univ] at hs
    rw [← hs]; exact (measure_biUnion_null_iff s.countable_toSet).mpr fun y _ ↦ hU_null y
  simp at huniv

private def evalRealWeak (x : X) : WeakDual ℝ C(X, ℝ) :=
  WeakDual.toStrongDual.symm (LinearMap.mkContinuous
    { toFun := fun h ↦ h x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun h ↦ by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm h x)

private def representingSet (A : BanachFunctionAlgebra X) (x₀ : X) : Set (WeakDual ℝ C(X, ℝ)) :=
  {Λ : WeakDual ℝ C(X, ℝ) |
    WeakDual.toStrongDual Λ ∈ Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 ∧
    Λ 1 = 1 ∧ ∀ f : A, Λ (reCLM (A.toContinuousMap f)) = (A.toContinuousMap f x₀).re}

private noncomputable def restrictComplex (A : BanachFunctionAlgebra X)
    (μ : StrongDual ℝ C(X, ℝ)) (hμnorm : ‖μ‖ ≤ 1) (hμ1 : μ 1 = 1) :
    StrongDual ℂ A.carrier.toSubmodule :=
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let hμabs : ∀ h : C(X, ℝ), |μ h| ≤ ‖h‖ := fun h ↦ by
    rw [← Real.norm_eq_abs]
    exact (μ.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hμnorm)
  let hex := LinearMap.exists_isProbabilityMeasure_integral_eq_div μ.toLinearMap
    (by change 0 < μ 1; rw [hμ1]; exact zero_lt_one)
    fun h hh ↦ state_nonneg_of_norm_le_one μ.toLinearMap hμ1 hμabs fun x ↦ hh x
  let ν := Classical.choose hex
  have _ : IsProbabilityMeasure ν := (Classical.choose_spec hex).1
  have hint := (Classical.choose_spec hex).2.2
  LinearMap.mkContinuous
    { toFun := fun f ↦ (μ (reCLM f) : ℂ) + Complex.I * (μ (imCLM f) : ℂ)
      map_add' := fun f g ↦ by simp [map_add]; ring
      map_smul' := fun c f ↦ by
        have hre : reCLM (c • (f : C(X, ℂ))) = c.re • reCLM f - c.im • imCLM f := by
          ext x; change ((c • (f : C(X, ℂ))) x).re =
            c.re * ((f : C(X, ℂ)) x).re - c.im * ((f : C(X, ℂ)) x).im; simp
        have him : imCLM (c • (f : C(X, ℂ))) = c.re • imCLM f + c.im • reCLM f := by
          ext x; change ((c • (f : C(X, ℂ))) x).im =
            c.re * ((f : C(X, ℂ)) x).im + c.im * ((f : C(X, ℂ)) x).re; simp
        change (μ (reCLM (c • (f : C(X, ℂ)))) : ℂ) +
            Complex.I * (μ (imCLM (c • (f : C(X, ℂ)))) : ℂ) =
          c * ((μ (reCLM f) : ℂ) + Complex.I * (μ (imCLM f) : ℂ))
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        push_cast; conv_rhs => rw [← Complex.re_add_im c]
        calc (c.re : ℂ) * μ (reCLM f) - (c.im : ℂ) * μ (imCLM f) +
              Complex.I * ((c.re : ℂ) * μ (imCLM f) + (c.im : ℂ) * μ (reCLM f))
            = (c.re : ℂ) * μ (reCLM f) + Complex.I ^ 2 * ((c.im : ℂ) * μ (imCLM f)) +
              Complex.I * ((c.re : ℂ) * μ (imCLM f) + (c.im : ℂ) * μ (reCLM f)) := by
              rw [Complex.I_sq]; ring
          _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
              ((μ (reCLM f) : ℂ) + Complex.I * (μ (imCLM f) : ℂ)) := by ring } 1
    fun f ↦ by
      rw [one_mul]; change ‖(μ (reCLM f) : ℂ) + Complex.I * (μ (imCLM f) : ℂ)‖ ≤ ‖f‖
      have hint_f := continuous_integrable ν (f : C(X, ℂ)).continuous
      have h1 : μ (reCLM f) = (∫ x, (f : C(X, ℂ)) x ∂ν).re := by
        have h := hint (reCLM f); change ∫ x, ((f : C(X, ℂ)) x).re ∂ν = μ (reCLM f) / μ 1 at h
        rw [hμ1, div_one] at h; exact h.symm.trans (Complex.reCLM.integral_comp_comm hint_f)
      have h2 : μ (imCLM f) = (∫ x, (f : C(X, ℂ)) x ∂ν).im := by
        have h := hint (imCLM f); change ∫ x, ((f : C(X, ℂ)) x).im ∂ν = μ (imCLM f) / μ 1 at h
        rw [hμ1, div_one] at h; exact h.symm.trans (Complex.imCLM.integral_comp_comm hint_f)
      rw [h1, h2, mul_comm Complex.I, Complex.re_add_im]
      calc ‖∫ x, (f : C(X, ℂ)) x ∂ν‖
          ≤ ∫ x, ‖(f : C(X, ℂ)) x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, ‖f‖ ∂ν := integral_mono hint_f.norm (integrable_const _) fun x ↦
            ContinuousMap.norm_coe_le_norm (f : C(X, ℂ)) x
        _ = ‖f‖ := by simp

private lemma representingSet_eq_singleton (A : BanachFunctionAlgebra X) {x₀ : X}
    (hx₀ : x₀ ∈ A.choquetBoundary) : representingSet A x₀ = {evalRealWeak x₀} := by
  have _ : LocallyConvexSpace ℝ (WeakDual ℝ C(X, ℝ)) := WeakBilin.locallyConvexSpace
  have hx₀_mem : evalRealWeak x₀ ∈ representingSet A x₀ :=
    ⟨by simp only [Metric.mem_closedBall, dist_zero_right, evalRealWeak]
        exact LinearMap.mkContinuous_norm_le _ zero_le_one
          fun h ↦ by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm h x₀, rfl, fun _ ↦ rfl⟩
  have hconv : Convex ℝ (representingSet A x₀) := by
    rintro Λ₁ ⟨hb₁, h1₁, hf₁⟩ Λ₂ ⟨hb₂, h1₂, hf₂⟩ a b ha hb hab
    refine ⟨(convex_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1) hb₁ hb₂ ha hb hab, ?_, fun f ↦ ?_⟩
    · change a * Λ₁ 1 + b * Λ₂ 1 = 1; rw [h1₁, h1₂]; linarith
    · change a * Λ₁ (reCLM (A.toContinuousMap f)) + b * Λ₂ (reCLM (A.toContinuousMap f)) = _
      rw [hf₁ f, hf₂ f]; linear_combination ((A.toContinuousMap f x₀).re) * hab
  have hcomp : IsCompact (representingSet A x₀) := by
    have h1 : IsClosed {Λ : WeakDual ℝ C(X, ℝ) | Λ 1 = 1} :=
      isClosed_eq (WeakDual.eval_continuous 1) continuous_const
    have h2 : IsClosed {Λ : WeakDual ℝ C(X, ℝ) |
        ∀ f : A, Λ (reCLM (A.toContinuousMap f)) = (A.toContinuousMap f x₀).re} := by
      rw [show {Λ : WeakDual ℝ C(X, ℝ) |
          ∀ f : A, Λ (reCLM (A.toContinuousMap f)) = (A.toContinuousMap f x₀).re} =
          ⋂ f : A, {Λ : WeakDual ℝ C(X, ℝ) |
            Λ (reCLM (A.toContinuousMap f)) = (A.toContinuousMap f x₀).re} by ext; simp]
      exact isClosed_iInter fun f ↦ isClosed_eq (WeakDual.eval_continuous _) continuous_const
    exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
      ((WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).isClosed.inter (h1.inter h2))
      fun _ h ↦ h.1
  have hext_sub : (representingSet A x₀).extremePoints ℝ ⊆ {evalRealWeak x₀} := by
    rintro Λ ⟨⟨hΛball, hΛ1, hΛA⟩, hΛext⟩
    set Λ₀ : StrongDual ℝ C(X, ℝ) := WeakDual.toStrongDual Λ
    have hΛ₀_ext : Λ₀ ∈ (Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).extremePoints ℝ := by
      refine ⟨hΛball, fun Λ₁ hΛ₁ Λ₂ hΛ₂ hseg ↦ ?_⟩
      simp only [openSegment, Set.mem_ofPred_eq] at hseg
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hΛ₁_norm : ‖Λ₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΛ₁
      have hΛ₂_norm : ‖Λ₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΛ₂
      have h1_norm : ‖(1 : C(X, ℝ))‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
      have h1_le : ∀ Λ' : StrongDual ℝ C(X, ℝ), ‖Λ'‖ ≤ 1 → Λ' 1 ≤ 1 := fun Λ' hΛ' ↦
        (Real.le_norm_self _).trans ((Λ'.le_opNorm 1).trans
          ((mul_le_mul hΛ' h1_norm (norm_nonneg _) zero_le_one).trans (by norm_num)))
      have h1_le1 := h1_le Λ₁ hΛ₁_norm; have h1_le2 := h1_le Λ₂ hΛ₂_norm
      have hcomb1 : a * Λ₁ 1 + b * Λ₂ 1 = 1 :=
        (congrArg (fun φ : StrongDual ℝ C(X, ℝ) ↦ φ 1) hcomb).trans hΛ1
      have hΛ₁_1 : Λ₁ 1 = 1 := by nlinarith
      have hΛ₂_1 : Λ₂ 1 = 1 := by nlinarith
      let ψ₁ := restrictComplex A Λ₁ hΛ₁_norm hΛ₁_1
      let ψ₂ := restrictComplex A Λ₂ hΛ₂_norm hΛ₂_1
      have hψ_ball : ∀ (Λ' : StrongDual ℝ C(X, ℝ)) (hn : ‖Λ'‖ ≤ 1) (h1 : Λ' 1 = 1),
          restrictComplex A Λ' hn h1 ∈
            Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1 := fun _ _ _ ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right, restrictComplex]
        exact LinearMap.mkContinuous_norm_le _ zero_le_one _
      have hψ_comb : a • ψ₁ + b • ψ₂ = A.evalDual x₀ := by
        ext f; have hA_re := hΛA ⟨⟨f.1, f.2⟩⟩; simp only [toContinuousMap_mk] at hA_re
        have hre_f : a * Λ₁ (reCLM f) + b * Λ₂ (reCLM f) = ((f : C(X, ℂ)) x₀).re :=
          (congrArg (fun φ : StrongDual ℝ C(X, ℝ) ↦ φ (reCLM f)) hcomb).trans hA_re
        have him_f : a * Λ₁ (imCLM f) + b * Λ₂ (imCLM f) = ((f : C(X, ℂ)) x₀).im := by
          have him_eq : imCLM f = reCLM (-Complex.I • (f : C(X, ℂ))) := by
            ext x; change ((f : C(X, ℂ)) x).im = ((-Complex.I • (f : C(X, ℂ))) x).re; simp
          have h := congrArg (fun φ : StrongDual ℝ C(X, ℝ) ↦
            φ (reCLM (-Complex.I • (f : C(X, ℂ))))) hcomb
          have hA_im := hΛA (-Complex.I • ⟨⟨f.1, f.2⟩⟩)
          simp only [add_apply, smul_apply, Λ₀, WeakDual.toStrongDual_apply, toContinuousMap_apply,
            val_smul, SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul, neg_mul,
            Complex.I_mul, Complex.neg_re, neg_neg] at h hA_im
          rw [him_eq]; linarith
        apply Complex.ext
        · dsimp [ψ₁, ψ₂]; simp [add_apply, smul_apply, restrictComplex, hre_f]
        · dsimp [ψ₁, ψ₂]; simp [add_apply, smul_apply, restrictComplex, him_f]
      have hx₀_real : A.evalDual x₀ ∈
          (Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1).extremePoints ℝ := by
        rw [← extremePoints_complex_eq_real]; exact hx₀
      have hψ₁_eq : ψ₁ = A.evalDual x₀ := hx₀_real.2
        (hψ_ball Λ₁ hΛ₁_norm hΛ₁_1) (hψ_ball Λ₂ hΛ₂_norm hΛ₂_1) ⟨a, b, ha, hb, hab, hψ_comb⟩
      have hΛ_in : ∀ {Λ' : StrongDual ℝ C(X, ℝ)} (hn : ‖Λ'‖ ≤ 1) (h1 : Λ' 1 = 1),
          restrictComplex A Λ' hn h1 = A.evalDual x₀ →
          WeakDual.toStrongDual.symm Λ' ∈ representingSet A x₀ := fun hn h1 hψeq ↦
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn, h1, fun f ↦ by
          simpa [restrictComplex] using
            congrArg (fun φ : StrongDual ℂ A.carrier.toSubmodule ↦ (φ f.val).re) hψeq⟩
      have heq := hΛext (hΛ_in hΛ₁_norm hΛ₁_1 hψ₁_eq) (hΛ_in hΛ₂_norm hΛ₂_1 (by
        have : b • ψ₂ = b • A.evalDual x₀ := by
          have h := hψ_comb; rw [hψ₁_eq] at h
          exact add_left_cancel (h.trans (by rw [← add_smul, hab, one_smul]))
        exact smul_right_injective _ hb.ne' this))
        ⟨a, b, ha, hb, hab, WeakDual.toStrongDual.injective (by simpa [Λ₀] using hcomb)⟩
      exact WeakDual.toStrongDual.symm.injective heq
    obtain ⟨y, hy⟩ := arens_kelley_real Λ₀ hΛ₀_ext hΛ1
    have hy_eq : y = x₀ := by
      by_contra hne
      obtain ⟨f, hfA, hfne⟩ := A.separatesPoints y x₀ hne
      have hre : (f y).re = (f x₀).re := by
        have hA_re := hΛA ⟨⟨f, hfA⟩⟩; simp only [toContinuousMap_mk, reCLM] at hA_re
        simpa [Λ₀, reCLM] using (hy (reCLM f)).symm.trans hA_re
      have him : (f y).im = (f x₀).im := by
        have h1 : Λ (reCLM (-Complex.I • f)) = (-Complex.I * f y).re := by
          simpa [Λ₀, reCLM] using hy (reCLM (-Complex.I • f))
        have h2 : Λ (reCLM (-Complex.I • f)) = (-Complex.I * f x₀).re := by
          have hA_im := hΛA (-Complex.I • ⟨⟨f, hfA⟩⟩)
          simp only [toContinuousMap_apply, val_smul, SetLike.val_smul, reCLM] at hA_im
          simpa [reCLM] using hA_im
        have h3 : (-Complex.I * f y).re = (f y).im := by simp
        have h4 : (-Complex.I * f x₀).re = (f x₀).im := by simp
        linarith
      exact hfne (Complex.ext hre him)
    subst hy_eq; rw [mem_singleton_iff]; exact DFunLike.ext _ _ fun h ↦ hy h
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx₀_mem)
  rw [← closure_convexHull_extremePoints hcomp hconv]
  exact closure_minimal (convexHull_min hext_sub (convex_singleton _)) isClosed_singleton

private lemma exists_re_lt_half_and_lt_neg (A : BanachFunctionAlgebra X) {x₀ : X}
    (hx₀ : x₀ ∈ A.choquetBoundary) {W : Set X} (hWopen : IsOpen W) (hx₀W : x₀ ∈ W)
    {R : ℝ} (hR : 0 < R) :
    ∃ f : A, A.toContinuousMap f x₀ = 0 ∧
      (∀ x : X, (A.toContinuousMap f x).re < 1 / 2) ∧
      (∀ x ∈ Wᶜ, (A.toContinuousMap f x).re < -R) := by
  let ReA : Submodule ℝ C(X, ℝ) :=
    LinearMap.range (reCLM.toLinearMap.comp
      ((Subalgebra.toSubmodule A.carrier).restrictScalars ℝ).subtype)
  let upperSet (h : C(X, ℝ)) : Set ℝ := {r : ℝ | ∃ v ∈ ReA, h ≤ v ∧ v x₀ = r}
  have hupper_norm : ∀ h : C(X, ℝ), ‖h‖ ∈ upperSet h := fun h ↦
    ⟨reCLM (A.toContinuousMap ((‖h‖ : ℂ) • (1 : A))), ⟨((‖h‖ : ℂ) • (1 : A)).val, rfl⟩,
      fun x ↦ by
        simpa [reCLM] using (Real.le_norm_self (h x)).trans (ContinuousMap.norm_coe_le_norm h x),
      by simp [reCLM]⟩
  have hupper_ne : ∀ h : C(X, ℝ), (upperSet h).Nonempty := fun h ↦ ⟨‖h‖, hupper_norm h⟩
  have hupper_bdd : ∀ h : C(X, ℝ), BddBelow (upperSet h) := fun h ↦
    ⟨h x₀, by rintro r ⟨v, _, hle, rfl⟩; exact hle x₀⟩
  let p : C(X, ℝ) → ℝ := fun h ↦ sInf (upperSet h)
  have hp_le_norm : ∀ h : C(X, ℝ), p h ≤ ‖h‖ := fun h ↦ csInf_le (hupper_bdd h) (hupper_norm h)
  have hp_reA : ∀ v ∈ ReA, p v ≤ v x₀ := fun v hv ↦ csInf_le (hupper_bdd v) ⟨v, hv, le_rfl, rfl⟩
  have hp_hom : ∀ (c : ℝ), 0 < c → ∀ h : C(X, ℝ), p (c • h) = c * p h := by
    intro c hc h; refine le_antisymm ?_ ?_
    · refine (div_le_iff₀' hc).mp (le_csInf (hupper_ne h) fun r ⟨v, hv, hle, hr⟩ ↦ ?_)
      rw [← hr, div_le_iff₀' hc]
      exact csInf_le (hupper_bdd (c • h)) ⟨c • v, ReA.smul_mem c hv,
        fun x ↦ mul_le_mul_of_nonneg_left (hle x) hc.le, by simp⟩
    · refine le_csInf (hupper_ne (c • h)) fun r ⟨v, hv, hle, hr⟩ ↦ ?_
      have hle' : h ≤ c⁻¹ • v := fun x ↦ by
        simpa [hc.ne'] using mul_le_mul_of_nonneg_left (hle x) (inv_nonneg.mpr hc.le)
      have hmem' : c⁻¹ * r ∈ upperSet h := ⟨c⁻¹ • v, ReA.smul_mem c⁻¹ hv, hle', by simp [hr]⟩
      calc c * p h ≤ c * (c⁻¹ * r) :=
            mul_le_mul_of_nonneg_left (csInf_le (hupper_bdd h) hmem') hc.le
        _ = r := by field_simp [hc.ne']
  have hp_add : ∀ h₁ h₂ : C(X, ℝ), p (h₁ + h₂) ≤ p h₁ + p h₂ := by
    intro h₁ h₂; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨v₁, hv₁, hle₁, rfl⟩, hr₁⟩ :=
      exists_lt_of_csInf_lt (hupper_ne h₁) (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨_, ⟨v₂, hv₂, hle₂, rfl⟩, hr₂⟩ :=
      exists_lt_of_csInf_lt (hupper_ne h₂) (lt_add_of_pos_right _ (half_pos hε))
    have h12 : p (h₁ + h₂) ≤ (v₁ + v₂) x₀ := csInf_le (hupper_bdd (h₁ + h₂))
      ⟨v₁ + v₂, ReA.add_mem hv₁ hv₂, fun x ↦ add_le_add (hle₁ x) (hle₂ x), rfl⟩
    simp only [ContinuousMap.add_apply] at h12; linarith
  have hp0 : p 0 = 0 := le_antisymm (by simpa using hp_le_norm 0)
    (le_csInf (hupper_ne 0) fun r ⟨v, _, hv, hr⟩ ↦ hr ▸ hv x₀)
  have hp_eq_eval : ∀ h : C(X, ℝ), p h = h x₀ := by
    intro h; by_cases hh0 : h = 0
    · simp [hh0, hp0]
    let e := LinearEquiv.toSpanNonzeroSingleton ℝ C(X, ℝ) h hh0
    let f₀ : (Submodule.span ℝ ({h} : Set C(X, ℝ))) →ₗ[ℝ] ℝ :=
      (LinearMap.toSpanSingleton ℝ ℝ (p h)).comp e.symm.toLinearMap
    have hf₀_le : ∀ y : Submodule.span ℝ ({h} : Set C(X, ℝ)), f₀ y ≤ p (y : C(X, ℝ)) := by
      intro y; obtain ⟨c, rfl⟩ := e.surjective y
      have hy_val : ((e c : Submodule.span ℝ ({h} : Set C(X, ℝ))) : C(X, ℝ)) = c • h := rfl
      rw [hy_val, show f₀ (e c) = c * p h by simp [f₀]]
      rcases lt_trichotomy c 0 with hneg | rfl | hpos
      · have h0 : p 0 ≤ p (c • h) + p ((-c) • h) := by
          rw [show (0 : C(X, ℝ)) = c • h + (-c) • h by rw [← add_smul, add_neg_cancel, zero_smul]]
          exact hp_add _ _
        rw [hp0, hp_hom (-c) (neg_pos.mpr hneg)] at h0; linarith
      · simp [hp0]
      · rw [hp_hom c hpos]
    obtain ⟨Λ, hΛ_ext, hΛ_le⟩ :=
      exists_extension_of_le_sublinear ⟨Submodule.span ℝ {h}, f₀⟩ p hp_hom hp_add hf₀_le
    have hΛ_abs : ∀ g : C(X, ℝ), |Λ g| ≤ ‖g‖ := fun g ↦ by
      rw [abs_le]; have hneg := (hΛ_le (-g)).trans (hp_le_norm (-g)); rw [map_neg, norm_neg] at hneg
      exact ⟨by linarith, (hΛ_le g).trans (hp_le_norm g)⟩
    have hΛ_reA : ∀ v ∈ ReA, Λ v = v x₀ := fun v hv ↦ by
      have hneg := (hΛ_le (-v)).trans (hp_reA (-v) (ReA.neg_mem hv))
      simp only [map_neg, ContinuousMap.neg_apply] at hneg
      exact le_antisymm ((hΛ_le v).trans (hp_reA v hv)) (by linarith)
    let Λ_clm : StrongDual ℝ C(X, ℝ) := LinearMap.mkContinuous Λ 1 fun g ↦ by
      rw [one_mul, Real.norm_eq_abs]; exact hΛ_abs g
    have h1_mem : (1 : C(X, ℝ)) ∈ ReA :=
      ⟨⟨(1 : C(X, ℂ)), A.carrier.one_mem⟩, by ext x; simp [reCLM]⟩
    have hΛ_in : WeakDual.toStrongDual.symm Λ_clm ∈ representingSet A x₀ :=
      ⟨by simp only [Metric.mem_closedBall, dist_zero_right]
          exact LinearMap.mkContinuous_norm_le _ zero_le_one
            fun g ↦ by rw [one_mul, Real.norm_eq_abs]; exact hΛ_abs g,
        (hΛ_reA 1 h1_mem).trans rfl, fun f ↦ hΛ_reA _ ⟨f.val, rfl⟩⟩
    rw [representingSet_eq_singleton A hx₀, mem_singleton_iff] at hΛ_in
    have h1 : e.symm ⟨h, Submodule.mem_span_singleton_self h⟩ = 1 :=
      (LinearEquiv.symm_apply_eq e).mpr (by ext; simp [e])
    have hΛh : Λ h = p h := by simpa [f₀, h1] using hΛ_ext ⟨h, Submodule.mem_span_singleton_self h⟩
    simpa [Λ_clm, evalRealWeak, hΛh] using congrArg (fun μ : WeakDual ℝ C(X, ℝ) ↦ μ h) hΛ_in
  obtain ⟨φ, hφ0, hφ1, hφrange⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton (isClosed_compl_iff.mpr hWopen) (disjoint_singleton_left.mpr fun h ↦ h hx₀W)
  let h : C(X, ℝ) := (R + 1) • φ
  have hph : p h = 0 := by rw [hp_eq_eval h]; simp [h, hφ0 rfl]
  obtain ⟨_, ⟨_, ⟨f₀_sub, rfl⟩, hle, rfl⟩, hrlt⟩ :=
    exists_lt_of_csInf_lt (hupper_ne h) (by rw [hph]; norm_num : p h < 1 / 2)
  let f₀ : A := ⟨f₀_sub⟩; change (A.toContinuousMap f₀ x₀).re < 1 / 2 at hrlt
  have hre_eq : ∀ y : X, (A.toContinuousMap ((A.toContinuousMap f₀ x₀) • (1 : A) - f₀) y).re =
      (A.toContinuousMap f₀ x₀).re - (A.toContinuousMap f₀ y).re := fun y ↦ by simp [Complex.sub_re]
  refine ⟨(A.toContinuousMap f₀ x₀) • (1 : A) - f₀, by simp, fun x ↦ ?_, fun x hxWc ↦ ?_⟩
  · have hlex : h x ≤ (A.toContinuousMap f₀ x).re := hle x; change (R + 1) * φ x ≤ _ at hlex
    have hhx : 0 ≤ (R + 1) * φ x := mul_nonneg (by linarith) (hφrange x).1
    rw [hre_eq]; linarith
  · have hlex : h x ≤ (A.toContinuousMap f₀ x).re := hle x
    change (R + 1) * φ x ≤ _ at hlex; rw [hφ1 hxWc] at hlex
    change (R + 1) * 1 ≤ _ at hlex; rw [hre_eq]; linarith

/-- **Browder's Theorem 2.3.4**: for a uniform algebra on a compact Hausdorff space, the strong
boundary coincides with the Choquet boundary. -/
theorem IsUniformAlgebra.strongBoundary_eq_choquetBoundary
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    A.strongBoundary = A.choquetBoundary := by
  have _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  refine Subset.antisymm A.strongBoundary_subset_choquetBoundary fun x₀ hx₀ ↦ ?_
  rw [mem_strongBoundary_iff]; intro U hU ε hε; obtain ⟨V, hVU, hVopen, hx₀V⟩ := mem_nhds_iff.mp hU
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1; linarith
  have hstep : ∀ (W : Set X), IsOpen W → x₀ ∈ W → ∀ η > 0,
      ∃ g : A, A.toContinuousMap g x₀ = 1 ∧
        (∀ x : X, ‖A.toContinuousMap g x‖ ≤ 2) ∧ (∀ x ∉ W, ‖A.toContinuousMap g x‖ ≤ η) := by
    intro W hWopen hx₀W η hη; set R := max 1 (-Real.log η)
    obtain ⟨f, hfx₀, hflt, hfW⟩ :=
      exists_re_lt_half_and_lt_neg A hx₀ hWopen hx₀W (by positivity : 0 < R)
    have htoMap_cont : Continuous A.toContinuousMap := AddMonoidHomClass.continuous_of_bound
      A.toContinuousMap 1 fun y ↦ by rw [one_mul]; exact A.supNorm_le_norm y
    have hexp_apply : ∀ x : X, A.toContinuousMap (NormedSpace.exp f) x =
        Complex.exp (A.toContinuousMap f x) := fun x ↦
      ((congrArg (fun F : C(X, ℂ) ↦ F x)
          (NormedSpace.map_exp A.toContinuousMap htoMap_cont f)).trans
        (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (continuous_eval_const x)
          (A.toContinuousMap f))).trans (congrFun Complex.exp_eq_exp_ℂ.symm _)
    refine ⟨NormedSpace.exp f, by rw [hexp_apply x₀, hfx₀, Complex.exp_zero], fun x ↦ ?_,
      fun x hxW ↦ ?_⟩
    · rw [hexp_apply x, Complex.norm_exp]; exact (Real.exp_le_exp.mpr (hflt x).le).trans hexp_half
    · rw [hexp_apply x, Complex.norm_exp]
      have hle : (A.toContinuousMap f x).re ≤ Real.log η := by
        have hR2 : -Real.log η ≤ R := le_max_right _ _; linarith [hfW x hxW]
      exact (Real.exp_le_exp.mpr hle).trans (Real.exp_log hη).le
  let η₀ := min (1 / 4 : ℝ) ε; have hη₀ : 0 < η₀ := lt_min (by norm_num) hε
  obtain ⟨W, g, hW0, hW_succ, hg_x₀, hg_le2, hg_out⟩ :
      ∃ (W : ℕ → Set X) (g : ℕ → A), W 0 = V ∧
        (∀ m : ℕ, W (m + 1) = W m ∩ ⋂ k : Fin (m + 1),
          {x : X | ‖A.toContinuousMap (g k.1) x‖ < 1 + (1 / 12 : ℝ) * (2 / 3 : ℝ) ^ m}) ∧
        (∀ n : ℕ, A.toContinuousMap (g n) x₀ = 1) ∧
        (∀ (n : ℕ) (x : X), ‖A.toContinuousMap (g n) x‖ ≤ 2) ∧
        (∀ (n : ℕ) {x : X}, x ∉ W n → ‖A.toContinuousMap (g n) x‖ ≤ η₀) := by
    let State := {p : Set X × A // IsOpen p.1 ∧ x₀ ∈ p.1 ∧ A.toContinuousMap p.2 x₀ = 1 ∧
      (∀ x : X, ‖A.toContinuousMap p.2 x‖ ≤ 2) ∧ (∀ x ∉ p.1, ‖A.toContinuousMap p.2 x‖ ≤ η₀)}
    let seq : ℕ → State := WellFounded.fix wellFounded_lt fun n ih ↦ match n with
      | 0 => let spec := Classical.choose_spec (hstep V hVopen hx₀V η₀ hη₀)
        ⟨⟨V, Classical.choose (hstep V hVopen hx₀V η₀ hη₀)⟩, hVopen, hx₀V, spec⟩
      | m + 1 => let prev := ih m (Nat.lt_succ_self m)
        let Wnext := prev.1.1 ∩ ⋂ k : Fin (m + 1),
          {x : X | ‖A.toContinuousMap (ih k.1 k.2).1.2 x‖ < 1 + (1 / 12 : ℝ) * (2 / 3 : ℝ) ^ m}
        have hWnext_open : IsOpen Wnext := prev.2.1.inter (isOpen_iInter_of_finite fun k ↦
          isOpen_lt (A.toContinuousMap (ih k.1 k.2).1.2).continuous.norm continuous_const)
        have hx₀_Wnext : x₀ ∈ Wnext := mem_inter prev.2.2.1 (mem_iInter.mpr fun k ↦ by
          simp only [Set.mem_ofPred_eq, (ih k.1 k.2).2.2.2.1, norm_one, lt_add_iff_pos_right]
          positivity)
        let spec := Classical.choose_spec (hstep Wnext hWnext_open hx₀_Wnext η₀ hη₀)
        ⟨⟨Wnext, Classical.choose (hstep Wnext hWnext_open hx₀_Wnext η₀ hη₀)⟩,
          hWnext_open, hx₀_Wnext, spec⟩
    refine ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).1.2, by dsimp [seq]; rw [WellFounded.fix_eq],
      fun m ↦ by dsimp [seq]; rw [WellFounded.fix_eq], fun n ↦ (seq n).2.2.2.1,
      fun n ↦ (seq n).2.2.2.2.1, fun n _ hx ↦ (seq n).2.2.2.2.2 _ hx⟩
  have hW_anti : Antitone W := antitone_nat_of_succ_le fun m ↦ by
    rw [hW_succ]; exact inter_subset_left
  have hW_mem : ∀ {m k : ℕ} {x : X}, k ≤ m → x ∈ W (m + 1) →
      ‖A.toContinuousMap (g k) x‖ < 1 + (1 / 12 : ℝ) * (2 / 3 : ℝ) ^ m := by
    intro m k x hkm hx; rw [hW_succ] at hx; exact mem_iInter.mp hx.2 ⟨k, Nat.lt_succ_of_le hkm⟩
  let c : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by dsimp [c]; positivity
  have hc_summable : Summable c :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3 : ℝ)
  have hc_tsum : ∑' n : ℕ, c n = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hsum_h : Summable fun n : ℕ ↦ (c n : ℂ) • g n := by
    refine Summable.of_norm_bounded (hc_summable.mul_right 2) fun n ↦ ?_
    rw [hA, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
    exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ zero_le_two).mpr (hg_le2 n))
      (hc_pos n).le
  let h : A := ∑' n : ℕ, (c n : ℂ) • g n
  have heval_cont : ∀ x : X, Continuous (A.evalAlgHom x) := fun x ↦
    AddMonoidHomClass.continuous_of_bound (A.evalAlgHom x) 1 fun y ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm (A.toContinuousMap y) x).trans (A.supNorm_le_norm y)
  have hh_apply : ∀ x : X,
      A.toContinuousMap h x = ∑' n : ℕ, (c n : ℂ) * A.toContinuousMap (g n) x := fun x ↦ by
    have htsum := (hsum_h.hasSum.map (A.evalAlgHom x) (heval_cont x)).tsum_eq
    simpa [h, evalAlgHom_apply] using htsum.symm
  have hh_x₀ : A.toContinuousMap h x₀ = 1 := by
    rw [hh_apply x₀]; simp only [hg_x₀, mul_one, ← Complex.ofReal_tsum, hc_tsum, Complex.ofReal_one]
  have hnorm_sum : ∀ x : X, Summable fun n : ℕ ↦ ‖(c n : ℂ) * A.toContinuousMap (g n) x‖ :=
    fun x ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hc_summable.mul_right 2)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
      exact mul_le_mul_of_nonneg_left (hg_le2 n x) (hc_pos n).le
  have hh_le_one : ∀ x : X, ‖A.toContinuousMap h x‖ ≤ 1 := by
    intro x; rw [hh_apply x]; refine (norm_tsum_le_tsum_norm (hnorm_sum x)).trans ?_
    by_cases hall : ∀ n : ℕ, x ∈ W n
    · have hle_c : ∀ n : ℕ, ‖(c n : ℂ) * A.toContinuousMap (g n) x‖ ≤ c n := fun n ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
        suffices hgn1 : ‖A.toContinuousMap (g n) x‖ ≤ 1 by
          simpa using mul_le_mul_of_nonneg_left hgn1 (hc_pos n).le
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (mul_pos (by norm_num : (0 : ℝ) < 12) hδ)
          (by norm_num : (2 / 3 : ℝ) < 1)
        have hmem := hW_mem (Nat.le_add_right n k) (hall (n + k + 1))
        have hpow : (2 / 3 : ℝ) ^ (n + k) ≤ (2 / 3 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k n)
        linarith
      exact ((hnorm_sum x).tsum_le_tsum hle_c hc_summable).trans hc_tsum.le
    · classical
      have hex : ∃ n : ℕ, x ∉ W n := not_forall.mp hall
      have hN_not : x ∉ W (Nat.find hex) := Nat.find_spec hex
      rcases hN : Nat.find hex with _ | m
      · have h0_not : x ∉ W 0 := hN ▸ hN_not
        have hle_c : ∀ n : ℕ, ‖(c n : ℂ) * A.toContinuousMap (g n) x‖ ≤ c n * (1 / 4) := fun n ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
          exact mul_le_mul_of_nonneg_left
            ((hg_out n fun hmem ↦ h0_not (hW_anti (Nat.zero_le n) hmem)).trans (min_le_left _ _))
            (hc_pos n).le
        calc ∑' n : ℕ, ‖(c n : ℂ) * A.toContinuousMap (g n) x‖
            ≤ ∑' n : ℕ, c n * (1 / 4) := (hnorm_sum x).tsum_le_tsum hle_c (hc_summable.mul_right _)
          _ = (∑' n : ℕ, c n) * (1 / 4) := tsum_mul_right
          _ ≤ 1 := by rw [hc_tsum]; norm_num
      · have hm1_not : x ∉ W (m + 1) := hN ▸ hN_not
        have hm_in : x ∈ W m := by
          by_contra hnot; exact Nat.find_min hex (hN ▸ Nat.lt_succ_self m) hnot
        rw [← (hnorm_sum x).sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ]
        have hpart1 : ∑ k ∈ Finset.range m, ‖(c k : ℂ) * A.toContinuousMap (g k) x‖ ≤
            (1 - (2 / 3 : ℝ) ^ m) * (1 + (1 / 8 : ℝ) * (2 / 3 : ℝ) ^ m) := by
          have hterm : ∀ k ∈ Finset.range m,
              ‖(c k : ℂ) * A.toContinuousMap (g k) x‖ ≤
                c k * (1 + (1 / 8 : ℝ) * (2 / 3 : ℝ) ^ m) := fun k hk ↦ by
            rw [Finset.mem_range] at hk
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le]
            have hlt := hW_mem (Nat.lt_succ_iff.mp hk) hm_in
            have hpow : (1 / 12 : ℝ) * (2 / 3 : ℝ) ^ m' = (1 / 8 : ℝ) * (2 / 3 : ℝ) ^ m'.succ := by
              rw [pow_succ]; ring
            exact mul_le_mul_of_nonneg_left (by linarith) (hc_pos k).le
          calc ∑ k ∈ Finset.range m, ‖(c k : ℂ) * A.toContinuousMap (g k) x‖
              ≤ ∑ k ∈ Finset.range m, c k * (1 + (1 / 8 : ℝ) * (2 / 3 : ℝ) ^ m) :=
                Finset.sum_le_sum hterm
            _ = (1 - (2 / 3 : ℝ) ^ m) * (1 + (1 / 8 : ℝ) * (2 / 3 : ℝ) ^ m) := by
                rw [← Finset.sum_mul]; congr 1
                simp only [c, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]; ring
        have hpart2 : ‖(c m : ℂ) * A.toContinuousMap (g m) x‖ ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos m).le]
          calc c m * ‖A.toContinuousMap (g m) x‖ ≤ c m * 2 :=
                mul_le_mul_of_nonneg_left (hg_le2 m x) (hc_pos m).le
            _ = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := by dsimp [c]; ring
        have hpart3 : ∑' j : ℕ, ‖(c (j + (m + 1)) : ℂ) * A.toContinuousMap (g (j + (m + 1))) x‖ ≤
            (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ m := by
          have hterm : ∀ j : ℕ, ‖(c (j + (m + 1)) : ℂ) * A.toContinuousMap (g (j + (m + 1))) x‖ ≤
                c (j + (m + 1)) * (1 / 4) := fun j ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos _).le]
            exact mul_le_mul_of_nonneg_left
              ((hg_out _ fun hmem ↦ hm1_not (hW_anti (Nat.le_add_left _ j) hmem)).trans
                (min_le_left _ _)) (hc_pos _).le
          calc ∑' j : ℕ, ‖(c (j + (m + 1)) : ℂ) * A.toContinuousMap (g (j + (m + 1))) x‖
              ≤ ∑' j : ℕ, c (j + (m + 1)) * (1 / 4) :=
                ((summable_nat_add_iff (m + 1)).mpr (hnorm_sum x)).tsum_le_tsum hterm
                  (((summable_nat_add_iff (m + 1)).mpr hc_summable).mul_right _)
            _ = (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ m := by
                rw [tsum_mul_right]
                have htail : ∑' j : ℕ, c (j + (m + 1)) = (2 / 3 : ℝ) ^ (m + 1) := by
                  have hsub : ∑' j : ℕ, c (j + (m + 1)) =
                      (∑' n : ℕ, c n) - ∑ k ∈ Finset.range (m + 1), c k := by
                    rw [← hc_summable.sum_add_tsum_nat_add (m + 1), add_sub_cancel_left]
                  rw [hsub, hc_tsum]
                  simp only [c, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]; ring
                rw [htail, pow_succ]; ring
        have hpos_pow : 0 ≤ (2 / 3 : ℝ) ^ m := by positivity
        nlinarith [sq_nonneg ((2 / 3 : ℝ) ^ m)]
  refine ⟨h, hh_x₀, ?_, fun x hxU ↦ ?_⟩
  · refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr hh_le_one) ?_
    calc (1 : ℝ) = ‖A.toContinuousMap h x₀‖ := by rw [hh_x₀, norm_one]
      _ ≤ ‖A.toContinuousMap h‖ := ContinuousMap.norm_coe_le_norm _ x₀
  · have hxW0 : x ∉ W 0 := fun hxV ↦ hxU (hVU (hW0 ▸ hxV))
    rw [hh_apply x]
    have hle_c : ∀ n : ℕ, ‖(c n : ℂ) * A.toContinuousMap (g n) x‖ ≤ c n * ε := fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
      exact mul_le_mul_of_nonneg_left
        ((hg_out n fun hmem ↦ hxW0 (hW_anti (Nat.zero_le n) hmem)).trans (min_le_right _ _))
        (hc_pos n).le
    calc ‖∑' n : ℕ, (c n : ℂ) * A.toContinuousMap (g n) x‖
        ≤ ∑' n : ℕ, ‖(c n : ℂ) * A.toContinuousMap (g n) x‖ := norm_tsum_le_tsum_norm (hnorm_sum x)
      _ ≤ ∑' n : ℕ, c n * ε := (hnorm_sum x).tsum_le_tsum hle_c (hc_summable.mul_right ε)
      _ = ε := by rw [tsum_mul_right, hc_tsum, one_mul]

/-- **Hatori–Miura–Takagi Multiplicative Bishop Lemma**: for a uniform algebra `A` on `X`,
`x₀ ∈ A.choquetBoundary`, and `f : A` with `A.toContinuousMap f x₀ ≠ 0`, there exists a peaking
function `g` at `x₀` in the range of `NormedSpace.exp` such that
`(A.toContinuousMap f x₀)⁻¹ • f * g` is also a peaking function at `x₀`. -/
theorem IsUniformAlgebra.exists_peaking_exp_mul_peaking
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) {x₀ : X}
    (hx₀ : x₀ ∈ A.choquetBoundary) (f : A) (hf : A.toContinuousMap f x₀ ≠ 0) :
    ∃ g ∈ A.peakingFunctionsAt x₀ ∩ Set.range (NormedSpace.exp : A → A),
      (A.toContinuousMap f x₀)⁻¹ • f * g ∈ A.peakingFunctionsAt x₀ := by
  have _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hx₀_sb : x₀ ∈ A.strongBoundary :=
    (IsUniformAlgebra.strongBoundary_eq_choquetBoundary A hA).symm ▸ hx₀
  set ftilde : A := (A.toContinuousMap f x₀)⁻¹ • f
  have hftilde_x₀ : A.toContinuousMap ftilde x₀ = 1 := by
    simp only [ftilde, toContinuousMap_apply, val_smul, SetLike.val_smul,
      ContinuousMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hf
  set M : ℝ := max ‖A.toContinuousMap ftilde‖ 2 + 1
  have hM_gt_norm : ‖A.toContinuousMap ftilde‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have hM_ge3 : (3 : ℝ) ≤ M := by linarith [le_max_right ‖A.toContinuousMap ftilde‖ (2 : ℝ)]
  have hM_pos : 0 < M := by linarith
  have hlog_pos : 0 < Real.log M := Real.log_pos (by linarith)
  let U : ℕ → Set X := fun n ↦ {x : X | ‖A.toContinuousMap ftilde x‖ < 1 + (1 / 2 : ℝ) ^ (n + 1)}
  let V : ℕ → Set X := fun k ↦ {x : X | ‖A.toContinuousMap ftilde x - 1‖ < (1 / 2 : ℝ) ^ (k + 1)}
  have hU_nhds : ∀ n : ℕ, U n ∈ 𝓝 x₀ := fun n ↦
    (isOpen_lt (A.toContinuousMap ftilde).continuous.norm continuous_const).mem_nhds
      (by simp only [Set.mem_ofPred_eq, hftilde_x₀, norm_one, lt_add_iff_pos_right]; positivity)
  have hV_nhds : ∀ k : ℕ, V k ∈ 𝓝 x₀ := fun k ↦
    (isOpen_lt ((A.toContinuousMap ftilde).continuous.sub continuous_const).norm
      continuous_const).mem_nhds
      (by simp only [Set.mem_ofPred_eq, Pi.sub_apply, hftilde_x₀, sub_self, norm_zero]; positivity)
  have hv_ex (n : ℕ) := hx₀_sb (U n) (hU_nhds n) ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
  have hw_ex (k : ℕ) := hx₀_sb (V k) (hV_nhds k) ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let v : ℕ → A := fun n ↦ (hv_ex n).choose; have hv_spec (n : ℕ) := (hv_ex n).choose_spec
  let w : ℕ → A := fun k ↦ (hw_ex k).choose; have hw_spec (k : ℕ) := (hw_ex k).choose_spec
  let a : ℕ → ℝ | 0 => 2 * Real.log M + 1 | n + 1 => (1 / 2 : ℝ) ^ n
  let b : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    cases n with | zero => dsimp [a]; linarith | succ _ => dsimp [a]; positivity
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by dsimp [b]; positivity
  have ha_summable : Summable a := by
    rw [← summable_nat_add_iff 1]; simpa [a] using summable_geometric_two
  have hb_summable : Summable b := by
    simpa [b, pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hv_le_one (n : ℕ) (x : X) : ‖A.toContinuousMap (v n) x‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (A.toContinuousMap (v n)) x).trans (hv_spec n).2.1.le
  have hw_le_one (k : ℕ) (x : X) : ‖A.toContinuousMap (w k) x‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (A.toContinuousMap (w k)) x).trans (hw_spec k).2.1.le
  have hseq_re_ge : ∀ (q : ℕ → A) (hq : ∀ n x, ‖A.toContinuousMap (q n) x‖ ≤ 1) (n : ℕ) (x : X),
      0 ≤ 1 - (A.toContinuousMap (q n) x).re := fun q hq n x ↦ by
    have := (Complex.re_le_norm (A.toContinuousMap (q n) x)).trans (hq n x); linarith
  have hv_re_ge := hseq_re_ge v hv_le_one; have hw_re_ge := hseq_re_ge w hw_le_one
  have hsum_A : ∀ (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hcs : Summable c) (q : ℕ → A)
      (hq : ∀ n x, ‖A.toContinuousMap (q n) x‖ ≤ 1),
      Summable fun n : ℕ ↦ (c n : ℂ) • ((1 : A) - q n) := by
    intro c hc hcs q hq; refine Summable.of_norm_bounded (hcs.mul_right 2) fun n ↦ ?_
    rw [hA, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc n).le]
    refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ zero_le_two).mpr fun x ↦ ?_)
      (hc n).le
    simp only [map_sub, map_one, ContinuousMap.sub_apply, ContinuousMap.one_apply]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hq n x])
  have hsum_u1 := hsum_A a ha_pos ha_summable v hv_le_one
  have hsum_u2 := hsum_A b hb_pos hb_summable w hw_le_one
  let u : A := (∑' n : ℕ, (a n : ℂ) • ((1 : A) - v n)) + (∑' k : ℕ, (b k : ℂ) • ((1 : A) - w k))
  let g : A := NormedSpace.exp (-u)
  have heval_cont : ∀ x : X, Continuous (A.evalAlgHom x) := fun x ↦
    AddMonoidHomClass.continuous_of_bound (A.evalAlgHom x) 1 fun y ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm (A.toContinuousMap y) x).trans (A.supNorm_le_norm y)
  have hu_apply : ∀ x : X, A.toContinuousMap u x =
      (∑' n : ℕ, (a n : ℂ) * (1 - A.toContinuousMap (v n) x)) +
      (∑' k : ℕ, (b k : ℂ) * (1 - A.toContinuousMap (w k) x)) := fun x ↦ by
    have h1 := (hsum_u1.hasSum.map (A.evalAlgHom x) (heval_cont x)).tsum_eq
    have h2 := (hsum_u2.hasSum.map (A.evalAlgHom x) (heval_cont x)).tsum_eq
    have hadd : A.evalAlgHom x u = A.evalAlgHom x (∑' n : ℕ, (a n : ℂ) • ((1 : A) - v n)) +
        A.evalAlgHom x (∑' k : ℕ, (b k : ℂ) • ((1 : A) - w k)) := map_add _ _ _
    rw [← evalAlgHom_apply, hadd, ← h1, ← h2]; simp [evalAlgHom_apply]
  have hg_apply : ∀ x : X, A.toContinuousMap g x = Complex.exp (-A.toContinuousMap u x) :=
    fun x ↦ by
      change A.evalAlgHom x (NormedSpace.exp (-u)) = _
      rw [NormedSpace.map_exp (A.evalAlgHom x) (heval_cont x) (-u), map_neg]
      exact congrFun Complex.exp_eq_exp_ℂ.symm _
  have hsum_re : ∀ (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hcs : Summable c) (q : ℕ → A)
      (hq : ∀ n x, ‖A.toContinuousMap (q n) x‖ ≤ 1) (x : X),
      Summable fun n : ℕ ↦ c n * (1 - (A.toContinuousMap (q n) x).re) := fun c hc hcs q hq x ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc n).le (hseq_re_ge q hq n x))
      (fun n ↦ mul_le_mul_of_nonneg_left (by
        have := (abs_le.mp ((Complex.abs_re_le_norm (A.toContinuousMap (q n) x)).trans
          (hq n x))).1; linarith) (hc n).le) (hcs.mul_right 2)
  have hsum_re1 := hsum_re a ha_pos ha_summable v hv_le_one
  have hsum_re2 := hsum_re b hb_pos hb_summable w hw_le_one
  have hu_re : ∀ x : X, (A.toContinuousMap u x).re =
      (∑' n : ℕ, a n * (1 - (A.toContinuousMap (v n) x).re)) +
      (∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re)) := fun x ↦ by
    have hpart : ∀ (c : ℕ → ℝ) (q : ℕ → A)
        (hs : Summable fun n : ℕ ↦ (c n : ℂ) • ((1 : A) - q n)),
        (∑' n : ℕ, (c n : ℂ) * (1 - A.toContinuousMap (q n) x)).re =
          ∑' n : ℕ, c n * (1 - (A.toContinuousMap (q n) x).re) := fun c q hs ↦ by
      have s : Summable fun n : ℕ ↦ (c n : ℂ) * (1 - A.toContinuousMap (q n) x) := by
        convert (hs.hasSum.map (A.evalAlgHom x) (heval_cont x)).summable using 1
        ext n; simp [evalAlgHom_apply]
      rw [Complex.re_tsum s]; simp
    rw [hu_apply x, Complex.add_re, hpart a v hsum_u1, hpart b w hsum_u2]
  have hu_re_nonneg : ∀ x : X, 0 ≤ (A.toContinuousMap u x).re := fun x ↦ by
    rw [hu_re x]; exact add_nonneg
      (tsum_nonneg fun n ↦ mul_nonneg (ha_pos n).le (hv_re_ge n x))
      (tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x))
  have hgx₀ : A.toContinuousMap g x₀ = 1 := by
    have hvx₀ (n : ℕ) : ((v n).val : C(X, ℂ)) x₀ = 1 := (hv_spec n).1
    have hwx₀ (k : ℕ) : ((w k).val : C(X, ℂ)) x₀ = 1 := (hw_spec k).1
    have hux₀ : A.toContinuousMap u x₀ = 0 := by rw [hu_apply x₀]; simp [hvx₀, hwx₀]
    rw [hg_apply x₀, hux₀, neg_zero, Complex.exp_zero]
  have hgx_eq_one_imp : ∀ x : X, (A.toContinuousMap u x).re = 0 →
      A.toContinuousMap g x = 1 ∧ A.toContinuousMap ftilde x = 1 := by
    intro x hre0; rw [hu_re x] at hre0
    have hvanish : ∀ {c : ℕ → ℝ} {q : ℕ → A}, (∀ n, 0 < c n) →
        (∀ n y, ‖A.toContinuousMap (q n) y‖ ≤ 1) →
        Summable (fun n ↦ c n * (1 - (A.toContinuousMap (q n) x).re)) →
        (∑' n, c n * (1 - (A.toContinuousMap (q n) x).re)) = 0 →
        ∀ n, A.toContinuousMap (q n) x = 1 := by
      intro c q hc hq hsum htsum0 n
      have h0 : c n * (1 - (A.toContinuousMap (q n) x).re) = 0 :=
        le_antisymm ((hsum.le_tsum n fun j _ ↦ mul_nonneg (hc j).le (hseq_re_ge q hq j x)).trans
          htsum0.le) (mul_nonneg (hc n).le (hseq_re_ge q hq n x))
      exact norm_le_one_of_re_eq_one (hq n x)
        (by have := (mul_eq_zero.mp h0).resolve_left (hc n).ne'; linarith)
    have ht1 : 0 ≤ ∑' n : ℕ, a n * (1 - (A.toContinuousMap (v n) x).re) :=
      tsum_nonneg fun n ↦ mul_nonneg (ha_pos n).le (hv_re_ge n x)
    have ht2 : 0 ≤ ∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re) :=
      tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x)
    have hv1 := hvanish ha_pos hv_le_one (hsum_re1 x) (by linarith)
    have hw1 := hvanish hb_pos hw_le_one (hsum_re2 x) (by linarith)
    have hv1' (n : ℕ) : ((v n).val : C(X, ℂ)) x = 1 := hv1 n
    have hw1' (k : ℕ) : ((w k).val : C(X, ℂ)) x = 1 := hw1 k
    have hux : A.toContinuousMap u x = 0 := by rw [hu_apply x]; simp [hv1', hw1']
    refine ⟨by rw [hg_apply x, hux, neg_zero, Complex.exp_zero], ?_⟩
    have hdiff0 : ‖A.toContinuousMap ftilde x - 1‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have hft_k : ‖A.toContinuousMap ftilde x - 1‖ < (1 / 2 : ℝ) ^ (k + 1) := by
        by_contra hnot
        have hwk_le := (hw_spec k).2.2 x hnot; rw [hw1 k, norm_one] at hwk_le
        have : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
        linarith
      have hk1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
  refine ⟨g, ⟨⟨hgx₀, fun x ↦ ?_⟩, ⟨-u, rfl⟩⟩, ?_⟩
  · rcases eq_or_lt_of_le (hu_re_nonneg x) with h0 | hpos
    · exact Or.inr (hgx_eq_one_imp x h0.symm).1
    · left; rw [Metric.mem_ball, dist_zero_right, hg_apply x, Complex.norm_exp, Complex.neg_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  · rw [mem_peakingFunctionsAt_iff]
    refine ⟨by rw [map_mul, ContinuousMap.mul_apply, hftilde_x₀, hgx₀, mul_one], fun x ↦ ?_⟩
    rw [map_mul, ContinuousMap.mul_apply]
    rcases eq_or_lt_of_le (hu_re_nonneg x) with h0 | hpos
    · obtain ⟨hg1, hf1⟩ := hgx_eq_one_imp x h0.symm
      exact Or.inr (by rw [hf1, hg1, mul_one, mem_singleton_iff])
    · left; rw [Metric.mem_ball, dist_zero_right, norm_mul, hg_apply x, Complex.norm_exp,
        Complex.neg_re]
      rcases le_or_gt ‖A.toContinuousMap ftilde x‖ 1 with hle1 | hgt1
      · calc ‖A.toContinuousMap ftilde x‖ * Real.exp (-(A.toContinuousMap u x).re)
            ≤ 1 * Real.exp (-(A.toContinuousMap u x).re) :=
              mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)
          _ < 1 := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)]
      · rcases le_or_gt (1 + (1 / 2 : ℝ) ^ 1) ‖A.toContinuousMap ftilde x‖ with hge32 | hlt32
        · have hv0_le : ‖A.toContinuousMap (v 0) x‖ ≤ (1 / 2 : ℝ) ^ 1 :=
            (hv_spec 0).2.2 x (not_lt.mpr hge32)
          have hv0_re : 1 / 2 ≤ 1 - (A.toContinuousMap (v 0) x).re := by
            have hre := (Complex.re_le_norm (A.toContinuousMap (v 0) x)).trans hv0_le
            have hhalf : (1 / 2 : ℝ) ^ 1 = 1 / 2 := pow_one _; linarith
          have ha0 : a 0 = 2 * Real.log M + 1 := rfl
          have hterm0 : Real.log M + 1 / 2 ≤ a 0 * (1 - (A.toContinuousMap (v 0) x).re) := by
            rw [ha0]; nlinarith
          have hu_gt_log : Real.log M < (A.toContinuousMap u x).re := by
            rw [hu_re x]
            have hle_s1 := (hsum_re1 x).le_tsum 0 fun n _ ↦ mul_nonneg (ha_pos n).le (hv_re_ge n x)
            have ht2 : 0 ≤ ∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re) :=
              tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x)
            linarith
          have hexp_lt : Real.exp (-(A.toContinuousMap u x).re) < M⁻¹ := by
            rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) hM_pos, ← Real.exp_log hM_pos]
            exact Real.exp_lt_exp.mpr hu_gt_log
          calc ‖A.toContinuousMap ftilde x‖ * Real.exp (-(A.toContinuousMap u x).re)
              ≤ ‖A.toContinuousMap ftilde x‖ * M⁻¹ :=
                mul_le_mul_of_nonneg_left hexp_lt.le (norm_nonneg _)
            _ < M * M⁻¹ := mul_lt_mul_of_pos_right
                ((ContinuousMap.norm_coe_le_norm _ x).trans_lt hM_gt_norm) (inv_pos.mpr hM_pos)
            _ = 1 := mul_inv_cancel₀ hM_pos.ne'
        · have hex : ∃ j : ℕ, 1 + (1 / 2 : ℝ) ^ (j + 2) ≤ ‖A.toContinuousMap ftilde x‖ := by
            obtain ⟨j, hj⟩ :=
              exists_pow_lt_of_lt_one (sub_pos.mpr hgt1) (by norm_num : (1 / 2 : ℝ) < 1)
            have hj2 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ j :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            exact ⟨j, by linarith⟩
          classical
          let m := Nat.find hex
          have hm_ge : 1 + (1 / 2 : ℝ) ^ (m + 2) ≤ ‖A.toContinuousMap ftilde x‖ := Nat.find_spec hex
          have hm_lt : ‖A.toContinuousMap ftilde x‖ < 1 + (1 / 2 : ℝ) ^ (m + 1) := by
            cases hm0 : m with
            | zero => simpa using hlt32
            | succ j => exact not_le.mp (Nat.find_min hex (by omega))
          have hvm1_le : ‖A.toContinuousMap (v (m + 1)) x‖ ≤ (1 / 2 : ℝ) ^ (m + 2) :=
            (hv_spec (m + 1)).2.2 x (not_lt.mpr hm_ge)
          have hvm1_re : 1 / 2 ≤ 1 - (A.toContinuousMap (v (m + 1)) x).re := by
            have hhalf : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (show 1 ≤ m + 2 by omega)
            have hre := (Complex.re_le_norm (A.toContinuousMap (v (m + 1)) x)).trans hvm1_le
            have h1 : (1 / 2 : ℝ) ^ 1 = 1 / 2 := pow_one _; linarith
          have hu_ge : (1 / 2 : ℝ) ^ (m + 1) ≤ (A.toContinuousMap u x).re := by
            rw [hu_re x]
            have htermm : (1 / 2 : ℝ) ^ (m + 1) ≤
                a (m + 1) * (1 - (A.toContinuousMap (v (m + 1)) x).re) := by
              change (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m * _
              rw [pow_succ]; exact mul_le_mul_of_nonneg_left hvm1_re (by positivity)
            have hle_s1 := (hsum_re1 x).le_tsum (m + 1) fun n _ ↦
              mul_nonneg (ha_pos n).le (hv_re_ge n x)
            have ht2 : 0 ≤ ∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re) :=
              tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x)
            linarith
          have hadd_lt : ‖A.toContinuousMap ftilde x‖ < Real.exp ((1 / 2 : ℝ) ^ (m + 1)) := by
            linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ^ (m + 1) ≠ 0 by positivity)]
          have hexp_le : Real.exp (-(A.toContinuousMap u x).re) ≤
              (Real.exp ((1 / 2 : ℝ) ^ (m + 1)))⁻¹ := by
            rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr hu_ge
          calc ‖A.toContinuousMap ftilde x‖ * Real.exp (-(A.toContinuousMap u x).re)
              ≤ ‖A.toContinuousMap ftilde x‖ * (Real.exp ((1 / 2 : ℝ) ^ (m + 1)))⁻¹ :=
                mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
            _ < Real.exp ((1 / 2 : ℝ) ^ (m + 1)) * (Real.exp ((1 / 2 : ℝ) ^ (m + 1)))⁻¹ :=
                mul_lt_mul_of_pos_right hadd_lt (inv_pos.mpr (Real.exp_pos _))
            _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
end Browder
end BanachFunctionAlgebra
