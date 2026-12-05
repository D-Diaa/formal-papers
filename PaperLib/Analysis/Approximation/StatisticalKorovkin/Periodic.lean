/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Approximation.StatisticalKorovkin.Abstract
public import PaperLib.Analysis.Approximation.StatisticalKorovkin.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Order.Group.Indicator

/-!
# Periodic Continuous Functions, $P$-Statistical Trigonometric Korovkin, and Examples

Banach-lattice commutative algebra `PeriodicContinuousMap T` of continuous `T`-periodic real
functions on `ℝ`, isometric positive linear equivalence with `C(AddCircle T, ℝ)` for `T > 0`,
the $P$-statistical trigonometric Bohman–Korovkin theorem on `PeriodicContinuousMap (2 * Real.pi)`,
and concrete non-continuous `BoundedFun`, trivial-domain sharpness, and unbounded-norm
$P$-statistically convergent Bernstein and periodic examples.

## Main declarations

* `PeriodicContinuousMap`, `PeriodicContinuousMap.equivAddCircle`,
  `PeriodicContinuousMap.linearIsometryEquivAddCircle`, `PeriodicContinuousMap.compToBoundedFun`:
  continuous `T`-periodic real functions on `ℝ`, supremum norm via `C(AddCircle T, ℝ)`, and
  embeddings into `BoundedFun Y`.
* `PeriodicContinuousMap.cosTwoPi`, `PeriodicContinuousMap.sinTwoPi`,
  `PositiveLinearMap.tendstoPStat_periodic_twoPi_boundedFun`,
  `PositiveLinearMap.tendstoPStat_periodic_twoPi`,
  `PositiveLinearMap.forall_tendstoPStat_iff_periodic_twoPi`,
  `PositiveLinearMap.forall_tendstoPStat_iff_periodic_twoPi_boundedFun`: $P$-statistical
  trigonometric Bohman–Korovkin theorem for `1, cos, sin`.
* `BoundedFun.exists_not_continuous_indicator_zero`,
  `PositiveLinearMap.exists_subsingleton_unbounded_fixes_korovkin`: discontinuous `BoundedFun ℝ`
  example and `[Nontrivial X]` nontriviality sharpness example.
* `PositiveLinearMap.parityBernsteinOp`, `PositiveLinearMap.parityBernsteinOp_tendstoPStat`,
  `PositiveLinearMap.parityBernsteinOp_not_tendsto`,
  `PositiveLinearMap.parityBernsteinOp_taylor_tendstoPStat`,
  `PositiveLinearMap.parityPeriodicOp`, `PositiveLinearMap.parityPeriodicOp_tendstoPStat`:
  explicit non-convergent unbounded-norm positive operator examples under `parityMethod`.
-/

public section

open Filter Set PaperLib
open scoped Topology

/-! ### 1. Continuous $T$-Periodic Real Functions (`PeriodicContinuousMap T`) -/

/-- Continuous `T`-periodic real-valued functions on `ℝ`. -/
structure PeriodicContinuousMap (T : ℝ) extends C(ℝ, ℝ) where
  /-- `T`-periodicity `∀ x : ℝ, toFun (x + T) = toFun x`. -/
  periodic' : Function.Periodic toFun T

namespace PeriodicContinuousMap

section AlgebraAndCircle

variable {T : ℝ}

/-- Coercion from `PeriodicContinuousMap T` to `ℝ → ℝ`. -/
instance instFunLike : FunLike (PeriodicContinuousMap T) ℝ ℝ where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    obtain ⟨fC, hf⟩ := f
    obtain ⟨gC, hg⟩ := g
    congr 1
    exact DFunLike.coe_injective h

/-- `PeriodicContinuousMap T` is a continuous map class. -/
instance instContinuousMapClass : ContinuousMapClass (PeriodicContinuousMap T) ℝ ℝ where
  map_continuous f := f.toContinuousMap.continuous

/-- Pointwise extensionality for `PeriodicContinuousMap T`. -/
@[ext]
theorem ext {f g : PeriodicContinuousMap T} (h : ∀ x : ℝ, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Construct a `PeriodicContinuousMap T` from a continuous `T`-periodic function. -/
@[expose] def ofPeriodic (f : ℝ → ℝ) (hf : Function.Periodic f T) (hcont : Continuous f) :
    PeriodicContinuousMap T :=
  ⟨⟨f, hcont⟩, hf⟩

@[simp, grind =]
theorem coe_toContinuousMap (f : PeriodicContinuousMap T) : (f.toContinuousMap : ℝ → ℝ) = f := rfl

@[simp, grind =]
theorem ofPeriodic_apply (f : ℝ → ℝ) (hf : Function.Periodic f T) (hcont : Continuous f)
    (x : ℝ) : ofPeriodic f hf hcont x = f x := rfl

/-- `T`-periodicity of `f : PeriodicContinuousMap T`. -/
protected theorem periodic (f : PeriodicContinuousMap T) : Function.Periodic f T := f.periodic'

instance instZero : Zero (PeriodicContinuousMap T) where
  zero := ⟨0, fun _ ↦ rfl⟩

instance instOne : One (PeriodicContinuousMap T) where
  one := ⟨1, fun _ ↦ rfl⟩

instance instNeg : Neg (PeriodicContinuousMap T) where
  neg f := ⟨-f.toContinuousMap, fun x ↦ congr_arg Neg.neg (f.periodic' x)⟩

instance instAdd : Add (PeriodicContinuousMap T) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, f.periodic'.add g.periodic'⟩

instance instSub : Sub (PeriodicContinuousMap T) where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, f.periodic'.sub g.periodic'⟩

instance instSMulNat : SMul ℕ (PeriodicContinuousMap T) where
  smul n f := ⟨n • f.toContinuousMap, fun x ↦ congr_arg (n • ·) (f.periodic' x)⟩

instance instSMulInt : SMul ℤ (PeriodicContinuousMap T) where
  smul n f := ⟨n • f.toContinuousMap, fun x ↦ congr_arg (n • ·) (f.periodic' x)⟩

instance instSMulReal : SMul ℝ (PeriodicContinuousMap T) where
  smul c f := ⟨c • f.toContinuousMap, f.periodic'.smul c⟩

instance instMul : Mul (PeriodicContinuousMap T) where
  mul f g := ⟨f.toContinuousMap * g.toContinuousMap, f.periodic'.mul g.periodic'⟩

instance instPowNat : Pow (PeriodicContinuousMap T) ℕ where
  pow f n := ⟨f.toContinuousMap ^ n, fun x ↦ congr_arg (· ^ n) (f.periodic' x)⟩

instance instNatCast : NatCast (PeriodicContinuousMap T) where
  natCast n := ⟨n, fun _ ↦ rfl⟩

instance instIntCast : IntCast (PeriodicContinuousMap T) where
  intCast n := ⟨n, fun _ ↦ rfl⟩

instance instSup : Max (PeriodicContinuousMap T) where
  max f g := ⟨f.toContinuousMap ⊔ g.toContinuousMap, fun x ↦ by
    change max (f.toFun (x + T)) (g.toFun (x + T)) = max (f.toFun x) (g.toFun x)
    rw [f.periodic' x, g.periodic' x]⟩

instance instInf : Min (PeriodicContinuousMap T) where
  min f g := ⟨f.toContinuousMap ⊓ g.toContinuousMap, fun x ↦ by
    change min (f.toFun (x + T)) (g.toFun (x + T)) = min (f.toFun x) (g.toFun x)
    rw [f.periodic' x, g.periodic' x]⟩

@[simp, grind =] theorem coe_zero (x : ℝ) : ((0 : PeriodicContinuousMap T) : ℝ → ℝ) x = 0 := rfl

@[simp, grind =] theorem coe_one (x : ℝ) : ((1 : PeriodicContinuousMap T) : ℝ → ℝ) x = 1 := rfl

@[simp, grind =] theorem coe_neg (f : PeriodicContinuousMap T) (x : ℝ) :
    (-f : PeriodicContinuousMap T) x = -f x := rfl

@[simp, grind =] theorem coe_add (f g : PeriodicContinuousMap T) (x : ℝ) :
    (f + g : PeriodicContinuousMap T) x = f x + g x := rfl

@[simp, grind =] theorem coe_sub (f g : PeriodicContinuousMap T) (x : ℝ) :
    (f - g : PeriodicContinuousMap T) x = f x - g x := rfl

@[simp, grind =] theorem coe_smul (c : ℝ) (f : PeriodicContinuousMap T) (x : ℝ) :
    (c • f : PeriodicContinuousMap T) x = c * f x := rfl

@[simp, grind =] theorem coe_mul (f g : PeriodicContinuousMap T) (x : ℝ) :
    (f * g : PeriodicContinuousMap T) x = f x * g x := rfl

@[simp, grind =] theorem coe_sup (f g : PeriodicContinuousMap T) (x : ℝ) :
    (f ⊔ g : PeriodicContinuousMap T) x = f x ⊔ g x := rfl

@[simp, grind =] theorem coe_inf (f g : PeriodicContinuousMap T) (x : ℝ) :
    (f ⊓ g : PeriodicContinuousMap T) x = f x ⊓ g x := rfl

instance instCommRing : CommRing (PeriodicContinuousMap T) := fast_instance%
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance instModule : Module ℝ (PeriodicContinuousMap T) := fast_instance%
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instAlgebra : Algebra ℝ (PeriodicContinuousMap T) :=
  Algebra.ofModule (fun r x y ↦ ext fun t ↦ mul_assoc r (x t) (y t))
    (fun r x y ↦ ext fun t ↦ by simp only [coe_smul, coe_mul, mul_left_comm])

instance instPartialOrder : PartialOrder (PeriodicContinuousMap T) := fast_instance%
  PartialOrder.lift (DFunLike.coe : PeriodicContinuousMap T → ℝ → ℝ) DFunLike.coe_injective

theorem le_def {f g : PeriodicContinuousMap T} : f ≤ g ↔ ∀ x : ℝ, f x ≤ g x := Iff.rfl

instance instLattice : Lattice (PeriodicContinuousMap T) := fast_instance%
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (PeriodicContinuousMap T) where
  add_le_add_left a b h c x := by
    change (a + c : PeriodicContinuousMap T) x ≤ (b + c : PeriodicContinuousMap T) x
    rw [coe_add, coe_add]
    exact add_le_add (h x) le_rfl

instance instPosSMulMono : PosSMulMono ℝ (PeriodicContinuousMap T) :=
  PosSMulMono.lift DFunLike.coe .rfl (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coe_abs (f : PeriodicContinuousMap T) (x : ℝ) :
    (|f| : PeriodicContinuousMap T) x = |f x| := by
  rw [abs, abs, coe_sup, coe_neg]

/-- Canonical equivalence between continuous `T`-periodic maps `ℝ → ℝ` and `C(AddCircle T, ℝ)`. -/
@[expose] def equivAddCircle : PeriodicContinuousMap T ≃ C(AddCircle T, ℝ) where
  toFun f := ⟨f.periodic'.lift, continuous_coinduced_dom.mpr f.continuous⟩
  invFun g :=
    ⟨⟨fun x : ℝ ↦ g (x : AddCircle T), g.continuous.comp (AddCircle.continuous_mk' T)⟩,
      fun x ↦ by simp⟩
  left_inv f := ext fun _ ↦ rfl
  right_inv g := ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

@[simp, grind =]
theorem equivAddCircle_coe (f : PeriodicContinuousMap T) (x : ℝ) :
    f.equivAddCircle (x : AddCircle T) = f x := rfl

@[simp, grind =]
theorem equivAddCircle_symm_apply (g : C(AddCircle T, ℝ)) (x : ℝ) :
    equivAddCircle.symm g x = g (x : AddCircle T) := rfl

@[simp]
theorem equivAddCircle_zero : (0 : PeriodicContinuousMap T).equivAddCircle = 0 :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

@[simp]
theorem equivAddCircle_one : (1 : PeriodicContinuousMap T).equivAddCircle = 1 :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

@[simp]
theorem equivAddCircle_neg (f : PeriodicContinuousMap T) :
    (-f).equivAddCircle = -f.equivAddCircle :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

@[simp]
theorem equivAddCircle_add (f g : PeriodicContinuousMap T) :
    (f + g).equivAddCircle = f.equivAddCircle + g.equivAddCircle :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

@[simp]
theorem equivAddCircle_sub (f g : PeriodicContinuousMap T) :
    (f - g).equivAddCircle = f.equivAddCircle - g.equivAddCircle :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

@[simp]
theorem equivAddCircle_smul (c : ℝ) (f : PeriodicContinuousMap T) :
    (c • f).equivAddCircle = c • f.equivAddCircle :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

@[simp]
theorem equivAddCircle_mul (f g : PeriodicContinuousMap T) :
    (f * g).equivAddCircle = f.equivAddCircle * g.equivAddCircle :=
  ContinuousMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    rfl

theorem equivAddCircle_le_iff {f g : PeriodicContinuousMap T} :
    f.equivAddCircle ≤ g.equivAddCircle ↔ f ≤ g := by
  constructor
  · intro h x
    exact h (x : AddCircle T)
  · intro h q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    exact h x

/-- Positive linear isomorphism `PeriodicContinuousMap T →ₚ[ℝ] C(AddCircle T, ℝ)`. -/
@[expose] def toAddCirclePosHom : PeriodicContinuousMap T →ₚ[ℝ] C(AddCircle T, ℝ) where
  toFun f := f.equivAddCircle
  map_add' := equivAddCircle_add
  map_smul' := equivAddCircle_smul
  monotone' _ _ h := equivAddCircle_le_iff.mpr h

/-- Positive linear isomorphism `C(AddCircle T, ℝ) →ₚ[ℝ] PeriodicContinuousMap T`. -/
@[expose] def ofAddCirclePosHom : C(AddCircle T, ℝ) →ₚ[ℝ] PeriodicContinuousMap T where
  toFun g := equivAddCircle.symm g
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  monotone' _ _ h x := h (x : AddCircle T)

@[simp, grind =]
theorem toAddCirclePosHom_apply (f : PeriodicContinuousMap T) (q : AddCircle T) :
    toAddCirclePosHom f q = f.equivAddCircle q := rfl

@[simp, grind =]
theorem ofAddCirclePosHom_apply (g : C(AddCircle T, ℝ)) (x : ℝ) :
    ofAddCirclePosHom g x = g (x : AddCircle T) := rfl

end AlgebraAndCircle

section NormedPositivePeriod

variable {T : ℝ} [Fact (0 < T)]

/-- Uniform supremum norm on `PeriodicContinuousMap T`, transferred from `C(AddCircle T, ℝ)`. -/
noncomputable instance instNorm : Norm (PeriodicContinuousMap T) where
  norm f := ‖f.equivAddCircle‖

theorem norm_def (f : PeriodicContinuousMap T) : ‖f‖ = ‖f.equivAddCircle‖ := rfl

noncomputable instance instDist : Dist (PeriodicContinuousMap T) where
  dist f g := ‖f - g‖

theorem norm_coe_le_norm (f : PeriodicContinuousMap T) (x : ℝ) : |f x| ≤ ‖f‖ := by
  simpa [norm_def, Real.norm_eq_abs] using f.equivAddCircle.norm_coe_le_norm (x : AddCircle T)

theorem apply_le_norm (f : PeriodicContinuousMap T) (x : ℝ) : f x ≤ ‖f‖ :=
  (le_abs_self (f x)).trans (f.norm_coe_le_norm x)

theorem norm_le {f : PeriodicContinuousMap T} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x : ℝ, |f x| ≤ C := by
  rw [norm_def, ContinuousMap.norm_le _ hC]
  constructor
  · intro h x; simpa using h (x : AddCircle T)
  · intro h q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    simpa using h x

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (PeriodicContinuousMap T) where
  __ := instCommRing.toAddCommGroup
  dist := dist
  norm := norm
  dist_self f := by change ‖f - f‖ = 0; rw [sub_self, norm_def, equivAddCircle_zero, norm_zero]
  dist_comm f g := by
    change ‖f - g‖ = ‖g - f‖
    simp only [norm_def, equivAddCircle_sub, norm_sub_rev]
  dist_triangle f g h := by
    change ‖f - h‖ ≤ ‖f - g‖ + ‖g - h‖
    simp only [norm_def, equivAddCircle_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    simp only [norm_def, equivAddCircle_sub, neg_add_eq_sub, norm_sub_rev]

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (PeriodicContinuousMap T) where
  __ := instSeminormedAddCommGroup
  eq_of_dist_eq_zero {f g} hfg := by
    change ‖f - g‖ = 0 at hfg
    rw [norm_def, equivAddCircle_sub, norm_eq_zero, sub_eq_zero] at hfg
    exact equivAddCircle.injective hfg

noncomputable instance instNormedSpace : NormedSpace ℝ (PeriodicContinuousMap T) where
  __ := instModule
  norm_smul_le c f := by
    change ‖c • f‖ ≤ ‖c‖ * ‖f‖
    simp only [norm_def, equivAddCircle_smul]
    exact norm_smul_le c f.equivAddCircle

noncomputable instance instSeminormedCommRing :
    SeminormedCommRing (PeriodicContinuousMap T) where
  __ := instCommRing
  __ := instSeminormedAddCommGroup
  norm_mul_le f g := by
    change ‖f * g‖ ≤ ‖f‖ * ‖g‖
    simp only [norm_def, equivAddCircle_mul]
    exact norm_mul_le f.equivAddCircle g.equivAddCircle

noncomputable instance instNormedCommRing :
    NormedCommRing (PeriodicContinuousMap T) where
  __ := instSeminormedCommRing
  __ := instNormedAddCommGroup

instance instNormOneClass : NormOneClass (PeriodicContinuousMap T) where
  norm_one := by rw [norm_def, equivAddCircle_one, norm_one]

instance instHasSolidNorm : HasSolidNorm (PeriodicContinuousMap T) where
  solid f g h := (norm_le (norm_nonneg g)).mpr fun x ↦ by
    have hx : |f x| ≤ |g x| := by simpa [coe_abs] using h x
    exact hx.trans (g.norm_coe_le_norm x)

/-- Isometric real linear equivalence `PeriodicContinuousMap T ≃ₗᵢ[ℝ] C(AddCircle T, ℝ)`. -/
@[expose] noncomputable def linearIsometryEquivAddCircle :
    PeriodicContinuousMap T ≃ₗᵢ[ℝ] C(AddCircle T, ℝ) where
  toLinearEquiv :=
    { toFun := fun f ↦ f.equivAddCircle
      invFun := equivAddCircle.symm
      left_inv := equivAddCircle.left_inv
      right_inv := equivAddCircle.right_inv
      map_add' := equivAddCircle_add
      map_smul' := equivAddCircle_smul }
  norm_map' _ := rfl

@[simp, grind =]
theorem linearIsometryEquivAddCircle_apply (f : PeriodicContinuousMap T) :
    f.linearIsometryEquivAddCircle = f.equivAddCircle := rfl

/-- Completeness of `PeriodicContinuousMap T` under the uniform supremum norm. -/
noncomputable instance instCompleteSpace : CompleteSpace (PeriodicContinuousMap T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have huC : CauchySeq fun n ↦ (u n).equivAddCircle := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [dist_eq_norm, ← equivAddCircle_sub, ← norm_def] using hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete huC
  refine ⟨equivAddCircle.symm L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have heq : ((u n - equivAddCircle.symm L).equivAddCircle) = (u n).equivAddCircle - L := by
    rw [equivAddCircle_sub, Equiv.apply_symm_apply]
  simpa only [dist_eq_norm, norm_def, heq] using hN n hn

/-- Canonical positive linear map `PeriodicContinuousMap T →ₚ[ℝ] BoundedFun Y` via `π : Y → ℝ`. -/
@[expose] noncomputable def compToBoundedFun {Y : Type*} (π : Y → ℝ) :
    PeriodicContinuousMap T →ₚ[ℝ] BoundedFun Y where
  toFun f := BoundedFun.ofBounded (fun y ↦ f (π y)) ‖f‖ fun y ↦ f.norm_coe_le_norm (π y)
  map_add' _ _ := BoundedFun.ext fun _ ↦ rfl
  map_smul' _ _ := BoundedFun.ext fun _ ↦ rfl
  monotone' _ _ h y := h (π y)

@[simp, grind =]
theorem compToBoundedFun_apply {Y : Type*} (π : Y → ℝ) (f : PeriodicContinuousMap T) (y : Y) :
    compToBoundedFun (T := T) π f y = f (π y) := rfl

/-- Isometric positive linear embedding `PeriodicContinuousMap T →ₚ[ℝ] BoundedFun ℝ`. -/
@[expose] noncomputable def toBoundedFunHom : PeriodicContinuousMap T →ₚ[ℝ] BoundedFun ℝ :=
  compToBoundedFun id

@[simp, grind =]
theorem toBoundedFunHom_apply (f : PeriodicContinuousMap T) (x : ℝ) :
    toBoundedFunHom f x = f x := rfl

@[simp, grind =]
theorem norm_toBoundedFunHom (f : PeriodicContinuousMap T) :
    ‖f.toBoundedFunHom‖ = ‖f‖ :=
  le_antisymm
    ((BoundedFun.norm_le (norm_nonneg f)).mpr fun x ↦ f.norm_coe_le_norm x)
    ((norm_le (norm_nonneg f.toBoundedFunHom)).mpr fun x ↦ f.toBoundedFunHom.norm_coe_le_norm x)

end NormedPositivePeriod

section TrigTestFunctions

/-- Scoped positivity fact `0 < 2 * Real.pi` for the standard `2π`-periodic circle. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The `2π`-periodic cosine function in `PeriodicContinuousMap (2 * Real.pi)`. -/
@[expose] noncomputable def cosTwoPi : PeriodicContinuousMap (2 * Real.pi) :=
  ofPeriodic Real.cos Real.cos_periodic Real.continuous_cos

@[simp, grind =]
theorem cosTwoPi_apply (x : ℝ) : cosTwoPi x = Real.cos x := rfl

/-- The `2π`-periodic sine function in `PeriodicContinuousMap (2 * Real.pi)`. -/
@[expose] noncomputable def sinTwoPi : PeriodicContinuousMap (2 * Real.pi) :=
  ofPeriodic Real.sin Real.sin_periodic Real.continuous_sin

@[simp, grind =]
theorem sinTwoPi_apply (x : ℝ) : sinTwoPi x = Real.sin x := rfl

end TrigTestFunctions

end PeriodicContinuousMap

open scoped PeriodicContinuousMap

/-! ### 2. $P$-Statistical Trigonometric Korovkin Theorem -/

namespace PositiveLinearMap

private lemma nontrivial_addCircle_twoPi : Nontrivial (AddCircle (2 * Real.pi)) := by
  refine ⟨⟨0, (Real.pi : AddCircle (2 * Real.pi)), fun h ↦ ?_⟩⟩
  rw [eq_comm, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul] at hn
  have hmul : (2 * (n : ℝ)) * Real.pi = 1 * Real.pi := by linarith
  have h2n : 2 * (n : ℝ) = 1 := mul_right_cancel₀ Real.pi_pos.ne' hmul
  have h2nz : (2 : ℤ) * n = 1 := by exact_mod_cast h2n
  omega

private noncomputable def trigKorovkinPsi : Fin 3 → C(AddCircle (2 * Real.pi), ℝ) :=
  ![1, PeriodicContinuousMap.cosTwoPi.equivAddCircle,
    PeriodicContinuousMap.sinTwoPi.equivAddCircle]

private noncomputable def trigKorovkinG : Fin 3 → C(AddCircle (2 * Real.pi), ℝ) :=
  ![1, -PeriodicContinuousMap.cosTwoPi.equivAddCircle,
    -PeriodicContinuousMap.sinTwoPi.equivAddCircle]

private lemma trigKorovkin_kernel_eq (s t : ℝ) :
    ∑ i : Fin 3, trigKorovkinG i (s : AddCircle (2 * Real.pi)) *
      trigKorovkinPsi i (t : AddCircle (2 * Real.pi)) = 1 - Real.cos (t - s) := by
  dsimp only [trigKorovkinG, trigKorovkinPsi]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, ContinuousMap.one_apply, ContinuousMap.neg_apply,
    PeriodicContinuousMap.equivAddCircle_coe, PeriodicContinuousMap.cosTwoPi_apply,
    PeriodicContinuousMap.sinTwoPi_apply]
  rw [Real.cos_sub]
  ring

private lemma trigKorovkin_nonneg (x y : AddCircle (2 * Real.pi)) :
    0 ≤ ∑ i : Fin 3, trigKorovkinG i x * trigKorovkinPsi i y := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) y
  change 0 ≤ ∑ i : Fin 3, trigKorovkinG i (s : AddCircle (2 * Real.pi)) *
    trigKorovkinPsi i (t : AddCircle (2 * Real.pi))
  rw [trigKorovkin_kernel_eq]
  linarith [Real.cos_le_one (t - s)]

private lemma trigKorovkin_zero_iff (x y : AddCircle (2 * Real.pi)) :
    ∑ i : Fin 3, trigKorovkinG i x * trigKorovkinPsi i y = 0 ↔ y = x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) y
  change (∑ i : Fin 3, trigKorovkinG i (s : AddCircle (2 * Real.pi)) *
      trigKorovkinPsi i (t : AddCircle (2 * Real.pi))) =
      0 ↔ (t : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi))
  rw [trigKorovkin_kernel_eq, sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
  change (∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = t - s) ↔
    (QuotientAddGroup.mk t : AddCircle (2 * Real.pi)) = QuotientAddGroup.mk s
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, neg_add_eq_sub]

/-- **$P$-Statistical Trigonometric Korovkin Theorem (Bounded Codomain)**: If positive linear
operators `T j : PeriodicContinuousMap (2 * Real.pi) →ₚ[ℝ] BoundedFun Y` satisfy
`T j (ψ i) →_{st_P} (ψ i) ∘ π` for `ψ i ∈ {1, cos, sin}`, then `T j f →_{st_P} f ∘ π`
uniformly on `Y` for every `f : PeriodicContinuousMap (2 * Real.pi)`. -/
theorem tendstoPStat_periodic_twoPi_boundedFun {Y : Type*} {P : PowerSeriesMethod}
    (T : ℕ → PeriodicContinuousMap (2 * Real.pi) →ₚ[ℝ] BoundedFun Y) (π : Y → ℝ)
    (h1 : P.TendstoPStat (fun j ↦ T j 1)
      (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π 1))
    (hcos : P.TendstoPStat (fun j ↦ T j .cosTwoPi)
      (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π .cosTwoPi))
    (hsin : P.TendstoPStat (fun j ↦ T j .sinTwoPi)
      (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π .sinTwoPi))
    (f : PeriodicContinuousMap (2 * Real.pi)) :
    P.TendstoPStat (fun j ↦ T j f)
      (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π f) := by
  let _ : Nontrivial (AddCircle (2 * Real.pi)) := nontrivial_addCircle_twoPi
  let S : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] BoundedFun Y :=
    fun j ↦ (T j).comp PeriodicContinuousMap.ofAddCirclePosHom
  let πbar : Y → AddCircle (2 * Real.pi) := fun y ↦ (π y : AddCircle (2 * Real.pi))
  have hcomp_eq : ∀ u : PeriodicContinuousMap (2 * Real.pi),
      BoundedFun.ofContinuousMapComp πbar u.equivAddCircle =
        PeriodicContinuousMap.compToBoundedFun π u := fun u ↦ BoundedFun.ext fun y ↦ by
    simp [πbar]
  have hS_eq : ∀ j (u : PeriodicContinuousMap (2 * Real.pi)), S j u.equivAddCircle = T j u :=
    fun _ _ ↦ BoundedFun.ext fun _ ↦ rfl
  have hS1_eq : ∀ j, S j 1 = T j 1 := fun _ ↦ BoundedFun.ext fun _ ↦ rfl
  have hconv : ∀ i : Fin 3,
      P.TendstoPStat (fun j ↦ S j (trigKorovkinPsi i))
        (BoundedFun.ofContinuousMapComp πbar (trigKorovkinPsi i)) := by
    intro i
    fin_cases i
    · have hcomp1 : BoundedFun.ofContinuousMapComp πbar (1 : C(AddCircle (2 * Real.pi), ℝ)) =
          PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π 1 := by
        rw [← PeriodicContinuousMap.equivAddCircle_one]
        exact hcomp_eq 1
      simpa [trigKorovkinPsi, hS1_eq, hcomp1] using h1
    · simpa [trigKorovkinPsi, hS_eq, hcomp_eq] using hcos
    · simpa [trigKorovkinPsi, hS_eq, hcomp_eq] using hsin
  have hmain := tendstoPStat_of_korovkin_boundedFun S πbar trigKorovkinPsi trigKorovkinG
    trigKorovkin_nonneg trigKorovkin_zero_iff hconv f.equivAddCircle
  simpa [hS_eq, hcomp_eq] using hmain

/-- **$P$-Statistical Trigonometric Korovkin Theorem (Periodic Codomain)**: For positive linear
operators `T j` on `PeriodicContinuousMap (2 * Real.pi)`, $P$-statistical convergence on
`{1, cos, sin}` implies $P$-statistical convergence on all of `PeriodicContinuousMap (2 * Real.pi)`.
-/
theorem tendstoPStat_periodic_twoPi {P : PowerSeriesMethod}
    (T : ℕ → PeriodicContinuousMap (2 * Real.pi) →ₚ[ℝ] PeriodicContinuousMap (2 * Real.pi))
    (h1 : P.TendstoPStat (fun j ↦ T j 1) 1)
    (hcos : P.TendstoPStat (fun j ↦ T j .cosTwoPi) .cosTwoPi)
    (hsin : P.TendstoPStat (fun j ↦ T j .sinTwoPi) .sinTwoPi)
    (f : PeriodicContinuousMap (2 * Real.pi)) :
    P.TendstoPStat (fun j ↦ T j f) f := by
  have hiff : ∀ (u : ℕ → PeriodicContinuousMap (2 * Real.pi))
      (L : PeriodicContinuousMap (2 * Real.pi)),
      P.TendstoPStat (fun j ↦ (u j).toBoundedFunHom) L.toBoundedFunHom ↔ P.TendstoPStat u L := by
    intro u L
    simp [PaperLib.PowerSeriesMethod.tendstoPStat_def, dist_eq_norm, ← map_sub,
      PeriodicContinuousMap.norm_toBoundedFunHom]
  refine (hiff (fun j ↦ T j f) f).mp ?_
  exact tendstoPStat_periodic_twoPi_boundedFun
    (fun j ↦ PeriodicContinuousMap.toBoundedFunHom.comp (T j)) id
    ((hiff _ _).mpr h1) ((hiff _ _).mpr hcos) ((hiff _ _).mpr hsin) f

/-- Full equivalence of the $P$-statistical trigonometric Korovkin test conditions on
`PeriodicContinuousMap (2 * Real.pi)`. -/
theorem forall_tendstoPStat_iff_periodic_twoPi {P : PowerSeriesMethod}
    (T : ℕ → PeriodicContinuousMap (2 * Real.pi) →ₚ[ℝ] PeriodicContinuousMap (2 * Real.pi)) :
    (∀ f : PeriodicContinuousMap (2 * Real.pi), P.TendstoPStat (fun j ↦ T j f) f) ↔
      P.TendstoPStat (fun j ↦ T j 1) 1 ∧
      P.TendstoPStat (fun j ↦ T j .cosTwoPi) .cosTwoPi ∧
      P.TendstoPStat (fun j ↦ T j .sinTwoPi) .sinTwoPi :=
  ⟨fun h ↦ ⟨h 1, h .cosTwoPi, h .sinTwoPi⟩,
    fun ⟨h1, hcos, hsin⟩ f ↦ tendstoPStat_periodic_twoPi T h1 hcos hsin f⟩

/-- Full equivalence of the $P$-statistical trigonometric Korovkin test conditions on
`BoundedFun Y` relative to `π : Y → ℝ`. -/
theorem forall_tendstoPStat_iff_periodic_twoPi_boundedFun {Y : Type*} {P : PowerSeriesMethod}
    (T : ℕ → PeriodicContinuousMap (2 * Real.pi) →ₚ[ℝ] BoundedFun Y) (π : Y → ℝ) :
    (∀ f : PeriodicContinuousMap (2 * Real.pi),
        P.TendstoPStat (fun j ↦ T j f)
          (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π f)) ↔
      P.TendstoPStat (fun j ↦ T j 1)
        (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π 1) ∧
      P.TendstoPStat (fun j ↦ T j .cosTwoPi)
        (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π .cosTwoPi) ∧
      P.TendstoPStat (fun j ↦ T j .sinTwoPi)
        (PeriodicContinuousMap.compToBoundedFun (T := 2 * Real.pi) π .sinTwoPi) :=
  ⟨fun h ↦ ⟨h 1, h .cosTwoPi, h .sinTwoPi⟩,
    fun ⟨h1, hcos, hsin⟩ f ↦ tendstoPStat_periodic_twoPi_boundedFun T π h1 hcos hsin f⟩

end PositiveLinearMap

/-! ### 3. Concrete Examples, Sharpness, and Parity Operators -/

namespace BoundedFun

/-- Concrete example showing `BoundedFun ℝ` strictly extends `C(ℝ, ℝ)`: the indicator of `{0}`. -/
theorem exists_not_continuous_indicator_zero :
    ∃ f : BoundedFun ℝ, ¬ Continuous (f : ℝ → ℝ) := by
  let fFun : ℝ → ℝ := Set.indicator {(0 : ℝ)} fun _ ↦ (1 : ℝ)
  have hf_bnd : ∀ x : ℝ, |fFun x| ≤ 1 := fun x ↦ by
    dsimp [fFun]
    by_cases hx : x = 0 <;> simp [hx]
  let f : BoundedFun ℝ := ofBounded fFun 1 hf_bnd
  refine ⟨f, fun hcont ↦ ?_⟩
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf0 : f 0 = 1 := by dsimp only [f, fFun]; simp
  have hlim : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have hlim' := (hcont.tendsto 0).comp hdiv
    rw [hf0] at hlim'
    exact hlim'
  have hzero : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by
      have hne : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
      dsimp only [f, fFun]
      rw [ofBounded_apply, Set.indicator_of_notMem (by simpa using hne)]
  exact one_ne_zero (tendsto_nhds_unique hlim hzero)

end BoundedFun

namespace PositiveLinearMap

/-- Sharpness of `[Nontrivial X]` in `exists_hasPDensity_one_bddAbove_opNorm_continuous`: on
`Unit`, the operators `T j f = j • f` fix the zero test function with vanishing kernel yet have
unbounded operator norms `‖T j‖ = j`. -/
theorem exists_subsingleton_unbounded_fixes_korovkin :
    ∃ (T : ℕ → C(Unit, ℝ) →ₚ[ℝ] C(Unit, ℝ)) (ψ g : Fin 1 → C(Unit, ℝ)),
      (∀ x y : Unit, 0 ≤ ∑ i : Fin 1, g i x * ψ i y) ∧
      (∀ x y : Unit, ∑ i : Fin 1, g i x * ψ i y = 0 ↔ y = x) ∧
      (∀ (P : PowerSeriesMethod) (i : Fin 1), P.TendstoPStat (fun j ↦ T j (ψ i)) (ψ i)) ∧
      ∀ A : ℝ, ∃ j : ℕ, A < ‖(T j).toContinuousLinearMapOfCompact‖ := by
  let T : ℕ → C(Unit, ℝ) →ₚ[ℝ] C(Unit, ℝ) := fun j ↦
    { toFun := fun f ↦ (j : ℝ) • f
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ smul_comm _ _ _
      monotone' := fun _ _ h x ↦ mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg j) }
  refine ⟨T, 0, 0, fun _ _ ↦ by simp, fun x y ↦ by simp [Subsingleton.elim y x],
    fun P i ↦ ?_, fun A ↦ ?_⟩
  · simp only [Pi.zero_apply, map_zero]
    intro ε hε
    exact P.hasPDensity_empty.zero_of_subset fun j hj ↦ by
      simp only [mem_ofPred_eq, dist_self] at hj; linarith
  · obtain ⟨j, hj⟩ := exists_nat_gt A
    refine ⟨j, ?_⟩
    rw [opNorm_toContinuousLinearMapOfCompact]
    have hnorm : ‖T j 1‖ = (j : ℝ) := by
      have h1 : T j 1 = (j : ℝ) • (1 : C(Unit, ℝ)) := rfl
      rw [h1, norm_smul, norm_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j), mul_one]
    linarith

/-- Concrete unbounded-norm positive operator sequence on `C([0, 1], ℝ)`:
`parityBernsteinOp j = (1 + η_j) • bernsteinPosLinearMap j` where `η_{2k} = 2k` and `η_{2k+1} = 0`.
-/
@[expose] noncomputable def parityBernsteinOp (j : ℕ) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) where
  toFun f := (1 + if Even j then (j : ℝ) else 0) • bernsteinPosLinearMap j f
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by rw [map_smul, smul_comm]; rfl
  monotone' _ _ h x := mul_le_mul_of_nonneg_left ((bernsteinPosLinearMap j).monotone h x)
    (by split_ifs <;> positivity)

@[simp, grind =]
theorem parityBernsteinOp_apply (j : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    parityBernsteinOp j f x =
      (1 + if Even j then (j : ℝ) else 0) * bernsteinPosLinearMap j f x := rfl

@[simp, grind =]
theorem norm_parityBernsteinOp_one (j : ℕ) :
    ‖parityBernsteinOp j 1‖ = 1 + if Even j then (j : ℝ) else 0 := by
  have hnn : 0 ≤ 1 + if Even j then (j : ℝ) else 0 := by split_ifs <;> positivity
  have h1 : parityBernsteinOp j 1 =
      (1 + if Even j then (j : ℝ) else 0) • (1 : C(unitInterval, ℝ)) :=
    ContinuousMap.ext fun x ↦ by simp
  rw [h1, norm_smul, norm_one, Real.norm_eq_abs, abs_of_nonneg hnn, mul_one]

/-- Exact operator norm of `parityBernsteinOp j` on `C([0, 1], ℝ)`. -/
theorem opNorm_parityBernsteinOp (j : ℕ) :
    ‖(parityBernsteinOp j).toContinuousLinearMapOfCompact‖ =
      1 + if Even j then (j : ℝ) else 0 := by
  rw [opNorm_toContinuousLinearMapOfCompact, norm_parityBernsteinOp_one]

/-- `parityBernsteinOp` has unbounded operator norms and diverges in the ordinary sense at `1`. -/
theorem parityBernsteinOp_not_tendsto :
    (∀ A : ℝ, ∃ j : ℕ, A < ‖(parityBernsteinOp j).toContinuousLinearMapOfCompact‖) ∧
      ¬ ∃ L : C(unitInterval, ℝ), Tendsto (fun j ↦ parityBernsteinOp j 1) atTop (𝓝 L) := by
  refine ⟨fun A ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt A
    refine ⟨2 * k, ?_⟩
    rw [opNorm_parityBernsteinOp, ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k) h,
      Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · rintro ⟨L, hL⟩
    have hnorm : Tendsto (fun j ↦ ‖parityBernsteinOp j 1‖) atTop (𝓝 ‖L‖) := hL.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 zero_lt_one
    obtain ⟨k, hk⟩ := exists_nat_gt (max (‖L‖ + 2) (N : ℝ))
    have hge : N ≤ 2 * k := by
      have hkN : (N : ℝ) < k := (le_max_right _ _).trans_lt hk
      have hN_lt : N < k := by exact_mod_cast hkN
      omega
    have hdist := hN (2 * k) hge
    have hnorm2k : ‖parityBernsteinOp (2 * k) 1‖ = 1 + (2 * (k : ℝ)) := by
      rw [← opNorm_toContinuousLinearMapOfCompact, opNorm_parityBernsteinOp,
        ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k) h, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.dist_eq, hnorm2k] at hdist
    have hk_lt : ‖L‖ + 2 < k := (le_max_left _ _).trans_lt hk
    linarith [(abs_lt.mp hdist).2]

private lemma parityBernsteinOp_tendstoPStat_of_tendsto (g : C(unitInterval, ℝ))
    (hg : Tendsto (fun j ↦ bernsteinPosLinearMap j g) atTop (𝓝 g)) :
    PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j g) g := by
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg) ε hε
  have hsub : {j : ℕ | ε ≤ dist (parityBernsteinOp j g) g} ⊆
      {j : ℕ | Even j} ∪ {j : ℕ | j < N} := fun j hj ↦ by
    by_cases hjE : Even j
    · exact Or.inl hjE
    · refine Or.inr ?_
      by_contra hge
      have hB : dist (bernsteinPosLinearMap j g) g < ε := hN j (not_lt.mp hge)
      have hEq : parityBernsteinOp j g = bernsteinPosLinearMap j g :=
        ContinuousMap.ext fun x ↦ by simp [hjE]
      rw [mem_ofPred_eq, hEq] at hj
      linarith
  exact (PowerSeriesMethod.parityMethod_hasPDensity_even_zero.union_zero
    (PowerSeriesMethod.isRegular_parityMethod.hasPDensity_finite_zero
      (Set.finite_lt_nat N))).zero_of_subset hsub

/-- Despite its unbounded even-index perturbation, `parityBernsteinOp` converges `parityMethod`-
statistically to the identity on every `f : C([0, 1], ℝ)`. -/
theorem parityBernsteinOp_tendstoPStat (f : C(unitInterval, ℝ)) :
    PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j f) f := by
  have h1 : PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j 1) 1 :=
    parityBernsteinOp_tendstoPStat_of_tendsto 1 (by simp)
  have hτ : PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j (ContinuousMap.restrict unitInterval (.id ℝ)))
      (ContinuousMap.restrict unitInterval (.id ℝ)) :=
    parityBernsteinOp_tendstoPStat_of_tendsto _ (tendsto_bernsteinPosLinearMap _)
  have hτ2 : PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2))
      (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) :=
    parityBernsteinOp_tendstoPStat_of_tendsto _ (tendsto_bernsteinPosLinearMap _)
  have hNontriv : Nontrivial unitInterval :=
    ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by simp⟩⟩
  let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  let ψs : Fin 3 → C(unitInterval, ℝ) := ![1, τ, τ ^ 2]
  let gs : Fin 3 → C(unitInterval, ℝ) := ![τ ^ 2, (-2 : ℝ) • τ, 1]
  have hnonneg : ∀ x y : unitInterval, 0 ≤ ∑ i : Fin 3, gs i x * ψs i y := fun x y ↦ by
    have heq : (∑ i : Fin 3, gs i x * ψs i y) = ((y : ℝ) - x) ^ 2 := by
      dsimp only [gs, ψs, τ]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.pow_apply,
        ContinuousMap.restrict_apply, ContinuousMap.id_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring
    rw [heq]; exact sq_nonneg _
  have hzero : ∀ x y : unitInterval, ∑ i : Fin 3, gs i x * ψs i y = 0 ↔ y = x := fun x y ↦ by
    have heq : (∑ i : Fin 3, gs i x * ψs i y) = ((y : ℝ) - x) ^ 2 := by
      dsimp only [gs, ψs, τ]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.pow_apply,
        ContinuousMap.restrict_apply, ContinuousMap.id_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring
    rw [heq, sq_eq_zero_iff, sub_eq_zero, Subtype.coe_inj]
  refine tendstoPStat_of_korovkin_continuous parityBernsteinOp ψs gs hnonneg hzero (fun i ↦ ?_) f
  fin_cases i
  · exact h1
  · exact hτ
  · exact hτ2

/-- For any `r : ℕ` and `ψ ∈ C^r([0, 1])`, the $r$-th order Taylor generalization of
`parityBernsteinOp` converges `parityMethod`-statistically uniformly to `ψ` on `[0, 1]`. -/
theorem parityBernsteinOp_taylor_tendstoPStat {r : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ r ψ (Icc 0 1)) :
    PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ taylorApproxOp 0 1 zero_lt_one r hψ (parityBernsteinOp j))
      ⟨fun x : Icc 0 1 ↦ ψ x, hψ.continuousOn.domRestrict⟩ := by
  have h1 : PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j 1) 1 :=
    parityBernsteinOp_tendstoPStat_of_tendsto 1 (by simp)
  have hτ : PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j (ContinuousMap.restrict (Icc (0 : ℝ) 1) (.id ℝ)))
      (ContinuousMap.restrict (Icc (0 : ℝ) 1) (.id ℝ)) :=
    parityBernsteinOp_tendstoPStat_of_tendsto _ (tendsto_bernsteinPosLinearMap _)
  have hτ2 : PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
      (fun j ↦ parityBernsteinOp j (ContinuousMap.restrict (Icc (0 : ℝ) 1) (.id ℝ) ^ 2))
      (ContinuousMap.restrict (Icc (0 : ℝ) 1) (.id ℝ) ^ 2) :=
    parityBernsteinOp_tendstoPStat_of_tendsto _ (tendsto_bernsteinPosLinearMap _)
  exact tendstoPStat_taylorApproxOp zero_lt_one parityBernsteinOp h1 hτ hτ2 hψ

/-- Concrete unbounded-norm positive operator sequence on `PeriodicContinuousMap (2 * Real.pi)`:
`(1 + η_j) • id` where `η_{2k} = 2k` and `η_{2k+1} = 0`. -/
@[expose] noncomputable def parityPeriodicOp (j : ℕ) :
    PeriodicContinuousMap (2 * Real.pi) →ₚ[ℝ] PeriodicContinuousMap (2 * Real.pi) where
  toFun f := (1 + if Even j then (j : ℝ) else 0) • f
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  monotone' _ _ h x := mul_le_mul_of_nonneg_left (h x) (by split_ifs <;> positivity)

@[simp, grind =]
theorem parityPeriodicOp_apply (j : ℕ) (f : PeriodicContinuousMap (2 * Real.pi)) (x : ℝ) :
    parityPeriodicOp j f x = (1 + if Even j then (j : ℝ) else 0) * f x := rfl

/-- `parityPeriodicOp` fails ordinary convergence at `1` yet converges `parityMethod`-statistically
to `f` for every `f : PeriodicContinuousMap (2 * Real.pi)`. -/
theorem parityPeriodicOp_tendstoPStat :
    (¬ ∃ L : PeriodicContinuousMap (2 * Real.pi),
        Tendsto (fun j ↦ parityPeriodicOp j 1) atTop (𝓝 L)) ∧
      ∀ f : PeriodicContinuousMap (2 * Real.pi),
        PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
          (fun j ↦ parityPeriodicOp j f) f := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hL⟩
    have hnorm : Tendsto (fun j ↦ ‖parityPeriodicOp j 1‖) atTop (𝓝 ‖L‖) := hL.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 zero_lt_one
    obtain ⟨k, hk⟩ := exists_nat_gt (max (‖L‖ + 2) (N : ℝ))
    have hge : N ≤ 2 * k := by
      have hkN : (N : ℝ) < k := (le_max_right _ _).trans_lt hk
      have hN_lt : N < k := by exact_mod_cast hkN
      omega
    have hdist := hN (2 * k) hge
    have h1 : parityPeriodicOp (2 * k) 1 = (1 + 2 * (k : ℝ)) • (1 : PeriodicContinuousMap _) :=
      PeriodicContinuousMap.ext fun x ↦ by simp
    have hnorm2k : ‖parityPeriodicOp (2 * k) 1‖ = 1 + 2 * (k : ℝ) := by
      rw [h1, norm_smul, norm_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
    rw [Real.dist_eq, hnorm2k] at hdist
    have hk_lt : ‖L‖ + 2 < k := (le_max_left _ _).trans_lt hk
    linarith [(abs_lt.mp hdist).2]
  · refine (forall_tendstoPStat_iff_periodic_twoPi parityPeriodicOp).mpr ?_
    have hfix : ∀ f : PeriodicContinuousMap (2 * Real.pi),
        PowerSeriesMethod.TendstoPStat PowerSeriesMethod.parityMethod
          (fun j ↦ parityPeriodicOp j f) f :=
      fun f ε hε ↦ PowerSeriesMethod.parityMethod_hasPDensity_even_zero.zero_of_subset fun j hj ↦ by
        simp only [mem_ofPred_eq] at hj ⊢
        by_contra hodd
        have hfe : parityPeriodicOp j f = f :=
          PeriodicContinuousMap.ext fun x ↦ by simp [hodd]
        rw [hfe, dist_self] at hj
        linarith
    exact ⟨hfix 1, hfix .cosTwoPi, hfix .sinTwoPi⟩

end PositiveLinearMap
