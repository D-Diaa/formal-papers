/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import PaperLib.AlgebraicTopology.Sphere.HairyBall
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Quillen–Suslin Sharpness Obstructions

Sharpness counterexamples showing that neither the integral-domain hypothesis on `R` nor
polynomiality of the coefficient algebra can be dropped from the Quillen–Suslin theorem:

1. **Non-domain PIR obstruction (`ZMod 6`)**: `ZMod 6` is a principal ideal ring that is not an
   integral domain, and `Ideal.span {(3 : ZMod 6)}` (as well as
   `Ideal.span {MvPolynomial.C (3 : ZMod 6)}` over `MvPolynomial σ (ZMod 6)`) is a nontrivial,
   finitely generated, projective module that is not free.
2. **Real 2-sphere algebraic tangent bundle (`AlgebraicTopology.RealSphereTangentModule`)**: over
   the smooth affine `ℝ`-algebra `RealSphereCoordRing = ℝ[x, y, z] / (x² + y² + z² - 1)`, the
   algebraic tangent module `RealSphereTangentModule = ker (sphereRadialForm)` is nontrivial,
   finitely generated, projective, and stably free (`P × A ≃ₗ[A] A³`), yet not free by the
   Brouwer–Poincaré hairy ball theorem.

## Main declarations

- `MvPolynomial.isPrincipalIdealRing_zmod_six`, `MvPolynomial.not_isDomain_zmod_six`,
  `MvPolynomial.moduleFinite_span_three_zmod_six`,
  `MvPolynomial.moduleProjective_span_three_zmod_six`,
  `MvPolynomial.nontrivial_span_three_zmod_six`, `MvPolynomial.not_free_span_three_zmod_six`,
  `MvPolynomial.moduleFinite_span_C_three_mvPolynomial_zmod_six`,
  `MvPolynomial.moduleProjective_span_C_three_mvPolynomial_zmod_six`,
  `MvPolynomial.nontrivial_span_C_three_mvPolynomial_zmod_six`,
  `MvPolynomial.not_free_span_C_three_mvPolynomial_zmod_six`,
  `MvPolynomial.not_free_span_C_three_mvPolynomial_fin_zero_zmod_six`: the `ZMod 6`
  non-domain PIR counterexample.
- `AlgebraicTopology.sphereIdeal`, `AlgebraicTopology.RealSphereCoordRing`,
  `AlgebraicTopology.sphereCoord`, `AlgebraicTopology.sphereRadialForm`,
  `AlgebraicTopology.sphereRadialSection`, `AlgebraicTopology.RealSphereTangentModule`,
  `AlgebraicTopology.instModuleFiniteRealSphereTangentModule`,
  `AlgebraicTopology.instModuleProjectiveRealSphereTangentModule`,
  `AlgebraicTopology.realSphereTangentModule_stably_free`,
  `AlgebraicTopology.instNontrivialRealSphereTangentModule`,
  `AlgebraicTopology.not_free_realSphereTangentModule`: the real 2-sphere algebraic tangent
  bundle counterexample.
-/

public section

noncomputable section

universe v

/-! ### Private Algebraic Helpers -/

section SharpnessHelpers

private def splitKerRetract {A : Type*} [CommRing A]
    {E B : Type*} [AddCommGroup E] [Module A E] [AddCommGroup B] [Module A B]
    (φ : E →ₗ[A] B) (s : B →ₗ[A] E) (hφs : φ.comp s = LinearMap.id) :
    E →ₗ[A] LinearMap.ker φ :=
  (LinearMap.id - s.comp φ).codRestrict (LinearMap.ker φ) fun x ↦ by
    have hcomp : φ (s (φ x)) = φ x := LinearMap.congr_fun hφs (φ x)
    simp [LinearMap.mem_ker, hcomp]

private theorem splitKerRetract_comp_subtype {A : Type*} [CommRing A]
    {E B : Type*} [AddCommGroup E] [Module A E] [AddCommGroup B] [Module A B]
    (φ : E →ₗ[A] B) (s : B →ₗ[A] E) (hφs : φ.comp s = LinearMap.id) :
    (splitKerRetract φ s hφs).comp (Submodule.subtype (LinearMap.ker φ)) = LinearMap.id := by
  apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
  simp [splitKerRetract, LinearMap.mem_ker.mp hx]

private def splitKerEquiv {A : Type*} [CommRing A]
    {E B : Type*} [AddCommGroup E] [Module A E] [AddCommGroup B] [Module A B]
    (φ : E →ₗ[A] B) (s : B →ₗ[A] E) (hφs : φ.comp s = LinearMap.id) :
    (LinearMap.ker φ × B) ≃ₗ[A] E := by
  have hcomp : ∀ b : B, φ (s b) = b := fun b ↦ LinearMap.congr_fun hφs b
  refine LinearEquiv.ofLinearMap
    (LinearMap.coprod (Submodule.subtype (LinearMap.ker φ)) s)
    (LinearMap.prod (splitKerRetract φ s hφs) φ) ?_ ?_
  · apply LinearMap.ext; intro x; simp [splitKerRetract]
  · apply LinearMap.ext; rintro ⟨⟨x, hx⟩, b⟩
    ext <;> simp [splitKerRetract, LinearMap.mem_ker.mp hx, hcomp]

private theorem moduleFinite_ker_of_split {A : Type*} [CommRing A]
    {E B : Type*} [AddCommGroup E] [Module A E] [AddCommGroup B] [Module A B]
    [Module.Finite A E] (φ : E →ₗ[A] B) (s : B →ₗ[A] E) (hφs : φ.comp s = LinearMap.id) :
    Module.Finite A (LinearMap.ker φ) :=
  Module.Finite.of_surjective (splitKerRetract φ s hφs)
    (Function.LeftInverse.surjective fun x ↦
      LinearMap.congr_fun (splitKerRetract_comp_subtype φ s hφs) x)

private theorem moduleProjective_ker_of_split {A : Type*} [CommRing A]
    {E B : Type*} [AddCommGroup E] [Module A E] [AddCommGroup B] [Module A B]
    [Module.Projective A E] (φ : E →ₗ[A] B) (s : B →ₗ[A] E) (hφs : φ.comp s = LinearMap.id) :
    Module.Projective A (LinearMap.ker φ) :=
  Module.Projective.of_split (Submodule.subtype (LinearMap.ker φ)) (splitKerRetract φ s hφs)
    (splitKerRetract_comp_subtype φ s hφs)

private theorem moduleProjective_span_idempotent {A : Type*} [CommRing A] {e : A}
    (he : e * e = e) : Module.Projective A (Ideal.span ({e} : Set A)) := by
  let I : Ideal A := Ideal.span {e}
  let p : A →ₗ[A] I :=
    { toFun x := ⟨x * e, Ideal.mul_mem_left I x (Ideal.subset_span (Set.mem_singleton _))⟩
      map_add' x y := Subtype.ext (add_mul x y e)
      map_smul' r x := Subtype.ext (mul_assoc r x e) }
  refine Module.Projective.of_split (Submodule.subtype I) p ?_
  apply LinearMap.ext; rintro ⟨y, hy⟩; apply Subtype.ext
  rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
  change (e * r) * e = e * r
  calc (e * r) * e = r * (e * e) := by ring
    _ = e * r := by rw [he, mul_comm]

private theorem nontrivial_span_singleton_of_ne_zero {A : Type*} [CommRing A] {e : A}
    (he0 : e ≠ 0) : Nontrivial (Ideal.span ({e} : Set A)) :=
  ⟨⟨e, Ideal.subset_span (Set.mem_singleton _)⟩, 0, fun h ↦ he0 (congrArg Subtype.val h)⟩

private theorem not_free_span_singleton_of_annihilator {A : Type*} [CommRing A] {e d : A}
    (he0 : e ≠ 0) (hd0 : d ≠ 0) (hde : d * e = 0) :
    ¬ Module.Free A (Ideal.span ({e} : Set A)) := by
  intro hfree
  let I : Ideal A := Ideal.span {e}
  let b := Module.Free.chooseBasis A I
  let ι := Module.Free.ChooseBasisIndex A I
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have _ : Subsingleton I := b.repr.toEquiv.subsingleton
    exact not_subsingleton_iff_nontrivial.mpr
      (nontrivial_span_singleton_of_ne_zero he0) inferInstance
  obtain ⟨i₀⟩ := hne
  have hdbi : d • b i₀ = 0 := by
    rcases Ideal.mem_span_singleton.mp (b i₀).2 with ⟨r, hr⟩
    apply Subtype.ext
    change d * (b i₀).1 = 0
    rw [hr]
    calc d * (e * r) = (d * e) * r := by ring
      _ = 0 := by rw [hde, zero_mul]
  have hcoord := congrArg (fun x ↦ b.repr x i₀) hdbi
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hcoord
  exact hd0 hcoord

end SharpnessHelpers

/-! ### Non-Domain PIR Sharpness Counterexample -/

namespace MvPolynomial

section NonDomainPIRCounterexample

private theorem C_ne_zero_zmod_six {σ : Type v} {a : ZMod 6} (ha : a ≠ 0) :
    (MvPolynomial.C a : MvPolynomial σ (ZMod 6)) ≠ 0 := fun h ↦ by
  rw [← map_zero (MvPolynomial.C : ZMod 6 →+* MvPolynomial σ (ZMod 6))] at h
  exact ha (MvPolynomial.C_injective σ (ZMod 6) h)

/-- `ZMod 6` is a principal ideal ring (as a homomorphic image of `ℤ`). -/
theorem isPrincipalIdealRing_zmod_six : IsPrincipalIdealRing (ZMod 6) :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod 6)) ZMod.intCast_surjective

/-- `ZMod 6` is not an integral domain (`2 * 3 = 0` with `2 ≠ 0` and `3 ≠ 0`). -/
theorem not_isDomain_zmod_six : ¬ IsDomain (ZMod 6) := by
  intro h
  have h23 : (2 : ZMod 6) * 3 = 0 := by decide
  rcases mul_eq_zero.mp h23 with h2 | h3
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

/-- The ideal `Ideal.span {(3 : ZMod 6)}` is a finitely generated `ZMod 6`-module. -/
theorem moduleFinite_span_three_zmod_six :
    Module.Finite (ZMod 6) (Ideal.span {(3 : ZMod 6)}) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (3 : ZMod 6))

/-- The ideal `Ideal.span {(3 : ZMod 6)}` is a projective `ZMod 6`-module (direct summand via the
idempotent `3 * 3 = 3`). -/
theorem moduleProjective_span_three_zmod_six :
    Module.Projective (ZMod 6) (Ideal.span {(3 : ZMod 6)}) :=
  moduleProjective_span_idempotent (e := (3 : ZMod 6)) (by decide)

/-- The ideal `Ideal.span {(3 : ZMod 6)}` is nontrivial (it contains `3 ≠ 0`). -/
theorem nontrivial_span_three_zmod_six : Nontrivial (Ideal.span {(3 : ZMod 6)}) :=
  nontrivial_span_singleton_of_ne_zero (e := (3 : ZMod 6)) (by decide)

/-- Over the non-domain principal ideal ring `ZMod 6`, the finitely generated projective module
`Ideal.span {(3 : ZMod 6)}` is not free, showing that the `IsDomain` hypothesis cannot be
dropped. -/
theorem not_free_span_three_zmod_six : ¬ Module.Free (ZMod 6) (Ideal.span {(3 : ZMod 6)}) :=
  not_free_span_singleton_of_annihilator (e := (3 : ZMod 6)) (d := (2 : ZMod 6))
    (by decide) (by decide) (by decide)

/-- Over `MvPolynomial σ (ZMod 6)`, the ideal `Ideal.span {MvPolynomial.C (3 : ZMod 6)}` is
finitely generated. -/
theorem moduleFinite_span_C_three_mvPolynomial_zmod_six (σ : Type v) :
    Module.Finite (MvPolynomial σ (ZMod 6))
      (Ideal.span {(MvPolynomial.C (3 : ZMod 6) : MvPolynomial σ (ZMod 6))}) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)

/-- Over `MvPolynomial σ (ZMod 6)`, the ideal `Ideal.span {MvPolynomial.C (3 : ZMod 6)}` is
projective (direct summand via the idempotent `MvPolynomial.C 3`). -/
theorem moduleProjective_span_C_three_mvPolynomial_zmod_six (σ : Type v) :
    Module.Projective (MvPolynomial σ (ZMod 6))
      (Ideal.span {(MvPolynomial.C (3 : ZMod 6) : MvPolynomial σ (ZMod 6))}) :=
  moduleProjective_span_idempotent (e := (MvPolynomial.C (3 : ZMod 6) : MvPolynomial σ (ZMod 6)))
    (by rw [← map_mul]; congr 1)

/-- Over `MvPolynomial σ (ZMod 6)`, the ideal `Ideal.span {MvPolynomial.C (3 : ZMod 6)}` is
nontrivial. -/
theorem nontrivial_span_C_three_mvPolynomial_zmod_six (σ : Type v) :
    Nontrivial (Ideal.span {(MvPolynomial.C (3 : ZMod 6) : MvPolynomial σ (ZMod 6))}) :=
  nontrivial_span_singleton_of_ne_zero (C_ne_zero_zmod_six (by decide))

/-- Over `MvPolynomial σ (ZMod 6)`, the finitely generated projective module
`Ideal.span {MvPolynomial.C (3 : ZMod 6)}` is not free, showing that the `IsDomain` hypothesis
cannot be dropped even for multivariate polynomial rings. -/
theorem not_free_span_C_three_mvPolynomial_zmod_six (σ : Type v) :
    ¬ Module.Free (MvPolynomial σ (ZMod 6))
      (Ideal.span {(MvPolynomial.C (3 : ZMod 6) : MvPolynomial σ (ZMod 6))}) :=
  not_free_span_singleton_of_annihilator
    (d := (MvPolynomial.C (2 : ZMod 6) : MvPolynomial σ (ZMod 6)))
    (C_ne_zero_zmod_six (by decide)) (C_ne_zero_zmod_six (by decide)) (by
      rw [← map_mul]
      have h23 : (2 : ZMod 6) * 3 = 0 := by decide
      rw [h23, map_zero])

/-- Specialization of `MvPolynomial.not_free_span_C_three_mvPolynomial_zmod_six` to `Fin 0`
variables (`MvPolynomial (Fin 0) (ZMod 6)`). -/
theorem not_free_span_C_three_mvPolynomial_fin_zero_zmod_six :
    ¬ Module.Free (MvPolynomial (Fin 0) (ZMod 6))
      (Ideal.span {(MvPolynomial.C (3 : ZMod 6) : MvPolynomial (Fin 0) (ZMod 6))}) :=
  not_free_span_C_three_mvPolynomial_zmod_six (Fin 0)

end NonDomainPIRCounterexample

end MvPolynomial

/-! ### Real 2-Sphere Tangent Bundle Sharpness Counterexample -/

namespace AlgebraicTopology

open scoped RealInnerProductSpace

/-- The principal ideal `(X₀² + X₁² + X₂² - 1)` in `ℝ[X₀, X₁, X₂]` cutting out the real unit
2-sphere. -/
def sphereIdeal : Ideal (MvPolynomial (Fin 3) ℝ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1}

/-- Explicit definition of `AlgebraicTopology.sphereIdeal`. -/
theorem sphereIdeal_def :
    sphereIdeal =
      Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1} := by
  rfl

/-- The coordinate ring `ℝ[x, y, z] / (x² + y² + z² - 1)` of the real unit 2-sphere. -/
abbrev RealSphereCoordRing : Type := MvPolynomial (Fin 3) ℝ ⧸ sphereIdeal

/-- The `i`-th coordinate function on the real 2-sphere in `RealSphereCoordRing`. -/
def sphereCoord (i : Fin 3) : RealSphereCoordRing :=
  Ideal.Quotient.mk sphereIdeal (MvPolynomial.X i)

/-- Explicit definition of `AlgebraicTopology.sphereCoord`. -/
theorem sphereCoord_def (i : Fin 3) :
    sphereCoord i = Ideal.Quotient.mk sphereIdeal (MvPolynomial.X i) := by rfl

/-- The defining sphere relation `x̄² + ȳ² + z̄² = 1` in `RealSphereCoordRing`. -/
@[simp, grind =]
theorem sphereCoord_sum_sq :
    sphereCoord 0 ^ 2 + sphereCoord 1 ^ 2 + sphereCoord 2 ^ 2 = 1 := by
  have hzero :
      Ideal.Quotient.mk sphereIdeal
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [map_sub, map_add, map_add, map_pow, map_pow, map_pow, map_one, sub_eq_zero] at hzero
  exact hzero

/-- The radial linear form `f ↦ x̄ * f 0 + ȳ * f 1 + z̄ * f 2` on `Fin 3 → RealSphereCoordRing`. -/
def sphereRadialForm :
    (Fin 3 → RealSphereCoordRing) →ₗ[RealSphereCoordRing] RealSphereCoordRing where
  toFun f := sphereCoord 0 * f 0 + sphereCoord 1 * f 1 + sphereCoord 2 * f 2
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' a f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Explicit underlying function of `AlgebraicTopology.sphereRadialForm`. -/
theorem sphereRadialForm_def :
    (sphereRadialForm : (Fin 3 → RealSphereCoordRing) → RealSphereCoordRing) =
      fun f ↦ sphereCoord 0 * f 0 + sphereCoord 1 * f 1 + sphereCoord 2 * f 2 := by rfl

/-- Evaluation formula for `AlgebraicTopology.sphereRadialForm`. -/
@[simp, grind =]
theorem sphereRadialForm_apply (f : Fin 3 → RealSphereCoordRing) :
    sphereRadialForm f = sphereCoord 0 * f 0 + sphereCoord 1 * f 1 + sphereCoord 2 * f 2 := by rfl

/-- The radial splitting section `a ↦ ![a * x̄, a * ȳ, a * z̄]` of `sphereRadialForm`. -/
def sphereRadialSection :
    RealSphereCoordRing →ₗ[RealSphereCoordRing] (Fin 3 → RealSphereCoordRing) where
  toFun a i := a * sphereCoord i
  map_add' a b := by ext i; simp [add_mul]
  map_smul' r a := by ext i; simp [mul_assoc]

/-- Explicit underlying function of `AlgebraicTopology.sphereRadialSection`. -/
theorem sphereRadialSection_def :
    (sphereRadialSection : RealSphereCoordRing → Fin 3 → RealSphereCoordRing) =
      fun a i ↦ a * sphereCoord i := by rfl

/-- Component evaluation formula for `AlgebraicTopology.sphereRadialSection`. -/
@[simp, grind =]
theorem sphereRadialSection_apply (a : RealSphereCoordRing) (i : Fin 3) :
    sphereRadialSection a i = a * sphereCoord i := by rfl

/-- Evaluating `sphereRadialForm` on `sphereRadialSection a` recovers `a`. -/
@[grind =]
theorem sphereRadialForm_sphereRadialSection (a : RealSphereCoordRing) :
    sphereRadialForm (sphereRadialSection a) = a := by
  simp only [sphereRadialForm_apply, sphereRadialSection_apply]
  calc sphereCoord 0 * (a * sphereCoord 0) + sphereCoord 1 * (a * sphereCoord 1) +
        sphereCoord 2 * (a * sphereCoord 2)
      = a * (sphereCoord 0 ^ 2 + sphereCoord 1 ^ 2 + sphereCoord 2 ^ 2) := by ring
    _ = a := by rw [sphereCoord_sum_sq, mul_one]

/-- `sphereRadialSection` is a right inverse to `sphereRadialForm`. -/
@[simp, grind =]
theorem sphereRadialForm_comp_sphereRadialSection :
    sphereRadialForm.comp sphereRadialSection = LinearMap.id :=
  LinearMap.ext sphereRadialForm_sphereRadialSection

/-- The algebraic tangent module `P = ker (sphereRadialForm)` of the real 2-sphere over
`RealSphereCoordRing`: a finitely generated, stably free, projective module that is not free. -/
abbrev RealSphereTangentModule : Type := LinearMap.ker sphereRadialForm

/-- `RealSphereTangentModule` is finitely generated over `RealSphereCoordRing`. -/
scoped instance instModuleFiniteRealSphereTangentModule :
    Module.Finite RealSphereCoordRing RealSphereTangentModule :=
  moduleFinite_ker_of_split sphereRadialForm sphereRadialSection
    sphereRadialForm_comp_sphereRadialSection

/-- `RealSphereTangentModule` is projective over `RealSphereCoordRing`. -/
scoped instance instModuleProjectiveRealSphereTangentModule :
    Module.Projective RealSphereCoordRing RealSphereTangentModule :=
  moduleProjective_ker_of_split sphereRadialForm sphereRadialSection
    sphereRadialForm_comp_sphereRadialSection

/-- `RealSphereTangentModule` is stably free: `P × A ≃ₗ[A] A³`. -/
theorem realSphereTangentModule_stably_free :
    Nonempty ((RealSphereTangentModule × RealSphereCoordRing) ≃ₗ[RealSphereCoordRing]
      (Fin 3 → RealSphereCoordRing)) :=
  ⟨splitKerEquiv sphereRadialForm sphereRadialSection sphereRadialForm_comp_sphereRadialSection⟩

private def sphereEval (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    RealSphereCoordRing →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ sphereIdeal
    (MvPolynomial.aeval fun i : Fin 3 ↦ (p : EuclideanSpace ℝ (Fin 3)) i) fun f hf ↦ by
      rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
      rw [map_mul]
      have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hsq : ∑ i : Fin 3, ((p : EuclideanSpace ℝ (Fin 3)) i) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
        simp only [hnorm, one_pow, Real.norm_eq_abs, sq_abs] at h
        exact h.symm
      rw [Fin.sum_univ_three] at hsq
      have hvanish :
          MvPolynomial.aeval (fun i : Fin 3 ↦ (p : EuclideanSpace ℝ (Fin 3)) i)
            (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1 :
              MvPolynomial (Fin 3) ℝ) = 0 := by
        simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]; linarith
      rw [hvanish, zero_mul]

private theorem sphereEval_sphereCoord (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (i : Fin 3) : sphereEval p (sphereCoord i) = (p : EuclideanSpace ℝ (Fin 3)) i := by
  simp [sphereEval, sphereCoord]

private theorem continuous_sphereEval (a : RealSphereCoordRing) :
    Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ sphereEval p a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  have heq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      sphereEval p (Ideal.Quotient.mk sphereIdeal f)) =
      fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        MvPolynomial.aeval (fun i : Fin 3 ↦ (p : EuclideanSpace ℝ (Fin 3)) i) f := by
    ext p; simp [sphereEval]
  rw [heq]; clear heq
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact continuous_const
  | add g h hg hh => simp only [map_add]; exact hg.add hh
  | mul_X g i hg =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hg.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val)

/-- `RealSphereTangentModule` is nontrivial (witnessed by the algebraic tangent vector
`(-ȳ, x̄, 0)`). -/
scoped instance instNontrivialRealSphereTangentModule : Nontrivial RealSphereTangentModule := by
  let v : RealSphereTangentModule :=
    ⟨fun | 0 => -sphereCoord 1 | 1 => sphereCoord 0 | 2 => 0, by
      simp only [LinearMap.mem_ker, sphereRadialForm_apply]; ring⟩
  refine ⟨v, 0, fun hv ↦ ?_⟩
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : sphereEval p₀ (v.1 1) = 0 := by rw [hv]; simp
  have h2 : sphereEval p₀ (v.1 1) = 1 := by
    change sphereEval p₀ (sphereCoord 0) = 1
    rw [sphereEval_sphereCoord]; simp [p₀]
  linarith

/-- The finitely generated, stably free, projective algebraic tangent module
`RealSphereTangentModule` over the smooth affine `ℝ`-algebra `RealSphereCoordRing` is not free,
since a basis element would induce a nowhere-vanishing continuous tangent vector field on `S²`,
contradicting the Brouwer–Poincaré hairy ball theorem. -/
theorem not_free_realSphereTangentModule :
    ¬ Module.Free RealSphereCoordRing RealSphereTangentModule := by
  intro hfree
  let b := Module.Free.chooseBasis RealSphereCoordRing RealSphereTangentModule
  let ι := Module.Free.ChooseBasisIndex RealSphereCoordRing RealSphereTangentModule
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have _ : Subsingleton RealSphereTangentModule := b.repr.toEquiv.subsingleton
    exact not_subsingleton_iff_nontrivial.mpr instNontrivialRealSphereTangentModule inferInstance
  obtain ⟨i₀⟩ := hne
  let v : RealSphereTangentModule := b i₀
  let retract : (Fin 3 → RealSphereCoordRing) →ₗ[RealSphereCoordRing] RealSphereTangentModule :=
    splitKerRetract sphereRadialForm sphereRadialSection sphereRadialForm_comp_sphereRadialSection
  let coordMap : (Fin 3 → RealSphereCoordRing) →ₗ[RealSphereCoordRing] RealSphereCoordRing :=
    (b.coord i₀).comp retract
  let c : Fin 3 → RealSphereCoordRing := fun j ↦ coordMap (Pi.single j 1)
  have hsum : ∑ j : Fin 3, v.1 j * c j = 1 := by
    have hv_eq : v.1 = ∑ j : Fin 3, v.1 j • Pi.single j (1 : RealSphereCoordRing) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hretract_v : retract v.1 = v :=
      LinearMap.congr_fun
        (splitKerRetract_comp_subtype sphereRadialForm sphereRadialSection
          sphereRadialForm_comp_sphereRadialSection) v
    have h1 : coordMap v.1 = 1 := by
      simp only [coordMap, LinearMap.comp_apply, hretract_v, v, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [hv_eq, map_sum] at h1
    simpa [c, smul_eq_mul] using h1
  let V : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ sphereEval p (v.1 j))
  refine TauCeti.not_exists_isNowhereVanishingSphereTangentField_fin_three
    ⟨V, TauCeti.isNowhereVanishingSphereTangentField_iff.mpr
      ⟨TauCeti.isSphereTangentField_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_sphereEval (v.1 j))
  · intro p
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hvker : sphereCoord 0 * v.1 0 + sphereCoord 1 * v.1 1 + sphereCoord 2 * v.1 2 = 0 :=
      LinearMap.mem_ker.mp v.2
    have hev := congrArg (sphereEval p) hvker
    simp only [map_add, map_mul, map_zero, sphereEval_sphereCoord] at hev
    simpa [V, real_inner_eq_re_inner, mul_comm] using hev
  · intro p hp
    have hvzero : ∀ j : Fin 3, sphereEval p (v.1 j) = 0 := fun j ↦ by
      have h := congrFun (congrArg WithLp.ofLp hp) j
      simpa [V] using h
    have h1 := congrArg (sphereEval p) hsum
    simp only [map_sum, map_mul, map_one, hvzero, zero_mul, Finset.sum_const_zero] at h1
    exact zero_ne_one h1

end AlgebraicTopology

end
