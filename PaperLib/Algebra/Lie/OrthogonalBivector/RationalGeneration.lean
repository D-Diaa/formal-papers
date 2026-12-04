/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.OrthogonalBivector.SubalgebraGeneration

import PaperLib.Algebra.Lie.OrthogonalBivector.GaloisDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Arbitrary-Extension Unipotent Generation and Dimension-Four Sharpness

Completes the general field-extension theory of `PaperLib.Algebra.Lie.OrthogonalBivector`:

1. **Tower scalar-extension descent**: transports `skewAdjointLieSubalgebra` membership,
   decomposable bivectors, and `eichlerRadical` along any tower `K → E → Ω` of fields via
   `TensorProduct.AlgebraTensorModule.cancelBaseChange K E Ω Ω V`.
2. **Arbitrary-extension unipotent bivector generation (`\label{thm:obv-extension-generation}`)**:
   - `PaperLib.LinearMap.BilinForm.eq_top_of_eichlerRadical_le_extensionBaseChange` (`(i)`): for
     **any** field extension `E / K` (not necessarily algebraically closed) over a perfect field
     `K` (`Invertible (2 : K)`), an isotropic `u ∈ L^⊥ \ {0}` with `u^⊥ ∩ (1 ⊗ₜ V) = ⊥` and
     `r_{B_E}(L, u) ≤ g_E` in regimes `(L = ⊥, d ≥ 5)`, `(finrank E L = 1, nd, d ≥ 6)`, or
     `(finrank E L = 2, nd, d ≥ 7)` forces `g = ⊤` (via embedding `E ↪ AlgebraicClosure E`).
   - `PaperLib.LinearMap.BilinForm.bivectorLie_mem_of_tmul_bivectorLie_mem_baseChange`,
     `PaperLib.LinearMap.BilinForm.bivectorLie_mem_of_forall_orthogonal_mem_baseChange`, and
     `PaperLib.LinearMap.BilinForm.isotropicHorospherical_le_of_eichlerRadical_le_baseChange`
     (`(ii)`): rational isotropic line reduction — over **any** field extension `E / K` (no
     perfectness, `Invertible 2`, or dimension hypotheses), if `u = c • ((1 : E) ⊗ₜ[K] u₀)`
     (`c ≠ 0`) satisfies `u ∧_{B_E} w ∈ g_E` for all `w ∈ u^⊥`, then `u₀ ∧_B y ∈ g` for all
     `y ∈ u₀^⊥`.
3. **Dimension-four phenomena and hypothesis sharpness (`\label{prop:obv-dim4-sharp}`)**:
   - `PaperLib.LinearMap.BilinForm.splitForm_fin_four_orthogonal_inf_totally_isotropic` (`(i)`):
     on split `ℚ⁴`, `e₀^⊥ ⊓ e₂^⊥ = ℚ ∙ e₀ ⊔ ℚ ∙ e₂` is totally isotropic.
   - `PaperLib.LinearMap.BilinForm.isotropicParabolic_absorbs_baseChange_eichlerRadical` (`(iii)`):
     whenever `(V, B)` (`d ≥ 3`) admits a nonzero isotropic `u₀`, rationality avoidance fails for
     `1 ⊗ₜ u₀` over every extension `E / K`, and `r_{B_E}(⊥, 1 ⊗ₜ u₀) ≤ (p_B(u₀))_E` with
     `p_B(u₀) < ⊤`.

All results are proved under standard Lean axioms.

## References

* T. A. Springer, *Linear Algebraic Groups*, Progress in Mathematics **9**, Birkhäuser Boston,
  1998, DOI `10.1007/978-0-8176-4840-4`.
* Winfried Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen
  Wissenschaften **270**, Springer-Verlag, Berlin, 1985, DOI `10.1007/978-3-642-69971-9`.
-/

public section

open scoped TensorProduct
open Module

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm (mem_orthogonal_iff orthogonal_span_singleton_eq_toLin_ker)
open PaperLib.Submodule
open PaperLib.LieSubalgebra
open PaperLib.LinearMap

/-! ### Tower scalar-extension transport and arbitrary-extension generation -/

section TowerDescent

section TowerHelpers

private noncomputable def cancelTower (K E Ω V : Type*) [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω] [AddCommGroup V] [Module K V] :
    Ω ⊗[E] (E ⊗[K] V) ≃ₗ[Ω] Ω ⊗[K] V :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange K E Ω Ω V

variable {K E Ω V : Type*} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [AddCommGroup V] [Module K V]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem cancelTower_bilin (B : BilinForm K V) (x y : Ω ⊗[E] (E ⊗[K] V)) :
    B.baseChange Ω (cancelTower K E Ω V x) (cancelTower K E Ω V y) =
      (B.baseChange E).baseChange Ω x y := by
  induction x using TensorProduct.inductionOn with
  | tmul c₁ x₀ =>
    induction y using TensorProduct.inductionOn with
    | tmul c₂ y₀ =>
      induction x₀ using TensorProduct.inductionOn with
      | tmul r₁ v₁ =>
        induction y₀ using TensorProduct.inductionOn with
        | tmul r₂ v₂ =>
          simp only [cancelTower, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            _root_.LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
            IsScalarTower.algebraMap_apply K E Ω, map_mul]
          ring
        | add _ _ hy₁ hy₂ => simp only [TensorProduct.tmul_add, map_add, hy₁, hy₂]
      | add _ _ hx₁ hx₂ =>
        simp only [TensorProduct.tmul_add, map_add, _root_.LinearMap.add_apply, hx₁, hx₂]
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => simp only [map_add, _root_.LinearMap.add_apply, hx₁, hx₂]

private noncomputable def endBaseChangeTower :
    Module.End E (E ⊗[K] V) →ₐ[E] Module.End Ω (Ω ⊗[K] V) where
  toFun T := (cancelTower K E Ω V).conj (T.baseChange Ω)
  map_one' := _root_.LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (cancelTower K E Ω V).surjective x; simp [LinearEquiv.conj_apply]
  map_mul' T₁ T₂ := _root_.LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (cancelTower K E Ω V).surjective x
    simp [LinearEquiv.conj_apply, _root_.LinearMap.baseChange_mul]
  map_zero' := _root_.LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  map_add' T₁ T₂ := _root_.LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (cancelTower K E Ω V).surjective x; simp [LinearEquiv.conj_apply]
  commutes' r := _root_.LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (cancelTower K E Ω V).surjective x
    simp only [LinearEquiv.conj_apply, _root_.LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Algebra.algebraMap_eq_smul_one,
      _root_.LinearMap.baseChange_smul, _root_.LinearMap.baseChange_one,
      _root_.LinearMap.smul_apply, one_apply_eq_self]
    exact (cancelTower K E Ω V).map_smul_of_tower r y

private theorem endBaseChangeTower_baseEnd (f : Module.End K V) :
    endBaseChangeTower (K := K) (E := E) (Ω := Ω) (f.baseChange E) = f.baseChange Ω := by
  refine _root_.LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (cancelTower K E Ω V).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul c y₀ =>
    induction y₀ using TensorProduct.inductionOn with
    | tmul r v =>
      simp [endBaseChangeTower, LinearEquiv.conj_apply, cancelTower, Algebra.smul_def]
    | add _ _ hy₁ hy₂ => simp only [TensorProduct.tmul_add, map_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

private theorem endBaseChangeTower_mem_skewAdjointBaseChange {B : BilinForm K V}
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)}
    {Y : skewAdjointLieSubalgebra (B.baseChange E)}
    (hY : Y ∈ skewAdjointBaseChangeSubalgebra E B g)
    {Z : skewAdjointLieSubalgebra (B.baseChange Ω)}
    (hZ : (Z : Module.End Ω (Ω ⊗[K] V)) =
      endBaseChangeTower (K := K) (E := E) (Ω := Ω) (Y : Module.End E (E ⊗[K] V))) :
    Z ∈ skewAdjointBaseChangeSubalgebra Ω B g := by
  rw [mem_skewAdjointBaseChangeSubalgebra_iff] at hY ⊢; rw [hZ]
  let SΩ := _root_.LieSubalgebra.lieSpan Ω (Module.End Ω (Ω ⊗[K] V))
    (Set.range fun f : g.map (skewAdjointLieSubalgebra B).incl ↦
      (f : Module.End K V).baseChange Ω)
  let φLie : Module.End E (E ⊗[K] V) →ₗ⁅E⁆ Module.End Ω (Ω ⊗[K] V) :=
    { toLinearMap := (endBaseChangeTower (K := K) (E := E) (Ω := Ω) (V := V)).toLinearMap
      map_lie' := fun {a b} ↦ by simp [Ring.lie_def, map_sub, map_mul] }
  let SE : LieSubalgebra E (Module.End E (E ⊗[K] V)) :=
    { toSubmodule := (SΩ.toSubmodule.restrictScalars E).comap φLie.toLinearMap
      lie_mem' := fun ha hb ↦ by
        change φLie ⁅_, _⁆ ∈ SΩ; rw [LieHom.map_lie]; exact SΩ.lie_mem ha hb }
  have hle : _root_.LieSubalgebra.lieSpan E (Module.End E (E ⊗[K] V))
      (Set.range fun f : g.map (skewAdjointLieSubalgebra B).incl ↦
        (f : Module.End K V).baseChange E) ≤ SE := by
    refine _root_.LieSubalgebra.lieSpan_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    change endBaseChangeTower (K := K) (E := E) (Ω := Ω) ((f : Module.End K V).baseChange E) ∈ SΩ
    rw [endBaseChangeTower_baseEnd]; exact _root_.LieSubalgebra.subset_lieSpan ⟨f, rfl⟩
  exact hle hY

private theorem bivectorLie_tower {B : BilinForm K V} (hB : B.IsSymm) (u a : E ⊗[K] V) :
    ((bivectorLie (B.baseChange Ω) (isSymm_baseChange Ω hB)
      (cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u)) (cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] a)) :
      skewAdjointLieSubalgebra (B.baseChange Ω)) : Module.End Ω (Ω ⊗[K] V)) =
      endBaseChangeTower (K := K) (E := E) (Ω := Ω)
        ((bivectorLie (B.baseChange E) (isSymm_baseChange E hB) u a :
          skewAdjointLieSubalgebra (B.baseChange E)) : Module.End E (E ⊗[K] V)) := by
  refine _root_.LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (cancelTower K E Ω V).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul c m =>
    have hL : ∀ (r : E) (v : E ⊗[K] V),
        cancelTower K E Ω V (c ⊗ₜ[E] (r • v)) =
          (c * algebraMap E Ω r) • cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] v) := by
      intro r v
      have hc : c ⊗ₜ[E] v = c • ((1 : Ω) ⊗ₜ[E] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hsmul : ∀ (a : E) (z : Ω ⊗[E] (E ⊗[K] V)),
          cancelTower K E Ω V (a • z) = a • cancelTower K E Ω V z :=
        fun a z ↦ (cancelTower K E Ω V).map_smul_of_tower a z
      rw [TensorProduct.tmul_smul, hsmul r, hc, map_smul,
        ← algebraMap_smul Ω r, smul_smul, mul_comm c]
    simp only [coe_bivectorLie, bivectorEnd_apply, endBaseChangeTower, LinearEquiv.conj_apply,
      AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, _root_.LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, _root_.LinearMap.baseChange_tmul,
      cancelTower_bilin, _root_.LinearMap.BilinForm.baseChange_tmul, one_mul,
      TensorProduct.tmul_sub, map_sub, hL, Algebra.smul_def, mul_comm c _]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

private theorem eichlerRadical_tower_le {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {L : Submodule E (E ⊗[K] V)}
    {u : E ⊗[K] V} (hu : B.baseChange E u u = 0)
    (hEich : eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra E B g)
    (huΩ : B.baseChange Ω (cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u))
      (cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u)) = 0) :
    eichlerRadical (B.baseChange Ω) (isSymm_baseChange Ω hB)
      ((L.baseChange Ω).map (cancelTower K E Ω V).toLinearMap)
      (cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u)) huΩ ≤
      skewAdjointBaseChangeSubalgebra Ω B g := by
  classical
  let LΩ := (L.baseChange Ω).map (cancelTower K E Ω V).toLinearMap
  let uΩ := cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u)
  let b := Module.Free.chooseBasis E Ω
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := E ⊗[K] V) b
  intro X hX
  obtain ⟨wΩ, hwΩ, rfl⟩ := (mem_eichlerRadical_iff _ _ _ _ _ _).mp hX
  let z := (cancelTower K E Ω V).symm wΩ
  have hz_eq : z = ∑ i ∈ (e z).support, b i ⊗ₜ[E] e z i := by
    apply e.injective
    conv_lhs => rw [← Finsupp.sum_single (e z)]
    simp [e, Finsupp.sum]
  have hwΩ_eq : wΩ = ∑ i ∈ (e z).support,
      b i • cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] e z i) := by
    have hz1 := congrArg (cancelTower K E Ω V) hz_eq
    rw [LinearEquiv.apply_symm_apply, map_sum] at hz1
    refine hz1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have htm : b i ⊗ₜ[E] e z i = b i • ((1 : Ω) ⊗ₜ[E] e z i) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htm, map_smul]
  have hcoord : ∀ (x : E ⊗[K] V) (i),
      B.baseChange E x (e z i) = b.repr ((B.baseChange E).baseChange Ω ((1 : Ω) ⊗ₜ[E] x) z) i :=
    fun x i ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c y => simp [e, mul_comm]
      | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have horth_i : ∀ i, e z i ∈ (B.baseChange E).orthogonal (L ⊔ E ∙ u) := fun i ↦
    mem_orthogonal_iff.mpr fun x hx ↦ by
      have hxΩ : cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] x) ∈ LΩ ⊔ Ω ∙ uΩ := by
        obtain ⟨l, hl, r, hr, rfl⟩ := _root_.Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hr
        rw [TensorProduct.tmul_add, map_add]
        refine _root_.Submodule.add_mem_sup
          ⟨1 ⊗ₜ[E] l, _root_.Submodule.tmul_mem_baseChange_of_mem (1 : Ω) hl, rfl⟩ ?_
        have hsmul : ∀ (a : E) (w : Ω ⊗[E] (E ⊗[K] V)),
            cancelTower K E Ω V (a • w) = a • cancelTower K E Ω V w :=
          fun a w ↦ (cancelTower K E Ω V).map_smul_of_tower a w
        rw [TensorProduct.tmul_smul, hsmul c, ← algebraMap_smul Ω c uΩ]
        exact _root_.Submodule.smul_mem _ (algebraMap E Ω c)
          (_root_.Submodule.mem_span_singleton_self uΩ)
      have h0 := (mem_orthogonal_iff.mp hwΩ) _ hxΩ
      rw [← LinearEquiv.apply_symm_apply (cancelTower K E Ω V) wΩ, cancelTower_bilin] at h0
      rw [hcoord, h0, map_zero, Finsupp.zero_apply]
  rw [hwΩ_eq]
  rw [show bivectorLie (B.baseChange Ω) (isSymm_baseChange Ω hB) uΩ
      (∑ i ∈ (e z).support, b i • cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] e z i)) =
      ∑ i ∈ (e z).support, b i • bivectorLie (B.baseChange Ω) (isSymm_baseChange Ω hB) uΩ
        (cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] e z i)) from by
    simp only [← bivectorLieLinear_apply_apply, map_sum, map_smul]]
  refine _root_.Submodule.sum_mem (skewAdjointBaseChangeSubalgebra Ω B g).toSubmodule fun i _ ↦
    _root_.LieSubalgebra.smul_mem _ (b i) ?_
  exact endBaseChangeTower_mem_skewAdjointBaseChange
    (hEich (bivectorLie_mem_eichlerRadical (B.baseChange E) (isSymm_baseChange E hB)
      L u hu (horth_i i))) (bivectorLie_tower hB u (e z i))

private theorem nondegenerate_restrict_tower {B : BilinForm K V} (hB : B.IsSymm)
    {L : Submodule E (E ⊗[K] V)} (hL_nd : ((B.baseChange E).restrict L).Nondegenerate) :
    ((B.baseChange Ω).restrict
      ((L.baseChange Ω).map (cancelTower K E Ω V).toLinearMap)).Nondegenerate := by
  let LΩ := (L.baseChange Ω).map (cancelTower K E Ω V).toLinearMap
  let φ : Ω ⊗[E] L ≃ₗ[Ω] LΩ := (_root_.Submodule.toBaseChange.toLinearEquiv Ω L).trans
    (_root_.Submodule.equivMapOfInjective (cancelTower K E Ω V).toLinearMap
      (cancelTower K E Ω V).injective _)
  have hφ_bilin : ∀ y₁ y₂ : Ω ⊗[E] L,
      ((B.baseChange Ω).restrict LΩ) (φ y₁) (φ y₂) =
        ((B.baseChange E).restrict L).baseChange Ω y₁ y₂ := fun y₁ y₂ ↦ by
    induction y₁ using TensorProduct.inductionOn with
    | tmul c₁ x₁ =>
      induction y₂ using TensorProduct.inductionOn with
      | tmul c₂ x₂ =>
        change B.baseChange Ω (cancelTower K E Ω V (c₁ ⊗ₜ[E] x₁.1))
          (cancelTower K E Ω V (c₂ ⊗ₜ[E] x₂.1)) = _
        rw [cancelTower_bilin, _root_.LinearMap.BilinForm.baseChange_tmul,
          _root_.LinearMap.BilinForm.baseChange_tmul]
        rfl
      | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp only [map_add, _root_.LinearMap.add_apply, hx₁, hx₂]
  have hnd_base := hL_nd.baseChange Ω
  have hsym : ((B.baseChange Ω).restrict LΩ).IsSymm :=
    ⟨fun x y ↦ (isSymm_baseChange Ω hB).eq x.1 y.1⟩
  refine ⟨fun x hx ↦ φ.symm.injective ((hnd_base.1 (φ.symm x) fun z ↦ ?_).trans
      (map_zero φ.symm).symm),
    fun x hx ↦ φ.symm.injective ((hnd_base.1 (φ.symm x) fun z ↦ ?_).trans
      (map_zero φ.symm).symm)⟩
  · simpa [← hφ_bilin, φ.apply_symm_apply] using hx (φ z)
  · rw [← hφ_bilin, φ.apply_symm_apply, hsym.eq]; exact hx (φ z)

private theorem one_tmul_tower_ne_zero {u : E ⊗[K] V} (hu0 : u ≠ 0) :
    cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u) ≠ 0 := fun h ↦ hu0 <| by
  have h1 := congrArg (cancelTower K E Ω V).symm h
  rw [LinearEquiv.symm_apply_apply, map_zero] at h1
  have hinj : Function.Injective ((Algebra.linearMap E Ω).rTensor (E ⊗[K] V)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (FaithfulSMul.algebraMap_injective E Ω)
  have h2 : (1 : E) ⊗ₜ[E] u = 0 := hinj (by simpa using h1)
  simpa using congrArg (TensorProduct.lid E (E ⊗[K] V)) h2

private theorem one_tmul_mem_orthogonal_tower {B : BilinForm K V} {L : Submodule E (E ⊗[K] V)}
    {u : E ⊗[K] V} (hu_orth : u ∈ (B.baseChange E).orthogonal L) :
    cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u) ∈
      (B.baseChange Ω).orthogonal ((L.baseChange Ω).map (cancelTower K E Ω V).toLinearMap) := by
  rw [mem_orthogonal_iff]; rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw⟩ := _root_.Submodule.toBaseChange_surjective' Ω L hz
  clear hz; subst hw
  induction w using TensorProduct.inductionOn with
  | tmul c x =>
    change B.baseChange Ω (cancelTower K E Ω V (c ⊗ₜ[E] x.1))
      (cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u)) = 0
    rw [cancelTower_bilin, _root_.LinearMap.BilinForm.baseChange_tmul,
      (mem_orthogonal_iff.mp hu_orth) x.1 x.2]; simp
  | add _ _ hx₁ hx₂ =>
    simp only [_root_.Submodule.coe_add, map_add, _root_.LinearMap.add_apply, hx₁, hx₂, add_zero]

private theorem finrank_map_baseChangeTower (L : Submodule E (E ⊗[K] V)) :
    finrank Ω ((L.baseChange Ω).map (cancelTower K E Ω V).toLinearMap) = finrank E L := by
  rw [(_root_.Submodule.equivMapOfInjective (cancelTower K E Ω V).toLinearMap
    (cancelTower K E Ω V).injective _).finrank_eq.symm, finrank_baseChange Ω L]

end TowerHelpers

section GeneralExtensions

variable {K E V : Type*} [Field K] [PerfectField K] [Invertible (2 : K)]
  [Field E] [Algebra K E] [AddCommGroup V] [Module K V]

/-- **Unipotent bivector generation of `𝔰𝔬(V, B)` along any field extension `E / K`**:
over a perfect field `K` (`2` invertible) and any field extension `E / K` (not necessarily
algebraically closed), let `(V, B)` be symmetric nondegenerate, `L ≤ E ⊗[K] V`, and
`u ∈ L^⊥ \ {0}` isotropic with `u^⊥` avoiding nonzero `K`-rational vectors. If `g ≤ 𝔰𝔬(V, B)`
satisfies `r_{B_E}(L, u) ≤ g_E` and `(L = ⊥, dim V ≥ 5)`, `(dim L = 1, nd, dim V ≥ 6)`, or
`(dim L = 2, nd, dim V ≥ 7)`, then `g = ⊤`. -/
theorem eq_top_of_eichlerRadical_le_extensionBaseChange [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {L : Submodule E (E ⊗[K] V)}
    {u : E ⊗[K] V} (hu_orth : u ∈ (B.baseChange E).orthogonal L) (hu0 : u ≠ 0)
    (hu : B.baseChange E u u = 0)
    (hno : (((B.baseChange E).orthogonal (E ∙ u)).restrictScalars K).comap
      (TensorProduct.mk K E V 1) = ⊥)
    (hEich : eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra E B g)
    (hdim : (L = ⊥ ∧ 5 ≤ finrank K V) ∨
      (finrank E L = 1 ∧ ((B.baseChange E).restrict L).Nondegenerate ∧ 6 ≤ finrank K V) ∨
      (finrank E L = 2 ∧ ((B.baseChange E).restrict L).Nondegenerate ∧ 7 ≤ finrank K V)) :
    g = ⊤ := by
  let Ω := AlgebraicClosure E
  let LΩ := (L.baseChange Ω).map (cancelTower K E Ω V).toLinearMap
  let uΩ := cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] u)
  have huΩ : B.baseChange Ω uΩ uΩ = 0 := by
    rw [cancelTower_bilin, _root_.LinearMap.BilinForm.baseChange_tmul, hu]; simp
  have hnoΩ : (((B.baseChange Ω).orthogonal (Ω ∙ uΩ)).restrictScalars K).comap
      (TensorProduct.mk K Ω V 1) = ⊥ := by
    rw [_root_.Submodule.eq_bot_iff]; intro v hv
    have hv' : TensorProduct.mk K Ω V 1 v =
        cancelTower K E Ω V ((1 : Ω) ⊗ₜ[E] ((1 : E) ⊗ₜ[K] v)) := by simp [cancelTower]
    have hbu := (mem_orthogonal_iff.mp hv) uΩ (_root_.Submodule.mem_span_singleton_self _)
    rw [hv', cancelTower_bilin, _root_.LinearMap.BilinForm.baseChange_tmul] at hbu
    have hbuE : B.baseChange E u ((1 : E) ⊗ₜ[K] v) = 0 :=
      FaithfulSMul.algebraMap_injective E Ω (by simpa [Algebra.smul_def] using hbu)
    exact (_root_.Submodule.eq_bot_iff _).mp hno v (mem_orthogonal_iff.mpr fun z hz ↦ by
      obtain ⟨r, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hz; simp [hbuE])
  have hdimΩ : (LΩ = ⊥ ∧ 5 ≤ finrank K V) ∨
      (finrank Ω LΩ = 1 ∧ ((B.baseChange Ω).restrict LΩ).Nondegenerate ∧ 6 ≤ finrank K V) ∨
      (finrank Ω LΩ = 2 ∧ ((B.baseChange Ω).restrict LΩ).Nondegenerate ∧ 7 ≤ finrank K V) := by
    rcases hdim with ⟨rfl, hd⟩ | ⟨hdL, hndL, hd⟩ | ⟨hdL, hndL, hd⟩
    · exact Or.inl ⟨by simp [LΩ], hd⟩
    · exact Or.inr (Or.inl ⟨by rw [finrank_map_baseChangeTower, hdL],
        nondegenerate_restrict_tower hB hndL, hd⟩)
    · exact Or.inr (Or.inr ⟨by rw [finrank_map_baseChangeTower, hdL],
        nondegenerate_restrict_tower hB hndL, hd⟩)
  exact eq_top_of_eichlerRadical_le_baseChange hB hnd
    (one_tmul_mem_orthogonal_tower hu_orth) (one_tmul_tower_ne_zero hu0)
    huΩ hnoΩ (eichlerRadical_tower_le hB hu hEich huΩ) hdimΩ

end GeneralExtensions

section LocalHelpers

private theorem mem_ortho_span_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : BilinForm K V} {u x : V} : x ∈ B.orthogonal (K ∙ u) ↔ B u x = 0 := by
  rw [orthogonal_span_singleton_eq_toLin_ker, _root_.LinearMap.mem_ker]; rfl

private theorem nondegenerate_of_symm_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : BilinForm R M} (hB : B.IsSymm) (h : ∀ x : M, (∀ y : M, B x y = 0) → x = 0) :
    B.Nondegenerate :=
  ⟨h, fun x hx ↦ h x fun y ↦ by rw [hB.eq]; exact hx y⟩

private theorem disjoint_span_singleton_of_notMem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {S : Submodule K V} {v : V} (hv : v ∉ S) : Disjoint S (K ∙ v) := by
  rw [disjoint_iff_inf_le]; intro x hx; rw [_root_.Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hx.2
  by_cases hc : c = 0
  · simp [hc]
  · exact absurd ((_root_.Submodule.smul_mem_iff S hc).mp hx.1) hv

end LocalHelpers

section RationalLineReduction

variable {K E V : Type*} [Field K] [Field E] [Algebra K E] [AddCommGroup V] [Module K V]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem bivectorLie_one_tmul (B : BilinForm K V) (hB : B.IsSymm) (u y : V) :
    ((bivectorLie (B.baseChange E) (isSymm_baseChange E hB)
      ((1 : E) ⊗ₜ[K] u) ((1 : E) ⊗ₜ[K] y) :
      skewAdjointLieSubalgebra (B.baseChange E)) : Module.End E (E ⊗[K] V)) =
      ((bivectorLie B hB u y : skewAdjointLieSubalgebra B) : Module.End K V).baseChange E := by
  refine _root_.LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [coe_bivectorLie, bivectorEnd_apply, _root_.LinearMap.BilinForm.baseChange_tmul,
      one_mul, mul_one, _root_.LinearMap.baseChange_tmul, TensorProduct.tmul_sub,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm a _]
    rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- **Rational isotropic line reduction (`\label{thm:obv-extension-generation}` (ii))**: over
**any** field extension `E / K` (without perfectness, `Invertible 2`, or dimension restrictions),
if `u = c • ((1 : E) ⊗ₜ[K] u₀)` with `c ≠ 0` satisfies `u ∧_{B_E} (1 ⊗ₜ y) ∈ g_E` for all
`y ∈ u₀^⊥`, then `u₀ ∧_B y ∈ g` for all `y ∈ u₀^⊥`. -/
theorem bivectorLie_mem_of_tmul_bivectorLie_mem_baseChange {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {u₀ : V} {c : E} (hc : c ≠ 0)
    (hmem : ∀ y ∈ B.orthogonal (K ∙ u₀),
      bivectorLie (B.baseChange E) (isSymm_baseChange E hB)
        (c • ((1 : E) ⊗ₜ[K] u₀)) ((1 : E) ⊗ₜ[K] y) ∈ skewAdjointBaseChangeSubalgebra E B g)
    {y : V} (hy : y ∈ B.orthogonal (K ∙ u₀)) : bivectorLie B hB u₀ y ∈ g := by
  have h1 := hmem y hy
  have hsm : bivectorLie (B.baseChange E) (isSymm_baseChange E hB)
      (c • ((1 : E) ⊗ₜ[K] u₀)) ((1 : E) ⊗ₜ[K] y) =
      c • bivectorLie (B.baseChange E) (isSymm_baseChange E hB)
        ((1 : E) ⊗ₜ[K] u₀) ((1 : E) ⊗ₜ[K] y) := by
    rw [← bivectorLieLinear_apply_apply, map_smul, _root_.LinearMap.smul_apply,
      bivectorLieLinear_apply_apply]
  rw [hsm] at h1
  have h2 : bivectorLie (B.baseChange E) (isSymm_baseChange E hB)
      ((1 : E) ⊗ₜ[K] u₀) ((1 : E) ⊗ₜ[K] y) ∈ skewAdjointBaseChangeSubalgebra E B g := by
    simpa [hc] using _root_.LieSubalgebra.smul_mem _ c⁻¹ h1
  rw [mem_skewAdjointBaseChangeSubalgebra_iff, bivectorLie_one_tmul B hB] at h2
  obtain ⟨Y, hYg, hYeq⟩ := (baseChange_mem_lieSpan_baseChange_iff E
    (g.map (skewAdjointLieSubalgebra B).incl)
    ((bivectorLie B hB u₀ y : skewAdjointLieSubalgebra B) : Module.End K V)).mp h2
  exact Subtype.ext hYeq ▸ hYg

/-- **Rational isotropic line reduction (full `u^⊥` quantification,
`\label{thm:obv-extension-generation}` (ii))**: over **any** field extension `E / K` (without
perfectness, `Invertible 2`, isotropy of `u₀`, or dimension restrictions), if
`u = c • ((1 : E) ⊗ₜ[K] u₀)` with `c ≠ 0` satisfies `u ∧_{B_E} w ∈ g_E` for all
`w ∈ u^⊥ ≤ E ⊗[K] V`, then `u₀ ∧_B y ∈ g` for all `y ∈ u₀^⊥ ≤ V`. -/
theorem bivectorLie_mem_of_forall_orthogonal_mem_baseChange {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {u₀ : V} {c : E} (hc : c ≠ 0)
    (hmem : ∀ w ∈ (B.baseChange E).orthogonal (E ∙ (c • ((1 : E) ⊗ₜ[K] u₀))),
      bivectorLie (B.baseChange E) (isSymm_baseChange E hB)
        (c • ((1 : E) ⊗ₜ[K] u₀)) w ∈ skewAdjointBaseChangeSubalgebra E B g)
    {y : V} (hy : y ∈ B.orthogonal (K ∙ u₀)) : bivectorLie B hB u₀ y ∈ g :=
  bivectorLie_mem_of_tmul_bivectorLie_mem_baseChange hB hc (fun y' hy' ↦ hmem _ (by
    rw [mem_ortho_span_iff]; simp [mem_ortho_span_iff.mp hy'])) hy

/-- **Rational isotropic line reduction for Eichler radicals**: over **any** field extension
`E / K` (without perfectness, `Invertible 2`, or dimension restrictions), if
`u = c • ((1 : E) ⊗ₜ[K] u₀)` with `c ≠ 0` and isotropic `u₀ : V` satisfies `r_{B_E}(⊥, u) ≤ g_E`,
then `isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl ≤ g`. -/
theorem isotropicHorospherical_le_of_eichlerRadical_le_baseChange {B : BilinForm K V}
    (hB : B.IsSymm) {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {u₀ : V} (hu₀ : B u₀ u₀ = 0)
    {c : E} (hc : c ≠ 0)
    (hu : B.baseChange E (c • ((1 : E) ⊗ₜ[K] u₀)) (c • ((1 : E) ⊗ₜ[K] u₀)) = 0)
    (hEich : eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) ⊥
      (c • ((1 : E) ⊗ₜ[K] u₀)) hu ≤ skewAdjointBaseChangeSubalgebra E B g) :
    isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl ≤ g := by
  intro X hX
  obtain ⟨y, hy, rfl⟩ := (mem_isotropicHorospherical_iff _ _ _ _ _ _ _).mp hX
  refine bivectorLie_mem_of_tmul_bivectorLie_mem_baseChange hB hc (fun y' hy' ↦ hEich ?_) hy
  refine bivectorLie_mem_eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) ⊥ _ hu ?_
  rw [bot_sup_eq, mem_ortho_span_iff]
  have hy0 : B u₀ y' = 0 := mem_ortho_span_iff.mp hy'
  simp [hy0]

end RationalLineReduction

end TowerDescent

/-! ### Dimension-four phenomena and sharpness counterexamples (`\label{prop:obv-dim4-sharp}`) -/

section DimensionFourSharpness

/-- **Split `ℚ⁴` intersection anisotropy failure (`\label{prop:obv-dim4-sharp}` (i))**: on `ℚ⁴`
with `B(x, y) = x₀ y₁ + x₁ y₀ + x₂ y₃ + x₃ y₂`, `B` is symmetric and nondegenerate, `e₀` and `e₂`
are nonzero isotropic, `e₀^⊥ ⊓ e₂^⊥ = ℚ ∙ e₀ ⊔ ℚ ∙ e₂`, and `B` vanishes identically on
`e₀^⊥ ⊓ e₂^⊥`. -/
theorem splitForm_fin_four_orthogonal_inf_totally_isotropic :
    let B : BilinForm ℚ (Fin 4 → ℚ) :=
      _root_.LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    let e₀ : Fin 4 → ℚ := Pi.single (0 : Fin 4) 1
    let e₂ : Fin 4 → ℚ := Pi.single (2 : Fin 4) 1
    B.IsSymm ∧ B.Nondegenerate ∧ e₀ ≠ 0 ∧ e₂ ≠ 0 ∧ B e₀ e₀ = 0 ∧ B e₂ e₂ = 0 ∧
      B.orthogonal (ℚ ∙ e₀) ⊓ B.orthogonal (ℚ ∙ e₂) = (ℚ ∙ e₀) ⊔ (ℚ ∙ e₂) ∧
      ∀ y ∈ B.orthogonal (ℚ ∙ e₀) ⊓ B.orthogonal (ℚ ∙ e₂), B y y = 0 := by
  intro B e₀ e₂
  have hB : B.IsSymm := ⟨fun _ _ ↦ by simp only [B, _root_.LinearMap.mk₂_apply]; ring⟩
  have hnd : B.Nondegenerate := nondegenerate_of_symm_left hB fun x hx ↦ funext fun i ↦ by
    fin_cases i
    · simpa [B] using hx (Pi.single (1 : Fin 4) (1 : ℚ))
    · simpa [B] using hx (Pi.single (0 : Fin 4) (1 : ℚ))
    · simpa [B] using hx (Pi.single (3 : Fin 4) (1 : ℚ))
    · simpa [B] using hx (Pi.single (2 : Fin 4) (1 : ℚ))
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0 : Fin 4); simp [e₀] at h0
  have he₂ : e₂ ≠ 0 := fun h ↦ by
    have h2 := congrFun h (2 : Fin 4); simp [e₂] at h2
  have hB0 : B e₀ e₀ = 0 := by simp [B, e₀]
  have hB2 : B e₂ e₂ = 0 := by simp [B, e₂]
  have heq : B.orthogonal (ℚ ∙ e₀) ⊓ B.orthogonal (ℚ ∙ e₂) = (ℚ ∙ e₀) ⊔ (ℚ ∙ e₂) := by
    ext y; simp only [_root_.Submodule.mem_inf, mem_ortho_span_iff, _root_.Submodule.mem_sup,
      _root_.Submodule.mem_span_singleton]
    have hBe₀ : B e₀ y = y 1 := by simp [B, e₀]
    have hBe₂ : B e₂ y = y 3 := by simp [B, e₂]
    constructor
    · rintro ⟨hy1, hy3⟩
      rw [hBe₀] at hy1; rw [hBe₂] at hy3
      refine ⟨y 0 • e₀, ⟨y 0, rfl⟩, y 2 • e₂, ⟨y 2, rfl⟩, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [e₀, e₂, hy1, hy3]
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      simp [hBe₀, hBe₂, e₀, e₂]
  refine ⟨hB, hnd, he₀, he₂, hB0, hB2, heq, fun y hy ↦ ?_⟩
  have hy1 : y 1 = 0 := by simpa [B, e₀] using mem_ortho_span_iff.mp hy.1
  have hy3 : y 3 = 0 := by simpa [B, e₂] using mem_ortho_span_iff.mp hy.2
  simp [B, hy1, hy3]

private abbrev dotBilin4 : BilinForm ℚ (Fin 4 → ℚ) := dotProductBilin ℚ ℚ

private noncomputable def complexVec4 (z : Fin 4 → ℂ) : ℂ ⊗[ℚ] (Fin 4 → ℚ) :=
  ∑ i : Fin 4, z i ⊗ₜ[ℚ] Pi.single i (1 : ℚ)

private theorem dotProduct4_complexVec (z w : Fin 4 → ℂ) :
    dotBilin4.baseChange ℂ (complexVec4 z) (complexVec4 w) = ∑ i : Fin 4, z i * w i := by
  rw [complexVec4, map_sum, _root_.LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexVec4, map_sum]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
  · simp [dotBilin4, _root_.LinearMap.BilinForm.baseChange_tmul, dotProductBilin, Ne.symm hji]
  · simp [dotBilin4, _root_.LinearMap.BilinForm.baseChange_tmul, dotProductBilin]

private theorem dotProduct4_complexVec_oneTmul (z : Fin 4 → ℂ) (v : Fin 4 → ℚ) :
    dotBilin4.baseChange ℂ (complexVec4 z) ((1 : ℂ) ⊗ₜ[ℚ] v) = ∑ i : Fin 4, z i * (v i : ℂ) := by
  have hv : (1 : ℂ) ⊗ₜ[ℚ] v = complexVec4 (fun i ↦ (v i : ℂ)) := by
    conv_lhs => rw [show v = ∑ i : Fin 4, v i • Pi.single i (1 : ℚ) from
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, eq_ratCast, mul_one]
  rw [hv, dotProduct4_complexVec]

private theorem complexVec4_ne_zero {z : Fin 4 → ℂ} (i : Fin 4) (hi : z i ≠ 0) :
    complexVec4 z ≠ 0 := fun h ↦ hi <| by
  have h0 := congrArg (fun x ↦ dotBilin4.baseChange ℂ x ((1 : ℂ) ⊗ₜ[ℚ] Pi.single i (1 : ℚ))) h
  rw [dotProduct4_complexVec_oneTmul, map_zero, _root_.LinearMap.zero_apply] at h0
  have hsum : ∑ j : Fin 4, z j * (((Pi.single i (1 : ℚ) : Fin 4 → ℚ) j : ℚ) : ℂ) = z i :=
    (Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, Rat.cast_zero, mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)).trans (by
        rw [Pi.single_eq_same, Rat.cast_one, mul_one])
  exact hsum.symm.trans h0

private theorem dotProduct4_complexVec_basis (z : Fin 4 → ℂ) (i : Fin 4) :
    dotBilin4.baseChange ℂ (complexVec4 z) ((1 : ℂ) ⊗ₜ[ℚ] Pi.single i (1 : ℚ)) = z i := by
  rw [dotProduct4_complexVec_oneTmul]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [Pi.single_eq_of_ne hji, Rat.cast_zero, mul_zero])
    (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
  rw [Pi.single_eq_same, Rat.cast_one, mul_one]

section AntiSelfDualWitness

attribute [local instance 100] LieRing.ofAssociativeRing

private def e4 (i : Fin 4) : Fin 4 → ℚ := Pi.single i 1

private theorem dot4_symm : dotBilin4.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩

private noncomputable def antiSelfDualIdeal4 :
    LieIdeal ℚ (skewAdjointLieSubalgebra dotBilin4) where
  carrier := {X | (X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 1 =
        -(X : Module.End ℚ (Fin 4 → ℚ)) (e4 2) 3 ∧
      (X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 2 =
        (X : Module.End ℚ (Fin 4 → ℚ)) (e4 1) 3 ∧
      (X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 3 =
        -(X : Module.End ℚ (Fin 4 → ℚ)) (e4 1) 2}
  add_mem' {X Y} hX hY :=
    ⟨by simp only [AddMemClass.coe_add, _root_.LinearMap.add_apply, Pi.add_apply]
        linarith [hX.1, hY.1],
     by simp only [AddMemClass.coe_add, _root_.LinearMap.add_apply, Pi.add_apply]
        linarith [hX.2.1, hY.2.1],
     by simp only [AddMemClass.coe_add, _root_.LinearMap.add_apply, Pi.add_apply]
        linarith [hX.2.2, hY.2.2]⟩
  zero_mem' := ⟨neg_zero.symm, rfl, neg_zero.symm⟩
  smul_mem' c {X} hX :=
    ⟨by simp only [SetLike.val_smul, _root_.LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hX.1,
          mul_neg],
     by simp only [SetLike.val_smul, _root_.LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          hX.2.1],
     by simp only [SetLike.val_smul, _root_.LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          hX.2.2, mul_neg]⟩
  lie_mem {Y X} hX := by
    let ent (Z : skewAdjointLieSubalgebra dotBilin4) (p q : Fin 4) : ℚ :=
      (Z : Module.End ℚ (Fin 4 → ℚ)) (e4 p) q
    have hskew : ∀ Z p q, ent Z p q = -ent Z q p := fun Z p q ↦ by
      simpa [ent, dotBilin4, e4, dotProduct_single, single_dotProduct] using
        skewAdjointLieSubalgebra.apply_left Z (e4 p) (e4 q)
    have hdiag : ∀ Z i, ent Z i i = 0 := fun Z i ↦ by linarith [hskew Z i i]
    have hexpand : ∀ (T : Module.End ℚ (Fin 4 → ℚ)) (v : Fin 4 → ℚ) (q : Fin 4),
        T v q = v 0 * T (e4 0) q + v 1 * T (e4 1) q +
          v 2 * T (e4 2) q + v 3 * T (e4 3) q := fun T v q ↦ by
      have hv : v = v 0 • e4 0 + v 1 • e4 1 + v 2 • e4 2 + v 3 • e4 3 := by
        ext i; fin_cases i <;> simp [e4]
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hbr : ∀ p q : Fin 4, ent ⁅Y, X⁆ p q =
        (ent X p 0 * ent Y 0 q + ent X p 1 * ent Y 1 q +
         ent X p 2 * ent Y 2 q + ent X p 3 * ent Y 3 q) -
        (ent Y p 0 * ent X 0 q + ent Y p 1 * ent X 1 q +
         ent Y p 2 * ent X 2 q + ent Y p 3 * ent X 3 q) := fun p q ↦ by
      change (Y : Module.End ℚ (Fin 4 → ℚ)) ((X : Module.End ℚ (Fin 4 → ℚ)) (e4 p)) q -
        (X : Module.End ℚ (Fin 4 → ℚ)) ((Y : Module.End ℚ (Fin 4 → ℚ)) (e4 p)) q = _
      rw [hexpand _ (X.val (e4 p)) q, hexpand _ (Y.val (e4 p)) q]
    change ent ⁅Y, X⁆ 0 1 = -ent ⁅Y, X⁆ 2 3 ∧
      ent ⁅Y, X⁆ 0 2 = ent ⁅Y, X⁆ 1 3 ∧ ent ⁅Y, X⁆ 0 3 = -ent ⁅Y, X⁆ 1 2
    change ent X 0 1 = -ent X 2 3 ∧ ent X 0 2 = ent X 1 3 ∧ ent X 0 3 = -ent X 1 2 at hX
    refine ⟨?_, ?_, ?_⟩
    · simp only [hbr, hdiag, hskew _ 2 0, hskew _ 2 1, hskew _ 3 1, hX.1, hX.2.1, hX.2.2]; ring
    · simp only [hbr, hdiag, hskew _ 1 0, hskew _ 3 2, hX.1, hX.2.1, hX.2.2]; ring
    · simp only [hbr, hdiag, hskew _ 1 0, hskew _ 3 2, hX.1, hX.2.1, hX.2.2]; ring

private noncomputable def antiSelfDualK1 : skewAdjointLieSubalgebra dotBilin4 :=
  bivectorLie dotBilin4 dot4_symm (e4 0) (e4 1) - bivectorLie dotBilin4 dot4_symm (e4 2) (e4 3)

private noncomputable def antiSelfDualK2 : skewAdjointLieSubalgebra dotBilin4 :=
  bivectorLie dotBilin4 dot4_symm (e4 0) (e4 2) + bivectorLie dotBilin4 dot4_symm (e4 1) (e4 3)

private noncomputable def antiSelfDualK3 : skewAdjointLieSubalgebra dotBilin4 :=
  bivectorLie dotBilin4 dot4_symm (e4 0) (e4 3) - bivectorLie dotBilin4 dot4_symm (e4 1) (e4 2)

private theorem antiSelfDualK1_eval (p q : Fin 4) :
    ((antiSelfDualK1 : skewAdjointLieSubalgebra dotBilin4) :
        Module.End ℚ (Fin 4 → ℚ)) (e4 p) q =
      if p = 0 ∧ q = 1 then -1 else if p = 1 ∧ q = 0 then 1
      else if p = 2 ∧ q = 3 then 1 else if p = 3 ∧ q = 2 then -1 else 0 := by
  fin_cases p <;> fin_cases q <;> simp [antiSelfDualK1, dotBilin4, e4, dotProduct_single]

private theorem antiSelfDualK2_eval (p q : Fin 4) :
    ((antiSelfDualK2 : skewAdjointLieSubalgebra dotBilin4) :
        Module.End ℚ (Fin 4 → ℚ)) (e4 p) q =
      if p = 0 ∧ q = 2 then -1 else if p = 2 ∧ q = 0 then 1
      else if p = 1 ∧ q = 3 then -1 else if p = 3 ∧ q = 1 then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> simp [antiSelfDualK2, dotBilin4, e4, dotProduct_single]

private theorem antiSelfDualK3_eval (p q : Fin 4) :
    ((antiSelfDualK3 : skewAdjointLieSubalgebra dotBilin4) :
        Module.End ℚ (Fin 4 → ℚ)) (e4 p) q =
      if p = 0 ∧ q = 3 then -1 else if p = 3 ∧ q = 0 then 1
      else if p = 1 ∧ q = 2 then 1 else if p = 2 ∧ q = 1 then -1 else 0 := by
  fin_cases p <;> fin_cases q <;> simp [antiSelfDualK3, dotBilin4, e4, dotProduct_single]

private theorem antiSelfDualK_mem :
    antiSelfDualK1 ∈ antiSelfDualIdeal4.toLieSubalgebra ∧
      antiSelfDualK2 ∈ antiSelfDualIdeal4.toLieSubalgebra ∧
      antiSelfDualK3 ∈ antiSelfDualIdeal4.toLieSubalgebra := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [antiSelfDualK1_eval, antiSelfDualK2_eval, antiSelfDualK3_eval]

private theorem antiSelfDualIdeal4_lt_top : antiSelfDualIdeal4.toLieSubalgebra < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ by
    have h01 := (show bivectorLie dotBilin4 dot4_symm (e4 0) (e4 1) ∈
      antiSelfDualIdeal4.toLieSubalgebra from htop ▸ trivial).1
    simp [dotBilin4, e4, dotProduct_single] at h01

private theorem antiSelfDualIdeal4_eq_span :
    antiSelfDualIdeal4.toLieSubalgebra.toSubmodule =
      _root_.Submodule.span ℚ ({antiSelfDualK1, antiSelfDualK2, antiSelfDualK3} : Set _) := by
  refine le_antisymm ?_ (_root_.Submodule.span_le.mpr (by
    rintro _ (rfl | rfl | rfl)
    · exact antiSelfDualK_mem.1
    · exact antiSelfDualK_mem.2.1
    · exact antiSelfDualK_mem.2.2))
  intro X hX
  have hX' : (X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 1 =
        -(X : Module.End ℚ (Fin 4 → ℚ)) (e4 2) 3 ∧
      (X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 2 =
        (X : Module.End ℚ (Fin 4 → ℚ)) (e4 1) 3 ∧
      (X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 3 =
        -(X : Module.End ℚ (Fin 4 → ℚ)) (e4 1) 2 := hX
  have hskew : ∀ p q : Fin 4, (X : Module.End ℚ (Fin 4 → ℚ)) (e4 p) q =
      -(X : Module.End ℚ (Fin 4 → ℚ)) (e4 q) p := fun p q ↦ by
    simpa [dotBilin4, e4, dotProduct_single, single_dotProduct] using
      skewAdjointLieSubalgebra.apply_left X (e4 p) (e4 q)
  have hdiag : ∀ i : Fin 4, (X : Module.End ℚ (Fin 4 → ℚ)) (e4 i) i = 0 := fun i ↦ by
    linarith [hskew i i]
  have hEq : X = (-(X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 1) • antiSelfDualK1 +
      (-(X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 2) • antiSelfDualK2 +
      (-(X : Module.End ℚ (Fin 4 → ℚ)) (e4 0) 3) • antiSelfDualK3 := by
    apply Subtype.ext; apply _root_.LinearMap.ext; intro v
    have hv : v = v 0 • e4 0 + v 1 • e4 1 + v 2 • e4 2 + v 3 • e4 3 := by
      ext i; fin_cases i <;> simp [e4]
    rw [hv]; simp only [map_add, map_smul]; ext j
    fin_cases j
    · simp only [AddMemClass.coe_add, SetLike.val_smul, _root_.LinearMap.add_apply,
        _root_.LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        antiSelfDualK1_eval, antiSelfDualK2_eval, antiSelfDualK3_eval]
      norm_num; rw [hdiag 0, hskew 1 0, hskew 2 0, hskew 3 0]; ring
    · simp only [AddMemClass.coe_add, SetLike.val_smul, _root_.LinearMap.add_apply,
        _root_.LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        antiSelfDualK1_eval, antiSelfDualK2_eval, antiSelfDualK3_eval]
      norm_num; rw [hdiag 1, hskew 2 1, hskew 3 1, hX'.2.2, hX'.2.1]; ring
    · simp only [AddMemClass.coe_add, SetLike.val_smul, _root_.LinearMap.add_apply,
        _root_.LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        antiSelfDualK1_eval, antiSelfDualK2_eval, antiSelfDualK3_eval]
      norm_num; rw [hdiag 2, hskew 3 2, hX'.2.2, hX'.1]; ring
    · simp only [AddMemClass.coe_add, SetLike.val_smul, _root_.LinearMap.add_apply,
        _root_.LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        antiSelfDualK1_eval, antiSelfDualK2_eval, antiSelfDualK3_eval]
      norm_num; rw [hdiag 3, hX'.2.1, hX'.1]; ring
  rw [hEq]
  exact _root_.Submodule.add_mem _ (_root_.Submodule.add_mem _
    (_root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (by simp)))
    (_root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (by simp))))
    (_root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (by simp)))

private theorem finrank_antiSelfDualIdeal4 :
    finrank ℚ antiSelfDualIdeal4.toLieSubalgebra = 3 := by
  let f : Fin 3 → antiSelfDualIdeal4.toLieSubalgebra :=
    ![⟨antiSelfDualK1, antiSelfDualK_mem.1⟩, ⟨antiSelfDualK2, antiSelfDualK_mem.2.1⟩,
      ⟨antiSelfDualK3, antiSelfDualK_mem.2.2⟩]
  have hli : LinearIndependent ℚ f := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hc' := congrArg Subtype.val hc
    have h01 := congrFun (congrArg (fun Z : skewAdjointLieSubalgebra dotBilin4 ↦
      (Z : Module.End ℚ (Fin 4 → ℚ)) (e4 0)) hc') 1
    have h02 := congrFun (congrArg (fun Z : skewAdjointLieSubalgebra dotBilin4 ↦
      (Z : Module.End ℚ (Fin 4 → ℚ)) (e4 0)) hc') 2
    have h03 := congrFun (congrArg (fun Z : skewAdjointLieSubalgebra dotBilin4 ↦
      (Z : Module.End ℚ (Fin 4 → ℚ)) (e4 0)) hc') 3
    simp only [Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      AddMemClass.coe_add, SetLike.val_smul, _root_.LinearMap.add_apply,
      _root_.LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
      _root_.LinearMap.zero_apply, Pi.zero_apply, antiSelfDualK1_eval, antiSelfDualK2_eval,
      antiSelfDualK3_eval] at h01 h02 h03
    norm_num at h01 h02 h03
    fin_cases i
    · simpa [neg_eq_zero] using h01
    · simpa [neg_eq_zero] using h02
    · simpa [neg_eq_zero] using h03
  have hsp : _root_.Submodule.span ℚ (Set.range f) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨X, hX⟩ _
    have hX' : X ∈ _root_.Submodule.span ℚ
        ({antiSelfDualK1, antiSelfDualK2, antiSelfDualK3} : Set _) :=
      antiSelfDualIdeal4_eq_span ▸ hX
    have hmem : ∀ Y ∈ _root_.Submodule.span ℚ
        ({antiSelfDualK1, antiSelfDualK2, antiSelfDualK3} : Set _),
        ∀ (hY : Y ∈ antiSelfDualIdeal4.toLieSubalgebra),
          (⟨Y, hY⟩ : antiSelfDualIdeal4.toLieSubalgebra) ∈ _root_.Submodule.span ℚ (Set.range f) :=
      by
        intro Y hY; induction hY using _root_.Submodule.span_induction with
        | mem y hy =>
          rcases hy with rfl | rfl | rfl
          · intro _; exact _root_.Submodule.subset_span ⟨0, rfl⟩
          · intro _; exact _root_.Submodule.subset_span ⟨1, rfl⟩
          · intro _; exact _root_.Submodule.subset_span ⟨2, rfl⟩
        | zero => intro _; exact _root_.Submodule.zero_mem _
        | add a c ha hc iha ihc =>
          intro hac
          have ha' : a ∈ antiSelfDualIdeal4.toLieSubalgebra := by
            change a ∈ antiSelfDualIdeal4.toLieSubalgebra.toSubmodule
            rw [antiSelfDualIdeal4_eq_span]; exact ha
          have hc' : c ∈ antiSelfDualIdeal4.toLieSubalgebra := by
            change c ∈ antiSelfDualIdeal4.toLieSubalgebra.toSubmodule
            rw [antiSelfDualIdeal4_eq_span]; exact hc
          exact _root_.Submodule.add_mem _ (iha ha') (ihc hc')
        | smul r a ha iha =>
          intro hra
          have ha' : a ∈ antiSelfDualIdeal4.toLieSubalgebra := by
            change a ∈ antiSelfDualIdeal4.toLieSubalgebra.toSubmodule
            rw [antiSelfDualIdeal4_eq_span]; exact ha
          exact _root_.Submodule.smul_mem _ r (iha ha')
    exact hmem X hX' hX
  rw [finrank_eq_card_basis (Basis.mk hli hsp.ge), Fintype.card_fin]

private theorem bivectorLie_antiSelfDual_eq :
    let r2 : ℂ := (Real.sqrt 2 : ℂ)
    let u := complexVec4 ![1, Complex.I, r2, Complex.I * r2]
    let w := complexVec4 ![-r2, Complex.I * r2, 1, -Complex.I]
    ((bivectorLie (dotBilin4.baseChange ℂ) (isSymm_baseChange ℂ dot4_symm) u w :
        skewAdjointLieSubalgebra (dotBilin4.baseChange ℂ)) : Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))) =
      (2 * Complex.I * r2) • ((antiSelfDualK1 : skewAdjointLieSubalgebra dotBilin4) :
          Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
        (3 : ℂ) • ((antiSelfDualK2 : skewAdjointLieSubalgebra dotBilin4) :
          Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
        Complex.I • ((antiSelfDualK3 : skewAdjointLieSubalgebra dotBilin4) :
          Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ := by
  intro r2 u w
  let z : Fin 4 → ℂ := ![1, Complex.I, r2, Complex.I * r2]
  let z' : Fin 4 → ℂ := ![-r2, Complex.I * r2, 1, -Complex.I]
  have hsq : r2 ^ 2 = 2 := by
    have : r2 ^ 2 = ((Real.sqrt 2 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Real.sq_sqrt (by norm_num)]; norm_num
  have hL_basis : ∀ i : Fin 4,
      ((bivectorLie (dotBilin4.baseChange ℂ) (isSymm_baseChange ℂ dot4_symm) u w :
          skewAdjointLieSubalgebra (dotBilin4.baseChange ℂ)) :
          Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))) ((1 : ℂ) ⊗ₜ[ℚ] e4 i) =
        ∑ p : Fin 4, (z' i * z p - z i * z' p) • ((1 : ℂ) ⊗ₜ[ℚ] e4 p) := by
    intro i
    rw [coe_bivectorLie, bivectorEnd_apply]
    dsimp only [u, w, e4]
    rw [(isSymm_baseChange ℂ dot4_symm).eq ((1 : ℂ) ⊗ₜ[ℚ] Pi.single i 1) (complexVec4 z'),
      (isSymm_baseChange ℂ dot4_symm).eq ((1 : ℂ) ⊗ₜ[ℚ] Pi.single i 1) (complexVec4 z),
      dotProduct4_complexVec_basis z' i, dotProduct4_complexVec_basis z i]
    have hsmul_cv : ∀ (c : ℂ) (f : Fin 4 → ℂ),
        c • complexVec4 f = ∑ p : Fin 4, (c * f p) • ((1 : ℂ) ⊗ₜ[ℚ] e4 p) := fun c f ↦ by
      rw [complexVec4, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_one]; rfl
    rw [hsmul_cv, hsmul_cv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (sub_smul _ _ _).symm
  have hR_basis : ∀ i : Fin 4,
      ((2 * Complex.I * r2) • ((antiSelfDualK1 : skewAdjointLieSubalgebra dotBilin4) :
            Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
          (3 : ℂ) • ((antiSelfDualK2 : skewAdjointLieSubalgebra dotBilin4) :
            Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
          Complex.I • ((antiSelfDualK3 : skewAdjointLieSubalgebra dotBilin4) :
            Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] e4 i) =
        ∑ p : Fin 4, ((2 * Complex.I * r2) *
            ((((antiSelfDualK1 : skewAdjointLieSubalgebra dotBilin4) :
              Module.End ℚ (Fin 4 → ℚ)) (e4 i) p : ℚ) : ℂ) +
          (3 : ℂ) * ((((antiSelfDualK2 : skewAdjointLieSubalgebra dotBilin4) :
              Module.End ℚ (Fin 4 → ℚ)) (e4 i) p : ℚ) : ℂ) +
          Complex.I * ((((antiSelfDualK3 : skewAdjointLieSubalgebra dotBilin4) :
              Module.End ℚ (Fin 4 → ℚ)) (e4 i) p : ℚ) : ℂ)) • ((1 : ℂ) ⊗ₜ[ℚ] e4 p) := by
    intro i
    have hKvec : ∀ (K : skewAdjointLieSubalgebra dotBilin4),
        (1 : ℂ) ⊗ₜ[ℚ] ((K : Module.End ℚ (Fin 4 → ℚ)) (e4 i)) =
          ∑ p : Fin 4, ((((K : Module.End ℚ (Fin 4 → ℚ)) (e4 i) p : ℚ) : ℂ)) •
            ((1 : ℂ) ⊗ₜ[ℚ] e4 p) := fun K ↦ by
      have hvec : (K : Module.End ℚ (Fin 4 → ℚ)) (e4 i) =
          ∑ p : Fin 4, ((K : Module.End ℚ (Fin 4 → ℚ)) (e4 i) p) • e4 p :=
        funext fun j ↦ by simp [e4, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ]; rw [eq_ratCast]
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
      _root_.LinearMap.baseChange_tmul, hKvec antiSelfDualK1, hKvec antiSelfDualK2,
      hKvec antiSelfDualK3, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← add_smul, ← add_smul]
  have heval : ∀ i : Fin 4,
      ((bivectorLie (dotBilin4.baseChange ℂ) (isSymm_baseChange ℂ dot4_symm) u w :
          skewAdjointLieSubalgebra (dotBilin4.baseChange ℂ)) :
          Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))) ((1 : ℂ) ⊗ₜ[ℚ] e4 i) =
        ((2 * Complex.I * r2) • ((antiSelfDualK1 : skewAdjointLieSubalgebra dotBilin4) :
            Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
          (3 : ℂ) • ((antiSelfDualK2 : skewAdjointLieSubalgebra dotBilin4) :
            Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
          Complex.I • ((antiSelfDualK3 : skewAdjointLieSubalgebra dotBilin4) :
            Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] e4 i) := by
    intro i; rw [hL_basis i, hR_basis i]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    fin_cases i <;> fin_cases p <;>
      simp [z, z', antiSelfDualK1_eval, antiSelfDualK2_eval, antiSelfDualK3_eval] <;>
      ring_nf <;> simp only [Complex.I_sq, hsq] <;> ring
  refine _root_.LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    have hv : v = v 0 • e4 0 + v 1 • e4 1 + v 2 • e4 2 + v 3 • e4 3 := by
      ext i; fin_cases i <;> simp [e4]
    have hterm : ∀ (k : Fin 4) (T : Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))),
        T (c ⊗ₜ[ℚ] (v k • e4 k)) = (c * (v k : ℂ)) • T ((1 : ℂ) ⊗ₜ[ℚ] e4 k) := by
      intro k T
      have htk : c ⊗ₜ[ℚ] (v k • e4 k) = (c * (v k : ℂ)) • ((1 : ℂ) ⊗ₜ[ℚ] e4 k) := by
        have hc : c ⊗ₜ[ℚ] e4 k = c • ((1 : ℂ) ⊗ₜ[ℚ] e4 k) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [TensorProduct.tmul_smul, hc, ← algebraMap_smul ℂ, eq_ratCast, smul_smul, mul_comm]
      rw [htk, map_smul]
    conv_lhs => rw [hv]; simp only [TensorProduct.tmul_add, map_add, hterm]
    conv_rhs => rw [hv]; simp only [TensorProduct.tmul_add, map_add, hterm]
    simp only [heval 0, heval 1, heval 2, heval 3]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- **Dim-`4` anti-self-dual ideal absorption witness (`\label{prop:obv-dim4-sharp}` (ii))**: on
Euclidean `ℚ⁴` (`dotProductBilin ℚ ℚ`), the complex isotropic vector `u = (1, i, √2, i√2)` and
isotropic `w₋ = (-√2, i√2, 1, -i) ∈ u^⊥` satisfy `u ≠ 0`, `u^⊥ ∩ ℚ⁴ = ⊥`,
`finrank ℂ (ℂ ∙ w₋ ⊔ ℂ ∙ u) = 2`, yet the `3`-dimensional anti-self-dual proper Lie ideal
`I₋ < ⊤` of `𝔰𝔬₄(ℚ)` satisfies `r_{B_ℂ}(ℂ ∙ w₋, u) ≤ (I₋)_ℂ`. -/
private theorem euclidean_fin_four_antiSelfDual_ideal_witness :
    let B : BilinForm ℚ (Fin 4 → ℚ) := dotProductBilin ℚ ℚ
    have hB : B.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
    ∃ I_minus : LieIdeal ℚ (skewAdjointLieSubalgebra B),
      ∃ u : ℂ ⊗[ℚ] (Fin 4 → ℚ), ∃ w : ℂ ⊗[ℚ] (Fin 4 → ℚ),
      ∃ hu : B.baseChange ℂ u u = 0,
      u ≠ 0 ∧ w ≠ 0 ∧ u ∈ (B.baseChange ℂ).orthogonal (ℂ ∙ w) ∧
      finrank ℂ ((_root_.Submodule.span ℂ {w, u} : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)))) = 2 ∧
      (((B.baseChange ℂ).orthogonal (ℂ ∙ u)).restrictScalars ℚ).comap
        (TensorProduct.mk ℚ ℂ (Fin 4 → ℚ) 1) = ⊥ ∧
      finrank ℚ I_minus.toLieSubalgebra = 3 ∧
      I_minus.toLieSubalgebra < ⊤ ∧
      eichlerRadical (B.baseChange ℂ) (isSymm_baseChange ℂ hB) (ℂ ∙ w) u hu ≤
        skewAdjointBaseChangeSubalgebra ℂ B I_minus.toLieSubalgebra := by
  intro B hB
  let r2 : ℂ := (Real.sqrt 2 : ℂ)
  let z : Fin 4 → ℂ := ![1, Complex.I, r2, Complex.I * r2]
  let z' : Fin 4 → ℂ := ![-r2, Complex.I * r2, 1, -Complex.I]
  let u := complexVec4 z; let w := complexVec4 z'
  let L : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) := _root_.Submodule.span ℂ {w}
  let U : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) := _root_.Submodule.span ℂ {u}
  let P : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) := L ⊔ U
  have hu : B.baseChange ℂ u u = 0 := by
    change dotBilin4.baseChange ℂ u u = 0
    rw [dotProduct4_complexVec, Fin.sum_univ_four]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp [Complex.I_sq]
  have hw0 : w ≠ 0 := complexVec4_ne_zero (2 : Fin 4) (by simp [z'])
  have hu0 : u ≠ 0 := complexVec4_ne_zero (0 : Fin 4) (by simp [z])
  have huw : B.baseChange ℂ w u = 0 := by
    change dotBilin4.baseChange ℂ w u = 0
    rw [dotProduct4_complexVec, Fin.sum_univ_four]
    simp only [z, z', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
  have hww : B.baseChange ℂ w w = 0 := by
    change dotBilin4.baseChange ℂ w w = 0
    rw [dotProduct4_complexVec, Fin.sum_univ_four]
    simp only [z', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp [Complex.I_sq, r2, ← Complex.ofReal_pow, Real.sq_sqrt]
  have hu_orth : u ∈ (B.baseChange ℂ).orthogonal L := mem_ortho_span_iff.mpr huw
  have hu_not_w : u ∉ L := fun h ↦ by
    obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp h
    have h0 := congrArg (fun x ↦ dotBilin4.baseChange ℂ x ((1 : ℂ) ⊗ₜ[ℚ] e4 0)) hc
    have h1 := congrArg (fun x ↦ dotBilin4.baseChange ℂ x ((1 : ℂ) ⊗ₜ[ℚ] e4 1)) hc
    have hw0_val : dotBilin4.baseChange ℂ w ((1 : ℂ) ⊗ₜ[ℚ] e4 0) = -r2 := by
      dsimp [w, e4]; rw [dotProduct4_complexVec_basis]; simp [z']
    have hu0_val : dotBilin4.baseChange ℂ u ((1 : ℂ) ⊗ₜ[ℚ] e4 0) = 1 := by
      dsimp [u, e4]; rw [dotProduct4_complexVec_basis]; simp [z]
    have hw1_val : dotBilin4.baseChange ℂ w ((1 : ℂ) ⊗ₜ[ℚ] e4 1) = Complex.I * r2 := by
      dsimp [w, e4]; rw [dotProduct4_complexVec_basis]; simp [z']
    have hu1_val : dotBilin4.baseChange ℂ u ((1 : ℂ) ⊗ₜ[ℚ] e4 1) = Complex.I := by
      dsimp [u, e4]; rw [dotProduct4_complexVec_basis]; simp [z]
    simp only [_root_.LinearMap.map_smul, _root_.LinearMap.smul_apply, smul_eq_mul,
      hw0_val, hu0_val, hw1_val, hu1_val] at h0 h1
    have hc0 : c = 0 := by
      have h2Ir : (2 : ℂ) * Complex.I * r2 * c = 0 := by
        calc (2 : ℂ) * Complex.I * r2 * c
            = c * (Complex.I * r2) - Complex.I * (c * (-r2)) := by ring
          _ = Complex.I - Complex.I * 1 := by rw [h0, h1]
          _ = 0 := by ring
      rcases mul_eq_zero.mp h2Ir with h2Ir' | hc0
      · rcases mul_eq_zero.mp h2Ir' with h2I | hr2
        · exfalso; simp [Complex.I_ne_zero] at h2I
        · exfalso
          have hr2' : (Real.sqrt 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp hr2
          linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      · exact hc0
    rw [hc0, zero_smul] at hc; exact hu0 hc.symm
  have hP_dim : finrank ℂ P = 2 := by
    have hdj : Disjoint L U := disjoint_span_singleton_of_notMem hu_not_w
    have hsup := _root_.Submodule.finrank_sup_add_finrank_inf_eq L U
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hw0,
      finrank_span_singleton hu0] at hsup
    exact hsup
  have hP_span : (_root_.Submodule.span ℂ {w, u} : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))) = P := by
    change _root_.Submodule.span ℂ ({w} ∪ {u}) = L ⊔ U
    exact _root_.Submodule.span_union {w} {u}
  have hP_dim_span :
      finrank ℂ (_root_.Submodule.span ℂ {w, u} : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))) = 2 := by
    rw [hP_span]; exact hP_dim
  have hno : (((B.baseChange ℂ).orthogonal (ℂ ∙ u)).restrictScalars ℚ).comap
      (TensorProduct.mk ℚ ℂ (Fin 4 → ℚ) 1) = ⊥ := by
    rw [_root_.Submodule.eq_bot_iff]; intro v hv
    have hsum : ∑ i : Fin 4, z i * (v i : ℂ) = 0 := by
      rw [← dotProduct4_complexVec_oneTmul]; exact mem_ortho_span_iff.mp hv
    rw [Fin.sum_univ_four] at hsum
    have hre : (v 0 : ℝ) + (v 2 : ℝ) * Real.sqrt 2 = 0 := by
      have := congrArg Complex.re hsum; simp [z, r2] at this; linarith
    have him : (v 1 : ℝ) + (v 3 : ℝ) * Real.sqrt 2 = 0 := by
      have := congrArg Complex.im hsum; simp [z, r2] at this; linarith
    have hns2 : ¬ IsSquare (2 : ℕ) := fun ⟨k, hk⟩ ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2 <;> nlinarith
    have hrat2 : ∀ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
      have hb0 : b = 0 := by
        by_contra hb; exact (irrational_sqrt_natCast_iff.mpr hns2) ⟨-a / b, by
          push_cast; field_simp [Rat.cast_ne_zero.mpr hb]; linarith⟩
      subst hb0; exact ⟨by simpa using hab, rfl⟩
    have h02 := hrat2 (v 0) (v 2) hre; have h13 := hrat2 (v 1) (v 3) him
    ext i; fin_cases i
    · exact h02.1
    · exact h13.1
    · exact h02.2
    · exact h13.2
  have hEich : eichlerRadical (B.baseChange ℂ) (isSymm_baseChange ℂ hB) L u hu ≤
      skewAdjointBaseChangeSubalgebra ℂ B antiSelfDualIdeal4.toLieSubalgebra := by
    have hP_le : P ≤ (B.baseChange ℂ).orthogonal P := fun x hx ↦
      mem_orthogonal_iff.mpr fun y hy ↦ by
        obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := _root_.Submodule.mem_sup.mp hx
        obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := _root_.Submodule.mem_sup.mp hy
        obtain ⟨c₁, rfl⟩ := _root_.Submodule.mem_span_singleton.mp ha₁
        obtain ⟨d₁, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hb₁
        obtain ⟨c₂, rfl⟩ := _root_.Submodule.mem_span_singleton.mp ha₂
        obtain ⟨d₂, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hb₂
        simp [hww, huw, (isSymm_baseChange ℂ hB).eq u w, hu]
    have hP_orth_eq : (B.baseChange ℂ).orthogonal P = P :=
      (_root_.Submodule.eq_of_le_of_finrank_eq hP_le (by
        have hndℂ : (B.baseChange ℂ).Nondegenerate :=
          (nondegenerate_of_symm_left hB fun y hy ↦ funext fun i ↦ by
            simpa [B, dotProductBilin] using hy (Pi.single i 1)).baseChange ℂ
        have hfin : finrank ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) = 4 := by
          rw [← finrank_top ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)),
            show (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))) =
              (⊤ : Submodule ℚ (Fin 4 → ℚ)).baseChange ℂ from
                (_root_.Submodule.baseChange_top ℂ).symm,
            finrank_baseChange ℂ, finrank_top, finrank_fin_fun]
        rw [(B.baseChange ℂ).finrank_orthogonal hndℂ P, hP_dim, hfin])).symm
    have huw_in : bivectorLie (B.baseChange ℂ) (isSymm_baseChange ℂ hB) u w ∈
        skewAdjointBaseChangeSubalgebra ℂ B antiSelfDualIdeal4.toLieSubalgebra := by
      let Sℂ := _root_.LieSubalgebra.lieSpan ℂ (Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)))
        (Set.range fun f : antiSelfDualIdeal4.toLieSubalgebra.map
            (skewAdjointLieSubalgebra B).incl ↦
          (f : Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ)
      have hK1_mem : ((antiSelfDualK1 : skewAdjointLieSubalgebra B) :
          Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ ∈ Sℂ :=
        _root_.LieSubalgebra.subset_lieSpan ⟨⟨_, antiSelfDualK1, antiSelfDualK_mem.1, rfl⟩, rfl⟩
      have hK2_mem : ((antiSelfDualK2 : skewAdjointLieSubalgebra B) :
          Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ ∈ Sℂ :=
        _root_.LieSubalgebra.subset_lieSpan ⟨⟨_, antiSelfDualK2, antiSelfDualK_mem.2.1, rfl⟩, rfl⟩
      have hK3_mem : ((antiSelfDualK3 : skewAdjointLieSubalgebra B) :
          Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ ∈ Sℂ :=
        _root_.LieSubalgebra.subset_lieSpan ⟨⟨_, antiSelfDualK3, antiSelfDualK_mem.2.2, rfl⟩, rfl⟩
      rw [mem_skewAdjointBaseChangeSubalgebra_iff]
      have hlin : (2 * Complex.I * r2) • ((antiSelfDualK1 : skewAdjointLieSubalgebra B) :
              Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
            (3 : ℂ) • ((antiSelfDualK2 : skewAdjointLieSubalgebra B) :
              Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
            Complex.I • ((antiSelfDualK3 : skewAdjointLieSubalgebra B) :
              Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ ∈ Sℂ :=
        Sℂ.add_mem (Sℂ.add_mem (Sℂ.smul_mem _ hK1_mem) (Sℂ.smul_mem _ hK2_mem))
          (Sℂ.smul_mem _ hK3_mem)
      rw [show ((bivectorLie (B.baseChange ℂ) (isSymm_baseChange ℂ hB) u w :
            skewAdjointLieSubalgebra (B.baseChange ℂ)) : Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))) =
          (2 * Complex.I * r2) • ((antiSelfDualK1 : skewAdjointLieSubalgebra B) :
              Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
            (3 : ℂ) • ((antiSelfDualK2 : skewAdjointLieSubalgebra B) :
              Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ +
            Complex.I • ((antiSelfDualK3 : skewAdjointLieSubalgebra B) :
              Module.End ℚ (Fin 4 → ℚ)).baseChange ℂ from bivectorLie_antiSelfDual_eq]
      exact hlin
    intro X hX
    obtain ⟨y, hy, rfl⟩ := (mem_eichlerRadical_iff _ _ _ _ _ _).mp hX
    change y ∈ (B.baseChange ℂ).orthogonal P at hy
    rw [hP_orth_eq] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := _root_.Submodule.mem_sup.mp hy
    obtain ⟨c₁, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hy₁
    obtain ⟨c₂, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hy₂
    rw [bivectorLie_add_right, bivectorLie_smul_right, bivectorLie_smul_right,
      bivectorLie_self, smul_zero, add_zero]
    exact _root_.LieSubalgebra.smul_mem _ c₁ huw_in
  exact ⟨antiSelfDualIdeal4, u, w, hu, hu0, hw0, hu_orth, hP_dim_span, hno,
    finrank_antiSelfDualIdeal4, antiSelfDualIdeal4_lt_top, hEich⟩

end AntiSelfDualWitness

section RationalAvoidanceSharpness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Necessity of rationality avoidance `u^⊥ ∩ ι_V(V) = ⊥` for `ℓ = 0`
(`\label{prop:obv-dim4-sharp}` (iii))**: whenever symmetric nondegenerate `(V, B)` (`3 ≤ dim V`)
admits a nonzero isotropic `u₀ : V`, the proper subalgebras `u₀ ∧_B u₀^⊥ ≤ p_B(u₀) < ⊤` satisfy,
for every field extension `E / K`, that `(1 : E) ⊗ₜ[K] u₀` lies in `u^⊥ ∩ ι_V(V)` (with
`u₀ ≠ 0`) and `r_{B_E}(⊥, 1 ⊗ₜ u₀) = (u₀ ∧_B u₀^⊥)_E ≤ (p_B(u₀))_E` while neither `u₀ ∧_B u₀^⊥`
nor `p_B(u₀)` equals `𝔰𝔬(V, B)`. -/
theorem isotropicParabolic_absorbs_baseChange_eichlerRadical {K E V : Type*}
    [Field K] [Field E] [Algebra K E] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 3 ≤ finrank K V)
    {u₀ : V} (hu₀0 : u₀ ≠ 0) (hu₀ : B u₀ u₀ = 0) :
    let u := (1 : E) ⊗ₜ[K] u₀
    have hu : B.baseChange E u u = 0 := by simp [u, hu₀]
    u₀ ∈ (((B.baseChange E).orthogonal (E ∙ u)).restrictScalars K).comap
        (TensorProduct.mk K E V 1) ∧
      isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl ≤
        isotropicParabolic B u₀ ∧
      isotropicParabolic B u₀ < ⊤ ∧
      isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl < ⊤ ∧
      eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) ⊥ u hu =
        skewAdjointBaseChangeSubalgebra E B
          (isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl) ∧
      eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) ⊥ u hu ≤
        skewAdjointBaseChangeSubalgebra E B (isotropicParabolic B u₀) := by
  intro u hu
  have hhor_le : isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl ≤
      isotropicParabolic B u₀ :=
    isotropicHorospherical_le_isotropicParabolic B hB _ u₀ hu₀ le_rfl
  have hp_lt : isotropicParabolic B u₀ < ⊤ := isotropicParabolic_lt_top hB hnd hd hu₀0
  have hhor_lt : isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl < ⊤ :=
    lt_of_le_of_lt hhor_le hp_lt
  have hmem : u₀ ∈ (((B.baseChange E).orthogonal (E ∙ u)).restrictScalars K).comap
      (TensorProduct.mk K E V 1) := by
    change (1 : E) ⊗ₜ[K] u₀ ∈ (B.baseChange E).orthogonal (E ∙ u)
    rw [mem_ortho_span_iff]; simp [u, hu₀]
  have heq : eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) ⊥ u hu =
      skewAdjointBaseChangeSubalgebra E B
        (isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl) := by
    refine le_antisymm ?_ ?_
    · intro X hX
      obtain ⟨w, hw, rfl⟩ := (mem_eichlerRadical_iff _ _ _ _ _ _).mp hX
      have hw' : w ∈ (B.orthogonal (K ∙ u₀)).baseChange E := by
        rw [← orthogonal_baseChange E B, _root_.Submodule.baseChange_span, Set.image_singleton,
          TensorProduct.mk_apply]
        simpa [bot_sup_eq] using hw
      rw [mem_skewAdjointBaseChangeSubalgebra_iff]
      rw [_root_.Submodule.baseChange_eq_span] at hw'
      refine _root_.Submodule.span_induction (fun _ ⟨y, hy, hyeq⟩ ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by
          rw [bivectorLie_add_right]
          exact _root_.LieSubalgebra.add_mem _ ha hb)
        (fun c a _ ha ↦ by
          rw [bivectorLie_smul_right]
          exact _root_.LieSubalgebra.smul_mem _ c ha) hw'
      rw [← hyeq]
      change ((bivectorLie (B.baseChange E) (isSymm_baseChange E hB) u ((1 : E) ⊗ₜ[K] y) :
          skewAdjointLieSubalgebra (B.baseChange E)) : Module.End E (E ⊗[K] V)) ∈ _
      rw [bivectorLie_one_tmul B hB u₀ y]
      exact _root_.LieSubalgebra.subset_lieSpan
        ⟨⟨_, bivectorLie B hB u₀ y,
          bivectorLie_mem_isotropicHorospherical B hB _ u₀ hu₀ le_rfl hy, rfl⟩, rfl⟩
    · intro X hX
      rw [mem_skewAdjointBaseChangeSubalgebra_iff] at hX
      let 𝔥 := (isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl).map
        (skewAdjointLieSubalgebra B).incl
      have hsub : (_root_.LieSubalgebra.lieSpan E (Module.End E (E ⊗[K] V))
          (Set.range fun f : 𝔥 ↦ (f : Module.End K V).baseChange E)).toSubmodule =
          _root_.Submodule.span E (Set.range fun f : 𝔥 ↦ (f : Module.End K V).baseChange E) :=
        toSubmodule_lieSpan_baseChange (A := E) 𝔥
      have hX' : (X : Module.End E (E ⊗[K] V)) ∈
          _root_.Submodule.span E (Set.range fun f : 𝔥 ↦ (f : Module.End K V).baseChange E) :=
        hsub ▸ hX
      have hX_mem : ∃ w ∈ (B.baseChange E).orthogonal (E ∙ u),
          (X : Module.End E (E ⊗[K] V)) =
            ((bivectorLie (B.baseChange E) (isSymm_baseChange E hB) u w :
              skewAdjointLieSubalgebra (B.baseChange E)) : Module.End E (E ⊗[K] V)) := by
        refine _root_.Submodule.span_induction (fun T hT ↦ ?_)
          ⟨0, _root_.Submodule.zero_mem _, by simp⟩
          (fun a b _ _ ⟨w₁, hw₁, ha⟩ ⟨w₂, hw₂, hb⟩ ↦
            ⟨w₁ + w₂, _root_.Submodule.add_mem _ hw₁ hw₂, by
              rw [ha, hb, bivectorLie_add_right]; rfl⟩)
          (fun c a _ ⟨w₁, hw₁, ha⟩ ↦ ⟨c • w₁, _root_.Submodule.smul_mem _ c hw₁, by
            rw [ha, bivectorLie_smul_right]; rfl⟩) hX'
        rcases hT with ⟨⟨f, Y, hY, hfY⟩, rfl⟩
        obtain ⟨y, hy, hYy⟩ := (mem_isotropicHorospherical_iff _ _ _ _ _ _ _).mp hY
        refine ⟨(1 : E) ⊗ₜ[K] y, mem_ortho_span_iff.mpr (by simp [u, mem_ortho_span_iff.mp hy]),
          ?_⟩
        have hf_eq : f = (bivectorLie B hB u₀ y : Module.End K V) := by
          rw [← hfY, ← hYy]; rfl
        exact (congrArg (fun g : Module.End K V ↦ g.baseChange E) hf_eq).trans
          (bivectorLie_one_tmul B hB u₀ y).symm
      obtain ⟨w, hw, hXw⟩ := hX_mem
      have hXeq : X = bivectorLie (B.baseChange E) (isSymm_baseChange E hB) u w :=
        Subtype.ext hXw
      rw [hXeq]
      exact bivectorLie_mem_eichlerRadical (B.baseChange E) (isSymm_baseChange E hB) ⊥ u hu
        (by simpa [bot_sup_eq] using hw)
  have hmono : skewAdjointBaseChangeSubalgebra E B
        (isotropicHorospherical B hB (B.orthogonal (K ∙ u₀)) u₀ hu₀ le_rfl) ≤
      skewAdjointBaseChangeSubalgebra E B (isotropicParabolic B u₀) := by
    intro X hX
    rw [mem_skewAdjointBaseChangeSubalgebra_iff] at hX ⊢
    refine _root_.LieSubalgebra.lieSpan_mono (Set.range_subset_iff.mpr ?_) hX
    rintro ⟨_, Y, hY, rfl⟩
    exact ⟨⟨_, Y, hhor_le hY, rfl⟩, rfl⟩
  exact ⟨hmem, hhor_le, hp_lt, hhor_lt, heq, heq ▸ hmono⟩

end RationalAvoidanceSharpness

end DimensionFourSharpness

end PaperLib.LinearMap.BilinForm
