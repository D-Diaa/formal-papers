/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Noncommutative.QuadraticAlgebra
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Module.GradedModule.Resolution

import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Category.GradedModuleCat.DegreeQuotient
import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution
import TauCeti.Algebra.Category.GradedModuleCat.MinimalResolution
import TauCeti.Algebra.Category.GradedModuleCat.Projective
import TauCeti.Algebra.Category.GradedModuleCat.Shift
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Module.GradedModule.Linearity
import TauCeti.Algebra.Module.GradedModule.Trivial
import TauCeti.LinearAlgebra.TensorAlgebra.Grading
import TauCeti.LinearAlgebra.TensorAlgebra.Projection
import TauCeti.LinearAlgebra.TensorPower.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Quadratic Dual Algebras, Augmentation, Trivial Modules, and Diagonal Ext

Develops quadratic duality `(A^!)^! ≃ₐ[k] A`, the canonical augmentation `A →ₐ[k] k`, the
trivial graded module `trivialModule`, `HasExt` for `GradedModuleCat`, and the diagonal Ext
vanishing criterion for linear graded projective resolutions of `trivialModule`, on
`GradedAlgebra.QuadraticQuotient R` (`R ≤ V ⊗[k] V`) using standard Lean axioms.

## Main definitions

* `PaperLib.KoszulDual.tensorPowerTwoEquiv`, `PaperLib.KoszulDual.relTensorPower`: bridge
  between `TensorPower k 2 V` and `V ⊗[k] V`.
* `PaperLib.KoszulDual.dualRevPairing`, `PaperLib.KoszulDual.dualTwoRevPairing`,
  `PaperLib.KoszulDual.dualRel`, `PaperLib.KoszulDual.quadraticDualAlgebraEquiv`: reversed
  pairing, orthogonal dual relations `R^⊥`, and `(A^!)^! ≃ₐ[k] A`.
* `PaperLib.KoszulDual.aug`, `PaperLib.KoszulDual.trivialModule`: augmentation `A →ₐ[k] k` and
  trivial graded `A`-module.

## Main results

* `PaperLib.KoszulDual.quadraticDualAlgebraEquiv_map_piece`: graded isomorphism `(A^!)^! ≃ₐ[k] A`.
* `PaperLib.KoszulDual.hasExt_quadraticQuotient`,
  `PaperLib.KoszulDual.exists_isLinear_trivialModule_iff_subsingleton_ext_shift`: `HasExt` and
  diagonal Ext linearity criterion.

## References

* S. Priddy, "Koszul resolutions", *Trans. Amer. Math. Soc.* **152** (1970), 39–60.
* A. Polishchuk and L. Positselski, *Quadratic Algebras*, Univ. Lect. Ser. **37**, AMS (2005).
-/

public section

noncomputable section

open scoped TensorProduct DirectSum

namespace PaperLib.KoszulDual

open CategoryTheory CategoryTheory.Abelian
open GradedAlgebra (QuadraticQuotient tensorSquareToTensorAlgebra quadraticIdeal
  quadraticQuotientPiece degOneGrading)
open TauCeti (GradedModuleCat InternalGrading GradedProjectiveResolution tensorAlgebraPiece)

universe uK uV

/-! ### 1. Tensor-Square Bridge and Quadratic Dual Relations -/

section TensorSquareBridge

variable (k : Type uK) (V : Type uV) [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Canonical `k`-linear equivalence `TensorPower k 2 V ≃ₗ[k] V ⊗[k] V`. -/
@[expose]
def tensorPowerTwoEquiv : TensorPower k 2 V ≃ₗ[k] V ⊗[k] V :=
  (TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm.trans
    (TensorProduct.congr (TauCeti.TensorPower.oneEquiv k V) (TauCeti.TensorPower.oneEquiv k V))

variable {k V}

@[simp]
theorem tensorPowerTwoEquiv_tprod (f : Fin 2 → V) :
    tensorPowerTwoEquiv k V (PiTensorProduct.tprod k f) = f 0 ⊗ₜ[k] f 1 := by
  have h : PiTensorProduct.tprod k f =
      TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)
        ((TauCeti.TensorPower.oneEquiv k V).symm (f 0) ⊗ₜ[k]
          (TauCeti.TensorPower.oneEquiv k V).symm (f 1)) := by
    rw [TauCeti.TensorPower.oneEquiv_symm_apply, TauCeti.TensorPower.oneEquiv_symm_apply,
      ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
    congr 1; funext i; fin_cases i <;> rfl
  rw [tensorPowerTwoEquiv, LinearEquiv.trans_apply, h, LinearEquiv.symm_apply_apply]; simp

@[simp]
theorem tensorPowerTwoEquiv_symm_tmul (u v : V) :
    (tensorPowerTwoEquiv k V).symm (u ⊗ₜ[k] v) = PiTensorProduct.tprod k ![u, v] := by
  apply (tensorPowerTwoEquiv k V).injective; simp

@[simp]
theorem tensorPowerTwoEquiv_eq_comp (x : TensorPower k 2 V) :
    TensorProduct.map (TauCeti.TensorPower.oneEquiv k V).toLinearMap
        (TauCeti.TensorPower.oneEquiv k V).toLinearMap
      ((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).symm x) =
      tensorPowerTwoEquiv k V x := by rfl

/-- Transport a quadratic relation submodule `R ≤ V ⊗[k] V` to `TensorPower k 2 V`. -/
@[expose]
def relTensorPower (R : Submodule k (V ⊗[k] V)) : Submodule k (TensorPower k 2 V) :=
  R.comap (tensorPowerTwoEquiv k V).toLinearMap

@[simp]
theorem mem_relTensorPower_iff (R : Submodule k (V ⊗[k] V)) (x : TensorPower k 2 V) :
    x ∈ relTensorPower R ↔ tensorPowerTwoEquiv k V x ∈ R := Iff.rfl

/-- `relTensorPower R` equals `R.map (tensorPowerTwoEquiv k V).symm.toLinearMap`. -/
theorem relTensorPower_eq_map (R : Submodule k (V ⊗[k] V)) :
    relTensorPower R = R.map (tensorPowerTwoEquiv k V).symm.toLinearMap := by
  rw [relTensorPower, Submodule.comap_equiv_eq_map_symm]

@[simp]
theorem map_tensorPowerTwoEquiv_relTensorPower (R : Submodule k (V ⊗[k] V)) :
    (relTensorPower R).map (tensorPowerTwoEquiv k V).toLinearMap = R := by
  rw [relTensorPower_eq_map, ← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]

end TensorSquareBridge

section BridgeRing

variable {k : Type uK} {V : Type uV} [CommRing k] [AddCommGroup V] [Module k V]

/-- `tensorSquareToTensorAlgebra` matches `TensorPower.toTensorAlgebra` under
`tensorPowerTwoEquiv`. -/
theorem tensorSquareToTensorAlgebra_tensorPowerTwoEquiv (x : TensorPower k 2 V) :
    tensorSquareToTensorAlgebra k V (tensorPowerTwoEquiv k V x) =
      TensorPower.toTensorAlgebra x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    rw [map_smul, map_smul, map_smul, tensorPowerTwoEquiv_tprod,
      GradedAlgebra.tensorSquareToTensorAlgebra_tmul, TensorPower.toTensorAlgebra_tprod,
      TensorAlgebra.tprod_apply]
    simp [List.ofFn_succ, mul_one]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- `TensorPower.toTensorAlgebra` after `(tensorPowerTwoEquiv k V).symm` agrees with
`tensorSquareToTensorAlgebra`. -/
theorem toTensorAlgebra_tensorPowerTwoEquiv_symm (x : V ⊗[k] V) :
    TensorPower.toTensorAlgebra ((tensorPowerTwoEquiv k V).symm x) =
      tensorSquareToTensorAlgebra k V x := by
  simpa using (tensorSquareToTensorAlgebra_tensorPowerTwoEquiv
    ((tensorPowerTwoEquiv k V).symm x)).symm

/-- `quadraticIdeal R` equals `TwoSidedIdeal.span` of `relTensorPower R`. -/
theorem quadraticIdeal_eq_span_relTensorPower (R : Submodule k (V ⊗[k] V)) :
    quadraticIdeal R = TwoSidedIdeal.span
      ((TensorPower.toTensorAlgebra : TensorPower k 2 V →ₗ[k] _) ''
        (relTensorPower R : Set (TensorPower k 2 V))) := by
  rw [GradedAlgebra.quadraticIdeal_def]; congr 1; ext z
  refine ⟨fun ⟨r, hr, hzr⟩ ↦ ⟨(tensorPowerTwoEquiv k V).symm r, ?_,
      (toTensorAlgebra_tensorPowerTwoEquiv_symm r).trans hzr⟩,
    fun ⟨x, hx, hzx⟩ ↦ ⟨tensorPowerTwoEquiv k V x, hx,
      (tensorSquareToTensorAlgebra_tensorPowerTwoEquiv x).trans hzx⟩⟩
  change (tensorPowerTwoEquiv k V).symm r ∈ relTensorPower R
  simpa [mem_relTensorPower_iff] using hr

end BridgeRing

section QuadraticDualPairing

variable (k : Type uK) (V : Type uV) [CommRing k] [AddCommGroup V] [Module k V]

/-- Reversed multilinear pairing `⟨φ₀ ⊗ ⋯ ⊗ φ_{n-1}, v₀ ⊗ ⋯ ⊗ v_{n-1}⟩ = ∏ i, φ_i(v_{n-1-i})`. -/
def dualRevPairing (n : ℕ) :
    TensorPower k n (Module.Dual k V) →ₗ[k] Module.Dual k (TensorPower k n V) :=
  (PiTensorProduct.reindex k (fun _ : Fin n ↦ V) Fin.revPerm).toLinearMap.dualMap ∘ₗ
    PiTensorProduct.dualDistrib

@[simp]
theorem dualRevPairing_tprod (n : ℕ) (φ : Fin n → Module.Dual k V) (v : Fin n → V) :
    dualRevPairing k V n (PiTensorProduct.tprod k φ) (PiTensorProduct.tprod k v) =
      ∏ i : Fin n, φ i (v i.rev) := by
  simp [dualRevPairing, PiTensorProduct.dualDistrib_apply]

/-- Reversed pairing `(V^* ⊗[k] V^*) →ₗ[k] Module.Dual k (V ⊗[k] V)` sending
`(φ ⊗ₜ ψ)` and `(u ⊗ₜ v)` to `φ v * ψ u`. -/
@[expose]
def dualTwoRevPairing :
    (Module.Dual k V ⊗[k] Module.Dual k V) →ₗ[k] Module.Dual k (V ⊗[k] V) :=
  (tensorPowerTwoEquiv k V).symm.toLinearMap.dualMap ∘ₗ
    dualRevPairing k V 2 ∘ₗ (tensorPowerTwoEquiv k (Module.Dual k V)).symm.toLinearMap

@[simp]
theorem dualTwoRevPairing_tmul (φ ψ : Module.Dual k V) (u v : V) :
    dualTwoRevPairing k V (φ ⊗ₜ[k] ψ) (u ⊗ₜ[k] v) = φ v * ψ u := by
  simp [dualTwoRevPairing, Fin.prod_univ_two, Fin.rev]

end QuadraticDualPairing

section QuadraticDualRel

variable {k : Type uK} {V : Type uV} [CommRing k] [AddCommGroup V] [Module k V]

/-- Orthogonal dual quadratic relations `R^⊥ ≤ Module.Dual k V ⊗[k] Module.Dual k V`. -/
@[expose]
def dualRel (R : Submodule k (V ⊗[k] V)) : Submodule k (Module.Dual k V ⊗[k] Module.Dual k V) where
  carrier := {φ | ∀ r ∈ R, dualTwoRevPairing k V φ r = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy r hr := by simp [hx r hr, hy r hr]
  smul_mem' _ _ hx r hr := by simp [hx r hr]

/-- Membership characterization of `dualRel R`. -/
theorem mem_dualRel_iff (R : Submodule k (V ⊗[k] V)) (φ : Module.Dual k V ⊗[k] Module.Dual k V) :
    φ ∈ dualRel R ↔ ∀ r ∈ R, dualTwoRevPairing k V φ r = 0 := Iff.rfl

/-- `dualRel R` is the preimage of `R.dualAnnihilator` along `dualTwoRevPairing k V`. -/
theorem dualRel_eq_comap (R : Submodule k (V ⊗[k] V)) :
    dualRel R = R.dualAnnihilator.comap (dualTwoRevPairing k V) := by
  ext φ; simp [mem_dualRel_iff, Submodule.mem_dualAnnihilator]

/-- Under `relTensorPower`, `dualRel R` corresponds to `(relTensorPower R).dualAnnihilator`. -/
theorem relTensorPower_dualRel (R : Submodule k (V ⊗[k] V)) :
    relTensorPower (dualRel R) =
      (relTensorPower R).dualAnnihilator.comap (dualRevPairing k V 2) := by
  ext y
  rw [mem_relTensorPower_iff, mem_dualRel_iff, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  constructor
  · intro hy x hx
    simpa [dualTwoRevPairing] using hy (tensorPowerTwoEquiv k V x) hx
  · intro hy r hr
    have hmem : (tensorPowerTwoEquiv k V).symm r ∈ relTensorPower R := by
      simpa [mem_relTensorPower_iff] using hr
    simpa [dualTwoRevPairing] using hy ((tensorPowerTwoEquiv k V).symm r) hmem

end QuadraticDualRel

section FiniteDualEquivs

variable (k : Type uK) (V : Type uV) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Over a finite-dimensional vector space, `dualRevPairing k V n` is a linear equivalence. -/
def dualRevPairingEquiv (n : ℕ) :
    TensorPower k n (Module.Dual k V) ≃ₗ[k] Module.Dual k (TensorPower k n V) :=
  PiTensorProduct.dualDistribEquiv.trans
    (PiTensorProduct.reindex k (fun _ : Fin n ↦ V) Fin.revPerm).dualMap

/-- Reversed double-dual evaluation equivalence
`TensorPower k n V ≃ₗ[k] Module.Dual k (TensorPower k n (Module.Dual k V))`. -/
def revCoPairingEquiv (n : ℕ) :
    TensorPower k n V ≃ₗ[k] Module.Dual k (TensorPower k n (Module.Dual k V)) :=
  (Module.evalEquiv k (TensorPower k n V)).trans (dualRevPairingEquiv k V n).dualMap

@[simp]
theorem revCoPairingEquiv_apply (n : ℕ) (v : TensorPower k n V)
    (y : TensorPower k n (Module.Dual k V)) :
    revCoPairingEquiv k V n v y = dualRevPairing k V n y v := by rfl

end FiniteDualEquivs

section FiniteDualAlgebra

variable {k : Type uK} {V : Type uV} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

@[simp]
theorem dualRevPairingEquiv_apply (n : ℕ) (x : TensorPower k n (Module.Dual k V)) :
    dualRevPairingEquiv k V n x = dualRevPairing k V n x := by rfl

private theorem dualRevPairing_map_eval (n : ℕ) (x : TensorPower k n V)
    (y : TensorPower k n (Module.Dual k V)) :
    dualRevPairing k (Module.Dual k V) n
        (PiTensorProduct.map (fun _ : Fin n ↦ (Module.evalEquiv k V).toLinearMap) x) y =
      dualRevPairing k V n y x :=
  PiTensorProduct.induction_on x (fun _ _ ↦ PiTensorProduct.induction_on y (fun _ _ ↦ by
    simp only [map_smul, LinearMap.smul_apply, PiTensorProduct.map_tprod, dualRevPairing_tprod,
      smul_eq_mul]
    rw [mul_left_comm]; congr 2
    exact Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by simp [Fin.rev_rev])
    fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy])
    fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Double quadratic dual relations recover `R` under `Module.evalEquiv k V`. -/
theorem dualRel_dualRel_eq_map (R : Submodule k (V ⊗[k] V)) :
    dualRel (dualRel R) =
      R.map (TensorProduct.congr (Module.evalEquiv k V) (Module.evalEquiv k V)).toLinearMap := by
  let eTP := PiTensorProduct.congr (fun _ : Fin 2 ↦ Module.evalEquiv k V)
  have heTP : (PiTensorProduct.map fun _ : Fin 2 ↦ (Module.evalEquiv k V).toLinearMap) =
      eTP.toLinearMap := PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ rfl)
  have hrel : relTensorPower (dualRel (dualRel R)) =
      (relTensorPower R).map (PiTensorProduct.map fun _ : Fin 2 ↦
        (Module.evalEquiv k V).toLinearMap) := by
    ext z; obtain ⟨x, rfl⟩ := eTP.surjective z
    rw [relTensorPower_dualRel, Submodule.mem_comap, Submodule.mem_dualAnnihilator,
      heTP, Submodule.mem_map_equiv, eTP.symm_apply_apply]
    change (∀ y ∈ relTensorPower (dualRel R),
        dualRevPairing k (Module.Dual k V) 2 (eTP.toLinearMap x) y = 0) ↔ x ∈ relTensorPower R
    rw [← heTP]; simp only [dualRevPairing_map_eval]
    refine ⟨fun h ↦ ?_, fun hx y hy ↦ ?_⟩
    · rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := relTensorPower R),
        Submodule.mem_dualCoannihilator]
      intro ψ hψ; obtain ⟨y, rfl⟩ := (dualRevPairingEquiv k V 2).surjective ψ
      exact h y (by rw [relTensorPower_dualRel, Submodule.mem_comap]; exact hψ)
    · rw [relTensorPower_dualRel, Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hy
      exact hy x hx
  have hcomm : (tensorPowerTwoEquiv k (Module.Dual k (Module.Dual k V))).toLinearMap ∘ₗ
      (PiTensorProduct.map fun _ : Fin 2 ↦ (Module.evalEquiv k V).toLinearMap) =
      (TensorProduct.congr (Module.evalEquiv k V) (Module.evalEquiv k V)).toLinearMap ∘ₗ
        (tensorPowerTwoEquiv k V).toLinearMap :=
    PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by simp
  have hmap := congrArg (Submodule.map (tensorPowerTwoEquiv k _).toLinearMap) hrel
  rwa [map_tensorPowerTwoEquiv_relTensorPower, ← Submodule.map_comp, hcomm, Submodule.map_comp,
    map_tensorPowerTwoEquiv_relTensorPower] at hmap

private def taMap {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) : TensorAlgebra k M →ₐ[k] TensorAlgebra k N :=
  TensorAlgebra.lift k ((TensorAlgebra.ι k).comp f)

private theorem taMap_tensorSquare {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) (x : M ⊗[k] M) :
    taMap f (tensorSquareToTensorAlgebra k M x) =
      tensorSquareToTensorAlgebra k N (TensorProduct.map f f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [taMap]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private def quotAlgHom {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (R₁ : Submodule k (M ⊗[k] M)) (R₂ : Submodule k (N ⊗[k] N)) (f : M →ₗ[k] N)
    (hf : R₁.map (TensorProduct.map f f) ≤ R₂) :
    QuadraticQuotient R₁ →ₐ[k] QuadraticQuotient R₂ :=
  QuadraticQuotient.liftAlgHom R₁ ((QuadraticQuotient.ι R₂).comp f) fun r hr ↦ by
    have h1 : TensorAlgebra.lift k ((QuadraticQuotient.ι R₂).comp f) =
        (QuadraticQuotient.mkAlgHom R₂).comp (taMap f) :=
      TensorAlgebra.hom_ext <| LinearMap.ext fun _ ↦ by simp [taMap]
    rw [AlgHom.congr_fun h1, AlgHom.comp_apply, taMap_tensorSquare]
    exact QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero (hf ⟨r, hr, rfl⟩)

private theorem quotAlgHom_mkAlgHom {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (R₁ : Submodule k (M ⊗[k] M)) (R₂ : Submodule k (N ⊗[k] N))
    (f : M →ₗ[k] N) (hf : R₁.map (TensorProduct.map f f) ≤ R₂) (x : TensorAlgebra k M) :
    quotAlgHom R₁ R₂ f hf (QuadraticQuotient.mkAlgHom R₁ x) =
      QuadraticQuotient.mkAlgHom R₂ (taMap f x) :=
  AlgHom.congr_fun (show (quotAlgHom R₁ R₂ f hf).comp (QuadraticQuotient.mkAlgHom R₁) =
      (QuadraticQuotient.mkAlgHom R₂).comp (taMap f) from
    TensorAlgebra.hom_ext <| LinearMap.ext fun _ ↦ by simp [quotAlgHom, taMap]) x

private theorem taMap_mem_tensorAlgebraPiece {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) {p : ℤ} {a : TensorAlgebra k M}
    (ha : a ∈ tensorAlgebraPiece (degOneGrading k M) p) :
    taMap f a ∈ tensorAlgebraPiece (degOneGrading k N) p := by
  have hhom : TauCeti.LinearMap.IsHomogeneous ((TensorAlgebra.ι k).comp f)
      (degOneGrading k M).piece (tensorAlgebraPiece (degOneGrading k N)) 0 :=
    TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hv ↦ by
      rw [add_zero, LinearMap.comp_apply]
      rcases (GradedAlgebra.mem_degOneGrading_piece_iff k M).1 hv with rfl | rfl
      · exact TauCeti.ι_mem_tensorAlgebraPiece (degOneGrading k N)
          ((GradedAlgebra.mem_degOneGrading_piece_iff k N).2 (Or.inl rfl))
      · simp
  rw [taMap]
  simpa using (TauCeti.isHomogeneous_tensorAlgebraLift (degOneGrading k M)
    (tensorAlgebraPiece (degOneGrading k N)) hhom).map_mem ha

private theorem dualRel_dualRel_map_symm_le (R : Submodule k (V ⊗[k] V)) :
    (dualRel (dualRel R)).map (TensorProduct.map (Module.evalEquiv k V).symm.toLinearMap
      (Module.evalEquiv k V).symm.toLinearMap) ≤ R := by
  rintro _ ⟨r, hr, rfl⟩; rw [dualRel_dualRel_eq_map R] at hr; obtain ⟨x, hx, rfl⟩ := hr
  have hcomp : TensorProduct.map (Module.evalEquiv k V).symm.toLinearMap
      (Module.evalEquiv k V).symm.toLinearMap ∘ₗ (TensorProduct.congr (Module.evalEquiv k V)
      (Module.evalEquiv k V)).toLinearMap = LinearMap.id :=
    TensorProduct.ext' fun u v ↦ by
      change (Module.evalEquiv k V).symm (Module.evalEquiv k V u) ⊗ₜ[k]
        (Module.evalEquiv k V).symm (Module.evalEquiv k V v) = u ⊗ₜ[k] v
      rw [(Module.evalEquiv k V).symm_apply_apply, (Module.evalEquiv k V).symm_apply_apply]
  simpa [LinearMap.comp_apply] using (DFunLike.congr_fun hcomp x).symm ▸ hx

/-- Over a finite-dimensional vector space `V` over a field `k`, `(A^!)^! ≃ₐ[k] A`. -/
def quadraticDualAlgebraEquiv (R : Submodule k (V ⊗[k] V)) :
    QuadraticQuotient (dualRel (dualRel R)) ≃ₐ[k] QuadraticQuotient R :=
  AlgEquiv.ofAlgHom
    (quotAlgHom (dualRel (dualRel R)) R (Module.evalEquiv k V).symm.toLinearMap
      (dualRel_dualRel_map_symm_le R))
    (quotAlgHom R (dualRel (dualRel R)) (Module.evalEquiv k V).toLinearMap
      (by rw [dualRel_dualRel_eq_map R]; exact fun _ ⟨r, hr, h⟩ ↦ ⟨r, hr, h⟩))
    (QuadraticQuotient.algHom_ext fun v ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, quotAlgHom, QuadraticQuotient.liftAlgHom_ι,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply])
    (QuadraticQuotient.algHom_ext fun φ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, quotAlgHom, QuadraticQuotient.liftAlgHom_ι,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply])

@[simp]
theorem quadraticDualAlgebraEquiv_ι (R : Submodule k (V ⊗[k] V))
    (φ : Module.Dual k (Module.Dual k V)) :
    quadraticDualAlgebraEquiv R (QuadraticQuotient.ι (dualRel (dualRel R)) φ) =
      QuadraticQuotient.ι R ((Module.evalEquiv k V).symm φ) := by
  simp [quadraticDualAlgebraEquiv, quotAlgHom]

@[simp]
theorem quadraticDualAlgebraEquiv_symm_ι (R : Submodule k (V ⊗[k] V)) (v : V) :
    (quadraticDualAlgebraEquiv R).symm (QuadraticQuotient.ι R v) =
      QuadraticQuotient.ι (dualRel (dualRel R)) (Module.evalEquiv k V v) := by
  simp [quadraticDualAlgebraEquiv, quotAlgHom]

/-- `quadraticDualAlgebraEquiv R` preserves every homogeneous piece `p : ℤ`. -/
theorem quadraticDualAlgebraEquiv_map_piece (R : Submodule k (V ⊗[k] V)) (p : ℤ) :
    (quadraticQuotientPiece (dualRel (dualRel R)) p).map
        (quadraticDualAlgebraEquiv R).toLinearMap = quadraticQuotientPiece R p := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 hx
    change quotAlgHom (dualRel (dualRel R)) R (Module.evalEquiv k V).symm.toLinearMap
      (dualRel_dualRel_map_symm_le R) (QuadraticQuotient.mkAlgHom _ a) ∈ _
    rw [quotAlgHom_mkAlgHom]
    exact QuadraticQuotient.mkAlgHom_mem_piece R (taMap_mem_tensorAlgebraPiece _ ha)
  · intro y hy; obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 hy
    refine ⟨(quadraticDualAlgebraEquiv R).symm (QuadraticQuotient.mkAlgHom R a), ?_,
      (quadraticDualAlgebraEquiv R).apply_symm_apply _⟩
    change quotAlgHom R (dualRel (dualRel R)) (Module.evalEquiv k V).toLinearMap
      (by rw [dualRel_dualRel_eq_map R]; exact fun _ ⟨r, hr, h⟩ ↦ ⟨r, hr, h⟩)
      (QuadraticQuotient.mkAlgHom R a) ∈ _
    rw [quotAlgHom_mkAlgHom]
    exact QuadraticQuotient.mkAlgHom_mem_piece (dualRel (dualRel R))
      (taMap_mem_tensorAlgebraPiece _ ha)

end FiniteDualAlgebra

/-! ### 2. Grading Properties, Augmentation, Trivial Module, and `HasExt` -/

section GradingAndAugmentation

variable {k : Type uK} {V : Type uV} [CommRing k] [AddCommGroup V] [Module k V]

theorem tensorAlgebraPiece_degOne_neg {p : ℤ} (hp : p < 0) :
    tensorAlgebraPiece (degOneGrading k V) p = ⊥ := by
  rw [eq_bot_iff]; refine TauCeti.tensorAlgebraPiece_le fun n d x hx hd ↦ ?_
  by_cases h0 : ∃ i : Fin n, x i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [TensorAlgebra.tprod_apply, List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩)]
    exact Submodule.zero_mem _
  · push Not at h0
    have hd1 : ∀ i : Fin n, d i = 1 := fun i ↦
      ((GradedAlgebra.mem_degOneGrading_piece_iff k V).1 (hx i)).resolve_right (h0 i)
    have h : (n : ℤ) = p := by simpa [hd1] using hd
    omega

theorem tensorAlgebraPiece_degOne_natCast (n : ℕ) :
    tensorAlgebraPiece (degOneGrading k V) n =
      LinearMap.range (TensorPower.toTensorAlgebra : TensorPower k n V →ₗ[k] _) := by
  refine le_antisymm (TauCeti.tensorAlgebraPiece_le fun m d x hx hd ↦ ?_) ?_
  · by_cases h0 : ∃ i : Fin m, x i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [TensorAlgebra.tprod_apply, List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩)]
      exact Submodule.zero_mem _
    · push Not at h0
      have hd1 : ∀ i : Fin m, d i = 1 := fun i ↦
        ((GradedAlgebra.mem_degOneGrading_piece_iff k V).1 (hx i)).resolve_right (h0 i)
      have hmn : m = n := by simpa [hd1] using hd
      exact ⟨TensorPower.cast k V hmn (PiTensorProduct.tprod k x),
        by subst hmn; simp [TensorPower.toTensorAlgebra_tprod]⟩
  · rintro _ ⟨t, rfl⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [map_smul, TensorPower.toTensorAlgebra_tprod]
      have hxmem := TauCeti.tprod_mem_tensorAlgebraPiece (degOneGrading k V)
        (fun _ : Fin n ↦ (1 : ℤ)) x
        (fun _ ↦ (GradedAlgebra.mem_degOneGrading_piece_iff k V).2 (Or.inl rfl))
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hxmem
      exact Submodule.smul_mem _ c hxmem
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- Every negative-degree piece of `quadraticQuotientPiece R` is `⊥`. -/
theorem quadraticQuotientPiece_neg (R : Submodule k (V ⊗[k] V)) {p : ℤ} (hp : p < 0) :
    quadraticQuotientPiece R p = ⊥ := by
  rw [GradedAlgebra.quadraticQuotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
    tensorAlgebraPiece_degOne_neg hp, Submodule.map_bot]

/-- Degree-`n` piece of `QuadraticQuotient R` is the image of `TensorPower k n V`. -/
theorem quadraticQuotientPiece_natCast_eq_map (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    quadraticQuotientPiece R n =
      (LinearMap.range (TensorPower.toTensorAlgebra : TensorPower k n V →ₗ[k] _)).map
        (QuadraticQuotient.mkAlgHom R).toLinearMap := by
  rw [GradedAlgebra.quadraticQuotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
    tensorAlgebraPiece_degOne_natCast]; rfl

/-- Canonical surjection `TensorPower k n V →ₗ[k] quadraticQuotientPiece R n`. -/
def tensorPowerToQuadraticQuotientPiece (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    TensorPower k n V →ₗ[k] quadraticQuotientPiece R n where
  toFun x := ⟨QuadraticQuotient.mkAlgHom R (TensorPower.toTensorAlgebra x), by
    rw [quadraticQuotientPiece_natCast_eq_map]; exact ⟨_, ⟨x, rfl⟩, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by simp [map_add])
  map_smul' _ _ := Subtype.ext (by simp [map_smul])

@[simp]
theorem coe_tensorPowerToQuadraticQuotientPiece (R : Submodule k (V ⊗[k] V)) (n : ℕ)
    (x : TensorPower k n V) :
    (tensorPowerToQuadraticQuotientPiece R n x : QuadraticQuotient R) =
      QuadraticQuotient.mkAlgHom R (TensorPower.toTensorAlgebra x) := by rfl

/-- `tensorPowerToQuadraticQuotientPiece R n` is surjective for every `n : ℕ`. -/
theorem tensorPowerToQuadraticQuotientPiece_surjective (R : Submodule k (V ⊗[k] V)) (n : ℕ) :
    Function.Surjective (tensorPowerToQuadraticQuotientPiece R n) := by
  rintro ⟨_, hx⟩; rw [quadraticQuotientPiece_natCast_eq_map] at hx
  rcases hx with ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩

private theorem lift_zero_eq_algebraMapInv :
    TensorAlgebra.lift k (0 : V →ₗ[k] k) = TensorAlgebra.algebraMapInv :=
  TensorAlgebra.hom_ext <| LinearMap.ext fun _ ↦ by simp [TensorAlgebra.algebraMapInv]

private theorem algebraMapInv_tensorSquare (x : V ⊗[k] V) :
    TensorAlgebra.algebraMapInv (tensorSquareToTensorAlgebra k V x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorAlgebra.algebraMapInv]
  | add _ _ hx hy => simp [map_add, hx, hy]

/-- Canonical augmentation `QuadraticQuotient R →ₐ[k] k` killing `V`. -/
def aug (R : Submodule k (V ⊗[k] V)) : QuadraticQuotient R →ₐ[k] k :=
  QuadraticQuotient.liftAlgHom R (0 : V →ₗ[k] k) fun r _ ↦ by
    rw [lift_zero_eq_algebraMapInv]; exact algebraMapInv_tensorSquare r

@[simp]
theorem aug_ι (R : Submodule k (V ⊗[k] V)) (v : V) :
    aug R (QuadraticQuotient.ι R v) = 0 := by simp [aug]

@[simp]
theorem aug_mkAlgHom (R : Submodule k (V ⊗[k] V)) (x : TensorAlgebra k V) :
    aug R (QuadraticQuotient.mkAlgHom R x) = TensorAlgebra.algebraMapInv x := by
  rw [aug, QuadraticQuotient.liftAlgHom_mkAlgHom, lift_zero_eq_algebraMapInv]

/-- Elements of positive degree in `QuadraticQuotient R` lie in `ker (aug R)`. -/
theorem aug_eq_zero_of_mem_piece (R : Submodule k (V ⊗[k] V)) {p : ℤ} (hp : 0 < p)
    {a : QuadraticQuotient R} (ha : a ∈ quadraticQuotientPiece R p) : aug R a = 0 := by
  obtain ⟨t, ht, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 ha
  change aug R (QuadraticQuotient.mkAlgHom R t) = 0; rw [aug_mkAlgHom]
  exact (TauCeti.tensorAlgebraPiece_le (C := LinearMap.ker
      (TensorAlgebra.algebraMapInv : TensorAlgebra k V →ₐ[k] k).toLinearMap) fun n d x hx hd ↦ by
    by_cases h0 : ∃ i : Fin n, x i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, TensorAlgebra.tprod_apply,
        List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩), map_zero]
    · push Not at h0
      have hd1 : ∀ i : Fin n, d i = 1 := fun i ↦
        ((GradedAlgebra.mem_degOneGrading_piece_iff k V).1 (hx i)).resolve_right (h0 i)
      have hn : 0 < n := by
        have h : (n : ℤ) = p := by simpa [hd1] using hd
        omega
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, TensorAlgebra.tprod_apply, map_list_prod]
      exact List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hn⟩, rfl⟩,
        by simp [TensorAlgebra.algebraMapInv]⟩)) ht

/-- Degree-`0` piece of `QuadraticQuotient R` equals `LinearMap.range (Algebra.linearMap k _)`. -/
theorem quadraticQuotientPiece_zero_eq_range (R : Submodule k (V ⊗[k] V)) :
    quadraticQuotientPiece R 0 = LinearMap.range (Algebra.linearMap k (QuadraticQuotient R)) := by
  refine le_antisymm ?_ ?_
  · rw [show (0 : ℤ) = (0 : ℕ) from rfl, quadraticQuotientPiece_natCast_eq_map]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; obtain ⟨c, rfl⟩ := TensorPower.algebraMap₀.surjective t
    refine ⟨c, ?_⟩
    change algebraMap k (QuadraticQuotient R) c =
      QuadraticQuotient.mkAlgHom R (TensorPower.toTensorAlgebra (TensorPower.algebraMap₀ c))
    rw [TensorPower.algebraMap₀_eq_smul_one, map_smul, TensorPower.toTensorAlgebra_gOne,
      map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  · rintro _ ⟨c, rfl⟩; rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c SetLike.GradedOne.one_mem

/-- Canonical `k`-algebra equivalence between the degree-`0` piece of `QuadraticQuotient R` and
`k`. -/
def pieceZeroAlgEquiv (R : Submodule k (V ⊗[k] V)) :
    SetLike.GradeZero.subalgebra (quadraticQuotientPiece R) ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom ((aug R).comp (SetLike.GradeZero.subalgebra (quadraticQuotientPiece R)).val)
    { toFun := fun c ↦ ⟨algebraMap k _ c, by
        change algebraMap k _ c ∈ quadraticQuotientPiece R 0
        rw [quadraticQuotientPiece_zero_eq_range]; exact ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun _ ↦ rfl }
    (AlgHom.ext fun c ↦ by simp)
    (AlgHom.ext fun ⟨a, ha⟩ ↦ Subtype.ext <| by
      change a ∈ quadraticQuotientPiece R 0 at ha
      rw [quadraticQuotientPiece_zero_eq_range] at ha; obtain ⟨c, rfl⟩ := ha
      change algebraMap k (QuadraticQuotient R) (aug R (algebraMap k _ c)) = _; simp)

/-- The trivial graded `QuadraticQuotient R`-module `ULift.{uV} k`, concentrated in degree `0`. -/
@[expose]
def trivialModule (R : Submodule k (V ⊗[k] V)) :
    GradedModuleCat.{max uK uV} (quadraticQuotientPiece R) :=
  let : Module (QuadraticQuotient R) (ULift.{uV} k) :=
    Module.compHom (ULift.{uV} k) (aug R).toRingHom
  let : IsScalarTower k (QuadraticQuotient R) (ULift.{uV} k) := ⟨fun c a x ↦ ULift.ext (by
    change aug R (c • a) * x.down = c * (aug R a * x.down); simp [mul_assoc])⟩
  { carrier := ULift.{uV} k
    grading := InternalGrading.ofDecomposition (TauCeti.trivialGrading k (ULift.{uV} k))
    gradedSMul := ⟨fun {m _ a x} ha hx ↦ by
      rw [InternalGrading.ofDecomposition_piece, TauCeti.mem_trivialGrading_iff] at hx ⊢
      rcases hx with rfl | rfl
      · by_cases hm : m = 0
        · left; simpa using hm
        · right; apply ULift.ext; change aug R a * x.down = 0
          rcases Int.lt_trichotomy m 0 with hm0 | rfl | hm0
          · rw [quadraticQuotientPiece_neg R hm0] at ha; have ha0 : a = 0 := ha; simp [ha0]
          · exact absurd rfl hm
          · rw [aug_eq_zero_of_mem_piece R hm0 ha, zero_mul]
      · right; simp⟩ }

@[simp]
theorem trivialModule_piece_zero (R : Submodule k (V ⊗[k] V)) :
    (trivialModule R).grading.piece 0 = ⊤ := by
  rw [eq_top_iff]; intro x _
  change x ∈ (InternalGrading.ofDecomposition (TauCeti.trivialGrading k (ULift.{uV} k))).piece 0
  rw [InternalGrading.ofDecomposition_piece, TauCeti.trivialGrading_zero]; trivial

@[simp]
theorem trivialModule_piece_ne_zero (R : Submodule k (V ⊗[k] V)) {p : ℤ} (hp : p ≠ 0) :
    (trivialModule R).grading.piece p = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  change x ∈ (InternalGrading.ofDecomposition (TauCeti.trivialGrading k (ULift.{uV} k))).piece p
    at hx
  rw [InternalGrading.ofDecomposition_piece, TauCeti.trivialGrading_eq_bot k _ hp] at hx
  exact hx

@[simp]
theorem trivialModule_smul (R : Submodule k (V ⊗[k] V)) (a : QuadraticQuotient R)
    (x : trivialModule R) : a • x = ⟨aug R a * x.down⟩ := by rfl

/-- `GradedModuleCat (quadraticQuotientPiece R)` has `Ext` groups in universe `max uK uV`. -/
theorem hasExt_quadraticQuotient (R : Submodule k (V ⊗[k] V)) :
    HasExt.{max uK uV} (GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)) :=
  let : LocallySmall.{max uK uV} (GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)) :=
    locallySmall_self _
  @hasExt_of_enoughProjectives.{max uK uV} _ _ _ _ GradedModuleCat.enoughProjectives

scoped instance instHasExtQuadraticQuotient (R : Submodule k (V ⊗[k] V)) :
    HasExt.{max uK uV} (GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)) :=
  hasExt_quadraticQuotient R

/-- On any graded `QuadraticQuotient R`-module concentrated in degree `p`, every `a` acts via
`aug R a`. -/
theorem smul_eq_aug_smul_of_concentrated (R : Submodule k (V ⊗[k] V))
    {M : GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)} {p : ℤ}
    (hM : ∀ q, q ≠ p → M.grading.piece q = ⊥) (a : QuadraticQuotient R) (x : M) :
    a • x = aug R a • x := by
  rw [GradedModuleCat.smul_eq_decompose_zero_smul_of_concentrated hM]
  have ha0 : (DirectSum.decompose (quadraticQuotientPiece R) a 0 : QuadraticQuotient R) ∈
      LinearMap.range (Algebra.linearMap k (QuadraticQuotient R)) :=
    quadraticQuotientPiece_zero_eq_range R ▸ (DirectSum.decompose _ a 0).2
  obtain ⟨c, hc⟩ := ha0
  have haug : aug R a = c := by
    classical
    have hsum := congrArg (aug R) (DirectSum.sum_support_decompose (quadraticQuotientPiece R) a)
    rw [map_sum] at hsum
    have hzero : ∀ i : ℤ, i ≠ 0 →
        aug R (DirectSum.decompose (quadraticQuotientPiece R) a i : QuadraticQuotient R) = 0 := by
      intro i hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hbot : (DirectSum.decompose (quadraticQuotientPiece R) a i : QuadraticQuotient R) =
            0 := (Submodule.mem_bot k).1
          (quadraticQuotientPiece_neg R hlt ▸ (DirectSum.decompose _ a i).2)
        simp [hbot]
      · exact aug_eq_zero_of_mem_piece R hgt (DirectSum.decompose _ a i).2
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ hzero i hi) (fun h0 ↦ by
      simp [DFinsupp.notMem_support_iff.1 h0]), ← hc, Algebra.linearMap_apply] at hsum
    simpa using hsum.symm
  rw [← hc, Algebra.linearMap_apply, algebraMap_smul, haug]

/-- Lift a `k`-linear map from a module concentrated in degree `p` to
`(trivialModule R).shiftObj p`. -/
def ofLinearMapToShiftTrivial (R : Submodule k (V ⊗[k] V))
    {M : GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)} {p : ℤ}
    (hM : ∀ q, q ≠ p → M.grading.piece q = ⊥) (φ : M →ₗ[k] k) :
    M ⟶ (trivialModule R).shiftObj p :=
  GradedModuleCat.ofHom
    { toFun := fun x ↦ ULift.up (φ x), map_add' := fun x y ↦ ULift.ext (φ.map_add x y)
      map_smul' := fun a x ↦ ULift.ext <| by
        rw [smul_eq_aug_smul_of_concentrated R hM a x, φ.map_smul]
        change _ = aug R a * φ x; simp [smul_eq_mul] }
    (TauCeti.LinearMap.isHomogeneous_def.2 fun q x hx ↦ by
      by_cases hq : q = p
      · subst hq; rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff, sub_self,
          trivialModule_piece_zero]; exact Submodule.mem_top
      · have hx0 : x = 0 := by simpa [hM q hq] using hx
        subst hx0; simp)

@[simp]
theorem ofLinearMapToShiftTrivial_apply (R : Submodule k (V ⊗[k] V))
    {M : GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)} {p : ℤ}
    (hM : ∀ q, q ≠ p → M.grading.piece q = ⊥) (φ : M →ₗ[k] k) (x : M) :
    (ofLinearMapToShiftTrivial R hM φ).hom x = ULift.up (φ x) := by rfl

end GradingAndAugmentation

section GradingField

variable {k : Type uK} {V : Type uV} [Field k] [AddCommGroup V] [Module k V]

/-- Over a field `k`, `quadraticQuotientPiece R 0` is a semisimple ring. -/
theorem isSemisimpleRing_quadraticQuotientPiece_zero (R : Submodule k (V ⊗[k] V)) :
    IsSemisimpleRing ↥(quadraticQuotientPiece R 0) :=
  RingEquiv.isSemisimpleRing (pieceZeroAlgEquiv R).symm.toRingEquiv

scoped instance instIsSemisimpleRingQuadraticQuotientPieceZero (R : Submodule k (V ⊗[k] V)) :
    IsSemisimpleRing ↥(quadraticQuotientPiece R 0) :=
  isSemisimpleRing_quadraticQuotientPiece_zero R

/-- `trivialModule R` is finite-dimensional over `k`. -/
theorem finite_trivialModule (R : Submodule k (V ⊗[k] V)) : Module.Finite k (trivialModule R) :=
  Module.Finite.equiv (ULift.moduleEquiv (R := k) (M := k)).symm

/-- A bounded-below minimal resolution of `trivialModule R` is linear iff diagonal Ext against
shifts `(trivialModule R).shiftObj p` vanishes off the diagonal. -/
theorem isMinimal_isLinear_iff_subsingleton_ext_shift (R : Submodule k (V ⊗[k] V))
    {r : GradedProjectiveResolution.{uK, max uK uV, max uK uV, max uK uV}
      (quadraticQuotientPiece R) (trivialModule R).grading}
    (hr : r.IsMinimal) (b : ℕ → ℤ) (hbelow : ∀ n p, p < b n → (r.grading n).piece p = ⊥) :
    r.IsLinear ↔ ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
      Subsingleton (Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj p) n) := by
  let _ : HasExt.{max uK uV} (GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)) :=
    hasExt_quadraticQuotient R
  refine ⟨fun hlin n p hnp ↦
    hlin.subsingleton_ext_shiftObj_of_ne (fun _ hq ↦ trivialModule_piece_ne_zero R hq) n p hnp,
    fun hExt ↦ (GradedProjectiveResolution.isLinear_iff_piece_le_positive_smul_top
      (fun _ hp ↦ quadraticQuotientPiece_neg R hp) b hbelow).2 fun n p hpn ↦ ?_⟩
  let Q := (r.termObj n).degreeQuotient p
  have hQ : ∀ q, q ≠ p → Q.grading.piece q = ⊥ :=
    fun _ hq ↦ (r.termObj n).degreeQuotient_piece_eq_bot hq
  refine (r.termObj n).piece_le_positive_smul_top_of_subsingleton_hom
    (fun _ hp ↦ quadraticQuotientPiece_neg R hp) p (subsingleton_of_forall_eq 0 fun f ↦ ?_)
  by_contra hf0
  have hne : ∃ x : Q, x ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hf0 (by ext y; exact hzero (f.hom y))
  obtain ⟨x, hx0⟩ := hne
  obtain ⟨φ, _, hφx⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule k Q) →ₗ[k] k)
    (by simpa using hx0) (1 : k)
  have hshift : ∀ q, q ≠ p → ((trivialModule R).shiftObj p).grading.piece q = ⊥ := by
    simpa using GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated
      (fun _ hq ↦ trivialModule_piece_ne_zero R hq) p
  have hSub : Subsingleton (r.termObj n ⟶ (trivialModule R).shiftObj p) :=
    (hr.subsingleton_ext_iff
      (((trivialModule R).shiftObj p).positive_smul_top_eq_bot_of_concentrated p hshift) n).1
      (hExt n p hpn.symm)
  obtain ⟨y, hy⟩ := (r.termObj n).degreeQuotientπ_surjective p x
  have h0 := congrArg (fun g : r.termObj n ⟶ (trivialModule R).shiftObj p ↦ g.hom y)
    (hSub.elim ((r.termObj n).degreeQuotientπ p ≫ ofLinearMapToShiftTrivial R hQ φ) 0)
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hy, GradedModuleCat.hom_zero,
    LinearMap.zero_apply] at h0
  have h0' : (ofLinearMapToShiftTrivial R hQ φ).hom x = 0 := h0
  rw [ofLinearMapToShiftTrivial_apply, hφx] at h0'; exact one_ne_zero (congrArg ULift.down h0')

/-- `trivialModule R` admits a linear graded projective resolution iff diagonal Ext against shifts
`(trivialModule R).shiftObj p` vanishes off the diagonal. -/
theorem exists_isLinear_trivialModule_iff_subsingleton_ext_shift (R : Submodule k (V ⊗[k] V)) :
    (∃ r : GradedProjectiveResolution.{uK, max uK uV, max uK uV, max uK uV}
        (quadraticQuotientPiece R) (trivialModule R).grading, r.IsLinear) ↔
      ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
        Subsingleton (Ext.{max uK uV} (trivialModule R) ((trivialModule R).shiftObj p) n) := by
  let _ : HasExt.{max uK uV} (GradedModuleCat.{max uK uV} (quadraticQuotientPiece R)) :=
    hasExt_quadraticQuotient R
  let _ : IsSemisimpleRing ↥(quadraticQuotientPiece R 0) :=
    isSemisimpleRing_quadraticQuotientPiece_zero R
  refine ⟨fun ⟨r, hr⟩ n p hnp ↦
    hr.subsingleton_ext_shiftObj_of_ne (fun _ hq ↦ trivialModule_piece_ne_zero R hq) n p hnp,
    fun hExt ↦ ?_⟩
  obtain ⟨r, hr, hbelow⟩ := GradedProjectiveResolution.exists_isMinimal
    (fun _ hp ↦ quadraticQuotientPiece_neg R hp) (trivialModule R) 0
    (fun _ hp ↦ trivialModule_piece_ne_zero R (ne_of_lt hp))
  exact ⟨r, (isMinimal_isLinear_iff_subsingleton_ext_shift R hr (fun _ ↦ 0) hbelow).2 hExt⟩

end GradingField

end PaperLib.KoszulDual

end

end
