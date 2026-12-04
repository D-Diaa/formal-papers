/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.TensorProduct.PiTensorProduct
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.TensorProduct.Pi
public import TauCeti.RingTheory.WeilRestriction.Basic

/-!
# Product and Split-Base Tensor Decompositions of Weil Restrictions

This module establishes the finite coproduct universal property of indexed algebra tensor products
`⨂[R] i, W i` in commutative `R`-algebras, the coordinate-swap algebra equivalence
`PaperLib.Prod.braid`, joint contravariant-covariant functoriality of
`WeilRestriction A B (B ⊗[A] D)` in `B` and `D`, the binary product base decomposition
`WeilRestriction A (B₁ × B₂) ((B₁ × B₂) ⊗[A] D) ≃ₐ[A]
  WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D)`,
and the indexed tensor-power decomposition
`WeilRestriction A B (B ⊗[A] D) ≃ₐ[A] ⨂[A] _ : ι, D` along a finite splitting
`e : B ≃ₐ[A] (ι → A)` together with bijection reindexing and permutation equivariance, proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.PiTensorProduct.algHomEquivPi`: finite coproduct universal equivalence
  `((⨂[R] i, W i) →ₐ[R] T) ≃ (∀ i, W i →ₐ[R] T)` for commutative `R`-algebras.
* `PaperLib.Prod.braid`: coordinate-swap `R`-algebra equivalence `(B₁ × B₂) ≃ₐ[R] B₂ × B₁`.
* `PaperLib.WeilRestriction.mapTensorHom`, `PaperLib.WeilRestriction.congrTensorHom`:
  contravariant-covariant functoriality of `WeilRestriction A B (B ⊗[A] D)` in `B` and `D`.
* `PaperLib.WeilRestriction.prodBaseTensorAlgEquiv`: binary product base decomposition of
  `WeilRestriction A (B₁ × B₂) ((B₁ × B₂) ⊗[A] D)`.
* `PaperLib.WeilRestriction.splitEvalAlgHom`, `PaperLib.WeilRestriction.splitBaseTensorAlgEquiv`:
  coordinate evaluations and scalar-extended split-base Weil restriction isomorphism.

## Main results

* `PaperLib.PiTensorProduct.algHomEquivPi_apply`,
  `PaperLib.PiTensorProduct.algHomEquivPi_symm_comp_singleAlgHom`,
  `PaperLib.PiTensorProduct.algHomEquivPi_symm_singleAlgHom`,
  `PaperLib.PiTensorProduct.algHomEquivPi_comp`,
  `PaperLib.PiTensorProduct.algHomEquivPi_symm_def`,
  `PaperLib.PiTensorProduct.algHomEquivPi_symm_tprod`: evaluation, naturality, and pure-tensor
  formulas for `PaperLib.PiTensorProduct.algHomEquivPi`.
* `PaperLib.Prod.braid_def`, `PaperLib.Prod.braid_apply`, `PaperLib.Prod.braid_symm`,
  `PaperLib.Prod.fst_comp_braid`, `PaperLib.Prod.snd_comp_braid`: symmetry and projection laws
  for `PaperLib.Prod.braid`.
* `PaperLib.WeilRestriction.tensorHomEquiv_comp_mapTensorHom`,
  `PaperLib.WeilRestriction.mapTensorHom_id`, `PaperLib.WeilRestriction.mapTensorHom_comp`,
  `PaperLib.WeilRestriction.congrTensorHom_symm`, `PaperLib.WeilRestriction.congrTensorHom_refl`,
  `PaperLib.WeilRestriction.congrTensorHom_trans`: `T`-point characterization and functoriality
  for `mapTensorHom` and `congrTensorHom`.
* `PaperLib.WeilRestriction.prodBaseTensorAlgEquiv_def`,
  `PaperLib.WeilRestriction.tensorHomEquiv_comp_prodBaseTensorAlgEquiv`,
  `PaperLib.WeilRestriction.prodBaseTensorAlgEquiv_comp_mapTensorHom_fst`,
  `PaperLib.WeilRestriction.prodBaseTensorAlgEquiv_comp_mapTensorHom_snd`,
  `PaperLib.WeilRestriction.prodBaseTensorAlgEquiv_symm_comp_includeLeft`,
  `PaperLib.WeilRestriction.prodBaseTensorAlgEquiv_symm_comp_includeRight`,
  `PaperLib.WeilRestriction.comm_comp_prodBaseTensorAlgEquiv`,
  `PaperLib.WeilRestriction.prodBaseTensorAlgEquiv_naturality`: factor projections, braid
  symmetry, and naturality of `prodBaseTensorAlgEquiv`.
* `PaperLib.WeilRestriction.splitBaseTensorAlgEquiv_symm_def`,
  `PaperLib.WeilRestriction.tensorHomEquiv_comp_splitBaseTensorAlgEquiv`,
  `PaperLib.WeilRestriction.splitBaseTensorAlgEquiv_symm_singleAlgHom`,
  `PaperLib.WeilRestriction.splitBaseTensorAlgEquiv_naturality`,
  `PaperLib.WeilRestriction.splitBaseTensorAlgEquiv_symm_tprod`,
  `PaperLib.WeilRestriction.reindexAlgEquiv_comp_splitBaseTensorAlgEquiv`,
  `PaperLib.WeilRestriction.permAlgEquiv_comp_splitBaseTensorAlgEquiv`: naturality, pure-tensor
  inverse formula, and reindexing/permutation equivariance for `splitBaseTensorAlgEquiv`.
* `PaperLib.WeilRestriction.nontrivial_weilRestriction_prod_polynomial_int`,
  `PaperLib.WeilRestriction.nontrivial_tensor_weilRestriction_int_polynomial`,
  `PaperLib.WeilRestriction.prodBraidAlgEquiv_polynomial_int_ne_one`,
  `PaperLib.WeilRestriction.nontrivial_weilRestriction_fin_two_polynomial_int`,
  `PaperLib.WeilRestriction.splitPermAlgEquiv_swap_fin_two_ne_one`: concrete `[Nontrivial]` and
  non-identity coordinate-swap/permutation witnesses over `ℤ`.

## References

* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer-Verlag, Berlin (1990), §7.6, Prop. 2,
  doi:10.1007/978-3-642-51438-8.
* J. S. Milne, *Algebraic Groups*, Cambridge Studies in Advanced Mathematics 170, Cambridge
  University Press (2017), Lem. 14.39, doi:10.1017/9781316711736.
* [N. Bourbaki, *Algebra I. Chapters 1--3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* J. Nicaise and J. Sebag, *Motivic Serre invariants and Weil restriction*, J. Algebra 319 (2008),
  1585--1610, doi:10.1016/j.jalgebra.2007.11.006.

## Tags

Weil restriction, indexed tensor product, product decomposition, split base, equivariance
-/

public noncomputable section

open scoped TensorProduct

namespace PaperLib

namespace PiTensorProduct

open _root_.PiTensorProduct

section Coproduct

variable {R : Type*} [CommSemiring R] {ι : Type*}

section Finite

variable [Finite ι]
  (W : ι → Type*) [∀ i, CommSemiring (W i)] [∀ i, Algebra R (W i)]
  (T : Type*) [CommSemiring T] [Algebra R T]

/-- Finite coproduct universal property of `PiTensorProduct` in commutative `R`-algebras:
`R`-algebra homomorphisms `(⨂[R] i, W i) →ₐ[R] T` correspond bijectively to indexed families of
`R`-algebra homomorphisms `∀ i, W i →ₐ[R] T`. -/
@[expose]
def algHomEquivPi : ((⨂[R] i, W i) →ₐ[R] T) ≃ (∀ i, W i →ₐ[R] T) where
  toFun g i := by classical exact g.comp (singleAlgHom i)
  invFun f := by
    let _ := Fintype.ofFinite ι
    exact liftAlgHom ((MultilinearMap.mkPiAlgebra R ι T).compLinearMap fun i ↦ (f i).toLinearMap)
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          AlgHom.toLinearMap_apply, Pi.one_apply, map_one, Finset.prod_const_one])
      (fun x y ↦ by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  left_inv g := by
    let _ := Fintype.ofFinite ι
    classical
    refine algHom_ext fun i ↦ AlgHom.ext fun w ↦ ?_
    rw [AlgHom.comp_apply, singleAlgHom_apply, (liftAlgHom_apply _ _ _ _).trans (lift.tprod _)]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply]
    rw [Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · simp
    · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, AlgHom.comp_apply, map_one, map_one]
  right_inv f := by
    let _ := Fintype.ofFinite ι
    ext i w
    classical
    change (liftAlgHom ((MultilinearMap.mkPiAlgebra R ι T).compLinearMap fun j ↦ (f j).toLinearMap)
      _ _).comp (singleAlgHom i) w = f i w
    rw [AlgHom.comp_apply, singleAlgHom_apply, (liftAlgHom_apply _ _ _ _).trans (lift.tprod _)]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply]
    rw [Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · simp
    · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]

variable {W T}

/-- The `i`-th component of `algHomEquivPi W T g` precomposes `g` with `singleAlgHom i`. -/
@[simp, grind =]
theorem algHomEquivPi_apply [DecidableEq ι] (g : (⨂[R] i, W i) →ₐ[R] T) (i : ι) :
    algHomEquivPi W T g i = g.comp (singleAlgHom i) := by
  dsimp only [algHomEquivPi, Equiv.coe_fn_mk]
  congr!

/-- Precomposing `(algHomEquivPi W T).symm f` with `singleAlgHom i` recovers `f i`. -/
@[simp, grind =]
theorem algHomEquivPi_symm_comp_singleAlgHom [DecidableEq ι]
    (f : ∀ i, W i →ₐ[R] T) (i : ι) :
    ((algHomEquivPi W T).symm f).comp (singleAlgHom i) = f i := by
  have h := (algHomEquivPi W T).apply_symm_apply f
  have hi := congrFun h i
  rwa [algHomEquivPi_apply] at hi

/-- Evaluating `(algHomEquivPi W T).symm f` on `singleAlgHom i w` yields `f i w`. -/
@[simp↓, grind =]
theorem algHomEquivPi_symm_singleAlgHom [DecidableEq ι]
    (f : ∀ i, W i →ₐ[R] T) (i : ι) (w : W i) :
    (algHomEquivPi W T).symm f (singleAlgHom i w) = f i w :=
  DFunLike.congr_fun (algHomEquivPi_symm_comp_singleAlgHom f i) w

/-- Naturality of `PiTensorProduct.algHomEquivPi` in the target commutative `R`-algebra `T`. -/
theorem algHomEquivPi_comp {T' : Type*} [CommSemiring T'] [Algebra R T']
    (g : (⨂[R] i, W i) →ₐ[R] T) (k : T →ₐ[R] T') :
    algHomEquivPi W T' (k.comp g) = fun i ↦ k.comp (algHomEquivPi W T g i) := by
  classical
  ext i w
  simp [algHomEquivPi_apply]

end Finite

section Fintype

variable [Fintype ι]
  {W : ι → Type*} [∀ i, CommSemiring (W i)] [∀ i, Algebra R (W i)]
  {T : Type*} [CommSemiring T] [Algebra R T]

/-- Explicit formula for `(algHomEquivPi W T).symm` via `PiTensorProduct.liftAlgHom` when `ι` is
equipped with a `Fintype` instance. -/
theorem algHomEquivPi_symm_def (f : ∀ i, W i →ₐ[R] T) :
    (algHomEquivPi W T).symm f =
      liftAlgHom ((MultilinearMap.mkPiAlgebra R ι T).compLinearMap fun i ↦ (f i).toLinearMap)
        (by
          simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
            AlgHom.toLinearMap_apply, Pi.one_apply, map_one, Finset.prod_const_one])
        (fun x y ↦ by
          simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
            AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]) := by
  classical
  refine algHom_ext fun i ↦ AlgHom.ext fun w ↦ ?_
  rw [AlgHom.comp_apply, algHomEquivPi_symm_singleAlgHom, AlgHom.comp_apply, singleAlgHom_apply,
    (liftAlgHom_apply _ _ _ _).trans (lift.tprod _)]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    AlgHom.toLinearMap_apply]
  rw [Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp)]
  · simp
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]

/-- Evaluating `(algHomEquivPi W T).symm f` on a pure tensor `tprod R x` multiplies `f i (x i)`. -/
@[simp, grind =]
theorem algHomEquivPi_symm_tprod (f : ∀ i, W i →ₐ[R] T) (x : ∀ i, W i) :
    (algHomEquivPi W T).symm f (tprod R x) = ∏ i, f i (x i) := by
  rw [algHomEquivPi_symm_def, liftAlgHom_apply, lift.tprod]
  simp

end Fintype

end Coproduct

end PiTensorProduct

namespace Prod

section Braid

variable (R B₁ B₂ : Type*) [CommSemiring R] [Semiring B₁] [Semiring B₂]
  [Algebra R B₁] [Algebra R B₂]

/-- Coordinate-swap symmetry `(B₁ × B₂) ≃ₐ[R] B₂ × B₁` of binary product `R`-algebras. -/
@[expose]
def braid : (B₁ × B₂) ≃ₐ[R] B₂ × B₁ :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ ↦ rfl

/-- Defining formula for `Prod.braid` via `RingEquiv.prodComm`. -/
theorem braid_def :
    braid R B₁ B₂ = AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ ↦ rfl :=
  rfl

variable {R B₁ B₂}

/-- `Prod.braid R B₁ B₂` swaps the two coordinates of `p : B₁ × B₂`. -/
@[simp, grind =]
theorem braid_apply (p : B₁ × B₂) : braid R B₁ B₂ p = p.swap := rfl

/-- The inverse of `Prod.braid R B₁ B₂` is `Prod.braid R B₂ B₁`. -/
@[simp, grind =]
theorem braid_symm : (braid R B₁ B₂).symm = braid R B₂ B₁ := rfl

/-- Composing `AlgHom.fst` with `Prod.braid` gives `AlgHom.snd`. -/
@[simp, grind =]
theorem fst_comp_braid : (AlgHom.fst R B₂ B₁).comp (braid R B₁ B₂).toAlgHom = AlgHom.snd R B₁ B₂ :=
  rfl

/-- Composing `AlgHom.snd` with `Prod.braid` gives `AlgHom.fst`. -/
@[simp, grind =]
theorem snd_comp_braid : (AlgHom.snd R B₂ B₁).comp (braid R B₁ B₂).toAlgHom = AlgHom.fst R B₁ B₂ :=
  rfl

end Braid

end Prod

namespace WeilRestriction

open TauCeti.Algebra
open TauCeti.Algebra.WeilRestriction

section TensorHomFunctoriality

variable {A B B' : Type*} [CommRing A] [CommRing B] [CommRing B']
  [Algebra A B] [Algebra A B']
  [Module.Finite A B] [Module.Projective A B]
  [Module.Finite A B'] [Module.Projective A B']
  {D D' : Type*} [CommRing D] [CommRing D'] [Algebra A D] [Algebra A D']

/-- Joint functoriality of `WeilRestriction A B (B ⊗[A] D)` contravariantly along `ψ : B' →ₐ[A] B`
and covariantly along `φ : D →ₐ[A] D'`. -/
@[expose]
def mapTensorHom (ψ : B' →ₐ[A] B) (φ : D →ₐ[A] D') :
    WeilRestriction A B (B ⊗[A] D) →ₐ[A] WeilRestriction A B' (B' ⊗[A] D') :=
  (tensorHomEquiv A B D _).symm
    ((Algebra.TensorProduct.map (AlgHom.id A _) ψ).comp
      ((tensorHomEquiv A B' D' _ (AlgHom.id A _)).comp φ))

/-- Defining formula for `WeilRestriction.mapTensorHom` via `WeilRestriction.tensorHomEquiv`. -/
theorem mapTensorHom_def (ψ : B' →ₐ[A] B) (φ : D →ₐ[A] D') :
    mapTensorHom ψ φ =
      (tensorHomEquiv A B D _).symm
        ((Algebra.TensorProduct.map (AlgHom.id A _) ψ).comp
          ((tensorHomEquiv A B' D' _ (AlgHom.id A _)).comp φ)) :=
  rfl

/-- Effect of `WeilRestriction.mapTensorHom` under `WeilRestriction.tensorHomEquiv`. -/
theorem tensorHomEquiv_comp_mapTensorHom {T : Type*} [CommRing T] [Algebra A T]
    (ψ : B' →ₐ[A] B) (φ : D →ₐ[A] D') (g : WeilRestriction A B' (B' ⊗[A] D') →ₐ[A] T) :
    tensorHomEquiv A B D T (g.comp (mapTensorHom ψ φ)) =
      (Algebra.TensorProduct.map (AlgHom.id A T) ψ).comp ((tensorHomEquiv A B' D' T g).comp φ) := by
  rw [tensorHomEquiv_comp, mapTensorHom_def, Equiv.apply_symm_apply]
  ext d
  simp only [AlgHom.comp_apply]
  have h1 :
      (Algebra.TensorProduct.map g (AlgHom.id A B)).comp
        (Algebra.TensorProduct.map (AlgHom.id A _) ψ) =
      (Algebra.TensorProduct.map (AlgHom.id A T) ψ).comp
        (Algebra.TensorProduct.map g (AlgHom.id A B')) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id, AlgHom.id_comp, AlgHom.comp_id, AlgHom.id_comp]
  have h2 := DFunLike.congr_fun h1 (tensorHomEquiv A B' D' _ (AlgHom.id A _) (φ d))
  have h3 := DFunLike.congr_fun
    (tensorHomEquiv_comp (A := A) (B := B') (D := D') (AlgHom.id A _) g) (φ d)
  simp only [AlgHom.comp_id, AlgHom.comp_apply] at h2 h3
  exact h2.trans (congrArg (Algebra.TensorProduct.map (AlgHom.id A T) ψ) h3.symm)

/-- `WeilRestriction.mapTensorHom` on identity homomorphisms is the identity homomorphism. -/
@[simp, grind =]
theorem mapTensorHom_id :
    mapTensorHom (AlgHom.id A B) (AlgHom.id A D) =
      AlgHom.id A (WeilRestriction A B (B ⊗[A] D)) := by
  apply (tensorHomEquiv A B D _).injective
  rw [← AlgHom.id_comp (mapTensorHom (AlgHom.id A B) (AlgHom.id A D)),
    tensorHomEquiv_comp_mapTensorHom]
  simp

/-- Composition law for `WeilRestriction.mapTensorHom`. -/
theorem mapTensorHom_comp {B'' D'' : Type*} [CommRing B''] [CommRing D'']
    [Algebra A B''] [Algebra A D''] [Module.Finite A B''] [Module.Projective A B'']
    (ψ₁ : B' →ₐ[A] B) (ψ₂ : B'' →ₐ[A] B') (φ₁ : D →ₐ[A] D') (φ₂ : D' →ₐ[A] D'') :
    (mapTensorHom ψ₂ φ₂).comp (mapTensorHom ψ₁ φ₁) = mapTensorHom (ψ₁.comp ψ₂) (φ₂.comp φ₁) := by
  apply (tensorHomEquiv A B D _).injective
  rw [tensorHomEquiv_comp_mapTensorHom]
  nth_rw 1 [← AlgHom.id_comp (mapTensorHom ψ₂ φ₂)]
  rw [tensorHomEquiv_comp_mapTensorHom,
    ← AlgHom.id_comp (mapTensorHom (ψ₁.comp ψ₂) (φ₂.comp φ₁)),
    tensorHomEquiv_comp_mapTensorHom]
  ext d
  simp only [AlgHom.comp_apply]
  have hmap :
      (Algebra.TensorProduct.map (AlgHom.id A (WeilRestriction A B'' (B'' ⊗[A] D''))) ψ₁).comp
        (Algebra.TensorProduct.map (AlgHom.id A _) ψ₂) =
      Algebra.TensorProduct.map (AlgHom.id A _) (ψ₁.comp ψ₂) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  exact DFunLike.congr_fun hmap _

/-- Congruence of `WeilRestriction A B (B ⊗[A] D)` along `eB : B ≃ₐ[A] B'` and `eD : D ≃ₐ[A] D'`. -/
@[expose]
def congrTensorHom (eB : B ≃ₐ[A] B') (eD : D ≃ₐ[A] D') :
    WeilRestriction A B (B ⊗[A] D) ≃ₐ[A] WeilRestriction A B' (B' ⊗[A] D') :=
  AlgEquiv.ofAlgHom
    (mapTensorHom eB.symm.toAlgHom eD.toAlgHom)
    (mapTensorHom eB.toAlgHom eD.symm.toAlgHom)
    (by
      rw [mapTensorHom_comp]
      convert mapTensorHom_id (A := A) (B := B') (D := D') <;> ext <;> simp)
    (by
      rw [mapTensorHom_comp]
      convert mapTensorHom_id (A := A) (B := B) (D := D) <;> ext <;> simp)

/-- Defining formula for `WeilRestriction.congrTensorHom`. -/
theorem congrTensorHom_def (eB : B ≃ₐ[A] B') (eD : D ≃ₐ[A] D') :
    congrTensorHom eB eD =
      AlgEquiv.ofAlgHom
        (mapTensorHom eB.symm.toAlgHom eD.toAlgHom)
        (mapTensorHom eB.toAlgHom eD.symm.toAlgHom)
        (by
          rw [mapTensorHom_comp]
          convert mapTensorHom_id (A := A) (B := B') (D := D') <;> ext <;> simp)
        (by
          rw [mapTensorHom_comp]
          convert mapTensorHom_id (A := A) (B := B) (D := D) <;> ext <;> simp) :=
  rfl

/-- The underlying `A`-algebra homomorphism of `congrTensorHom eB eD` is
`mapTensorHom eB.symm.toAlgHom eD.toAlgHom`. -/
@[simp, grind =]
theorem toAlgHom_congrTensorHom (eB : B ≃ₐ[A] B') (eD : D ≃ₐ[A] D') :
    (congrTensorHom eB eD).toAlgHom = mapTensorHom eB.symm.toAlgHom eD.toAlgHom :=
  rfl

/-- Applying `congrTensorHom eB eD` evaluates `mapTensorHom eB.symm.toAlgHom eD.toAlgHom`. -/
@[simp, grind =]
theorem congrTensorHom_apply (eB : B ≃ₐ[A] B') (eD : D ≃ₐ[A] D')
    (x : WeilRestriction A B (B ⊗[A] D)) :
    congrTensorHom eB eD x = mapTensorHom eB.symm.toAlgHom eD.toAlgHom x :=
  rfl

/-- The inverse of `congrTensorHom eB eD` is `congrTensorHom eB.symm eD.symm`. -/
@[simp, grind =]
theorem congrTensorHom_symm (eB : B ≃ₐ[A] B') (eD : D ≃ₐ[A] D') :
    (congrTensorHom eB eD).symm = congrTensorHom eB.symm eD.symm :=
  rfl

/-- `congrTensorHom` on identity equivalences is the identity equivalence. -/
@[simp, grind =]
theorem congrTensorHom_refl :
    congrTensorHom (AlgEquiv.refl : B ≃ₐ[A] B) (AlgEquiv.refl : D ≃ₐ[A] D) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| by
    rw [toAlgHom_congrTensorHom]
    exact mapTensorHom_id

/-- Composition law for `WeilRestriction.congrTensorHom`. -/
theorem congrTensorHom_trans {B'' D'' : Type*} [CommRing B''] [CommRing D'']
    [Algebra A B''] [Algebra A D''] [Module.Finite A B''] [Module.Projective A B'']
    (eB₁ : B ≃ₐ[A] B') (eB₂ : B' ≃ₐ[A] B'') (eD₁ : D ≃ₐ[A] D') (eD₂ : D' ≃ₐ[A] D'') :
    congrTensorHom (eB₁.trans eB₂) (eD₁.trans eD₂) =
      (congrTensorHom eB₁ eD₁).trans (congrTensorHom eB₂ eD₂) :=
  AlgEquiv.coe_toAlgHom_injective <| by
    rw [toAlgHom_congrTensorHom]
    change mapTensorHom (eB₁.symm.toAlgHom.comp eB₂.symm.toAlgHom)
        (eD₂.toAlgHom.comp eD₁.toAlgHom) =
      (congrTensorHom eB₂ eD₂).toAlgHom.comp (congrTensorHom eB₁ eD₁).toAlgHom
    rw [toAlgHom_congrTensorHom, toAlgHom_congrTensorHom, mapTensorHom_comp]

end TensorHomFunctoriality

section ProdBase

private theorem prodRight_map_id_symm {A B₁ B₂ T T' : Type*} [CommRing A] [CommRing B₁]
    [CommRing B₂] [Algebra A B₁] [Algebra A B₂] [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T'] (k : T →ₐ[A] T') (p : (T ⊗[A] B₁) × (T ⊗[A] B₂)) :
    Algebra.TensorProduct.prodRight A A T' B₁ B₂
      (Algebra.TensorProduct.map k (AlgHom.id A (B₁ × B₂))
        ((Algebra.TensorProduct.prodRight A A T B₁ B₂).symm p)) =
      (Algebra.TensorProduct.map k (AlgHom.id A B₁) p.1,
        Algebra.TensorProduct.map k (AlgHom.id A B₂) p.2) := by
  obtain ⟨z, rfl⟩ := (Algebra.TensorProduct.prodRight A A T B₁ B₂).surjective p
  rw [AlgEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul t b => ext <;> simp
  | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]

private theorem map_id_fst_prodRight_symm {A B₁ B₂ T : Type*} [CommRing A] [CommRing B₁]
    [CommRing B₂] [Algebra A B₁] [Algebra A B₂] [CommRing T] [Algebra A T]
    (p : (T ⊗[A] B₁) × (T ⊗[A] B₂)) :
    Algebra.TensorProduct.map (AlgHom.id A T) (AlgHom.fst A B₁ B₂)
        ((Algebra.TensorProduct.prodRight A A T B₁ B₂).symm p) = p.1 := by
  obtain ⟨z, rfl⟩ := (Algebra.TensorProduct.prodRight A A T B₁ B₂).surjective p
  rw [AlgEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul t b => simp
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

private theorem map_id_snd_prodRight_symm {A B₁ B₂ T : Type*} [CommRing A] [CommRing B₁]
    [CommRing B₂] [Algebra A B₁] [Algebra A B₂] [CommRing T] [Algebra A T]
    (p : (T ⊗[A] B₁) × (T ⊗[A] B₂)) :
    Algebra.TensorProduct.map (AlgHom.id A T) (AlgHom.snd A B₁ B₂)
        ((Algebra.TensorProduct.prodRight A A T B₁ B₂).symm p) = p.2 := by
  obtain ⟨z, rfl⟩ := (Algebra.TensorProduct.prodRight A A T B₁ B₂).surjective p
  rw [AlgEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul t b => simp
  | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy]

private theorem map_id_braid_prodRight_symm {A B₁ B₂ T : Type*} [CommRing A] [CommRing B₁]
    [CommRing B₂] [Algebra A B₁] [Algebra A B₂] [CommRing T] [Algebra A T]
    (p : (T ⊗[A] B₂) × (T ⊗[A] B₁)) :
    Algebra.TensorProduct.map (AlgHom.id A T) (Prod.braid A B₂ B₁).toAlgHom
        ((Algebra.TensorProduct.prodRight A A T B₂ B₁).symm p) =
      (Algebra.TensorProduct.prodRight A A T B₁ B₂).symm (p.2, p.1) := by
  apply (Algebra.TensorProduct.prodRight A A T B₁ B₂).injective
  rw [AlgEquiv.apply_symm_apply]
  obtain ⟨z, rfl⟩ := (Algebra.TensorProduct.prodRight A A T B₂ B₁).surjective p
  rw [AlgEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul t b => ext <;> simp
  | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]

variable (A B₁ B₂ D : Type*) [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing D]
  [Algebra A B₁] [Algebra A B₂] [Algebra A D]
  [Module.Finite A B₁] [Module.Projective A B₁]
  [Module.Finite A B₂] [Module.Projective A B₂]

private def prodBaseTargetEquiv (T : Type*) [CommRing T] [Algebra A T] :
    (WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D) →ₐ[A] T) ≃
      (D →ₐ[A] T ⊗[A] (B₁ × B₂)) where
  toFun g :=
    (Algebra.TensorProduct.prodRight A A T B₁ B₂).symm.toAlgHom.comp <|
      (tensorHomEquiv A B₁ D T (g.comp Algebra.TensorProduct.includeLeft)).prod
        (tensorHomEquiv A B₂ D T (g.comp Algebra.TensorProduct.includeRight))
  invFun h :=
    Algebra.TensorProduct.productMap
      ((tensorHomEquiv A B₁ D T).symm
        ((AlgHom.fst A (T ⊗[A] B₁) (T ⊗[A] B₂)).comp
          ((Algebra.TensorProduct.prodRight A A T B₁ B₂).toAlgHom.comp h)))
      ((tensorHomEquiv A B₂ D T).symm
        ((AlgHom.snd A (T ⊗[A] B₁) (T ⊗[A] B₂)).comp
          ((Algebra.TensorProduct.prodRight A A T B₁ B₂).toAlgHom.comp h)))
  left_inv g := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x₁ ↦ ?_) (AlgHom.ext fun x₂ ↦ ?_) <;>
      simp [← AlgHom.comp_assoc]
  right_inv h := by
    ext d
    apply (Algebra.TensorProduct.prodRight A A T B₁ B₂).injective
    ext <;> simp [← AlgHom.comp_assoc]

private theorem prodBaseTargetEquiv_comp {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T']
    (g : WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D) →ₐ[A] T)
    (k : T →ₐ[A] T') :
    prodBaseTargetEquiv A B₁ B₂ D T' (k.comp g) =
      (Algebra.TensorProduct.map k (AlgHom.id A (B₁ × B₂))).comp
        (prodBaseTargetEquiv A B₁ B₂ D T g) := by
  ext d
  apply (Algebra.TensorProduct.prodRight A A T' B₁ B₂).injective
  simp only [prodBaseTargetEquiv, Equiv.coe_fn_mk, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]
  rw [prodRight_map_id_symm k]
  ext <;> simp [AlgHom.comp_assoc, tensorHomEquiv_comp]

/-- **Binary product base decomposition of Weil restriction.** For finite projective `A`-algebras
`B₁`, `B₂` and a commutative `A`-algebra `D`, the Weil restriction of `(B₁ × B₂) ⊗[A] D`
along `B₁ × B₂` decomposes canonically as the tensor product of the Weil restrictions along `B₁`
and `B₂`. -/
def prodBaseTensorAlgEquiv :
    WeilRestriction A (B₁ × B₂) ((B₁ × B₂) ⊗[A] D) ≃ₐ[A]
      WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D) :=
  let f := (tensorHomEquiv A (B₁ × B₂) D _).symm (prodBaseTargetEquiv A B₁ B₂ D _ (AlgHom.id A _))
  let g := (prodBaseTargetEquiv A B₁ B₂ D _).symm (tensorHomEquiv A (B₁ × B₂) D _ (AlgHom.id A _))
  AlgEquiv.ofAlgHom f g
    ((prodBaseTargetEquiv A B₁ B₂ D _).injective <| by
      rw [prodBaseTargetEquiv_comp]; simp only [g, Equiv.apply_symm_apply]
      rw [← tensorHomEquiv_comp]; simp [f])
    ((tensorHomEquiv A (B₁ × B₂) D _).injective <| by
      rw [tensorHomEquiv_comp]; simp only [f, Equiv.apply_symm_apply]
      rw [← prodBaseTargetEquiv_comp]; simp [g])

/-- Explicit forward characterization of `WeilRestriction.prodBaseTensorAlgEquiv`. -/
theorem prodBaseTensorAlgEquiv_def :
    (prodBaseTensorAlgEquiv A B₁ B₂ D).toAlgHom =
      (tensorHomEquiv A (B₁ × B₂) D
          (WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D))).symm
        ((Algebra.TensorProduct.prodRight A A
            (WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D))
            B₁ B₂).symm.toAlgHom.comp
          ((tensorHomEquiv A B₁ D
              (WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D))
              Algebra.TensorProduct.includeLeft).prod
            (tensorHomEquiv A B₂ D
              (WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D))
              Algebra.TensorProduct.includeRight))) := by
  simp [prodBaseTensorAlgEquiv, prodBaseTargetEquiv, AlgEquiv.toAlgHom_ofAlgHom]

variable {A B₁ B₂ D}

/-- Pointwise characterization of `WeilRestriction.prodBaseTensorAlgEquiv` under
`WeilRestriction.tensorHomEquiv`. -/
theorem tensorHomEquiv_comp_prodBaseTensorAlgEquiv {T : Type*} [CommRing T] [Algebra A T]
    (g : WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D) →ₐ[A] T) :
    tensorHomEquiv A (B₁ × B₂) D T (g.comp (prodBaseTensorAlgEquiv A B₁ B₂ D).toAlgHom) =
      (Algebra.TensorProduct.prodRight A A T B₁ B₂).symm.toAlgHom.comp
        ((tensorHomEquiv A B₁ D T (g.comp Algebra.TensorProduct.includeLeft)).prod
          (tensorHomEquiv A B₂ D T (g.comp Algebra.TensorProduct.includeRight))) := by
  have h := prodBaseTargetEquiv_comp A B₁ B₂ D (AlgHom.id A _) g
  rw [AlgHom.comp_id] at h
  rw [tensorHomEquiv_comp]
  change (Algebra.TensorProduct.map g (AlgHom.id A (B₁ × B₂))).comp
      ((tensorHomEquiv A (B₁ × B₂) D _)
        ((tensorHomEquiv A (B₁ × B₂) D _).symm
          (prodBaseTargetEquiv A B₁ B₂ D _ (AlgHom.id A _)))) = _
  rw [Equiv.apply_symm_apply, ← h]
  rfl

/-- Compatibility of `WeilRestriction.prodBaseTensorAlgEquiv` with
`Algebra.TensorProduct.includeLeft` via first-factor projection `AlgHom.fst` on `B₁ × B₂`. -/
@[simp, grind =]
theorem prodBaseTensorAlgEquiv_comp_mapTensorHom_fst :
    (prodBaseTensorAlgEquiv A B₁ B₂ D).toAlgHom.comp
        (mapTensorHom (AlgHom.fst A B₁ B₂) (AlgHom.id A D)) =
      Algebra.TensorProduct.includeLeft := by
  apply (tensorHomEquiv A B₁ D _).injective
  rw [tensorHomEquiv_comp_mapTensorHom]
  have h := tensorHomEquiv_comp_prodBaseTensorAlgEquiv (A := A) (B₁ := B₁) (B₂ := B₂) (D := D)
    (AlgHom.id A _)
  rw [AlgHom.id_comp] at h
  rw [h]
  let W₁₂ := WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D)
  ext d
  simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, AlgHom.prod_apply]
  exact map_id_fst_prodRight_symm
    (tensorHomEquiv A B₁ D W₁₂ Algebra.TensorProduct.includeLeft d,
      tensorHomEquiv A B₂ D W₁₂ Algebra.TensorProduct.includeRight d)

/-- Compatibility of `WeilRestriction.prodBaseTensorAlgEquiv` with
`Algebra.TensorProduct.includeRight` via second-factor projection `AlgHom.snd` on `B₁ × B₂`. -/
@[simp, grind =]
theorem prodBaseTensorAlgEquiv_comp_mapTensorHom_snd :
    (prodBaseTensorAlgEquiv A B₁ B₂ D).toAlgHom.comp
        (mapTensorHom (AlgHom.snd A B₁ B₂) (AlgHom.id A D)) =
      Algebra.TensorProduct.includeRight := by
  apply (tensorHomEquiv A B₂ D _).injective
  rw [tensorHomEquiv_comp_mapTensorHom]
  have h := tensorHomEquiv_comp_prodBaseTensorAlgEquiv (A := A) (B₁ := B₁) (B₂ := B₂) (D := D)
    (AlgHom.id A _)
  rw [AlgHom.id_comp] at h
  rw [h]
  let W₁₂ := WeilRestriction A B₁ (B₁ ⊗[A] D) ⊗[A] WeilRestriction A B₂ (B₂ ⊗[A] D)
  ext d
  simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, AlgHom.prod_apply]
  exact map_id_snd_prodRight_symm
    (tensorHomEquiv A B₁ D W₁₂ Algebra.TensorProduct.includeLeft d,
      tensorHomEquiv A B₂ D W₁₂ Algebra.TensorProduct.includeRight d)

/-- Composing `(prodBaseTensorAlgEquiv A B₁ B₂ D).symm` with `includeLeft` gives
`mapTensorHom (AlgHom.fst A B₁ B₂) (AlgHom.id A D)`. -/
@[simp, grind =]
theorem prodBaseTensorAlgEquiv_symm_comp_includeLeft :
    (prodBaseTensorAlgEquiv A B₁ B₂ D).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft =
      mapTensorHom (AlgHom.fst A B₁ B₂) (AlgHom.id A D) := by
  rw [← prodBaseTensorAlgEquiv_comp_mapTensorHom_fst (A := A) (B₁ := B₁) (B₂ := B₂) (D := D),
    ← AlgHom.comp_assoc, AlgEquiv.symm_comp, AlgHom.id_comp]

/-- Composing `(prodBaseTensorAlgEquiv A B₁ B₂ D).symm` with `includeRight` gives
`mapTensorHom (AlgHom.snd A B₁ B₂) (AlgHom.id A D)`. -/
@[simp, grind =]
theorem prodBaseTensorAlgEquiv_symm_comp_includeRight :
    (prodBaseTensorAlgEquiv A B₁ B₂ D).symm.toAlgHom.comp Algebra.TensorProduct.includeRight =
      mapTensorHom (AlgHom.snd A B₁ B₂) (AlgHom.id A D) := by
  rw [← prodBaseTensorAlgEquiv_comp_mapTensorHom_snd (A := A) (B₁ := B₁) (B₂ := B₂) (D := D),
    ← AlgHom.comp_assoc, AlgEquiv.symm_comp, AlgHom.id_comp]

/-- Symmetry of `WeilRestriction.prodBaseTensorAlgEquiv` under `Prod.braid` on `B₁ × B₂` and
`Algebra.TensorProduct.comm` on the tensor product of Weil restrictions. -/
theorem comm_comp_prodBaseTensorAlgEquiv :
    (Algebra.TensorProduct.comm A
        (WeilRestriction A B₁ (B₁ ⊗[A] D))
        (WeilRestriction A B₂ (B₂ ⊗[A] D))).toAlgHom.comp
      (prodBaseTensorAlgEquiv A B₁ B₂ D).toAlgHom =
    (prodBaseTensorAlgEquiv A B₂ B₁ D).toAlgHom.comp
      (congrTensorHom (Prod.braid A B₁ B₂) AlgEquiv.refl).toAlgHom := by
  apply (tensorHomEquiv A (B₁ × B₂) D _).injective
  rw [tensorHomEquiv_comp_prodBaseTensorAlgEquiv, toAlgHom_congrTensorHom,
    tensorHomEquiv_comp_mapTensorHom]
  have h := tensorHomEquiv_comp_prodBaseTensorAlgEquiv (A := A) (B₁ := B₂) (B₂ := B₁) (D := D)
    (AlgHom.id A _)
  rw [AlgHom.id_comp] at h
  rw [h]
  ext d
  simp only [Algebra.TensorProduct.comm_comp_includeLeft,
    Algebra.TensorProduct.comm_comp_includeRight, Prod.braid_symm, AlgEquiv.refl_toAlgHom,
    AlgHom.comp_id, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.prod_apply]
  let W₂₁ := WeilRestriction A B₂ (B₂ ⊗[A] D) ⊗[A] WeilRestriction A B₁ (B₁ ⊗[A] D)
  exact (map_id_braid_prodRight_symm
    (tensorHomEquiv A B₂ D W₂₁ Algebra.TensorProduct.includeLeft d,
      tensorHomEquiv A B₁ D W₂₁ Algebra.TensorProduct.includeRight d)).symm

/-- Naturality of `WeilRestriction.prodBaseTensorAlgEquiv` in `D`. -/
theorem prodBaseTensorAlgEquiv_naturality {D' : Type*} [CommRing D'] [Algebra A D']
    (φ : D →ₐ[A] D') :
    (prodBaseTensorAlgEquiv A B₁ B₂ D').toAlgHom.comp
        (mapTensorHom (AlgHom.id A (B₁ × B₂)) φ) =
      (Algebra.TensorProduct.map
          (mapTensorHom (AlgHom.id A B₁) φ)
          (mapTensorHom (AlgHom.id A B₂) φ)).comp
        (prodBaseTensorAlgEquiv A B₁ B₂ D).toAlgHom := by
  apply (tensorHomEquiv A (B₁ × B₂) D _).injective
  have h := tensorHomEquiv_comp_prodBaseTensorAlgEquiv (A := A) (B₁ := B₁) (B₂ := B₂) (D := D')
    (AlgHom.id A _)
  rw [AlgHom.id_comp] at h
  rw [tensorHomEquiv_comp_mapTensorHom, h, tensorHomEquiv_comp_prodBaseTensorAlgEquiv,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    tensorHomEquiv_comp_mapTensorHom, tensorHomEquiv_comp_mapTensorHom]
  ext d
  simp

end ProdBase

section SplitBase

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {ι : Type*} (e : B ≃ₐ[A] (ι → A))

/-- The `i`-th coordinate evaluation `B →ₐ[A] A` attached to a splitting `e : B ≃ₐ[A] (ι → A)`. -/
def splitEvalAlgHom (i : ι) : B →ₐ[A] A :=
  (Pi.evalAlgHom A (fun _ : ι ↦ A) i).comp e.toAlgHom

/-- Defining formula for `WeilRestriction.splitEvalAlgHom`. -/
theorem splitEvalAlgHom_def (i : ι) :
    splitEvalAlgHom e i = (Pi.evalAlgHom A (fun _ : ι ↦ A) i).comp e.toAlgHom := by
  rfl

/-- Evaluating `splitEvalAlgHom e i` at `b : B` yields the `i`-th coordinate `e b i`. -/
@[simp, grind =]
theorem splitEvalAlgHom_apply (i : ι) (b : B) : splitEvalAlgHom e i b = e b i := by
  rfl

section SplitTensor

variable [Finite ι]

private def splitPiScalarEquiv (T : Type*) [CommRing T] [Algebra A T] :
    T ⊗[A] B ≃ₐ[T] (ι → T) := by
  let _ := Fintype.ofFinite ι
  classical
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e).trans
    (Algebra.TensorProduct.piScalarRight A T T ι)

private theorem splitPiScalarEquiv_apply {T : Type*} [CommRing T] [Algebra A T]
    (z : T ⊗[A] B) (i : ι) :
    splitPiScalarEquiv e T z i = (splitEvalAlgHom e i).sectionBaseChange T z := by
  let _ := Fintype.ofFinite ι
  classical
  induction z using TensorProduct.inductionOn with
  | tmul t b => simp [splitPiScalarEquiv, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem map_id_splitPiScalarEquiv_symm {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T'] (k : T →ₐ[A] T') (f : ι → T) :
    splitPiScalarEquiv e T'
      (Algebra.TensorProduct.map k (AlgHom.id A B) ((splitPiScalarEquiv e T).symm f)) =
      fun i ↦ k (f i) := by
  obtain ⟨z, rfl⟩ := (splitPiScalarEquiv e T).surjective f
  rw [AlgEquiv.symm_apply_apply]
  ext i
  rw [splitPiScalarEquiv_apply, splitPiScalarEquiv_apply, ← AlgHom.sectionBaseChange_rTensor]

private def splitTensorTargetEquiv (D : Type*) [CommRing D] [Algebra A D]
    (T : Type*) [CommRing T] [Algebra A T] :
    ((⨂[A] _ : ι, D) →ₐ[A] T) ≃ (D →ₐ[A] T ⊗[A] B) where
  toFun g := ((splitPiScalarEquiv e T).symm.restrictScalars A).toAlgHom.comp
    (AlgHom.pi (PiTensorProduct.algHomEquivPi (fun _ : ι ↦ D) T g))
  invFun h := (PiTensorProduct.algHomEquivPi (fun _ : ι ↦ D) T).symm
    (fun i ↦ (((splitEvalAlgHom e i).sectionBaseChange T).restrictScalars A).comp h)
  left_inv g := by
    apply (PiTensorProduct.algHomEquivPi (fun _ : ι ↦ D) T).injective
    rw [Equiv.apply_symm_apply]
    ext i d
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', ← splitPiScalarEquiv_apply,
      AlgEquiv.coe_restrictScalars, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      AlgHom.pi_apply]
  right_inv h := by
    ext d
    apply (splitPiScalarEquiv e T).injective
    ext i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_restrictScalars,
      Equiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgHom.pi_apply,
      AlgHom.coe_restrictScalars']
    exact (splitPiScalarEquiv_apply e (h d) i).symm

private theorem splitTensorTargetEquiv_comp {D T T' : Type*} [CommRing D] [Algebra A D]
    [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T']
    (g : (⨂[A] _ : ι, D) →ₐ[A] T) (k : T →ₐ[A] T') :
    splitTensorTargetEquiv e D T' (k.comp g) =
      (Algebra.TensorProduct.map k (AlgHom.id A B)).comp (splitTensorTargetEquiv e D T g) := by
  ext d
  apply (splitPiScalarEquiv e T').injective
  simp only [splitTensorTargetEquiv, Equiv.coe_fn_mk, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_restrictScalars, AlgEquiv.apply_symm_apply]
  rw [map_id_splitPiScalarEquiv_symm e k, PiTensorProduct.algHomEquivPi_comp]
  rfl

variable [Module.Finite A B] [Module.Projective A B]

/-- **Weil restriction of a scalar extension along a split finite algebra.** Given a splitting
`e : B ≃ₐ[A] (ι → A)` of a finite projective `A`-algebra `B` and a commutative `A`-algebra `D`,
`WeilRestriction A B (B ⊗[A] D)` is canonically isomorphic as an `A`-algebra to `⨂[A] _ : ι, D`. -/
def splitBaseTensorAlgEquiv (D : Type*) [CommRing D] [Algebra A D] :
    WeilRestriction A B (B ⊗[A] D) ≃ₐ[A] ⨂[A] _ : ι, D :=
  let f := (tensorHomEquiv A B D _).symm (splitTensorTargetEquiv e D _ (AlgHom.id A _))
  let g := (splitTensorTargetEquiv e D _).symm (tensorHomEquiv A B D _ (AlgHom.id A _))
  AlgEquiv.ofAlgHom f g
    ((splitTensorTargetEquiv e D _).injective <| by
      rw [splitTensorTargetEquiv_comp]; simp only [g, Equiv.apply_symm_apply]
      rw [← tensorHomEquiv_comp]; simp [f])
    ((tensorHomEquiv A B D _).injective <| by
      rw [tensorHomEquiv_comp]; simp only [f, Equiv.apply_symm_apply]
      rw [← splitTensorTargetEquiv_comp]; simp [g])

/-- Explicit inverse formula for `WeilRestriction.splitBaseTensorAlgEquiv` via
`PiTensorProduct.algHomEquivPi`. -/
theorem splitBaseTensorAlgEquiv_symm_def (D : Type*) [CommRing D] [Algebra A D] :
    (splitBaseTensorAlgEquiv e D).symm.toAlgHom =
      (PiTensorProduct.algHomEquivPi (fun _ : ι ↦ D) (WeilRestriction A B (B ⊗[A] D))).symm
        (fun i ↦ (((splitEvalAlgHom e i).sectionBaseChange
          (WeilRestriction A B (B ⊗[A] D))).restrictScalars A).comp
            (tensorHomEquiv A B D (WeilRestriction A B (B ⊗[A] D)) (AlgHom.id A _))) := by
  simp [splitBaseTensorAlgEquiv, splitTensorTargetEquiv, AlgEquiv.ofAlgHom_symm,
    AlgEquiv.toAlgHom_ofAlgHom]

/-- Pointwise characterization of `WeilRestriction.splitBaseTensorAlgEquiv` under
`WeilRestriction.tensorHomEquiv`. -/
theorem tensorHomEquiv_comp_splitBaseTensorAlgEquiv
    {D T : Type*} [CommRing D] [Algebra A D]
    [CommRing T] [Algebra A T] (g : (⨂[A] _ : ι, D) →ₐ[A] T) (i : ι) :
    (((splitEvalAlgHom e i).sectionBaseChange T).restrictScalars A).comp
        (tensorHomEquiv A B D T (g.comp (splitBaseTensorAlgEquiv e D).toAlgHom)) =
      PiTensorProduct.algHomEquivPi (fun _ : ι ↦ D) T g i := by
  have h := splitTensorTargetEquiv_comp e (D := D) (AlgHom.id A _) g
  rw [AlgHom.comp_id] at h
  have h2 : tensorHomEquiv A B D T (g.comp (splitBaseTensorAlgEquiv e D).toAlgHom) =
      splitTensorTargetEquiv e D T g := by
    rw [tensorHomEquiv_comp]
    change (Algebra.TensorProduct.map g (AlgHom.id A B)).comp
        (tensorHomEquiv A B D _ ((tensorHomEquiv A B D _).symm
          (splitTensorTargetEquiv e D _ (AlgHom.id A _)))) = _
    rw [Equiv.apply_symm_apply, ← h]
  rw [h2]
  ext d
  simp only [splitTensorTargetEquiv, Equiv.coe_fn_mk, AlgHom.comp_apply,
    AlgHom.coe_restrictScalars', ← splitPiScalarEquiv_apply, AlgEquiv.coe_restrictScalars,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, AlgHom.pi_apply]

/-- Evaluating `(splitBaseTensorAlgEquiv e D).symm` on `PiTensorProduct.singleAlgHom i d` applies
the `i`-th split evaluation section base change to the universal `tensorHomEquiv` image of `d`. -/
@[simp↓, grind =]
theorem splitBaseTensorAlgEquiv_symm_singleAlgHom
    {D : Type*} [CommRing D] [Algebra A D]
    [DecidableEq ι] (i : ι) (d : D) :
    (splitBaseTensorAlgEquiv e D).symm (PiTensorProduct.singleAlgHom i d) =
      (splitEvalAlgHom e i).sectionBaseChange (WeilRestriction A B (B ⊗[A] D))
        (tensorHomEquiv A B D (WeilRestriction A B (B ⊗[A] D)) (AlgHom.id A _) d) := by
  change (splitBaseTensorAlgEquiv e D).symm.toAlgHom (PiTensorProduct.singleAlgHom i d) = _
  rw [splitBaseTensorAlgEquiv_symm_def]
  simp

/-- Naturality of `WeilRestriction.splitBaseTensorAlgEquiv` in `D`. -/
theorem splitBaseTensorAlgEquiv_naturality
    {D D' : Type*} [CommRing D] [CommRing D'] [Algebra A D] [Algebra A D']
    (φ : D →ₐ[A] D') :
    (splitBaseTensorAlgEquiv e D').toAlgHom.comp (mapTensorHom (AlgHom.id A B) φ) =
      (PaperLib.AlgHom.piTensor ι φ).comp (splitBaseTensorAlgEquiv e D).toAlgHom := by
  classical
  apply (tensorHomEquiv A B D _).injective
  rw [tensorHomEquiv_comp_mapTensorHom]
  ext d
  apply (splitPiScalarEquiv e _).injective
  ext i
  rw [splitPiScalarEquiv_apply, splitPiScalarEquiv_apply]
  have h1 := DFunLike.congr_fun
    (tensorHomEquiv_comp_splitBaseTensorAlgEquiv e (D := D') (AlgHom.id A _) i) (φ d)
  have h2 := DFunLike.congr_fun
    (tensorHomEquiv_comp_splitBaseTensorAlgEquiv e (D := D) (PaperLib.AlgHom.piTensor ι φ) i) d
  simp only [AlgHom.id_comp, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
    PiTensorProduct.algHomEquivPi_apply, PaperLib.AlgHom.piTensor_comp_singleAlgHom] at h1 h2
  simpa using h1.trans h2.symm

end SplitTensor

section SplitTensorFintype

variable [Fintype ι] [Module.Finite A B] [Module.Projective A B]

/-- Evaluating `(splitBaseTensorAlgEquiv e D).symm` on a pure tensor `PiTensorProduct.tprod A x`
multiplies the coordinate evaluations of `x i`. -/
@[simp, grind =]
theorem splitBaseTensorAlgEquiv_symm_tprod
    {D : Type*} [CommRing D] [Algebra A D] (x : ι → D) :
    (splitBaseTensorAlgEquiv e D).symm (PiTensorProduct.tprod A x) =
      ∏ i, (splitEvalAlgHom e i).sectionBaseChange (WeilRestriction A B (B ⊗[A] D))
        (tensorHomEquiv A B D (WeilRestriction A B (B ⊗[A] D)) (AlgHom.id A _) (x i)) := by
  change (splitBaseTensorAlgEquiv e D).symm.toAlgHom (PiTensorProduct.tprod A x) = _
  rw [splitBaseTensorAlgEquiv_symm_def]
  simp

end SplitTensorFintype

section SplitReindexEquivariance

private theorem sectionBaseChange_eval_map_reindex {B' T ι' : Type*} [CommRing B']
    [Algebra A B'] [CommRing T] [Algebra A T]
    (e' : B' ≃ₐ[A] (ι' → A)) (π : ι ≃ ι') (i : ι) (z : T ⊗[A] B') :
    (splitEvalAlgHom e i).sectionBaseChange T
      (Algebra.TensorProduct.map (AlgHom.id A T)
        (e'.trans ((AlgEquiv.piCongrLeft' A (fun _ : ι ↦ A) π).symm.trans e.symm)).toAlgHom z) =
      (splitEvalAlgHom e' (π i)).sectionBaseChange T z := by
  induction z using TensorProduct.inductionOn with
  | tmul t b' => simp [AlgEquiv.piCongrLeft'_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Reindexing equivariance of `WeilRestriction.splitBaseTensorAlgEquiv` under any bijection
`π : ι ≃ ι'` between finite index sets. -/
theorem reindexAlgEquiv_comp_splitBaseTensorAlgEquiv
    {B' ι' : Type*} [CommRing B'] [Algebra A B'] [Finite ι] [Finite ι']
    [Module.Finite A B] [Module.Projective A B]
    [Module.Finite A B'] [Module.Projective A B']
    (e' : B' ≃ₐ[A] (ι' → A)) (π : ι ≃ ι')
    (D : Type*) [CommRing D] [Algebra A D] :
    (PiTensorProduct.reindexAlgEquiv (fun _ : ι ↦ D) π).toAlgHom.comp
        (splitBaseTensorAlgEquiv e D).toAlgHom =
      (splitBaseTensorAlgEquiv e' D).toAlgHom.comp
        (congrTensorHom (e.trans ((AlgEquiv.piCongrLeft' A (fun _ : ι ↦ A) π).trans e'.symm))
          (AlgEquiv.refl : D ≃ₐ[A] D)).toAlgHom := by
  classical
  apply (tensorHomEquiv A B D _).injective
  rw [toAlgHom_congrTensorHom, tensorHomEquiv_comp_mapTensorHom]
  ext d
  apply (splitPiScalarEquiv e _).injective
  ext i
  rw [splitPiScalarEquiv_apply, splitPiScalarEquiv_apply]
  have hL := DFunLike.congr_fun
    (tensorHomEquiv_comp_splitBaseTensorAlgEquiv e (D := D)
      (PiTensorProduct.reindexAlgEquiv (fun _ : ι ↦ D) π).toAlgHom i) d
  have hR := DFunLike.congr_fun
    (tensorHomEquiv_comp_splitBaseTensorAlgEquiv e' (D := D) (AlgHom.id A _) (π i)) d
  simp only [AlgHom.id_comp, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
    PiTensorProduct.algHomEquivPi_apply] at hL hR
  rw [hL, AlgEquiv.coe_toAlgHom, PiTensorProduct.reindexAlgEquiv_singleAlgHom]
  have hsymm :
      (e.trans ((AlgEquiv.piCongrLeft' A (fun _ : ι ↦ A) π).trans e'.symm)).symm =
        e'.trans ((AlgEquiv.piCongrLeft' A (fun _ : ι ↦ A) π).symm.trans e.symm) := by
    ext b'; simp
  simp only [hsymm, AlgEquiv.refl_toAlgHom, AlgHom.comp_id, AlgHom.comp_apply]
  rw [sectionBaseChange_eval_map_reindex e e' π i]
  exact hR.symm

end SplitReindexEquivariance

end SplitBase

section SplitPermEquivariance

/-- Permutation equivariance of `WeilRestriction.splitBaseTensorAlgEquiv` for the canonical split
algebra `B = (ι → A)` (`e = AlgEquiv.refl`) under `Equiv.Perm ι`
(`PiTensorProduct.permAlgEquiv`). -/
theorem permAlgEquiv_comp_splitBaseTensorAlgEquiv
    (A D : Type*) [CommRing A] [CommRing D] [Algebra A D]
    {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) :
    (PiTensorProduct.permAlgEquiv D σ).toAlgHom.comp
        (splitBaseTensorAlgEquiv (AlgEquiv.refl : (ι → A) ≃ₐ[A] (ι → A)) D).toAlgHom =
      (splitBaseTensorAlgEquiv (AlgEquiv.refl : (ι → A) ≃ₐ[A] (ι → A)) D).toAlgHom.comp
        (congrTensorHom (AlgEquiv.piCongrLeft' A (fun _ : ι ↦ A) σ)
          (AlgEquiv.refl : D ≃ₐ[A] D)).toAlgHom := by
  let _ := Fintype.ofFinite ι
  have hperm : PiTensorProduct.permAlgEquiv (R := A) D σ =
      PiTensorProduct.reindexAlgEquiv (fun _ : ι ↦ D) σ :=
    AlgEquiv.toLinearEquiv_injective (by simp)
  have heq :
      (AlgEquiv.refl : (ι → A) ≃ₐ[A] (ι → A)).trans
        ((AlgEquiv.piCongrLeft' A (fun _ : ι ↦ A) σ).trans
          (AlgEquiv.refl : (ι → A) ≃ₐ[A] (ι → A)).symm) =
      AlgEquiv.piCongrLeft' A (fun _ : ι ↦ A) σ := by ext; simp
  rw [hperm, ← heq]
  exact reindexAlgEquiv_comp_splitBaseTensorAlgEquiv
    (AlgEquiv.refl : (ι → A) ≃ₐ[A] (ι → A)) (AlgEquiv.refl : (ι → A) ≃ₐ[A] (ι → A)) σ D

end SplitPermEquivariance

section Witnesses

/-- Domain-authentic nontriviality witness on `A = ℤ`, `B₁ = B₂ = ℤ`, `D = Polynomial ℤ`:
`WeilRestriction ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Polynomial ℤ)` is `Nontrivial`. -/
theorem nontrivial_weilRestriction_prod_polynomial_int :
    Nontrivial (WeilRestriction ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Polynomial ℤ)) := by
  let pt : Polynomial ℤ →ₐ[ℤ] ℤ ⊗[ℤ] (ℤ × ℤ) :=
    (Algebra.TensorProduct.includeLeft : ℤ →ₐ[ℤ] ℤ ⊗[ℤ] (ℤ × ℤ)).comp (Polynomial.aeval (0 : ℤ))
  exact ((tensorHomEquiv ℤ (ℤ × ℤ) (Polynomial ℤ) ℤ).symm pt).domain_nontrivial

/-- Domain-authentic nontriviality witness for the tensor-product decomposition target of
`prodBaseTensorAlgEquiv ℤ ℤ ℤ (Polynomial ℤ)`. -/
theorem nontrivial_tensor_weilRestriction_int_polynomial :
    Nontrivial (WeilRestriction ℤ ℤ (ℤ ⊗[ℤ] Polynomial ℤ) ⊗[ℤ]
      WeilRestriction ℤ ℤ (ℤ ⊗[ℤ] Polynomial ℤ)) := by
  have := nontrivial_weilRestriction_prod_polynomial_int
  convert (prodBaseTensorAlgEquiv ℤ ℤ ℤ (Polynomial ℤ)).symm.toEquiv.nontrivial <;>
    exact Subsingleton.elim _ _

/-- Concrete non-identity witness for the binary coordinate-swap automorphism
`congrTensorHom (Prod.braid ℤ ℤ ℤ) AlgEquiv.refl` on
`WeilRestriction ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Polynomial ℤ)`. -/
theorem prodBraidAlgEquiv_polynomial_int_ne_one :
    congrTensorHom (Prod.braid ℤ ℤ ℤ) (AlgEquiv.refl : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ) ≠ 1 := by
  intro h
  let hpt : Polynomial ℤ →ₐ[ℤ] ℤ ⊗[ℤ] (ℤ × ℤ) :=
    (Algebra.TensorProduct.prodRight ℤ ℤ ℤ ℤ ℤ).symm.toAlgHom.comp
      (((Algebra.TensorProduct.lid ℤ ℤ).symm.toAlgHom.comp (Polynomial.aeval (0 : ℤ))).prod
        ((Algebra.TensorProduct.lid ℤ ℤ).symm.toAlgHom.comp (Polynomial.aeval (1 : ℤ))))
  let g₀ : WeilRestriction ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Polynomial ℤ) →ₐ[ℤ] ℤ :=
    (tensorHomEquiv ℤ (ℤ × ℤ) (Polynomial ℤ) ℤ).symm hpt
  have heq : g₀.comp
      (congrTensorHom (Prod.braid ℤ ℤ ℤ)
        (AlgEquiv.refl : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ)).toAlgHom = g₀ := by
    rw [h]
    rfl
  have hpts := congrArg
    (fun f ↦ Algebra.TensorProduct.prodRight ℤ ℤ ℤ ℤ ℤ
      (tensorHomEquiv ℤ (ℤ × ℤ) (Polynomial ℤ) ℤ f Polynomial.X)) heq
  rw [toAlgHom_congrTensorHom, tensorHomEquiv_comp_mapTensorHom] at hpts
  simp only [g₀, Equiv.apply_symm_apply, Prod.braid_symm, AlgEquiv.refl_toAlgHom, AlgHom.comp_id,
    AlgHom.comp_apply] at hpts
  have hhpt : hpt Polynomial.X = (Algebra.TensorProduct.prodRight ℤ ℤ ℤ ℤ ℤ).symm (0, 1) := by
    simp [hpt]
  rw [hhpt, map_id_braid_prodRight_symm (A := ℤ) (B₁ := ℤ) (B₂ := ℤ) (T := ℤ) (0, 1),
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at hpts
  have h10 := congrArg (Algebra.TensorProduct.lid ℤ ℤ ∘ Prod.fst) hpts
  simp at h10

/-- Domain-authentic nontriviality witness on `A = ℤ`, `B = Fin 2 → ℤ`, `D = Polynomial ℤ`:
the Weil restriction `WeilRestriction ℤ (Fin 2 → ℤ) ((Fin 2 → ℤ) ⊗[ℤ] Polynomial ℤ)` is
`Nontrivial`. -/
theorem nontrivial_weilRestriction_fin_two_polynomial_int :
    Nontrivial (WeilRestriction ℤ (Fin 2 → ℤ) ((Fin 2 → ℤ) ⊗[ℤ] Polynomial ℤ)) := by
  let e := (splitBaseTensorAlgEquiv
    (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ)) (Polynomial ℤ)).trans
    (PiTensorProduct.finTwoAlgEquiv ℤ (fun _ ↦ Polynomial ℤ))
  let ev : Polynomial ℤ ⊗[ℤ] Polynomial ℤ →ₐ[ℤ] ℤ :=
    Algebra.TensorProduct.productMap (Polynomial.aeval (0 : ℤ)) (Polynomial.aeval (0 : ℤ))
  exact (ev.comp e.toAlgHom).domain_nontrivial

/-- Concrete non-identity witness for the `Equiv.Perm (Fin 2)` swap action
`PiTensorProduct.permAlgEquiv (Polynomial ℤ) (Equiv.swap 0 1)` transported to
`WeilRestriction ℤ (Fin 2 → ℤ) ((Fin 2 → ℤ) ⊗[ℤ] Polynomial ℤ)` via `splitBaseTensorAlgEquiv`. -/
theorem splitPermAlgEquiv_swap_fin_two_ne_one :
    let e := splitBaseTensorAlgEquiv
      (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ)) (Polynomial ℤ)
    e.trans ((PiTensorProduct.permAlgEquiv (Polynomial ℤ) (Equiv.swap (0 : Fin 2) 1)).trans
      e.symm) ≠ 1 := by
  dsimp only
  intro h
  set e := splitBaseTensorAlgEquiv
    (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ)) (Polynomial ℤ)
  have hperm : PiTensorProduct.permAlgEquiv (R := ℤ) (Polynomial ℤ) (Equiv.swap (0 : Fin 2) 1) =
      1 := AlgEquiv.ext fun z ↦ e.symm.injective <| by
    simpa only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply] using
      DFunLike.congr_fun h (e.symm z)
  let x : Fin 2 → Polynomial ℤ := ![Polynomial.X, 1]
  have h1 : PiTensorProduct.tprod ℤ (x ∘ (Equiv.swap (0 : Fin 2) 1).symm) =
      PiTensorProduct.tprod ℤ x := by
    simpa only [PiTensorProduct.permAlgEquiv_tprod, AlgEquiv.one_apply] using
      DFunLike.congr_fun hperm (PiTensorProduct.tprod ℤ x)
  have h2 := congrArg (PiTensorProduct.finTwoAlgEquiv ℤ (fun _ ↦ Polynomial ℤ)) h1
  simp only [PiTensorProduct.finTwoAlgEquiv_tprod, Function.comp_apply, Equiv.symm_swap,
    Equiv.swap_apply_left] at h2
  let ev : Polynomial ℤ ⊗[ℤ] Polynomial ℤ →ₐ[ℤ] ℤ :=
    Algebra.TensorProduct.productMap (Polynomial.aeval (0 : ℤ)) (Polynomial.aeval (1 : ℤ))
  have h3 := congrArg ev h2
  simp [ev, x] at h3

end Witnesses

end WeilRestriction

end PaperLib
