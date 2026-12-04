module

public import PaperLib.FieldTheory.Galois.GreitherPareigisDescent
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

import PaperLib.RepresentationTheory.Semilinear.Descent
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Coalgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import all PaperLib.FieldTheory.Galois.HopfGalois

/-!
# The Greither–Pareigis Correspondence for Finite Galois Field Extensions

This module establishes the full Greither–Pareigis bijection classifying Hopf–Galois structures on
a finite Galois field extension `L / K` up to isomorphism in terms of regular permutation
subgroups of `Equiv.Perm (L ≃ₐ[K] L)` normalized by translations, and connects isomorphism-type
counts to Byott's regular-subgroup counts.

## Mathematical background

* C. Greither and B. Pareigis, *Hopf Galois theory for separable field extensions*, J. Algebra
  **106** (1987), 239–258.
* N. P. Byott, *Uniqueness of Hopf Galois structure for separable field extensions*, Comm. Algebra
  **24** (1996), 3217–3228.
* L. N. Childs, *Taming Wild Extensions: Hopf Algebras and Local Galois Module Theory*,
  Mathematical Surveys and Monographs, vol. 80, American Mathematical Society, 2000.

## Main declarations

* `Bialgebra.greitherPareigisLeftEquiv`: bijection between `HopfGaloisClass K L` and
  `Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)`.
* `Bialgebra.greitherPareigisEquiv`: full Greither–Pareigis bijection
  `HopfGaloisClass K L ≃ Holomorph.HopfGaloisRegSubgroup (L ≃ₐ[K] L)`.
* `Bialgebra.HopfGaloisClass.IsOfType`, `Bialgebra.HopfGaloisClass.isOfType_def`,
  `Bialgebra.HopfGaloisClass.isOfType_iff`, `Bialgebra.HopfGaloisClass.isOfType_mk_iff_groupLike`:
  type predicate for Hopf–Galois structures and characterization via group-like elements over `L`.
* `Bialgebra.natCard_hopfGaloisClass_ofType_eq`, `Bialgebra.natCard_hopfGaloisClass_eq`:
  identification of Hopf–Galois isomorphism-class counts with `Holomorph.hopfGaloisRegCount`.
* `Bialgebra.classicalHopfGaloisStructure`, `Bialgebra.greitherPareigisEquiv_classical`,
  `Bialgebra.hopfGaloisClass_nonempty_classical`,
  `Bialgebra.natCard_hopfGaloisClass_ofType_self_pos`,
  `Bialgebra.natCard_hopfGaloisClass_of_finrank_eq_two`: classical Galois Hopf–Galois structure
  and concrete non-degenerate witnesses.
-/

public section

open scoped Coalgebra TensorProduct

universe u

namespace Bialgebra

section DedekindCoalgebra

private noncomputable def dedekindPairEval (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    MonoidAlgebra L (L ≃ₐ[K] L) ⊗[L] MonoidAlgebra L (L ≃ₐ[K] L) →ₗ[L] (L ⊗[K] L →ₗ[K] L) :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ L
    (fun w₁ w₂ ↦ _root_.TensorProduct.lift <| LinearMap.mk₂ K
      (fun x y ↦ dedekindEquiv K L w₁ x * dedekindEquiv K L w₂ y)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))
    (fun _ _ _ ↦ by ext x y; simp [add_mul])
    (fun _ _ _ ↦ by ext x y; simp [mul_assoc])
    (fun _ _ _ ↦ by ext x y; simp [mul_add])
    (fun _ _ _ ↦ by ext x y; simp [mul_left_comm])

private lemma dedekindPairEval_tmul_tmul {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (w₁ w₂ : MonoidAlgebra L (L ≃ₐ[K] L)) (x y : L) :
    dedekindPairEval K L (w₁ ⊗ₜ[L] w₂) (x ⊗ₜ[K] y) =
      dedekindEquiv K L w₁ x * dedekindEquiv K L w₂ y := by
  simp [dedekindPairEval]

private noncomputable def pairAlgHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L)) : L ⊗[K] L →ₐ[K] L :=
  Algebra.TensorProduct.lift p.1.toAlgHom p.2.toAlgHom fun _ _ ↦ Commute.all _ _

private lemma pairAlgHom_tmul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L)) (x y : L) :
    pairAlgHom p (x ⊗ₜ[K] y) = p.1 x * p.2 y := by
  simp [pairAlgHom]

private lemma pairAlgHom_injective {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Function.Injective (fun p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) ↦ (pairAlgHom p).toMonoidHom) := by
  intro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  have h1 : σ₁ = σ₂ := AlgEquiv.ext fun x ↦ by
    have hx := DFunLike.congr_fun h (x ⊗ₜ[K] 1)
    simpa [pairAlgHom_tmul] using hx
  have h2 : τ₁ = τ₂ := AlgEquiv.ext fun y ↦ by
    have hy := DFunLike.congr_fun h (1 ⊗ₜ[K] y)
    simpa [pairAlgHom_tmul] using hy
  exact Prod.ext h1 h2

private lemma dedekindPairEval_injective (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Function.Injective (dedekindPairEval K L) := by
  let bMA := MonoidAlgebra.basis (L ≃ₐ[K] L) L
  let b := bMA.tensorProduct bMA
  have hli : LinearIndependent L (fun p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) ↦
      ((pairAlgHom p : L ⊗[K] L →ₐ[K] L) : L ⊗[K] L → L)) :=
    (linearIndependent_monoidHom (L ⊗[K] L) L).comp
      (fun p ↦ (pairAlgHom p).toMonoidHom) pairAlgHom_injective
  have hbasis : ∀ p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L),
      (dedekindPairEval K L (b p) : L ⊗[K] L → L) = (pairAlgHom p : L ⊗[K] L → L) := by
    intro ⟨σ, τ⟩
    ext u
    induction u using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply,
        dedekindPairEval_tmul_tmul, dedekindEquiv_single_apply, dedekindEquiv_single_apply,
        one_mul, one_mul, pairAlgHom_tmul]
    | add u v hu hv =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hu hv
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hcomb : Finsupp.linearCombination L
      (fun p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) ↦ (pairAlgHom p : L ⊗[K] L → L))
      (b.repr w) = 0 := by
    ext u
    have hu := LinearMap.congr_fun hw u
    rw [LinearMap.zero_apply] at hu
    have hw_eq : w = Finsupp.linearCombination L b (b.repr w) := (b.linearCombination_repr w).symm
    have heval : dedekindPairEval K L w u =
        Finsupp.linearCombination L
          (fun p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) ↦ (pairAlgHom p : L ⊗[K] L → L))
          (b.repr w) u := by
      conv_lhs => rw [hw_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact congrArg (b.repr w p * ·) (congrFun (hbasis p) u)
    rw [← heval, hu, Pi.zero_apply]
  exact b.repr.injective (by simpa using linearIndependent_iff.mp hli (b.repr w) hcomb)

private lemma dedekindPairEval_comul {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (w : MonoidAlgebra L (L ≃ₐ[K] L)) (u : L ⊗[K] L) :
    dedekindPairEval K L (Coalgebra.comul (R := L) w) u =
      dedekindEquiv K L w (LinearMap.mul' K L u) := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul x y =>
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hw₁, hw₂]
    | single σ c =>
      have hc : (Coalgebra.comul (R := L) c : L ⊗[L] L) = 1 ⊗ₜ[L] c := by simp
      have hcomul : Coalgebra.comul (R := L) (MonoidAlgebra.single σ c) =
          MonoidAlgebra.single σ c ⊗ₜ[L] MonoidAlgebra.single σ 1 := by
        rw [MonoidAlgebra.comul_single, hc]
        change MonoidAlgebra.single σ 1 ⊗ₜ[L] MonoidAlgebra.single σ c = _
        have h1 : MonoidAlgebra.single σ c = c • MonoidAlgebra.single σ (1 : L) := by
          rw [MonoidAlgebra.smul_single', mul_one]
        rw [h1, _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']
      rw [hcomul, dedekindPairEval_tmul_tmul, dedekindEquiv_single_apply,
        dedekindEquiv_single_apply, LinearMap.mul'_apply, dedekindEquiv_single_apply,
        map_mul, one_mul, mul_assoc]
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, map_add, map_add, hu₁, hu₂]

private noncomputable def galoisEndCoalgEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    L ⊗[K] S.hopfAlg ≃ₗc[L] MonoidAlgebra L (L ≃ₐ[K] L) where
  toLinearEquiv := (galoisEndEquiv K S.hopfAlg L).trans (dedekindEquiv K L).symm
  counit_comp := LinearMap.ext fun z ↦ by
    change Coalgebra.counit (R := L)
        ((dedekindEquiv K L).symm (galoisEndEquiv K S.hopfAlg L z)) =
      Coalgebra.counit (R := L) z
    rw [← dedekindEquiv_apply_one, LinearEquiv.apply_symm_apply, galoisEndEquiv_apply]
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a h =>
      rw [galoisEndMap_tmul_apply, LeftModuleAlgebra.smul_one (k := K),
        _root_.TensorProduct.counit_tmul]
      have ha : Coalgebra.counit (R := L) a = a := by simp
      rw [ha, ← IsScalarTower.algebraMap_smul L _ (1 : L),
        ← IsScalarTower.algebraMap_smul L _ a, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, hu, hv]
  map_comp_comul := LinearMap.ext fun z ↦
    dedekindPairEval_injective K L <| LinearMap.ext fun u ↦ by
      let Φ := (galoisEndEquiv K S.hopfAlg L).trans (dedekindEquiv K L).symm
      change dedekindPairEval K L (_root_.TensorProduct.map Φ.toLinearMap Φ.toLinearMap
          (Coalgebra.comul (R := L) z)) u =
        dedekindPairEval K L (Coalgebra.comul (R := L) (Φ z)) u
      rw [dedekindPairEval_comul,
        show dedekindEquiv K L (Φ z) = galoisEndMap K S.hopfAlg L z by
          dsimp [Φ]; rw [LinearEquiv.apply_symm_apply, galoisEndEquiv_apply]]
      induction z using _root_.TensorProduct.inductionOn with
      | tmul a h =>
        induction u using _root_.TensorProduct.inductionOn with
        | tmul x y =>
          rw [_root_.TensorProduct.comul_tmul]
          have ha : (Coalgebra.comul (R := L) a : L ⊗[L] L) = 1 ⊗ₜ[L] a := by simp
          rw [ha, ← (Coalgebra.Repr.arbitrary K h).eq, _root_.TensorProduct.tmul_sum, map_sum,
            map_sum, map_sum, LinearMap.sum_apply]
          have hterm : ∀ i ∈ (Coalgebra.Repr.arbitrary K h).index,
              dedekindPairEval K L (_root_.TensorProduct.map Φ.toLinearMap Φ.toLinearMap
                (_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm K L K L L L _ _
                  ((1 ⊗ₜ[L] a) ⊗ₜ[K]
                    ((Coalgebra.Repr.arbitrary K h).left i ⊗ₜ[K]
                      (Coalgebra.Repr.arbitrary K h).right i)))) (x ⊗ₜ[K] y) =
                a * (((Coalgebra.Repr.arbitrary K h).left i • x) *
                  ((Coalgebra.Repr.arbitrary K h).right i • y)) := fun i _ ↦ by
            change dedekindPairEval K L
                (Φ (1 ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).left i) ⊗ₜ[L]
                  Φ (a ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).right i)) (x ⊗ₜ[K] y) = _
            have h1 : dedekindEquiv K L (Φ (1 ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).left i)) =
                galoisEndMap K S.hopfAlg L (1 ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).left i) := by
              dsimp [Φ]; rw [LinearEquiv.apply_symm_apply, galoisEndEquiv_apply]
            have h2 : dedekindEquiv K L (Φ (a ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).right i)) =
                galoisEndMap K S.hopfAlg L (a ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).right i) := by
              dsimp [Φ]; rw [LinearEquiv.apply_symm_apply, galoisEndEquiv_apply]
            rw [dedekindPairEval_tmul_tmul, h1, h2, galoisEndMap_tmul_apply,
              galoisEndMap_tmul_apply, one_mul, mul_left_comm]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
            ← LeftModuleAlgebra.smul_mul_eq_sum (Coalgebra.Repr.arbitrary K h) x y,
            LinearMap.mul'_apply, galoisEndMap_tmul_apply]
        | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, map_add, hu₁, hu₂]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
          hz₁, hz₂]

private lemma dedekindEquiv_galoisEndCoalgEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (z : L ⊗[K] S.hopfAlg) :
    dedekindEquiv K L (galoisEndCoalgEquiv S z) = galoisEndMap K S.hopfAlg L z := by
  change dedekindEquiv K L ((dedekindEquiv K L).symm (galoisEndEquiv K S.hopfAlg L z)) = _
  rw [LinearEquiv.apply_symm_apply, galoisEndEquiv_apply]

end DedekindCoalgebra

section GroupLikeAction

private noncomputable def groupLikeToGal {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    GroupLike L (L ⊗[K] S.hopfAlg) ≃ (L ≃ₐ[K] L) :=
  (galoisEndCoalgEquiv S).mapGroupLike.trans (TauCeti.MonoidAlgebra.groupLikeEquiv L).toEquiv

private lemma galoisEndCoalgEquiv_groupLike {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (e : GroupLike L (L ⊗[K] S.hopfAlg)) :
    galoisEndCoalgEquiv S e.1 = MonoidAlgebra.single (groupLikeToGal S e) (1 : L) := by
  rw [← CoalgEquiv.val_mapGroupLike (galoisEndCoalgEquiv S) e,
    ← TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff (R := L)]
  rfl

private lemma galoisEndCoalgEquiv_symm_single {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (e : GroupLike L (L ⊗[K] S.hopfAlg)) (c : L) :
    (galoisEndCoalgEquiv S).symm (MonoidAlgebra.single (groupLikeToGal S e) c) = c • e.1 := by
  apply (galoisEndCoalgEquiv S).injective
  change (galoisEndCoalgEquiv S)
      ((galoisEndCoalgEquiv S).symm (MonoidAlgebra.single (groupLikeToGal S e) c)) =
    (galoisEndCoalgEquiv S) (c • e.1)
  rw [CoalgEquiv.apply_symm_apply, map_smul, galoisEndCoalgEquiv_groupLike,
    MonoidAlgebra.smul_single', mul_one]

private lemma galoisEndMap_groupLikeToGal {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (e : GroupLike L (L ⊗[K] S.hopfAlg)) (x : L) :
    galoisEndMap K S.hopfAlg L e.1 x = (groupLikeToGal S e) x := by
  rw [← dedekindEquiv_galoisEndCoalgEquiv S e.1, galoisEndCoalgEquiv_groupLike,
    dedekindEquiv_single_apply, one_mul]

private lemma groupLikeToGal_one {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    groupLikeToGal S 1 = 1 := by
  apply AlgEquiv.ext
  intro x
  rw [← galoisEndMap_groupLikeToGal, GroupLike.val_one]
  change galoisEndMap K S.hopfAlg L ((1 : L) ⊗ₜ[K] (1 : S.hopfAlg)) x = x
  rw [galoisEndMap_tmul_apply, one_mul, one_smul]

private noncomputable def tauActionAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) (τ : L ≃ₐ[K] L) :
    L ⊗[K] S.hopfAlg →ₐ[K] L ⊗[K] S.hopfAlg :=
  Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id K S.hopfAlg)

private lemma tauActionAlgHom_tmul {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) (τ : L ≃ₐ[K] L) (a : L) (h : S.hopfAlg) :
    tauActionAlgHom S τ (a ⊗ₜ[K] h) = (τ a) ⊗ₜ[K] h := rfl

private lemma tauActionAlgHom_smul {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) (τ : L ≃ₐ[K] L) (a : L) (z : L ⊗[K] S.hopfAlg) :
    tauActionAlgHom S τ (a • z) = (τ a) • tauActionAlgHom S τ z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul b h =>
    rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, tauActionAlgHom_tmul, tauActionAlgHom_tmul,
      map_mul, _root_.TensorProduct.smul_tmul', smul_eq_mul]
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]

private lemma counit_tauActionAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) (τ : L ≃ₐ[K] L) (z : L ⊗[K] S.hopfAlg) :
    Coalgebra.counit (R := L) (tauActionAlgHom S τ z) = τ (Coalgebra.counit (R := L) z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h =>
    rw [tauActionAlgHom_tmul, _root_.TensorProduct.counit_tmul,
      _root_.TensorProduct.counit_tmul]
    have ha : Coalgebra.counit (R := L) a = a := by simp
    have hτa : Coalgebra.counit (R := L) (τ a) = τ a := by simp
    rw [ha, hτa, ← IsScalarTower.algebraMap_smul L _ (τ a),
      ← IsScalarTower.algebraMap_smul L _ a, smul_eq_mul, smul_eq_mul, map_mul, AlgEquiv.commutes]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, map_add, ← map_add τ]

private noncomputable def tauActionSquare {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) (τ : L ≃ₐ[K] L) :
    (L ⊗[K] S.hopfAlg) ⊗[L] (L ⊗[K] S.hopfAlg) →ₛₗ[τ.toRingHom]
      (L ⊗[K] S.hopfAlg) ⊗[L] (L ⊗[K] S.hopfAlg) :=
  _root_.TensorProduct.lift <| LinearMap.mk₂'ₛₗ τ.toRingHom τ.toRingHom
    (fun u v ↦ tauActionAlgHom S τ u ⊗ₜ[L] tauActionAlgHom S τ v)
    (fun _ _ _ ↦ by rw [map_add, _root_.TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [tauActionAlgHom_smul, _root_.TensorProduct.smul_tmul']; rfl)
    (fun _ _ _ ↦ by rw [map_add, _root_.TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [tauActionAlgHom_smul, _root_.TensorProduct.tmul_smul]; rfl)

private lemma comul_tauActionAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) (τ : L ≃ₐ[K] L) (z : L ⊗[K] S.hopfAlg) :
    Coalgebra.comul (R := L) (tauActionAlgHom S τ z) =
      tauActionSquare S τ (Coalgebra.comul (R := L) z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h =>
    rw [tauActionAlgHom_tmul, _root_.TensorProduct.comul_tmul, _root_.TensorProduct.comul_tmul]
    have ha : (Coalgebra.comul (R := L) a : L ⊗[L] L) = 1 ⊗ₜ[L] a := by simp
    have hτa : (Coalgebra.comul (R := L) (τ a) : L ⊗[L] L) = 1 ⊗ₜ[L] τ a := by simp
    rw [ha, hτa, ← (Coalgebra.Repr.arbitrary K h).eq, _root_.TensorProduct.tmul_sum,
      _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((1 : L) ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).left i) ⊗ₜ[L]
        ((τ a) ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).right i) =
      tauActionSquare S τ
        (((1 : L) ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).left i) ⊗ₜ[L]
          (a ⊗ₜ[K] (Coalgebra.Repr.arbitrary K h).right i))
    rw [tauActionSquare, _root_.TensorProduct.lift.tmul, LinearMap.mk₂'ₛₗ_apply,
      tauActionAlgHom_tmul, tauActionAlgHom_tmul, map_one]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

private lemma isGroupLikeElem_tauActionAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) (τ : L ≃ₐ[K] L) {z : L ⊗[K] S.hopfAlg}
    (hz : IsGroupLikeElem L z) :
    IsGroupLikeElem L (tauActionAlgHom S τ z) where
  counit_eq_one := by rw [counit_tauActionAlgHom, hz.counit_eq_one, map_one]
  comul_eq_tmul_self := by
    rw [comul_tauActionAlgHom, hz.comul_eq_tmul_self, tauActionSquare,
      _root_.TensorProduct.lift.tmul, LinearMap.mk₂'ₛₗ_apply]

private noncomputable def tauActionGroupLike {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S : HopfGaloisStructure K L) :
    (L ≃ₐ[K] L) →* MulAut (GroupLike L (L ⊗[K] S.hopfAlg)) where
  toFun τ :=
    { toFun := fun e ↦ ⟨tauActionAlgHom S τ e.1, isGroupLikeElem_tauActionAlgHom S τ e.2⟩
      invFun := fun e ↦ ⟨tauActionAlgHom S τ⁻¹ e.1, isGroupLikeElem_tauActionAlgHom S τ⁻¹ e.2⟩
      left_inv := fun e ↦ GroupLike.val_injective <| by
        change tauActionAlgHom S τ⁻¹ (tauActionAlgHom S τ e.1) = e.1
        rw [← AlgHom.comp_apply]
        have hcomp : (tauActionAlgHom S τ⁻¹).comp (tauActionAlgHom S τ) =
            AlgHom.id K (L ⊗[K] S.hopfAlg) := by
          apply Algebra.TensorProduct.ext <;> ext x <;> simp [tauActionAlgHom_tmul]
        rw [hcomp, AlgHom.id_apply]
      right_inv := fun e ↦ GroupLike.val_injective <| by
        change tauActionAlgHom S τ (tauActionAlgHom S τ⁻¹ e.1) = e.1
        rw [← AlgHom.comp_apply]
        have hcomp : (tauActionAlgHom S τ).comp (tauActionAlgHom S τ⁻¹) =
            AlgHom.id K (L ⊗[K] S.hopfAlg) := by
          apply Algebra.TensorProduct.ext <;> ext x <;> simp [tauActionAlgHom_tmul]
        rw [hcomp, AlgHom.id_apply]
      map_mul' := fun e₁ e₂ ↦ GroupLike.val_injective (map_mul (tauActionAlgHom S τ) e₁.1 e₂.1) }
  map_one' := MulEquiv.ext fun e ↦ GroupLike.val_injective <| by
    change tauActionAlgHom S 1 e.1 = e.1
    have hid : tauActionAlgHom S 1 = AlgHom.id K (L ⊗[K] S.hopfAlg) := by
      apply Algebra.TensorProduct.ext <;> ext x <;> simp [tauActionAlgHom_tmul]
    rw [hid, AlgHom.id_apply]
  map_mul' τ₁ τ₂ := MulEquiv.ext fun e ↦ GroupLike.val_injective <| by
    change tauActionAlgHom S (τ₁ * τ₂) e.1 = tauActionAlgHom S τ₁ (tauActionAlgHom S τ₂ e.1)
    rw [← AlgHom.comp_apply]
    have hcomp : tauActionAlgHom S (τ₁ * τ₂) =
        (tauActionAlgHom S τ₁).comp (tauActionAlgHom S τ₂) := by
      apply Algebra.TensorProduct.ext <;> ext x <;> simp [tauActionAlgHom_tmul]
    rw [hcomp]

private lemma galoisEndMap_tauAction {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (σ : L ≃ₐ[K] L) (z : L ⊗[K] S.hopfAlg) (x : L) :
    σ (galoisEndMap K S.hopfAlg L z x) =
      galoisEndMap K S.hopfAlg L (((groupLikeToGal S).symm σ).1 * tauActionAlgHom S σ z) x := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h =>
    have hsmul : tauActionAlgHom S σ (a ⊗ₜ[K] h) = (σ a) • ((1 : L) ⊗ₜ[K] h) := by
      rw [tauActionAlgHom_tmul, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [galoisEndMap_tmul_apply, map_mul, hsmul, Algebra.mul_smul_comm,
      (galoisEndMap K S.hopfAlg L).map_smul, LinearMap.smul_apply, smul_eq_mul,
      galoisEndMap_mul_one_tmul, galoisEndMap_groupLikeToGal, Equiv.apply_symm_apply]
  | add u v hu hv =>
    rw [map_add (galoisEndMap K S.hopfAlg L), LinearMap.add_apply, map_add σ,
      map_add (tauActionAlgHom S σ), mul_add, map_add (galoisEndMap K S.hopfAlg L),
      LinearMap.add_apply, hu, hv]

private lemma mul_groupLikeToGal {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (τ : L ≃ₐ[K] L) (e : GroupLike L (L ⊗[K] S.hopfAlg)) :
    τ * groupLikeToGal S e =
      groupLikeToGal S ((groupLikeToGal S).symm τ * tauActionGroupLike S τ e) := by
  apply AlgEquiv.ext; intro x
  rw [AlgEquiv.mul_apply, ← galoisEndMap_groupLikeToGal S e x, galoisEndMap_tauAction,
    ← galoisEndMap_groupLikeToGal]
  rfl

end GroupLikeAction

section RegularSubgroup

private noncomputable def leftPermHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    GroupLike L (L ⊗[K] S.hopfAlg) →* Equiv.Perm (L ≃ₐ[K] L) where
  toFun e :=
    { toFun := fun σ ↦ groupLikeToGal S ((groupLikeToGal S).symm σ * e⁻¹)
      invFun := fun σ ↦ groupLikeToGal S ((groupLikeToGal S).symm σ * e)
      left_inv := fun σ ↦ by simp [mul_assoc]
      right_inv := fun σ ↦ by simp [mul_assoc] }
  map_one' := by ext σ; simp
  map_mul' e₁ e₂ := by ext σ; simp [mul_assoc]

private lemma leftPermHom_apply {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (e : GroupLike L (L ⊗[K] S.hopfAlg)) (σ : L ≃ₐ[K] L) :
    leftPermHom S e σ = groupLikeToGal S ((groupLikeToGal S).symm σ * e⁻¹) := rfl

private lemma leftPermHom_injective {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    Function.Injective (leftPermHom S) := by
  intro e₁ e₂ h
  have h1 := Equiv.Perm.ext_iff.mp h 1
  simp only [leftPermHom_apply] at h1
  exact inv_injective (mul_left_cancel ((groupLikeToGal S).injective h1))

private lemma leftPermHom_range_isRegular {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    MulAction.IsRegular (leftPermHom S).range (L ≃ₐ[K] L) := by
  rw [Equiv.Perm.isRegular_iff_bijective_eval _ 1]
  let hiso : GroupLike L (L ⊗[K] S.hopfAlg) ≃* (leftPermHom S).range :=
    MulEquiv.ofBijective (leftPermHom S).rangeRestrict
      ⟨fun _ _ h ↦ leftPermHom_injective S (congrArg Subtype.val h),
        fun ⟨_, e, he⟩ ↦ ⟨e, Subtype.ext he⟩⟩
  have hev : (fun n : (leftPermHom S).range ↦ (n : Equiv.Perm (L ≃ₐ[K] L)) 1) =
      (fun e ↦ groupLikeToGal S ((groupLikeToGal S).symm 1 * e⁻¹)) ∘ hiso.symm := by
    funext n
    obtain ⟨e, rfl⟩ := hiso.surjective n
    have hh : hiso e = (leftPermHom S).rangeRestrict e := MulEquiv.ofBijective_apply _ _ e
    rw [Function.comp_apply, hiso.symm_apply_apply, hh]
    rfl
  have hbij_rhs : Function.Bijective
      (fun e : GroupLike L (L ⊗[K] S.hopfAlg) ↦
        groupLikeToGal S ((groupLikeToGal S).symm 1 * e⁻¹)) :=
    (groupLikeToGal S).bijective.comp
      ((Equiv.mulLeft ((groupLikeToGal S).symm 1)).bijective.comp inv_bijective)
  rw [hev]
  exact hbij_rhs.comp hiso.symm.bijective

private lemma leftPermHom_conj_left {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (τ : L ≃ₐ[K] L) (e : GroupLike L (L ⊗[K] S.hopfAlg)) :
    Equiv.mulLeft τ * leftPermHom S e * (Equiv.mulLeft τ)⁻¹ =
      leftPermHom S (tauActionGroupLike S τ e) := by
  ext σ
  have hτ : ∀ γ : L ≃ₐ[K] L, Equiv.mulLeft τ γ = τ * γ := fun _ ↦ rfl
  have hτinv : (Equiv.mulLeft τ)⁻¹ σ = τ⁻¹ * σ := rfl
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ, hτinv,
    leftPermHom_apply, leftPermHom_apply, mul_groupLikeToGal, (tauActionGroupLike S τ).map_mul,
    (tauActionGroupLike S τ).map_inv]
  have hkey : (groupLikeToGal S).symm τ *
      tauActionGroupLike S τ ((groupLikeToGal S).symm (τ⁻¹ * σ)) =
      (groupLikeToGal S).symm σ := by
    apply (groupLikeToGal S).injective
    rw [← mul_groupLikeToGal, Equiv.apply_symm_apply, mul_inv_cancel_left, Equiv.apply_symm_apply]
  rw [← mul_assoc, hkey]

private noncomputable def leftRegSubgroupOfStructure {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L) :=
  ⟨(leftPermHom S).range, leftPermHom_range_isRegular S, fun π hπ ↦ by
    rcases (Holomorph.mem_leftRegSubgroup_iff π).mp hπ with ⟨τ, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro ρ
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨tauActionGroupLike S τ e, (leftPermHom_conj_left S τ e).symm⟩
    · rintro ⟨e, he⟩
      have hconj : ρ = Equiv.mulLeft τ⁻¹ * (Equiv.mulLeft τ * ρ * (Equiv.mulLeft τ)⁻¹) *
          (Equiv.mulLeft τ⁻¹)⁻¹ := by
        ext σ; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [hconj, ← he, leftPermHom_conj_left]
      exact ⟨tauActionGroupLike S τ⁻¹ e, rfl⟩⟩

private noncomputable def baseChangeBialgEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    {S₁ S₂ : HopfGaloisStructure K L} (eqv : HopfGaloisStructureEquiv S₁ S₂) :
    L ⊗[K] S₁.hopfAlg ≃ₐc[L] L ⊗[K] S₂.hopfAlg :=
  BialgEquiv.ofBialgHom
    (Bialgebra.TensorProduct.map (BialgHom.id L L) eqv.toBialgEquiv.toBialgHom)
    (Bialgebra.TensorProduct.map (BialgHom.id L L) eqv.toBialgEquiv.symm.toBialgHom)
    (BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext (by ext) (by ext h; simp))
    (BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext (by ext) (by ext h; simp))

private lemma baseChangeBialgEquiv_tmul {K L : Type u} [Field K] [Field L] [Algebra K L]
    {S₁ S₂ : HopfGaloisStructure K L} (eqv : HopfGaloisStructureEquiv S₁ S₂)
    (a : L) (h : S₁.hopfAlg) :
    baseChangeBialgEquiv eqv (a ⊗ₜ[K] h) = a ⊗ₜ[K] (eqv.toBialgEquiv h) := rfl

private lemma leftRegSubgroupOfStructure_eq_of_equiv {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {S₁ S₂ : HopfGaloisStructure K L} (eqv : HopfGaloisStructureEquiv S₁ S₂) :
    leftRegSubgroupOfStructure S₁ = leftRegSubgroupOfStructure S₂ := by
  let E := baseChangeBialgEquiv eqv
  have hgal : ∀ z : L ⊗[K] S₁.hopfAlg,
      galoisEndMap K S₂.hopfAlg L (E z) = galoisEndMap K S₁.hopfAlg L z := fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a h =>
      ext x
      rw [baseChangeBialgEquiv_tmul, galoisEndMap_tmul_apply, galoisEndMap_tmul_apply,
        eqv.map_smul]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have hΦ : ∀ z : L ⊗[K] S₁.hopfAlg,
      galoisEndCoalgEquiv S₂ (E z) = galoisEndCoalgEquiv S₁ z := fun z ↦
    (dedekindEquiv K L).injective (by
      rw [dedekindEquiv_galoisEndCoalgEquiv, dedekindEquiv_galoisEndCoalgEquiv, hgal])
  have hb : ∀ e : GroupLike L (L ⊗[K] S₁.hopfAlg),
      groupLikeToGal S₂ (E.mapGroupLike e) = groupLikeToGal S₁ e := fun e ↦
    MonoidAlgebra.single_left_injective (R := L) one_ne_zero <| by
      dsimp only
      rw [← galoisEndCoalgEquiv_groupLike, ← galoisEndCoalgEquiv_groupLike,
        BialgEquiv.val_mapGroupLike, hΦ]
  have hb_symm : ∀ σ : L ≃ₐ[K] L,
      (groupLikeToGal S₂).symm σ = E.mapGroupLike ((groupLikeToGal S₁).symm σ) := fun σ ↦
    (groupLikeToGal S₂).injective (by rw [Equiv.apply_symm_apply, hb, Equiv.apply_symm_apply])
  have hπ : ∀ e : GroupLike L (L ⊗[K] S₁.hopfAlg),
      leftPermHom S₂ (E.mapGroupLike e) = leftPermHom S₁ e := fun e ↦ by
    ext σ
    rw [leftPermHom_apply, leftPermHom_apply, hb_symm, ← map_inv, ← map_mul, hb]
  apply Subtype.ext
  ext π
  change π ∈ (leftPermHom S₁).range ↔ π ∈ (leftPermHom S₂).range
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨E.mapGroupLike e, hπ e⟩
  · rintro ⟨e, rfl⟩
    exact ⟨E.mapGroupLike.symm e, by rw [← hπ, E.mapGroupLike.apply_symm_apply]⟩

end RegularSubgroup

section RoundTrips

private lemma leftRegSubgroupOfStructure_mkLeftHopfGaloisStructure {K L : Type u} [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    leftRegSubgroupOfStructure (mkLeftHopfGaloisStructure K L N) = N := by
  let S := mkLeftHopfGaloisStructure K L N
  let ΦN := mkLeftHopfGaloisBaseChangeEquiv K L N
  let grp : N.1 ≃* GroupLike L (L ⊗[K] S.hopfAlg) :=
    (TauCeti.MonoidAlgebra.groupLikeEquiv (H := N.1) L).symm.trans ΦN.symm.mapGroupLike
  have hgrp_val : ∀ n : N.1, (grp n).val = ΦN.symm (MonoidAlgebra.single n 1) := fun n ↦ by
    change (ΦN.symm.mapGroupLike
        ((TauCeti.MonoidAlgebra.groupLikeEquiv (H := N.1) L).symm n)).val = _
    rw [BialgEquiv.val_mapGroupLike, TauCeti.MonoidAlgebra.val_groupLikeEquiv_symm]
  have hb : ∀ n : N.1, groupLikeToGal S (grp n) = n.1⁻¹ 1 := fun n ↦
    AlgEquiv.ext fun x ↦ by
      rw [← galoisEndMap_groupLikeToGal, hgrp_val]
      change galoisEndMap K (mkLeftHopfGaloisStructure K L N).hopfAlg L
          ((mkLeftHopfGaloisBaseChangeEquiv K L N).symm (MonoidAlgebra.single n 1)) x = _
      rw [mkLeftHopfGaloisBaseChangeEquiv_symm_single_galoisEndMap, one_mul]
  have hπ : ∀ n : N.1, leftPermHom S (grp n) = n.1 := fun n ↦ by
    ext σ
    obtain ⟨m, hm⟩ := grp.surjective ((groupLikeToGal S).symm σ)
    have hσ : m.1⁻¹ 1 = σ := by
      rw [← hb m, hm, Equiv.apply_symm_apply]
    rw [leftPermHom_apply, ← hm, ← map_inv, ← map_mul, hb, ← hσ]
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  apply Subtype.ext
  ext π
  change π ∈ (leftPermHom S).range ↔ π ∈ N.1
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨n, rfl⟩ := grp.surjective e
    rw [hπ]
    exact n.2
  · intro hπN
    exact ⟨grp ⟨π, hπN⟩, hπ ⟨π, hπN⟩⟩

private noncomputable def coalgEquivOfEquiv {L X Y : Type*} [CommSemiring L] (e : X ≃ Y) :
    MonoidAlgebra L X ≃ₗc[L] MonoidAlgebra L Y where
  toLinearEquiv := (MonoidAlgebra.basis X L).equiv (MonoidAlgebra.basis Y L) e
  counit_comp := LinearMap.ext fun w ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      change Coalgebra.counit (R := L)
          (((MonoidAlgebra.basis X L).equiv (MonoidAlgebra.basis Y L) e) (u + v)) =
        Coalgebra.counit (R := L) (u + v)
      rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hu hv
    | single x c =>
      have h1 : MonoidAlgebra.single x c = c • MonoidAlgebra.basis X L x := by
        rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
      have hy : MonoidAlgebra.single (e x) c = c • MonoidAlgebra.single (e x) (1 : L) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      change Coalgebra.counit (R := L)
          (((MonoidAlgebra.basis X L).equiv (MonoidAlgebra.basis Y L) e)
            (MonoidAlgebra.single x c)) =
        Coalgebra.counit (R := L) (MonoidAlgebra.single x c)
      rw [h1, map_smul, Module.Basis.equiv_apply, MonoidAlgebra.basis_apply, ← hy,
        MonoidAlgebra.counit_single, ← h1, MonoidAlgebra.counit_single]
  map_comp_comul := LinearMap.ext fun w ↦ by
    let f := (MonoidAlgebra.basis X L).equiv (MonoidAlgebra.basis Y L) e
    change _root_.TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := L) w) =
      Coalgebra.comul (R := L) (f w)
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | single x c =>
      have hfx : f (MonoidAlgebra.single x c) = MonoidAlgebra.single (e x) c := by
        have h1 : MonoidAlgebra.single x c = c • MonoidAlgebra.basis X L x := by
          rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
        have hy : MonoidAlgebra.single (e x) c = c • MonoidAlgebra.single (e x) (1 : L) := by
          rw [MonoidAlgebra.smul_single', mul_one]
        rw [h1, map_smul, Module.Basis.equiv_apply, MonoidAlgebra.basis_apply, ← hy]
      have hf1 : f (MonoidAlgebra.single x 1) = MonoidAlgebra.single (e x) 1 := by
        have h1 : MonoidAlgebra.single x (1 : L) = (1 : L) • MonoidAlgebra.basis X L x := by
          rw [MonoidAlgebra.basis_apply, one_smul]
        rw [h1, map_smul, Module.Basis.equiv_apply, MonoidAlgebra.basis_apply, one_smul]
      have hcomulX : Coalgebra.comul (R := L) (MonoidAlgebra.single x c) =
          MonoidAlgebra.single x c ⊗ₜ[L] MonoidAlgebra.single x 1 := by
        have hc : (Coalgebra.comul (R := L) c : L ⊗[L] L) = 1 ⊗ₜ[L] c := by simp
        rw [MonoidAlgebra.comul_single, hc]
        change MonoidAlgebra.single x 1 ⊗ₜ[L] MonoidAlgebra.single x c = _
        have h1 : MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : L) := by
          rw [MonoidAlgebra.smul_single', mul_one]
        rw [h1, _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']
      have hcomulY : Coalgebra.comul (R := L) (MonoidAlgebra.single (e x) c) =
          MonoidAlgebra.single (e x) c ⊗ₜ[L] MonoidAlgebra.single (e x) 1 := by
        have hc : (Coalgebra.comul (R := L) c : L ⊗[L] L) = 1 ⊗ₜ[L] c := by simp
        rw [MonoidAlgebra.comul_single, hc]
        change MonoidAlgebra.single (e x) 1 ⊗ₜ[L] MonoidAlgebra.single (e x) c = _
        have h1 : MonoidAlgebra.single (e x) c = c • MonoidAlgebra.single (e x) (1 : L) := by
          rw [MonoidAlgebra.smul_single', mul_one]
        rw [h1, _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']
      rw [hcomulX, hfx, hcomulY, _root_.TensorProduct.map_tmul]
      exact congrArg₂ (· ⊗ₜ[L] ·) hfx hf1

private lemma coalgEquivOfEquiv_single {L X Y : Type*} [CommSemiring L] (e : X ≃ Y)
    (x : X) (c : L) :
    coalgEquivOfEquiv e (MonoidAlgebra.single x c) = MonoidAlgebra.single (e x) c := by
  have h1 : MonoidAlgebra.single x c = c • MonoidAlgebra.basis X L x := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
  have hy : MonoidAlgebra.single (e x) c = c • MonoidAlgebra.single (e x) (1 : L) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  change ((MonoidAlgebra.basis X L).equiv (MonoidAlgebra.basis Y L) e)
      (MonoidAlgebra.single x c) = _
  rw [h1, map_smul, Module.Basis.equiv_apply, MonoidAlgebra.basis_apply, ← hy]

private noncomputable def leftPermMulEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    GroupLike L (L ⊗[K] S.hopfAlg) ≃* (leftRegSubgroupOfStructure S).1 :=
  MulEquiv.ofBijective (leftPermHom S).rangeRestrict
    ⟨fun _ _ h ↦ leftPermHom_injective S (congrArg Subtype.val h),
      fun ⟨_, e, he⟩ ↦ ⟨e, Subtype.ext he⟩⟩

private noncomputable def baseChangeMonoidAlgebraEquiv {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    L ⊗[K] S.hopfAlg ≃ₐc[L] MonoidAlgebra L (leftRegSubgroupOfStructure S).1 :=
  let p : (L ≃ₐ[K] L) ≃ (leftRegSubgroupOfStructure S).1 :=
    (groupLikeToGal S).symm.trans (leftPermMulEquiv S).toEquiv
  let C : L ⊗[K] S.hopfAlg ≃ₗc[L] MonoidAlgebra L (leftRegSubgroupOfStructure S).1 :=
    (galoisEndCoalgEquiv S).trans (coalgEquivOfEquiv p)
  have hp_apply : ∀ e : GroupLike L (L ⊗[K] S.hopfAlg),
      p (groupLikeToGal S e) = leftPermMulEquiv S e := fun e ↦ by
    simp [p]
  have hC_single : ∀ (σ : L ≃ₐ[K] L) (c : L),
      C ((galoisEndCoalgEquiv S).symm (MonoidAlgebra.single σ c)) =
        MonoidAlgebra.single (p σ) c := fun σ c ↦ by
    change coalgEquivOfEquiv p
        ((galoisEndCoalgEquiv S) ((galoisEndCoalgEquiv S).symm (MonoidAlgebra.single σ c))) = _
    rw [CoalgEquiv.apply_symm_apply, coalgEquivOfEquiv_single]
  have hC_mul : ∀ u v : L ⊗[K] S.hopfAlg, C (u * v) = C u * C v := fun u v ↦ by
    rw [← (galoisEndCoalgEquiv S).symm_apply_apply u,
      ← (galoisEndCoalgEquiv S).symm_apply_apply v]
    generalize galoisEndCoalgEquiv S u = wu
    generalize galoisEndCoalgEquiv S v = wv
    induction wu using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, add_mul, map_add, map_add, add_mul, hu₁, hu₂]
    | single σ c =>
      induction wv using MonoidAlgebra.induction_linear with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ =>
        rw [map_add, mul_add, map_add, map_add, mul_add, hv₁, hv₂]
      | single τ d =>
        obtain ⟨e₁, rfl⟩ := (groupLikeToGal S).surjective σ
        obtain ⟨e₂, rfl⟩ := (groupLikeToGal S).surjective τ
        rw [hC_single, hC_single, hp_apply, hp_apply, MonoidAlgebra.single_mul_single,
          galoisEndCoalgEquiv_symm_single, galoisEndCoalgEquiv_symm_single,
          smul_mul_smul_comm, ← GroupLike.val_mul,
          ← galoisEndCoalgEquiv_symm_single S (e₁ * e₂) (c * d), hC_single, hp_apply, map_mul]
  { toCoalgEquiv := C
    map_mul' := hC_mul }

private lemma baseChangeMonoidAlgebraEquiv_smul_groupLike {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (e : GroupLike L (L ⊗[K] S.hopfAlg)) (c : L) :
    baseChangeMonoidAlgebraEquiv S (c • e.1) =
      MonoidAlgebra.single (leftPermMulEquiv S e) c := by
  rw [← galoisEndCoalgEquiv_symm_single S e c]
  change coalgEquivOfEquiv ((groupLikeToGal S).symm.trans (leftPermMulEquiv S).toEquiv)
      ((galoisEndCoalgEquiv S)
        ((galoisEndCoalgEquiv S).symm (MonoidAlgebra.single (groupLikeToGal S e) c))) = _
  rw [CoalgEquiv.apply_symm_apply, coalgEquivOfEquiv_single]
  simp

private noncomputable def descentBialgEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    L ⊗[K] S.hopfAlg ≃ₐc[L]
      L ⊗[K] (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)).hopfAlg :=
  (baseChangeMonoidAlgebraEquiv S).trans
    (mkLeftHopfGaloisBaseChangeEquiv K L (leftRegSubgroupOfStructure S)).symm

private lemma descentBialgEquiv_smul_groupLike {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (e : GroupLike L (L ⊗[K] S.hopfAlg)) (c : L) :
    descentBialgEquiv S (c • e.1) =
      (mkLeftHopfGaloisBaseChangeEquiv K L (leftRegSubgroupOfStructure S)).symm
        (MonoidAlgebra.single (leftPermMulEquiv S e) c) :=
  congrArg (mkLeftHopfGaloisBaseChangeEquiv K L (leftRegSubgroupOfStructure S)).symm
    (baseChangeMonoidAlgebraEquiv_smul_groupLike S e c)

private lemma descentBialgEquiv_tauAction {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (τ : L ≃ₐ[K] L) (z : L ⊗[K] S.hopfAlg) :
    descentBialgEquiv S (tauActionAlgHom S τ z) =
      tauActionAlgHom (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)) τ
        (descentBialgEquiv S z) := by
  rw [← (galoisEndCoalgEquiv S).symm_apply_apply z]
  generalize galoisEndCoalgEquiv S z = w
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, map_add, hu, hv]
  | single σ c =>
    obtain ⟨e, rfl⟩ := (groupLikeToGal S).surjective σ
    rw [galoisEndCoalgEquiv_symm_single, tauActionAlgHom_smul]
    change descentBialgEquiv S ((τ c) • (tauActionGroupLike S τ e).1) = _
    rw [descentBialgEquiv_smul_groupLike, descentBialgEquiv_smul_groupLike]
    have hact : leftPermMulEquiv S (tauActionGroupLike S τ e) =
        leftNormAct (leftRegSubgroupOfStructure S) τ (leftPermMulEquiv S e) := by
      apply Subtype.ext
      rw [coe_leftNormAct_apply]
      exact (leftPermHom_conj_left S τ e).symm
    rw [hact]
    exact (mkLeftHopfGaloisBaseChangeEquiv_tensorMap_symm_single K L
      (leftRegSubgroupOfStructure S) τ (leftPermMulEquiv S e) c).symm

private lemma descentBialgEquiv_galoisEndMap {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (z : L ⊗[K] S.hopfAlg) (x : L) :
    galoisEndMap K (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)).hopfAlg L
        (descentBialgEquiv S z) x =
      galoisEndMap K S.hopfAlg L z x := by
  rw [← (galoisEndCoalgEquiv S).symm_apply_apply z]
  generalize galoisEndCoalgEquiv S z = w
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hu, hv]
  | single σ c =>
    obtain ⟨e, rfl⟩ := (groupLikeToGal S).surjective σ
    rw [galoisEndCoalgEquiv_symm_single, descentBialgEquiv_smul_groupLike,
      mkLeftHopfGaloisBaseChangeEquiv_symm_single_galoisEndMap, map_smul, LinearMap.smul_apply,
      smul_eq_mul, galoisEndMap_groupLikeToGal]
    have hinv : (((leftPermMulEquiv S e).1)⁻¹ : Equiv.Perm (L ≃ₐ[K] L)) 1 =
        groupLikeToGal S e := by
      have hmem : (leftPermMulEquiv S e)⁻¹ = leftPermMulEquiv S e⁻¹ := (map_inv _ _).symm
      have h1 : (((leftPermMulEquiv S e).1)⁻¹ : Equiv.Perm (L ≃ₐ[K] L)) 1 =
          leftPermHom S e⁻¹ 1 := by
        change (((leftPermMulEquiv S e)⁻¹).1 : Equiv.Perm (L ≃ₐ[K] L)) 1 = _
        rw [hmem]
        rfl
      have hsymm1 : (groupLikeToGal S).symm 1 = 1 :=
        (groupLikeToGal S).symm_apply_eq.mpr (groupLikeToGal_one S).symm
      rw [h1, leftPermHom_apply, inv_inv, hsymm1, one_mul]
    rw [hinv]

private lemma one_tmul_injective_gp (K L W : Type*) [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] :
    Function.Injective (fun w : W ↦ (1 : L) ⊗ₜ[K] w) := by
  let e1 : K ≃ₗ[K] ↥(K ∙ (1 : L)) := LinearEquiv.toSpanNonzeroSingleton K L (1 : L) one_ne_zero
  obtain ⟨p, hp⟩ := LinearMap.exists_extend e1.symm.toLinearMap
  have hp1 : p 1 = 1 := by
    have hmem : (1 : L) ∈ K ∙ (1 : L) := Submodule.mem_span_singleton_self 1
    have happ : p ((K ∙ (1 : L)).subtype ⟨1, hmem⟩) = e1.symm ⟨1, hmem⟩ :=
      LinearMap.congr_fun hp ⟨1, hmem⟩
    have he1 : e1 1 = ⟨1, hmem⟩ := Subtype.ext (by simp [e1])
    rw [← he1, e1.symm_apply_apply] at happ; simpa [he1] using happ
  let ret : L ⊗[K] W →ₗ[K] W :=
    (_root_.TensorProduct.lid K W).toLinearMap ∘ₗ _root_.TensorProduct.map p LinearMap.id
  intro w₁ w₂ hw
  have hret : ∀ w : W, ret ((1 : L) ⊗ₜ[K] w) = w := fun w ↦ by simp [ret, hp1]
  have hrw : ret ((1 : L) ⊗ₜ[K] w₁) = ret ((1 : L) ⊗ₜ[K] w₂) := congrArg ret hw
  rwa [hret w₁, hret w₂] at hrw

private noncomputable def embedTwoIso (K L W : Type u) [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] :
    L ⊗[K] (W ⊗[K] W) ≃ₗ[L] (L ⊗[K] W) ⊗[L] (L ⊗[K] W) :=
  ((_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L L (L ⊗[K] W) W).trans
    (_root_.TensorProduct.AlgebraTensorModule.assoc K K L L W W)).symm

private noncomputable def embedTwo {K L W : Type u} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] :
    W ⊗[K] W →ₗ[K] (L ⊗[K] W) ⊗[L] (L ⊗[K] W) :=
  (embedTwoIso K L W).toLinearMap.restrictScalars K ∘ₗ (_root_.TensorProduct.mk K L (W ⊗[K] W) 1)

private lemma embedTwo_tmul {K L W : Type u} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] (u v : W) :
    embedTwo (K := K) (L := L) (u ⊗ₜ[K] v) = ((1 : L) ⊗ₜ[K] u) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] v) := by
  simp [embedTwo, embedTwoIso]

private lemma embedTwo_injective {K L W : Type u} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] :
    Function.Injective (embedTwo (K := K) (L := L) (W := W)) :=
  (embedTwoIso K L W).injective.comp (one_tmul_injective_gp K L (W ⊗[K] W))

private noncomputable def descentInvariantsLinearEquiv {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    S.hopfAlg ≃ₗ[K] (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)).hopfAlg :=
  have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let S₂ := mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)
  let ρ₁ := Representation.scalarExtension K (L ≃ₐ[K] L) L S.hopfAlg
  let ρ₂ := Representation.scalarExtension K (L ≃ₐ[K] L) L S₂.hopfAlg
  let Θsem : Representation.SemilinearEquiv L ρ₁ ρ₂ :=
    { toLinearEquiv := (descentBialgEquiv S).toCoalgEquiv.toLinearEquiv
      isIntertwining' := fun τ z ↦ by
        have h1 : ρ₁ τ z = tauActionAlgHom S τ z := by
          induction z using _root_.TensorProduct.inductionOn with
          | tmul a h => rw [Representation.scalarExtension_tmul, tauActionAlgHom_tmul]; rfl
          | add u v hu hv => rw [map_add, map_add, hu, hv]
        have h2 : ρ₂ τ (descentBialgEquiv S z) =
            tauActionAlgHom S₂ τ (descentBialgEquiv S z) := by
          generalize descentBialgEquiv S z = w
          induction w using _root_.TensorProduct.inductionOn with
          | tmul a h => rw [Representation.scalarExtension_tmul, tauActionAlgHom_tmul]; rfl
          | add u v hu hv => rw [map_add, map_add, hu, hv]
        change (descentBialgEquiv S) (ρ₁ τ z) = ρ₂ τ (descentBialgEquiv S z)
        rw [h1, h2]
        exact descentBialgEquiv_tauAction S τ z }
  (Representation.scalarExtensionInvariantsEquiv K (L ≃ₐ[K] L) L S.hopfAlg).trans
    (Θsem.invariantsEquiv.trans
      (Representation.scalarExtensionInvariantsEquiv K (L ≃ₐ[K] L) L S₂.hopfAlg).symm)

private lemma descentInvariantsLinearEquiv_tmul {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (h : S.hopfAlg) :
    (1 : L) ⊗ₜ[K] (descentInvariantsLinearEquiv S h) =
      descentBialgEquiv S ((1 : L) ⊗ₜ[K] h) := by
  have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  rw [← Representation.coe_scalarExtensionInvariantsEquiv_apply (k := K) (G := L ≃ₐ[K] L)
    (L := L) (descentInvariantsLinearEquiv S h)]
  dsimp only [descentInvariantsLinearEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, Representation.SemilinearEquiv.coe_invariantsEquiv_apply,
    Representation.coe_scalarExtensionInvariantsEquiv_apply]
  rfl

private noncomputable def descentInvariantsAlgEquiv {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    S.hopfAlg ≃ₐ[K] (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)).hopfAlg :=
  let eK := descentInvariantsLinearEquiv S
  let S₂ := mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)
  { toFun := eK
    invFun := eK.symm
    left_inv := eK.left_inv
    right_inv := eK.right_inv
    map_add' := map_add eK
    map_mul' := fun h₁ h₂ ↦ one_tmul_injective_gp K L S₂.hopfAlg <| by
      change (1 : L) ⊗ₜ[K] eK (h₁ * h₂) = (1 : L) ⊗ₜ[K] (eK h₁ * eK h₂)
      rw [descentInvariantsLinearEquiv_tmul, ← one_mul (1 : L),
        ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, ← descentInvariantsLinearEquiv_tmul,
        ← descentInvariantsLinearEquiv_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    commutes' := fun c ↦ one_tmul_injective_gp K L S₂.hopfAlg <| by
      change (1 : L) ⊗ₜ[K] eK (algebraMap K S.hopfAlg c) =
        (1 : L) ⊗ₜ[K] algebraMap K S₂.hopfAlg c
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
        _root_.TensorProduct.tmul_smul, _root_.TensorProduct.tmul_smul]
      change c • ((1 : L) ⊗ₜ[K] descentInvariantsLinearEquiv S 1) =
        c • ((1 : L) ⊗ₜ[K] (1 : S₂.hopfAlg))
      rw [descentInvariantsLinearEquiv_tmul]
      change c • descentBialgEquiv S 1 = c • (1 : L ⊗[K] S₂.hopfAlg)
      rw [map_one] }

private lemma descentInvariantsAlgEquiv_apply {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L)
    (h : S.hopfAlg) :
    descentInvariantsAlgEquiv S h = descentInvariantsLinearEquiv S h := rfl

private lemma descentInvariantsBialg_counit {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    (Bialgebra.counitAlgHom K
        (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)).hopfAlg).comp
        (descentInvariantsAlgEquiv S).toAlgHom =
      Bialgebra.counitAlgHom K S.hopfAlg := by
  apply AlgHom.ext
  intro h
  apply RingHom.injective (algebraMap K L)
  change algebraMap K L (Coalgebra.counit (R := K) (descentInvariantsAlgEquiv S h)) =
    algebraMap K L (Coalgebra.counit (R := K) h)
  have hc₁ : Coalgebra.counit (R := L) ((1 : L) ⊗ₜ[K] descentInvariantsAlgEquiv S h) =
      algebraMap K L (Coalgebra.counit (R := K) (descentInvariantsAlgEquiv S h)) := by
    rw [_root_.TensorProduct.counit_tmul, ← IsScalarTower.algebraMap_smul L, smul_eq_mul]
    have h1 : Coalgebra.counit (R := L) (1 : L) = 1 := by simp
    rw [h1, mul_one]
  have hc₂ : Coalgebra.counit (R := L) ((1 : L) ⊗ₜ[K] h) =
      algebraMap K L (Coalgebra.counit (R := K) h) := by
    rw [_root_.TensorProduct.counit_tmul, ← IsScalarTower.algebraMap_smul L, smul_eq_mul]
    have h1 : Coalgebra.counit (R := L) (1 : L) = 1 := by simp
    rw [h1, mul_one]
  rw [← hc₁, ← hc₂, descentInvariantsAlgEquiv_apply, descentInvariantsLinearEquiv_tmul]
  exact CoalgHomClass.counit_comp_apply (descentBialgEquiv S) ((1 : L) ⊗ₜ[K] h)

private lemma descentInvariantsBialg_comul {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    (Algebra.TensorProduct.map (descentInvariantsAlgEquiv S).toAlgHom
        (descentInvariantsAlgEquiv S).toAlgHom).comp (Bialgebra.comulAlgHom K S.hopfAlg) =
      (Bialgebra.comulAlgHom K
        (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)).hopfAlg).comp
        (descentInvariantsAlgEquiv S).toAlgHom := by
  apply AlgHom.ext
  intro h
  apply embedTwo_injective (K := K) (L := L)
  change embedTwo (K := K) (L := L)
      (_root_.TensorProduct.map (descentInvariantsAlgEquiv S).toLinearMap
        (descentInvariantsAlgEquiv S).toLinearMap (Coalgebra.comul (R := K) h)) =
    embedTwo (K := K) (L := L) (Coalgebra.comul (R := K) (descentInvariantsAlgEquiv S h))
  have hΔ₁ : embedTwo (K := K) (L := L) (Coalgebra.comul (R := K) h) =
      Coalgebra.comul (R := L) ((1 : L) ⊗ₜ[K] h) := by
    rw [_root_.TensorProduct.comul_tmul, Bialgebra.comul_one,
      ← (Coalgebra.Repr.arbitrary K h).eq, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [embedTwo_tmul]
    rfl
  have hΔ₂ : embedTwo (K := K) (L := L)
        (Coalgebra.comul (R := K) (descentInvariantsAlgEquiv S h)) =
      Coalgebra.comul (R := L) ((1 : L) ⊗ₜ[K] descentInvariantsAlgEquiv S h) := by
    rw [_root_.TensorProduct.comul_tmul, Bialgebra.comul_one,
      ← (Coalgebra.Repr.arbitrary K (descentInvariantsAlgEquiv S h)).eq,
      _root_.TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [embedTwo_tmul]
    rfl
  let ΘL := LinearMap.ofClass (R := L) (S := L) (descentBialgEquiv S)
  have hmap : embedTwo (K := K) (L := L)
        (_root_.TensorProduct.map (descentInvariantsAlgEquiv S).toLinearMap
          (descentInvariantsAlgEquiv S).toLinearMap (Coalgebra.comul (R := K) h)) =
      _root_.TensorProduct.map ΘL ΘL
        (embedTwo (K := K) (L := L) (Coalgebra.comul (R := K) h)) := by
    generalize Coalgebra.comul (R := K) h = dh
    induction dh using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      rw [_root_.TensorProduct.map_tmul, embedTwo_tmul, embedTwo_tmul,
        _root_.TensorProduct.map_tmul]
      change ((1 : L) ⊗ₜ[K] descentInvariantsAlgEquiv S u) ⊗ₜ[L]
          ((1 : L) ⊗ₜ[K] descentInvariantsAlgEquiv S v) =
        ((descentBialgEquiv S) ((1 : L) ⊗ₜ[K] u)) ⊗ₜ[L]
          ((descentBialgEquiv S) ((1 : L) ⊗ₜ[K] v))
      rw [descentInvariantsAlgEquiv_apply, descentInvariantsAlgEquiv_apply,
        descentInvariantsLinearEquiv_tmul, descentInvariantsLinearEquiv_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  rw [hmap, hΔ₁, hΔ₂, descentInvariantsAlgEquiv_apply, descentInvariantsLinearEquiv_tmul]
  exact CoalgHomClass.map_comp_comul_apply (descentBialgEquiv S) ((1 : L) ⊗ₜ[K] h)

private noncomputable def descentInvariantsBialgEquiv {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    S.hopfAlg ≃ₐc[K] (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)).hopfAlg :=
  BialgEquiv.ofAlgEquiv (descentInvariantsAlgEquiv S)
    (descentInvariantsBialg_counit S) (descentInvariantsBialg_comul S)

private noncomputable def structureEquivOfLeftRegSubgroup {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) :
    HopfGaloisStructureEquiv S
      (mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)) where
  toBialgEquiv := descentInvariantsBialgEquiv S
  map_smul' h x := by
    let S₂ := mkLeftHopfGaloisStructure K L (leftRegSubgroupOfStructure S)
    have hl : (descentInvariantsBialgEquiv S h) • x =
        galoisEndMap K S₂.hopfAlg L ((1 : L) ⊗ₜ[K] descentInvariantsLinearEquiv S h) x := by
      rw [galoisEndMap_tmul_apply, one_mul]; rfl
    have hr : h • x = galoisEndMap K S.hopfAlg L ((1 : L) ⊗ₜ[K] h) x := by
      rw [galoisEndMap_tmul_apply, one_mul]
    rw [hl, hr, descentInvariantsLinearEquiv_tmul]
    exact descentBialgEquiv_galoisEndMap S ((1 : L) ⊗ₜ[K] h) x

end RoundTrips

section PublicAPI

/-- **Greither–Pareigis bijection (left-normalized version)**: for any finite Galois field
extension `L / K`, isomorphism classes of Hopf–Galois structures on `L / K` are in canonical
bijection with regular permutation subgroups of `Equiv.Perm (L ≃ₐ[K] L)` normalized by
`Holomorph.leftRegSubgroup (L ≃ₐ[K] L)`. -/
noncomputable def greitherPareigisLeftEquiv (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    HopfGaloisClass K L ≃ Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L) where
  toFun := Quotient.lift (leftRegSubgroupOfStructure (K := K) (L := L)) fun _ _ ⟨eqv⟩ ↦
    leftRegSubgroupOfStructure_eq_of_equiv eqv
  invFun N := Quotient.mk (hopfGaloisStructureSetoid K L) (mkLeftHopfGaloisStructure K L N)
  left_inv C := Quotient.inductionOn C fun S ↦
    Quotient.sound ⟨(structureEquivOfLeftRegSubgroup S).symm⟩
  right_inv N := leftRegSubgroupOfStructure_mkLeftHopfGaloisStructure N

/-- **Greither–Pareigis bijection**: for any finite Galois field extension `L / K`, isomorphism
classes of Hopf–Galois structures on `L / K` are in canonical bijection with regular permutation
subgroups of `Equiv.Perm (L ≃ₐ[K] L)` normalized by `Holomorph.rightRegSubgroup (L ≃ₐ[K] L)`. -/
noncomputable def greitherPareigisEquiv (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    HopfGaloisClass K L ≃ Holomorph.HopfGaloisRegSubgroup (L ≃ₐ[K] L) :=
  (greitherPareigisLeftEquiv K L).trans (Holomorph.hopfGaloisLeftRightEquiv (L ≃ₐ[K] L))

/-- Predicate asserting that a Hopf–Galois structure class `C : HopfGaloisClass K L` has
isomorphism **type** `G`, meaning its corresponding Greither–Pareigis regular subgroup is
isomorphic to `G`. -/
def HopfGaloisClass.IsOfType {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (C : HopfGaloisClass K L) (G : Type*) [Group G] :
    Prop :=
  Nonempty ((greitherPareigisEquiv K L C).1 ≃* G)

/-- Definitional unfolding of `Bialgebra.HopfGaloisClass.IsOfType`. -/
theorem HopfGaloisClass.isOfType_def {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (C : HopfGaloisClass K L) (G : Type*) [Group G] :
    C.IsOfType G = Nonempty ((greitherPareigisEquiv K L C).1 ≃* G) := by rfl

/-- Characterization of `Bialgebra.HopfGaloisClass.IsOfType` via group isomorphism with the
Greither–Pareigis regular subgroup. -/
@[simp, grind =]
theorem HopfGaloisClass.isOfType_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (C : HopfGaloisClass K L) (G : Type*) [Group G] :
    C.IsOfType G ↔ Nonempty ((greitherPareigisEquiv K L C).1 ≃* G) := by exact Iff.rfl

/-- A Hopf–Galois structure `S` has type `G` if and only if the group-like elements of the
base-changed `L`-Hopf algebra `L ⊗[K] S.hopfAlg` are isomorphic to `G`. -/
theorem HopfGaloisClass.isOfType_mk_iff_groupLike {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (S : HopfGaloisStructure K L) (G : Type*) [Group G] :
    HopfGaloisClass.IsOfType
        (Quotient.mk (hopfGaloisStructureSetoid K L) S : HopfGaloisClass K L) G ↔
      Nonempty (GroupLike L (L ⊗[K] S.hopfAlg) ≃* G) := by
  let C : HopfGaloisClass K L := Quotient.mk (hopfGaloisStructureSetoid K L) S
  refine (HopfGaloisClass.isOfType_iff C G).trans ?_
  let N := leftRegSubgroupOfStructure S
  have h1 : GroupLike L (L ⊗[K] S.hopfAlg) ≃* N.1 := leftPermMulEquiv S
  have h2 : N.1 ≃* (Holomorph.hopfGaloisLeftRightEquiv (L ≃ₐ[K] L) N).1 :=
    Holomorph.hopfGaloisLeftRightMulEquiv N
  have h3 : (Holomorph.hopfGaloisLeftRightEquiv (L ≃ₐ[K] L) N).1 =
      (greitherPareigisEquiv K L C).1 := rfl
  rw [← h3]
  exact ⟨fun ⟨e⟩ ↦ ⟨(h1.trans h2).trans e⟩, fun ⟨e⟩ ↦ ⟨(h1.trans h2).symm.trans e⟩⟩

/-- The number of isomorphism classes of Hopf–Galois structures on `L / K` of type `G` equals
Byott's regular-subgroup count `Holomorph.hopfGaloisRegCount (L ≃ₐ[K] L) G`. -/
theorem natCard_hopfGaloisClass_ofType_eq (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (G : Type*) [Group G] :
    Nat.card {C : HopfGaloisClass K L // C.IsOfType G} =
      Holomorph.hopfGaloisRegCount (L ≃ₐ[K] L) G := by
  rw [Holomorph.hopfGaloisRegCount_def]
  let Γ := L ≃ₐ[K] L
  let e1 : {C : HopfGaloisClass K L // C.IsOfType G} ≃
      {N : Holomorph.HopfGaloisRegSubgroup Γ // Nonempty (N.1 ≃* G)} :=
    { toFun := fun ⟨C, hC⟩ ↦ ⟨greitherPareigisEquiv K L C, (C.isOfType_iff G).mp hC⟩
      invFun := fun ⟨N, hN⟩ ↦ ⟨(greitherPareigisEquiv K L).symm N, by
        rw [HopfGaloisClass.isOfType_iff, Equiv.apply_symm_apply]
        exact hN⟩
      left_inv := fun ⟨C, _⟩ ↦ Subtype.ext ((greitherPareigisEquiv K L).symm_apply_apply C)
      right_inv := fun ⟨N, _⟩ ↦ Subtype.ext ((greitherPareigisEquiv K L).apply_symm_apply N) }
  let e2 : {N : Holomorph.HopfGaloisRegSubgroup Γ // Nonempty (N.1 ≃* G)} ≃
      {N : Subgroup (Equiv.Perm Γ) //
        MulAction.IsRegular N Γ ∧
          Holomorph.rightRegSubgroup Γ ≤ Subgroup.normalizer (N : Set (Equiv.Perm Γ)) ∧
          Nonempty (N ≃* G)} :=
    { toFun := fun ⟨⟨N, hreg, hnorm⟩, hG⟩ ↦ ⟨N, hreg, hnorm, hG⟩
      invFun := fun ⟨N, hreg, hnorm, hG⟩ ↦ ⟨⟨N, hreg, hnorm⟩, hG⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  exact Nat.card_congr (e1.trans e2)

/-- The total number of isomorphism classes of Hopf–Galois structures on `L / K` equals the number
of regular permutation subgroups of `Equiv.Perm (L ≃ₐ[K] L)` normalized by
`Holomorph.rightRegSubgroup (L ≃ₐ[K] L)`. -/
theorem natCard_hopfGaloisClass_eq (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Nat.card (HopfGaloisClass K L) =
      Nat.card (Holomorph.HopfGaloisRegSubgroup (L ≃ₐ[K] L)) :=
  Nat.card_congr (greitherPareigisEquiv K L)

private def classicalActionMonoidHom (K L : Type u) [Field K] [Field L] [Algebra K L] :
    (L ≃ₐ[K] L) →* Module.End K L where
  toFun σ := σ.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def classicalActionAlgHom (K L : Type u) [Field K] [Field L] [Algebra K L] :
    MonoidAlgebra K (L ≃ₐ[K] L) →ₐ[K] Module.End K L :=
  MonoidAlgebra.lift K (Module.End K L) (L ≃ₐ[K] L) (classicalActionMonoidHom K L)

@[instance_reducible]
private noncomputable def instModuleClassical (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Module (MonoidAlgebra K (L ≃ₐ[K] L)) L :=
  Module.compHom L (classicalActionAlgHom K L).toRingHom

private theorem instIsScalarTowerClassical (K L : Type u) [Field K] [Field L] [Algebra K L] :
    let _ := instModuleClassical K L
    IsScalarTower K (MonoidAlgebra K (L ≃ₐ[K] L)) L := by
  let _ := instModuleClassical K L
  refine ⟨fun c h x ↦ ?_⟩
  change (classicalActionAlgHom K L (c • h)) x = c • (classicalActionAlgHom K L h) x
  rw [map_smul, LinearMap.smul_apply]

private lemma classicalAction_single_one (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : L) :
    let _ := instModuleClassical K L
    (MonoidAlgebra.single σ (1 : K)) • x = σ x := by
  change (classicalActionAlgHom K L (MonoidAlgebra.single σ (1 : K))) x = σ x
  rw [classicalActionAlgHom, MonoidAlgebra.lift_single, one_smul]
  rfl

private theorem instLeftModuleAlgebraClassical (K L : Type u) [Field K] [Field L] [Algebra K L] :
    let _ := instModuleClassical K L
    let _ := instIsScalarTowerClassical K L
    LeftModuleAlgebra K (MonoidAlgebra K (L ≃ₐ[K] L)) L := by
  let _ := instModuleClassical K L
  let _ := instIsScalarTowerClassical K L
  exact MonoidAlgebra.leftModuleAlgebra_of_single
    (fun σ a b ↦ by simp only [classicalAction_single_one, map_mul])
    (fun σ ↦ by simp only [classicalAction_single_one, map_one])

private theorem instIsHopfGaloisActionClassical (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    let _ := instModuleClassical K L
    let _ := instIsScalarTowerClassical K L
    let _ := instLeftModuleAlgebraClassical K L
    IsHopfGaloisAction K (MonoidAlgebra K (L ≃ₐ[K] L)) L := by
  let _ := instModuleClassical K L
  let _ := instIsScalarTowerClassical K L
  let _ := instLeftModuleAlgebraClassical K L
  let bK := (MonoidAlgebra.basis (L ≃ₐ[K] L) K).baseChange L
  let bL := MonoidAlgebra.basis (L ≃ₐ[K] L) L
  let e : L ⊗[K] MonoidAlgebra K (L ≃ₐ[K] L) ≃ₗ[L] MonoidAlgebra L (L ≃ₐ[K] L) :=
    bK.equiv bL (Equiv.refl _)
  have heq : galoisEndMap K (MonoidAlgebra K (L ≃ₐ[K] L)) L =
      (dedekindEquiv K L).toLinearMap ∘ₗ e.toLinearMap := by
    apply bK.ext
    intro σ
    ext x
    dsimp only [e]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      Module.Basis.equiv_apply, Equiv.refl_apply, MonoidAlgebra.basis_apply,
      dedekindEquiv_single_apply, one_mul, Module.Basis.baseChange_apply,
      MonoidAlgebra.basis_apply, galoisEndMap_tmul_apply, one_mul, classicalAction_single_one]
  exact ⟨heq ▸ (dedekindEquiv K L).bijective.comp e.bijective⟩

/-- The **classical Galois Hopf–Galois structure** on a finite Galois extension `L / K`, given by
the group algebra `K[Gal(L/K)]` acting naturally by automorphisms on `L`. -/
noncomputable def classicalHopfGaloisStructure (K L : Type u) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] : HopfGaloisStructure K L where
  hopfAlg := MonoidAlgebra K (L ≃ₐ[K] L)
  hopfAlgebra := inferInstance
  module := instModuleClassical K L
  isScalarTower := instIsScalarTowerClassical K L
  leftModuleAlgebra := instLeftModuleAlgebraClassical K L
  isHopfGaloisAction := instIsHopfGaloisActionClassical K L

private lemma isGroupLikeElem_one_tmul_single {K L : Type u} [Field K] [Field L] [Algebra K L]
    {Γ : Type u} (σ : Γ) :
    IsGroupLikeElem L ((1 : L) ⊗ₜ[K] MonoidAlgebra.single σ (1 : K)) where
  counit_eq_one := by
    rw [_root_.TensorProduct.counit_tmul, MonoidAlgebra.counit_single, Bialgebra.counit_one,
      one_smul]
    simp
  comul_eq_tmul_self := by
    have h1 : (Coalgebra.comul (R := L) (1 : L) : L ⊗[L] L) = 1 ⊗ₜ[L] 1 := by simp
    have hk : Coalgebra.comul (R := K) (1 : K) = 1 ⊗ₜ[K] 1 := Bialgebra.comul_one
    rw [_root_.TensorProduct.comul_tmul, MonoidAlgebra.comul_single, h1, hk]
    rfl

private lemma classicalHopfGaloisStructure_galoisEndMap_single {K L : Type u} [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L) (x : L) :
    let S := classicalHopfGaloisStructure K L
    galoisEndMap K S.hopfAlg L
        ((1 : L) ⊗ₜ[K] (MonoidAlgebra.single σ (1 : K) : MonoidAlgebra K (L ≃ₐ[K] L))) x =
      σ x := by
  let _ := instModuleClassical K L
  let _ := instIsScalarTowerClassical K L
  change galoisEndMap K (MonoidAlgebra K (L ≃ₐ[K] L)) L
      ((1 : L) ⊗ₜ[K] MonoidAlgebra.single σ (1 : K)) x = σ x
  rw [galoisEndMap_tmul_apply, one_mul, classicalAction_single_one]

/-- Under the Greither–Pareigis bijection `Bialgebra.greitherPareigisEquiv`, the classical
Galois Hopf–Galois structure `K[Gal(L/K)]` corresponds to
`Holomorph.classicalHopfGaloisRegSubgroup`. -/
theorem greitherPareigisEquiv_classical (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    greitherPareigisEquiv K L
        (Quotient.mk (hopfGaloisStructureSetoid K L) (classicalHopfGaloisStructure K L) :
          HopfGaloisClass K L) =
      Holomorph.classicalHopfGaloisRegSubgroup (L ≃ₐ[K] L) := by
  let S := classicalHopfGaloisStructure K L
  let gElem : (L ≃ₐ[K] L) → GroupLike L (L ⊗[K] S.hopfAlg) := fun σ ↦
    ⟨(1 : L) ⊗ₜ[K] (MonoidAlgebra.single σ (1 : K) : MonoidAlgebra K (L ≃ₐ[K] L)),
      isGroupLikeElem_one_tmul_single (K := K) (L := L) σ⟩
  have hb_gElem : ∀ σ : L ≃ₐ[K] L, groupLikeToGal S (gElem σ) = σ := fun σ ↦
    AlgEquiv.ext fun x ↦ by
      rw [← galoisEndMap_groupLikeToGal]
      exact classicalHopfGaloisStructure_galoisEndMap_single σ x
  have hgElem_mul : ∀ σ τ : L ≃ₐ[K] L, gElem σ * gElem τ = gElem (σ * τ) := fun σ τ ↦
    GroupLike.val_injective <| by
      change ((1 : L) ⊗ₜ[K] (MonoidAlgebra.single σ (1 : K) : MonoidAlgebra K (L ≃ₐ[K] L))) *
          ((1 : L) ⊗ₜ[K] (MonoidAlgebra.single τ (1 : K) : MonoidAlgebra K (L ≃ₐ[K] L))) =
        (1 : L) ⊗ₜ[K] (MonoidAlgebra.single (σ * τ) (1 : K) : MonoidAlgebra K (L ≃ₐ[K] L))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, MonoidAlgebra.single_mul_single, mul_one]
  have hgElem_one : gElem 1 = 1 := GroupLike.val_injective rfl
  have hgElem_inv : ∀ σ : L ≃ₐ[K] L, (gElem σ)⁻¹ = gElem σ⁻¹ := fun σ ↦
    inv_eq_of_mul_eq_one_right (by rw [hgElem_mul, mul_inv_cancel, hgElem_one])
  have hπ_gElem : ∀ γ : L ≃ₐ[K] L, leftPermHom S (gElem γ) = Equiv.mulRight γ⁻¹ := fun γ ↦ by
    ext σ
    have hsymm : (groupLikeToGal S).symm σ = gElem σ :=
      (groupLikeToGal S).injective (by rw [Equiv.apply_symm_apply, hb_gElem])
    rw [leftPermHom_apply, hsymm, hgElem_inv, hgElem_mul, hb_gElem]
    rfl
  have hrange : (leftRegSubgroupOfStructure S).1 = Holomorph.rightRegSubgroup (L ≃ₐ[K] L) := by
    ext π
    change π ∈ (leftPermHom S).range ↔ π ∈ Holomorph.rightRegSubgroup (L ≃ₐ[K] L)
    rw [MonoidHom.mem_range, Holomorph.mem_rightRegSubgroup_iff]
    constructor
    · rintro ⟨e, rfl⟩
      have he : e = gElem (groupLikeToGal S e) :=
        (groupLikeToGal S).injective (by rw [hb_gElem])
      rw [he, hπ_gElem]
      exact ⟨(groupLikeToGal S e)⁻¹, rfl⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨gElem γ⁻¹, by rw [hπ_gElem, inv_inv]⟩
  apply Subtype.ext
  change ((Holomorph.hopfGaloisLeftRightEquiv (L ≃ₐ[K] L)
      (leftRegSubgroupOfStructure S)).1 : Subgroup (Equiv.Perm (L ≃ₐ[K] L))) =
    Holomorph.leftRegSubgroup (L ≃ₐ[K] L)
  rw [Holomorph.coe_hopfGaloisLeftRightEquiv_apply, hrange,
    Holomorph.map_conj_inv_rightRegSubgroup]

/-- Every finite Galois field extension `L / K` admits at least one Hopf–Galois structure,
witnessed by the classical Galois Hopf–Galois structure `K[Gal(L/K)]`. -/
theorem hopfGaloisClass_nonempty_classical (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Nonempty (HopfGaloisClass K L) :=
  ⟨Quotient.mk (hopfGaloisStructureSetoid K L) (classicalHopfGaloisStructure K L)⟩

/-- For every finite Galois extension `L / K`, the number of isomorphism classes of Hopf–Galois
structures of Galois type `Gal(L/K)` is strictly positive. -/
theorem natCard_hopfGaloisClass_ofType_self_pos (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    0 < Nat.card {C : HopfGaloisClass K L // C.IsOfType (L ≃ₐ[K] L)} := by
  have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  rw [natCard_hopfGaloisClass_ofType_eq]
  exact Holomorph.hopfGaloisRegCount_self_pos (L ≃ₐ[K] L)

/-- Every quadratic Galois extension `L / K` (`Module.finrank K L = 2`) has a unique Hopf–Galois
structure up to isomorphism (`Nat.card (HopfGaloisClass K L) = 1`). -/
theorem natCard_hopfGaloisClass_of_finrank_eq_two (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hfr : Module.finrank K L = 2) :
    Nat.card (HopfGaloisClass K L) = 1 := by
  have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  have hcard : Nat.card (L ≃ₐ[K] L) = 2 := by
    rw [IsGaloisGroup.card_eq_finrank (L ≃ₐ[K] L) K L, hfr]
  have hperm : Nat.card (Equiv.Perm (L ≃ₐ[K] L)) = 2 := by
    rw [Nat.card_perm, hcard]; decide
  have huniq : Subsingleton (Holomorph.HopfGaloisRegSubgroup (L ≃ₐ[K] L)) := by
    refine ⟨fun N₁ N₂ ↦ Subtype.ext ?_⟩
    have hN : ∀ N : Holomorph.HopfGaloisRegSubgroup (L ≃ₐ[K] L), N.1 = ⊤ := fun N ↦ by
      have hcardN : Nat.card N.1 = 2 := N.2.1.natCard_eq.trans hcard
      exact Subgroup.eq_top_of_card_eq N.1 (hcardN.trans hperm.symm)
    rw [hN N₁, hN N₂]
  have hne : Nonempty (Holomorph.HopfGaloisRegSubgroup (L ≃ₐ[K] L)) :=
    ⟨Holomorph.classicalHopfGaloisRegSubgroup (L ≃ₐ[K] L)⟩
  rw [natCard_hopfGaloisClass_eq]
  exact Nat.card_unique

end PublicAPI

end Bialgebra
