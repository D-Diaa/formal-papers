/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomDiag
public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.Cohomology.ProjectiveModTwo
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
public import TauCeti.AlgebraicTopology.Cohomology.Kunneth
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.Basic

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.Algebra.Homology.Monoidal.Tensor.Cochain
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.Cup.Prod
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution

/-!
# Singular-to-Group Cohomology Ring Equivalence and Graded Field-Coefficient Künneth

Building on the universal diagonal cup-product comparison theorem in `GlCohomDiag`, this module
establishes:

1. **Equivariant Singular Alexander–Whitney Diagonal & Ring Equivalence**:
   - Wraps `TopCat.alexanderWhitneyDiagonal` into a `G`-equivariant chain diagonal
     `singularChainsRepDiagonal` on `TauCeti.singularChainsRep k E G`.
   - Proves that `TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology` assembles into a
     canonical `k`-algebra isomorphism
     `classifyingSpaceCohomologyRingEquiv :
       (TopCat.of (classifyingSpace G)).SingularCohomologyRing k ≃ₐ[k]
         groupCohomology.CohomologyRing k G`,
     natural in every group homomorphism `φ : G' →* G`.
2. **Graded Field-Coefficient Künneth Theorem & Product-Detection Lemma**:
   - Proves `finite_classifyingSpace_singularHomology_of_finite` for every finite group `G` over a
     field `k`.
   - Constructs the graded Künneth linear equivalence
     `groupCohomologyKunnethEquiv :
       (CohomologyRing k G ⊗[k] CohomologyRing k H) ≃ₗ[k] CohomologyRing k (G × H)`
     and deduces the product-detection lemma `groupCohomologyKunneth_injective_prodMap` and its
     `Fin m`-fold iterate `groupCohomologyKunneth_injective_piMap`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapters II–V.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–8.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Rep TauCeti
open scoped DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

universe u

/-! ### 1. Equivariant Singular Alexander–Whitney Diagonal and Ring Equivalence -/

section SingularToGroupRing

private def singularTensorIncl (k : Type u) [CommRing k] (E : TopCat.{u}) (G : Type u)
    [Monoid G] [MulAction G E] [ContinuousConstSMul G E] (p q n : ℕ) (h : p + q = n) :
    ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X p ⊗
        ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X q ⟶
      (((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).obj
        (HomologicalComplex.tensorObj (singularChainsRep k E G) (singularChainsRep k E G))).X n :=
  (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map
    (ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) p q n h)

private lemma singularChainsRep_d_hom_apply (k : Type u) [CommRing k] (E : TopCat.{u})
    (G : Type u) [Monoid G] [MulAction G E] [ContinuousConstSMul G E] (n : ℕ)
    (x : ((singularChains k).obj E).X (n + 1)) :
    ((singularChainsRep k E G).d (n + 1) n).hom x = ((singularChains k).obj E).d (n + 1) n x :=
  (congrArg (fun φ : Rep.of (singularChainsRepresentation k E G (n + 1)) ⟶
    Rep.of (singularChainsRepresentation k E G n) ↦ φ.hom x)
    (singularChainsRep_d k E G n)).trans (singularChainsRepDifferential_hom_apply k E G n x)

private def singularTensorToRep (k : Type u) [CommRing k] (E : TopCat.{u}) (G : Type u)
    [Monoid G] [MulAction G E] [ContinuousConstSMul G E] :
    ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k) ⊗
      (TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)) ⟶
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).obj
      (HomologicalComplex.tensorObj (singularChainsRep k E G) (singularChainsRep k E G)) where
  f n := HomologicalComplex.mapBifunctorDesc fun p q h ↦
    singularTensorIncl k E G p q n h
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q (hpq : p + q = j + 1) ↦ ?_
    let S := (TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)
    let R := singularChainsRep k E G
    let F := forget₂ (Rep.{u} k G) (ModuleCat.{u} k)
    have hdS : (S ⊗ S).d (j + 1) j =
        HomologicalComplex.mapBifunctor.D₁ S S (curriedTensor (ModuleCat k))
          (ComplexShape.down ℕ) (j + 1) j +
        HomologicalComplex.mapBifunctor.D₂ S S (curriedTensor (ModuleCat k))
          (ComplexShape.down ℕ) (j + 1) j :=
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (j + 1) j
    have hdR : (HomologicalComplex.tensorObj R R).d (j + 1) j =
        HomologicalComplex.mapBifunctor.D₁ R R (curriedTensor (Rep k G))
          (ComplexShape.down ℕ) (j + 1) j +
        HomologicalComplex.mapBifunctor.D₂ R R (curriedTensor (Rep k G))
          (ComplexShape.down ℕ) (j + 1) j :=
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (j + 1) j
    rw [Functor.mapHomologicalComplex_obj_d, HomologicalComplex.ι_mapBifunctorDesc_assoc,
      hdS, hdR, F.map_add, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_add]
    congr 1
    · rcases p with _ | p'
      · have hq : q = j + 1 := by omega
        subst hq
        rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp]
        change F.map (ιTensorObj R R 0 (j + 1) (j + 1) hpq) ≫ _ = 0
        rw [← F.map_comp, ChainComplex.ιTensorObj_D₁_zero, F.map_zero]
      · rw [ChainComplex.ιTensorObj_D₁_succ_assoc, HomologicalComplex.ι_mapBifunctorDesc]
        change F.map (ιTensorObj R R (p' + 1) q (j + 1) hpq) ≫ _ = _
        rw [← F.map_comp, ChainComplex.ιTensorObj_D₁_succ, F.map_comp]
        refine ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ ?_
        change (ιTensorObj R R p' q j _).hom ((R.d (p' + 1) p').hom x ⊗ₜ[k] y) =
          (ιTensorObj R R p' q j _).hom ((S.d (p' + 1) p') x ⊗ₜ[k] y)
        exact congrArg (fun u ↦ (ιTensorObj R R p' q j _).hom (u ⊗ₜ[k] y))
          (singularChainsRep_d_hom_apply k E G p' x)
    · rcases q with _ | q'
      · have hp : p = j + 1 := by omega
        subst hp
        rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp]
        change F.map (ιTensorObj R R (j + 1) 0 (j + 1) hpq) ≫ _ = 0
        rw [← F.map_comp, ChainComplex.ιTensorObj_D₂_zero, F.map_zero]
      · rw [ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Category.assoc,
          HomologicalComplex.ι_mapBifunctorDesc]
        change F.map (ιTensorObj R R p (q' + 1) (j + 1) hpq) ≫ _ = _
        rw [← F.map_comp, ChainComplex.ιTensorObj_D₂_succ, F.map_zsmul, F.map_comp]
        congr 1
        refine ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ ?_
        change (ιTensorObj R R p q' j _).hom (x ⊗ₜ[k] (R.d (q' + 1) q').hom y) =
          (ιTensorObj R R p q' j _).hom (x ⊗ₜ[k] (S.d (q' + 1) q') y)
        exact congrArg (fun v ↦ (ιTensorObj R R p q' j _).hom (x ⊗ₜ[k] v))
          (singularChainsRep_d_hom_apply k E G q' y)

private lemma singularChainsRepDiagonal_intertwining (k : Type u) [CommRing k] (E : TopCat.{u})
    (G : Type u) [Monoid G] [MulAction G E] [ContinuousConstSMul G E] (n : ℕ) (g : G) :
    let D_mod := (E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k)
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ singularTensorToRep k E G).f n
    D_mod.hom.comp (((singularChainsRep k E G).X n).ρ g) =
      (((HomologicalComplex.tensorObj (singularChainsRep k E G)
        (singularChainsRep k E G)).X n).ρ g).comp D_mod.hom := by
  intro D_mod
  let tg : E ⟶ E := TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩
  have hρ : ∀ m (v : ((singularChains k).obj E).X m),
      ((singularChainsRep k E G).X m).ρ g v =
        (SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k)).f m v :=
    fun m v ↦ by
      change singularChainsRepresentation k E G m g v = _
      rw [singularChainsRepresentation_apply]
      rfl
  have hnat : (SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k)).f n ≫
      (E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k)
        (λ_ (𝟙_ (ModuleCat.{u} k))).inv).f n =
      (E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k)
        (λ_ (𝟙_ (ModuleCat.{u} k))).inv).f n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k) ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k)).f n :=
    congrArg (fun φ ↦ φ.f n)
      (TopCat.alexanderWhitneyDiagonal_naturality (C := ModuleCat.{u} k) tg
        (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
  have hst :
      (SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k) ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k)).f n ≫
        (singularTensorToRep k E G).f n =
      (singularTensorToRep k E G).f n ≫
        ModuleCat.ofHom (((HomologicalComplex.tensorObj (singularChainsRep k E G)
          (singularChainsRep k E G)).X n).ρ g) := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q (hpq : p + q = n) ↦ ?_
    rw [HomologicalComplex.tensorHom_eq_mapBifunctorMap,
      HomologicalComplex.ι_tensorHom_assoc, singularTensorToRep,
      HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc_assoc]
    refine ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ ?_
    have hcomm := Rep.hom_comm_apply
      (ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) p q n hpq) g
      (x ⊗ₜ[k] y)
    change (ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) p q n hpq).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k)).f p x) ⊗ₜ[k]
          ((SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k)).f q y)) =
      (((HomologicalComplex.tensorObj (singularChainsRep k E G)
        (singularChainsRep k E G)).X n).ρ g)
        ((ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) p q n hpq).hom
          (x ⊗ₜ[k] y))
    rw [← hρ p x, ← hρ q y]
    exact hcomm
  have htot : (SSet.chainComplexMap (TopCat.toSSet.map tg) (ModuleCat.of k k)).f n ≫ D_mod =
      D_mod ≫ ModuleCat.ofHom (((HomologicalComplex.tensorObj (singularChainsRep k E G)
        (singularChainsRep k E G)).X n).ρ g) := by
    dsimp only [D_mod, HomologicalComplex.comp_f]
    rw [← Category.assoc, hnat, Category.assoc, hst, Category.assoc]
  refine LinearMap.ext fun c ↦ ?_
  change D_mod.hom (((singularChainsRep k E G).X n).ρ g c) =
    (((HomologicalComplex.tensorObj (singularChainsRep k E G)
      (singularChainsRep k E G)).X n).ρ g) (D_mod.hom c)
  rw [hρ n c]
  exact ConcreteCategory.congr_hom htot c

/-- **Equivariant singular Alexander–Whitney diagonal**
`singularChainsRep k E G ⟶ tensorObj (singularChainsRep k E G) (singularChainsRep k E G)`. -/
def singularChainsRepDiagonal (k : Type u) [CommRing k] (E : TopCat.{u}) (G : Type u)
    [Monoid G] [MulAction G E] [ContinuousConstSMul G E] :
    singularChainsRep k E G ⟶
      HomologicalComplex.tensorObj (singularChainsRep k E G) (singularChainsRep k E G) where
  f n :=
    Rep.ofHom
      { toLinearMap := ((E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k)
          (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ singularTensorToRep k E G).f n).hom
        isIntertwining' := fun g ↦ singularChainsRepDiagonal_intertwining k E G n g }
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    let φ := E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k)
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ singularTensorToRep k E G
    have hcomm := φ.comm (j + 1) j
    rw [Functor.mapHomologicalComplex_obj_d] at hcomm
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun c ↦ ?_
    have hc := ConcreteCategory.congr_hom hcomm c
    change ((HomologicalComplex.tensorObj (singularChainsRep k E G)
        (singularChainsRep k E G)).d (j + 1) j).hom ((φ.f (j + 1)).hom c) =
      (φ.f j).hom (((singularChainsRep k E G).d (j + 1) j).hom c)
    rw [singularChainsRep_d_hom_apply k E G j c]
    exact hc

variable {k G : Type u} [CommRing k] [Group G]

private lemma singularChainsRepDiagonal_f_zero_comp_aug
    (E : TopCat.{u}) [MulAction G E] [ContinuousConstSMul G E] :
    (singularChainsRepDiagonal k E G).f 0 ≫
        HomologicalComplex.mapBifunctorDesc (fun p q h ↦
          have hp : p = 0 := by have hpq : p + q = 0 := h; omega
          have hq : q = 0 := by have hpq : p + q = 0 := h; omega
          (((singularChainsRep k E G).XIsoOfEq hp).hom ⊗ₘ
            ((singularChainsRep k E G).XIsoOfEq hq).hom) ≫
          (((singularChainsRepAugmentation k E G).f 0 :
              (singularChainsRep k E G).X 0 ⟶ Rep.trivial k G k) ⊗ₘ
            ((singularChainsRepAugmentation k E G).f 0 :
              (singularChainsRep k E G).X 0 ⟶ Rep.trivial k G k)) ≫
          trivialPairing k G) =
      ((singularChainsRepAugmentation k E G).f 0 :
        (singularChainsRep k E G).X 0 ⟶ Rep.trivial k G k) := by
  let aug0 : (singularChainsRep k E G).X 0 ⟶ Rep.trivial k G k :=
    (singularChainsRepAugmentation k E G).f 0
  let augDesc : (HomologicalComplex.tensorObj (singularChainsRep k E G)
      (singularChainsRep k E G)).X 0 ⟶ Rep.trivial k G k :=
    HomologicalComplex.mapBifunctorDesc fun p q h ↦
      have hp : p = 0 := by have hpq : p + q = 0 := h; omega
      have hq : q = 0 := by have hpq : p + q = 0 := h; omega
      (((singularChainsRep k E G).XIsoOfEq hp).hom ⊗ₘ
        ((singularChainsRep k E G).XIsoOfEq hq).hom) ≫
      (aug0 ⊗ₘ aug0) ≫ trivialPairing k G
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    singularChains_linearMap_ext fun σ ↦ ?_
  have h0 := TopCat.ιChainComplex_alexanderWhitneyDiagonal_f (C := ModuleCat.{u} k) E
    (λ_ (𝟙_ (ModuleCat.{u} k))).inv (n := 0) σ
  have hsub0 : SimplexCategory.subinterval (n := 0) 0 0 (by omega) = 𝟙 _ := by
    ext i; fin_cases i; rfl
  rw [Fin.sum_univ_one] at h0
  simp only [Fin.val_zero, Nat.sub_zero, hsub0, op_id, Functor.map_id_apply] at h0
  have h1 := ConcreteCategory.congr_hom h0 (1 : k)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h1
  change augDesc.hom
    (((singularTensorToRep k E G).f 0)
      (((E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k)
        (λ_ (𝟙_ (ModuleCat.{u} k))).inv).f 0) (simplexChain σ 1))) =
    aug0.hom (simplexChain σ 1)
  rw [show ((E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k)
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv).f 0) (simplexChain σ 1) =
      (ιTensorObj ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k))
        ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)) 0 0 0 rfl)
        (simplexChain σ 1 ⊗ₜ[k] simplexChain σ 1) from h1]
  have htr : ((singularTensorToRep k E G).f 0)
      ((ιTensorObj ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k))
        ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)) 0 0 0 rfl)
        (simplexChain σ 1 ⊗ₜ[k] simplexChain σ 1)) =
      (ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) 0 0 0 rfl).hom
        (simplexChain σ 1 ⊗ₜ[k] simplexChain σ 1) := by
    have hcomp : ιTensorObj ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k))
        ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)) 0 0 0 rfl ≫
        (singularTensorToRep k E G).f 0 = singularTensorIncl k E G 0 0 0 rfl := by
      rw [singularTensorToRep, HomologicalComplex.ι_mapBifunctorDesc]
    exact ConcreteCategory.congr_hom hcomp (simplexChain σ 1 ⊗ₜ[k] simplexChain σ 1)
  rw [htr]
  have haug_comp : ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) 0 0 0 rfl ≫
      augDesc = (aug0 ⊗ₘ aug0) ≫ trivialPairing k G := by
    dsimp only [augDesc]
    rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      tensorHom_id, id_whiskerRight]
    exact Category.id_comp _
  have haug := congrArg (fun φ ↦ φ.hom (simplexChain σ 1 ⊗ₜ[k] simplexChain σ 1)) haug_comp
  change (ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) 0 0 0 rfl ≫
      augDesc).hom (simplexChain σ 1 ⊗ₜ[k] simplexChain σ 1) =
    aug0.hom (simplexChain σ 1)
  rw [haug]
  change (trivialPairing k G).hom
      (aug0.hom (simplexChain σ 1) ⊗ₜ[k] aug0.hom (simplexChain σ 1)) =
    aug0.hom (simplexChain σ 1)
  have ha1 : aug0.hom (simplexChain σ 1) = 1 := by
    dsimp only [aug0]
    rw [singularChainsRepAugmentation_f_zero]
    exact (LinearMap.congr_fun (singularAugmentRep_hom_toLinearMap k E G) _).trans
      (singularAugment_simplexChain E σ 1)
  rw [ha1, trivialPairing_apply, mul_one]

private lemma singularCochainComplexIso_cup {E B : TopCat.{u}} {p : E ⟶ B} [MulAction G E]
    [ContinuousConstSMul G E] (hG : IsQuotientCoveringMap p G) (p₁ q₁ n : ℕ) (h : p₁ + q₁ = n)
    (α : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p₁)
    (β : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q₁) :
    TauCeti.ChainComplex.cup k (singularChainsRepDiagonal k E G) (trivialPairing k G)
        p₁ q₁ n h
        (HomologicalComplex.homologyMap (hG.singularCochainComplexIsoLinearYonedaObj k k).hom p₁ α)
        (HomologicalComplex.homologyMap
          (hG.singularCochainComplexIsoLinearYonedaObj k k).hom q₁ β) =
      HomologicalComplex.homologyMap (hG.singularCochainComplexIsoLinearYonedaObj k k).hom n
        (B.singularCup k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom
          p₁ q₁ n h α β) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p₁ α
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q₁ β
  have hcup_π := TopCat.singularCup_homologyπ (C := ModuleCat.{u} k) B k
    (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h a b
  rw [show B.singularCup k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h
        ((B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ p₁ a)
        ((B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ q₁ b) =
      (B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ n
        (TauCeti.ChainComplex.cupCycles k
          (B.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
          (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h a b) from hcup_π,
    ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TauCeti.ChainComplex.cup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  have hia : ((singularChainsRep k E G).linearYonedaObj k (Rep.trivial k G k)).iCycles p₁
      (HomologicalComplex.cyclesMap (hG.singularCochainComplexIsoLinearYonedaObj k k).hom p₁ a) =
      (hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f p₁
        ((B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles p₁ a) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]; rfl
  have hib : ((singularChainsRep k E G).linearYonedaObj k (Rep.trivial k G k)).iCycles q₁
      (HomologicalComplex.cyclesMap (hG.singularCochainComplexIsoLinearYonedaObj k k).hom q₁ b) =
      (hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f q₁
        ((B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles q₁ b) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]; rfl
  have hrhs_i : ((singularChainsRep k E G).linearYonedaObj k (Rep.trivial k G k)).iCycles n
      (HomologicalComplex.cyclesMap (hG.singularCochainComplexIsoLinearYonedaObj k k).hom n
        (TauCeti.ChainComplex.cupCycles k
          (B.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
          (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h a b)) =
      (hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f n
        (TauCeti.ChainComplex.cupCochain k
          (B.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
          (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h
          ((B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles p₁ a)
          ((B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles q₁ b)) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply]
    exact congrArg ((hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f n)
      (TauCeti.ChainComplex.iCycles_cupCycles
        (B.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h a b)
  rw [TauCeti.ChainComplex.iCycles_cupCycles, hia, hib, hrhs_i]
  set φ := (B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles p₁ a
  set ψ := (B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles q₁ b
  let φ' : (singularChainsRep k E G).X p₁ ⟶ Rep.trivial k G k :=
    (hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f p₁ φ
  let ψ' : (singularChainsRep k E G).X q₁ ⟶ Rep.trivial k G k :=
    (hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f q₁ ψ
  let χ : ((singularChains k).obj B).X n ⟶ ModuleCat.of k k :=
    TauCeti.ChainComplex.cupCochain k
      (B.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
      (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h φ ψ
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    singularChains_linearMap_ext fun σ ↦ ?_
  change (TauCeti.ChainComplex.cupCochain k (singularChainsRepDiagonal k E G)
      (trivialPairing k G) p₁ q₁ n h φ' ψ').hom (simplexChain σ 1) =
    ((hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f n χ).hom (simplexChain σ 1)
  rw [hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply k k n χ (simplexChain σ 1),
    singularChains_map_f_simplexChain, TauCeti.ChainComplex.cupCochain_apply]
  have hRHS := ConcreteCategory.congr_hom
    (TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (C := ModuleCat.{u} k) (k := k) B
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h φ ψ
      ((TopCat.toSSet.map p).app _ σ)) (1 : k)
  have htc : (singularTensorToRep k E G).f n ≫
      (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map
        (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) φ' ψ' n) =
      TauCeti.ChainComplex.tensorCochain (C := ModuleCat.{u} k) (λ_ (𝟙_ (ModuleCat.{u} k))).hom
        ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map φ')
        ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map ψ') n := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun r s hrs ↦ ?_
    have hrs' : r + s = n := hrs
    have hmc : (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map
          (ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) r s n hrs) ≫
        (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map
          (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) φ' ψ' n) =
        (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map
          (ιTensorObj (singularChainsRep k E G) (singularChainsRep k E G) r s n hrs ≫
            TauCeti.ChainComplex.tensorCochain (trivialPairing k G) φ' ψ' n) :=
      ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map_comp _ _).symm
    rw [singularTensorToRep, HomologicalComplex.ι_mapBifunctorDesc_assoc, singularTensorIncl]
    refine hmc.trans ?_
    let φm : ((singularChains k).obj E).X p₁ ⟶ 𝟙_ (ModuleCat.{u} k) :=
      (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map φ'
    let ψm : ((singularChains k).obj E).X q₁ ⟶ 𝟙_ (ModuleCat.{u} k) :=
      (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map ψ'
    by_cases hr : r = p₁
    · subst hr
      have hs : s = q₁ := by omega
      subst hs
      rw [TauCeti.ChainComplex.ιTensorObj_tensorCochain]
      have hR := TauCeti.ChainComplex.ιTensorObj_tensorCochain
        (A := (singularChains k).obj E) (B := (singularChains k).obj E)
        (μ := (λ_ (𝟙_ (ModuleCat.{u} k))).hom) φm ψm n hrs'
      exact hR.symm
    · rw [TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ hrs' hr,
        Functor.map_zero]
      have hR := TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left
        (A := (singularChains k).obj E) (B := (singularChains k).obj E)
        (μ := (λ_ (𝟙_ (ModuleCat.{u} k))).hom) φm ψm hrs' hr
      exact hR.symm
  have hLHS : ((singularChainsRepDiagonal k E G).f n ≫
      TauCeti.ChainComplex.tensorCochain (trivialPairing k G) φ' ψ' n).hom
      (simplexChain σ 1) =
      ((TopCat.toSSet.obj E).ιChainComplex σ ≫
        (E.alexanderWhitneyDiagonal (C := ModuleCat.{u} k) (λ_ (𝟙_ (ModuleCat.{u} k))).inv).f n ≫
        TauCeti.ChainComplex.tensorCochain (C := ModuleCat.{u} k) (λ_ (𝟙_ (ModuleCat.{u} k))).hom
          ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map φ')
          ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map ψ') n) (1 : k) := by
    rw [← htc]
    rfl
  have hAW := ConcreteCategory.congr_hom
    (TopCat.ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain (C := ModuleCat.{u} k) E
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom p₁ q₁ n h
      ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map φ')
      ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map ψ') σ) (1 : k)
  rw [hLHS, hAW]
  change ((λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ _ ≫ (λ_ (𝟙_ (ModuleCat.{u} k))).hom) (1 : k) =
    ((TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.map p).app _ σ) ≫ χ) (1 : k)
  dsimp only [χ]
  rw [hRHS]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    smul_eq_mul]
  congr 1
  · have h1 := hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply k k p₁ φ
      (simplexChain ((TopCat.toSSet.obj E).map
        (SimplexCategory.subinterval 0 p₁ (by omega)).op σ) 1)
    change ((hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f p₁ φ).hom
      (simplexChain ((TopCat.toSSet.obj E).map (SimplexCategory.subinterval 0 p₁ (by omega)).op σ)
        1) = _
    rw [h1, singularChains_map_f_simplexChain]
    rfl
  · have h2 := hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply k k q₁ ψ
      (simplexChain ((TopCat.toSSet.obj E).map (SimplexCategory.subinterval p₁ q₁ (by omega)).op σ)
        1)
    change ((hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f q₁ ψ).hom
      (simplexChain ((TopCat.toSSet.obj E).map (SimplexCategory.subinterval p₁ q₁ (by omega)).op σ)
        1) = _
    rw [h2, singularChains_map_f_simplexChain]
    rfl

variable (k G) in
/-- **Singular-to-Group Cohomology Ring Isomorphism for Classifying Spaces**:
for every commutative ring `k` and every group `G`, the degreewise identifications
`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology k G k n` assemble into a canonical
`k`-algebra isomorphism
`(TopCat.of (classifyingSpace G)).SingularCohomologyRing k ≃ₐ[k] CohomologyRing k G`. -/
def classifyingSpaceCohomologyRingEquiv :
    (TopCat.of (classifyingSpace G)).SingularCohomologyRing k ≃ₐ[k]
      groupCohomology.CohomologyRing k G := by
  let BG := TopCat.of (classifyingSpace G)
  let EG := TopCat.of (universalGSpace G)
  let pBG : EG ⟶ BG := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  let hG : IsQuotientCoveringMap pBG G := isQuotientCoveringMap_classifyingSpaceProj G
  have := hG.toContinuousConstSMul
  have := hG.isCancelSMul
  let S (n : ℕ) : Type u :=
    (BG.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n : Type u)
  let A (n : ℕ) : Type u := (groupCohomology (Rep.trivial k G k) n : Type u)
  let e (n : ℕ) : S n ≃ₗ[k] A n :=
    (hG.singularCohomologyIsoGroupCohomology k k n).toLinearEquiv
  let P := singularChainsResolution k EG G
  have he_hom : ∀ (m : ℕ) (x : S m),
      (groupCohomologyIso (Rep.trivial k G k) m P).hom (e m x) =
        HomologicalComplex.homologyMap
          (hG.singularCochainComplexIsoLinearYonedaObj k k).hom m x :=
    fun m x ↦ by
      have h3 : (hG.singularCohomologyIsoGroupCohomology k k m).hom ≫
            (groupCohomologyIso (Rep.trivial k G k) m P).hom =
          HomologicalComplex.homologyMap
            (hG.singularCochainComplexIsoLinearYonedaObj k k).hom m := by
        dsimp only [P]
        rw [hG.singularCohomologyIsoGroupCohomology_hom_eq k k m]
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
      exact ConcreteCategory.congr_hom h3 x
  have hcup : ∀ (p q n : ℕ) (h : p + q = n) (α : S p) (β : S q),
      e n (BG.singularCup k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (λ_ (𝟙_ (ModuleCat.{u} k))).hom
          p q n h α β) =
        groupCohomology.trivialCup k G p q n h (e p α) (e q β) := by
    intro p q n h α β
    apply (ModuleCat.mono_iff_injective (groupCohomologyIso (Rep.trivial k G k) n P).hom).mp
      inferInstance
    rw [← groupCohomologyIso_trivialCup_eq_cup P (singularChainsRepDiagonal k EG G)
      (singularChainsRepDiagonal_f_zero_comp_aug EG) p q n h,
      he_hom p α, he_hom q β, he_hom n]
    exact (singularCochainComplexIso_cup hG p q n h α β).symm
  have hone : e 0 (BG.singularCohomologyOne k) =
      (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k) := by
    apply (ModuleCat.mono_iff_injective (groupCohomologyIso (Rep.trivial k G k) 0 P).hom).mp
      inferInstance
    rw [groupCohomologyIso_zero_unit P, he_hom 0 (BG.singularCohomologyOne k),
      TopCat.singularCohomologyOne_def, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    have hrz : ((P.complex.linearYonedaObj k (Rep.trivial k G k)).iCycles 0)
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).cyclesMk
          (P.π.f 0 : (P.complex.linearYonedaObj k (Rep.trivial k G k)).X 0) 1 (by simp)
          (by
            change P.complex.d 1 0 ≫ (P.π.f 0 : P.complex.X 0 ⟶ Rep.trivial k G k) = 0
            exact P.complex_d_comp_π_f_zero)) = (P.π.f 0 : P.complex.X 0 ⟶ Rep.trivial k G k) :=
      (P.complex.linearYonedaObj k (Rep.trivial k G k)).i_cyclesMk _ 1 (by simp) _
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
      TopCat.iCycles_constSingularCocycle]
    change ((hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f 0)
        ((TopCat.toSSet.obj BG).constCochain (𝟙 (𝟙_ (ModuleCat.{u} k)))) =
      (P.complex.linearYonedaObj k (Rep.trivial k G k)).iCycles 0 _
    rw [hrz]
    let c0 : ((singularChains k).obj BG).X 0 ⟶ ModuleCat.of k k :=
      (TopCat.toSSet.obj BG).constCochain (𝟙 (𝟙_ (ModuleCat.{u} k)))
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      singularChains_linearMap_ext fun σ ↦ ?_
    change ((hG.singularCochainComplexIsoLinearYonedaObj k k).hom.f 0 c0).hom
      (simplexChain σ 1) = (P.π.f 0).hom (simplexChain σ 1)
    rw [hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply k k 0 c0 (simplexChain σ 1),
      singularChains_map_f_simplexChain]
    have hpi : (P.π.f 0).hom (simplexChain σ 1) = singularAugment k EG (simplexChain σ 1) := by
      change ((singularChainsRepAugmentation k EG G).f 0).hom (simplexChain σ 1) = _
      rw [singularChainsRepAugmentation_f_zero]
      exact LinearMap.congr_fun (singularAugmentRep_hom_toLinearMap k EG G) _
    rw [hpi, singularAugment_simplexChain]
    have hc := ConcreteCategory.congr_hom
      (SSet.ιChainComplex_constCochain (TopCat.toSSet.obj BG) (𝟙 (𝟙_ (ModuleCat.{u} k)))
        ((TopCat.toSSet.map pBG).app _ σ)) (1 : k)
    dsimp only [c0]
    exact hc
  let fwdLin : BG.SingularCohomologyRing k →ₗ[k] groupCohomology.CohomologyRing k G :=
    DirectSum.toModule k ℕ (groupCohomology.CohomologyRing k G) fun n ↦
      (DirectSum.lof k ℕ A n).comp (e n).toLinearMap
  let invLin : groupCohomology.CohomologyRing k G →ₗ[k] BG.SingularCohomologyRing k :=
    DirectSum.toModule k ℕ (BG.SingularCohomologyRing k) fun n ↦
      (DirectSum.lof k ℕ S n).comp (e n).symm.toLinearMap
  have hfwd_of : ∀ (n : ℕ) (a : S n), fwdLin (DirectSum.of S n a) = DirectSum.of A n (e n a) :=
    fun n a ↦ by
      change fwdLin (DirectSum.lof k ℕ S n a) = DirectSum.lof k ℕ A n (e n a)
      exact DirectSum.toModule_lof k n a
  have hinv_of : ∀ (n : ℕ) (b : A n),
      invLin (DirectSum.of A n b) = DirectSum.of S n ((e n).symm b) := fun n b ↦ by
    change invLin (DirectSum.lof k ℕ A n b) = DirectSum.lof k ℕ S n ((e n).symm b)
    exact DirectSum.toModule_lof k n b
  let fwdAlg : BG.SingularCohomologyRing k →ₐ[k] groupCohomology.CohomologyRing k G :=
    { toFun := fwdLin
      map_zero' := fwdLin.map_zero
      map_add' := fwdLin.map_add
      map_one' := by
        rw [TopCat.singularCohomologyRing_one, hfwd_of, hone]
        rfl
      map_mul' := fun x y ↦ by
        refine DirectSum.induction_on x (by simp) (fun p a ↦ ?_)
          (fun x₁ x₂ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂])
        refine DirectSum.induction_on y (by simp) (fun q b ↦ ?_)
          (fun y₁ y₂ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂])
        rw [TopCat.singularCohomologyRing_of_mul_of, hfwd_of, hfwd_of, hfwd_of,
          hcup p q (p + q) rfl a b, DirectSum.of_mul_of]
        rfl
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, fwdLin.map_smul,
          TopCat.singularCohomologyRing_one, hfwd_of, hone]
        rfl }
  have hLI : Function.LeftInverse invLin fwdAlg := fun x ↦ by
    refine DirectSum.induction_on x (by simp) (fun n a ↦ ?_)
      (fun x₁ x₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    change invLin (fwdLin (DirectSum.of S n a)) = DirectSum.of S n a
    rw [hfwd_of, hinv_of, LinearEquiv.symm_apply_apply]
  have hRI : Function.RightInverse invLin fwdAlg := fun y ↦ by
    refine DirectSum.induction_on y (by simp) (fun n b ↦ ?_)
      (fun y₁ y₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    change fwdLin (invLin (DirectSum.of A n b)) = DirectSum.of A n b
    rw [hinv_of, hfwd_of, LinearEquiv.apply_symm_apply]
  exact
    { toFun := fwdLin
      invFun := invLin
      left_inv := hLI
      right_inv := hRI
      map_mul' := fwdAlg.map_mul'
      map_add' := fwdLin.map_add
      commutes' := fwdAlg.commutes' }

variable (k G) in
/-- Action of `classifyingSpaceCohomologyRingEquiv` on a homogeneous class `DirectSum.of _ n α`. -/
theorem classifyingSpaceCohomologyRingEquiv_of (n : ℕ)
    (α : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    classifyingSpaceCohomologyRingEquiv k G
        (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace G)).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) m : Type u)) n α) =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n
        ((IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology
          (E := TopCat.of (universalGSpace G))
          (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
          (isQuotientCoveringMap_classifyingSpaceProj G) k k n).hom α) := by
  change (DirectSum.toModule k ℕ (groupCohomology.CohomologyRing k G) fun m ↦
    (DirectSum.lof k ℕ (fun r ↦ (groupCohomology (Rep.trivial k G k) r : Type u)) m).comp
      (IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology
        (E := TopCat.of (universalGSpace G))
        (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
        (isQuotientCoveringMap_classifyingSpaceProj G) k k m).toLinearEquiv.toLinearMap)
    (DirectSum.lof k ℕ (fun m ↦ ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) m : Type u)) n α) = _
  exact DirectSum.toModule_lof k (ι := ℕ) (N := groupCohomology.CohomologyRing k G)
    (M := fun m ↦ ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) m : Type u)) n α

/-- **Naturality of `classifyingSpaceCohomologyRingEquiv`**: for every group homomorphism
`φ : G' →* G`, the ring isomorphism intertwines `TopCat.singularCohomologyRingMap` along
`φ.classifyingSpaceMap` with `groupCohomology.cohomologyRingMap φ`. -/
theorem classifyingSpaceCohomologyRingEquiv_naturality {G' : Type u} [Group G']
    (φ : G' →* G) (x : (TopCat.of (classifyingSpace G)).SingularCohomologyRing k) :
    groupCohomology.cohomologyRingMap (k := k) φ (classifyingSpaceCohomologyRingEquiv k G x) =
      classifyingSpaceCohomologyRingEquiv k G'
        (TopCat.singularCohomologyRingMap k (TopCat.ofHom φ.classifyingSpaceMap) x) := by
  refine DirectSum.induction_on x (by simp) (fun n α ↦ ?_)
    (fun x₁ x₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
  rw [classifyingSpaceCohomologyRingEquiv_of, groupCohomology.cohomologyRingMap_of,
    TopCat.singularCohomologyRingMap_of, classifyingSpaceCohomologyRingEquiv_of]
  congr 1
  exact (ConcreteCategory.congr_hom
    (IsQuotientCoveringMap.singularCohomologyMap_comp_singularCohomologyIsoGroupCohomology_hom
      (E := TopCat.of (universalGSpace G'))
      (p := TopCat.ofHom ⟨classifyingSpaceProj G', continuous_classifyingSpaceProj G'⟩)
      (isQuotientCoveringMap_classifyingSpaceProj G') k k
      (F := TopCat.of (universalGSpace G))
      (q := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
      (isQuotientCoveringMap_classifyingSpaceProj G) (TopCat.ofHom φ.universalGSpaceMap)
      (fun g y ↦ φ.universalGSpaceMap_smul g y) _
      (ConcreteCategory.hom_ext _ _ fun y ↦ φ.classifyingSpaceMap_proj y) n) α).symm

end SingularToGroupRing

/-! ### 2. Graded Field-Coefficient Künneth Theorem & Product-Detection Lemma -/

section FieldKunneth

/-- Canonical Künneth bilinear map
`(CohomologyRing k G) ⊗[k] (CohomologyRing k H) →ₗ[k] CohomologyRing k (G × H)` sending
`α ⊗ₜ β` to `(pr₁)^* α * (pr₂)^* β`. -/
def groupCohomologyKunnethMap (k : Type) [CommRing k] (G H : Type) [Group G] [Group H] :
    (groupCohomology.CohomologyRing k G ⊗[k] groupCohomology.CohomologyRing k H) →ₗ[k]
      groupCohomology.CohomologyRing k (G × H) :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun α β ↦
        groupCohomology.cohomologyRingMap (k := k) (MonoidHom.fst G H) α *
          groupCohomology.cohomologyRingMap (k := k) (MonoidHom.snd G H) β)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))

@[simp]
theorem groupCohomologyKunnethMap_tmul (k : Type) [CommRing k] (G H : Type) [Group G] [Group H]
    (α : groupCohomology.CohomologyRing k G) (β : groupCohomology.CohomologyRing k H) :
    groupCohomologyKunnethMap k G H (α ⊗ₜ[k] β) =
      groupCohomology.cohomologyRingMap (k := k) (MonoidHom.fst G H) α *
        groupCohomology.cohomologyRingMap (k := k) (MonoidHom.snd G H) β := by
  simp [groupCohomologyKunnethMap]

/-- **Naturality of `groupCohomologyKunnethMap`**: for group homomorphisms `φ₁ : H₁ →* G₁` and
`φ₂ : H₂ →* G₂`, pulling back along `φ₁.prodMap φ₂` corresponds to `φ₁^* ⊗ φ₂^*`. -/
theorem groupCohomologyKunnethMap_naturality (k : Type) [CommRing k]
    {G₁ G₂ H₁ H₂ : Type} [Group G₁] [Group G₂] [Group H₁] [Group H₂]
    (φ₁ : H₁ →* G₁) (φ₂ : H₂ →* G₂)
    (z : groupCohomology.CohomologyRing k G₁ ⊗[k] groupCohomology.CohomologyRing k G₂) :
    groupCohomology.cohomologyRingMap (k := k) (φ₁.prodMap φ₂)
        (groupCohomologyKunnethMap k G₁ G₂ z) =
      groupCohomologyKunnethMap k H₁ H₂
        (TensorProduct.map
          (groupCohomology.cohomologyRingMap (k := k) φ₁).toLinearMap
          (groupCohomology.cohomologyRingMap (k := k) φ₂).toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | tmul α β =>
    simp only [groupCohomologyKunnethMap_tmul, map_mul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply]
    congr 1
    · rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
        ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      rfl
    · rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
        ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      rfl
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable {k : Type} [Field k]

/-- For every finite group `G` and every field `k`, the degree-`p` singular homology of
`classifyingSpace G` with coefficients in `k` is finite-dimensional over `k`. -/
theorem finite_classifyingSpace_singularHomology_of_finite (G : Type) [Group G] [Finite G]
    (p : ℕ) :
    Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{0} k) p).obj (ModuleCat.of k k)).obj
        (TopCat.of (classifyingSpace G))) := by
  let _ : Fintype G := Fintype.ofFinite G
  let iso := TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology k G p
  change Module.Finite k
    (((singularChains k).obj (TopCat.of (classifyingSpace G))).homology p)
  let C := groupHomology.inhomogeneousChains (Rep.trivial k G k)
  have : Module.Finite k (C.X p) :=
    inferInstanceAs (Module.Finite k ((Fin p → G) →₀ k))
  have : Module.Finite k (C.cycles p) :=
    Module.Finite.of_injective (C.iCycles p).hom
      ((ModuleCat.mono_iff_injective (C.iCycles p)).mp inferInstance)
  have : Module.Finite k (groupHomology (Rep.trivial k G k) p) :=
    Module.Finite.of_surjective (C.homologyπ p).hom
      ((ModuleCat.epi_iff_surjective (C.homologyπ p)).mp inferInstance)
  exact Module.Finite.equiv iso.toLinearEquiv.symm

variable (k) in
/-- **Graded Field-Coefficient Künneth Isomorphism for Group Cohomology**:
over any field `k`, if `G` is finite and `H` is an arbitrary group, `groupCohomologyKunnethMap` is
a `k`-linear isomorphism
`(CohomologyRing k G) ⊗[k] (CohomologyRing k H) ≃ₗ[k] CohomologyRing k (G × H)`. -/
def groupCohomologyKunnethEquiv (G H : Type) [Group G] [Finite G] [Group H] :
    (groupCohomology.CohomologyRing k G ⊗[k] groupCohomology.CohomologyRing k H) ≃ₗ[k]
      groupCohomology.CohomologyRing k (G × H) := by
  classical
  let BG := TopCat.of (classifyingSpace G)
  let BH := TopCat.of (classifyingSpace H)
  let U0 : ModuleCat.{0} k := 𝟙_ (ModuleCat.{0} k)
  let MG (p : ℕ) : ModuleCat.{0} k := BG.singularCohomology U0 k U0 p
  let MH (q : ℕ) : ModuleCat.{0} k := BH.singularCohomology U0 k U0 q
  let toProd : TopCat.of (classifyingSpace G × classifyingSpace H) ⟶ (BG ⊗ BH) :=
    CartesianMonoidalCategory.lift (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)
  let fromProd : (BG ⊗ BH) ⟶ TopCat.of (classifyingSpace G × classifyingSpace H) :=
    TopCat.ofHom ((CartesianMonoidalCategory.fst BG BH).hom.prodMk
      (CartesianMonoidalCategory.snd BG BH).hom)
  have htf : toProd ≫ fromProd = 𝟙 _ := by
    ext ⟨x, y⟩
    · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst
        (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)) (x, y)
    · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd
        (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)) (x, y)
  have hft : fromProd ≫ toProd = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]; ext z; rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]; ext z; rfl
  let prodTopAlgEquiv : (BG ⊗ BH).SingularCohomologyRing k ≃ₐ[k]
      (TopCat.of (classifyingSpace G × classifyingSpace H)).SingularCohomologyRing k :=
    AlgEquiv.ofAlgHom (TopCat.singularCohomologyRingMap k toProd)
      (TopCat.singularCohomologyRingMap k fromProd)
      (by rw [← TopCat.singularCohomologyRingMap_comp, htf, TopCat.singularCohomologyRingMap_id])
      (by rw [← TopCat.singularCohomologyRingMap_comp, hft, TopCat.singularCohomologyRingMap_id])
  let prodWhe := isWeakHomotopyEquivalence_classifyingSpaceProdMap G H
  let totalTopEquiv : (BG ⊗ BH).SingularCohomologyRing k ≃ₐ[k]
      (TopCat.of (classifyingSpace (G × H))).SingularCohomologyRing k :=
    prodTopAlgEquiv.trans (prodWhe.singularCohomologyRingFieldEquiv k)
  let totalEquiv : (BG ⊗ BH).SingularCohomologyRing k ≃ₐ[k]
      groupCohomology.CohomologyRing k (G × H) :=
    totalTopEquiv.trans (classifyingSpaceCohomologyRingEquiv k (G × H))
  let eG := classifyingSpaceCohomologyRingEquiv k G
  let eH := classifyingSpaceCohomologyRingEquiv k H
  have : ∀ p, Projective (((singularHomologyFunctor (ModuleCat.{0} k) p).obj U0).obj BG) :=
    fun _ ↦ ModuleCat.projective_of_categoryTheory_projective _
  let chainIso (n : ℕ) :
      ((BG ⊗ BH).singularCohomology (U0 ⊗ U0 : ModuleCat.{0} k) k U0 n : Type) ≃ₗ[k]
        ((BG ⊗ BH).singularCohomology U0 k U0 n : Type) :=
    ((BG ⊗ BH).singularCohomologyChainCoefficientIso k U0 (λ_ U0).symm n).toLinearEquiv
  let kunnethEquiv (n : ℕ) :
      (GradedObject.Monoidal.tensorObj (C := ModuleCat.{0} k) MG MH n : Type) ≃ₗ[k]
        ((BG ⊗ BH).singularCohomology U0 k U0 n : Type) :=
    (TopCat.singularCohomologyKunnethIso BG BH n
      (fun p _ ↦ finite_classifyingSpace_singularHomology_of_finite G p)).toLinearEquiv.trans
      (chainIso n)
  have hcomp_tmul : ∀ (p q : ℕ) (a : MG p) (b : MH q),
      groupCohomologyKunnethMap k G H
        (eG (DirectSum.of (fun m ↦ (MG m : Type)) p a) ⊗ₜ[k]
          eH (DirectSum.of (fun m ↦ (MH m : Type)) q b)) =
      totalEquiv (DirectSum.of (fun m ↦ ((BG ⊗ BH).singularCohomology U0 k U0 m : Type)) (p + q)
        (kunnethEquiv (p + q) (GradedObject.Monoidal.ιTensorObj MG MH p q (p + q) rfl
          (a ⊗ₜ[k] b)))) := by
    intro p q a b
    rw [groupCohomologyKunnethMap_tmul,
      classifyingSpaceCohomologyRingEquiv_naturality (MonoidHom.fst G H),
      classifyingSpaceCohomologyRingEquiv_naturality (MonoidHom.snd G H),
      ← map_mul (classifyingSpaceCohomologyRingEquiv k (G × H))]
    have hkun : DirectSum.of (fun m ↦ ((BG ⊗ BH).singularCohomology U0 k U0 m : Type)) (p + q)
        (kunnethEquiv (p + q) (GradedObject.Monoidal.ιTensorObj MG MH p q (p + q) rfl
          (a ⊗ₜ[k] b))) =
        TopCat.singularCohomologyRingMap k (CartesianMonoidalCategory.fst BG BH)
          (DirectSum.of (fun m ↦ (MG m : Type)) p a) *
        TopCat.singularCohomologyRingMap k (CartesianMonoidalCategory.snd BG BH)
          (DirectSum.of (fun m ↦ (MH m : Type)) q b) := by
      dsimp only [MG, MH, U0]
      change DirectSum.of (fun m ↦ ((BG ⊗ BH).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) m : Type)) (p + q) _ =
        TopCat.singularCohomologyRingMap k (CartesianMonoidalCategory.fst BG BH)
          (DirectSum.of (fun m ↦ (BG.singularCohomology (ModuleCat.of k k) k
            (ModuleCat.of k k) m : Type)) p a) *
        TopCat.singularCohomologyRingMap k (CartesianMonoidalCategory.snd BG BH)
          (DirectSum.of (fun m ↦ (BH.singularCohomology (ModuleCat.of k k) k
            (ModuleCat.of k k) m : Type)) q b)
      rw [TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRingMap_of,
        TopCat.singularCohomologyRing_of_mul_of]
      congr 1
      have h1 : (TopCat.singularCohomologyKunnethIso BG BH (p + q)
          (fun r _ ↦ finite_classifyingSpace_singularHomology_of_finite G r)).toLinearEquiv
            (GradedObject.Monoidal.ιTensorObj MG MH p q (p + q) rfl (a ⊗ₜ[k] b)) =
          TauCeti.singularCross k BG BH (λ_ U0).hom p q (p + q) rfl a b := by
        change (TopCat.singularCohomologyKunnethIso BG BH (p + q) _).hom _ = _
        rw [TopCat.singularCohomologyKunnethIso_hom]
        exact TopCat.singularCohomologyKunneth_ιTensorObj_tmul BG BH (λ_ U0).hom p q (p + q) rfl a b
      dsimp only [kunnethEquiv, LinearEquiv.trans_apply]
      rw [h1]
      change ((BG ⊗ BH).singularCohomologyChainCoefficientIso k U0 (λ_ U0).symm (p + q)).hom
          (TauCeti.singularCross k BG BH (λ_ U0).hom p q (p + q) rfl a b) = _
      rw [TopCat.singularCohomologyChainCoefficientIso_hom, Iso.symm_hom]
      exact (TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross k BG BH
        (λ_ U0).inv (λ_ U0).hom p q (p + q) rfl a b).symm
    rw [hkun, map_mul]
    dsimp only [totalEquiv, AlgEquiv.trans_apply]
    rw [← map_mul (classifyingSpaceCohomologyRingEquiv k (G × H))]
    congr 1
    have htotal : ∀ w : (BG ⊗ BH).SingularCohomologyRing k,
        totalTopEquiv w = TopCat.singularCohomologyRingMap k
          (TopCat.ofHom (classifyingSpaceProdMap G H) ≫ toProd) w := fun w ↦ by
      change (prodWhe.singularCohomologyRingFieldEquiv k)
        (TopCat.singularCohomologyRingMap k toProd w) = _
      rw [prodWhe.singularCohomologyRingFieldEquiv_apply, TopCat.singularCohomologyRingMap_comp]
      rfl
    have hfst_eq : TopCat.ofHom (MonoidHom.fst G H).classifyingSpaceMap =
        (TopCat.ofHom (classifyingSpaceProdMap G H) ≫ toProd) ≫
          CartesianMonoidalCategory.fst BG BH := by
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← TopCat.ofHom_comp]
      congr 1; ext x
      exact (congrArg Prod.fst (classifyingSpaceProdMap_apply G H x)).symm
    have hsnd_eq : TopCat.ofHom (MonoidHom.snd G H).classifyingSpaceMap =
        (TopCat.ofHom (classifyingSpaceProdMap G H) ≫ toProd) ≫
          CartesianMonoidalCategory.snd BG BH := by
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← TopCat.ofHom_comp]
      congr 1; ext x
      exact (congrArg Prod.snd (classifyingSpaceProdMap_apply G H x)).symm
    rw [htotal, map_mul, ← AlgHom.comp_apply, ← TopCat.singularCohomologyRingMap_comp, ← hfst_eq,
      ← AlgHom.comp_apply, ← TopCat.singularCohomologyRingMap_comp, ← hsnd_eq]
  let toTensor (n : ℕ) :
      (GradedObject.Monoidal.tensorObj (C := ModuleCat.{0} k) MG MH n : Type) →ₗ[k]
        (BG.SingularCohomologyRing k ⊗[k] BH.SingularCohomologyRing k) :=
    (GradedObject.Monoidal.tensorObjDesc (fun p q _ ↦
      ModuleCat.ofHom (TensorProduct.map
        (DirectSum.lof k ℕ (fun m ↦ (MG m : Type)) p)
        (DirectSum.lof k ℕ (fun m ↦ (MH m : Type)) q)))).hom
  let invTop : (BG ⊗ BH).SingularCohomologyRing k →ₗ[k]
      (BG.SingularCohomologyRing k ⊗[k] BH.SingularCohomologyRing k) :=
    DirectSum.toModule k ℕ _ fun n ↦ (toTensor n).comp (kunnethEquiv n).symm.toLinearMap
  let invLin : groupCohomology.CohomologyRing k (G × H) →ₗ[k]
      (groupCohomology.CohomologyRing k G ⊗[k] groupCohomology.CohomologyRing k H) :=
    (TensorProduct.map eG.toLinearMap eH.toLinearMap).comp (invTop.comp totalEquiv.symm.toLinearMap)
  have hLI : Function.LeftInverse invLin (groupCohomologyKunnethMap k G H) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul α β =>
      obtain ⟨x, rfl⟩ := eG.surjective α
      obtain ⟨y, rfl⟩ := eH.surjective β
      refine DirectSum.induction_on x (by simp) (fun p a ↦ ?_)
        (fun x₁ x₂ h₁ h₂ ↦ by simp only [map_add, TensorProduct.add_tmul, h₁, h₂])
      refine DirectSum.induction_on y (by simp) (fun q b ↦ ?_)
        (fun y₁ y₂ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
      have hct : groupCohomologyKunnethMap k G H
          (eG (DirectSum.of (fun m ↦ (MG m : Type)) p a) ⊗ₜ[k]
            eH (DirectSum.of (fun m ↦ (MH m : Type)) q b)) =
          totalEquiv (DirectSum.of (fun m ↦ ((BG ⊗ BH).singularCohomology U0 k U0 m : Type))
            (p + q) (kunnethEquiv (p + q) (GradedObject.Monoidal.ιTensorObj MG MH p q (p + q) rfl
              (a ⊗ₜ[k] b)))) := hcomp_tmul p q a b
      change invLin (groupCohomologyKunnethMap k G H
        (eG (DirectSum.of (fun m ↦ (MG m : Type)) p a) ⊗ₜ[k]
          eH (DirectSum.of (fun m ↦ (MH m : Type)) q b))) = _
      rw [hct]
      dsimp only [invLin, LinearMap.comp_apply]
      rw [AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
      change TensorProduct.map eG.toLinearMap eH.toLinearMap
        (invTop (DirectSum.lof k ℕ _ (p + q) _)) = _
      rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      have hι : toTensor (p + q)
          (GradedObject.Monoidal.ιTensorObj MG MH p q (p + q) rfl (a ⊗ₜ[k] b)) =
          DirectSum.of (fun m ↦ (MG m : Type)) p a ⊗ₜ[k]
            DirectSum.of (fun m ↦ (MH m : Type)) q b := by
        dsimp only [toTensor]
        rw [← ConcreteCategory.comp_apply, GradedObject.Monoidal.ι_tensorObjDesc]
        exact TensorProduct.map_tmul _ _ a b
      rw [hι, TensorProduct.map_tmul]
      rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hRI : Function.RightInverse invLin (groupCohomologyKunnethMap k G H) := fun w ↦ by
    obtain ⟨u, rfl⟩ := totalEquiv.surjective w
    refine DirectSum.induction_on u (by simp) (fun n c ↦ ?_)
      (fun u₁ u₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    obtain ⟨t, rfl⟩ := (kunnethEquiv n).surjective c
    have hcomp_t : ∀ t' : (GradedObject.Monoidal.tensorObj (C := ModuleCat.{0} k) MG MH n : Type),
        groupCohomologyKunnethMap k G H
          (TensorProduct.map eG.toLinearMap eH.toLinearMap (toTensor n t')) =
        totalEquiv (DirectSum.of (fun m ↦ ((BG ⊗ BH).singularCohomology U0 k U0 m : Type)) n
          (kunnethEquiv n t')) := by
      let L₁ : (GradedObject.Monoidal.tensorObj (C := ModuleCat.{0} k) MG MH n : Type) →ₗ[k]
          groupCohomology.CohomologyRing k (G × H) :=
        (groupCohomologyKunnethMap k G H).comp
          ((TensorProduct.map eG.toLinearMap eH.toLinearMap).comp (toTensor n))
      let L₂ : (GradedObject.Monoidal.tensorObj (C := ModuleCat.{0} k) MG MH n : Type) →ₗ[k]
          groupCohomology.CohomologyRing k (G × H) :=
        totalEquiv.toLinearMap.comp
          ((DirectSum.lof k ℕ (fun m ↦ ((BG ⊗ BH).singularCohomology U0 k U0 m : Type)) n).comp
            (kunnethEquiv n).toLinearMap)
      have heq : ModuleCat.ofHom L₁ = ModuleCat.ofHom L₂ := by
        refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
        subst hpq
        refine ModuleCat.hom_ext <| TensorProduct.ext' fun a b ↦ ?_
        change groupCohomologyKunnethMap k G H
          (TensorProduct.map eG.toLinearMap eH.toLinearMap
            (toTensor (p + q) (GradedObject.Monoidal.ιTensorObj MG MH p q (p + q) rfl
              (a ⊗ₜ[k] b)))) = _
        have hι : toTensor (p + q)
            (GradedObject.Monoidal.ιTensorObj MG MH p q (p + q) rfl (a ⊗ₜ[k] b)) =
            DirectSum.of (fun m ↦ (MG m : Type)) p a ⊗ₜ[k]
              DirectSum.of (fun m ↦ (MH m : Type)) q b := by
          dsimp only [toTensor]
          rw [← ConcreteCategory.comp_apply, GradedObject.Monoidal.ι_tensorObjDesc]
          exact TensorProduct.map_tmul _ _ a b
        rw [hι, TensorProduct.map_tmul]
        exact hcomp_tmul p q a b
      exact fun t' ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom heq) t'
    dsimp only [invLin, LinearMap.comp_apply]
    rw [AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
    change groupCohomologyKunnethMap k G H
      (TensorProduct.map eG.toLinearMap eH.toLinearMap
        (invTop (DirectSum.lof k ℕ _ n (kunnethEquiv n t)))) = _
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact hcomp_t t
  exact LinearEquiv.ofBijective (groupCohomologyKunnethMap k G H) ⟨hLI.injective, hRI.surjective⟩

@[simp]
theorem groupCohomologyKunnethEquiv_apply (G H : Type) [Group G] [Finite G] [Group H]
    (z : groupCohomology.CohomologyRing k G ⊗[k] groupCohomology.CohomologyRing k H) :
    groupCohomologyKunnethEquiv k G H z = groupCohomologyKunnethMap k G H z := by
  unfold groupCohomologyKunnethEquiv
  rfl

/-- **Künneth Product-Detection Lemma**: over any field `k`, if `φ₁ : H₁ →* G₁` and
`φ₂ : H₂ →* G₂` induce injective restriction maps on `CohomologyRing k` (with `G₁, H₁` finite),
then `φ₁.prodMap φ₂ : H₁ × H₂ →* G₁ × G₂` induces an injective restriction map on
`CohomologyRing k`. -/
theorem groupCohomologyKunneth_injective_prodMap
    {G₁ G₂ H₁ H₂ : Type} [Group G₁] [Finite G₁] [Group G₂] [Group H₁] [Finite H₁] [Group H₂]
    (φ₁ : H₁ →* G₁) (φ₂ : H₂ →* G₂)
    (h₁ : Function.Injective (groupCohomology.cohomologyRingMap (k := k) φ₁))
    (h₂ : Function.Injective (groupCohomology.cohomologyRingMap (k := k) φ₂)) :
    Function.Injective (groupCohomology.cohomologyRingMap (k := k) (φ₁.prodMap φ₂)) := by
  let eG := groupCohomologyKunnethEquiv k G₁ G₂
  let eH := groupCohomologyKunnethEquiv k H₁ H₂
  have hmap_inj : Function.Injective
      (TensorProduct.map
        (groupCohomology.cohomologyRingMap (k := k) φ₁).toLinearMap
        (groupCohomology.cohomologyRingMap (k := k) φ₂).toLinearMap) := by
    have hcomp : TensorProduct.map
          (groupCohomology.cohomologyRingMap (k := k) φ₁).toLinearMap
          (groupCohomology.cohomologyRingMap (k := k) φ₂).toLinearMap =
        LinearMap.rTensor _ (groupCohomology.cohomologyRingMap (k := k) φ₁).toLinearMap ∘ₗ
          LinearMap.lTensor _ (groupCohomology.cohomologyRingMap (k := k) φ₂).toLinearMap := by
      ext a b; rfl
    rw [hcomp]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ h₁).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ h₂)
  intro x y hxy
  obtain ⟨u, rfl⟩ := eG.surjective x
  obtain ⟨v, rfl⟩ := eG.surjective y
  have hu : groupCohomology.cohomologyRingMap (k := k) (φ₁.prodMap φ₂) (eG u) =
      eH (TensorProduct.map
        (groupCohomology.cohomologyRingMap (k := k) φ₁).toLinearMap
        (groupCohomology.cohomologyRingMap (k := k) φ₂).toLinearMap u) := by
    simpa only [eG, eH, groupCohomologyKunnethEquiv_apply] using
      groupCohomologyKunnethMap_naturality k φ₁ φ₂ u
  have hv : groupCohomology.cohomologyRingMap (k := k) (φ₁.prodMap φ₂) (eG v) =
      eH (TensorProduct.map
        (groupCohomology.cohomologyRingMap (k := k) φ₁).toLinearMap
        (groupCohomology.cohomologyRingMap (k := k) φ₂).toLinearMap v) := by
    simpa only [eG, eH, groupCohomologyKunnethEquiv_apply] using
      groupCohomologyKunnethMap_naturality k φ₁ φ₂ v
  rw [hu, hv] at hxy
  exact congrArg eG (hmap_inj (eH.injective hxy))

/-- **Iterated `Fin m`-Fold Künneth Product-Detection Lemma**: if each factor homomorphism
`φ i : H i →* G i` between finite groups induces an injective map on `CohomologyRing k`, then the
product homomorphism `Pi.map φ : (∀ i, H i) →* (∀ i, G i)` induces an injective map on
`CohomologyRing k`. -/
theorem groupCohomologyKunneth_injective_piMap :
    ∀ {m : ℕ} {G H : Fin m → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
      [∀ i, Group (H i)] [∀ i, Finite (H i)]
      (φ : ∀ i, H i →* G i),
      (∀ i, Function.Injective (groupCohomology.cohomologyRingMap (k := k) (φ i))) →
      Function.Injective (groupCohomology.cohomologyRingMap (k := k)
        (MonoidHom.pi fun i ↦ (φ i).comp (Pi.evalMonoidHom H i)))
  | 0, G, H, _, _, _, _, φ, _ => fun x y hxy ↦ by
    let e : (∀ i : Fin 0, G i) ≃* (∀ i : Fin 0, H i) :=
      { toFun := fun _ i ↦ Fin.elim0 i
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
        map_mul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
    have hcomp :
        Function.LeftInverse
          (groupCohomology.cohomologyRingMap (k := k) e.toMonoidHom)
          (groupCohomology.cohomologyRingMap (k := k)
            (MonoidHom.pi fun i : Fin 0 ↦ (φ i).comp (Pi.evalMonoidHom H i))) := fun z ↦ by
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hid : (MonoidHom.pi fun i : Fin 0 ↦ (φ i).comp (Pi.evalMonoidHom H i)).comp
          e.toMonoidHom = MonoidHom.id _ := by
        ext a i; exact Fin.elim0 i
      rw [hid, groupCohomology.cohomologyRingMap_id]; rfl
    exact hcomp.injective hxy
  | m + 1, G, H, _, _, _, _, φ, hφ => by
    let eG : (∀ i : Fin (m + 1), G i) ≃* G 0 × (∀ j : Fin m, G j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        map_mul' := fun _ _ ↦ rfl }
    let eH : (∀ i : Fin (m + 1), H i) ≃* H 0 × (∀ j : Fin m, H j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        map_mul' := fun _ _ ↦ rfl }
    let ψtail : (∀ j : Fin m, H j.succ) →* (∀ j : Fin m, G j.succ) :=
      MonoidHom.pi fun j ↦ (φ j.succ).comp (Pi.evalMonoidHom (fun l ↦ H l.succ) j)
    have htail : Function.Injective (groupCohomology.cohomologyRingMap (k := k) ψtail) :=
      groupCohomologyKunneth_injective_piMap (fun j ↦ φ j.succ) (fun j ↦ hφ j.succ)
    have hprod : Function.Injective
        (groupCohomology.cohomologyRingMap (k := k) ((φ 0).prodMap ψtail)) :=
      groupCohomologyKunneth_injective_prodMap (φ 0) ψtail (hφ 0) htail
    have hfac : (MonoidHom.pi fun i ↦ (φ i).comp (Pi.evalMonoidHom H i)) =
        eG.symm.toMonoidHom.comp (((φ 0).prodMap ψtail).comp eH.toMonoidHom) := by
      ext f i
      cases i using Fin.cases <;> rfl
    rw [hfac, groupCohomology.cohomologyRingMap_comp, groupCohomology.cohomologyRingMap_comp]
    have heH_inj : Function.Injective
        (groupCohomology.cohomologyRingMap (k := k) eH.toMonoidHom) := by
      refine Function.LeftInverse.injective (g := groupCohomology.cohomologyRingMap (k := k)
        eH.symm.toMonoidHom) fun z ↦ ?_
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hid : eH.toMonoidHom.comp eH.symm.toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext fun x ↦ eH.apply_symm_apply x
      rw [hid, groupCohomology.cohomologyRingMap_id]; rfl
    have heG_inj : Function.Injective
        (groupCohomology.cohomologyRingMap (k := k) eG.symm.toMonoidHom) := by
      refine Function.LeftInverse.injective (g := groupCohomology.cohomologyRingMap (k := k)
        eG.toMonoidHom) fun z ↦ ?_
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hid : eG.symm.toMonoidHom.comp eG.toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext fun x ↦ eG.symm_apply_apply x
      rw [hid, groupCohomology.cohomologyRingMap_id]; rfl
    exact heH_inj.comp (hprod.comp heG_inj)

end FieldKunneth

end PaperLib.Algebra.KTheory.QuillenFiniteField
