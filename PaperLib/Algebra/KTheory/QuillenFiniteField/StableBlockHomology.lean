/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.BlockDirectSum
import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion

/-!
# Stable Block Sums, Künneth Additivity, and Scalar Restriction on `H_*(GL_∞)`

This module develops the homological properties of inner conjugation, diagonal maps, iterated
stable block direct sums `diagBlockGL`, and finite-extension scalar restriction `restrictScalarsGL`
needed for Quillen's characteristic-`p` stable homology vanishing theorem:

* `groupHomology_map_conj_eq_id` and `groupHomology_map_eq_of_conj`: inner conjugation acts as the
  identity on group homology with trivial coefficients, so conjugate homomorphisms induce equal
  maps on homology.
* `groupHomology_map_diag_eq_inl_add_inr`: over a commutative semisimple ring `k`, if `H_j(G; k)`
  vanishes for all `1 ≤ j < n`, then the diagonal `Δ : G →* G × G` satisfies
  `Δ_* = (inl)_* + (inr)_*` on `H_n(G; k)`.
* `diagBlockGL` and `groupHomology_map_diagBlockGL`: the `d`-fold iterated stable block direct sum
  on `GL_∞(F)` acts as multiplication by `(d : k)` on `H_n(GL_∞(F); k)` whenever `H_j(GL_∞(F); k)`
  vanishes for `1 ≤ j < n`.
* `exists_permGL_conj_of_block_embed`, `exists_diagBlockGL_embed`, `restrictScalarsGL`, and
  `restrictScalarsGL_map_apply`: matrix-level block conjugation showing that restriction of scalars
  along a degree-`d` field extension `F ↪ K` is conjugate in `GL_∞(F)` to `diagBlockGL F d`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) 96 (1972), 552–586, Section 11.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapter III.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology MonoidalCategory Representation
open TauCeti
open PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.StableBlockHomology

/-! ## 1. Inner Conjugation and Künneth Additivity on Group Homology -/

section ConjugationAndKunneth

private def trivResHom {k G H : Type} [CommRing k] [Group G] [Group H] (f : G →* H) :
    Rep.trivial k G k ⟶ Rep.res f (Rep.trivial k H k) :=
  𝟙 (Rep.trivial k G k)

private lemma groupHomology_map_congr_triv {k G H : Type} [CommRing k] [Group G] [Group H]
    {f₁ f₂ : G →* H} (h : f₁ = f₂) (n : ℕ) :
    groupHomology.map f₁ (trivResHom (k := k) f₁) n =
      groupHomology.map f₂ (trivResHom (k := k) f₂) n :=
  groupHomology.map_congr h (LinearMap.ext fun _ ↦ rfl) n

private lemma groupHomology_map_comp_triv {k G H L : Type} [CommRing k] [Group G] [Group H]
    [Group L] (f : G →* H) (g : H →* L) (n : ℕ) :
    groupHomology.map f (trivResHom (k := k) f) n ≫
        groupHomology.map g (trivResHom (k := k) g) n =
      groupHomology.map (g.comp f) (trivResHom (k := k) (g.comp f)) n :=
  (groupHomology.map_comp f g (trivResHom (k := k) f) (trivResHom (k := k) g) n).symm.trans
    (groupHomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) n)

/-- Inner conjugation `x ↦ g * x * g⁻¹` acts as the identity on group homology with trivial
coefficients. -/
theorem groupHomology_map_conj_eq_id {k G : Type} [CommRing k] [Group G] (g : G) (n : ℕ) :
    groupHomology.map (MulAut.conj g).toMonoidHom
        (A := Rep.trivial k G k) (B := Rep.trivial k G k) (𝟙 (Rep.trivial k G k)) n =
      𝟙 (groupHomology (Rep.trivial k G k) n) := by
  let P := Rep.barResolution k G
  let A := Rep.trivial k G k
  let φ : A ⟶ Rep.res (MulAut.conj g).toMonoidHom A := 𝟙 A
  let α : P.complex ⟶
      ((Rep.resFunctor (MulAut.conj g).toMonoidHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex :=
    { f := fun i ↦ Rep.ofHom
        { toLinearMap := (P.complex.X i).ρ g
          isIntertwining' := fun x ↦ LinearMap.ext fun v ↦ by
            let v' : ↑(P.complex.X i) := v
            change (P.complex.X i).ρ g ((P.complex.X i).ρ x v') =
              (P.complex.X i).ρ (g * x * g⁻¹) ((P.complex.X i).ρ g v')
            rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
              inv_mul_cancel_right] }
      comm' := fun i j _ ↦ by
        ext v
        exact Rep.hom_comm_apply (P.complex.d i j) g v }
  have hα0 : α.f 0 ≫ (Rep.resFunctor (MulAut.conj g).toMonoidHom).map (P.π.f 0) = P.π.f 0 := by
    ext v
    exact Rep.hom_comm_apply (P.π.f 0) g v
  have hnat := (MulAut.conj g).toMonoidHom.groupHomologyIso_hom_naturality φ P P α hα0 n
  have hchain : (MulAut.conj g).toMonoidHom.coinvariantsTensorChainMap φ α = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦
      Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun r v ↦ ?_)
    change (((MulAut.conj g).toMonoidHom.coinvariantsTensorChainMap φ α).f i).hom
        (Rep.coinvariantsTensorMk A (P.complex.X i) r v) =
      Rep.coinvariantsTensorMk A (P.complex.X i) r v
    rw [MonoidHom.coinvariantsTensorChainMap_f_mk]
    change Coinvariants.mk _ (r ⊗ₜ[k] (P.complex.X i).ρ g v) = Coinvariants.mk _ (r ⊗ₜ[k] v)
    exact Coinvariants.mk_self_apply _ g (r ⊗ₜ[k] v)
  rw [hchain, HomologicalComplex.homologyMap_id, Category.comp_id] at hnat
  exact (cancel_mono (groupHomologyIso A n P).hom).1 (hnat.trans (Category.id_comp _).symm)

/-- Two group homomorphisms that are conjugate in the target induce the same map on group homology
with trivial coefficients. -/
theorem groupHomology_map_eq_of_conj {k G H : Type} [CommRing k] [Group G] [Group H]
    {f₁ f₂ : G →* H} (h : H) (hconj : ∀ x : G, h * f₁ x * h⁻¹ = f₂ x) (n : ℕ) :
    groupHomology.map f₁ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n =
      groupHomology.map f₂ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n := by
  have hcomp : ((MulAut.conj h).toMonoidHom).comp f₁ = f₂ := MonoidHom.ext hconj
  have hcid : groupHomology.map (MulAut.conj h).toMonoidHom
      (trivResHom (k := k) (MulAut.conj h).toMonoidHom) n =
      𝟙 (groupHomology (Rep.trivial k H k) n) :=
    groupHomology_map_conj_eq_id h n
  calc groupHomology.map f₁ (trivResHom (k := k) f₁) n
      = groupHomology.map f₁ (trivResHom (k := k) f₁) n ≫
          𝟙 (groupHomology (Rep.trivial k H k) n) := (Category.comp_id _).symm
    _ = groupHomology.map f₁ (trivResHom (k := k) f₁) n ≫
          groupHomology.map (MulAut.conj h).toMonoidHom
            (trivResHom (k := k) (MulAut.conj h).toMonoidHom) n := by rw [hcid]
    _ = groupHomology.map (((MulAut.conj h).toMonoidHom).comp f₁)
          (trivResHom (k := k) (((MulAut.conj h).toMonoidHom).comp f₁)) n :=
          groupHomology_map_comp_triv f₁ (MulAut.conj h).toMonoidHom n
    _ = groupHomology.map f₂ (trivResHom (k := k) f₂) n :=
          groupHomology_map_congr_triv hcomp n

/-- The trivial group homomorphism `1 : G →* H` induces the zero map on group homology in every
positive degree `n ≥ 1`. -/
theorem groupHomology_map_one_eq_zero {k G H : Type} [CommRing k] [Group G] [Group H]
    {n : ℕ} (hn : 1 ≤ n) :
    groupHomology.map (1 : G →* H) (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let e1 : G →* PUnit.{1} := 1
  let e2 : PUnit.{1} →* H := 1
  have hfac : e2.comp e1 = (1 : G →* H) := MonoidHom.ext fun _ ↦ rfl
  have hP0 : IsZero (groupHomology (Rep.trivial k PUnit.{1} k) (m + 1)) := by
    have hProj : Projective (Rep.trivial k PUnit.{1} k) :=
      { factors := fun {E Z} f e he ↦ by
          obtain ⟨x, hx⟩ := (Rep.epi_iff_surjective e).1 he (f.hom (1 : k))
          refine ⟨Rep.ofHom
            { toLinearMap := LinearMap.toSpanSingleton k E x
              isIntertwining' := fun g ↦ LinearMap.ext fun r ↦ by
                change r • x = E.ρ g (r • x)
                rw [Subsingleton.elim g 1, map_one, one_apply_eq_self] }, ?_⟩
          refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ ?_
          change e.hom (r • x) = f.hom r
          rw [map_smul, hx, ← map_smul, smul_eq_mul, mul_one] }
    let P := ProjectiveResolution.self (Rep.trivial k PUnit.{1} k)
    rw [Iso.isZero_iff (groupHomologyIso (Rep.trivial k PUnit.{1} k) (m + 1) P)]
    have hX0 : IsZero ((((Rep.coinvariantsTensor k PUnit.{1}).obj
        (Rep.trivial k PUnit.{1} k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          P.complex |>.X (m + 1)) :=
      ((Rep.coinvariantsTensor k PUnit.{1}).obj (Rep.trivial k PUnit.{1} k)).map_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero m))
    change IsZero
      (((P.complex.coinvariantsTensorObj (Rep.trivial k PUnit.{1} k)).sc (m + 1)).homology)
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
    intro c _
    exact ⟨0, (ModuleCat.isZero_iff_subsingleton.1 hX0).elim _ _⟩
  have hmap : groupHomology.map (1 : G →* H) (trivResHom (k := k) (1 : G →* H)) (m + 1) =
      groupHomology.map e1 (trivResHom (k := k) e1) (m + 1) ≫
        groupHomology.map e2 (trivResHom (k := k) e2) (m + 1) :=
    (groupHomology_map_congr_triv hfac.symm (m + 1)).trans
      (groupHomology_map_comp_triv e1 e2 (m + 1)).symm
  change groupHomology.map (1 : G →* H) (trivResHom (k := k) (1 : G →* H)) (m + 1) = 0
  rw [hmap, hP0.eq_of_tgt (groupHomology.map e1 (trivResHom (k := k) e1) (m + 1)) 0,
    Limits.zero_comp]

/-- **Künneth additivity of the diagonal**: over a commutative semisimple ring `k`, if `H_j(G; k)`
vanishes for all `1 ≤ j < n`, then the diagonal `Δ : G →* G × G` satisfies
`Δ_* = (inl)_* + (inr)_*` on `H_n(G; k)`. -/
theorem groupHomology_map_diag_eq_inl_add_inr {k G : Type} [CommRing k] [IsSemisimpleRing k]
    [Group G] {n : ℕ} (hn : 1 ≤ n)
    (hlow : ∀ j : ℕ, 1 ≤ j → j < n → IsZero (groupHomology (Rep.trivial k G k) j)) :
    groupHomology.map (MonoidHom.prod (MonoidHom.id G) (MonoidHom.id G))
        (A := Rep.trivial k G k) (B := Rep.trivial k (G × G) k) (𝟙 (Rep.trivial k G k)) n =
      groupHomology.map (MonoidHom.inl G G)
          (A := Rep.trivial k G k) (B := Rep.trivial k (G × G) k) (𝟙 (Rep.trivial k G k)) n +
        groupHomology.map (MonoidHom.inr G G)
          (A := Rep.trivial k G k) (B := Rep.trivial k (G × G) k) (𝟙 (Rep.trivial k G k)) n := by
  let BG : TopCat.{0} := TopCat.of (classifyingSpace G)
  let BGG : TopCat.{0} := TopCat.of (classifyingSpace (G × G))
  let trivMap : BG ⟶ BG := TopCat.ofHom (1 : G →* G).classifyingSpaceMap
  let f1 : BG ⊗ BG ⟶ BG ⊗ BG := 𝟙 BG ⊗ₘ trivMap
  let f2 : BG ⊗ BG ⟶ BG ⊗ BG := trivMap ⊗ₘ 𝟙 BG
  have htriv_zero : ∀ j : ℕ, 1 ≤ j →
      ((singularHomologyFunctor (ModuleCat.{0} k) j).obj (𝟙_ (ModuleCat.{0} k))).map trivMap =
        0 := by
    intro j hj
    have hnat := (1 : G →* G).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k j
    rw [groupHomology_map_one_eq_zero hj, Limits.comp_zero] at hnat
    exact (cancel_mono (classifyingSpaceSingularHomologyIsoGroupHomology k G j).hom).1
      (hnat.trans (Limits.zero_comp).symm)
  have htriv_id0 :
      ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (𝟙_ (ModuleCat.{0} k))).map trivMap =
        𝟙 _ :=
    singularHomology₀_map_eq_id_of_pathConnectedSpace (𝟙_ (ModuleCat.{0} k)) trivMap
  have hBG_low : ∀ j : ℕ, 1 ≤ j → j < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} k) j).obj
        (𝟙_ (ModuleCat.{0} k))).obj BG) := fun j hj1 hjn ↦
    (hlow j hj1 hjn).of_iso (classifyingSpaceSingularHomologyIsoGroupHomology k G j)
  have hf12 :
      ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ (ModuleCat.{0} k))).map f1 +
        ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ (ModuleCat.{0} k))).map f2 =
          𝟙 _ := by
    let eK := TopCat.singularHomologyKunnethUnitIso (k := k) BG BG n
    refine (cancel_epi eK.hom).1 ?_
    rw [Preadditive.comp_add, Category.comp_id]
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    rw [Preadditive.comp_add]
    have hnat_f : ∀ (u v : BG ⟶ BG),
        GradedObject.Monoidal.ιTensorObj
            (fun r ↦ ((singularHomologyFunctor (ModuleCat.{0} k) r).obj
              (𝟙_ (ModuleCat.{0} k))).obj BG)
            (fun r ↦ ((singularHomologyFunctor (ModuleCat.{0} k) r).obj
              (𝟙_ (ModuleCat.{0} k))).obj BG) p q n hpq ≫
          eK.hom ≫
          ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ (ModuleCat.{0} k))).map
            (u ⊗ₘ v) =
        (((singularHomologyFunctor (ModuleCat.{0} k) p).obj (𝟙_ (ModuleCat.{0} k))).map u ⊗ₘ
            ((singularHomologyFunctor (ModuleCat.{0} k) q).obj (𝟙_ (ModuleCat.{0} k))).map v) ≫
          GradedObject.Monoidal.ιTensorObj
            (fun r ↦ ((singularHomologyFunctor (ModuleCat.{0} k) r).obj
              (𝟙_ (ModuleCat.{0} k))).obj BG)
            (fun r ↦ ((singularHomologyFunctor (ModuleCat.{0} k) r).obj
              (𝟙_ (ModuleCat.{0} k))).obj BG) p q n hpq ≫
          eK.hom := fun u v ↦ by
      rw [← Category.assoc, TopCat.ι_singularHomologyKunnethUnitIso_hom, Category.assoc]
      have hNat := ((singularHomologyFunctor (ModuleCat.{0} k) n).map
        (λ_ (𝟙_ (ModuleCat.{0} k))).hom).naturality (u ⊗ₘ v)
      change TopCat.singularHomologyCross BG BG (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k))
          p q n hpq ≫
          (((singularHomologyFunctor (ModuleCat.{0} k) n).map
            (λ_ (𝟙_ (ModuleCat.{0} k))).hom).app (BG ⊗ BG) ≫
            ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ (ModuleCat.{0} k))).map
              (u ⊗ₘ v)) = _
      rw [← hNat, ← Category.assoc, ← TopCat.singularHomologyCross_naturality, Category.assoc]
    rcases p with _ | p
    · have hqn : q = n := by omega
      subst hqn
      rw [hnat_f (𝟙 BG) trivMap, hnat_f trivMap (𝟙 BG)]
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, htriv_zero q hn,
        htriv_id0, MonoidalCategory.id_tensorHom, MonoidalPreadditive.whiskerLeft_zero,
        Limits.zero_comp, zero_add, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    · rcases q with _ | q
      · rw [hnat_f (𝟙 BG) trivMap, hnat_f trivMap (𝟙 BG)]
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, htriv_id0,
          htriv_zero (p + 1) (by omega), MonoidalCategory.id_tensorHom_id, Category.id_comp,
          MonoidalCategory.tensorHom_id, MonoidalPreadditive.zero_whiskerRight,
          Limits.zero_comp, add_zero]
      · have hZp : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) (p + 1)).obj
            (𝟙_ (ModuleCat.{0} k))).obj BG) :=
          hBG_low (p + 1) (by omega) (by omega)
        have hZten : IsZero ((((singularHomologyFunctor (ModuleCat.{0} k) (p + 1)).obj
              (𝟙_ (ModuleCat.{0} k))).obj BG) ⊗
            (((singularHomologyFunctor (ModuleCat.{0} k) (q + 1)).obj
              (𝟙_ (ModuleCat.{0} k))).obj BG)) := by
          rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight,
            hZp.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
        exact hZten.eq_of_src _ _
  let pMap : BGG ⟶ BG ⊗ BG := TopCat.ofHom (classifyingSpaceProdMap G G)
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (𝟙_ (ModuleCat.{0} k))).map pMap) :=
    isIso_singularHomologyMap_classifyingSpaceProdMap G G k n
  let i1p1 : G × G →* G × G := (MonoidHom.inl G G).comp (MonoidHom.fst G G)
  let i2p2 : G × G →* G × G := (MonoidHom.inr G G).comp (MonoidHom.snd G G)
  have hcomm1 : TopCat.ofHom i1p1.classifyingSpaceMap ≫ pMap = pMap ≫ f1 := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change classifyingSpaceProdMap G G (i1p1.classifyingSpaceMap x) =
      ((classifyingSpaceProdMap G G x).1,
        (1 : G →* G).classifyingSpaceMap (classifyingSpaceProdMap G G x).2)
    rw [classifyingSpaceProdMap_apply, classifyingSpaceProdMap_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]
      rfl
    · dsimp only
      rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp,
        ← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]
      congr 1
  have hcomm2 : TopCat.ofHom i2p2.classifyingSpaceMap ≫ pMap = pMap ≫ f2 := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change classifyingSpaceProdMap G G (i2p2.classifyingSpaceMap x) =
      ((1 : G →* G).classifyingSpaceMap (classifyingSpaceProdMap G G x).1,
        (classifyingSpaceProdMap G G x).2)
    rw [classifyingSpaceProdMap_apply, classifyingSpaceProdMap_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp,
        ← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]
      congr 1
    · dsimp only
      rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]
      rfl
  have hBGG : HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom i1p1.classifyingSpaceMap)) n +
      HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom i2p2.classifyingSpaceMap)) n = 𝟙 _ := by
    change ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ (ModuleCat.{0} k))).map
        (TopCat.ofHom i1p1.classifyingSpaceMap) +
      ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ (ModuleCat.{0} k))).map
        (TopCat.ofHom i2p2.classifyingSpaceMap) = 𝟙 _
    refine (cancel_mono (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (𝟙_ (ModuleCat.{0} k))).map pMap)).1 ?_
    rw [Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp, hcomm1, hcomm2,
      Functor.map_comp, Functor.map_comp, ← Preadditive.comp_add, hf12, Category.comp_id,
      Category.id_comp]
  let eGG := classifyingSpaceSingularHomologyIsoGroupHomology k (G × G) n
  have hnat1 : eGG.hom ≫ groupHomology.map i1p1 (trivResHom (k := k) i1p1) n =
      HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom i1p1.classifyingSpaceMap)) n ≫ eGG.hom :=
    (i1p1.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n).symm
  have hnat2 : eGG.hom ≫ groupHomology.map i2p2 (trivResHom (k := k) i2p2) n =
      HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom i2p2.classifyingSpaceMap)) n ≫ eGG.hom :=
    (i2p2.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n).symm
  have hGG : groupHomology.map i1p1 (trivResHom (k := k) i1p1) n +
      groupHomology.map i2p2 (trivResHom (k := k) i2p2) n = 𝟙 _ := by
    refine (cancel_epi eGG.hom).1 ?_
    rw [Preadditive.comp_add, Category.comp_id, hnat1, hnat2, ← Preadditive.add_comp, hBGG,
      Category.id_comp]
  let Δ : G →* G × G := MonoidHom.prod (MonoidHom.id G) (MonoidHom.id G)
  have h1 : i1p1.comp Δ = MonoidHom.inl G G := MonoidHom.ext fun _ ↦ rfl
  have h2 : i2p2.comp Δ = MonoidHom.inr G G := MonoidHom.ext fun _ ↦ rfl
  change groupHomology.map Δ (trivResHom (k := k) Δ) n =
    groupHomology.map (MonoidHom.inl G G) (trivResHom (k := k) (MonoidHom.inl G G)) n +
      groupHomology.map (MonoidHom.inr G G) (trivResHom (k := k) (MonoidHom.inr G G)) n
  calc groupHomology.map Δ (trivResHom (k := k) Δ) n
      = groupHomology.map Δ (trivResHom (k := k) Δ) n ≫
          𝟙 (groupHomology (Rep.trivial k (G × G) k) n) := (Category.comp_id _).symm
    _ = groupHomology.map Δ (trivResHom (k := k) Δ) n ≫
          (groupHomology.map i1p1 (trivResHom (k := k) i1p1) n +
            groupHomology.map i2p2 (trivResHom (k := k) i2p2) n) := by rw [hGG]
    _ = groupHomology.map Δ (trivResHom (k := k) Δ) n ≫
            groupHomology.map i1p1 (trivResHom (k := k) i1p1) n +
          groupHomology.map Δ (trivResHom (k := k) Δ) n ≫
            groupHomology.map i2p2 (trivResHom (k := k) i2p2) n := by
          rw [Preadditive.comp_add]
    _ = groupHomology.map (i1p1.comp Δ) (trivResHom (k := k) (i1p1.comp Δ)) n +
          groupHomology.map (i2p2.comp Δ) (trivResHom (k := k) (i2p2.comp Δ)) n := by
          rw [groupHomology_map_comp_triv Δ i1p1 n, groupHomology_map_comp_triv Δ i2p2 n]
    _ = groupHomology.map (MonoidHom.inl G G) (trivResHom (k := k) (MonoidHom.inl G G)) n +
          groupHomology.map (MonoidHom.inr G G) (trivResHom (k := k) (MonoidHom.inr G G)) n := by
          rw [groupHomology_map_congr_triv h1 n, groupHomology_map_congr_triv h2 n]

end ConjugationAndKunneth

/-! ## 2. Iterated Stable Block Direct Sums and Scalar Restriction -/

section IteratedBlockAndRestriction

private def localInterleaveEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩
  invFun k :=
    if h : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩
    else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv
    | Sum.inl i => by simp
    | Sum.inr i => by simp [show (2 * i.1 + 1) / 2 = i.1 by omega]
  right_inv k := by
    by_cases h : k.1 % 2 = 0
    · ext
      simp [h]
      omega
    · ext
      simp [h]
      omega

private def localInterleaveGL (N : ℕ) (R : Type*) [Ring R] :
    GL (Fin N) R × GL (Fin N) R →* GL (Fin (2 * N)) R :=
  ((localInterleaveEquiv N).reindexGL R).toMonoidHom.comp TauCeti.fromBlocksGL

private lemma coe_localInterleaveGL {N : ℕ} {R : Type*} [Ring R] (u v : GL (Fin N) R)
    (p q : Fin (2 * N)) :
    (localInterleaveGL N R (u, v) : Matrix (Fin (2 * N)) (Fin (2 * N)) R) p q =
      Matrix.fromBlocks (u : Matrix _ _ R) 0 0 (v : Matrix _ _ R)
        ((localInterleaveEquiv N).symm p) ((localInterleaveEquiv N).symm q) := by
  simp [localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply]

private lemma stabilizeGL_localInterleaveGL {m n : ℕ} {R : Type*} [Ring R] (h : m ≤ n)
    (u v : GL (Fin m) R) :
    TauCeti.stabilizeGL R (by omega : 2 * m ≤ 2 * n) (localInterleaveGL m R (u, v)) =
      localInterleaveGL n R (TauCeti.stabilizeGL R h u, TauCeti.stabilizeGL R h v) := by
  have hL : ∀ (k : Fin n) (hk : (localInterleaveEquiv n (Sum.inl k)).1 < 2 * m),
      (localInterleaveEquiv m).symm ⟨(localInterleaveEquiv n (Sum.inl k)).1, hk⟩ =
        Sum.inl ⟨k.1, by dsimp [localInterleaveEquiv] at hk; omega⟩ := fun k hk ↦ by
    simp [localInterleaveEquiv]
  have hR : ∀ (k : Fin n) (hk : (localInterleaveEquiv n (Sum.inr k)).1 < 2 * m),
      (localInterleaveEquiv m).symm ⟨(localInterleaveEquiv n (Sum.inr k)).1, hk⟩ =
        Sum.inr ⟨k.1, by dsimp [localInterleaveEquiv] at hk; omega⟩ := fun k hk ↦ by
    simp [localInterleaveEquiv, show (2 * k.1 + 1) / 2 = k.1 by omega]
  ext i j
  obtain ⟨a, rfl⟩ := (localInterleaveEquiv n).surjective i
  obtain ⟨b, rfl⟩ := (localInterleaveEquiv n).surjective j
  rw [TauCeti.coe_stabilizeGL_apply, coe_localInterleaveGL, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  · rw [Matrix.fromBlocks_apply₁₁, TauCeti.coe_stabilizeGL_apply]
    split_ifs with h1 h2
    · rw [coe_localInterleaveGL, hL a h1.1, hL b h1.2, Matrix.fromBlocks_apply₁₁]
    · exact False.elim (h2 ⟨by dsimp [localInterleaveEquiv] at h1; omega,
        by dsimp [localInterleaveEquiv] at h1; omega⟩)
    · exact False.elim (h1 ⟨by dsimp [localInterleaveEquiv]; omega,
        by dsimp [localInterleaveEquiv]; omega⟩)
    · simp [Matrix.one_apply, Fin.ext_iff, localInterleaveEquiv]
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    split_ifs with h1
    · rw [coe_localInterleaveGL, hL a h1.1, hR b h1.2, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · simp [Matrix.one_apply, Fin.ext_iff, localInterleaveEquiv,
        show 2 * a.1 ≠ 2 * b.1 + 1 by omega]
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    split_ifs with h1
    · rw [coe_localInterleaveGL, hR a h1.1, hL b h1.2, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · simp [Matrix.one_apply, Fin.ext_iff, localInterleaveEquiv,
        show 2 * a.1 + 1 ≠ 2 * b.1 by omega]
  · rw [Matrix.fromBlocks_apply₂₂, TauCeti.coe_stabilizeGL_apply]
    split_ifs with h1 h2
    · rw [coe_localInterleaveGL, hR a h1.1, hR b h1.2, Matrix.fromBlocks_apply₂₂]
    · exact False.elim (h2 ⟨by dsimp [localInterleaveEquiv] at h1; omega,
        by dsimp [localInterleaveEquiv] at h1; omega⟩)
    · exact False.elim (h1 ⟨by dsimp [localInterleaveEquiv]; omega,
        by dsimp [localInterleaveEquiv]; omega⟩)
    · simp [Matrix.one_apply, Fin.ext_iff, localInterleaveEquiv]

private def localEvenInclGL (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup R →* TauCeti.StableGeneralLinearGroup R :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦ (TauCeti.StableGeneralLinearGroup.of R (2 * n)).comp
      ((localInterleaveGL n R).comp (MonoidHom.inl _ _)))
    fun m n h u ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply]
      rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (by omega : 2 * m ≤ 2 * n),
        stabilizeGL_localInterleaveGL h u 1, map_one]

private def localOddInclGL (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup R →* TauCeti.StableGeneralLinearGroup R :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦ (TauCeti.StableGeneralLinearGroup.of R (2 * n)).comp
      ((localInterleaveGL n R).comp (MonoidHom.inr _ _)))
    fun m n h v ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inr_apply]
      rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (by omega : 2 * m ≤ 2 * n),
        stabilizeGL_localInterleaveGL h 1 v, map_one]

private def localBlockSumGL (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup R × TauCeti.StableGeneralLinearGroup R →*
      TauCeti.StableGeneralLinearGroup R where
  toFun p := localEvenInclGL R p.1 * localOddInclGL R p.2
  map_one' := by simp
  map_mul' p q := by
    have hc : localEvenInclGL R q.1 * localOddInclGL R p.2 =
        localOddInclGL R p.2 * localEvenInclGL R q.1 := by
      obtain ⟨n, u, v, h1, h2⟩ := TauCeti.StableGeneralLinearGroup.exists_of₂ q.1 p.2
      rw [← h1, ← h2]
      simp only [localEvenInclGL, localOddInclGL, TauCeti.StableGeneralLinearGroup.lift_of,
        MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply, ← map_mul]
      congr 2
      ext <;> simp
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc (localEvenInclGL R p.1), ← mul_assoc (localEvenInclGL R q.1), hc,
      mul_assoc (localOddInclGL R p.2), ← mul_assoc (localEvenInclGL R p.1)]

private lemma localBlockSumGL_of {R : Type*} [Ring R] (n : ℕ) (u v : GL (Fin n) R) :
    localBlockSumGL R
        (TauCeti.StableGeneralLinearGroup.of R n u, TauCeti.StableGeneralLinearGroup.of R n v) =
      TauCeti.StableGeneralLinearGroup.of R (2 * n) (localInterleaveGL n R (u, v)) := by
  simp only [localBlockSumGL, MonoidHom.coe_mk, OneHom.coe_mk, localEvenInclGL, localOddInclGL,
    TauCeti.StableGeneralLinearGroup.lift_of, MonoidHom.comp_apply, MonoidHom.inl_apply,
    MonoidHom.inr_apply, ← map_mul]
  congr 2
  ext <;> simp

/-- Iterated `d`-fold stable block direct sum `GL_∞(F) →* GL_∞(F)`. -/
def diagBlockGL (F : Type) [Ring F] :
    ℕ → TauCeti.StableGeneralLinearGroup F →* TauCeti.StableGeneralLinearGroup F
  | 0 => 1
  | d + 1 => (localBlockSumGL F).comp ((diagBlockGL F d).prod (MonoidHom.id _))

/-- Two finite-rank block embeddings `GL_N(F) →* GL_M(F)` placing `d` copies of `u` along two
embeddings `e₁, e₂ : Fin d × Fin N ↪ Fin M` and `1` on the complement are conjugate in `GL_M(F)`
by a single permutation matrix independent of `u`. -/
theorem exists_permGL_conj_of_block_embed {F : Type} [Ring F] {d N M : ℕ}
    (e₁ e₂ : Fin d × Fin N ↪ Fin M)
    (φ₁ φ₂ : GL (Fin N) F →* GL (Fin M) F)
    (hφ₁ : ∀ (u : GL (Fin N) F) (p q : Fin M),
      (φ₁ u : Matrix (Fin M) (Fin M) F) p q =
        if hp : p ∈ Set.range e₁ then
          if hq : q ∈ Set.range e₁ then
            if (Classical.choose hp).1 = (Classical.choose hq).1 then
              (u : Matrix (Fin N) (Fin N) F) (Classical.choose hp).2 (Classical.choose hq).2
            else 0
          else 0
        else if p = q then 1 else 0)
    (hφ₂ : ∀ (u : GL (Fin N) F) (p q : Fin M),
      (φ₂ u : Matrix (Fin M) (Fin M) F) p q =
        if hp : p ∈ Set.range e₂ then
          if hq : q ∈ Set.range e₂ then
            if (Classical.choose hp).1 = (Classical.choose hq).1 then
              (u : Matrix (Fin N) (Fin N) F) (Classical.choose hp).2 (Classical.choose hq).2
            else 0
          else 0
        else if p = q then 1 else 0) :
    ∃ P : GL (Fin M) F, ∀ u : GL (Fin N) F, P * φ₁ u * P⁻¹ = φ₂ u := by
  classical
  have hcard : Fintype.card ((Set.range e₁)ᶜ : Set (Fin M)) =
      Fintype.card ((Set.range e₂)ᶜ : Set (Fin M)) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set,
      Set.card_range_of_injective e₁.injective, Set.card_range_of_injective e₂.injective]
  let eComp : ((Set.range e₁)ᶜ : Set (Fin M)) ≃ ((Set.range e₂)ᶜ : Set (Fin M)) :=
    Fintype.equivOfCardEq hcard
  let τ : Equiv.Perm (Fin M) :=
    (Equiv.Set.sumCompl (Set.range e₁)).symm.trans <|
      (((Equiv.ofInjective e₁ e₁.injective).symm.trans
        (Equiv.ofInjective e₂ e₂.injective)).sumCongr eComp).trans
      (Equiv.Set.sumCompl (Set.range e₂))
  have hτ_emb : ∀ x : Fin d × Fin N, τ (e₁ x) = e₂ x := fun x ↦ by
    simp only [τ, Equiv.trans_apply]
    have h1 : (Equiv.Set.sumCompl (Set.range e₁)).symm (e₁ x) =
        Sum.inl ⟨e₁ x, ⟨x, rfl⟩⟩ := by
      apply (Equiv.Set.sumCompl (Set.range e₁)).injective
      simp
    rw [h1]
    simp [Equiv.ofInjective_symm_apply]
  have hτ_mem : ∀ p : Fin M, τ p ∈ Set.range e₂ ↔ p ∈ Set.range e₁ := fun p ↦ by
    constructor
    · rintro ⟨x, hx⟩
      rw [← hτ_emb x] at hx
      exact ⟨x, τ.injective hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hτ_emb x).symm⟩
  refine ⟨permGL F τ.symm, fun u ↦ ?_⟩
  ext p q
  rw [coe_permGL_conj, hφ₁, hφ₂]
  have hp_iff : τ.symm p ∈ Set.range e₁ ↔ p ∈ Set.range e₂ := by
    simpa [Equiv.apply_symm_apply] using (hτ_mem (τ.symm p)).symm
  have hq_iff : τ.symm q ∈ Set.range e₁ ↔ q ∈ Set.range e₂ := by
    simpa [Equiv.apply_symm_apply] using (hτ_mem (τ.symm q)).symm
  by_cases hp2 : p ∈ Set.range e₂
  · have hp1 : τ.symm p ∈ Set.range e₁ := hp_iff.2 hp2
    have hcp : Classical.choose hp1 = Classical.choose hp2 := by
      apply e₂.injective
      rw [← hτ_emb, Classical.choose_spec hp1, Equiv.apply_symm_apply, Classical.choose_spec hp2]
    by_cases hq2 : q ∈ Set.range e₂
    · have hq1 : τ.symm q ∈ Set.range e₁ := hq_iff.2 hq2
      have hcq : Classical.choose hq1 = Classical.choose hq2 := by
        apply e₂.injective
        rw [← hτ_emb, Classical.choose_spec hq1, Equiv.apply_symm_apply, Classical.choose_spec hq2]
      simp only [dite_eq_left hp1, dite_eq_left hq1, dite_eq_left hp2, dite_eq_left hq2, hcp, hcq]
    · have hq1 : τ.symm q ∉ Set.range e₁ := fun h ↦ hq2 (hq_iff.1 h)
      simp only [dite_eq_left hp1, dite_eq_right hq1, dite_eq_left hp2, dite_eq_right hq2]
  · have hp1 : τ.symm p ∉ Set.range e₁ := fun h ↦ hp2 (hp_iff.1 h)
    simp only [dite_eq_right hp1, dite_eq_right hp2, τ.symm.injective.eq_iff]

/-- On finite-rank `GL_N(F)`, `diagBlockGL F d` is realized by a finite-rank block embedding of
`d` copies of `u` into `GL_{2^d * N}(F)`. -/
theorem exists_diagBlockGL_embed {F : Type} [Ring F] (d N : ℕ) :
    ∃ (e : Fin d × Fin N ↪ Fin (2 ^ d * N)) (φ : GL (Fin N) F →* GL (Fin (2 ^ d * N)) F),
      (∀ u : GL (Fin N) F,
        diagBlockGL F d (StableGeneralLinearGroup.of F N u) =
          StableGeneralLinearGroup.of F (2 ^ d * N) (φ u)) ∧
      (∀ (u : GL (Fin N) F) (p q : Fin (2 ^ d * N)),
        (φ u : Matrix (Fin (2 ^ d * N)) (Fin (2 ^ d * N)) F) p q =
          if hp : p ∈ Set.range e then
            if hq : q ∈ Set.range e then
              if (Classical.choose hp).1 = (Classical.choose hq).1 then
                (u : Matrix (Fin N) (Fin N) F) (Classical.choose hp).2 (Classical.choose hq).2
              else 0
            else 0
          else if p = q then 1 else 0) := by
  classical
  induction d with
  | zero =>
    let e0 : Fin 0 × Fin N ↪ Fin (2 ^ 0 * N) :=
      ⟨fun x ↦ Fin.elim0 x.1, fun x _ ↦ Fin.elim0 x.1⟩
    refine ⟨e0, 1, fun u ↦ ?_, fun u p q ↦ ?_⟩
    · simp [diagBlockGL]
    · have hne : p ∉ Set.range e0 := by
        rintro ⟨x, -⟩
        exact Fin.elim0 x.1
      simp only [dite_eq_right hne, MonoidHom.one_apply, Units.val_one, Matrix.one_apply]
  | succ d ih =>
    obtain ⟨ePrev, φPrev, hdiagPrev, hmatPrev⟩ := ih
    have hpow : 2 * (2 ^ d * N) = 2 ^ (d + 1) * N := by ring
    let eCast : Fin (2 * (2 ^ d * N)) ≃ Fin (2 ^ (d + 1) * N) := finCongr hpow
    let eTot : Fin (2 ^ d * N) ⊕ Fin (2 ^ d * N) ≃ Fin (2 ^ (d + 1) * N) :=
      (localInterleaveEquiv (2 ^ d * N)).trans eCast
    have hle : N ≤ 2 ^ d * N := Nat.le_mul_of_pos_left N (Nat.two_pow_pos d)
    let φ : GL (Fin N) F →* GL (Fin (2 ^ (d + 1) * N)) F :=
      (eCast.reindexGL F).toMonoidHom.comp <| (localInterleaveGL (2 ^ d * N) F).comp <|
        φPrev.prod (TauCeti.stabilizeGL F hle)
    let fSum : Fin (d + 1) × Fin N → Fin (2 ^ d * N) ⊕ Fin (2 ^ d * N) := fun x ↦
      Fin.lastCases (Sum.inr (Fin.castLE hle x.2)) (fun c' ↦ Sum.inl (ePrev (c', x.2))) x.1
    have hfSum_inj : Function.Injective fSum := by
      rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ h
      dsimp only [fSum] at h
      induction c₁ using Fin.lastCases with
      | last =>
        induction c₂ using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Sum.inr.injEq, Fin.castLE_inj] at h
          exact Prod.ext rfl h
        | cast c₂' =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, reduceCtorEq] at h
      | cast c₁' =>
        induction c₂ using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last, reduceCtorEq] at h
        | cast c₂' =>
          simp only [Fin.lastCases_castSucc, Sum.inl.injEq] at h
          rcases Prod.mk.inj (ePrev.injective h) with ⟨hc, hi⟩
          exact Prod.ext (congrArg Fin.castSucc hc) hi
    let e : Fin (d + 1) × Fin N ↪ Fin (2 ^ (d + 1) * N) :=
      ⟨fun x ↦ eTot (fSum x), eTot.injective.comp hfSum_inj⟩
    have he_cast : ∀ (c' : Fin d) (i : Fin N),
        e (c'.castSucc, i) = eTot (Sum.inl (ePrev (c', i))) := fun c' i ↦ by
      change eTot (Fin.lastCases _ _ c'.castSucc) = _
      rw [Fin.lastCases_castSucc]
    have he_last : ∀ i : Fin N,
        e (Fin.last d, i) = eTot (Sum.inr (Fin.castLE hle i)) := fun i ↦ by
      change eTot (Fin.lastCases _ _ (Fin.last d)) = _
      rw [Fin.lastCases_last]
    refine ⟨e, φ, fun u ↦ ?_, fun u p q ↦ ?_⟩
    · change localBlockSumGL F
        (diagBlockGL F d (StableGeneralLinearGroup.of F N u),
          StableGeneralLinearGroup.of F N u) = _
      rw [hdiagPrev, ← StableGeneralLinearGroup.of_stabilizeGL hle u, localBlockSumGL_of]
      have hof : ∀ {a b : ℕ} (hab : a = b) (M : GL (Fin a) F),
          StableGeneralLinearGroup.of F a M =
            StableGeneralLinearGroup.of F b ((finCongr hab).reindexGL F M) := by
        rintro a _ rfl M
        congr 1
        ext i j
        simp
      exact hof hpow (localInterleaveGL (2 ^ d * N) F (φPrev u, TauCeti.stabilizeGL F hle u))
    · have hφval : (φ u : Matrix (Fin (2 ^ (d + 1) * N)) (Fin (2 ^ (d + 1) * N)) F) p q =
          Matrix.fromBlocks (φPrev u : Matrix _ _ F) 0 0
            (TauCeti.stabilizeGL F hle u : Matrix _ _ F) (eTot.symm p) (eTot.symm q) := by
        change (eCast.reindexGL F
            (localInterleaveGL (2 ^ d * N) F (φPrev u, TauCeti.stabilizeGL F hle u)) :
            Matrix _ _ F) p q = _
        rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, coe_localInterleaveGL]
        rfl
      rw [hφval]
      obtain ⟨a, rfl⟩ := eTot.surjective p
      obtain ⟨b, rfl⟩ := eTot.surjective q
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hmemL : ∀ r : Fin (2 ^ d * N),
          eTot (Sum.inl r) ∈ Set.range e ↔ r ∈ Set.range ePrev := fun r ↦ by
        constructor
        · rintro ⟨⟨c, i⟩, hc⟩
          have hc' : fSum (c, i) = Sum.inl r := eTot.injective hc
          dsimp only [fSum] at hc'
          induction c using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last, reduceCtorEq] at hc'
          | cast c' =>
            simp only [Fin.lastCases_castSucc, Sum.inl.injEq] at hc'
            exact ⟨(c', i), hc'⟩
        · rintro ⟨⟨c', i⟩, rfl⟩
          exact ⟨(c'.castSucc, i), he_cast c' i⟩
      have hmemR : ∀ r : Fin (2 ^ d * N),
          eTot (Sum.inr r) ∈ Set.range e ↔ r.1 < N := fun r ↦ by
        constructor
        · rintro ⟨⟨c, i⟩, hc⟩
          have hc' : fSum (c, i) = Sum.inr r := eTot.injective hc
          dsimp only [fSum] at hc'
          induction c using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last, Sum.inr.injEq] at hc'
            rw [← hc']
            exact i.2
          | cast c' =>
            simp only [Fin.lastCases_castSucc, reduceCtorEq] at hc'
        · intro hr
          have hcast : Fin.castLE hle ⟨r.1, hr⟩ = r := Fin.ext rfl
          exact ⟨(Fin.last d, ⟨r.1, hr⟩), by rw [he_last, hcast]⟩
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          rw [Matrix.fromBlocks_apply₁₁, hmatPrev]
          by_cases ha : a ∈ Set.range ePrev
          · have ha' : eTot (Sum.inl a) ∈ Set.range e := (hmemL a).2 ha
            have hca : Classical.choose ha' = ((Classical.choose ha).1.castSucc,
                (Classical.choose ha).2) := by
              apply e.injective
              rw [Classical.choose_spec ha', he_cast, Classical.choose_spec ha]
            by_cases hb : b ∈ Set.range ePrev
            · have hb' : eTot (Sum.inl b) ∈ Set.range e := (hmemL b).2 hb
              have hcb : Classical.choose hb' = ((Classical.choose hb).1.castSucc,
                  (Classical.choose hb).2) := by
                apply e.injective
                rw [Classical.choose_spec hb', he_cast, Classical.choose_spec hb]
              simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_left ha', dite_eq_left hb',
                hca, hcb, Fin.castSucc_inj]
            · have hb' : eTot (Sum.inl b) ∉ Set.range e := fun h ↦ hb ((hmemL b).1 h)
              simp only [dite_eq_left ha, dite_eq_right hb, dite_eq_left ha', dite_eq_right hb']
          · have ha' : eTot (Sum.inl a) ∉ Set.range e := fun h ↦ ha ((hmemL a).1 h)
            simp only [dite_eq_right ha, dite_eq_right ha', eTot.injective.eq_iff, Sum.inl.injEq]
        | inr b =>
          rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          by_cases ha : eTot (Sum.inl a) ∈ Set.range e
          · have haP : a ∈ Set.range ePrev := (hmemL a).1 ha
            have hca : (Classical.choose ha).1 = (Classical.choose haP).1.castSucc := by
              have hEq : Classical.choose ha = ((Classical.choose haP).1.castSucc,
                  (Classical.choose haP).2) := by
                apply e.injective
                rw [Classical.choose_spec ha, he_cast, Classical.choose_spec haP]
              exact congrArg Prod.fst hEq
            by_cases hb : eTot (Sum.inr b) ∈ Set.range e
            · have hbR : b.1 < N := (hmemR b).1 hb
              have hcb : (Classical.choose hb).1 = Fin.last d := by
                have hcast : Fin.castLE hle ⟨b.1, hbR⟩ = b := Fin.ext rfl
                have hEq : Classical.choose hb = (Fin.last d, ⟨b.1, hbR⟩) := by
                  apply e.injective
                  rw [Classical.choose_spec hb, he_last, hcast]
                exact congrArg Prod.fst hEq
              simp only [dite_eq_left ha, dite_eq_left hb, hca, hcb,
                ite_eq_right_iff.2 fun h ↦ absurd h (Fin.castSucc_lt_last _).ne]
            · simp only [dite_eq_left ha, dite_eq_right hb]
          · simp only [dite_eq_right ha, eTot.injective.eq_iff, reduceCtorEq, ite_false]
      | inr a =>
        cases b with
        | inl b =>
          rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          by_cases ha : eTot (Sum.inr a) ∈ Set.range e
          · have haR : a.1 < N := (hmemR a).1 ha
            have hca : (Classical.choose ha).1 = Fin.last d := by
              have hcast : Fin.castLE hle ⟨a.1, haR⟩ = a := Fin.ext rfl
              have hEq : Classical.choose ha = (Fin.last d, ⟨a.1, haR⟩) := by
                apply e.injective
                rw [Classical.choose_spec ha, he_last, hcast]
              exact congrArg Prod.fst hEq
            by_cases hb : eTot (Sum.inl b) ∈ Set.range e
            · have hbP : b ∈ Set.range ePrev := (hmemL b).1 hb
              have hcb : (Classical.choose hb).1 = (Classical.choose hbP).1.castSucc := by
                have hEq : Classical.choose hb = ((Classical.choose hbP).1.castSucc,
                    (Classical.choose hbP).2) := by
                  apply e.injective
                  rw [Classical.choose_spec hb, he_cast, Classical.choose_spec hbP]
                exact congrArg Prod.fst hEq
              simp only [dite_eq_left ha, dite_eq_left hb, hca, hcb,
                ite_eq_right_iff.2 fun h ↦ absurd h (Fin.castSucc_lt_last _).ne']
            · simp only [dite_eq_left ha, dite_eq_right hb]
          · simp only [dite_eq_right ha, eTot.injective.eq_iff, reduceCtorEq, ite_false]
        | inr b =>
          rw [Matrix.fromBlocks_apply₂₂, TauCeti.coe_stabilizeGL_apply]
          by_cases ha : a.1 < N
          · have ha' : eTot (Sum.inr a) ∈ Set.range e := (hmemR a).2 ha
            have hca : Classical.choose ha' = (Fin.last d, ⟨a.1, ha⟩) := by
              have hcast : Fin.castLE hle ⟨a.1, ha⟩ = a := Fin.ext rfl
              apply e.injective
              rw [Classical.choose_spec ha', he_last, hcast]
            by_cases hb : b.1 < N
            · have hb' : eTot (Sum.inr b) ∈ Set.range e := (hmemR b).2 hb
              have hcb : Classical.choose hb' = (Fin.last d, ⟨b.1, hb⟩) := by
                have hcast : Fin.castLE hle ⟨b.1, hb⟩ = b := Fin.ext rfl
                apply e.injective
                rw [Classical.choose_spec hb', he_last, hcast]
              simp only [dite_eq_left (⟨ha, hb⟩ : a.1 < N ∧ b.1 < N), dite_eq_left ha',
                dite_eq_left hb', hca, hcb, ite_true]
            · have hb' : eTot (Sum.inr b) ∉ Set.range e := fun h ↦ hb ((hmemR b).1 h)
              have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
              simp only [dite_eq_right (show ¬ (a.1 < N ∧ b.1 < N) from fun h ↦ hb h.2),
                dite_eq_left ha', dite_eq_right hb', Matrix.one_apply_ne hne]
          · have ha' : eTot (Sum.inr a) ∉ Set.range e := fun h ↦ ha ((hmemR a).1 h)
            simp only [dite_eq_right (show ¬ (a.1 < N ∧ b.1 < N) from fun h ↦ ha h.1),
              dite_eq_right ha', Matrix.one_apply, eTot.injective.eq_iff, Sum.inr.injEq]

private lemma groupHomology_map_localBlockSumGL_inl_eq_id {k F : Type} [CommRing k] [Ring F]
    (n : ℕ) :
    groupHomology.map ((localBlockSumGL F).comp (MonoidHom.inl _ _))
        (trivResHom (k := k) ((localBlockSumGL F).comp (MonoidHom.inl _ _))) n = 𝟙 _ := by
  let G := StableGeneralLinearGroup F
  let S : ℕ → Subgroup G := fun m ↦ (StableGeneralLinearGroup.of F m).range
  have hdir : Directed (· ≤ ·) S := fun a b ↦ by
    refine ⟨max a b, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨TauCeti.stabilizeGL F (le_max_left a b) u,
        StableGeneralLinearGroup.of_stabilizeGL _ u⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨TauCeti.stabilizeGL F (le_max_right a b) u,
        StableGeneralLinearGroup.of_stabilizeGL _ u⟩
  have htop : ⨆ m, S m = ⊤ := eq_top_iff.2 fun x _ ↦ by
    obtain ⟨m, u, rfl⟩ := StableGeneralLinearGroup.exists_of x
    exact Subgroup.mem_iSup_of_mem m ⟨u, rfl⟩
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨N, y, rfl⟩ := groupHomology.exists_map_subtype_eq hdir htop x
  let eN : GL (Fin N) F ≃* S N :=
    MulEquiv.ofBijective ((StableGeneralLinearGroup.of F N).rangeRestrict)
      ⟨fun u v huv ↦ StableGeneralLinearGroup.of_injective N (congrArg Subtype.val huv),
       fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
  let gInl : G →* G := (localBlockSumGL F).comp (MonoidHom.inl _ _)
  let τ : Equiv.Perm (Fin (2 * N)) :=
    (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).symm.trans
      (localInterleaveEquiv N)
  have hconj : ∀ z : S N,
      StableGeneralLinearGroup.of F (2 * N) (permGL F τ) * (gInl.comp (S N).subtype z) *
          (StableGeneralLinearGroup.of F (2 * N) (permGL F τ))⁻¹ =
        (S N).subtype z := fun z ↦ by
    obtain ⟨u, rfl⟩ := eN.surjective z
    change StableGeneralLinearGroup.of F (2 * N) (permGL F τ) *
        localBlockSumGL F (StableGeneralLinearGroup.of F N u, 1) *
        (StableGeneralLinearGroup.of F (2 * N) (permGL F τ))⁻¹ =
      StableGeneralLinearGroup.of F N u
    have h1 : (1 : StableGeneralLinearGroup F) = StableGeneralLinearGroup.of F N 1 :=
      (map_one _).symm
    rw [h1, localBlockSumGL_of,
      ← StableGeneralLinearGroup.of_stabilizeGL (by omega : N ≤ 2 * N) u,
      ← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [permGL_conj_eq_reindexGL]
    ext i j
    obtain ⟨a, rfl⟩ := (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).surjective i
    obtain ⟨b, rfl⟩ := (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).surjective j
    have hsymR : ∀ t : Fin N, finSumFinEquiv.symm (Fin.addNat t N) = Sum.inr t := fun t ↦ by
      have : Fin.addNat t N = Fin.natAdd N t := Fin.ext (Nat.add_comm _ _)
      rw [this, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply]
      | inr b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply, Fin.ext_iff, hsymR,
          show a.1 ≠ b.1 + N by omega, show ¬ (b.1 + N < N) by omega]
    | inr a =>
      cases b with
      | inl b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply, Fin.ext_iff, hsymR,
          show a.1 + N ≠ b.1 by omega, show ¬ (a.1 + N < N) by omega]
      | inr b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply, Matrix.one_apply, Fin.ext_iff, hsymR,
          show ¬ (a.1 + N < N) by omega, show ¬ (b.1 + N < N) by omega]
  have hcomp : groupHomology.map (S N).subtype (trivResHom (k := k) (S N).subtype) n ≫
      groupHomology.map gInl (trivResHom (k := k) gInl) n =
      groupHomology.map (S N).subtype (trivResHom (k := k) (S N).subtype) n :=
    (groupHomology_map_comp_triv (S N).subtype gInl n).trans
      (groupHomology_map_eq_of_conj (StableGeneralLinearGroup.of F (2 * N) (permGL F τ)) hconj n)
  exact congrArg (fun φ : groupHomology (Rep.trivial k (S N) k) n ⟶
      groupHomology (Rep.trivial k G k) n ↦ φ y) hcomp

private lemma groupHomology_map_localBlockSumGL_inr_eq_id {k F : Type} [CommRing k] [Ring F]
    (n : ℕ) :
    groupHomology.map ((localBlockSumGL F).comp (MonoidHom.inr _ _))
        (trivResHom (k := k) ((localBlockSumGL F).comp (MonoidHom.inr _ _))) n = 𝟙 _ := by
  let G := StableGeneralLinearGroup F
  let S : ℕ → Subgroup G := fun m ↦ (StableGeneralLinearGroup.of F m).range
  have hdir : Directed (· ≤ ·) S := fun a b ↦ by
    refine ⟨max a b, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨TauCeti.stabilizeGL F (le_max_left a b) u,
        StableGeneralLinearGroup.of_stabilizeGL _ u⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨TauCeti.stabilizeGL F (le_max_right a b) u,
        StableGeneralLinearGroup.of_stabilizeGL _ u⟩
  have htop : ⨆ m, S m = ⊤ := eq_top_iff.2 fun x _ ↦ by
    obtain ⟨m, u, rfl⟩ := StableGeneralLinearGroup.exists_of x
    exact Subgroup.mem_iSup_of_mem m ⟨u, rfl⟩
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨N, y, rfl⟩ := groupHomology.exists_map_subtype_eq hdir htop x
  let eN : GL (Fin N) F ≃* S N :=
    MulEquiv.ofBijective ((StableGeneralLinearGroup.of F N).rangeRestrict)
      ⟨fun u v huv ↦ StableGeneralLinearGroup.of_injective N (congrArg Subtype.val huv),
       fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
  let gInr : G →* G := (localBlockSumGL F).comp (MonoidHom.inr _ _)
  let τ : Equiv.Perm (Fin (2 * N)) :=
    (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).symm.trans <|
      (Equiv.sumComm (Fin N) (Fin N)).trans (localInterleaveEquiv N)
  have hconj : ∀ z : S N,
      StableGeneralLinearGroup.of F (2 * N) (permGL F τ) * (gInr.comp (S N).subtype z) *
          (StableGeneralLinearGroup.of F (2 * N) (permGL F τ))⁻¹ =
        (S N).subtype z := fun z ↦ by
    obtain ⟨u, rfl⟩ := eN.surjective z
    change StableGeneralLinearGroup.of F (2 * N) (permGL F τ) *
        localBlockSumGL F (1, StableGeneralLinearGroup.of F N u) *
        (StableGeneralLinearGroup.of F (2 * N) (permGL F τ))⁻¹ =
      StableGeneralLinearGroup.of F N u
    have h1 : (1 : StableGeneralLinearGroup F) = StableGeneralLinearGroup.of F N 1 :=
      (map_one _).symm
    rw [h1, localBlockSumGL_of,
      ← StableGeneralLinearGroup.of_stabilizeGL (by omega : N ≤ 2 * N) u,
      ← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [permGL_conj_eq_reindexGL]
    ext i j
    obtain ⟨a, rfl⟩ := (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).surjective i
    obtain ⟨b, rfl⟩ := (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).surjective j
    have hsymR : ∀ t : Fin N, finSumFinEquiv.symm (Fin.addNat t N) = Sum.inr t := fun t ↦ by
      have : Fin.addNat t N = Fin.natAdd N t := Fin.ext (Nat.add_comm _ _)
      rw [this, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply]
      | inr b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply, Fin.ext_iff, hsymR,
          show a.1 ≠ b.1 + N by omega, show ¬ (b.1 + N < N) by omega]
    | inr a =>
      cases b with
      | inl b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply, Fin.ext_iff, hsymR,
          show a.1 + N ≠ b.1 by omega, show ¬ (a.1 + N < N) by omega]
      | inr b =>
        simp [τ, localInterleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
          TauCeti.coe_stabilizeGL_apply, Matrix.one_apply, Fin.ext_iff, hsymR,
          show ¬ (a.1 + N < N) by omega, show ¬ (b.1 + N < N) by omega]
  have hcomp : groupHomology.map (S N).subtype (trivResHom (k := k) (S N).subtype) n ≫
      groupHomology.map gInr (trivResHom (k := k) gInr) n =
      groupHomology.map (S N).subtype (trivResHom (k := k) (S N).subtype) n :=
    (groupHomology_map_comp_triv (S N).subtype gInr n).trans
      (groupHomology_map_eq_of_conj (StableGeneralLinearGroup.of F (2 * N) (permGL F τ)) hconj n)
  exact congrArg (fun φ : groupHomology (Rep.trivial k (S N) k) n ⟶
      groupHomology (Rep.trivial k G k) n ↦ φ y) hcomp

/-- Over a commutative semisimple ring `k`, if `H_j(GL_∞(F); k) = 0` for all `1 ≤ j < n`, then
the `d`-fold iterated stable block direct sum acts as multiplication by `(d : k)` on
`H_n(GL_∞(F); k)`. -/
theorem groupHomology_map_diagBlockGL {k F : Type} [CommRing k] [IsSemisimpleRing k]
    [Ring F] {n : ℕ} (hn : 1 ≤ n)
    (hlow : ∀ j : ℕ, 1 ≤ j → j < n →
      IsZero (groupHomology (Rep.trivial k (StableGeneralLinearGroup F) k) j))
    (d : ℕ) :
    groupHomology.map (diagBlockGL F d)
        (A := Rep.trivial k (StableGeneralLinearGroup F) k)
        (B := Rep.trivial k (StableGeneralLinearGroup F) k) (𝟙 _) n =
      (d : k) • 𝟙 (groupHomology (Rep.trivial k (StableGeneralLinearGroup F) k) n) := by
  let G := StableGeneralLinearGroup F
  induction d with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    exact groupHomology_map_one_eq_zero hn
  | succ d ih =>
    let Δ : G →* G × G := MonoidHom.prod (MonoidHom.id G) (MonoidHom.id G)
    let P : G × G →* G × G := (diagBlockGL F d).prodMap (MonoidHom.id G)
    let Q : G × G →* G := (localBlockSumGL F).comp P
    have hfac : diagBlockGL F (d + 1) = Q.comp Δ := MonoidHom.ext fun _ ↦ rfl
    have hstep : groupHomology.map (diagBlockGL F (d + 1))
          (trivResHom (k := k) (diagBlockGL F (d + 1))) n =
        groupHomology.map Δ (trivResHom (k := k) Δ) n ≫
          groupHomology.map Q (trivResHom (k := k) Q) n :=
      (groupHomology_map_congr_triv hfac n).trans
        (groupHomology_map_comp_triv Δ Q n).symm
    have hL : Q.comp (MonoidHom.inl G G) =
        ((localBlockSumGL F).comp (MonoidHom.inl G G)).comp (diagBlockGL F d) :=
      MonoidHom.ext fun x ↦ by simp [Q, P]
    have hR : Q.comp (MonoidHom.inr G G) = (localBlockSumGL F).comp (MonoidHom.inr G G) :=
      MonoidHom.ext fun x ↦ by simp [Q, P]
    have hL' : groupHomology.map (MonoidHom.inl G G) (trivResHom (k := k) (MonoidHom.inl G G)) n ≫
          groupHomology.map Q (trivResHom (k := k) Q) n =
        (d : k) • 𝟙 (groupHomology (Rep.trivial k G k) n) := by
      rw [groupHomology_map_comp_triv, groupHomology_map_congr_triv hL n,
        ← groupHomology_map_comp_triv, groupHomology_map_localBlockSumGL_inl_eq_id,
        Category.comp_id]
      exact ih
    have hR' : groupHomology.map (MonoidHom.inr G G) (trivResHom (k := k) (MonoidHom.inr G G)) n ≫
          groupHomology.map Q (trivResHom (k := k) Q) n =
        𝟙 (groupHomology (Rep.trivial k G k) n) := by
      rw [groupHomology_map_comp_triv, groupHomology_map_congr_triv hR n,
        groupHomology_map_localBlockSumGL_inr_eq_id]
    change groupHomology.map (diagBlockGL F (d + 1))
        (trivResHom (k := k) (diagBlockGL F (d + 1))) n = _
    rw [hstep]
    have hΔ : groupHomology.map Δ (trivResHom (k := k) Δ) n =
        groupHomology.map (MonoidHom.inl G G) (trivResHom (k := k) (MonoidHom.inl G G)) n +
          groupHomology.map (MonoidHom.inr G G) (trivResHom (k := k) (MonoidHom.inr G G)) n :=
      groupHomology_map_diag_eq_inl_add_inr hn hlow
    rw [hΔ, Preadditive.add_comp, hL', hR', Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Restriction of scalars `GL_N(K) →* GL_{d*N}(F)` with respect to an `F`-basis `b : Fin d → K`. -/
def restrictScalarsGL {F K : Type} [Field F] [Field K] [Algebra F K] {d : ℕ}
    (b : Module.Basis (Fin d) F K) (N : ℕ) :
    GL (Fin N) K →* GL (Fin (d * N)) F :=
  let e : (Fin N → K) ≃ₗ[F] (Fin (d * N) → F) :=
    { toFun := fun v idx ↦ b.repr (v (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1
      invFun := fun w j ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm fun c ↦
        w (finProdFinEquiv (c, j)))
      left_inv := fun v ↦ by
        ext j
        dsimp only
        have h : (Finsupp.equivFunOnFinite.symm fun c ↦
            b.repr (v (finProdFinEquiv.symm (finProdFinEquiv (c, j))).2)
              (finProdFinEquiv.symm (finProdFinEquiv (c, j))).1) = b.repr (v j) := by
          ext c
          simp
        rw [h, LinearEquiv.symm_apply_apply]
      right_inv := fun w ↦ by
        ext idx
        obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
        simp
      map_add' := fun v₁ v₂ ↦ by
        ext idx
        simp
      map_smul' := fun r v ↦ by
        ext idx
        simp }
  let toLinEquiv (A : GL (Fin N) K) : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' A.1) (Matrix.toLin' A⁻¹.1)
      (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
  let toGL : ((Fin (d * N) → F) ≃ₗ[F] (Fin (d * N) → F)) →* GL (Fin (d * N)) F :=
    { toFun := fun f ↦
        { val := LinearMap.toMatrix' (f : (Fin (d * N) → F) →ₗ[F] (Fin (d * N) → F))
          inv := LinearMap.toMatrix' (f.symm : (Fin (d * N) → F) →ₗ[F] (Fin (d * N) → F))
          val_inv := by
            rw [← LinearMap.toMatrix'_comp]
            simp
          inv_val := by
            rw [← LinearMap.toMatrix'_comp]
            simp }
      map_one' := Units.ext (by simp)
      map_mul' := fun f g ↦ Units.ext (by
        change LinearMap.toMatrix' ((f : (Fin (d * N) → F) →ₗ[F] (Fin (d * N) → F)).comp
          (g : (Fin (d * N) → F) →ₗ[F] (Fin (d * N) → F))) =
          LinearMap.toMatrix' (f : (Fin (d * N) → F) →ₗ[F] (Fin (d * N) → F)) *
            LinearMap.toMatrix' (g : (Fin (d * N) → F) →ₗ[F] (Fin (d * N) → F))
        rw [LinearMap.toMatrix'_comp]) }
  { toFun := fun A ↦
      toGL ((e.symm.trans ((toLinEquiv A).restrictScalars F)).trans e)
    map_one' := by
      rw [← toGL.map_one]
      congr 1
      ext v
      simp [toLinEquiv]
    map_mul' := fun A B ↦ by
      rw [← toGL.map_mul]
      congr 1
      ext v
      simp [toLinEquiv, Matrix.toLin'_apply, Matrix.mulVec_mulVec] }

/-- On matrices with entries in `F`, `restrictScalarsGL b N` produces `d` identical diagonal blocks
equal to `u`. -/
theorem restrictScalarsGL_map_apply {F K : Type} [Field F] [Field K] [Algebra F K] {d : ℕ}
    (b : Module.Basis (Fin d) F K) (N : ℕ) (u : GL (Fin N) F) (p q : Fin (d * N)) :
    (restrictScalarsGL b N (Matrix.GeneralLinearGroup.map (algebraMap F K) u) :
        Matrix (Fin (d * N)) (Fin (d * N)) F) p q =
      if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1 then
        (u : Matrix (Fin N) (Fin N) F) (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
      else 0 := by
  classical
  obtain ⟨⟨c₁, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c₂, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Equiv.symm_apply_apply]
  change LinearMap.toMatrix' _ (finProdFinEquiv (c₁, i)) (finProdFinEquiv (c₂, j)) = _
  rw [LinearMap.toMatrix'_apply]
  let ej : Fin (d * N) → F := Pi.single (finProdFinEquiv (c₂, j)) (1 : F)
  have hvec : ∀ k : Fin N,
      b.repr.symm (Finsupp.equivFunOnFinite.symm fun c ↦ ej (finProdFinEquiv (c, k))) =
      if k = j then b c₂ else 0 := fun k ↦ by
    by_cases hk : k = j
    · subst hk
      have hs : (Finsupp.equivFunOnFinite.symm fun c ↦ ej (finProdFinEquiv (c, k))) =
          Finsupp.single c₂ (1 : F) := by
        ext c
        by_cases hc : c = c₂
        · subst hc
          simp [ej]
        · simp [ej, Pi.single_apply, finProdFinEquiv.injective.eq_iff, hc]
      simp [hs]
    · have hs : (Finsupp.equivFunOnFinite.symm fun c ↦ ej (finProdFinEquiv (c, k))) = 0 := by
        ext c
        simp [ej, finProdFinEquiv.injective.eq_iff, hk]
      simp [hk, hs]
  change b.repr (((Matrix.GeneralLinearGroup.map (algebraMap F K) u :
      Matrix (Fin N) (Fin N) K).mulVec fun k ↦
        b.repr.symm (Finsupp.equivFunOnFinite.symm fun c ↦ ej (finProdFinEquiv (c, k))))
      (finProdFinEquiv.symm (finProdFinEquiv (c₁, i))).2)
      (finProdFinEquiv.symm (finProdFinEquiv (c₁, i))).1 = _
  rw [Equiv.symm_apply_apply]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [hvec, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change b.repr (algebraMap F K (u i j) * b c₂) c₁ = _
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hc : c₁ = c₂
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

end IteratedBlockAndRestriction

end PaperLib.Algebra.KTheory.QuillenFiniteField.StableBlockHomology
