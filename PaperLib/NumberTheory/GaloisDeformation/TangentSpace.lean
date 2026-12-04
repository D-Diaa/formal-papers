module

public import PaperLib.NumberTheory.GaloisDeformation.Schlessinger
public import PaperLib.RepresentationTheory.GaloisDeformation.MazurTangent

/-!
# Schlessinger's Intrinsic Tangent Space and Mazur Cotangent Duality

Building on the dual-number calculus and Schlessinger's conditions in
`PaperLib.NumberTheory.GaloisDeformation.Schlessinger` and Mazur's reduced tangent module
`Ideal.ReducedTangent` in `PaperLib.RepresentationTheory.GaloisDeformation.MazurTangent`, this
module constructs the intrinsic $k$-vector space structure on the tangent space
$t_F = F(k[\varepsilon])$ of any predeformation functor satisfying $(H_2)$, proves functoriality
of differentials, and establishes Mazur cotangent duality for corepresentable functors:

1. **Intrinsic $k$-vector space on `TangentSpace F` (`TauCeti.Deformation`)**: the canonical pair
   equivalence `dualNumbersPairEquiv` ($\Psi_{F, A'} : F(A' \times_k k[\varepsilon])
   \xrightarrow{\sim} F(A') \times F(k[\varepsilon])$), the intrinsic `AddCommGroup` and `Module k`
   instances built from `fromResidueDualNumbers`, `scaleDualNumbers`, and `addDualNumbers`,
   Schlessinger's Condition $(H_3)$ (`SatisfiesH3`, finite-dimensionality of `TangentSpace F` over
   $k$ with positive and negative witnesses), and functorial $k$-linear differentials
   `tangentLinearMap` and `tangentLinearEquiv`.
2. **Corepresentable functors and Mazur cotangent duality (`TauCeti.Deformation`)**: the covariant
   corepresentable functor `corepFunctor R` ($\mathrm{Hom}_{\mathcal{C}_\Lambda}(R, -)$) with
   `IsPredeformationFunctor` and `PreservesSurjectivePullbacks` instances over arbitrary $\Lambda$,
   and, when $\Lambda = k$, Mazur's canonical $k$-linear cotangent duality isomorphism
   `corepTangentLinearEquiv : TangentSpace (corepFunctor R) ≃ₗ[k]
   (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k` together with naturality along morphisms
   in `ArtinLocalAlg k k` and the cotangent dimension identity under `Module.Finite`.

## Main declarations

- `TauCeti.Deformation.dualNumbersPairEquiv`,
  `TauCeti.Deformation.instAddCommGroupTangentSpace`, `TauCeti.Deformation.instModuleTangentSpace`,
  `TauCeti.Deformation.SatisfiesH3`, `TauCeti.Deformation.maximalIdealSeqFunctor`,
  `TauCeti.Deformation.maximalIdealSeqTangentLinearEquiv`,
  `TauCeti.Deformation.not_satisfiesH3_maximalIdealSeqFunctor`,
  `TauCeti.Deformation.tangentLinearMap`, `TauCeti.Deformation.tangentLinearEquiv`
- `TauCeti.Deformation.corepFunctor`, `TauCeti.Deformation.instIsPredeformationFunctorCorepFunctor`,
  `TauCeti.Deformation.instPreservesSurjectivePullbacksCorepFunctor`,
  `TauCeti.Deformation.sub_algebraMap_augmentation_mem_maximalIdeal`,
  `TauCeti.Deformation.corepTangentLinearEquiv`,
  `TauCeti.Deformation.corepTangentLinearEquiv_naturality`,
  `TauCeti.Deformation.finrank_tangentSpace_corepFunctor`
-/

public section

open CategoryTheory Limits IsLocalRing DualNumber TrivSqZeroExt

namespace TauCeti.Deformation

/-! ### Schlessinger's intrinsic $k$-vector space `TangentSpace F` -/

section IntrinsicTangentSpace

universe u v w

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Under $(H_0)$ and $(H_2)$, canonical bijection $\Psi_{F, A'} : F(A' \times_k k[\varepsilon])
\xrightarrow{\sim} F(A') \times F(k[\varepsilon])$. -/
@[expose] noncomputable def dualNumbersPairEquiv (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] (A' : ArtinLocalAlg Λ k) :
    F.obj (ArtinLocalAlg.pullback (ArtinLocalAlg.toResidue A')
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective _)) ≃
      F.obj A' × F.obj (ArtinLocalAlg.dualNumbers Λ k) :=
  (Equiv.ofBijective _ (SatisfiesH2.bijective_dualNumbers (F := F) A')).trans
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, Subsingleton.elim _ _⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Evaluation of `dualNumbersPairEquiv` via projections. -/
@[simp, grind =]
theorem dualNumbersPairEquiv_apply (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] (A' : ArtinLocalAlg Λ k)
    (w : F.obj (ArtinLocalAlg.pullback (ArtinLocalAlg.toResidue A')
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective _))) :
    dualNumbersPairEquiv F A' w =
      (F.map (ArtinLocalAlg.pullbackFst (ArtinLocalAlg.toResidue A')
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
        (ArtinLocalAlg.toResidue_surjective _)) w,
       F.map (ArtinLocalAlg.pullbackSnd (ArtinLocalAlg.toResidue A')
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
        (ArtinLocalAlg.toResidue_surjective _)) w) := rfl

/-- First projection of `(dualNumbersPairEquiv F A').symm p` recovers `p.1`. -/
@[simp]
theorem map_pullbackFst_dualNumbersPairEquiv_symm (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] (A' : ArtinLocalAlg Λ k)
    (p : F.obj A' × F.obj (ArtinLocalAlg.dualNumbers Λ k)) :
    F.map (ArtinLocalAlg.pullbackFst (ArtinLocalAlg.toResidue A')
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective _)) ((dualNumbersPairEquiv F A').symm p) = p.1 :=
  congrArg Prod.fst ((dualNumbersPairEquiv F A').apply_symm_apply p)

/-- Second projection of `(dualNumbersPairEquiv F A').symm p` recovers `p.2`. -/
@[simp]
theorem map_pullbackSnd_dualNumbersPairEquiv_symm (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] (A' : ArtinLocalAlg Λ k)
    (p : F.obj A' × F.obj (ArtinLocalAlg.dualNumbers Λ k)) :
    F.map (ArtinLocalAlg.pullbackSnd (ArtinLocalAlg.toResidue A')
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective _)) ((dualNumbersPairEquiv F A').symm p) = p.2 :=
  congrArg Prod.snd ((dualNumbersPairEquiv F A').apply_symm_apply p)

/-- Key transport lemma: for any lift $\langle u, v \rangle : X \longrightarrow D_2$, the unique
element of $F(D_2)$ with projections $(F(u)(x), F(v)(x))$ is $F(\langle u, v \rangle)(x)$. -/
theorem dualNumbersPairEquiv_symm_map_lift (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] {X : ArtinLocalAlg Λ k}
    (u v : X ⟶ ArtinLocalAlg.dualNumbers Λ k) (x : F.obj X) :
    (dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm (F.map u x, F.map v x) =
      F.map (ArtinLocalAlg.dualNumbersPullbackLift u v) x := by
  apply (dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).injective
  rw [Equiv.apply_symm_apply]
  change (F.map u x, F.map v x) =
    (F.map (ArtinLocalAlg.dualNumbersPullbackFst Λ k)
      (F.map (ArtinLocalAlg.dualNumbersPullbackLift u v) x),
     F.map (ArtinLocalAlg.dualNumbersPullbackSnd Λ k)
      (F.map (ArtinLocalAlg.dualNumbersPullbackLift u v) x))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ArtinLocalAlg.dualNumbersPullbackLift_fst, ArtinLocalAlg.dualNumbersPullbackLift_snd]

/-- Intrinsic zero element $0_{t_F} = F(\iota_0)(*_F)$ on `TangentSpace F`. -/
noncomputable instance instZeroTangentSpace (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] : Zero (TangentSpace F) where
  zero := ⟨F.map (ArtinLocalAlg.fromResidueDualNumbers Λ k) (residuePoint F)⟩

/-- Intrinsic addition $v_1 + v_2 = F(\alpha)(\Psi_{F, k[\varepsilon]}^{-1}(v_1, v_2))$ on
`TangentSpace F`. -/
noncomputable instance instAddTangentSpace (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] : Add (TangentSpace F) where
  add v₁ v₂ := ⟨F.map (ArtinLocalAlg.addDualNumbers Λ k)
    ((dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
      (v₁.val, v₂.val))⟩

/-- Underlying dual-number element of `0 : TangentSpace F`. -/
@[simp, grind =]
theorem TangentSpace.toDualNumbers_zero (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] :
    (0 : TangentSpace F).val =
      F.map (ArtinLocalAlg.fromResidueDualNumbers Λ k) (residuePoint F) := rfl

/-- Underlying dual-number element of `-v` in `TangentSpace F`. -/
@[simp, grind =]
theorem TangentSpace.toDualNumbers_neg (F : ArtinLocalAlg Λ k ⥤ Type w)
    (v : TangentSpace F) :
    (-v).val = F.map (ArtinLocalAlg.scaleDualNumbers Λ (-1 : k)) v.val := rfl

/-- Underlying dual-number element of `v₁ + v₂` in `TangentSpace F`. -/
@[simp, grind =]
theorem TangentSpace.toDualNumbers_add (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] (v₁ v₂ : TangentSpace F) :
    (v₁ + v₂).val =
      F.map (ArtinLocalAlg.addDualNumbers Λ k)
        ((dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
          (v₁.val, v₂.val)) := rfl

private theorem map_toResidue_comp_fromResidue_eq_zero (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] (v : F.obj (ArtinLocalAlg.dualNumbers Λ k)) :
    F.map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k) ≫
      ArtinLocalAlg.fromResidueDualNumbers Λ k) v = (0 : TangentSpace F).val := by
  rw [Functor.map_comp_apply, eq_residuePoint (F.map _ v)]
  rfl

private theorem tangent_add_comm (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] (v₁ v₂ : TangentSpace F) :
    v₁ + v₂ = v₂ + v₁ := by
  ext
  let w : F.obj (ArtinLocalAlg.dualNumbersPullback Λ k) :=
    (dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
      (v₁.val, v₂.val)
  have hw1 : F.map (ArtinLocalAlg.dualNumbersPullbackFst Λ k) w = v₁.val :=
    map_pullbackFst_dualNumbersPairEquiv_symm F _ _
  have hw2 : F.map (ArtinLocalAlg.dualNumbersPullbackSnd Λ k) w = v₂.val :=
    map_pullbackSnd_dualNumbersPairEquiv_symm F _ _
  change F.map (ArtinLocalAlg.addDualNumbers Λ k) w =
    F.map (ArtinLocalAlg.addDualNumbers Λ k)
      ((dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
        (v₂.val, v₁.val))
  rw [← hw2, ← hw1, dualNumbersPairEquiv_symm_map_lift, ← Functor.map_comp_apply,
    ArtinLocalAlg.dualNumbersPullbackLift_swap_comp_add]

private theorem tangent_zero_add (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] (v : TangentSpace F) :
    0 + v = v := by
  ext
  rw [TangentSpace.toDualNumbers_add, ← map_toResidue_comp_fromResidue_eq_zero F v.val]
  have hpair := dualNumbersPairEquiv_symm_map_lift F
    (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k) ≫
      ArtinLocalAlg.fromResidueDualNumbers Λ k)
    (𝟙 (ArtinLocalAlg.dualNumbers Λ k)) v.val
  simp only [Functor.map_id_apply] at hpair
  rw [hpair, ← Functor.map_comp_apply, ArtinLocalAlg.dualNumbersPullbackLift_zero_id_comp_add,
    Functor.map_id_apply]

/-- Intrinsic abelian group structure on `TangentSpace F` for any functor satisfying $(H_0)$ and
$(H_2)$. -/
noncomputable instance instAddCommGroupTangentSpace (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] : AddCommGroup (TangentSpace F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc v₁ v₂ v₃ := by
    ext
    let w₁₂ : F.obj (ArtinLocalAlg.dualNumbersPullback Λ k) :=
      (dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
        (v₁.val, v₂.val)
    let z : F.obj (ArtinLocalAlg.dualNumbersTriplePullback Λ k) :=
      (dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbersPullback Λ k)).symm
        (w₁₂, v₃.val)
    have hz12 : F.map (ArtinLocalAlg.dualNumbersTriplePullbackFst Λ k) z = w₁₂ :=
      map_pullbackFst_dualNumbersPairEquiv_symm F (ArtinLocalAlg.dualNumbersPullback Λ k) _
    have hz3 : F.map (ArtinLocalAlg.dualNumbersTriplePullbackSnd Λ k) z = v₃.val :=
      map_pullbackSnd_dualNumbersPairEquiv_symm F (ArtinLocalAlg.dualNumbersPullback Λ k) _
    have hz1 : F.map (ArtinLocalAlg.dualNumbersTriplePullbackFst Λ k ≫
        ArtinLocalAlg.dualNumbersPullbackFst Λ k) z = v₁.val := by
      rw [Functor.map_comp_apply, hz12]
      exact map_pullbackFst_dualNumbersPairEquiv_symm F (ArtinLocalAlg.dualNumbers Λ k) _
    have hz2 : F.map (ArtinLocalAlg.dualNumbersTriplePullbackFst Λ k ≫
        ArtinLocalAlg.dualNumbersPullbackSnd Λ k) z = v₂.val := by
      rw [Functor.map_comp_apply, hz12]
      exact map_pullbackSnd_dualNumbersPairEquiv_symm F (ArtinLocalAlg.dualNumbers Λ k) _
    have hL : ((v₁ + v₂) + v₃).val =
        F.map (ArtinLocalAlg.dualNumbersPullbackLift
          (ArtinLocalAlg.dualNumbersTriplePullbackFst Λ k ≫ ArtinLocalAlg.addDualNumbers Λ k)
          (ArtinLocalAlg.dualNumbersTriplePullbackSnd Λ k) ≫
          ArtinLocalAlg.addDualNumbers Λ k) z := by
      change F.map (ArtinLocalAlg.addDualNumbers Λ k)
        ((dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
          (F.map (ArtinLocalAlg.addDualNumbers Λ k) w₁₂, v₃.val)) = _
      rw [← hz12, ← hz3, ← Functor.map_comp_apply, dualNumbersPairEquiv_symm_map_lift,
        ← Functor.map_comp_apply]
    have hR : (v₁ + (v₂ + v₃)).val =
        F.map (ArtinLocalAlg.dualNumbersPullbackLift
          (ArtinLocalAlg.dualNumbersTriplePullbackFst Λ k ≫
            ArtinLocalAlg.dualNumbersPullbackFst Λ k)
          (ArtinLocalAlg.dualNumbersPullbackLift
            (ArtinLocalAlg.dualNumbersTriplePullbackFst Λ k ≫
              ArtinLocalAlg.dualNumbersPullbackSnd Λ k)
            (ArtinLocalAlg.dualNumbersTriplePullbackSnd Λ k) ≫
            ArtinLocalAlg.addDualNumbers Λ k) ≫
          ArtinLocalAlg.addDualNumbers Λ k) z := by
      have h23 : (v₂ + v₃).val =
          F.map (ArtinLocalAlg.dualNumbersPullbackLift
            (ArtinLocalAlg.dualNumbersTriplePullbackFst Λ k ≫
              ArtinLocalAlg.dualNumbersPullbackSnd Λ k)
            (ArtinLocalAlg.dualNumbersTriplePullbackSnd Λ k) ≫
            ArtinLocalAlg.addDualNumbers Λ k) z := by
        change F.map (ArtinLocalAlg.addDualNumbers Λ k)
          ((dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
            (v₂.val, v₃.val)) = _
        rw [← hz2, ← hz3, dualNumbersPairEquiv_symm_map_lift, ← Functor.map_comp_apply]
      change F.map (ArtinLocalAlg.addDualNumbers Λ k)
        ((dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
          (v₁.val, (v₂ + v₃).val)) = _
      rw [← hz1, h23, dualNumbersPairEquiv_symm_map_lift, ← Functor.map_comp_apply]
    exact hL.trans ((congrArg (fun φ ↦ F.map φ z) ArtinLocalAlg.addDualNumbers_assoc).trans hR.symm)
  zero_add := by exact tangent_zero_add F
  add_zero v := by exact (tangent_add_comm F v 0).trans (tangent_zero_add F v)
  neg_add_cancel v := by
    rw [tangent_add_comm]
    ext
    rw [TangentSpace.toDualNumbers_add, TangentSpace.toDualNumbers_neg]
    have hpair := dualNumbersPairEquiv_symm_map_lift F
      (𝟙 (ArtinLocalAlg.dualNumbers Λ k)) (ArtinLocalAlg.scaleDualNumbers Λ (-1 : k)) v.val
    simp only [Functor.map_id_apply] at hpair
    rw [hpair, ← Functor.map_comp_apply, ArtinLocalAlg.dualNumbersPullbackLift_id_neg_comp_add]
    exact map_toResidue_comp_fromResidue_eq_zero F v.val
  add_comm := by exact tangent_add_comm F

/-- Intrinsic $k$-vector space structure on `TangentSpace F` for any functor satisfying $(H_0)$ and
$(H_2)$. -/
noncomputable instance instModuleTangentSpace (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] : Module k (TangentSpace F) where
  one_smul v := by
    ext
    rw [TangentSpace.smul_val, ArtinLocalAlg.scaleDualNumbers_one, Functor.map_id_apply]
  mul_smul c₁ c₂ v := by
    ext
    rw [TangentSpace.smul_val, TangentSpace.smul_val,
      TangentSpace.smul_val, ArtinLocalAlg.scaleDualNumbers_mul, Functor.map_comp_apply]
  smul_zero c := by
    ext
    rw [TangentSpace.smul_val, TangentSpace.toDualNumbers_zero,
      ← Functor.map_comp_apply, ArtinLocalAlg.fromResidueDualNumbers_comp_scaleDualNumbers]
  smul_add c v₁ v₂ := by
    ext
    let w : F.obj (ArtinLocalAlg.dualNumbersPullback Λ k) :=
      (dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
        (v₁.val, v₂.val)
    have hw1 : F.map (ArtinLocalAlg.dualNumbersPullbackFst Λ k) w = v₁.val :=
      map_pullbackFst_dualNumbersPairEquiv_symm F _ _
    have hw2 : F.map (ArtinLocalAlg.dualNumbersPullbackSnd Λ k) w = v₂.val :=
      map_pullbackSnd_dualNumbersPairEquiv_symm F _ _
    change F.map (ArtinLocalAlg.scaleDualNumbers Λ c)
      (F.map (ArtinLocalAlg.addDualNumbers Λ k) w) =
      F.map (ArtinLocalAlg.addDualNumbers Λ k)
        ((dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
          (F.map (ArtinLocalAlg.scaleDualNumbers Λ c) v₁.val,
           F.map (ArtinLocalAlg.scaleDualNumbers Λ c) v₂.val))
    rw [← hw1, ← hw2, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, dualNumbersPairEquiv_symm_map_lift, ← Functor.map_comp_apply,
      ArtinLocalAlg.addDualNumbers_comp_scaleDualNumbers]
  add_smul c₁ c₂ v := by
    ext
    rw [TangentSpace.smul_val, TangentSpace.toDualNumbers_add,
      TangentSpace.smul_val, TangentSpace.smul_val,
      dualNumbersPairEquiv_symm_map_lift, ← Functor.map_comp_apply,
      ArtinLocalAlg.dualNumbersPullbackLift_scale_comp_add]
  zero_smul v := by
    ext
    rw [TangentSpace.smul_val, ArtinLocalAlg.scaleDualNumbers_zero]
    exact map_toResidue_comp_fromResidue_eq_zero F v.val

/-- Schlessinger's Condition $(H_3)$: the intrinsic $k$-vector space `TangentSpace F` is
finite-dimensional (`Module.Finite k`) over $k$. -/
class SatisfiesH3 (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] : Prop where
  /-- Finite-dimensionality of `TangentSpace F` over $k$. -/
  finite_tangentSpace : Module.Finite k (TangentSpace F)

/-- Unfolding iff for `SatisfiesH3`. -/
@[simp, grind =]
theorem satisfiesH3_iff (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] :
    SatisfiesH3 F ↔ Module.Finite k (TangentSpace F) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Automatic `Module.Finite k (TangentSpace F)` instance from `[SatisfiesH3 F]`. -/
instance instModuleFiniteTangentSpace (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] [SatisfiesH3 F] :
    Module.Finite k (TangentSpace F) :=
  SatisfiesH3.finite_tangentSpace

/-- Functorial $k$-linear differential $d\eta : t_F \longrightarrow t_G$ induced by a natural
transformation $\eta : F \Longrightarrow G$ between functors satisfying $(H_0)$ and $(H_2)$. -/
@[expose] noncomputable def tangentLinearMap {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F]
    [IsPredeformationFunctor G] [SatisfiesH2 G] (η : F ⟶ G) :
    TangentSpace F →ₗ[k] TangentSpace G where
  toFun v := ⟨η.app (ArtinLocalAlg.dualNumbers Λ k) v.val⟩
  map_add' v₁ v₂ := by
    ext
    let D := ArtinLocalAlg.dualNumbers Λ k
    let w : F.obj (ArtinLocalAlg.dualNumbersPullback Λ k) :=
      (dualNumbersPairEquiv F D).symm (v₁.val, v₂.val)
    have hw : dualNumbersPairEquiv G D (η.app (ArtinLocalAlg.dualNumbersPullback Λ k) w) =
        (η.app D v₁.val, η.app D v₂.val) := by
      have hnat := pullbackComparison_naturality η (ArtinLocalAlg.toResidue D)
        (ArtinLocalAlg.toResidue D) (ArtinLocalAlg.toResidue_surjective _) w
      refine hnat.trans ?_
      rw [pullbackComparison_fst, pullbackComparison_snd,
        map_pullbackFst_dualNumbersPairEquiv_symm, map_pullbackSnd_dualNumbersPairEquiv_symm]
    have hsymm : (dualNumbersPairEquiv G D).symm
        (η.app D v₁.val, η.app D v₂.val) =
        η.app (ArtinLocalAlg.dualNumbersPullback Λ k) w :=
      (congrArg (dualNumbersPairEquiv G D).symm hw.symm).trans
        ((dualNumbersPairEquiv G D).symm_apply_apply
          (η.app (ArtinLocalAlg.dualNumbersPullback Λ k) w))
    change η.app D (F.map (ArtinLocalAlg.addDualNumbers Λ k) w) =
      G.map (ArtinLocalAlg.addDualNumbers Λ k)
        ((dualNumbersPairEquiv G D).symm (η.app D v₁.val, η.app D v₂.val))
    rw [hsymm]
    exact NatTrans.naturality_apply η (ArtinLocalAlg.addDualNumbers Λ k) w
  map_smul' c v := by
    ext
    exact NatTrans.naturality_apply η (ArtinLocalAlg.scaleDualNumbers Λ c) v.val

/-- Underlying dual-number value of `tangentLinearMap`. -/
@[simp, grind =]
theorem tangentLinearMap_apply_toDualNumbers {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F]
    [IsPredeformationFunctor G] [SatisfiesH2 G] (η : F ⟶ G) (v : TangentSpace F) :
    (tangentLinearMap η v).val =
      η.app (ArtinLocalAlg.dualNumbers Λ k) v.val := rfl

/-- The differential of the identity natural transformation is the identity $k$-linear map. -/
@[simp]
theorem tangentLinearMap_id (F : ArtinLocalAlg Λ k ⥤ Type w)
    [IsPredeformationFunctor F] [SatisfiesH2 F] :
    tangentLinearMap (𝟙 F) = LinearMap.id := by
  ext v
  simp

/-- Functoriality of `tangentLinearMap` under vertical composition of natural transformations. -/
@[simp]
theorem tangentLinearMap_comp {F G H : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F]
    [IsPredeformationFunctor G] [SatisfiesH2 G]
    [IsPredeformationFunctor H] [SatisfiesH2 H] (η : F ⟶ G) (θ : G ⟶ H) :
    tangentLinearMap (η ≫ θ) = (tangentLinearMap θ).comp (tangentLinearMap η) := by
  ext v
  simp

/-- Functorial $k$-linear equivalence $t_F \simeq_k t_G$ induced by a natural isomorphism
$\eta : F \cong G$ between functors satisfying $(H_0)$ and $(H_2)$. -/
@[expose] noncomputable def tangentLinearEquiv {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F]
    [IsPredeformationFunctor G] [SatisfiesH2 G] (η : F ≅ G) :
    TangentSpace F ≃ₗ[k] TangentSpace G :=
  LinearEquiv.ofLinearMap (tangentLinearMap η.hom) (tangentLinearMap η.inv)
    (by rw [← tangentLinearMap_comp, η.inv_hom_id, tangentLinearMap_id])
    (by rw [← tangentLinearMap_comp, η.hom_inv_id, tangentLinearMap_id])

/-- Forward evaluation of `tangentLinearEquiv`. -/
@[simp, grind =]
theorem tangentLinearEquiv_apply {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F]
    [IsPredeformationFunctor G] [SatisfiesH2 G] (η : F ≅ G) (v : TangentSpace F) :
    tangentLinearEquiv η v = tangentLinearMap η.hom v := rfl

/-- Inverse evaluation of `tangentLinearEquiv`. -/
@[simp, grind =]
theorem tangentLinearEquiv_symm_apply {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F]
    [IsPredeformationFunctor G] [SatisfiesH2 G] (η : F ≅ G) (w : TangentSpace G) :
    (tangentLinearEquiv η).symm w = tangentLinearMap η.inv w := rfl

/-- Explicit $1$-dimensional $k$-linear isomorphism `TangentSpace maximalIdealFunctor ≃ₗ[k] k`
sending $b\varepsilon \in \mathfrak{m}_{k[\varepsilon]}$ to $b \in k$. -/
@[expose] noncomputable def maximalIdealTangentLinearEquiv :
    TangentSpace (maximalIdealFunctor (Λ := Λ) (k := k)) ≃ₗ[k] k where
  toFun v :=
    ((v.val : IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbers Λ k).obj.left).1 :
      k[ε]).snd
  invFun b :=
    let D := ArtinLocalAlg.dualNumbers Λ k
    ⟨(⟨(inr b : k[ε]), ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mpr (fst_inr k b)⟩ :
      IsLocalRing.maximalIdeal D.obj.left)⟩
  map_add' v₁ v₂ := by
    let D := ArtinLocalAlg.dualNumbers Λ k
    let x₁ : IsLocalRing.maximalIdeal D.obj.left := v₁.val
    let x₂ : IsLocalRing.maximalIdeal D.obj.left := v₂.val
    have hfg : (ArtinLocalAlg.toResidue D).hom.left.hom x₁.1 =
        (ArtinLocalAlg.toResidue D).hom.left.hom x₂.1 := by
      rw [ArtinLocalAlg.toResidue_dualNumbers_apply, ArtinLocalAlg.toResidue_dualNumbers_apply,
        ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp x₁.2,
        ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp x₂.2]
    let z : (ArtinLocalAlg.dualNumbersPullback Λ k).obj.left := ⟨(x₁.1, x₂.1), hfg⟩
    have hz_mem : z ∈ IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbersPullback Λ k).obj.left :=
      (ArtinLocalAlg.mem_maximalIdeal_pullback_iff _).mpr x₁.2
    let wz : (maximalIdealFunctor (Λ := Λ) (k := k)).obj (ArtinLocalAlg.dualNumbersPullback Λ k) :=
      (⟨z, hz_mem⟩ : IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbersPullback Λ k).obj.left)
    have hpair : (dualNumbersPairEquiv (maximalIdealFunctor (Λ := Λ) (k := k)) D).symm
        (v₁.val, v₂.val) = wz := by
      apply (dualNumbersPairEquiv (maximalIdealFunctor (Λ := Λ) (k := k)) D).injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact (ArtinLocalAlg.pullbackFst_hom_left_hom_apply _ _ _ z).symm
      · exact (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply _ _ _ z).symm
    change (((v₁ + v₂).val : IsLocalRing.maximalIdeal D.obj.left).1 : k[ε]).snd =
      (x₁.1 : k[ε]).snd + (x₂.1 : k[ε]).snd
    rw [TangentSpace.toDualNumbers_add, hpair]
    change ((ArtinLocalAlg.addDualNumbers Λ k).hom.left.hom z : k[ε]).snd = _
    rw [ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, snd_add, snd_inl, snd_inr, zero_add]
  map_smul' c v := by
    let D := ArtinLocalAlg.dualNumbers Λ k
    let x : IsLocalRing.maximalIdeal D.obj.left := v.val
    change (((c • v).val : IsLocalRing.maximalIdeal D.obj.left).1 : k[ε]).snd =
      c * (x.1 : k[ε]).snd
    change ((ArtinLocalAlg.scaleDualNumbers Λ c).hom.left.hom x.1 : k[ε]).snd = _
    rw [ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr, snd_add, snd_inl, snd_inr, zero_add]
  left_inv v := by
    let x : IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbers Λ k).obj.left := v.val
    apply TangentSpace.ext
    apply Subtype.ext
    change (inr (x.1 : k[ε]).snd : k[ε]) = (x.1 : k[ε])
    have heq := inl_fst_add_inr_snd_eq (x.1 : k[ε])
    rw [ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp x.2, inl_zero, zero_add] at heq
    exact heq
  right_inv b := snd_inr k b

/-- Positive witness: `maximalIdealFunctor` satisfies Condition $(H_3)$ ($\dim_k t = 1$). -/
instance instSatisfiesH3MaximalIdealFunctor :
    SatisfiesH3 (maximalIdealFunctor (Λ := Λ) (k := k)) where
  finite_tangentSpace := Module.Finite.equiv maximalIdealTangentLinearEquiv.symm

/-- Sequence witness functor $A \mapsto (\mathbb{N} \to \mathfrak{m}_A)$ satisfying $(H_0)$ and
`PreservesSurjectivePullbacks` (hence $(H_1)$, $(H_2)$, and $(H_4)$) while failing $(H_3)$. -/
@[expose] def maximalIdealSeqFunctor : ArtinLocalAlg Λ k ⥤ Type v where
  obj A := ℕ → IsLocalRing.maximalIdeal A.obj.left
  map f := TypeCat.ofHom fun s i ↦ maximalIdealFunctor.map f (s i)

/-- Coordinatewise action of `maximalIdealSeqFunctor` on morphisms. -/
@[simp, grind =]
theorem maximalIdealSeqFunctor_map_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (s : (maximalIdealSeqFunctor (Λ := Λ) (k := k)).obj A) (i : ℕ) :
    (maximalIdealSeqFunctor (Λ := Λ) (k := k)).map f s i =
      maximalIdealFunctor.map f (s i) := rfl

/-- `maximalIdealSeqFunctor` satisfies Condition $(H_0)$ since $\mathfrak{m}_k = 0$. -/
instance instIsPredeformationFunctorMaximalIdealSeqFunctor :
    IsPredeformationFunctor (maximalIdealSeqFunctor (Λ := Λ) (k := k)) where
  nonempty_residue := ⟨fun _ ↦ 0⟩
  subsingleton_residue := ⟨fun s₁ s₂ ↦ funext fun i ↦
    @Subsingleton.elim _ instIsPredeformationFunctorMaximalIdealFunctor.2 (s₁ i) (s₂ i)⟩

/-- `maximalIdealSeqFunctor` preserves all surjective pullbacks (hence satisfies $(H_1)$, $(H_2)$,
and $(H_4)$). -/
instance instPreservesSurjectivePullbacksMaximalIdealSeqFunctor :
    PreservesSurjectivePullbacks (maximalIdealSeqFunctor (Λ := Λ) (k := k)) where
  bijective_pullbackComparison {A' A'' _} f g hg := by
    let e := Equiv.ofBijective _ (PreservesSurjectivePullbacks.bijective_pullbackComparison
      (F := maximalIdealFunctor (Λ := Λ) (k := k)) f g hg)
    refine ⟨fun w₁ w₂ h ↦ funext fun i ↦ e.injective (FiberProductSet.ext
      (congrFun (congrArg (fun p ↦ p.1.1) h) i)
      (congrFun (congrArg (fun p ↦ p.1.2) h) i)), fun ⟨⟨u', u''⟩, huv⟩ ↦ ?_⟩
    refine ⟨fun i ↦ e.symm ⟨(u' i, u'' i), congrFun huv i⟩, FiberProductSet.ext
      (funext fun i ↦ congrArg (fun p ↦ p.1.1) (e.apply_symm_apply _))
      (funext fun i ↦ congrArg (fun p ↦ p.1.2) (e.apply_symm_apply _))⟩

private def maximalIdealSeqProj (i : ℕ) :
    maximalIdealSeqFunctor (Λ := Λ) (k := k) ⟶ maximalIdealFunctor (Λ := Λ) (k := k) where
  app _ := TypeCat.ofHom fun s ↦ s i

/-- Explicit $k$-linear isomorphism `TangentSpace maximalIdealSeqFunctor ≃ₗ[k] (ℕ → k)` sending
$(b_i \varepsilon)_{i \in \mathbb{N}}$ to $(b_i)_{i \in \mathbb{N}}$. -/
noncomputable def maximalIdealSeqTangentLinearEquiv :
    TangentSpace (maximalIdealSeqFunctor (Λ := Λ) (k := k)) ≃ₗ[k] (ℕ → k) :=
  { LinearMap.pi fun i : ℕ ↦
      maximalIdealTangentLinearEquiv.toLinearMap.comp
        (tangentLinearMap (maximalIdealSeqProj (Λ := Λ) (k := k) i)) with
    invFun := fun b ↦ ⟨fun i ↦ (maximalIdealTangentLinearEquiv.symm (b i)).val⟩
    left_inv := fun v ↦ by
      ext : 1
      funext i
      exact congrArg TangentSpace.val
        (maximalIdealTangentLinearEquiv.symm_apply_apply ⟨v.val i⟩)
    right_inv := fun b ↦ funext fun i ↦
      (maximalIdealTangentLinearEquiv (Λ := Λ) (k := k)).apply_symm_apply (b i) }

/-- Coordinatewise evaluation of `maximalIdealSeqTangentLinearEquiv`. -/
@[simp, grind =]
theorem maximalIdealSeqTangentLinearEquiv_apply
    (v : TangentSpace (maximalIdealSeqFunctor (Λ := Λ) (k := k))) (i : ℕ) :
    maximalIdealSeqTangentLinearEquiv v i =
      maximalIdealTangentLinearEquiv (Λ := Λ) (k := k) ⟨v.val i⟩ := (rfl)

/-- Coordinatewise dual-number evaluation of `(maximalIdealSeqTangentLinearEquiv).symm`. -/
@[simp, grind =]
theorem maximalIdealSeqTangentLinearEquiv_symm_apply_toDualNumbers (b : ℕ → k) (i : ℕ) :
    ((maximalIdealSeqTangentLinearEquiv (Λ := Λ) (k := k)).symm b).val i =
      ((maximalIdealTangentLinearEquiv (Λ := Λ) (k := k)).symm (b i)).val := (rfl)

/-- Negative non-tautology witness: `maximalIdealSeqFunctor` satisfies $(H_0)$ and
`PreservesSurjectivePullbacks` (hence $(H_1)$, $(H_2)$, and $(H_4)$), yet fails Condition $(H_3)$
because its tangent space is isomorphic to $\mathbb{N} \to k$. -/
theorem not_satisfiesH3_maximalIdealSeqFunctor :
    ¬ SatisfiesH3 (maximalIdealSeqFunctor (Λ := Λ) (k := k)) := fun h ↦ by
  have := h.finite_tangentSpace
  have hfin : Module.Finite k (ℕ → k) :=
    Module.Finite.equiv (maximalIdealSeqTangentLinearEquiv (Λ := Λ) (k := k))
  exact hfin.not_linearIndependent_of_infinite _ (Pi.linearIndependent_single_one ℕ k)

end IntrinsicTangentSpace

/-! ### Corepresentable functors and Mazur cotangent duality -/

section Corepresentable

universe u v

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- The covariant corepresentable functor $h_R = \mathrm{Hom}_{\mathcal{C}_\Lambda}(R, -) :
\mathcal{C}_\Lambda \longrightarrow \mathsf{Set}$ sending $A \mapsto (R \longrightarrow A)$. -/
@[expose] def corepFunctor (R : ArtinLocalAlg Λ k) : ArtinLocalAlg Λ k ⥤ Type v :=
  coyoneda.obj (Opposite.op R)

/-- Action of `corepFunctor R` on morphisms by postcomposition. -/
@[simp, grind =]
theorem corepFunctor_map_apply (R : ArtinLocalAlg Λ k) {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) (φ : (corepFunctor R).obj A) :
    (corepFunctor R).map f φ = φ ≫ f := rfl

/-- Contravariant functoriality $h_S \Longrightarrow h_R$ induced by a morphism $f : R \to S$ in
`ArtinLocalAlg Λ k`. -/
@[expose] def corepFunctorMap {R S : ArtinLocalAlg Λ k} (f : R ⟶ S) :
    corepFunctor S ⟶ corepFunctor R :=
  coyoneda.map (Opposite.op f)

/-- Evaluation of `corepFunctorMap f` by precomposition with `f`. -/
@[simp, grind =]
theorem corepFunctorMap_app_apply {R S A : ArtinLocalAlg Λ k} (f : R ⟶ S)
    (φ : (corepFunctor S).obj A) :
    (corepFunctorMap f).app A φ = f ≫ φ := rfl

/-- Every corepresentable functor $h_R$ satisfies Condition $(H_0)$ because `residue Λ k` is
terminal (`ArtinLocalAlg.isTerminalResidue`). -/
instance instIsPredeformationFunctorCorepFunctor (R : ArtinLocalAlg Λ k) :
    IsPredeformationFunctor (corepFunctor R) where
  nonempty_residue := ⟨ArtinLocalAlg.toResidue R⟩
  subsingleton_residue :=
    ⟨fun f g ↦ (ArtinLocalAlg.isTerminalResidue Λ k).hom_ext f g⟩

/-- Every corepresentable functor $h_R$ satisfies `PreservesSurjectivePullbacks` (and hence
$(H_1)$, $(H_2)$, and $(H_4)$) by the pullback universal property `ArtinLocalAlg.isPullback`. -/
instance instPreservesSurjectivePullbacksCorepFunctor (R : ArtinLocalAlg Λ k) :
    PreservesSurjectivePullbacks (corepFunctor R) where
  bijective_pullbackComparison f g hg := by
    refine ⟨fun φ₁ φ₂ h ↦ ?_, fun ⟨⟨u, v⟩, huv⟩ ↦ ?_⟩
    · exact ArtinLocalAlg.hom_pullback_ext hg
        (congrArg (fun p ↦ p.1.1) h) (congrArg (fun p ↦ p.1.2) h)
    · refine ⟨ArtinLocalAlg.pullbackLift hg u v huv, ?_⟩
      ext
      · exact ArtinLocalAlg.pullbackLift_fst hg u v huv
      · exact ArtinLocalAlg.pullbackLift_snd hg u v huv

end Corepresentable

section MazurCotangentDuality

universe u

variable {k : Type u} [Field k]

private def corepDualNumbersToReducedTangent (R : ArtinLocalAlg k k)
    (φ : R ⟶ ArtinLocalAlg.dualNumbers k k) :
    (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k :=
  let ψ : R.obj.left →ₐ[k] k[ε] := φ.hom.left.hom
  Ideal.Cotangent.lift
    { toFun := fun x ↦ (ψ x.1).snd
      map_add' := fun x y ↦ by
        change (ψ (x.1 + y.1)).snd = (ψ x.1).snd + (ψ y.1).snd
        rw [map_add]
        rfl
      map_smul' := fun c x ↦ by
        change (ψ (c • x.1)).snd = c * (ψ x.1).snd
        rw [map_smul]
        rfl }
    fun x y ↦ by
      have hfst (z : IsLocalRing.maximalIdeal R.obj.left) : (ψ z.1).fst = 0 :=
        (ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff (Λ := k) (x := φ.hom.left.hom z.1)).mp <| by
          rw [← ArtinLocalAlg.augmentation_eq_zero_iff, ArtinLocalAlg.augmentation_hom_apply,
            ArtinLocalAlg.augmentation_eq_zero_iff]
          exact z.2
      change (ψ (x.1 * y.1)).snd = 0
      rw [map_mul, DualNumber.snd_mul, hfst x, hfst y, zero_mul, mul_zero, add_zero]

/-- Subtracting the scalar image of the augmentation lands in the maximal ideal of `R`. -/
theorem sub_algebraMap_augmentation_mem_maximalIdeal (R : ArtinLocalAlg k k) (r : R.obj.left) :
    r - algebraMap k R.obj.left (R.augmentation r) ∈ IsLocalRing.maximalIdeal R.obj.left := by
  rw [← ArtinLocalAlg.augmentation_eq_zero_iff, map_sub, AlgHom.commutes]
  exact sub_self (R.augmentation r)

private def reducedTangentDerivation (R : ArtinLocalAlg k k)
    (ℓ : (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k) :
    R.obj.left →ₗ[k] k where
  toFun r :=
    ℓ ((IsLocalRing.maximalIdeal R.obj.left).toCotangent
      ⟨r - algebraMap k R.obj.left (R.augmentation r),
        sub_algebraMap_augmentation_mem_maximalIdeal R r⟩)
  map_add' r s := by
    rw [← map_add, ← map_add]
    congr 2
    apply Subtype.ext
    change (r + s) - algebraMap k R.obj.left (R.augmentation (r + s)) =
      (r - algebraMap k R.obj.left (R.augmentation r)) +
        (s - algebraMap k R.obj.left (R.augmentation s))
    rw [map_add, map_add]
    ring
  map_smul' c r := by
    rw [RingHom.id_apply, ← map_smul, ← LinearMap.map_smul_of_tower]
    congr 2
    apply Subtype.ext
    change c • r - algebraMap k R.obj.left (R.augmentation (c • r)) =
      c • (r - algebraMap k R.obj.left (R.augmentation r))
    rw [map_smul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring

private theorem reducedTangentDerivation_one (R : ArtinLocalAlg k k)
    (ℓ : (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k) :
    reducedTangentDerivation R ℓ 1 = 0 := by
  have h0 : (⟨1 - algebraMap k R.obj.left (R.augmentation 1),
      sub_algebraMap_augmentation_mem_maximalIdeal R 1⟩ :
      IsLocalRing.maximalIdeal R.obj.left) = 0 := by
    apply Subtype.ext
    change (1 : R.obj.left) - algebraMap k R.obj.left (R.augmentation 1) = 0
    rw [map_one, map_one, sub_self]
  change ℓ ((IsLocalRing.maximalIdeal R.obj.left).toCotangent _) = 0
  rw [h0, map_zero, map_zero]

private theorem reducedTangentDerivation_mul (R : ArtinLocalAlg k k)
    (ℓ : (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k) (r s : R.obj.left) :
    reducedTangentDerivation R ℓ (r * s) =
      R.augmentation r * reducedTangentDerivation R ℓ s +
        R.augmentation s * reducedTangentDerivation R ℓ r := by
  let m := IsLocalRing.maximalIdeal R.obj.left
  let a := R.augmentation r
  let b := R.augmentation s
  let mr : m := ⟨r - algebraMap k R.obj.left a, sub_algebraMap_augmentation_mem_maximalIdeal R r⟩
  let ms : m := ⟨s - algebraMap k R.obj.left b, sub_algebraMap_augmentation_mem_maximalIdeal R s⟩
  have hcot : m.toCotangent ⟨r * s - algebraMap k R.obj.left (R.augmentation (r * s)),
      sub_algebraMap_augmentation_mem_maximalIdeal R (r * s)⟩ =
      a • m.toCotangent ms + b • m.toCotangent mr := by
    rw [← LinearMap.map_smul_of_tower, ← LinearMap.map_smul_of_tower, ← map_add, m.toCotangent_eq]
    have hval :
        (r * s - algebraMap k R.obj.left (R.augmentation (r * s))) -
          (a • (s - algebraMap k R.obj.left b) + b • (r - algebraMap k R.obj.left a)) =
          mr.1 * ms.1 := by
      change (r * s - algebraMap k R.obj.left (R.augmentation (r * s))) -
        (a • (s - algebraMap k R.obj.left b) + b • (r - algebraMap k R.obj.left a)) =
        (r - algebraMap k R.obj.left a) * (s - algebraMap k R.obj.left b)
      rw [map_mul, Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    change (r * s - algebraMap k R.obj.left (R.augmentation (r * s))) -
      (a • (s - algebraMap k R.obj.left b) + b • (r - algebraMap k R.obj.left a)) ∈ m ^ 2
    rw [hval, pow_two]
    exact Ideal.mul_mem_mul mr.2 ms.2
  change ℓ (m.toCotangent _) = a * ℓ (m.toCotangent ms) + b * ℓ (m.toCotangent mr)
  rw [hcot, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private def reducedTangentAlgHom (R : ArtinLocalAlg k k)
    (ℓ : (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k) :
    R.obj.left →ₐ[k] k[ε] where
  toFun r := inl (R.augmentation r) + inr (reducedTangentDerivation R ℓ r)
  map_one' := by
    rw [map_one, reducedTangentDerivation_one, inr_zero, add_zero, inl_one]
  map_mul' r s := by
    rw [map_mul, reducedTangentDerivation_mul]
    apply TrivSqZeroExt.ext
    · rw [fst_add, fst_inl, fst_inr, add_zero, fst_mul, fst_add, fst_inl, fst_inr, add_zero,
        fst_add, fst_inl, fst_inr, add_zero]
    · rw [snd_add, snd_inl, snd_inr, zero_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr,
        add_zero, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
        snd_add, snd_inl, snd_inr, zero_add, mul_comm (R.augmentation s)]
  map_zero' := by
    rw [map_zero, map_zero, inl_zero, inr_zero, add_zero]
  map_add' r s := by
    rw [map_add, map_add, inl_add, inr_add, add_add_add_comm]
  commutes' c := by
    have hc : R.augmentation (algebraMap k R.obj.left c) = c := AlgHom.commutes R.augmentation c
    have hδc : reducedTangentDerivation R ℓ (algebraMap k R.obj.left c) = 0 := by
      have hsmul : algebraMap k R.obj.left c = c • (1 : R.obj.left) := by
        rw [Algebra.smul_def, mul_one]
      rw [hsmul, map_smul, reducedTangentDerivation_one, smul_zero]
    rw [hc, hδc, inr_zero, add_zero]
    rfl

private def reducedTangentToCorepDualNumbers (R : ArtinLocalAlg k k)
    (ℓ : (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k) :
    R ⟶ ArtinLocalAlg.dualNumbers k k :=
  ArtinLocalAlg.homMk' (A := R) (B := ArtinLocalAlg.dualNumbers k k) (reducedTangentAlgHom R ℓ)
    (AlgHom.ext fun r ↦
      (ArtinLocalAlg.dualNumbers_augmentation_apply (reducedTangentAlgHom R ℓ r)).trans
        (add_zero _))

private theorem reducedTangentToCorepDualNumbers_apply (R : ArtinLocalAlg k k)
    (ℓ : (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k) (r : R.obj.left) :
    ((reducedTangentToCorepDualNumbers R ℓ).hom.left.hom r : k[ε]) =
      reducedTangentAlgHom R ℓ r :=
  DFunLike.congr_fun
    (ArtinLocalAlg.homMk'_hom_left_hom (A := R) (B := ArtinLocalAlg.dualNumbers k k) _ _) r

/-- Mazur's canonical $k$-linear cotangent duality isomorphism
$t_{h_R} \simeq_k \mathrm{Hom}_k(\mathfrak{m}_R / \mathfrak{m}_R^2, k)$ (`Ideal.ReducedTangent`)
for any object $R \in \mathcal{C}_k$. -/
noncomputable def corepTangentLinearEquiv (R : ArtinLocalAlg k k) :
    TangentSpace (corepFunctor R) ≃ₗ[k]
      (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k where
  toFun v := corepDualNumbersToReducedTangent R v.val
  invFun ℓ := ⟨reducedTangentToCorepDualNumbers R ℓ⟩
  map_add' v₁ v₂ := by
    ext z
    obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal R.obj.left).toCotangent_surjective z
    let φ₁ : R ⟶ ArtinLocalAlg.dualNumbers k k := v₁.val
    let φ₂ : R ⟶ ArtinLocalAlg.dualNumbers k k := v₂.val
    have hadd : ((v₁ + v₂).val : R ⟶ ArtinLocalAlg.dualNumbers k k) =
        ArtinLocalAlg.dualNumbersPullbackLift φ₁ φ₂ ≫ ArtinLocalAlg.addDualNumbers k k := by
      have hpair := dualNumbersPairEquiv_symm_map_lift (corepFunctor R) φ₁ φ₂ (𝟙 R)
      change (dualNumbersPairEquiv (corepFunctor R) (ArtinLocalAlg.dualNumbers k k)).symm
        (𝟙 R ≫ φ₁, 𝟙 R ≫ φ₂) = 𝟙 R ≫ ArtinLocalAlg.dualNumbersPullbackLift φ₁ φ₂ at hpair
      rw [Category.id_comp, Category.id_comp, Category.id_comp] at hpair
      rw [TangentSpace.toDualNumbers_add, hpair]
      rfl
    change (((v₁ + v₂).val : R ⟶ ArtinLocalAlg.dualNumbers k k).hom.left.hom x.1 :
      k[ε]).snd = (φ₁.hom.left.hom x.1 : k[ε]).snd + (φ₂.hom.left.hom x.1 : k[ε]).snd
    rw [hadd, ArtinLocalAlg.dualNumbersPullbackLift_add_apply]
    exact zero_add _
  map_smul' c v := by
    ext z
    obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal R.obj.left).toCotangent_surjective z
    let φ : R ⟶ ArtinLocalAlg.dualNumbers k k := v.val
    change ((φ ≫ ArtinLocalAlg.scaleDualNumbers k c).hom.left.hom x.1 : k[ε]).snd =
      c * (φ.hom.left.hom x.1 : k[ε]).snd
    rw [ArtinLocalAlg.comp_hom_left_hom_apply, ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr]
    exact zero_add _
  left_inv v := by
    apply TangentSpace.ext
    let φ : R ⟶ ArtinLocalAlg.dualNumbers k k := v.val
    change reducedTangentToCorepDualNumbers R (corepDualNumbersToReducedTangent R φ) = φ
    ext r
    rw [reducedTangentToCorepDualNumbers_apply]
    have hfst : R.augmentation r = (φ.hom.left.hom r : k[ε]).fst :=
      (ArtinLocalAlg.augmentation_hom_apply φ r).symm.trans
        (ArtinLocalAlg.dualNumbers_augmentation_apply (φ.hom.left.hom r))
    let ψ : R.obj.left →ₐ[k] k[ε] := φ.hom.left.hom
    have hsnd : reducedTangentDerivation R (corepDualNumbersToReducedTangent R φ) r =
        (ψ r).snd := by
      change (ψ (r - algebraMap k R.obj.left (R.augmentation r))).snd = (ψ r).snd
      rw [map_sub, ψ.commutes, snd_sub, algebraMap_eq_inl, snd_inl, sub_zero]
    change (inl (R.augmentation r) +
      inr (reducedTangentDerivation R (corepDualNumbersToReducedTangent R φ) r) : k[ε]) =
      (φ.hom.left.hom r : k[ε])
    rw [hfst, hsnd]
    exact inl_fst_add_inr_snd_eq (φ.hom.left.hom r : k[ε])
  right_inv ℓ := by
    ext z
    obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal R.obj.left).toCotangent_surjective z
    change ((reducedTangentToCorepDualNumbers R ℓ).hom.left.hom x.1 : k[ε]).snd =
      ℓ ((IsLocalRing.maximalIdeal R.obj.left).toCotangent x)
    rw [reducedTangentToCorepDualNumbers_apply]
    have hsub : (⟨x.1 - algebraMap k R.obj.left (R.augmentation x.1),
        sub_algebraMap_augmentation_mem_maximalIdeal R x.1⟩ :
        IsLocalRing.maximalIdeal R.obj.left) = x := by
      apply Subtype.ext
      change x.1 - algebraMap k R.obj.left (R.augmentation x.1) = x.1
      rw [ArtinLocalAlg.augmentation_eq_zero_iff.mpr x.2, map_zero, sub_zero]
    change (inl (R.augmentation x.1) + inr (reducedTangentDerivation R ℓ x.1) : k[ε]).snd = _
    rw [snd_add, snd_inl, snd_inr, zero_add]
    exact congrArg (fun y ↦ ℓ ((IsLocalRing.maximalIdeal R.obj.left).toCotangent y)) hsub

/-- Evaluation of `corepTangentLinearEquiv` on cotangent classes via `snd`. -/
@[simp, grind =]
theorem corepTangentLinearEquiv_apply_toCotangent (R : ArtinLocalAlg k k)
    (v : TangentSpace (corepFunctor R)) (x : IsLocalRing.maximalIdeal R.obj.left) :
    corepTangentLinearEquiv R v ((IsLocalRing.maximalIdeal R.obj.left).toCotangent x) =
      ((v.val : R ⟶ ArtinLocalAlg.dualNumbers k k).hom.left.hom x.1 : k[ε]).snd := (rfl)

/-- Evaluation of `(corepTangentLinearEquiv R).symm` as an augmented $k$-algebra map. -/
@[simp, grind =]
theorem corepTangentLinearEquiv_symm_apply_hom_apply (R : ArtinLocalAlg k k)
    (ℓ : (IsLocalRing.maximalIdeal R.obj.left).ReducedTangent k) (r : R.obj.left)
    (hr : r - algebraMap k R.obj.left (R.augmentation r) ∈
      IsLocalRing.maximalIdeal R.obj.left := sub_algebraMap_augmentation_mem_maximalIdeal R r) :
    ((((corepTangentLinearEquiv R).symm ℓ).val :
      R ⟶ ArtinLocalAlg.dualNumbers k k).hom.left.hom r : k[ε]) =
      inl (R.augmentation r) +
        inr (ℓ ((IsLocalRing.maximalIdeal R.obj.left).toCotangent
          ⟨r - algebraMap k R.obj.left (R.augmentation r), hr⟩)) :=
  reducedTangentToCorepDualNumbers_apply R ℓ r

/-- Contravariant naturality of `corepTangentLinearEquiv` with respect to morphisms
$f : R \longrightarrow S$ in `ArtinLocalAlg k k`, intertwining `corepFunctorMap f` on
`TangentSpace` with `ArtinLocalAlg.reducedTangentPullbackHom f`. -/
theorem corepTangentLinearEquiv_naturality {R S : ArtinLocalAlg k k} (f : R ⟶ S) :
    (corepTangentLinearEquiv R).toLinearMap.comp
      (tangentLinearMap (corepFunctorMap f)) =
      (ArtinLocalAlg.reducedTangentPullbackHom f).comp
        (corepTangentLinearEquiv S).toLinearMap := by
  ext v z
  obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal R.obj.left).toCotangent_surjective z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, corepTangentLinearEquiv_apply_toCotangent,
    ArtinLocalAlg.reducedTangentPullbackHom_apply, Ideal.mapCotangent_toCotangent]
  exact congrArg snd (ArtinLocalAlg.comp_hom_left_hom_apply f v.val x.1)

/-- When $\mathfrak{m}_R / \mathfrak{m}_R^2$ is finite-dimensional over $k$, the dimension of
`TangentSpace (corepFunctor R)` over $k$ equals $\dim_k (\mathfrak{m}_R / \mathfrak{m}_R^2)$. -/
theorem finrank_tangentSpace_corepFunctor (R : ArtinLocalAlg k k)
    [Module.Finite k (IsLocalRing.maximalIdeal R.obj.left).Cotangent] :
    Module.finrank k (TangentSpace (corepFunctor R)) =
      Module.finrank k (IsLocalRing.maximalIdeal R.obj.left).Cotangent :=
  (corepTangentLinearEquiv R).finrank_eq.trans
    (Ideal.finrank_reducedTangent (IsLocalRing.maximalIdeal R.obj.left))

end MazurCotangentDuality

end TauCeti.Deformation
