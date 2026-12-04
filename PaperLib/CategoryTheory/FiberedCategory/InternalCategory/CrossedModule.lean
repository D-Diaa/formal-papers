module

public import PaperLib.CategoryTheory.FiberedCategory.InternalCategory.Basic
public import PaperLib.GroupTheory.GroupAction.CrossedModule.CatOneGroup
public import PaperLib.GroupTheory.GroupAction.CrossedModule.Category

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Internal Categories in `GrpCat` and the Brown--Spencer / Mac Lane Equivalence

This module establishes the classical equivalence of categories between Whitehead's crossed modules
of groups (`PaperLib.CategoryTheory.CrossedModuleCat.{u}`) and internal categories in the category
of groups (`PaperLib.CategoryTheory.InternalCategory GrpCat.{u}`), due to Brown and Spencer (1976;
see also Loday 1982, Porter 1987, Borceux 1994, and Mac Lane 1998, Section XII.8), together with
concrete non-abelian witnesses over the symmetric group $S_3$.

## Main definitions

- `PaperLib.CategoryTheory.CrossedModuleCat.compDomActHom`,
  `PaperLib.CategoryTheory.CrossedModuleCat.CompDom`,
  `PaperLib.CategoryTheory.CrossedModuleCat.compDomFst`,
  `PaperLib.CategoryTheory.CrossedModuleCat.compDomSnd`,
  `PaperLib.CategoryTheory.CrossedModuleCat.compDomMul`: composable-pair semidirect group
  $T \rtimes_{t_X} (T \rtimes G)$, its pullback projections, and reversed-displacement internal
  composition $m_X(t_2, (t_1, x_1)) = (t_2 t_1, x_1)$.
- `PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategoryObj`,
  `PaperLib.CategoryTheory.CrossedModuleCat.toInternalFunctor`,
  `PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategory`: the semidirect-product realization
  functor $\mathcal{I} : \mathsf{XMod} \to \mathsf{Cat}(\mathsf{Grp})$.
- `PaperLib.CategoryTheory.InternalCategory.grpInvHom`,
  `PaperLib.CategoryTheory.InternalCategory.grpInv`: automatic internal groupoid inversion on any
  internal category in `GrpCat.{u}`.
- `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleCatObj`,
  `PaperLib.CategoryTheory.InternalCategory.toCatOneGroupHom`,
  `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleHom`,
  `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleCat`: the source-kernel extraction
  functor $\mathcal{K} : \mathsf{Cat}(\mathsf{Grp}) \to \mathsf{XMod}$.
- `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryUnitAppIso`,
  `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryUnitIso`,
  `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryCounitAppIso`,
  `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryCounitIso`,
  `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryEquivalence`: the Brown--Spencer /
  Mac Lane adjoint equivalence `CrossedModuleCat.{u} ≌ InternalCategory GrpCat.{u}`.
- `PaperLib.CategoryTheory.CrossedModuleCat.conjPermFin3InternalCategory`,
  `PaperLib.CategoryTheory.CrossedModuleCat.altPermFin3CrossedModule`,
  `PaperLib.CategoryTheory.CrossedModuleCat.altPermFin3InternalCategory`: concrete non-abelian
  internal categories in `GrpCat.{0}` over $S_3$ of morphism orders $36$ and $18$.

## Main results

- `PaperLib.CategoryTheory.CrossedModuleCat.isPullback_compDom`: pullback witness for the
  composable-pair semidirect group $C_2(X) = T \rtimes_{t_X} (T \rtimes G)$.
- `PaperLib.CategoryTheory.InternalCategory.compDom_ext`,
  `PaperLib.CategoryTheory.InternalCategory.existsUnique_compDom`: joint injectivity and
  composable-pair surjectivity on abstract pullbacks in `GrpCat.{u}`.
- `PaperLib.CategoryTheory.InternalCategory.compMor_eq_fst_mul_inv_idMor_tgt_mul_snd`,
  `PaperLib.CategoryTheory.InternalCategory.compMor_eq_snd_mul_inv_idMor_tgt_mul_fst`: both
  Eckmann--Hilton formulas for internal composition in `GrpCat.{u}`.
- `PaperLib.CategoryTheory.InternalCategory.instIsCatOneGroup`,
  `PaperLib.CategoryTheory.InternalCategory.commute_ker_src_tgt`,
  `PaperLib.CategoryTheory.InternalCategory.existsUnique_ker_src_mul_idMor`,
  `PaperLib.CategoryTheory.InternalCategory.compGeneralized_self_grpInv`,
  `PaperLib.CategoryTheory.InternalCategory.compGeneralized_grpInv_self`: Loday $\mathrm{cat}^1$-
  group structure, kernel commutation $[\ker(s), \ker(t)] = \bot$, and two-sided internal inverse
  laws.
- `PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategory_unit_comp_counit`,
  `PaperLib.CategoryTheory.CrossedModuleCat.unit_comp_toCrossedModuleCat_counit`,
  `PaperLib.CategoryTheory.CrossedModuleCat.instIsEquivalenceToInternalCategory`,
  `PaperLib.CategoryTheory.InternalCategory.instIsEquivalenceToCrossedModuleCat`: triangle
  identities and equivalence instances for $\mathcal{I}$ and $\mathcal{K}$.
- `PaperLib.CategoryTheory.CrossedModuleCat.isEmpty_iso_alt_conj_perm_fin3`,
  `PaperLib.CategoryTheory.CrossedModuleCat.not_exists_internalCategory_grp_one_perm_fin3`:
  non-isomorphism of the $S_3$ separation witnesses and the Peiffer obstruction for
  $1 : S_3 \to S_3$ under the trivial action.

## References

- R. Brown and C. B. Spencer, "G-groupoids, crossed modules and the fundamental groupoid of a
  topological group", *Indagationes Mathematicae (Proceedings)* **79** (1976), 296–302,
  `doi:10.1016/1385-7258(76)90068-8`.
- J.-L. Loday, "Spaces with finitely many non-trivial homotopy groups", *Journal of Pure and
  Applied Algebra* **24** (1982), 179–202, `doi:10.1016/0022-4049(82)90014-7`.
- T. Porter, "Extensions, crossed modules and internal categories in categories of groups with
  operations", *Proceedings of the Edinburgh Mathematical Society* **30** (1987), 373–381,
  `doi:10.1017/s0013091500026766`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Encyclopedia
  of Mathematics and its Applications, vol. 51, Cambridge University Press, 1994.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, 1998, `doi:10.1007/978-1-4757-4721-8`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
open PaperLib

universe u

/-! ### 1. Semidirect Realization Functor $\mathcal{I}$ -/

namespace CrossedModuleCat

/-- Automorphism action homomorphism $(T \rtimes G) \to_* \mathrm{MulAut}(T)$ induced by the target
homomorphism $t_X : T \rtimes G \to_* G$ of a crossed module `X : CrossedModuleCat.{u}`. -/
@[expose]
def compDomActHom (X : CrossedModuleCat.{u}) :
    CrossedSemidirect X.top X.bot →* MulAut X.top :=
  (MulDistribMulAction.toMulAut X.bot X.top).comp (catOneTarget X.bdy)

/-- Explicit unfolding of `PaperLib.CategoryTheory.CrossedModuleCat.compDomActHom`. -/
lemma compDomActHom_def (X : CrossedModuleCat.{u}) :
    compDomActHom X =
      (MulDistribMulAction.toMulAut X.bot X.top).comp (catOneTarget X.bdy) := rfl

/-- Evaluation of `PaperLib.CategoryTheory.CrossedModuleCat.compDomActHom` as scalar
multiplication via `catOneTarget`. -/
@[simp, grind =]
lemma compDomActHom_apply (X : CrossedModuleCat.{u})
    (g₁ : CrossedSemidirect X.top X.bot) (t₂ : X.top) :
    compDomActHom X g₁ t₂ = catOneTarget X.bdy g₁ • t₂ := rfl

/-- The composable-pair semidirect group $C_2(X) = T \rtimes_{t_X} (T \rtimes G)$ attached to
`X : CrossedModuleCat.{u}`. -/
abbrev CompDom (X : CrossedModuleCat.{u}) : Type u :=
  X.top ⋊[compDomActHom X] CrossedSemidirect X.top X.bot

/-- First composable-pair projection $\pi_1^X : C_2(X) \to_* T \rtimes G$ sending
$(t_2, g_1) \mapsto g_1$. -/
@[expose]
def compDomFst (X : CrossedModuleCat.{u}) :
    CompDom X →* CrossedSemidirect X.top X.bot :=
  SemidirectProduct.rightHom

/-- Explicit unfolding of `PaperLib.CategoryTheory.CrossedModuleCat.compDomFst`. -/
lemma compDomFst_def (X : CrossedModuleCat.{u}) :
    compDomFst X = SemidirectProduct.rightHom := rfl

/-- Evaluation of `PaperLib.CategoryTheory.CrossedModuleCat.compDomFst`. -/
@[simp, grind =]
lemma compDomFst_apply (X : CrossedModuleCat.{u}) (c : CompDom X) :
    compDomFst X c = c.right := rfl

/-- Second composable-pair projection $\pi_2^X : C_2(X) \to_* T \rtimes G$ sending
$(t_2, (t_1, x_1)) \mapsto (t_2, \partial(t_1) x_1)$. -/
@[expose]
def compDomSnd (X : CrossedModuleCat.{u}) :
    CompDom X →* CrossedSemidirect X.top X.bot :=
  SemidirectProduct.lift SemidirectProduct.inl
    ((catOneEmbed X.top X.bot).comp (catOneTarget X.bdy))
    (fun _ ↦ by ext <;> simp [MulAut.conj_apply, mul_smul])

/-- Explicit unfolding of `PaperLib.CategoryTheory.CrossedModuleCat.compDomSnd`. -/
lemma compDomSnd_def (X : CrossedModuleCat.{u}) :
    compDomSnd X =
      SemidirectProduct.lift SemidirectProduct.inl
        ((catOneEmbed X.top X.bot).comp (catOneTarget X.bdy))
        (fun _ ↦ by ext <;> simp [MulAut.conj_apply, mul_smul]) := rfl

/-- Left coordinate of `PaperLib.CategoryTheory.CrossedModuleCat.compDomSnd`. -/
@[simp, grind =]
lemma left_compDomSnd (X : CrossedModuleCat.{u}) (c : CompDom X) :
    (compDomSnd X c).left = c.left := by
  simp [compDomSnd_def, SemidirectProduct.lift]

/-- Right coordinate of `PaperLib.CategoryTheory.CrossedModuleCat.compDomSnd`. -/
@[simp, grind =]
lemma right_compDomSnd (X : CrossedModuleCat.{u}) (c : CompDom X) :
    (compDomSnd X c).right = catOneTarget X.bdy c.right := by
  simp [compDomSnd_def, SemidirectProduct.lift]

/-- Explicit pair formula for `PaperLib.CategoryTheory.CrossedModuleCat.compDomSnd`. -/
lemma compDomSnd_apply (X : CrossedModuleCat.{u}) (c : CompDom X) :
    compDomSnd X c = ⟨c.left, catOneTarget X.bdy c.right⟩ :=
  SemidirectProduct.ext (left_compDomSnd X c) (right_compDomSnd X c)

/-- Internal composition homomorphism $m_X : C_2(X) \to_* T \rtimes G$ sending
$(t_2, (t_1, x_1)) \mapsto (t_2 t_1, x_1)$, witnessed by Whitehead's Peiffer identity. -/
@[expose]
def compDomMul (X : CrossedModuleCat.{u}) :
    CompDom X →* CrossedSemidirect X.top X.bot :=
  SemidirectProduct.lift SemidirectProduct.inl (MonoidHom.id _)
    (fun _ ↦ by ext <;> simp [MulAut.conj_apply, mul_smul, IsCrossedModule.peiffer (bdy := X.bdy)])

/-- Explicit unfolding of `PaperLib.CategoryTheory.CrossedModuleCat.compDomMul`. -/
lemma compDomMul_def (X : CrossedModuleCat.{u}) :
    compDomMul X =
      SemidirectProduct.lift SemidirectProduct.inl (MonoidHom.id _)
        (fun _ ↦ by
          ext <;> simp [MulAut.conj_apply, mul_smul, IsCrossedModule.peiffer (bdy := X.bdy)]) := rfl

/-- Left coordinate of `PaperLib.CategoryTheory.CrossedModuleCat.compDomMul`. -/
@[simp, grind =]
lemma left_compDomMul (X : CrossedModuleCat.{u}) (c : CompDom X) :
    (compDomMul X c).left = c.left * c.right.left := by
  simp [compDomMul_def, SemidirectProduct.lift]

/-- Right coordinate of `PaperLib.CategoryTheory.CrossedModuleCat.compDomMul`. -/
@[simp, grind =]
lemma right_compDomMul (X : CrossedModuleCat.{u}) (c : CompDom X) :
    (compDomMul X c).right = c.right.right := by
  simp [compDomMul_def, SemidirectProduct.lift]

/-- Explicit pair formula for `PaperLib.CategoryTheory.CrossedModuleCat.compDomMul`. -/
lemma compDomMul_apply (X : CrossedModuleCat.{u}) (c : CompDom X) :
    compDomMul X c = ⟨c.left * c.right.left, c.right.right⟩ :=
  SemidirectProduct.ext (left_compDomMul X c) (right_compDomMul X c)

/-- The composable-pair group `GrpCat.of (CompDom X)` equipped with `compDomFst` and `compDomSnd`
is a pullback of `catOneTarget X.bdy` along `catOneSource X.top X.bot` in `GrpCat.{u}`. -/
theorem isPullback_compDom (X : CrossedModuleCat.{u}) :
    IsPullback (C := GrpCat.{u})
      (GrpCat.ofHom (compDomFst X)) (GrpCat.ofHom (compDomSnd X))
      (GrpCat.ofHom (catOneTarget X.bdy)) (GrpCat.ofHom (catOneSource X.top X.bot)) where
  w := GrpCat.hom_ext (MonoidHom.ext fun c ↦ by simp)
  isLimit' :=
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ GrpCat.ofHom
        { toFun := fun w ↦ ⟨(s.snd.hom w).left, s.fst.hom w⟩
          map_one' := by simp
          map_mul' := fun w₁ w₂ ↦ by
            have hcond : catOneTarget X.bdy (s.fst.hom w₁) = (s.snd.hom w₁).right := by
              simpa using DFunLike.congr_fun (congrArg GrpCat.Hom.hom s.condition) w₁
            refine SemidirectProduct.ext ?_ (s.fst.hom.map_mul w₁ w₂)
            simp [hcond] })
      (fun _ ↦ GrpCat.hom_ext (MonoidHom.ext fun _ ↦ rfl))
      (fun s ↦ GrpCat.hom_ext (MonoidHom.ext fun w ↦ SemidirectProduct.ext (by simp)
        (by simpa using DFunLike.congr_fun (congrArg GrpCat.Hom.hom s.condition) w)))
      (fun _ _ hm₁ hm₂ ↦ GrpCat.hom_ext (MonoidHom.ext fun w ↦ SemidirectProduct.ext
        (by
          have h₂ := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hm₂) w
          simpa using congrArg SemidirectProduct.left h₂)
        (by simpa using DFunLike.congr_fun (congrArg GrpCat.Hom.hom hm₁) w)))⟩

/-- Left coordinate of a pullback lift into `GrpCat.of (CompDom X)`. -/
@[simp]
lemma left_isPullback_compDom_lift (X : CrossedModuleCat.{u}) {W : GrpCat.{u}}
    (u v : W ⟶ GrpCat.of (CrossedSemidirect X.top X.bot))
    (huv : u ≫ GrpCat.ofHom (catOneTarget X.bdy) =
      v ≫ GrpCat.ofHom (catOneSource X.top X.bot))
    (w : W) :
    (((isPullback_compDom X).lift u v huv).hom w).left = (v.hom w).left := by
  have h :
      ((isPullback_compDom X).lift u v huv ≫ GrpCat.ofHom (compDomSnd X)).hom w = v.hom w :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((isPullback_compDom X).lift_snd u v huv)) w
  rw [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply] at h
  have hleft := congrArg SemidirectProduct.left h
  rwa [left_compDomSnd X] at hleft

/-- Right coordinate of a pullback lift into `GrpCat.of (CompDom X)`. -/
@[simp]
lemma right_isPullback_compDom_lift (X : CrossedModuleCat.{u}) {W : GrpCat.{u}}
    (u v : W ⟶ GrpCat.of (CrossedSemidirect X.top X.bot))
    (huv : u ≫ GrpCat.ofHom (catOneTarget X.bdy) =
      v ≫ GrpCat.ofHom (catOneSource X.top X.bot))
    (w : W) :
    (((isPullback_compDom X).lift u v huv).hom w).right = u.hom w := by
  have h :
      ((isPullback_compDom X).lift u v huv ≫ GrpCat.ofHom (compDomFst X)).hom w = u.hom w :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((isPullback_compDom X).lift_fst u v huv)) w
  rw [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply, compDomFst_apply X] at h
  exact h

/-- Internal category in `GrpCat.{u}` associated to a crossed module `X : CrossedModuleCat.{u}`
via semidirect products $C_0 = G$, $C_1 = T \rtimes G$, and
$C_2 = T \rtimes_{t_X} (T \rtimes G)$. -/
@[expose, simps obj src tgt idMor fst snd compMor, implicit_reducible]
noncomputable def toInternalCategoryObj (X : CrossedModuleCat.{u}) :
    InternalCategory GrpCat.{u} where
  obj := X.bot
  mor := GrpCat.of (CrossedSemidirect X.top X.bot)
  compDom := GrpCat.of (CompDom X)
  src := GrpCat.ofHom (catOneSource X.top X.bot)
  tgt := GrpCat.ofHom (catOneTarget X.bdy)
  idMor := GrpCat.ofHom (catOneEmbed X.top X.bot)
  fst := GrpCat.ofHom (compDomFst X)
  snd := GrpCat.ofHom (compDomSnd X)
  isPullback := isPullback_compDom X
  compMor := GrpCat.ofHom (compDomMul X)
  id_src := GrpCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)
  id_tgt := GrpCat.hom_ext (MonoidHom.ext fun x ↦ catOneTarget_catOneEmbed X.bdy x)
  comp_src := GrpCat.hom_ext (MonoidHom.ext fun c ↦ by simp)
  comp_tgt := GrpCat.hom_ext (MonoidHom.ext fun c ↦ by simp [mul_assoc])
  id_comp_mor := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ SemidirectProduct.ext
    (by
      simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, GrpCat.hom_id, MonoidHom.comp_apply,
        MonoidHom.id_apply, left_compDomMul]
      rw [left_isPullback_compDom_lift X, right_isPullback_compDom_lift X]
      simp)
    (by
      simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, GrpCat.hom_id, MonoidHom.comp_apply,
        MonoidHom.id_apply, right_compDomMul]
      rw [right_isPullback_compDom_lift X]
      simp)
  comp_id_mor := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ SemidirectProduct.ext
    (by
      simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, GrpCat.hom_id, MonoidHom.comp_apply,
        MonoidHom.id_apply, left_compDomMul]
      rw [left_isPullback_compDom_lift X, right_isPullback_compDom_lift X]
      simp)
    (by
      simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, GrpCat.hom_id, MonoidHom.comp_apply,
        MonoidHom.id_apply, right_compDomMul]
      rw [right_isPullback_compDom_lift X]
      simp)
  assoc_mor := fun {W} a b c hab hbc ↦
    GrpCat.hom_ext <| MonoidHom.ext fun w ↦ SemidirectProduct.ext
      (by
        simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply, left_compDomMul]
        rw [left_isPullback_compDom_lift X, right_isPullback_compDom_lift X,
          left_isPullback_compDom_lift X, right_isPullback_compDom_lift X]
        simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply, left_compDomMul]
        rw [left_isPullback_compDom_lift X, right_isPullback_compDom_lift X,
          left_isPullback_compDom_lift X, right_isPullback_compDom_lift X, mul_assoc])
      (by
        simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply, right_compDomMul]
        rw [right_isPullback_compDom_lift X, right_isPullback_compDom_lift X]
        simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply, right_compDomMul]
        rw [right_isPullback_compDom_lift X])

/-- Explicit unfolding of `PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategoryObj`. -/
lemma toInternalCategoryObj_def (X : CrossedModuleCat.{u}) :
    toInternalCategoryObj X =
      { obj := X.bot
        mor := GrpCat.of (CrossedSemidirect X.top X.bot)
        compDom := GrpCat.of (CompDom X)
        src := GrpCat.ofHom (catOneSource X.top X.bot)
        tgt := GrpCat.ofHom (catOneTarget X.bdy)
        idMor := GrpCat.ofHom (catOneEmbed X.top X.bot)
        fst := GrpCat.ofHom (compDomFst X)
        snd := GrpCat.ofHom (compDomSnd X)
        isPullback := isPullback_compDom X
        compMor := GrpCat.ofHom (compDomMul X)
        id_src := (toInternalCategoryObj X).id_src
        id_tgt := (toInternalCategoryObj X).id_tgt
        comp_src := (toInternalCategoryObj X).comp_src
        comp_tgt := (toInternalCategoryObj X).comp_tgt
        id_comp_mor := (toInternalCategoryObj X).id_comp_mor
        comp_id_mor := (toInternalCategoryObj X).comp_id_mor
        assoc_mor := (toInternalCategoryObj X).assoc_mor } := rfl

/-- Morphism group object of `PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategoryObj`. -/
lemma toInternalCategoryObj_mor (X : CrossedModuleCat.{u}) :
    (toInternalCategoryObj X).mor = GrpCat.of (CrossedSemidirect X.top X.bot) := rfl

/-- Composable-pair group object of
`PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategoryObj`. -/
lemma toInternalCategoryObj_compDom (X : CrossedModuleCat.{u}) :
    (toInternalCategoryObj X).compDom = GrpCat.of (CompDom X) := rfl

/-- Internal functor in `GrpCat.{u}` induced by a morphism `f : X ⟶ Y` in `CrossedModuleCat.{u}`. -/
@[expose, simps]
noncomputable def toInternalFunctor {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    toInternalCategoryObj X ⟶ toInternalCategoryObj Y where
  obj := GrpCat.ofHom f.hom.homBot
  map := GrpCat.ofHom f.hom.toCatOneGroupHom.homTotal
  map_src := by dsimp; exact GrpCat.hom_ext (MonoidHom.ext f.hom.toCatOneGroupHom.comm_source)
  map_tgt := by dsimp; exact GrpCat.hom_ext (MonoidHom.ext f.hom.toCatOneGroupHom.comm_target)
  idMor_map := by dsimp; exact GrpCat.hom_ext (MonoidHom.ext f.hom.toCatOneGroupHom.comm_embed)
  compMor_map := by
    dsimp
    refine GrpCat.hom_ext <| MonoidHom.ext fun c ↦ SemidirectProduct.ext ?_ ?_
    · simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply]
      rw [CrossedModuleHom.left_toCatOneGroupHom_homTotal, left_compDomMul X, map_mul,
        left_compDomMul Y, left_isPullback_compDom_lift Y, right_isPullback_compDom_lift Y]
      simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply]
      rw [CrossedModuleHom.left_toCatOneGroupHom_homTotal,
        CrossedModuleHom.left_toCatOneGroupHom_homTotal, left_compDomSnd X, compDomFst_apply X]
    · simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply]
      rw [CrossedModuleHom.right_toCatOneGroupHom_homTotal, right_compDomMul X,
        right_compDomMul Y, right_isPullback_compDom_lift Y]
      simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply]
      rw [CrossedModuleHom.right_toCatOneGroupHom_homTotal, compDomFst_apply X]

/-- Explicit unfolding of `PaperLib.CategoryTheory.CrossedModuleCat.toInternalFunctor`. -/
lemma toInternalFunctor_def {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    toInternalFunctor f =
      { obj := GrpCat.ofHom f.hom.homBot
        map := GrpCat.ofHom f.hom.toCatOneGroupHom.homTotal
        map_src := (toInternalFunctor f).map_src
        map_tgt := (toInternalFunctor f).map_tgt
        idMor_map := (toInternalFunctor f).idMor_map
        compMor_map := (toInternalFunctor f).compMor_map } := rfl

/-- Left coordinate of `InternalFunctor.map₂ (toInternalFunctor f)` on `CompDom X`. -/
@[simp]
lemma left_toInternalFunctor_map₂ {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) (c : CompDom X) :
    ((InternalFunctor.map₂ (toInternalFunctor f)).hom c).left = f.hom.homTop c.left := by
  rw [InternalFunctor.map₂_def, left_isPullback_compDom_lift Y]
  simp only [toInternalCategoryObj_snd, toInternalFunctor_map, GrpCat.hom_comp, GrpCat.hom_ofHom,
    MonoidHom.comp_apply]
  rw [CrossedModuleHom.left_toCatOneGroupHom_homTotal, left_compDomSnd X]

/-- Right coordinate of `InternalFunctor.map₂ (toInternalFunctor f)` on `CompDom X`. -/
@[simp]
lemma right_toInternalFunctor_map₂ {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) (c : CompDom X) :
    ((InternalFunctor.map₂ (toInternalFunctor f)).hom c).right =
      f.hom.toCatOneGroupHom.homTotal c.right := by
  rw [InternalFunctor.map₂_def, right_isPullback_compDom_lift Y]
  simp only [toInternalCategoryObj_fst, toInternalFunctor_map, GrpCat.hom_comp, GrpCat.hom_ofHom,
    MonoidHom.comp_apply]
  rw [compDomFst_apply X]

/-- The semidirect-product realization functor
$\mathcal{I} : \mathrm{CrossedModuleCat} \to \mathrm{InternalCategory}\;\mathrm{GrpCat}$. -/
@[expose, simps]
noncomputable def toInternalCategory : CrossedModuleCat.{u} ⥤ InternalCategory GrpCat.{u} where
  obj := toInternalCategoryObj
  map := toInternalFunctor
  map_id _ :=
    InternalCategory.hom_ext rfl
      (GrpCat.hom_ext (MonoidHom.ext fun _ ↦ SemidirectProduct.ext rfl rfl))
  map_comp _ _ :=
    InternalCategory.hom_ext rfl
      (GrpCat.hom_ext (MonoidHom.ext fun _ ↦ SemidirectProduct.ext rfl rfl))

/-- Explicit unfolding of `PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategory`. -/
lemma toInternalCategory_def :
    toInternalCategory.{u} =
      { obj := toInternalCategoryObj
        map := toInternalFunctor
        map_id := toInternalCategory.map_id
        map_comp := toInternalCategory.map_comp } := rfl

end CrossedModuleCat

/-! ### 2. Eckmann--Hilton Rigidity and the Source-Kernel Functor $\mathcal{K}$ -/

namespace InternalCategory

private abbrev zGrp : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative ℤ))

private def zGen : ULift.{u} (Multiplicative ℤ) := ULift.up (Multiplicative.ofAdd (1 : ℤ))

private def zHom {G : GrpCat.{u}} (g : G) : zGrp.{u} ⟶ G :=
  GrpCat.ofHom (uliftZPowersHom G g)

private lemma zHom_zGen {G : GrpCat.{u}} (g : G) : (zHom g).hom zGen = g := by
  change uliftZPowersHom G g zGen = g
  rw [zGen, uliftZPowersHom_apply_apply]
  exact zpow_one g

private lemma zHom_comp {G H : GrpCat.{u}} (g : G) (f : G ⟶ H) :
    zHom g ≫ f = zHom (f.hom g) :=
  GrpCat.hom_ext <| MonoidHom.ext fun x ↦ by
    change f.hom (uliftZPowersHom G g x) = uliftZPowersHom H (f.hom g) x
    simp [uliftZPowersHom_apply_apply, map_zpow]

/-- In any internal category `E` in `GrpCat.{u}`, the pullback projections `E.fst` and `E.snd` are
jointly injective on `E.compDom`. -/
theorem compDom_ext (E : InternalCategory GrpCat.{u}) {c₁ c₂ : E.compDom}
    (h₁ : E.fst.hom c₁ = E.fst.hom c₂) (h₂ : E.snd.hom c₁ = E.snd.hom c₂) : c₁ = c₂ := by
  have hz : zHom c₁ = zHom c₂ :=
    E.isPullback.hom_ext (by rw [zHom_comp, zHom_comp, h₁]) (by rw [zHom_comp, zHom_comp, h₂])
  rw [← zHom_zGen c₁, ← zHom_zGen c₂]
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom hz) zGen

/-- In any internal category `E` in `GrpCat.{u}`, every composable pair of elements
`g₁, g₂ : E.mor` satisfying `E.tgt.hom g₁ = E.src.hom g₂` lifts to a unique element `c : E.compDom`
with `E.fst.hom c = g₁` and `E.snd.hom c = g₂`. -/
theorem existsUnique_compDom (E : InternalCategory GrpCat.{u}) {g₁ g₂ : E.mor}
    (h : E.tgt.hom g₁ = E.src.hom g₂) :
    ∃! c : E.compDom, E.fst.hom c = g₁ ∧ E.snd.hom c = g₂ := by
  let u : zGrp.{u} ⟶ E.compDom :=
    E.isPullback.lift (zHom g₁) (zHom g₂) (by rw [zHom_comp, zHom_comp, h])
  have hu₁ : E.fst.hom (u.hom zGen) = g₁ := by
    change (u ≫ E.fst).hom zGen = g₁
    rw [E.isPullback.lift_fst]
    exact zHom_zGen g₁
  have hu₂ : E.snd.hom (u.hom zGen) = g₂ := by
    change (u ≫ E.snd).hom zGen = g₂
    rw [E.isPullback.lift_snd]
    exact zHom_zGen g₂
  exact ⟨u.hom zGen, ⟨hu₁, hu₂⟩, fun _ ⟨hc₁, hc₂⟩ ↦
    compDom_ext E (hc₁.trans hu₁.symm) (hc₂.trans hu₂.symm)⟩

private lemma fst_degenZero_apply (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    E.fst.hom ((degenZero E).hom g) = g :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (degenZero_fst E)) g

private lemma snd_degenZero_apply (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    E.snd.hom ((degenZero E).hom g) = E.idMor.hom (E.tgt.hom g) :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (degenZero_snd E)) g

private lemma compMor_degenZero_apply (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    E.compMor.hom ((degenZero E).hom g) = g :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (degenZero_compMor E)) g

private lemma fst_degenOne_apply (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    E.fst.hom ((degenOne E).hom g) = E.idMor.hom (E.src.hom g) :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (degenOne_fst E)) g

private lemma snd_degenOne_apply (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    E.snd.hom ((degenOne E).hom g) = g :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (degenOne_snd E)) g

private lemma compMor_degenOne_apply (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    E.compMor.hom ((degenOne E).hom g) = g :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (degenOne_compMor E)) g

private lemma src_idMor_apply (E : InternalCategory GrpCat.{u}) (x : E.obj) :
    E.src.hom (E.idMor.hom x) = x :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom E.id_src) x

private lemma tgt_idMor_apply (E : InternalCategory GrpCat.{u}) (x : E.obj) :
    E.tgt.hom (E.idMor.hom x) = x :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom E.id_tgt) x

private lemma tgt_fst_eq_src_snd (E : InternalCategory GrpCat.{u}) (c : E.compDom) :
    E.tgt.hom (E.fst.hom c) = E.src.hom (E.snd.hom c) :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom E.isPullback.w) c

/-- First Eckmann--Hilton formula for internal composition in `GrpCat.{u}`:
$m(c) = \pi_1(c) \, e(t(\pi_1(c)))^{-1} \, \pi_2(c)$. -/
theorem compMor_eq_fst_mul_inv_idMor_tgt_mul_snd (E : InternalCategory GrpCat.{u})
    (c : E.compDom) :
    E.compMor.hom c = E.fst.hom c * (E.idMor.hom (E.tgt.hom (E.fst.hom c)))⁻¹ * E.snd.hom c := by
  let y : E.obj := E.tgt.hom (E.fst.hom c)
  have hy : E.src.hom (E.snd.hom c) = y := (tgt_fst_eq_src_snd E c).symm
  let cL : E.compDom :=
    (degenZero E).hom (E.fst.hom c) * ((degenZero E).hom (E.idMor.hom y))⁻¹ *
      (degenOne E).hom (E.snd.hom c)
  have hc : c = cL := by
    refine compDom_ext E ?_ ?_
    · simp only [cL, map_mul, map_inv, fst_degenZero_apply, fst_degenOne_apply, hy]
      group
    · simp only [cL, y, map_mul, map_inv, snd_degenZero_apply, snd_degenOne_apply,
        tgt_idMor_apply]
      group
  calc E.compMor.hom c = E.compMor.hom cL := congrArg E.compMor.hom hc
    _ = E.fst.hom c * (E.idMor.hom y)⁻¹ * E.snd.hom c := by
      simp only [cL, map_mul, map_inv, compMor_degenZero_apply, compMor_degenOne_apply]

/-- Second Eckmann--Hilton formula for internal composition in `GrpCat.{u}`:
$m(c) = \pi_2(c) \, e(t(\pi_1(c)))^{-1} \, \pi_1(c)$. -/
theorem compMor_eq_snd_mul_inv_idMor_tgt_mul_fst (E : InternalCategory GrpCat.{u})
    (c : E.compDom) :
    E.compMor.hom c = E.snd.hom c * (E.idMor.hom (E.tgt.hom (E.fst.hom c)))⁻¹ * E.fst.hom c := by
  let y : E.obj := E.tgt.hom (E.fst.hom c)
  have hy : E.src.hom (E.snd.hom c) = y := (tgt_fst_eq_src_snd E c).symm
  let cR : E.compDom :=
    (degenOne E).hom (E.snd.hom c) * ((degenZero E).hom (E.idMor.hom y))⁻¹ *
      (degenZero E).hom (E.fst.hom c)
  have hc : c = cR := by
    refine compDom_ext E ?_ ?_
    · simp only [cR, map_mul, map_inv, fst_degenZero_apply, fst_degenOne_apply, hy]
      group
    · simp only [cR, y, map_mul, map_inv, snd_degenZero_apply, snd_degenOne_apply,
        tgt_idMor_apply]
      group
  calc E.compMor.hom c = E.compMor.hom cR := congrArg E.compMor.hom hc
    _ = E.snd.hom c * (E.idMor.hom y)⁻¹ * E.fst.hom c := by
      simp only [cR, map_mul, map_inv, compMor_degenZero_apply, compMor_degenOne_apply]

/-- Every internal category `E` in `GrpCat.{u}` satisfies Loday's $\mathrm{cat}^1$-group axioms
`IsCatOneGroup E.src.hom E.tgt.hom E.idMor.hom`, including commutation of $\ker(s)$ and
$\ker(t)$. -/
instance instIsCatOneGroup (E : InternalCategory GrpCat.{u}) :
    IsCatOneGroup E.src.hom E.tgt.hom E.idMor.hom where
  source_embed := src_idMor_apply E
  target_embed := tgt_idMor_apply E
  commute_ker k h hk hh := by
    have hts : E.tgt.hom h = E.src.hom k := by
      rw [MonoidHom.mem_ker.mp hh, MonoidHom.mem_ker.mp hk]
    obtain ⟨c, ⟨hc₁, hc₂⟩, _⟩ := existsUnique_compDom E hts
    have h₁ := compMor_eq_fst_mul_inv_idMor_tgt_mul_snd E c
    have h₂ := compMor_eq_snd_mul_inv_idMor_tgt_mul_fst E c
    rw [hc₁, hc₂, MonoidHom.mem_ker.mp hh, map_one, inv_one, mul_one] at h₁ h₂
    exact h₂.symm.trans h₁

/-- Elements of $\ker(s)$ and $\ker(t)$ commute in any internal category `E` in `GrpCat.{u}`. -/
theorem commute_ker_src_tgt (E : InternalCategory GrpCat.{u}) {k h : E.mor}
    (hk : k ∈ E.src.hom.ker) (hh : h ∈ E.tgt.hom.ker) : k * h = h * k :=
  IsCatOneGroup.mul_comm_of_mem_ker (e := E.idMor.hom) hk hh

/-- Unique source-kernel factorization $g = k \cdot e(x)$ in any internal category `E` in
`GrpCat.{u}`. -/
theorem existsUnique_ker_src_mul_idMor (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    ∃! p : E.mor × E.obj, p.1 ∈ E.src.hom.ker ∧ p.1 * E.idMor.hom p.2 = g :=
  IsCatOneGroup.existsUnique_ker_source_mul_embed E.src.hom E.tgt.hom E.idMor.hom g

/-- Underlying group homomorphism $\iota(g) = e(t(g)) \, g^{-1} \, e(s(g))$ of internal groupoid
inversion on `E : InternalCategory GrpCat.{u}`. -/
@[expose]
def grpInvHom (E : InternalCategory GrpCat.{u}) : E.mor →* E.mor where
  toFun g := E.idMor.hom (E.tgt.hom g) * g⁻¹ * E.idMor.hom (E.src.hom g)
  map_one' := by simp
  map_mul' a b := by
    have ha : a⁻¹ * E.idMor.hom (E.src.hom a) ∈ E.src.hom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, src_idMor_apply, inv_mul_cancel]
    have hb : E.idMor.hom (E.tgt.hom b) * b⁻¹ ∈ E.tgt.hom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, tgt_idMor_apply, mul_inv_cancel]
    calc E.idMor.hom (E.tgt.hom (a * b)) * (a * b)⁻¹ * E.idMor.hom (E.src.hom (a * b))
        = E.idMor.hom (E.tgt.hom a) *
            ((E.idMor.hom (E.tgt.hom b) * b⁻¹) * (a⁻¹ * E.idMor.hom (E.src.hom a))) *
            E.idMor.hom (E.src.hom b) := by
          simp only [map_mul]
          group
      _ = E.idMor.hom (E.tgt.hom a) *
            ((a⁻¹ * E.idMor.hom (E.src.hom a)) * (E.idMor.hom (E.tgt.hom b) * b⁻¹)) *
            E.idMor.hom (E.src.hom b) := by
          rw [commute_ker_src_tgt E ha hb]
      _ = (E.idMor.hom (E.tgt.hom a) * a⁻¹ * E.idMor.hom (E.src.hom a)) *
            (E.idMor.hom (E.tgt.hom b) * b⁻¹ * E.idMor.hom (E.src.hom b)) := by group

/-- Evaluation of `PaperLib.CategoryTheory.InternalCategory.grpInvHom`. -/
@[simp, grind =]
lemma grpInvHom_apply (E : InternalCategory GrpCat.{u}) (g : E.mor) :
    grpInvHom E g = E.idMor.hom (E.tgt.hom g) * g⁻¹ * E.idMor.hom (E.src.hom g) := rfl

/-- Internal groupoid inversion morphism `E.mor ⟶ E.mor` in `GrpCat.{u}` on any
`E : InternalCategory GrpCat.{u}`. -/
@[expose]
def grpInv (E : InternalCategory GrpCat.{u}) : E.mor ⟶ E.mor :=
  GrpCat.ofHom (grpInvHom E)

/-- Explicit unfolding of `PaperLib.CategoryTheory.InternalCategory.grpInv`. -/
lemma grpInv_def (E : InternalCategory GrpCat.{u}) :
    grpInv E = GrpCat.ofHom (grpInvHom E) := rfl

/-- Source of the internal inverse `grpInv E` is `E.tgt`. -/
@[reassoc (attr := simp)]
lemma grpInv_src (E : InternalCategory GrpCat.{u}) :
    grpInv E ≫ E.src = E.tgt :=
  GrpCat.hom_ext <| MonoidHom.ext fun g ↦ by
    simp only [grpInv_def, GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply,
      grpInvHom_apply, map_mul, map_inv, src_idMor_apply]
    group

/-- Target of the internal inverse `grpInv E` is `E.src`. -/
@[reassoc (attr := simp)]
lemma grpInv_tgt (E : InternalCategory GrpCat.{u}) :
    grpInv E ≫ E.tgt = E.src :=
  GrpCat.hom_ext <| MonoidHom.ext fun g ↦ by
    simp only [grpInv_def, GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply,
      grpInvHom_apply, map_mul, map_inv, tgt_idMor_apply]
    group

/-- Right internal inverse law $m(\langle \mathrm{id}_{E_1}, \iota \rangle) = e \circ s$. -/
@[simp]
lemma compGeneralized_self_grpInv (E : InternalCategory GrpCat.{u}) :
    E.compGeneralized (𝟙 E.mor) (grpInv E) (by rw [Category.id_comp, grpInv_src]) =
      E.src ≫ E.idMor := by
  refine GrpCat.hom_ext <| MonoidHom.ext fun g ↦ ?_
  let l := E.isPullback.lift (𝟙 E.mor) (grpInv E) (by rw [Category.id_comp, grpInv_src])
  have hl₁ : E.fst.hom (l.hom g) = g := by
    change (l ≫ E.fst).hom g = g
    rw [E.isPullback.lift_fst]
    rfl
  have hl₂ : E.snd.hom (l.hom g) = grpInvHom E g := by
    change (l ≫ E.snd).hom g = grpInvHom E g
    rw [E.isPullback.lift_snd]
    rfl
  change E.compMor.hom (l.hom g) = E.idMor.hom (E.src.hom g)
  rw [compMor_eq_fst_mul_inv_idMor_tgt_mul_snd E, hl₁, hl₂, grpInvHom_apply]
  group

/-- Left internal inverse law $m(\langle \iota, \mathrm{id}_{E_1} \rangle) = e \circ t$. -/
@[simp]
lemma compGeneralized_grpInv_self (E : InternalCategory GrpCat.{u}) :
    E.compGeneralized (grpInv E) (𝟙 E.mor) (by rw [grpInv_tgt, Category.id_comp]) =
      E.tgt ≫ E.idMor := by
  refine GrpCat.hom_ext <| MonoidHom.ext fun g ↦ ?_
  let l := E.isPullback.lift (grpInv E) (𝟙 E.mor) (by rw [grpInv_tgt, Category.id_comp])
  have hl₁ : E.fst.hom (l.hom g) = grpInvHom E g := by
    change (l ≫ E.fst).hom g = grpInvHom E g
    rw [E.isPullback.lift_fst]
    rfl
  have hl₂ : E.snd.hom (l.hom g) = g := by
    change (l ≫ E.snd).hom g = g
    rw [E.isPullback.lift_snd]
    rfl
  have htgt : E.tgt.hom (grpInvHom E g) = E.src.hom g :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (grpInv_tgt E)) g
  change E.compMor.hom (l.hom g) = E.idMor.hom (E.tgt.hom g)
  rw [compMor_eq_fst_mul_inv_idMor_tgt_mul_snd E, hl₁, hl₂, htgt, grpInvHom_apply]
  group

/-- The source-kernel crossed module $\mathcal{K}(E) = (\ker(s_E), E_0, \cdot, t_E|_{\ker(s_E)})$
extracted from an internal category `E : InternalCategory GrpCat.{u}`. -/
@[expose, simps bot bdy, implicit_reducible]
noncomputable def toCrossedModuleCatObj (E : InternalCategory GrpCat.{u}) :
    CrossedModuleCat.{u} where
  top := GrpCat.of (CatOneKer E.src.hom)
  bot := E.obj
  act := CatOneKer.instMulDistribMulAction E.src.hom E.idMor.hom
  bdy := catOneKerBdy E.src.hom E.tgt.hom
  isCrossed := CatOneKer.instIsCrossedModuleBdy E.src.hom E.tgt.hom E.idMor.hom

/-- Explicit unfolding of `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleCatObj`. -/
lemma toCrossedModuleCatObj_def (E : InternalCategory GrpCat.{u}) :
    toCrossedModuleCatObj E =
      { top := GrpCat.of (CatOneKer E.src.hom)
        bot := E.obj
        act := CatOneKer.instMulDistribMulAction E.src.hom E.idMor.hom
        bdy := catOneKerBdy E.src.hom E.tgt.hom
        isCrossed := CatOneKer.instIsCrossedModuleBdy E.src.hom E.tgt.hom E.idMor.hom } := rfl

/-- Top group object of `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleCatObj`. -/
lemma toCrossedModuleCatObj_top (E : InternalCategory GrpCat.{u}) :
    (toCrossedModuleCatObj E).top = GrpCat.of (CatOneKer E.src.hom) := rfl

/-- Underlying `CatOneGroupHom` of an internal functor `f : E ⟶ B` in `GrpCat.{u}`. -/
def toCatOneGroupHom {E B : InternalCategory GrpCat.{u}} (f : E ⟶ B) :
    CatOneGroupHom E.src.hom E.tgt.hom E.idMor.hom B.src.hom B.tgt.hom B.idMor.hom where
  homTotal := f.map.hom
  homBase := f.obj.hom
  comm_source' g := DFunLike.congr_fun (congrArg GrpCat.Hom.hom f.map_src) g
  comm_target' g := DFunLike.congr_fun (congrArg GrpCat.Hom.hom f.map_tgt) g
  comm_embed' x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom f.idMor_map) x

/-- Morphism of source-kernel crossed modules induced by an internal functor `f : E ⟶ B` in
`GrpCat.{u}`. -/
@[expose, simps]
noncomputable def toCrossedModuleHom {E B : InternalCategory GrpCat.{u}} (f : E ⟶ B) :
    toCrossedModuleCatObj E ⟶ toCrossedModuleCatObj B where
  hom := (toCatOneGroupHom f).toCrossedModuleHom

/-- Explicit unfolding of `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleHom`. -/
lemma toCrossedModuleHom_def {E B : InternalCategory GrpCat.{u}} (f : E ⟶ B) :
    toCrossedModuleHom f = ⟨(toCatOneGroupHom f).toCrossedModuleHom⟩ := rfl

/-- The source-kernel extraction functor
$\mathcal{K} : \mathrm{InternalCategory}\;\mathrm{GrpCat} \to \mathrm{CrossedModuleCat}$. -/
@[expose, simps]
noncomputable def toCrossedModuleCat : InternalCategory GrpCat.{u} ⥤ CrossedModuleCat.{u} where
  obj := toCrossedModuleCatObj
  map := toCrossedModuleHom
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Explicit unfolding of `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleCat`. -/
lemma toCrossedModuleCat_def :
    toCrossedModuleCat.{u} =
      { obj := toCrossedModuleCatObj
        map := toCrossedModuleHom
        map_id := toCrossedModuleCat.map_id
        map_comp := toCrossedModuleCat.map_comp } := rfl

end InternalCategory

/-! ### 3. The Brown--Spencer / Mac Lane Equivalence -/

namespace CrossedModuleCat

/-- Component isomorphism $\eta_X : X \xrightarrow{\sim} \mathcal{K}(\mathcal{I}(X))$ in
`CrossedModuleCat.{u}` sending $t_1 \in T$ to $(t_1, 1) \in \ker(s_X)$ and acting as the identity
on $G$. -/
@[expose]
noncomputable def internalCategoryUnitAppIso (X : CrossedModuleCat.{u}) :
    X ≅ InternalCategory.toCrossedModuleCatObj (toInternalCategoryObj X) :=
  (lodayCrossedModuleEquiv X.bdy).toIso

/-- Top component of `internalCategoryUnitAppIso` on elements. -/
@[simp]
lemma internalCategoryUnitAppIso_hom_homTop_apply (X : CrossedModuleCat.{u}) (t : X.top) :
    (internalCategoryUnitAppIso X).hom.hom.homTop t = lodayTopMulEquiv X.top X.bot t := rfl

/-- Base component of `internalCategoryUnitAppIso` is the identity homomorphism. -/
@[simp]
lemma internalCategoryUnitAppIso_hom_homBot (X : CrossedModuleCat.{u}) :
    (internalCategoryUnitAppIso X).hom.hom.homBot = MonoidHom.id X.bot := rfl

/-- Natural unit isomorphism
$\eta : \mathbf{1}_{\mathrm{CrossedModuleCat}} \cong \mathcal{I} \ggg \mathcal{K}$ of the
Brown--Spencer / Mac Lane equivalence. -/
@[expose]
noncomputable def internalCategoryUnitIso :
    𝟭 CrossedModuleCat.{u} ≅ toInternalCategory.{u} ⋙ InternalCategory.toCrossedModuleCat.{u} :=
  NatIso.ofComponents internalCategoryUnitAppIso fun {X Y} f ↦ by
    apply CrossedModuleCat.Hom.ext
    exact (lodayCrossedModuleEquiv_naturality f.hom).symm

/-- Forward component of `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryUnitIso`. -/
@[simp]
lemma internalCategoryUnitIso_hom_app (X : CrossedModuleCat.{u}) :
    internalCategoryUnitIso.hom.app X = (internalCategoryUnitAppIso X).hom := rfl

/-- Inverse component of `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryUnitIso`. -/
@[simp]
lemma internalCategoryUnitIso_inv_app (X : CrossedModuleCat.{u}) :
    internalCategoryUnitIso.inv.app X = (internalCategoryUnitAppIso X).inv := rfl

/-- Component isomorphism $\varepsilon_E : \mathcal{I}(\mathcal{K}(E)) \xrightarrow{\sim} E$ in
`InternalCategory GrpCat.{u}` acting as $\mathrm{id}_{E_0}$ on objects and $(k, x) \mapsto k \cdot
e(x)$ on morphisms. -/
@[expose]
noncomputable def internalCategoryCounitAppIso (E : InternalCategory GrpCat.{u}) :
    toInternalCategoryObj (InternalCategory.toCrossedModuleCatObj E) ≅ E :=
  let _ := CatOneKer.instMulDistribMulAction E.src.hom E.idMor.hom
  let E' := toInternalCategoryObj (InternalCategory.toCrossedModuleCatObj E)
  let ψEquiv : E'.mor ≃* E.mor := lodayTotalMulEquiv E.src.hom E.tgt.hom E.idMor.hom
  have hsrc : ψEquiv.toGrpIso.hom ≫ E.src = E'.src ≫ (Iso.refl E.obj).hom :=
    GrpCat.hom_ext <| MonoidHom.ext fun p ↦
      (lodayCatOneEquiv E.src.hom E.tgt.hom E.idMor.hom).comm_source p
  have htgt : ψEquiv.toGrpIso.hom ≫ E.tgt = E'.tgt ≫ (Iso.refl E.obj).hom :=
    GrpCat.hom_ext <| MonoidHom.ext fun p ↦
      (lodayCatOneEquiv E.src.hom E.tgt.hom E.idMor.hom).comm_target p
  have hid : E'.idMor ≫ ψEquiv.toGrpIso.hom = (Iso.refl E.obj).hom ≫ E.idMor :=
    GrpCat.hom_ext <| MonoidHom.ext fun x ↦
      (lodayCatOneEquiv E.src.hom E.tgt.hom E.idMor.hom).comm_embed x
  InternalCategory.isoMk (Iso.refl E.obj) ψEquiv.toGrpIso hsrc htgt hid
    (by
      refine GrpCat.hom_ext <|
        MonoidHom.ext fun (c : CompDom (InternalCategory.toCrossedModuleCatObj E)) ↦ ?_
      let k₂ : CatOneKer E.src.hom := c.left
      let k₁ : CatOneKer E.src.hom := c.right.left
      let x₁ : E.obj := c.right.right
      let L := E.isPullback.lift (E'.fst ≫ ψEquiv.toGrpIso.hom) (E'.snd ≫ ψEquiv.toGrpIso.hom)
        (by rw [Category.assoc, htgt, ← Category.assoc, E'.isPullback.w,
          Category.assoc, ← hsrc, ← Category.assoc])
      have hL₁ : E.fst.hom (L.hom c) = k₁.val * E.idMor.hom x₁ := by
        change (L ≫ E.fst).hom c = _
        rw [E.isPullback.lift_fst]
        rfl
      have hL₂ : E.snd.hom (L.hom c) =
          k₂.val * E.idMor.hom (E.tgt.hom k₁.val * x₁) := by
        change (L ≫ E.snd).hom c = _
        rw [E.isPullback.lift_snd]
        let snd_c : CrossedSemidirect (CatOneKer E.src.hom) E.obj :=
          compDomSnd (InternalCategory.toCrossedModuleCatObj E) c
        change lodayTotalMulEquiv E.src.hom E.tgt.hom E.idMor.hom snd_c = _
        rw [lodayTotalMulEquiv_apply]
        have hleft : snd_c.left = k₂ := left_compDomSnd (InternalCategory.toCrossedModuleCatObj E) c
        have hright : snd_c.right = E.tgt.hom k₁.val * x₁ :=
          right_compDomSnd (InternalCategory.toCrossedModuleCatObj E) c
        rw [hleft, hright]
      have htgt₁ : E.tgt.hom (E.fst.hom (L.hom c)) = E.tgt.hom k₁.val * x₁ := by
        rw [hL₁, map_mul]
        have hid_tgt : E.tgt.hom (E.idMor.hom x₁) = x₁ :=
          DFunLike.congr_fun (congrArg GrpCat.Hom.hom E.id_tgt) x₁
        rw [hid_tgt]
      have hlhs : (E'.compMor ≫ ψEquiv.toGrpIso.hom).hom c =
          k₂.val * k₁.val * E.idMor.hom x₁ := by
        let mul_c : CrossedSemidirect (CatOneKer E.src.hom) E.obj :=
          compDomMul (InternalCategory.toCrossedModuleCatObj E) c
        change lodayTotalMulEquiv E.src.hom E.tgt.hom E.idMor.hom mul_c = _
        rw [lodayTotalMulEquiv_apply]
        have hmul_left : mul_c.left = k₂ * k₁ :=
          left_compDomMul (InternalCategory.toCrossedModuleCatObj E) c
        have hmul_right : mul_c.right = x₁ :=
          right_compDomMul (InternalCategory.toCrossedModuleCatObj E) c
        rw [hmul_left, hmul_right, CatOneKer.val_mul]
      have hrhs : (L ≫ E.compMor).hom c = E.compMor.hom (L.hom c) := rfl
      rw [hlhs, hrhs, InternalCategory.compMor_eq_snd_mul_inv_idMor_tgt_mul_fst E (L.hom c),
        htgt₁, hL₁, hL₂]
      group)

/-- Object component of `internalCategoryCounitAppIso.hom`. -/
@[simp]
lemma internalCategoryCounitAppIso_hom_obj (E : InternalCategory GrpCat.{u}) :
    (internalCategoryCounitAppIso E).hom.obj = 𝟙 E.obj := rfl

/-- Morphism component of `internalCategoryCounitAppIso.hom` on elements. -/
@[simp]
lemma internalCategoryCounitAppIso_hom_map_apply (E : InternalCategory GrpCat.{u})
    (p : @CrossedSemidirect (CatOneKer E.src.hom) E.obj _ _
      (CatOneKer.instMulDistribMulAction E.src.hom E.idMor.hom)) :
    (internalCategoryCounitAppIso E).hom.map.hom p = p.left.val * E.idMor.hom p.right := rfl

/-- Natural counit isomorphism
$\varepsilon : \mathcal{K} \ggg \mathcal{I} \cong
\mathbf{1}_{\mathrm{InternalCategory}\;\mathrm{GrpCat}}$ of the Brown--Spencer / Mac Lane
equivalence. -/
@[expose]
noncomputable def internalCategoryCounitIso :
    InternalCategory.toCrossedModuleCat.{u} ⋙ toInternalCategory.{u} ≅
      𝟭 (InternalCategory GrpCat.{u}) :=
  NatIso.ofComponents internalCategoryCounitAppIso fun {E B} f ↦ by
    refine InternalCategory.hom_ext ?_ ?_
    · exact GrpCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)
    · refine GrpCat.hom_ext <| MonoidHom.ext fun p ↦ ?_
      have hnat := DFunLike.congr_fun
        (congrArg CatOneGroupHom.homTotal
          (lodayCatOneEquiv_naturality (InternalCategory.toCatOneGroupHom f))) p
      exact hnat.symm

/-- Forward component of `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryCounitIso`. -/
@[simp]
lemma internalCategoryCounitIso_hom_app (E : InternalCategory GrpCat.{u}) :
    internalCategoryCounitIso.hom.app E = (internalCategoryCounitAppIso E).hom := rfl

/-- Inverse component of `PaperLib.CategoryTheory.CrossedModuleCat.internalCategoryCounitIso`. -/
@[simp]
lemma internalCategoryCounitIso_inv_app (E : InternalCategory GrpCat.{u}) :
    internalCategoryCounitIso.inv.app E = (internalCategoryCounitAppIso E).inv := rfl

/-- Left triangle identity $\varepsilon_{\mathcal{I}(X)} \circ \mathcal{I}(\eta_X) =
\mathrm{id}_{\mathcal{I}(X)}$ for the Brown--Spencer / Mac Lane equivalence. -/
theorem toInternalCategory_unit_comp_counit (X : CrossedModuleCat.{u}) :
    toInternalCategory.map (internalCategoryUnitIso.hom.app X) ≫
      internalCategoryCounitIso.hom.app (toInternalCategory.obj X) =
      𝟙 (toInternalCategory.obj X) := by
  refine InternalCategory.hom_ext (GrpCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)) ?_
  refine GrpCat.hom_ext <| MonoidHom.ext fun p ↦ ?_
  change SemidirectProduct.inl p.left * SemidirectProduct.inr p.right = p
  exact SemidirectProduct.inl_left_mul_inr_right p

/-- Right triangle identity $\mathcal{K}(\varepsilon_E) \circ \eta_{\mathcal{K}(E)} =
\mathrm{id}_{\mathcal{K}(E)}$ for the Brown--Spencer / Mac Lane equivalence. -/
theorem unit_comp_toCrossedModuleCat_counit (E : InternalCategory GrpCat.{u}) :
    internalCategoryUnitIso.hom.app (InternalCategory.toCrossedModuleCat.obj E) ≫
      InternalCategory.toCrossedModuleCat.map (internalCategoryCounitIso.hom.app E) =
      𝟙 (InternalCategory.toCrossedModuleCat.obj E) := by
  refine CrossedModuleCat.hom_ext
    (MonoidHom.ext fun x ↦ CatOneKer.ext ?_)
    (MonoidHom.ext fun _ ↦ rfl)
  change (x : CatOneKer E.src.hom).val * E.idMor.hom 1 =
    (x : CatOneKer E.src.hom).val
  rw [map_one, mul_one]

/-- The Brown--Spencer / Mac Lane equivalence of categories
`CrossedModuleCat.{u} ≌ InternalCategory GrpCat.{u}` between crossed modules of groups and internal
categories in `GrpCat.{u}`. -/
@[expose, simps]
noncomputable def internalCategoryEquivalence :
    CrossedModuleCat.{u} ≌ InternalCategory GrpCat.{u} where
  functor := toInternalCategory
  inverse := InternalCategory.toCrossedModuleCat
  unitIso := internalCategoryUnitIso
  counitIso := internalCategoryCounitIso
  functor_unitIso_comp := toInternalCategory_unit_comp_counit

/-- `PaperLib.CategoryTheory.CrossedModuleCat.toInternalCategory` is an equivalence of
categories. -/
instance instIsEquivalenceToInternalCategory : (toInternalCategory.{u}).IsEquivalence :=
  internalCategoryEquivalence.isEquivalence_functor

end CrossedModuleCat

/-- `PaperLib.CategoryTheory.InternalCategory.toCrossedModuleCat` is an equivalence of
categories. -/
instance InternalCategory.instIsEquivalenceToCrossedModuleCat :
    (InternalCategory.toCrossedModuleCat.{u}).IsEquivalence :=
  CrossedModuleCat.internalCategoryEquivalence.isEquivalence_inverse

/-! ### 4. Non-Abelian Separation Witnesses on $S_3$ in `InternalCategory GrpCat.{0}` -/

namespace CrossedModuleCat

section PermFin3Witnesses

/-- The internal category $\mathcal{I}(\mathrm{id}_{S_3})$ in `GrpCat.{0}` associated to the
conjugation crossed module $\mathrm{id}_{S_3} : S_3 \to S_3$. -/
noncomputable def conjPermFin3InternalCategory : InternalCategory GrpCat.{0} :=
  toInternalCategory.obj (ofGrp.obj (GrpCat.of (Equiv.Perm (Fin 3))))

/-- The object group of `conjPermFin3InternalCategory` has order $6$. -/
theorem card_obj_conjPermFin3InternalCategory :
    Nat.card conjPermFin3InternalCategory.obj = 6 := by
  change Nat.card (Equiv.Perm (Fin 3)) = 6
  rw [Nat.card_perm, Nat.card_fin]
  rfl

/-- The morphism group $S_3 \rtimes S_3$ of `conjPermFin3InternalCategory` has order $36$. -/
theorem card_mor_conjPermFin3InternalCategory :
    Nat.card conjPermFin3InternalCategory.mor = 36 := by
  change Nat.card (CrossedSemidirect (ofGrp.obj (GrpCat.of (Equiv.Perm (Fin 3)))).top
    (ofGrp.obj (GrpCat.of (Equiv.Perm (Fin 3)))).bot) = 36
  rw [SemidirectProduct.card]
  change Nat.card (Equiv.Perm (Fin 3)) * Nat.card (Equiv.Perm (Fin 3)) = 36
  rw [Nat.card_perm, Nat.card_fin]
  rfl

/-- The composable-pair group $S_3 \rtimes (S_3 \rtimes S_3)$ of `conjPermFin3InternalCategory` has
order $216$. -/
theorem card_compDom_conjPermFin3InternalCategory :
    Nat.card conjPermFin3InternalCategory.compDom = 216 := by
  change Nat.card (CompDom (ofGrp.obj (GrpCat.of (Equiv.Perm (Fin 3))))) = 216
  rw [SemidirectProduct.card, SemidirectProduct.card]
  change Nat.card (Equiv.Perm (Fin 3)) *
    (Nat.card (Equiv.Perm (Fin 3)) * Nat.card (Equiv.Perm (Fin 3))) = 216
  rw [Nat.card_perm, Nat.card_fin]
  rfl

/-- The object group $S_3$ of `conjPermFin3InternalCategory` is non-abelian. -/
theorem not_isMulCommutative_obj_conjPermFin3InternalCategory :
    ¬ IsMulCommutative conjPermFin3InternalCategory.obj := fun h ↦
  NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (commutatorElement_eq_one_iff_mul_comm.mpr
      (h.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)))

/-- The morphism group $S_3 \rtimes S_3$ of `conjPermFin3InternalCategory` is non-abelian. -/
theorem not_isMulCommutative_mor_conjPermFin3InternalCategory :
    ¬ IsMulCommutative conjPermFin3InternalCategory.mor :=
  not_isMulCommutative_semidirect_id_perm_fin3

/-- Source and target morphisms of `conjPermFin3InternalCategory` are distinct. -/
theorem src_ne_tgt_conjPermFin3InternalCategory :
    conjPermFin3InternalCategory.src ≠ conjPermFin3InternalCategory.tgt := fun h ↦ by
  let p : conjPermFin3InternalCategory.mor := SemidirectProduct.inl (Equiv.swap (0 : Fin 3) 1)
  have hp : (1 : Equiv.Perm (Fin 3)) = Equiv.swap (0 : Fin 3) 1 :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) p
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hp) (by decide)

/-- `conjPermFin3InternalCategory` is not isomorphic in `InternalCategory GrpCat.{0}` to any
discrete internal category. -/
theorem not_exists_iso_discrete_conjPermFin3InternalCategory :
    ¬ ∃ H : GrpCat.{0},
      Nonempty (conjPermFin3InternalCategory ≅ InternalCategory.discrete H) := by
  rintro ⟨H, ⟨e⟩⟩
  exact src_ne_tgt_conjPermFin3InternalCategory (InternalCategory.src_eq_tgt_of_iso_discrete e)

/-- The bundled normal-subgroup crossed module $A_3 \hookrightarrow S_3$ on
`alternatingGroup (Fin 3)`. -/
noncomputable def altPermFin3CrossedModule : CrossedModuleCat.{0} :=
  @CrossedModuleCat.mk
    (GrpCat.of (alternatingGroup (Fin 3))) (GrpCat.of (Equiv.Perm (Fin 3)))
    (Subgroup.conjugationAction (alternatingGroup (Fin 3)))
    (alternatingGroup (Fin 3)).subtype
    (Subgroup.Normal.isCrossedModule_subtype (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3)))

/-- The internal category $\mathcal{I}(A_3 \hookrightarrow S_3)$ in `GrpCat.{0}` associated to
`altPermFin3CrossedModule`. -/
noncomputable def altPermFin3InternalCategory : InternalCategory GrpCat.{0} :=
  toInternalCategory.obj altPermFin3CrossedModule

/-- The object group of `altPermFin3InternalCategory` has order $6$. -/
theorem card_obj_altPermFin3InternalCategory :
    Nat.card altPermFin3InternalCategory.obj = 6 := by
  change Nat.card (Equiv.Perm (Fin 3)) = 6
  rw [Nat.card_perm, Nat.card_fin]
  rfl

/-- The morphism group $A_3 \rtimes S_3$ of `altPermFin3InternalCategory` has order $18$. -/
theorem card_mor_altPermFin3InternalCategory :
    Nat.card altPermFin3InternalCategory.mor = 18 := by
  change Nat.card (CrossedSemidirect altPermFin3CrossedModule.top
    altPermFin3CrossedModule.bot) = 18
  rw [SemidirectProduct.card]
  change Nat.card (alternatingGroup (Fin 3)) * Nat.card (Equiv.Perm (Fin 3)) = 18
  rw [TauCeti.card_alternatingGroup_fin_three, Nat.card_perm, Nat.card_fin]
  rfl

/-- The morphism group $A_3 \rtimes S_3$ of `altPermFin3InternalCategory` is non-abelian. -/
theorem not_isMulCommutative_mor_altPermFin3InternalCategory :
    ¬ IsMulCommutative altPermFin3InternalCategory.mor := fun h ↦ by
  let e : Equiv.Perm (Fin 3) →* altPermFin3InternalCategory.mor :=
    altPermFin3InternalCategory.idMor.hom
  have hc := h.is_comm.comm (e (Equiv.swap (0 : Fin 3) 1)) (e (Equiv.swap 1 2))
  rw [← map_mul, ← map_mul] at hc
  exact NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (commutatorElement_eq_one_iff_mul_comm.mpr (SemidirectProduct.inr_injective hc))

/-- Source and target morphisms of `altPermFin3InternalCategory` are distinct. -/
theorem src_ne_tgt_altPermFin3InternalCategory :
    altPermFin3InternalCategory.src ≠ altPermFin3InternalCategory.tgt := fun h ↦ by
  let c₃ : altPermFin3CrossedModule.top :=
    ⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
      decide⟩
  let p : altPermFin3InternalCategory.mor := SemidirectProduct.inl c₃
  have hp : (1 : Equiv.Perm (Fin 3)) = c₃.1 :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) p
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hp) (by decide)

/-- `altPermFin3InternalCategory` is not isomorphic in `InternalCategory GrpCat.{0}` to any
discrete internal category. -/
theorem not_exists_iso_discrete_altPermFin3InternalCategory :
    ¬ ∃ H : GrpCat.{0},
      Nonempty (altPermFin3InternalCategory ≅ InternalCategory.discrete H) := by
  rintro ⟨H, ⟨e⟩⟩
  exact src_ne_tgt_altPermFin3InternalCategory (InternalCategory.src_eq_tgt_of_iso_discrete e)

/-- `altPermFin3InternalCategory` and `conjPermFin3InternalCategory` are non-isomorphic in
`InternalCategory GrpCat.{0}` (their morphism groups have orders $18 \neq 36$). -/
theorem isEmpty_iso_alt_conj_perm_fin3 :
    IsEmpty (altPermFin3InternalCategory ≅ conjPermFin3InternalCategory) :=
  ⟨fun e ↦ by
    let morIso : altPermFin3InternalCategory.mor ≅ conjPermFin3InternalCategory.mor :=
      (InternalCategory.morFunctor GrpCat.{0}).mapIso e
    have hcard := Nat.card_congr morIso.groupIsoToMulEquiv.toEquiv
    rw [card_mor_altPermFin3InternalCategory, card_mor_conjPermFin3InternalCategory] at hcard
    omega⟩

section NegativePeifferObstruction

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- Under the trivial action of $S_3$ on $S_3$ and trivial boundary $1 : S_3 \to S_3$, the
associated reflexive graph in `GrpCat.{0}` violates kernel commutation and admits no internal
category structure in `GrpCat.{0}`. -/
theorem not_exists_internalCategory_grp_one_perm_fin3 :
    ¬ ∃ E : InternalCategory GrpCat.{0},
      ∃ (h₀ : E.obj = GrpCat.of (Equiv.Perm (Fin 3)))
        (h₁ : E.mor = GrpCat.of (CrossedSemidirect (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))),
        E.src = eqToHom h₁ ≫
            GrpCat.ofHom (catOneSource (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) ≫
            eqToHom h₀.symm ∧
          E.tgt = eqToHom h₁ ≫
            GrpCat.ofHom (catOneTarget (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))) ≫
            eqToHom h₀.symm ∧
          E.idMor = eqToHom h₀ ≫
            GrpCat.ofHom (catOneEmbed (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) ≫
            eqToHom h₁.symm := by
  rintro ⟨E, h₀, h₁, hsrc, htgt, hid⟩
  cases E with
  | mk obj mor compDom src tgt idMor fst snd isPb compMor
      id_src id_tgt comp_src comp_tgt id_comp_mor comp_id_mor assoc_mor =>
    dsimp at h₀ h₁ hsrc htgt hid
    subst h₀ h₁
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hsrc htgt hid
    subst hsrc htgt hid
    let E' : InternalCategory GrpCat.{0} :=
      ⟨_, _, compDom, _, _, _, fst, snd, isPb, compMor, id_src, id_tgt, comp_src, comp_tgt,
        id_comp_mor, comp_id_mor, assoc_mor⟩
    exact not_isCatOneGroup_semidirect_one_perm_fin3 (InternalCategory.instIsCatOneGroup E')

end NegativePeifferObstruction

end PermFin3Witnesses

end CrossedModuleCat

end PaperLib.CategoryTheory
