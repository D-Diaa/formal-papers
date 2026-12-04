module

public import PaperLib.AlgebraicGeometry.Noncommutative.PointStack.Basic
public import PaperLib.AlgebraicGeometry.Noncommutative.PointStack.Connected

import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Tactic.Ring

/-!
# Point Stack Presentations, Gluing Squares, and Connected-Graded Coarse Moduli

Continuing `PointStack/Basic.lean`, for a quiver `Q` and a two-sided ideal `I` of `kQ`, this module
establishes:
1. the fiberwise rank-one quiver representation presentation of `weakPointStack` and
   `strongPointStack`;
2. scheme-theoretic sufficiency of top degree-`d` multilinearizations for the strong point scheme
   `U_d(A)`;
3. equivariant truncation morphisms on weak and strong point schemes/prestacks and 2-Cartesian
   gluing equivalences when `I` is generated in degrees `≤ N`;
4. for connected-graded `kQ / I` (`[Unique Q]`), equality `weakPointScheme = strongPointScheme`,
   diagonal stabilizer of the vertex-torus action, freeness of the rigidified `𝔾_m^d`-action, the
   glued point scheme `Γ_{A, d}` (`connectedPointScheme`), and its universal categorical and
   coarse moduli properties;
5. concrete `[Nontrivial]` witnesses (positive locus/coarse-moduli witnesses and hypothesis-
   sharpness witnesses for multi-vertex quivers and unrigidified torus stabilizers).

## Main declarations

* `TauCeti.AlgebraicGeometry.IsWeakAuxQuiverRep`, `TauCeti.AlgebraicGeometry.IsStrongAuxQuiverRep`,
  `TauCeti.AlgebraicGeometry.weakPointStackToRep`,
  `TauCeti.AlgebraicGeometry.strongPointStackToRep`,
  `TauCeti.AlgebraicGeometry.weakPointStackToRepFullyFaithful`,
  `TauCeti.AlgebraicGeometry.strongPointStackToRepFullyFaithful`,
  `TauCeti.AlgebraicGeometry.isEquivalence_weakPointStackToRep_of_trivial`,
  `TauCeti.AlgebraicGeometry.isEquivalence_strongPointStackToRep_of_trivial`.
* `TauCeti.AlgebraicGeometry.classicTopIdeal`,
  `TauCeti.AlgebraicGeometry.mem_strongPointLocus_iff_topMultilinPoly`,
  `TauCeti.AlgebraicGeometry.strongPointSchemeIsoClassic`.
* `TauCeti.AlgebraicGeometry.weakPointTruncMap`, `TauCeti.AlgebraicGeometry.strongPointTruncMap`,
  `TauCeti.AlgebraicGeometry.isEquivariant_weakPointTruncMap`,
  `TauCeti.AlgebraicGeometry.isEquivariant_strongPointTruncMap`,
  `TauCeti.AlgebraicGeometry.weakTruncStackMap`, `TauCeti.AlgebraicGeometry.strongTruncStackMap`,
  `TauCeti.AlgebraicGeometry.weakPointStackGluingFunctor`,
  `TauCeti.AlgebraicGeometry.strongPointStackGluingFunctor`,
  `TauCeti.AlgebraicGeometry.isEquivalence_weakPointStackGluingFunctor`,
  `TauCeti.AlgebraicGeometry.isEquivalence_strongPointStackGluingFunctor`.
* `TauCeti.AlgebraicGeometry.weakPointScheme_eq_strongPointScheme_of_subsingleton`,
  `TauCeti.AlgebraicGeometry.stabilizer_strongPointScheme_eq_diagonal`,
  `TauCeti.AlgebraicGeometry.isFreeAction_rigidTorus_strongPointScheme`,
  `TauCeti.AlgebraicGeometry.connectedPointScheme`,
  `TauCeti.AlgebraicGeometry.connectedPointQuotientToScheme`,
  `TauCeti.AlgebraicGeometry.isCategoricalModuli_connectedPointQuotientToScheme`,
  `TauCeti.AlgebraicGeometry.isCoarseModuli_connectedPointQuotientToScheme`.
* `TauCeti.AlgebraicGeometry.nontrivial_strongPointLocus_twoLoop`,
  `TauCeti.AlgebraicGeometry.nonempty_connectedPointScheme_twoLoop`,
  `TauCeti.AlgebraicGeometry.weakPointLocus_ne_strongPointLocus_witness`,
  `TauCeti.AlgebraicGeometry.not_isFreeAction_fullTorus_strongPointScheme_twoLoop`.
-/

public section

open CategoryTheory Limits Opposite Bicategory MonoidalCategory
open _root_.AlgebraicGeometry
open TauCeti TauCeti.PathAlgebra

universe u v w

namespace TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry

/-! ### 1. Presentation in the Rank-One Quiver Representation Stack -/

section QuiverRepPresentation

variable (k : Type u) [CommRing k] (Q : Type u) [Quiver.{u} Q]

/-- Weak incoming local-isomorphism condition on a rank-one `Q^{(d)}`-representation `F`. -/
@[expose] def IsWeakAuxQuiverRep {d : ℕ} {T : Scheme.{u}}
    (F : RankOneQuiverRep (AuxiliaryQuiver Q d) T) : Prop :=
  ∀ (m : Fin d) (j : Q) (x : T), ∃ (s : Q) (a : s ⟶ j) (U : T.Opens), x ∈ U ∧
    IsIso ((Scheme.Modules.pullback U.ι).map (F.arrowMap (auxArrow m a)))

/-- Strong incoming and outgoing local-isomorphism condition on `F`. -/
@[expose] def IsStrongAuxQuiverRep {d : ℕ} {T : Scheme.{u}}
    (F : RankOneQuiverRep (AuxiliaryQuiver Q d) T) : Prop :=
  IsWeakAuxQuiverRep Q F ∧ ∀ (m : Fin d) (j : Q) (x : T), ∃ (t : Q) (a : j ⟶ t) (U : T.Opens),
    x ∈ U ∧ IsIso ((Scheme.Modules.pullback U.ι).map (F.arrowMap (auxArrow m a)))

private theorem isIso_pullback_arrow_of_iso {d : ℕ} {T : Scheme.{u}}
    {F F' : RankOneQuiverRep (AuxiliaryQuiver Q d) T} (e : F ≅ F') (U : T.Opens)
    {a b : AuxiliaryQuiver Q d} (ar : a ⟶ b)
    (h : IsIso ((Scheme.Modules.pullback U.ι).map (F.arrowMap ar))) :
    IsIso ((Scheme.Modules.pullback U.ι).map (F'.arrowMap ar)) := by
  have heq : F'.arrowMap ar = (e.inv.iso a).hom.hom ≫ F.arrowMap ar ≫ (e.hom.iso b).hom.hom := by
    rw [e.hom.comm ar, ← Category.assoc]
    have hinv : (e.inv.iso a).hom.hom ≫ (e.hom.iso a).hom.hom = 𝟙 _ :=
      congrArg (fun α : F' ⟶ F' ↦ (α.iso a).hom.hom) e.inv_hom_id
    rw [hinv, Category.id_comp]
  have : IsIso ((e.inv.iso a).hom.hom) := ⟨(e.inv.iso a).inv.hom,
    congrArg InducedCategory.Hom.hom (e.inv.iso a).hom_inv_id,
    congrArg InducedCategory.Hom.hom (e.inv.iso a).inv_hom_id⟩
  have : IsIso ((e.hom.iso b).hom.hom) := ⟨(e.hom.iso b).inv.hom,
    congrArg InducedCategory.Hom.hom (e.hom.iso b).hom_inv_id,
    congrArg InducedCategory.Hom.hom (e.hom.iso b).inv_hom_id⟩
  rw [heq, Functor.map_comp, Functor.map_comp]; infer_instance

theorem IsWeakAuxQuiverRep.of_iso {d : ℕ} {T : Scheme.{u}}
    {F F' : RankOneQuiverRep (AuxiliaryQuiver Q d) T} (e : F ≅ F')
    (h : IsWeakAuxQuiverRep Q F) : IsWeakAuxQuiverRep Q F' := fun m j x ↦
  let ⟨s, a, U, hxU, hIso⟩ := h m j x; ⟨s, a, U, hxU, isIso_pullback_arrow_of_iso Q e U _ hIso⟩

theorem IsStrongAuxQuiverRep.of_iso {d : ℕ} {T : Scheme.{u}}
    {F F' : RankOneQuiverRep (AuxiliaryQuiver Q d) T} (e : F ≅ F')
    (h : IsStrongAuxQuiverRep Q F) : IsStrongAuxQuiverRep Q F' :=
  ⟨h.1.of_iso Q e, fun m j x ↦
    let ⟨t, a, U, hxU, hIso⟩ := h.2 m j x
    ⟨t, a, U, hxU, isIso_pullback_arrow_of_iso Q e U _ hIso⟩⟩

private theorem isUnit_of_basicOpen_eq_top {T : Scheme.{u}} {r : Γ(T, ⊤)}
    (hr : T.basicOpen r = ⊤) : IsUnit r := by
  have hu := T.toRingedSpace.isUnit_res_basicOpen r
  let e := T.presheaf.mapIso (eqToIso hr).op
  exact (isUnit_map_iff e.hom.hom r).mp hu

private theorem isIso_pullback_globalSectionsSmul_iff {T : Scheme.{u}} (U : T.Opens)
    (r : Γ(T, ⊤)) :
    IsIso ((Scheme.Modules.pullback U.ι).map (Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) r)) ↔
      U ≤ T.basicOpen r := by
  have h1 : IsIso ((Scheme.Modules.pullback U.ι).map
      (Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) r)) ↔ IsUnit (U.ι.appTop r) := by
    rw [Scheme.Modules.pullback_map_globalSectionsSmul]
    have hconj : Scheme.Modules.globalSectionsSmul (𝟙_ (U : Scheme.{u}).Modules) (U.ι.appTop r) =
        (Scheme.Modules.pullbackObjUnitIso U.ι).inv ≫
          Scheme.Modules.globalSectionsSmul _ (U.ι.appTop r) ≫
          (Scheme.Modules.pullbackObjUnitIso U.ι).hom := by
      rw [Scheme.Modules.globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
    constructor
    · intro _
      let f := Scheme.Modules.globalSectionsSmul (𝟙_ (U : Scheme.{u}).Modules) (U.ι.appTop r)
      have hf : IsIso f := by
        change IsIso (Scheme.Modules.globalSectionsSmul _ _); rw [hconj]; infer_instance
      let e := Scheme.Modules.globalSectionsActionRingEquiv (𝟙_ (U : Scheme.{u}).Modules)
      have hef : (e (U.ι.appTop r)).asHom = f :=
        congrArg End.asHom (Scheme.Modules.globalSectionsActionRingEquiv_apply _ (U.ι.appTop r))
      have hu : IsUnit (e (U.ι.appTop r)) :=
        ⟨⟨e (U.ι.appTop r), End.of (inv f),
          End.ext (by change inv f ≫ (e (U.ι.appTop r)).asHom = 𝟙 _; rw [hef, IsIso.inv_hom_id]),
          End.ext (by change (e (U.ι.appTop r)).asHom ≫ inv f = 𝟙 _; rw [hef, IsIso.hom_inv_id])⟩,
          rfl⟩
      simpa using hu.map e.symm
    · rintro ⟨u, hu⟩
      have : IsIso (Scheme.Modules.globalSectionsSmul (𝟙_ (U : Scheme.{u}).Modules)
          (U.ι.appTop r)) := by rw [← hu]; infer_instance
      have hconj' : Scheme.Modules.globalSectionsSmul ((Scheme.Modules.pullback U.ι).obj
          (𝟙_ T.Modules)) (U.ι.appTop r) = (Scheme.Modules.pullbackObjUnitIso U.ι).hom ≫
          Scheme.Modules.globalSectionsSmul _ (U.ι.appTop r) ≫
          (Scheme.Modules.pullbackObjUnitIso U.ι).inv := by
        rw [Scheme.Modules.globalSectionsSmul_naturality, Iso.hom_inv_id_assoc]
      rw [hconj']; infer_instance
  rw [h1]; constructor
  · intro hu x hx
    have htop : U.ι ⁻¹ᵁ T.basicOpen r = ⊤ := by
      rw [Scheme.preimage_basicOpen_top, (U : Scheme.{u}).basicOpen_of_isUnit hu]
    exact (SetLike.ext_iff.mp htop ⟨x, hx⟩).mpr trivial
  · intro hle; apply isUnit_of_basicOpen_eq_top
    rw [← Scheme.preimage_basicOpen_top]; exact top_unique fun y _ ↦ hle y.2

private theorem evalRel_quiverActionToRepStackApp {d : ℕ} {T : Scheme.{u}} [T.Over (Spec (.of k))]
    (u : AuxArrowVar Q d → Γ(T, ⊤)) (y : pathAlgebra k (AuxiliaryQuiver Q d))
    (a b : AuxiliaryQuiver Q d) :
    let x : ∀ ⦃v₁ v₂ : AuxiliaryQuiver Q d⦄, (v₁ ⟶ v₂) → Γ(T, ⊤) := fun _ _ e ↦ u (auxArrowToVar e)
    ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj ⟨ULift.up x⟩).evalRel k y a b =
      Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules)
        (MvPolynomial.eval₂Hom (Scheme.Modules.baseRingToGlobalSections k T) u
          (multilinAuxElem k (vertexIdempotent k b * y * vertexIdempotent k a))) := by
  intro x; let F := (quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj ⟨ULift.up x⟩
  let c := Scheme.Modules.baseRingToGlobalSections k T
  have hpath : ∀ {v₁ v₂ : AuxiliaryQuiver Q d} (p : _root_.Quiver.Path v₁ v₂),
      F.pathMap p = Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules)
        (MvPolynomial.eval₂Hom c u (multilinAuxPath k p)) := fun p ↦ by
    induction p with
    | nil =>
      rw [RankOneQuiverRep.pathMap_nil, multilinAuxPath_nil, map_one,
        Scheme.Modules.globalSectionsSmul_one]; rfl
    | cons p e ih =>
      rw [RankOneQuiverRep.pathMap_cons, ih, multilinAuxPath_cons, map_mul,
        MvPolynomial.eval₂Hom_X', Scheme.Modules.globalSectionsSmul_mul]; rfl
  let evalTerm (p : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)) (r₀ : k) :
      (F.bundle a).obj ⟶ (F.bundle b).obj :=
    @dite _ (p.1 = a ∧ p.2.1 = b) (Classical.propDecidable _)
      (fun h ↦ Scheme.Modules.globalSectionsSmul (F.bundle a).obj (c r₀) ≫
        eqToHom (congrArg (fun v ↦ (F.bundle v).obj) h.1.symm) ≫
        F.pathMap p.2.2 ≫ eqToHom (congrArg (fun v ↦ (F.bundle v).obj) h.2)) (fun _ ↦ 0)
  have heval : ∀ z, F.evalRel k z a b =
      ((pathAlgebraBasis k (AuxiliaryQuiver Q d)).repr z).sum evalTerm := fun _ ↦ rfl
  have hlhs : ∀ z₁ z₂, F.evalRel k (z₁ + z₂) a b = F.evalRel k z₁ a b + F.evalRel k z₂ a b :=
    fun z₁ z₂ ↦ by
      rw [heval, heval, heval, map_add, Finsupp.sum_add_index']
      · intro p; dsimp only [evalTerm]; split_ifs <;> simp
      · intro p c₁ c₂; dsimp only [evalTerm]; split_ifs <;> simp [map_add, Preadditive.add_comp]
  change F.evalRel k y a b = _
  induction y using induction_linear with
  | zero =>
    change F.evalRel k 0 a b = _
    rw [heval]
    simp only [map_zero, Finsupp.sum_zero_index, mul_zero, zero_mul,
      Scheme.Modules.globalSectionsSmul_zero]
    rfl
  | add y₁ y₂ ih₁ ih₂ =>
    rw [hlhs y₁ y₂, ih₁, ih₂, mul_add, add_mul, map_add, map_add,
      Scheme.Modules.globalSectionsSmul_add]; rfl
  | single p r =>
    have hrep : (pathAlgebraBasis k (AuxiliaryQuiver Q d)).repr (single p r) =
        Finsupp.single p r := by
      rw [single_eq_smul_ofPath, map_smul]
      have hb := congrFun (coe_pathAlgebraBasis k (AuxiliaryQuiver Q d)) p
      rw [← hb, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    change F.evalRel k (single p r) a b = _
    rw [heval, hrep, Finsupp.sum_single_index (by dsimp only [evalTerm]; split_ifs <;> simp)]
    dsimp only [evalTerm]
    obtain ⟨v₁, v₂, q⟩ := p
    by_cases h : v₁ = a ∧ v₂ = b
    · obtain ⟨rfl, rfl⟩ := h
      rw [dite_eq_left ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
        hpath q]
      change Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) (c r) ≫
          Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules)
            (MvPolynomial.eval₂Hom c u (multilinAuxPath k q)) = _
      have hidemp : vertexIdempotent k v₂ * single ⟨v₁, v₂, q⟩ r * vertexIdempotent k v₁ =
          r • ofPath ⟨v₁, v₂, q⟩ := by
        rw [single_eq_smul_ofPath, mul_smul_comm, smul_mul_assoc, vertexIdempotent_mul_ofPath,
          ofPath_mul_vertexIdempotent]
      rw [hidemp, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C,
        multilinAuxElem_ofPath, Scheme.Modules.globalSectionsSmul_mul,
        Scheme.Modules.globalSectionsSmul_naturality]
    · rw [dite_eq_right h]
      change (0 : 𝟙_ T.Modules ⟶ 𝟙_ T.Modules) = _
      by_cases h2 : b = v₂
      · subst h2; have h1 : a ≠ v₁ := fun h1 ↦ h ⟨h1.symm, rfl⟩
        have hidemp : vertexIdempotent k b * single ⟨v₁, b, q⟩ r * vertexIdempotent k a = 0 := by
          rw [single_eq_smul_ofPath, mul_smul_comm, smul_mul_assoc, vertexIdempotent_mul_ofPath,
            ofPath_mul_vertexIdempotent_of_ne ⟨v₁, b, q⟩ h1, smul_zero]
        rw [hidemp, map_zero, map_zero, Scheme.Modules.globalSectionsSmul_zero]
      · have hidemp : vertexIdempotent k b * single ⟨v₁, v₂, q⟩ r * vertexIdempotent k a = 0 := by
          rw [single_eq_smul_ofPath, mul_smul_comm,
            vertexIdempotent_mul_ofPath_of_ne ⟨v₁, v₂, q⟩ h2, smul_zero, zero_mul]
        rw [hidemp, map_zero, map_zero, Scheme.Modules.globalSectionsSmul_zero]

private abbrev RelOpenStackOver {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) (T : Scheme.{u}) [T.Over (Spec (.of k))]
    [PresheafAction (torusPresheaf (AuxiliaryQuiver Q d)) (yoneda.obj (relOpenScheme k Q J U))] :
    Type (u + 1) :=
  ObjectProperty.FullSubcategory fun x : ActionPrestackObj (torusPresheaf (AuxiliaryQuiver Q d))
    (yoneda.obj (relOpenScheme k Q J U)) T ↦ x.point.down ≫ relOpenToSpec k Q J U = T ↘ _

/-- Full subcategory of `weakPointStack(T)` over `Spec k`. -/
abbrev WeakPointStackOver [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (T : Scheme.{u}) [T.Over (Spec (.of k))] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun x : ActionPrestackObj (torusPresheaf (AuxiliaryQuiver Q d))
    (yoneda.obj (weakPointScheme k Q I d)) T ↦ x.point.down ≫ weakPointToSpec k Q I d = T ↘ _

/-- Full subcategory of `strongPointStack(T)` over `Spec k`. -/
abbrev StrongPointStackOver [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (T : Scheme.{u}) [T.Over (Spec (.of k))] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun x : ActionPrestackObj (torusPresheaf (AuxiliaryQuiver Q d))
    (yoneda.obj (strongPointScheme k Q I d)) T ↦ x.point.down ≫ strongPointToSpec k Q I d = T ↘ _

/-- Full subcategory `ℛ^w_{Q^{(d)}, I^{(d)}}(T)` of weak rank-one representations annihilating
`unwrapIdeal k Q d I`. -/
abbrev WeakAuxQuiverRep (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (T : Scheme.{u})
    [T.Over (Spec (.of k))] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : RankOneQuiverRep (AuxiliaryQuiver Q d) T ↦
    F.AnnihilatesRel k (unwrapIdeal k Q d I) ∧ IsWeakAuxQuiverRep Q F

/-- Full subcategory `ℛ^s_{Q^{(d)}, I^{(d)}}(T)` of strong rank-one representations annihilating
`unwrapIdeal k Q d I`. -/
abbrev StrongAuxQuiverRep (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (T : Scheme.{u})
    [T.Over (Spec (.of k))] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : RankOneQuiverRep (AuxiliaryQuiver Q d) T ↦
    F.AnnihilatesRel k (unwrapIdeal k Q d I) ∧ IsStrongAuxQuiverRep Q F

private theorem eq_auxArrow_eval {d : ℕ} {T : Scheme.{u}}
    (r : ∀ ⦃v₁ v₂ : AuxiliaryQuiver Q d⦄, (v₁ ⟶ v₂) → Γ(T, ⊤)) :
    r = fun {a b} (ar : a ⟶ b) ↦ r (auxArrow (auxArrowToVar ar).step ar.2) := by
  funext a b ar
  cases a with | mk i s => cases b with | mk j t =>
  cases i with | mk iv hi => cases j with | mk jv hj =>
  cases ar with | mk h e =>
  have hlev : iv + 1 = jv := h.down
  subst hlev; rfl

section RelOpenRepHelper
variable {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ} {U : (auxRepScheme k Q d).Opens}
  {T : Scheme.{u}} [T.Over (Spec (.of k))]
  [PresheafAction (torusPresheaf (AuxiliaryQuiver Q d))
    (yoneda.obj (relOpenScheme k Q (multilinIdeal k Q d I) U))]

private noncomputable def relOpenObjToRepObj
    (x : RelOpenStackOver k Q (multilinIdeal k Q d I) U T) :
    ActionPrestackObj (torusPresheaf (AuxiliaryQuiver Q d))
      (quiverRepSpacePresheaf (AuxiliaryQuiver Q d)) T :=
  ⟨ULift.up fun _ _ e ↦ relOpenCoords k Q x.obj.point.down (auxArrowToVar e)⟩

section WithCoords
variable
  (hC : ∀ (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
    (f : T ⟶ relOpenScheme k Q (multilinIdeal k Q d I) U),
    relOpenCoords k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
      (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q d I) U)) (T := op T) g f) =
    torusScale g (relOpenCoords k Q f))

private noncomputable def relOpenHomToRepHom
    {x y : RelOpenStackOver k Q (multilinIdeal k Q d I) U T} (φ : x ⟶ y) :
    relOpenObjToRepObj k Q x ⟶ relOpenObjToRepObj k Q y :=
  ⟨φ.hom.1, funext fun a ↦ funext fun b ↦ funext fun e ↦ by
    let gf : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ := φ.hom.1
    have hk := congrFun (congrArg (relOpenCoords k Q) φ.hom.2) (auxArrowToVar e)
    rw [hC gf x.obj.point.down, torusScale_val] at hk
    have ha : auxVertex (auxArrowToVar e).step.castSucc (auxArrowToVar e).src = a := by
      ext <;> simp
    have hb : auxVertex (auxArrowToVar e).step.succ (auxArrowToVar e).tgt = b :=
      AuxiliaryQuiver.ext (Fin.ext e.1.down) rfl
    change (gf b).val * relOpenCoords k Q x.obj.point.down (auxArrowToVar e) *
      (gf a).inv = relOpenCoords k Q y.obj.point.down (auxArrowToVar e)
    rwa [ha, hb] at hk⟩

variable {P : RankOneQuiverRep (AuxiliaryQuiver Q d) T → Prop}
  (hP : ∀ u : AuxArrowVar Q d → Γ(T, ⊤),
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom
      (Scheme.Modules.baseRingToGlobalSections k T) u)) ⊆ (U : Set _) →
    P ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj
      ⟨ULift.up fun _ _ e ↦ u (auxArrowToVar e)⟩))

private noncomputable def relOpenStackToRepAux :
    RelOpenStackOver k Q (multilinIdeal k Q d I) U T ⥤
      ObjectProperty.FullSubcategory (fun F : RankOneQuiverRep (AuxiliaryQuiver Q d) T ↦
        F.AnnihilatesRel k (unwrapIdeal k Q d I) ∧ P F) where
  obj x :=
    let u := relOpenCoords k Q x.obj.point.down
    have hb : relOpenBase k Q x.obj.point.down = Scheme.Modules.baseRingToGlobalSections k T :=
      (relOpenBase_eq_baseRing_iff k Q x.obj.point.down).mpr x.property
    ⟨(quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj (relOpenObjToRepObj k Q x),
      fun y hy a b ↦ (evalRel_quiverActionToRepStackApp k Q u y a b).trans <| by
        rw [(eval₂Hom_multilinIdeal_eq_zero_iff_unwrapIdeal k Q d _ u).mp
            (hb ▸ relOpenCoords_annihilates k Q x.obj.point.down) y hy a b,
          Scheme.Modules.globalSectionsSmul_zero]; rfl,
      hP u (hb ▸ range_relOpen_subset k Q x.obj.point.down)⟩
  map φ := ObjectProperty.homMk
    ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).map (relOpenHomToRepHom k Q hC φ))
  map_id _ := ObjectProperty.hom_ext _ <| (quiverActionToRepStackApp _ T).map_id _
  map_comp φ ψ := ObjectProperty.hom_ext _ <| ((quiverActionToRepStackApp _ T).map_comp
    (relOpenHomToRepHom k Q hC φ) (relOpenHomToRepHom k Q hC ψ))

variable
  (hB : ∀ (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
    (f : T ⟶ relOpenScheme k Q (multilinIdeal k Q d I) U),
    relOpenBase k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
      (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q d I) U)) (T := op T) g f) =
    relOpenBase k Q f)

private noncomputable def relOpenStackToRepFullyFaithfulAux :
    (relOpenStackToRepAux k Q hC hP).FullyFaithful :=
  let ff := quiverActionToRepStackFullyFaithful (AuxiliaryQuiver Q d) T
  { preimage := fun {x y} α ↦
      let g := ff.preimage α.hom
      ObjectProperty.homMk ⟨g.1, relOpenHom_ext k Q
        (by rw [hB g.1 x.obj.point.down, (relOpenBase_eq_baseRing_iff k Q _).mpr x.property,
              (relOpenBase_eq_baseRing_iff k Q _).mpr y.property])
        (funext fun ⟨m, s, t, a⟩ ↦ by
          rw [hC g.1 x.obj.point.down]
          exact congrFun (congrFun (congrFun g.2 _) _) (auxArrow m a))⟩
    map_preimage := fun α ↦ ObjectProperty.hom_ext _ (ff.map_preimage α.hom)
    preimage_map := fun φ ↦ ObjectProperty.hom_ext _ <| Subtype.ext <| by
      change (ff.preimage ((quiverActionToRepStackApp _ T).map (relOpenHomToRepHom k Q hC φ))).1 =
        (relOpenHomToRepHom k Q hC φ).1
      exact congrArg Subtype.val (ff.preimage_map (relOpenHomToRepHom k Q hC φ)) }

include hB in
private theorem isEquivalence_relOpenStackToRep_of_trivialAux
    (hPiso : ∀ {F F' : RankOneQuiverRep (AuxiliaryQuiver Q d) T}, (F ≅ F') → P F → P F')
    (hPrev : ∀ u : AuxArrowVar Q d → Γ(T, ⊤),
      P ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj
        ⟨ULift.up fun _ _ e ↦ u (auxArrowToVar e)⟩) →
      Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom
        (Scheme.Modules.baseRingToGlobalSections k T) u)) ⊆ (U : Set _))
    (htriv : ∀ L : InvertibleSheaf T, Nonempty (𝟙_ T.Modules ≅ L.obj)) :
    (relOpenStackToRepAux k Q hC hP).IsEquivalence := by
  have hff := relOpenStackToRepFullyFaithfulAux k Q hC hP hB
  have := hff.full; have := hff.faithful
  have : (relOpenStackToRepAux k Q hC hP).EssSurj := ⟨fun F ↦ by
    obtain ⟨⟨⟨r⟩⟩, ⟨e⟩⟩ := (mem_essImage_quiverActionToRepStack_iff (AuxiliaryQuiver Q d) T F.obj
      ).mpr fun v ↦ htriv (F.obj.bundle v)
    let u : AuxArrowVar Q d → Γ(T, ⊤) := fun v ↦ r (auxArrow v.step v.arrow)
    have hreq : r = fun {a b} (ar : a ⟶ b) ↦ u (auxArrowToVar ar) := eq_auxArrow_eval Q r
    have hFann := F.property.1.of_iso e.symm.hom
    have hFP : P ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj
        ⟨ULift.up fun _ _ e ↦ u (auxArrowToVar e)⟩) := by
      rw [← hreq]; exact hPiso e.symm F.property.2
    have hJ : ∀ p ∈ multilinIdeal k Q d I,
        MvPolynomial.eval₂Hom (Scheme.Modules.baseRingToGlobalSections k T) u p = 0 :=
      (eval₂Hom_multilinIdeal_eq_zero_iff_unwrapIdeal k Q d _ u).mpr fun y hy a b ↦
        Scheme.Modules.globalSectionsAction_injective (𝟙_ T.Modules) <| End.ext <| by
          rw [Scheme.Modules.globalSectionsAction_apply, map_zero]
          change Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) _ =
            (0 : 𝟙_ T.Modules ⟶ 𝟙_ T.Modules)
          rw [← evalRel_quiverActionToRepStackApp k Q u y a b]
          have h0 := hFann y hy a b; rwa [hreq] at h0
    let f := mkRelOpenHom k Q (multilinIdeal k Q d I) U
      (Scheme.Modules.baseRingToGlobalSections k T) u hJ (hPrev u hFP)
    let xObj : RelOpenStackOver k Q (multilinIdeal k Q d I) U T :=
      ⟨⟨ULift.up f⟩, (relOpenBase_eq_baseRing_iff k Q f).mp (relOpenBase_mkRelOpenHom ..)⟩
    have hobj : ((relOpenStackToRepAux k Q hC hP).obj xObj).obj =
        (quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj ⟨ULift.up r⟩ := by
      dsimp only [relOpenStackToRepAux, relOpenObjToRepObj, xObj, f]
      rw [relOpenCoords_mkRelOpenHom, ← hreq]
    exact ⟨xObj, ⟨ObjectProperty.isoMk _ (eqToIso hobj ≪≫ e)⟩⟩⟩
  exact {}

end WithCoords
end RelOpenRepHelper

private theorem weakRep_of_range [Finite Q] {d : ℕ} {T : Scheme.{u}} [T.Over (Spec (.of k))]
    (u : AuxArrowVar Q d → Γ(T, ⊤))
    (hu : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom
      (Scheme.Modules.baseRingToGlobalSections k T) u)) ⊆ (inOpenOpens k Q d : Set _)) :
    IsWeakAuxQuiverRep Q ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj
      ⟨ULift.up fun _ _ e ↦ u (auxArrowToVar e)⟩) := fun m j pt ↦
  let ⟨s, a, hpt⟩ := (range_subset_inOpenOpens_iff k Q _ u).mp hu m j pt
  ⟨s, a, T.basicOpen (u (auxArrowVar m a)), hpt, (isIso_pullback_globalSectionsSmul_iff _ _).mpr
    le_rfl⟩

private theorem range_of_weakRep [Finite Q] {d : ℕ} {T : Scheme.{u}} [T.Over (Spec (.of k))]
    (u : AuxArrowVar Q d → Γ(T, ⊤))
    (h : IsWeakAuxQuiverRep Q ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj
      ⟨ULift.up fun _ _ e ↦ u (auxArrowToVar e)⟩)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom
      (Scheme.Modules.baseRingToGlobalSections k T) u)) ⊆ (inOpenOpens k Q d : Set _) :=
  (range_subset_inOpenOpens_iff k Q _ u).mpr fun m j pt ↦
    let ⟨s, a, U, hptU, hIso⟩ := h m j pt
    ⟨s, a, (isIso_pullback_globalSectionsSmul_iff U _).mp hIso hptU⟩

private theorem strongRep_of_range [Finite Q] {d : ℕ} {T : Scheme.{u}} [T.Over (Spec (.of k))]
    (u : AuxArrowVar Q d → Γ(T, ⊤))
    (hu : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom
      (Scheme.Modules.baseRingToGlobalSections k T) u)) ⊆
      ((inOpenOpens k Q d ⊓ outOpenOpens k Q d : (auxRepScheme k Q d).Opens) : Set _)) :
    IsStrongAuxQuiverRep Q ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj
      ⟨ULift.up fun _ _ e ↦ u (auxArrowToVar e)⟩) :=
  ⟨weakRep_of_range k Q u fun _ hy ↦ (hu hy).1, fun m j pt ↦
    let ⟨t, a, hpt⟩ := (range_subset_outOpenOpens_iff k Q _ u).mp (fun _ hy ↦ (hu hy).2) m j pt
    ⟨t, a, T.basicOpen (u (auxArrowVar m a)), hpt, (isIso_pullback_globalSectionsSmul_iff _ _).mpr
      le_rfl⟩⟩

private theorem range_of_strongRep [Finite Q] {d : ℕ} {T : Scheme.{u}} [T.Over (Spec (.of k))]
    (u : AuxArrowVar Q d → Γ(T, ⊤))
    (h : IsStrongAuxQuiverRep Q ((quiverActionToRepStackApp (AuxiliaryQuiver Q d) T).obj
      ⟨ULift.up fun _ _ e ↦ u (auxArrowToVar e)⟩)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom
      (Scheme.Modules.baseRingToGlobalSections k T) u)) ⊆
      ((inOpenOpens k Q d ⊓ outOpenOpens k Q d : (auxRepScheme k Q d).Opens) : Set _) :=
  Set.subset_inter (range_of_weakRep k Q u h.1)
    ((range_subset_outOpenOpens_iff k Q _ u).mpr fun m j pt ↦
      let ⟨t, a, U, hptU, hIso⟩ := h.2 m j pt
      ⟨t, a, (isIso_pullback_globalSectionsSmul_iff U _).mp hIso hptU⟩)

/-- Comparison functor `WeakPointStackOver(T) ⥤ WeakAuxQuiverRep(T)`. -/
noncomputable def weakPointStackToRep [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (T : Scheme.{u}) [T.Over (Spec (.of k))] :
    WeakPointStackOver k Q I d T ⥤ WeakAuxQuiverRep k Q I d T :=
  relOpenStackToRepAux k Q (relOpenCoords_smul_weak k Q) (weakRep_of_range k Q)

/-- Comparison functor `StrongPointStackOver(T) ⥤ StrongAuxQuiverRep(T)`. -/
noncomputable def strongPointStackToRep [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (T : Scheme.{u}) [T.Over (Spec (.of k))] :
    StrongPointStackOver k Q I d T ⥤ StrongAuxQuiverRep k Q I d T :=
  relOpenStackToRepAux k Q (relOpenCoords_smul_strong k Q) (strongRep_of_range k Q)

/-- Full faithfulness of `weakPointStackToRep` on every `k`-scheme `T`. -/
noncomputable def weakPointStackToRepFullyFaithful [Finite Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (T : Scheme.{u}) [T.Over (Spec (.of k))] :
    (weakPointStackToRep k Q I d T).FullyFaithful :=
  relOpenStackToRepFullyFaithfulAux k Q (relOpenCoords_smul_weak k Q)
    (weakRep_of_range k Q) (relOpenBase_smul_weak k Q)

/-- Full faithfulness of `strongPointStackToRep` on every `k`-scheme `T`. -/
noncomputable def strongPointStackToRepFullyFaithful [Finite Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (T : Scheme.{u}) [T.Over (Spec (.of k))] :
    (strongPointStackToRep k Q I d T).FullyFaithful :=
  relOpenStackToRepFullyFaithfulAux k Q (relOpenCoords_smul_strong k Q)
    (strongRep_of_range k Q) (relOpenBase_smul_strong k Q)

/-- Over any `k`-scheme `T` where every line bundle is trivial, `weakPointStackToRep` is an
equivalence. -/
theorem isEquivalence_weakPointStackToRep_of_trivial [Finite Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (T : Scheme.{u}) [T.Over (Spec (.of k))]
    (htriv : ∀ L : InvertibleSheaf T, Nonempty (𝟙_ T.Modules ≅ L.obj)) :
    (weakPointStackToRep k Q I d T).IsEquivalence :=
  isEquivalence_relOpenStackToRep_of_trivialAux k Q (relOpenCoords_smul_weak k Q)
    (weakRep_of_range k Q) (relOpenBase_smul_weak k Q) (IsWeakAuxQuiverRep.of_iso Q)
    (range_of_weakRep k Q) htriv

/-- Over any `k`-scheme `T` where every line bundle is trivial, `strongPointStackToRep` is an
equivalence. -/
theorem isEquivalence_strongPointStackToRep_of_trivial [Finite Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (T : Scheme.{u}) [T.Over (Spec (.of k))]
    (htriv : ∀ L : InvertibleSheaf T, Nonempty (𝟙_ T.Modules ≅ L.obj)) :
    (strongPointStackToRep k Q I d T).IsEquivalence :=
  isEquivalence_relOpenStackToRep_of_trivialAux k Q (relOpenCoords_smul_strong k Q)
    (strongRep_of_range k Q) (relOpenBase_smul_strong k Q) (IsStrongAuxQuiverRep.of_iso Q)
    (range_of_strongRep k Q) htriv

end QuiverRepPresentation

/-! ### 2. Classic Top-Degree Relations for the Strong Point Scheme -/

section ClassicRelations

/-- Ideal generated solely by top-degree multilinearizations `topMultilinPoly k Q d f` for
`f ∈ I ∩ grade k Q d`. -/
@[expose] noncomputable def classicTopIdeal (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
    (d : ℕ) (I : TwoSidedIdeal (pathAlgebra k Q)) : Ideal (MvPolynomial (AuxArrowVar Q d) k) :=
  Ideal.span {p | ∃ f : pathAlgebra k Q, f ∈ I ∧ f ∈ grade k Q d ∧ p = topMultilinPoly k Q d f}

theorem classicTopIdeal_def (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] (d : ℕ)
    (I : TwoSidedIdeal (pathAlgebra k Q)) : classicTopIdeal k Q d I = Ideal.span
      {p | ∃ f : pathAlgebra k Q, f ∈ I ∧ f ∈ grade k Q d ∧ p = topMultilinPoly k Q d f} := rfl

theorem classicTopIdeal_le_multilinIdeal (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
    (d : ℕ) (I : TwoSidedIdeal (pathAlgebra k Q)) :
    classicTopIdeal k Q d I ≤ multilinIdeal k Q d I := by
  rw [classicTopIdeal_def, Ideal.span_le]
  rintro _ ⟨f, hfI, hfd, rfl⟩
  rw [topMultilinPoly_def]
  exact multilinPoly_succ_mem_multilinIdeal k Q d 0 hfI hfd

private theorem eq_zero_of_mul_span_eq_top {R : Type*} [CommSemiring R] {S : Set R}
    (hS : Ideal.span S = ⊤) {z : R} (hz : ∀ s ∈ S, s * z = 0) : z = 0 := by
  have h1 : (1 : R) ∈ Ideal.span S := hS ▸ Submodule.mem_top
  have hmem : ∀ y ∈ Ideal.span S, y * z = 0 := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem s hs => exact hz s hs
    | zero => exact zero_mul z
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul, ih₁, ih₂, add_zero]
    | smul r _ _ ih => rw [smul_eq_mul, mul_assoc, ih, mul_zero]
  simpa using hmem 1 h1

private theorem eval₂Hom_multilinIdeal_eq_zero_of_classicTopIdeal {k : Type w} [CommRing k]
    {Q : Type u} [Quiver.{v} Q] {d : ℕ} {I : TwoSidedIdeal (pathAlgebra k Q)}
    {R : Type*} [CommRing R] (c : k →+* R) (u : AuxArrowVar Q d → R)
    (hin : IsIncomingUnimodular u) (hout : IsOutgoingUnimodular u)
    (htop : ∀ f : pathAlgebra k Q, f ∈ I → f ∈ grade k Q d →
      MvPolynomial.eval₂Hom c u (topMultilinPoly k Q d f) = 0) :
    ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0 := by
  rw [eval₂Hom_multilinIdeal_eq_zero_iff]
  have hright : ∀ k₀ r : ℕ, k₀ + r = d → ∀ (v : Q) (w : pathAlgebra k Q),
      w ∈ I → w ∈ grade k Q r → MvPolynomial.eval₂Hom c u
        (multilinPoly k Q d (k₀ + 1) (w * vertexIdempotent k v)) = 0 := by
    intro k₀; induction k₀ with
    | zero =>
      intro r hr v w hwI hwr; subst hr
      simpa only [topMultilinPoly_def, zero_add] using htop _ (I.mul_mem_right _ _ hwI)
        (by simpa using mul_mem_grade_of_mem_grade k Q hwr (vertexIdempotent_mem_grade_zero v))
    | succ m ihm =>
      intro r hr v w hwI hwr
      refine eq_zero_of_mul_span_eq_top (hin ⟨m, by omega⟩ v) ?_
      rintro _ ⟨s, a, rfl⟩
      rw [mul_comm, ← MvPolynomial.eval₂Hom_X' c u (auxArrowVar ⟨m, by omega⟩ a), ← map_mul,
        ← multilinPoly_succ_vertex_mul_ofArrow k Q d m r a (by omega) hwr]
      have ha1 : ofArrow (k := k) a ∈ grade k Q 1 := by
        simpa [ofArrow_eq_ofPath] using ofPath_mem_grade (k := k) ⟨s, v, a.toPath⟩
      have hw' : (w * vertexIdempotent k v) * ofArrow a ∈ grade k Q (r + 1) :=
        mul_mem_grade_of_mem_grade k Q
          (by simpa using mul_mem_grade_of_mem_grade k Q hwr (vertexIdempotent_mem_grade_zero v))
          ha1
      have hId : ((w * vertexIdempotent k v) * ofArrow a) * vertexIdempotent k s =
          (w * vertexIdempotent k v) * ofArrow a := by
        rw [mul_assoc (w * _), ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent]
      rw [← hId]
      exact ihm (r + 1) (by omega) s ((w * vertexIdempotent k v) * ofArrow a)
        (I.mul_mem_right _ _ (I.mul_mem_right _ _ hwI)) hw'
  have hgap : ∀ gap r i : ℕ, r + i + gap = d → ∀ f : pathAlgebra k Q, f ∈ I → f ∈ grade k Q r →
      MvPolynomial.eval₂Hom c u (multilinPoly k Q d (i + 1) f) = 0 := by
    intro gap; induction gap with
    | zero =>
      intro r i hd f hfI hfr; classical
      rw [← sum_vertexIdempotent_mul_mul_vertexIdempotent k Q f, map_sum, map_sum]
      exact Finset.sum_eq_zero fun st _ ↦ hright i r (by omega) st.1
        (vertexIdempotent k st.2 * f) (I.mul_mem_left _ _ hfI)
        (by simpa using mul_mem_grade_of_mem_grade k Q (vertexIdempotent_mem_grade_zero st.2) hfr)
    | succ g ihg =>
      intro r i hd f hfI hfr; classical
      rw [← sum_vertexIdempotent_mul_mul_vertexIdempotent k Q f, map_sum, map_sum]
      refine Finset.sum_eq_zero fun st _ ↦ ?_
      refine eq_zero_of_mul_span_eq_top (hout ⟨i + r, by omega⟩ st.2) ?_
      rintro _ ⟨t, a, rfl⟩
      have hvw : f * vertexIdempotent k st.1 ∈ grade k Q r := by
        simpa using mul_mem_grade_of_mem_grade k Q hfr (vertexIdempotent_mem_grade_zero st.1)
      have hvw' : vertexIdempotent k st.2 * (f * vertexIdempotent k st.1) ∈ grade k Q r := by
        simpa using mul_mem_grade_of_mem_grade k Q (vertexIdempotent_mem_grade_zero st.2) hvw
      have hmul : vertexIdempotent k st.2 * f * vertexIdempotent k st.1 =
          vertexIdempotent k st.2 * (f * vertexIdempotent k st.1) := by rw [mul_assoc]
      rw [hmul, ← MvPolynomial.eval₂Hom_X' c u (auxArrowVar ⟨i + r, by omega⟩ a), ← map_mul,
        ← multilinPoly_succ_ofArrow_mul_vertex k Q d i r a (by omega) hvw]
      have ha1 : ofArrow (k := k) a ∈ grade k Q 1 := by
        simpa [ofArrow_eq_ofPath] using ofPath_mem_grade (k := k) ⟨st.2, t, a.toPath⟩
      exact ihg (1 + r) i (by omega) _
        (I.mul_mem_left _ _ (I.mul_mem_left _ _ (I.mul_mem_right _ _ hfI)))
        (mul_mem_grade_of_mem_grade k Q ha1 hvw')
  intro r i f hfI hfr hri
  exact hgap (d - (r + i)) r i (by omega) f hfI hfr

/-- On `(inOpenOpens ⊓ outOpenOpens)(R)`, vanishing of `multilinIdeal k Q d I` is equivalent to
vanishing of top-degree multilinearizations. -/
theorem mem_strongPointLocus_iff_topMultilinPoly {k : Type w} [CommRing k] {Q : Type u}
    [Quiver.{v} Q] {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ} {R : Type*} [CommRing R]
    [Algebra k R] {u : AuxArrowVar Q d → R} :
    u ∈ StrongPointLocus k Q I d R ↔
      (∀ f : pathAlgebra k Q, f ∈ I → f ∈ grade k Q d →
        MvPolynomial.aeval u (topMultilinPoly k Q d f) = 0) ∧
      IsIncomingUnimodular u ∧ IsOutgoingUnimodular u := by
  refine ⟨fun ⟨⟨hI, hin⟩, hout⟩ ↦ ⟨fun f hfI hfd ↦ by
      rw [topMultilinPoly_def]
      exact hI _ (multilinPoly_succ_mem_multilinIdeal k Q d 0 hfI hfd), hin, hout⟩,
    fun ⟨htop, hin, hout⟩ ↦ ⟨⟨fun p hp ↦ ?_, hin⟩, hout⟩⟩
  rw [MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom]
  exact eval₂Hom_multilinIdeal_eq_zero_of_classicTopIdeal (algebraMap k R) u hin hout
    (fun f hfI hfd ↦ by
      simpa only [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom] using htop f hfI hfd) p hp

private theorem isUnit_appTop_of_le_basicOpen {T : Scheme.{u}} (U : T.Opens) {r : Γ(T, ⊤)}
    (hle : U ≤ T.basicOpen r) : IsUnit (U.ι.appTop r) := by
  apply isUnit_of_basicOpen_eq_top
  rw [← Scheme.preimage_basicOpen_top]
  exact top_unique fun y _ ↦ hle y.2

section ClassicScheme
variable (k : Type u) [CommRing k] (Q : Type u) [Quiver.{u} Q] [Finite Q]

/-- Classic presentation of `U_d(A)` cut out solely by `classicTopIdeal k Q d I`. -/
noncomputable abbrev classicStrongPointScheme (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    Scheme.{u} :=
  relOpenScheme k Q (classicTopIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d)

/-- Canonical scheme isomorphism `strongPointScheme k Q I d ≅ classicStrongPointScheme k Q I d`. -/
noncomputable def strongPointSchemeIsoClassic (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    strongPointScheme k Q I d ≅ classicStrongPointScheme k Q I d := by
  let U := inOpenOpens k Q d ⊓ outOpenOpens k Q d
  let toHom : strongPointScheme k Q I d ⟶ classicStrongPointScheme k Q I d :=
    mkRelOpenHom k Q (classicTopIdeal k Q d I) U
      (relOpenBase k Q (𝟙 (strongPointScheme k Q I d)))
      (relOpenCoords k Q (𝟙 (strongPointScheme k Q I d)))
      (fun p hp ↦ relOpenCoords_annihilates k Q (𝟙 _) p
        (classicTopIdeal_le_multilinIdeal k Q d I hp))
      (range_relOpen_subset k Q (𝟙 _))
  have hJclassic : ∀ p ∈ multilinIdeal k Q d I,
      MvPolynomial.eval₂Hom (relOpenBase k Q (𝟙 (classicStrongPointScheme k Q I d)))
        (relOpenCoords k Q (𝟙 (classicStrongPointScheme k Q I d))) p = 0 := by
    let C := classicStrongPointScheme k Q I d
    let c := relOpenBase k Q (𝟙 C)
    let u := relOpenCoords k Q (𝟙 C)
    have hrange := range_relOpen_subset k Q (𝟙 C)
    have hin : IsIncomingBasicOpenCover u :=
      (range_subset_inOpenOpens_iff k Q c u).mp fun _ hy ↦ (hrange hy).1
    have hout : IsOutgoingBasicOpenCover u :=
      (range_subset_outOpenOpens_iff k Q c u).mp fun _ hy ↦ (hrange hy).2
    intro p hp
    refine C.IsSheaf.section_ext fun pt _ ↦ ?_
    choose sIn aIn hIn using fun m j ↦ hin m j pt
    choose tOut aOut hOut using fun m j ↦ hout m j pt
    let V : C.Opens := ⨅ mj : Fin d × Q,
      (C.basicOpen (u (auxArrowVar mj.1 (aIn mj.1 mj.2))) ⊓
       C.basicOpen (u (auxArrowVar mj.1 (aOut mj.1 mj.2))))
    have hptV : pt ∈ V := by
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
      exact Set.mem_iInter.mpr fun mj ↦ ⟨hIn mj.1 mj.2, hOut mj.1 mj.2⟩
    have hinV : IsIncomingUnimodular (V.ι.appTop ∘ u) := fun m j ↦
      Ideal.eq_top_of_isUnit_mem _
        (Ideal.subset_span ⟨sIn m j, aIn m j, rfl⟩)
        (isUnit_appTop_of_le_basicOpen V ((iInf_le _ (m, j)).trans inf_le_left))
    have houtV : IsOutgoingUnimodular (V.ι.appTop ∘ u) := fun m j ↦
      Ideal.eq_top_of_isUnit_mem _
        (Ideal.subset_span ⟨tOut m j, aOut m j, rfl⟩)
        (isUnit_appTop_of_le_basicOpen V ((iInf_le _ (m, j)).trans inf_le_right))
    have hres : ∀ q : MvPolynomial (AuxArrowVar Q d) k,
        V.ι.appTop (MvPolynomial.eval₂Hom c u q) =
          MvPolynomial.eval₂Hom (V.ι.appTop.hom.comp c) (V.ι.appTop ∘ u) q := fun q ↦ by
      change V.ι.appTop.hom (MvPolynomial.eval₂Hom c u q) = _
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]; rfl
    have htopV : ∀ f : pathAlgebra k Q, f ∈ I → f ∈ grade k Q d →
        MvPolynomial.eval₂Hom (V.ι.appTop.hom.comp c) (V.ι.appTop ∘ u)
          (topMultilinPoly k Q d f) = 0 := fun f hfI hfd ↦ by
      rw [← hres, relOpenCoords_annihilates k Q (𝟙 C) _ (Ideal.subset_span ⟨f, hfI, hfd, rfl⟩),
        map_zero]
    have h0V : V.ι.appTop (MvPolynomial.eval₂Hom c u p) = V.ι.appTop 0 := by
      rw [map_zero, hres]
      exact eval₂Hom_multilinIdeal_eq_zero_of_classicTopIdeal _ _ hinV houtV htopV p hp
    exact ⟨V.ι ''ᵁ ⊤, le_top, V.ι_image_top.symm ▸ hptV, h0V⟩
  let invHom : classicStrongPointScheme k Q I d ⟶ strongPointScheme k Q I d :=
    mkRelOpenHom k Q (multilinIdeal k Q d I) U
      (relOpenBase k Q (𝟙 (classicStrongPointScheme k Q I d)))
      (relOpenCoords k Q (𝟙 (classicStrongPointScheme k Q I d)))
      hJclassic (range_relOpen_subset k Q (𝟙 _))
  exact
    { hom := toHom
      inv := invHom
      hom_inv_id := relOpenHom_ext k Q
        (by rw [relOpenBase_comp, relOpenBase_mkRelOpenHom, ← relOpenBase_comp, Category.comp_id,
              relOpenBase_mkRelOpenHom])
        (by rw [relOpenCoords_comp, relOpenCoords_mkRelOpenHom, ← relOpenCoords_comp,
              Category.comp_id, relOpenCoords_mkRelOpenHom])
      inv_hom_id := relOpenHom_ext k Q
        (by rw [relOpenBase_comp, relOpenBase_mkRelOpenHom, ← relOpenBase_comp, Category.comp_id,
              relOpenBase_mkRelOpenHom])
        (by rw [relOpenCoords_comp, relOpenCoords_mkRelOpenHom, ← relOpenCoords_comp,
              Category.comp_id, relOpenCoords_mkRelOpenHom]) }

end ClassicScheme

end ClassicRelations

/-! ### 3. Equivariant Truncations and 2-Cartesian Gluing Squares -/

section TruncationAndGluing

open TauCeti.PathAlgebra _root_.Quiver

/-- Shift inclusion of auxiliary arrow variables `AuxArrowVar Q len → AuxArrowVar Q d` at window
offset `i` when `i + len ≤ d`. -/
@[expose] def truncVar (Q : Type*) [Quiver Q] {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d)
    (v : AuxArrowVar Q len) : AuxArrowVar Q d :=
  ⟨⟨i + v.step.val, by omega⟩, v.src, v.tgt, v.arrow⟩

@[simp, grind =] theorem truncVar_auxArrowVar {Q : Type*} [Quiver Q] {d : ℕ} (i len : ℕ)
    (hlen : i + len ≤ d) (m : Fin len) {s t : Q} (a : s ⟶ t) :
    truncVar Q i len hlen (auxArrowVar m a) = auxArrowVar ⟨i + m.val, by omega⟩ a := rfl

private theorem rename_truncVar_multilinPath (k : Type*) [CommRing k] {Q : Type*} [Quiver Q]
    {d : ℕ} (i len j : ℕ) (hlen : i + len ≤ d) {s t : Q} (p : Path s t)
    (hp : j + p.length ≤ len) :
    MvPolynomial.rename (truncVar Q i len hlen) (multilinPath k len j p) =
      multilinPath k d (i + j) p := by
  induction p with
  | nil =>
    simp only [Path.length_nil, add_zero] at hp
    rw [multilinPath_nil_of_le k hp, multilinPath_nil_of_le k (by omega), map_one]
  | @cons b c q a ih =>
    have hq : j + q.length ≤ len := by simp only [Path.length_cons] at hp; omega
    have hpd : (i + j) + (q.cons a).length ≤ d := by simp only [Path.length_cons] at hp ⊢; omega
    rw [multilinPath_cons_of_le k q a hp, multilinPath_cons_of_le k q a hpd, map_mul,
      MvPolynomial.rename_X, ih hq, truncVar_auxArrowVar]
    congr 2; exact congrArg (fun idx ↦ auxArrowVar idx a) (Fin.ext (by simp [add_assoc]))

/-- Renaming `multilinPoly k Q len (j + 1) f` along `truncVar Q i len hlen` shifts it to
`multilinPoly k Q d (i + j + 1) f` when `r + j ≤ len` and `f ∈ grade k Q r`. -/
theorem rename_truncVar_multilinPoly_succ (k : Type*) [CommRing k] (Q : Type*) [Quiver Q]
    {d : ℕ} (i len j r : ℕ) (hlen : i + len ≤ d) (hrj : r + j ≤ len) {f : pathAlgebra k Q}
    (hf : f ∈ grade k Q r) :
    MvPolynomial.rename (truncVar Q i len hlen) (multilinPoly k Q len (j + 1) f) =
      multilinPoly k Q d (i + j + 1) f := by
  rw [grade_eq_span_range] at hf; induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨s, t, p⟩, hlenp⟩, rfl⟩ := hy; dsimp only at hlenp; subst hlenp
    rw [multilinPoly_ofPath, multilinPoly_ofPath, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel]
    exact rename_truncVar_multilinPath k i len j hlen p (by omega)
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | smul c x _ ih => rw [map_smul, map_smul, map_smul, ih]

/-- Evaluating `multilinIdeal k Q len I` along `u ∘ truncVar` vanishes whenever `u` annihilates
`multilinIdeal k Q d I`. -/
theorem eval₂Hom_comp_truncVar_multilinIdeal_eq_zero (k : Type*) [CommRing k] (Q : Type*)
    [Quiver Q] {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {I : TwoSidedIdeal (pathAlgebra k Q)}
    {R : Type*} [CommRing R] (c : k →+* R) (u : AuxArrowVar Q d → R)
    (hu : ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0) :
    ∀ p ∈ multilinIdeal k Q len I, MvPolynomial.eval₂Hom c (u ∘ truncVar Q i len hlen) p = 0 := by
  rw [eval₂Hom_multilinIdeal_eq_zero_iff]
  intro r j f hfI hfr hrj
  rw [← MvPolynomial.eval₂Hom_rename, rename_truncVar_multilinPoly_succ k Q i len j r hlen hrj hfr]
  exact hu _ (multilinPoly_succ_mem_multilinIdeal k Q d (i + j) hfI hfr)

/-- Torus projection `torusPresheaf (AuxiliaryQuiver Q d) ⟶ torusPresheaf (AuxiliaryQuiver Q len)`
restricting vertex units to levels `[i, i + len]`. -/
@[expose] def torusTruncHom (Q : Type u) {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) :
    torusPresheaf (AuxiliaryQuiver Q d) ⟶ torusPresheaf (AuxiliaryQuiver Q len) where
  app _ := GrpCat.ofHom
    { toFun := fun g v ↦ g (auxVertex ⟨i + v.level.val, by omega⟩ v.vertex)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  naturality {_ _} _ := GrpCat.hom_ext <| MonoidHom.ext fun _ ↦ rfl

@[grind =] theorem torusTruncHom_app_apply (Q : Type u) {d : ℕ} (i len : ℕ)
    (hlen : i + len ≤ d) (T : Scheme.{u}ᵒᵖ) (g : (torusPresheaf (AuxiliaryQuiver Q d)).obj T)
    (v : AuxiliaryQuiver Q len) :
    ((torusTruncHom Q i len hlen).app T).hom g v =
      g (auxVertex ⟨i + v.level.val, by omega⟩ v.vertex) := rfl

private def spliceCoords (Q : Type*) [Quiver Q] {m b e : ℕ} {R : Type*}
    (u₁ : AuxArrowVar Q (m + b) → R) (u₂ : AuxArrowVar Q e → R) (v : AuxArrowVar Q (m + e)) : R :=
  if h : v.step.val < m + b then
    u₁ ⟨⟨v.step.val, h⟩, v.src, v.tgt, v.arrow⟩
  else
    u₂ ⟨⟨v.step.val - m, by omega⟩, v.src, v.tgt, v.arrow⟩

private theorem spliceCoords_comp_left (Q : Type*) [Quiver Q] {m b e : ℕ} (hbe : b ≤ e) {R : Type*}
    (u₁ : AuxArrowVar Q (m + b) → R) (u₂ : AuxArrowVar Q e → R) :
    spliceCoords Q u₁ u₂ ∘ truncVar Q 0 (m + b) (by omega) = u₁ := by
  funext ⟨⟨r, hr⟩, s, t, a⟩
  change spliceCoords Q u₁ u₂ ⟨⟨0 + r, _⟩, s, t, a⟩ = _
  dsimp [spliceCoords]
  rw [dite_eq_left (by omega)]
  congr 1; simp

private theorem spliceCoords_comp_right (Q : Type*) [Quiver Q] {m b e : ℕ} (hbe : b ≤ e)
    {R : Type*} (u₁ : AuxArrowVar Q (m + b) → R) (u₂ : AuxArrowVar Q e → R)
    (hag : u₁ ∘ truncVar Q m b (le_refl (m + b)) = u₂ ∘ truncVar Q (d := e) 0 b (by omega)) :
    spliceCoords Q u₁ u₂ ∘ truncVar Q m e (le_refl (m + e)) = u₂ := by
  funext ⟨⟨r, hr⟩, s, t, a⟩
  change spliceCoords Q u₁ u₂ ⟨⟨m + r, _⟩, s, t, a⟩ = _
  dsimp [spliceCoords]
  split_ifs with h
  · have hr' : r < b := by omega
    have hfun := congrFun hag ⟨⟨r, hr'⟩, s, t, a⟩
    dsimp [truncVar] at hfun
    exact hfun.trans (by congr 1; simp)
  · congr 1; simp

private def spliceTorus (Q : Type u) {m b e : ℕ} {G : Type*} (g₁ : AuxiliaryQuiver Q (m + b) → G)
    (g₂ : AuxiliaryQuiver Q e → G) (v : AuxiliaryQuiver Q (m + e)) : G :=
  if h : v.level.val ≤ m + b then
    g₁ (auxVertex ⟨v.level.val, by omega⟩ v.vertex)
  else
    g₂ (auxVertex ⟨v.level.val - m, by omega⟩ v.vertex)

private theorem spliceTorus_left (Q : Type u) {m b e : ℕ} (hbe : b ≤ e) {G : Type*}
    (g₁ : AuxiliaryQuiver Q (m + b) → G) (g₂ : AuxiliaryQuiver Q e → G)
    (v : AuxiliaryQuiver Q (m + b)) :
    spliceTorus Q g₁ g₂ (auxVertex ⟨0 + v.level.val, by have := v.level.isLt; omega⟩ v.vertex) =
      g₁ v := by
  cases v with | mk lv s =>
  have hlt := lv.isLt
  dsimp only [spliceTorus]; simp only [auxVertex_level, auxVertex_vertex]
  rw [dite_eq_left (by omega)]
  congr 1; ext <;> simp

private theorem spliceTorus_right (Q : Type u) {m b e : ℕ} (hbe : b ≤ e) {G : Type*}
    (g₁ : AuxiliaryQuiver Q (m + b) → G) (g₂ : AuxiliaryQuiver Q e → G)
    (hag : ∀ w : AuxiliaryQuiver Q b,
      g₁ (auxVertex (d := m + b) ⟨m + w.level.val, by have := w.level.isLt; omega⟩ w.vertex) =
        g₂ (auxVertex (d := e) ⟨0 + w.level.val, by have := w.level.isLt; omega⟩ w.vertex))
    (v : AuxiliaryQuiver Q e) :
    spliceTorus Q g₁ g₂ (auxVertex ⟨m + v.level.val, by have := v.level.isLt; omega⟩ v.vertex) =
      g₂ v := by
  cases v with | mk lv s =>
  dsimp only [spliceTorus]; simp only [auxVertex_level, auxVertex_vertex]
  split_ifs with h
  · have hv : lv.val ≤ b := by omega
    have h1 := hag (auxVertex ⟨lv.val, by omega⟩ s)
    simp only [auxVertex_level, auxVertex_vertex] at h1
    exact h1.trans (by congr 1; ext <;> simp)
  · congr 1; ext <;> simp

private def extendTorusRight (Q : Type u) {b e : ℕ} {G : Type*} [One G]
    (h : AuxiliaryQuiver Q b → G) (v : AuxiliaryQuiver Q e) : G :=
  if hv : v.level.val ≤ b then h (auxVertex ⟨v.level.val, by omega⟩ v.vertex) else 1

private theorem extendTorusRight_trunc (Q : Type u) {b e : ℕ} (hbe : b ≤ e) {G : Type*} [One G]
    (h : AuxiliaryQuiver Q b → G) (w : AuxiliaryQuiver Q b) :
    extendTorusRight Q (e := e) h
      (auxVertex (d := e) ⟨0 + w.level.val, by have := w.level.isLt; omega⟩ w.vertex) = h w := by
  cases w with | mk lv s =>
  have hlt := lv.isLt
  dsimp only [extendTorusRight]; simp only [auxVertex_level, auxVertex_vertex]
  rw [dite_eq_left (by omega)]
  congr 1; ext <;> simp

private theorem eval₂Hom_spliceCoords_multilinIdeal_eq_zero (k : Type*) [CommRing k]
    (Q : Type*) [Quiver Q] {I : TwoSidedIdeal (pathAlgebra k Q)} {S : Set (pathAlgebra k Q)}
    {N m b e : ℕ} (hI : I = TwoSidedIdeal.span S) (hS : ∀ s ∈ S, ∃ n ≤ N, s ∈ grade k Q n)
    (hN : N ≤ b + 1) (hbe : b ≤ e) {R : Type*} [CommRing R] (c : k →+* R)
    (u₁ : AuxArrowVar Q (m + b) → R) (u₂ : AuxArrowVar Q e → R)
    (hu₁ : ∀ p ∈ multilinIdeal k Q (m + b) I, MvPolynomial.eval₂Hom c u₁ p = 0)
    (hu₂ : ∀ p ∈ multilinIdeal k Q e I, MvPolynomial.eval₂Hom c u₂ p = 0)
    (hag : u₁ ∘ truncVar Q m b (le_refl (m + b)) = u₂ ∘ truncVar Q (d := e) 0 b (by omega)) :
    ∀ p ∈ multilinIdeal k Q (m + e) I, MvPolynomial.eval₂Hom c (spliceCoords Q u₁ u₂) p = 0 := by
  have hS' : ∀ s ∈ S, ∃ n, s ∈ grade k Q n := fun s hs ↦
    let ⟨n, _, hsn⟩ := hS s hs; ⟨n, hsn⟩
  refine eval₂Hom_multilinIdeal_eq_zero_of_span k Q (m + e) hI hS' c (spliceCoords Q u₁ u₂) ?_
  intro s hsS n' hsn' i hni a₁ a₂
  obtain ⟨n, hnN, hsn⟩ := hS s hsS
  let f := vertexIdempotent k a₂ * s * vertexIdempotent k a₁
  have hfI : f ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _
    (hI ▸ TwoSidedIdeal.subset_span hsS))
  have hfn' : f ∈ grade k Q n' := vertex_mul_mem_grade k Q hsn' _ _
  have hfn : f ∈ grade k Q n := vertex_mul_mem_grade k Q hsn _ _
  by_cases hf0 : f = 0
  · change MvPolynomial.eval₂Hom c (spliceCoords Q u₁ u₂) (multilinPoly k Q (m + e) (i + 1) f) = 0
    rw [hf0, map_zero, map_zero]
  · obtain ⟨p, hp⟩ : ∃ p, p ∈ ((pathAlgebraBasis k Q).repr f).support :=
      Finsupp.support_nonempty_iff.mpr fun h ↦ hf0 ((pathAlgebraBasis k Q).repr.injective
        (by simpa using h))
    have hn_eq : n' = n :=
      (TauCeti.PathAlgebra.mem_grade_iff.mp hfn' p hp).symm.trans
        (TauCeti.PathAlgebra.mem_grade_iff.mp hfn p hp)
    subst hn_eq
    by_cases hleft : n' + i ≤ m + b
    · have hsh : MvPolynomial.rename (truncVar Q (d := m + e) 0 (m + b) (by omega))
          (multilinPoly k Q (m + b) (i + 1) f) = multilinPoly k Q (m + e) (i + 1) f := by
        simpa [Nat.zero_add] using
          rename_truncVar_multilinPoly_succ k Q (d := m + e) 0 (m + b) i n' (by omega) hleft hfn'
      change MvPolynomial.eval₂Hom c (spliceCoords Q u₁ u₂) (multilinPoly k Q (m + e) (i + 1) f) = 0
      rw [← hsh, MvPolynomial.eval₂Hom_rename, spliceCoords_comp_left Q hbe u₁ u₂]
      exact hu₁ _ (multilinPoly_succ_mem_multilinIdeal k Q (m + b) i hfI hfn')
    · have him : m ≤ i := by omega
      let j := i - m
      have hij : m + j = i := by omega
      have hright : n' + j ≤ e := by omega
      have hsh : MvPolynomial.rename (truncVar Q (d := m + e) m e (le_refl (m + e)))
          (multilinPoly k Q e (j + 1) f) = multilinPoly k Q (m + e) (i + 1) f := by
        simpa [hij] using
          rename_truncVar_multilinPoly_succ k Q (d := m + e) m e j n' (le_refl (m + e)) hright hfn'
      change MvPolynomial.eval₂Hom c (spliceCoords Q u₁ u₂) (multilinPoly k Q (m + e) (i + 1) f) = 0
      rw [← hsh, MvPolynomial.eval₂Hom_rename, spliceCoords_comp_right Q hbe u₁ u₂ hag]
      exact hu₂ _ (multilinPoly_succ_mem_multilinIdeal k Q e j hfI hfn')

section TruncSchemes
variable (k : Type u) [CommRing k] (Q : Type u) [Quiver.{u} Q]

section RelOpenTruncHelper
variable (U : ∀ n, (auxRepScheme k Q n).Opens)
  (hU : ∀ {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u : AuxArrowVar Q d → Γ(T, ⊤)),
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆ (U d : Set _) →
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (u ∘ truncVar Q i len hlen))) ⊆
      (U len : Set _))

/-- Truncation morphism on parameterized `relOpenScheme`s. -/
@[expose] noncomputable def relOpenTruncMapAux (I : TwoSidedIdeal (pathAlgebra k Q))
    {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) :
    relOpenScheme k Q (multilinIdeal k Q d I) (U d) ⟶
      relOpenScheme k Q (multilinIdeal k Q len I) (U len) :=
  let W := relOpenScheme k Q (multilinIdeal k Q d I) (U d)
  mkRelOpenHom k Q (multilinIdeal k Q len I) (U len) (relOpenBase k Q (𝟙 W))
    (relOpenCoords k Q (𝟙 W) ∘ truncVar Q i len hlen)
    (eval₂Hom_comp_truncVar_multilinIdeal_eq_zero k Q i len hlen _ _
      (relOpenCoords_annihilates k Q (𝟙 W)))
    (hU i len hlen _ _ (range_relOpen_subset k Q (𝟙 W)))

private theorem relOpenBase_comp_truncAux {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}}
    (f : T ⟶ relOpenScheme k Q (multilinIdeal k Q d I) (U d)) :
    relOpenBase k Q (f ≫ relOpenTruncMapAux k Q U hU I i len hlen) = relOpenBase k Q f := by
  rw [relOpenTruncMapAux, relOpenBase_comp, relOpenBase_mkRelOpenHom, ← relOpenBase_comp,
    Category.comp_id]

private theorem relOpenCoords_comp_truncAux {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}}
    (f : T ⟶ relOpenScheme k Q (multilinIdeal k Q d I) (U d)) :
    relOpenCoords k Q (f ≫ relOpenTruncMapAux k Q U hU I i len hlen) =
      relOpenCoords k Q f ∘ truncVar Q i len hlen := by
  rw [relOpenTruncMapAux, relOpenCoords_comp, relOpenCoords_mkRelOpenHom]
  funext v; change (f.appTop ∘ relOpenCoords k Q (𝟙 _)) (truncVar Q i len hlen v) = _
  rw [← relOpenCoords_comp, Category.comp_id]; rfl

section WithAction
variable {I : TwoSidedIdeal (pathAlgebra k Q)}
  [∀ n, PresheafAction (torusPresheaf (AuxiliaryQuiver Q n))
    (yoneda.obj (relOpenScheme k Q (multilinIdeal k Q n I) (U n)))]
  (hB : ∀ {n : ℕ} {T : Scheme.{u}} (g : AuxiliaryQuiver Q n → Γ(T, ⊤)ˣ)
    (f : T ⟶ relOpenScheme k Q (multilinIdeal k Q n I) (U n)),
    relOpenBase k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q n))
      (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q n I) (U n))) (T := op T) g f) =
    relOpenBase k Q f)
  (hC : ∀ {n : ℕ} {T : Scheme.{u}} (g : AuxiliaryQuiver Q n → Γ(T, ⊤)ˣ)
    (f : T ⟶ relOpenScheme k Q (multilinIdeal k Q n I) (U n)),
    relOpenCoords k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q n))
      (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q n I) (U n))) (T := op T) g f) =
    torusScale g (relOpenCoords k Q f))
include hB hC

theorem isEquivariant_relOpenTruncMapAux {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) :
    IsEquivariant (torusTruncHom Q i len hlen)
      (yoneda.map (relOpenTruncMapAux k Q U hU I i len hlen)) := fun T g f ↦ by
  rcases T with ⟨T₀⟩
  let gf : AuxiliaryQuiver Q d → Γ(T₀, ⊤)ˣ := g
  let gf' : AuxiliaryQuiver Q len → Γ(T₀, ⊤)ˣ := fun v ↦
    gf (auxVertex ⟨i + v.level.val, by have := v.level.isLt; omega⟩ v.vertex)
  exact relOpenHom_ext k Q
    (by
      change relOpenBase k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q d I) (U d))) (T := op T₀) gf f ≫
        relOpenTruncMapAux k Q U hU I i len hlen) =
        relOpenBase k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q len))
          (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q len I) (U len))) (T := op T₀) gf'
          (f ≫ relOpenTruncMapAux k Q U hU I i len hlen))
      rw [relOpenBase_comp_truncAux, hB gf f, hB gf' _, relOpenBase_comp_truncAux])
    (by
      change relOpenCoords k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q d I) (U d))) (T := op T₀) gf f ≫
        relOpenTruncMapAux k Q U hU I i len hlen) =
        relOpenCoords k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q len))
          (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q len I) (U len))) (T := op T₀) gf'
          (f ≫ relOpenTruncMapAux k Q U hU I i len hlen))
      rw [relOpenCoords_comp_truncAux, hC gf f, hC gf' _, relOpenCoords_comp_truncAux]
      funext v; simp only [Function.comp_apply, torusScale_val, gf', auxVertex_level,
        auxVertex_vertex]
      dsimp [truncVar]
      exact congrArg (fun w ↦ (gf w).val * _ * _)
        (AuxiliaryQuiver.ext (Fin.ext (Nat.add_assoc i v.step.val 1)) rfl))

/-- Parameterized fiberwise gluing comparison functor. -/
@[expose] noncomputable def relOpenStackGluingFunctorAux
    (m b e : ℕ) (hbe : b ≤ e) (T : Scheme.{u}) :
    ActionPrestackObj (torusPresheaf (AuxiliaryQuiver Q (m + e)))
      (yoneda.obj (relOpenScheme k Q (multilinIdeal k Q (m + e) I) (U (m + e)))) T ⥤
    TwoFiberCat
      (((inducedActionPrestackMap (torusTruncHom Q (d := m + b) m b (le_refl (m + b)))
        (yoneda.map (relOpenTruncMapAux k Q U hU I m b (le_refl (m + b))))
        (isEquivariant_relOpenTruncMapAux k Q U hU hB hC m b (le_refl (m + b)))).app
          (.mk (op T))).toFunctor)
      (((inducedActionPrestackMap (torusTruncHom Q (d := e) 0 b (by omega))
        (yoneda.map (relOpenTruncMapAux k Q U hU I 0 b (by omega)))
        (isEquivariant_relOpenTruncMapAux k Q U hU hB hC 0 b (by omega))).app
          (.mk (op T))).toFunctor) where
  obj x :=
    { left := ⟨ULift.up (x.point.down ≫ relOpenTruncMapAux k Q U hU I 0 (m + b) (by omega))⟩
      right := ⟨ULift.up (x.point.down ≫ relOpenTruncMapAux k Q U hU I m e (le_refl (m + e)))⟩
      iso := ActionPrestackObj.toIso ⟨1, by
        rw [PresheafAction.one_smul]
        exact relOpenHom_ext k Q
          (by
            change relOpenBase k Q ((x.point.down ≫ relOpenTruncMapAux k Q U hU I 0 (m + b) _) ≫
                relOpenTruncMapAux k Q U hU I m b _) =
              relOpenBase k Q ((x.point.down ≫ relOpenTruncMapAux k Q U hU I m e _) ≫
                relOpenTruncMapAux k Q U hU I 0 b _)
            rw [relOpenBase_comp_truncAux, relOpenBase_comp_truncAux, relOpenBase_comp_truncAux,
              relOpenBase_comp_truncAux])
          (by
            change relOpenCoords k Q ((x.point.down ≫ relOpenTruncMapAux k Q U hU I 0 (m + b) _) ≫
                relOpenTruncMapAux k Q U hU I m b _) =
              relOpenCoords k Q ((x.point.down ≫ relOpenTruncMapAux k Q U hU I m e _) ≫
                relOpenTruncMapAux k Q U hU I 0 b _)
            simp only [relOpenCoords_comp_truncAux]; funext v; simp [truncVar])⟩ }
  map φ :=
    { left := ⟨((torusTruncHom Q 0 (m + b) (by omega)).app (op T)).hom φ.1,
        (isEquivariant_relOpenTruncMapAux k Q U hU hB hC 0 (m + b) (by omega) (op T) φ.1 _
          ).symm.trans (congrArg (· ≫ relOpenTruncMapAux k Q U hU I 0 (m + b) (by omega)) φ.2)⟩
      right := ⟨((torusTruncHom Q m e (le_refl (m + e))).app (op T)).hom φ.1,
        (isEquivariant_relOpenTruncMapAux k Q U hU hB hC m e (le_refl (m + e)) (op T) φ.1 _
          ).symm.trans (congrArg (· ≫ relOpenTruncMapAux k Q U hU I m e (le_refl (m + e))) φ.2)⟩
      comm := Subtype.ext <| by
        funext v
        change ((1 : (torusPresheaf (AuxiliaryQuiver Q b)).obj (op T)) *
          ((torusTruncHom Q m b (le_refl (m + b))).app (op T)).hom
            (((torusTruncHom Q 0 (m + b) (by omega)).app (op T)).hom φ.1)) v =
          (((torusTruncHom Q (d := e) 0 b (by omega)).app (op T)).hom
            (((torusTruncHom Q m e (le_refl (m + e))).app (op T)).hom φ.1) *
            (1 : (torusPresheaf (AuxiliaryQuiver Q b)).obj (op T))) v
        simp only [one_mul, mul_one, torusTruncHom_app_apply]
        exact congrArg φ.1 (AuxiliaryQuiver.ext (Fin.ext (by simp)) rfl) }
  map_id _ := TwoFiberCat.hom_ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_comp _ _ := TwoFiberCat.hom_ext (Subtype.ext rfl) (Subtype.ext rfl)

private theorem isEquivalence_relOpenStackGluingFunctorAux
    (hUsplice : ∀ {m b e : ℕ} {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
      (u₁ : AuxArrowVar Q (m + b) → Γ(T, ⊤)) (u₂ : AuxArrowVar Q e → Γ(T, ⊤)),
      Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u₁)) ⊆ (U (m + b) : Set _) →
      Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u₂)) ⊆ (U e : Set _) →
      Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (spliceCoords Q u₁ u₂))) ⊆
        (U (m + e) : Set _))
    {S : Set (pathAlgebra k Q)} {N : ℕ} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∃ n ≤ N, s ∈ grade k Q n) (m b e : ℕ) (hN : N ≤ b + 1) (hbe : b ≤ e)
    (T : Scheme.{u}) :
    (relOpenStackGluingFunctorAux k Q U hU (I := I) hB hC m b e hbe T).IsEquivalence := by
  let F := relOpenStackGluingFunctorAux k Q U hU (I := I) hB hC m b e hbe T
  have : F.Faithful := ⟨fun {x y} {φ₁ φ₂} hφ ↦ Subtype.ext <| by
    let f₁ : AuxiliaryQuiver Q (m + e) → Γ(T, ⊤)ˣ := φ₁.1
    let f₂ : AuxiliaryQuiver Q (m + e) → Γ(T, ⊤)ˣ := φ₂.1
    have hl := congrArg Subtype.val (congrArg TwoFiberCat.Hom.left hφ)
    have hr := congrArg Subtype.val (congrArg TwoFiberCat.Hom.right hφ)
    funext v; cases v with | mk lv s =>
    by_cases h : lv.val ≤ m + b
    · have hl' : f₁ (auxVertex ⟨0 + lv.val, by omega⟩ s) =
          f₂ (auxVertex ⟨0 + lv.val, by omega⟩ s) :=
        congrFun hl (auxVertex ⟨lv.val, by omega⟩ s)
      have hv : auxVertex (d := m + e) ⟨0 + lv.val, by omega⟩ s = ⟨lv, s⟩ := by ext <;> simp
      rwa [hv] at hl'
    · have hr' : f₁ (auxVertex ⟨m + (lv.val - m), by omega⟩ s) =
          f₂ (auxVertex ⟨m + (lv.val - m), by omega⟩ s) :=
        congrFun hr (auxVertex ⟨lv.val - m, by omega⟩ s)
      have hm : m + (lv.val - m) = lv.val := by omega
      have hv : auxVertex (d := m + e) ⟨m + (lv.val - m), by omega⟩ s = ⟨lv, s⟩ := by
        ext <;> simp [hm]
      rwa [hv] at hr'⟩
  have : F.Full := ⟨fun {x y} α ↦ by
    have hcomm := congrArg Subtype.val α.comm
    have hag : ∀ w : AuxiliaryQuiver Q b,
        α.left.1 (auxVertex (d := m + b) ⟨m + w.level.val, by have := w.level.isLt; omega⟩
          w.vertex) =
          α.right.1 (auxVertex (d := e) ⟨0 + w.level.val, by have := w.level.isLt; omega⟩
            w.vertex) := fun w ↦ by
      have hw := congrFun hcomm w
      change (1 : Γ(T, ⊤)ˣ) * α.left.1 (auxVertex ⟨m + w.level.val, _⟩ w.vertex) =
        α.right.1 (auxVertex ⟨0 + w.level.val, _⟩ w.vertex) * 1 at hw
      simpa [one_mul, mul_one] using hw
    let gf : AuxiliaryQuiver Q (m + e) → Γ(T, ⊤)ˣ := spliceTorus Q α.left.1 α.right.1
    let g : (torusPresheaf (AuxiliaryQuiver Q (m + e))).obj (op T) := gf
    let gl : AuxiliaryQuiver Q (m + b) → Γ(T, ⊤)ˣ := α.left.1
    let gr : AuxiliaryQuiver Q e → Γ(T, ⊤)ˣ := α.right.1
    have hgl : ((torusTruncHom Q 0 (m + b) (by omega)).app (op T)).hom g = α.left.1 :=
      funext (spliceTorus_left Q hbe α.left.1 α.right.1)
    have hgl_fn : (fun v ↦ gf (auxVertex ⟨0 + v.level.val, by have := v.level.isLt; omega⟩
        v.vertex)) = gl := funext (spliceTorus_left Q hbe α.left.1 α.right.1)
    have hgr : ((torusTruncHom Q m e (le_refl (m + e))).app (op T)).hom g = α.right.1 :=
      funext (spliceTorus_right Q hbe α.left.1 α.right.1 hag)
    have hgr_fn : (fun v ↦ gf (auxVertex ⟨m + v.level.val, by have := v.level.isLt; omega⟩
        v.vertex)) = gr := funext (spliceTorus_right Q hbe α.left.1 α.right.1 hag)
    refine ⟨⟨g, relOpenHom_ext k Q ?_ ?_⟩, TwoFiberCat.hom_ext
      (Subtype.ext (by dsimp [F, relOpenStackGluingFunctorAux]; exact hgl))
      (Subtype.ext (by dsimp [F, relOpenStackGluingFunctorAux]; exact hgr))⟩
    · rw [hB gf x.point.down]
      have hl2 := congrArg (relOpenBase k Q) α.left.2
      dsimp [F, relOpenStackGluingFunctorAux] at hl2
      rw [hB gl _, relOpenBase_comp_truncAux, relOpenBase_comp_truncAux] at hl2
      exact hl2
    · rw [hC gf x.point.down]
      funext ⟨⟨r, hr⟩, s, t, a⟩
      by_cases h : r < m + b
      · have hl2 := congrFun (congrArg (relOpenCoords k Q) α.left.2) ⟨⟨r, h⟩, s, t, a⟩
        dsimp [F, relOpenStackGluingFunctorAux] at hl2
        rw [hC gl _, relOpenCoords_comp_truncAux, relOpenCoords_comp_truncAux, ← hgl_fn] at hl2
        simp only [torusScale_val, Function.comp_apply, auxVertex_level, auxVertex_vertex,
          Fin.val_succ, Fin.val_castSucc] at hl2 ⊢
        dsimp only [truncVar] at hl2
        have hv1 : auxVertex (d := m + e) ⟨0 + (r + 1), by omega⟩ t =
            auxVertex (⟨r, hr⟩ : Fin (m + e)).succ t :=
          AuxiliaryQuiver.ext (Fin.ext (Nat.zero_add _)) rfl
        have hv0 : auxVertex (d := m + e) ⟨0 + r, by omega⟩ s =
            auxVertex (⟨r, hr⟩ : Fin (m + e)).castSucc s :=
          AuxiliaryQuiver.ext (Fin.ext (Nat.zero_add _)) rfl
        have htr : (⟨⟨0 + r, by omega⟩, s, t, a⟩ : AuxArrowVar Q (m + e)) = ⟨⟨r, hr⟩, s, t, a⟩ := by
          simp
        rwa [hv1, hv0, htr] at hl2
      · have hr2 := congrFun (congrArg (relOpenCoords k Q) α.right.2) ⟨⟨r - m, by omega⟩, s, t, a⟩
        dsimp [F, relOpenStackGluingFunctorAux] at hr2
        rw [hC gr _, relOpenCoords_comp_truncAux, relOpenCoords_comp_truncAux, ← hgr_fn] at hr2
        have hm1 : m + (r - m) = r := by omega
        have hm2 : m + (r - m + 1) = r + 1 := by omega
        simp only [torusScale_val, Function.comp_apply, auxVertex_level, auxVertex_vertex,
          Fin.val_succ, Fin.val_castSucc] at hr2 ⊢
        dsimp only [truncVar] at hr2
        have hv1 : auxVertex (d := m + e) ⟨m + (r - m + 1), by omega⟩ t =
            auxVertex (⟨r, hr⟩ : Fin (m + e)).succ t :=
          AuxiliaryQuiver.ext (Fin.ext hm2) rfl
        have hv0 : auxVertex (d := m + e) ⟨m + (r - m), by omega⟩ s =
            auxVertex (⟨r, hr⟩ : Fin (m + e)).castSucc s :=
          AuxiliaryQuiver.ext (Fin.ext hm1) rfl
        have htr : (⟨⟨m + (r - m), by omega⟩, s, t, a⟩ : AuxArrowVar Q (m + e)) =
            ⟨⟨r, hr⟩, s, t, a⟩ := by simp [hm1]
        rwa [hv1, hv0, htr] at hr2⟩
  have : F.EssSurj := ⟨fun z ↦ by
    let f₁ := z.left.point.down
    let f₂₀ := z.right.point.down
    let h0 : (torusPresheaf (AuxiliaryQuiver Q b)).obj (op T) := z.iso.hom.1
    let gExt : (torusPresheaf (AuxiliaryQuiver Q e)).obj (op T) := extendTorusRight Q (e := e) h0⁻¹
    let f₂ := PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q e))
      (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q e I) (U e))) (T := op T) gExt f₂₀
    have hgExt : ((torusTruncHom Q (d := e) 0 b (by omega)).app (op T)).hom gExt = h0⁻¹ :=
      funext (extendTorusRight_trunc Q hbe h0⁻¹)
    have htr_eq : f₁ ≫ relOpenTruncMapAux k Q U hU I m b (le_refl (m + b)) =
        f₂ ≫ relOpenTruncMapAux k Q U hU I (d := e) 0 b (by omega) := by
      have hiso : PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q b))
          (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q b I) (U b))) (T := op T) h0
          (f₁ ≫ relOpenTruncMapAux k Q U hU I m b (le_refl (m + b))) =
          f₂₀ ≫ relOpenTruncMapAux k Q U hU I (d := e) 0 b (by omega) := z.iso.hom.2
      have heq := isEquivariant_relOpenTruncMapAux k Q U hU hB hC (d := e) 0 b (by omega)
        (op T) gExt f₂₀
      change f₂ ≫ relOpenTruncMapAux k Q U hU I (d := e) 0 b (by omega) =
        PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q b))
          (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q b I) (U b))) (T := op T)
          (((torusTruncHom Q (d := e) 0 b (by omega)).app (op T)).hom gExt)
          (f₂₀ ≫ relOpenTruncMapAux k Q U hU I (d := e) 0 b (by omega)) at heq
      rw [heq, hgExt, ← hiso, PresheafAction.inv_smul_smul]
    have hbase : relOpenBase k Q f₁ = relOpenBase k Q f₂ := by
      have hb := congrArg (relOpenBase k Q) htr_eq
      rwa [relOpenBase_comp_truncAux, relOpenBase_comp_truncAux] at hb
    have hag : relOpenCoords k Q f₁ ∘ truncVar Q m b (le_refl (m + b)) =
        relOpenCoords k Q f₂ ∘ truncVar Q (d := e) 0 b (by omega) := by
      have hc := congrArg (relOpenCoords k Q) htr_eq
      rwa [relOpenCoords_comp_truncAux, relOpenCoords_comp_truncAux] at hc
    let c := relOpenBase k Q f₁
    let u := spliceCoords Q (relOpenCoords k Q f₁) (relOpenCoords k Q f₂)
    have hJ₂ : ∀ p ∈ multilinIdeal k Q e I, MvPolynomial.eval₂Hom c (relOpenCoords k Q f₂) p = 0 :=
      by change ∀ p ∈ _, MvPolynomial.eval₂Hom (relOpenBase k Q f₁) _ p = 0
         rw [hbase]; exact relOpenCoords_annihilates k Q f₂
    have hJ : ∀ p ∈ multilinIdeal k Q (m + e) I, MvPolynomial.eval₂Hom c u p = 0 :=
      eval₂Hom_spliceCoords_multilinIdeal_eq_zero k Q hI hS hN hbe c _ _
        (relOpenCoords_annihilates k Q f₁) hJ₂ hag
    have hU₂ : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (relOpenCoords k Q f₂))) ⊆
        (U e : Set _) := by
      change Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom (relOpenBase k Q f₁) _)) ⊆ _
      rw [hbase]; exact range_relOpen_subset k Q f₂
    let f := mkRelOpenHom k Q (multilinIdeal k Q (m + e) I) (U (m + e)) c u hJ
      (hUsplice c _ _ (range_relOpen_subset k Q f₁) hU₂)
    have hfl : f ≫ relOpenTruncMapAux k Q U hU I 0 (m + b) (by omega) = f₁ :=
      relOpenHom_ext k Q (by rw [relOpenBase_comp_truncAux, relOpenBase_mkRelOpenHom])
        (by rw [relOpenCoords_comp_truncAux, relOpenCoords_mkRelOpenHom]
            exact spliceCoords_comp_left Q hbe _ _)
    have hfr : f ≫ relOpenTruncMapAux k Q U hU I m e (le_refl (m + e)) = f₂ :=
      relOpenHom_ext k Q
        (by rw [relOpenBase_comp_truncAux, relOpenBase_mkRelOpenHom]; exact hbase)
        (by rw [relOpenCoords_comp_truncAux, relOpenCoords_mkRelOpenHom]
            exact spliceCoords_comp_right Q hbe _ _ hag)
    refine ⟨⟨ULift.up f⟩, ⟨?_⟩⟩
    exact
      { hom :=
          { left := ⟨1, by
              dsimp [F, relOpenStackGluingFunctorAux]; rw [PresheafAction.one_smul]; exact hfl⟩
            right := ⟨gExt⁻¹, by
              dsimp [F, relOpenStackGluingFunctorAux]
              change PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q e))
                (X := yoneda.obj (relOpenScheme k Q (multilinIdeal k Q e I) (U e))) (T := op T)
                gExt⁻¹ (f ≫ relOpenTruncMapAux k Q U hU I m e _) = f₂₀
              rw [hfr]; exact PresheafAction.inv_smul_smul gExt f₂₀⟩
            comm := Subtype.ext <| by
              change h0 * (((torusTruncHom Q m b (le_refl (m + b))).app (op T)).hom 1) =
                (((torusTruncHom Q (d := e) 0 b (by omega)).app (op T)).hom gExt⁻¹) * 1
              rw [map_one, mul_one, mul_one, map_inv, hgExt, inv_inv] }
        inv :=
          { left := ⟨1, by
              dsimp [F, relOpenStackGluingFunctorAux]; rw [PresheafAction.one_smul]; exact hfl.symm⟩
            right := ⟨gExt, by dsimp [F, relOpenStackGluingFunctorAux]; exact hfr.symm⟩
            comm := Subtype.ext <| by
              change (1 : (torusPresheaf (AuxiliaryQuiver Q b)).obj (op T)) *
                (((torusTruncHom Q m b (le_refl (m + b))).app (op T)).hom 1) =
                (((torusTruncHom Q (d := e) 0 b (by omega)).app (op T)).hom gExt) * h0
              rw [map_one, mul_one, hgExt, inv_mul_cancel] }
        hom_inv_id := TwoFiberCat.hom_ext (Subtype.ext (mul_one 1))
          (Subtype.ext (mul_inv_cancel gExt))
        inv_hom_id := TwoFiberCat.hom_ext (Subtype.ext (mul_one 1))
          (Subtype.ext (inv_mul_cancel gExt)) }⟩
  exact {}

end WithAction
end RelOpenTruncHelper

section FiniteTrunc
variable [Finite Q]

/-- Combined incoming and outgoing non-vanishing open subset `(inOpenOpens ⊓ outOpenOpens)`. -/
noncomputable abbrev strongOpenOpens (n : ℕ) : (auxRepScheme k Q n).Opens :=
  inOpenOpens k Q n ⊓ outOpenOpens k Q n

theorem inOpen_trunc_subset {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}}
    (c : k →+* Γ(T, ⊤)) (u : AuxArrowVar Q d → Γ(T, ⊤))
    (hu : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆
      (inOpenOpens k Q d : Set _)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (u ∘ truncVar Q i len hlen))) ⊆
      (inOpenOpens k Q len : Set _) :=
  (range_subset_inOpenOpens_iff k Q c _).mpr fun m j x ↦
    (range_subset_inOpenOpens_iff k Q c u).mp hu ⟨i + m.val, by omega⟩ j x

theorem strongOpen_trunc_subset {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}}
    (c : k →+* Γ(T, ⊤)) (u : AuxArrowVar Q d → Γ(T, ⊤))
    (hu : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆
      (strongOpenOpens k Q d : Set _)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (u ∘ truncVar Q i len hlen))) ⊆
      (strongOpenOpens k Q len : Set _) :=
  Set.subset_inter (inOpen_trunc_subset k Q i len hlen c u fun _ hy ↦ (hu hy).1)
    ((range_subset_outOpenOpens_iff k Q c _).mpr fun m j x ↦
      (range_subset_outOpenOpens_iff k Q c u).mp (fun _ hy ↦ (hu hy).2) ⟨i + m.val, by omega⟩ j x)

omit [Finite Q] in
private theorem spliceCoords_auxArrowVar {m b e : ℕ} {R : Type*}
    (u₁ : AuxArrowVar Q (m + b) → R) (u₂ : AuxArrowVar Q e → R) {r : ℕ} (hr : r < m + e)
    {s t : Q} (a : s ⟶ t) :
    spliceCoords Q u₁ u₂ (auxArrowVar ⟨r, hr⟩ a) =
      if h : r < m + b then u₁ (auxArrowVar ⟨r, h⟩ a)
      else u₂ (auxArrowVar ⟨r - m, by omega⟩ a) := rfl

private theorem inOpen_splice_subset {m b e : ℕ} {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u₁ : AuxArrowVar Q (m + b) → Γ(T, ⊤)) (u₂ : AuxArrowVar Q e → Γ(T, ⊤))
    (hu₁ : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u₁)) ⊆
      (inOpenOpens k Q (m + b) : Set _))
    (hu₂ : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u₂)) ⊆
      (inOpenOpens k Q e : Set _)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (spliceCoords Q u₁ u₂))) ⊆
      (inOpenOpens k Q (m + e) : Set _) :=
  (range_subset_inOpenOpens_iff k Q c _).mpr fun ⟨r, hr⟩ j pt ↦ by
    by_cases h : r < m + b
    · obtain ⟨s, a, hx⟩ := (range_subset_inOpenOpens_iff k Q c u₁).mp hu₁ ⟨r, h⟩ j pt
      exact ⟨s, a, by rw [spliceCoords_auxArrowVar, dite_eq_left h]; exact hx⟩
    · obtain ⟨s, a, hx⟩ := (range_subset_inOpenOpens_iff k Q c u₂).mp hu₂ ⟨r - m, by omega⟩ j pt
      exact ⟨s, a, by rw [spliceCoords_auxArrowVar, dite_eq_right h]; exact hx⟩

private theorem strongOpen_splice_subset {m b e : ℕ} {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u₁ : AuxArrowVar Q (m + b) → Γ(T, ⊤)) (u₂ : AuxArrowVar Q e → Γ(T, ⊤))
    (hu₁ : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u₁)) ⊆
      (strongOpenOpens k Q (m + b) : Set _))
    (hu₂ : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u₂)) ⊆
      (strongOpenOpens k Q e : Set _)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (spliceCoords Q u₁ u₂))) ⊆
      (strongOpenOpens k Q (m + e) : Set _) :=
  Set.subset_inter
    (inOpen_splice_subset k Q c u₁ u₂ (fun _ hy ↦ (hu₁ hy).1) (fun _ hy ↦ (hu₂ hy).1))
    ((range_subset_outOpenOpens_iff k Q c _).mpr fun ⟨r, hr⟩ j pt ↦ by
      by_cases h : r < m + b
      · obtain ⟨t, a, hx⟩ := (range_subset_outOpenOpens_iff k Q c u₁).mp (fun _ hy ↦ (hu₁ hy).2)
          ⟨r, h⟩ j pt
        exact ⟨t, a, by rw [spliceCoords_auxArrowVar, dite_eq_left h]; exact hx⟩
      · obtain ⟨t, a, hx⟩ := (range_subset_outOpenOpens_iff k Q c u₂).mp (fun _ hy ↦ (hu₂ hy).2)
          ⟨r - m, by omega⟩ j pt
        exact ⟨t, a, by rw [spliceCoords_auxArrowVar, dite_eq_right h]; exact hx⟩)

/-- Truncation morphism `weakPointScheme k Q I d ⟶ weakPointScheme k Q I len`. -/
@[expose] noncomputable def weakPointTruncMap (I : TwoSidedIdeal (pathAlgebra k Q)) {d : ℕ}
    (i len : ℕ) (hlen : i + len ≤ d) : weakPointScheme k Q I d ⟶ weakPointScheme k Q I len :=
  relOpenTruncMapAux k Q (inOpenOpens k Q) (inOpen_trunc_subset k Q) I i len hlen

/-- Truncation morphism `strongPointScheme k Q I d ⟶ strongPointScheme k Q I len`. -/
@[expose] noncomputable def strongPointTruncMap (I : TwoSidedIdeal (pathAlgebra k Q)) {d : ℕ}
    (i len : ℕ) (hlen : i + len ≤ d) : strongPointScheme k Q I d ⟶ strongPointScheme k Q I len :=
  relOpenTruncMapAux k Q (strongOpenOpens k Q) (strongOpen_trunc_subset k Q) I i len hlen

@[grind =] theorem relOpenBase_comp_weakPointTruncMap {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}} (f : T ⟶ weakPointScheme k Q I d) :
    relOpenBase k Q (f ≫ weakPointTruncMap k Q I i len hlen) = relOpenBase k Q f :=
  relOpenBase_comp_truncAux k Q (inOpenOpens k Q) (inOpen_trunc_subset k Q) i len hlen f

@[grind =] theorem relOpenCoords_comp_weakPointTruncMap {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}} (f : T ⟶ weakPointScheme k Q I d) :
    relOpenCoords k Q (f ≫ weakPointTruncMap k Q I i len hlen) =
      relOpenCoords k Q f ∘ truncVar Q i len hlen :=
  relOpenCoords_comp_truncAux k Q (inOpenOpens k Q) (inOpen_trunc_subset k Q) i len hlen f

@[grind =] theorem relOpenBase_comp_strongPointTruncMap {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}} (f : T ⟶ strongPointScheme k Q I d) :
    relOpenBase k Q (f ≫ strongPointTruncMap k Q I i len hlen) = relOpenBase k Q f :=
  relOpenBase_comp_truncAux k Q (strongOpenOpens k Q) (strongOpen_trunc_subset k Q) i len hlen f

@[grind =] theorem relOpenCoords_comp_strongPointTruncMap
    {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ} (i len : ℕ) (hlen : i + len ≤ d) {T : Scheme.{u}}
    (f : T ⟶ strongPointScheme k Q I d) :
    relOpenCoords k Q (f ≫ strongPointTruncMap k Q I i len hlen) =
      relOpenCoords k Q f ∘ truncVar Q i len hlen :=
  relOpenCoords_comp_truncAux k Q (strongOpenOpens k Q) (strongOpen_trunc_subset k Q) i len hlen f

/-- Torus equivariance of `weakPointTruncMap`. -/
theorem isEquivariant_weakPointTruncMap (I : TwoSidedIdeal (pathAlgebra k Q)) {d : ℕ}
    (i len : ℕ) (hlen : i + len ≤ d) :
    IsEquivariant (torusTruncHom Q i len hlen)
      (yoneda.map (weakPointTruncMap k Q I i len hlen)) :=
  isEquivariant_relOpenTruncMapAux k Q (inOpenOpens k Q) (inOpen_trunc_subset k Q)
    (relOpenBase_smul_weak k Q) (relOpenCoords_smul_weak k Q) i len hlen

/-- Torus equivariance of `strongPointTruncMap`. -/
theorem isEquivariant_strongPointTruncMap (I : TwoSidedIdeal (pathAlgebra k Q)) {d : ℕ}
    (i len : ℕ) (hlen : i + len ≤ d) :
    IsEquivariant (torusTruncHom Q i len hlen)
      (yoneda.map (strongPointTruncMap k Q I i len hlen)) :=
  isEquivariant_relOpenTruncMapAux k Q (strongOpenOpens k Q) (strongOpen_trunc_subset k Q)
    (relOpenBase_smul_strong k Q) (relOpenCoords_smul_strong k Q) i len hlen

/-- Stack truncation strong transformation on weak point action prestacks. -/
@[expose] noncomputable def weakTruncStackMap (I : TwoSidedIdeal (pathAlgebra k Q)) {d : ℕ}
    (i len : ℕ) (hlen : i + len ≤ d) :
    Pseudofunctor.StrongTrans
      (actionPrestack (torusPresheaf (AuxiliaryQuiver Q d))
        (yoneda.obj (weakPointScheme k Q I d)))
      (actionPrestack (torusPresheaf (AuxiliaryQuiver Q len))
        (yoneda.obj (weakPointScheme k Q I len))) :=
  inducedActionPrestackMap (torusTruncHom Q i len hlen)
    (yoneda.map (weakPointTruncMap k Q I i len hlen))
    (isEquivariant_weakPointTruncMap k Q I i len hlen)

/-- Stack truncation strong transformation on strong point action prestacks. -/
@[expose] noncomputable def strongTruncStackMap (I : TwoSidedIdeal (pathAlgebra k Q)) {d : ℕ}
    (i len : ℕ) (hlen : i + len ≤ d) :
    Pseudofunctor.StrongTrans
      (actionPrestack (torusPresheaf (AuxiliaryQuiver Q d))
        (yoneda.obj (strongPointScheme k Q I d)))
      (actionPrestack (torusPresheaf (AuxiliaryQuiver Q len))
        (yoneda.obj (strongPointScheme k Q I len))) :=
  inducedActionPrestackMap (torusTruncHom Q i len hlen)
    (yoneda.map (strongPointTruncMap k Q I i len hlen))
    (isEquivariant_strongPointTruncMap k Q I i len hlen)

/-- Fiberwise gluing comparison functor from `(weakPointStack k Q I (m + e))(T)` to the 2-fiber
product of `(weakPointStack k Q I (m + b))(T)` and `(weakPointStack k Q I e)(T)` over
`(weakPointStack k Q I b)(T)`. -/
@[expose] noncomputable def weakPointStackGluingFunctor (I : TwoSidedIdeal (pathAlgebra k Q))
    (m b e : ℕ) (hbe : b ≤ e) (T : Scheme.{u}) :
    ActionPrestackObj (torusPresheaf (AuxiliaryQuiver Q (m + e)))
      (yoneda.obj (weakPointScheme k Q I (m + e))) T ⥤
    TwoFiberCat
      (((weakTruncStackMap k Q I (d := m + b) m b (le_refl (m + b))).app (.mk (op T))).toFunctor)
      (((weakTruncStackMap k Q I (d := e) 0 b (by omega)).app (.mk (op T))).toFunctor) :=
  relOpenStackGluingFunctorAux k Q (inOpenOpens k Q) (inOpen_trunc_subset k Q) (I := I)
    (relOpenBase_smul_weak k Q) (relOpenCoords_smul_weak k Q) m b e hbe T

/-- Fiberwise gluing comparison functor for `strongPointStack`. -/
@[expose] noncomputable def strongPointStackGluingFunctor (I : TwoSidedIdeal (pathAlgebra k Q))
    (m b e : ℕ) (hbe : b ≤ e) (T : Scheme.{u}) :
    ActionPrestackObj (torusPresheaf (AuxiliaryQuiver Q (m + e)))
      (yoneda.obj (strongPointScheme k Q I (m + e))) T ⥤
    TwoFiberCat
      (((strongTruncStackMap k Q I (d := m + b) m b (le_refl (m + b))).app (.mk (op T))).toFunctor)
      (((strongTruncStackMap k Q I (d := e) 0 b (by omega)).app (.mk (op T))).toFunctor) :=
  relOpenStackGluingFunctorAux k Q (strongOpenOpens k Q) (strongOpen_trunc_subset k Q) (I := I)
    (relOpenBase_smul_strong k Q) (relOpenCoords_smul_strong k Q) m b e hbe T

/-- **2-Cartesian gluing for `weakPointStack`**: over any scheme `T`, when
`I = TwoSidedIdeal.span S` is generated in degrees `≤ N` and `N ≤ b + 1` with `b ≤ e`,
`weakPointStackGluingFunctor` is an equivalence of groupoids. -/
theorem isEquivalence_weakPointStackGluingFunctor {I : TwoSidedIdeal (pathAlgebra k Q)}
    {S : Set (pathAlgebra k Q)} {N : ℕ} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∃ n ≤ N, s ∈ grade k Q n) (m b e : ℕ) (hN : N ≤ b + 1) (hbe : b ≤ e)
    (T : Scheme.{u}) :
    (weakPointStackGluingFunctor k Q I m b e hbe T).IsEquivalence :=
  isEquivalence_relOpenStackGluingFunctorAux k Q (inOpenOpens k Q) (inOpen_trunc_subset k Q)
    (relOpenBase_smul_weak k Q) (relOpenCoords_smul_weak k Q) (inOpen_splice_subset k Q)
    hI hS m b e hN hbe T

/-- **2-Cartesian gluing for `strongPointStack`**: over any scheme `T`, when
`I = TwoSidedIdeal.span S` is generated in degrees `≤ N` and `N ≤ b + 1` with `b ≤ e`,
`strongPointStackGluingFunctor` is an equivalence of groupoids. -/
theorem isEquivalence_strongPointStackGluingFunctor {I : TwoSidedIdeal (pathAlgebra k Q)}
    {S : Set (pathAlgebra k Q)} {N : ℕ} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∃ n ≤ N, s ∈ grade k Q n) (m b e : ℕ) (hN : N ≤ b + 1) (hbe : b ≤ e)
    (T : Scheme.{u}) :
    (strongPointStackGluingFunctor k Q I m b e hbe T).IsEquivalence :=
  isEquivalence_relOpenStackGluingFunctorAux k Q (strongOpenOpens k Q)
    (strongOpen_trunc_subset k Q) (relOpenBase_smul_strong k Q) (relOpenCoords_smul_strong k Q)
    (strongOpen_splice_subset k Q) hI hS m b e hN hbe T

end FiniteTrunc

end TruncSchemes

end TruncationAndGluing

end TauCeti.AlgebraicGeometry
