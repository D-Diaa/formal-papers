module

public import PaperLib.GroupTheory.GraphOfGroups.BassSerreTree
public import PaperLib.GroupTheory.Pushout.Amalgamated
public import Mathlib.Algebra.Group.ULift
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge

import Mathlib.Data.ZMod.Basic

/-!
# Torsion-Free Closure for Semidirect Products, HNN Extensions, and Amalgamated Products

Using `TauCeti.GraphOfGroups.π₁Tree.isMulTorsionFree_of_vertexGroup` (from Serre's finite-subgroup
fixed-point theorem on the Bass–Serre tree) together with the one-edge graph-of-groups
identifications (`equivHNNExtension` and `equivPushoutI`), this module establishes
`IsMulTorsionFree` closure under:

1. semidirect products `N ⋊[φ] G`;
2. HNN extensions `HNNExtension G A B φ`;
3. indexed amalgamated products `Monoid.PushoutI` on `segmentMaps` and arbitrary universal
   pushout squares of groups with injective boundary maps (`Group.IsPushoutSquare`);
4. free products `G₁ ∗ G₂` (`Monoid.Coprod`).

## Main declarations

* `SemidirectProduct.isMulTorsionFree`: `IsMulTorsionFree (N ⋊[φ] G)` for torsion-free
  `N` and `G`.
* `HNNExtension.isMulTorsionFree`: `IsMulTorsionFree (HNNExtension G A B φ)` for
  torsion-free `G`.
* `Monoid.PushoutI.isMulTorsionFree_segment`: `IsMulTorsionFree` for two-vertex amalgamated
  products `Monoid.PushoutI (segmentMaps f g hf hg)`.
* `Group.IsPushoutSquare.isMulTorsionFree`: `IsMulTorsionFree` at the apex of any universal
  pushout square of torsion-free groups with injective boundary homomorphisms.
* `Monoid.Coprod.isMulTorsionFree`: `IsMulTorsionFree (G₁ ∗ G₂)` for torsion-free `G₁`
  and `G₂`.
* `Monoid.Coprod.exists_nontrivial_torsionFree_freeProduct`,
  `Group.IsPushoutSquare.exists_torsion_nonInjective_pushout`: non-abelian torsion-free
  free-product witness and boundary-injectivity sharpness counterexample.
-/

public section

open TauCeti
open scoped Monoid.Coprod

section SemidirectProductTorsionFree

/-- A semidirect product `N ⋊[φ] G` of torsion-free groups is torsion-free. -/
theorem SemidirectProduct.isMulTorsionFree {N G : Type*} [Group N] [Group G]
    [IsMulTorsionFree N] [IsMulTorsionFree G] {φ : G →* MulAut N} :
    IsMulTorsionFree (N ⋊[φ] G) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun x hne hfin ↦ by
    obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hright : x.right ^ n = 1 := by
      have h := congrArg SemidirectProduct.rightHom hxn
      rwa [map_pow, map_one] at h
    have hrx : x.right = 1 := (pow_eq_one_iff_left hn.ne').mp hright
    have hx_inl : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hrx
    have hleft : x.left ^ n = 1 := by
      apply SemidirectProduct.inl_injective (φ := φ)
      rw [map_pow, ← hx_inl, hxn, map_one]
    have hlx : x.left = 1 := (pow_eq_one_iff_left hn.ne').mp hleft
    exact hne (SemidirectProduct.ext hlx hrx)

end SemidirectProductTorsionFree

section HNNExtensionTorsionFree

/-- Any HNN extension `HNNExtension G A B φ` of a torsion-free group `G` is torsion-free. -/
theorem HNNExtension.isMulTorsionFree {G : Type*} [Group G] [IsMulTorsionFree G]
    {A B : Subgroup G} {φ : A ≃* B} : IsMulTorsionFree (HNNExtension G A B φ) := by
  let f : A →* G := A.subtype
  let g : A →* G := B.subtype.comp φ.toMonoidHom
  have hf : Function.Injective f := A.subtype_injective
  have hg : Function.Injective g := B.subtype_injective.comp φ.injective
  let 𝔸 := GraphOfGroups.loop f g hf hg
  have : ∀ v : (SerreGraph.rose Unit).V, IsMulTorsionFree (𝔸.vertexGroup v) := fun _ ↦ ‹_›
  have hpi : IsMulTorsionFree (GraphOfGroups.π₁Tree 𝔸 (SerreGraph.roseTree Unit).darts) :=
    GraphOfGroups.π₁Tree.isMulTorsionFree_of_vertexGroup (𝔸 := 𝔸) (SerreGraph.roseTree Unit)
  have hpi_empty : IsMulTorsionFree (GraphOfGroups.π₁Tree 𝔸 ∅) := by
    rwa [SerreGraph.roseTree_darts] at hpi
  let eLoop := GraphOfGroups.π₁Tree.equivHNNExtension f g hf hg
  have hloop :
      IsMulTorsionFree (HNNExtension G f.range g.range (GraphOfGroups.loopEquiv f g hf hg)) :=
    eLoop.symm.injective.isMulTorsionFree eLoop.symm.toMonoidHom
  let toLoop : HNNExtension G A B φ →*
      HNNExtension G f.range g.range (GraphOfGroups.loopEquiv f g hf hg) :=
    HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
      have h1 := HNNExtension.equiv_eq_conj
        (φ := GraphOfGroups.loopEquiv f g hf hg) (MonoidHom.ofInjective hf a)
      have h2 :
          (GraphOfGroups.loopEquiv f g hf hg (MonoidHom.ofInjective hf a) : G) = (φ a : G) := by
        rw [GraphOfGroups.loopEquiv_ofInjective]; rfl
      have hf_eq : ((MonoidHom.ofInjective hf a : f.range) : G) = (a : G) := rfl
      rw [h2, hf_eq] at h1
      change HNNExtension.t * HNNExtension.of (a : G) = HNNExtension.of (φ a : G) * HNNExtension.t
      calc HNNExtension.t * HNNExtension.of (a : G)
          = HNNExtension.t * HNNExtension.of (a : G) * (HNNExtension.t⁻¹ * HNNExtension.t) := by
            rw [inv_mul_cancel, mul_one]
        _ = (HNNExtension.t * HNNExtension.of (a : G) * HNNExtension.t⁻¹) * HNNExtension.t := by
            simp only [mul_assoc]
        _ = HNNExtension.of (φ a : G) * HNNExtension.t := by
            rw [← h1]
  let ofLoop : HNNExtension G f.range g.range (GraphOfGroups.loopEquiv f g hf hg) →*
      HNNExtension G A B φ :=
    HNNExtension.lift HNNExtension.of HNNExtension.t fun x ↦ by
      obtain ⟨a, ha⟩ := (MonoidHom.ofInjective hf).surjective x
      subst ha
      have h1 : (GraphOfGroups.loopEquiv f g hf hg (MonoidHom.ofInjective hf a) : G) =
          (φ a : G) := by
        rw [GraphOfGroups.loopEquiv_ofInjective]; rfl
      have hx : ((MonoidHom.ofInjective hf a : f.range) : G) = (a : G) := rfl
      rw [h1, hx]
      have hc := HNNExtension.equiv_eq_conj (φ := φ) a
      calc HNNExtension.t * HNNExtension.of (a : G)
          = HNNExtension.t * HNNExtension.of (a : G) * (HNNExtension.t⁻¹ * HNNExtension.t) := by
            rw [inv_mul_cancel, mul_one]
        _ = (HNNExtension.t * HNNExtension.of (a : G) * HNNExtension.t⁻¹) * HNNExtension.t := by
            simp only [mul_assoc]
        _ = HNNExtension.of (φ a : G) * HNNExtension.t := by rw [← hc]
  have hcomp : ofLoop.comp toLoop = MonoidHom.id _ :=
    HNNExtension.hom_ext (by ext; simp [ofLoop, toLoop]) (by simp [ofLoop, toLoop])
  have hinj : Function.Injective toLoop :=
    Function.LeftInverse.injective (g := ofLoop) (DFunLike.congr_fun hcomp)
  exact hinj.isMulTorsionFree toLoop

end HNNExtensionTorsionFree

section AmalgamatedProductTorsionFree

universe u₀ u₁ u₂ u₃

/-- A two-vertex amalgamated free product `Monoid.PushoutI (segmentMaps f g hf hg)` of
torsion-free groups along injective maps `f` and `g` is torsion-free. -/
theorem Monoid.PushoutI.isMulTorsionFree_segment {A B : Type u₁} {C : Type u₂}
    [Group A] [Group B] [Group C] [IsMulTorsionFree A] [IsMulTorsionFree B]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    IsMulTorsionFree (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) := by
  obtain ⟨T⟩ :=
    SerreGraph.exists_spanningTree SerreGraph.segment SerreGraph.segment_isTree.connected
  have hT : T.darts.Nonempty := by
    rcases hp : SerreGraph.Path.darts SerreGraph.segment (T.path false true) with _ | ⟨e, _⟩
    · exact absurd (SerreGraph.Path.eq_of_darts_eq_nil SerreGraph.segment _ hp)
        Bool.false_ne_true
    · exact ⟨e, T.mem_of_mem_darts_path (a := false) (b := true)
        (by rw [hp]; exact List.mem_cons_self)⟩
  let 𝔸 := GraphOfGroups.segment f g hf hg
  have : ∀ v : SerreGraph.segment.V, IsMulTorsionFree (𝔸.vertexGroup v) := fun v ↦ by
    cases v <;> assumption
  have hpi : IsMulTorsionFree (GraphOfGroups.π₁Tree 𝔸 T.darts) :=
    GraphOfGroups.π₁Tree.isMulTorsionFree_of_vertexGroup T
  let e := GraphOfGroups.π₁Tree.equivPushoutI f g hf hg hT
  exact e.symm.injective.isMulTorsionFree e.symm.toMonoidHom

private def boolSpanFam (G₁ G₂ : Type u₁) : Bool → Type u₁ :=
  Bool.rec (motive := fun _ ↦ Type u₁) G₁ G₂

private instance instGroupBoolSpanFam {G₁ G₂ : Type u₁} [Group G₁] [Group G₂] (b : Bool) :
    Group (boolSpanFam G₁ G₂ b) :=
  Bool.rec (motive := fun b ↦ Group (boolSpanFam G₁ G₂ b)) ‹Group G₁› ‹Group G₂› b

private def boolSpanMap {H : Type u₂} {G₁ G₂ : Type u₁} [Group H] [Group G₁] [Group G₂]
    (f : H →* G₁) (g : H →* G₂) : ∀ b : Bool, H →* boolSpanFam G₁ G₂ b :=
  Bool.rec (motive := fun b ↦ H →* boolSpanFam G₁ G₂ b) f g

private lemma isMulTorsionFree_pushoutI_bool {A B : Type u₁} {C : Type u₂}
    [Group A] [Group B] [Group C] [IsMulTorsionFree A] [IsMulTorsionFree B]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    IsMulTorsionFree (Monoid.PushoutI (boolSpanMap f g)) := by
  let P₁ := Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)
  have hP₁ : IsMulTorsionFree P₁ := Monoid.PushoutI.isMulTorsionFree_segment f g hf hg
  let k : ∀ b : Bool, boolSpanFam A B b →* P₁ :=
    Bool.rec (motive := fun b ↦ boolSpanFam A B b →* P₁)
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true)
  have hk : ∀ b : Bool,
      (k b).comp (boolSpanMap f g b) =
        MonoidHom.comp (N := A)
          (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false) f
    | false => rfl
    | true => by
      ext c
      have h := (Monoid.PushoutI.of_apply_eq_base
        (GraphOfGroups.segmentMaps f g hf hg) true c).trans
        (Monoid.PushoutI.of_apply_eq_base
          (GraphOfGroups.segmentMaps f g hf hg) false c).symm
      rw [GraphOfGroups.segmentMaps_true, GraphOfGroups.segmentMaps_false] at h
      exact h
  let toP₁ : Monoid.PushoutI (boolSpanMap f g) →* P₁ :=
    Monoid.PushoutI.lift k
      (MonoidHom.comp (N := A)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false) f) hk
  let kInv : ∀ b : SerreGraph.segment.V,
      (GraphOfGroups.segment f g hf hg).vertexGroup b →* Monoid.PushoutI (boolSpanMap f g)
    | false => Monoid.PushoutI.of (G := boolSpanFam A B) (φ := boolSpanMap f g) false
    | true => Monoid.PushoutI.of (G := boolSpanFam A B) (φ := boolSpanMap f g) true
  have hkInv : ∀ b : SerreGraph.segment.V,
      (kInv b).comp (GraphOfGroups.segmentMaps f g hf hg b) =
        (Monoid.PushoutI.of (G := boolSpanFam A B) (φ := boolSpanMap f g) false).comp f
    | false => by
      ext c
      exact congrArg (Monoid.PushoutI.of (G := boolSpanFam A B) (φ := boolSpanMap f g) false)
        (DFunLike.congr_fun (GraphOfGroups.segmentMaps_false f g hf hg) c)
    | true => by
      ext c
      have h1 : kInv true (GraphOfGroups.segmentMaps f g hf hg true c) =
          Monoid.PushoutI.of (G := boolSpanFam A B) (φ := boolSpanMap f g) true (g c) :=
        congrArg (Monoid.PushoutI.of (G := boolSpanFam A B) (φ := boolSpanMap f g) true)
          (DFunLike.congr_fun (GraphOfGroups.segmentMaps_true f g hf hg) c)
      exact h1.trans ((Monoid.PushoutI.of_apply_eq_base (boolSpanMap f g) true c).trans
        (Monoid.PushoutI.of_apply_eq_base (boolSpanMap f g) false c).symm)
  let ofP₁ : P₁ →* Monoid.PushoutI (boolSpanMap f g) :=
    Monoid.PushoutI.lift kInv
      ((Monoid.PushoutI.of (G := boolSpanFam A B) (φ := boolSpanMap f g) false).comp f) hkInv
  have hcomp : ofP₁.comp toP₁ = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro b; cases b
    · ext x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      dsimp only [toP₁]
      rw [Monoid.PushoutI.lift_of]
      exact Monoid.PushoutI.lift_of kInv _ hkInv (i := (false : SerreGraph.segment.V)) x
    · ext x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      dsimp only [toP₁]
      rw [Monoid.PushoutI.lift_of]
      exact Monoid.PushoutI.lift_of kInv _ hkInv (i := (true : SerreGraph.segment.V)) x
  exact (Function.LeftInverse.injective (g := ofP₁) (DFunLike.congr_fun hcomp)).isMulTorsionFree
    toP₁

/-- The apex `G` of any universal pushout square of groups `(f₁, f₂, j₁, j₂)` with `G₁, G₂`
torsion-free and `f₁, f₂` injective is torsion-free. -/
theorem Group.IsPushoutSquare.isMulTorsionFree {H : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂}
    {G : Type u₃} [Group H] [Group G₁] [Group G₂] [Group G]
    [IsMulTorsionFree G₁] [IsMulTorsionFree G₂]
    {f₁ : H →* G₁} {f₂ : H →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hsq : Group.IsPushoutSquare.{max u₀ u₁ u₂ u₃} f₁ f₂ j₁ j₂) : IsMulTorsionFree G := by
  let e₁ : G₁ ≃* ULift.{max u₀ u₂ u₃} G₁ := MulEquiv.ulift.symm
  let e₂ : G₂ ≃* ULift.{max u₀ u₁ u₃} G₂ := MulEquiv.ulift.symm
  let f₁' : H →* ULift.{max u₀ u₂ u₃} G₁ := e₁.toMonoidHom.comp f₁
  let f₂' : H →* ULift.{max u₀ u₁ u₃} G₂ := e₂.toMonoidHom.comp f₂
  have hf₁' : Function.Injective f₁' := e₁.injective.comp hf₁
  have hf₂' : Function.Injective f₂' := e₂.injective.comp hf₂
  have : IsMulTorsionFree (ULift.{max u₀ u₂ u₃} G₁) :=
    e₁.symm.injective.isMulTorsionFree e₁.symm.toMonoidHom
  have : IsMulTorsionFree (ULift.{max u₀ u₁ u₃} G₂) :=
    e₂.symm.injective.isMulTorsionFree e₂.symm.toMonoidHom
  let P := Monoid.PushoutI (boolSpanMap f₁' f₂')
  have hP : IsMulTorsionFree P := isMulTorsionFree_pushoutI_bool f₁' f₂' hf₁' hf₂'
  let p₁ : ULift.{max u₀ u₂ u₃} G₁ →* P :=
    Monoid.PushoutI.of (G := boolSpanFam _ _) (φ := boolSpanMap f₁' f₂') false
  let p₂ : ULift.{max u₀ u₁ u₃} G₂ →* P :=
    Monoid.PushoutI.of (G := boolSpanFam _ _) (φ := boolSpanMap f₁' f₂') true
  have hsqP : Group.IsPushoutSquare.{max u₀ u₁ u₂ u₃} f₁' f₂' p₁ p₂ :=
    Group.isPushoutSquare_pushoutI.{max u₀ u₁ u₂ u₃} (boolSpanMap f₁' f₂')
  let j₁' : ULift.{max u₀ u₂ u₃} G₁ →* G := j₁.comp e₁.symm.toMonoidHom
  let j₂' : ULift.{max u₀ u₁ u₃} G₂ →* G := j₂.comp e₂.symm.toMonoidHom
  have hsq' : Group.IsPushoutSquare.{max u₀ u₁ u₂ u₃} f₁' f₂' j₁' j₂' :=
    hsq.of_mulEquiv (e₀ := MulEquiv.refl H) (e₁ := e₁) (e₂ := e₂) (e := MulEquiv.refl G)
      rfl rfl (by ext; simp [j₁', e₁]) (by ext; simp [j₂', e₂])
  let toP : G →* P := hsq'.desc p₁ p₂ hsqP.isCommutingSquare
  let eG : G ≃* ULift.{max u₀ u₁ u₂} G := MulEquiv.ulift.symm
  let ofP : P →* ULift.{max u₀ u₁ u₂} G :=
    hsqP.desc (eG.toMonoidHom.comp j₁') (eG.toMonoidHom.comp j₂')
      (hsq'.isCommutingSquare.comp eG.toMonoidHom)
  have hcompLift : eG.toMonoidHom.comp ((eG.symm.toMonoidHom.comp ofP).comp toP) =
      eG.toMonoidHom.comp (MonoidHom.id G) := by
    apply hsq'.hom_ext_target
    · ext x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
      rw [eG.apply_symm_apply, hsq'.desc_apply_left, hsqP.desc_apply_left]
      rfl
    · ext y
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
      rw [eG.apply_symm_apply, hsq'.desc_apply_right, hsqP.desc_apply_right]
      rfl
  have hcomp : (eG.symm.toMonoidHom.comp ofP).comp toP = MonoidHom.id G :=
    MonoidHom.ext fun x ↦ eG.injective (DFunLike.congr_fun hcompLift x)
  have hinj : Function.Injective toP :=
    Function.LeftInverse.injective (g := eG.symm.toMonoidHom.comp ofP) (DFunLike.congr_fun hcomp)
  exact hinj.isMulTorsionFree toP

/-- The free product `G₁ ∗ G₂` of two torsion-free groups is torsion-free. -/
theorem Monoid.Coprod.isMulTorsionFree {G₁ : Type u₁} {G₂ : Type u₂} [Group G₁] [Group G₂]
    [IsMulTorsionFree G₁] [IsMulTorsionFree G₂] :
    IsMulTorsionFree (G₁ ∗ G₂) := by
  let f₁ : PUnit.{u₁ + 1} →* G₁ := 1
  let f₂ : PUnit.{u₁ + 1} →* G₂ := 1
  have hf₁ : Function.Injective f₁ := fun ⟨⟩ ⟨⟩ _ ↦ rfl
  have hf₂ : Function.Injective f₂ := fun ⟨⟩ ⟨⟩ _ ↦ rfl
  have hrel : Group.amalgamationRel f₁ f₂ = ⊥ := by
    rw [Group.amalgamationRel_def, Subgroup.normalClosure_eq_bot_iff]
    rintro _ ⟨⟨⟩, rfl⟩
    simp [f₁, f₂]
  let q := QuotientGroup.mk' (Group.amalgamationRel f₁ f₂)
  have hq_inj : Function.Injective q := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hrel]
  have hsq : Group.IsPushoutSquare.{max u₁ u₂} f₁ f₂
      (q.comp Monoid.Coprod.inl) (q.comp Monoid.Coprod.inr) :=
    Group.isPushoutSquare_quotient_amalgamationRel f₁ f₂
  have hquot : IsMulTorsionFree ((G₁ ∗ G₂) ⧸ Group.amalgamationRel f₁ f₂) :=
    Group.IsPushoutSquare.isMulTorsionFree hf₁ hf₂ hsq
  exact hq_inj.isMulTorsionFree q

end AmalgamatedProductTorsionFree

section TorsionFreeWitnesses

/-- Positive nontrivial witness: the free product `Multiplicative ℤ ∗ Multiplicative ℤ` is
nontrivial, non-abelian, and torsion-free. -/
theorem Monoid.Coprod.exists_nontrivial_torsionFree_freeProduct :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      IsMulTorsionFree G ∧ ∃ a b : G, a * b ≠ b * a := by
  let a : Multiplicative ℤ ∗ Multiplicative ℤ := Monoid.Coprod.inl (Multiplicative.ofAdd 1)
  let b : Multiplicative ℤ ∗ Multiplicative ℤ := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  have hne : a * b ≠ b * a := fun h ↦ by
    let φ : Multiplicative ℤ ∗ Multiplicative ℤ →* Equiv.Perm (Fin 3) :=
      Monoid.Coprod.lift
        (zpowersHom _ (Equiv.swap (0 : Fin 3) 1))
        (zpowersHom _ (Equiv.swap (1 : Fin 3) 2))
    have h0 := congrArg (fun g ↦ (φ g) (0 : Fin 3)) h
    simp only [φ, a, b, map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
      zpowersHom_apply, toAdd_ofAdd, zpow_one, Equiv.Perm.mul_apply] at h0
    exact absurd h0 (by decide)
  exact ⟨Multiplicative ℤ ∗ Multiplicative ℤ, inferInstance, ⟨⟨a * b, b * a, hne⟩⟩,
    Monoid.Coprod.isMulTorsionFree, a, b, hne⟩

/-- Sharpness counterexample: dropping injectivity of a boundary map in a universal pushout square
of torsion-free groups can produce torsion (`f₁(n) = 2n` into `ℤ` and `f₂ = 1` into `PUnit`
gives pushout apex `ℤ/2ℤ`, which has 2-torsion). -/
theorem Group.IsPushoutSquare.exists_torsion_nonInjective_pushout :
    ∃ (H G₁ G₂ G : Type) (_ : Group H) (_ : Group G₁) (_ : Group G₂) (_ : Group G)
      (_ : IsMulTorsionFree G₁) (_ : IsMulTorsionFree G₂)
      (f₁ : H →* G₁) (f₂ : H →* G₂) (j₁ : G₁ →* G) (j₂ : G₂ →* G),
      Group.IsPushoutSquare.{0} f₁ f₂ j₁ j₂ ∧ ¬ IsMulTorsionFree G := by
  let H : Type := Multiplicative ℤ
  let G₁ : Type := Multiplicative ℤ
  let G₂ : Type := PUnit
  let G : Type := Multiplicative (ZMod 2)
  let f₁ : H →* G₁ :=
    { toFun := fun n ↦ Multiplicative.ofAdd (2 * Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by
        dsimp only [H, G₁]
        simp only [toAdd_mul, toAdd_ofAdd, mul_add]) }
  let f₂ : H →* G₂ := 1
  let j₁ : G₁ →* G :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod 2)
      map_one' := by simp
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by
        dsimp only [G₁, G]
        simp only [toAdd_mul, toAdd_ofAdd, Int.cast_add]) }
  let j₂ : G₂ →* G := 1
  have hsq : Group.IsPushoutSquare.{0} f₁ f₂ j₁ j₂ := by
    rw [Group.isPushoutSquare_iff, MonoidHom.isCommutingSquare_iff]
    refine ⟨?_, fun {K} _ k₁ k₂ hcomm ↦ ?_⟩
    · apply MonoidHom.ext; intro n
      change Multiplicative.ofAdd ((2 * Multiplicative.toAdd n : ℤ) : ZMod 2) = 1
      rw [show ((2 * Multiplicative.toAdd n : ℤ) : ZMod 2) = 0 by
        rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]]
      rfl
    · have hk2 : k₁.comp f₁ = 1 := by
        simpa [f₂] using hcomm.w
      have hsq1 : k₁ (Multiplicative.ofAdd 1) ^ 2 = 1 := by
        have h := DFunLike.congr_fun hk2 (Multiplicative.ofAdd 1)
        have h2 : f₁ (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 ^ 2 :=
          Multiplicative.toAdd.injective (by
            rw [toAdd_pow, toAdd_ofAdd]
            change 2 * (1 : ℤ) = 2 • (1 : ℤ)
            decide)
        change k₁ (f₁ (Multiplicative.ofAdd 1)) = 1 at h
        rwa [h2, map_pow] at h
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦
        match h : z.val with
        | 0 => .inl (ZMod.val_injective 2 h)
        | 1 => .inr (ZMod.val_injective 2 h)
        | _ + 2 => absurd h (by have := z.val_lt; omega)
      have h10 : ((1 : ZMod 2) = 0) = False := eq_false (by decide)
      let g : G →* K :=
        { toFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else k₁ (Multiplicative.ofAdd 1)
          map_one' := by simp
          map_mul' := fun x y ↦ by
            change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then 1
                else k₁ (Multiplicative.ofAdd 1)) =
              (if Multiplicative.toAdd x = 0 then 1 else k₁ (Multiplicative.ofAdd 1)) *
              (if Multiplicative.toAdd y = 0 then 1 else k₁ (Multiplicative.ofAdd 1))
            rcases hz (Multiplicative.toAdd x) with hx | hx <;>
              rcases hz (Multiplicative.toAdd y) with hy | hy <;>
              rw [hx, hy]
            · rw [add_zero]; simp only [ite_true, mul_one]
            · rw [zero_add]; simp only [h10, ite_false, ite_true, one_mul]
            · rw [add_zero]; simp only [h10, ite_false, ite_true, mul_one]
            · rw [show (1 : ZMod 2) + 1 = 0 by decide]
              simp only [h10, ite_true, ite_false]
              rw [← sq, hsq1] }
      have hg1 : g.comp j₁ = k₁ := by
        apply MonoidHom.ext_mint
        change (if ((1 : ℤ) : ZMod 2) = 0 then 1 else k₁ (Multiplicative.ofAdd 1)) =
          k₁ (Multiplicative.ofAdd 1)
        rw [show ((1 : ℤ) : ZMod 2) = 1 from Int.cast_one]
        simp only [h10, ite_false]
      have hg2 : g.comp j₂ = k₂ := by
        ext ⟨⟩
        exact (map_one (g.comp j₂)).trans (map_one k₂).symm
      refine ⟨g, ⟨hg1, hg2⟩, fun Ψ ⟨hΨ1, _⟩ ↦ ?_⟩
      apply MonoidHom.ext; intro x
      have hx : ∃ z : ℤ, (z : ZMod 2) = Multiplicative.toAdd x :=
        ⟨((Multiplicative.toAdd x).val : ℤ), by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
      obtain ⟨z, hz⟩ := hx
      have hxz : x = j₁ (Multiplicative.ofAdd z) := Multiplicative.toAdd.injective hz.symm
      rw [hxz]
      exact DFunLike.congr_fun (hΨ1.trans hg1.symm) _
  refine ⟨H, G₁, G₂, G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f₁, f₂, j₁, j₂, hsq, fun htf ↦ ?_⟩
  let x : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hx2 : x ^ 2 = 1 := Multiplicative.toAdd.injective (by
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; decide)
  have : IsMulTorsionFree G := htf
  have hx1 : x = 1 := (pow_eq_one_iff_left (a := x) (by decide : 2 ≠ 0)).mp hx2
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hx1)

end TorsionFreeWitnesses
