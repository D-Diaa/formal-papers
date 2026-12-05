module

public import PaperLib.AlgebraicGeometry.Stack.GroupoidTwoFiber
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Inertia of Quotient Groupoids, Parabolic Correspondences, and Involutive Homotopy Fixed Points

Structural decompositions for action groupoids $[X/G]$, their inertia groupoids, abelian versus
non-abelian conjugation loop spaces, double-coset and parabolic correspondences on weak 2-fibers of
classifying groupoids, and homotopy fixed points of group involutions $(\mathsf{B}G)^\theta$.

## Main declarations

- **Action groupoid decomposition**: `actionGrpdAutEquivStabilizer`, `sigmaSingleObjHom`,
  `sigmaStabilizerToActionGrpd`, `actionOrbitRep`, `actionGrpdToSigmaStabilizer`,
  `actionGrpdSigmaUnitIso`, `actionGrpdSigmaCounitIso`, `actionGrpdEquivSigmaStabilizer`,
  `zigzag_iff_nonempty_iso`, `connectedComponentsEquivIsoQuot`.
- **Inertia of quotient groupoids**: `StabilizerPair`, `StabilizerPair.instMulAction`,
  `StabilizerPair.equivSubtype`, `actionGrpdStabilizerEquivInertia`, `stabilizerToConjGrpd`,
  `stabilizerToActionGrpd`, `actionGrpdToStabilizer`,
  `actionGrpdToStabilizer_comp_stabilizerToActionGrpd`,
  `actionGrpdStabilizerEquivInertia_comp_forget`, `actionGrpdToStabilizer_comp_equivInertia`,
  `nontrivial_stabilizerPair_perm_fin3`.
- **Abelian loop space & non-abelian obstruction**: `conjActionGrpdEquivProd`,
  `forall_eq_of_iso_conjActionGrpd_iff_comm`, `conjOrbitQuotient_mul_comm`,
  `forall_eq_of_iso_conjActionGrpd_int`, `exists_iso_ne_conjActionGrpd_perm_fin3`,
  `not_forall_eq_of_iso_conjActionGrpd_perm_fin3`.
- **Double-coset & parabolic loop correspondence**: `orbitQuotientHomogeneousEquivDoubleCoset`,
  `classifyingTwoFiberConnectedComponentsEquivDoubleCoset`,
  `classifyingTwoFiberIsoClassesEquivDoubleCoset`,
  `classifyingGrpdMap_comp_classifyingToConjGrpd`, `parabolicLoopIdentitySection_comm`.
- **Involutive homotopy fixed points**: `InvolutionCocycle`, `InvolutionCocycle.instMulAction`,
  `InvolutionCocycle.equivSubtype`, `TwistedInvolutionGrpd`, `twistedFixedSubgroup`,
  `twistedFixedSubgroup_eq_stabilizer`, `twistedInvolutionAutEquiv`, `sigmaSingleObjCongr`,
  `twistedInvolutionGrpdEquivSigma`, `zmod2IdAut`,
  `nontrivial_orbitQuotient_involutionCocycle_zmod2`, `intInvAut`, `intInvAut_ne_refl`,
  `intInvCocycle`, `twistedFixedSubgroup_intInvAut_one`, `iso_intInvAut_zero_two`,
  `not_iso_intInvAut_zero_one`.
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry

open CategoryTheory
open PaperLib.AlgebraicGeometry

/-! ### 1. Connected-Component Decomposition of General Action Groupoids -/

section ActionGrpdDecomp

variable {G : Type u} [Group G] {X : Type u} [MulAction G X]

/-- Transported morphism in `Σ k, SingleObj (S k)` from an index equality `h : i = j` and `g : S j`.
-/
def sigmaSingleObjHom {I : Type u} {S : I → Subgroup G} {i j : I} (h : i = j) (g : S j) :
    (⟨i, SingleObj.star (S i)⟩ : Σ k, SingleObj (S k)) ⟶ ⟨j, SingleObj.star (S j)⟩ := by
  subst h; exact CategoryTheory.Sigma.SigmaHom.mk (g : SingleObj.star (S i) ⟶ SingleObj.star (S i))

/-- Definitional unfolding of `AlgebraicGeometry.sigmaSingleObjHom` at `rfl`. -/
lemma sigmaSingleObjHom_def {I : Type u} {S : I → Subgroup G} {i : I} (g : S i) :
    sigmaSingleObjHom (S := S) (rfl : i = i) g =
      CategoryTheory.Sigma.SigmaHom.mk (g : SingleObj.star (S i) ⟶ SingleObj.star (S i)) := rfl

@[simp, grind =] lemma sigmaSingleObjHom_rfl {I : Type u} {S : I → Subgroup G} {i : I} (g : S i) :
    sigmaSingleObjHom (S := S) (rfl : i = i) g =
      CategoryTheory.Sigma.SigmaHom.mk (g : SingleObj.star (S i) ⟶ SingleObj.star (S i)) := rfl

/-- Two `sigmaSingleObjHom` arrows coincide when their underlying group elements agree. -/
lemma sigmaSingleObjHom_eq {I : Type u} {S : I → Subgroup G} {i j : I}
    (h₁ h₂ : i = j) {g₁ g₂ : S j} (hg : (g₁ : G) = (g₂ : G)) :
    sigmaSingleObjHom (S := S) h₁ g₁ = sigmaSingleObjHom (S := S) h₂ g₂ := by
  subst h₁; congr 1; exact Subtype.ext hg

/-- Composition rule for `sigmaSingleObjHom` (reverse-order multiplication matching `SingleObj`). -/
lemma sigmaSingleObjHom_comp {I : Type u} {S : I → Subgroup G} {i j k : I}
    (h₁ : i = j) (h₂ : j = k) (g₁ : S j) (g₂ : S k) (g₃ : S k)
    (hg : (g₃ : G) = (g₂ : G) * (g₁ : G)) :
    sigmaSingleObjHom (S := S) h₁ g₁ ≫ sigmaSingleObjHom (S := S) h₂ g₂ =
      sigmaSingleObjHom (S := S) (h₁.trans h₂) g₃ := by
  subst h₁; subst h₂
  exact congrArg (fun a : S i ↦ @CategoryTheory.Sigma.SigmaHom.mk I (fun m ↦ SingleObj (S m))
    _ i (SingleObj.star (S i)) (SingleObj.star (S i)) a) (Subtype.ext hg.symm : g₂ * g₁ = g₃)

/-- Canonical multiplicative isomorphism `Aut x ≃* MulAction.stabilizer G x.obj` identifying
automorphisms of `x` in `ActionGrpd G X` with the stabilizer subgroup of `x.obj`. -/
def actionGrpdAutEquivStabilizer (x : ActionGrpd G X) :
    Aut x ≃* MulAction.stabilizer G x.obj where
  toFun e := ⟨e.asIso.hom.1, e.asIso.hom.2⟩
  invFun g := .of
    { hom := ⟨g.1, g.2⟩, inv := ⟨g.1⁻¹, by rw [inv_smul_eq_iff, g.2]⟩
      hom_inv_id := ActionGrpd.hom_ext (inv_mul_cancel g.1)
      inv_hom_id := ActionGrpd.hom_ext (mul_inv_cancel g.1) }
  left_inv _ := by ext; exact rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `AlgebraicGeometry.actionGrpdAutEquivStabilizer`. -/
lemma actionGrpdAutEquivStabilizer_def (x : ActionGrpd G X) (e : Aut x) :
    (actionGrpdAutEquivStabilizer x e : G) = e.asIso.hom.1 := rfl

@[simp, grind =] lemma actionGrpdAutEquivStabilizer_apply_coe (x : ActionGrpd G X) (e : Aut x) :
    (actionGrpdAutEquivStabilizer x e : G) = e.asIso.hom.1 := rfl

@[simp, grind =] lemma actionGrpdAutEquivStabilizer_symm_hom_val (x : ActionGrpd G X)
    (g : MulAction.stabilizer G x.obj) :
    ((actionGrpdAutEquivStabilizer x).symm g).asIso.hom.1 = (g : G) := rfl

@[simp, grind =] lemma actionGrpdAutEquivStabilizer_symm_inv_val (x : ActionGrpd G X)
    (g : MulAction.stabilizer G x.obj) :
    ((actionGrpdAutEquivStabilizer x).symm g).asIso.inv.1 = (g : G)⁻¹ := rfl

variable (G X)

/-- Inclusion functor from the disjoint union of stabilizer classifying groupoids into `[X/G]`,
sending the star in orbit component `τ` to `⟨τ.out⟩`. -/
noncomputable def sigmaStabilizerToActionGrpd :
    (Σ τ : MulAction.orbitRel.Quotient G X,
      SingleObj (MulAction.stabilizer G (Quotient.out τ))) ⥤ ActionGrpd G X :=
  CategoryTheory.Sigma.desc fun τ ↦
    { obj := fun _ ↦ ⟨Quotient.out τ⟩
      map := fun g ↦ let g' : MulAction.stabilizer G (Quotient.out τ) := g; ⟨(g' : G), g'.2⟩
      map_id := fun _ ↦ ActionGrpd.hom_ext rfl
      map_comp := fun _ _ ↦ ActionGrpd.hom_ext rfl }

/-- Definitional object unfolding of `AlgebraicGeometry.sigmaStabilizerToActionGrpd`. -/
lemma sigmaStabilizerToActionGrpd_def (τ : MulAction.orbitRel.Quotient G X)
    (s : SingleObj (MulAction.stabilizer G (Quotient.out τ))) :
    (sigmaStabilizerToActionGrpd G X).obj ⟨τ, s⟩ = ⟨Quotient.out τ⟩ := rfl

@[simp, grind =] lemma sigmaStabilizerToActionGrpd_obj (τ : MulAction.orbitRel.Quotient G X)
    (s : SingleObj (MulAction.stabilizer G (Quotient.out τ))) :
    (sigmaStabilizerToActionGrpd G X).obj ⟨τ, s⟩ = ⟨Quotient.out τ⟩ := rfl

@[simp, grind =] lemma sigmaStabilizerToActionGrpd_map_val {τ : MulAction.orbitRel.Quotient G X}
    {s₁ s₂ : SingleObj (MulAction.stabilizer G (Quotient.out τ))} (g : s₁ ⟶ s₂) :
    ((sigmaStabilizerToActionGrpd G X).map (CategoryTheory.Sigma.SigmaHom.mk g)).1 =
      (g : MulAction.stabilizer G (Quotient.out τ)).1 := rfl

private lemma sigmaStabilizerToActionGrpd_map_sigmaSingleObjHom
    {τ₁ τ₂ : MulAction.orbitRel.Quotient G X} (h : τ₁ = τ₂)
    (g : MulAction.stabilizer G (Quotient.out τ₂)) :
    ((sigmaStabilizerToActionGrpd G X).map
      (sigmaSingleObjHom (S := fun τ ↦ MulAction.stabilizer G (Quotient.out τ)) h g)).1 =
      (g : G) := by subst h; rfl

/-- Chosen group element transporting `x : X` to its orbit representative `(Quotient.mk'' x).out`.
-/
noncomputable def actionOrbitRep (x : X) : G :=
  Classical.choose (show ∃ g : G,
    g • x = Quotient.out (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) from
      Quotient.exact (Quotient.out_eq' (Quotient.mk'' x : MulAction.orbitRel.Quotient G X)))

/-- Specification of `AlgebraicGeometry.actionOrbitRep`: `actionOrbitRep G X x • x` equals
`(Quotient.mk'' x).out`. -/
lemma actionOrbitRep_smul (x : X) :
    actionOrbitRep G X x • x =
      Quotient.out (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) :=
  Classical.choose_spec (show ∃ g : G,
    g • x = Quotient.out (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) from
      Quotient.exact (Quotient.out_eq' (Quotient.mk'' x : MulAction.orbitRel.Quotient G X)))

/-- Forward functor of `actionGrpdEquivSigmaStabilizer`, conjugating morphisms by `actionOrbitRep`.
-/
noncomputable def actionGrpdToSigmaStabilizer :
    ActionGrpd G X ⥤
      Σ τ : MulAction.orbitRel.Quotient G X,
        SingleObj (MulAction.stabilizer G (Quotient.out τ)) where
  obj x := ⟨Quotient.mk'' x.obj, SingleObj.star _⟩
  map {x y} f :=
    let h : (Quotient.mk'' x.obj : MulAction.orbitRel.Quotient G X) = Quotient.mk'' y.obj :=
      Quotient.sound ⟨f.1⁻¹, by rw [inv_smul_eq_iff, f.2]⟩
    sigmaSingleObjHom (S := fun τ ↦ MulAction.stabilizer G (Quotient.out τ)) h
      ⟨actionOrbitRep G X y.obj * f.1 * (actionOrbitRep G X x.obj)⁻¹, by
        change (actionOrbitRep G X y.obj * f.1 * (actionOrbitRep G X x.obj)⁻¹) •
          Quotient.out (Quotient.mk'' y.obj : MulAction.orbitRel.Quotient G X) = _
        rw [← h, ← actionOrbitRep_smul G X x.obj, mul_smul, mul_smul, inv_smul_smul, f.2,
          actionOrbitRep_smul G X y.obj, actionOrbitRep_smul G X x.obj, h]⟩
  map_id x := (sigmaSingleObjHom_eq (S := fun τ ↦ MulAction.stabilizer G (Quotient.out τ))
    _ rfl (g₂ := 1) (by
      change actionOrbitRep G X x.obj * 1 * (actionOrbitRep G X x.obj)⁻¹ = 1; simp)).trans rfl
  map_comp {x y z} f k := (sigmaSingleObjHom_comp
    (S := fun τ ↦ MulAction.stabilizer G (Quotient.out τ)) _ _ _ _ _ (by
      change actionOrbitRep G X z.obj * (k.1 * f.1) * (actionOrbitRep G X x.obj)⁻¹ =
        (actionOrbitRep G X z.obj * k.1 * (actionOrbitRep G X y.obj)⁻¹) *
          (actionOrbitRep G X y.obj * f.1 * (actionOrbitRep G X x.obj)⁻¹)
      simp [mul_assoc])).symm

@[simp, grind =] lemma actionGrpdToSigmaStabilizer_obj (x : ActionGrpd G X) :
    (actionGrpdToSigmaStabilizer G X).obj x = ⟨Quotient.mk'' x.obj, SingleObj.star _⟩ := rfl

/-- Unit natural isomorphism `𝟭 (ActionGrpd G X) ≅ actionGrpdToSigmaStabilizer ⋙
sigmaStabilizerToActionGrpd` sending `x` to `actionOrbitRep G X x.obj`. -/
noncomputable def actionGrpdSigmaUnitIso :
    𝟭 (ActionGrpd G X) ≅
      actionGrpdToSigmaStabilizer G X ⋙ sigmaStabilizerToActionGrpd G X :=
  NatIso.ofComponents
    (fun x ↦
      { hom := ⟨actionOrbitRep G X x.obj, actionOrbitRep_smul G X x.obj⟩
        inv := ⟨(actionOrbitRep G X x.obj)⁻¹, by
          change (actionOrbitRep G X x.obj)⁻¹ •
            Quotient.out (Quotient.mk'' x.obj : MulAction.orbitRel.Quotient G X) = x.obj
          rw [inv_smul_eq_iff, actionOrbitRep_smul]⟩
        hom_inv_id := ActionGrpd.hom_ext (inv_mul_cancel _)
        inv_hom_id := ActionGrpd.hom_ext (mul_inv_cancel _) })
    (fun {x y} f ↦ ActionGrpd.hom_ext <| by
      simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        ActionGrpd.comp_val]
      rw [show ((sigmaStabilizerToActionGrpd G X).map
            ((actionGrpdToSigmaStabilizer G X).map f)).1 =
          actionOrbitRep G X y.obj * f.1 * (actionOrbitRep G X x.obj)⁻¹ from
        sigmaStabilizerToActionGrpd_map_sigmaSingleObjHom G X _ _]
      simp [mul_assoc])

/-- Counit natural isomorphism `sigmaStabilizerToActionGrpd ⋙ actionGrpdToSigmaStabilizer ≅ 𝟭`.
-/
noncomputable def actionGrpdSigmaCounitIso :
    sigmaStabilizerToActionGrpd G X ⋙ actionGrpdToSigmaStabilizer G X ≅
      𝟭 (Σ τ : MulAction.orbitRel.Quotient G X,
        SingleObj (MulAction.stabilizer G (Quotient.out τ))) :=
  let S := fun σ : MulAction.orbitRel.Quotient G X ↦ MulAction.stabilizer G (Quotient.out σ)
  let app : ∀ x : Σ τ, SingleObj (S τ),
      (sigmaStabilizerToActionGrpd G X ⋙ actionGrpdToSigmaStabilizer G X).obj x ≅ x :=
    fun x ↦
      have hτ : (Quotient.mk'' (Quotient.out x.1) : MulAction.orbitRel.Quotient G X) = x.1 :=
        Quotient.out_eq' x.1
      have hrep : actionOrbitRep G X (Quotient.out x.1) • Quotient.out x.1 = Quotient.out x.1 := by
        simpa [hτ] using actionOrbitRep_smul G X (Quotient.out x.1)
      let g : S x.1 := ⟨actionOrbitRep G X (Quotient.out x.1), hrep⟩
      let g' : S (Quotient.mk'' (Quotient.out x.1)) :=
        ⟨actionOrbitRep G X (Quotient.out x.1),
          MulAction.mem_stabilizer_iff.mpr (by rw [hτ]; exact hrep)⟩
      { hom := sigmaSingleObjHom (S := S) hτ g⁻¹
        inv := sigmaSingleObjHom (S := S) hτ.symm g'
        hom_inv_id := (sigmaSingleObjHom_comp (S := S) hτ hτ.symm g⁻¹ g' 1 <| by
          change (1 : G) =
            actionOrbitRep G X (Quotient.out x.1) * (actionOrbitRep G X (Quotient.out x.1))⁻¹
          exact (mul_inv_cancel _).symm).trans rfl
        inv_hom_id := (sigmaSingleObjHom_comp (S := S) hτ.symm hτ g' g⁻¹ 1 <| by
          change (1 : G) =
            (actionOrbitRep G X (Quotient.out x.1))⁻¹ * actionOrbitRep G X (Quotient.out x.1)
          exact (inv_mul_cancel _).symm).trans rfl }
  NatIso.ofComponents app (by
    rintro ⟨τ, _⟩ ⟨_, _⟩ ⟨g⟩; let g' : S τ := g
    have hτ : (Quotient.mk'' (Quotient.out τ) : MulAction.orbitRel.Quotient G X) = τ :=
      Quotient.out_eq' τ
    have hrep : actionOrbitRep G X (Quotient.out τ) • Quotient.out τ = Quotient.out τ := by
      simpa [hτ] using actionOrbitRep_smul G X (Quotient.out τ)
    let prod : S τ := ⟨(g' : G) * (actionOrbitRep G X (Quotient.out τ))⁻¹, by
      change ((g' : G) * (actionOrbitRep G X (Quotient.out τ))⁻¹) • Quotient.out τ = Quotient.out τ
      rw [mul_smul, inv_smul_eq_iff.mpr hrep.symm, g'.2]⟩
    have hLHS : (sigmaStabilizerToActionGrpd G X ⋙ actionGrpdToSigmaStabilizer G X).map
          (CategoryTheory.Sigma.SigmaHom.mk g) =
        sigmaSingleObjHom (S := S) rfl ⟨actionOrbitRep G X (Quotient.out τ) * (g' : G) *
            (actionOrbitRep G X (Quotient.out τ))⁻¹, by
          rw [MulAction.mem_stabilizer_iff, sigmaStabilizerToActionGrpd_obj, hτ, mul_smul,
            mul_smul, inv_smul_eq_iff.mpr hrep.symm, g'.2, hrep]⟩ := rfl
    rw [hLHS]; dsimp only [app, Functor.id_map]; rw [← sigmaSingleObjHom_rfl (S := S) g']
    refine (sigmaSingleObjHom_comp (S := S) rfl hτ _ _ prod ?_).trans
      (sigmaSingleObjHom_comp (S := S) hτ rfl _ g' prod rfl).symm
    change (g' : G) * (actionOrbitRep G X (Quotient.out τ))⁻¹ =
      (actionOrbitRep G X (Quotient.out τ))⁻¹ *
        (actionOrbitRep G X (Quotient.out τ) * (g' : G) * (actionOrbitRep G X (Quotient.out τ))⁻¹)
    simp [mul_assoc])

/-- Connected-component equivalence decomposing any action groupoid `[X/G]` into the disjoint
union of classifying groupoids of the stabilizer subgroups at orbit representatives:
`ActionGrpd G X ≌ Σ τ : X / G, SingleObj (Stab_G(τ.out))`. -/
noncomputable def actionGrpdEquivSigmaStabilizer :
    ActionGrpd G X ≌
      Σ τ : MulAction.orbitRel.Quotient G X,
        SingleObj (MulAction.stabilizer G (Quotient.out τ)) where
  functor := actionGrpdToSigmaStabilizer G X
  inverse := sigmaStabilizerToActionGrpd G X
  unitIso := actionGrpdSigmaUnitIso G X
  counitIso := actionGrpdSigmaCounitIso G X
  functor_unitIso_comp x := by
    let τ : MulAction.orbitRel.Quotient G X := Quotient.mk'' x.obj
    have hτ : (Quotient.mk'' (Quotient.out τ) : MulAction.orbitRel.Quotient G X) = τ :=
      Quotient.out_eq' τ
    let S := fun σ : MulAction.orbitRel.Quotient G X ↦ MulAction.stabilizer G (Quotient.out σ)
    change sigmaSingleObjHom (S := S) _ _ ≫ sigmaSingleObjHom (S := S) hτ _ =
      𝟙 (⟨τ, SingleObj.star _⟩ : Σ σ, SingleObj (S σ))
    refine (sigmaSingleObjHom_comp (S := S) _ hτ _ _ 1 ?_).trans rfl
    change (1 : G) = (actionOrbitRep G X (Quotient.out τ))⁻¹ *
      (actionOrbitRep G X (Quotient.out τ) * actionOrbitRep G X x.obj *
        (actionOrbitRep G X x.obj)⁻¹)
    simp [mul_assoc]

@[simp, grind =] lemma actionGrpdEquivSigmaStabilizer_functor_obj (x : ActionGrpd G X) :
    (actionGrpdEquivSigmaStabilizer G X).functor.obj x =
      ⟨Quotient.mk'' x.obj, SingleObj.star _⟩ := rfl

@[simp, grind =] lemma actionGrpdEquivSigmaStabilizer_inverse :
    (actionGrpdEquivSigmaStabilizer G X).inverse = sigmaStabilizerToActionGrpd G X := rfl

end ActionGrpdDecomp

/-- In any groupoid `C`, `Zigzag x y` holds if and only if `x` and `y` are isomorphic. -/
lemma zigzag_iff_nonempty_iso {C : Type u} [Groupoid.{v} C] {x y : C} :
    Zigzag x y ↔ Nonempty (x ≅ y) := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨Iso.refl x⟩
    | @tail b c _ hbc ih =>
      obtain ⟨e⟩ := ih; rcases hbc with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact ⟨e ≪≫ asIso f⟩
      · exact ⟨e ≪≫ (asIso f).symm⟩
  · rintro ⟨e⟩; exact Zigzag.of_hom e.hom

/-- For any groupoid `C`, `ConnectedComponents C` is canonically in bijection with isomorphism
classes `Quot (fun x y : C ↦ Nonempty (x ≅ y))`. -/
def connectedComponentsEquivIsoQuot (C : Type u) [Groupoid.{v} C] :
    ConnectedComponents C ≃ Quot (fun x y : C ↦ Nonempty (x ≅ y)) where
  toFun := Quotient.lift (Quot.mk _) fun _ _ h ↦ Quot.sound (zigzag_iff_nonempty_iso.mp h)
  invFun := Quot.lift (Quotient.mk (Zigzag.setoid C)) fun _ _ h ↦
    Quotient.sound (zigzag_iff_nonempty_iso.mpr h)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quot.inductionOn q fun _ ↦ rfl

@[simp, grind =] lemma connectedComponentsEquivIsoQuot_mk {C : Type u} [Groupoid.{v} C] (x : C) :
    connectedComponentsEquivIsoQuot C (Quotient.mk (Zigzag.setoid C) x) = Quot.mk _ x := rfl

@[simp, grind =] lemma connectedComponentsEquivIsoQuot_symm_mk {C : Type u} [Groupoid.{v} C]
    (x : C) :
    (connectedComponentsEquivIsoQuot C).symm (Quot.mk _ x) =
      Quotient.mk (Zigzag.setoid C) x := rfl

/-! ### 2. Inertia of Global Quotient Action Groupoids -/

/-- A stabilizer pair `(z, h) ∈ Z × G` satisfying `h • z = z`, modeling an object of
`{(z, h) ∈ Z × G | h • z = z}`. -/
@[ext]
structure StabilizerPair (G : Type u) [Group G] (Z : Type u) [MulAction G Z] : Type u where
  /-- The underlying point `z ∈ Z`. -/
  point : Z
  /-- The stabilizing group element `h ∈ G`. -/
  elem : G
  /-- The stabilization identity `h • z = z`. -/
  smul_eq : elem • point = point

namespace StabilizerPair
variable {G : Type u} [Group G] {Z : Type u} [MulAction G Z]
/-- Diagonal left `G`-action on `StabilizerPair G Z`: `g • (z, h) = (g • z, g h g⁻¹)`. -/
instance instMulAction : MulAction G (StabilizerPair G Z) where
  smul g p := ⟨g • p.point, g * p.elem * g⁻¹, by rw [mul_smul, mul_smul, inv_smul_smul, p.smul_eq]⟩
  one_smul p := StabilizerPair.ext (one_smul G p.point) (by change 1 * p.elem * 1⁻¹ = p.elem; simp)
  mul_smul g₁ g₂ p := StabilizerPair.ext (mul_smul g₁ g₂ p.point) (by
    change g₁ * g₂ * p.elem * (g₁ * g₂)⁻¹ = g₁ * (g₂ * p.elem * g₂⁻¹) * g₁⁻¹; simp [mul_assoc])

@[simp, grind =] lemma smul_point (g : G) (p : StabilizerPair G Z) :
    (g • p).point = g • p.point := rfl

@[simp, grind =] lemma smul_elem (g : G) (p : StabilizerPair G Z) :
    (g • p).elem = g * p.elem * g⁻¹ := rfl

variable (G Z) in
/-- Equivalence identifying `StabilizerPair G Z` with `{p : Z × G // p.2 • p.1 = p.1}`. -/
@[simps] def equivSubtype : StabilizerPair G Z ≃ {p : Z × G // p.2 • p.1 = p.1} where
  toFun p := ⟨(p.point, p.elem), p.smul_eq⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `StabilizerPair.equivSubtype`. -/
lemma equivSubtype_def (p : StabilizerPair G Z) :
    equivSubtype G Z p = ⟨(p.point, p.elem), p.smul_eq⟩ := rfl
end StabilizerPair

section QuotientInertia

variable (G : Type u) [Group G] (Z : Type u) [MulAction G Z]

/-- Equivalence of groupoids identifying `[{(z, h) ∈ Z × G | h • z = z} / G]` with the inertia
category `InertiaCat (ActionGrpd G Z)`. -/
def actionGrpdStabilizerEquivInertia :
    ActionGrpd G (StabilizerPair G Z) ≌ InertiaCat (ActionGrpd G Z) where
  functor :=
    { obj := fun x ↦ ⟨⟨x.obj.point⟩, (actionGrpdAutEquivStabilizer ⟨x.obj.point⟩).symm
        ⟨x.obj.elem, x.obj.smul_eq⟩⟩
      map := fun {x y} f ↦ ⟨⟨f.1, congrArg StabilizerPair.point f.2⟩, ActionGrpd.hom_ext <| by
        have he : f.1 * x.obj.elem * f.1⁻¹ = y.obj.elem := congrArg StabilizerPair.elem f.2
        change f.1 * x.obj.elem = y.obj.elem * f.1
        exact (eq_mul_inv_iff_mul_eq.mp he.symm).symm⟩
      map_id := fun _ ↦ InertiaCat.hom_ext (ActionGrpd.hom_ext rfl)
      map_comp := fun _ _ ↦ InertiaCat.hom_ext (ActionGrpd.hom_ext rfl) }
  inverse :=
    { obj := fun X ↦ ⟨⟨X.obj.obj, X.aut.asIso.hom.1, X.aut.asIso.hom.2⟩⟩
      map := fun {X Y} φ ↦ ⟨φ.hom.1, StabilizerPair.ext φ.hom.2 <| by
        have hc : φ.hom.1 * X.aut.asIso.hom.1 = Y.aut.asIso.hom.1 * φ.hom.1 :=
          congrArg Subtype.val φ.comm
        change φ.hom.1 * X.aut.asIso.hom.1 * φ.hom.1⁻¹ = Y.aut.asIso.hom.1
        rw [hc, mul_inv_cancel_right]⟩
      map_id := fun _ ↦ ActionGrpd.hom_ext rfl
      map_comp := fun _ _ ↦ ActionGrpd.hom_ext rfl }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) fun f ↦ ActionGrpd.hom_ext (by
    change 1 * f.1 = f.1 * 1; simp)
  counitIso := NatIso.ofComponents
    (fun X ↦ InertiaCat.isoMk (Iso.refl X.obj) (by
      change X.aut.asIso.hom ≫ 𝟙 X.obj = 𝟙 X.obj ≫ X.aut.asIso.hom; simp))
    fun φ ↦ InertiaCat.hom_ext (ActionGrpd.hom_ext (by change 1 * φ.hom.1 = φ.hom.1 * 1; simp))
  functor_unitIso_comp _ := InertiaCat.hom_ext (ActionGrpd.hom_ext (mul_one (1 : G)))

@[simp, grind =] lemma actionGrpdStabilizerEquivInertia_functor_obj_obj
    (x : ActionGrpd G (StabilizerPair G Z)) :
    ((actionGrpdStabilizerEquivInertia G Z).functor.obj x).obj = ⟨x.obj.point⟩ := rfl

@[simp, grind =] lemma actionGrpdStabilizerEquivInertia_functor_obj_aut
    (x : ActionGrpd G (StabilizerPair G Z)) :
    (((actionGrpdStabilizerEquivInertia G Z).functor.obj x).aut.asIso.hom).1 = x.obj.elem := rfl

@[simp, grind =] lemma actionGrpdStabilizerEquivInertia_inverse_obj_point
    (X : InertiaCat (ActionGrpd G Z)) :
    ((actionGrpdStabilizerEquivInertia G Z).inverse.obj X).obj.point = X.obj.obj := rfl

@[simp, grind =] lemma actionGrpdStabilizerEquivInertia_inverse_obj_elem
    (X : InertiaCat (ActionGrpd G Z)) :
    ((actionGrpdStabilizerEquivInertia G Z).inverse.obj X).obj.elem = X.aut.asIso.hom.1 := rfl

/-- Projection functor from stabilizer pairs to `[G/G]`, sending `(z, h) ↦ h`. -/
def stabilizerToConjGrpd : ActionGrpd G (StabilizerPair G Z) ⥤ ActionGrpd (ConjAct G) G where
  obj x := ⟨x.obj.elem⟩
  map f := ⟨ConjAct.toConjAct f.1, by
    rw [ConjAct.toConjAct_smul]; exact congrArg StabilizerPair.elem f.2⟩
  map_id _ := ActionGrpd.hom_ext ConjAct.toConjAct_one
  map_comp _ _ := ActionGrpd.hom_ext (ConjAct.toConjAct_mul _ _)

/-- Definitional unfolding of `AlgebraicGeometry.stabilizerToConjGrpd` on objects. -/
lemma stabilizerToConjGrpd_def (x : ActionGrpd G (StabilizerPair G Z)) :
    (stabilizerToConjGrpd G Z).obj x = ⟨x.obj.elem⟩ := rfl

@[simp, grind =] lemma stabilizerToConjGrpd_obj (x : ActionGrpd G (StabilizerPair G Z)) :
    ((stabilizerToConjGrpd G Z).obj x).obj = x.obj.elem := rfl

@[simp, grind =] lemma stabilizerToConjGrpd_map_val {x y : ActionGrpd G (StabilizerPair G Z)}
    (f : x ⟶ y) : ((stabilizerToConjGrpd G Z).map f).1 = ConjAct.toConjAct f.1 := rfl

/-- Forgetful functor from stabilizer pairs to `[Z/G]`, sending `(z, h) ↦ z`. -/
def stabilizerToActionGrpd : ActionGrpd G (StabilizerPair G Z) ⥤ ActionGrpd G Z where
  obj x := ⟨x.obj.point⟩
  map f := ⟨f.1, congrArg StabilizerPair.point f.2⟩
  map_id _ := ActionGrpd.hom_ext rfl
  map_comp _ _ := ActionGrpd.hom_ext rfl

/-- Definitional unfolding of `AlgebraicGeometry.stabilizerToActionGrpd` on objects. -/
lemma stabilizerToActionGrpd_def (x : ActionGrpd G (StabilizerPair G Z)) :
    (stabilizerToActionGrpd G Z).obj x = ⟨x.obj.point⟩ := rfl

@[simp, grind =] lemma stabilizerToActionGrpd_obj (x : ActionGrpd G (StabilizerPair G Z)) :
    ((stabilizerToActionGrpd G Z).obj x).obj = x.obj.point := rfl

@[simp, grind =] lemma stabilizerToActionGrpd_map_val {x y : ActionGrpd G (StabilizerPair G Z)}
    (f : x ⟶ y) : ((stabilizerToActionGrpd G Z).map f).1 = f.1 := rfl

/-- Constant-loop section functor `[Z/G] ⥤ [{(z, h) | h • z = z}/G]` sending `z ↦ (z, 1)`. -/
def actionGrpdToStabilizer : ActionGrpd G Z ⥤ ActionGrpd G (StabilizerPair G Z) where
  obj x := ⟨⟨x.obj, 1, one_smul G x.obj⟩⟩
  map f := ⟨f.1, StabilizerPair.ext f.2 (by simp)⟩
  map_id _ := ActionGrpd.hom_ext rfl
  map_comp _ _ := ActionGrpd.hom_ext rfl

/-- Definitional unfolding of `AlgebraicGeometry.actionGrpdToStabilizer` on objects. -/
lemma actionGrpdToStabilizer_def (x : ActionGrpd G Z) :
    (actionGrpdToStabilizer G Z).obj x = ⟨⟨x.obj, 1, one_smul G x.obj⟩⟩ := rfl

@[simp, grind =] lemma actionGrpdToStabilizer_obj_point (x : ActionGrpd G Z) :
    ((actionGrpdToStabilizer G Z).obj x).obj.point = x.obj := rfl

@[simp, grind =] lemma actionGrpdToStabilizer_obj_elem (x : ActionGrpd G Z) :
    ((actionGrpdToStabilizer G Z).obj x).obj.elem = 1 := rfl

@[simp, grind =] lemma actionGrpdToStabilizer_map_val {x y : ActionGrpd G Z} (f : x ⟶ y) :
    ((actionGrpdToStabilizer G Z).map f).1 = f.1 := rfl

/-- The constant-loop section is a strict section of `stabilizerToActionGrpd`. -/
@[simp, grind =] theorem actionGrpdToStabilizer_comp_stabilizerToActionGrpd :
    actionGrpdToStabilizer G Z ⋙ stabilizerToActionGrpd G Z = 𝟭 (ActionGrpd G Z) := rfl

/-- `actionGrpdStabilizerEquivInertia` intertwines `stabilizerToActionGrpd` with
`InertiaCat.forget`. -/
@[simp, grind =] theorem actionGrpdStabilizerEquivInertia_comp_forget :
    (actionGrpdStabilizerEquivInertia G Z).functor ⋙ InertiaCat.forget (ActionGrpd G Z) =
      stabilizerToActionGrpd G Z := rfl

/-- `actionGrpdStabilizerEquivInertia` intertwines `actionGrpdToStabilizer` with
`InertiaCat.idSection`. -/
theorem actionGrpdToStabilizer_comp_equivInertia :
    actionGrpdToStabilizer G Z ⋙ (actionGrpdStabilizerEquivInertia G Z).functor =
      InertiaCat.idSection (ActionGrpd G Z) := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
  · change ({ obj := x, aut := (actionGrpdAutEquivStabilizer x).symm 1 } :
      InertiaCat (ActionGrpd G Z)) = { obj := x, aut := 1 }
    exact congrArg (InertiaCat.mk x) (map_one (actionGrpdAutEquivStabilizer x).symm)
  · apply InertiaCat.hom_ext; apply ActionGrpd.hom_ext
    have hEq : ∀ {A B : InertiaCat (ActionGrpd G Z)} (p : A = B), (eqToHom p).hom.1 = 1 := by
      rintro A _ rfl; rfl
    simp only [Functor.comp_map, InertiaCat.comp_hom, ActionGrpd.comp_val, hEq, mul_one, one_mul]
    rfl

end QuotientInertia

/-- Nontriviality witness: `StabilizerPair (Equiv.Perm (Fin 3)) (Fin 3)` has distinct pairs
`(0, 1)` and `(0, swap 1 2)` stabilizing `0`, while `swap 0 1` fails to stabilize `0`. -/
theorem nontrivial_stabilizerPair_perm_fin3 :
    Nontrivial (StabilizerPair (Equiv.Perm (Fin 3)) (Fin 3)) ∧
      (Equiv.swap (0 : Fin 3) 1 • (0 : Fin 3) ≠ 0) := by
  refine ⟨⟨⟨0, 1, rfl⟩, ⟨0, Equiv.swap (1 : Fin 3) 2, by decide⟩, fun h ↦ ?_⟩, by decide⟩
  have h1 := congrFun (congrArg DFunLike.coe (congrArg StabilizerPair.elem h)) (1 : Fin 3)
  simp at h1

/-! ### 3. Abelian Loop Space Decomposition & Non-Abelian Obstruction -/

/-- For any commutative group `T`, the conjugation action groupoid `[T/T]` splits as the
product `Discrete T × SingleObj T` (`[T/T] ≃ T × BT`). -/
def conjActionGrpdEquivProd (T : Type u) [CommGroup T] :
    ActionGrpd (ConjAct T) T ≌ Discrete T × SingleObj T where
  functor :=
    { obj := fun x ↦ (Discrete.mk x.obj, SingleObj.star T)
      map := fun {x y} f ↦
        (Discrete.eqToHom (by
          have hf : ConjAct.ofConjAct f.1 * x.obj * (ConjAct.ofConjAct f.1)⁻¹ = y.obj :=
            (ConjAct.smul_def f.1 x.obj).symm.trans f.2
          simpa [mul_comm, mul_left_comm, mul_assoc] using hf), ConjAct.ofConjAct f.1)
      map_id := fun _ ↦ Prod.ext (Subsingleton.elim _ _) ConjAct.ofConjAct_one
      map_comp := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (ConjAct.ofConjAct_mul _ _) }
  inverse :=
    { obj := fun p ↦ ⟨p.1.as⟩
      map := fun {p q} f ↦ ⟨ConjAct.toConjAct f.2, by
        have hpq : p.1.as = q.1.as := Discrete.eq_of_hom f.1
        change ConjAct.toConjAct f.2 • p.1.as = q.1.as
        rw [ConjAct.toConjAct_smul, mul_comm (f.2 : T) p.1.as, mul_inv_cancel_right, hpq]⟩
      map_id := fun _ ↦ ActionGrpd.hom_ext ConjAct.toConjAct_one
      map_comp := fun _ _ ↦ ActionGrpd.hom_ext (ConjAct.toConjAct_mul _ _) }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) fun f ↦ ActionGrpd.hom_ext (by
    change 1 * f.1 = ConjAct.toConjAct (ConjAct.ofConjAct f.1) * 1; simp)
  counitIso := NatIso.ofComponents (fun p ↦ Iso.refl p) fun _ ↦ Prod.ext (Subsingleton.elim _ _)
    (by change (1 : T) * ConjAct.ofConjAct (ConjAct.toConjAct _) = _ * 1; simp)
  functor_unitIso_comp _ := Prod.ext (Subsingleton.elim _ _) (by
    change (1 : T) * ConjAct.ofConjAct (1 : ConjAct T) = 1; simp)

@[simp, grind =] lemma conjActionGrpdEquivProd_functor_obj (T : Type u) [CommGroup T]
    (x : ActionGrpd (ConjAct T) T) :
    (conjActionGrpdEquivProd T).functor.obj x = (Discrete.mk x.obj, SingleObj.star T) := rfl

@[simp, grind =] lemma conjActionGrpdEquivProd_inverse_obj (T : Type u) [CommGroup T]
    (p : Discrete T × SingleObj T) :
    (conjActionGrpdEquivProd T).inverse.obj p = ⟨p.1.as⟩ := rfl

@[simp, grind =] lemma conjActionGrpdEquivProd_functor_map_snd (T : Type u) [CommGroup T]
    {x y : ActionGrpd (ConjAct T) T} (f : x ⟶ y) :
    ((conjActionGrpdEquivProd T).functor.map f).2 = ConjAct.ofConjAct f.1 := rfl

@[simp, grind =] lemma conjActionGrpdEquivProd_inverse_map_val (T : Type u) [CommGroup T]
    {p q : Discrete T × SingleObj T} (f : p ⟶ q) :
    ((conjActionGrpdEquivProd T).inverse.map f).1 = ConjAct.toConjAct f.2 := rfl

/-- The conjugation action groupoid `[G/G]` is skeletal (isomorphic objects are strictly equal)
if and only if `G` is commutative. -/
theorem forall_eq_of_iso_conjActionGrpd_iff_comm (G : Type u) [Group G] :
    (∀ x y : ActionGrpd (ConjAct G) G, Nonempty (x ≅ y) → x = y) ↔
      (∀ a b : G, a * b = b * a) := by
  constructor
  · intro h a b
    let x : ActionGrpd (ConjAct G) G := ⟨b⟩; let y : ActionGrpd (ConjAct G) G := ⟨a * b * a⁻¹⟩
    have hxy : x = y := h x y ⟨asIso (⟨ConjAct.toConjAct a, ConjAct.toConjAct_smul a b⟩ : x ⟶ y)⟩
    exact (eq_mul_inv_iff_mul_eq.mp (congrArg ActionGrpd.obj hxy)).symm
  · intro hcomm x y ⟨e⟩
    have he : ConjAct.ofConjAct e.hom.1 * x.obj * (ConjAct.ofConjAct e.hom.1)⁻¹ = y.obj :=
      (ConjAct.smul_def e.hom.1 x.obj).symm.trans e.hom.2
    rw [hcomm (ConjAct.ofConjAct e.hom.1) x.obj, mul_inv_cancel_right] at he
    exact ActionGrpd.ext he

/-- Cyclicity of conjugacy classes: `x * y` and `y * x` represent the same class in
`MulAction.orbitRel.Quotient (ConjAct G) G`. -/
theorem conjOrbitQuotient_mul_comm (G : Type u) [Group G] (x y : G) :
    (Quotient.mk'' (x * y) : MulAction.orbitRel.Quotient (ConjAct G) G) =
      Quotient.mk'' (y * x) :=
  Quotient.sound ⟨ConjAct.toConjAct x, by
    dsimp only; rw [ConjAct.toConjAct_smul, mul_assoc, mul_inv_cancel_right]⟩

/-- Positive abelian witness: in `Multiplicative ℤ`, isomorphic objects of `[T/T]` are equal. -/
theorem forall_eq_of_iso_conjActionGrpd_int
    (x y : ActionGrpd (ConjAct (Multiplicative ℤ)) (Multiplicative ℤ))
    (h : Nonempty (x ≅ y)) : x = y :=
  (forall_eq_of_iso_conjActionGrpd_iff_comm (Multiplicative ℤ)).mpr mul_comm x y h

/-- Concrete non-abelian separation witness on `S₃ = Equiv.Perm (Fin 3)`: the transpositions
`(0 1)` and `(1 2)` are distinct objects of `[S₃/S₃]` isomorphic via conjugation by `(0 2)`. -/
theorem exists_iso_ne_conjActionGrpd_perm_fin3 :
    ∃ x y : ActionGrpd (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)),
      x ≠ y ∧ Nonempty (x ≅ y) := by
  let x : ActionGrpd (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)) :=
    ⟨Equiv.swap (0 : Fin 3) 1⟩
  let y : ActionGrpd (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)) :=
    ⟨Equiv.swap (1 : Fin 3) 2⟩
  refine ⟨x, y, fun h ↦ absurd
    (congrFun (congrArg DFunLike.coe (congrArg ActionGrpd.obj h)) (0 : Fin 3)) (by decide),
    ⟨asIso ⟨ConjAct.toConjAct (Equiv.swap (0 : Fin 3) 2), ?_⟩⟩⟩
  change ConjAct.toConjAct (Equiv.swap (0 : Fin 3) 2) • Equiv.swap (0 : Fin 3) 1 =
    Equiv.swap (1 : Fin 3) 2
  rw [ConjAct.toConjAct_smul]; ext i; revert i; decide

/-- Negative obstruction on `S₃ = Equiv.Perm (Fin 3)`: `[S₃/S₃]` is not skeletal. -/
theorem not_forall_eq_of_iso_conjActionGrpd_perm_fin3 :
    ¬ (∀ x y : ActionGrpd (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)),
        Nonempty (x ≅ y) → x = y) := by
  intro hall; obtain ⟨x, y, hne, hiso⟩ := exists_iso_ne_conjActionGrpd_perm_fin3
  exact hne (hall x y hiso)

/-! ### 4. Double-Coset & Parabolic Loop Correspondence -/

section DoubleCosetCorrespondence

variable {G : Type u} [Group G]

/-- Canonical bijection between `H`-orbits on the homogeneous space `G ⧸ K` and the double-coset
quotient `H \ G / K`. -/
def orbitQuotientHomogeneousEquivDoubleCoset (H K : Subgroup G) :
    MulAction.orbitRel.Quotient H (G ⧸ K) ≃ DoubleCoset.Quotient (H : Set G) K where
  toFun := Quotient.lift
    (Quotient.lift (DoubleCoset.mk H K) fun a b hab ↦
      DoubleCoset.eq.mpr ⟨1, H.one_mem, a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab,
        by rw [one_mul, mul_inv_cancel_left]⟩)
    (by
      intro q₁ q₂ ⟨h, hh⟩
      induction q₁ using QuotientGroup.induction_on with | H a =>
      induction q₂ using QuotientGroup.induction_on with | H b =>
        have hh' : QuotientGroup.mk (s := K) ((h : G) * b) = QuotientGroup.mk (s := K) a := by
          simpa [Subgroup.smul_def] using hh
        exact (DoubleCoset.eq.mpr ⟨h.1, h.2, ((h : G) * b)⁻¹ * a, QuotientGroup.eq.mp hh',
          by rw [mul_inv_cancel_left]⟩).symm)
  invFun := Quotient.lift (fun g ↦ Quotient.mk'' (QuotientGroup.mk (s := K) g)) fun a b hab ↦ by
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
    apply Quotient.sound; refine ⟨⟨h⁻¹, H.inv_mem hh⟩, ?_⟩
    change QuotientGroup.mk (s := K) (h⁻¹ * (h * a * k)) = QuotientGroup.mk (s := K) a
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using K.inv_mem hk)
  left_inv q := by
    induction q using Quotient.inductionOn with | _ x =>
    induction x using QuotientGroup.induction_on with | H g => rfl
  right_inv q := by induction q using Quotient.inductionOn with | _ g => rfl

@[simp, grind =] lemma orbitQuotientHomogeneousEquivDoubleCoset_mk (H K : Subgroup G) (g : G) :
    orbitQuotientHomogeneousEquivDoubleCoset H K
      (Quotient.mk'' (QuotientGroup.mk (s := K) g)) = DoubleCoset.mk H K g := rfl

@[simp, grind =] lemma orbitQuotientHomogeneousEquivDoubleCoset_symm_mk (H K : Subgroup G)
    (g : G) :
    (orbitQuotientHomogeneousEquivDoubleCoset H K).symm (DoubleCoset.mk H K g) =
      Quotient.mk'' (QuotientGroup.mk (s := K) g) := rfl

/-- Canonical bijection identifying the connected components of the weak 2-fiber product
`BH ×_{BG}^{(2)} BK` with the double-coset space `H \ G / K`. -/
def classifyingTwoFiberConnectedComponentsEquivDoubleCoset (H K : Subgroup G) :
    ConnectedComponents
      (GrpdTwoFiber (SingleObj.mapHom _ _ H.subtype) (SingleObj.mapHom _ _ K.subtype)) ≃
      DoubleCoset.Quotient (H : Set G) K where
  toFun := Quotient.lift (fun x ↦ DoubleCoset.mk H K (x.iso.inv : G)) fun x y hxy ↦ by
    obtain ⟨e⟩ := zigzag_iff_nonempty_iso.mp hxy
    let gx : G := x.iso.hom; let gy : G := y.iso.hom
    let gxi : G := x.iso.inv; let gyi : G := y.iso.inv
    let h : H := e.hom.left; let k : K := e.hom.right
    have hcomm : gy * (h : G) = (k : G) * gx := e.hom.comm
    have hgx_inv : gxi = gx⁻¹ := eq_inv_of_mul_eq_one_left (x.iso.hom_inv_id : gxi * gx = 1)
    have hgy_inv : gyi = gy⁻¹ := eq_inv_of_mul_eq_one_left (y.iso.hom_inv_id : gyi * gy = 1)
    change DoubleCoset.mk H K gxi = DoubleCoset.mk H K gyi
    rw [hgx_inv, hgy_inv, DoubleCoset.eq]
    refine ⟨h.1, h.2, (k.1)⁻¹, K.inv_mem k.2, ?_⟩
    have hinv := congrArg Inv.inv hcomm; simp only [mul_inv_rev] at hinv
    calc gy⁻¹ = h.1 * (h.1⁻¹ * gy⁻¹) := by rw [mul_inv_cancel_left]
      _ = h.1 * (gx⁻¹ * k.1⁻¹) := by rw [hinv]
      _ = h.1 * gx⁻¹ * k.1⁻¹ := by rw [mul_assoc]
  invFun := Quotient.lift
    (fun g ↦ Quotient.mk (Zigzag.setoid _)
      (⟨SingleObj.star H, SingleObj.star K, (singleObjAutMulEquiv G g⁻¹).asIso⟩ :
        GrpdTwoFiber (SingleObj.mapHom _ _ H.subtype) (SingleObj.mapHom _ _ K.subtype)))
    fun a b hab ↦ by
      obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab; apply Quotient.sound
      let mkObj (g : G) :
          GrpdTwoFiber (SingleObj.mapHom _ _ H.subtype) (SingleObj.mapHom _ _ K.subtype) :=
        ⟨SingleObj.star H, SingleObj.star K, (singleObjAutMulEquiv G g⁻¹).asIso⟩
      let f : mkObj a ⟶ mkObj (h * a * k) := ⟨(⟨h, hh⟩ : H), (⟨k⁻¹, K.inv_mem hk⟩ : K), by
        change (h * a * k)⁻¹ * h = k⁻¹ * a⁻¹; simp [mul_inv_rev, mul_assoc]⟩
      exact zigzag_iff_nonempty_iso.mpr ⟨asIso f⟩
  left_inv q := by
    induction q using Quotient.inductionOn with | _ x =>
      let gx : G := x.iso.hom; let gxi : G := x.iso.inv; apply Quotient.sound
      let y : GrpdTwoFiber (SingleObj.mapHom _ _ H.subtype) (SingleObj.mapHom _ _ K.subtype) :=
        ⟨SingleObj.star H, SingleObj.star K, (singleObjAutMulEquiv G gxi⁻¹).asIso⟩
      let f : y ⟶ x := ⟨(1 : H), (1 : K), by
        have hi : gxi * gx = 1 := x.iso.hom_inv_id
        change gx * 1 = 1 * gxi⁻¹; rw [mul_one, one_mul]; exact eq_inv_of_mul_eq_one_right hi⟩
      exact zigzag_iff_nonempty_iso.mpr ⟨asIso f⟩
  right_inv q := by
    induction q using Quotient.inductionOn with | _ g =>
      change DoubleCoset.mk H K g⁻¹⁻¹ = DoubleCoset.mk H K g; rw [inv_inv]

@[simp, grind =] lemma classifyingTwoFiberConnectedComponentsEquivDoubleCoset_mk
    (H K : Subgroup G)
    (x : GrpdTwoFiber (SingleObj.mapHom _ _ H.subtype) (SingleObj.mapHom _ _ K.subtype)) :
    classifyingTwoFiberConnectedComponentsEquivDoubleCoset H K
      (Quotient.mk (Zigzag.setoid _) x) = DoubleCoset.mk H K (x.iso.inv : G) := rfl

@[simp, grind =] lemma classifyingTwoFiberConnectedComponentsEquivDoubleCoset_symm_mk
    (H K : Subgroup G) (g : G) :
    (classifyingTwoFiberConnectedComponentsEquivDoubleCoset H K).symm (DoubleCoset.mk H K g) =
      Quotient.mk (Zigzag.setoid _)
        ⟨SingleObj.star H, SingleObj.star K, (singleObjAutMulEquiv G g⁻¹).asIso⟩ := rfl

/-- Canonical bijection identifying the isomorphism classes `Quot (fun x y ↦ Nonempty (x ≅ y))`
of the weak 2-fiber product `BH ×_{BG}^{(2)} BK` with `H \ G / K`. -/
def classifyingTwoFiberIsoClassesEquivDoubleCoset (H K : Subgroup G) :
    Quot (fun x y : GrpdTwoFiber
        (SingleObj.mapHom _ _ H.subtype) (SingleObj.mapHom _ _ K.subtype) ↦
        Nonempty (x ≅ y)) ≃
      DoubleCoset.Quotient (H : Set G) K :=
  (connectedComponentsEquivIsoQuot _).symm.trans
    (classifyingTwoFiberConnectedComponentsEquivDoubleCoset H K)

@[simp, grind =] lemma classifyingTwoFiberIsoClassesEquivDoubleCoset_mk (H K : Subgroup G)
    (x : GrpdTwoFiber (SingleObj.mapHom _ _ H.subtype) (SingleObj.mapHom _ _ K.subtype)) :
    classifyingTwoFiberIsoClassesEquivDoubleCoset H K (Quot.mk _ x) =
      DoubleCoset.mk H K (x.iso.inv : G) := rfl

end DoubleCosetCorrespondence

/-- Naturality of the identity-loop section `classifyingToConjGrpd`: for every group homomorphism
`φ : H →* G`, `Bφ ⋙ classifyingToConjGrpd G = classifyingToConjGrpd H ⋙ conjActionGrpdMap φ`. -/
theorem classifyingGrpdMap_comp_classifyingToConjGrpd {H G : Type u} [Group H] [Group G]
    (φ : H →* G) :
    SingleObj.mapHom H G φ ⋙ classifyingToConjGrpd G =
      classifyingToConjGrpd H ⋙ conjActionGrpdMap φ := by
  have hobj : ∀ x : SingleObj H,
      (SingleObj.mapHom H G φ ⋙ classifyingToConjGrpd G).obj x =
        (classifyingToConjGrpd H ⋙ conjActionGrpdMap φ).obj x :=
    fun _ ↦ ActionGrpd.ext (by
      simp only [Functor.comp_obj, classifyingToConjGrpd_obj, conjActionGrpdMap_obj, map_one])
  refine CategoryTheory.Functor.ext hobj fun {x y} h ↦ ?_
  have hEq : ∀ {A B : conjActionGrpd G} (p : A = B), (eqToHom p).1 = 1 := by
    rintro A _ rfl; rfl
  apply ActionGrpd.hom_ext
  change ((SingleObj.mapHom H G φ ⋙ classifyingToConjGrpd G).map h).1 =
    ((eqToHom (hobj y).symm).1 * ((classifyingToConjGrpd H ⋙ conjActionGrpdMap φ).map h).1) *
      (eqToHom (hobj x)).1
  rw [hEq, hEq, one_mul, mul_one]
  simp only [Functor.comp_map, classifyingToConjGrpd_map_val, conjActionGrpdMap_map_val,
    ConjAct.ofConjAct_toConjAct]
  rfl

/-- Naturality of `classifyingToConjGrpd` along a parabolic correspondence span
`G ←[i] B →[q] T`. -/
theorem parabolicLoopIdentitySection_comm {B G T : Type u} [Group B] [Group G] [Group T]
    (i : B →* G) (q : B →* T) :
    SingleObj.mapHom B G i ⋙ classifyingToConjGrpd G =
      classifyingToConjGrpd B ⋙ conjActionGrpdMap i ∧
    SingleObj.mapHom B T q ⋙ classifyingToConjGrpd T =
      classifyingToConjGrpd B ⋙ conjActionGrpdMap q :=
  ⟨classifyingGrpdMap_comp_classifyingToConjGrpd i,
   classifyingGrpdMap_comp_classifyingToConjGrpd q⟩

/-! ### 5. Homotopy Fixed Points of Group Involutions -/

section InvolutiveFixedPoints

variable {G : Type u} [Group G]

/-- A 1-cocycle for an involutive automorphism `θ : MulAut G` (`∀ g, θ (θ g) = g`): an element
`c ∈ G` satisfying `c * θ c = 1`. -/
@[ext]
structure InvolutionCocycle (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g) : Type u where
  /-- The underlying cocycle element `c ∈ G`. -/
  val : G
  /-- The 1-cocycle equation `c * θ c = 1`. -/
  cocycle : val * θ val = 1

namespace InvolutionCocycle
variable {θ : MulAut G} {hθ : ∀ g, θ (θ g) = g}
/-- The trivial 1-cocycle `c = 1`. -/
def one : InvolutionCocycle θ hθ := ⟨1, by simp⟩

/-- Definitional unfolding of `InvolutionCocycle.one`. -/
lemma one_def : (one (θ := θ) (hθ := hθ)).val = 1 := rfl

@[simp, grind =] lemma one_val : (one (θ := θ) (hθ := hθ)).val = 1 := rfl

/-- The trivial 1-cocycle witnesses inhabitedness of `InvolutionCocycle θ hθ`. -/
instance instInhabited : Inhabited (InvolutionCocycle θ hθ) := ⟨one⟩

/-- Twisted conjugation action of `G` on `InvolutionCocycle θ hθ`: `g • c = g * c * (θ g)⁻¹`. -/
instance instMulAction : MulAction G (InvolutionCocycle θ hθ) where
  smul g c := ⟨g * c.val * (θ g)⁻¹, by
    rw [map_mul, map_mul, map_inv, hθ g]
    calc g * c.val * (θ g)⁻¹ * (θ g * θ c.val * g⁻¹)
        = g * c.val * ((θ g)⁻¹ * θ g) * θ c.val * g⁻¹ := by simp [mul_assoc]
      _ = g * (c.val * θ c.val) * g⁻¹ := by simp [mul_assoc]
      _ = 1 := by rw [c.cocycle, mul_one, mul_inv_cancel]⟩
  one_smul c := InvolutionCocycle.ext <| by change 1 * c.val * (θ 1)⁻¹ = c.val; simp
  mul_smul g₁ g₂ c := InvolutionCocycle.ext <| by
    change g₁ * g₂ * c.val * (θ (g₁ * g₂))⁻¹ = g₁ * (g₂ * c.val * (θ g₂)⁻¹) * (θ g₁)⁻¹
    rw [map_mul, mul_inv_rev]; simp [mul_assoc]

@[simp, grind =] lemma smul_val (g : G) (c : InvolutionCocycle θ hθ) :
    (g • c).val = g * c.val * (θ g)⁻¹ := rfl

/-- Equivalence identifying `InvolutionCocycle θ hθ` with `{c : G // c * θ c = 1}`. -/
@[simps] def equivSubtype (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g) :
    InvolutionCocycle θ hθ ≃ {c : G // c * θ c = 1} where
  toFun c := ⟨c.val, c.cocycle⟩
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `InvolutionCocycle.equivSubtype`. -/
lemma equivSubtype_def (c : InvolutionCocycle θ hθ) :
    equivSubtype θ hθ c = ⟨c.val, c.cocycle⟩ := rfl
end InvolutionCocycle

/-- The homotopy fixed-point action groupoid `(BG)^θ := [InvolutionCocycle θ hθ / G]`. -/
abbrev TwistedInvolutionGrpd (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g) : Type u :=
  ActionGrpd G (InvolutionCocycle θ hθ)

/-- The twisted fixed-point subgroup `G_c = {g ∈ G | g * c = c * θ g}` of an involution
cocycle `c`. -/
def twistedFixedSubgroup (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g)
    (c : InvolutionCocycle θ hθ) : Subgroup G where
  carrier := {g : G | g * c.val = c.val * θ g}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change g₁ * g₂ * c.val = c.val * θ (g₁ * g₂)
    rw [map_mul, mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
  inv_mem' {g} hg := by
    change g⁻¹ * c.val = c.val * θ g⁻¹; rw [map_inv]
    calc g⁻¹ * c.val = g⁻¹ * (c.val * θ g) * (θ g)⁻¹ := by simp [mul_assoc]
      _ = g⁻¹ * (g * c.val) * (θ g)⁻¹ := by rw [← hg]
      _ = c.val * (θ g)⁻¹ := by rw [inv_mul_cancel_left]

/-- Definitional carrier membership for `twistedFixedSubgroup`. -/
lemma twistedFixedSubgroup_def (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g)
    (c : InvolutionCocycle θ hθ) :
    (twistedFixedSubgroup θ hθ c : Set G) = {g : G | g * c.val = c.val * θ g} := rfl

@[simp, grind =] lemma mem_twistedFixedSubgroup_iff (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g)
    (c : InvolutionCocycle θ hθ) (g : G) :
    g ∈ twistedFixedSubgroup θ hθ c ↔ g * c.val = c.val * θ g := Iff.rfl

/-- `twistedFixedSubgroup θ hθ c` coincides with `MulAction.stabilizer G c` under twisted
conjugation. -/
theorem twistedFixedSubgroup_eq_stabilizer (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g)
    (c : InvolutionCocycle θ hθ) :
    twistedFixedSubgroup θ hθ c = MulAction.stabilizer G c := by
  ext g
  simp only [mem_twistedFixedSubgroup_iff, MulAction.mem_stabilizer_iff,
    InvolutionCocycle.ext_iff, InvolutionCocycle.smul_val]
  exact mul_inv_eq_iff_eq_mul.symm

/-- Automorphisms of `⟨c⟩` in `TwistedInvolutionGrpd θ hθ` are canonically isomorphic to
`twistedFixedSubgroup θ hθ c`. -/
def twistedInvolutionAutEquiv (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g)
    (c : InvolutionCocycle θ hθ) :
    Aut (⟨c⟩ : TwistedInvolutionGrpd θ hθ) ≃* twistedFixedSubgroup θ hθ c :=
  (actionGrpdAutEquivStabilizer ⟨c⟩).trans
    (MulEquiv.subgroupCongr (twistedFixedSubgroup_eq_stabilizer θ hθ c).symm)

@[simp, grind =] lemma twistedInvolutionAutEquiv_apply_coe (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g)
    (c : InvolutionCocycle θ hθ) (e : Aut (⟨c⟩ : TwistedInvolutionGrpd θ hθ)) :
    (twistedInvolutionAutEquiv θ hθ c e : G) = e.asIso.hom.1 := rfl

@[simp, grind =] lemma twistedInvolutionAutEquiv_symm_hom_val (θ : MulAut G)
    (hθ : ∀ g, θ (θ g) = g) (c : InvolutionCocycle θ hθ) (g : twistedFixedSubgroup θ hθ c) :
    ((twistedInvolutionAutEquiv θ hθ c).symm g).asIso.hom.1 = (g : G) := rfl

/-- Fiberwise equivalence between disjoint unions of classifying groupoids of equal families of
subgroups `S, T : I → Subgroup G`. -/
def sigmaSingleObjCongr {I : Type u} {S T : I → Subgroup G} (hST : ∀ i, S i = T i) :
    (Σ i, SingleObj (S i)) ≌ (Σ i, SingleObj (T i)) where
  functor :=
    { obj := fun x ↦ ⟨x.1, SingleObj.star (T x.1)⟩
      map := fun {x y} f ↦ by
        rcases f with @⟨i, _, _, g⟩
        exact CategoryTheory.Sigma.SigmaHom.mk
          ((MulEquiv.subgroupCongr (hST i) g : T i) : SingleObj.star (T i) ⟶ SingleObj.star (T i))
      map_id := by rintro ⟨i, _⟩; rfl
      map_comp := by rintro ⟨i, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_⟩ ⟨_⟩; rfl }
  inverse :=
    { obj := fun y ↦ ⟨y.1, SingleObj.star (S y.1)⟩
      map := fun {x y} f ↦ by
        rcases f with @⟨i, _, _, g⟩
        exact CategoryTheory.Sigma.SigmaHom.mk
          (((MulEquiv.subgroupCongr (hST i)).symm g : S i) :
            SingleObj.star (S i) ⟶ SingleObj.star (S i))
      map_id := by rintro ⟨i, _⟩; rfl
      map_comp := by rintro ⟨i, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_⟩ ⟨_⟩; rfl }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (by
    rintro ⟨i, _⟩ ⟨_, _⟩ ⟨g⟩; let g' : S i := g
    exact congrArg (fun a : S i ↦ @CategoryTheory.Sigma.SigmaHom.mk I (fun m ↦ SingleObj (S m))
      _ i (SingleObj.star (S i)) (SingleObj.star (S i)) a)
      (by ext; change 1 * (g' : G) = (g' : G) * 1; simp))
  counitIso := NatIso.ofComponents (fun y ↦ Iso.refl y) (by
    rintro ⟨i, _⟩ ⟨_, _⟩ ⟨g⟩; let g' : T i := g
    exact congrArg (fun a : T i ↦ @CategoryTheory.Sigma.SigmaHom.mk I (fun m ↦ SingleObj (T m))
      _ i (SingleObj.star (T i)) (SingleObj.star (T i)) a)
      (by ext; change 1 * (g' : G) = (g' : G) * 1; simp))
  functor_unitIso_comp := by
    rintro ⟨i, _⟩
    exact congrArg (fun a : T i ↦ @CategoryTheory.Sigma.SigmaHom.mk I (fun m ↦ SingleObj (T m))
      _ i (SingleObj.star (T i)) (SingleObj.star (T i)) a) (mul_one (1 : T i))

@[simp, grind =] lemma sigmaSingleObjCongr_functor_obj {I : Type u} {S T : I → Subgroup G}
    (hST : ∀ i, S i = T i) (x : Σ i, SingleObj (S i)) :
    (sigmaSingleObjCongr hST).functor.obj x = ⟨x.1, SingleObj.star (T x.1)⟩ := rfl

@[simp, grind =] lemma sigmaSingleObjCongr_inverse_obj {I : Type u} {S T : I → Subgroup G}
    (hST : ∀ i, S i = T i) (y : Σ i, SingleObj (T i)) :
    (sigmaSingleObjCongr hST).inverse.obj y = ⟨y.1, SingleObj.star (S y.1)⟩ := rfl

/-- Connected-component decomposition of homotopy fixed points of a group involution:
`(BG)^θ ≌ Σ τ : H¹(C₂, G), B(G_{τ.out})`. -/
noncomputable def twistedInvolutionGrpdEquivSigma (θ : MulAut G) (hθ : ∀ g, θ (θ g) = g) :
    TwistedInvolutionGrpd θ hθ ≌
      Σ τ : MulAction.orbitRel.Quotient G (InvolutionCocycle θ hθ),
        SingleObj (twistedFixedSubgroup θ hθ (Quotient.out τ)) :=
  (actionGrpdEquivSigmaStabilizer G (InvolutionCocycle θ hθ)).trans
    (sigmaSingleObjCongr fun τ ↦ (twistedFixedSubgroup_eq_stabilizer θ hθ (Quotient.out τ)).symm)

@[simp, grind =] lemma twistedInvolutionGrpdEquivSigma_functor_obj (θ : MulAut G)
    (hθ : ∀ g, θ (θ g) = g) (x : TwistedInvolutionGrpd θ hθ) :
    (twistedInvolutionGrpdEquivSigma θ hθ).functor.obj x =
      ⟨Quotient.mk'' x.obj, SingleObj.star _⟩ := rfl

@[simp, grind =] lemma twistedInvolutionGrpdEquivSigma_inverse_obj (θ : MulAut G)
    (hθ : ∀ g, θ (θ g) = g) (τ : MulAction.orbitRel.Quotient G (InvolutionCocycle θ hθ))
    (s : SingleObj (twistedFixedSubgroup θ hθ (Quotient.out τ))) :
    (twistedInvolutionGrpdEquivSigma θ hθ).inverse.obj ⟨τ, s⟩ = ⟨Quotient.out τ⟩ := rfl

end InvolutiveFixedPoints

section InvolutiveWitnesses

/-- The trivial identity involution on `Multiplicative (ZMod 2)`. -/
def zmod2IdAut : MulAut (Multiplicative (ZMod 2)) := MulEquiv.refl _

/-- Definitional unfolding of `AlgebraicGeometry.zmod2IdAut`. -/
lemma zmod2IdAut_def (x : Multiplicative (ZMod 2)) : zmod2IdAut x = x := rfl

@[simp, grind =] lemma zmod2IdAut_apply (x : Multiplicative (ZMod 2)) : zmod2IdAut x = x := rfl

/-- `zmod2IdAut` is an involution. -/
lemma zmod2IdAut_involutive (x : Multiplicative (ZMod 2)) : zmod2IdAut (zmod2IdAut x) = x := rfl

/-- Witness 1 (trivial involution on `Multiplicative (ZMod 2)`): `H¹(C₂, C₂)` is nontrivial,
exhibiting two distinct connected components `0` and `1` with full stabilizer `⊤`. -/
theorem nontrivial_orbitQuotient_involutionCocycle_zmod2 :
    Nontrivial (MulAction.orbitRel.Quotient (Multiplicative (ZMod 2))
      (InvolutionCocycle zmod2IdAut zmod2IdAut_involutive)) ∧
      twistedFixedSubgroup zmod2IdAut zmod2IdAut_involutive InvolutionCocycle.one = ⊤ := by
  let c₀ : InvolutionCocycle zmod2IdAut zmod2IdAut_involutive :=
    ⟨Multiplicative.ofAdd (0 : ZMod 2), by decide⟩
  let c₁ : InvolutionCocycle zmod2IdAut zmod2IdAut_involutive :=
    ⟨Multiplicative.ofAdd (1 : ZMod 2), by decide⟩
  refine ⟨⟨Quotient.mk'' c₀, Quotient.mk'' c₁, fun h ↦ ?_⟩, by ext g; simp⟩
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hval : g * c₁.val * g⁻¹ = c₀.val := congrArg InvolutionCocycle.val hg
  rw [mul_comm g c₁.val, mul_inv_cancel_right] at hval
  exact absurd (congrArg Multiplicative.toAdd hval) (by decide)

/-- The nontrivial inversion involution `x ↦ x⁻¹` on `Multiplicative ℤ` (`MulEquiv.inv`). -/
def intInvAut : MulAut (Multiplicative ℤ) := MulEquiv.inv (Multiplicative ℤ)

/-- Definitional unfolding of `AlgebraicGeometry.intInvAut`. -/
lemma intInvAut_def : intInvAut = MulEquiv.inv (Multiplicative ℤ) := rfl

@[simp, grind =] lemma intInvAut_apply (x : Multiplicative ℤ) : intInvAut x = x⁻¹ := rfl

/-- `intInvAut` is an involution. -/
lemma intInvAut_involutive (x : Multiplicative ℤ) : intInvAut (intInvAut x) = x := inv_inv x

/-- `intInvAut` is a nontrivial automorphism of `Multiplicative ℤ`. -/
theorem intInvAut_ne_refl : intInvAut ≠ MulEquiv.refl (Multiplicative ℤ) := by
  intro h
  have h1 := congrArg (fun φ : MulAut (Multiplicative ℤ) ↦
    Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ℤ)))) h
  simp [intInvAut] at h1

/-- Cocycle `Multiplicative.ofAdd n` for the inversion involution `intInvAut`. -/
def intInvCocycle (n : ℤ) : InvolutionCocycle intInvAut intInvAut_involutive :=
  ⟨Multiplicative.ofAdd n, by simp [intInvAut]⟩

/-- Definitional unfolding of `AlgebraicGeometry.intInvCocycle`. -/
lemma intInvCocycle_def (n : ℤ) : (intInvCocycle n).val = Multiplicative.ofAdd n := rfl

@[simp, grind =] lemma intInvCocycle_val (n : ℤ) :
    (intInvCocycle n).val = Multiplicative.ofAdd n := rfl

/-- For the inversion involution on `Multiplicative ℤ`, the twisted fixed-point subgroup of the
trivial cocycle `1` is trivial (`⊥`), contrasting with `⊤` for the trivial involution. -/
theorem twistedFixedSubgroup_intInvAut_one :
    twistedFixedSubgroup intInvAut intInvAut_involutive InvolutionCocycle.one = ⊥ := by
  ext g
  simp only [mem_twistedFixedSubgroup_iff, InvolutionCocycle.one_val, mul_one, one_mul,
    intInvAut_apply, Subgroup.mem_bot]
  constructor
  · intro hg
    have hz : Multiplicative.toAdd g = -Multiplicative.toAdd g := by
      simpa using congrArg Multiplicative.toAdd hg
    exact Multiplicative.toAdd.injective (by simpa using (by omega : Multiplicative.toAdd g = 0))
  · rintro rfl; rfl

/-- In `(Bℤ)^(-)` (`intInvAut`), `0` and `2` lie in the same twisted conjugacy orbit (`1 • 0 = 2`).
-/
theorem iso_intInvAut_zero_two :
    Nonempty ((⟨intInvCocycle 0⟩ : TwistedInvolutionGrpd intInvAut intInvAut_involutive) ≅
      ⟨intInvCocycle 2⟩) :=
  ⟨{ hom := ⟨Multiplicative.ofAdd (1 : ℤ), InvolutionCocycle.ext (by simp [intInvAut]; rfl)⟩
     inv := ⟨Multiplicative.ofAdd (-1 : ℤ), InvolutionCocycle.ext (by simp [intInvAut]; rfl)⟩
     hom_inv_id := ActionGrpd.hom_ext (by
       change Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd (1 : ℤ) = 1; simp)
     inv_hom_id := ActionGrpd.hom_ext (by
       change Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) = 1; simp) }⟩

/-- In `(Bℤ)^(-)` (`intInvAut`), `0` and `1` lie in distinct connected components
(no integer `g` satisfies `2g = 1`). -/
theorem not_iso_intInvAut_zero_one :
    ¬ Nonempty ((⟨intInvCocycle 0⟩ : TwistedInvolutionGrpd intInvAut intInvAut_involutive) ≅
      ⟨intInvCocycle 1⟩) := by
  rintro ⟨e⟩
  have hv : (e.hom.1 • intInvCocycle 0).val = (intInvCocycle 1).val :=
    congrArg InvolutionCocycle.val e.hom.2
  have hz := congrArg Multiplicative.toAdd hv
  simp only [InvolutionCocycle.smul_val, intInvCocycle_val, intInvAut_apply, inv_inv,
    toAdd_mul, toAdd_ofAdd, add_zero] at hz
  omega

end InvolutiveWitnesses

end AlgebraicGeometry
