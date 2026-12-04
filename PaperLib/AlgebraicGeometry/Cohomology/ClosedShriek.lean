module

public import PaperLib.AlgebraicGeometry.Cohomology.ChartExt
public import PaperLib.AlgebraicGeometry.Cohomology.ExtCohomologyEquiv
public import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The Upper-Shriek Functor `i^b` for Closed Immersions

For a closed immersion `i : X ⟶ P`, this module constructs the right adjoint
`closedShriekZero i : P.Modules ⥤ X.Modules` to `Scheme.Modules.pushforward i` directly without
sheafification, taking sections of `𝓗om(i_* 𝒪_X, G)` on the largest open
`closedOpen i U = i(U) ∪ (range i)ᶜ ⊆ P` whose preimage is `U`.

We establish:
- `closedPushforwardShriekAdj`: `Scheme.Modules.pushforward i ⊣ closedShriekZero i`,
- `instPreservesInjectiveObjectsClosedShriekZero` and `instLinearClosedShriekZero`,
- `restrictPullbackNatIso_eq`: coherence of `restrictPullbackNatIso` with `restrictFunctorComp`,
- `shriekZeroChartEquiv`: the chart identification
  `Γ(i^b G, i⁻¹V) ≃+ Hom_{Spec Γ(P, V)}((i_* 𝒪_X)|_V, G|_V)` together with naturality,
  `Γ(P, V)`-linearity, and compatibility with restriction to nested affine opens.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite MonoidalClosed
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry.SerreDualityProof

universe u

namespace AlgebraicGeometry.SerreDualityProof

section ClosedShriek

variable {X P : Scheme.{u}} (i : X ⟶ P) [hi : IsClosedImmersion i]

/-- The open complement of the closed image of `i : X ⟶ P`. -/
def complRange : P.Opens :=
  ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- For an open `U ⊆ X`, the largest open `i(U) ∪ (range i)ᶜ ⊆ P` whose preimage is `U`. -/
def closedOpen (U : X.Opens) : P.Opens :=
  ⟨(i.base '' U.1) ∪ (Set.range i.base)ᶜ, by
    have hEq : (i.base '' U.1) ∪ (Set.range i.base)ᶜ = (i.base '' U.1ᶜ)ᶜ := by
      ext p
      constructor
      · rintro (⟨x, hx, rfl⟩ | hnr) ⟨x', hx', hxx'⟩
        · exact hx' (i.isClosedEmbedding.injective hxx' ▸ hx)
        · exact hnr ⟨x', hxx'⟩
      · intro hp
        by_cases hr : p ∈ Set.range i.base
        · obtain ⟨x, rfl⟩ := hr
          exact Or.inl ⟨x, by_contra fun hx ↦ hp ⟨x, hx, rfl⟩, rfl⟩
        · exact Or.inr hr
    rw [hEq]
    exact (i.isClosedEmbedding.isClosedMap _ U.2.isClosed_compl).isOpen_compl⟩

lemma closedOpen_mono {U V : X.Opens} (h : U ≤ V) : closedOpen i U ≤ closedOpen i V :=
  Set.union_subset_union_left _ (Set.image_mono h)

@[simp]
lemma closedOpen_bot : closedOpen i ⊥ = complRange i := by
  ext p; simp [closedOpen, complRange]

@[simp]
lemma closedOpen_top : closedOpen i ⊤ = ⊤ := by
  ext p
  change p ∈ (i.base '' Set.univ) ∪ (Set.range i.base)ᶜ ↔ p ∈ Set.univ
  rw [Set.image_univ]
  exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩

@[simp]
lemma preimage_closedOpen (U : X.Opens) : i ⁻¹ᵁ closedOpen i U = U := by
  ext x
  constructor
  · rintro (⟨y, hy, hxy⟩ | hnr)
    · exact i.isClosedEmbedding.injective hxy ▸ hy
    · exact absurd ⟨x, rfl⟩ hnr
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

lemma le_closedOpen_preimage (V : P.Opens) : V ≤ closedOpen i (i ⁻¹ᵁ V) := by
  intro p hp
  by_cases hr : p ∈ Set.range i.base
  · obtain ⟨x, rfl⟩ := hr
    exact Or.inl ⟨x, hp, rfl⟩
  · exact Or.inr hr

@[simp]
lemma closedOpen_inf (U₁ U₂ : X.Opens) :
    closedOpen i (U₁ ⊓ U₂) = closedOpen i U₁ ⊓ closedOpen i U₂ := by
  ext p
  change p ∈ (i.base '' (U₁.1 ∩ U₂.1)) ∪ (Set.range i.base)ᶜ ↔
    p ∈ ((i.base '' U₁.1) ∪ (Set.range i.base)ᶜ) ∩
      ((i.base '' U₂.1) ∪ (Set.range i.base)ᶜ)
  rw [Set.image_inter i.isClosedEmbedding.injective, Set.inter_union_distrib_right]

lemma closedOpen_iSup {ι : Type*} [Nonempty ι] (U : ι → X.Opens) :
    closedOpen i (⨆ j, U j) = ⨆ j, closedOpen i (U j) := by
  ext p
  change p ∈ closedOpen i (⨆ j, U j) ↔ p ∈ ⨆ j, closedOpen i (U j)
  rw [TopologicalSpace.Opens.mem_iSup]
  change (p ∈ (i.base '' (⨆ j, U j : X.Opens).1) ∨ p ∉ Set.range i.base) ↔
    ∃ j, p ∈ (i.base '' (U j).1) ∨ p ∉ Set.range i.base
  constructor
  · rintro (⟨x, hx, rfl⟩ | hnr)
    · obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact ⟨j, Or.inl ⟨x, hj, rfl⟩⟩
    · obtain ⟨j⟩ := ‹Nonempty ι›
      exact ⟨j, Or.inr hnr⟩
  · rintro ⟨j, ⟨x, hx, rfl⟩ | hnr⟩
    · exact Or.inl ⟨x, TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hx⟩, rfl⟩
    · exact Or.inr hnr

lemma closedOpen_preimage_eq_sup (V : P.Opens) :
    closedOpen i (i ⁻¹ᵁ V) = V ⊔ complRange i := by
  ext p
  change (p ∈ (i.base '' (i ⁻¹ᵁ V).1) ∨ p ∉ Set.range i.base) ↔
    p ∈ V ∨ p ∉ Set.range i.base
  constructor
  · rintro (⟨x, hx, rfl⟩ | hnr)
    · exact Or.inl hx
    · exact Or.inr hnr
  · rintro (hp | hnr)
    · exact le_closedOpen_preimage i V hp
    · exact Or.inr hnr

private lemma preimage_le_of_le_closedOpen (U : X.Opens) {W : P.Opens}
    (h : W ≤ closedOpen i U) : i ⁻¹ᵁ W ≤ U := by
  rw [← preimage_closedOpen i U]
  exact Scheme.Hom.preimage_mono i h

/-- Abbreviation for the pushed-forward structure sheaf `i_* 𝒪_X` on `P`. -/
abbrev pushStruct (i : X ⟶ P) : P.Modules :=
  (Scheme.Modules.pushforward i).obj (structureModule X)

private def modOverFunctor {Y : Scheme.{u}} (U : Y.Opens) :
    Y.Modules ⥤ SheafOfModules (Y.ringCatSheaf.over U) :=
  SheafOfModules.overFunctor Y.ringCatSheaf U

private abbrev modOver {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens) :
    SheafOfModules (Y.ringCatSheaf.over U) :=
  (modOverFunctor U).obj M

private def modIhomEquiv {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens) :
    Γ((ihom M).obj N, U) ≃ (modOver M U ⟶ modOver N U) :=
  SheafOfModules.ihomObjEquiv (R := Y.sheaf) M N U

private lemma modIhomEquiv_add {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens)
    (s t : Γ((ihom M).obj N, U)) :
    modIhomEquiv M N U (s + t) = modIhomEquiv M N U s + modIhomEquiv M N U t := by
  ext ⟨V, ⟨⟨⟩⟩, g⟩ m
  exact SheafOfModules.ihomObjEquiv_add_app (R := Y.sheaf) M N U s t g m

private lemma modIhomEquiv_zero {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens) :
    modIhomEquiv M N U 0 = 0 := by
  have h := modIhomEquiv_add M N U 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

private lemma modIhomEquiv_map_app {Y : Scheme.{u}} (M N : Y.Modules) {U V W : Y.Opens}
    (s : Γ((ihom M).obj N, U)) (f : V ⟶ U) (g : W ⟶ V) (m : Γ(M, W)) :
    ((modIhomEquiv M N V (((ihom M).obj N).presheaf.map f.op s)).val.app (op (Over.mk g))) m =
      ((modIhomEquiv M N U s).val.app (op (Over.mk (g ≫ f)))) m :=
  SheafOfModules.ihomObjEquiv_map_app (R := Y.sheaf) M N s f g m

private lemma modIhomEquiv_ihom_map_app {Y : Scheme.{u}} (M : Y.Modules) {N N' : Y.Modules}
    (α : N ⟶ N') (U : Y.Opens) (s : Γ((ihom M).obj N, U)) :
    modIhomEquiv M N' U (((ihom M).map α).app U s) =
      modIhomEquiv M N U s ≫ (modOverFunctor U).map α :=
  SheafOfModules.ihomObjEquiv_ihom_map_app (R := Y.sheaf) M N α U s

private lemma modIhomEquiv_smul_app {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens)
    (a : Γ(Y, U)) (s : Γ((ihom M).obj N, U)) {W : Y.Opens} (g : W ⟶ U) (m : Γ(M, W)) :
    ((modIhomEquiv M N U (a • s)).val.app (op (Over.mk g))) m =
      (N.smul (Y.presheaf.map g.op a)).asHom
        (((modIhomEquiv M N U s).val.app (op (Over.mk g))) m) :=
  SheafOfModules.ihomObjEquiv_smul_app (R := Y.sheaf) M N U a s g m

private lemma subsingleton_sections_of_eq_bot (M : X.Modules) {U : X.Opens} (hU : U = ⊥) :
    Subsingleton Γ(M, U) := by
  subst hU
  have hterm : IsTerminal (M.val.presheaf.obj (op (⊥ : X.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty ⟨M.val.presheaf, M.isSheaf⟩
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    ((Limits.isZero_zero Ab).of_iso (hterm.uniqueUpToIso (Limits.isZero_zero Ab).isTerminal))

/-- Over any open disjoint from the image of `i`, `𝓗om(i_* 𝒪_X, G)` has trivial sections. -/
lemma subsingleton_ihom_of_le_complRange (G : P.Modules) {W : P.Opens} (hW : W ≤ complRange i) :
    Subsingleton Γ((ihom (pushStruct i)).obj G, W) := by
  refine (modIhomEquiv (pushStruct i) G W).subsingleton_congr.mpr ⟨fun f g ↦ ?_⟩
  ext ⟨U', ⟨⟨⟩⟩, h⟩ s
  have hpre : i ⁻¹ᵁ U' = ⊥ := by
    ext x
    change x ∈ i ⁻¹ᵁ U' ↔ False
    simp only [iff_false]
    intro hx
    exact hW (leOfHom h hx) ⟨x, rfl⟩
  have hsub : Subsingleton ((modOver (pushStruct i) W).val.obj (op (Over.mk h))) :=
    subsingleton_sections_of_eq_bot (structureModule X) hpre
  have hs : s = 0 := hsub.elim s 0
  let lf := (f.val.app (op (Over.mk h))).hom
  let lg := (g.val.app (op (Over.mk h))).hom
  change lf s = lg s
  rw [hs, map_zero, map_zero]

/-- Multiplication by `b : Γ(X, U)` as an endomorphism of `(i_* 𝒪_X)|_{closedOpen i U}`. -/
private def pushStructMulEndo (U : X.Opens) (b : Γ(X, U)) :
    modOver (pushStruct i) (closedOpen i U) ⟶ modOver (pushStruct i) (closedOpen i U) :=
  ⟨{ app := fun W ↦
      let hle : i ⁻¹ᵁ W.unop.left ≤ U :=
        preimage_le_of_le_closedOpen i U (leOfHom W.unop.hom)
      let g : Γ(X, i ⁻¹ᵁ W.unop.left) →+ Γ(X, i ⁻¹ᵁ W.unop.left) :=
        { toFun := fun m ↦ X.presheaf.map (homOfLE hle).op b * m
          map_zero' := mul_zero _
          map_add' := fun m₁ m₂ ↦ mul_add _ m₁ m₂ }
      ModuleCat.homMk (AddCommGrpCat.ofHom g)
        (fun a ↦ by
          apply AddCommGrpCat.hom_ext
          refine AddMonoidHom.ext fun (m : Γ(X, i ⁻¹ᵁ W.unop.left)) ↦ ?_
          change i.app W.unop.left a * (_ * m) = _ * (i.app W.unop.left a * m)
          ring)
     naturality := fun {W₁ W₂} f ↦ by
      ext (m : Γ(X, i ⁻¹ᵁ W₁.unop.left))
      change X.presheaf.map _ b * X.presheaf.map _ m =
        X.presheaf.map _ (X.presheaf.map _ b * m)
      rw [map_mul, ← CategoryTheory.Functor.map_comp_apply]
      rfl }⟩

private lemma pushStructMulEndo_app (U : X.Opens) (b : Γ(X, U))
    {W : P.Opens} (h : W ⟶ closedOpen i U) (m : Γ(X, i ⁻¹ᵁ W)) :
    ((pushStructMulEndo i U b).val.app (op (Over.mk h))) m =
      X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i U (leOfHom h))).op b * m :=
  rfl

private lemma pushStructMulEndo_one (U : X.Opens) :
    pushStructMulEndo i U 1 = 𝟙 _ := by
  ext ⟨W, ⟨⟨⟩⟩, h⟩ (m : Γ(X, i ⁻¹ᵁ W))
  change X.presheaf.map _ 1 * m = m
  rw [map_one, one_mul]

private lemma pushStructMulEndo_zero (U : X.Opens) :
    pushStructMulEndo i U 0 = 0 := by
  ext ⟨W, ⟨⟨⟩⟩, h⟩ (m : Γ(X, i ⁻¹ᵁ W))
  change X.presheaf.map _ 0 * m = 0
  rw [map_zero, zero_mul]

private lemma pushStructMulEndo_add (U : X.Opens) (b₁ b₂ : Γ(X, U)) :
    pushStructMulEndo i U (b₁ + b₂) =
      pushStructMulEndo i U b₁ + pushStructMulEndo i U b₂ := by
  ext ⟨W, ⟨⟨⟩⟩, h⟩ (m : Γ(X, i ⁻¹ᵁ W))
  change X.presheaf.map _ (b₁ + b₂) * m =
    X.presheaf.map _ b₁ * m + X.presheaf.map _ b₂ * m
  rw [map_add, add_mul]

private lemma pushStructMulEndo_mul (U : X.Opens) (b₁ b₂ : Γ(X, U)) :
    pushStructMulEndo i U (b₁ * b₂) =
      pushStructMulEndo i U b₁ ≫ pushStructMulEndo i U b₂ := by
  ext ⟨W, ⟨⟨⟩⟩, h⟩ (m : Γ(X, i ⁻¹ᵁ W))
  change X.presheaf.map _ (b₁ * b₂) * m = _ * (_ * m)
  rw [map_mul]
  ring

private def shriekSmul (G : P.Modules) (U : X.Opens) (b : Γ(X, U))
    (s : Γ((ihom (pushStruct i)).obj G, closedOpen i U)) :
    Γ((ihom (pushStruct i)).obj G, closedOpen i U) :=
  (modIhomEquiv (pushStruct i) G (closedOpen i U)).symm
    (pushStructMulEndo i U b ≫ modIhomEquiv (pushStruct i) G (closedOpen i U) s)

private lemma modIhomEquiv_shriekSmul (G : P.Modules) (U : X.Opens) (b : Γ(X, U))
    (s : Γ((ihom (pushStruct i)).obj G, closedOpen i U)) :
    modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U b s) =
      pushStructMulEndo i U b ≫ modIhomEquiv (pushStruct i) G (closedOpen i U) s :=
  Equiv.apply_symm_apply _ _

/-- The `Γ(X, U)`-module structure on `Γ(𝓗om(i_* 𝒪_X, G), closedOpen i U)`. -/
@[instance_reducible]
private def closedShriekZeroModule (G : P.Modules) (U : X.Opens) :
    Module Γ(X, U) Γ((ihom (pushStruct i)).obj G, closedOpen i U) where
  smul := shriekSmul i G U
  one_smul s := by
    apply (modIhomEquiv (pushStruct i) G (closedOpen i U)).injective
    change modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U 1 s) = _
    rw [modIhomEquiv_shriekSmul, pushStructMulEndo_one, Category.id_comp]
  mul_smul b₁ b₂ s := by
    apply (modIhomEquiv (pushStruct i) G (closedOpen i U)).injective
    change modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U (b₁ * b₂) s) =
      modIhomEquiv (pushStruct i) G (closedOpen i U)
        (shriekSmul i G U b₁ (shriekSmul i G U b₂ s))
    rw [modIhomEquiv_shriekSmul, modIhomEquiv_shriekSmul, modIhomEquiv_shriekSmul,
      pushStructMulEndo_mul, Category.assoc]
  smul_zero b := by
    apply (modIhomEquiv (pushStruct i) G (closedOpen i U)).injective
    change modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U b 0) = _
    rw [modIhomEquiv_shriekSmul, modIhomEquiv_zero, Limits.comp_zero]
  smul_add b s t := by
    apply (modIhomEquiv (pushStruct i) G (closedOpen i U)).injective
    change modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U b (s + t)) =
      modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U b s + shriekSmul i G U b t)
    rw [modIhomEquiv_shriekSmul, modIhomEquiv_add, modIhomEquiv_add,
      modIhomEquiv_shriekSmul, modIhomEquiv_shriekSmul, Preadditive.comp_add]
  add_smul b₁ b₂ s := by
    apply (modIhomEquiv (pushStruct i) G (closedOpen i U)).injective
    change modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U (b₁ + b₂) s) =
      modIhomEquiv (pushStruct i) G (closedOpen i U)
        (shriekSmul i G U b₁ s + shriekSmul i G U b₂ s)
    rw [modIhomEquiv_shriekSmul, modIhomEquiv_add,
      modIhomEquiv_shriekSmul, modIhomEquiv_shriekSmul, pushStructMulEndo_add, Preadditive.add_comp]
  zero_smul s := by
    apply (modIhomEquiv (pushStruct i) G (closedOpen i U)).injective
    change modIhomEquiv (pushStruct i) G (closedOpen i U) (shriekSmul i G U 0 s) = _
    rw [modIhomEquiv_shriekSmul, modIhomEquiv_zero, pushStructMulEndo_zero, Limits.zero_comp]

/-- The underlying presheaf of `𝒪_X`-modules for `i^b G`. -/
private def closedShriekZeroPresheaf (G : P.Modules) :
    PresheafOfModules X.ringCatSheaf.obj where
  obj U :=
    let _ : Module (X.ringCatSheaf.obj.obj U)
        Γ((ihom (pushStruct i)).obj G, closedOpen i U.unop) :=
      closedShriekZeroModule i G U.unop
    ModuleCat.of (X.ringCatSheaf.obj.obj U) Γ((ihom (pushStruct i)).obj G, closedOpen i U.unop)
  map {U V} f :=
    let _ : Module (X.ringCatSheaf.obj.obj U)
        Γ((ihom (pushStruct i)).obj G, closedOpen i U.unop) :=
      closedShriekZeroModule i G U.unop
    let _ : Module (X.ringCatSheaf.obj.obj V)
        Γ((ihom (pushStruct i)).obj G, closedOpen i V.unop) :=
      closedShriekZeroModule i G V.unop
    ModuleCat.homMk
      (((ihom (pushStruct i)).obj G).presheaf.map
        (homOfLE (closedOpen_mono i (leOfHom f.unop))).op)
      (fun b ↦ by
        apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun s ↦ Eq.symm ?_
        let b' : Γ(X, U.unop) := b
        let s' : Γ((ihom (pushStruct i)).obj G, closedOpen i U.unop) := s
        apply (modIhomEquiv (pushStruct i) G (closedOpen i V.unop)).injective
        ext ⟨W, ⟨⟨⟩⟩, h⟩ (m : Γ(X, i ⁻¹ᵁ W))
        have h1 := modIhomEquiv_map_app (pushStruct i) G (shriekSmul i G U.unop b' s')
          (homOfLE (closedOpen_mono i (leOfHom f.unop))) h m
        have h2 := modIhomEquiv_map_app (pushStruct i) G s'
          (homOfLE (closedOpen_mono i (leOfHom f.unop))) h
        refine h1.trans ?_
        change (((modIhomEquiv (pushStruct i) G (closedOpen i U.unop)
            (shriekSmul i G U.unop b' s')).val.app (op (Over.mk (h ≫ homOfLE _)))) m) =
          (((modIhomEquiv (pushStruct i) G (closedOpen i V.unop)
            (shriekSmul i G V.unop (X.presheaf.map f b')
              (((ihom (pushStruct i)).obj G).presheaf.map
                (homOfLE (closedOpen_mono i (leOfHom f.unop))).op s'))).val.app
              (op (Over.mk h))) m)
        rw [modIhomEquiv_shriekSmul, modIhomEquiv_shriekSmul]
        have hW : W ≤ closedOpen i U.unop :=
          leOfHom (h ≫ homOfLE (closedOpen_mono i (leOfHom f.unop)))
        have hW' : W ≤ closedOpen i V.unop := leOfHom h
        have harg : X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i U.unop hW)).op b' * m =
            X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i V.unop hW')).op
              (X.presheaf.map f b') * m := by
          rw [← CategoryTheory.Functor.map_comp_apply]; rfl
        exact (congrArg ((modIhomEquiv (pushStruct i) G (closedOpen i U.unop) s').val.app
          (op (Over.mk (h ≫ homOfLE (closedOpen_mono i (leOfHom f.unop)))))) harg).trans
            (h2 _).symm)
  map_id U := (forget₂ (ModuleCat _) AddCommGrpCat).map_injective <| by
    change ((ihom (pushStruct i)).obj G).presheaf.map (𝟙 _) = 𝟙 _
    exact ((ihom (pushStruct i)).obj G).presheaf.map_id _
  map_comp f g := (forget₂ (ModuleCat _) AddCommGrpCat).map_injective <| by
    change ((ihom (pushStruct i)).obj G).presheaf.map _ =
      ((ihom (pushStruct i)).obj G).presheaf.map _ ≫
        ((ihom (pushStruct i)).obj G).presheaf.map _
    exact ((ihom (pushStruct i)).obj G).presheaf.map_comp _ _

private lemma closedShriekZeroPresheaf_isSheaf (G : P.Modules) :
    Presheaf.IsSheaf (_root_.Opens.grothendieckTopology X)
      (closedShriekZeroPresheaf i G).presheaf := by
  let H := (ihom (pushStruct i)).obj G
  have hH : TopCat.Presheaf.IsSheafUniqueGluing H.presheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing H.presheaf).mp H.isSheaf
  change TopCat.Presheaf.IsSheaf (closedShriekZeroPresheaf i G).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  by_cases hne : Nonempty ι
  · have hsup : closedOpen i (⨆ j, U j) = ⨆ j, closedOpen i (U j) := closedOpen_iSup i U
    let sf' : ∀ j, Γ(H, closedOpen i (U j)) := fun j ↦ sf j
    have hcomp : TopCat.Presheaf.IsCompatible H.presheaf (fun j ↦ closedOpen i (U j)) sf' := by
      intro j₁ j₂
      have h := hsf j₁ j₂
      have hinf :
          closedOpen i (U j₁ ⊓ U j₂) = closedOpen i (U j₁) ⊓ closedOpen i (U j₂) :=
        closedOpen_inf i (U j₁) (U j₂)
      change H.presheaf.map (homOfLE inf_le_left).op (sf' j₁) =
        H.presheaf.map (homOfLE inf_le_right).op (sf' j₂)
      have h' : H.presheaf.map (homOfLE (closedOpen_mono i inf_le_left)).op (sf' j₁) =
          H.presheaf.map (homOfLE (closedOpen_mono i inf_le_right)).op (sf' j₂) := h
      have hl : H.presheaf.map (homOfLE inf_le_left).op (sf' j₁) =
          H.presheaf.map (eqToHom hinf.symm).op
            (H.presheaf.map (homOfLE (closedOpen_mono i inf_le_left)).op (sf' j₁)) := by
        rw [← CategoryTheory.Functor.map_comp_apply]; rfl
      have hr : H.presheaf.map (homOfLE inf_le_right).op (sf' j₂) =
          H.presheaf.map (eqToHom hinf.symm).op
            (H.presheaf.map (homOfLE (closedOpen_mono i inf_le_right)).op (sf' j₂)) := by
        rw [← CategoryTheory.Functor.map_comp_apply]; rfl
      rw [hl, hr, h']
    obtain ⟨s, hs, huniq⟩ := hH (fun j ↦ closedOpen i (U j)) sf' hcomp
    refine ⟨H.presheaf.map (eqToHom hsup).op s, fun j ↦ ?_, fun y hy ↦ ?_⟩
    · change H.presheaf.map (homOfLE (closedOpen_mono i (le_iSup U j))).op
        (H.presheaf.map (eqToHom hsup).op s) = sf' j
      rw [← CategoryTheory.Functor.map_comp_apply]
      exact hs j
    · let y' : Γ(H, closedOpen i (⨆ j, U j)) := y
      have hy' : H.presheaf.map (eqToHom hsup.symm).op y' = s := by
        apply huniq
        intro j
        change H.presheaf.map (TopologicalSpace.Opens.leSupr (fun j ↦ closedOpen i (U j)) j).op
            (H.presheaf.map (eqToHom hsup.symm).op y') = sf' j
        rw [← CategoryTheory.Functor.map_comp_apply]
        exact hy j
      change y' = H.presheaf.map (eqToHom hsup).op s
      rw [← hy', ← CategoryTheory.Functor.map_comp_apply]
      exact (ConcreteCategory.congr_hom (H.presheaf.map_id _) y').symm
  · rw [not_nonempty_iff] at hne
    have hbot : (⨆ j, U j) = ⊥ := iSup_of_empty U
    have hsub : Subsingleton Γ(H, closedOpen i (⨆ j, U j)) := by
      rw [hbot, closedOpen_bot]
      exact subsingleton_ihom_of_le_complRange i G le_rfl
    exact ⟨0, fun j ↦ hne.elim j, fun y _ ↦ hsub.elim y 0⟩

include i hi in
/-- The upper-shriek functor `i^b : P.Modules ⥤ X.Modules` for a closed immersion `i : X ⟶ P`,
constructed directly without sheafification. -/
def closedShriekZero : P.Modules ⥤ X.Modules where
  obj G := ⟨closedShriekZeroPresheaf i G, closedShriekZeroPresheaf_isSheaf i G⟩
  map {G₁ G₂} α := ⟨{
    app := fun U ↦
      let _ : Module (X.ringCatSheaf.obj.obj U)
          Γ((ihom (pushStruct i)).obj G₁, closedOpen i U.unop) :=
        closedShriekZeroModule i G₁ U.unop
      let _ : Module (X.ringCatSheaf.obj.obj U)
          Γ((ihom (pushStruct i)).obj G₂, closedOpen i U.unop) :=
        closedShriekZeroModule i G₂ U.unop
      ModuleCat.homMk
        (((ihom (pushStruct i)).map α).app (closedOpen i U.unop))
        (fun b ↦ by
          apply AddCommGrpCat.hom_ext
          refine AddMonoidHom.ext fun s ↦ Eq.symm ?_
          let b' : Γ(X, U.unop) := b
          let s' : Γ((ihom (pushStruct i)).obj G₁, closedOpen i U.unop) := s
          apply (modIhomEquiv (pushStruct i) G₂ (closedOpen i U.unop)).injective
          change modIhomEquiv (pushStruct i) G₂ (closedOpen i U.unop)
              (((ihom (pushStruct i)).map α).app (closedOpen i U.unop)
                (shriekSmul i G₁ U.unop b' s')) =
            modIhomEquiv (pushStruct i) G₂ (closedOpen i U.unop)
              (shriekSmul i G₂ U.unop b'
                (((ihom (pushStruct i)).map α).app (closedOpen i U.unop) s'))
          rw [modIhomEquiv_ihom_map_app, modIhomEquiv_shriekSmul, modIhomEquiv_shriekSmul,
            modIhomEquiv_ihom_map_app, Category.assoc])
    naturality := fun {U V} f ↦ by
      ext s
      exact PresheafOfModules.naturality_apply ((ihom (pushStruct i)).map α).val
        (homOfLE (closedOpen_mono i (leOfHom f.unop))).op s }⟩
  map_id G := by
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    have h := (ihom (pushStruct i)).map_id G
    exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app (closedOpen i U)) h) s
  map_comp α β := by
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    have h := (ihom (pushStruct i)).map_comp α β
    exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app (closedOpen i U)) h) s

private lemma closedShriekZero_map_app {G₁ G₂ : P.Modules} (α : G₁ ⟶ G₂) (U : X.Opens)
    (s : Γ((ihom (pushStruct i)).obj G₁, closedOpen i U)) :
    ((closedShriekZero i).map α).app U s =
      ((ihom (pushStruct i)).map α).app (closedOpen i U) s :=
  rfl

private def pushforwardShriekMkHom (M : X.Modules) (G : P.Modules)
    (φ : (Scheme.Modules.pushforward i).obj M ⟶ G) (U : X.Opens) (m : Γ(M, U)) :
    modOver (pushStruct i) (closedOpen i U) ⟶ modOver G (closedOpen i U) :=
  ⟨{ app := fun W ↦
      let hle : i ⁻¹ᵁ W.unop.left ≤ U :=
        preimage_le_of_le_closedOpen i U (leOfHom W.unop.hom)
      let fW : Γ(M, i ⁻¹ᵁ W.unop.left) →+ Γ(G, W.unop.left) :=
        (φ.app W.unop.left).hom
      let g : Γ(X, i ⁻¹ᵁ W.unop.left) →+ Γ(G, W.unop.left) :=
        { toFun := fun r ↦ fW (r • M.presheaf.map (homOfLE hle).op m)
          map_zero' := by rw [zero_smul, map_zero]
          map_add' := fun r₁ r₂ ↦ by rw [add_smul, map_add] }
      ModuleCat.homMk (AddCommGrpCat.ofHom g)
        (fun a ↦ by
          apply AddCommGrpCat.hom_ext
          refine AddMonoidHom.ext fun (r : Γ(X, i ⁻¹ᵁ W.unop.left)) ↦ Eq.symm ?_
          have h := Scheme.Modules.Hom.app_smul φ a
            (r • M.presheaf.map (homOfLE hle).op m)
          exact (congrArg fW (mul_smul (i.app W.unop.left a) r
            (M.presheaf.map (homOfLE hle).op m))).trans h)
     naturality := fun {W₁ W₂} f ↦ by
      ext (r : Γ(X, i ⁻¹ᵁ W₁.unop.left))
      have hle₁ : i ⁻¹ᵁ W₁.unop.left ≤ U :=
        preimage_le_of_le_closedOpen i U (leOfHom W₁.unop.hom)
      have hnat := PresheafOfModules.naturality_apply φ.val f.unop.left.op
        (r • M.presheaf.map (homOfLE hle₁).op m)
      refine (congrArg (φ.app W₂.unop.left) ?_).trans hnat
      let g : i ⁻¹ᵁ W₂.unop.left ⟶ i ⁻¹ᵁ W₁.unop.left :=
        homOfLE (Scheme.Hom.preimage_mono i (leOfHom f.unop.left))
      have hle₂ : i ⁻¹ᵁ W₂.unop.left ≤ U :=
        preimage_le_of_le_closedOpen i U (leOfHom W₂.unop.hom)
      change (X.presheaf.map g.op r) • M.presheaf.map (homOfLE hle₂).op m =
        M.presheaf.map g.op (r • M.presheaf.map (homOfLE hle₁).op m)
      rw [Scheme.Modules.map_smul, ← CategoryTheory.Functor.map_comp_apply]
      rfl }⟩

private lemma pushforwardShriekMkHom_app (M : X.Modules) (G : P.Modules)
    (φ : (Scheme.Modules.pushforward i).obj M ⟶ G) (U : X.Opens) (m : Γ(M, U))
    {W : P.Opens} (h : W ⟶ closedOpen i U) (r : Γ(X, i ⁻¹ᵁ W)) :
    ((pushforwardShriekMkHom i M G φ U m).val.app (op (Over.mk h))) r =
      φ.app W (r • M.presheaf.map
        (homOfLE (preimage_le_of_le_closedOpen i U (leOfHom h))).op m) :=
  rfl

private def pushforwardShriekTo (M : X.Modules) (G : P.Modules)
    (φ : (Scheme.Modules.pushforward i).obj M ⟶ G) :
    M ⟶ (closedShriekZero i).obj G :=
  ⟨{ app := fun U ↦
      let _ : Module (X.ringCatSheaf.obj.obj U)
          Γ((ihom (pushStruct i)).obj G, closedOpen i U.unop) :=
        closedShriekZeroModule i G U.unop
      let gU : Γ(M, U.unop) →+ Γ((ihom (pushStruct i)).obj G, closedOpen i U.unop) :=
        { toFun := fun m ↦
            (modIhomEquiv (pushStruct i) G (closedOpen i U.unop)).symm
              (pushforwardShriekMkHom i M G φ U.unop m)
          map_zero' := by
            apply (modIhomEquiv (pushStruct i) G (closedOpen i U.unop)).injective
            rw [Equiv.apply_symm_apply, modIhomEquiv_zero]
            ext ⟨W, ⟨⟨⟩⟩, h⟩ (r : Γ(X, i ⁻¹ᵁ W))
            let fW : Γ(M, i ⁻¹ᵁ W) →+ Γ(G, W) := (φ.app W).hom
            let res : Γ(M, U.unop) →+ Γ(M, i ⁻¹ᵁ W) :=
              (M.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i U.unop (leOfHom h))).op).hom
            change fW (r • res 0) = 0
            rw [map_zero, smul_zero, map_zero]
          map_add' := fun m₁ m₂ ↦ by
            apply (modIhomEquiv (pushStruct i) G (closedOpen i U.unop)).injective
            rw [Equiv.apply_symm_apply, modIhomEquiv_add, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]
            ext ⟨W, ⟨⟨⟩⟩, h⟩ (r : Γ(X, i ⁻¹ᵁ W))
            let fW : Γ(M, i ⁻¹ᵁ W) →+ Γ(G, W) := (φ.app W).hom
            let res : Γ(M, U.unop) →+ Γ(M, i ⁻¹ᵁ W) :=
              (M.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i U.unop (leOfHom h))).op).hom
            change fW (r • res (m₁ + m₂)) = fW (r • res m₁) + fW (r • res m₂)
            rw [map_add, smul_add, map_add] }
      ModuleCat.homMk (AddCommGrpCat.ofHom gU)
        (fun b ↦ by
          apply AddCommGrpCat.hom_ext
          refine AddMonoidHom.ext fun (m : Γ(M, U.unop)) ↦ Eq.symm ?_
          let b' : Γ(X, U.unop) := b
          apply (modIhomEquiv (pushStruct i) G (closedOpen i U.unop)).injective
          change modIhomEquiv (pushStruct i) G (closedOpen i U.unop)
              ((modIhomEquiv (pushStruct i) G (closedOpen i U.unop)).symm
                (pushforwardShriekMkHom i M G φ U.unop (b' • m))) =
            modIhomEquiv (pushStruct i) G (closedOpen i U.unop)
              (shriekSmul i G U.unop b'
                ((modIhomEquiv (pushStruct i) G (closedOpen i U.unop)).symm
                  (pushforwardShriekMkHom i M G φ U.unop m)))
          rw [Equiv.apply_symm_apply, modIhomEquiv_shriekSmul, Equiv.apply_symm_apply]
          ext ⟨W, ⟨⟨⟩⟩, h⟩ (r : Γ(X, i ⁻¹ᵁ W))
          let fW : Γ(M, i ⁻¹ᵁ W) →+ Γ(G, W) := (φ.app W).hom
          let hle : i ⁻¹ᵁ W ≤ U.unop := preimage_le_of_le_closedOpen i U.unop (leOfHom h)
          change fW (r • M.presheaf.map (homOfLE hle).op (b' • m)) =
            fW ((X.presheaf.map (homOfLE hle).op b' * r) • M.presheaf.map (homOfLE hle).op m)
          rw [Scheme.Modules.map_smul, smul_smul, mul_comm])
     naturality := fun {U V} f ↦ by
      ext (m : Γ(M, U.unop))
      apply (modIhomEquiv (pushStruct i) G (closedOpen i V.unop)).injective
      ext ⟨W, ⟨⟨⟩⟩, h⟩ (r : Γ(X, i ⁻¹ᵁ W))
      let sV := (modIhomEquiv (pushStruct i) G (closedOpen i V.unop)).symm
        (pushforwardShriekMkHom i M G φ V.unop (M.presheaf.map f m))
      let sU := (modIhomEquiv (pushStruct i) G (closedOpen i U.unop)).symm
        (pushforwardShriekMkHom i M G φ U.unop m)
      have hLHS' : modIhomEquiv (pushStruct i) G (closedOpen i V.unop) sV =
          pushforwardShriekMkHom i M G φ V.unop (M.presheaf.map f m) :=
        Equiv.apply_symm_apply _ _
      have hRHS' : modIhomEquiv (pushStruct i) G (closedOpen i U.unop) sU =
          pushforwardShriekMkHom i M G φ U.unop m :=
        Equiv.apply_symm_apply _ _
      refine (congrArg (fun ψ ↦ (ψ.val.app (op (Over.mk h))) r) hLHS').trans ?_
      refine Eq.trans ?_ (modIhomEquiv_map_app (pushStruct i) G sU
        (homOfLE (closedOpen_mono i (leOfHom f.unop))) h r).symm
      refine Eq.trans ?_ (congrArg (fun ψ ↦ (ψ.val.app
        (op (Over.mk (h ≫ homOfLE (closedOpen_mono i (leOfHom f.unop)))))) r) hRHS').symm
      let fW : Γ(M, i ⁻¹ᵁ W) →+ Γ(G, W) := (φ.app W).hom
      have hW : W ≤ closedOpen i V.unop := leOfHom h
      have hW' : W ≤ closedOpen i U.unop :=
        leOfHom (h ≫ homOfLE (closedOpen_mono i (leOfHom f.unop)))
      change fW (r • M.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i V.unop hW)).op
          (M.presheaf.map f m)) =
        fW (r • M.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i U.unop hW')).op m)
      rw [← CategoryTheory.Functor.map_comp_apply]
      rfl }⟩

private lemma pushforwardShriekTo_app_val (M : X.Modules) (G : P.Modules)
    (φ : (Scheme.Modules.pushforward i).obj M ⟶ G) (U : X.Opens) (m : Γ(M, U))
    {W : P.Opens} (h : W ⟶ closedOpen i U) (r : Γ(X, i ⁻¹ᵁ W)) :
    ((modIhomEquiv (pushStruct i) G (closedOpen i U)
      ((pushforwardShriekTo i M G φ).app U m)).val.app (op (Over.mk h))) r =
      φ.app W (r • M.presheaf.map
        (homOfLE (preimage_le_of_le_closedOpen i U (leOfHom h))).op m) := by
  have heq : modIhomEquiv (pushStruct i) G (closedOpen i U)
      ((pushforwardShriekTo i M G φ).app U m) =
      pushforwardShriekMkHom i M G φ U m :=
    Equiv.apply_symm_apply _ _
  exact (congrArg (fun ψ ↦ (ψ.val.app (op (Over.mk h))) r) heq).trans
    (pushforwardShriekMkHom_app i M G φ U m h r)

private def pushforwardShriekFrom (M : X.Modules) (G : P.Modules)
    (ψ : M ⟶ (closedShriekZero i).obj G) :
    (Scheme.Modules.pushforward i).obj M ⟶ G :=
  ⟨{ app := fun V ↦
      let ψV : Γ(M, i ⁻¹ᵁ V.unop) →+
          Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ V.unop)) :=
        (ψ.app (i ⁻¹ᵁ V.unop)).hom
      let gV : Γ(M, i ⁻¹ᵁ V.unop) →+ Γ(G, V.unop) :=
        { toFun := fun m ↦
            ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V.unop)) (ψV m)).val.app
              (op (Over.mk (homOfLE (le_closedOpen_preimage i V.unop)))))
                (1 : Γ(X, i ⁻¹ᵁ V.unop))
          map_zero' := by
            rw [map_zero, modIhomEquiv_zero]
            rfl
          map_add' := fun m₁ m₂ ↦ by
            rw [map_add, modIhomEquiv_add]
            rfl }
      ModuleCat.homMk (AddCommGrpCat.ofHom gV)
        (fun a ↦ by
          apply AddCommGrpCat.hom_ext
          refine AddMonoidHom.ext fun (m : Γ(M, i ⁻¹ᵁ V.unop)) ↦ Eq.symm ?_
          let a' : Γ(P, V.unop) := a
          let s' : Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ V.unop)) :=
            ψ.app (i ⁻¹ᵁ V.unop) m
          have hsm : ψV ((i.app V.unop a') • m) =
              shriekSmul i G (i ⁻¹ᵁ V.unop) (i.app V.unop a') s' :=
            Scheme.Modules.Hom.app_smul ψ (i.app V.unop a') m
          change ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V.unop))
              (ψV ((i.app V.unop a') • m))).val.app
                (op (Over.mk (homOfLE (le_closedOpen_preimage i V.unop)))))
              (1 : Γ(X, i ⁻¹ᵁ V.unop)) = _
          rw [hsm, modIhomEquiv_shriekSmul]
          let l := (modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V.unop)) s').val.app
            (op (Over.mk (homOfLE (le_closedOpen_preimage i V.unop))))
          let aO : (P.ringCatSheaf.over (closedOpen i (i ⁻¹ᵁ V.unop))).obj.obj
              (op (Over.mk (homOfLE (le_closedOpen_preimage i V.unop)))) := a'
          let oneX : (modOver (pushStruct i) (closedOpen i (i ⁻¹ᵁ V.unop))).val.obj
              (op (Over.mk (homOfLE (le_closedOpen_preimage i V.unop)))) :=
            (1 : Γ(X, i ⁻¹ᵁ V.unop))
          have hid : X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i (i ⁻¹ᵁ V.unop)
              (le_closedOpen_preimage i V.unop))).op (i.app V.unop a') *
                (1 : Γ(X, i ⁻¹ᵁ V.unop)) = aO • oneX :=
            congrArg (· * (1 : Γ(X, i ⁻¹ᵁ V.unop)))
              (ConcreteCategory.congr_hom (X.presheaf.map_id _) (i.app V.unop a'))
          exact (congrArg l.hom hid).trans (l.hom.map_smul aO oneX))
     naturality := fun {V₁ V₂} f ↦ by
      ext (m : Γ(M, i ⁻¹ᵁ V₁.unop))
      let s₁ : Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ V₁.unop)) :=
        ψ.app (i ⁻¹ᵁ V₁.unop) m
      let φ := modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V₁.unop)) s₁
      have hφnat := PresheafOfModules.naturality_apply φ.val
        (Over.homMk f.unop (Subsingleton.elim _ _) :
          Over.mk (homOfLE ((leOfHom f.unop).trans (le_closedOpen_preimage i V₁.unop))) ⟶
            Over.mk (homOfLE (le_closedOpen_preimage i V₁.unop))).op
        (1 : Γ(X, i ⁻¹ᵁ V₁.unop))
      have hψnat : (ψ.app (i ⁻¹ᵁ V₂.unop) (M.presheaf.map
            (homOfLE (Scheme.Hom.preimage_mono i (leOfHom f.unop))).op m) :
            Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ V₂.unop))) =
          ((ihom (pushStruct i)).obj G).presheaf.map
            (homOfLE (closedOpen_mono i (Scheme.Hom.preimage_mono i (leOfHom f.unop)))).op s₁ :=
        PresheafOfModules.naturality_apply ψ.val
          (homOfLE (Scheme.Hom.preimage_mono i (leOfHom f.unop))).op m
      have hres := modIhomEquiv_map_app (pushStruct i) G s₁
        (homOfLE (closedOpen_mono i (Scheme.Hom.preimage_mono i (leOfHom f.unop))))
        (homOfLE (le_closedOpen_preimage i V₂.unop))
        (1 : Γ(X, i ⁻¹ᵁ V₂.unop))
      have h1 : X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono i (leOfHom f.unop))).op
          (1 : Γ(X, i ⁻¹ᵁ V₁.unop)) = (1 : Γ(X, i ⁻¹ᵁ V₂.unop)) := map_one _
      refine Eq.trans ?_ hφnat
      change ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V₂.unop))
          (ψ.app (i ⁻¹ᵁ V₂.unop) (M.presheaf.map
            (homOfLE (Scheme.Hom.preimage_mono i (leOfHom f.unop))).op m))).val.app
            (op (Over.mk (homOfLE (le_closedOpen_preimage i V₂.unop)))))
          (1 : Γ(X, i ⁻¹ᵁ V₂.unop)) = _
      rw [hψnat, hres]
      exact (congrArg (φ.val.app
        (op (Over.mk (homOfLE ((leOfHom f.unop).trans (le_closedOpen_preimage i V₁.unop))))))
          h1).symm }⟩

private lemma pushforwardShriek_left_inv (M : X.Modules) (G : P.Modules)
    (φ : (Scheme.Modules.pushforward i).obj M ⟶ G) :
    pushforwardShriekFrom i M G (pushforwardShriekTo i M G φ) = φ := by
  apply Scheme.Modules.hom_ext
  intro V
  refine ConcreteCategory.hom_ext _ _ fun (m : Γ(M, i ⁻¹ᵁ V)) ↦ ?_
  refine (pushforwardShriekTo_app_val i M G φ (i ⁻¹ᵁ V) m
    (homOfLE (le_closedOpen_preimage i V)) (1 : Γ(X, i ⁻¹ᵁ V))).trans ?_
  rw [one_smul]
  exact congrArg (φ.app V) (ConcreteCategory.congr_hom (M.presheaf.map_id _) m)

private lemma pushforwardShriek_right_inv (M : X.Modules) (G : P.Modules)
    (ψ : M ⟶ (closedShriekZero i).obj G) :
    pushforwardShriekTo i M G (pushforwardShriekFrom i M G ψ) = ψ := by
  apply Scheme.Modules.hom_ext
  intro U
  refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
  apply (modIhomEquiv (pushStruct i) G (closedOpen i U)).injective
  ext ⟨W, ⟨⟨⟩⟩, h⟩ (r : Γ(X, i ⁻¹ᵁ W))
  refine (pushforwardShriekTo_app_val i M G (pushforwardShriekFrom i M G ψ) U m h r).trans ?_
  have hWle : i ⁻¹ᵁ W ≤ U := preimage_le_of_le_closedOpen i U (leOfHom h)
  let sW : Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ W)) :=
    ψ.app (i ⁻¹ᵁ W) (M.presheaf.map (homOfLE hWle).op m)
  have hsm : (ψ.app (i ⁻¹ᵁ W) (r • M.presheaf.map (homOfLE hWle).op m) :
      Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ W))) =
      shriekSmul i G (i ⁻¹ᵁ W) r sW :=
    Scheme.Modules.Hom.app_smul ψ r (M.presheaf.map (homOfLE hWle).op m)
  change ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ W))
      (ψ.app (i ⁻¹ᵁ W) (r • M.presheaf.map (homOfLE hWle).op m))).val.app
        (op (Over.mk (homOfLE (le_closedOpen_preimage i W))))) (1 : Γ(X, i ⁻¹ᵁ W)) =
    ((modIhomEquiv (pushStruct i) G (closedOpen i U)
      (ψ.app U m)).val.app (op (Over.mk h))) r
  rw [hsm, modIhomEquiv_shriekSmul]
  let sU : Γ((ihom (pushStruct i)).obj G, closedOpen i U) := ψ.app U m
  have hψnat : sW = ((ihom (pushStruct i)).obj G).presheaf.map
      (homOfLE (closedOpen_mono i hWle)).op sU :=
    PresheafOfModules.naturality_apply ψ.val (homOfLE hWle).op m
  rw [hψnat]
  have hid : X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i (i ⁻¹ᵁ W)
      (le_closedOpen_preimage i W))).op r = r :=
    ConcreteCategory.congr_hom (X.presheaf.map_id _) r
  have harg : X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i (i ⁻¹ᵁ W)
      (le_closedOpen_preimage i W))).op r * (1 : Γ(X, i ⁻¹ᵁ W)) = r := by
    rw [hid, mul_one]
  exact (congrArg ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ W))
    (((ihom (pushStruct i)).obj G).presheaf.map
      (homOfLE (closedOpen_mono i hWle)).op sU)).val.app
      (op (Over.mk (homOfLE (le_closedOpen_preimage i W))))) harg).trans
    (modIhomEquiv_map_app (pushStruct i) G sU
      (homOfLE (closedOpen_mono i hWle))
      (homOfLE (le_closedOpen_preimage i W)) r)

private lemma pushforwardShriek_nat_left_symm {M₁ M₂ : X.Modules} {G : P.Modules}
    (f : M₁ ⟶ M₂) (ψ : M₂ ⟶ (closedShriekZero i).obj G) :
    pushforwardShriekFrom i M₁ G (f ≫ ψ) =
      (Scheme.Modules.pushforward i).map f ≫ pushforwardShriekFrom i M₂ G ψ := by
  apply Scheme.Modules.hom_ext
  intro V
  ext m
  rfl

private lemma pushforwardShriek_nat_right {M : X.Modules} {G₁ G₂ : P.Modules}
    (φ : (Scheme.Modules.pushforward i).obj M ⟶ G₁) (α : G₁ ⟶ G₂) :
    pushforwardShriekTo i M G₂ (φ ≫ α) =
      pushforwardShriekTo i M G₁ φ ≫ (closedShriekZero i).map α := by
  apply Scheme.Modules.hom_ext
  intro U
  refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
  apply (modIhomEquiv (pushStruct i) G₂ (closedOpen i U)).injective
  let s₁ : Γ((ihom (pushStruct i)).obj G₁, closedOpen i U) :=
    (pushforwardShriekTo i M G₁ φ).app U m
  have hR : modIhomEquiv (pushStruct i) G₂ (closedOpen i U)
      ((pushforwardShriekTo i M G₁ φ ≫ (closedShriekZero i).map α).app U m) =
      modIhomEquiv (pushStruct i) G₁ (closedOpen i U) s₁ ≫
        (modOverFunctor (closedOpen i U)).map α :=
    modIhomEquiv_ihom_map_app (pushStruct i) α (closedOpen i U) s₁
  refine Eq.trans ?_ hR.symm
  ext ⟨W, ⟨⟨⟩⟩, h⟩ (r : Γ(X, i ⁻¹ᵁ W))
  exact (pushforwardShriekTo_app_val i M G₂ (φ ≫ α) U m h r).trans
    (congrArg (α.app W) (pushforwardShriekTo_app_val i M G₁ φ U m h r).symm)

/-- Adjunction `Scheme.Modules.pushforward i ⊣ closedShriekZero i` for a closed immersion `i`. -/
def closedPushforwardShriekAdj :
    Scheme.Modules.pushforward i ⊣ closedShriekZero i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M G ↦
        { toFun := pushforwardShriekTo i M G
          invFun := pushforwardShriekFrom i M G
          left_inv := pushforwardShriek_left_inv i M G
          right_inv := pushforwardShriek_right_inv i M G }
      homEquiv_naturality_left_symm := fun f ψ ↦ pushforwardShriek_nat_left_symm i f ψ
      homEquiv_naturality_right := fun φ α ↦ pushforwardShriek_nat_right i φ α }

/-- `closedShriekZero i` preserves injective objects because its left adjoint `i_*` is exact. -/
instance instPreservesInjectiveObjectsClosedShriekZero :
    (closedShriekZero i).PreservesInjectiveObjects where
  injective_obj {G} hG := by
    have _ : PreservesFiniteLimits (Scheme.Modules.pushforward i) :=
      Functor.preservesFiniteLimits_of_preservesHomology (Scheme.Modules.pushforward i)
    exact Injective.injective_of_adjoint (closedPushforwardShriekAdj i) G

/-- `closedShriekZero i` is additive (as a right adjoint). -/
instance instAdditiveClosedShriekZero : (closedShriekZero i).Additive := by
  have _ : PreservesLimits (closedShriekZero i) :=
    (closedPushforwardShriekAdj i).rightAdjoint_preservesLimits
  exact (closedShriekZero i).additive_of_preserves_binary_products

/-- `closedShriekZero i` is `k`-linear when `i : X ⟶ P` is a morphism of `k`-schemes. -/
instance instLinearClosedShriekZero (k : Type u) [Field k]
    [Scheme.Over X (Spec (.of k))] [Scheme.Over P (Spec (.of k))]
    [i.IsOver (Spec (.of k))] :
    (closedShriekZero i).Linear k where
  map_smul {G₁ G₂} α c := by
    let rP : Γ(P, ⊤) := Scheme.Modules.baseRingToGlobalSections k P c
    let rX : Γ(X, ⊤) := Scheme.Modules.baseRingToGlobalSections k X c
    have hL : c • α = G₁.globalSectionsSmul rP ≫ α := rfl
    have hR : c • (closedShriekZero i).map α =
        ((closedShriekZero i).obj G₁).globalSectionsSmul rX ≫ (closedShriekZero i).map α := rfl
    rw [hL, hR, CategoryTheory.Functor.map_comp]
    congr 1
    apply Scheme.Modules.hom_ext
    intro U
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    let s' : Γ((ihom (pushStruct i)).obj G₁, closedOpen i U) := s
    have hLHS : ((closedShriekZero i).map (G₁.globalSectionsSmul rP)).app U s =
        P.presheaf.map (closedOpen i U).leTop.op rP • s' := by
      change ((ihom (pushStruct i)).map (G₁.globalSectionsSmul rP)).app (closedOpen i U) s' = _
      rw [Scheme.Modules.ihom_map_globalSectionsSmul]
      exact ConcreteCategory.congr_hom
        (Scheme.Modules.globalSectionsSmul_app ((ihom (pushStruct i)).obj G₁) rP (closedOpen i U))
        s'
    have hRHS : (((closedShriekZero i).obj G₁).globalSectionsSmul rX).app U s =
        shriekSmul i G₁ U (X.presheaf.map U.leTop.op rX) s' :=
      ConcreteCategory.congr_hom
        (Scheme.Modules.globalSectionsSmul_app ((closedShriekZero i).obj G₁) rX U) s
    apply (modIhomEquiv (pushStruct i) G₁ (closedOpen i U)).injective
    change modIhomEquiv (pushStruct i) G₁ (closedOpen i U)
        (((closedShriekZero i).map (G₁.globalSectionsSmul rP)).app U s) =
      modIhomEquiv (pushStruct i) G₁ (closedOpen i U)
        ((((closedShriekZero i).obj G₁).globalSectionsSmul rX).app U s)
    rw [hLHS, hRHS, modIhomEquiv_shriekSmul]
    ext ⟨W, ⟨⟨⟩⟩, h⟩ (m : Γ(pushStruct i, W))
    change ((modIhomEquiv (pushStruct i) G₁ (closedOpen i U)
        (P.presheaf.map (closedOpen i U).leTop.op rP • s')).val.app (op (Over.mk h))) m = _
    rw [modIhomEquiv_smul_app]
    let l := (modIhomEquiv (pushStruct i) G₁ (closedOpen i U) s').val.app (op (Over.mk h))
    have hc : P.presheaf.map h.op (P.presheaf.map (closedOpen i U).leTop.op rP) =
        P.presheaf.map W.leTop.op rP := by
      rw [← CategoryTheory.Functor.map_comp_apply]; rfl
    let aP : (P.ringCatSheaf.over (closedOpen i U)).obj.obj (op (Over.mk h)) :=
      P.presheaf.map W.leTop.op rP
    refine (congrArg (fun r ↦ (G₁.smul r).asHom (l m)) hc).trans
      ((l.hom.map_smul aP m).symm.trans (congrArg l ?_))
    let m' : Γ(X, i ⁻¹ᵁ W) := m
    have hW : W ≤ closedOpen i U := leOfHom h
    change i.app W (P.presheaf.map W.leTop.op rP) * m' =
      X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i U hW)).op
        (X.presheaf.map U.leTop.op rX) * m'
    congr 1
    have h1 := Scheme.Modules.app_baseRingToStructurePresheaf k i W c
    have h2 : P.presheaf.map W.leTop.op rP = ((P.baseRingToStructurePresheaf k).app (op W)) c := by
      rw [Scheme.baseRingToStructurePresheaf_app]; rfl
    have h3 : X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i U hW)).op
        (X.presheaf.map U.leTop.op rX) =
        ((X.baseRingToStructurePresheaf k).app (op (i ⁻¹ᵁ W))) c := by
      rw [Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply,
        CommRingCat.ofHom_apply, ← CategoryTheory.Functor.map_comp_apply]; rfl
    rw [h2, h3, h1]

/-! #### Coherence of `restrictPullbackNatIso` and Chart Identification for `i^b` -/

private lemma conjugateEquiv_leftAdjointUniq_inv {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {L₁ L₂ : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) :
    conjugateEquiv adj₁ adj₂ (Adjunction.leftAdjointUniq adj₁ adj₂).inv = 𝟙 R := by
  ext d
  apply (adj₂.homEquiv (R.obj d) d).symm.injective
  rw [Adjunction.homEquiv_counit, conjugateEquiv_counit, Adjunction.homEquiv_counit,
    NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Adjunction.leftAdjointUniq_inv_app, Adjunction.leftAdjointUniq_hom_app_counit]

/-- Coherence between `restrictFunctorIsoPullback`, `pullbackComp`, and `restrictFunctorComp`. -/
lemma restrictFunctorIsoPullback_comp {Y₁ Y₂ Y₃ : Scheme.{u}}
    (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃)
    [IsOpenImmersion f] [IsOpenImmersion g] (M : Y₃.Modules) :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app
        ((Scheme.Modules.restrictFunctor g).obj M) ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M) ≫
      (Scheme.Modules.pullbackComp f g).hom.app M ≫
      (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).inv.app M =
    (Scheme.Modules.restrictFunctorComp f g).inv.app M := by
  let aRf := Scheme.Modules.restrictAdjunction f
  let aRg := Scheme.Modules.restrictAdjunction g
  let aRfg := Scheme.Modules.restrictAdjunction (f ≫ g)
  let aPf := Scheme.Modules.pullbackPushforwardAdjunction f
  let aPg := Scheme.Modules.pullbackPushforwardAdjunction g
  let aPfg := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let eL : Scheme.Modules.restrictFunctor (f ≫ g) ≅
      Scheme.Modules.restrictFunctor g ⋙ Scheme.Modules.restrictFunctor f :=
    Scheme.Modules.restrictFunctorIsoPullback (f ≫ g) ≪≫
      (Scheme.Modules.pullbackComp f g).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).symm
        (Scheme.Modules.pullback f) ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.restrictFunctor g)
        (Scheme.Modules.restrictFunctorIsoPullback f).symm
  suffices h : eL.hom = (Scheme.Modules.restrictFunctorComp f g).hom by
    have hinv : eL.inv = (Scheme.Modules.restrictFunctorComp f g).inv := by
      rw [← cancel_epi eL.hom, Iso.hom_inv_id, h, Iso.hom_inv_id]
    have hm := congrArg (fun τ ↦ τ.app M) hinv
    simpa only [eL, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.assoc] using hm
  apply (conjugateEquiv (aRg.comp aRf) aRfg).injective
  have hL : conjugateEquiv (aRg.comp aRf) aRfg eL.hom =
      (Scheme.Modules.pushforwardComp f g).hom := by
    have h1 : conjugateEquiv (aRg.comp aRf) (aRg.comp aPf)
        (Functor.whiskerLeft (Scheme.Modules.restrictFunctor g)
          (Scheme.Modules.restrictFunctorIsoPullback f).inv) = 𝟙 _ := by
      rw [conjugateEquiv_whiskerLeft]
      change Functor.whiskerRight (conjugateEquiv aRf aPf
        (Adjunction.leftAdjointUniq aRf aPf).inv) (Scheme.Modules.pushforward g) = 𝟙 _
      rw [conjugateEquiv_leftAdjointUniq_inv]
      rfl
    have h2 : conjugateEquiv (aRg.comp aPf) (aPg.comp aPf)
        (Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).inv
          (Scheme.Modules.pullback f)) = 𝟙 _ := by
      rw [conjugateEquiv_whiskerRight]
      change Functor.whiskerLeft (Scheme.Modules.pushforward f) (conjugateEquiv aRg aPg
        (Adjunction.leftAdjointUniq aRg aPg).inv) = 𝟙 _
      rw [conjugateEquiv_leftAdjointUniq_inv]
      rfl
    have h3 : conjugateEquiv (aPg.comp aPf) aPfg (Scheme.Modules.pullbackComp f g).inv =
        (Scheme.Modules.pushforwardComp f g).hom :=
      Scheme.Modules.conjugateEquiv_pullbackComp_inv f g
    have h4 : conjugateEquiv aPfg aRfg (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).hom =
        𝟙 _ := by
      change conjugateEquiv aPfg aRfg (Adjunction.leftAdjointUniq aPfg aRfg).inv = 𝟙 _
      exact conjugateEquiv_leftAdjointUniq_inv aPfg aRfg
    dsimp only [eL, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    rw [← conjugateEquiv_comp _ aPfg, h4, Category.comp_id,
      ← conjugateEquiv_comp _ (aPg.comp aPf), h3,
      ← conjugateEquiv_comp _ (aRg.comp aPf), h2, Category.comp_id,
      h1, Category.id_comp]
  have hR : conjugateEquiv (aRg.comp aRf) aRfg (Scheme.Modules.restrictFunctorComp f g).hom =
      (Scheme.Modules.pushforwardComp f g).hom := by
    ext N : 2
    apply (aRfg.homEquiv ((Scheme.Modules.pushforward f ⋙
      Scheme.Modules.pushforward g).obj N) N).symm.injective
    rw [Adjunction.homEquiv_counit, conjugateEquiv_counit, Adjunction.homEquiv_counit]
    apply Scheme.Modules.hom_ext
    intro U
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      Adjunction.comp_counit_app, Scheme.Modules.Hom.comp_app]
    change N.presheaf.map (eqToHom (congrArg (fun W ↦ f ⁻¹ᵁ (g ⁻¹ᵁ W))
        (Scheme.Hom.comp_image f g U).symm)).op ≫
      N.presheaf.map (eqToHom
        (congrArg (f ⁻¹ᵁ ·) (g.preimage_image_eq (f ''ᵁ U)).symm)).op ≫
      N.presheaf.map (eqToHom (f.preimage_image_eq U).symm).op =
      𝟙 _ ≫ N.presheaf.map (eqToHom ((f ≫ g).preimage_image_eq U).symm).op
    rw [Category.id_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  exact hL.trans hR.symm

private lemma restrictPullbackNatIso_eq_aux {Y₁ Y₂ Y₃ : Scheme.{u}}
    (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) (w : Y₁ ⟶ Y₃)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion w]
    (hc : f ≫ g = w)
    (r : Scheme.Modules.restrictFunctor g ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.restrictFunctor w)
    (M : Y₃.Modules)
    (hr : r.hom.app M =
      (Scheme.Modules.pullback f).map
          ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M) ≫
        (Scheme.Modules.pullbackComp f g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hc).hom.app M ≫
        (Scheme.Modules.restrictFunctorIsoPullback w).inv.app M) :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (M.restrict g) ≫
      r.hom.app M =
    (Scheme.Modules.restrictFunctorComp f g).inv.app M ≫
      (Scheme.Modules.restrictFunctorCongr hc).hom.app M := by
  rw [hr]
  subst hc
  have h1 : (Scheme.Modules.pullbackCongr (rfl : f ≫ g = _)).hom.app M = 𝟙 _ := rfl
  have h2 : (Scheme.Modules.restrictFunctorCongr (rfl : f ≫ g = _)).hom.app M = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    exact ConcreteCategory.congr_hom (M.presheaf.map_id _) s
  rw [h1, h2, Category.id_comp, Category.comp_id]
  exact restrictFunctorIsoPullback_comp f g M

private lemma restrictPullbackNatIso_eq {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1) (M : P.Modules)
    [IsOpenImmersion (Spec.map (P.presheaf.map (homOfLE hV'V).op))] :
    let φ := P.presheaf.map (homOfLE hV'V).op
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).hom.app
        (M.restrict (affOf V).fromSpec) ≫
      (restrictPullbackNatIso hV'V).hom.app M =
    (Scheme.Modules.restrictFunctorComp (Spec.map φ) (affOf V).fromSpec).inv.app M ≫
      (Scheme.Modules.restrictFunctorCongr
        ((affOf V).map_fromSpec (affOf V') (homOfLE hV'V).op)).hom.app M :=
  restrictPullbackNatIso_eq_aux (Spec.map (P.presheaf.map (homOfLE hV'V).op))
    (affOf V).fromSpec (affOf V').fromSpec
    ((affOf V).map_fromSpec (affOf V') (homOfLE hV'V).op)
    (restrictPullbackNatIso hV'V) M (restrictPullbackNatIso_hom_app hV'V M)

/-- Restriction of sections from `closedOpen i (i ⁻¹ᵁ V)` to `V` is an additive bijection for
`𝓗om(i_* 𝒪_X, G)`. -/
private def shriekZeroPreimageEquiv (V : P.Opens) (G : P.Modules) :
    Γ((closedShriekZero i).obj G, i ⁻¹ᵁ V) ≃+ Γ((ihom (pushStruct i)).obj G, V) := by
  let H := (ihom (pushStruct i)).obj G
  let res : Γ(H, closedOpen i (i ⁻¹ᵁ V)) →+ Γ(H, V) :=
    (H.presheaf.map (homOfLE (le_closedOpen_preimage i V)).op).hom
  have hcov : closedOpen i (i ⁻¹ᵁ V) = V ⊔ complRange i := closedOpen_preimage_eq_sup i V
  let U : ULift.{u} Bool → P.Opens := fun b ↦ if b.down then V else complRange i
  have hU : closedOpen i (i ⁻¹ᵁ V) = ⨆ b, U b := by
    rw [hcov, iSup_ulift, iSup_bool_eq]; rfl
  have hsubC : Subsingleton Γ(H, complRange i) :=
    subsingleton_ihom_of_le_complRange i G le_rfl
  refine AddEquiv.ofBijective res ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero res).mpr fun s hs ↦ ?_
    have hH := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing H.presheaf).mp H.isSheaf
    have hcomp : TopCat.Presheaf.IsCompatible H.presheaf U
        (fun b ↦ H.presheaf.map (homOfLE (hU.symm ▸ le_iSup U b)).op s) := fun b₁ b₂ ↦ by
      rw [← CategoryTheory.Functor.map_comp_apply, ← CategoryTheory.Functor.map_comp_apply]; rfl
    obtain ⟨_, _, huniq⟩ := hH U _ hcomp
    have hs' : H.presheaf.map (eqToHom hU.symm).op s = 0 := by
      refine (huniq _ (fun b ↦ ?_)).trans (huniq 0 (fun b ↦ ?_)).symm
      · rw [← CategoryTheory.Functor.map_comp_apply]; rfl
      · rcases b with ⟨b⟩
        cases b with
        | true => exact (map_zero _).trans hs.symm
        | false => exact hsubC.elim _ _
    have hs'' := congrArg (H.presheaf.map (eqToHom hU).op) hs'
    rw [← CategoryTheory.Functor.map_comp_apply, map_zero] at hs''
    exact (ConcreteCategory.congr_hom (H.presheaf.map_id _) s).symm.trans hs''
  · intro t
    have hH := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing H.presheaf).mp H.isSheaf
    let sf : ∀ b : ULift.{u} Bool, Γ(H, U b) := fun b ↦
      match b with | ⟨true⟩ => t | ⟨false⟩ => 0
    have hcomp : TopCat.Presheaf.IsCompatible H.presheaf U sf := by
      rintro ⟨b₁⟩ ⟨b₂⟩
      cases b₁ <;> cases b₂
      · exact (subsingleton_ihom_of_le_complRange i G inf_le_left).elim _ _
      · exact (subsingleton_ihom_of_le_complRange i G inf_le_left).elim _ _
      · exact (subsingleton_ihom_of_le_complRange i G inf_le_right).elim _ _
      · rfl
    obtain ⟨s, hs, _⟩ := hH U sf hcomp
    refine ⟨H.presheaf.map (eqToHom hU).op s, ?_⟩
    change H.presheaf.map (homOfLE (le_closedOpen_preimage i V)).op
      (H.presheaf.map (eqToHom hU).op s) = t
    rw [← CategoryTheory.Functor.map_comp_apply]
    exact hs ⟨true⟩

private lemma shriekZeroPreimageEquiv_apply (V : P.Opens) (G : P.Modules)
    (s : Γ((closedShriekZero i).obj G, i ⁻¹ᵁ V)) :
    shriekZeroPreimageEquiv i V G s =
      ((ihom (pushStruct i)).obj G).presheaf.map (homOfLE (le_closedOpen_preimage i V)).op s :=
  rfl

private lemma openImmersion_image_comp_eq {Y₁ Y₂ Y₃ : Scheme.{u}}
    (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) (w : Y₁ ⟶ Y₃)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion w]
    (hc : f ≫ g = w) (W : Y₁.Opens) :
    w ''ᵁ W = g ''ᵁ (f ''ᵁ W) := by
  ext x
  change x ∈ w.base '' (W : Set _) ↔ x ∈ g.base '' (f.base '' (W : Set _))
  rw [← Set.image_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hc]

private lemma over_opens_ext {Y : Scheme.{u}} {U : Y.Opens} {O₁ O₂ : Over U}
    (h : O₁.left = O₂.left) : O₁ = O₂ := by
  rcases O₁ with ⟨l₁, ⟨⟨⟩⟩, h₁⟩
  rcases O₂ with ⟨l₂, ⟨⟨⟩⟩, h₂⟩
  subst h
  congr 1
  exact Subsingleton.elim _ _

private lemma over_hom_conj_eq {Y : Scheme.{u}} {U : Y.Opens} {M N : Y.Modules}
    (φ : modOver M U ⟶ modOver N U) {O₁ O₂ : Over U}
    (hO : O₁ = O₂) (m : Γ(M, O₁.left)) :
    N.presheaf.map (eqToHom (congrArg Over.left hO)).op
        ((φ.val.app (op O₂)) (M.presheaf.map (eqToHom (congrArg Over.left hO.symm)).op m)) =
      (φ.val.app (op O₁)) m := by
  subst hO
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

private def modOverFunctorEquiv {Y : Scheme.{u}} (U : Y.Opens) :
    modOverFunctor U ⋙ (Scheme.Modules.overEquiv U).functor ≅
      Scheme.Modules.restrictFunctor U.ι :=
  Scheme.Modules.overFunctorEquiv U

/-- Natural isomorphism between `overFunctor` composed with the equivalence to
`(Spec Γ(P, V)).Modules` and `restrictFunctor (affOf V).fromSpec`. -/
private def overToSpecNatIso (V : P.affineOpens) :
    modOverFunctor V.1 ⋙
        (Scheme.Modules.overEquiv V.1).functor ⋙
        Scheme.Modules.restrictFunctor (affOf V).isoSpec.inv ≅
      Scheme.Modules.restrictFunctor (affOf V).fromSpec :=
  Functor.isoWhiskerRight (modOverFunctorEquiv V.1)
      (Scheme.Modules.restrictFunctor (affOf V).isoSpec.inv) ≪≫
    (Scheme.Modules.restrictFunctorComp (affOf V).isoSpec.inv V.1.ι).symm ≪≫
    Scheme.Modules.restrictFunctorCongr (IsAffineOpen.isoSpec_inv_ι (affOf V))

private lemma overEquivalence_inverse_left {Y : Scheme.{u}} (U : Y.Opens)
    (W₀ : U.toScheme.Opens) :
    ((TopologicalSpace.Opens.overEquivalence U).inverse.obj W₀).left = U.ι ''ᵁ W₀ := by
  ext x
  rfl

private lemma overEquiv_conj_app {Y : Scheme.{u}} (U : Y.Opens) (M N : Y.Modules)
    (φ : modOver M U ⟶ modOver N U) (W₀ : U.toScheme.Opens) (x : Γ(M, U.ι ''ᵁ W₀)) :
    (((modOverFunctorEquiv U).inv.app M ≫ (Scheme.Modules.overEquiv U).functor.map φ ≫
        (modOverFunctorEquiv U).hom.app N).app W₀) ((M.restrictAppIso U.ι W₀).inv x) =
      (N.restrictAppIso U.ι W₀).inv
        ((φ.val.app (op ((TopologicalSpace.Opens.overEquivalence U).inverse.obj W₀))) x) := by
  unfold modOverFunctorEquiv Scheme.Modules.overFunctorEquiv
  rfl

private lemma fromSpec_image_le (V : P.affineOpens) (W : (Spec Γ(P, V.1)).Opens) :
    (affOf V).fromSpec ''ᵁ W ≤ V.1 :=
  le_of_le_of_eq (Scheme.Hom.image_le_opensRange (affOf V).fromSpec W) (affOf V).opensRange_fromSpec

/-- Additive equivalence
`(modOver M V.1 ⟶ modOver N V.1) ≃+`
`(M.restrict (affOf V).fromSpec ⟶ N.restrict (affOf V).fromSpec)`. -/
private def overToSpecHomEquiv (V : P.affineOpens) (M N : P.Modules) :
    (modOver M V.1 ⟶ modOver N V.1) ≃+
      (M.restrict (affOf V).fromSpec ⟶ N.restrict (affOf V).fromSpec) := by
  let E : SheafOfModules (P.ringCatSheaf.over V.1) ≌ (Spec Γ(P, V.1)).Modules :=
    (Scheme.Modules.overEquiv V.1).trans
      (CategoryTheory.Equivalence.mk
        (Scheme.Modules.restrictFunctor (affOf V).isoSpec.inv)
        (Scheme.Modules.restrictFunctor (affOf V).isoSpec.hom)
        (Scheme.Modules.restrictFunctorInvCompHomIso (affOf V).isoSpec).symm
        (Scheme.Modules.restrictFunctorInvCompHomIso (affOf V).isoSpec.symm))
  have _ : PreservesLimits E.functor := E.symm.toAdjunction.rightAdjoint_preservesLimits
  have _ : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  let e1 : (modOver M V.1 ⟶ modOver N V.1) ≃+
      (E.functor.obj (modOver M V.1) ⟶ E.functor.obj (modOver N V.1)) :=
    { toFun := E.functor.map
      invFun := E.fullyFaithfulFunctor.preimage
      left_inv := fun f ↦ E.fullyFaithfulFunctor.preimage_map f
      right_inv := fun g ↦ E.fullyFaithfulFunctor.map_preimage g
      map_add' := fun f g ↦ E.functor.map_add }
  let eM : E.functor.obj (modOver M V.1) ≅ M.restrict (affOf V).fromSpec :=
    (overToSpecNatIso V).app M
  let eN : E.functor.obj (modOver N V.1) ≅ N.restrict (affOf V).fromSpec :=
    (overToSpecNatIso V).app N
  let e2 : (E.functor.obj (modOver M V.1) ⟶ E.functor.obj (modOver N V.1)) ≃+
      (M.restrict (affOf V).fromSpec ⟶ N.restrict (affOf V).fromSpec) :=
    { toFun := fun g ↦ eM.inv ≫ g ≫ eN.hom
      invFun := fun h ↦ eM.hom ≫ h ≫ eN.inv
      left_inv := fun g ↦ by
        dsimp only
        rw [← Category.assoc, ← Category.assoc, eM.hom_inv_id, Category.id_comp,
          Category.assoc, eN.hom_inv_id, Category.comp_id]
      right_inv := fun h ↦ by
        dsimp only
        rw [← Category.assoc, ← Category.assoc, eM.inv_hom_id, Category.id_comp,
          Category.assoc, eN.inv_hom_id, Category.comp_id]
      map_add' := fun g₁ g₂ ↦ by simp [Preadditive.add_comp, Preadditive.comp_add] }
  exact e1.trans e2

private lemma overToSpecHomEquiv_app (V : P.affineOpens) (M N : P.Modules)
    (φ : modOver M V.1 ⟶ modOver N V.1) (W : (Spec Γ(P, V.1)).Opens)
    (m : Γ(M.restrict (affOf V).fromSpec, W)) :
    (overToSpecHomEquiv V M N φ).app W m =
      (φ.val.app (op (Over.mk (homOfLE (fromSpec_image_le V W)))))
          ((M.restrictAppIso (affOf V).fromSpec W).hom m) := by
  let ψ : M.restrict V.1.ι ⟶ N.restrict V.1.ι :=
    (modOverFunctorEquiv V.1).inv.app M ≫ (Scheme.Modules.overEquiv V.1).functor.map φ ≫
      (modOverFunctorEquiv V.1).hom.app N
  have hc : (affOf V).isoSpec.inv ≫ V.1.ι = (affOf V).fromSpec :=
    IsAffineOpen.isoSpec_inv_ι (affOf V)
  let η := (Scheme.Modules.restrictFunctorComp (affOf V).isoSpec.inv V.1.ι).symm ≪≫
    Scheme.Modules.restrictFunctorCongr hc
  have hfac : overToSpecHomEquiv V M N φ =
      η.inv.app M ≫ (Scheme.Modules.restrictFunctor (affOf V).isoSpec.inv).map ψ ≫
        η.hom.app N := by
    change ((overToSpecNatIso V).inv.app M) ≫
        ((Scheme.Modules.restrictFunctor (affOf V).isoSpec.inv).map
          ((Scheme.Modules.overEquiv V.1).functor.map φ)) ≫
        ((overToSpecNatIso V).hom.app N) = _
    simp only [overToSpecNatIso, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
      Category.assoc, η, ψ, CategoryTheory.Functor.map_comp]
  rw [hfac, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  let m' : Γ(M, (affOf V).fromSpec ''ᵁ W) := (M.restrictAppIso (affOf V).fromSpec W).hom m
  let W₀ : V.1.toScheme.Opens := (affOf V).isoSpec.inv ''ᵁ W
  have hopen : (affOf V).fromSpec ''ᵁ W = V.1.ι ''ᵁ W₀ :=
    openImmersion_image_comp_eq (affOf V).isoSpec.inv V.1.ι (affOf V).fromSpec hc W
  have heq1 : ((affOf V).isoSpec.inv ≫ V.1.ι) ''ᵁ W = (affOf V).fromSpec ''ᵁ W := by
    rw [Scheme.Hom.comp_image, hopen]
  have heq2 : V.1.ι ''ᵁ W₀ = ((affOf V).isoSpec.inv ≫ V.1.ι) ''ᵁ W :=
    (Scheme.Hom.comp_image (affOf V).isoSpec.inv V.1.ι W).symm
  have hηinv : (η.inv.app M).app W m =
      ((M.restrict V.1.ι).restrictAppIso (affOf V).isoSpec.inv W).inv
        ((M.restrictAppIso V.1.ι W₀).inv (M.presheaf.map (eqToHom hopen.symm).op m')) := by
    have hcomp : (η.inv.app M).app W m =
        M.presheaf.map (eqToHom heq2).op (M.presheaf.map (eqToHom heq1).op m') := rfl
    rw [hcomp, ← CategoryTheory.Functor.map_comp_apply]
    rfl
  have hηhom : ∀ z : Γ(N, V.1.ι ''ᵁ W₀),
      (η.hom.app N).app W (((N.restrict V.1.ι).restrictAppIso (affOf V).isoSpec.inv W).inv
        ((N.restrictAppIso V.1.ι W₀).inv z)) =
      (N.restrictAppIso (affOf V).fromSpec W).inv (N.presheaf.map (eqToHom hopen).op z) :=
    fun z ↦ by
      have hcomp : (η.hom.app N).app W
          (((N.restrict V.1.ι).restrictAppIso (affOf V).isoSpec.inv W).inv
            ((N.restrictAppIso V.1.ι W₀).inv z)) =
          N.presheaf.map (eqToHom heq1.symm).op (N.presheaf.map (eqToHom heq2.symm).op z) := rfl
      rw [hcomp, ← CategoryTheory.Functor.map_comp_apply]
      rfl
  have hmid : ((Scheme.Modules.restrictFunctor (affOf V).isoSpec.inv).map ψ).app W
      (((M.restrict V.1.ι).restrictAppIso (affOf V).isoSpec.inv W).inv
        ((M.restrictAppIso V.1.ι W₀).inv (M.presheaf.map (eqToHom hopen.symm).op m'))) =
      ((N.restrict V.1.ι).restrictAppIso (affOf V).isoSpec.inv W).inv
        ((N.restrictAppIso V.1.ι W₀).inv
          ((φ.val.app (op ((TopologicalSpace.Opens.overEquivalence V.1).inverse.obj W₀)))
            (M.presheaf.map (eqToHom hopen.symm).op m'))) :=
    overEquiv_conj_app V.1 M N φ W₀ (M.presheaf.map (eqToHom hopen.symm).op m')
  rw [hηinv, hmid]
  let W' : Over V.1 := Over.mk (homOfLE (fromSpec_image_le V W))
  let W'' : Over V.1 := (TopologicalSpace.Opens.overEquivalence V.1).inverse.obj W₀
  have heq : W' = W'' := over_opens_ext (by
    change (affOf V).fromSpec ''ᵁ W = W''.left
    rw [overEquivalence_inverse_left]
    exact hopen)
  let mW' : Γ(M, W'.left) := m'
  exact (hηhom _).trans (over_hom_conj_eq φ heq mW')

/-- Canonical chart equivalence `Γ(i^b G, i⁻¹V) ≃+ Hom_{Spec Γ(P, V)}((i_* 𝒪_X)|_V, G|_V)`
for an affine open `V ⊆ P`. -/
def shriekZeroChartEquiv (V : P.affineOpens) (G : P.Modules) :
    Γ((closedShriekZero i).obj G, i ⁻¹ᵁ V.1) ≃+
      ((pushStruct i).restrict (affOf V).fromSpec ⟶ G.restrict (affOf V).fromSpec) :=
  (shriekZeroPreimageEquiv i V.1 G).trans <|
    ({ toFun := modIhomEquiv (pushStruct i) G V.1
       invFun := (modIhomEquiv (pushStruct i) G V.1).symm
       left_inv := (modIhomEquiv (pushStruct i) G V.1).left_inv
       right_inv := (modIhomEquiv (pushStruct i) G V.1).right_inv
       map_add' := modIhomEquiv_add (pushStruct i) G V.1 } :
        Γ((ihom (pushStruct i)).obj G, V.1) ≃+
          (modOver (pushStruct i) V.1 ⟶ modOver G V.1)).trans
      (overToSpecHomEquiv V (pushStruct i) G)

/-- Evaluation of `shriekZeroChartEquiv` on an open `W ⊆ Spec Γ(P, V)`. -/
private lemma shriekZeroChartEquiv_app (V : P.affineOpens) (G : P.Modules)
    (s : Γ((closedShriekZero i).obj G, i ⁻¹ᵁ V.1)) (W : (Spec Γ(P, V.1)).Opens)
    (m : Γ((pushStruct i).restrict (affOf V).fromSpec, W)) :
    (shriekZeroChartEquiv i V G s).app W m =
      ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V.1)) s).val.app
        (op (Over.mk (homOfLE ((fromSpec_image_le V W).trans (le_closedOpen_preimage i V.1))))))
        (((pushStruct i).restrictAppIso (affOf V).fromSpec W).hom m) := by
  dsimp only [shriekZeroChartEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [overToSpecHomEquiv_app, shriekZeroPreimageEquiv_apply]
  exact modIhomEquiv_map_app (pushStruct i) G s (homOfLE (le_closedOpen_preimage i V.1))
    (homOfLE (fromSpec_image_le V W))
    (((pushStruct i).restrictAppIso (affOf V).fromSpec W).hom m)

/-- Naturality of `shriekZeroChartEquiv` in `G : P.Modules`. -/
lemma shriekZeroChartEquiv_naturality (V : P.affineOpens) {G₁ G₂ : P.Modules}
    (α : G₁ ⟶ G₂) (s : Γ((closedShriekZero i).obj G₁, i ⁻¹ᵁ V.1)) :
    shriekZeroChartEquiv i V G₂ (((closedShriekZero i).map α).app (i ⁻¹ᵁ V.1) s) =
      shriekZeroChartEquiv i V G₁ s ≫
        (Scheme.Modules.restrictFunctor (affOf V).fromSpec).map α := by
  apply Scheme.Modules.hom_ext
  intro W
  refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
  rw [shriekZeroChartEquiv_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    shriekZeroChartEquiv_app]
  let s' : Γ((ihom (pushStruct i)).obj G₁, closedOpen i (i ⁻¹ᵁ V.1)) := s
  let m' : Γ(pushStruct i, (affOf V).fromSpec ''ᵁ W) :=
    ((pushStruct i).restrictAppIso (affOf V).fromSpec W).hom m
  change ((modIhomEquiv (pushStruct i) G₂ (closedOpen i (i ⁻¹ᵁ V.1))
      (((ihom (pushStruct i)).map α).app (closedOpen i (i ⁻¹ᵁ V.1)) s')).val.app
        (op (Over.mk (homOfLE ((fromSpec_image_le V W).trans (le_closedOpen_preimage i V.1))))))
      m' = _
  rw [modIhomEquiv_ihom_map_app]
  rfl

/-- `shriekZeroChartEquiv` intertwines `i.app V r • _` on `Γ(i^b G, i⁻¹V)` with precomposition
by `globalSectionsSmul ((ΓSpecIso Γ(P, V)).inv r)`. -/
lemma shriekZeroChartEquiv_smul (V : P.affineOpens) (G : P.Modules) (r : Γ(P, V.1))
    (s : Γ((closedShriekZero i).obj G, i ⁻¹ᵁ V.1)) :
    shriekZeroChartEquiv i V G ((i.app V.1 r) • s) =
      ((pushStruct i).restrict (affOf V).fromSpec).globalSectionsSmul
          ((Scheme.ΓSpecIso Γ(P, V.1)).inv r) ≫
        shriekZeroChartEquiv i V G s := by
  apply Scheme.Modules.hom_ext
  intro W
  refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
  rw [shriekZeroChartEquiv_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    shriekZeroChartEquiv_app]
  let s' : Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ V.1)) := s
  let m' : Γ(pushStruct i, (affOf V).fromSpec ''ᵁ W) :=
    ((pushStruct i).restrictAppIso (affOf V).fromSpec W).hom m
  let m'' : Γ(X, i ⁻¹ᵁ ((affOf V).fromSpec ''ᵁ W)) := m'
  change ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V.1))
      (shriekSmul i G (i ⁻¹ᵁ V.1) (i.app V.1 r) s')).val.app
        (op (Over.mk (homOfLE ((fromSpec_image_le V W).trans (le_closedOpen_preimage i V.1))))))
      m' = _
  rw [modIhomEquiv_shriekSmul]
  apply congrArg ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V.1)) s').val.app
    (op (Over.mk (homOfLE ((fromSpec_image_le V W).trans (le_closedOpen_preimage i V.1))))))
  have hsm' : ((pushStruct i).restrictAppIso (affOf V).fromSpec W).hom
      ((((pushStruct i).restrict (affOf V).fromSpec).globalSectionsSmul
        ((Scheme.ΓSpecIso Γ(P, V.1)).inv r)).app W m) =
      i.app ((affOf V).fromSpec ''ᵁ W) (((affOf V).fromSpec.appIso W).inv
        ((Spec Γ(P, V.1)).presheaf.map W.leTop.op ((Scheme.ΓSpecIso Γ(P, V.1)).inv r))) * m'' :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.globalSectionsSmul_app ((pushStruct i).restrict (affOf V).fromSpec)
        ((Scheme.ΓSpecIso Γ(P, V.1)).inv r) W) m
  have hcoeff : X.presheaf.map (homOfLE (preimage_le_of_le_closedOpen i (i ⁻¹ᵁ V.1)
      ((fromSpec_image_le V W).trans (le_closedOpen_preimage i V.1)))).op (i.app V.1 r) =
      i.app ((affOf V).fromSpec ''ᵁ W) (((affOf V).fromSpec.appIso W).inv
        ((Spec Γ(P, V.1)).presheaf.map W.leTop.op ((Scheme.ΓSpecIso Γ(P, V.1)).inv r))) := by
    have hnat := ConcreteCategory.congr_hom
      (i.naturality (homOfLE (fromSpec_image_le V W)).op) r
    refine hnat.symm.trans (congrArg (i.app ((affOf V).fromSpec ''ᵁ W)) ?_)
    have h := ConcreteCategory.congr_hom ((affOf V).presheaf_map_fromSpec_appIso_hom W) r
    simp only [ConcreteCategory.comp_apply] at h
    exact (Iso.hom_inv_id_apply ((affOf V).fromSpec.appIso W) _).symm.trans
      (congrArg ((affOf V).fromSpec.appIso W).inv h)
  exact (congrArg (· * m'') hcoeff).trans hsm'.symm

/-- Compatibility of `shriekZeroChartEquiv` with restriction between nested affine opens
`V' ≤ V` of `P`. -/
lemma shriekZeroChartEquiv_res {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1) (G : P.Modules)
    (s : Γ((closedShriekZero i).obj G, i ⁻¹ᵁ V.1)) :
    let φ := P.presheaf.map (homOfLE hV'V).op
    let hU'U : i ⁻¹ᵁ V'.1 ≤ i ⁻¹ᵁ V.1 := Scheme.Hom.preimage_mono i hV'V
    shriekZeroChartEquiv i V' G (((closedShriekZero i).obj G).presheaf.map (homOfLE hU'U).op s) =
      (restrictPullbackNatIso hV'V).inv.app (pushStruct i) ≫
        (Scheme.Modules.pullback (Spec.map φ)).map (shriekZeroChartEquiv i V G s) ≫
        (restrictPullbackNatIso hV'V).hom.app G := by
  intro φ hU'U
  have _ : IsOpenImmersion (Spec.map φ) :=
    (affOf V).isOpenImmersion_SpecMap_presheaf_map (affOf V') (homOfLE hV'V).op
  have hc : Spec.map φ ≫ (affOf V).fromSpec = (affOf V').fromSpec :=
    (affOf V).map_fromSpec (affOf V') (homOfLE hV'V).op
  let η := (Scheme.Modules.restrictFunctorComp (Spec.map φ) (affOf V).fromSpec).symm ≪≫
    Scheme.Modules.restrictFunctorCongr hc
  have hRHS : (restrictPullbackNatIso hV'V).inv.app (pushStruct i) ≫
        (Scheme.Modules.pullback (Spec.map φ)).map (shriekZeroChartEquiv i V G s) ≫
        (restrictPullbackNatIso hV'V).hom.app G =
      η.inv.app (pushStruct i) ≫
        (Scheme.Modules.restrictFunctor (Spec.map φ)).map (shriekZeroChartEquiv i V G s) ≫
        η.hom.app G := by
    have hP : (Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).hom.app
          ((pushStruct i).restrict (affOf V).fromSpec) ≫
        (restrictPullbackNatIso hV'V).hom.app (pushStruct i) = η.hom.app (pushStruct i) :=
      restrictPullbackNatIso_eq hV'V (pushStruct i)
    have hG : (Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).hom.app
          (G.restrict (affOf V).fromSpec) ≫
        (restrictPullbackNatIso hV'V).hom.app G = η.hom.app G :=
      restrictPullbackNatIso_eq hV'V G
    have hPinv : (restrictPullbackNatIso hV'V).inv.app (pushStruct i) =
        η.inv.app (pushStruct i) ≫
          (Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).hom.app
            ((pushStruct i).restrict (affOf V).fromSpec) := by
      rw [← cancel_mono ((restrictPullbackNatIso hV'V).hom.app (pushStruct i)),
        Iso.inv_hom_id_app, Category.assoc, hP, Iso.inv_hom_id_app]
    rw [hPinv, Category.assoc,
      ← Category.assoc ((Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).hom.app _),
      ← ((Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).hom.naturality
        (shriekZeroChartEquiv i V G s)),
      Category.assoc, hG]
  rw [hRHS]
  apply Scheme.Modules.hom_ext
  intro W'
  refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
  rw [shriekZeroChartEquiv_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hopen : (affOf V').fromSpec ''ᵁ W' = (affOf V).fromSpec ''ᵁ (Spec.map φ ''ᵁ W') :=
    openImmersion_image_comp_eq (Spec.map φ) (affOf V).fromSpec (affOf V').fromSpec hc W'
  let m' : Γ(pushStruct i, (affOf V').fromSpec ''ᵁ W') :=
    ((pushStruct i).restrictAppIso (affOf V').fromSpec W').hom m
  have h1 : (Spec.map φ ≫ (affOf V).fromSpec) ''ᵁ W' = (affOf V').fromSpec ''ᵁ W' := by
    rw [Scheme.Hom.comp_image, hopen]
  have h2 : (affOf V).fromSpec ''ᵁ (Spec.map φ ''ᵁ W') =
      (Spec.map φ ≫ (affOf V).fromSpec) ''ᵁ W' :=
    (Scheme.Hom.comp_image (Spec.map φ) (affOf V).fromSpec W').symm
  have hηinv : (η.inv.app (pushStruct i)).app W' m =
      (pushStruct i).presheaf.map (eqToHom hopen.symm).op m' := by
    have hcomp : (η.inv.app (pushStruct i)).app W' m =
        (pushStruct i).presheaf.map (eqToHom h2).op
          ((pushStruct i).presheaf.map (eqToHom h1).op m') := rfl
    rw [hcomp, ← CategoryTheory.Functor.map_comp_apply]
    rfl
  have hηhom : ∀ y : Γ((G.restrict (affOf V).fromSpec).restrict (Spec.map φ), W'),
      (η.hom.app G).app W' y = G.presheaf.map (eqToHom hopen).op
        ((G.restrictAppIso (affOf V).fromSpec (Spec.map φ ''ᵁ W')).hom
          (((G.restrict (affOf V).fromSpec).restrictAppIso (Spec.map φ) W').hom y)) :=
    fun y ↦ by
      let y' : Γ(G, (affOf V).fromSpec ''ᵁ (Spec.map φ ''ᵁ W')) :=
        (G.restrictAppIso (affOf V).fromSpec (Spec.map φ ''ᵁ W')).hom
          (((G.restrict (affOf V).fromSpec).restrictAppIso (Spec.map φ) W').hom y)
      have hcomp : (η.hom.app G).app W' y =
          G.presheaf.map (eqToHom h1.symm).op (G.presheaf.map (eqToHom h2.symm).op y') := rfl
      rw [hcomp, ← CategoryTheory.Functor.map_comp_apply]
      rfl
  rw [hηinv, hηhom]
  let s' : Γ((ihom (pushStruct i)).obj G, closedOpen i (i ⁻¹ᵁ V.1)) := s
  let m₂ : Γ((pushStruct i).restrict (affOf V).fromSpec, Spec.map φ ''ᵁ W') :=
    ((pushStruct i).restrictAppIso (affOf V).fromSpec (Spec.map φ ''ᵁ W')).inv
      ((pushStruct i).presheaf.map (eqToHom hopen.symm).op m')
  change ((modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V'.1))
      (((ihom (pushStruct i)).obj G).presheaf.map
        (homOfLE (closedOpen_mono i hU'U)).op s')).val.app
        (op (Over.mk (homOfLE ((fromSpec_image_le V' W').trans
          (le_closedOpen_preimage i V'.1)))))) m' =
    G.presheaf.map (eqToHom hopen).op
      ((G.restrictAppIso (affOf V).fromSpec (Spec.map φ ''ᵁ W')).hom
        ((shriekZeroChartEquiv i V G s).app (Spec.map φ ''ᵁ W') m₂))
  rw [modIhomEquiv_map_app, shriekZeroChartEquiv_app]
  let Φ := modIhomEquiv (pushStruct i) G (closedOpen i (i ⁻¹ᵁ V.1)) s'
  let O₁ : Over (closedOpen i (i ⁻¹ᵁ V.1)) := Over.mk (homOfLE
    (((fromSpec_image_le V' W').trans hV'V).trans (le_closedOpen_preimage i V.1)))
  let O₂ : Over (closedOpen i (i ⁻¹ᵁ V.1)) := Over.mk (homOfLE
    ((fromSpec_image_le V (Spec.map φ ''ᵁ W')).trans (le_closedOpen_preimage i V.1)))
  have hO : O₁ = O₂ := over_opens_ext hopen
  let mO₁ : Γ(pushStruct i, O₁.left) := m'
  exact (over_hom_conj_eq Φ hO mO₁).symm

end ClosedShriek

end AlgebraicGeometry.SerreDualityProof

end
