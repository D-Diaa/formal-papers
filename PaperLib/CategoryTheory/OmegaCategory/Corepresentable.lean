module

public import PaperLib.CategoryTheory.OmegaCategory.OmegaPlusCat
public import PaperLib.CategoryTheory.OmegaCategory.TwoOmega

/-!
# Corepresentability of the Underlying-Set Functor by $2_\omega$

This module establishes the $\omega^+$-functorial universal property of Ross Street's monogenic
single-sorted $\omega^+$-category $2_\omega$, bundles $2_\omega$ in `CategoryTheory.OmegaPlusCat`,
proves that it corepresents the underlying-set functor `CategoryTheory.OmegaPlusCat.forgetToType`,
and packages the source and target coface maps as endomorphisms in `OmegaPlusCat`:
1. **$\omega^+$-Functoriality and Uniqueness out of `twoOmega`**:
   Full $\omega^+$-functoriality of the universal evaluation map
   (`isOmegaPlusFunctor_twoOmegaEval`) and of the coface maps
   (`isOmegaPlusFunctor_twoOmegaCofaceSrcMap`, `isOmegaPlusFunctor_twoOmegaCofaceTgtMap`),
   extensionality of $\omega^+$-functors out of `twoOmega` upon evaluation at `TwoOmega.top`
   (`twoOmega_functor_ext`, `eq_twoOmegaEval_of_isOmegaPlusFunctor`), and universe-lift functor
   bridges (`isOmegaPlusFunctor_twoOmegaULift_down`, `isOmegaPlusFunctor_twoOmegaULift_up`).
2. **Bundled Object `twoOmegaObj` and Corepresentability of `OmegaPlusCat.forgetToType`**:
   The universe-polymorphic bundled object `CategoryTheory.twoOmegaObj`, morphism extensionality
   `twoOmegaObj_hom_ext`, the faithful underlying-set functor `OmegaPlusCat.forgetToType`, the
   natural hom-set equivalence `twoOmegaHomEquiv`, and the Coyoneda natural isomorphism
   `twoOmegaCoyonedaIso`.
3. **Bundled Coface Morphisms and Coglobular Identities**:
   The bundled source and target coface endomorphisms `twoOmegaCofaceSrc` and `twoOmegaCofaceTgt`
   of `twoOmegaObj`, compatibility with `twoOmegaHomEquiv`, level-$n$ idempotence and mutual
   absorption (`twoOmegaCofaceSrc_idem`, `twoOmegaCofaceTgt_comp_src`, `twoOmegaCofaceTgt_idem`,
   `twoOmegaCofaceSrc_comp_tgt`), and cross-level coglobular commutation
   (`twoOmegaCoface_comp_of_lt`).

## Main declarations

- `CategoryTheory.isOmegaPlusFunctor_twoOmegaEval`,
  `CategoryTheory.isOmegaPlusFunctor_twoOmegaCofaceSrcMap`,
  `CategoryTheory.isOmegaPlusFunctor_twoOmegaCofaceTgtMap`,
  `CategoryTheory.twoOmega_functor_ext`,
  `CategoryTheory.eq_twoOmegaEval_of_isOmegaPlusFunctor`
- `CategoryTheory.twoOmegaObj`, `CategoryTheory.twoOmegaObj_hom_ext`,
  `CategoryTheory.OmegaPlusCat.forgetToType`,
  `CategoryTheory.OmegaPlusCat.instFaithfulForgetToType`,
  `CategoryTheory.twoOmegaHomEquiv`, `CategoryTheory.twoOmegaCoyonedaIso`
- `CategoryTheory.twoOmegaCofaceSrc`, `CategoryTheory.twoOmegaCofaceTgt`,
  `CategoryTheory.twoOmegaCofaceSrc_idem`, `CategoryTheory.twoOmegaCofaceTgt_comp_src`,
  `CategoryTheory.twoOmegaCofaceTgt_idem`, `CategoryTheory.twoOmegaCofaceSrc_comp_tgt`,
  `CategoryTheory.twoOmegaCoface_comp_of_lt`
-/

@[expose] public section

namespace CategoryTheory

universe u

section OmegaPlusFunctoriality

/-- For every single-sorted $\omega^+$-category `D : StreetOmegaPlusCat C` and element `x : C`,
the universal evaluation map `twoOmegaEval D x` is an $\omega^+$-functor from `twoOmega` to `D`. -/
lemma isOmegaPlusFunctor_twoOmegaEval {C : Type*} (D : StreetOmegaPlusCat C) (x : C) :
    IsOmegaPlusFunctor twoOmega D (twoOmegaEval D x) := by
  rw [isOmegaPlusFunctor_iff]
  intro n
  rw [twoOmega_level]
  exact isStreetOneFunctor_twoOmegaEval D x n

/-- For every dimension `n : ℕ`, the source coface map `twoOmegaCofaceSrcMap n` is an
$\omega^+$-endofunctor of `twoOmega`. -/
lemma isOmegaPlusFunctor_twoOmegaCofaceSrcMap (n : ℕ) :
    IsOmegaPlusFunctor twoOmega twoOmega (twoOmegaCofaceSrcMap n) := by
  rw [twoOmegaCofaceSrcMap_def]
  exact isOmegaPlusFunctor_twoOmegaEval twoOmega (.cell false n)

/-- For every dimension `n : ℕ`, the target coface map `twoOmegaCofaceTgtMap n` is an
$\omega^+$-endofunctor of `twoOmega`. -/
lemma isOmegaPlusFunctor_twoOmegaCofaceTgtMap (n : ℕ) :
    IsOmegaPlusFunctor twoOmega twoOmega (twoOmegaCofaceTgtMap n) := by
  rw [twoOmegaCofaceTgtMap_def]
  exact isOmegaPlusFunctor_twoOmegaEval twoOmega (.cell true n)

/-- Uniqueness of $\omega^+$-functors out of $2_\omega$: two $\omega^+$-functors from `twoOmega` to
`D` that agree on the generator `TwoOmega.top` are equal everywhere. -/
lemma twoOmega_functor_ext {C : Type*} {D : StreetOmegaPlusCat C} {f g : TwoOmega → C}
    (hf : IsOmegaPlusFunctor twoOmega D f) (hg : IsOmegaPlusFunctor twoOmega D g)
    (htop : f .top = g .top) : f = g := by
  funext z
  cases z with
  | top => exact htop
  | cell ε n =>
    cases ε with
    | false =>
      rw [← twoOmegaSrc_top n, ← twoOmega_src n .top, hf.map_src n .top, hg.map_src n .top, htop]
    | true =>
      rw [← twoOmegaTgt_top n, ← twoOmega_tgt n .top, hf.map_tgt n .top, hg.map_tgt n .top, htop]

/-- Every $\omega^+$-functor `f` from `twoOmega` to `D` coincides with the universal evaluation map
`twoOmegaEval D (f .top)`. -/
lemma eq_twoOmegaEval_of_isOmegaPlusFunctor {C : Type*} {D : StreetOmegaPlusCat C}
    {f : TwoOmega → C} (hf : IsOmegaPlusFunctor twoOmega D f) :
    f = twoOmegaEval D (f .top) :=
  twoOmega_functor_ext hf (isOmegaPlusFunctor_twoOmegaEval D (f .top))
    (twoOmegaEval_top D (f .top)).symm

/-- `ULift.down` is an $\omega^+$-functor from `twoOmegaULift.{u}` to `twoOmega`. -/
lemma isOmegaPlusFunctor_twoOmegaULift_down :
    IsOmegaPlusFunctor twoOmegaULift.{u} twoOmega ULift.down := by
  rw [isOmegaPlusFunctor_iff]
  intro n
  rw [twoOmegaULift_level, twoOmega_level, isStreetOneFunctor_iff]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun a b h ↦ ?_⟩
  · rw [twoOmegaULiftLevel_src, twoOmegaLevel_src]
  · rw [twoOmegaULiftLevel_tgt, twoOmegaLevel_tgt]
  · have h' : (twoOmegaLevel n).src a.down = (twoOmegaLevel n).tgt b.down := by
      have hd := congrArg ULift.down h
      rwa [twoOmegaULiftLevel_src, twoOmegaULiftLevel_tgt, ← twoOmegaLevel_src,
        ← twoOmegaLevel_tgt] at hd
    refine ⟨h', ?_⟩
    rw [twoOmegaULiftLevel_comp n a b h, twoOmegaLevel_comp n a.down b.down h']

/-- `ULift.up` is an $\omega^+$-functor from `twoOmega` to `twoOmegaULift.{u}`. -/
lemma isOmegaPlusFunctor_twoOmegaULift_up :
    IsOmegaPlusFunctor twoOmega twoOmegaULift.{u} ULift.up :=
  IsOmegaPlusFunctor.of_bijective_inv isOmegaPlusFunctor_twoOmegaULift_down
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end OmegaPlusFunctoriality

section BundledCorepresentability

/-- Bundled monogenic $\omega^+$-category $2_\omega$ in `OmegaPlusCat.{u}`. -/
def twoOmegaObj : OmegaPlusCat.{u} :=
  OmegaPlusCat.of (ULift.{u} TwoOmega) twoOmegaULift.{u}

/-- Unfolding equation for `CategoryTheory.twoOmegaObj`. -/
lemma twoOmegaObj_def :
    twoOmegaObj.{u} = OmegaPlusCat.of (ULift.{u} TwoOmega) twoOmegaULift.{u} := rfl

/-- Underlying carrier type of `twoOmegaObj.{u}`. -/
@[simp, grind =]
lemma twoOmegaObj_carrier : twoOmegaObj.{u}.Carrier = ULift.{u} TwoOmega := rfl

/-- Underlying $\omega^+$-category structure of `twoOmegaObj.{u}`. -/
@[simp, grind =]
lemma twoOmegaObj_str : twoOmegaObj.{u}.str = twoOmegaULift.{u} := rfl

/-- The underlying cell type of `twoOmegaObj.{u}` is nontrivial. -/
instance instNontrivialTwoOmegaObj : Nontrivial twoOmegaObj.{u} :=
  ⟨⟨ULift.up .top, ULift.up (.cell false 0), fun h ↦ by cases congrArg ULift.down h⟩⟩

/-- Two morphisms out of `twoOmegaObj` in `OmegaPlusCat` are equal if they agree on
`ULift.up .top`. -/
lemma twoOmegaObj_hom_ext {X : OmegaPlusCat.{u}} {F G : twoOmegaObj.{u} ⟶ X}
    (htop : F.fn (ULift.up .top) = G.fn (ULift.up .top)) : F = G := by
  apply OmegaPlusCat.Hom.ext_fn
  have hdown : F.fn ∘ ULift.up = G.fn ∘ ULift.up :=
    twoOmega_functor_ext
      (isOmegaPlusFunctor_twoOmegaULift_up.comp F.isFunctor)
      (isOmegaPlusFunctor_twoOmegaULift_up.comp G.isFunctor)
      htop
  funext z
  exact congrFun hdown z.down

namespace OmegaPlusCat

/-- Forgetful functor `OmegaPlusCat.{u} ⥤ Type u` sending each bundled $\omega^+$-category to its
underlying carrier type and each morphism to its underlying function. -/
@[simps]
def forgetToType : OmegaPlusCat.{u} ⥤ Type u where
  obj X := X.Carrier
  map F := TypeCat.ofHom F.fn

/-- Unfolding equation for `CategoryTheory.OmegaPlusCat.forgetToType`. -/
lemma forgetToType_def :
    forgetToType.{u} =
      { obj := fun X ↦ X.Carrier
        map := fun F ↦ TypeCat.ofHom F.fn } := rfl

/-- The underlying-set functor `OmegaPlusCat.forgetToType` is faithful. -/
instance instFaithfulForgetToType : forgetToType.{u}.Faithful where
  map_injective h := OmegaPlusCat.Hom.ext_fn (funext fun x ↦ ConcreteCategory.congr_hom h x)

end OmegaPlusCat

/-- Universal bijection `(twoOmegaObj.{u} ⟶ X) ≃ X` sending an $\omega^+$-functor out of
`twoOmegaObj` to its value at `ULift.up .top` and each element `x : X` to its universal evaluation
morphism. -/
@[simps]
def twoOmegaHomEquiv (X : OmegaPlusCat.{u}) : (twoOmegaObj.{u} ⟶ X) ≃ X where
  toFun F := F.fn (ULift.up .top)
  invFun x := OmegaPlusCat.Hom.mk' (fun z ↦ twoOmegaEval X.str x z.down)
    (isOmegaPlusFunctor_twoOmegaULift_down.comp (isOmegaPlusFunctor_twoOmegaEval X.str x))
  left_inv F := twoOmegaObj_hom_ext (twoOmegaEval_top X.str (F.fn (ULift.up .top)))
  right_inv x := twoOmegaEval_top X.str x

/-- Unfolding equation for `CategoryTheory.twoOmegaHomEquiv`. -/
lemma twoOmegaHomEquiv_def (X : OmegaPlusCat.{u}) :
    twoOmegaHomEquiv X =
      { toFun := fun F ↦ F.fn (ULift.up .top)
        invFun := (twoOmegaHomEquiv X).invFun
        left_inv := (twoOmegaHomEquiv X).left_inv
        right_inv := (twoOmegaHomEquiv X).right_inv } := rfl

/-- Postcomposition naturality of `twoOmegaHomEquiv` on morphisms out of `twoOmegaObj`. -/
lemma twoOmegaHomEquiv_comp {X Y : OmegaPlusCat.{u}} (F : twoOmegaObj.{u} ⟶ X) (G : X ⟶ Y) :
    twoOmegaHomEquiv Y (F ≫ G) = G.fn (twoOmegaHomEquiv X F) := rfl

/-- Postcomposition naturality of `(twoOmegaHomEquiv _).symm` with a morphism `G : X ⟶ Y`. -/
lemma twoOmegaHomEquiv_symm_comp {X Y : OmegaPlusCat.{u}} (x : X) (G : X ⟶ Y) :
    (twoOmegaHomEquiv X).symm x ≫ G = (twoOmegaHomEquiv Y).symm (G.fn x) :=
  (twoOmegaHomEquiv Y).injective <| by
    rw [twoOmegaHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Corepresentability natural isomorphism
`coyoneda.obj (Opposite.op twoOmegaObj.{u}) ≅ OmegaPlusCat.forgetToType.{u}` exhibiting
`twoOmegaObj` as the corepresenting object of the underlying-set functor on `OmegaPlusCat`. -/
def twoOmegaCoyonedaIso :
    coyoneda.obj (Opposite.op twoOmegaObj.{u}) ≅ OmegaPlusCat.forgetToType.{u} :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso (twoOmegaHomEquiv X)) (fun _ ↦ rfl)

/-- Unfolding equation for `CategoryTheory.twoOmegaCoyonedaIso`. -/
lemma twoOmegaCoyonedaIso_def :
    twoOmegaCoyonedaIso.{u} =
      NatIso.ofComponents (fun X ↦ Equiv.toIso (twoOmegaHomEquiv X)) (fun _ ↦ rfl) := rfl

/-- Forward component of `twoOmegaCoyonedaIso` evaluated at `F : twoOmegaObj ⟶ X`. -/
@[simp, grind =]
lemma twoOmegaCoyonedaIso_hom_app (X : OmegaPlusCat.{u}) (F : twoOmegaObj.{u} ⟶ X) :
    twoOmegaCoyonedaIso.hom.app X F = F.fn (ULift.up .top) := rfl

/-- Inverse component of `twoOmegaCoyonedaIso` evaluated at `x : X`. -/
@[simp, grind =]
lemma twoOmegaCoyonedaIso_inv_app (X : OmegaPlusCat.{u}) (x : X) :
    twoOmegaCoyonedaIso.inv.app X x = (twoOmegaHomEquiv X).symm x := rfl

end BundledCorepresentability

section BundledCofaces

/-- Bundled source coface morphism $\sigma_n : 2_\omega \to 2_\omega$ in `OmegaPlusCat.{u}` at
dimension `n`. -/
def twoOmegaCofaceSrc (n : ℕ) : twoOmegaObj.{u} ⟶ twoOmegaObj.{u} :=
  OmegaPlusCat.Hom.mk' (fun z ↦ ULift.up (twoOmegaCofaceSrcMap n z.down))
    ((isOmegaPlusFunctor_twoOmegaULift_down.comp
      (isOmegaPlusFunctor_twoOmegaCofaceSrcMap n)).comp isOmegaPlusFunctor_twoOmegaULift_up)

/-- Unfolding equation for `CategoryTheory.twoOmegaCofaceSrc`. -/
lemma twoOmegaCofaceSrc_def (n : ℕ) :
    twoOmegaCofaceSrc.{u} n =
      OmegaPlusCat.Hom.mk' (X := twoOmegaObj.{u}) (Y := twoOmegaObj.{u})
        (fun z ↦ ULift.up (twoOmegaCofaceSrcMap n z.down))
        (twoOmegaCofaceSrc.{u} n).isFunctor := rfl

/-- Cell map evaluation of `twoOmegaCofaceSrc n`. -/
@[simp, grind =]
lemma twoOmegaCofaceSrc_fn (n : ℕ) (z : ULift.{u} TwoOmega) :
    (twoOmegaCofaceSrc.{u} n).fn z = ULift.up (twoOmegaCofaceSrcMap n z.down) := rfl

/-- Bundled target coface morphism $\tau_n : 2_\omega \to 2_\omega$ in `OmegaPlusCat.{u}` at
dimension `n`. -/
def twoOmegaCofaceTgt (n : ℕ) : twoOmegaObj.{u} ⟶ twoOmegaObj.{u} :=
  OmegaPlusCat.Hom.mk' (fun z ↦ ULift.up (twoOmegaCofaceTgtMap n z.down))
    ((isOmegaPlusFunctor_twoOmegaULift_down.comp
      (isOmegaPlusFunctor_twoOmegaCofaceTgtMap n)).comp isOmegaPlusFunctor_twoOmegaULift_up)

/-- Unfolding equation for `CategoryTheory.twoOmegaCofaceTgt`. -/
lemma twoOmegaCofaceTgt_def (n : ℕ) :
    twoOmegaCofaceTgt.{u} n =
      OmegaPlusCat.Hom.mk' (X := twoOmegaObj.{u}) (Y := twoOmegaObj.{u})
        (fun z ↦ ULift.up (twoOmegaCofaceTgtMap n z.down))
        (twoOmegaCofaceTgt.{u} n).isFunctor := rfl

/-- Cell map evaluation of `twoOmegaCofaceTgt n`. -/
@[simp, grind =]
lemma twoOmegaCofaceTgt_fn (n : ℕ) (z : ULift.{u} TwoOmega) :
    (twoOmegaCofaceTgt.{u} n).fn z = ULift.up (twoOmegaCofaceTgtMap n z.down) := rfl

/-- The bundled source and target coface morphisms at dimension `n` are distinct. -/
lemma twoOmegaCofaceSrc_ne_twoOmegaCofaceTgt (n : ℕ) :
    twoOmegaCofaceSrc.{u} n ≠ twoOmegaCofaceTgt.{u} n := by
  intro h
  have htop := congrArg (fun F : twoOmegaObj.{u} ⟶ twoOmegaObj.{u} ↦
    (F.fn (ULift.up .top)).down) h
  simp only [twoOmegaCofaceSrc_fn, twoOmegaCofaceTgt_fn, twoOmegaCofaceSrcMap_top,
    twoOmegaCofaceTgtMap_top] at htop
  cases htop

/-- Precomposing `(twoOmegaHomEquiv X).symm x` with `twoOmegaCofaceSrc n` yields
`(twoOmegaHomEquiv X).symm (X.str.src n x)`. -/
lemma twoOmegaCofaceSrc_comp_symm (X : OmegaPlusCat.{u}) (x : X) (n : ℕ) :
    twoOmegaCofaceSrc.{u} n ≫ (twoOmegaHomEquiv X).symm x =
      (twoOmegaHomEquiv X).symm (X.str.src n x) :=
  OmegaPlusCat.Hom.ext_fn (funext fun z ↦ twoOmegaEval_twoOmegaCofaceSrcMap X.str x n z.down)

/-- Precomposing `(twoOmegaHomEquiv X).symm x` with `twoOmegaCofaceTgt n` yields
`(twoOmegaHomEquiv X).symm (X.str.tgt n x)`. -/
lemma twoOmegaCofaceTgt_comp_symm (X : OmegaPlusCat.{u}) (x : X) (n : ℕ) :
    twoOmegaCofaceTgt.{u} n ≫ (twoOmegaHomEquiv X).symm x =
      (twoOmegaHomEquiv X).symm (X.str.tgt n x) :=
  OmegaPlusCat.Hom.ext_fn (funext fun z ↦ twoOmegaEval_twoOmegaCofaceTgtMap X.str x n z.down)

/-- Idempotence of the bundled source coface morphism: $\sigma_n \gg \sigma_n = \sigma_n$. -/
@[reassoc (attr := simp), grind =]
lemma twoOmegaCofaceSrc_idem (n : ℕ) :
    twoOmegaCofaceSrc.{u} n ≫ twoOmegaCofaceSrc.{u} n = twoOmegaCofaceSrc.{u} n :=
  OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (twoOmegaCofaceSrcMap_idem n z.down))

/-- Target-then-source absorption of bundled coface morphisms: $\tau_n \gg \sigma_n = \sigma_n$. -/
@[reassoc (attr := simp), grind =]
lemma twoOmegaCofaceTgt_comp_src (n : ℕ) :
    twoOmegaCofaceTgt.{u} n ≫ twoOmegaCofaceSrc.{u} n = twoOmegaCofaceSrc.{u} n :=
  OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (twoOmegaCofaceTgtMap_src n z.down))

/-- Idempotence of the bundled target coface morphism: $\tau_n \gg \tau_n = \tau_n$. -/
@[reassoc (attr := simp), grind =]
lemma twoOmegaCofaceTgt_idem (n : ℕ) :
    twoOmegaCofaceTgt.{u} n ≫ twoOmegaCofaceTgt.{u} n = twoOmegaCofaceTgt.{u} n :=
  OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (twoOmegaCofaceTgtMap_idem n z.down))

/-- Source-then-target absorption of bundled coface morphisms: $\sigma_n \gg \tau_n = \tau_n$. -/
@[reassoc (attr := simp), grind =]
lemma twoOmegaCofaceSrc_comp_tgt (n : ℕ) :
    twoOmegaCofaceSrc.{u} n ≫ twoOmegaCofaceTgt.{u} n = twoOmegaCofaceTgt.{u} n :=
  OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (twoOmegaCofaceSrcMap_tgt n z.down))

/-- Cross-level bundled coglobular commutation relations between
`(twoOmegaCofaceSrc m, twoOmegaCofaceTgt m)` and `(twoOmegaCofaceSrc n, twoOmegaCofaceTgt n)` in
`OmegaPlusCat.{u}` for $m < n$. -/
lemma twoOmegaCoface_comp_of_lt {m n : ℕ} (hmn : m < n) :
    (twoOmegaCofaceSrc.{u} n ≫ twoOmegaCofaceSrc.{u} m = twoOmegaCofaceSrc.{u} m) ∧
    (twoOmegaCofaceSrc.{u} m ≫ twoOmegaCofaceSrc.{u} n = twoOmegaCofaceSrc.{u} m) ∧
    (twoOmegaCofaceTgt.{u} n ≫ twoOmegaCofaceTgt.{u} m = twoOmegaCofaceTgt.{u} m) ∧
    (twoOmegaCofaceTgt.{u} m ≫ twoOmegaCofaceTgt.{u} n = twoOmegaCofaceTgt.{u} m) ∧
    (twoOmegaCofaceTgt.{u} n ≫ twoOmegaCofaceSrc.{u} m = twoOmegaCofaceSrc.{u} m) ∧
    (twoOmegaCofaceSrc.{u} m ≫ twoOmegaCofaceTgt.{u} n = twoOmegaCofaceSrc.{u} m) ∧
    (twoOmegaCofaceSrc.{u} n ≫ twoOmegaCofaceTgt.{u} m = twoOmegaCofaceTgt.{u} m) ∧
    (twoOmegaCofaceTgt.{u} m ≫ twoOmegaCofaceSrc.{u} n = twoOmegaCofaceTgt.{u} m) := by
  rcases twoOmegaCoface_comm_of_lt hmn with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  refine ⟨OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₁ z.down)),
    OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₂ z.down)),
    OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₃ z.down)),
    OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₄ z.down)),
    OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₅ z.down)),
    OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₆ z.down)),
    OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₇ z.down)),
    OmegaPlusCat.Hom.ext_fn (funext fun z ↦ congrArg ULift.up (h₈ z.down))⟩

end BundledCofaces

end CategoryTheory
