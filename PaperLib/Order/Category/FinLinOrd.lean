module

public import PaperLib.Order.Hom.LexicographicFiber
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Category.NonemptyFinLinOrd

/-!
# Category of Finite Linear Orders, Skeletal Finite Ordinals, and Fibers

This module develops the bundled concrete category `PaperLib.FinLinOrd` ($\mathbf{Ord}_{<\omega}$)
of finite linear orders (including the empty linear order) and monotone maps, its small skeletal
category `PaperLib.FinOrdCat` ($\Delta_+$) of standard finite ordinals $[n]_+ = \{0, \dots, n - 1\}$
with the canonical skeletal equivalence `PaperLib.FinOrdCat.skeletalEquivalence`, binary ordinal
sums (`PaperLib.FinOrdCat.osum`, `PaperLib.FinOrdCat.osumDesc`, `PaperLib.FinOrdCat.osumHom`),
order-preserving fiber objects (`PaperLib.FinOrdCat.fiberObj`), and composable fiber restrictions
(`PaperLib.FinOrdCat.compFiberRestr`), building on `PaperLib.Order.Hom.LexicographicFiber` under
standard Lean axioms.

## Main definitions

- `PaperLib.FinLinOrd`, `PaperLib.FinLinOrd.of`, `PaperLib.FinLinOrd.ofHom`,
  `PaperLib.FinLinOrd.isoMk`, `PaperLib.FinLinOrd.dual`, `PaperLib.FinLinOrd.dualEquiv`: concrete
  category of finite linear orders, forgetful/inclusion functors to `LinOrd` and `FinPartOrd` and
  from `NonemptyFinLinOrd`, and order-duality equivalence.
- `PaperLib.FinOrdCat`, `PaperLib.FinOrdCat.Carrier`, `PaperLib.FinOrdCat.toFinOrderIso`,
  `PaperLib.FinOrdCat.orderIsoOfIso`, `PaperLib.FinOrdCat.isoOfOrderIso`,
  `PaperLib.FinOrdCat.ofLinearOrder`, `PaperLib.FinOrdCat.ofLinearOrderIso`,
  `PaperLib.FinOrdCat.skeletalFunctor`, `PaperLib.FinOrdCat.skeletalEquivalence`,
  `PaperLib.FinOrdCat.empty`, `PaperLib.FinOrdCat.point`, `PaperLib.FinOrdCat.ofNat`: skeletal
  category $\Delta_+$ of finite ordinals, canonical representatives, initial/terminal objects, and
  skeletal inclusion into `PaperLib.FinLinOrd`.
- `PaperLib.FinOrdCat.osum`, `PaperLib.FinOrdCat.osumOrderIso`, `PaperLib.FinOrdCat.inlOsum`,
  `PaperLib.FinOrdCat.inrOsum`, `PaperLib.FinOrdCat.osumDesc`, `PaperLib.FinOrdCat.osumHom`: binary
  ordinal sums, summand inclusions, cross-dominated copairings, and bifunctoriality.
- `PaperLib.FinOrdCat.fiberObj`, `PaperLib.FinOrdCat.fiberOrderIso`, `PaperLib.FinOrdCat.fiberEmb`,
  `PaperLib.FinOrdCat.compFiberRestr`, `PaperLib.FinOrdCat.compFiberRestrRawOrderIso`,
  `PaperLib.FinOrdCat.compFiberRestrFiberOrderIso`: fiber objects, embeddings, and functorial
  fiber restrictions along composable morphisms in $\Delta_+$.

## Main results

- `PaperLib.FinLinOrd.mono_iff_injective`, `PaperLib.FinLinOrd.epi_iff_surjective`,
  `PaperLib.FinLinOrd.isIso_iff_bijective`, `PaperLib.FinLinOrd.instBalanced`: characterizations of
  monomorphisms, epimorphisms, and isomorphisms in `PaperLib.FinLinOrd`, and balancedness.
- `PaperLib.FinOrdCat.instSubsingletonIso`, `PaperLib.FinOrdCat.iso_eq_refl`,
  `PaperLib.FinOrdCat.eq_id_of_isIso`, `PaperLib.FinOrdCat.eq_of_orderIso`,
  `PaperLib.FinOrdCat.skeletal`, `PaperLib.FinOrdCat.isSkeletonOf`,
  `PaperLib.FinOrdCat.mono_iff_injective`, `PaperLib.FinOrdCat.epi_iff_surjective`,
  `PaperLib.FinOrdCat.isIso_iff_bijective`, `PaperLib.FinOrdCat.instBalanced`: rigidity,
  skeletality, and balancedness of $\Delta_+$.
- `PaperLib.FinOrdCat.empty_osum`, `PaperLib.FinOrdCat.osum_empty`,
  `PaperLib.FinOrdCat.osum_hom_ext`, `PaperLib.FinOrdCat.eq_osumDesc_iff`,
  `PaperLib.FinOrdCat.exists_osum_comp_eq_iff`, `PaperLib.FinOrdCat.osumHom_id`,
  `PaperLib.FinOrdCat.osumHom_comp`: strict unit laws, joint epimorphicity, copairing universal
  property, and bifunctoriality for `PaperLib.FinOrdCat.osum`.
- `PaperLib.FinOrdCat.fiberObj_id`, `PaperLib.FinOrdCat.fiberObj_toPoint`,
  `PaperLib.FinOrdCat.fiberObj_fromEmpty`, `PaperLib.FinOrdCat.compFiberRestr_id`,
  `PaperLib.FinOrdCat.compFiberRestr_comp`, `PaperLib.FinOrdCat.fiberObj_compFiberRestr`,
  `PaperLib.FinOrdCat.fiberObj_osumHom_inl`, `PaperLib.FinOrdCat.fiberObj_osumHom_inr`: boundary
  fibers, functoriality of fiber restrictions, iterated fiber coherence, and summand fibers.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  Vol. 5, Springer-Verlag, New York, 1978, DOI `10.1007/978-1-4757-4721-8`.
- Emily Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN `048680903X`.
-/

public section

namespace PaperLib

section EpiIndicators

universe u

private def ltIndicator {α : Type u} [LinearOrder α] (m : α) : α →o ULift.{u} (Fin 2) where
  toFun b := if b < m then ULift.up 0 else ULift.up 1
  monotone' _ _ hb := by
    dsimp only; split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact False.elim (h₁ (lt_of_le_of_lt hb h₂))
    · exact le_rfl

private def leIndicator {α : Type u} [LinearOrder α] (m : α) : α →o ULift.{u} (Fin 2) where
  toFun b := if b ≤ m then ULift.up 0 else ULift.up 1
  monotone' _ _ hb := by
    dsimp only; split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact False.elim (h₁ (hb.trans h₂))
    · exact le_rfl

private lemma ltIndicator_eq_leIndicator_of_ne {α : Type u} [LinearOrder α] {m b : α} (hb : b ≠ m) :
    ltIndicator m b = leIndicator m b := by
  change (if b < m then ULift.up (0 : Fin 2) else ULift.up 1) =
    (if b ≤ m then ULift.up 0 else ULift.up 1)
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ h₁.le)
  · exact False.elim (hb (eq_of_le_of_not_lt h₂ h₁))
  · rfl

private lemma ltIndicator_ne_leIndicator_self {α : Type u} [LinearOrder α] (m : α) :
    ltIndicator m m ≠ leIndicator m m := by
  intro h
  change (if m < m then ULift.up (0 : Fin 2) else ULift.up 1) =
    (if m ≤ m then ULift.up 0 else ULift.up 1) at h
  simp only [lt_irrefl, ↓reduceIte, le_refl] at h
  exact absurd (congrArg ULift.down h) (by decide)

end EpiIndicators

section BundledFinLinOrd

open CategoryTheory

universe u

/-- Bundled concrete category $\mathbf{Ord}_{<\omega}$ of finite linear orders and monotone maps. -/
structure FinLinOrd : Type (u + 1) extends LinOrd.{u} where
  /-- Finiteness instance on the underlying carrier of a bundled finite linear order. -/
  [fintype : Fintype carrier]

attribute [instance] FinLinOrd.fintype

namespace FinLinOrd

/-- Coercion of a bundled finite linear order `X : FinLinOrd.{u}` to its underlying carrier type. -/
instance instCoeSort : CoeSort FinLinOrd.{u} (Type u) := ⟨fun X ↦ X.carrier⟩

@[simp, grind =] lemma mk_coe (X : LinOrd.{u}) [Fintype X] :
    ((FinLinOrd.mk X : FinLinOrd.{u}) : Type u) = X := rfl

/-- Category structure on `FinLinOrd.{u}` with monotone maps as morphisms. -/
instance instLargeCategory : LargeCategory FinLinOrd.{u} :=
  inferInstanceAs <| Category (InducedCategory _ toLinOrd)

/-- `ConcreteCategory` instance on `FinLinOrd.{u}` over `OrderHom`. -/
instance instConcreteCategory : ConcreteCategory FinLinOrd.{u} (· →o ·) :=
  inferInstanceAs <| ConcreteCategory (InducedCategory _ toLinOrd) _

/-- Bundle a finite linearly ordered type `α` as an object of `FinLinOrd.{u}`. -/
abbrev of (α : Type u) [LinearOrder α] [Fintype α] : FinLinOrd.{u} where carrier := α

/-- Underlying carrier of `FinLinOrd.of α`. -/
theorem coe_of (α : Type u) [LinearOrder α] [Fintype α] : ↥(of α) = α := rfl

/-- Bundle `f : X →o Y` between finite linear orders as a morphism in `FinLinOrd.{u}`. -/
abbrev ofHom {X Y : Type u} [LinearOrder X] [Fintype X] [LinearOrder Y] [Fintype Y] (f : X →o Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := FinLinOrd.{u}) f

@[simp, grind =] lemma hom_hom_id {X : FinLinOrd.{u}} : (𝟙 X : X ⟶ X).hom.hom = OrderHom.id := rfl

lemma id_apply (X : FinLinOrd.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := by simp

@[simp, grind =] lemma hom_hom_comp {X Y Z : FinLinOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.hom = g.hom.hom.comp f.hom.hom := rfl

lemma comp_apply {X Y Z : FinLinOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := by simp

/-- Two morphisms in `FinLinOrd.{u}` are equal if their underlying `OrderHom` maps agree. -/
@[ext] lemma hom_ext {X Y : FinLinOrd.{u}} {f g : X ⟶ Y} (hf : f.hom.hom = g.hom.hom) : f = g :=
  InducedCategory.hom_ext (ConcreteCategory.ext hf)

@[simp, grind =] lemma hom_hom_ofHom {X Y : Type u} [LinearOrder X] [Fintype X] [LinearOrder Y]
    [Fintype Y] (f : X →o Y) : (ofHom f).hom.hom = f := rfl

@[simp, grind =] lemma ofHom_hom {X Y : FinLinOrd.{u}} (f : X ⟶ Y) : ofHom f.hom.hom = f := rfl

/-- `FinLinOrd.{u}` is inhabited by the empty finite linear order `of PEmpty`. -/
instance instInhabited : Inhabited FinLinOrd.{u} := ⟨of PEmpty⟩

/-- Forgetful functor from `FinLinOrd.{u}` to `LinOrd.{u}`. -/
instance instHasForgetToLinOrd : HasForget₂ FinLinOrd.{u} LinOrd.{u} :=
  inferInstanceAs <| HasForget₂ (InducedCategory _ toLinOrd) _

/-- Forgetful functor from `FinLinOrd.{u}` to `FinPartOrd.{u}` forgetting totality of the order. -/
instance instHasForgetToFinPartOrd : HasForget₂ FinLinOrd.{u} FinPartOrd.{u} where
  forget₂ := { obj := fun X ↦ FinPartOrd.of X, map := fun f ↦ FinPartOrd.ofHom f.hom.hom }

/-- Inclusion functor from `NonemptyFinLinOrd.{u}` into `FinLinOrd.{u}` dropping nonemptiness. -/
instance instHasForgetFromNonemptyFinLinOrd :
    HasForget₂ NonemptyFinLinOrd.{u} FinLinOrd.{u} where
  forget₂ := { obj := fun X ↦ of X, map := fun f ↦ ofHom f.hom.hom }

/-- The inclusion functor `forget₂ NonemptyFinLinOrd.{u} FinLinOrd.{u}` is full. -/
instance instFullForgetFromNonemptyFinLinOrd :
    (forget₂ NonemptyFinLinOrd.{u} FinLinOrd.{u}).Full where
  map_surjective f := ⟨NonemptyFinLinOrd.ofHom f.hom.hom, rfl⟩

/-- The inclusion functor `forget₂ NonemptyFinLinOrd.{u} FinLinOrd.{u}` is faithful. -/
instance instFaithfulForgetFromNonemptyFinLinOrd :
    (forget₂ NonemptyFinLinOrd.{u} FinLinOrd.{u}).Faithful where
  map_injective h := NonemptyFinLinOrd.hom_ext (congrArg (fun k ↦ k.hom.hom) h)

section IsoAndEpiMono

variable {X Y : FinLinOrd.{u}}

/-- Construct an isomorphism `X ≅ Y` in `FinLinOrd.{u}` from an order isomorphism `X ≃o Y`. -/
@[expose] def isoMk (e : X ≃o Y) : X ≅ Y where
  hom := ofHom (e : X →o Y)
  inv := ofHom (e.symm : Y →o X)
  hom_inv_id := by ext; exact e.symm_apply_apply _
  inv_hom_id := by ext; exact e.apply_symm_apply _

lemma isoMk_def (e : X ≃o Y) :
    isoMk e =
      { hom := ofHom (e : X →o Y), inv := ofHom (e.symm : Y →o X)
        hom_inv_id := by ext; exact e.symm_apply_apply _
        inv_hom_id := by ext; exact e.apply_symm_apply _ } := rfl

@[simp, grind =] lemma isoMk_hom (e : X ≃o Y) : (isoMk e).hom = ofHom (e : X →o Y) := rfl

@[simp, grind =] lemma isoMk_inv (e : X ≃o Y) : (isoMk e).inv = ofHom (e.symm : Y →o X) := rfl

/-- A morphism in `FinLinOrd.{u}` is monic iff its underlying function is injective. -/
theorem mono_iff_injective (f : X ⟶ Y) : Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, ConcreteCategory.mono_of_injective f⟩
  let pt : FinLinOrd.{u} := of (ULift.{u} (Fin 1))
  let g₁ : pt ⟶ X := ofHom ⟨fun _ ↦ x₁, fun _ _ _ ↦ le_rfl⟩
  let g₂ : pt ⟶ X := ofHom ⟨fun _ ↦ x₂, fun _ _ _ ↦ le_rfl⟩
  have hg : g₁ ≫ f = g₂ ≫ f := hom_ext (OrderHom.ext _ _ (funext fun _ ↦ hx))
  exact DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom) ((cancel_mono f).mp hg))
    (ULift.up 0)

/-- A morphism in `FinLinOrd.{u}` is epic iff its underlying function is surjective. -/
theorem epi_iff_surjective (f : X ⟶ Y) : Epi f ↔ Function.Surjective f := by
  refine ⟨fun _ m ↦ ?_, ConcreteCategory.epi_of_surjective f⟩
  by_contra hm
  let two : FinLinOrd.{u} := of (ULift.{u} (Fin 2))
  let p₁ : Y ⟶ two := ofHom (ltIndicator m)
  let p₂ : Y ⟶ two := ofHom (leIndicator m)
  have hp : f ≫ p₁ = f ≫ p₂ := hom_ext (OrderHom.ext _ _ (funext fun x ↦
    ltIndicator_eq_leIndicator_of_ne fun hx ↦ hm ⟨x, hx⟩))
  exact ltIndicator_ne_leIndicator_self m
    (DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom) ((cancel_epi f).mp hp)) m)

/-- A morphism in `FinLinOrd.{u}` is an isomorphism iff its underlying function is bijective. -/
theorem isIso_iff_bijective (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ⟨inv f y, comp_apply (inv f) f y ▸ by simp⟩⟩,
    fun hf ↦ ?_⟩
  · simpa [← comp_apply] using congrArg (inv f) hx
  · let e : X ≃o Y :=
      (f.hom.hom.monotone.strictMono_of_injective hf.1).orderIsoOfSurjective f.hom.hom hf.2
    have he : (isoMk e).hom = f := hom_ext (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    exact he ▸ inferInstance

end IsoAndEpiMono

/-- Covariant order-duality functor on `FinLinOrd.{u}`, sending `X` to `of Xᵒᵈ`. -/
@[expose] def dual : FinLinOrd.{u} ⥤ FinLinOrd.{u} where
  obj X := of Xᵒᵈ
  map f := ofHom f.hom.hom.dual

lemma dual_def : dual.{u} = { obj := fun X ↦ of Xᵒᵈ, map := fun f ↦ ofHom f.hom.hom.dual } := rfl

@[simp, grind =] lemma dual_obj (X : FinLinOrd.{u}) : dual.obj X = of Xᵒᵈ := rfl

@[simp, grind =] lemma dual_map {X Y : FinLinOrd.{u}} (f : X ⟶ Y) :
    dual.map f = ofHom f.hom.hom.dual := rfl

/-- Self-inverse categorical equivalence `FinLinOrd.{u} ≌ FinLinOrd.{u}` induced by `OrderDual`. -/
@[expose] def dualEquiv : FinLinOrd.{u} ≌ FinLinOrd.{u} where
  functor := dual
  inverse := dual
  unitIso := NatIso.ofComponents fun X ↦ isoMk (OrderIso.dualDual X)
  counitIso := NatIso.ofComponents fun X ↦ isoMk (OrderIso.dualDual X).symm

lemma dualEquiv_def :
    dualEquiv.{u} =
      { functor := dual, inverse := dual
        unitIso := NatIso.ofComponents fun X ↦ isoMk (OrderIso.dualDual X)
        counitIso := NatIso.ofComponents fun X ↦ isoMk (OrderIso.dualDual X).symm } := rfl

@[simp, grind =] lemma dualEquiv_functor : dualEquiv.{u}.functor = dual.{u} := rfl

@[simp, grind =] lemma dualEquiv_inverse : dualEquiv.{u}.inverse = dual.{u} := rfl

@[simp, grind =] lemma dualEquiv_unitIso_hom_app (X : FinLinOrd.{u}) :
    dualEquiv.{u}.unitIso.hom.app X = ofHom (OrderIso.dualDual X : X →o Xᵒᵈᵒᵈ) := rfl

@[simp, grind =] lemma dualEquiv_counitIso_hom_app (X : FinLinOrd.{u}) :
    dualEquiv.{u}.counitIso.hom.app X = ofHom ((OrderIso.dualDual X).symm : Xᵒᵈᵒᵈ →o X) := rfl

/-- `FinLinOrd.{u}` is balanced: every monic epimorphism is an isomorphism. -/
instance instBalanced : Balanced FinLinOrd.{u} where
  isIso_of_mono_of_epi f :=
    (isIso_iff_bijective f).mpr
      ⟨(mono_iff_injective f).mp inferInstance, (epi_iff_surjective f).mp inferInstance⟩

end FinLinOrd

end BundledFinLinOrd

section SkeletalFinOrdCat

open CategoryTheory

universe u

/-- Small skeletal category $\Delta_+$ of standard finite ordinals $[n]_+ = \{0, \dots, n - 1\}$
of cardinality `S.card` and monotone maps, lifted to universe `u`. -/
@[ext]
structure FinOrdCat : Type u where
  /-- The cardinality $|S|$ of the finite totally ordered set $S \in \Delta_+$. -/
  card : ℕ

namespace FinOrdCat

/-- Underlying carrier type `ULift.{u} (Fin S.card) : Type u` of an object `S : FinOrdCat.{u}`. -/
@[expose] def Carrier (S : FinOrdCat.{u}) : Type u := ULift.{u} (Fin S.card)

lemma Carrier_def (S : FinOrdCat.{u}) : S.Carrier = ULift.{u} (Fin S.card) := rfl

/-- Coercion of `S : FinOrdCat.{u}` to its carrier type in `Type u`. -/
instance instCoeSort : CoeSort FinOrdCat.{u} (Type u) := ⟨Carrier⟩

/-- Linear order on the carrier of `S : FinOrdCat.{u}`, induced from `Fin S.card`. -/
instance instLinearOrderCarrier (S : FinOrdCat.{u}) : LinearOrder S :=
  LinearOrder.lift' (fun x : S ↦ x.down) ULift.down_injective

/-- `Fintype` instance on the carrier of `S : FinOrdCat.{u}`. -/
instance instFintypeCarrier (S : FinOrdCat.{u}) : Fintype S :=
  inferInstanceAs (Fintype (ULift.{u} (Fin S.card)))

/-- `Finite` instance on the carrier of `S : FinOrdCat.{u}`. -/
@[expose] instance instFiniteCarrier (S : FinOrdCat.{u}) : Finite S :=
  inferInstanceAs (Finite (ULift.{u} (Fin S.card)))

/-- `DecidableEq` instance on the carrier of `S : FinOrdCat.{u}`. -/
instance instDecidableEqCarrier (S : FinOrdCat.{u}) : DecidableEq S :=
  inferInstanceAs (DecidableEq (ULift.{u} (Fin S.card)))

@[simp] lemma card_carrier (S : FinOrdCat.{u}) : Fintype.card S = S.card :=
  (Fintype.card_congr (Equiv.ulift : S ≃ Fin S.card)).trans (Fintype.card_fin S.card)

/-- Canonical order isomorphism `S ≃o Fin S.card` for `S : FinOrdCat.{u}`. -/
@[expose] def toFinOrderIso (S : FinOrdCat.{u}) : S ≃o Fin S.card where
  toFun s := s.down
  invFun i := ULift.up i
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma toFinOrderIso_def (S : FinOrdCat.{u}) :
    S.toFinOrderIso =
      { toFun := fun s ↦ s.down, invFun := fun i ↦ ULift.up i
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } := rfl

/-- The underlying equivalence of `S.toFinOrderIso` is `Equiv.ulift`. -/
lemma toFinOrderIso_toEquiv (S : FinOrdCat.{u}) : S.toFinOrderIso.toEquiv = Equiv.ulift := rfl

@[grind =] lemma toFinOrderIso_apply (S : FinOrdCat.{u}) (s : S) :
    S.toFinOrderIso s = s.down := rfl

@[grind =] lemma toFinOrderIso_symm_apply (S : FinOrdCat.{u}) (i : Fin S.card) :
    S.toFinOrderIso.symm i = ULift.up i := rfl

/-- Small category structure on `FinOrdCat.{u}` with bundled monotone maps `S →o T` as morphisms. -/
instance instCategory : Category.{u} FinOrdCat.{u} where
  Hom S T := S →o T
  id _ := OrderHom.id
  comp f g := g.comp f

/-- `FunLike` instance on morphisms `S ⟶ T` in `FinOrdCat.{u}`. -/
instance instFunLikeHom (S T : FinOrdCat.{u}) : FunLike (S ⟶ T) S T :=
  inferInstanceAs (FunLike (S →o T) S T)

/-- `OrderHomClass` instance on morphisms `S ⟶ T` in `FinOrdCat.{u}`. -/
@[expose] instance instOrderHomClassHom (S T : FinOrdCat.{u}) : OrderHomClass (S ⟶ T) S T :=
  inferInstanceAs (OrderHomClass (S →o T) S T)

/-- Pointwise `PartialOrder` instance on morphisms `S ⟶ T` in `FinOrdCat.{u}`. -/
instance instPartialOrderHom (S T : FinOrdCat.{u}) : PartialOrder (S ⟶ T) :=
  inferInstanceAs (PartialOrder (S →o T))

/-- `Fintype` instance on morphisms `S ⟶ T` in `FinOrdCat.{u}`. -/
noncomputable instance instFintypeHom (S T : FinOrdCat.{u}) : Fintype (S ⟶ T) :=
  Fintype.ofInjective (DFunLike.coe : (S →o T) → (S → T)) DFunLike.coe_injective

/-- `DecidableEq` instance on morphisms `S ⟶ T` in `FinOrdCat.{u}`. -/
instance instDecidableEqHom (S T : FinOrdCat.{u}) : DecidableEq (S ⟶ T) :=
  inferInstanceAs (DecidableEq (S →o T))

/-- Two morphisms in `FinOrdCat.{u}` are equal if they agree pointwise on all elements. -/
@[ext] lemma hom_ext {S T : FinOrdCat.{u}} {f g : S ⟶ T} (h : ∀ s : S, f s = g s) : f = g :=
  OrderHom.ext _ _ (funext h)

@[simp, grind =] lemma id_apply (S : FinOrdCat.{u}) (s : S) : (𝟙 S : S ⟶ S) s = s := rfl

@[simp, grind =] lemma comp_apply {S T W : FinOrdCat.{u}} (f : S ⟶ T) (g : T ⟶ W) (s : S) :
    (f ≫ g : S ⟶ W) s = g (f s) := rfl

section IsoRigidity

variable {S T : FinOrdCat.{u}}

/-- Extract the order isomorphism `S ≃o T` underlying an isomorphism `S ≅ T` in `FinOrdCat.{u}`. -/
@[expose] def orderIsoOfIso (i : S ≅ T) : S ≃o T :=
  OrderIso.ofHomInv i.hom i.inv i.inv_hom_id i.hom_inv_id

lemma orderIsoOfIso_def (i : S ≅ T) :
    orderIsoOfIso i = OrderIso.ofHomInv i.hom i.inv i.inv_hom_id i.hom_inv_id := rfl

@[simp, grind =] lemma orderIsoOfIso_apply (i : S ≅ T) (s : S) : orderIsoOfIso i s = i.hom s := rfl

@[simp, grind =] lemma orderIsoOfIso_symm_apply (i : S ≅ T) (t : T) :
    (orderIsoOfIso i).symm t = i.inv t := rfl

/-- Construct an isomorphism `S ≅ T` in `FinOrdCat.{u}` from an order isomorphism `S ≃o T`. -/
@[expose] def isoOfOrderIso (e : S ≃o T) : S ≅ T where
  hom := (e : S →o T)
  inv := (e.symm : T →o S)
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

lemma isoOfOrderIso_def (e : S ≃o T) :
    isoOfOrderIso e =
      { hom := (e : S →o T), inv := (e.symm : T →o S)
        hom_inv_id := hom_ext e.symm_apply_apply
        inv_hom_id := hom_ext e.apply_symm_apply } := rfl

@[simp, grind =] lemma isoOfOrderIso_hom (e : S ≃o T) : (isoOfOrderIso e).hom = (e : S →o T) := rfl

@[simp, grind =] lemma isoOfOrderIso_inv (e : S ≃o T) :
    (isoOfOrderIso e).inv = (e.symm : T →o S) := rfl

@[simp, grind =] lemma orderIsoOfIso_isoOfOrderIso (e : S ≃o T) :
    orderIsoOfIso (isoOfOrderIso e) = e := OrderIso.ext rfl

@[simp, grind =] lemma isoOfOrderIso_orderIsoOfIso (i : S ≅ T) :
    isoOfOrderIso (orderIsoOfIso i) = i := Iso.ext rfl

/-- Two objects of `FinOrdCat.{u}` with order-isomorphic carriers are equal. -/
theorem eq_of_orderIso (e : S ≃o T) : S = T := by ext; simpa using Fintype.card_eq.mpr ⟨e.toEquiv⟩

/-- Two objects of `FinOrdCat.{u}` are equal iff their carriers admit an order isomorphism. -/
theorem eq_iff_nonempty_orderIso : S = T ↔ Nonempty (S ≃o T) :=
  ⟨fun h ↦ ⟨h ▸ OrderIso.refl S⟩, fun ⟨e⟩ ↦ eq_of_orderIso e⟩

end IsoRigidity

/-- Between any two objects of `FinOrdCat.{u}` there exists at most one isomorphism. -/
instance instSubsingletonIso (S T : FinOrdCat.{u}) : Subsingleton (S ≅ T) :=
  ⟨fun i j ↦ Iso.ext (hom_ext fun s ↦
    DFunLike.congr_fun (Subsingleton.elim (orderIsoOfIso i) (orderIsoOfIso j)) s)⟩

/-- Every automorphism `i : S ≅ S` in `FinOrdCat.{u}` equals `Iso.refl S`. -/
theorem iso_eq_refl {S : FinOrdCat.{u}} (i : S ≅ S) : i = Iso.refl S :=
  Subsingleton.elim i (Iso.refl S)

/-- Every endomorphism `f : S ⟶ S` in `FinOrdCat.{u}` that is an isomorphism equals `𝟙 S`. -/
theorem eq_id_of_isIso {S : FinOrdCat.{u}} (f : S ⟶ S) [IsIso f] : f = 𝟙 S :=
  congrArg Iso.hom (iso_eq_refl (asIso f))

/-- The category `FinOrdCat.{u}` is skeletal: isomorphic objects are equal. -/
theorem skeletal : Skeletal FinOrdCat.{u} := fun _ _ ⟨i⟩ ↦ eq_of_orderIso (orderIsoOfIso i)

/-- Canonical object $[|\alpha|]_+$ of `FinOrdCat.{u}` of cardinality `Fintype.card α`. -/
@[expose] def ofLinearOrder (α : Type*) [Fintype α] : FinOrdCat.{u} := ⟨Fintype.card α⟩

lemma ofLinearOrder_def (α : Type*) [Fintype α] : ofLinearOrder.{u} α = ⟨Fintype.card α⟩ := rfl

@[simp, grind =] lemma ofLinearOrder_card (α : Type*) [Fintype α] :
    (ofLinearOrder.{u} α).card = Fintype.card α := rfl

/-- Unique order isomorphism `α ≃o ofLinearOrder α` from a finite linear order `α` onto its
canonical representative in `FinOrdCat.{u}`. -/
@[expose] noncomputable def ofLinearOrderIso (α : Type*) [LinearOrder α] [Fintype α] :
    α ≃o ofLinearOrder.{u} α :=
  (Fintype.orderIsoFinOfCardEq α rfl).symm.trans (toFinOrderIso (ofLinearOrder.{u} α)).symm

lemma ofLinearOrderIso_def (α : Type*) [LinearOrder α] [Fintype α] :
    ofLinearOrderIso.{u} α =
      (Fintype.orderIsoFinOfCardEq α rfl).symm.trans (toFinOrderIso (ofLinearOrder.{u} α)).symm :=
  rfl

@[grind =] lemma ofLinearOrderIso_apply (α : Type*) [LinearOrder α] [Fintype α] (a : α) :
    ofLinearOrderIso.{u} α a = ULift.up ((Fintype.orderIsoFinOfCardEq α rfl).symm a) := rfl

@[grind =] lemma ofLinearOrderIso_symm_apply (α : Type*) [LinearOrder α] [Fintype α]
    (x : ofLinearOrder.{u} α) :
    (ofLinearOrderIso.{u} α).symm x = Fintype.orderIsoFinOfCardEq α rfl x.down := rfl

/-- Canonical inclusion functor exhibiting `FinOrdCat.{u}` as a skeleton of `FinLinOrd.{u}`. -/
@[expose] def skeletalFunctor : FinOrdCat.{u} ⥤ FinLinOrd.{u} where
  obj S := FinLinOrd.of S
  map f := FinLinOrd.ofHom f

lemma skeletalFunctor_def :
    skeletalFunctor.{u} = { obj := fun S ↦ FinLinOrd.of S, map := fun f ↦ FinLinOrd.ofHom f } := rfl

@[simp, grind =] lemma skeletalFunctor_obj (S : FinOrdCat.{u}) :
    skeletalFunctor.{u}.obj S = FinLinOrd.of S := rfl

@[simp, grind =] lemma skeletalFunctor_map {S T : FinOrdCat.{u}} (f : S ⟶ T) :
    skeletalFunctor.{u}.map f = FinLinOrd.ofHom f := rfl

/-- `FinOrdCat.skeletalFunctor` is full. -/
instance instFullSkeletalFunctor : skeletalFunctor.{u}.Full where
  map_surjective f := ⟨f.hom.hom, FinLinOrd.ofHom_hom f⟩

/-- `FinOrdCat.skeletalFunctor` is faithful. -/
instance instFaithfulSkeletalFunctor : skeletalFunctor.{u}.Faithful where
  map_injective h := congrArg (fun k ↦ k.hom.hom) h

/-- `FinOrdCat.skeletalFunctor` is essentially surjective onto `FinLinOrd.{u}`. -/
instance instEssSurjSkeletalFunctor : skeletalFunctor.{u}.EssSurj where
  mem_essImage X := ⟨ofLinearOrder.{u} X, ⟨FinLinOrd.isoMk (ofLinearOrderIso.{u} X).symm⟩⟩

/-- `FinOrdCat.skeletalFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceSkeletalFunctor : skeletalFunctor.{u}.IsEquivalence where

/-- Categorical equivalence between `FinOrdCat.{u}` and `FinLinOrd.{u}`. -/
@[expose] noncomputable def skeletalEquivalence : FinOrdCat.{u} ≌ FinLinOrd.{u} :=
  skeletalFunctor.{u}.asEquivalence

lemma skeletalEquivalence_def : skeletalEquivalence.{u} = skeletalFunctor.{u}.asEquivalence := rfl

@[simp, grind =] lemma skeletalEquivalence_functor :
    skeletalEquivalence.{u}.functor = skeletalFunctor.{u} := rfl

/-- `FinOrdCat.{u}` is a skeleton of `FinLinOrd.{u}` via `skeletalFunctor`. -/
theorem isSkeletonOf : IsSkeletonOf FinLinOrd.{u} FinOrdCat.{u} skeletalFunctor.{u} where
  skel := skeletal
  eqv := instIsEquivalenceSkeletalFunctor

/-- The empty ordered set $\emptyset = [0]_+ \in \Delta_+$. -/
@[expose] def empty : FinOrdCat.{u} := ⟨0⟩

lemma empty_def : empty.{u} = ⟨0⟩ := rfl

@[simp, grind =] lemma empty_card : (empty.{u}).card = 0 := rfl

/-- The carrier of `FinOrdCat.empty` is empty. -/
instance instIsEmptyEmpty : IsEmpty empty.{u} := ⟨fun x ↦ Fin.elim0 x.down⟩

/-- There is a unique morphism from `empty` to any `S : FinOrdCat.{u}`. -/
instance instUniqueFromEmpty (S : FinOrdCat.{u}) : Unique (empty.{u} ⟶ S) where
  default := ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩
  uniq _ := hom_ext fun a ↦ isEmptyElim a

/-- The empty ordinal `empty` is an initial object in `FinOrdCat.{u}`. -/
@[expose] def isInitialEmpty : Limits.IsInitial empty.{u} := Limits.IsInitial.ofUnique empty.{u}

lemma isInitialEmpty_def : isInitialEmpty.{u} = Limits.IsInitial.ofUnique empty.{u} := rfl

/-- The one-point ordered set $\mathrm{pt} = [1]_+ \in \Delta_+$. -/
@[expose] def point : FinOrdCat.{u} := ⟨1⟩

lemma point_def : point.{u} = ⟨1⟩ := rfl

@[simp, grind =] lemma point_card : (point.{u}).card = 1 := rfl

/-- The carrier of `FinOrdCat.point` has unique element `ULift.up 0`. -/
instance instUniquePoint : Unique point.{u} where
  default := ULift.up (0 : Fin 1)
  uniq x := ULift.ext (Fin.ext (Nat.lt_one_iff.mp x.down.isLt))

/-- For any `S : FinOrdCat.{u}`, there is a unique morphism `S ⟶ point`. -/
instance instUniqueToPoint (S : FinOrdCat.{u}) : Unique (S ⟶ point.{u}) where
  default := ⟨fun _ ↦ default, fun _ _ _ ↦ le_rfl⟩
  uniq _ := hom_ext fun _ ↦ Subsingleton.elim _ _

/-- The one-point ordinal `point` is a terminal object in `FinOrdCat.{u}`. -/
@[expose] def isTerminalPoint : Limits.IsTerminal point.{u} := Limits.IsTerminal.ofUnique point.{u}

lemma isTerminalPoint_def : isTerminalPoint.{u} = Limits.IsTerminal.ofUnique point.{u} := rfl

/-- The standard finite ordered set $[n]_+$ of cardinality $n \in \mathbb{N}$ in $\Delta_+$. -/
@[expose] def ofNat (n : ℕ) : FinOrdCat.{u} := ⟨n⟩

lemma ofNat_def (n : ℕ) : ofNat.{u} n = ⟨n⟩ := rfl

@[simp, grind =] lemma ofNat_card (n : ℕ) : (ofNat.{u} n).card = n := rfl

@[simp, grind =] lemma ofNat_zero : ofNat.{u} 0 = empty.{u} := rfl

@[simp, grind =] lemma ofNat_one : ofNat.{u} 1 = point.{u} := rfl

/-- The carrier of the two-element ordinal $[2]_+$ is nontrivial. -/
scoped instance instNontrivialOfNatTwo : Nontrivial (ofNat.{u} 2) :=
  ⟨⟨ULift.up (0 : Fin 2), ULift.up (1 : Fin 2),
    fun h ↦ absurd (congrArg ULift.down h) (by decide)⟩⟩

/-- The two-element object $[2]_+$ in $\Delta_+$ admits distinct endomorphisms. -/
theorem exists_hom_ne : ∃ f g : ofNat.{u} 2 ⟶ ofNat.{u} 2, f ≠ g := by
  refine ⟨𝟙 (ofNat.{u} 2), ⟨fun _ ↦ ULift.up (0 : Fin 2), fun _ _ _ ↦ le_rfl⟩, fun h ↦ ?_⟩
  have h1 : (1 : Fin 2) = 0 :=
    congrArg ULift.down (DFunLike.congr_fun h (ULift.up (1 : Fin 2)))
  exact absurd h1 (by decide)

/-- The endomorphism monoid `End (ofNat 2)` of $[2]_+$ in `FinOrdCat.{u}` is nontrivial. -/
scoped instance instNontrivialEndOfNatTwo : Nontrivial (End (ofNat.{u} 2)) :=
  let ⟨f, g, hfg⟩ := exists_hom_ne.{u}
  ⟨⟨End.of f, End.of g, fun h ↦ hfg (congrArg End.asHom h)⟩⟩

/-- A morphism in `FinOrdCat.{u}` is monic iff its underlying function is injective. -/
theorem mono_iff_injective {S T : FinOrdCat.{u}} (f : S ⟶ T) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ s₁ s₂ hs ↦ ?_,
    fun hf ↦ ⟨fun _ _ hg ↦ hom_ext fun x ↦ hf (DFunLike.congr_fun hg x)⟩⟩
  let g₁ : point.{u} ⟶ S := ⟨fun _ ↦ s₁, fun _ _ _ ↦ le_rfl⟩
  let g₂ : point.{u} ⟶ S := ⟨fun _ ↦ s₂, fun _ _ _ ↦ le_rfl⟩
  have hg : g₁ ≫ f = g₂ ≫ f := hom_ext fun _ ↦ hs
  exact DFunLike.congr_fun ((cancel_mono f).mp hg) default

/-- A morphism in `FinOrdCat.{u}` is epic iff its underlying function is surjective. -/
theorem epi_iff_surjective {S T : FinOrdCat.{u}} (f : S ⟶ T) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨fun _ m ↦ ?_,
    fun hf ↦ ⟨fun _ _ hg ↦ hom_ext (hf.forall.mpr fun x ↦ DFunLike.congr_fun hg x)⟩⟩
  by_contra hm
  let q₁ : T ⟶ ofNat.{u} 2 := ltIndicator m
  let q₂ : T ⟶ ofNat.{u} 2 := leIndicator m
  have hq : f ≫ q₁ = f ≫ q₂ :=
    hom_ext fun x ↦ ltIndicator_eq_leIndicator_of_ne fun hx ↦ hm ⟨x, hx⟩
  exact ltIndicator_ne_leIndicator_self m (DFunLike.congr_fun ((cancel_epi f).mp hq) m)

/-- A morphism in `FinOrdCat.{u}` is an isomorphism iff its underlying function is bijective. -/
theorem isIso_iff_bijective {S T : FinOrdCat.{u}} (f : S ⟶ T) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ ⟨fun s₁ s₂ hs ↦ ?_, fun t ↦ ⟨inv f t, comp_apply (inv f) f t ▸ by simp⟩⟩,
    fun hf ↦ ?_⟩
  · simpa [← comp_apply] using congrArg (inv f) hs
  · let e : S ≃o T := (f.monotone.strictMono_of_injective hf.1).orderIsoOfSurjective f hf.2
    have he : (isoOfOrderIso e).hom = f := hom_ext fun _ ↦ rfl
    exact he ▸ inferInstance

/-- `FinOrdCat.{u}` is balanced: every monic epimorphism is an isomorphism. -/
instance instBalanced : Balanced FinOrdCat.{u} where
  isIso_of_mono_of_epi f :=
    (isIso_iff_bijective f).mpr
      ⟨(mono_iff_injective f).mp inferInstance, (epi_iff_surjective f).mp inferInstance⟩

/-- Binary ordinal sum $S \oplus T \in \Delta_+$ placing all elements of $S$ strictly before $T$. -/
@[expose] def osum (S T : FinOrdCat.{u}) : FinOrdCat.{u} := ⟨S.card + T.card⟩

lemma osum_def (S T : FinOrdCat.{u}) : osum S T = ⟨S.card + T.card⟩ := rfl

@[simp, grind =] lemma osum_card (S T : FinOrdCat.{u}) : (osum S T).card = S.card + T.card := rfl

/-- Left strict unit law $\emptyset \oplus S = S$ in `FinOrdCat.{u}`. -/
@[simp, grind =] theorem empty_osum (S : FinOrdCat.{u}) : osum empty.{u} S = S := by ext; simp

/-- Right strict unit law $S \oplus \emptyset = S$ in `FinOrdCat.{u}`. -/
@[simp, grind =] theorem osum_empty (S : FinOrdCat.{u}) : osum S empty.{u} = S := by ext; simp

/-- Cardinality of the binary lexicographic sum `S ⊕ₗ T` of carriers in `FinOrdCat.{u}`. -/
theorem card_sumLex (S T : FinOrdCat.{u}) : Fintype.card (S ⊕ₗ T) = S.card + T.card := by simp

/-- Unique order isomorphism `(S ⊕ₗ T) ≃o osum S T` identifying the ordinal sum with `S ⊕ₗ T`. -/
@[expose] noncomputable def osumOrderIso (S T : FinOrdCat.{u}) : (S ⊕ₗ T) ≃o osum S T :=
  (ofLinearOrderIso.{u} (S ⊕ₗ T)).trans
    (OrderIso.castFiber Carrier (FinOrdCat.ext (card_sumLex S T)))

lemma osumOrderIso_def (S T : FinOrdCat.{u}) :
    osumOrderIso S T =
      (ofLinearOrderIso.{u} (S ⊕ₗ T)).trans
        (OrderIso.castFiber Carrier (FinOrdCat.ext (card_sumLex S T))) := rfl

@[grind =] lemma osumOrderIso_apply (S T : FinOrdCat.{u}) (x : S ⊕ₗ T) :
    osumOrderIso S T x =
      OrderIso.castFiber Carrier (FinOrdCat.ext (card_sumLex S T))
        (ofLinearOrderIso.{u} (S ⊕ₗ T) x) := rfl

@[grind =] lemma osumOrderIso_symm_apply (S T : FinOrdCat.{u}) (y : osum S T) :
    (osumOrderIso S T).symm y =
      (ofLinearOrderIso.{u} (S ⊕ₗ T)).symm
        (OrderIso.castFiber Carrier (FinOrdCat.ext (card_sumLex S T)).symm y) := by
  change (ofLinearOrderIso.{u} (S ⊕ₗ T)).symm
    ((OrderIso.castFiber Carrier (FinOrdCat.ext (card_sumLex S T))).symm y) = _
  rw [OrderIso.castFiber_symm]

/-- Left monotone inclusion $S \to S \oplus T$ into the binary ordinal sum in `FinOrdCat.{u}`. -/
@[expose] noncomputable def inlOsum (S T : FinOrdCat.{u}) : S ⟶ osum S T :=
  (osumOrderIso S T : (S ⊕ₗ T) →o osum S T).comp (OrderHom.sumLexInl S T)

lemma inlOsum_def (S T : FinOrdCat.{u}) :
    inlOsum S T = (osumOrderIso S T : (S ⊕ₗ T) →o osum S T).comp (OrderHom.sumLexInl S T) := rfl

/-- Right monotone inclusion $T \to S \oplus T$ into the binary ordinal sum in `FinOrdCat.{u}`. -/
@[expose] noncomputable def inrOsum (S T : FinOrdCat.{u}) : T ⟶ osum S T :=
  (osumOrderIso S T : (S ⊕ₗ T) →o osum S T).comp (OrderHom.sumLexInr S T)

lemma inrOsum_def (S T : FinOrdCat.{u}) :
    inrOsum S T = (osumOrderIso S T : (S ⊕ₗ T) →o osum S T).comp (OrderHom.sumLexInr S T) := rfl

@[grind =] lemma inlOsum_apply (S T : FinOrdCat.{u}) (s : S) :
    inlOsum S T s = osumOrderIso S T (toLex (Sum.inl s)) :=
  congrArg (osumOrderIso S T) (OrderHom.sumLexInl_apply s)

@[grind =] lemma inrOsum_apply (S T : FinOrdCat.{u}) (t : T) :
    inrOsum S T t = osumOrderIso S T (toLex (Sum.inr t)) :=
  congrArg (osumOrderIso S T) (OrderHom.sumLexInr_apply t)

/-- Every left summand element lies strictly below every right summand element in `osum S T`. -/
theorem inlOsum_lt_inrOsum (S T : FinOrdCat.{u}) (s : S) (t : T) :
    inlOsum S T s < inrOsum S T t := by
  rw [inlOsum_apply, inrOsum_apply, OrderIso.lt_iff_lt]; exact Sum.Lex.sep s t

/-- Every left summand element is dominated by every right summand element in `osum S T`. -/
theorem inlOsum_le_inrOsum (S T : FinOrdCat.{u}) (s : S) (t : T) :
    inlOsum S T s ≤ inrOsum S T t :=
  (inlOsum_lt_inrOsum S T s t).le

section OsumDesc

variable {S T W : FinOrdCat.{u}}

/-- `inlOsum S T` and `inrOsum S T` are jointly epimorphic out of `osum S T`. -/
theorem osum_hom_ext {h₁ h₂ : osum S T ⟶ W}
    (hl : inlOsum S T ≫ h₁ = inlOsum S T ≫ h₂)
    (hr : inrOsum S T ≫ h₁ = inrOsum S T ≫ h₂) : h₁ = h₂ := by
  ext z
  obtain ⟨u, rfl⟩ := (osumOrderIso S T).surjective z
  induction u using Lex.rec with | h u =>
  rcases u with s | t
  · simpa only [comp_apply, inlOsum_apply] using DFunLike.congr_fun hl s
  · simpa only [comp_apply, inrOsum_apply] using DFunLike.congr_fun hr t

/-- Two morphisms out of `osum S T` are equal iff they agree on `inlOsum S T` and `inrOsum S T`. -/
theorem osum_hom_ext_iff {h₁ h₂ : osum S T ⟶ W} :
    h₁ = h₂ ↔ inlOsum S T ≫ h₁ = inlOsum S T ≫ h₂ ∧ inrOsum S T ≫ h₁ = inrOsum S T ≫ h₂ :=
  ⟨fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨hl, hr⟩ ↦ osum_hom_ext hl hr⟩

/-- Cross-dominated copairing $[f, g]_{\oplus} : S \oplus T \to W$ in `FinOrdCat.{u}` of morphisms
$f : S \to W$ and $g : T \to W$ satisfying $\forall s \in S,\, \forall t \in T,\, f(s) \le g(t)$. -/
@[expose] noncomputable def osumDesc (f : S ⟶ W) (g : T ⟶ W) (h : ∀ (s : S) (t : T), f s ≤ g t) :
    osum S T ⟶ W :=
  (OrderHom.sumLexDesc f g h).comp ((osumOrderIso S T).symm : osum S T →o (S ⊕ₗ T))

lemma osumDesc_def (f : S ⟶ W) (g : T ⟶ W) (h : ∀ (s : S) (t : T), f s ≤ g t) :
    osumDesc f g h =
      (OrderHom.sumLexDesc f g h).comp ((osumOrderIso S T).symm : osum S T →o (S ⊕ₗ T)) := rfl

@[simp, grind =] lemma osumDesc_osumOrderIso_apply (f : S ⟶ W) (g : T ⟶ W)
    (h : ∀ (s : S) (t : T), f s ≤ g t) (x : S ⊕ₗ T) :
    osumDesc f g h (osumOrderIso S T x) = OrderHom.sumLexDesc f g h x :=
  congrArg (OrderHom.sumLexDesc f g h) ((osumOrderIso S T).symm_apply_apply x)

@[simp, grind =] lemma osumDesc_inlOsum (f : S ⟶ W) (g : T ⟶ W)
    (h : ∀ (s : S) (t : T), f s ≤ g t) (s : S) : osumDesc f g h (inlOsum S T s) = f s := by
  rw [inlOsum_apply, osumDesc_osumOrderIso_apply, OrderHom.sumLexDesc_inl]

@[simp, grind =] lemma osumDesc_inrOsum (f : S ⟶ W) (g : T ⟶ W)
    (h : ∀ (s : S) (t : T), f s ≤ g t) (t : T) : osumDesc f g h (inrOsum S T t) = g t := by
  rw [inrOsum_apply, osumDesc_osumOrderIso_apply, OrderHom.sumLexDesc_inr]

/-- Precomposing `osumDesc f g h` with `inlOsum S T` recovers `f`. -/
@[simp, grind =] lemma inlOsum_comp_osumDesc (f : S ⟶ W) (g : T ⟶ W)
    (h : ∀ (s : S) (t : T), f s ≤ g t) : inlOsum S T ≫ osumDesc f g h = f :=
  hom_ext (osumDesc_inlOsum f g h)

/-- Precomposing `osumDesc f g h` with `inrOsum S T` recovers `g`. -/
@[simp, grind =] lemma inrOsum_comp_osumDesc (f : S ⟶ W) (g : T ⟶ W)
    (h : ∀ (s : S) (t : T), f s ≤ g t) : inrOsum S T ≫ osumDesc f g h = g :=
  hom_ext (osumDesc_inrOsum f g h)

/-- Universal uniqueness property of `osumDesc`: `k = osumDesc f g h` iff `inlOsum S T ≫ k = f`
and `inrOsum S T ≫ k = g`. -/
theorem eq_osumDesc_iff (k : osum S T ⟶ W) (f : S ⟶ W) (g : T ⟶ W)
    (h : ∀ (s : S) (t : T), f s ≤ g t) :
    k = osumDesc f g h ↔ inlOsum S T ≫ k = f ∧ inrOsum S T ≫ k = g :=
  ⟨fun hk ↦ ⟨hk ▸ inlOsum_comp_osumDesc f g h, hk ▸ inrOsum_comp_osumDesc f g h⟩,
    fun ⟨hl, hr⟩ ↦ osum_hom_ext
      (hl.trans (inlOsum_comp_osumDesc f g h).symm)
      (hr.trans (inrOsum_comp_osumDesc f g h).symm)⟩

/-- Universal copairing existence criterion for `osum S T`: `f : S ⟶ W` and `g : T ⟶ W` factor
jointly through `inlOsum S T` and `inrOsum S T` iff `∀ (s : S) (t : T), f s ≤ g t`. -/
theorem exists_osum_comp_eq_iff (f : S ⟶ W) (g : T ⟶ W) :
    (∃ h : osum S T ⟶ W, inlOsum S T ≫ h = f ∧ inrOsum S T ≫ h = g) ↔
      ∀ (s : S) (t : T), f s ≤ g t :=
  ⟨fun ⟨h, hl, hr⟩ s t ↦ by
    rw [← hl, ← hr, comp_apply, comp_apply]; exact h.monotone (inlOsum_le_inrOsum S T s t),
  fun hle ↦ ⟨osumDesc f g hle, inlOsum_comp_osumDesc f g hle, inrOsum_comp_osumDesc f g hle⟩⟩

end OsumDesc

section OsumHom

variable {S₁ S₂ T₁ T₂ : FinOrdCat.{u}} (f : S₁ ⟶ S₂) (g : T₁ ⟶ T₂)

/-- Bifunctorial action of `osum` on morphisms $f : S_1 \to S_2$ and $g : T_1 \to T_2$. -/
@[expose] noncomputable def osumHom : osum S₁ T₁ ⟶ osum S₂ T₂ :=
  ((osumOrderIso S₂ T₂ : (S₂ ⊕ₗ T₂) →o osum S₂ T₂).comp (OrderHom.sumLexMap f g)).comp
    ((osumOrderIso S₁ T₁).symm : osum S₁ T₁ →o (S₁ ⊕ₗ T₁))

lemma osumHom_def :
    osumHom f g =
      ((osumOrderIso S₂ T₂ : (S₂ ⊕ₗ T₂) →o osum S₂ T₂).comp (OrderHom.sumLexMap f g)).comp
        ((osumOrderIso S₁ T₁).symm : osum S₁ T₁ →o (S₁ ⊕ₗ T₁)) := rfl

@[simp, grind =] lemma osumHom_osumOrderIso_apply (x : S₁ ⊕ₗ T₁) :
    osumHom f g (osumOrderIso S₁ T₁ x) = osumOrderIso S₂ T₂ (OrderHom.sumLexMap f g x) :=
  congrArg (fun y ↦ osumOrderIso S₂ T₂ (OrderHom.sumLexMap f g y))
    ((osumOrderIso S₁ T₁).symm_apply_apply x)

/-- `osumHom f g` acts as `f` on left summand elements `inlOsum S₁ T₁ s`. -/
@[simp, grind =] theorem osumHom_inlOsum (s : S₁) :
    osumHom f g (inlOsum S₁ T₁ s) = inlOsum S₂ T₂ (f s) := by
  rw [inlOsum_apply, osumHom_osumOrderIso_apply, OrderHom.sumLexMap_inl, inlOsum_apply]

/-- `osumHom f g` acts as `g` on right summand elements `inrOsum S₁ T₁ t`. -/
@[simp, grind =] theorem osumHom_inrOsum (t : T₁) :
    osumHom f g (inrOsum S₁ T₁ t) = inrOsum S₂ T₂ (g t) := by
  rw [inrOsum_apply, osumHom_osumOrderIso_apply, OrderHom.sumLexMap_inr, inrOsum_apply]

/-- Naturality of the left inclusion `inlOsum` with respect to `osumHom f g`. -/
@[simp, grind =] lemma inlOsum_comp_osumHom : inlOsum S₁ T₁ ≫ osumHom f g = f ≫ inlOsum S₂ T₂ :=
  hom_ext (osumHom_inlOsum f g)

/-- Naturality of the right inclusion `inrOsum` with respect to `osumHom f g`. -/
@[simp, grind =] lemma inrOsum_comp_osumHom : inrOsum S₁ T₁ ≫ osumHom f g = g ≫ inrOsum S₂ T₂ :=
  hom_ext (osumHom_inrOsum f g)

/-- Equivalence of the transport and copairing characterizations of `osumHom f g`. -/
theorem osumHom_eq_osumDesc :
    osumHom f g =
      osumDesc (f ≫ inlOsum S₂ T₂) (g ≫ inrOsum S₂ T₂)
        (fun s t ↦ inlOsum_le_inrOsum S₂ T₂ (f s) (g t)) :=
  (eq_osumDesc_iff _ _ _ _).mpr ⟨inlOsum_comp_osumHom f g, inrOsum_comp_osumHom f g⟩

end OsumHom

/-- `osumHom` preserves identity morphisms. -/
@[simp, grind =] theorem osumHom_id (S T : FinOrdCat.{u}) : osumHom (𝟙 S) (𝟙 T) = 𝟙 (osum S T) :=
  osum_hom_ext (by simp) (by simp)

/-- `osumHom` preserves composition of morphisms. -/
@[simp, grind =] theorem osumHom_comp {S₁ S₂ S₃ T₁ T₂ T₃ : FinOrdCat.{u}}
    (f₁ : S₁ ⟶ S₂) (f₂ : S₂ ⟶ S₃) (g₁ : T₁ ⟶ T₂) (g₂ : T₂ ⟶ T₃) :
    osumHom (f₁ ≫ f₂) (g₁ ≫ g₂) = osumHom f₁ g₁ ≫ osumHom f₂ g₂ :=
  osum_hom_ext (by ext; simp) (by ext; simp)

section FiberBasic

variable {S T : FinOrdCat.{u}} (φ : S ⟶ T) (t : T)

/-- Fiber object $\varphi^{-1}(t) \in \Delta_+$ of a morphism $\varphi : S \to T$ over $t \in T$. -/
@[expose] def fiberObj : FinOrdCat.{u} := ofLinearOrder.{u} (OrderHom.fiber φ t)

lemma fiberObj_def : fiberObj φ t = ofLinearOrder.{u} (OrderHom.fiber φ t) := rfl

@[simp, grind =] lemma fiberObj_card : (fiberObj φ t).card = Fintype.card (OrderHom.fiber φ t) :=
  rfl

/-- Unique order isomorphism `OrderHom.fiber φ t ≃o fiberObj φ t`. -/
@[expose] noncomputable def fiberOrderIso : OrderHom.fiber φ t ≃o fiberObj φ t :=
  ofLinearOrderIso.{u} (OrderHom.fiber φ t)

lemma fiberOrderIso_def : fiberOrderIso φ t = ofLinearOrderIso.{u} (OrderHom.fiber φ t) := rfl

@[grind =] lemma fiberOrderIso_apply (u : OrderHom.fiber φ t) :
    fiberOrderIso φ t u = ofLinearOrderIso.{u} (OrderHom.fiber φ t) u := rfl

@[grind =] lemma fiberOrderIso_symm_apply (x : fiberObj φ t) :
    (fiberOrderIso φ t).symm x = (ofLinearOrderIso.{u} (OrderHom.fiber φ t)).symm x := rfl

/-- Canonical order embedding `fiberObj φ t ↪o S` of the fiber object into the domain $S$. -/
@[expose] noncomputable def fiberEmb : fiberObj φ t ↪o S :=
  (fiberOrderIso φ t).symm.toOrderEmbedding.trans (OrderHom.fiberEmb φ t)

lemma fiberEmb_def :
    fiberEmb φ t = (fiberOrderIso φ t).symm.toOrderEmbedding.trans (OrderHom.fiberEmb φ t) := rfl

/-- Every element embedded by `fiberEmb φ t` maps to `t` under `φ`. -/
@[simp, grind =] lemma apply_fiberEmb (x : fiberObj φ t) : φ (fiberEmb φ t x) = t := by
  rw [fiberEmb_def, RelEmbedding.trans_apply, OrderHom.apply_fiberEmb]

@[simp, grind =] lemma fiberEmb_fiberOrderIso_apply (u : OrderHom.fiber φ t) :
    fiberEmb φ t (fiberOrderIso φ t u) = u.1 := by
  rw [fiberEmb_def, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
    OrderIso.symm_apply_apply, OrderHom.fiberEmb_apply]

end FiberBasic

/-- Each fiber of the identity morphism $\mathrm{id}_S$ equals the one-point object `point`. -/
@[simp, grind =] theorem fiberObj_id (S : FinOrdCat.{u}) (s : S) :
    fiberObj (𝟙 S) s = point.{u} := by
  have : Unique (OrderHom.fiber (𝟙 S) s) := OrderHom.instUniqueFiberId s
  ext; simp

/-- Each fiber of any morphism `φ : S ⟶ point` to the one-point object equals `S`. -/
@[simp, grind =] theorem fiberObj_toPoint {S : FinOrdCat.{u}} (φ : S ⟶ point.{u}) (pt : point.{u}) :
    fiberObj φ pt = S := by
  apply eq_of_orderIso
  exact (fiberOrderIso φ pt).symm.trans
    { toFun := fun x ↦ x.1, invFun := fun s ↦ ⟨s, Subsingleton.elim (φ s) pt⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Each fiber of any morphism $\emptyset \to S$ equals the empty ordered set `empty`. -/
@[simp, grind =] theorem fiberObj_fromEmpty {S : FinOrdCat.{u}} (φ : empty.{u} ⟶ S) (s : S) :
    fiberObj φ s = empty.{u} := by ext; simp

section CompFiberRestr

variable {S T W : FinOrdCat.{u}} (ψ : T ⟶ W) (φ : S ⟶ T) (w : W)

/-- Restriction of $\varphi : S \to T$ to $(\psi \circ \varphi)^{-1}(w) \to \psi^{-1}(w)$. -/
@[expose] noncomputable def compFiberRestr : fiberObj (φ ≫ ψ) w ⟶ fiberObj ψ w where
  toFun x := fiberOrderIso ψ w ⟨φ (fiberEmb (φ ≫ ψ) w x), apply_fiberEmb (φ ≫ ψ) w x⟩
  monotone' _ _ h := (fiberOrderIso ψ w).monotone (φ.monotone ((fiberEmb (φ ≫ ψ) w).monotone h))

lemma compFiberRestr_def :
    compFiberRestr ψ φ w =
      ⟨fun x ↦ fiberOrderIso ψ w ⟨φ (fiberEmb (φ ≫ ψ) w x), apply_fiberEmb (φ ≫ ψ) w x⟩,
        fun _ _ h ↦
          (fiberOrderIso ψ w).monotone (φ.monotone ((fiberEmb (φ ≫ ψ) w).monotone h))⟩ := rfl

@[grind =] lemma compFiberRestr_apply (x : fiberObj (φ ≫ ψ) w) :
    compFiberRestr ψ φ w x =
      fiberOrderIso ψ w ⟨φ (fiberEmb (φ ≫ ψ) w x), apply_fiberEmb (φ ≫ ψ) w x⟩ := rfl

/-- Commuting square relating `compFiberRestr ψ φ w` with the fiber embeddings `fiberEmb`. -/
@[simp, grind =] lemma fiberEmb_compFiberRestr (x : fiberObj (φ ≫ ψ) w) :
    fiberEmb ψ w (compFiberRestr ψ φ w x) = φ (fiberEmb (φ ≫ ψ) w x) :=
  fiberEmb_fiberOrderIso_apply ψ w ⟨φ (fiberEmb (φ ≫ ψ) w x), apply_fiberEmb (φ ≫ ψ) w x⟩

/-- Uniqueness of `compFiberRestr ψ φ w` via its commuting square with `fiberEmb`. -/
theorem eq_compFiberRestr_iff (k : fiberObj (φ ≫ ψ) w ⟶ fiberObj ψ w) :
    k = compFiberRestr ψ φ w ↔
      ∀ x : fiberObj (φ ≫ ψ) w, fiberEmb ψ w (k x) = φ (fiberEmb (φ ≫ ψ) w x) :=
  ⟨fun hk x ↦ hk ▸ fiberEmb_compFiberRestr ψ φ w x,
    fun hk ↦ hom_ext fun x ↦
      (fiberEmb ψ w).injective ((hk x).trans (fiberEmb_compFiberRestr ψ φ w x).symm)⟩

/-- Order isomorphism between `OrderHom.fiber (compFiberRestr ψ φ w) t` and
`OrderHom.fiber φ (fiberEmb ψ w t)`. -/
@[expose] noncomputable def compFiberRestrRawOrderIso (t : fiberObj ψ w) :
    OrderHom.fiber (compFiberRestr ψ φ w) t ≃o OrderHom.fiber φ (fiberEmb ψ w t) where
  toFun y := ⟨fiberEmb (φ ≫ ψ) w y.1, by rw [← fiberEmb_compFiberRestr, y.2]⟩
  invFun s := ⟨fiberOrderIso (φ ≫ ψ) w ⟨s.1, by rw [comp_apply, s.2, apply_fiberEmb]⟩, by
    apply (fiberEmb ψ w).injective
    rw [fiberEmb_compFiberRestr, fiberEmb_fiberOrderIso_apply, s.2]⟩
  left_inv y := Subtype.ext ((fiberOrderIso (φ ≫ ψ) w).apply_symm_apply y.1)
  right_inv s := Subtype.ext (fiberEmb_fiberOrderIso_apply (φ ≫ ψ) w ⟨s.1, _⟩)
  map_rel_iff' := (fiberEmb (φ ≫ ψ) w).map_rel_iff

lemma compFiberRestrRawOrderIso_def (t : fiberObj ψ w) :
    compFiberRestrRawOrderIso ψ φ w t =
      { toFun := fun y ↦ ⟨fiberEmb (φ ≫ ψ) w y.1, by rw [← fiberEmb_compFiberRestr, y.2]⟩
        invFun := fun s ↦ ⟨fiberOrderIso (φ ≫ ψ) w ⟨s.1, by rw [comp_apply, s.2, apply_fiberEmb]⟩,
          by apply (fiberEmb ψ w).injective
             rw [fiberEmb_compFiberRestr, fiberEmb_fiberOrderIso_apply, s.2]⟩
        left_inv := fun y ↦ Subtype.ext ((fiberOrderIso (φ ≫ ψ) w).apply_symm_apply y.1)
        right_inv := fun s ↦ Subtype.ext (fiberEmb_fiberOrderIso_apply (φ ≫ ψ) w ⟨s.1, _⟩)
        map_rel_iff' := (fiberEmb (φ ≫ ψ) w).map_rel_iff } := rfl

@[simp, grind =] lemma compFiberRestrRawOrderIso_apply_coe (t : fiberObj ψ w)
    (y : OrderHom.fiber (compFiberRestr ψ φ w) t) :
    (compFiberRestrRawOrderIso ψ φ w t y).1 = fiberEmb (φ ≫ ψ) w y.1 := rfl

@[simp, grind =] lemma compFiberRestrRawOrderIso_symm_apply_coe (t : fiberObj ψ w)
    (s : OrderHom.fiber φ (fiberEmb ψ w t)) :
    fiberEmb (φ ≫ ψ) w ((compFiberRestrRawOrderIso ψ φ w t).symm s).1 = s.1 :=
  fiberEmb_fiberOrderIso_apply (φ ≫ ψ) w ⟨s.1, _⟩

/-- Canonical order isomorphism between `fiberObj (compFiberRestr ψ φ w) t` and
`fiberObj φ (fiberEmb ψ w t)`. -/
@[expose] noncomputable def compFiberRestrFiberOrderIso (t : fiberObj ψ w) :
    fiberObj (compFiberRestr ψ φ w) t ≃o fiberObj φ (fiberEmb ψ w t) :=
  (fiberOrderIso (compFiberRestr ψ φ w) t).symm.trans
    ((compFiberRestrRawOrderIso ψ φ w t).trans (fiberOrderIso φ (fiberEmb ψ w t)))

lemma compFiberRestrFiberOrderIso_def (t : fiberObj ψ w) :
    compFiberRestrFiberOrderIso ψ φ w t =
      (fiberOrderIso (compFiberRestr ψ φ w) t).symm.trans
        ((compFiberRestrRawOrderIso ψ φ w t).trans (fiberOrderIso φ (fiberEmb ψ w t))) := rfl

@[grind =] lemma compFiberRestrFiberOrderIso_apply (t : fiberObj ψ w)
    (x : fiberObj (compFiberRestr ψ φ w) t) :
    compFiberRestrFiberOrderIso ψ φ w t x =
      fiberOrderIso φ (fiberEmb ψ w t)
        (compFiberRestrRawOrderIso ψ φ w t ((fiberOrderIso (compFiberRestr ψ φ w) t).symm x)) :=
  rfl

@[grind =] lemma compFiberRestrFiberOrderIso_symm_apply (t : fiberObj ψ w)
    (y : fiberObj φ (fiberEmb ψ w t)) :
    (compFiberRestrFiberOrderIso ψ φ w t).symm y =
      fiberOrderIso (compFiberRestr ψ φ w) t
        ((compFiberRestrRawOrderIso ψ φ w t).symm ((fiberOrderIso φ (fiberEmb ψ w t)).symm y)) :=
  rfl

@[simp, grind =] lemma fiberEmb_compFiberRestrFiberOrderIso_apply (t : fiberObj ψ w)
    (x : fiberObj (compFiberRestr ψ φ w) t) :
    fiberEmb φ (fiberEmb ψ w t) (compFiberRestrFiberOrderIso ψ φ w t x) =
      fiberEmb (φ ≫ ψ) w (fiberEmb (compFiberRestr ψ φ w) t x) := by
  simp only [compFiberRestrFiberOrderIso_apply, fiberEmb_fiberOrderIso_apply,
    compFiberRestrRawOrderIso_apply_coe]
  rfl

@[simp, grind =] lemma fiberEmb_compFiberRestrFiberOrderIso_symm_apply (t : fiberObj ψ w)
    (y : fiberObj φ (fiberEmb ψ w t)) :
    fiberEmb (φ ≫ ψ) w (fiberEmb (compFiberRestr ψ φ w) t
      ((compFiberRestrFiberOrderIso ψ φ w t).symm y)) = fiberEmb φ (fiberEmb ψ w t) y := by
  simp only [compFiberRestrFiberOrderIso_symm_apply]
  rw [fiberEmb_fiberOrderIso_apply, compFiberRestrRawOrderIso_symm_apply_coe]
  rfl

/-- Iterated fiber coherence: `fiberObj (compFiberRestr ψ φ w) t = fiberObj φ (fiberEmb ψ w t)`. -/
@[simp, grind =] theorem fiberObj_compFiberRestr (t : fiberObj ψ w) :
    fiberObj (compFiberRestr ψ φ w) t = fiberObj φ (fiberEmb ψ w t) :=
  eq_of_orderIso (compFiberRestrFiberOrderIso ψ φ w t)

end CompFiberRestr

/-- Restricting `𝟙 T` to the fiber over `w : W` yields `𝟙 (fiberObj ψ w)`. -/
@[simp, grind =] theorem compFiberRestr_id {T W : FinOrdCat.{u}} (ψ : T ⟶ W) (w : W) :
    compFiberRestr ψ (𝟙 T) w = 𝟙 (fiberObj ψ w) := by
  ext x; exact (fiberEmb ψ w).injective (fiberEmb_compFiberRestr ψ (𝟙 T) w x)

/-- Functoriality of `compFiberRestr` with respect to triple composition $\chi \circ \psi \circ
\varphi$. -/
@[simp, grind =] theorem compFiberRestr_comp {S T W U : FinOrdCat.{u}} (χ : W ⟶ U) (ψ : T ⟶ W)
    (φ : S ⟶ T) (u : U) :
    compFiberRestr (ψ ≫ χ) φ u ≫ compFiberRestr χ ψ u = compFiberRestr χ (φ ≫ ψ) u := by
  ext x
  apply (fiberEmb χ u).injective
  rw [comp_apply, fiberEmb_compFiberRestr, fiberEmb_compFiberRestr]
  exact (fiberEmb_compFiberRestr χ (φ ≫ ψ) u x).symm

/-- Left summand fiber identity: `fiberObj (osumHom f g) (inlOsum S₂ T₂ s₂) = fiberObj f s₂`. -/
@[simp, grind =] theorem fiberObj_osumHom_inl {S₁ S₂ T₁ T₂ : FinOrdCat.{u}}
    (f : S₁ ⟶ S₂) (g : T₁ ⟶ T₂) (s₂ : S₂) :
    fiberObj (osumHom f g) (inlOsum S₂ T₂ s₂) = fiberObj f s₂ := by
  rw [inlOsum_apply]
  exact eq_of_orderIso <|
    (fiberOrderIso (osumHom f g) (osumOrderIso S₂ T₂ (toLex (Sum.inl s₂)))).symm.trans <|
      ((OrderHom.sumLexMapInlFiberOrderIso f g s₂).trans
        (OrderHom.fiberCongrOrderIso (OrderHom.sumLexMap f g) (osumHom f g)
          (osumOrderIso S₁ T₁) (osumOrderIso S₂ T₂) (osumHom_osumOrderIso_apply f g)
          (toLex (Sum.inl s₂)))).symm.trans (fiberOrderIso f s₂)

/-- Right summand fiber identity: `fiberObj (osumHom f g) (inrOsum S₂ T₂ t₂) = fiberObj g t₂`. -/
@[simp, grind =] theorem fiberObj_osumHom_inr {S₁ S₂ T₁ T₂ : FinOrdCat.{u}}
    (f : S₁ ⟶ S₂) (g : T₁ ⟶ T₂) (t₂ : T₂) :
    fiberObj (osumHom f g) (inrOsum S₂ T₂ t₂) = fiberObj g t₂ := by
  rw [inrOsum_apply]
  exact eq_of_orderIso <|
    (fiberOrderIso (osumHom f g) (osumOrderIso S₂ T₂ (toLex (Sum.inr t₂)))).symm.trans <|
      ((OrderHom.sumLexMapInrFiberOrderIso f g t₂).trans
        (OrderHom.fiberCongrOrderIso (OrderHom.sumLexMap f g) (osumHom f g)
          (osumOrderIso S₁ T₁) (osumOrderIso S₂ T₂) (osumHom_osumOrderIso_apply f g)
          (toLex (Sum.inr t₂)))).symm.trans (fiberOrderIso g t₂)

end FinOrdCat

end SkeletalFinOrdCat

end PaperLib
