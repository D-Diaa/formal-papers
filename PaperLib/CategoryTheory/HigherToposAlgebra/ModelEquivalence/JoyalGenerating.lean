module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.JoyalSubcomplex
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.QuillenCriteria
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Ordinal
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# Small Generating Trivial Cofibrations and the Joyal Model Structure

This module constructs a small set `SSet.joyalGeneratingTrivialCofibrations` of generating trivial
cofibrations for the Joyal model structure on simplicial sets `SSet.{u}`, proves that its weakly
saturated hull `joyalGeneratingTrivialCofibrations.rlp.llp` equals all Joyal trivial cofibrations
`monomorphisms SSet.{u} ⊓ joyalWeakEquivalences`, characterizes Joyal fibrations over
quasicategories as categorical fibrations, and assembles the Joyal model category structure
`SSet.modelCategoryJoyal` via `HomotopicalAlgebra.ModelEquivalence.modelCategoryOfSmallGenerators`.

## Main results

* `SSet.SmallCountableSSet` / `SSet.JoyalTrivCofGen`: universe-`u` small types parametrizing
  countable simplicial sets and countable Joyal trivial cofibrations up to isomorphism.
* `SSet.joyalGeneratingTrivialCofibrations`: the small generating set `J` of countable Joyal
  trivial cofibrations, with `IsSmall.{u}` and `HasSmallObjectArgument.{u}`.
* `SSet.mono_inf_joyalWeakEquivalences_eq_llp`: exact LLP characterization of Joyal trivial
  cofibrations via `SSet.mono_joyalWeakEquivalences_iff_llp_pre_boundary`.
* `SSet.llp_rlp_joyalGeneratingTrivialCofibrations_eq`: transfinite ordinal filtration built from
  `SSet.exists_countable_joyalTrivCof_subcomplex`, proving
  `J.rlp.llp = monomorphisms SSet.{u} ⊓ joyalWeakEquivalences`.
* `SSet.rlp_joyalGeneratingTrivialCofibrations_inf_joyalWeakEquivalences_eq`: retract argument
  proving `J.rlp ⊓ joyalWeakEquivalences = (monomorphisms SSet.{u}).rlp`.
* `SSet.rlp_joyalGeneratingTrivialCofibrations_iff_categoricalFibration`: over a quasicategory `Y`,
  `J.rlp p ↔ CategoricalFibration p`, and `J.rlp (isTerminalObj₀.from X) ↔ Quasicategory X`.
* `SSet.modelCategoryJoyal`: the combinatorial Joyal model category structure on `SSet.{u}`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open Opposite Simplicial

namespace SSet

/-! ### 1. Small Parametrization of Countable Joyal Trivial Cofibrations -/

section SmallGenerators

/-- A small (`Type u`) encoding of a countable simplicial set whose `n`-simplices form a subset
of `ULift.{u} ℕ`. -/
structure SmallCountableSSet : Type u where
  /-- Predicate selecting the subset of `ULift.{u} ℕ` of simplices at each `[n]`. -/
  pred : SimplexCategoryᵒᵖ → Set (ULift.{u} ℕ)
  /-- Simplicial structure maps on the selected subsets. -/
  map : ∀ {d₁ d₂ : SimplexCategoryᵒᵖ}, (d₁ ⟶ d₂) → pred d₁ → pred d₂
  /-- Functoriality on identities. -/
  map_id : ∀ (d : SimplexCategoryᵒᵖ) (x : pred d), map (𝟙 d) x = x
  /-- Functoriality on compositions. -/
  map_comp : ∀ {d₁ d₂ d₃ : SimplexCategoryᵒᵖ} (f : d₁ ⟶ d₂) (g : d₂ ⟶ d₃) (x : pred d₁),
    map (f ≫ g) x = map g (map f x)

/-- Realize a `SmallCountableSSet` as an object of `SSet.{u}`. -/
def SmallCountableSSet.toSSet (s : SmallCountableSSet.{u}) : SSet.{u} where
  obj d := s.pred d
  map f := TypeCat.ofHom (s.map f)
  map_id d := by apply ConcreteCategory.hom_ext; intro x; exact s.map_id d x
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; exact s.map_comp f g x

/-- Every countable simplicial set `B : SSet.{u}` is isomorphic to `s.toSSet` for some
`s : SmallCountableSSet.{u}`. -/
theorem exists_iso_smallCountableSSet {B : SSet.{u}} (hB : IsCountableSSet B) :
    ∃ s : SmallCountableSSet.{u}, Nonempty (B ≅ s.toSSet) := by
  classical
  let inj (d : SimplexCategoryᵒᵖ) : B.obj d → ULift.{u} ℕ :=
    fun x ↦ ULift.up ((Classical.choose (@Countable.exists_injective_nat (B.obj d) (hB d))) x)
  have hinj (d : SimplexCategoryᵒᵖ) : Function.Injective (inj d) := by
    have h := Classical.choose_spec (@Countable.exists_injective_nat (B.obj d) (hB d))
    intro x y hxy
    exact h (congrArg ULift.down hxy)
  let eqv (d : SimplexCategoryᵒᵖ) : B.obj d ≃ Set.range (inj d) :=
    Equiv.ofInjective (inj d) (hinj d)
  let s : SmallCountableSSet.{u} :=
    { pred := fun d ↦ Set.range (inj d)
      map := fun f x ↦ eqv _ (B.map f ((eqv _).symm x))
      map_id := fun d x ↦ by
        rw [CategoryTheory.Functor.map_id]; exact (eqv d).apply_symm_apply x
      map_comp := fun f g x ↦ by
        rw [(eqv _).symm_apply_apply, CategoryTheory.Functor.map_comp]; rfl }
  refine ⟨s, ⟨{
    hom :=
      { app := fun d ↦ TypeCat.ofHom (eqv d)
        naturality := fun d₁ d₂ f ↦ by
          apply ConcreteCategory.hom_ext; intro x
          change eqv d₂ (B.map f x) = eqv d₂ (B.map f ((eqv d₁).symm (eqv d₁ x)))
          rw [(eqv d₁).symm_apply_apply] }
    inv :=
      { app := fun d ↦ TypeCat.ofHom (eqv d).symm
        naturality := fun d₁ d₂ f ↦ by
          apply ConcreteCategory.hom_ext; intro x
          change (eqv d₂).symm (eqv d₂ (B.map f ((eqv d₁).symm x))) = B.map f ((eqv d₁).symm x)
          exact (eqv d₂).symm_apply_apply _ }
    hom_inv_id := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      exact (eqv d).symm_apply_apply x
    inv_hom_id := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      exact (eqv d).apply_symm_apply x }⟩⟩

/-- Small (`Type u`) index type of countable Joyal trivial cofibrations `A ↪ B`. -/
structure JoyalTrivCofGen : Type u where
  /-- The countable codomain simplicial set. -/
  target : SmallCountableSSet.{u}
  /-- The subcomplex domain. -/
  sub : target.toSSet.Subcomplex
  /-- Witness that the inclusion `sub.ι` is a Joyal weak equivalence. -/
  weq : joyalWeakEquivalences sub.ι

/-- The small generating set `J` of countable Joyal trivial cofibrations in `SSet.{u}`. -/
def joyalGeneratingTrivialCofibrations : MorphismProperty SSet.{u} :=
  MorphismProperty.ofHoms fun g : JoyalTrivCofGen.{u} ↦ g.sub.ι

instance instJbrU10 : joyalGeneratingTrivialCofibrations.{u}.IsSmall.{u} := by
  dsimp only [joyalGeneratingTrivialCofibrations]
  infer_instance

lemma joyalGeneratingTrivialCofibrations_le_monomorphisms :
    joyalGeneratingTrivialCofibrations.{u} ≤ MorphismProperty.monomorphisms SSet.{u} := by
  rintro _ _ _ ⟨g⟩
  exact MorphismProperty.monomorphisms.infer_property g.sub.ι

lemma joyalGeneratingTrivialCofibrations_le_joyalWeakEquivalences :
    joyalGeneratingTrivialCofibrations.{u} ≤ joyalWeakEquivalences.{u} := by
  rintro _ _ _ ⟨g⟩
  exact g.weq

/-- Every morphism in `joyalGeneratingTrivialCofibrations.rlp` has the RLP against every
subcomplex inclusion `A.ι : A ↪ B` that is a Joyal weak equivalence with countable codomain `B`. -/
lemma hasLiftingProperty_of_countable_joyalTrivCof {B : SSet.{u}} (A : B.Subcomplex)
    (hB : IsCountableSSet B) (hA : joyalWeakEquivalences A.ι)
    {U V : SSet.{u}} (p : U ⟶ V) (hp : joyalGeneratingTrivialCofibrations.{u}.rlp p) :
    HasLiftingProperty A.ι p := by
  obtain ⟨s, ⟨eB⟩⟩ := exists_iso_smallCountableSSet hB
  let S : s.toSSet.Subcomplex := A.image eB.hom
  let eA : (A : SSet.{u}) ≅ (S : SSet.{u}) :=
    { hom := Subcomplex.lift (A.ι ≫ eB.hom) (by rintro d _ ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩)
      inv := Subcomplex.lift (S.ι ≫ eB.inv) (by
        rintro d _ ⟨⟨_, ⟨a, ha, rfl⟩⟩, rfl⟩
        have h : eB.inv.app d (eB.hom.app d a) = a :=
          congrArg (fun φ : B ⟶ B ↦ φ.app d a) eB.hom_inv_id
        change eB.inv.app d (eB.hom.app d a) ∈ A.obj d
        rw [h]; exact ha)
      hom_inv_id := by
        apply NatTrans.ext; funext d; ext x; apply Subtype.ext
        exact congrArg (fun φ : B ⟶ B ↦ φ.app d x.1) eB.hom_inv_id
      inv_hom_id := by
        apply NatTrans.ext; funext d; ext y; apply Subtype.ext
        exact congrArg (fun φ : s.toSSet ⟶ s.toSSet ↦ φ.app d y.1) eB.inv_hom_id }
  have hsq : eA.hom ≫ S.ι = A.ι ≫ eB.hom := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hS_weq : joyalWeakEquivalences S.ι := by
    have hArr : Arrow.mk A.ι ≅ Arrow.mk S.ι := Arrow.isoMk eA eB hsq.symm
    exact (joyalWeakEquivalences.arrow_mk_iso_iff hArr).1 hA
  let g : JoyalTrivCofGen.{u} := ⟨s, S, hS_weq⟩
  have hlift : HasLiftingProperty g.sub.ι p := hp g.sub.ι ⟨g⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hsq' : CommSq (eA.inv ≫ t) g.sub.ι p (eB.inv ≫ b) := ⟨by
    rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]; congr 1⟩
  refine ⟨⟨{ l := eB.hom ≫ hsq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, ← hsq, Category.assoc, hsq'.fac_left, ← Category.assoc,
      eA.hom_inv_id, Category.id_comp]
  · rw [Category.assoc, hsq'.fac_right, ← Category.assoc, eB.hom_inv_id, Category.id_comp]

end SmallGenerators

/-! ### 2. Exact LLP Characterization and Subcomplex Lifting Closure -/

section LiftingClosure

private lemma hasLiftingProperty_of_arrow_iso_left {A B A' B' U V : SSet.{u}}
    {i : A ⟶ B} {i' : A' ⟶ B'} (e : Arrow.mk i ≅ Arrow.mk i') (p : U ⟶ V)
    (h : HasLiftingProperty i' p) : HasLiftingProperty i p := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hinv : e.inv.left ≫ i = i' ≫ e.inv.right := e.inv.w
  have hsq' : CommSq (e.inv.left ≫ t) i' p (e.inv.right ≫ b) := ⟨by
    rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc, hinv]⟩
  refine ⟨⟨{ l := e.hom.right ≫ hsq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · have hw : i ≫ e.hom.right = e.hom.left ≫ i' := e.hom.w.symm
    have hli : e.hom.left ≫ e.inv.left = 𝟙 A := congrArg CommaMorphism.left e.hom_inv_id
    rw [← Category.assoc, hw, Category.assoc, hsq'.fac_left, ← Category.assoc, hli,
      Category.id_comp]
  · have hri : e.hom.right ≫ e.inv.right = 𝟙 B := congrArg CommaMorphism.right e.hom_inv_id
    rw [Category.assoc, hsq'.fac_right, ← Category.assoc, hri, Category.id_comp]

private lemma hasLiftingProperty_of_arrow_iso_right {A B U V U' V' : SSet.{u}}
    (i : A ⟶ B) {p : U ⟶ V} {p' : U' ⟶ V'} (e : Arrow.mk p ≅ Arrow.mk p')
    (h : HasLiftingProperty i p') : HasLiftingProperty i p := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hhom : e.hom.left ≫ p' = p ≫ e.hom.right := e.hom.w
  have hinv : e.inv.left ≫ p = p' ≫ e.inv.right := e.inv.w
  have hsq' : CommSq (t ≫ e.hom.left) i p' (b ≫ e.hom.right) := ⟨by
    rw [Category.assoc, hhom, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨{ l := hsq'.lift ≫ e.inv.left, fac_left := ?_, fac_right := ?_ }⟩⟩
  · have hli : e.hom.left ≫ e.inv.left = 𝟙 U := congrArg CommaMorphism.left e.hom_inv_id
    rw [← Category.assoc, hsq'.fac_left, Category.assoc, hli, Category.comp_id]
  · have hri : e.hom.right ≫ e.inv.right = 𝟙 V := congrArg CommaMorphism.right e.hom_inv_id
    rw [Category.assoc, hinv, ← Category.assoc, hsq'.fac_right, Category.assoc, hri,
      Category.comp_id]

private lemma ord_le_add_one (o : Ordinal.{u}) : o ≤ o + 1 := by
  rw [← Order.succ_eq_add_one]; exact Order.le_succ o

private lemma ord_lt_add_one_iff {a b : Ordinal.{u}} : a < b + 1 ↔ a ≤ b := by
  rw [← Order.succ_eq_add_one]; exact Order.lt_succ_iff

private lemma ord_add_one_le_of_lt {a b : Ordinal.{u}} (h : a < b) : a + 1 ≤ b := by
  rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h

/-- The class of test fibrations detecting Joyal trivial cofibrations: trivial Kan fibrations
together with all maps `(pre ∂Δ[n].ι).app Z : Fun(Δ[n], Z) ⟶ Fun(∂Δ[n], Z)` for quasicategories
`Z`. -/
def joyalTestFibrations : MorphismProperty SSet.{u} :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp ⊔
    fun _ _ p ↦ ∃ (Z : SSet.{u}) (_ : Quasicategory Z) (n : ℕ),
      Arrow.mk p = Arrow.mk ((MonoidalClosed.pre ∂Δ[n].ι).app Z)

/-- Every morphism in `(monomorphisms SSet).rlp.llp` is a monomorphism. -/
lemma llp_rlp_monomorphisms_eq :
    (MorphismProperty.monomorphisms SSet.{u}).rlp.llp =
      MorphismProperty.monomorphisms SSet.{u} := by
  apply le_antisymm
  · intro X Y f hf
    let fac := MorphismProperty.factorizationData (MorphismProperty.monomorphisms SSet.{u})
      modelCategoryQuillen.I.{u}.rlp f
    have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp fac.p := by
      rw [rlp_monomorphisms]; exact fac.hp
    have : HasLiftingProperty f fac.p := hf fac.p hp
    let sq : CommSq fac.i f fac.p (𝟙 Y) := ⟨by rw [fac.fac, Category.comp_id]⟩
    have : Mono fac.i := fac.hi
    have : Mono (f ≫ sq.lift) := by rw [sq.fac_left]; exact fac.hi
    exact mono_of_mono f sq.lift
  · exact MorphismProperty.le_llp_rlp _

/-- **Exact LLP Characterization of Joyal Trivial Cofibrations**:
`monomorphisms SSet ⊓ joyalWeakEquivalences = joyalTestFibrations.llp`. -/
theorem mono_inf_joyalWeakEquivalences_eq_llp :
    MorphismProperty.monomorphisms SSet.{u} ⊓ joyalWeakEquivalences.{u} =
      joyalTestFibrations.{u}.llp := by
  apply le_antisymm
  · rintro A B i ⟨hi_mono, hi_weq⟩ U V p (hp_rlp | ⟨Z, hZ, n, hp_eq⟩)
    · exact hp_rlp i hi_mono
    · have : Mono i := hi_mono
      have hlift : HasLiftingProperty i ((MonoidalClosed.pre ∂Δ[n].ι).app Z) :=
        (mono_joyalWeakEquivalences_iff_llp_pre_boundary i).1 hi_weq Z n
      exact hasLiftingProperty_of_arrow_iso_right i (eqToIso hp_eq) hlift
  · intro A B i hi
    have hi_mono : Mono i := by
      rw [← MorphismProperty.monomorphisms.iff, ← llp_rlp_monomorphisms_eq]
      intro U V p hp
      exact hi p (Or.inl hp)
    refine ⟨hi_mono, (mono_joyalWeakEquivalences_iff_llp_pre_boundary i).2 fun Z _ n ↦ ?_⟩
    exact hi ((MonoidalClosed.pre ∂Δ[n].ι).app Z) (Or.inr ⟨Z, inferInstance, n, rfl⟩)

/-- Every morphism in `joyalGeneratingTrivialCofibrations.rlp.llp` is a Joyal trivial
cofibration. -/
theorem llp_rlp_joyalGeneratingTrivialCofibrations_le :
    joyalGeneratingTrivialCofibrations.{u}.rlp.llp ≤
      MorphismProperty.monomorphisms SSet.{u} ⊓ joyalWeakEquivalences.{u} := by
  rw [mono_inf_joyalWeakEquivalences_eq_llp]
  have hJ : joyalGeneratingTrivialCofibrations.{u} ≤ joyalTestFibrations.{u}.llp := by
    rw [← mono_inf_joyalWeakEquivalences_eq_llp]
    exact fun _ _ f hf ↦ ⟨joyalGeneratingTrivialCofibrations_le_monomorphisms f hf,
      joyalGeneratingTrivialCofibrations_le_joyalWeakEquivalences f hf⟩
  have hP : joyalTestFibrations.{u} ≤ joyalGeneratingTrivialCofibrations.{u}.rlp :=
    fun _ _ p hp _ _ j hj ↦ hJ j hj p hp
  exact fun _ _ f hf _ _ p hp ↦ hf p (hP p hp)

/-- Pushout gluing along subcomplexes: if `S ⊓ B₀ ↪ B₀` has the LLP against `p`, then
`S ↪ S ⊔ B₀` also has the LLP against `p`. -/
private lemma hasLiftingProperty_sup_of_inf {B : SSet.{u}} (S B₀ : B.Subcomplex)
    {U V : SSet.{u}} (p : U ⟶ V)
    (h : HasLiftingProperty (Subcomplex.homOfLE (inf_le_right : S ⊓ B₀ ≤ B₀)) p) :
    HasLiftingProperty (Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ B₀)) p := by
  classical
  refine ⟨fun {t b} sq ↦ ?_⟩
  let t' : ((S ⊓ B₀ : B.Subcomplex) : SSet.{u}) ⟶ U :=
    Subcomplex.homOfLE (inf_le_left : S ⊓ B₀ ≤ S) ≫ t
  let b' : (B₀ : SSet.{u}) ⟶ V :=
    Subcomplex.homOfLE (le_sup_right : B₀ ≤ S ⊔ B₀) ≫ b
  have hsq' : CommSq t' (Subcomplex.homOfLE (inf_le_right : S ⊓ B₀ ≤ B₀)) p b' := ⟨by
    dsimp only [t', b']
    rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
    congr 1⟩
  let lB : (B₀ : SSet.{u}) ⟶ U := hsq'.lift
  have hlB_agree (d : SimplexCategoryᵒᵖ) (x : B.obj d) (hxS : x ∈ S.obj d) (hxB : x ∈ B₀.obj d) :
      lB.app d ⟨x, hxB⟩ = t.app d ⟨x, hxS⟩ :=
    congrArg (fun φ : ((S ⊓ B₀ : B.Subcomplex) : SSet.{u}) ⟶ U ↦ φ.app d ⟨x, ⟨hxS, hxB⟩⟩)
      hsq'.fac_left
  let l : ((S ⊔ B₀ : B.Subcomplex) : SSet.{u}) ⟶ U :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        if hx : x.1 ∈ S.obj d then t.app d ⟨x.1, hx⟩
        else lB.app d ⟨x.1, x.2.resolve_left hx⟩
      naturality := fun d₁ d₂ θ ↦ by
        ext ⟨x, hx⟩
        change (if h2 : B.map θ x ∈ S.obj d₂ then t.app d₂ ⟨B.map θ x, h2⟩
          else lB.app d₂ ⟨B.map θ x, (S ⊔ B₀).map θ hx |>.resolve_left h2⟩) =
          U.map θ (if h1 : x ∈ S.obj d₁ then t.app d₁ ⟨x, h1⟩
          else lB.app d₁ ⟨x, hx.resolve_left h1⟩)
        by_cases h1 : x ∈ S.obj d₁
        · have h2 : B.map θ x ∈ S.obj d₂ := S.map θ h1
          rw [dite_eq_left h1, dite_eq_left h2]
          exact NatTrans.naturality_apply t θ ⟨x, h1⟩
        · have h1B : x ∈ B₀.obj d₁ := hx.resolve_left h1
          have h2B : B.map θ x ∈ B₀.obj d₂ := B₀.map θ h1B
          rw [dite_eq_right h1]
          by_cases h2 : B.map θ x ∈ S.obj d₂
          · rw [dite_eq_left h2, ← hlB_agree d₂ (B.map θ x) h2 h2B]
            exact NatTrans.naturality_apply lB θ ⟨x, h1B⟩
          · rw [dite_eq_right h2]
            exact NatTrans.naturality_apply lB θ ⟨x, h1B⟩ }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext d; ext ⟨x, hx⟩
    change (if h : x ∈ S.obj d then t.app d ⟨x, h⟩ else _) = t.app d ⟨x, hx⟩
    exact dite_eq_left hx
  · apply NatTrans.ext; funext d; ext ⟨x, hx⟩
    change p.app d (if h : x ∈ S.obj d then t.app d ⟨x, h⟩ else lB.app d ⟨x, hx.resolve_left h⟩) =
      b.app d ⟨x, hx⟩
    by_cases h1 : x ∈ S.obj d
    · rw [dite_eq_left h1]
      exact congrArg (fun φ : (S : SSet.{u}) ⟶ V ↦ φ.app d ⟨x, h1⟩) sq.w
    · rw [dite_eq_right h1]
      exact congrArg (fun φ : (B₀ : SSet.{u}) ⟶ V ↦ φ.app d ⟨x, hx.resolve_left h1⟩) hsq'.fac_right

/-- Transfinite lifting along a continuous ordinal-indexed subcomplex chain `S`:
if every successor inclusion `S o ↪ S (o + 1)` has the LLP against `p`, then `S 0 ↪ S κ` has the
LLP against `p` for every ordinal `κ`. -/
private lemma hasLiftingProperty_ordinalChain {B : SSet.{u}}
    (S : Ordinal.{u} → B.Subcomplex) (hmono : Monotone S)
    (hlim : ∀ o : Ordinal.{u}, Order.IsSuccLimit o →
      S o = ⨆ (o' : Ordinal.{u}) (_ : o' < o), S o')
    {U V : SSet.{u}} (p : U ⟶ V)
    (hsucc : ∀ o : Ordinal.{u},
      HasLiftingProperty (Subcomplex.homOfLE (hmono (ord_le_add_one o))) p)
    (κ : Ordinal.{u}) :
    HasLiftingProperty (Subcomplex.homOfLE (hmono (bot_le : 0 ≤ κ))) p := by
  classical
  refine ⟨fun {t b} sq ↦ ?_⟩
  let L_opt : ∀ o : Ordinal.{u}, Option (((S o) : SSet.{u}) ⟶ U) :=
    fun o ↦ Ordinal.limitRecOn o (some t)
      (fun o₀ prev ↦
        match prev with
        | none => none
        | some φ =>
          if ho : o₀ + 1 ≤ κ then
            if hw : φ ≫ p = Subcomplex.homOfLE (hmono ((ord_le_add_one o₀).trans ho)) ≫ b then
              let sqo : CommSq φ (Subcomplex.homOfLE (hmono (ord_le_add_one o₀))) p
                  (Subcomplex.homOfLE (hmono ho) ≫ b) := ⟨by
                rw [hw, ← Category.assoc]; rfl⟩
              let _ : HasLiftingProperty (Subcomplex.homOfLE (hmono (ord_le_add_one o₀))) p :=
                hsucc o₀
              some sqo.lift
            else none
          else none)
      (fun o₀ _ prev ↦
        if h : ∃ φ : ((S o₀) : SSet.{u}) ⟶ U,
            ∀ o' (ho' : o' < o₀), prev o' ho' = some (Subcomplex.homOfLE (hmono ho'.le) ≫ φ) then
          some (Classical.choose h)
        else none)
  have hL : ∀ (o : Ordinal.{u}) (ho : o ≤ κ),
      ∃ φ : ((S o) : SSet.{u}) ⟶ U,
        L_opt o = some φ ∧
        φ ≫ p = Subcomplex.homOfLE (hmono ho) ≫ b ∧
        ∀ (o' : Ordinal.{u}) (h' : o' ≤ o),
          L_opt o' = some (Subcomplex.homOfLE (hmono h') ≫ φ) := by
    intro o
    refine Ordinal.limitRecOn o ?_ ?_ ?_
    · intro ho
      refine ⟨t, Ordinal.limitRecOn_zero _ _ _, sq.w, fun o' h' ↦ ?_⟩
      have h0 : o' = 0 := le_antisymm h' bot_le
      subst h0
      rw [show L_opt 0 = some t from Ordinal.limitRecOn_zero _ _ _]
      congr 1
    · intro o₀ ih ho
      have ho₀ : o₀ ≤ κ := (ord_le_add_one o₀).trans ho
      obtain ⟨φ₀, hL₀, hp₀, hcompat₀⟩ := ih ho₀
      let sqo : CommSq φ₀ (Subcomplex.homOfLE (hmono (ord_le_add_one o₀))) p
          (Subcomplex.homOfLE (hmono ho) ≫ b) := ⟨by rw [hp₀, ← Category.assoc]; rfl⟩
      let _ : HasLiftingProperty (Subcomplex.homOfLE (hmono (ord_le_add_one o₀))) p :=
        hsucc o₀
      have hstepEq : L_opt (o₀ + 1) = some sqo.lift := by
        have hrec : L_opt (o₀ + 1) =
            (match L_opt o₀ with
            | none => none
            | some φ =>
              if ho' : o₀ + 1 ≤ κ then
                if hw : φ ≫ p = Subcomplex.homOfLE (hmono ((ord_le_add_one o₀).trans ho')) ≫ b then
                  let sq' : CommSq φ (Subcomplex.homOfLE (hmono (ord_le_add_one o₀))) p
                      (Subcomplex.homOfLE (hmono ho') ≫ b) := ⟨by rw [hw, ← Category.assoc]; rfl⟩
                  let _ : HasLiftingProperty (Subcomplex.homOfLE (hmono (ord_le_add_one o₀))) p :=
                    hsucc o₀
                  some sq'.lift
                else none
              else none) := Ordinal.limitRecOn_add_one o₀ _ _ _
        rw [hrec, hL₀]
        dsimp only
        rw [dite_eq_left ho, dite_eq_left hp₀]
      refine ⟨sqo.lift, hstepEq, sqo.fac_right, fun o' h' ↦ ?_⟩
      rcases lt_or_eq_of_le h' with hlt | rfl
      · have hle : o' ≤ o₀ := ord_lt_add_one_iff.1 hlt
        rw [hcompat₀ o' hle]
        congr 1
        have hcomp : Subcomplex.homOfLE (hmono h') =
            Subcomplex.homOfLE (hmono hle) ≫ Subcomplex.homOfLE (hmono (ord_le_add_one o₀)) := by
          apply NatTrans.ext; funext d; ext x; rfl
        rw [hcomp, Category.assoc, sqo.fac_left]
      · rw [hstepEq]; congr 1
    · intro o₀ hlim₀ ih ho
      have hSo₀ : S o₀ = ⨆ (o' : Ordinal.{u}) (_ : o' < o₀), S o' := hlim o₀ hlim₀
      have hex_mem (d : SimplexCategoryᵒᵖ) (x : (S o₀).obj d) :
          ∃ o' : Ordinal.{u}, ∃ _ : o' < o₀, x.1 ∈ (S o').obj d := by
        have hx : x.1 ∈ (⨆ (o' : Ordinal.{u}) (_ : o' < o₀), S o').obj d := hSo₀ ▸ x.2
        rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
        obtain ⟨o', hx'⟩ := hx
        rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx'
        exact ⟨o', hx'⟩
      let φ_of (o' : Ordinal.{u}) (ho' : o' < o₀) : ((S o') : SSet.{u}) ⟶ U :=
        Classical.choose (ih o' ho' (ho'.le.trans ho))
      have hφ_spec (o' : Ordinal.{u}) (ho' : o' < o₀) :=
        Classical.choose_spec (ih o' ho' (ho'.le.trans ho))
      have hagree {o₁ o₂ : Ordinal.{u}} (h₁ : o₁ < o₀) (h₂ : o₂ < o₀) (h₁₂ : o₁ ≤ o₂) :
          Subcomplex.homOfLE (hmono h₁₂) ≫ φ_of o₂ h₂ = φ_of o₁ h₁ := by
        have hL₁ : L_opt o₁ = some (φ_of o₁ h₁) := (hφ_spec o₁ h₁).1
        have hL₂ : L_opt o₁ = some (Subcomplex.homOfLE (hmono h₁₂) ≫ φ_of o₂ h₂) :=
          (hφ_spec o₂ h₂).2.2 o₁ h₁₂
        exact Option.some.inj (hL₂.symm.trans hL₁)
      have hwell (d : SimplexCategoryᵒᵖ) (x : B.obj d) {o₁ o₂ : Ordinal.{u}}
          (h₁ : o₁ < o₀) (h₂ : o₂ < o₀) (hx₁ : x ∈ (S o₁).obj d) (hx₂ : x ∈ (S o₂).obj d) :
          (φ_of o₁ h₁).app d ⟨x, hx₁⟩ = (φ_of o₂ h₂).app d ⟨x, hx₂⟩ := by
        let m := max o₁ o₂
        have hm : m < o₀ := max_lt h₁ h₂
        have h1m : (φ_of o₁ h₁).app d ⟨x, hx₁⟩ =
            (φ_of m hm).app d ⟨x, hmono (le_max_left o₁ o₂) d hx₁⟩ :=
          (congrArg (fun ψ : ((S o₁) : SSet.{u}) ⟶ U ↦ ψ.app d ⟨x, hx₁⟩)
            (hagree h₁ hm (le_max_left o₁ o₂))).symm
        have h2m : (φ_of o₂ h₂).app d ⟨x, hx₂⟩ =
            (φ_of m hm).app d ⟨x, hmono (le_max_right o₁ o₂) d hx₂⟩ :=
          (congrArg (fun ψ : ((S o₂) : SSet.{u}) ⟶ U ↦ ψ.app d ⟨x, hx₂⟩)
            (hagree h₂ hm (le_max_right o₁ o₂))).symm
        exact h1m.trans h2m.symm
      let φ_glue : ((S o₀) : SSet.{u}) ⟶ U :=
        { app := fun d ↦ TypeCat.ofHom fun x ↦
            let o' := Classical.choose (hex_mem d x)
            let ho' := Classical.choose (Classical.choose_spec (hex_mem d x))
            let hx' := Classical.choose_spec (Classical.choose_spec (hex_mem d x))
            (φ_of o' ho').app d ⟨x.1, hx'⟩
          naturality := fun d₁ d₂ θ ↦ by
            ext x
            let o₁ := Classical.choose (hex_mem d₁ x)
            let ho₁ := Classical.choose (Classical.choose_spec (hex_mem d₁ x))
            let hx₁ := Classical.choose_spec (Classical.choose_spec (hex_mem d₁ x))
            let y : (S o₀).obj d₂ := (S o₀).toSSet.map θ x
            let o₂ := Classical.choose (hex_mem d₂ y)
            let ho₂ := Classical.choose (Classical.choose_spec (hex_mem d₂ y))
            let hx₂ := Classical.choose_spec (Classical.choose_spec (hex_mem d₂ y))
            have hnat : (φ_of o₁ ho₁).app d₂ ⟨B.map θ x.1, (S o₁).map θ hx₁⟩ =
                U.map θ ((φ_of o₁ ho₁).app d₁ ⟨x.1, hx₁⟩) :=
              NatTrans.naturality_apply (φ_of o₁ ho₁) θ ⟨x.1, hx₁⟩
            exact (hwell d₂ (B.map θ x.1) ho₂ ho₁ hx₂ ((S o₁).map θ hx₁)).trans hnat }
      have hglue_ext (o' : Ordinal.{u}) (ho' : o' < o₀) :
          Subcomplex.homOfLE (hmono ho'.le) ≫ φ_glue = φ_of o' ho' := by
        apply NatTrans.ext; funext d; ext ⟨x, hx⟩
        let y : (S o₀).obj d := ⟨x, hmono ho'.le d hx⟩
        let o₁ := Classical.choose (hex_mem d y)
        let ho₁ := Classical.choose (Classical.choose_spec (hex_mem d y))
        let hx₁ := Classical.choose_spec (Classical.choose_spec (hex_mem d y))
        exact hwell d x ho₁ ho' hx₁ hx
      have hex_glue : ∃ φ : ((S o₀) : SSet.{u}) ⟶ U,
          ∀ o' (ho' : o' < o₀), L_opt o' = some (Subcomplex.homOfLE (hmono ho'.le) ≫ φ) :=
        ⟨φ_glue, fun o' ho' ↦ by rw [(hφ_spec o' ho').1, hglue_ext o' ho']⟩
      have hLo₀ : L_opt o₀ = some (Classical.choose hex_glue) := by
        dsimp only [L_opt]
        rw [Ordinal.limitRecOn_limit _ _ _ _ hlim₀, dite_eq_left hex_glue]
      let φ_star := Classical.choose hex_glue
      have hstar_ext (o' : Ordinal.{u}) (ho' : o' < o₀) :
          Subcomplex.homOfLE (hmono ho'.le) ≫ φ_star = φ_of o' ho' := by
        have h1 := Classical.choose_spec hex_glue o' ho'
        rw [(hφ_spec o' ho').1] at h1
        exact (Option.some.inj h1).symm
      refine ⟨φ_star, hLo₀, ?_, fun o' h' ↦ ?_⟩
      · apply NatTrans.ext; funext d; ext x
        obtain ⟨o', ho', hx'⟩ := hex_mem d x
        have h1 : φ_star.app d x = (φ_of o' ho').app d ⟨x.1, hx'⟩ :=
          congrArg (fun ψ : ((S o') : SSet.{u}) ⟶ U ↦ ψ.app d ⟨x.1, hx'⟩) (hstar_ext o' ho')
        change p.app d (φ_star.app d x) = b.app d ⟨x.1, hmono ho d x.2⟩
        rw [h1]
        exact congrArg (fun ψ : ((S o') : SSet.{u}) ⟶ V ↦ ψ.app d ⟨x.1, hx'⟩) (hφ_spec o' ho').2.1
      · rcases lt_or_eq_of_le h' with hlt | rfl
        · exact Classical.choose_spec hex_glue o' hlt
        · rw [hLo₀]; congr 1
  obtain ⟨φ, hLκ, hφp, hcompat⟩ := hL κ le_rfl
  have h0 := hcompat 0 bot_le
  rw [show L_opt 0 = some t from Ordinal.limitRecOn_zero _ _ _] at h0
  refine ⟨⟨{ l := φ, fac_left := by convert (Option.some.inj h0).symm, fac_right := ?_ }⟩⟩
  rw [hφp]
  apply NatTrans.ext; funext d; ext x; rfl

end LiftingClosure

/-! ### 3. Small Generation of Joyal Trivial Cofibrations -/

section MainTheorems

/-- Every Joyal trivial cofibration `i : X ⟶ Y` lies in
`joyalGeneratingTrivialCofibrations.rlp.llp`. -/
theorem mono_inf_joyalWeakEquivalences_le_llp_rlp_joyalGeneratingTrivialCofibrations :
    MorphismProperty.monomorphisms SSet.{u} ⊓ joyalWeakEquivalences.{u} ≤
      joyalGeneratingTrivialCofibrations.{u}.rlp.llp := by
  classical
  rintro X Y i ⟨hi_mono, hi_weq⟩
  have : Mono i := hi_mono
  let A : Y.Subcomplex := Subcomplex.range i
  let eX : X ≅ (A : SSet.{u}) :=
    { hom := Subcomplex.lift i le_rfl
      inv :=
        { app := fun d ↦ TypeCat.ofHom fun y ↦ Classical.choose (show ∃ x, i.app d x = y.1 from y.2)
          naturality := fun d₁ d₂ θ ↦ by
            apply ConcreteCategory.hom_ext; intro y
            have hi_inj : Function.Injective (i.app d₂) :=
              (mono_iff_injective (i.app d₂)).1 inferInstance
            apply hi_inj
            have hy1 : i.app d₁ (Classical.choose (show ∃ x, i.app d₁ x = y.1 from y.2)) = y.1 :=
              Classical.choose_spec (show ∃ x, i.app d₁ x = y.1 from y.2)
            have hy2 : i.app d₂ (Classical.choose
                (show ∃ x, i.app d₂ x = Y.map θ y.1 from (A.toSSet.map θ y).2)) = Y.map θ y.1 :=
              Classical.choose_spec (show ∃ x, i.app d₂ x = Y.map θ y.1 from (A.toSSet.map θ y).2)
            change i.app d₂ (Classical.choose (show ∃ x, i.app d₂ x = Y.map θ y.1 from
                (A.toSSet.map θ y).2)) =
              i.app d₂ (X.map θ (Classical.choose (show ∃ x, i.app d₁ x = y.1 from y.2)))
            rw [hy2]
            exact (congrArg (Y.map θ) hy1.symm).trans (NatTrans.naturality_apply i θ _).symm }
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        have hi_inj : Function.Injective (i.app d) :=
          (mono_iff_injective (i.app d)).1 inferInstance
        exact hi_inj (Classical.choose_spec (⟨x, rfl⟩ : ∃ x', i.app d x' = i.app d x))
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact Classical.choose_spec (show ∃ x, i.app d x = y.1 from y.2) }
  have hArrX : Arrow.mk i ≅ Arrow.mk A.ι :=
    Arrow.isoMk eX (Iso.refl Y) (by apply NatTrans.ext; funext d; ext x; rfl)
  have hA_weq : joyalWeakEquivalences A.ι :=
    (joyalWeakEquivalences.arrow_mk_iso_iff hArrX).1 hi_weq
  -- Enumerate all simplices of `Y` by an ordinal `κ`.
  let T : Type u := Σ d : SimplexCategoryᵒᵖ, Y.obj d
  let κ : Ordinal.{u} := (Cardinal.mk T).ord
  have hcard : Cardinal.mk κ.ToType = Cardinal.mk T := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  let enumY : Set.Iio κ ≃ T :=
    Ordinal.ToType.mk.toEquiv.trans (Classical.choice (Cardinal.eq.1 hcard))
  -- Transfinite ordinal filtration `S : Ordinal.{u} → Y.Subcomplex`.
  let S : Ordinal.{u} → Y.Subcomplex :=
    fun o ↦ Ordinal.limitRecOn o A
      (fun o₀ prev ↦
        if h : o₀ < κ ∧ joyalWeakEquivalences prev.ι then
          let pt := enumY ⟨o₀, h.1⟩
          prev ⊔ Classical.choose (exists_countable_joyalTrivCof_subcomplex prev h.2 pt.2)
        else prev)
      (fun o₀ _ prev ↦ ⨆ (o' : Ordinal.{u}) (h' : o' < o₀), prev o' h')
  have hS0 : S 0 = A := Ordinal.limitRecOn_zero _ _ _
  have hS_lim (o : Ordinal.{u}) (hlim : Order.IsSuccLimit o) :
      S o = ⨆ (o' : Ordinal.{u}) (_ : o' < o), S o' :=
    Ordinal.limitRecOn_limit _ _ _ _ hlim
  have hS_step_le (o : Ordinal.{u}) : S o ≤ S (o + 1) := by
    dsimp only [S]
    rw [Ordinal.limitRecOn_add_one]
    by_cases h : o < κ ∧ joyalWeakEquivalences (S o).ι
    · rw [dite_eq_left h]; exact le_sup_left
    · rw [dite_eq_right h]
  have hmono : Monotone S := by
    intro o₁ o₂
    refine Ordinal.limitRecOn o₂ (fun h ↦ ?_) (fun o₀ ih h ↦ ?_) (fun o₀ hlim ih h ↦ ?_)
    · have h0 : o₁ = 0 := le_antisymm h bot_le
      subst h0; exact le_rfl
    · rcases lt_or_eq_of_le h with hlt | rfl
      · exact (ih (ord_lt_add_one_iff.1 hlt)).trans (hS_step_le o₀)
      · exact le_rfl
    · rcases lt_or_eq_of_le h with hlt | rfl
      · rw [hS_lim o₀ hlim]
        exact le_iSup₂ (f := fun (o' : Ordinal.{u}) (_ : o' < o₀) ↦ S o') o₁ hlt
      · exact le_rfl
  -- Every successor step `S o ↪ S (o + 1)` lies in BOTH `joyalTestFibrations.llp` and `J.rlp.llp`.
  have hstep_lift (o : Ordinal.{u}) {U V : SSet.{u}} (p : U ⟶ V)
      (hp : joyalTestFibrations.{u} p ∨ joyalGeneratingTrivialCofibrations.{u}.rlp p) :
      HasLiftingProperty (Subcomplex.homOfLE (hmono (ord_le_add_one o))) p := by
    by_cases h : o < κ ∧ joyalWeakEquivalences (S o).ι
    · let pt := enumY ⟨o, h.1⟩
      let B₀ := Classical.choose (exists_countable_joyalTrivCof_subcomplex (S o) h.2 pt.2)
      have hB₀ := Classical.choose_spec (exists_countable_joyalTrivCof_subcomplex (S o) h.2 pt.2)
      have hEq : S (o + 1) = S o ⊔ B₀ := by
        dsimp only [S]
        rw [Ordinal.limitRecOn_add_one, dite_eq_left h]
      let iStep := Subcomplex.homOfLE (le_sup_left : S o ≤ S o ⊔ B₀)
      have hlift_inf : HasLiftingProperty
          (Subcomplex.homOfLE (inf_le_right : S o ⊓ B₀ ≤ B₀)) p := by
        rcases hp with hp_test | hp_J
        · have hmem : (MorphismProperty.monomorphisms SSet.{u} ⊓ joyalWeakEquivalences.{u})
              (Subcomplex.homOfLE (inf_le_right : S o ⊓ B₀ ≤ B₀)) :=
            ⟨MorphismProperty.monomorphisms.infer_property _, hB₀.2.2⟩
          rw [mono_inf_joyalWeakEquivalences_eq_llp] at hmem
          exact hmem p hp_test
        · let A₀ : (B₀ : SSet.{u}).Subcomplex := (S o).preimage B₀.ι
          let eInf : ((S o ⊓ B₀ : Y.Subcomplex) : SSet.{u}) ≅ (A₀ : SSet.{u}) :=
            { hom :=
                { app := fun d ↦ TypeCat.ofHom fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
                  naturality := fun _ _ _ ↦ by ext x; rfl }
              inv :=
                { app := fun d ↦ TypeCat.ofHom fun x ↦ ⟨x.1.1, ⟨x.2, x.1.2⟩⟩
                  naturality := fun _ _ _ ↦ by ext x; rfl }
              hom_inv_id := by apply NatTrans.ext; funext d; ext x; rfl
              inv_hom_id := by apply NatTrans.ext; funext d; ext x; rfl }
          have hArrA₀ : Arrow.mk (Subcomplex.homOfLE (inf_le_right : S o ⊓ B₀ ≤ B₀)) ≅
              Arrow.mk A₀.ι :=
            Arrow.isoMk eInf (Iso.refl _) (by apply NatTrans.ext; funext d; ext x; rfl)
          have hA₀_weq : joyalWeakEquivalences A₀.ι :=
            (joyalWeakEquivalences.arrow_mk_iso_iff hArrA₀).1 hB₀.2.2
          have hA₀_lift : HasLiftingProperty A₀.ι p :=
            hasLiftingProperty_of_countable_joyalTrivCof A₀ hB₀.1 hA₀_weq p hp_J
          exact hasLiftingProperty_of_arrow_iso_left hArrA₀ p hA₀_lift
      have hlift_sup : HasLiftingProperty iStep p :=
        hasLiftingProperty_sup_of_inf (S o) B₀ p hlift_inf
      have hArrEq : Arrow.mk (Subcomplex.homOfLE (hmono (ord_le_add_one o))) ≅
          Arrow.mk iStep :=
        Arrow.isoMk (Iso.refl _) (Subcomplex.eqToIso hEq)
          (by apply NatTrans.ext; funext d; ext x; apply Subtype.ext; rfl)
      exact hasLiftingProperty_of_arrow_iso_left hArrEq p hlift_sup
    · have hEq : S (o + 1) = S o := by
        dsimp only [S]
        rw [Ordinal.limitRecOn_add_one, dite_eq_right h]
      let eIso : ((S o) : SSet.{u}) ≅ ((S (o + 1)) : SSet.{u}) := Subcomplex.eqToIso hEq.symm
      have hEqHom : Subcomplex.homOfLE (hmono (ord_le_add_one o)) = eIso.hom := by
        apply NatTrans.ext; funext d; ext x; apply Subtype.ext; rfl
      rw [hEqHom]
      let _ : IsIso eIso.hom := Iso.isIso_hom eIso
      infer_instance
  -- Every stage `S o` satisfies `joyalWeakEquivalences (S o).ι`.
  have hS_weq (o : Ordinal.{u}) : joyalWeakEquivalences (S o).ι := by
    have hllp : joyalTestFibrations.{u}.llp (Subcomplex.homOfLE (hmono (bot_le : 0 ≤ o))) :=
      fun _ _ p hp ↦
        hasLiftingProperty_ordinalChain S hmono hS_lim p (fun o' ↦ hstep_lift o' p (Or.inl hp)) o
    have h0o_weq : joyalWeakEquivalences (Subcomplex.homOfLE (hmono (bot_le : 0 ≤ o))) :=
      ((mono_inf_joyalWeakEquivalences_eq_llp.symm ▸ hllp) :
        (MorphismProperty.monomorphisms SSet.{u} ⊓ joyalWeakEquivalences.{u}) _).2
    have hS0_weq : joyalWeakEquivalences (S 0).ι := by
      have hArr : Arrow.mk A.ι ≅ Arrow.mk (S 0).ι :=
        Arrow.isoMk (Subcomplex.eqToIso hS0.symm) (Iso.refl Y)
          (by apply NatTrans.ext; funext d; ext x; rfl)
      exact (joyalWeakEquivalences.arrow_mk_iso_iff hArr).1 hA_weq
    have hcomp : Subcomplex.homOfLE (hmono (bot_le : 0 ≤ o)) ≫ (S o).ι = (S 0).ι :=
      Subcomplex.homOfLE_ι _
    exact joyalWeakEquivalences.of_precomp _ _ h0o_weq (by rw [hcomp]; exact hS0_weq)
  -- Therefore `S κ = ⊤` covers all simplices of `Y`.
  have hS_top : S κ = ⊤ := by
    apply le_antisymm le_top
    intro d y _
    let oSub := enumY.symm ⟨d, y⟩
    have ho : oSub.1 < κ := oSub.2
    have hcond : oSub.1 < κ ∧ joyalWeakEquivalences (S oSub.1).ι := ⟨ho, hS_weq oSub.1⟩
    have hEq : S (oSub.1 + 1) = S oSub.1 ⊔
        Classical.choose (exists_countable_joyalTrivCof_subcomplex (S oSub.1) hcond.2
          (enumY ⟨oSub.1, hcond.1⟩).2) := by
      dsimp only [S]
      rw [Ordinal.limitRecOn_add_one, dite_eq_left hcond]
    have hpt : enumY ⟨oSub.1, hcond.1⟩ = ⟨d, y⟩ := enumY.apply_symm_apply ⟨d, y⟩
    have hmemB₀ : (enumY ⟨oSub.1, hcond.1⟩).2 ∈
        (Classical.choose (exists_countable_joyalTrivCof_subcomplex (S oSub.1) hcond.2
          (enumY ⟨oSub.1, hcond.1⟩).2)).obj (enumY ⟨oSub.1, hcond.1⟩).1 :=
      (Classical.choose_spec (exists_countable_joyalTrivCof_subcomplex (S oSub.1) hcond.2
        (enumY ⟨oSub.1, hcond.1⟩).2)).2.1
    have hy_step : y ∈ (S (oSub.1 + 1)).obj d := by
      rw [hEq]
      refine Or.inr ?_
      have hcast : ∀ (q : T) (_ : q = ⟨d, y⟩),
          q.2 ∈ (Classical.choose
            (exists_countable_joyalTrivCof_subcomplex (S oSub.1) hcond.2 q.2)).obj q.1 →
          y ∈ (Classical.choose
            (exists_countable_joyalTrivCof_subcomplex (S oSub.1) hcond.2 q.2)).obj d := by
        rintro _ rfl h; exact h
      exact hcast _ hpt hmemB₀
    exact hmono (ord_add_one_le_of_lt ho) d hy_step
  -- Finally, `S 0 ↪ S κ` is in `J.rlp.llp`, and `i ≅ (S 0 ↪ S κ)`.
  intro U V p hp
  have hlift_κ : HasLiftingProperty (Subcomplex.homOfLE (hmono (bot_le : 0 ≤ κ))) p :=
    hasLiftingProperty_ordinalChain S hmono hS_lim p (fun o' ↦ hstep_lift o' p (Or.inr hp)) κ
  have hArr_final : Arrow.mk i ≅ Arrow.mk (Subcomplex.homOfLE (hmono (bot_le : 0 ≤ κ))) :=
    hArrX ≪≫ Arrow.isoMk (Subcomplex.eqToIso hS0.symm)
      ((Subcomplex.topIso Y).symm ≪≫ Subcomplex.eqToIso hS_top.symm)
      (by apply NatTrans.ext; funext d; ext x; apply Subtype.ext; rfl)
  exact hasLiftingProperty_of_arrow_iso_left hArr_final p hlift_κ

/-- **Small Generation of Joyal Trivial Cofibrations**:
`joyalGeneratingTrivialCofibrations.rlp.llp = monomorphisms SSet ⊓ joyalWeakEquivalences`. -/
theorem llp_rlp_joyalGeneratingTrivialCofibrations_eq :
    joyalGeneratingTrivialCofibrations.{u}.rlp.llp =
      MorphismProperty.monomorphisms SSet.{u} ⊓ joyalWeakEquivalences.{u} :=
  le_antisymm llp_rlp_joyalGeneratingTrivialCofibrations_le
    mono_inf_joyalWeakEquivalences_le_llp_rlp_joyalGeneratingTrivialCofibrations

/-- **Characterization of Joyal Trivial Fibrations**:
`joyalGeneratingTrivialCofibrations.rlp ⊓ joyalWeakEquivalences = (monomorphisms SSet).rlp`. -/
theorem rlp_joyalGeneratingTrivialCofibrations_inf_joyalWeakEquivalences_eq :
    joyalGeneratingTrivialCofibrations.{u}.rlp ⊓ joyalWeakEquivalences.{u} =
      (MorphismProperty.monomorphisms SSet.{u}).rlp := by
  apply le_antisymm
  · rintro X Y p ⟨hp_J, hp_weq⟩
    let fac := MorphismProperty.factorizationData (MorphismProperty.monomorphisms SSet.{u})
      modelCategoryQuillen.I.{u}.rlp p
    have hfac_p_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp fac.p := by
      rw [rlp_monomorphisms]; exact fac.hp
    have hq_weq : joyalWeakEquivalences fac.p :=
      rlp_monomorphisms_le_joyalWeakEquivalences fac.p hfac_p_rlp
    have hi_weq : joyalWeakEquivalences fac.i :=
      joyalWeakEquivalences.of_postcomp fac.i fac.p hq_weq (by rw [fac.fac]; exact hp_weq)
    have hi_J : joyalGeneratingTrivialCofibrations.{u}.rlp.llp fac.i := by
      rw [llp_rlp_joyalGeneratingTrivialCofibrations_eq]
      exact ⟨fac.hi, hi_weq⟩
    have : HasLiftingProperty fac.i p := hi_J p hp_J
    let sq : CommSq (𝟙 X) fac.i p fac.p := ⟨by rw [Category.id_comp, fac.fac]⟩
    have hret : RetractArrow p fac.p :=
      { i := Arrow.homMk fac.i (𝟙 Y) (by dsimp; rw [Category.comp_id, fac.fac])
        r := Arrow.homMk sq.lift (𝟙 Y) (by dsimp; rw [Category.comp_id, sq.fac_right])
        retract := by
          apply Arrow.hom_ext
          · exact sq.fac_left
          · exact Category.id_comp (𝟙 Y) }
    exact MorphismProperty.of_retract hret hfac_p_rlp
  · intro X Y p hp
    refine ⟨fun _ _ j hj ↦ hp j (joyalGeneratingTrivialCofibrations_le_monomorphisms j hj),
      rlp_monomorphisms_le_joyalWeakEquivalences p hp⟩

/-- Every generator in `k0MorphismProperty` lies in `joyalGeneratingTrivialCofibrations.rlp.llp`. -/
lemma k0MorphismProperty_le_llp_rlp_joyalGeneratingTrivialCofibrations :
    k0MorphismProperty.{u} ≤ joyalGeneratingTrivialCofibrations.{u}.rlp.llp := by
  rw [llp_rlp_joyalGeneratingTrivialCofibrations_eq]
  rintro _ _ _ ⟨g⟩
  exact ⟨MorphismProperty.monomorphisms.infer_property (K₀Gen.hom.{u} g),
    K₀Gen.hom_mem_joyalWeakEquivalences g⟩

/-- **Joyal Fibrations over a Quasicategory**: when `Y` is a quasicategory, a morphism `p : X ⟶ Y`
lies in `joyalGeneratingTrivialCofibrations.rlp` iff `p` is a `CategoricalFibration`. -/
theorem rlp_joyalGeneratingTrivialCofibrations_iff_categoricalFibration
    {X Y : SSet.{u}} [Quasicategory Y] (p : X ⟶ Y) :
    joyalGeneratingTrivialCofibrations.{u}.rlp p ↔ CategoricalFibration p := by
  constructor
  · intro hp
    rw [categoricalFibration_iff_rlp_k0]
    exact fun _ _ f hf ↦ k0MorphismProperty_le_llp_rlp_joyalGeneratingTrivialCofibrations f hf p hp
  · intro _
    rintro A B j ⟨g⟩
    exact hasLiftingProperty_of_mono_joyalWeakEquivalence_categoricalFibration g.sub.ι g.weq p

/-- A simplicial set `X` is fibrant for the Joyal generating trivial cofibrations iff it is a
quasicategory. -/
theorem rlp_joyalGeneratingTrivialCofibrations_terminal_iff_quasicategory (X : SSet.{u}) :
    joyalGeneratingTrivialCofibrations.{u}.rlp (stdSimplex.isTerminalObj₀.from X) ↔
      Quasicategory X := by
  rw [rlp_joyalGeneratingTrivialCofibrations_iff_categoricalFibration]
  constructor
  · intro _
    exact quasicategory_of_innerFibration (stdSimplex.isTerminalObj₀.from X)
  · intro _
    rw [categoricalFibration_iff_rlp_k0, rlp_k0MorphismProperty_iff]
    intro g
    cases g with
    | horn n i h0 hn =>
      change HasLiftingProperty Λ[n + 2, i].ι (stdSimplex.isTerminalObj₀.from X)
      refine ⟨fun {t b} sq ↦ ?_⟩
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn t
      exact ⟨⟨{ l := σ, fac_left := hσ.symm, fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
    | boolVert =>
      change HasLiftingProperty codiscreteBoolVert₀ (stdSimplex.isTerminalObj₀.from X)
      refine ⟨fun {t b} sq ↦ ?_⟩
      refine ⟨⟨{
        l := SSet.const (t.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        fac_left := ?_
        fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
      apply NatTrans.ext; funext d; ext x
      have huniq : ∀ y : (Δ[0] : SSet.{u}).obj d,
          y = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0) := fun y ↦ by
        apply stdSimplex.objEquiv.injective; ext k
        have h1 : ((stdSimplex.objEquiv y).toOrderHom k).val < 1 :=
          ((stdSimplex.objEquiv y).toOrderHom k).isLt
        have h2 : ((stdSimplex.objEquiv (stdSimplex.objEquiv.symm
            (SimplexCategory.const d.unop ⦋0⦌ 0))).toOrderHom k).val < 1 :=
          ((stdSimplex.objEquiv _).toOrderHom k).isLt
        omega
      rw [huniq x]
      change X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (t.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
      rw [← NatTrans.naturality_apply t]
      exact congrArg (t.app d) (huniq _)

end MainTheorems

/-! ### 4. The Joyal Model Category Structure on `SSet.{u}` -/

section JoyalModelCategory

instance instIsLocallyPresentableSSet : IsLocallyPresentable.{u} SSet.{u} :=
  ((AsSmall.equiv : SimplexCategory ≌ AsSmall.{u} SimplexCategory).op.congrLeft
    (E := Type u)).symm.isLocallyPresentable

instance instJbrU11 : modelCategoryQuillen.I.{u}.IsSmall.{u} := by
  let _ : Small.{u} ℕ := ⟨ULift.{u} ℕ, ⟨Equiv.ulift.symm⟩⟩
  exact MorphismProperty.isSmall_ofHoms (fun n : ℕ ↦ ∂Δ[n].ι)

/-- The small generating set `joyalGeneratingTrivialCofibrations` permits the small object
argument in `SSet.{u}`. -/
theorem hasSmallObjectArgument_joyalGeneratingTrivialCofibrations :
    MorphismProperty.HasSmallObjectArgument.{u} joyalGeneratingTrivialCofibrations.{u} :=
  HomotopicalAlgebra.ModelEquivalence.hasSmallObjectArgument_of_isLocallyPresentable
    joyalGeneratingTrivialCofibrations.{u}

/-- **The Joyal Model Category Structure on Simplicial Sets `SSet.{u}`** (Joyal; Lurie,
*Higher Topos Theory*, Theorem 2.2.5.1):
- Cofibrations: monomorphisms;
- Weak equivalences: weak categorical equivalences (`SSet.joyalWeakEquivalences`);
- Fibrations: `SSet.joyalGeneratingTrivialCofibrations.rlp` (categorical fibrations over
  quasicategories);
- Fibrant objects: quasicategories. -/
@[instance_reducible]
noncomputable def modelCategoryJoyal : ModelCategory SSet.{u} :=
  HomotopicalAlgebra.ModelEquivalence.modelCategoryOfSmallGenerators
    modelCategoryQuillen.I.{u}
    joyalGeneratingTrivialCofibrations.{u}
    joyalWeakEquivalences.{u}
    (by rw [← rlp_monomorphisms]; exact rlp_monomorphisms_le_joyalWeakEquivalences)
    (by
      rw [← rlp_monomorphisms]
      exact fun _ _ p hp _ _ j hj ↦ hp j (joyalGeneratingTrivialCofibrations_le_monomorphisms j hj))
    (fun _ _ f hf ↦ (llp_rlp_joyalGeneratingTrivialCofibrations_le f hf).2)
    (by
      rw [← rlp_monomorphisms, rlp_joyalGeneratingTrivialCofibrations_inf_joyalWeakEquivalences_eq])

@[simp]
lemma modelCategoryJoyal_cofibrations :
    @cofibrations SSet.{u} _ modelCategoryJoyal.categoryWithCofibrations =
      MorphismProperty.monomorphisms SSet.{u} := by
  rw [HomotopicalAlgebra.ModelEquivalence.modelCategoryOfSmallGenerators_cofibrations,
    ← rlp_monomorphisms, llp_rlp_monomorphisms_eq]

@[simp]
lemma modelCategoryJoyal_fibrations :
    @fibrations SSet.{u} _ modelCategoryJoyal.categoryWithFibrations =
      joyalGeneratingTrivialCofibrations.{u}.rlp :=
  HomotopicalAlgebra.ModelEquivalence.modelCategoryOfSmallGenerators_fibrations _ _ _ _ _ _ _

@[simp]
lemma modelCategoryJoyal_weakEquivalences :
    @weakEquivalences SSet.{u} _ modelCategoryJoyal.categoryWithWeakEquivalences =
      joyalWeakEquivalences.{u} :=
  HomotopicalAlgebra.ModelEquivalence.modelCategoryOfSmallGenerators_weakEquivalences _ _ _ _ _ _ _

@[simp]
lemma modelCategoryJoyal_trivialFibrations :
    @trivialFibrations SSet.{u} _
      modelCategoryJoyal.categoryWithFibrations
      modelCategoryJoyal.categoryWithWeakEquivalences =
      (MorphismProperty.monomorphisms SSet.{u}).rlp := by
  rw [HomotopicalAlgebra.ModelEquivalence.modelCategoryOfSmallGenerators_trivialFibrations,
    ← rlp_monomorphisms]

@[simp]
lemma modelCategoryJoyal_trivialCofibrations :
    @trivialCofibrations SSet.{u} _
      modelCategoryJoyal.categoryWithCofibrations
      modelCategoryJoyal.categoryWithWeakEquivalences =
      MorphismProperty.monomorphisms SSet.{u} ⊓ joyalWeakEquivalences.{u} := by
  change (@cofibrations SSet.{u} _ modelCategoryJoyal.categoryWithCofibrations) ⊓
    (@weakEquivalences SSet.{u} _ modelCategoryJoyal.categoryWithWeakEquivalences) = _
  rw [modelCategoryJoyal_cofibrations, modelCategoryJoyal_weakEquivalences]

/-- The Joyal model structure on `SSet.{u}` is left proper (every object is cofibrant). -/
theorem isLeftProper_modelCategoryJoyal :
    @IsLeftProper SSet.{u} _ modelCategoryJoyal := by
  let _ : ModelCategory SSet.{u} := modelCategoryJoyal
  refine HomotopicalAlgebra.ModelEquivalence.isLeftProper_of_all_cofibrant fun X ↦ ?_
  rw [isCofibrant_iff, cofibration_iff, modelCategoryJoyal_cofibrations]
  exact MorphismProperty.monomorphisms.infer_property _

end JoyalModelCategory

end SSet
