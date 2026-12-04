module

public import PaperLib.CategoryTheory.Functor.BurnsideRing.Socle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Webb's Burnside Ring and the Simple Burnside Ring of a Finite Category

This module defines Webb's Grothendieck–Burnside ring `WebbBurnsideRing C` (`B(C)`) and the
semisimple / simple Burnside ring `SimpleBurnsideRing C` (`B^S(C)`) of a small finite category `C`,
their commutative ring structures, universal properties, the canonical surjective unital ring
homomorphism `SimpleBurnsideRing.socleRingHom : WebbBurnsideRing C →+* SimpleBurnsideRing C`, the
split additive embedding `SimpleBurnsideRing.toWebb : SimpleBurnsideRing C →+ WebbBurnsideRing C`,
and their ring isomorphism `SimpleBurnsideRing.groupoidEquiv` when `C` is a finite groupoid.

## Main declarations

* `PaperLib.CategoryTheory.WebbBurnsideRing`, `PaperLib.CategoryTheory.WebbBurnsideRing.of`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.of_congr`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.of_sumCSet`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.of_emptyCSet`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.induction_on`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.hom_ext`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.liftAddHom`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.instCommRing`,
  `PaperLib.CategoryTheory.WebbBurnsideRing.liftRingHom`.
* `PaperLib.CategoryTheory.SemisimpleCSet`, `PaperLib.CategoryTheory.SimpleBurnsideRing`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.of`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.ofSocle`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.ofSocle_of_isSemisimpleCSet`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.induction_on_simple`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.simple_hom_ext`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.liftAddHom`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.instCommRing`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.liftRingHom`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.liftRingHom_of`.
* `PaperLib.CategoryTheory.SimpleBurnsideRing.socleRingHom`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.toWebb`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.socleRingHom_toWebb`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.toWebb_injective`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.socleRingHom_surjective`,
  `PaperLib.CategoryTheory.SimpleBurnsideRing.groupoidEquiv`.
-/

open CategoryTheory

public section

namespace PaperLib.CategoryTheory

universe u

/-- A `Type 0` type of codes for isomorphism classes of finite `CSet`s over `C`. -/
abbrev CSetCode (C : Type u) [SmallCategory C] [FinCategory C] : Type 0 :=
  @TauCeti.ObjectCode.{0} (CSet C) _ essentiallySmall_cset

section CSetCodes

variable {C : Type u} [SmallCategory C] [FinCategory C]

/-- The isomorphism-class code of a finite `CSet`. -/
noncomputable def csetCode (Ω : CSet C) : CSetCode C :=
  let _ : EssentiallySmall.{0} (CSet C) := essentiallySmall_cset
  TauCeti.objectCode Ω

/-- Two finite `CSet`s have the same code if and only if they are isomorphic. -/
theorem csetCode_eq_iff (Ω Λ : CSet C) :
    csetCode Ω = csetCode Λ ↔ _root_.Nonempty (Ω ≅ Λ) :=
  let _ : EssentiallySmall.{0} (CSet C) := essentiallySmall_cset
  TauCeti.objectCode_eq_objectCode_iff

/-- Every code in `CSetCode C` is realized by some finite `CSet`. -/
theorem csetCode_surjective (k : CSetCode C) :
    ∃ Ω : CSet C, csetCode Ω = k :=
  let _ : EssentiallySmall.{0} (CSet C) := essentiallySmall_cset
  TauCeti.objectCode_surjective k

end CSetCodes

section CSetCongr

variable {C : Type u} [SmallCategory C] [FinCategory C]

/-- Functoriality isomorphism of `sumCSet` under isomorphism of summands. -/
def sumCSetCongr {Ω₁ Ω₂ Λ₁ Λ₂ : CSet C} (e₁ : Ω₁ ≅ Ω₂) (e₂ : Λ₁ ≅ Λ₂) :
    sumCSet Ω₁ Λ₁ ≅ sumCSet Ω₂ Λ₂ where
  hom := sumCSet.desc (e₁.hom ≫ sumCSet.inl _ _) (e₂.hom ≫ sumCSet.inr _ _)
  inv := sumCSet.desc (e₁.inv ≫ sumCSet.inl _ _) (e₂.inv ≫ sumCSet.inr _ _)
  hom_inv_id := sumCSet.hom_ext (by simp) (by simp)
  inv_hom_id := sumCSet.hom_ext (by simp) (by simp)

/-- Functoriality isomorphism of `prodCSet` under isomorphism of factors. -/
def prodCSetCongr {Ω₁ Ω₂ Λ₁ Λ₂ : CSet C} (e₁ : Ω₁ ≅ Ω₂) (e₂ : Λ₁ ≅ Λ₂) :
    prodCSet Ω₁ Λ₁ ≅ prodCSet Ω₂ Λ₂ where
  hom := prodCSet.lift (prodCSet.fst _ _ ≫ e₁.hom) (prodCSet.snd _ _ ≫ e₂.hom)
  inv := prodCSet.lift (prodCSet.fst _ _ ≫ e₁.inv) (prodCSet.snd _ _ ≫ e₂.inv)
  hom_inv_id := prodCSet.hom_ext
    (by rw [Category.assoc, prodCSet.lift_fst, ← Category.assoc, prodCSet.lift_fst,
      Category.assoc, e₁.hom_inv_id, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, prodCSet.lift_snd, ← Category.assoc, prodCSet.lift_snd,
      Category.assoc, e₂.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := prodCSet.hom_ext
    (by rw [Category.assoc, prodCSet.lift_fst, ← Category.assoc, prodCSet.lift_fst,
      Category.assoc, e₁.inv_hom_id, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, prodCSet.lift_snd, ← Category.assoc, prodCSet.lift_snd,
      Category.assoc, e₂.inv_hom_id, Category.comp_id, Category.id_comp])

end CSetCongr

/-- The additive relation on `FreeAbelianGroup (CSetCode C)` identifying the class of a coproduct
`[Ω ⊕ Λ]` with `[Ω] + [Λ]`. -/
inductive WebbRel (C : Type u) [SmallCategory C] [FinCategory C] :
    FreeAbelianGroup (CSetCode C) → FreeAbelianGroup (CSetCode C) → Prop
  | sum (Ω Λ : CSet C) :
      WebbRel C
        (FreeAbelianGroup.of (csetCode (sumCSet Ω Λ)))
        (FreeAbelianGroup.of (csetCode Ω) + FreeAbelianGroup.of (csetCode Λ))

/-- The congruence underlying `WebbBurnsideRing C`. -/
abbrev webbAddCon (C : Type u) [SmallCategory C] [FinCategory C] :
    AddCon (FreeAbelianGroup (CSetCode C)) :=
  addConGen (WebbRel C)

/-- Webb's Grothendieck–Burnside ring `B(C)` of a finite category `C`, generated by isomorphism
classes of finite `C`-sets modulo disjoint union relations `[Ω ⊕ Λ] = [Ω] + [Λ]`. -/
@[expose] def WebbBurnsideRing (C : Type u) [SmallCategory C] [FinCategory C] : Type :=
  (webbAddCon C).Quotient

section WebbBurnside

variable {C : Type u} [SmallCategory C] [FinCategory C]

namespace WebbBurnsideRing

instance instAddCommGroup : AddCommGroup (WebbBurnsideRing C) :=
  AddCon.addCommGroup (webbAddCon C)

/-- The class `[Ω]` of a finite `C`-set `Ω` in `WebbBurnsideRing C`. -/
noncomputable def of (Ω : CSet C) : WebbBurnsideRing C :=
  (webbAddCon C).mk' (FreeAbelianGroup.of (csetCode Ω))

/-- Isomorphic `C`-sets have the same class in `WebbBurnsideRing C`. -/
theorem of_congr {Ω Λ : CSet C} (e : Ω ≅ Λ) : of Ω = of Λ := by
  unfold of; rw [(csetCode_eq_iff Ω Λ).mpr ⟨e⟩]

/-- Coproduct additivity `[Ω ⊕ Λ] = [Ω] + [Λ]` in `WebbBurnsideRing C`. -/
theorem of_sumCSet (Ω Λ : CSet C) : of (sumCSet Ω Λ) = of Ω + of Λ :=
  (AddCon.eq (webbAddCon C)).mpr (AddConGen.Rel.of _ _ (WebbRel.sum Ω Λ))

/-- The empty `C`-set represents `0` in `WebbBurnsideRing C`. -/
@[simp] theorem of_emptyCSet : of (emptyCSet C) = 0 := by
  have h := of_sumCSet (emptyCSet C) (emptyCSet C)
  rw [of_congr (sumCSet.emptyLeft (emptyCSet C))] at h
  exact add_eq_left.mp h.symm

/-- Induction principle for `WebbBurnsideRing C`. -/
@[elab_as_elim]
theorem induction_on {P : WebbBurnsideRing C → Prop} (x : WebbBurnsideRing C)
    (h_zero : P 0) (h_of : ∀ Ω : CSet C, P (of Ω))
    (h_add : ∀ a b, P a → P b → P (a + b)) (h_neg : ∀ a, P a → P (-a)) : P x := by
  refine Quot.ind (fun g => ?_) x
  induction g using FreeAbelianGroup.induction_on with
  | zero => exact h_zero
  | of k =>
    obtain ⟨Ω, rfl⟩ := csetCode_surjective k
    exact h_of Ω
  | neg k _ =>
    obtain ⟨Ω, rfl⟩ := csetCode_surjective k
    exact h_neg (of Ω) (h_of Ω)
  | add _ _ ha hb => exact h_add _ _ ha hb

/-- Additive homomorphisms out of `WebbBurnsideRing C` are determined by their values on `of Ω`.
-/
theorem hom_ext {M : Type*} [AddCommGroup M] {f g : WebbBurnsideRing C →+ M}
    (h : ∀ Ω : CSet C, f (of Ω) = g (of Ω)) : f = g := by
  ext x; induction x using induction_on with
  | h_zero => rw [map_zero, map_zero]
  | h_of Ω => exact h Ω
  | h_add a b ha hb => rw [map_add, map_add, ha, hb]
  | h_neg a ha => rw [map_neg, map_neg, ha]

/-- Universal property of `WebbBurnsideRing C` as an additive abelian group. -/
noncomputable def liftAddHom {M : Type*} [AddCommGroup M] (f : CSet C → M)
    (hiso : ∀ {Ω Λ : CSet C}, _root_.Nonempty (Ω ≅ Λ) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : CSet C, f (sumCSet Ω Λ) = f Ω + f Λ) :
    WebbBurnsideRing C →+ M := by
  classical
  refine (webbAddCon C).lift
    (FreeAbelianGroup.lift fun k => f (Classical.choose (csetCode_surjective k)))
    (AddCon.addConGen_le.mpr fun x y hxy => ?_)
  cases hxy with
  | sum Ω Λ =>
    have e₁ := Classical.choose_spec (csetCode_surjective (csetCode (sumCSet Ω Λ)))
    have e₂ := Classical.choose_spec (csetCode_surjective (csetCode Ω))
    have e₃ := Classical.choose_spec (csetCode_surjective (csetCode Λ))
    rw [AddCon.ker_apply, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of]
    rw [hiso ((csetCode_eq_iff _ _).mp e₁), hiso ((csetCode_eq_iff _ _).mp e₂),
      hiso ((csetCode_eq_iff _ _).mp e₃)]
    exact hsum Ω Λ

@[simp] theorem liftAddHom_of {M : Type*} [AddCommGroup M] (f : CSet C → M)
    (hiso : ∀ {Ω Λ : CSet C}, _root_.Nonempty (Ω ≅ Λ) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : CSet C, f (sumCSet Ω Λ) = f Ω + f Λ) (Ω : CSet C) :
    liftAddHom f hiso hsum (of Ω) = f Ω := by
  classical
  have h : liftAddHom f hiso hsum (of Ω) =
      (FreeAbelianGroup.lift fun k => f (Classical.choose (csetCode_surjective k)))
        (FreeAbelianGroup.of (csetCode Ω)) := by rfl
  rw [h, FreeAbelianGroup.lift_apply_of]
  exact hiso ((csetCode_eq_iff _ _).mp
    (Classical.choose_spec (csetCode_surjective (csetCode Ω))))

/-- Left multiplication map `x ↦ [Ω] * x` on `WebbBurnsideRing C`. -/
noncomputable def mulLeftAddHom (Ω : CSet C) :
    WebbBurnsideRing C →+ WebbBurnsideRing C :=
  liftAddHom (fun Λ => of (prodCSet Ω Λ))
    (fun ⟨e⟩ => of_congr (prodCSetCongr (Iso.refl Ω) e))
    (fun Λ₁ Λ₂ =>
      (of_congr (prodCSet.sumDistribLeft Ω Λ₁ Λ₂)).trans
        (of_sumCSet (prodCSet Ω Λ₁) (prodCSet Ω Λ₂)))

theorem mulLeftAddHom_of (Ω Γ : CSet C) :
    mulLeftAddHom Ω (of Γ) = of (prodCSet Ω Γ) :=
  liftAddHom_of (fun Λ => of (prodCSet Ω Λ))
    (fun ⟨e⟩ => of_congr (prodCSetCongr (Iso.refl Ω) e))
    (fun Λ₁ Λ₂ =>
      (of_congr (prodCSet.sumDistribLeft Ω Λ₁ Λ₂)).trans
        (of_sumCSet (prodCSet Ω Λ₁) (prodCSet Ω Λ₂))) Γ

theorem mulBilin_hiso {Ω Λ : CSet C} (h : _root_.Nonempty (Ω ≅ Λ)) :
    mulLeftAddHom Ω = mulLeftAddHom Λ := by
  rcases h with ⟨e⟩
  exact hom_ext fun Γ =>
    (mulLeftAddHom_of Ω Γ).trans
      ((of_congr (prodCSetCongr e (Iso.refl Γ))).trans (mulLeftAddHom_of Λ Γ).symm)

theorem mulBilin_hsum (Ω₁ Ω₂ : CSet C) :
    mulLeftAddHom (sumCSet Ω₁ Ω₂) = mulLeftAddHom Ω₁ + mulLeftAddHom Ω₂ :=
  hom_ext fun Γ => by
    have a1 : mulLeftAddHom (sumCSet Ω₁ Ω₂) (of Γ) = of (prodCSet (sumCSet Ω₁ Ω₂) Γ) :=
      mulLeftAddHom_of (sumCSet Ω₁ Ω₂) Γ
    have a2 : mulLeftAddHom Ω₁ (of Γ) = of (prodCSet Ω₁ Γ) := mulLeftAddHom_of Ω₁ Γ
    have a3 : mulLeftAddHom Ω₂ (of Γ) = of (prodCSet Ω₂ Γ) := mulLeftAddHom_of Ω₂ Γ
    exact a1.trans ((of_congr (prodCSet.sumDistribRight Ω₁ Ω₂ Γ)).trans
      ((of_sumCSet _ _).trans (congrArg₂ HAdd.hAdd a2.symm a3.symm)))

/-- Bilinear multiplication map on `WebbBurnsideRing C`. -/
noncomputable def mulBilin :
    WebbBurnsideRing C →+ (WebbBurnsideRing C →+ WebbBurnsideRing C) :=
  liftAddHom mulLeftAddHom mulBilin_hiso mulBilin_hsum

private lemma mulBilin_of (Ω Λ : CSet C) :
    mulBilin (of Ω) (of Λ) = of (prodCSet Ω Λ) :=
  (congrArg (fun f : WebbBurnsideRing C →+ WebbBurnsideRing C => f (of Λ))
    (liftAddHom_of mulLeftAddHom mulBilin_hiso mulBilin_hsum Ω)).trans (mulLeftAddHom_of Ω Λ)

noncomputable instance instCommRing : CommRing (WebbBurnsideRing C) :=
  { AddCon.addCommGroup (webbAddCon C) with
    mul := fun a b => mulBilin a b
    one := of (unitCSet C)
    left_distrib := fun a b c => map_add (mulBilin a) b c
    right_distrib := fun a b c => by
      change mulBilin (a + b) c = mulBilin a c + mulBilin b c
      rw [map_add, AddMonoidHom.add_apply]
    zero_mul := fun a => by
      change mulBilin 0 a = 0; rw [map_zero, AddMonoidHom.zero_apply]
    mul_zero := fun a => map_zero (mulBilin a)
    mul_assoc := fun a b c => by
      induction a using induction_on with
      | h_zero =>
        change mulBilin (mulBilin 0 b) c = mulBilin 0 (mulBilin b c)
        rw [map_zero mulBilin, AddMonoidHom.zero_apply, map_zero mulBilin,
          AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
      | h_neg x hx =>
        change mulBilin (mulBilin (-x) b) c = mulBilin (-x) (mulBilin b c)
        have h1 : mulBilin (mulBilin (-x) b) c = -mulBilin (mulBilin x b) c := by
          rw [map_neg mulBilin, AddMonoidHom.neg_apply, map_neg mulBilin,
            AddMonoidHom.neg_apply]
        have h2 : mulBilin (-x) (mulBilin b c) = -mulBilin x (mulBilin b c) := by
          rw [map_neg mulBilin, AddMonoidHom.neg_apply]
        exact h1.trans ((congrArg Neg.neg hx).trans h2.symm)
      | h_add x y hx hy =>
        change mulBilin (mulBilin (x + y) b) c = mulBilin (x + y) (mulBilin b c)
        rw [map_add mulBilin, AddMonoidHom.add_apply, map_add mulBilin,
          AddMonoidHom.add_apply, AddMonoidHom.add_apply]
        exact congrArg₂ HAdd.hAdd hx hy
      | h_of Ω =>
        induction b using induction_on with
        | h_zero =>
          change mulBilin (mulBilin (of Ω) 0) c = mulBilin (of Ω) (mulBilin 0 c)
          rw [map_zero (mulBilin (of Ω)), map_zero mulBilin, AddMonoidHom.zero_apply,
            map_zero (mulBilin (of Ω))]
        | h_neg x hx =>
          change mulBilin (mulBilin (of Ω) (-x)) c = mulBilin (of Ω) (mulBilin (-x) c)
          have h1 : mulBilin (mulBilin (of Ω) (-x)) c = -mulBilin (mulBilin (of Ω) x) c := by
            rw [map_neg (mulBilin (of Ω)), map_neg mulBilin, AddMonoidHom.neg_apply]
          have h2 : mulBilin (of Ω) (mulBilin (-x) c) = -mulBilin (of Ω) (mulBilin x c) := by
            rw [map_neg mulBilin, AddMonoidHom.neg_apply, map_neg (mulBilin (of Ω))]
          exact h1.trans ((congrArg Neg.neg hx).trans h2.symm)
        | h_add x y hx hy =>
          have hl : (mulBilin (mulBilin (of Ω) (x + y))) c =
              (mulBilin (mulBilin (of Ω) x)) c + (mulBilin (mulBilin (of Ω) y)) c :=
            (congrArg (fun z => mulBilin z c) (map_add (mulBilin (of Ω)) x y)).trans
              (congrArg (· c) (map_add mulBilin _ _))
          have hr : (mulBilin (of Ω)) ((mulBilin (x + y)) c) =
              (mulBilin (of Ω)) ((mulBilin x) c) + (mulBilin (of Ω)) ((mulBilin y) c) :=
            (congrArg (mulBilin (of Ω)) (congrArg (· c) (map_add mulBilin x y))).trans
              (map_add (mulBilin (of Ω)) _ _)
          exact hl.trans ((congrArg₂ HAdd.hAdd hx hy).trans hr.symm)
        | h_of Λ =>
          induction c using induction_on with
          | h_zero =>
            change mulBilin (mulBilin (of Ω) (of Λ)) 0 = mulBilin (of Ω) (mulBilin (of Λ) 0)
            rw [map_zero (mulBilin (mulBilin (of Ω) (of Λ))), map_zero (mulBilin (of Λ)),
              map_zero (mulBilin (of Ω))]
          | h_neg x hx =>
            change mulBilin (mulBilin (of Ω) (of Λ)) (-x) =
              mulBilin (of Ω) (mulBilin (of Λ) (-x))
            rw [map_neg (mulBilin (mulBilin (of Ω) (of Λ))), map_neg (mulBilin (of Λ)),
              map_neg (mulBilin (of Ω))]
            exact congrArg Neg.neg hx
          | h_add x y hx hy =>
            change mulBilin (mulBilin (of Ω) (of Λ)) (x + y) =
              mulBilin (of Ω) (mulBilin (of Λ) (x + y))
            rw [map_add (mulBilin (mulBilin (of Ω) (of Λ))), map_add (mulBilin (of Λ)),
              map_add (mulBilin (of Ω))]
            exact congrArg₂ HAdd.hAdd hx hy
          | h_of Γ =>
            change mulBilin (mulBilin (of Ω) (of Λ)) (of Γ) =
              mulBilin (of Ω) (mulBilin (of Λ) (of Γ))
            rw [mulBilin_of, mulBilin_of, mulBilin_of, mulBilin_of]
            exact of_congr (prodCSet.assoc Ω Λ Γ)
    one_mul := fun a => by
      induction a using induction_on with
      | h_zero => change mulBilin (of (unitCSet C)) 0 = 0; exact map_zero _
      | h_neg x hx =>
        change mulBilin (of (unitCSet C)) (-x) = -x
        rw [map_neg]; exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change mulBilin (of (unitCSet C)) (x + y) = x + y
        rw [map_add]; exact congrArg₂ HAdd.hAdd hx hy
      | h_of Ω =>
        change mulBilin (of (unitCSet C)) (of Ω) = of Ω
        rw [mulBilin_of]; exact of_congr (prodCSet.unitLeft Ω)
    mul_one := fun a => by
      induction a using induction_on with
      | h_zero => change mulBilin 0 (of (unitCSet C)) = 0; simp
      | h_neg x hx =>
        change mulBilin (-x) (of (unitCSet C)) = -x
        rw [map_neg mulBilin, AddMonoidHom.neg_apply]; exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change mulBilin (x + y) (of (unitCSet C)) = x + y
        rw [map_add mulBilin, AddMonoidHom.add_apply]; exact congrArg₂ HAdd.hAdd hx hy
      | h_of Ω =>
        change mulBilin (of Ω) (of (unitCSet C)) = of Ω
        rw [mulBilin_of]; exact of_congr (prodCSet.unitRight Ω)
    mul_comm := fun a b => by
      induction a using induction_on with
      | h_zero => change mulBilin 0 b = mulBilin b 0; simp
      | h_neg x hx =>
        change mulBilin (-x) b = mulBilin b (-x)
        rw [map_neg mulBilin, AddMonoidHom.neg_apply, map_neg]; exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change mulBilin (x + y) b = mulBilin b (x + y)
        rw [map_add mulBilin, AddMonoidHom.add_apply, map_add]; exact congrArg₂ HAdd.hAdd hx hy
      | h_of Ω =>
        induction b using induction_on with
        | h_zero => change mulBilin (of Ω) 0 = mulBilin 0 (of Ω); simp
        | h_neg x hx =>
          change mulBilin (of Ω) (-x) = mulBilin (-x) (of Ω)
          rw [map_neg, map_neg mulBilin, AddMonoidHom.neg_apply]; exact congrArg Neg.neg hx
        | h_add x y hx hy =>
          change mulBilin (of Ω) (x + y) = mulBilin (x + y) (of Ω)
          rw [map_add, map_add mulBilin, AddMonoidHom.add_apply]; exact congrArg₂ HAdd.hAdd hx hy
        | h_of Λ =>
          change mulBilin (of Ω) (of Λ) = mulBilin (of Λ) (of Ω)
          rw [mulBilin_of, mulBilin_of]; exact of_congr (prodCSet.comm Ω Λ) }

@[simp] theorem of_one : of (unitCSet C) = 1 := by rfl

@[simp] theorem of_prodCSet (Ω Λ : CSet C) : of (prodCSet Ω Λ) = of Ω * of Λ :=
  (mulBilin_of Ω Λ).symm

/-- Universal property of `WebbBurnsideRing C` as a commutative ring homomorphism. -/
noncomputable def liftRingHom {R : Type*} [CommRing R] (f : CSet C → R)
    (hiso : ∀ {Ω Λ : CSet C}, _root_.Nonempty (Ω ≅ Λ) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : CSet C, f (sumCSet Ω Λ) = f Ω + f Λ)
    (hone : f (unitCSet C) = 1)
    (hmul : ∀ Ω Λ : CSet C, f (prodCSet Ω Λ) = f Ω * f Λ) :
    WebbBurnsideRing C →+* R :=
  { toAddMonoidHom := liftAddHom f hiso hsum
    map_one' := by
      change liftAddHom f hiso hsum (of (unitCSet C)) = 1
      rw [liftAddHom_of, hone]
    map_mul' := fun a b => by
      induction a using induction_on with
      | h_zero =>
        change liftAddHom f hiso hsum 0 =
          liftAddHom f hiso hsum 0 * liftAddHom f hiso hsum b
        simp
      | h_neg x hx =>
        change liftAddHom f hiso hsum (-x * b) =
          liftAddHom f hiso hsum (-x) * liftAddHom f hiso hsum b
        rw [neg_mul, map_neg, map_neg, neg_mul]
        exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change liftAddHom f hiso hsum ((x + y) * b) =
          liftAddHom f hiso hsum (x + y) * liftAddHom f hiso hsum b
        rw [add_mul, map_add, map_add, add_mul]
        exact congrArg₂ HAdd.hAdd hx hy
      | h_of Ω =>
        induction b using induction_on with
        | h_zero =>
          change liftAddHom f hiso hsum (of Ω * 0) =
            liftAddHom f hiso hsum (of Ω) * liftAddHom f hiso hsum 0
          simp
        | h_neg x hx =>
          change liftAddHom f hiso hsum (of Ω * -x) =
            liftAddHom f hiso hsum (of Ω) * liftAddHom f hiso hsum (-x)
          rw [mul_neg, map_neg, map_neg, mul_neg]
          exact congrArg Neg.neg hx
        | h_add x y hx hy =>
          change liftAddHom f hiso hsum (of Ω * (x + y)) =
            liftAddHom f hiso hsum (of Ω) * liftAddHom f hiso hsum (x + y)
          rw [mul_add, map_add, map_add, mul_add]
          exact congrArg₂ HAdd.hAdd hx hy
        | h_of Λ =>
          change liftAddHom f hiso hsum (of Ω * of Λ) =
            liftAddHom f hiso hsum (of Ω) * liftAddHom f hiso hsum (of Λ)
          rw [← of_prodCSet, liftAddHom_of, liftAddHom_of, liftAddHom_of, hmul] }

@[simp] theorem liftRingHom_of {R : Type*} [CommRing R] (f : CSet C → R)
    (hiso : ∀ {Ω Λ : CSet C}, _root_.Nonempty (Ω ≅ Λ) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : CSet C, f (sumCSet Ω Λ) = f Ω + f Λ)
    (hone : f (unitCSet C) = 1)
    (hmul : ∀ Ω Λ : CSet C, f (prodCSet Ω Λ) = f Ω * f Λ) (Ω : CSet C) :
    liftRingHom f hiso hsum hone hmul (of Ω) = f Ω :=
  liftAddHom_of f hiso hsum Ω

end WebbBurnsideRing

end WebbBurnside

section SimpleBurnside

/-- A finite `C`-set bundled with a proof that it is semisimple. -/
abbrev SemisimpleCSet (C : Type u) [SmallCategory C] :=
  { Ω : CSet C // IsSemisimpleCSet Ω }

/-- The additive relation on `FreeAbelianGroup (CSetCode C)` for the simple Burnside ring
`B^S(C)`:
1. `[Ω] = [soc(Ω)]` for every finite `C`-set `Ω`,
2. `[Ω ⊕ Λ] = [Ω] + [Λ]` for semisimple `C`-sets `Ω, Λ`. -/
inductive SimpleBurnsideRel (C : Type u) [SmallCategory C] [FinCategory C] :
    FreeAbelianGroup (CSetCode C) → FreeAbelianGroup (CSetCode C) → Prop
  | socle (Ω : CSet C) :
      SimpleBurnsideRel C
        (FreeAbelianGroup.of (csetCode Ω))
        (FreeAbelianGroup.of (csetCode (csetSocle Ω).toCSet))
  | sum (Ω Λ : CSet C) [IsSemisimpleCSet Ω] [IsSemisimpleCSet Λ] :
      SimpleBurnsideRel C
        (FreeAbelianGroup.of (csetCode (sumCSet Ω Λ)))
        (FreeAbelianGroup.of (csetCode Ω) + FreeAbelianGroup.of (csetCode Λ))

/-- The congruence underlying `SimpleBurnsideRing C`. -/
abbrev simpleAddCon (C : Type u) [SmallCategory C] [FinCategory C] :
    AddCon (FreeAbelianGroup (CSetCode C)) :=
  addConGen (SimpleBurnsideRel C)

/-- The simple Burnside ring `B^S(C)` of a finite category `C` (Bouc / Oda–Yoshida), generated
by isomorphism classes of finite semisimple `C`-sets modulo direct sums, or equivalently by
isomorphism classes of finite `C`-sets modulo `[Ω] = [soc(Ω)]` and `[Ω ⊕ Λ] = [Ω] + [Λ]`. -/
@[expose] def SimpleBurnsideRing (C : Type u) [SmallCategory C] [FinCategory C] : Type :=
  (simpleAddCon C).Quotient

variable {C : Type u} [SmallCategory C] [FinCategory C]

namespace SimpleBurnsideRing

instance instAddCommGroup : AddCommGroup (SimpleBurnsideRing C) :=
  AddCon.addCommGroup (simpleAddCon C)

private noncomputable def ofSemisimple (Ω : SemisimpleCSet C) : SimpleBurnsideRing C :=
  (simpleAddCon C).mk' (FreeAbelianGroup.of (csetCode Ω.1))

/-- The class `[Ω]` of a semisimple `C`-set `Ω` in `SimpleBurnsideRing C`. -/
noncomputable def of (Ω : CSet C) [hΩ : IsSemisimpleCSet Ω] : SimpleBurnsideRing C :=
  ofSemisimple ⟨Ω, hΩ⟩

/-- The socle class `[soc(Ω)]` of any finite `C`-set `Ω` in `SimpleBurnsideRing C`. -/
noncomputable def ofSocle (Ω : CSet C) : SimpleBurnsideRing C :=
  of (csetSocle Ω).toCSet

/-- Isomorphic semisimple `C`-sets define the same class in `SimpleBurnsideRing C`. -/
theorem of_congr {Ω Λ : CSet C} [IsSemisimpleCSet Ω] [IsSemisimpleCSet Λ] (e : Ω ≅ Λ) :
    of Ω = of Λ := by
  unfold of ofSemisimple; rw [(csetCode_eq_iff Ω Λ).mpr ⟨e⟩]

/-- Isomorphic `C`-sets have equal socle classes in `SimpleBurnsideRing C`. -/
theorem ofSocle_congr {Ω Λ : CSet C} (e : Ω ≅ Λ) : ofSocle Ω = ofSocle Λ := by
  unfold ofSocle of ofSemisimple; rw [(csetCode_eq_iff _ _).mpr ⟨csetSocle.congr e⟩]

/-- For a semisimple `C`-set `Ω`, `ofSocle Ω = of Ω`. -/
@[simp] theorem ofSocle_of_isSemisimpleCSet (Ω : CSet C) [IsSemisimpleCSet Ω] :
    ofSocle Ω = of Ω := by
  unfold ofSocle of ofSemisimple
  have e : (csetSocle Ω).toCSet ≅ Ω :=
    (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Ω))).trans (SubCSet.topIso Ω)
  rw [(csetCode_eq_iff _ _).mpr ⟨e⟩]

/-- For any finite `C`-set `Ω`, `ofSocle Ω = of (csetSocle Ω).toCSet`. -/
@[simp] theorem ofSocle_csetSocle (Ω : CSet C) :
    ofSocle Ω = of (csetSocle Ω).toCSet := by rfl

/-- Additivity of `SimpleBurnsideRing.of` under coproducts of semisimple `C`-sets. -/
theorem of_sumCSet (Ω Λ : CSet C) [IsSemisimpleCSet Ω] [IsSemisimpleCSet Λ] :
    of (sumCSet Ω Λ) = of Ω + of Λ :=
  (AddCon.eq (simpleAddCon C)).mpr (AddConGen.Rel.of _ _ (SimpleBurnsideRel.sum Ω Λ))

/-- Additivity of `SimpleBurnsideRing.ofSocle` under arbitrary finite coproducts. -/
theorem ofSocle_sumCSet (Ω Λ : CSet C) :
    ofSocle (sumCSet Ω Λ) = ofSocle Ω + ofSocle Λ :=
  (of_congr (csetSocle.sumIso Ω Λ)).trans
    (of_sumCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet)

/-- The empty `C`-set represents `0` in `SimpleBurnsideRing C`. -/
@[simp] theorem of_emptyCSet : of (emptyCSet C) = 0 := by
  have h := of_sumCSet (emptyCSet C) (emptyCSet C)
  rw [of_congr (sumCSet.emptyLeft (emptyCSet C))] at h
  exact add_eq_left.mp h.symm

/-- The socle of the empty `C`-set represents `0` in `SimpleBurnsideRing C`. -/
theorem ofSocle_emptyCSet : ofSocle (emptyCSet C) = 0 := by
  rw [ofSocle_of_isSemisimpleCSet, of_emptyCSet]

private noncomputable def sigmaSplitIso {n : ℕ} (F : Fin (n + 1) → CSet C) :
    sigmaCSet (fun i : ULift.{u} (Fin (n + 1)) => F i.down) ≅
      sumCSet (sigmaCSet (fun k : ULift.{u} (Fin n) => F k.down.castSucc))
        (F (Fin.last n)) := by
  classical
  let inv : sumCSet (sigmaCSet (fun k : ULift.{u} (Fin n) => F k.down.castSucc))
      (F (Fin.last n)) ⟶
      sigmaCSet (fun i : ULift.{u} (Fin (n + 1)) => F i.down) :=
    sumCSet.desc
      (sigmaCSet.desc (fun ⟨k⟩ =>
        sigmaCSet.iota (fun i : ULift.{u} (Fin (n + 1)) => F i.down) ⟨k.castSucc⟩))
      (sigmaCSet.iota (fun i : ULift.{u} (Fin (n + 1)) => F i.down) ⟨Fin.last n⟩)
  have hIso : IsIso inv := by
    rw [NatTrans.isIso_iff_isIso_app]; intro x; rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨k₁⟩, a₁⟩ | a₁) (⟨⟨k₂⟩, a₂⟩ | a₂) h
      · have hfst : (⟨k₁.castSucc⟩ : ULift.{u} (Fin (n + 1))) = ⟨k₂.castSucc⟩ :=
          (Sigma.ext_iff.mp h).1
        obtain rfl : k₁ = k₂ := Fin.castSucc_injective n (ULift.up.inj hfst)
        exact congrArg Sum.inl (Sigma.ext rfl (Sigma.ext_iff.mp h).2)
      · exfalso
        have hfst : (⟨k₁.castSucc⟩ : ULift.{u} (Fin (n + 1))) = ⟨Fin.last n⟩ :=
          (Sigma.ext_iff.mp h).1
        exact Fin.castSucc_ne_last k₁ (ULift.up.inj hfst)
      · exfalso
        have hfst : (⟨Fin.last n⟩ : ULift.{u} (Fin (n + 1))) = ⟨k₂.castSucc⟩ :=
          (Sigma.ext_iff.mp h).1
        exact Fin.castSucc_ne_last k₂ (ULift.up.inj hfst).symm
      · exact congrArg Sum.inr (eq_of_heq (Sigma.ext_iff.mp h).2)
    · rintro ⟨⟨i⟩, a⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · exact ⟨Sum.inl ⟨⟨k⟩, a⟩, rfl⟩
      · exact ⟨Sum.inr a, rfl⟩
  exact (@asIso _ _ _ _ inv hIso).symm

/-- Additivity over finite `Fin n`-indexed coproducts in `SimpleBurnsideRing C`. -/
theorem of_sigmaCSet {n : ℕ} (F : Fin n → CSet C) [∀ i, IsSemisimpleCSet (F i)] :
    of (sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) =
      ∑ i : Fin n, of (F i) := by
  induction n with
  | zero =>
    have e : sigmaCSet (fun i : ULift.{u} (Fin 0) => F i.down) ≅ emptyCSet C :=
      { hom := sigmaCSet.desc (fun i => Fin.elim0 i.down)
        inv := emptyCSet.from _
        hom_inv_id := sigmaCSet.hom_ext (fun i => Fin.elim0 i.down) }
    rw [of_congr e, of_emptyCSet]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [of_congr (sigmaSplitIso F), of_sumCSet, ih (fun k => F k.castSucc),
      Fin.sum_univ_castSucc]

/-- Additivity of `SimpleBurnsideRing.ofSocle` over arbitrary `Fin n`-indexed coproducts. -/
theorem ofSocle_sigmaCSet {n : ℕ} (F : Fin n → CSet C) :
    ofSocle (sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) =
      ∑ i : Fin n, ofSocle (F i) := by
  induction n with
  | zero =>
    have e : sigmaCSet (fun i : ULift.{u} (Fin 0) => F i.down) ≅ emptyCSet C :=
      { hom := sigmaCSet.desc (fun i => Fin.elim0 i.down)
        inv := emptyCSet.from _
        hom_inv_id := sigmaCSet.hom_ext (fun i => Fin.elim0 i.down) }
    rw [ofSocle_congr e, ofSocle_emptyCSet]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [ofSocle_congr (sigmaSplitIso F), ofSocle_sumCSet, ih (fun k => F k.castSucc),
      Fin.sum_univ_castSucc]

/-- Induction principle on simple `C`-sets for `SimpleBurnsideRing C`. -/
@[elab_as_elim]
theorem induction_on_simple {P : SimpleBurnsideRing C → Prop} (x : SimpleBurnsideRing C)
    (h_zero : P 0) (h_simple : ∀ S : CSet C, [IsSimpleCSet S] → P (of S))
    (h_add : ∀ a b, P a → P b → P (a + b)) (h_neg : ∀ a, P a → P (-a)) : P x := by
  have h_sum : ∀ {n : ℕ} (f : Fin n → SimpleBurnsideRing C),
      (∀ i, P (f i)) → P (∑ i, f i) := by
    intro n f hf
    induction n with
    | zero => simpa using h_zero
    | succ n ih => rw [Fin.sum_univ_castSucc]; exact h_add _ _ (ih _ fun i => hf _) (hf _)
  refine Quot.ind (fun g => ?_) x
  induction g using FreeAbelianGroup.induction_on with
  | zero => exact h_zero
  | of k =>
    obtain ⟨Ω, rfl⟩ := csetCode_surjective k
    have hEq : (simpleAddCon C).mk' (FreeAbelianGroup.of (csetCode Ω)) =
        of (csetSocle Ω).toCSet :=
      (AddCon.eq (simpleAddCon C)).mpr (AddConGen.Rel.of _ _ (SimpleBurnsideRel.socle Ω))
    obtain ⟨n, F, hF, ⟨e⟩⟩ :=
      (isSemisimpleCSet_iff_exists_sigma_simple (csetSocle Ω).toCSet).mp inferInstance
    change P ((simpleAddCon C).mk' (FreeAbelianGroup.of (csetCode Ω)))
    rw [hEq, of_congr e, of_sigmaCSet]
    exact h_sum _ fun i => h_simple (F i)
  | neg k _ =>
    obtain ⟨Ω, rfl⟩ := csetCode_surjective k
    have hEq : (simpleAddCon C).mk' (FreeAbelianGroup.of (csetCode Ω)) =
        of (csetSocle Ω).toCSet :=
      (AddCon.eq (simpleAddCon C)).mpr (AddConGen.Rel.of _ _ (SimpleBurnsideRel.socle Ω))
    have hnegEq : (simpleAddCon C).mk' (-FreeAbelianGroup.of (csetCode Ω)) =
        -of (csetSocle Ω).toCSet :=
      ((simpleAddCon C).mk'.map_neg _).trans (congrArg Neg.neg hEq)
    obtain ⟨n, F, hF, ⟨e⟩⟩ :=
      (isSemisimpleCSet_iff_exists_sigma_simple (csetSocle Ω).toCSet).mp inferInstance
    change P ((simpleAddCon C).mk' (-FreeAbelianGroup.of (csetCode Ω)))
    rw [hnegEq, of_congr e, of_sigmaCSet]
    exact h_neg _ (h_sum _ fun i => h_simple (F i))
  | add _ _ ha hb => exact h_add _ _ ha hb

/-- Additive homomorphisms out of `SimpleBurnsideRing C` are determined by their values on
simple `C`-sets `of S`. -/
theorem simple_hom_ext {M : Type*} [AddCommGroup M] {f g : SimpleBurnsideRing C →+ M}
    (h : ∀ S : CSet C, [IsSimpleCSet S] → f (of S) = g (of S)) : f = g := by
  ext x; induction x using induction_on_simple with
  | h_zero => rw [map_zero, map_zero]
  | h_simple S => exact h S
  | h_add a b ha hb => rw [map_add, map_add, ha, hb]
  | h_neg a ha => rw [map_neg, map_neg, ha]

/-- Universal property of `SimpleBurnsideRing C` as an additive abelian group on semisimple
`C`-sets. -/
noncomputable def liftAddHom {M : Type*} [AddCommGroup M] (f : SemisimpleCSet C → M)
    (hiso : ∀ {Ω Λ : SemisimpleCSet C}, _root_.Nonempty (Ω.1 ≅ Λ.1) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : SemisimpleCSet C,
      f ⟨sumCSet Ω.1 Λ.1, @isSemisimpleCSet_sumCSet _ _ Ω.1 Λ.1 Ω.2 Λ.2⟩ = f Ω + f Λ) :
    SimpleBurnsideRing C →+ M := by
  classical
  refine (simpleAddCon C).lift
    (FreeAbelianGroup.lift fun k =>
      let Ω := Classical.choose (csetCode_surjective k)
      f ⟨(csetSocle Ω).toCSet, inferInstance⟩)
    (AddCon.addConGen_le.mpr fun x y hxy => ?_)
  cases hxy with
  | socle Ω =>
    have e₁ := Classical.choose_spec (csetCode_surjective (csetCode Ω))
    have e₂ := Classical.choose_spec
      (csetCode_surjective (csetCode (csetSocle Ω).toCSet))
    rw [AddCon.ker_apply, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
    have h1 : f ⟨(csetSocle (Classical.choose (csetCode_surjective (csetCode Ω)))).toCSet,
        inferInstance⟩ = f ⟨(csetSocle Ω).toCSet, inferInstance⟩ :=
      hiso ⟨csetSocle.congr ((csetCode_eq_iff _ _).mp e₁).some⟩
    have eSoc : (csetSocle (csetSocle Ω).toCSet).toCSet ≅ (csetSocle Ω).toCSet :=
      (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top (csetSocle Ω).toCSet))).trans
        (SubCSet.topIso (csetSocle Ω).toCSet)
    have h2 : f ⟨(csetSocle (Classical.choose
        (csetCode_surjective (csetCode (csetSocle Ω).toCSet)))).toCSet, inferInstance⟩ =
        f ⟨(csetSocle Ω).toCSet, inferInstance⟩ :=
      hiso ⟨(csetSocle.congr ((csetCode_eq_iff _ _).mp e₂).some).trans eSoc⟩
    exact h1.trans h2.symm
  | sum Ω Λ =>
    have hΩ : IsSemisimpleCSet Ω := inferInstance
    have hΛ : IsSemisimpleCSet Λ := inferInstance
    have e₁ := Classical.choose_spec (csetCode_surjective (csetCode (sumCSet Ω Λ)))
    have e₂ := Classical.choose_spec (csetCode_surjective (csetCode Ω))
    have e₃ := Classical.choose_spec (csetCode_surjective (csetCode Λ))
    rw [AddCon.ker_apply, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of]
    have eTopΩ : (csetSocle Ω).toCSet ≅ Ω :=
      (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Ω))).trans (SubCSet.topIso Ω)
    have eTopΛ : (csetSocle Λ).toCSet ≅ Λ :=
      (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Λ))).trans (SubCSet.topIso Λ)
    have h1 : f ⟨(csetSocle (Classical.choose
        (csetCode_surjective (csetCode (sumCSet Ω Λ))))).toCSet, inferInstance⟩ =
        f ⟨sumCSet Ω Λ, @isSemisimpleCSet_sumCSet _ _ Ω Λ hΩ hΛ⟩ :=
      hiso ⟨(csetSocle.congr ((csetCode_eq_iff _ _).mp e₁).some).trans
        ((csetSocle.sumIso Ω Λ).trans (sumCSetCongr eTopΩ eTopΛ))⟩
    have h2 : f ⟨(csetSocle (Classical.choose (csetCode_surjective (csetCode Ω)))).toCSet,
        inferInstance⟩ = f ⟨Ω, hΩ⟩ :=
      hiso ⟨(csetSocle.congr ((csetCode_eq_iff _ _).mp e₂).some).trans eTopΩ⟩
    have h3 : f ⟨(csetSocle (Classical.choose (csetCode_surjective (csetCode Λ)))).toCSet,
        inferInstance⟩ = f ⟨Λ, hΛ⟩ :=
      hiso ⟨(csetSocle.congr ((csetCode_eq_iff _ _).mp e₃).some).trans eTopΛ⟩
    exact (h1.trans (hsum ⟨Ω, hΩ⟩ ⟨Λ, hΛ⟩)).trans (congrArg₂ HAdd.hAdd h2.symm h3.symm)

@[simp] theorem liftAddHom_of {M : Type*} [AddCommGroup M] (f : SemisimpleCSet C → M)
    (hiso : ∀ {Ω Λ : SemisimpleCSet C}, _root_.Nonempty (Ω.1 ≅ Λ.1) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : SemisimpleCSet C,
      f ⟨sumCSet Ω.1 Λ.1, @isSemisimpleCSet_sumCSet _ _ Ω.1 Λ.1 Ω.2 Λ.2⟩ = f Ω + f Λ)
    (Ω : CSet C) [hΩ : IsSemisimpleCSet Ω] :
    liftAddHom f hiso hsum (of Ω) = f ⟨Ω, hΩ⟩ := by
  classical
  have h : liftAddHom f hiso hsum (of Ω) =
      (FreeAbelianGroup.lift fun k =>
        let Λ := Classical.choose (csetCode_surjective k)
        f ⟨(csetSocle Λ).toCSet, inferInstance⟩) (FreeAbelianGroup.of (csetCode Ω)) := by rfl
  rw [h, FreeAbelianGroup.lift_apply_of]
  have eTop : (csetSocle Ω).toCSet ≅ Ω :=
    (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Ω))).trans (SubCSet.topIso Ω)
  exact hiso ⟨(csetSocle.congr
    ((csetCode_eq_iff _ _).mp
      (Classical.choose_spec (csetCode_surjective (csetCode Ω)))).some).trans
    eTop⟩

/-- Left multiplication map `x ↦ [soc(Ω × -)]` on `SimpleBurnsideRing C`. -/
noncomputable def mulLeftAddHom (Ω : SemisimpleCSet C) :
    SimpleBurnsideRing C →+ SimpleBurnsideRing C :=
  liftAddHom (fun Λ => ofSocle (prodCSet Ω.1 Λ.1))
    (fun ⟨e⟩ => ofSocle_congr (prodCSetCongr (Iso.refl Ω.1) e))
    (fun Λ₁ Λ₂ =>
      (ofSocle_congr (prodCSet.sumDistribLeft Ω.1 Λ₁.1 Λ₂.1)).trans
        (ofSocle_sumCSet (prodCSet Ω.1 Λ₁.1) (prodCSet Ω.1 Λ₂.1)))

theorem mulLeftAddHom_of (Ω : SemisimpleCSet C) (Γ : CSet C) [IsSemisimpleCSet Γ] :
    mulLeftAddHom Ω (of Γ) = ofSocle (prodCSet Ω.1 Γ) :=
  liftAddHom_of (fun Λ => ofSocle (prodCSet Ω.1 Λ.1))
    (fun ⟨e⟩ => ofSocle_congr (prodCSetCongr (Iso.refl Ω.1) e))
    (fun Λ₁ Λ₂ =>
      (ofSocle_congr (prodCSet.sumDistribLeft Ω.1 Λ₁.1 Λ₂.1)).trans
        (ofSocle_sumCSet (prodCSet Ω.1 Λ₁.1) (prodCSet Ω.1 Λ₂.1))) Γ

theorem mulBilin_hiso {Ω Λ : SemisimpleCSet C} (h : _root_.Nonempty (Ω.1 ≅ Λ.1)) :
    mulLeftAddHom Ω = mulLeftAddHom Λ := by
  rcases h with ⟨e⟩
  exact simple_hom_ext fun Γ => by
    intro hSΓ
    exact (mulLeftAddHom_of Ω Γ).trans
      ((ofSocle_congr (prodCSetCongr e (Iso.refl Γ))).trans (mulLeftAddHom_of Λ Γ).symm)

theorem mulBilin_hsum (Ω₁ Ω₂ : SemisimpleCSet C) :
    mulLeftAddHom ⟨sumCSet Ω₁.1 Ω₂.1, @isSemisimpleCSet_sumCSet _ _ Ω₁.1 Ω₂.1 Ω₁.2 Ω₂.2⟩ =
      mulLeftAddHom Ω₁ + mulLeftAddHom Ω₂ :=
  simple_hom_ext fun Γ => by
    intro hSΓ
    have hΓ : IsSemisimpleCSet Γ := inferInstance
    have h12 : IsSemisimpleCSet (sumCSet Ω₁.1 Ω₂.1) :=
      @isSemisimpleCSet_sumCSet _ _ Ω₁.1 Ω₂.1 Ω₁.2 Ω₂.2
    have a1 : mulLeftAddHom ⟨sumCSet Ω₁.1 Ω₂.1, h12⟩ (of Γ) =
        ofSocle (prodCSet (sumCSet Ω₁.1 Ω₂.1) Γ) := mulLeftAddHom_of _ Γ
    have a2 : mulLeftAddHom Ω₁ (of Γ) = ofSocle (prodCSet Ω₁.1 Γ) := mulLeftAddHom_of _ Γ
    have a3 : mulLeftAddHom Ω₂ (of Γ) = ofSocle (prodCSet Ω₂.1 Γ) := mulLeftAddHom_of _ Γ
    exact (a1.trans ((ofSocle_congr (prodCSet.sumDistribRight Ω₁.1 Ω₂.1 Γ)).trans
      ((ofSocle_sumCSet _ _).trans (congrArg₂ HAdd.hAdd a2.symm a3.symm)))).trans
      (AddMonoidHom.add_apply _ _ _).symm

/-- Bilinear multiplication map on `SimpleBurnsideRing C`. -/
noncomputable def mulBilin :
    SimpleBurnsideRing C →+ (SimpleBurnsideRing C →+ SimpleBurnsideRing C) :=
  liftAddHom mulLeftAddHom mulBilin_hiso mulBilin_hsum

private lemma mulBilin_of (Ω Λ : CSet C) [hΩ : IsSemisimpleCSet Ω] [IsSemisimpleCSet Λ] :
    mulBilin (of Ω) (of Λ) = ofSocle (prodCSet Ω Λ) :=
  (congrArg (fun f : SimpleBurnsideRing C →+ SimpleBurnsideRing C => f (of Λ))
    (liftAddHom_of mulLeftAddHom mulBilin_hiso mulBilin_hsum Ω)).trans
    (mulLeftAddHom_of ⟨Ω, hΩ⟩ Λ)

end SimpleBurnsideRing

end SimpleBurnside

/-- The socle of the terminal `C`-set, serving as the multiplicative unit of `SimpleBurnsideRing C`.
-/
@[expose] noncomputable def SimpleBurnsideRing.unitSocleCSet (C : Type u) [SmallCategory C] :
    CSet C :=
  (csetSocle (unitCSet C)).toCSet

section SimpleBurnside2

variable {C : Type u} [SmallCategory C] [FinCategory C]

namespace SimpleBurnsideRing

instance isSemisimpleCSet_unitSocleCSet : IsSemisimpleCSet (unitSocleCSet C) :=
  inferInstanceAs (IsSemisimpleCSet (csetSocle (unitCSet C)).toCSet)

noncomputable instance instCommRing : CommRing (SimpleBurnsideRing C) :=
  { AddCon.addCommGroup (simpleAddCon C) with
    mul := fun a b => mulBilin a b
    one := of (unitSocleCSet C)
    left_distrib := fun a b c => map_add (mulBilin a) b c
    right_distrib := fun a b c => by
      change mulBilin (a + b) c = mulBilin a c + mulBilin b c
      rw [map_add, AddMonoidHom.add_apply]
    zero_mul := fun a => by
      change mulBilin 0 a = 0; rw [map_zero, AddMonoidHom.zero_apply]
    mul_zero := fun a => map_zero (mulBilin a)
    mul_assoc := fun a b c => by
      induction a using induction_on_simple with
      | h_zero =>
        change mulBilin (mulBilin 0 b) c = mulBilin 0 (mulBilin b c)
        rw [map_zero mulBilin, AddMonoidHom.zero_apply, map_zero mulBilin,
          AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
      | h_neg x hx =>
        change mulBilin (mulBilin (-x) b) c = mulBilin (-x) (mulBilin b c)
        have h1 : mulBilin (mulBilin (-x) b) c = -mulBilin (mulBilin x b) c := by
          rw [map_neg mulBilin, AddMonoidHom.neg_apply, map_neg mulBilin,
            AddMonoidHom.neg_apply]
        have h2 : mulBilin (-x) (mulBilin b c) = -mulBilin x (mulBilin b c) := by
          rw [map_neg mulBilin, AddMonoidHom.neg_apply]
        exact h1.trans ((congrArg Neg.neg hx).trans h2.symm)
      | h_add x y hx hy =>
        change mulBilin (mulBilin (x + y) b) c = mulBilin (x + y) (mulBilin b c)
        rw [map_add mulBilin, AddMonoidHom.add_apply, map_add mulBilin,
          AddMonoidHom.add_apply, AddMonoidHom.add_apply]
        exact congrArg₂ HAdd.hAdd hx hy
      | h_simple S =>
        induction b using induction_on_simple with
        | h_zero =>
          change mulBilin (mulBilin (of S) 0) c = mulBilin (of S) (mulBilin 0 c)
          rw [map_zero (mulBilin (of S)), map_zero mulBilin, AddMonoidHom.zero_apply,
            map_zero (mulBilin (of S))]
        | h_neg x hx =>
          change mulBilin (mulBilin (of S) (-x)) c = mulBilin (of S) (mulBilin (-x) c)
          have h1 : mulBilin (mulBilin (of S) (-x)) c = -mulBilin (mulBilin (of S) x) c := by
            rw [map_neg (mulBilin (of S)), map_neg mulBilin, AddMonoidHom.neg_apply]
          have h2 : mulBilin (of S) (mulBilin (-x) c) = -mulBilin (of S) (mulBilin x c) := by
            rw [map_neg mulBilin, AddMonoidHom.neg_apply, map_neg (mulBilin (of S))]
          exact h1.trans ((congrArg Neg.neg hx).trans h2.symm)
        | h_add x y hx hy =>
          have hl : (mulBilin (mulBilin (of S) (x + y))) c =
              (mulBilin (mulBilin (of S) x)) c + (mulBilin (mulBilin (of S) y)) c :=
            (congrArg (fun z => mulBilin z c) (map_add (mulBilin (of S)) x y)).trans
              (congrArg (· c) (map_add mulBilin _ _))
          have hr : (mulBilin (of S)) ((mulBilin (x + y)) c) =
              (mulBilin (of S)) ((mulBilin x) c) + (mulBilin (of S)) ((mulBilin y) c) :=
            (congrArg (mulBilin (of S)) (congrArg (· c) (map_add mulBilin x y))).trans
              (map_add (mulBilin (of S)) _ _)
          exact hl.trans ((congrArg₂ HAdd.hAdd hx hy).trans hr.symm)
        | h_simple T =>
          induction c using induction_on_simple with
          | h_zero =>
            change mulBilin (mulBilin (of S) (of T)) 0 = mulBilin (of S) (mulBilin (of T) 0)
            rw [map_zero (mulBilin (mulBilin (of S) (of T))), map_zero (mulBilin (of T)),
              map_zero (mulBilin (of S))]
          | h_neg x hx =>
            change mulBilin (mulBilin (of S) (of T)) (-x) =
              mulBilin (of S) (mulBilin (of T) (-x))
            rw [map_neg (mulBilin (mulBilin (of S) (of T))), map_neg (mulBilin (of T)),
              map_neg (mulBilin (of S))]
            exact congrArg Neg.neg hx
          | h_add x y hx hy =>
            change mulBilin (mulBilin (of S) (of T)) (x + y) =
              mulBilin (of S) (mulBilin (of T) (x + y))
            rw [map_add (mulBilin (mulBilin (of S) (of T))), map_add (mulBilin (of T)),
              map_add (mulBilin (of S))]
            exact congrArg₂ HAdd.hAdd hx hy
          | h_simple U =>
            have lhs1 : mulBilin (mulBilin (of S) (of T)) (of U) =
                mulBilin (of (csetSocle (prodCSet S T)).toCSet) (of U) :=
              congrArg (fun z => mulBilin z (of U)) (mulBilin_of S T)
            have lhs2 : mulBilin (of (csetSocle (prodCSet S T)).toCSet) (of U) =
                ofSocle (prodCSet (csetSocle (prodCSet S T)).toCSet U) :=
              mulBilin_of _ U
            have rhs1 : mulBilin (of S) (mulBilin (of T) (of U)) =
                mulBilin (of S) (of (csetSocle (prodCSet T U)).toCSet) :=
              congrArg (mulBilin (of S)) (mulBilin_of T U)
            have rhs2 : mulBilin (of S) (of (csetSocle (prodCSet T U)).toCSet) =
                ofSocle (prodCSet S (csetSocle (prodCSet T U)).toCSet) :=
              mulBilin_of S _
            have e1 : ofSocle (prodCSet (csetSocle (prodCSet S T)).toCSet U) =
                ofSocle (prodCSet (prodCSet S T) U) :=
              of_congr (csetSocle.prodLeftIsoOfSemisimple (prodCSet S T) U)
            have e2 : ofSocle (prodCSet (prodCSet S T) U) =
                ofSocle (prodCSet S (prodCSet T U)) :=
              ofSocle_congr (prodCSet.assoc S T U)
            have e3 : ofSocle (prodCSet S (prodCSet T U)) =
                ofSocle (prodCSet S (csetSocle (prodCSet T U)).toCSet) :=
              (of_congr (csetSocle.prodRightIsoOfSemisimple S (prodCSet T U))).symm
            exact (lhs1.trans lhs2).trans ((e1.trans (e2.trans e3)).trans (rhs1.trans rhs2).symm)
    one_mul := fun a => by
      induction a using induction_on_simple with
      | h_zero => change mulBilin (of (unitSocleCSet C)) 0 = 0; exact map_zero _
      | h_neg x hx =>
        change mulBilin (of (unitSocleCSet C)) (-x) = -x
        rw [map_neg]; exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change mulBilin (of (unitSocleCSet C)) (x + y) = x + y
        rw [map_add]; exact congrArg₂ HAdd.hAdd hx hy
      | h_simple S =>
        have h1 : mulBilin (of (unitSocleCSet C)) (of S) =
            ofSocle (prodCSet (csetSocle (unitCSet C)).toCSet S) :=
          mulBilin_of (unitSocleCSet C) S
        have h2 : ofSocle (prodCSet (csetSocle (unitCSet C)).toCSet S) =
            ofSocle (prodCSet (unitCSet C) S) :=
          of_congr (csetSocle.prodLeftIsoOfSemisimple (unitCSet C) S)
        have h3 : ofSocle (prodCSet (unitCSet C) S) = of S :=
          (ofSocle_congr (prodCSet.unitLeft S)).trans (ofSocle_of_isSemisimpleCSet S)
        exact h1.trans (h2.trans h3)
    mul_one := fun a => by
      induction a using induction_on_simple with
      | h_zero => change mulBilin 0 (of (unitSocleCSet C)) = 0; simp
      | h_neg x hx =>
        change mulBilin (-x) (of (unitSocleCSet C)) = -x
        rw [map_neg mulBilin, AddMonoidHom.neg_apply]; exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change mulBilin (x + y) (of (unitSocleCSet C)) = x + y
        rw [map_add mulBilin, AddMonoidHom.add_apply]; exact congrArg₂ HAdd.hAdd hx hy
      | h_simple S =>
        have h1 : mulBilin (of S) (of (unitSocleCSet C)) =
            ofSocle (prodCSet S (csetSocle (unitCSet C)).toCSet) :=
          mulBilin_of S (unitSocleCSet C)
        have h2 : ofSocle (prodCSet S (csetSocle (unitCSet C)).toCSet) =
            ofSocle (prodCSet S (unitCSet C)) :=
          of_congr (csetSocle.prodRightIsoOfSemisimple S (unitCSet C))
        have h3 : ofSocle (prodCSet S (unitCSet C)) = of S :=
          (ofSocle_congr (prodCSet.unitRight S)).trans (ofSocle_of_isSemisimpleCSet S)
        exact h1.trans (h2.trans h3)
    mul_comm := fun a b => by
      induction a using induction_on_simple with
      | h_zero => change mulBilin 0 b = mulBilin b 0; simp
      | h_neg x hx =>
        change mulBilin (-x) b = mulBilin b (-x)
        rw [map_neg mulBilin, AddMonoidHom.neg_apply, map_neg]; exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change mulBilin (x + y) b = mulBilin b (x + y)
        rw [map_add mulBilin, AddMonoidHom.add_apply, map_add]; exact congrArg₂ HAdd.hAdd hx hy
      | h_simple S =>
        induction b using induction_on_simple with
        | h_zero => change mulBilin (of S) 0 = mulBilin 0 (of S); simp
        | h_neg x hx =>
          change mulBilin (of S) (-x) = mulBilin (-x) (of S)
          rw [map_neg, map_neg mulBilin, AddMonoidHom.neg_apply]; exact congrArg Neg.neg hx
        | h_add x y hx hy =>
          change mulBilin (of S) (x + y) = mulBilin (x + y) (of S)
          rw [map_add, map_add mulBilin, AddMonoidHom.add_apply]; exact congrArg₂ HAdd.hAdd hx hy
        | h_simple T =>
          change mulBilin (of S) (of T) = mulBilin (of T) (of S)
          rw [mulBilin_of, mulBilin_of]; exact ofSocle_congr (prodCSet.comm S T) }

@[simp] theorem of_one : of (unitSocleCSet C) = 1 := by rfl

theorem ofSocle_one : ofSocle (unitCSet C) = 1 := by rfl

theorem ofSocle_prodCSet (Ω Λ : CSet C) :
    ofSocle (prodCSet Ω Λ) = ofSocle Ω * ofSocle Λ := by
  have h1 : ofSocle (prodCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet) =
      ofSocle (prodCSet Ω Λ) :=
    of_congr (csetSocle.prodIso Ω Λ)
  exact h1.symm.trans (mulBilin_of (csetSocle Ω).toCSet (csetSocle Λ).toCSet).symm

theorem of_prodCSet_of_semisimple (Ω Λ : CSet C)
    [IsSemisimpleCSet Ω] [IsSemisimpleCSet Λ] :
    ofSocle (prodCSet Ω Λ) = of Ω * of Λ := by
  rw [ofSocle_prodCSet, ofSocle_of_isSemisimpleCSet, ofSocle_of_isSemisimpleCSet]

/-- Universal property of `SimpleBurnsideRing C` as a commutative ring homomorphism. -/
noncomputable def liftRingHom {R : Type*} [CommRing R] (f : SemisimpleCSet C → R)
    (hiso : ∀ {Ω Λ : SemisimpleCSet C}, _root_.Nonempty (Ω.1 ≅ Λ.1) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : SemisimpleCSet C,
      f ⟨sumCSet Ω.1 Λ.1, @isSemisimpleCSet_sumCSet _ _ Ω.1 Λ.1 Ω.2 Λ.2⟩ = f Ω + f Λ)
    (hone : f ⟨unitSocleCSet C, inferInstance⟩ = 1)
    (hmul : ∀ Ω Λ : SemisimpleCSet C,
      f ⟨(csetSocle (prodCSet Ω.1 Λ.1)).toCSet, inferInstance⟩ = f Ω * f Λ) :
    SimpleBurnsideRing C →+* R :=
  { toAddMonoidHom := liftAddHom f hiso hsum
    map_one' := by
      change liftAddHom f hiso hsum (of (unitSocleCSet C)) = 1
      rw [liftAddHom_of, hone]
    map_mul' := fun a b => by
      induction a using induction_on_simple with
      | h_zero =>
        change liftAddHom f hiso hsum 0 =
          liftAddHom f hiso hsum 0 * liftAddHom f hiso hsum b
        simp
      | h_neg x hx =>
        change liftAddHom f hiso hsum (-x * b) =
          liftAddHom f hiso hsum (-x) * liftAddHom f hiso hsum b
        rw [neg_mul, map_neg, map_neg, neg_mul]
        exact congrArg Neg.neg hx
      | h_add x y hx hy =>
        change liftAddHom f hiso hsum ((x + y) * b) =
          liftAddHom f hiso hsum (x + y) * liftAddHom f hiso hsum b
        rw [add_mul, map_add, map_add, add_mul]
        exact congrArg₂ HAdd.hAdd hx hy
      | h_simple S =>
        induction b using induction_on_simple with
        | h_zero =>
          change liftAddHom f hiso hsum (of S * 0) =
            liftAddHom f hiso hsum (of S) * liftAddHom f hiso hsum 0
          simp
        | h_neg x hx =>
          change liftAddHom f hiso hsum (of S * -x) =
            liftAddHom f hiso hsum (of S) * liftAddHom f hiso hsum (-x)
          rw [mul_neg, map_neg, map_neg, mul_neg]
          exact congrArg Neg.neg hx
        | h_add x y hx hy =>
          change liftAddHom f hiso hsum (of S * (x + y)) =
            liftAddHom f hiso hsum (of S) * liftAddHom f hiso hsum (x + y)
          rw [mul_add, map_add, map_add, mul_add]
          exact congrArg₂ HAdd.hAdd hx hy
        | h_simple T =>
          have hS : IsSemisimpleCSet S := inferInstance
          have hT : IsSemisimpleCSet T := inferInstance
          change liftAddHom f hiso hsum (of S * of T) =
            liftAddHom f hiso hsum (of S) * liftAddHom f hiso hsum (of T)
          rw [← of_prodCSet_of_semisimple S T, ofSocle_csetSocle,
            liftAddHom_of, liftAddHom_of, liftAddHom_of]
          exact hmul ⟨S, hS⟩ ⟨T, hT⟩ }

@[simp] theorem liftRingHom_of {R : Type*} [CommRing R] (f : SemisimpleCSet C → R)
    (hiso : ∀ {Ω Λ : SemisimpleCSet C}, _root_.Nonempty (Ω.1 ≅ Λ.1) → f Ω = f Λ)
    (hsum : ∀ Ω Λ : SemisimpleCSet C,
      f ⟨sumCSet Ω.1 Λ.1, @isSemisimpleCSet_sumCSet _ _ Ω.1 Λ.1 Ω.2 Λ.2⟩ = f Ω + f Λ)
    (hone : f ⟨unitSocleCSet C, inferInstance⟩ = 1)
    (hmul : ∀ Ω Λ : SemisimpleCSet C,
      f ⟨(csetSocle (prodCSet Ω.1 Λ.1)).toCSet, inferInstance⟩ = f Ω * f Λ)
    (Ω : CSet C) [hΩ : IsSemisimpleCSet Ω] :
    liftRingHom f hiso hsum hone hmul (of Ω) = f ⟨Ω, hΩ⟩ :=
  liftAddHom_of f hiso hsum Ω

end SimpleBurnsideRing

end SimpleBurnside2

/-- The canonical surjective unital ring homomorphism
`SimpleBurnsideRing.socleRingHom : WebbBurnsideRing C →+* SimpleBurnsideRing C` sending
`[Ω] ↦ [soc(Ω)]`. -/
noncomputable def SimpleBurnsideRing.socleRingHom (C : Type u) [SmallCategory C]
    [FinCategory C] : WebbBurnsideRing C →+* SimpleBurnsideRing C :=
  WebbBurnsideRing.liftRingHom SimpleBurnsideRing.ofSocle
    (fun ⟨e⟩ => SimpleBurnsideRing.ofSocle_congr e)
    SimpleBurnsideRing.ofSocle_sumCSet
    SimpleBurnsideRing.ofSocle_one
    SimpleBurnsideRing.ofSocle_prodCSet

/-- The canonical additive embedding
`SimpleBurnsideRing.toWebb : SimpleBurnsideRing C →+ WebbBurnsideRing C` sending the class of a
semisimple `C`-set `Ω` to its class in `WebbBurnsideRing C`. -/
noncomputable def SimpleBurnsideRing.toWebb (C : Type u) [SmallCategory C] [FinCategory C] :
    SimpleBurnsideRing C →+ WebbBurnsideRing C :=
  SimpleBurnsideRing.liftAddHom
    (fun Ω : SemisimpleCSet C => WebbBurnsideRing.of Ω.1)
    (fun ⟨e⟩ => WebbBurnsideRing.of_congr e)
    (fun _ _ : SemisimpleCSet C => WebbBurnsideRing.of_sumCSet _ _)

section SimpleBurnside3

variable {C : Type u} [SmallCategory C] [FinCategory C]

namespace SimpleBurnsideRing

@[simp] theorem socleRingHom_of (Ω : CSet C) :
    socleRingHom C (WebbBurnsideRing.of Ω) = ofSocle Ω :=
  WebbBurnsideRing.liftRingHom_of ofSocle (fun ⟨e⟩ => ofSocle_congr e) ofSocle_sumCSet
    ofSocle_one ofSocle_prodCSet Ω

@[simp] theorem toWebb_of (Ω : CSet C) [IsSemisimpleCSet Ω] :
    toWebb C (of Ω) = WebbBurnsideRing.of Ω :=
  liftAddHom_of (fun Ω : SemisimpleCSet C => WebbBurnsideRing.of Ω.1)
    (fun ⟨e⟩ => WebbBurnsideRing.of_congr e)
    (fun _ _ : SemisimpleCSet C => WebbBurnsideRing.of_sumCSet _ _) Ω

/-- `socleRingHom` is a left inverse to `toWebb`: `socleRingHom (toWebb x) = x`. -/
@[simp] theorem socleRingHom_toWebb (x : SimpleBurnsideRing C) :
    socleRingHom C (toWebb C x) = x := by
  induction x using induction_on_simple with
  | h_zero => rw [map_zero, map_zero]
  | h_simple S =>
    rw [toWebb_of, socleRingHom_of, ofSocle_of_isSemisimpleCSet]
  | h_add a b ha hb => rw [map_add, map_add, ha, hb]
  | h_neg a ha => rw [map_neg, map_neg, ha]

/-- The canonical map `toWebb : SimpleBurnsideRing C →+ WebbBurnsideRing C` is split injective.
-/
theorem toWebb_injective : Function.Injective (toWebb C) :=
  Function.HasLeftInverse.injective ⟨socleRingHom C, socleRingHom_toWebb⟩

/-- The canonical unital ring homomorphism
`socleRingHom : WebbBurnsideRing C →+* SimpleBurnsideRing C` is surjective. -/
theorem socleRingHom_surjective : Function.Surjective (socleRingHom C) :=
  fun x => ⟨toWebb C x, socleRingHom_toWebb x⟩

/-- When `C` is a finite groupoid, every `C`-set is semisimple and
`socleRingHom C : WebbBurnsideRing C →+* SimpleBurnsideRing C` is a ring isomorphism. -/
noncomputable def groupoidEquiv [IsGroupoid C] :
    WebbBurnsideRing C ≃+* SimpleBurnsideRing C where
  toFun := socleRingHom C
  invFun := toWebb C
  left_inv x := by
    induction x using WebbBurnsideRing.induction_on with
    | h_zero => rw [map_zero, map_zero]
    | h_of Ω =>
      have : IsSemisimpleCSet Ω := isSemisimpleCSet_of_isGroupoid Ω
      change toWebb C (socleRingHom C (WebbBurnsideRing.of Ω)) = WebbBurnsideRing.of Ω
      rw [socleRingHom_of, ofSocle_of_isSemisimpleCSet, toWebb_of]
    | h_add a b ha hb => rw [map_add, map_add, ha, hb]
    | h_neg a ha => rw [map_neg, map_neg, ha]
  right_inv := socleRingHom_toWebb
  map_mul' := (socleRingHom C).map_mul'
  map_add' := (socleRingHom C).map_add'

end SimpleBurnsideRing

end SimpleBurnside3

section Witnesses

/-- Non-vacuity witness: over any finite category `C` whose terminal `CSet` is simple (for
instance, any finite group viewed as `SingleObj G`), the class of `unitCSet C` is the
multiplicative identity in `SimpleBurnsideRing C` and `socleRingHom C 1 = 1`. -/
theorem simpleBurnsideRing_unitCSet_one_of_isSimpleCSet (C : Type u) [SmallCategory C]
    [FinCategory C] [IsSimpleCSet (unitCSet C)] :
    SimpleBurnsideRing.of (unitCSet C) = (1 : SimpleBurnsideRing C) ∧
      SimpleBurnsideRing.socleRingHom C (1 : WebbBurnsideRing C) = (1 : SimpleBurnsideRing C) :=
  ⟨(SimpleBurnsideRing.ofSocle_of_isSemisimpleCSet (unitCSet C)).symm, map_one _⟩

end Witnesses

end PaperLib.CategoryTheory
