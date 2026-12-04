module

public import PaperLib.Algebra.MonoidAction.Endomorphism
public import PaperLib.Algebra.MonoidAction.Purity

/-!
# Projective, Quasi-Injective, and Quasi-Projective Monoid Acts

This module develops projective, quasi-injective, and quasi-projective monoid acts
(`[Monoid S] [MulAction S A]`, specializing directly to right `S`-acts via `Sᵐᵒᵖ`), complementing
`MulAction.IsInjective` in `PaperLib.Algebra.MonoidAction.Purity`:

- **Projective `S`-acts** (`MulAction.IsProjective`): lifting across surjective `S`-morphisms,
  universe-polymorphic lifting (`MulAction.IsProjective.lift`), projectivity of free left and right
  acts (`MulAction.FreeAct.isProjective`, `MulAction.FreeRightAct.isProjective`), closure under
  retracts and equivariant bijections, and the retract-of-free characterization
  (`MulAction.isProjective_iff_retract_freeAct`).
- **Quasi-injective and quasi-projective `S`-acts** (`MulAction.IsQuasiInjective`,
  `MulAction.IsQuasiProjective`): universe-polymorphic extension and lifting theorems across
  arbitrary universes (`MulAction.IsQuasiInjective.extension`, `MulAction.IsQuasiProjective.lift`),
  subact-extension and quotient-lifting characterizations, implications from injectivity and
  projectivity, invariance under equivariant bijections, and separating witnesses.

## Main declarations

- `MulAction.IsProjective`, `MulAction.isProjective_def`, `MulAction.FreeAct.isProjective`,
  `MulAction.FreeRightAct.isProjective`, `MulAction.IsProjective.isRetract_freeAct`,
  `MulAction.IsProjective.lift`, `MulAction.IsProjective.of_isRetract`,
  `MulAction.IsProjective.of_equiv`, `MulAction.isProjective_congr`,
  `MulAction.isProjective_iff_retract_freeAct`,
  `MulAction.isProjective_right_iff_retract_freeRightAct`.
- `MulAction.IsQuasiInjective`, `MulAction.isQuasiInjective_def`,
  `MulAction.IsQuasiInjective.extension`, `MulAction.isQuasiInjective_iff_subact_extension`,
  `MulAction.IsInjective.isQuasiInjective`, `MulAction.IsQuasiInjective.of_equiv`,
  `MulAction.isQuasiInjective_congr`.
- `MulAction.IsQuasiProjective`, `MulAction.isQuasiProjective_def`,
  `MulAction.IsQuasiProjective.lift`, `MulAction.isQuasiProjective_iff_quotient_lift`,
  `MulAction.IsProjective.isQuasiProjective`, `MulAction.IsQuasiProjective.of_equiv`,
  `MulAction.isQuasiProjective_congr`.
- `MulAction.exists_isQuasiProjective_not_isProjective`,
  `MulAction.exists_isQuasiInjective_not_isInjective`.
-/

public section

open PaperLib
open scoped PaperLib.MulActionEquiv

universe u v w w₁ w₂

namespace MulAction

/-! ### 1. Projective `S`-Acts -/

section Projective

/-- An `S`-act `A` is **projective** if every `S`-morphism `f : A →[S] C` lifts across every
surjective `S`-morphism `g : B →[S] C` for `S`-acts `B, C : Type (max u v)`. By
`MulAction.IsProjective.lift`, this implies lifting across surjective `S`-morphisms in arbitrary
universes while keeping `IsProjective` free of auxiliary universe parameters. -/
class IsProjective (S : Type u) [Monoid S] (A : Type v) [MulAction S A] : Prop where
  /-- Lifting property across surjective `S`-morphisms in `Type (max u v)`. -/
  exists_lift :
    ∀ ⦃B C : Type (max u v)⦄ [MulAction S B] [MulAction S C] (g : B →[S] C),
      Function.Surjective g → ∀ (f : A →[S] C), ∃ h : A →[S] B, g.comp h = f

/-- Definitional unfolding of `MulAction.IsProjective`. -/
theorem isProjective_def (S : Type u) [Monoid S] (A : Type v) [MulAction S A] :
    IsProjective S A ↔
      ∀ ⦃B C : Type (max u v)⦄ [MulAction S B] [MulAction S C] (g : B →[S] C),
        Function.Surjective g → ∀ (f : A →[S] C), ∃ h : A →[S] B, g.comp h = f :=
  ⟨fun h ↦ h.exists_lift, fun h ↦ ⟨h⟩⟩

/-- Every free left `S`-act `FreeAct S X` is projective. -/
instance FreeAct.isProjective (S : Type u) (X : Type w) [Monoid S] :
    IsProjective S (FreeAct S X) where
  exists_lift _ _ _ _ _ hg f := FreeAct.exists_lift_of_surjective hg f

/-- Every free right `S`-act `FreeRightAct S X` is projective. -/
instance FreeRightAct.isProjective (S : Type u) (X : Type w) [Monoid S] :
    IsProjective Sᵐᵒᵖ (FreeRightAct S X) :=
  FreeAct.isProjective Sᵐᵒᵖ X

/-- Every projective `S`-act `A` is a retract of the canonical free `S`-act `FreeAct S A`. -/
theorem IsProjective.isRetract_freeAct {S : Type u} {A : Type v} [Monoid S] [MulAction S A]
    [hA : IsProjective S A] : IsRetract S A (FreeAct S A) := by
  let _ : MulAction S (ULift.{u} A) :=
    { smul := fun s x ↦ ⟨s • x.down⟩
      one_smul := fun x ↦ ULift.ext (one_smul S x.down)
      mul_smul := fun s t x ↦ ULift.ext (mul_smul s t x.down) }
  let π : FreeAct S A →[S] A := FreeAct.lift id
  let upHom : A →[S] ULift.{u} A := ⟨ULift.up, fun _ _ ↦ rfl⟩
  let π' : FreeAct S A →[S] ULift.{u} A := upHom.comp π
  have hπ' : Function.Surjective π' := fun ⟨a⟩ ↦
    ⟨FreeAct.of S a, congrArg ULift.up (FreeAct.lift_of (S := S) (A := A) id a)⟩
  obtain ⟨ι, hι⟩ := hA.exists_lift π' hπ' upHom
  refine ⟨ι, π, fun a ↦ ?_⟩
  exact congrArg ULift.down (MulActionHom.congr_fun hι a)

/-- **Universe-Polymorphic Projective Lifting**: if `IsProjective S A`, every `S`-morphism
`f : A →[S] C` lifts across any surjective `S`-morphism `g : B →[S] C` for `S`-acts `B : Type w₁`
and `C : Type w₂` in arbitrary universes. -/
theorem IsProjective.lift {S : Type u} {A : Type v} {B : Type w₁} {C : Type w₂}
    [Monoid S] [MulAction S A] [MulAction S B] [MulAction S C] [IsProjective S A]
    (g : B →[S] C) (hg : Function.Surjective g) (f : A →[S] C) :
    ∃ h : A →[S] B, g.comp h = f := by
  obtain ⟨ι, r, hr⟩ := IsProjective.isRetract_freeAct (S := S) (A := A)
  obtain ⟨α, hα⟩ := FreeAct.exists_lift_of_surjective hg (f.comp r)
  refine ⟨α.comp ι, MulActionHom.ext fun a ↦ ?_⟩
  change g (α (ι a)) = f a
  have ha := MulActionHom.congr_fun hα (ι a)
  change g (α (ι a)) = f (r (ι a)) at ha
  rw [ha, hr a]

/-- Retracts of projective `S`-acts are projective. -/
theorem IsProjective.of_isRetract {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [IsProjective S B]
    (hret : IsRetract S A B) : IsProjective S A := by
  rcases hret with ⟨ι, r, hr⟩
  refine ⟨fun _ _ _ _ g hg f ↦ ?_⟩
  obtain ⟨hB, hhB⟩ := IsProjective.lift g hg (f.comp r)
  refine ⟨hB.comp ι, MulActionHom.ext fun a ↦ ?_⟩
  change g (hB (ι a)) = f a
  have ha := MulActionHom.congr_fun hhB (ι a)
  change g (hB (ι a)) = f (r (ι a)) at ha
  rw [ha, hr a]

/-- Equivariant bijections preserve `MulAction.IsProjective`. -/
theorem IsProjective.of_equiv {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [IsProjective S A] (e : A ≃[S] B) :
    IsProjective S B :=
  IsProjective.of_isRetract (B := A) (IsRetract.of_equiv e.symm)

/-- Equivariant bijections preserve and reflect `MulAction.IsProjective`. -/
theorem isProjective_congr {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] (e : A ≃[S] B) :
    IsProjective S A ↔ IsProjective S B :=
  ⟨fun _ ↦ IsProjective.of_equiv e, fun _ ↦ IsProjective.of_equiv e.symm⟩

/-- **Retract-of-Free Characterization of Projective `S`-Acts**: `A` is projective if and only if
`A` is a retract of a free `S`-act `FreeAct S X` (with `X : Type v`, or `X = A`). -/
theorem isProjective_iff_retract_freeAct {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsProjective S A ↔ ∃ X : Type v, IsRetract S A (FreeAct S X) :=
  ⟨fun _ ↦ ⟨A, IsProjective.isRetract_freeAct⟩,
   fun ⟨_, h⟩ ↦ IsProjective.of_isRetract h⟩

/-- **Retract-of-Free Characterization for Right `S`-Acts**: a right `S`-act `A` is projective if
and only if `A` is a retract of a free right `S`-act `FreeRightAct S X`. -/
theorem isProjective_right_iff_retract_freeRightAct {S : Type u} {A : Type v}
    [Monoid S] [MulAction Sᵐᵒᵖ A] :
    IsProjective Sᵐᵒᵖ A ↔ ∃ X : Type v, IsRetract Sᵐᵒᵖ A (FreeRightAct S X) :=
  isProjective_iff_retract_freeAct

end Projective

/-! ### 2. Quasi-Injective and Quasi-Projective `S`-Acts -/

section QuasiInjectiveAndQuasiProjective

/-- An `S`-act `A` is **quasi-injective** if for every injective `S`-morphism `g : B →[S] A` and
every `S`-morphism `f : B →[S] A` (`B : Type v`), there exists `h : MulActionEnd S A` with
`h.toMulActionHom.comp g = f`. By `MulAction.IsQuasiInjective.extension`, this implies extension
along injective `S`-morphisms from arbitrary universes `Type w`. -/
class IsQuasiInjective (S : Type u) [Monoid S] (A : Type v) [MulAction S A] : Prop where
  /-- Endomorphism extension property along injective `S`-morphisms into `A`. -/
  exists_endomorphism :
    ∀ ⦃B : Type v⦄ [MulAction S B] (g : B →[S] A),
      Function.Injective g → ∀ (f : B →[S] A),
        ∃ h : MulActionEnd S A, h.toMulActionHom.comp g = f

/-- Definitional unfolding of `MulAction.IsQuasiInjective`. -/
theorem isQuasiInjective_def (S : Type u) [Monoid S] (A : Type v) [MulAction S A] :
    IsQuasiInjective S A ↔
      ∀ ⦃B : Type v⦄ [MulAction S B] (g : B →[S] A),
        Function.Injective g → ∀ (f : B →[S] A),
          ∃ h : MulActionEnd S A, h.toMulActionHom.comp g = f :=
  ⟨fun h ↦ h.exists_endomorphism, fun h ↦ ⟨h⟩⟩

/-- **Universe-Polymorphic Quasi-Injective Extension**: if `IsQuasiInjective S A`, every
`S`-morphism `f : B →[S] A` (`B : Type w` in any universe) extends along any injective `S`-morphism
`g : B →[S] A` to an endomorphism `h : MulActionEnd S A`. -/
theorem IsQuasiInjective.extension {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [hA : IsQuasiInjective S A]
    (g : B →[S] A) (hg : Function.Injective g) (f : B →[S] A) :
    ∃ h : MulActionEnd S A, h.toMulActionHom.comp g = f := by
  let U : SubMulAction S A := SubMulAction.range g
  have hbij : Function.Bijective (SubMulAction.rangeRestrict g) :=
    ⟨fun _ _ h ↦ hg (Subtype.ext_iff.mp h), SubMulAction.rangeRestrict_surjective g⟩
  let e : B ≃[S] U := MulActionEquiv.ofBijective (SubMulAction.rangeRestrict g) hbij
  obtain ⟨h, hh⟩ := hA.exists_endomorphism U.subtype Subtype.coe_injective
    (f.comp e.symm.toMulActionHom)
  refine ⟨h, MulActionHom.ext fun b ↦ ?_⟩
  have hgb : g b = U.subtype (e b) := rfl
  have hhe := MulActionHom.congr_fun hh (e b)
  change h.toMulActionHom (U.subtype (e b)) = f (e.symm (e b)) at hhe
  change h.toMulActionHom (g b) = f b
  rw [hgb, hhe, e.symm_apply_apply]

/-- **Subact Extension Criterion for Quasi-Injectivity**: `A` is quasi-injective if and only if
every `S`-morphism `f : B →[S] A` from any subact `B : SubMulAction S A` extends to an
endomorphism of `A`. -/
theorem isQuasiInjective_iff_subact_extension {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsQuasiInjective S A ↔
      ∀ (B : SubMulAction S A) (f : B →[S] A),
        ∃ h : MulActionEnd S A, h.toMulActionHom.comp B.subtype = f :=
  ⟨fun _ B f ↦ IsQuasiInjective.extension B.subtype Subtype.coe_injective f,
   fun hsub ↦ ⟨fun B _ g hg f ↦ by
     let U : SubMulAction S A := SubMulAction.range g
     have hbij : Function.Bijective (SubMulAction.rangeRestrict g) :=
       ⟨fun _ _ h ↦ hg (Subtype.ext_iff.mp h), SubMulAction.rangeRestrict_surjective g⟩
     let e : B ≃[S] U := MulActionEquiv.ofBijective (SubMulAction.rangeRestrict g) hbij
     obtain ⟨h, hh⟩ := hsub U (f.comp e.symm.toMulActionHom)
     refine ⟨h, MulActionHom.ext fun b ↦ ?_⟩
     have hgb : g b = U.subtype (e b) := rfl
     have hhe := MulActionHom.congr_fun hh (e b)
     change h.toMulActionHom (U.subtype (e b)) = f (e.symm (e b)) at hhe
     change h.toMulActionHom (g b) = f b
     rw [hgb, hhe, e.symm_apply_apply]⟩⟩

/-- Every injective `S`-act is quasi-injective. -/
instance IsInjective.isQuasiInjective {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] [IsInjective S A] : IsQuasiInjective S A :=
  ⟨fun _ _ g hg f ↦ let ⟨h, hh⟩ := IsInjective.extension g hg f; ⟨⟨h⟩, hh⟩⟩

/-- Equivariant bijections preserve `MulAction.IsQuasiInjective`. -/
theorem IsQuasiInjective.of_equiv {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [IsQuasiInjective S A] (e : A ≃[S] B) :
    IsQuasiInjective S B := by
  refine ⟨fun C _ g hg f ↦ ?_⟩
  obtain ⟨h, hh⟩ := IsQuasiInjective.extension
    (e.symm.toMulActionHom.comp g) (e.symm.injective.comp hg) (e.symm.toMulActionHom.comp f)
  refine ⟨MulActionEnd.congr e h, MulActionHom.ext fun c ↦ ?_⟩
  have hhc := MulActionHom.congr_fun hh c
  simp only [MulActionHom.comp_apply, MulActionEnd.coe_toMulActionHom,
    MulActionEnd.congr_apply, MulActionEquiv.coe_toMulActionHom] at hhc ⊢
  rw [hhc, e.apply_symm_apply]

/-- Equivariant bijections preserve and reflect `MulAction.IsQuasiInjective`. -/
theorem isQuasiInjective_congr {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] (e : A ≃[S] B) :
    IsQuasiInjective S A ↔ IsQuasiInjective S B :=
  ⟨fun _ ↦ IsQuasiInjective.of_equiv e, fun _ ↦ IsQuasiInjective.of_equiv e.symm⟩

/-- An `S`-act `A` is **quasi-projective** if for every surjective `S`-morphism `g : A →[S] B` and
every `S`-morphism `f : A →[S] B` (`B : Type v`), there exists `h : MulActionEnd S A` with
`g.comp h.toMulActionHom = f`. By `MulAction.IsQuasiProjective.lift`, this implies lifting along
surjective `S`-morphisms into arbitrary universes `Type w`. -/
class IsQuasiProjective (S : Type u) [Monoid S] (A : Type v) [MulAction S A] : Prop where
  /-- Endomorphism lifting property along surjective `S`-morphisms out of `A`. -/
  exists_endomorphism :
    ∀ ⦃B : Type v⦄ [MulAction S B] (g : A →[S] B),
      Function.Surjective g → ∀ (f : A →[S] B),
        ∃ h : MulActionEnd S A, g.comp h.toMulActionHom = f

/-- Definitional unfolding of `MulAction.IsQuasiProjective`. -/
theorem isQuasiProjective_def (S : Type u) [Monoid S] (A : Type v) [MulAction S A] :
    IsQuasiProjective S A ↔
      ∀ ⦃B : Type v⦄ [MulAction S B] (g : A →[S] B),
        Function.Surjective g → ∀ (f : A →[S] B),
          ∃ h : MulActionEnd S A, g.comp h.toMulActionHom = f :=
  ⟨fun h ↦ h.exists_endomorphism, fun h ↦ ⟨h⟩⟩

/-- **Universe-Polymorphic Quasi-Projective Lifting**: if `IsQuasiProjective S A`, every
`S`-morphism `f : A →[S] B` (`B : Type w` in any universe) lifts across any surjective `S`-morphism
`g : A →[S] B` to an endomorphism `h : MulActionEnd S A`. -/
theorem IsQuasiProjective.lift {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [hA : IsQuasiProjective S A]
    (g : A →[S] B) (hg : Function.Surjective g) (f : A →[S] B) :
    ∃ h : MulActionEnd S A, g.comp h.toMulActionHom = f := by
  classical
  let ρ : SMulCon S A := SMulCon.ker g
  let e : ρ.Quotient ≃[S] B := SMulCon.quotientKerEquivOfSurjective g hg
  obtain ⟨h, hh⟩ := hA.exists_endomorphism ρ.mk' ρ.mk'_surjective (e.symm.toMulActionHom.comp f)
  refine ⟨h, MulActionHom.ext fun a ↦ ?_⟩
  have hha := MulActionHom.congr_fun hh a
  simp only [MulActionHom.comp_apply, MulActionEnd.coe_toMulActionHom,
    MulActionEquiv.coe_toMulActionHom] at hha ⊢
  have hga : g (h a) = e (ρ.mk' (h a)) := rfl
  rw [hga, hha, e.apply_symm_apply]

/-- **Quotient Lifting Criterion for Quasi-Projectivity**: `A` is quasi-projective if and only if
every `S`-morphism `f : A →[S] ρ.Quotient` lifts along `ρ.mk'` for every congruence
`ρ : SMulCon S A`. -/
theorem isQuasiProjective_iff_quotient_lift {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    IsQuasiProjective S A ↔
      ∀ (ρ : SMulCon S A) (f : A →[S] ρ.Quotient),
        ∃ h : MulActionEnd S A, ρ.mk'.comp h.toMulActionHom = f :=
  ⟨fun _ ρ f ↦ IsQuasiProjective.lift ρ.mk' ρ.mk'_surjective f,
   fun hquot ↦ ⟨fun B _ g hg f ↦ by
     classical
     let ρ : SMulCon S A := SMulCon.ker g
     let e : ρ.Quotient ≃[S] B := SMulCon.quotientKerEquivOfSurjective g hg
     obtain ⟨h, hh⟩ := hquot ρ (e.symm.toMulActionHom.comp f)
     refine ⟨h, MulActionHom.ext fun a ↦ ?_⟩
     have hha := MulActionHom.congr_fun hh a
     simp only [MulActionHom.comp_apply, MulActionEnd.coe_toMulActionHom,
       MulActionEquiv.coe_toMulActionHom] at hha ⊢
     have hga : g (h a) = e (ρ.mk' (h a)) := rfl
     rw [hga, hha, e.apply_symm_apply]⟩⟩

/-- Every projective `S`-act is quasi-projective. -/
instance IsProjective.isQuasiProjective {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] [IsProjective S A] : IsQuasiProjective S A :=
  ⟨fun _ _ g hg f ↦ let ⟨h, hh⟩ := IsProjective.lift g hg f; ⟨⟨h⟩, hh⟩⟩

/-- Equivariant bijections preserve `MulAction.IsQuasiProjective`. -/
theorem IsQuasiProjective.of_equiv {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] [IsQuasiProjective S A] (e : A ≃[S] B) :
    IsQuasiProjective S B := by
  refine ⟨fun C _ g hg f ↦ ?_⟩
  obtain ⟨h, hh⟩ := IsQuasiProjective.lift
    (g.comp e.toMulActionHom) (hg.comp e.surjective) (f.comp e.toMulActionHom)
  refine ⟨MulActionEnd.congr e h, MulActionHom.ext fun b ↦ ?_⟩
  have hhb := MulActionHom.congr_fun hh (e.symm b)
  simp only [MulActionHom.comp_apply, MulActionEnd.coe_toMulActionHom,
    MulActionEnd.congr_apply, MulActionEquiv.coe_toMulActionHom] at hhb ⊢
  rwa [e.apply_symm_apply] at hhb

/-- Equivariant bijections preserve and reflect `MulAction.IsQuasiProjective`. -/
theorem isQuasiProjective_congr {S : Type u} {A : Type v} {B : Type w}
    [Monoid S] [MulAction S A] [MulAction S B] (e : A ≃[S] B) :
    IsQuasiProjective S A ↔ IsQuasiProjective S B :=
  ⟨fun _ ↦ IsQuasiProjective.of_equiv e, fun _ ↦ IsQuasiProjective.of_equiv e.symm⟩

end QuasiInjectiveAndQuasiProjective

/-! ### 3. Separating Witnesses for Quasi-Projectivity and Quasi-Injectivity -/

section Witnesses

private inductive RightZeroBoolMonoid : Type
  | one : RightZeroBoolMonoid
  | rz (b : Bool) : RightZeroBoolMonoid
  deriving DecidableEq

private def rzMul : RightZeroBoolMonoid → RightZeroBoolMonoid → RightZeroBoolMonoid
  | .one, y => y
  | x, .one => x
  | _, .rz b => .rz b

private instance instMonoidRightZeroBool : Monoid RightZeroBoolMonoid where
  one := .one
  mul := rzMul
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

private def rzBoolAct (b : Bool) : RightZeroBoolMonoidᵐᵒᵖ → Bool
  | ⟨.one⟩ => b
  | ⟨.rz c⟩ => c

private instance instMulActionRightZeroBool : MulAction RightZeroBoolMonoidᵐᵒᵖ Bool where
  smul s b := rzBoolAct b s
  one_smul _ := rfl
  mul_smul s t b := by
    induction s using MulOpposite.rec' with
    | h x =>
      induction t using MulOpposite.rec' with
      | h y =>
        change rzBoolAct b ⟨y * x⟩ = rzBoolAct (rzBoolAct b ⟨y⟩) ⟨x⟩
        cases x <;> cases y <;> rfl

private theorem rzBoolAct_rz (b c : Bool) :
    MulOpposite.op (RightZeroBoolMonoid.rz c) • b = c := rfl

/-- Separating witness: the trivial one-element act over `(Multiplicative ℕ)ᵐᵒᵖ` is
quasi-projective but not projective. -/
theorem exists_isQuasiProjective_not_isProjective :
    ∃ (S : Type) (_ : Monoid S) (A : Type) (_ : MulAction Sᵐᵒᵖ A),
      Nonempty A ∧ IsQuasiProjective Sᵐᵒᵖ A ∧ ¬ IsProjective Sᵐᵒᵖ A := by
  let _ : MulAction (Multiplicative ℕ)ᵐᵒᵖ Unit :=
    { smul := fun _ _ ↦ (), one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨Multiplicative ℕ, inferInstance, Unit, inferInstance, ⟨()⟩, ⟨fun B _ g hg f ↦ ?_⟩, ?_⟩
  · refine ⟨1, MulActionHom.ext fun u ↦ ?_⟩
    obtain ⟨u', hu'⟩ := hg (f u)
    have hu_eq : u' = u := Subsingleton.elim u' u
    subst hu_eq
    simpa [MulActionEnd.one_apply] using hu'
  · intro _
    obtain ⟨ι, _, _⟩ := IsProjective.isRetract_freeAct (S := (Multiplicative ℕ)ᵐᵒᵖ) (A := Unit)
    let a₀ := ι ()
    have hsmul : MulOpposite.op (Multiplicative.ofAdd 1) • a₀ = a₀ := by
      have hunit : MulOpposite.op (Multiplicative.ofAdd 1) • () = () := rfl
      rw [← ι.map_smul, hunit]
    have hsc : a₀.scalar = MulOpposite.op (Multiplicative.ofAdd 1) * a₀.scalar := by
      have h1 : (MulOpposite.op (Multiplicative.ofAdd 1) • a₀).scalar =
          MulOpposite.op (Multiplicative.ofAdd 1) * a₀.scalar := rfl
      rw [hsmul] at h1
      exact h1
    have hnat : Multiplicative.toAdd (MulOpposite.unop a₀.scalar) =
        Multiplicative.toAdd (MulOpposite.unop a₀.scalar) + 1 := by
      simpa [add_comm] using
        congrArg (fun x : (Multiplicative ℕ)ᵐᵒᵖ ↦ Multiplicative.toAdd x.unop) hsc
    omega

/-- Separating witness: `Bool` equipped with the right-zero action of `RightZeroBoolMonoid` is
nontrivial and quasi-injective, yet not injective (even along embeddings of nonempty acts). -/
theorem exists_isQuasiInjective_not_isInjective :
    ∃ (S : Type) (_ : Monoid S) (A : Type) (_ : MulAction Sᵐᵒᵖ A),
      Nontrivial A ∧ IsQuasiInjective Sᵐᵒᵖ A ∧ ¬ IsInjective Sᵐᵒᵖ A := by
  refine ⟨RightZeroBoolMonoid, inferInstance, Bool, inferInstance, inferInstance, ⟨?_⟩, ?_⟩
  · intro B _ g hg f
    refine ⟨1, MulActionHom.ext fun b ↦ ?_⟩
    simp only [MulActionHom.comp_apply, MulActionEnd.coe_toMulActionHom, MulActionEnd.one_apply]
    have h1 : g b = g (MulOpposite.op (RightZeroBoolMonoid.rz (g b)) • b) := by
      rw [g.map_smul, rzBoolAct_rz]
    have h2 : b = MulOpposite.op (RightZeroBoolMonoid.rz (g b)) • b := hg h1
    calc g b = MulOpposite.op (RightZeroBoolMonoid.rz (g b)) • f b :=
          (rzBoolAct_rz (f b) (g b)).symm
      _ = f (MulOpposite.op (RightZeroBoolMonoid.rz (g b)) • b) := (f.map_smul _ _).symm
      _ = f b := congrArg f h2.symm
  · intro _
    let _ : MulAction RightZeroBoolMonoidᵐᵒᵖ Unit :=
      { smul := fun _ _ ↦ (), one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let ι : Bool →[RightZeroBoolMonoidᵐᵒᵖ] (Bool ⊕ Unit) :=
      MulActionHom.inl RightZeroBoolMonoidᵐᵒᵖ Bool Unit
    let f : Bool →[RightZeroBoolMonoidᵐᵒᵖ] Bool := MulActionHom.id RightZeroBoolMonoidᵐᵒᵖ
    obtain ⟨r, _⟩ := IsInjective.extension ι Sum.inl_injective f
    have hfalse : r (Sum.inr ()) = false := by
      have hsm : MulOpposite.op (RightZeroBoolMonoid.rz false) • (Sum.inr () : Bool ⊕ Unit) =
          Sum.inr () := rfl
      have h1 := r.map_smul (MulOpposite.op (RightZeroBoolMonoid.rz false)) (Sum.inr ())
      rw [hsm] at h1
      exact h1.trans (rzBoolAct_rz (r (Sum.inr ())) false)
    have htrue : r (Sum.inr ()) = true := by
      have hsm : MulOpposite.op (RightZeroBoolMonoid.rz true) • (Sum.inr () : Bool ⊕ Unit) =
          Sum.inr () := rfl
      have h1 := r.map_smul (MulOpposite.op (RightZeroBoolMonoid.rz true)) (Sum.inr ())
      rw [hsm] at h1
      exact h1.trans (rzBoolAct_rz (r (Sum.inr ())) true)
    cases hfalse.symm.trans htrue

end Witnesses

end MulAction
