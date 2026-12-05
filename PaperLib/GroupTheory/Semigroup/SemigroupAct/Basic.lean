module

public import PaperLib.GroupTheory.Semigroup.ReesQuotient

/-!
# Semigroup Acts, Endomorphism Monoids, Local Units, and Strict Local Isomorphisms

Foundations for actions of arbitrary semigroups: regular actions
`PaperLib.Semigroup.toSemigroupAction` and `PaperLib.Semigroup.toOppositeSemigroupAction`;
unitary and biunitary acts (`PaperLib.Semigroup.IsLeftUnitary`,
`PaperLib.Semigroup.IsRightUnitary`, `PaperLib.Semigroup.IsBiunitary`); endomorphism monoids
`PaperLib.Semigroup.LeftActEnd` and `PaperLib.Semigroup.RightActEnd`; the local-unit and
factorizability hierarchy (`PaperLib.Semigroup.HasLocalUnits`,
`PaperLib.Semigroup.HasWeakLocalUnits`, `PaperLib.Semigroup.HasCommonWeakLocalUnits`,
`PaperLib.Semigroup.IsFactorizable`); almost injective morphisms, strict local isomorphisms, and
lifting (`PaperLib.Semigroup.IsAlmostInjective`, `PaperLib.Semigroup.IsStrictLocalIso`,
`PaperLib.Semigroup.IdempotentsLiftAlong`, `PaperLib.Semigroup.RegularElemsLiftAlong`,
Lawson–Márki Lemma 3.1); and `[Nontrivial]` separation witnesses.

## Main definitions

- `PaperLib.Semigroup.toSemigroupAction`, `PaperLib.Semigroup.toOppositeSemigroupAction`.
- `PaperLib.Semigroup.IsLeftUnitary`, `PaperLib.Semigroup.IsRightUnitary`,
  `PaperLib.Semigroup.IsBiunitary`.
- `PaperLib.Semigroup.LeftActEnd`, `PaperLib.Semigroup.RightActEnd`.
- `PaperLib.Semigroup.HasLocalUnits`, `PaperLib.Semigroup.HasWeakLocalUnits`,
  `PaperLib.Semigroup.HasCommonWeakLocalUnits`, `PaperLib.Semigroup.IsFactorizable`.
- `PaperLib.Semigroup.IsAlmostInjective`, `PaperLib.Semigroup.IsStrictLocalIso`,
  `PaperLib.Semigroup.IdempotentsLiftAlong`, `PaperLib.Semigroup.RegularElemsLiftAlong`.

## Main results

- `PaperLib.Semigroup.IsLeftUnitary.of_surjective`,
  `PaperLib.Semigroup.IsRightUnitary.of_surjective`,
  `PaperLib.Semigroup.IsBiunitary.of_surjective`.
- `PaperLib.Semigroup.HasLocalUnits.hasWeakLocalUnits`,
  `PaperLib.Semigroup.HasCommonWeakLocalUnits.hasWeakLocalUnits`,
  `PaperLib.Semigroup.HasWeakLocalUnits.isFactorizable`, `PaperLib.Semigroup.IsBand.hasLocalUnits`,
  `PaperLib.Monoid.hasLocalUnits`, `PaperLib.Monoid.hasCommonWeakLocalUnits`,
  `PaperLib.Semigroup.IsFactorizable.isLeftUnitary_self`,
  `PaperLib.Semigroup.IsFactorizable.isRightUnitary_self`,
  `PaperLib.Semigroup.IsFactorizable.isBiunitary_self`.
- `PaperLib.Semigroup.isAlmostInjective_tfae_of_hasCommonWeakLocalUnits`,
  `PaperLib.Semigroup.isAlmostInjective_iff_injOn_rightMul_of_hasCommonWeakLocalUnits`,
  `PaperLib.Semigroup.isAlmostInjective_iff_injOn_leftMul_of_hasCommonWeakLocalUnits`,
  `PaperLib.Semigroup.IsStrictLocalIso.regularElemsLiftAlong`,
  `PaperLib.Semigroup.IsStrictLocalIso.idempotentsLiftAlong_of_hasWeakLocalUnits`,
  `PaperLib.Semigroup.IsStrictLocalIso.regularElemsLiftAlong_of_hasWeakLocalUnits`,
  `PaperLib.MulEquiv.isStrictLocalIso`, `PaperLib.MulEquiv.idempotentsLiftAlong`,
  `PaperLib.MulEquiv.regularElemsLiftAlong`.
- `PaperLib.Semigroup.IsRightZeroSemigroup.hasLocalUnits`,
  `PaperLib.Semigroup.IsRightZeroSemigroup.not_hasCommonWeakLocalUnits`,
  `PaperLib.Semigroup.IsRectangularBand.hasLocalUnits`,
  `PaperLib.Semigroup.not_hasCommonWeakLocalUnits_leftZeroBool_prod_rightZeroBool`,
  `PaperLib.Semigroup.not_isFactorizable_finMonogenic_two_one`.

## References

- M. Kilp, U. Knauer, and A. V. Mikhalev, *Monoids, Acts and Categories*, de Gruyter Expositions
  in Mathematics **29**, Walter de Gruyter, 2000, `doi:10.1515/9783110812909`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  ISBN `0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.
- S. Talwar, *Morita equivalence for semigroups*, J. Aust. Math. Soc. Ser. A **59** (1995),
  81–111, `doi:10.1017/s1446788700038489`.
- V. Laan and L. Márki, *Strong Morita equivalence of semigroups with local units*,
  J. Pure Appl. Algebra **215** (2011), 2538–2546, `doi:10.1016/j.jpaa.2011.02.017`.

## Tags

semigroup act, unitary act, local units, factorizable semigroup, strict local isomorphism
-/

public section

namespace PaperLib

open _root_.Semigroup
open scoped RightActions

namespace Semigroup

/-! ### 1. Regular Semigroup Actions -/

section RegularActions
/-- Regular left semigroup action of $S$ on itself by left multiplication $s \bullet a = s a$. -/
scoped instance (priority := 900) toSemigroupAction (S : Type*) [Semigroup S] :
    SemigroupAction S S where
  smul := (· * ·)
  mul_smul := mul_assoc

/-- Regular right semigroup action of $S$ on itself by right multiplication
$b \mathrel{<\!\!\bullet} s = b s$. -/
scoped instance (priority := 900) toOppositeSemigroupAction (S : Type*) [Semigroup S] :
    SemigroupAction Sᵐᵒᵖ S where
  smul a b := b * a.unop
  mul_smul _ _ _ := (mul_assoc _ _ _).symm

example (M : Type*) [Monoid M] : toSemigroupAction M = (Monoid.toMulAction M).toSemigroupAction :=
  by with_reducible_and_instances rfl

example (M : Type*) [Monoid M] :
    toOppositeSemigroupAction M = (Monoid.toOppositeMulAction (α := M)).toSemigroupAction :=
  by with_reducible_and_instances rfl
end RegularActions

/-! ### 2. Unitary and Biunitary Semigroup Acts -/

section UnitaryActs
/-- A left $S$-act $A$ is *left unitary* if every $a \in A$ factors as $a = s \bullet a'$. -/
structure IsLeftUnitary (S A : Type*) [Semigroup S] [SMul S A] : Prop where
  /-- Every element $a \in A$ admits $s \in S$ and $a' \in A$ with $s \bullet a' = a$. -/
  exists_smul : ∀ a : A, ∃ s : S, ∃ a' : A, s • a' = a

/-- Elementwise characterization of `PaperLib.Semigroup.IsLeftUnitary`. -/
@[grind =] theorem isLeftUnitary_iff {S A : Type*} [Semigroup S] [SMul S A] :
    IsLeftUnitary S A ↔ ∀ a : A, ∃ s : S, ∃ a' : A, s • a' = a :=
  ⟨fun h ↦ h.exists_smul, fun h ↦ ⟨h⟩⟩

/-- A right $S$-act $A$ is *right unitary* if every $a \in A$ factors as
$a = a' \mathrel{<\!\!\bullet} s$. -/
structure IsRightUnitary (S A : Type*) [Semigroup S] [SMul Sᵐᵒᵖ A] : Prop where
  /-- Every element $a \in A$ admits $a' \in A$ and $s \in S$ with
  $a' \mathrel{<\!\!\bullet} s = a$. -/
  exists_op_smul : ∀ a : A, ∃ a' : A, ∃ s : S, a' <• s = a

/-- Elementwise characterization of `PaperLib.Semigroup.IsRightUnitary`. -/
@[grind =] theorem isRightUnitary_iff {S A : Type*} [Semigroup S] [SMul Sᵐᵒᵖ A] :
    IsRightUnitary S A ↔ ∀ a : A, ∃ a' : A, ∃ s : S, a' <• s = a :=
  ⟨fun h ↦ h.exists_op_smul, fun h ↦ ⟨h⟩⟩

/-- Right unitarity of an $S$-act $A$ equals left unitarity of $A$ as an $S^{\mathrm{op}}$-act. -/
theorem isRightUnitary_iff_isLeftUnitary_op {S A : Type*} [Semigroup S] [SMul Sᵐᵒᵖ A] :
    IsRightUnitary S A ↔ IsLeftUnitary Sᵐᵒᵖ A :=
  ⟨fun h ↦ ⟨fun a ↦ let ⟨a', s, hs⟩ := h.exists_op_smul a; ⟨MulOpposite.op s, a', hs⟩⟩,
   fun h ↦ ⟨fun a ↦ let ⟨s, a', hs⟩ := h.exists_smul a
     ⟨a', s.unop, by simpa only [MulOpposite.op_unop] using hs⟩⟩⟩

/-- An $(S, T)$-biact $A$ is *biunitary* if it is both left $S$-unitary and right $T$-unitary. -/
@[expose]
def IsBiunitary (S T A : Type*) [Semigroup S] [Semigroup T] [SMul S A] [SMul Tᵐᵒᵖ A] : Prop :=
  IsLeftUnitary S A ∧ IsRightUnitary T A

lemma isBiunitary_def (S T A : Type*) [Semigroup S] [Semigroup T] [SMul S A] [SMul Tᵐᵒᵖ A] :
    IsBiunitary S T A = (IsLeftUnitary S A ∧ IsRightUnitary T A) := rfl

/-- Characterization of `PaperLib.Semigroup.IsBiunitary` as left and right unitarity. -/
@[grind =] theorem isBiunitary_iff {S T A : Type*} [Semigroup S] [Semigroup T]
    [SMul S A] [SMul Tᵐᵒᵖ A] :
    IsBiunitary S T A ↔ IsLeftUnitary S A ∧ IsRightUnitary T A := Iff.rfl

/-- A biunitary $(S, T)$-biact is left $S$-unitary. -/
theorem IsBiunitary.isLeftUnitary {S T A : Type*} [Semigroup S] [Semigroup T]
    [SMul S A] [SMul Tᵐᵒᵖ A] (h : IsBiunitary S T A) : IsLeftUnitary S A := h.1

/-- A biunitary $(S, T)$-biact is right $T$-unitary. -/
theorem IsBiunitary.isRightUnitary {S T A : Type*} [Semigroup S] [Semigroup T]
    [SMul S A] [SMul Tᵐᵒᵖ A] (h : IsBiunitary S T A) : IsRightUnitary T A := h.2

/-- Every monoid action `MulAction M A` is left unitary. -/
theorem isLeftUnitary_of_mulAction (M A : Type*) [Monoid M] [MulAction M A] : IsLeftUnitary M A :=
  ⟨fun a ↦ ⟨1, a, one_smul M a⟩⟩

/-- Every right monoid action `MulAction Mᵐᵒᵖ A` is right unitary. -/
theorem isRightUnitary_of_mulAction (M A : Type*) [Monoid M] [MulAction Mᵐᵒᵖ A] :
    IsRightUnitary M A :=
  isRightUnitary_iff_isLeftUnitary_op.mpr (isLeftUnitary_of_mulAction Mᵐᵒᵖ A)

/-- Every biact by monoids is biunitary. -/
theorem isBiunitary_of_mulAction (M N A : Type*) [Monoid M] [Monoid N]
    [MulAction M A] [MulAction Nᵐᵒᵖ A] : IsBiunitary M N A :=
  ⟨isLeftUnitary_of_mulAction M A, isRightUnitary_of_mulAction N A⟩

/-- Left unitarity pushes forward along surjective equivariant maps. -/
theorem IsLeftUnitary.of_surjective {S T A B F : Type*} [Semigroup S] [Semigroup T]
    [SMul S A] [SMul T B] {φ : S → T} [FunLike F A B] [MulActionSemiHomClass F φ A B]
    (hA : IsLeftUnitary S A) (f : F) (hf : Function.Surjective f) : IsLeftUnitary T B :=
  ⟨fun b ↦ by
    obtain ⟨a, rfl⟩ := hf b; obtain ⟨s, a', ha'⟩ := hA.exists_smul a
    exact ⟨φ s, f a', by rw [← map_smulₛₗ f s a', ha']⟩⟩

/-- Right unitarity pushes forward along surjective equivariant maps. -/
theorem IsRightUnitary.of_surjective {S T A B F : Type*} [Semigroup S] [Semigroup T]
    [SMul Sᵐᵒᵖ A] [SMul Tᵐᵒᵖ B] {ψ : Sᵐᵒᵖ → Tᵐᵒᵖ} [FunLike F A B]
    [MulActionSemiHomClass F ψ A B] (hA : IsRightUnitary S A) (f : F)
    (hf : Function.Surjective f) : IsRightUnitary T B :=
  isRightUnitary_iff_isLeftUnitary_op.mpr
    ((isRightUnitary_iff_isLeftUnitary_op.mp hA).of_surjective f hf)

/-- Biunitarity pushes forward along surjective bi-equivariant maps. -/
theorem IsBiunitary.of_surjective {S₁ S₂ T₁ T₂ A B : Type*} [Semigroup S₁] [Semigroup S₂]
    [Semigroup T₁] [Semigroup T₂] [SMul S₁ A] [SMul S₂ B] [SMul T₁ᵐᵒᵖ A] [SMul T₂ᵐᵒᵖ B]
    (hA : IsBiunitary S₁ T₁ A) {φ : S₁ → S₂} {ψ : T₁ → T₂} (f : A → B)
    (hf : Function.Surjective f) (hL : ∀ (s : S₁) (a : A), f (s • a) = φ s • f a)
    (hR : ∀ (a : A) (t : T₁), f (a <• t) = f a <• ψ t) : IsBiunitary S₂ T₂ B := by
  let fL : A →ₑ[φ] B := ⟨f, hL⟩
  let fR : A →ₑ[MulOpposite.op ∘ ψ ∘ MulOpposite.unop] B :=
    ⟨f, fun t a ↦ MulOpposite.rec' (fun t₀ ↦ hR a t₀) t⟩
  exact ⟨hA.isLeftUnitary.of_surjective fL hf, hA.isRightUnitary.of_surjective fR hf⟩
end UnitaryActs
end Semigroup

namespace Equiv
open Semigroup
open scoped RightActions
/-- Equivariant bijections preserve and reflect left unitarity. -/
theorem isLeftUnitary_iff {S A B : Type*} [Semigroup S] [SMul S A] [SMul S B] (e : A ≃ B)
    (he : ∀ (s : S) (a : A), e (s • a) = s • e a) : IsLeftUnitary S A ↔ IsLeftUnitary S B := by
  let f : A →[S] B := ⟨e, he⟩
  exact ⟨fun h ↦ h.of_surjective f e.surjective,
    fun h ↦ h.of_surjective (f.inverse e.symm e.left_inv e.right_inv) e.symm.surjective⟩

/-- Equivariant bijections preserve and reflect right unitarity. -/
theorem isRightUnitary_iff {S A B : Type*} [Semigroup S] [SMul Sᵐᵒᵖ A] [SMul Sᵐᵒᵖ B] (e : A ≃ B)
    (he : ∀ (a : A) (s : S), e (a <• s) = e a <• s) : IsRightUnitary S A ↔ IsRightUnitary S B := by
  rw [isRightUnitary_iff_isLeftUnitary_op, isRightUnitary_iff_isLeftUnitary_op]
  exact isLeftUnitary_iff e (fun s a ↦ MulOpposite.rec' (fun s₀ ↦ he a s₀) s)

/-- Bi-equivariant bijections preserve and reflect biunitarity. -/
theorem isBiunitary_iff {S T A B : Type*} [Semigroup S] [Semigroup T] [SMul S A] [SMul Tᵐᵒᵖ A]
    [SMul S B] [SMul Tᵐᵒᵖ B] (e : A ≃ B) (heL : ∀ (s : S) (a : A), e (s • a) = s • e a)
    (heR : ∀ (a : A) (t : T), e (a <• t) = e a <• t) :
    IsBiunitary S T A ↔ IsBiunitary S T B :=
  and_congr (isLeftUnitary_iff e heL) (isRightUnitary_iff e heR)
end Equiv

namespace MulEquiv
open Semigroup
open scoped RightActions
/-- Compatible semigroup isomorphisms and act bijections preserve and reflect left unitarity. -/
theorem isLeftUnitary_iff {S T A B : Type*} [Semigroup S] [Semigroup T] [SMul S A] [SMul T B]
    (eS : S ≃* T) (eA : A ≃ B) (h : ∀ (s : S) (a : A), eA (s • a) = eS s • eA a) :
    IsLeftUnitary S A ↔ IsLeftUnitary T B := by
  let f : A →ₑ[eS] B := ⟨eA, h⟩
  exact ⟨fun hA ↦ hA.of_surjective f eA.surjective, fun hB ↦ hB.of_surjective
    (f.inverse' eA.symm eS.right_inv eA.left_inv eA.right_inv) eA.symm.surjective⟩

/-- Compatible semigroup isomorphisms and act bijections preserve and reflect right unitarity. -/
theorem isRightUnitary_iff {S T A B : Type*} [Semigroup S] [Semigroup T] [SMul Sᵐᵒᵖ A]
    [SMul Tᵐᵒᵖ B] (eS : S ≃* T) (eA : A ≃ B)
    (h : ∀ (a : A) (s : S), eA (a <• s) = eA a <• eS s) :
    IsRightUnitary S A ↔ IsRightUnitary T B := by
  refine ⟨fun hA ↦ ⟨fun b ↦ ?_⟩, fun hB ↦ ⟨fun a ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := eA.surjective b; obtain ⟨a', s, ha'⟩ := hA.exists_op_smul a
    exact ⟨eA a', eS s, by rw [← h, ha']⟩
  · obtain ⟨b', t, hb'⟩ := hB.exists_op_smul (eA a)
    exact ⟨eA.symm b', eS.symm t,
      eA.injective (by rw [h, eA.apply_symm_apply, eS.apply_symm_apply, hb'])⟩

/-- Compatible semigroup isomorphisms and biact bijections preserve and reflect biunitarity. -/
theorem isBiunitary_iff {S₁ S₂ T₁ T₂ A B : Type*} [Semigroup S₁] [Semigroup S₂]
    [Semigroup T₁] [Semigroup T₂] [SMul S₁ A] [SMul S₂ B] [SMul T₁ᵐᵒᵖ A] [SMul T₂ᵐᵒᵖ B]
    (eS : S₁ ≃* S₂) (eT : T₁ ≃* T₂) (eA : A ≃ B)
    (hL : ∀ (s : S₁) (a : A), eA (s • a) = eS s • eA a)
    (hR : ∀ (a : A) (t : T₁), eA (a <• t) = eA a <• eT t) :
    IsBiunitary S₁ T₁ A ↔ IsBiunitary S₂ T₂ B :=
  and_congr (isLeftUnitary_iff eS eA hL) (isRightUnitary_iff eT eA hR)
end MulEquiv

namespace Semigroup

/-! ### 3. Endomorphism Monoids of Semigroup Acts -/

section ActEndomorphisms
/-- Endomorphism monoid $\mathrm{End}_S(A)$ of a left $S$-act $A$, with opposite multiplication
$(f \cdot g)(a) = g(f(a))$ so that $A$ naturally becomes an $(S, \mathrm{End}_S(A))$-biact. -/
@[ext] structure LeftActEnd (S A : Type*) [SMul S A] where
  /-- The underlying left $S$-equivariant self-map $A \to[S] A$. -/
  toHom : A →[S] A
namespace LeftActEnd
variable {S A : Type*} [SMul S A]
/-- `FunLike` instance on `PaperLib.Semigroup.LeftActEnd S A`. -/
instance instFunLike : FunLike (LeftActEnd S A) A A where
  coe f := f.toHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `MulActionHomClass` instance on `PaperLib.Semigroup.LeftActEnd S A`. -/
instance instMulActionHomClass : MulActionHomClass (LeftActEnd S A) S A A where
  map_smulₛₗ f := f.toHom.map_smul'

/-- Pointwise extensionality for `PaperLib.Semigroup.LeftActEnd S A`. -/
@[ext] theorem ext_apply {f g : LeftActEnd S A} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Monoid on `PaperLib.Semigroup.LeftActEnd S A` with opposite composition `(f * g) a = g (f a)`.
-/
instance instMonoid : Monoid (LeftActEnd S A) :=
  { mul := fun f g ↦ ⟨g.toHom.comp f.toHom⟩, mul_assoc := fun _ _ _ ↦ rfl,
    one := ⟨MulActionHom.id S⟩, one_mul := fun _ ↦ rfl, mul_one := fun _ ↦ rfl }

/-- Default inhabitant `1` in `PaperLib.Semigroup.LeftActEnd S A`. -/
instance instInhabited : Inhabited (LeftActEnd S A) := ⟨1⟩

@[simp, grind =] theorem coe_mul (f g : LeftActEnd S A) : ⇑(f * g) = ⇑g ∘ ⇑f := rfl

@[simp, grind =] theorem coe_one : ⇑(1 : LeftActEnd S A) = id := rfl

@[simp, grind =] theorem mul_apply (f g : LeftActEnd S A) (a : A) : (f * g) a = g (f a) := rfl

@[simp, grind =] theorem one_apply (a : A) : (1 : LeftActEnd S A) a = a := rfl

@[simp, grind =] theorem mk_apply (h : A →[S] A) (a : A) : (⟨h⟩ : LeftActEnd S A) a = h a := rfl
end LeftActEnd

/-- Endomorphism monoid $\mathrm{End}_S(B)$ of a right $S$-act $B$, with standard composition
$(f \cdot g)(b) = f(g(b))$ so that $B$ naturally becomes an $(\mathrm{End}_S(B), S)$-biact. -/
@[ext] structure RightActEnd (S B : Type*) [SMul Sᵐᵒᵖ B] where
  /-- The underlying right $S$-equivariant self-map $B \to[S^{\mathrm{op}}] B$. -/
  toHom : B →[Sᵐᵒᵖ] B
namespace RightActEnd
variable {S B : Type*} [SMul Sᵐᵒᵖ B]
/-- `FunLike` instance on `PaperLib.Semigroup.RightActEnd S B`. -/
instance instFunLike : FunLike (RightActEnd S B) B B where
  coe f := f.toHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `MulActionHomClass` instance on `PaperLib.Semigroup.RightActEnd S B`. -/
instance instMulActionHomClass : MulActionHomClass (RightActEnd S B) Sᵐᵒᵖ B B where
  map_smulₛₗ f := f.toHom.map_smul'

/-- Pointwise extensionality for `PaperLib.Semigroup.RightActEnd S B`. -/
@[ext] theorem ext_apply {f g : RightActEnd S B} (h : ∀ b : B, f b = g b) : f = g :=
  DFunLike.ext f g h

/-- Monoid on `PaperLib.Semigroup.RightActEnd S B` with composition `(f * g) b = f (g b)`. -/
instance instMonoid : Monoid (RightActEnd S B) :=
  { mul := fun f g ↦ ⟨f.toHom.comp g.toHom⟩, mul_assoc := fun _ _ _ ↦ rfl,
    one := ⟨MulActionHom.id Sᵐᵒᵖ⟩, one_mul := fun _ ↦ rfl, mul_one := fun _ ↦ rfl }

/-- Default inhabitant `1` in `PaperLib.Semigroup.RightActEnd S B`. -/
instance instInhabited : Inhabited (RightActEnd S B) := ⟨1⟩

@[simp, grind =] theorem coe_mul (f g : RightActEnd S B) : ⇑(f * g) = ⇑f ∘ ⇑g := rfl

@[simp, grind =] theorem coe_one : ⇑(1 : RightActEnd S B) = id := rfl

@[simp, grind =] theorem mul_apply (f g : RightActEnd S B) (b : B) : (f * g) b = f (g b) := rfl

@[simp, grind =] theorem one_apply (b : B) : (1 : RightActEnd S B) b = b := rfl

@[simp, grind =] theorem mk_apply (h : B →[Sᵐᵒᵖ] B) (b : B) :
    (⟨h⟩ : RightActEnd S B) b = h b := rfl
end RightActEnd
end ActEndomorphisms

/-! ### 4. Local Units, Weak Local Units, and Factorizability -/

section LocalUnitsDefs
/-- A semigroup $S$ *has local units* if every $s \in S$ admits idempotents $e, f \in E(S)$ with
$f s = s$ and $s e = s$. -/
@[expose] def HasLocalUnits (S : Type*) [Semigroup S] : Prop :=
  ∀ s : S, ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ f * s = s ∧ s * e = s

lemma hasLocalUnits_def (S : Type*) [Semigroup S] : HasLocalUnits S =
    ∀ s : S, ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ f * s = s ∧ s * e = s := rfl

/-- Elementwise characterization of `PaperLib.Semigroup.HasLocalUnits`. -/
@[grind =] theorem hasLocalUnits_iff {S : Type*} [Semigroup S] : HasLocalUnits S ↔
    ∀ s : S, ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧ f * s = s ∧ s * e = s := Iff.rfl

/-- A semigroup $S$ *has weak local units* if every $s \in S$ admits $u, v \in S$ with
$u s = s$ and $s v = s$. -/
@[expose] def HasWeakLocalUnits (S : Type*) [Semigroup S] : Prop :=
  ∀ s : S, ∃ u v : S, u * s = s ∧ s * v = s

lemma hasWeakLocalUnits_def (S : Type*) [Semigroup S] :
    HasWeakLocalUnits S = ∀ s : S, ∃ u v : S, u * s = s ∧ s * v = s := rfl

/-- Elementwise characterization of `PaperLib.Semigroup.HasWeakLocalUnits`. -/
@[grind =] theorem hasWeakLocalUnits_iff {S : Type*} [Semigroup S] :
    HasWeakLocalUnits S ↔ ∀ s : S, ∃ u v : S, u * s = s ∧ s * v = s := Iff.rfl

/-- A semigroup $S$ *has common weak local units* if every pair $s, s' \in S$ admits common
$u, v \in S$ with $u s = s$, $u s' = s'$, $s v = s$, and $s' v = s'$. -/
@[expose] def HasCommonWeakLocalUnits (S : Type*) [Semigroup S] : Prop :=
  ∀ s s' : S, ∃ u v : S, u * s = s ∧ u * s' = s' ∧ s * v = s ∧ s' * v = s'

lemma hasCommonWeakLocalUnits_def (S : Type*) [Semigroup S] : HasCommonWeakLocalUnits S =
    ∀ s s' : S, ∃ u v : S, u * s = s ∧ u * s' = s' ∧ s * v = s ∧ s' * v = s' := rfl

/-- Elementwise characterization of `PaperLib.Semigroup.HasCommonWeakLocalUnits`. -/
@[grind =] theorem hasCommonWeakLocalUnits_iff {S : Type*} [Semigroup S] :
    HasCommonWeakLocalUnits S ↔
      ∀ s s' : S, ∃ u v : S, u * s = s ∧ u * s' = s' ∧ s * v = s ∧ s' * v = s' := Iff.rfl

/-- A semigroup $S$ is *factorizable* ($S^2 = S$) if every $s \in S$ factors as $s = s_1 s_2$. -/
@[expose] def IsFactorizable (S : Type*) [Semigroup S] : Prop :=
  ∀ s : S, ∃ s₁ s₂ : S, s = s₁ * s₂

lemma isFactorizable_def (S : Type*) [Semigroup S] :
    IsFactorizable S = ∀ s : S, ∃ s₁ s₂ : S, s = s₁ * s₂ := rfl

/-- Elementwise characterization of `PaperLib.Semigroup.IsFactorizable`. -/
@[grind =] theorem isFactorizable_iff {S : Type*} [Semigroup S] :
    IsFactorizable S ↔ ∀ s : S, ∃ s₁ s₂ : S, s = s₁ * s₂ := Iff.rfl

/-- Self-left-unitarity coincides with factorizability. -/
theorem isLeftUnitary_self_iff_isFactorizable (S : Type*) [Semigroup S] :
    IsLeftUnitary S S ↔ IsFactorizable S :=
  ⟨fun h s ↦ let ⟨s₁, s₂, hs⟩ := h.exists_smul s; ⟨s₁, s₂, hs.symm⟩,
   fun h ↦ ⟨fun s ↦ let ⟨s₁, s₂, hs⟩ := h s; ⟨s₁, s₂, hs.symm⟩⟩⟩

/-- Self-right-unitarity coincides with factorizability. -/
theorem isRightUnitary_self_iff_isFactorizable (S : Type*) [Semigroup S] :
    IsRightUnitary S S ↔ IsFactorizable S :=
  ⟨fun h s ↦ let ⟨s₁, s₂, hs⟩ := h.exists_op_smul s; ⟨s₁, s₂, hs.symm⟩,
   fun h ↦ ⟨fun s ↦ let ⟨s₁, s₂, hs⟩ := h s; ⟨s₁, s₂, hs.symm⟩⟩⟩

/-- Self-biunitarity coincides with factorizability. -/
theorem isBiunitary_self_iff_isFactorizable (S : Type*) [Semigroup S] :
    IsBiunitary S S S ↔ IsFactorizable S := by
  rw [isBiunitary_iff, isLeftUnitary_self_iff_isFactorizable,
    isRightUnitary_self_iff_isFactorizable, and_self]
end LocalUnitsDefs

section LocalUnitsSingle
variable {S : Type*} [Semigroup S]
/-- A semigroup $S$ is factorizable iff every element of $S$ is decomposable. -/
theorem isFactorizable_iff_forall_isDecomposable :
    IsFactorizable S ↔ ∀ s : S, IsDecomposable s :=
  forall_congr' fun _ ↦ ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- Every semigroup with local units has weak local units. -/
theorem HasLocalUnits.hasWeakLocalUnits (hS : HasLocalUnits S) : HasWeakLocalUnits S :=
  fun s ↦ let ⟨e, f, _, _, hfs, hse⟩ := hS s; ⟨f, e, hfs, hse⟩

/-- Every semigroup with common weak local units has weak local units. -/
theorem HasCommonWeakLocalUnits.hasWeakLocalUnits (hS : HasCommonWeakLocalUnits S) :
    HasWeakLocalUnits S := fun s ↦ let ⟨u, v, hus, _, hsv, _⟩ := hS s s; ⟨u, v, hus, hsv⟩

/-- Every semigroup with weak local units is factorizable. -/
theorem HasWeakLocalUnits.isFactorizable (hS : HasWeakLocalUnits S) : IsFactorizable S :=
  fun s ↦ let ⟨u, _, hus, _⟩ := hS s; ⟨u, s, hus.symm⟩

/-- Every band has local units (with $e = f = s$). -/
theorem IsBand.hasLocalUnits (hS : IsBand S) : HasLocalUnits S :=
  fun s ↦ ⟨s, s, hS s, hS s, hS s, hS s⟩

/-- Every right-zero semigroup has local units. -/
theorem IsRightZeroSemigroup.hasLocalUnits (hS : IsRightZeroSemigroup S) : HasLocalUnits S :=
  IsBand.hasLocalUnits hS.isRectangularBand.isBand

/-- Every rectangular band has local units. -/
theorem IsRectangularBand.hasLocalUnits (hS : IsRectangularBand S) : HasLocalUnits S :=
  IsBand.hasLocalUnits hS.isBand

/-- Every factorizable semigroup is left unitary as a regular left act over itself. -/
theorem IsFactorizable.isLeftUnitary_self (hS : IsFactorizable S) : IsLeftUnitary S S :=
  (isLeftUnitary_self_iff_isFactorizable S).mpr hS

/-- Every factorizable semigroup is right unitary as a regular right act over itself. -/
theorem IsFactorizable.isRightUnitary_self (hS : IsFactorizable S) : IsRightUnitary S S :=
  (isRightUnitary_self_iff_isFactorizable S).mpr hS

/-- Every factorizable semigroup is biunitary as a regular biact over itself. -/
theorem IsFactorizable.isBiunitary_self (hS : IsFactorizable S) : IsBiunitary S S S :=
  (isBiunitary_self_iff_isFactorizable S).mpr hS

/-- Passing to `MulOpposite` preserves factorizability. -/
theorem isFactorizable_op_iff : IsFactorizable Sᵐᵒᵖ ↔ IsFactorizable S :=
  ⟨fun h s ↦ let ⟨a, b, hab⟩ := h (.op s); ⟨b.unop, a.unop, congrArg MulOpposite.unop hab⟩,
   fun h s ↦ let ⟨s₁, s₂, hs⟩ := h s.unop; ⟨.op s₂, .op s₁, congrArg MulOpposite.op hs⟩⟩

/-- Passing to `MulOpposite` preserves weak local units. -/
theorem hasWeakLocalUnits_op_iff : HasWeakLocalUnits Sᵐᵒᵖ ↔ HasWeakLocalUnits S :=
  ⟨fun h s ↦ let ⟨u, v, hus, hsv⟩ := h (.op s)
     ⟨v.unop, u.unop, congrArg MulOpposite.unop hsv, congrArg MulOpposite.unop hus⟩,
   fun h s ↦ let ⟨u, v, hus, hsv⟩ := h s.unop
     ⟨.op v, .op u, congrArg MulOpposite.op hsv, congrArg MulOpposite.op hus⟩⟩

/-- Passing to `MulOpposite` preserves local units. -/
theorem hasLocalUnits_op_iff : HasLocalUnits Sᵐᵒᵖ ↔ HasLocalUnits S :=
  ⟨fun h s ↦ let ⟨e, f, he, hf, hfs, hse⟩ := h (.op s)
     ⟨f.unop, e.unop, congrArg MulOpposite.unop hf.eq, congrArg MulOpposite.unop he.eq,
       congrArg MulOpposite.unop hse, congrArg MulOpposite.unop hfs⟩,
   fun h s ↦ let ⟨e, f, he, hf, hfs, hse⟩ := h s.unop
     ⟨.op f, .op e, congrArg MulOpposite.op hf.eq, congrArg MulOpposite.op he.eq,
       congrArg MulOpposite.op hse, congrArg MulOpposite.op hfs⟩⟩

/-- Passing to `MulOpposite` preserves common weak local units. -/
theorem hasCommonWeakLocalUnits_op_iff :
    HasCommonWeakLocalUnits Sᵐᵒᵖ ↔ HasCommonWeakLocalUnits S :=
  ⟨fun h s s' ↦ let ⟨u, v, hus, hus', hsv, hs'v⟩ := h (.op s) (.op s')
     ⟨v.unop, u.unop, congrArg MulOpposite.unop hsv, congrArg MulOpposite.unop hs'v,
       congrArg MulOpposite.unop hus, congrArg MulOpposite.unop hus'⟩,
   fun h s s' ↦ let ⟨u, v, hus, hus', hsv, hs'v⟩ := h s.unop s'.unop
     ⟨.op v, .op u, congrArg MulOpposite.op hsv, congrArg MulOpposite.op hs'v,
       congrArg MulOpposite.op hus, congrArg MulOpposite.op hus'⟩⟩
end LocalUnitsSingle

section LocalUnitsSurjective
variable {S T F : Type*} [Semigroup S] [Semigroup T] [FunLike F S T] [MulHomClass F S T]
/-- Factorizability pushes forward along surjective multiplicative homomorphisms. -/
theorem IsFactorizable.of_surjective (hS : IsFactorizable S) (f : F)
    (hf : Function.Surjective f) : IsFactorizable T := fun t ↦
  let ⟨s, hs⟩ := hf t; let ⟨s₁, s₂, h⟩ := hS s; ⟨f s₁, f s₂, by rw [← hs, ← map_mul, h]⟩

/-- Weak local units push forward along surjective multiplicative homomorphisms. -/
theorem HasWeakLocalUnits.of_surjective (hS : HasWeakLocalUnits S) (f : F)
    (hf : Function.Surjective f) : HasWeakLocalUnits T := fun t ↦
  let ⟨s, hs⟩ := hf t; let ⟨u, v, hus, hsv⟩ := hS s
  ⟨f u, f v, by rw [← hs, ← map_mul, hus], by rw [← hs, ← map_mul, hsv]⟩

/-- Local units push forward along surjective multiplicative homomorphisms. -/
theorem HasLocalUnits.of_surjective (hS : HasLocalUnits S) (f : F)
    (hf : Function.Surjective f) : HasLocalUnits T := fun t ↦
  let ⟨s, hs⟩ := hf t; let ⟨e, g, he, hg, hgs, hse⟩ := hS s
  ⟨f e, f g, he.map f, hg.map f, by rw [← hs, ← map_mul, hgs], by rw [← hs, ← map_mul, hse]⟩

/-- Common weak local units push forward along surjective multiplicative homomorphisms. -/
theorem HasCommonWeakLocalUnits.of_surjective (hS : HasCommonWeakLocalUnits S) (f : F)
    (hf : Function.Surjective f) : HasCommonWeakLocalUnits T := fun t t' ↦
  let ⟨s, hs⟩ := hf t; let ⟨s', hs'⟩ := hf t'; let ⟨u, v, hus, hus', hsv, hs'v⟩ := hS s s'
  ⟨f u, f v, by rw [← hs, ← map_mul, hus], by rw [← hs', ← map_mul, hus'],
    by rw [← hs, ← map_mul, hsv], by rw [← hs', ← map_mul, hs'v]⟩
end LocalUnitsSurjective
end Semigroup

namespace Monoid
open Semigroup
/-- Every monoid has local units, witnessed by `1`. -/
theorem hasLocalUnits (M : Type*) [Monoid M] : HasLocalUnits M :=
  fun s ↦ ⟨1, 1, IsIdempotentElem.one, IsIdempotentElem.one, one_mul s, mul_one s⟩

/-- Every monoid has common weak local units, witnessed by `1`. -/
theorem hasCommonWeakLocalUnits (M : Type*) [Monoid M] : HasCommonWeakLocalUnits M :=
  fun s s' ↦ ⟨1, 1, one_mul s, one_mul s', mul_one s, mul_one s'⟩
end Monoid

namespace MulEquiv
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T]
/-- Multiplicative equivalences preserve and reflect `Semigroup.IsFactorizable`. -/
theorem isFactorizable_iff (e : S ≃* T) : IsFactorizable S ↔ IsFactorizable T :=
  ⟨fun h ↦ h.of_surjective e e.surjective, fun h ↦ h.of_surjective e.symm e.symm.surjective⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.HasWeakLocalUnits`. -/
theorem hasWeakLocalUnits_iff (e : S ≃* T) : HasWeakLocalUnits S ↔ HasWeakLocalUnits T :=
  ⟨fun h ↦ h.of_surjective e e.surjective, fun h ↦ h.of_surjective e.symm e.symm.surjective⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.HasLocalUnits`. -/
theorem hasLocalUnits_iff (e : S ≃* T) : HasLocalUnits S ↔ HasLocalUnits T :=
  ⟨fun h ↦ h.of_surjective e e.surjective, fun h ↦ h.of_surjective e.symm e.symm.surjective⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.HasCommonWeakLocalUnits`. -/
theorem hasCommonWeakLocalUnits_iff (e : S ≃* T) :
    HasCommonWeakLocalUnits S ↔ HasCommonWeakLocalUnits T :=
  ⟨fun h ↦ h.of_surjective e e.surjective, fun h ↦ h.of_surjective e.symm e.symm.surjective⟩

/-- Multiplicative equivalences preserve and reflect regular left self-unitarity. -/
theorem isLeftUnitary_self_iff (e : S ≃* T) : IsLeftUnitary S S ↔ IsLeftUnitary T T := by
  rw [isLeftUnitary_self_iff_isFactorizable, isLeftUnitary_self_iff_isFactorizable,
    isFactorizable_iff e]

/-- Multiplicative equivalences preserve and reflect regular right self-unitarity. -/
theorem isRightUnitary_self_iff (e : S ≃* T) : IsRightUnitary S S ↔ IsRightUnitary T T := by
  rw [isRightUnitary_self_iff_isFactorizable, isRightUnitary_self_iff_isFactorizable,
    isFactorizable_iff e]

/-- Multiplicative equivalences preserve and reflect regular self-biunitarity. -/
theorem isBiunitary_self_iff (e : S ≃* T) : IsBiunitary S S S ↔ IsBiunitary T T T := by
  rw [isBiunitary_self_iff_isFactorizable, isBiunitary_self_iff_isFactorizable,
    isFactorizable_iff e]
end MulEquiv

namespace Semigroup

/-! ### 5. Almost Injective Morphisms, Strict Local Isomorphisms, and Lifting -/

section AlmostInjectiveAndLifting
section DefsAndBasic
variable {S T : Type*} [Semigroup S] [Semigroup T]
/-- A semigroup morphism $\varphi : S \to_{\mathrm{n}*} T$ is *almost injective* if it is
injective on every subset $a S b$ where $a$ has a left weak local unit and $b$ has a right weak
local unit. -/
@[expose] def IsAlmostInjective (φ : S →ₙ* T) : Prop :=
  ∀ a b : S, (∃ x : S, x * a = a) → (∃ y : S, b * y = b) →
    Set.InjOn φ {z : S | ∃ s : S, a * s * b = z}

lemma isAlmostInjective_def (φ : S →ₙ* T) : IsAlmostInjective φ =
    ∀ a b : S, (∃ x : S, x * a = a) → (∃ y : S, b * y = b) →
      Set.InjOn φ {z : S | ∃ s : S, a * s * b = z} := rfl

/-- Elementwise characterization of `PaperLib.Semigroup.IsAlmostInjective`. -/
@[grind =] theorem isAlmostInjective_iff {φ : S →ₙ* T} : IsAlmostInjective φ ↔
    ∀ a b : S, (∃ x : S, x * a = a) → (∃ y : S, b * y = b) →
      Set.InjOn φ {z : S | ∃ s : S, a * s * b = z} := Iff.rfl

/-- Elementwise multiplicative characterization of `PaperLib.Semigroup.IsAlmostInjective`. -/
theorem isAlmostInjective_iff_mul {φ : S →ₙ* T} : IsAlmostInjective φ ↔
    ∀ a b : S, (∃ x : S, x * a = a) → (∃ y : S, b * y = b) →
      ∀ s₁ s₂ : S, φ (a * s₁ * b) = φ (a * s₂ * b) → a * s₁ * b = a * s₂ * b := by
  refine ⟨fun h a b hx hy s₁ s₂ hφ ↦ h a b hx hy ⟨s₁, rfl⟩ ⟨s₂, rfl⟩ hφ, fun h a b hx hy ↦ ?_⟩
  rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hφ; exact h a b hx hy s₁ s₂ hφ

/-- A morphism $\varphi : S \to_{\mathrm{n}*} T$ is a *strict local isomorphism* if it is almost
injective and surjective. -/
@[expose] def IsStrictLocalIso (φ : S →ₙ* T) : Prop :=
  IsAlmostInjective φ ∧ Function.Surjective φ

lemma isStrictLocalIso_def (φ : S →ₙ* T) :
    IsStrictLocalIso φ = (IsAlmostInjective φ ∧ Function.Surjective φ) := rfl

/-- Characterization of `PaperLib.Semigroup.IsStrictLocalIso`. -/
@[grind =] theorem isStrictLocalIso_iff {φ : S →ₙ* T} :
    IsStrictLocalIso φ ↔ IsAlmostInjective φ ∧ Function.Surjective φ := Iff.rfl

/-- A strict local isomorphism is almost injective. -/
theorem IsStrictLocalIso.isAlmostInjective {φ : S →ₙ* T} (h : IsStrictLocalIso φ) :
    IsAlmostInjective φ := h.1

/-- A strict local isomorphism is surjective. -/
theorem IsStrictLocalIso.surjective {φ : S →ₙ* T} (h : IsStrictLocalIso φ) :
    Function.Surjective φ := h.2

/-- Idempotents lift along $\varphi$ if every idempotent $f \in T$ is the image of an idempotent
$e \in S$. -/
@[expose] def IdempotentsLiftAlong (φ : S →ₙ* T) : Prop :=
  ∀ f : T, IsIdempotentElem f → ∃ e : S, IsIdempotentElem e ∧ φ e = f

lemma idempotentsLiftAlong_def (φ : S →ₙ* T) : IdempotentsLiftAlong φ =
    ∀ f : T, IsIdempotentElem f → ∃ e : S, IsIdempotentElem e ∧ φ e = f := rfl

/-- Elementwise characterization of `PaperLib.Semigroup.IdempotentsLiftAlong`. -/
@[grind =] theorem idempotentsLiftAlong_iff {φ : S →ₙ* T} : IdempotentsLiftAlong φ ↔
    ∀ f : T, IsIdempotentElem f → ∃ e : S, IsIdempotentElem e ∧ φ e = f := Iff.rfl

/-- Regular elements lift along $\varphi$ if every von Neumann regular $t \in T$ is the image of
a von Neumann regular $s \in S$. -/
@[expose] def RegularElemsLiftAlong (φ : S →ₙ* T) : Prop :=
  ∀ t : T, IsVonNeumannRegularElem t → ∃ s : S, IsVonNeumannRegularElem s ∧ φ s = t

lemma regularElemsLiftAlong_def (φ : S →ₙ* T) : RegularElemsLiftAlong φ =
    ∀ t : T, IsVonNeumannRegularElem t → ∃ s : S, IsVonNeumannRegularElem s ∧ φ s = t := rfl

/-- Elementwise characterization of `PaperLib.Semigroup.RegularElemsLiftAlong`. -/
@[grind =] theorem regularElemsLiftAlong_iff {φ : S →ₙ* T} : RegularElemsLiftAlong φ ↔
    ∀ t : T, IsVonNeumannRegularElem t → ∃ s : S, IsVonNeumannRegularElem s ∧ φ s = t := Iff.rfl

/-- Every injective semigroup homomorphism is almost injective. -/
theorem isAlmostInjective_of_injective {φ : S →ₙ* T} (hφ : Function.Injective φ) :
    IsAlmostInjective φ := fun _ _ _ _ ↦ hφ.injOn

/-- A morphism injective on every $a S$ (when $a$ has a left weak local unit) is almost
injective. -/
theorem isAlmostInjective_of_injOn_rightMul {φ : S →ₙ* T}
    (h : ∀ a : S, (∃ x : S, x * a = a) → Set.InjOn φ (Set.range (a * ·))) :
    IsAlmostInjective φ := by
  rintro a b hx _ _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hφ
  exact h a hx ⟨s₁ * b, (mul_assoc a s₁ b).symm⟩ ⟨s₂ * b, (mul_assoc a s₂ b).symm⟩ hφ

/-- A morphism injective on every $S b$ (when $b$ has a right weak local unit) is almost
injective. -/
theorem isAlmostInjective_of_injOn_leftMul {φ : S →ₙ* T}
    (h : ∀ b : S, (∃ y : S, b * y = b) → Set.InjOn φ (Set.range (· * b))) :
    IsAlmostInjective φ := by
  rintro a b _ hy _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hφ
  exact h b hy ⟨a * s₁, rfl⟩ ⟨a * s₂, rfl⟩ hφ

/-- Under common weak local units on $S$, an almost injective morphism out of $S$ is injective. -/
theorem IsAlmostInjective.injective_of_hasCommonWeakLocalUnits {φ : S →ₙ* T}
    (hφ : IsAlmostInjective φ) (hS : HasCommonWeakLocalUnits S) : Function.Injective φ := by
  intro s₁ s₂ heq; obtain ⟨u, v, hus₁, hus₂, hs₁v, hs₂v⟩ := hS s₁ s₂
  obtain ⟨x, _, hxu, _⟩ := hS.hasWeakLocalUnits u; obtain ⟨_, y, _, hvy⟩ := hS.hasWeakLocalUnits v
  exact hφ u v ⟨x, hxu⟩ ⟨y, hvy⟩ ⟨s₁, by rw [hus₁, hs₁v]⟩ ⟨s₂, by rw [hus₂, hs₂v]⟩ heq

/-- Four-way equivalence for morphisms out of a semigroup with common weak local units:
almost injectivity, injectivity on $s S$, injectivity on $S s$, and global injectivity coincide. -/
theorem isAlmostInjective_tfae_of_hasCommonWeakLocalUnits (hS : HasCommonWeakLocalUnits S)
    (φ : S →ₙ* T) :
    List.TFAE
      [IsAlmostInjective φ,
       ∀ s : S, Set.InjOn φ (Set.range (s * ·)),
       ∀ s : S, Set.InjOn φ (Set.range (· * s)),
       Function.Injective φ] := by
  tfae_have 1 → 4 := fun h ↦ h.injective_of_hasCommonWeakLocalUnits hS
  tfae_have 4 → 2 := fun h _ ↦ h.injOn
  tfae_have 4 → 3 := fun h _ ↦ h.injOn
  tfae_have 2 → 1 := fun h ↦ isAlmostInjective_of_injOn_rightMul fun s _ ↦ h s
  tfae_have 3 → 1 := fun h ↦ isAlmostInjective_of_injOn_leftMul fun s _ ↦ h s
  tfae_finish

/-- Under common weak local units on $S$, almost injectivity iff injectivity on every $s S$. -/
theorem isAlmostInjective_iff_injOn_rightMul_of_hasCommonWeakLocalUnits
    (hS : HasCommonWeakLocalUnits S) {φ : S →ₙ* T} :
    IsAlmostInjective φ ↔ ∀ s : S, Set.InjOn φ (Set.range (s * ·)) :=
  (isAlmostInjective_tfae_of_hasCommonWeakLocalUnits hS φ).out 1 2

/-- Under common weak local units on $S$, almost injectivity iff injectivity on every $S s$. -/
theorem isAlmostInjective_iff_injOn_leftMul_of_hasCommonWeakLocalUnits
    (hS : HasCommonWeakLocalUnits S) {φ : S →ₙ* T} :
    IsAlmostInjective φ ↔ ∀ s : S, Set.InjOn φ (Set.range (· * s)) :=
  (isAlmostInjective_tfae_of_hasCommonWeakLocalUnits hS φ).out 1 3

/-- Under common weak local units on $S$, almost injectivity is equivalent to injectivity. -/
theorem isAlmostInjective_iff_injective_of_hasCommonWeakLocalUnits
    (hS : HasCommonWeakLocalUnits S) {φ : S →ₙ* T} :
    IsAlmostInjective φ ↔ Function.Injective φ :=
  (isAlmostInjective_tfae_of_hasCommonWeakLocalUnits hS φ).out 1 4

/-- **Lawson–Márki (Lemma 3.1)**: von Neumann regular elements lift along any strict local
isomorphism along which idempotents lift. -/
theorem IsStrictLocalIso.regularElemsLiftAlong {φ : S →ₙ* T} (hφ : IsStrictLocalIso φ)
    (hlift : IdempotentsLiftAlong φ) : RegularElemsLiftAlong φ := by
  intro t ht; obtain ⟨u, hu⟩ := isVonNeumannRegularElem_iff.mp ht
  obtain ⟨e₀, he₀, hφe⟩ := hlift (t * u) hu.isIdempotentElem_mul_right
  obtain ⟨f₀, hf₀, hφf⟩ := hlift (u * t) hu.isIdempotentElem_mul_left
  obtain ⟨s₀, hs₀⟩ := hφ.surjective t; obtain ⟨s₁, hs₁⟩ := hφ.surjective u
  let a := e₀ * s₀ * f₀; let b := f₀ * s₁ * e₀
  have hφa : φ a = t := by simp only [a, map_mul, hφe, hφf, hs₀, ← mul_assoc, hu.eq]
  have haba : IsInnerInverse a b := by
    rw [isInnerInverse_iff]
    refine hφ.isAlmostInjective e₀ f₀ ⟨e₀, he₀.eq⟩ ⟨f₀, hf₀.eq⟩
      ⟨s₀ * f₀ * b * (e₀ * s₀), by simp only [a, mul_assoc]⟩ ⟨s₀, rfl⟩ ?_
    simp only [map_mul, hφa, b, hφf, hφe, hs₁, ← mul_assoc, hu.eq]
  exact ⟨a, haba.isVonNeumannRegularElem, hφa⟩

/-- Idempotents lift along any strict local isomorphism out of a semigroup with weak local
units. -/
theorem IsStrictLocalIso.idempotentsLiftAlong_of_hasWeakLocalUnits {φ : S →ₙ* T}
    (hφ : IsStrictLocalIso φ) (hS : HasWeakLocalUnits S) : IdempotentsLiftAlong φ := by
  intro f hf; obtain ⟨a, rfl⟩ := hφ.surjective f; obtain ⟨x, y, hxa, hay⟩ := hS a
  have hee : IsIdempotentElem (a * a * a) := by
    rw [isIdempotentElem_iff]
    refine hφ.isAlmostInjective a a ⟨x, hxa⟩ ⟨y, hay⟩
      ⟨a * a * a * a, by simp only [mul_assoc]⟩ ⟨a, rfl⟩ ?_
    simp only [map_mul, hf.eq]
  exact ⟨a * a * a, hee, by simp only [map_mul, hf.eq]⟩

/-- Regular elements lift along any strict local isomorphism out of a semigroup with weak local
units. -/
theorem IsStrictLocalIso.regularElemsLiftAlong_of_hasWeakLocalUnits {φ : S →ₙ* T}
    (hφ : IsStrictLocalIso φ) (hS : HasWeakLocalUnits S) : RegularElemsLiftAlong φ :=
  hφ.regularElemsLiftAlong (hφ.idempotentsLiftAlong_of_hasWeakLocalUnits hS)
end DefsAndBasic

/-- Out of a monoid, almost injectivity coincides with global injectivity. -/
theorem isAlmostInjective_monoid_iff_injective {M T : Type*} [Monoid M] [Semigroup T]
    {φ : M →ₙ* T} : IsAlmostInjective φ ↔ Function.Injective φ :=
  isAlmostInjective_iff_injective_of_hasCommonWeakLocalUnits (Monoid.hasCommonWeakLocalUnits M)

/-- Out of a monoid, a strict local isomorphism is a bijective multiplicative homomorphism. -/
theorem isStrictLocalIso_monoid_iff_bijective {M T : Type*} [Monoid M] [Semigroup T]
    {φ : M →ₙ* T} : IsStrictLocalIso φ ↔ Function.Bijective φ := by
  rw [isStrictLocalIso_iff, isAlmostInjective_monoid_iff_injective, Function.Bijective]

section MulEquivComposition
variable {S' S T T' : Type*} [Semigroup S'] [Semigroup S] [Semigroup T] [Semigroup T']
/-- Post-composing with a `MulEquiv` preserves and reflects almost injectivity. -/
theorem isAlmostInjective_mulEquiv_comp_iff (e : T ≃* T') (φ : S →ₙ* T) :
    IsAlmostInjective (e.toMulHom.comp φ) ↔ IsAlmostInjective φ := by
  simp only [isAlmostInjective_iff_mul, MulHom.comp_apply, _root_.MulEquiv.coe_toMulHom,
    e.apply_eq_iff_eq]

/-- Post-composing with a `MulEquiv` preserves and reflects strict local isomorphisms. -/
theorem isStrictLocalIso_mulEquiv_comp_iff (e : T ≃* T') (φ : S →ₙ* T) :
    IsStrictLocalIso (e.toMulHom.comp φ) ↔ IsStrictLocalIso φ :=
  and_congr (isAlmostInjective_mulEquiv_comp_iff e φ)
    ⟨fun h y ↦ let ⟨s, hs⟩ := h (e y); ⟨s, e.injective hs⟩,
     fun h y' ↦ let ⟨s, hs⟩ := h (e.symm y'); ⟨s, by simp [hs]⟩⟩

/-- Post-composing with a `MulEquiv` preserves and reflects idempotent lifting. -/
theorem idempotentsLiftAlong_mulEquiv_comp_iff (e : T ≃* T') (φ : S →ₙ* T) :
    IdempotentsLiftAlong (e.toMulHom.comp φ) ↔ IdempotentsLiftAlong φ :=
  ⟨fun h f hf ↦ let ⟨s, hs, hsf⟩ := h (e f) (hf.map e); ⟨s, hs, e.injective hsf⟩,
   fun h f' hf' ↦ let ⟨s, hs, hsf⟩ := h (e.symm f') (hf'.map e.symm); ⟨s, hs, by simp [hsf]⟩⟩

/-- Post-composing with a `MulEquiv` preserves and reflects regular-element lifting. -/
theorem regularElemsLiftAlong_mulEquiv_comp_iff (e : T ≃* T') (φ : S →ₙ* T) :
    RegularElemsLiftAlong (e.toMulHom.comp φ) ↔ RegularElemsLiftAlong φ :=
  ⟨fun h t ht ↦ let ⟨s, hs, hst⟩ := h (e t) (e.isVonNeumannRegularElem_iff.mpr ht)
     ⟨s, hs, e.injective hst⟩,
   fun h t' ht' ↦ let ⟨s, hs, hst⟩ := h (e.symm t') (e.symm.isVonNeumannRegularElem_iff.mpr ht')
     ⟨s, hs, by simp [hst]⟩⟩

/-- Pre-composing with a `MulEquiv` preserves and reflects almost injectivity. -/
theorem isAlmostInjective_comp_mulEquiv_iff (φ : S →ₙ* T) (e : S' ≃* S) :
    IsAlmostInjective (φ.comp e.toMulHom) ↔ IsAlmostInjective φ := by
  rw [isAlmostInjective_iff_mul, isAlmostInjective_iff_mul]
  refine ⟨fun h a b ⟨x, hx⟩ ⟨y, hy⟩ s₁ s₂ hφ ↦ ?_, fun h a' b' ⟨x', hx'⟩ ⟨y', hy'⟩ s₁' s₂' hφ ↦ ?_⟩
  · have hstep := h (e.symm a) (e.symm b) ⟨e.symm x, by rw [← map_mul, hx]⟩
      ⟨e.symm y, by rw [← map_mul, hy]⟩ (e.symm s₁) (e.symm s₂) (by simpa [map_mul] using hφ)
    simpa [map_mul] using congrArg e hstep
  · have hstep := h (e a') (e b') ⟨e x', by rw [← map_mul, hx']⟩
      ⟨e y', by rw [← map_mul, hy']⟩ (e s₁') (e s₂') (by simpa [map_mul] using hφ)
    exact e.injective (by simpa [map_mul] using hstep)

/-- Pre-composing with a `MulEquiv` preserves and reflects strict local isomorphisms. -/
theorem isStrictLocalIso_comp_mulEquiv_iff (φ : S →ₙ* T) (e : S' ≃* S) :
    IsStrictLocalIso (φ.comp e.toMulHom) ↔ IsStrictLocalIso φ :=
  and_congr (isAlmostInjective_comp_mulEquiv_iff φ e)
    ⟨fun h t ↦ let ⟨s', hs'⟩ := h t; ⟨e s', hs'⟩,
     fun h t ↦ let ⟨s, hs⟩ := h t; ⟨e.symm s, by simp [hs]⟩⟩

/-- Pre-composing with a `MulEquiv` preserves and reflects idempotent lifting. -/
theorem idempotentsLiftAlong_comp_mulEquiv_iff (φ : S →ₙ* T) (e : S' ≃* S) :
    IdempotentsLiftAlong (φ.comp e.toMulHom) ↔ IdempotentsLiftAlong φ :=
  ⟨fun h f hf ↦ let ⟨s', hs', hsf⟩ := h f hf; ⟨e s', hs'.map e, hsf⟩,
   fun h f hf ↦ let ⟨s, hs, hsf⟩ := h f hf; ⟨e.symm s, hs.map e.symm, by simpa using hsf⟩⟩

/-- Pre-composing with a `MulEquiv` preserves and reflects regular-element lifting. -/
theorem regularElemsLiftAlong_comp_mulEquiv_iff (φ : S →ₙ* T) (e : S' ≃* S) :
    RegularElemsLiftAlong (φ.comp e.toMulHom) ↔ RegularElemsLiftAlong φ :=
  ⟨fun h t ht ↦ let ⟨s', hs', hst⟩ := h t ht; ⟨e s', e.isVonNeumannRegularElem_iff.mpr hs', hst⟩,
   fun h t ht ↦ let ⟨s, hs, hst⟩ := h t ht
     ⟨e.symm s, e.symm.isVonNeumannRegularElem_iff.mpr hs, by simpa using hst⟩⟩
end MulEquivComposition
end AlmostInjectiveAndLifting
end Semigroup

namespace MulEquiv
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
/-- Every multiplicative equivalence is almost injective. -/
theorem isAlmostInjective : IsAlmostInjective e.toMulHom :=
  isAlmostInjective_of_injective e.injective

/-- Every multiplicative equivalence is a strict local isomorphism. -/
theorem isStrictLocalIso : IsStrictLocalIso e.toMulHom := ⟨isAlmostInjective e, e.surjective⟩

/-- Idempotents lift along every multiplicative equivalence. -/
theorem idempotentsLiftAlong : IdempotentsLiftAlong e.toMulHom :=
  fun f hf ↦ ⟨e.symm f, hf.map e.symm, e.apply_symm_apply f⟩

/-- Regular elements lift along every multiplicative equivalence. -/
theorem regularElemsLiftAlong : RegularElemsLiftAlong e.toMulHom :=
  fun t ht ↦ ⟨e.symm t, e.symm.isVonNeumannRegularElem_iff.mpr ht, e.apply_symm_apply t⟩
end MulEquiv

namespace Semigroup

/-! ### 6. Concrete `[Nontrivial]` Separation and Sharpness Witnesses -/

section SeparationWitnesses
/-- No nontrivial right-zero semigroup has common weak local units. -/
theorem IsRightZeroSemigroup.not_hasCommonWeakLocalUnits {S : Type*} [Semigroup S]
    (hS : IsRightZeroSemigroup S) [Nontrivial S] : ¬ HasCommonWeakLocalUnits S := by
  intro h; obtain ⟨a, b, hab⟩ := exists_pair_ne S; obtain ⟨_, v, _, _, hav, hbv⟩ := h a b
  rw [hS a v] at hav; rw [hS b v] at hbv; exact hab (hav.symm.trans hbv)

/-- `RightZeroSemigroup Bool` has local units. -/
theorem hasLocalUnits_rightZeroSemigroup_bool : HasLocalUnits (RightZeroSemigroup Bool) :=
  IsRightZeroSemigroup.hasLocalUnits (RightZeroSemigroup.isRightZeroSemigroup Bool)

/-- `RightZeroSemigroup Bool` does not have common weak local units. -/
theorem not_hasCommonWeakLocalUnits_rightZeroSemigroup_bool :
    ¬ HasCommonWeakLocalUnits (RightZeroSemigroup Bool) :=
  IsRightZeroSemigroup.not_hasCommonWeakLocalUnits (RightZeroSemigroup.isRightZeroSemigroup Bool)

/-- `LeftZeroSemigroup Bool × RightZeroSemigroup Bool` is a rectangular band. -/
theorem isRectangularBand_leftZeroBool_prod_rightZeroBool :
    IsRectangularBand (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) :=
  isRectangularBand_prod (LeftZeroSemigroup.isLeftZeroSemigroup Bool)
    (RightZeroSemigroup.isRightZeroSemigroup Bool)

/-- `LeftZeroSemigroup Bool × RightZeroSemigroup Bool` has local units. -/
theorem hasLocalUnits_leftZeroBool_prod_rightZeroBool :
    HasLocalUnits (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) :=
  IsRectangularBand.hasLocalUnits isRectangularBand_leftZeroBool_prod_rightZeroBool

/-- `LeftZeroSemigroup Bool × RightZeroSemigroup Bool` does not have common weak local units. -/
theorem not_hasCommonWeakLocalUnits_leftZeroBool_prod_rightZeroBool :
    ¬ HasCommonWeakLocalUnits (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) := by
  intro h; obtain ⟨_, v, _, _, hav, hbv⟩ := h (⟨true⟩, ⟨true⟩) (⟨false⟩, ⟨false⟩)
  have h1 : v.2.val = true := congrArg (fun p : _ × RightZeroSemigroup Bool ↦ p.2.val) hav
  have h2 : v.2.val = false := congrArg (fun p : _ × RightZeroSemigroup Bool ↦ p.2.val) hbv
  exact absurd (h1.symm.trans h2) (by decide)

/-- `FinMonogenic 2 1` is not factorizable (and hence has no weak local units). -/
theorem not_isFactorizable_finMonogenic_two_one : ¬ IsFactorizable (FinMonogenic 2 1) :=
  fun h ↦ exists_nontrivial_nilpotent_and_band_witnesses.1.1
    (let ⟨a, b, hab⟩ := h FinMonogenic.gen; ⟨a, b, hab.symm⟩)

open InverseSemigroup in
/-- Sharpness witness separating `IsFactorizable` from `HasWeakLocalUnits` on the
3-element subsemigroup $\{E_{00}, E_{01}, \perp\} \le \mathcal{I}(\mathrm{Fin}\;2)$. -/
theorem exists_nontrivial_isFactorizable_not_hasWeakLocalUnits :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ IsFactorizable S ∧ ¬ HasWeakLocalUnits S := by
  let e00 : PartialPerm (Fin 2) := ⟨PEquiv.single 0 0⟩
  let e01 : PartialPerm (Fin 2) := ⟨PEquiv.single 0 1⟩; let z : PartialPerm (Fin 2) := ⟨⊥⟩
  have h00 : e00 * e00 = e00 := PartialPerm.ext (PEquiv.single_trans_single 0 0 0)
  have h01 : e00 * e01 = e01 := PartialPerm.ext (PEquiv.single_trans_single 0 0 1)
  have h10 : e01 * e00 = z := PartialPerm.ext (PEquiv.single_trans_single_of_ne (by decide) 0 0)
  have h11 : e01 * e01 = z := PartialPerm.ext (PEquiv.single_trans_single_of_ne (by decide) 0 1)
  have hzL : ∀ p, z * p = z := fun p ↦ PartialPerm.ext (PEquiv.bot_trans _)
  have hzR : ∀ p, p * z = z := fun p ↦ PartialPerm.ext (PEquiv.trans_bot _)
  let U : Subsemigroup (PartialPerm (Fin 2)) :=
    { carrier := {p | p = e00 ∨ p = e01 ∨ p = z}
      mul_mem' := by rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
        exact (by simp [h00, h01, h10, h11, hzL, hzR]) }
  have hze : z ≠ e01 := fun h ↦ by
    have hm := congrArg (fun p : PartialPerm (Fin 2) ↦ p.toPEquiv 0) h
    change (⊥ : PEquiv (Fin 2) (Fin 2)) 0 = PEquiv.single (0 : Fin 2) (1 : Fin 2) 0 at hm
    simp at hm
  let u00 : U := ⟨e00, Or.inl rfl⟩; let u01 : U := ⟨e01, Or.inr (Or.inl rfl)⟩
  let uz : U := ⟨z, Or.inr (Or.inr rfl)⟩
  refine ⟨↥U, inferInstance, ⟨⟨u00, u01, fun h ↦ ?_⟩⟩, ?_, ?_⟩
  · have hm := congrArg (fun p : U ↦ p.1.toPEquiv 0) h
    change PEquiv.single (0 : Fin 2) (0 : Fin 2) 0 = PEquiv.single (0 : Fin 2) (1 : Fin 2) 0 at hm
    simp at hm
  · rintro ⟨a, rfl | rfl | rfl⟩
    exacts [⟨u00, u00, Subtype.ext h00.symm⟩, ⟨u00, u01, Subtype.ext h01.symm⟩,
      ⟨uz, uz, Subtype.ext (hzL z).symm⟩]
  · intro hW; obtain ⟨_, ⟨v, rfl | rfl | rfl⟩, _, huv⟩ := hW u01
    exacts [hze (h10.symm.trans (congrArg Subtype.val huv)),
      hze (h11.symm.trans (congrArg Subtype.val huv)),
      hze ((hzR e01).symm.trans (congrArg Subtype.val huv))]

/-- Sharpness witness for `IsStrictLocalIso.idempotentsLiftAlong_of_hasWeakLocalUnits` and
`IsStrictLocalIso.regularElemsLiftAlong`: without `HasWeakLocalUnits`, `{n ≥ 1} → Unit` is a
strict local isomorphism failing `IdempotentsLiftAlong`, and without `IdempotentsLiftAlong`,
`IsStrictLocalIso` need not imply `RegularElemsLiftAlong`. -/
theorem exists_isStrictLocalIso_not_idempotentsLiftAlong :
    ∃ (S : Type) (_ : Semigroup S) (φ : S →ₙ* Unit),
      Nontrivial S ∧ IsStrictLocalIso φ ∧ ¬ HasWeakLocalUnits S ∧
        ¬ IdempotentsLiftAlong φ ∧ ¬ RegularElemsLiftAlong φ := by
  let S : Subsemigroup (Multiplicative ℕ) :=
    { carrier := {x | 1 ≤ Multiplicative.toAdd x}
      mul_mem' := fun {a b} ha _ ↦ le_trans ha (Nat.le_add_right _ _) }
  let φ : ↥S →ₙ* Unit := ⟨fun _ ↦ (), fun _ _ ↦ rfl⟩
  let s1 : ↥S := ⟨Multiplicative.ofAdd 1, by change (1 : ℕ) ≤ 1; exact le_rfl⟩
  let s2 : ↥S := ⟨Multiplicative.ofAdd 2, by change (1 : ℕ) ≤ 2; decide⟩
  have hno_left : ∀ x a : ↥S, x * a ≠ a := fun x a hxa ↦ by
    have hx : 1 ≤ Multiplicative.toAdd x.1 := x.2
    have hadd := congrArg (fun u : ↥S ↦ Multiplicative.toAdd u.1) hxa
    change Multiplicative.toAdd x.1 + Multiplicative.toAdd a.1 = Multiplicative.toAdd a.1 at hadd
    omega
  refine ⟨↥S, inferInstance, φ, ⟨⟨s1, s2, fun h ↦ by
      have h12 := congrArg (fun u : ↥S ↦ Multiplicative.toAdd u.1) h
      change (1 : ℕ) = 2 at h12; omega⟩⟩,
    ⟨fun a _ ⟨x, hx⟩ _ ↦ (hno_left x a hx).elim, fun () ↦ ⟨s1, rfl⟩⟩,
    fun hW ↦ let ⟨u, _, hu, _⟩ := hW s1; hno_left u s1 hu,
    fun hId ↦ let ⟨e, he, _⟩ := hId () rfl; hno_left e e he.eq,
    fun hReg ↦ let ⟨s, hs, _⟩ := hReg () ⟨(), rfl⟩; ?_⟩
  obtain ⟨y, hy⟩ := isVonNeumannRegularElem_iff.mp hs; exact hno_left (s * y) s hy.eq
end SeparationWitnesses

end Semigroup

end PaperLib
