module

public import TauCeti.Combinatorics.PermutationTriple.BranchPoints
public import TauCeti.Combinatorics.PermutationTriple.Examples

import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Covering Morphisms, Deck Rigidity, and Pointed-Cover Enumeration

This module develops covering morphisms and isomorphisms between permutation triples of arbitrary
finite degrees, third-branch intertwining, branch-point functoriality, automatic surjectivity,
unique lifting rigidity, uniform fiber transport, endomorphism invertibility, and pointed-relabeling
enumeration for connected and marked isomorphism classes.

## Main declarations

- `TauCeti.PermutationTriple.Hom`, `TauCeti.PermutationTriple.Iso`: covering morphisms and
  isomorphisms with `FunLike`, `EquivLike`, `Fintype`, `DecidableEq`, and self-isomorphism `Group`.
- `TauCeti.PermutationTriple.Hom.ofBlockIndex`,
  `TauCeti.PermutationTriple.Hom.reindexBranchPoints`, `TauCeti.PermutationTriple.Iso.ofTransport`,
  `TauCeti.PermutationTriple.Iso.ofSmul`, `TauCeti.PermutationTriple.nonempty_iso_iff_equivalent`:
  block-quotient projections, branch-point functoriality, and relabeling equivalence.
- `TauCeti.PermutationTriple.Hom.surjective_of_isConnected`,
  `TauCeti.PermutationTriple.Hom.eq_of_apply_eq`,
  `TauCeti.PermutationTriple.card_hom_le_of_isConnected`,
  `TauCeti.PermutationTriple.Hom.isBlock_preimage_singleton`,
  `TauCeti.PermutationTriple.Hom.ncard_preimage_singleton_mul_eq`,
  `TauCeti.PermutationTriple.dvd_of_nonempty_hom`,
  `TauCeti.PermutationTriple.Iso.toHomEquivOfIsConnected`,
  `TauCeti.PermutationTriple.isoSelfMulEquivAutomorphismGroup`,
  `TauCeti.PermutationTriple.IsConnected.isRegular_iff_card_hom_self`: rigidity and deck group.
- `TauCeti.ConnectedIsoClass.card_orbitFinset_mul_card_automorphismGroup`,
  `TauCeti.isCancelSMul_connectedTriple_prod`, `TauCeti.isCancelSMul_stabilizer_connectedTriple`,
  `TauCeti.MarkedIsoClass.factorial_pred_mul_card`, `TauCeti.MarkedIsoClass.forgetFiberEquiv`:
  orbit-stabilizer, free pointed actions, rooted Hurwitz count, and marked forgetful fibers.
-/

open Equiv Equiv.Perm MulAction
open scoped Pointwise

public section

namespace TauCeti

namespace PermutationTriple

variable {k l m n : ℕ}

/-! ### 1. Covering morphisms and covering isomorphisms -/

/-- A covering morphism between permutation triples `t` of degree `m` and `s` of degree `n`:
a sheet map `Fin m → Fin n` intertwining the monodromies around `0` and `1`. -/
structure Hom (t : PermutationTriple m) (s : PermutationTriple n) where
  /-- The underlying map of sheets. -/
  toFun : Fin m → Fin n
  /-- Intertwining of the monodromy permutation around `0`. -/
  map_σ0' : ∀ x, toFun (t.σ0 x) = s.σ0 (toFun x)
  /-- Intertwining of the monodromy permutation around `1`. -/
  map_σ1' : ∀ x, toFun (t.σ1 x) = s.σ1 (toFun x)

section

variable {t : PermutationTriple m} {s : PermutationTriple n}

/-- Covering morphisms coerce to their underlying sheet maps `Fin m → Fin n`. -/
instance instFunLikeHom : FunLike (Hom t s) (Fin m) (Fin n) where
  coe f := f.toFun
  coe_injective := by rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h; congr

/-- The `toFun` field of a covering morphism coincides with its function coercion. -/
@[simp] theorem Hom.toFun_eq_coe (f : Hom t s) : f.toFun = (f : Fin m → Fin n) := rfl

/-- Evaluating `Hom.mk f h0 h1` at a sheet `x` returns `f x`. -/
@[simp] theorem Hom.mk_apply (f : Fin m → Fin n) (h0 : ∀ x, f (t.σ0 x) = s.σ0 (f x))
    (h1 : ∀ x, f (t.σ1 x) = s.σ1 (f x)) (x : Fin m) : (Hom.mk f h0 h1 : Hom t s) x = f x := rfl

/-- Two covering morphisms are equal if and only if they agree on every sheet. -/
@[ext] theorem Hom.ext {f g : Hom t s} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- A covering morphism intertwines the monodromy around `0`. -/
@[simp, grind =] theorem Hom.map_σ0 (f : Hom t s) (x : Fin m) : f (t.σ0 x) = s.σ0 (f x) :=
  f.map_σ0' x

/-- A covering morphism intertwines the monodromy around `1`. -/
@[simp, grind =] theorem Hom.map_σ1 (f : Hom t s) (x : Fin m) : f (t.σ1 x) = s.σ1 (f x) :=
  f.map_σ1' x

/-- Covering morphisms `Hom t s` correspond bijectively to sheet maps intertwining `σ0` and `σ1`. -/
@[expose] def Hom.equivSubtype (t : PermutationTriple m) (s : PermutationTriple n) :
    Hom t s ≃ {f : Fin m → Fin n //
      (∀ x, f (t.σ0 x) = s.σ0 (f x)) ∧ ∀ x, f (t.σ1 x) = s.σ1 (f x)} :=
  ⟨fun f ↦ ⟨f, f.map_σ0, f.map_σ1⟩, fun f ↦ ⟨f.1, f.2.1, f.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The underlying map of `Hom.equivSubtype t s f` is the function coercion of `f`. -/
@[simp] theorem Hom.coe_equivSubtype_apply (f : Hom t s) :
    (Hom.equivSubtype t s f : Fin m → Fin n) = f := rfl

/-- Pointwise evaluation of `(Hom.equivSubtype t s).symm`. -/
@[simp] theorem Hom.equivSubtype_symm_apply
    (f : {g : Fin m → Fin n // (∀ x, g (t.σ0 x) = s.σ0 (g x)) ∧ ∀ x, g (t.σ1 x) = s.σ1 (g x)})
    (x : Fin m) : (Hom.equivSubtype t s).symm f x = f.1 x := rfl

/-- Covering morphisms between finite-degree permutation triples form a finite type. -/
instance instFintypeHom : Fintype (Hom t s) := Fintype.ofEquiv _ (Hom.equivSubtype t s).symm

/-- Equality of covering morphisms between finite-degree permutation triples is decidable. -/
instance instDecidableEqHom : DecidableEq (Hom t s) := (Hom.equivSubtype t s).decidableEq

end

/-- A covering isomorphism between permutation triples `t` of degree `m` and `s` of degree `n`:
a sheet bijection `Fin m ≃ Fin n` intertwining the monodromies around `0` and `1`. -/
structure Iso (t : PermutationTriple m) (s : PermutationTriple n)
    extends Fin m ≃ Fin n where
  /-- Intertwining of the monodromy permutation around `0`. -/
  map_σ0' : ∀ x, toFun (t.σ0 x) = s.σ0 (toFun x)
  /-- Intertwining of the monodromy permutation around `1`. -/
  map_σ1' : ∀ x, toFun (t.σ1 x) = s.σ1 (toFun x)

variable {t : PermutationTriple m} {s : PermutationTriple n}
  {u : PermutationTriple k} {v : PermutationTriple l} {B : Set (Fin m)}

/-- Covering isomorphisms coerce to sheet maps `Fin m → Fin n`. -/
instance instFunLikeIso : FunLike (Iso t s) (Fin m) (Fin n) where
  coe e := e.toEquiv
  coe_injective := by
    rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ h; obtain rfl : e₁ = e₂ := DFunLike.coe_injective h; rfl

/-- Covering isomorphisms satisfy `EquivLike` as sheet bijections `Fin m ≃ Fin n`. -/
instance instEquivLikeIso : EquivLike (Iso t s) (Fin m) (Fin n) :=
  ⟨fun e ↦ e.toEquiv, fun e ↦ e.toEquiv.symm, fun e ↦ e.toEquiv.left_inv,
   fun e ↦ e.toEquiv.right_inv, fun _ _ h₁ _ ↦ DFunLike.coe_injective h₁⟩

/-- The function coercion of `e.toEquiv` coincides with that of `e`. -/
@[simp] theorem Iso.coe_toEquiv (e : Iso t s) : (e.toEquiv : Fin m → Fin n) = e := rfl

/-- Two covering isomorphisms are equal if and only if they agree on every sheet. -/
@[ext] theorem Iso.ext {e₁ e₂ : Iso t s} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Forgetting the intertwining conditions on `Iso t s` is injective. -/
theorem Iso.toEquiv_injective : Function.Injective (Iso.toEquiv : Iso t s → Fin m ≃ Fin n) :=
  fun _ _ h ↦ Iso.ext fun x ↦ DFunLike.congr_fun h x

/-- A covering isomorphism intertwines the monodromy around `0`. -/
@[simp, grind =] theorem Iso.map_σ0 (e : Iso t s) (x : Fin m) : e (t.σ0 x) = s.σ0 (e x) :=
  e.map_σ0' x

/-- A covering isomorphism intertwines the monodromy around `1`. -/
@[simp, grind =] theorem Iso.map_σ1 (e : Iso t s) (x : Fin m) : e (t.σ1 x) = s.σ1 (e x) :=
  e.map_σ1' x

/-- The underlying covering morphism of a covering isomorphism. -/
@[expose] def Iso.toHom (e : Iso t s) : Hom t s := ⟨e, e.map_σ0, e.map_σ1⟩

/-- Defining formula for `TauCeti.PermutationTriple.Iso.toHom`. -/
theorem Iso.toHom_def (e : Iso t s) : e.toHom = ⟨e, e.map_σ0, e.map_σ1⟩ := rfl

/-- The underlying sheet map of `e.toHom` coincides with that of `e`. -/
@[simp] theorem Iso.coe_toHom (e : Iso t s) : (e.toHom : Fin m → Fin n) = e := rfl

/-- Forgetting invertibility of covering isomorphisms is injective. -/
theorem Iso.toHom_injective : Function.Injective (Iso.toHom : Iso t s → Hom t s) :=
  fun _ _ h ↦ Iso.ext fun x ↦ DFunLike.congr_fun h x

/-- Covering isomorphisms `Iso t s` correspond bijectively to sheet equivalences intertwining
`σ0` and `σ1`. -/
@[expose] def Iso.equivSubtype (t : PermutationTriple m) (s : PermutationTriple n) :
    Iso t s ≃ {e : Fin m ≃ Fin n //
      (∀ x, e (t.σ0 x) = s.σ0 (e x)) ∧ ∀ x, e (t.σ1 x) = s.σ1 (e x)} :=
  ⟨fun e ↦ ⟨e.toEquiv, e.map_σ0, e.map_σ1⟩, fun e ↦ ⟨e.1, e.2.1, e.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The underlying equivalence of `Iso.equivSubtype t s e` is `e.toEquiv`. -/
@[simp] theorem Iso.coe_equivSubtype_apply (e : Iso t s) :
    (Iso.equivSubtype t s e : Fin m ≃ Fin n) = e.toEquiv := rfl

/-- Pointwise evaluation of `(Iso.equivSubtype t s).symm`. -/
@[simp] theorem Iso.equivSubtype_symm_apply
    (e : {f : Fin m ≃ Fin n // (∀ x, f (t.σ0 x) = s.σ0 (f x)) ∧ ∀ x, f (t.σ1 x) = s.σ1 (f x)})
    (x : Fin m) : (Iso.equivSubtype t s).symm e x = e.1 x := rfl

/-- Covering isomorphisms between finite-degree permutation triples form a finite type. -/
instance instFintypeIso : Fintype (Iso t s) := Fintype.ofEquiv _ (Iso.equivSubtype t s).symm

/-- Equality of covering isomorphisms between finite-degree permutation triples is decidable. -/
instance instDecidableEqIso : DecidableEq (Iso t s) := (Iso.equivSubtype t s).decidableEq

/-! ### 2. Automatic third-branch intertwining, category laws, and branch-point functoriality -/

/-- Every covering morphism intertwines the inverse monodromy around `0`. -/
@[simp, grind =] theorem Hom.map_σ0_symm (f : Hom t s) (x : Fin m) :
    f (t.σ0.symm x) = s.σ0.symm (f x) :=
  s.σ0.injective (by rw [apply_symm_apply, ← f.map_σ0, apply_symm_apply])

/-- Every covering morphism intertwines the inverse monodromy around `1`. -/
@[simp, grind =] theorem Hom.map_σ1_symm (f : Hom t s) (x : Fin m) :
    f (t.σ1.symm x) = s.σ1.symm (f x) :=
  s.σ1.injective (by rw [apply_symm_apply, ← f.map_σ1, apply_symm_apply])

/-- Every covering morphism automatically intertwines the monodromy around `∞`. -/
@[simp, grind =] theorem Hom.map_σinf (f : Hom t s) (x : Fin m) :
    f (t.σinf x) = s.σinf (f x) := by
  rw [t.σinf_eq_inv_mul_inv, s.σinf_eq_inv_mul_inv, Perm.mul_apply, Perm.mul_apply,
    Perm.inv_def, Perm.inv_def, Perm.inv_def, Perm.inv_def, f.map_σ0_symm, f.map_σ1_symm]

/-- Every covering morphism automatically intertwines the inverse monodromy around `∞`. -/
@[simp, grind =] theorem Hom.map_σinf_symm (f : Hom t s) (x : Fin m) :
    f (t.σinf.symm x) = s.σinf.symm (f x) :=
  s.σinf.injective (by rw [apply_symm_apply, ← f.map_σinf, apply_symm_apply])

/-- Every covering morphism intertwines all three indexed branch-point components. -/
@[simp] theorem Hom.map_component (f : Hom t s) (i : Fin 3) (x : Fin m) :
    f (t.component i x) = s.component i (f x) := by fin_cases i <;> simp

/-- Every covering isomorphism intertwines the inverse monodromy around `0`. -/
@[simp, grind =] theorem Iso.map_σ0_symm (e : Iso t s) (x : Fin m) :
    e (t.σ0.symm x) = s.σ0.symm (e x) := e.toHom.map_σ0_symm x

/-- Every covering isomorphism intertwines the inverse monodromy around `1`. -/
@[simp, grind =] theorem Iso.map_σ1_symm (e : Iso t s) (x : Fin m) :
    e (t.σ1.symm x) = s.σ1.symm (e x) := e.toHom.map_σ1_symm x

/-- Every covering isomorphism automatically intertwines the monodromy around `∞`. -/
@[simp, grind =] theorem Iso.map_σinf (e : Iso t s) (x : Fin m) :
    e (t.σinf x) = s.σinf (e x) := e.toHom.map_σinf x

/-- Every covering isomorphism automatically intertwines the inverse monodromy around `∞`. -/
@[simp, grind =] theorem Iso.map_σinf_symm (e : Iso t s) (x : Fin m) :
    e (t.σinf.symm x) = s.σinf.symm (e x) := e.toHom.map_σinf_symm x

/-- Every covering isomorphism intertwines all three indexed branch-point components. -/
@[simp] theorem Iso.map_component (e : Iso t s) (i : Fin 3) (x : Fin m) :
    e (t.component i x) = s.component i (e x) := e.toHom.map_component i x

/-- The identity covering morphism on a permutation triple `t`. -/
@[expose] def Hom.id (t : PermutationTriple m) : Hom t t := ⟨_root_.id, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Defining formula for `TauCeti.PermutationTriple.Hom.id`. -/
theorem Hom.id_def (t : PermutationTriple m) :
    Hom.id t = ⟨_root_.id, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `Hom.id t` at a sheet `x` returns `x`. -/
@[simp, grind =] theorem Hom.id_apply (t : PermutationTriple m) (x : Fin m) : Hom.id t x = x := rfl

/-- The underlying sheet map of `Hom.id t` is the identity function on `Fin m`. -/
theorem Hom.coe_id (t : PermutationTriple m) : (Hom.id t : Fin m → Fin m) = _root_.id := rfl

/-- Composition of covering morphisms `f : Hom t s` and `g : Hom s u`. -/
@[expose] def Hom.comp (g : Hom s u) (f : Hom t s) : Hom t u :=
  ⟨g ∘ f, fun x ↦ by simp, fun x ↦ by simp⟩

/-- Defining formula for `TauCeti.PermutationTriple.Hom.comp`. -/
theorem Hom.comp_def (g : Hom s u) (f : Hom t s) :
    g.comp f = ⟨g ∘ f, fun x ↦ by simp, fun x ↦ by simp⟩ := rfl

/-- Evaluating `g.comp f` at a sheet `x` yields `g (f x)`. -/
@[simp, grind =] theorem Hom.comp_apply (g : Hom s u) (f : Hom t s) (x : Fin m) :
    g.comp f x = g (f x) := rfl

/-- The underlying sheet map of `g.comp f` is `g ∘ f`. -/
theorem Hom.coe_comp (g : Hom s u) (f : Hom t s) : (g.comp f : Fin m → Fin k) = g ∘ f := rfl

/-- Left identity law for covering morphism composition. -/
@[simp] theorem Hom.id_comp (f : Hom t s) : (Hom.id s).comp f = f := Hom.ext fun _ ↦ rfl

/-- Right identity law for covering morphism composition. -/
@[simp] theorem Hom.comp_id (f : Hom t s) : f.comp (Hom.id t) = f := Hom.ext fun _ ↦ rfl

/-- Composition of covering morphisms is associative. -/
theorem Hom.comp_assoc (h : Hom u v) (g : Hom s u) (f : Hom t s) :
    (h.comp g).comp f = h.comp (g.comp f) := Hom.ext fun _ ↦ rfl

/-- The identity covering isomorphism on a permutation triple `t`. -/
@[expose] def Iso.refl (t : PermutationTriple m) : Iso t t :=
  ⟨Equiv.refl (Fin m), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Defining formula for `TauCeti.PermutationTriple.Iso.refl`. -/
theorem Iso.refl_def (t : PermutationTriple m) :
    Iso.refl t = ⟨Equiv.refl (Fin m), fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `Iso.refl t` at a sheet `x` returns `x`. -/
@[simp, grind =] theorem Iso.refl_apply (t : PermutationTriple m) (x : Fin m) :
    Iso.refl t x = x := rfl

/-- The underlying sheet equivalence of `Iso.refl t` is `Equiv.refl (Fin m)`. -/
@[simp] theorem Iso.refl_toEquiv (t : PermutationTriple m) :
    (Iso.refl t).toEquiv = Equiv.refl (Fin m) := rfl

/-- The underlying covering morphism of `Iso.refl t` is `Hom.id t`. -/
@[simp] theorem Iso.refl_toHom (t : PermutationTriple m) : (Iso.refl t).toHom = Hom.id t := rfl

/-- The inverse of a covering isomorphism `e : Iso t s` is a covering isomorphism `Iso s t`. -/
@[expose] def Iso.symm (e : Iso t s) : Iso s t where
  toEquiv := e.toEquiv.symm
  map_σ0' y := EquivLike.injective e <| by
    change e (e.toEquiv.symm (s.σ0 y)) = e (t.σ0 (e.toEquiv.symm y))
    rw [e.map_σ0]
    exact (e.toEquiv.apply_symm_apply _).trans (congrArg s.σ0 (e.toEquiv.apply_symm_apply y).symm)
  map_σ1' y := EquivLike.injective e <| by
    change e (e.toEquiv.symm (s.σ1 y)) = e (t.σ1 (e.toEquiv.symm y))
    rw [e.map_σ1]
    exact (e.toEquiv.apply_symm_apply _).trans (congrArg s.σ1 (e.toEquiv.apply_symm_apply y).symm)

/-- The underlying sheet equivalence of `e.symm` is `e.toEquiv.symm`. -/
@[simp] theorem Iso.symm_toEquiv (e : Iso t s) : e.symm.toEquiv = e.toEquiv.symm := rfl

/-- Left inverse cancellation for a covering isomorphism `e`. -/
@[simp, grind =] theorem Iso.symm_apply_apply (e : Iso t s) (x : Fin m) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Right inverse cancellation for a covering isomorphism `e`. -/
@[simp, grind =] theorem Iso.apply_symm_apply (e : Iso t s) (y : Fin n) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Inverting a covering isomorphism twice returns the original isomorphism. -/
@[simp] theorem Iso.symm_symm (e : Iso t s) : e.symm.symm = e := Iso.ext fun _ ↦ rfl

/-- The identity covering isomorphism is its own inverse. -/
@[simp] theorem Iso.symm_refl (t : PermutationTriple m) : (Iso.refl t).symm = Iso.refl t :=
  Iso.ext fun _ ↦ rfl

/-- Diagrammatic composition of covering isomorphisms `e₁ : Iso t s` and `e₂ : Iso s u`,
matching `Equiv.trans` (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[expose] def Iso.trans (e₁ : Iso t s) (e₂ : Iso s u) : Iso t u where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_σ0' x := by change e₂ (e₁ (t.σ0 x)) = u.σ0 (e₂ (e₁ x)); rw [e₁.map_σ0, e₂.map_σ0]
  map_σ1' x := by change e₂ (e₁ (t.σ1 x)) = u.σ1 (e₂ (e₁ x)); rw [e₁.map_σ1, e₂.map_σ1]

/-- Pointwise evaluation of the composite covering isomorphism `e₁.trans e₂`. -/
@[simp, grind =] theorem Iso.trans_apply (e₁ : Iso t s) (e₂ : Iso s u) (x : Fin m) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- The underlying sheet equivalence of `e₁.trans e₂` is `e₁.toEquiv.trans e₂.toEquiv`. -/
@[simp] theorem Iso.trans_toEquiv (e₁ : Iso t s) (e₂ : Iso s u) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl

/-- The underlying covering morphism of `e₁.trans e₂` is `e₂.toHom.comp e₁.toHom`. -/
@[simp] theorem Iso.trans_toHom (e₁ : Iso t s) (e₂ : Iso s u) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

/-- Left identity law for `Iso.trans`. -/
@[simp] theorem Iso.refl_trans (e : Iso t s) : (Iso.refl t).trans e = e := Iso.ext fun _ ↦ rfl

/-- Right identity law for `Iso.trans`. -/
@[simp] theorem Iso.trans_refl (e : Iso t s) : e.trans (Iso.refl s) = e := Iso.ext fun _ ↦ rfl

/-- Composition of covering isomorphisms via `Iso.trans` is associative. -/
theorem Iso.trans_assoc (e₁ : Iso t s) (e₂ : Iso s u) (e₃ : Iso u v) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := Iso.ext fun _ ↦ rfl

/-- Composing a covering isomorphism with its inverse yields `Iso.refl t`. -/
@[simp] theorem Iso.self_trans_symm (e : Iso t s) : e.trans e.symm = Iso.refl t :=
  Iso.ext fun x ↦ e.symm_apply_apply x

/-- Composing the inverse of a covering isomorphism with itself yields `Iso.refl s`. -/
@[simp] theorem Iso.symm_trans_self (e : Iso t s) : e.symm.trans e = Iso.refl s :=
  Iso.ext fun y ↦ e.apply_symm_apply y

/-- Inversion reverses the order of diagrammatic composition of covering isomorphisms. -/
@[simp] theorem Iso.symm_trans (e₁ : Iso t s) (e₂ : Iso s u) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := Iso.ext fun _ ↦ rfl

/-- Self-isomorphisms `Iso t t` of a permutation triple form a group under `(f * g) x = f (g x)`
with identity `Iso.refl t` and inverse `Iso.symm`. -/
instance instGroupIsoSelf : Group (Iso t t) :=
  { mul := fun f g ↦ g.trans f, mul_assoc := fun _ _ _ ↦ Iso.ext fun _ ↦ rfl,
    one := Iso.refl t, one_mul := Iso.trans_refl, mul_one := Iso.refl_trans,
    inv := Iso.symm, inv_mul_cancel := Iso.self_trans_symm }

/-- The identity element of `Iso t t` is `Iso.refl t`. -/
theorem Iso.one_def : (1 : Iso t t) = Iso.refl t := rfl

/-- Pointwise evaluation of the identity self-isomorphism `1 : Iso t t`. -/
@[simp, grind =] theorem Iso.one_apply (x : Fin m) : (1 : Iso t t) x = x := rfl

/-- Multiplication in `Iso t t` is `f * g = g.trans f`. -/
theorem Iso.mul_def (f g : Iso t t) : f * g = g.trans f := rfl

/-- Pointwise evaluation of the product `f * g` in `Iso t t`. -/
@[simp, grind =] theorem Iso.mul_apply (f g : Iso t t) (x : Fin m) : (f * g) x = f (g x) := rfl

/-- Inversion in `Iso t t` is `Iso.symm`. -/
theorem Iso.inv_def (f : Iso t t) : f⁻¹ = f.symm := rfl

/-- Pointwise evaluation of the inverse `f⁻¹` in `Iso t t`. -/
@[simp, grind =] theorem Iso.inv_apply (f : Iso t t) (x : Fin m) : f⁻¹ x = f.symm x := rfl

/-- The underlying permutation of `1 : Iso t t` is `1`. -/
@[simp] theorem Iso.toEquiv_one : (1 : Iso t t).toEquiv = 1 := rfl

/-- The underlying permutation of `f * g` in `Iso t t` is `f.toEquiv * g.toEquiv`. -/
@[simp] theorem Iso.toEquiv_mul (f g : Iso t t) : (f * g).toEquiv = f.toEquiv * g.toEquiv := rfl

/-- The underlying permutation of `f⁻¹` in `Iso t t` is `f.toEquiv⁻¹`. -/
@[simp] theorem Iso.toEquiv_inv (f : Iso t t) : f⁻¹.toEquiv = f.toEquiv⁻¹ := rfl

/-- For pretransitive `t` and a nonempty block `B`, the sheet-to-block projection `blockIndex`
packaged as a covering morphism onto `t.blockQuotient B e`. -/
@[expose] noncomputable def Hom.ofBlockIndex (ht : IsPretransitive t.monodromyGroup (Fin m))
    (hB : IsBlock t.monodromyGroup B) (hBne : B.Nonempty) (e : orbit t.monodromyGroup B ≃ Fin n) :
    Hom t (t.blockQuotient B e) :=
  ⟨blockIndex ht hB hBne e, blockIndex_σ0 e ht hB hBne, blockIndex_σ1 e ht hB hBne⟩

/-- Defining formula for the underlying map of `Hom.ofBlockIndex`. -/
theorem Hom.ofBlockIndex_def (ht : IsPretransitive t.monodromyGroup (Fin m))
    (hB : IsBlock t.monodromyGroup B) (hBne : B.Nonempty) (e : orbit t.monodromyGroup B ≃ Fin n) :
    (Hom.ofBlockIndex ht hB hBne e : Fin m → Fin n) = blockIndex ht hB hBne e := rfl

/-- Pointwise evaluation of `Hom.ofBlockIndex` at a sheet `x : Fin m`. -/
@[simp, grind =] theorem Hom.ofBlockIndex_apply (ht : IsPretransitive t.monodromyGroup (Fin m))
    (hB : IsBlock t.monodromyGroup B) (hBne : B.Nonempty)
    (e : orbit t.monodromyGroup B ≃ Fin n) (x : Fin m) :
    Hom.ofBlockIndex ht hB hBne e x = blockIndex ht hB hBne e x := rfl

/-- The block-quotient covering morphism `Hom.ofBlockIndex` is surjective. -/
theorem Hom.ofBlockIndex_surjective (ht : IsPretransitive t.monodromyGroup (Fin m))
    (hB : IsBlock t.monodromyGroup B) (hBne : B.Nonempty) (e : orbit t.monodromyGroup B ≃ Fin n) :
    Function.Surjective (Hom.ofBlockIndex ht hB hBne e) :=
  blockIndex_surjective e ht hB hBne

/-- Any covering morphism `t → s` induces `t.swap01 → s.swap01` with the same sheet map. -/
@[expose] def Hom.swap01 (f : Hom t s) : Hom t.swap01 s.swap01 := ⟨f,
  fun x ↦ by rw [swap01_σ0, swap01_σ0]; exact f.map_σ1 x,
  fun x ↦ by rw [swap01_σ1, swap01_σ1]; exact f.map_σ0 x⟩

/-- `f.swap01` has the same underlying sheet map as `f`. -/
@[simp] theorem Hom.coe_swap01 (f : Hom t s) : (f.swap01 : Fin m → Fin n) = f := rfl

/-- Any covering morphism `t → s` induces `t.swap1Inf → s.swap1Inf` with the same sheet map. -/
@[expose] def Hom.swap1Inf (f : Hom t s) : Hom t.swap1Inf s.swap1Inf := ⟨f,
  fun x ↦ by rw [swap1Inf_σ0, swap1Inf_σ0]; exact f.map_σ0 x,
  fun x ↦ by
    rw [swap1Inf_σ1, swap1Inf_σ1]
    simp only [Perm.mul_apply, Perm.inv_def, f.map_σ1_symm, f.map_σinf, f.map_σ1]⟩

/-- `f.swap1Inf` has the same underlying sheet map as `f`. -/
@[simp] theorem Hom.coe_swap1Inf (f : Hom t s) : (f.swap1Inf : Fin m → Fin n) = f := rfl

/-- Any covering morphism `t → s` induces `t.swap0Inf → s.swap0Inf` with the same sheet map. -/
@[expose] def Hom.swap0Inf (f : Hom t s) : Hom t.swap0Inf s.swap0Inf := ⟨f,
  fun x ↦ by rw [swap0Inf_σ0, swap0Inf_σ0]; exact f.map_σinf x,
  fun x ↦ by rw [swap0Inf_σ1, swap0Inf_σ1]; exact f.map_σ1 x⟩

/-- `f.swap0Inf` has the same underlying sheet map as `f`. -/
@[simp] theorem Hom.coe_swap0Inf (f : Hom t s) : (f.swap0Inf : Fin m → Fin n) = f := rfl

/-- Any covering morphism `t → s` induces `t.rot → s.rot` with the same sheet map. -/
@[expose] def Hom.rot (f : Hom t s) : Hom t.rot s.rot := ⟨f,
  fun x ↦ by rw [rot_σ0, rot_σ0]; exact f.map_σ1 x,
  fun x ↦ by rw [rot_σ1, rot_σ1]; exact f.map_σinf x⟩

/-- `f.rot` has the same underlying sheet map as `f`. -/
@[simp] theorem Hom.coe_rot (f : Hom t s) : (f.rot : Fin m → Fin n) = f := rfl

/-- Any covering morphism `t → s` induces `t.rotInv → s.rotInv` with the same sheet map. -/
@[expose] def Hom.rotInv (f : Hom t s) : Hom t.rotInv s.rotInv := ⟨f,
  fun x ↦ by
    rw [rotInv_σ0, rotInv_σ0]
    simp only [Perm.mul_apply, Perm.inv_def, f.map_σ1_symm, f.map_σinf, f.map_σ1],
  fun x ↦ by rw [rotInv_σ1, rotInv_σ1]; exact f.map_σ0 x⟩

/-- `f.rotInv` has the same underlying sheet map as `f`. -/
@[simp] theorem Hom.coe_rotInv (f : Hom t s) : (f.rotInv : Fin m → Fin n) = f := rfl

/-- Any covering morphism `t → s` induces `t.reindexBranchPoints ρ → s.reindexBranchPoints ρ`
with the exact same underlying sheet map. -/
@[expose] def Hom.reindexBranchPoints (f : Hom t s) (ρ : Perm (Fin 3)) :
    Hom (t.reindexBranchPoints ρ) (s.reindexBranchPoints ρ) where
  toFun := f
  map_σ0' x := by
    rcases Equiv.Perm.fin_three_cases ρ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [reindexBranchPoints_one, reindexBranchPoints_swap_zero_one,
        reindexBranchPoints_swap_one_two, reindexBranchPoints_swap_zero_two,
        reindexBranchPoints_finRotate, reindexBranchPoints_finRotate_inv]
    exacts [f.map_σ0 x, f.swap01.map_σ0 x, f.swap1Inf.map_σ0 x, f.swap0Inf.map_σ0 x,
      f.rot.map_σ0 x, f.rotInv.map_σ0 x]
  map_σ1' x := by
    rcases Equiv.Perm.fin_three_cases ρ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [reindexBranchPoints_one, reindexBranchPoints_swap_zero_one,
        reindexBranchPoints_swap_one_two, reindexBranchPoints_swap_zero_two,
        reindexBranchPoints_finRotate, reindexBranchPoints_finRotate_inv]
    exacts [f.map_σ1 x, f.swap01.map_σ1 x, f.swap1Inf.map_σ1 x, f.swap0Inf.map_σ1 x,
      f.rot.map_σ1 x, f.rotInv.map_σ1 x]

/-- `f.reindexBranchPoints ρ` has the same underlying sheet map as `f`. -/
@[simp] theorem Hom.coe_reindexBranchPoints (f : Hom t s) (ρ : Perm (Fin 3)) :
    (f.reindexBranchPoints ρ : Fin m → Fin n) = f := rfl

/-- Any covering isomorphism between triples of degrees `m` and `n` forces `m = n`. -/
theorem Iso.degree_eq {t : PermutationTriple m} {s : PermutationTriple n} (e : Iso t s) :
    m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv

/-- If `Iso t s` is nonempty, then `m = n`. -/
theorem degree_eq_of_nonempty_iso {t : PermutationTriple m} {s : PermutationTriple n}
    (h : Nonempty (Iso t s)) : m = n := let ⟨e⟩ := h; e.degree_eq

/-- Transporting `t` along `e : Fin m ≃ Fin n` yields a covering isomorphism `t → transport e t`. -/
@[expose] def Iso.ofTransport (e : Fin m ≃ Fin n) (t : PermutationTriple m) :
    Iso t (transport e t) :=
  ⟨e, fun x ↦ by rw [transport_apply_σ0]; simp, fun x ↦ by rw [transport_apply_σ1]; simp⟩

/-- The underlying sheet equivalence of `Iso.ofTransport e t` is `e`. -/
@[simp] theorem Iso.ofTransport_toEquiv (e : Fin m ≃ Fin n) (t : PermutationTriple m) :
    (Iso.ofTransport e t).toEquiv = e := rfl

/-- Pointwise evaluation of `Iso.ofTransport e t` on a sheet `x : Fin m`. -/
@[simp, grind =] theorem Iso.ofTransport_apply (e : Fin m ≃ Fin n) (t : PermutationTriple m)
    (x : Fin m) : Iso.ofTransport e t x = e x := rfl

/-- Pointwise evaluation of `(Iso.ofTransport e t).symm` on a sheet `y : Fin n`. -/
@[simp, grind =] theorem Iso.ofTransport_symm_apply (e : Fin m ≃ Fin n) (t : PermutationTriple m)
    (y : Fin n) : (Iso.ofTransport e t).symm y = e.symm y := rfl

/-- Sheet relabeling by `τ : Perm (Fin n)` yields a covering isomorphism `t → τ • t`. -/
@[expose] def Iso.ofSmul (τ : Perm (Fin n)) (t : PermutationTriple n) : Iso t (τ • t) :=
  ⟨τ, fun x ↦ by rw [smul_σ0]; simp, fun x ↦ by rw [smul_σ1]; simp⟩

/-- The underlying sheet permutation of `Iso.ofSmul τ t` is `τ`. -/
@[simp] theorem Iso.ofSmul_toEquiv (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (Iso.ofSmul τ t).toEquiv = τ := rfl

/-- Pointwise evaluation of `Iso.ofSmul τ t` on a sheet `x : Fin n`. -/
@[simp, grind =] theorem Iso.ofSmul_apply (τ : Perm (Fin n)) (t : PermutationTriple n)
    (x : Fin n) : Iso.ofSmul τ t x = τ x := rfl

/-- Pointwise evaluation of `(Iso.ofSmul τ t).symm` on a sheet `y : Fin n`. -/
@[simp, grind =] theorem Iso.ofSmul_symm_apply (τ : Perm (Fin n)) (t : PermutationTriple n)
    (y : Fin n) : (Iso.ofSmul τ t).symm y = τ.symm y := rfl

/-- Any covering isomorphism `e : Iso t t'` exhibits `t'` as the relabeling `e.toEquiv • t`. -/
theorem Iso.smul_eq {t t' : PermutationTriple n} (e : Iso t t') : e.toEquiv • t = t' :=
  ext_of_two
    (Equiv.ext fun x ↦ by
      rw [smul_σ0, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Iso.coe_toEquiv, e.map_σ0]
      exact congrArg t'.σ0 (e.apply_symm_apply x))
    (Equiv.ext fun x ↦ by
      rw [smul_σ1, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Iso.coe_toEquiv, e.map_σ1]
      exact congrArg t'.σ1 (e.apply_symm_apply x))

/-- Two degree-`n` triples admit a covering isomorphism if and only if `Equivalent t t'`. -/
theorem nonempty_iso_iff_equivalent {t t' : PermutationTriple n} :
    Nonempty (Iso t t') ↔ Equivalent t t' := by
  rw [equivalent_iff_exists_smul_eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.toEquiv, e.smul_eq⟩, fun ⟨τ, hτ⟩ ↦ ⟨hτ ▸ Iso.ofSmul τ t⟩⟩

/-! ### 3. Surjectivity, unique lifting rigidity, uniform fibers, and deck automorphisms -/

/-- Every element of `t.monodromyGroup` is intertwined along `f : Hom t s` with an element of
`s.monodromyGroup`. -/
theorem Hom.exists_mem_monodromyGroup_semiconj (f : Hom t s) {g : Perm (Fin m)}
    (hg : g ∈ t.monodromyGroup) : ∃ h ∈ s.monodromyGroup, ∀ x, f (g x) = h (f x) := by
  rw [← t.closure_pair_eq_monodromyGroup] at hg
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∃ h ∈ s.monodromyGroup, ∀ x, f (g x) = h (f x))
    (fun g hg ↦ ?_) ⟨1, one_mem _, fun _ ↦ rfl⟩
    (fun g₁ g₂ _ _ ⟨h₁, hh₁, hf₁⟩ ⟨h₂, hh₂, hf₂⟩ ↦
      ⟨h₁ * h₂, mul_mem hh₁ hh₂, fun x ↦ by rw [Perm.mul_apply, hf₁, hf₂, Perm.mul_apply]⟩)
    (fun g _ ⟨h, hh, hf⟩ ↦ ⟨h⁻¹, inv_mem hh, fun x ↦ h.injective <| by
      rw [Perm.inv_def, Perm.inv_def, apply_symm_apply, ← hf, apply_symm_apply]⟩) hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · exact ⟨s.σ0, s.σ0_mem_monodromyGroup, f.map_σ0⟩
  · rw [Set.mem_singleton_iff] at hg; subst hg; exact ⟨s.σ1, s.σ1_mem_monodromyGroup, f.map_σ1⟩

/-- The image `Set.range f` of `f : Hom t s` is invariant under every `h ∈ s.monodromyGroup`. -/
theorem Hom.apply_mem_range_iff_of_mem_monodromyGroup (f : Hom t s) {h : Perm (Fin n)}
    (hh : h ∈ s.monodromyGroup) (y : Fin n) : h y ∈ Set.range f ↔ y ∈ Set.range f := by
  have h0 : ∀ z : Fin n, (s.σ0 z ∈ Set.range f) = (z ∈ Set.range f) := fun z ↦ propext
    ⟨fun ⟨x, hx⟩ ↦ ⟨t.σ0.symm x, by rw [f.map_σ0_symm, hx, symm_apply_apply]⟩,
      fun ⟨x, hx⟩ ↦ ⟨t.σ0 x, by rw [f.map_σ0, hx]⟩⟩
  have h1 : ∀ z : Fin n, (s.σ1 z ∈ Set.range f) = (z ∈ Set.range f) := fun z ↦ propext
    ⟨fun ⟨x, hx⟩ ↦ ⟨t.σ1.symm x, by rw [f.map_σ1_symm, hx, symm_apply_apply]⟩,
      fun ⟨x, hx⟩ ↦ ⟨t.σ1 x, by rw [f.map_σ1, hx]⟩⟩
  exact Iff.of_eq (s.apply_eq_of_mem_monodromyGroup (f := fun z ↦ z ∈ Set.range f) h0 h1 hh y)

/-- **Automatic surjectivity.** Every covering morphism from a nonempty-sheeted triple (`m ≠ 0`)
to a connected triple `s` is surjective. -/
theorem Hom.surjective_of_isConnected (hm : m ≠ 0) (hs : s.IsConnected) (f : Hom t s) :
    Function.Surjective f := by
  intro y
  let x₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  obtain ⟨h, hh⟩ := hs.isPretransitive.exists_smul_eq (f x₀) y
  have hmem := (f.apply_mem_range_iff_of_mem_monodromyGroup h.2 (f x₀)).mpr ⟨x₀, rfl⟩
  rw [Subgroup.smul_def, Perm.smul_def] at hh; rwa [hh] at hmem

/-- **Unique lifting rigidity.** For pretransitive `t`, two covering morphisms agreeing at one
sheet `x₀` are equal everywhere. -/
theorem Hom.eq_of_apply_eq (ht : IsPretransitive t.monodromyGroup (Fin m)) {f g : Hom t s}
    {x₀ : Fin m} (hx : f x₀ = g x₀) : f = g := by
  have h0 : ∀ x : Fin m, (f (t.σ0 x) = g (t.σ0 x)) = (f x = g x) := fun x ↦ propext <| by
    rw [f.map_σ0, g.map_σ0, s.σ0.injective.eq_iff]
  have h1 : ∀ x : Fin m, (f (t.σ1 x) = g (t.σ1 x)) = (f x = g x) := fun x ↦ propext <| by
    rw [f.map_σ1, g.map_σ1, s.σ1.injective.eq_iff]
  refine Hom.ext fun x ↦ ?_
  obtain ⟨γ, rfl⟩ := ht.exists_smul_eq x₀ x
  exact (Iff.of_eq (t.apply_eq_of_mem_monodromyGroup (f := fun z ↦ f z = g z) h0 h1 γ.2 x₀)).mpr hx

/-- Evaluation of `Hom t s` at any base sheet `x₀` is injective when `t` is pretransitive. -/
theorem Hom.eval_injective (ht : IsPretransitive t.monodromyGroup (Fin m)) (x₀ : Fin m) :
    Function.Injective (fun f : Hom t s ↦ f x₀) := fun _ _ h ↦ Hom.eq_of_apply_eq ht h

/-- From a connected triple `t` to any degree-`n` triple `s`, `Fintype.card (Hom t s) ≤ n`. -/
theorem card_hom_le_of_isConnected (ht : t.IsConnected) : Fintype.card (Hom t s) ≤ n := by
  let x₀ : Fin m := ⟨0, Nat.pos_of_ne_zero ht.ne_zero⟩
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (fun f : Hom t s ↦ f x₀) (Hom.eval_injective ht.isPretransitive x₀)

/-- Monodromy `t.σ0` restricts along `f : Hom t s` to a bijection on fibers `y ↦ s.σ0 y`. -/
@[expose] def Hom.fiberEquivσ0 (f : Hom t s) (y : Fin n) :
    {x : Fin m // f x = y} ≃ {x : Fin m // f x = s.σ0 y} :=
  ⟨fun x ↦ ⟨t.σ0 x.1, by rw [f.map_σ0, x.2]⟩,
   fun z ↦ ⟨t.σ0.symm z.1, by rw [f.map_σ0_symm, z.2, symm_apply_apply]⟩,
   fun x ↦ Subtype.ext (t.σ0.symm_apply_apply x.1),
   fun z ↦ Subtype.ext (t.σ0.apply_symm_apply z.1)⟩

/-- Underlying sheet image of `f.fiberEquivσ0 y x` is `t.σ0 x.1`. -/
@[simp, grind =] theorem Hom.coe_fiberEquivσ0_apply (f : Hom t s) (y : Fin n)
    (x : {x : Fin m // f x = y}) : (f.fiberEquivσ0 y x : Fin m) = t.σ0 x.1 := rfl

/-- Underlying sheet image of `(f.fiberEquivσ0 y).symm z` is `t.σ0.symm z.1`. -/
@[simp, grind =] theorem Hom.coe_fiberEquivσ0_symm_apply (f : Hom t s) (y : Fin n)
    (z : {x : Fin m // f x = s.σ0 y}) : ((f.fiberEquivσ0 y).symm z : Fin m) = t.σ0.symm z.1 := rfl

/-- Monodromy `t.σ1` restricts along `f : Hom t s` to a bijection on fibers `y ↦ s.σ1 y`. -/
@[expose] def Hom.fiberEquivσ1 (f : Hom t s) (y : Fin n) :
    {x : Fin m // f x = y} ≃ {x : Fin m // f x = s.σ1 y} :=
  ⟨fun x ↦ ⟨t.σ1 x.1, by rw [f.map_σ1, x.2]⟩,
   fun z ↦ ⟨t.σ1.symm z.1, by rw [f.map_σ1_symm, z.2, symm_apply_apply]⟩,
   fun x ↦ Subtype.ext (t.σ1.symm_apply_apply x.1),
   fun z ↦ Subtype.ext (t.σ1.apply_symm_apply z.1)⟩

/-- Underlying sheet image of `f.fiberEquivσ1 y x` is `t.σ1 x.1`. -/
@[simp, grind =] theorem Hom.coe_fiberEquivσ1_apply (f : Hom t s) (y : Fin n)
    (x : {x : Fin m // f x = y}) : (f.fiberEquivσ1 y x : Fin m) = t.σ1 x.1 := rfl

/-- Underlying sheet image of `(f.fiberEquivσ1 y).symm z` is `t.σ1.symm z.1`. -/
@[simp, grind =] theorem Hom.coe_fiberEquivσ1_symm_apply (f : Hom t s) (y : Fin n)
    (z : {x : Fin m // f x = s.σ1 y}) : ((f.fiberEquivσ1 y).symm z : Fin m) = t.σ1.symm z.1 := rfl

/-- Fiber cardinalities `(f ⁻¹' {y}).ncard` are invariant under `s.monodromyGroup`. -/
theorem Hom.ncard_preimage_singleton_apply_eq_of_mem_monodromyGroup (f : Hom t s)
    {h : Perm (Fin n)} (hh : h ∈ s.monodromyGroup) (y : Fin n) :
    (f ⁻¹' {h y}).ncard = (f ⁻¹' {y}).ncard := by
  have hncard : ∀ z : Fin n, (f ⁻¹' {z}).ncard = Nat.card {x : Fin m // f x = z} := fun z ↦
    (Nat.card_coe_set_eq (f ⁻¹' {z})).symm
  have h0 : ∀ z : Fin n, (f ⁻¹' {s.σ0 z}).ncard = (f ⁻¹' {z}).ncard := fun z ↦ by
    rw [hncard, hncard]; exact (Nat.card_congr (f.fiberEquivσ0 z)).symm
  have h1 : ∀ z : Fin n, (f ⁻¹' {s.σ1 z}).ncard = (f ⁻¹' {z}).ncard := fun z ↦ by
    rw [hncard, hncard]; exact (Nat.card_congr (f.fiberEquivσ1 z)).symm
  exact s.apply_eq_of_mem_monodromyGroup (f := fun z ↦ (f ⁻¹' {z}).ncard) h0 h1 hh y

/-- Fiber cardinalities `(f ⁻¹' {y}).ncard` are constant along `s.monodromyGroup`-orbits. -/
theorem Hom.ncard_preimage_singleton_eq_of_mem_orbit (f : Hom t s) {y y' : Fin n}
    (hy : y' ∈ orbit s.monodromyGroup y) : (f ⁻¹' {y'}).ncard = (f ⁻¹' {y}).ncard := by
  obtain ⟨h, rfl⟩ := mem_orbit_iff.mp hy
  exact f.ncard_preimage_singleton_apply_eq_of_mem_monodromyGroup h.2 y

/-- Every fiber `f ⁻¹' {y}` of `f : Hom t s` is a block of imprimitivity for `t.monodromyGroup`. -/
theorem Hom.isBlock_preimage_singleton (f : Hom t s) (y : Fin n) :
    IsBlock t.monodromyGroup (f ⁻¹' {y}) := by
  rw [isBlock_iff_smul_eq_or_disjoint]
  intro g
  obtain ⟨h, -, hfg⟩ := f.exists_mem_monodromyGroup_semiconj g.2
  have hsmul : g • (f ⁻¹' {y}) = f ⁻¹' {h y} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_preimage, Set.mem_singleton_iff, Subgroup.smul_def, Subgroup.coe_inv, Perm.smul_def]
    exact ⟨fun hx ↦ by rw [← hx, ← hfg ((g : Perm (Fin m))⁻¹ x), Perm.inv_def, apply_symm_apply],
      fun hx ↦ h.injective <| by
        rw [← hfg ((g : Perm (Fin m))⁻¹ x), Perm.inv_def, apply_symm_apply, hx]⟩
  rw [hsmul]
  by_cases hhy : h y = y
  · exact Or.inl (by rw [hhy])
  · exact Or.inr (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hhy (hx₁.symm.trans hx₂))

/-- Over a connected target `s`, all fibers of `f : Hom t s` have equal cardinality. -/
theorem Hom.ncard_preimage_singleton_eq_of_isConnected (hs : s.IsConnected) (f : Hom t s)
    (y y' : Fin n) : (f ⁻¹' {y}).ncard = (f ⁻¹' {y'}).ncard := by
  obtain ⟨h, hh⟩ := hs.isPretransitive.exists_smul_eq y' y
  exact f.ncard_preimage_singleton_eq_of_mem_orbit ⟨h, hh⟩

/-- **Uniform sheet-degree formula.** Over connected `s` of degree `n`, `(f ⁻¹' {y}).ncard * n = m`
for every `f : Hom t s` and `y : Fin n`. -/
theorem Hom.ncard_preimage_singleton_mul_eq (hs : s.IsConnected) (f : Hom t s) (y : Fin n) :
    (f ⁻¹' {y}).ncard * n = m := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := f) (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n)))
    (fun _ _ ↦ Finset.mem_univ _)
  have hfilter : ∀ y' : Fin n,
      (Finset.univ.filter (fun x : Fin m ↦ f x = y')).card = (f ⁻¹' {y}).ncard := fun y' ↦ by
    have hfib : ({x : Fin m | f x = y'}.toFinset).card = (f ⁻¹' {y}).ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact f.ncard_preimage_singleton_eq_of_isConnected hs y' y
    rw [← hfib]; congr 1; ext x; simp
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  calc (f ⁻¹' {y}).ncard * n
      = ∑ y' : Fin n, (Finset.univ.filter (fun x : Fin m ↦ f x = y')).card := by
          simp_rw [hfilter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_comm]
    _ = m := hsum.symm

/-- When `m ≠ 0` and `s` is connected, every fiber of `f : Hom t s` has positive cardinality. -/
theorem Hom.ncard_preimage_singleton_pos (hm : m ≠ 0) (hs : s.IsConnected) (f : Hom t s)
    (y : Fin n) : 0 < (f ⁻¹' {y}).ncard := by
  obtain ⟨x, hx⟩ := f.surjective_of_isConnected hm hs y
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩

/-- **Sheet-degree divisibility.** If `m ≠ 0`, `s` is connected, and `Hom t s` is nonempty, then
`n ∣ m`. -/
theorem dvd_of_nonempty_hom (hm : m ≠ 0) (hs : s.IsConnected) (hne : Nonempty (Hom t s)) :
    n ∣ m := by
  obtain ⟨f⟩ := hne
  let x₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  refine ⟨(f ⁻¹' {f x₀}).ncard, ?_⟩
  rw [mul_comm]; exact (f.ncard_preimage_singleton_mul_eq hs _).symm

/-- **Endomorphism invertibility.** Every covering endomorphism of a connected triple is
bijective. -/
theorem Hom.bijective_of_isConnected (ht : t.IsConnected) (f : Hom t t) : Function.Bijective f :=
  Finite.surjective_iff_bijective.mp (f.surjective_of_isConnected ht.ne_zero ht)

/-- For connected `t`, forgetting invertibility identifies `Iso t t` bijectively with `Hom t t`. -/
@[expose] noncomputable def Iso.toHomEquivOfIsConnected (ht : t.IsConnected) :
    Iso t t ≃ Hom t t where
  toFun e := e.toHom
  invFun f := ⟨Equiv.ofBijective f (f.bijective_of_isConnected ht), f.map_σ0, f.map_σ1⟩
  left_inv _ := Iso.ext fun _ ↦ rfl
  right_inv f := Hom.ext fun x ↦ Equiv.ofBijective_apply f (f.bijective_of_isConnected ht) x

/-- Forward evaluation of `Iso.toHomEquivOfIsConnected ht` sends `e` to `e.toHom`. -/
@[simp] theorem Iso.toHomEquivOfIsConnected_apply (ht : t.IsConnected) (e : Iso t t) :
    Iso.toHomEquivOfIsConnected ht e = e.toHom := rfl

/-- Pointwise evaluation of `(Iso.toHomEquivOfIsConnected ht).symm f` coincides with `f`. -/
@[simp] theorem Iso.coe_toHomEquivOfIsConnected_symm_apply (ht : t.IsConnected) (f : Hom t t)
    (x : Fin m) : (Iso.toHomEquivOfIsConnected ht).symm f x = f x :=
  Equiv.ofBijective_apply f (f.bijective_of_isConnected ht) x

/-- For any permutation triple `t` (connected or not), viewing self-isomorphisms as sheet
permutations defines a group isomorphism `Iso t t ≃* t.automorphismGroup`. -/
@[expose] def isoSelfMulEquivAutomorphismGroup (t : PermutationTriple m) :
    Iso t t ≃* t.automorphismGroup where
  toFun e := ⟨e.toEquiv, mem_automorphismGroup_iff.mpr
    ⟨Equiv.ext fun x ↦ by
        rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Iso.coe_toEquiv, e.map_σ0]
        exact congrArg t.σ0 (e.apply_symm_apply x),
      Equiv.ext fun x ↦ by
        rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Iso.coe_toEquiv, e.map_σ1]
        exact congrArg t.σ1 (e.apply_symm_apply x)⟩⟩
  invFun τ :=
    { toEquiv := τ.1
      map_σ0' := fun x ↦ by
        simpa only [Equiv.toFun_as_coe, Perm.mul_apply, Perm.inv_def, symm_apply_apply] using
          DFunLike.congr_fun (mem_automorphismGroup_iff.mp τ.2).1 (τ.1 x)
      map_σ1' := fun x ↦ by
        simpa only [Equiv.toFun_as_coe, Perm.mul_apply, Perm.inv_def, symm_apply_apply] using
          DFunLike.congr_fun (mem_automorphismGroup_iff.mp τ.2).2 (τ.1 x) }
  left_inv _ := Iso.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl

/-- Underlying permutation of `isoSelfMulEquivAutomorphismGroup t e` is `e.toEquiv`. -/
@[simp] theorem coe_isoSelfMulEquivAutomorphismGroup_apply (t : PermutationTriple m)
    (e : Iso t t) :
    ((isoSelfMulEquivAutomorphismGroup t e : t.automorphismGroup) : Perm (Fin m)) = e.toEquiv :=
  rfl

/-- Pointwise evaluation of `(isoSelfMulEquivAutomorphismGroup t).symm τ` coincides with `τ`. -/
@[simp] theorem isoSelfMulEquivAutomorphismGroup_symm_apply (t : PermutationTriple m)
    (τ : t.automorphismGroup) (x : Fin m) :
    (isoSelfMulEquivAutomorphismGroup t).symm τ x = (τ : Perm (Fin m)) x := rfl

/-- For connected `t`, `Fintype.card (Hom t t) = Nat.card t.automorphismGroup`. -/
theorem IsConnected.card_hom_self_eq_card_automorphismGroup (ht : t.IsConnected) :
    Fintype.card (Hom t t) = Nat.card t.automorphismGroup := by
  rw [← Fintype.card_congr (Iso.toHomEquivOfIsConnected ht), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (isoSelfMulEquivAutomorphismGroup t).toEquiv

/-- A connected degree-`m` triple `t` is regular if and only if `Fintype.card (Hom t t) = m`. -/
theorem IsConnected.isRegular_iff_card_hom_self (ht : t.IsConnected) :
    t.IsRegular ↔ Fintype.card (Hom t t) = m := by
  rw [isRegular_iff_card_automorphismGroup, ← ht.card_hom_self_eq_card_automorphismGroup,
    and_iff_right ht]

/-- When `t.monodromyGroup` acts pretransitively, `t.automorphismGroup` acts freely on `Fin m`. -/
theorem isCancelSMul_automorphismGroup (ht : IsPretransitive t.monodromyGroup (Fin m)) :
    IsCancelSMul t.automorphismGroup (Fin m) :=
  isCancelSMul_iff_stabilizer_eq_bot.mpr fun _ ↦ (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ ↦
    Subtype.ext (eq_one_of_mem_automorphismGroup_of_apply_eq ht τ.2 hτ)

end PermutationTriple

/-! ### 4. Orbit-stabilizer identity, pointed freeness, and rooted Hurwitz enumeration -/

namespace ConnectedIsoClass

variable {n : ℕ}

private theorem stabilizer_connectedTriple_eq_automorphismGroup (t : ConnectedTriple n) :
    stabilizer (Perm (Fin n)) t = t.1.automorphismGroup := by
  ext τ
  rw [mem_stabilizer_iff, Subtype.ext_iff, ConnectedTriple.coe_smul,
    PermutationTriple.mem_automorphismGroup_iff]
  exact ⟨fun h ↦ ⟨by rw [← PermutationTriple.smul_σ0, h], by rw [← PermutationTriple.smul_σ1, h]⟩,
    fun ⟨h0, h1⟩ ↦ PermutationTriple.ext_of_two (by rw [PermutationTriple.smul_σ0, h0])
      (by rw [PermutationTriple.smul_σ1, h1])⟩

/-- **Class orbit-stabilizer identity.** For every connected degree-`n` triple `t`,
`(mk t).orbitFinset.card * Nat.card t.1.automorphismGroup = n.factorial`. -/
theorem card_orbitFinset_mul_card_automorphismGroup (t : ConnectedTriple n) :
    (mk t).orbitFinset.card * Nat.card t.1.automorphismGroup = n.factorial := by
  classical
  have horb : ((mk t).orbitFinset : Set (ConnectedTriple n)) = orbit (Perm (Fin n)) t := by
    ext u; simp [orbitFinset_mk, mem_orbit_iff]
  have hcard_orb : (mk t).orbitFinset.card = Fintype.card (orbit (Perm (Fin n)) t) := by
    rw [← Set.ncard_coe_finset, horb, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hcard_aut :
      Nat.card t.1.automorphismGroup = Fintype.card (stabilizer (Perm (Fin n)) t) := by
    rw [← stabilizer_connectedTriple_eq_automorphismGroup, Nat.card_eq_fintype_card]
  rw [hcard_orb, hcard_aut, card_orbit_mul_card_stabilizer_eq_card_group (Perm (Fin n)) t,
    Fintype.card_perm, Fintype.card_fin]

end ConnectedIsoClass

/-- The diagonal action of `Perm (Fin n)` on `ConnectedTriple n × Fin n` is free. -/
@[instance] theorem isCancelSMul_connectedTriple_prod {n : ℕ} :
    IsCancelSMul (Perm (Fin n)) (ConnectedTriple n × Fin n) := by
  refine isCancelSMul_iff_stabilizer_eq_bot.mpr fun p ↦
    (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ ↦ ?_
  rw [mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq, Subtype.ext_iff,
    ConnectedTriple.coe_smul, Perm.smul_def] at hτ
  have hmem : τ ∈ p.1.1.automorphismGroup := PermutationTriple.mem_automorphismGroup_iff.mpr
    ⟨by rw [← PermutationTriple.smul_σ0, hτ.1], by rw [← PermutationTriple.smul_σ1, hτ.1]⟩
  exact PermutationTriple.eq_one_of_mem_automorphismGroup_of_apply_eq
    p.1.2.isPretransitive hmem hτ.2

/-- Every point stabilizer `stabilizer (Perm (Fin n)) i` acts freely on `ConnectedTriple n`. -/
@[instance] theorem isCancelSMul_stabilizer_connectedTriple {n : ℕ} (i : Fin n) :
    IsCancelSMul (stabilizer (Perm (Fin n)) i) (ConnectedTriple n) :=
  isCancelSMul_iff_stabilizer_eq_bot.mpr fun t ↦ (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ ↦
    Subtype.ext <| IsCancelSMul.eq_one_of_smul (x := (t, i))
      (Prod.ext hτ (mem_stabilizer_iff.mp τ.2))

namespace MarkedIsoClass

variable {n : ℕ}

/-- The diagonal relabeling orbit of a marked connected class, as a computable finset. -/
@[expose] def orbitFinset (c : MarkedIsoClass n) : Finset (ConnectedTriple n × Fin n) :=
  c.lift (fun t i ↦ (Finset.univ : Finset (Perm (Fin n))).image (fun τ ↦ (τ • t, τ i)))
    fun σ t i ↦ by
      ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ * σ, by simpa only [mul_smul, Perm.mul_apply] using hτ⟩,
        fun ⟨τ, hτ⟩ ↦ ⟨τ * σ⁻¹, by
          rw [mul_smul, inv_smul_smul, Perm.mul_apply, Perm.inv_def, symm_apply_apply]; exact hτ⟩⟩

/-- The diagonal relabeling orbit of `mk t i` is the image of `(t, i)` under `Perm (Fin n)`. -/
@[simp] theorem orbitFinset_mk (t : ConnectedTriple n) (i : Fin n) :
    (mk t i).orbitFinset = (Finset.univ : Finset (Perm (Fin n))).image (fun τ ↦ (τ • t, τ i)) :=
  lift_mk _ _ t i

/-- A pointed triple `(t, i)` lies in `c.orbitFinset` if and only if `mk t i = c`. -/
@[simp] theorem mem_orbitFinset {t : ConnectedTriple n} {i : Fin n} {c : MarkedIsoClass n} :
    (t, i) ∈ c.orbitFinset ↔ mk t i = c := by
  obtain ⟨t', i', rfl⟩ := mk_surjective c
  rw [orbitFinset_mk, mk_eq_mk_iff_exists_smul]; simp [Prod.ext_iff]

/-- Distinct marked connected classes have distinct diagonal relabeling orbits. -/
theorem orbitFinset_injective :
    Function.Injective (orbitFinset : MarkedIsoClass n → Finset (ConnectedTriple n × Fin n)) := by
  intro c c' h; obtain ⟨t, i, rfl⟩ := mk_surjective c
  exact mem_orbitFinset.mp (h ▸ mem_orbitFinset.mpr rfl)

/-- Marked connected isomorphism classes of degree `n` form a finite type. -/
instance instFintype : Fintype (MarkedIsoClass n) :=
  ⟨(Finset.univ : Finset (ConnectedTriple n × Fin n)).image (fun p ↦ mk p.1 p.2), fun c ↦ by
    obtain ⟨t, i, rfl⟩ := mk_surjective c
    exact Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ _, rfl⟩⟩

/-- **Rooted Hurwitz count.** For `n ≠ 0`, `(n - 1)! * |MarkedIsoClass n|` equals
`Fintype.card (ConnectedTriple n)`. -/
theorem factorial_pred_mul_card (hn : n ≠ 0) :
    (n - 1).factorial * Fintype.card (MarkedIsoClass n) = Fintype.card (ConnectedTriple n) := by
  classical
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let G₀ := stabilizer (Perm (Fin n)) i₀
  have horb_univ : orbit (Perm (Fin n)) i₀ = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ mem_orbit_iff.mpr ⟨Equiv.swap i₀ j, by simp⟩
  have hcard_orb : Fintype.card (orbit (Perm (Fin n)) i₀) = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, horb_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hstab_mul := card_orbit_mul_card_stabilizer_eq_card_group (Perm (Fin n)) i₀
  rw [hcard_orb, Fintype.card_perm, Fintype.card_fin] at hstab_mul
  have hn_succ : n = (n - 1) + 1 := (Nat.succ_pred_eq_of_ne_zero hn).symm
  have hfact : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [hn_succ]; rw [Nat.factorial_succ, ← hn_succ]
  have hcard_G₀ : Fintype.card G₀ = (n - 1).factorial :=
    Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) (hstab_mul.trans hfact)
  let eqv : ConnectedTriple n ≃ MarkedIsoClass n × G₀ :=
    (selfEquivOrbitsQuotientProd (G := G₀) (X := ConnectedTriple n)
      IsCancelSMul.stabilizer_eq_bot).trans (Equiv.prodCongrLeft fun _ ↦ stabilizerEquiv i₀)
  calc (n - 1).factorial * Fintype.card (MarkedIsoClass n)
      = Fintype.card (MarkedIsoClass n) * Fintype.card G₀ := by rw [hcard_G₀, mul_comm]
    _ = Fintype.card (MarkedIsoClass n × G₀) := (Fintype.card_prod _ _).symm
    _ = Fintype.card (ConnectedTriple n) := (Fintype.card_congr eqv).symm

/-- For `n ≠ 0`, `(n - 1)!` divides `Fintype.card (ConnectedTriple n)`. -/
theorem factorial_pred_dvd_card_connectedTriple (hn : n ≠ 0) :
    (n - 1).factorial ∣ Fintype.card (ConnectedTriple n) :=
  ⟨Fintype.card (MarkedIsoClass n), by rw [← factorial_pred_mul_card hn]⟩

private def forgetFiberMap (t : ConnectedTriple n) :
    orbitRel.Quotient t.1.automorphismGroup (Fin n) →
      {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk t} :=
  Quotient.lift (fun i ↦ ⟨mk t i, forget_mk t i⟩) fun i i' h ↦ by
    obtain ⟨τ, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    apply Subtype.ext
    have hτt : (τ : Perm (Fin n)) • t = t := by
      apply Subtype.ext; rw [ConnectedTriple.coe_smul]
      obtain ⟨h0, h1⟩ := PermutationTriple.mem_automorphismGroup_iff.mp τ.2
      exact PermutationTriple.ext_of_two (by rw [PermutationTriple.smul_σ0, h0])
        (by rw [PermutationTriple.smul_σ1, h1])
    exact mk_eq_mk_iff_exists_smul.mpr ⟨τ.1, hτt, rfl⟩

private theorem forgetFiberMap_bijective (t : ConnectedTriple n) :
    Function.Bijective (forgetFiberMap t) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn' with | h i => ?_
    induction q₂ using Quotient.inductionOn' with | h i' => ?_
    obtain ⟨τ, hτt, hτi⟩ := mk_eq_mk_iff_exists_smul.mp (congrArg Subtype.val h)
    have hcoe : τ • t.1 = t.1 := congrArg Subtype.val hτt
    have hτmem : τ ∈ t.1.automorphismGroup := PermutationTriple.mem_automorphismGroup_iff.mpr
      ⟨by rw [← PermutationTriple.smul_σ0, hcoe], by rw [← PermutationTriple.smul_σ1, hcoe]⟩
    exact Quotient.sound' (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨⟨τ, hτmem⟩, hτi⟩))
  · obtain ⟨s, j, rfl⟩ := mk_surjective μ
    rw [forget_mk] at hμ
    obtain ⟨ρ, hρ⟩ := ConnectedIsoClass.mk_eq_mk_iff_exists_smul.mp hμ.symm
    refine ⟨Quotient.mk'' (ρ j), Subtype.ext ?_⟩
    dsimp only [forgetFiberMap, Quotient.lift_mk]; rw [← hρ, mk_smul]

/-- **Marked forgetful fiber identification.** The fiber of `MarkedIsoClass.forget` over
`ConnectedIsoClass.mk t` corresponds bijectively to `Fin n` modulo `t.1.automorphismGroup`. -/
noncomputable def forgetFiberEquiv (t : ConnectedTriple n) :
    {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk t} ≃
      orbitRel.Quotient t.1.automorphismGroup (Fin n) :=
  (Equiv.ofBijective (forgetFiberMap t) (forgetFiberMap_bijective t)).symm

/-- `(forgetFiberEquiv t).symm` sends the deck orbit of `i` to the marked class `mk t i`. -/
@[simp] theorem forgetFiberEquiv_symm_mk (t : ConnectedTriple n) (i : Fin n) :
    (forgetFiberEquiv t).symm (Quotient.mk'' i) = ⟨mk t i, forget_mk t i⟩ :=
  Equiv.ofBijective_apply (forgetFiberMap t) (forgetFiberMap_bijective t) (Quotient.mk'' i)

/-- `forgetFiberEquiv t` sends the marked class `mk t i` to the deck orbit of `i`. -/
@[simp] theorem forgetFiberEquiv_mk (t : ConnectedTriple n) (i : Fin n) :
    forgetFiberEquiv t ⟨mk t i, forget_mk t i⟩ = Quotient.mk'' i :=
  (forgetFiberEquiv t).symm.injective (by rw [Equiv.symm_apply_apply, forgetFiberEquiv_symm_mk])

/-- **Marked fiber-size identity.** The forgetful fiber cardinality over `ConnectedIsoClass.mk t`
times `Nat.card t.1.automorphismGroup` equals `n`. -/
theorem card_forgetFiber_mul_card_automorphismGroup (t : ConnectedTriple n) :
    Fintype.card {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk t} *
      Nat.card t.1.automorphismGroup = n := by
  have : IsCancelSMul t.1.automorphismGroup (Fin n) :=
    PermutationTriple.isCancelSMul_automorphismGroup t.2.isPretransitive
  let eqv : Fin n ≃
      {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk t} × t.1.automorphismGroup :=
    (selfEquivOrbitsQuotientProd (G := t.1.automorphismGroup) (X := Fin n)
      IsCancelSMul.stabilizer_eq_bot).trans (Equiv.prodCongrLeft fun _ ↦ (forgetFiberEquiv t).symm)
  have hcard := Nat.card_congr eqv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_prod, Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

/-- A connected triple `t` is regular if and only if its class lifts to a unique marked class. -/
theorem card_forgetFiber_eq_one_iff_isRegular (t : ConnectedTriple n) :
    Fintype.card {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk t} = 1 ↔
      t.1.IsRegular := by
  have hmul := card_forgetFiber_mul_card_automorphismGroup t
  rw [PermutationTriple.isRegular_iff_card_automorphismGroup, and_iff_right t.2]
  exact ⟨fun h1 ↦ by rwa [h1, one_mul] at hmul, fun hn ↦ by
    rw [hn] at hmul
    exact Nat.mul_right_cancel (Nat.pos_of_ne_zero t.2.ne_zero) (hmul.trans (one_mul n).symm)⟩

/-- A connected degree-`n` triple `t` has trivial deck group if and only if its class lifts to `n`
marked classes. -/
theorem card_forgetFiber_eq_iff_automorphismGroup_eq_bot (t : ConnectedTriple n) :
    Fintype.card {μ : MarkedIsoClass n // μ.forget = ConnectedIsoClass.mk t} = n ↔
      t.1.automorphismGroup = ⊥ := by
  have hmul := card_forgetFiber_mul_card_automorphismGroup t
  rw [← Subgroup.card_eq_one]
  exact ⟨fun hn ↦ by
      rw [hn] at hmul
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero t.2.ne_zero) (hmul.trans (mul_one n).symm),
    fun h1 ↦ by rwa [h1, mul_one] at hmul⟩

end MarkedIsoClass

/-! ### 5. Nontrivial covering and deck-symmetry witnesses -/

namespace PermutationTriple

/-- `s3Triple` is rigid: its only covering endomorphism is `Hom.id s3Triple`. -/
theorem card_hom_self_s3Triple : Fintype.card (Hom s3Triple s3Triple) = 1 := by
  rw [isConnected_s3Triple.card_hom_self_eq_card_automorphismGroup, automorphismGroup_s3Triple,
    Subgroup.card_bot]

/-- The isomorphism class of `s3Triple` contains `6` labeled connected degree-`3` triples. -/
theorem card_orbitFinset_s3Triple :
    (ConnectedIsoClass.mk ⟨s3Triple, isConnected_s3Triple⟩).orbitFinset.card = 6 := by
  have h := ConnectedIsoClass.card_orbitFinset_mul_card_automorphismGroup
    ⟨s3Triple, isConnected_s3Triple⟩
  rwa [automorphismGroup_s3Triple, Subgroup.card_bot, mul_one] at h

/-- The isomorphism class of `s3Triple` lifts to `3` distinct marked connected classes. -/
theorem card_forgetFiber_s3Triple : Fintype.card {μ : MarkedIsoClass 3 //
    μ.forget = ConnectedIsoClass.mk ⟨s3Triple, isConnected_s3Triple⟩} = 3 :=
  (MarkedIsoClass.card_forgetFiber_eq_iff_automorphismGroup_eq_bot _).mpr automorphismGroup_s3Triple

/-- `cyclicTriple 3` is regular and admits `3` covering endomorphisms. -/
theorem card_hom_self_cyclicTriple_three :
    Fintype.card (Hom (cyclicTriple 3) (cyclicTriple 3)) = 3 :=
  ((isConnected_cyclicTriple_iff.mpr three_ne_zero).isRegular_iff_card_hom_self).mp
    (isRegular_cyclicTriple three_ne_zero)

/-- The isomorphism class of `cyclicTriple 3` contains `2` labeled connected degree-`3` triples. -/
theorem card_orbitFinset_cyclicTriple_three :
    (ConnectedIsoClass.mk
      ⟨cyclicTriple 3, isConnected_cyclicTriple_iff.mpr three_ne_zero⟩).orbitFinset.card = 2 := by
  have h := ConnectedIsoClass.card_orbitFinset_mul_card_automorphismGroup
    ⟨cyclicTriple 3, isConnected_cyclicTriple_iff.mpr three_ne_zero⟩
  have haut := (isRegular_iff_card_automorphismGroup.mp (isRegular_cyclicTriple three_ne_zero)).2
  have hfact : (3).factorial = 6 := by decide
  rw [haut, hfact] at h; omega

/-- The isomorphism class of `cyclicTriple 3` lifts to a unique marked connected class. -/
theorem card_forgetFiber_cyclicTriple_three : Fintype.card {μ : MarkedIsoClass 3 //
    μ.forget = ConnectedIsoClass.mk
      ⟨cyclicTriple 3, isConnected_cyclicTriple_iff.mpr three_ne_zero⟩} = 1 :=
  (MarkedIsoClass.card_forgetFiber_eq_one_iff_isRegular _).mpr
    (isRegular_cyclicTriple three_ne_zero)

/-- No covering morphism exists from `cyclicTriple 3` to `s3Triple`. -/
theorem isEmpty_hom_cyclicTriple_three_s3Triple : IsEmpty (Hom (cyclicTriple 3) s3Triple) :=
  ⟨fun f ↦ by
    obtain ⟨x, hx⟩ := f.surjective_of_isConnected three_ne_zero isConnected_s3Triple 0
    have h1 := f.map_σ1 x
    rw [cyclicTriple_σ1, Perm.one_apply, hx, s3Triple_σ1, swap_apply_left] at h1
    exact absurd h1 (by decide)⟩

/-- Every fiber of the degree-`2` block-quotient morphism from `torusTriple` has `2` sheets. -/
theorem ncard_preimage_hom_torusTriple_blockQuotient
    (e : orbit torusTriple.monodromyGroup ({0, 2} : Set (Fin 4)) ≃ Fin 2) (y : Fin 2) :
    (Hom.ofBlockIndex isConnected_torusTriple.isPretransitive isBlock_torusTriple
      ⟨0, by simp⟩ e ⁻¹' {y}).ncard = 2 := by
  have h := (Hom.ofBlockIndex isConnected_torusTriple.isPretransitive isBlock_torusTriple
    ⟨0, by simp⟩ e).ncard_preimage_singleton_mul_eq (torusTriple.isConnected_blockQuotient _ e) y
  omega

/-- The degree-`2` block quotient of `torusTriple` by `{0, 2}` has genus `0`. -/
theorem genus_blockQuotient_torusTriple
    (e : orbit torusTriple.monodromyGroup ({0, 2} : Set (Fin 4)) ≃ Fin 2) :
    (torusTriple.blockQuotient {0, 2} e).genus = 0 := by
  have hrot : ofTwo (Equiv.swap (0 : Fin 2) 1) (Equiv.swap 0 1) = chebyshevTriple.rot :=
    ext_of_two (by simp) (by simp)
  rw [blockQuotient_torusTriple e, hrot, genus_rot, genus_chebyshevTriple]

/-- No covering isomorphism exists from `torusTriple` onto its degree-`2` block quotient. -/
theorem isEmpty_iso_torusTriple_blockQuotient
    (e : orbit torusTriple.monodromyGroup ({0, 2} : Set (Fin 4)) ≃ Fin 2) :
    IsEmpty (Iso torusTriple (torusTriple.blockQuotient {0, 2} e)) :=
  ⟨fun φ ↦ by have h := φ.degree_eq; omega⟩

/-- `torusTriple` admits a surjective non-isomorphic covering morphism onto a connected genus-`0`
degree-`2` triple with uniform `2`-element fibers. -/
theorem exists_surjective_hom_torusTriple :
    ∃ (s : PermutationTriple 2) (f : Hom torusTriple s),
      s.IsConnected ∧ s.genus = 0 ∧ Function.Surjective f ∧ IsEmpty (Iso torusTriple s) ∧
        ∀ y : Fin 2, (f ⁻¹' {y}).ncard = 2 := by
  let e := Finite.equivFinOfCardEq card_orbit_torusTriple
  exact ⟨torusTriple.blockQuotient {0, 2} e,
    Hom.ofBlockIndex isConnected_torusTriple.isPretransitive isBlock_torusTriple ⟨0, by simp⟩ e,
    torusTriple.isConnected_blockQuotient {0, 2} e, genus_blockQuotient_torusTriple e,
    Hom.ofBlockIndex_surjective isConnected_torusTriple.isPretransitive isBlock_torusTriple
      ⟨0, by simp⟩ e,
    isEmpty_iso_torusTriple_blockQuotient e, ncard_preimage_hom_torusTriple_blockQuotient e⟩

end PermutationTriple

end TauCeti
