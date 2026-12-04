module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.Morita.Context.Examples
public import PaperLib.RingTheory.Morita.Context.MoritaOne
public import PaperLib.RingTheory.Morita.Invariants
public import PaperLib.RingTheory.SimpleRing.Corner
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Morita.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Module
public import TauCeti.RingTheory.Morita.Corner

import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Strict Morita Contexts, Block Decomposition Invariance, and Green Condensation

This module packages strict Morita contexts between unital rings `R` and `S` in the namespace
`ModularRep`, develops Morita invariance of centers, two-sided ideals, ring properties, central
idempotents, and block decompositions (including block-by-block Morita cut-downs), and formalizes
full idempotents, corner rings, and Green's condensation theorem for simple modules. All results
rely only on standard Lean axioms.

## Main declarations

* `ModularRep.MoritaContext`: bundled strict Morita context `(R, S, P, Q, μ, τ)` with
  `MoritaContext.refl`, `MoritaContext.symm`, balanced tensor equivalences
  `MoritaContext.fstBalancedTensorEquiv`, `MoritaContext.sndBalancedTensorEquiv`, additive
  module-category equivalence `MoritaContext.equiv` (`toFunctor`, `invFunctor`),
  `MoritaContext.moritaEquivalence`, and `MoritaContext.isMoritaEquivalent`.
* `ModularRep.MoritaContext.centerRingEquiv`, `ModularRep.MoritaContext.center_smul_fst`,
  `ModularRep.MoritaContext.center_smul_snd`: canonical center isomorphism and bimodule
  central-action compatibility.
* `ModularRep.MoritaContext.twoSidedIdealOrderIso`, `isSimpleRing_iff`, `isSemisimpleRing_iff`,
  `isNoetherianRing_iff`, `isArtinianRing_iff`, `jacobson_eq_bot_iff`.
* `ModularRep.MoritaContext.centralIdempotentsOrderIso`, `isBlockIdempotent_map_iff`,
  `blockIdempotentEquiv`, `completeOrthogonal_blockIdempotents`, `blockCutDown`, and
  `isMoritaEquivalent_blockCorner`.
* `ModularRep.cornerRing`, `ModularRep.IsFullIdempotent`, `IsFullIdempotent.moritaContext`,
  `IsFullIdempotent.isMoritaEquivalent_cornerRing`,
  `IsFullIdempotent.moritaEquivalenceCornerRing`.
* `ModularRep.condensationModule`, `ModularRep.condensationFunctor`,
  `ModularRep.condensationLinearEquiv`, `ModularRep.isSimpleModule_condensation_of_nontrivial`,
  `ModularRep.nonempty_linearEquiv_of_condensation_linearEquiv`, and
  `ModularRep.exists_isSimpleModule_condensation_linearEquiv`.
* Concrete non-vacuity and sharpness witnesses on `Matrix (Fin 2) (Fin 2) ℚ` and `ℚ × ℚ`.
-/

public section

open CategoryTheory MulOpposite
open scoped Pointwise

universe u v v'

namespace ModularRep

/-! ### 1. Strict Morita Contexts -/

/-- A strict Morita context between unital rings `R` and `S` across an `(R, S)`-bimodule `P` and
an `(S, R)`-bimodule `Q`, defined as a `ℤ`-linear Morita pairing
`Algebra.MoritaPairing ℤ R S P Q` whose trace ideals both equal the whole ring. -/
@[expose] def MoritaContext (R S P Q : Type u) [Ring R] [Ring S]
    [AddCommGroup P] [Module R P] [Module Sᵐᵒᵖ P]
    [AddCommGroup Q] [Module S Q] [Module Rᵐᵒᵖ Q] : Type u :=
  { pairing : Algebra.MoritaPairing ℤ R S P Q // pairing.IsStrict }

private lemma algebra_int_eq {A : Type u} [Ring A] (a₁ a₂ : Algebra ℤ A) : a₁ = a₂ :=
  Algebra.algebra_ext a₁ a₂ fun n ↦
    congrFun (congrArg DFunLike.coe (RingHom.ext_int _ _)) n

private lemma isMoritaEquivalent_int_congr {A B : Type u} [Ring A] [Ring B]
    {a₁ a₂ : Algebra ℤ A} {b₁ b₂ : Algebra ℤ B}
    (h : @IsMoritaEquivalent ℤ _ A _ a₁ B _ b₁) :
    @IsMoritaEquivalent ℤ _ A _ a₂ B _ b₂ := by
  cases algebra_int_eq a₁ a₂
  cases algebra_int_eq b₁ b₂
  exact h

private def mkMoritaContextInt {A B P Q : Type u} [Ring A] [Ring B]
    [hAP : AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P]
    [hAQ : AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q]
    {a₁ : Algebra ℤ A} {b₁ : Algebra ℤ B}
    {mP : Module ℤ P} {mQ : Module ℤ Q}
    (pair : @Algebra.MoritaPairing ℤ A B P Q _ _ a₁ _ b₁ hAP mP _ _ hAQ mQ _ _)
    (hstrict : pair.IsStrict) :
    MoritaContext A B P Q := by
  have ha : a₁ = Ring.toIntAlgebra A := algebra_int_eq a₁ _
  have hb : b₁ = Ring.toIntAlgebra B := algebra_int_eq b₁ _
  have hmP : mP = AddCommGroup.toIntModule P := Subsingleton.elim mP _
  have hmQ : mQ = AddCommGroup.toIntModule Q := Subsingleton.elim mQ _
  subst ha hb hmP hmQ
  exact ⟨pair, hstrict⟩

namespace MoritaContext

section Basic

variable {R S P Q : Type u} [Ring R] [Ring S]
  [AddCommGroup P] [Module R P] [Module Sᵐᵒᵖ P]
  [AddCommGroup Q] [Module S Q] [Module Rᵐᵒᵖ Q]

/-- Construct a strict Morita context from a `ℤ`-linear Morita pairing and a strictness proof. -/
def mk (pairing : Algebra.MoritaPairing ℤ R S P Q) (isStrict : pairing.IsStrict) :
    MoritaContext R S P Q :=
  ⟨pairing, isStrict⟩

/-- The underlying `ℤ`-linear Morita pairing `(μ, τ)` of a strict Morita context. -/
def pairing (C : MoritaContext R S P Q) : Algebra.MoritaPairing ℤ R S P Q := C.1

/-- Strictness of the underlying Morita pairing (both trace ideals contain `1`). -/
theorem isStrict (C : MoritaContext R S P Q) : C.pairing.IsStrict := C.2

/-- Two strict Morita contexts with the same underlying pairing are equal. -/
@[ext] theorem ext {C₁ C₂ : MoritaContext R S P Q} (h : C₁.pairing = C₂.pairing) : C₁ = C₂ :=
  Subtype.ext h

/-- The underlying pairing of `MoritaContext.mk pair h` is `pair`. -/
@[simp] theorem pairing_mk (pair : Algebra.MoritaPairing ℤ R S P Q) (h : pair.IsStrict) :
    (mk pair h).pairing = pair := (rfl)

/-- The dual strict Morita context `C.symm : MoritaContext S R Q P`, swapping `P` and `Q` and the
two pairings. -/
def symm (C : MoritaContext R S P Q) : MoritaContext S R Q P :=
  mk C.pairing.symm C.isStrict.symm

/-- The underlying pairing of `C.symm` is `C.pairing.symm`. -/
@[simp] theorem symm_pairing (C : MoritaContext R S P Q) : C.symm.pairing = C.pairing.symm := (rfl)

/-- Symmetry on strict Morita contexts is an involution. -/
@[simp] theorem symm_symm (C : MoritaContext R S P Q) : C.symm.symm = C := by
  ext : 1
  exact Algebra.MoritaPairing.symm_symm C.pairing

/-- The first balanced tensor product equivalence `P ⊗_S Q ≃ₗ[ℤ] R` induced by a strict Morita
context. -/
noncomputable def fstBalancedTensorEquiv (C : MoritaContext R S P Q) :
    TauCeti.BalancedTensorProduct ℤ S P Q ≃ₗ[ℤ] R :=
  C.pairing.fstBalancedTensorEquiv (C.pairing.isStrict_iff.mp C.isStrict).1

/-- Evaluation of `C.fstBalancedTensorEquiv` on a pure balanced tensor `p ⊗_S q`. -/
@[simp] theorem fstBalancedTensorEquiv_tmul (C : MoritaContext R S P Q) (p : P) (q : Q) :
    C.fstBalancedTensorEquiv (TauCeti.BalancedTensorProduct.tmul ℤ S p q) =
      C.pairing.fstPairing p q :=
  C.pairing.fstBalancedTensorEquiv_tmul _ p q

/-- The second balanced tensor product equivalence `Q ⊗_R P ≃ₗ[ℤ] S` induced by a strict Morita
context. -/
noncomputable def sndBalancedTensorEquiv (C : MoritaContext R S P Q) :
    TauCeti.BalancedTensorProduct ℤ R Q P ≃ₗ[ℤ] S :=
  C.pairing.sndBalancedTensorEquiv (C.pairing.isStrict_iff.mp C.isStrict).2

/-- Evaluation of `C.sndBalancedTensorEquiv` on a pure balanced tensor `q ⊗_R p`. -/
@[simp] theorem sndBalancedTensorEquiv_tmul (C : MoritaContext R S P Q) (q : Q) (p : P) :
    C.sndBalancedTensorEquiv (TauCeti.BalancedTensorProduct.tmul ℤ R q p) =
      C.pairing.sndPairing q p :=
  C.pairing.sndBalancedTensorEquiv_tmul _ q p

/-- The forward equivalence functor `Hom_R(P, -) : ModuleCat R ⥤ ModuleCat S` associated to a
strict Morita context. -/
def toFunctor [SMulCommClass R Sᵐᵒᵖ P] (C : MoritaContext R S P Q) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} S :=
  C.pairing.homP

/-- The inverse equivalence functor `Hom_S(Q, -) : ModuleCat S ⥤ ModuleCat R` associated to a
strict Morita context. -/
def invFunctor [SMulCommClass S Rᵐᵒᵖ Q] (C : MoritaContext R S P Q) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R :=
  C.pairing.homQ

variable [SMulCommClass R Sᵐᵒᵖ P] [SMulCommClass S Rᵐᵒᵖ Q]

/-- The `ℤ`-linear Morita equivalence `MoritaEquivalence ℤ R S` induced by a strict Morita
context. -/
noncomputable def moritaEquivalence (C : MoritaContext R S P Q) : MoritaEquivalence ℤ R S :=
  C.pairing.moritaEquivalence C.isStrict

/-- The explicit equivalence of module categories `ModuleCat.{u} R ≌ ModuleCat.{u} S` induced by a
strict Morita context, with forward functor `C.toFunctor` and inverse functor `C.invFunctor`. -/
noncomputable def equiv (C : MoritaContext R S P Q) : ModuleCat.{u} R ≌ ModuleCat.{u} S :=
  C.moritaEquivalence.eqv

/-- Definitional identification of `C.moritaEquivalence.eqv` with `C.equiv`. -/
@[simp] theorem moritaEquivalence_eqv (C : MoritaContext R S P Q) :
    C.moritaEquivalence.eqv = C.equiv := (rfl)

/-- The forward functor of `C.equiv` is `C.toFunctor`. -/
@[simp] theorem equiv_functor (C : MoritaContext R S P Q) : C.equiv.functor = C.toFunctor :=
  C.pairing.moritaEquivalence_functor C.isStrict

/-- The inverse functor of `C.equiv` is `C.invFunctor`. -/
@[simp] theorem equiv_inverse (C : MoritaContext R S P Q) : C.equiv.inverse = C.invFunctor :=
  C.pairing.moritaEquivalence_inverse C.isStrict

/-- The forward functor `C.toFunctor` is additive. -/
instance instAdditiveToFunctor (C : MoritaContext R S P Q) : C.toFunctor.Additive := by
  rw [← C.equiv_functor]
  exact C.equiv.functor.additive_of_preserves_binary_products

/-- The inverse functor `C.invFunctor` is additive. -/
instance instAdditiveInvFunctor (C : MoritaContext R S P Q) : C.invFunctor.Additive := by
  rw [← C.equiv_inverse]
  exact C.equiv.inverse.additive_of_preserves_binary_products

/-- A strict Morita context witnesses `IsMoritaEquivalent ℤ R S`. -/
theorem isMoritaEquivalent (C : MoritaContext R S P Q) : IsMoritaEquivalent ℤ R S :=
  C.pairing.isMoritaEquivalent C.isStrict

end Basic

/-- The reflexive strict Morita context on a unital ring `R`, with bimodules `P = Q = R` and
multiplication pairings. -/
def refl (R : Type u) [Ring R] : MoritaContext R R R R :=
  let pair : Algebra.MoritaPairing ℤ R R R R :=
    { fstPairing := LinearMap.mul ℤ R
      sndPairing := LinearMap.mul ℤ R
      fstPairing_smul_left := fun _ _ _ ↦ by simp [mul_assoc]
      fstPairing_smul_right := fun _ _ _ ↦ by simp [mul_assoc]
      fstPairing_balance := fun _ _ _ ↦ by simp [mul_assoc]
      sndPairing_smul_left := fun _ _ _ ↦ by simp [mul_assoc]
      sndPairing_smul_right := fun _ _ _ ↦ by simp [mul_assoc]
      sndPairing_balance := fun _ _ _ ↦ by simp [mul_assoc]
      fstPairing_smul_eq_sndPairing := fun _ _ _ ↦ by simp [mul_assoc]
      sndPairing_smul_eq_fstPairing := fun _ _ _ ↦ by simp [mul_assoc] }
  mk pair <| by
    rw [pair.isStrict_iff]
    exact ⟨by simpa [pair] using pair.fstPairing_mem_fstTraceIdeal (1 : R) (1 : R),
      by simpa [pair] using pair.sndPairing_mem_sndTraceIdeal (1 : R) (1 : R)⟩

/-! ### 2. Morita Invariants and Block Decomposition Invariance -/

section Invariants

variable {R S P Q : Type u} [Ring R] [Ring S]
  [AddCommGroup P] [Module R P] [Module Sᵐᵒᵖ P] [SMulCommClass R Sᵐᵒᵖ P]
  [AddCommGroup Q] [Module S Q] [Module Rᵐᵒᵖ Q] [SMulCommClass S Rᵐᵒᵖ Q]

/-- The canonical ring isomorphism `Subring.center R ≃+* Subring.center S` induced by a strict
Morita context. -/
noncomputable def centerRingEquiv (C : MoritaContext R S P Q) :
    Subring.center R ≃+* Subring.center S :=
  C.equiv.subringCenterRingEquiv

/-- **Center-bimodule compatibility on `P`**: the left action of a central element `z ∈ Z(R)` on
`P` coincides with the right action of its image `C.centerRingEquiv z ∈ Z(S)`. -/
theorem center_smul_fst (C : MoritaContext R S P Q) (z : Subring.center R) (p : P) :
    z.1 • p = op (C.centerRingEquiv z : S) • p := by
  let E := C.equiv
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have hcat : ModuleCat.subringCenterRingEquiv.{u} S (C.centerRingEquiv z) =
      E.catCenterRingEquiv (ModuleCat.subringCenterRingEquiv.{u} R z) := by
    change ModuleCat.subringCenterRingEquiv.{u} S (E.subringCenterRingEquiv z) = _
    rw [E.subringCenterRingEquiv_def, RingEquiv.trans_apply, RingEquiv.trans_apply,
      RingEquiv.apply_symm_apply]
  let M : ModuleCat.{u} R := ModuleCat.of R P
  have happ := congrArg (fun η ↦ η.app (E.functor.obj M)) hcat
  rw [E.catCenterRingEquiv_apply_app_functor] at happ
  have hfun : E.functor = C.pairing.homP := C.equiv_functor
  rw [hfun] at happ
  let f : Algebra.MoritaPairing.HomMod R S P M := ⟨LinearMap.id⟩
  have hf := congrArg (fun φ ↦ (φ.hom f).hom p) happ
  have hlhs : (((ModuleCat.subringCenterRingEquiv.{u} S (C.centerRingEquiv z)).app
      (C.pairing.homP.obj M)).hom f).hom p = op (C.centerRingEquiv z : S) • p := by
    have hsmul : ((ModuleCat.subringCenterRingEquiv.{u} S (C.centerRingEquiv z)).app
        (C.pairing.homP.obj M)).hom f = (C.centerRingEquiv z : S) • f :=
      ModuleCat.subringCenterRingEquiv_apply_app_hom_apply (C.centerRingEquiv z)
        (C.pairing.homP.obj M) f
    exact (congrArg (fun g : Algebra.MoritaPairing.HomMod R S P M ↦ g.hom p) hsmul).trans
      (Algebra.MoritaPairing.HomMod.smul_hom_apply (C.centerRingEquiv z : S) f p)
  have hrhs : ((C.pairing.homP.map
      ((ModuleCat.subringCenterRingEquiv.{u} R z).app M)).hom f).hom p = z.1 • p := by
    rw [Algebra.MoritaPairing.homP_map_hom_apply,
      ModuleCat.subringCenterRingEquiv_apply_app_hom_apply]
    rfl
  exact hrhs.symm.trans (hf.symm.trans hlhs)

/-- **Center-bimodule compatibility on `Q`**: the right action of a central element `z ∈ Z(R)` on
`Q` coincides with the left action of its image `C.centerRingEquiv z ∈ Z(S)`. -/
theorem center_smul_snd (C : MoritaContext R S P Q) (z : Subring.center R) (q : Q) :
    op z.1 • q = (C.centerRingEquiv z : S) • q := by
  let w := C.centerRingEquiv z
  have h1 : (1 : R) ∈ C.pairing.fstTraceIdeal := (C.pairing.isStrict_iff.mp C.isStrict).1
  rcases C.pairing.mem_fstTraceIdeal_iff.mp h1 with ⟨n, p, q', hsum⟩
  have hopsum : op (∑ i : Fin n, C.pairing.fstPairing (p i) (q' i)) =
      ∑ i : Fin n, op (C.pairing.fstPairing (p i) (q' i)) :=
    map_sum (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ) _ _
  have hq : q = ∑ i : Fin n, C.pairing.sndPairing q (p i) • q' i := by
    calc
      q = op (1 : R) • q := by rw [op_one, one_smul]
      _ = op (∑ i : Fin n, C.pairing.fstPairing (p i) (q' i)) • q := by rw [hsum]
      _ = ∑ i : Fin n, op (C.pairing.fstPairing (p i) (q' i)) • q := by
        rw [hopsum, Finset.sum_smul]
      _ = ∑ i : Fin n, C.pairing.sndPairing q (p i) • q' i :=
        Finset.sum_congr rfl fun i _ ↦ (C.pairing.sndPairing_smul_eq_fstPairing q (q' i) (p i)).symm
  symm
  calc
    w.1 • q = ∑ i : Fin n, w.1 • (C.pairing.sndPairing q (p i) • q' i) := by
      conv_lhs => rw [hq]
      rw [Finset.smul_sum]
    _ = ∑ i : Fin n, (C.pairing.sndPairing q (p i) * w.1) • q' i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_smul, (Subring.mem_center_iff.mp w.2 _).symm]
    _ = ∑ i : Fin n, C.pairing.sndPairing q (op w.1 • p i) • q' i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← C.pairing.sndPairing_smul_right]
    _ = ∑ i : Fin n, C.pairing.sndPairing q (z.1 • p i) • q' i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← C.center_smul_fst z (p i)]
    _ = ∑ i : Fin n, C.pairing.sndPairing (op z.1 • q) (p i) • q' i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← C.pairing.sndPairing_balance]
    _ = ∑ i : Fin n, op (C.pairing.fstPairing (p i) (q' i)) • (op z.1 • q) :=
      Finset.sum_congr rfl fun i _ ↦ C.pairing.sndPairing_smul_eq_fstPairing _ _ _
    _ = op (∑ i : Fin n, C.pairing.fstPairing (p i) (q' i)) • (op z.1 • q) := by
      rw [hopsum, Finset.sum_smul]
    _ = op z.1 • q := by rw [hsum, op_one, one_smul]

/-- Center-bimodule compatibility on `P` expressed in terms of `C.centerRingEquiv.symm`. -/
theorem center_symm_smul_fst (C : MoritaContext R S P Q) (w : Subring.center S) (p : P) :
    (C.centerRingEquiv.symm w : R) • p = op w.1 • p := by
  have h := C.center_smul_fst (C.centerRingEquiv.symm w) p
  simpa using h

/-- Center-bimodule compatibility on `Q` expressed in terms of `C.centerRingEquiv.symm`. -/
theorem center_symm_smul_snd (C : MoritaContext R S P Q) (w : Subring.center S) (q : Q) :
    op (C.centerRingEquiv.symm w : R) • q = w.1 • q := by
  have h := C.center_smul_snd (C.centerRingEquiv.symm w) q
  simpa using h

/-- The order isomorphism `TwoSidedIdeal R ≃o TwoSidedIdeal S` induced by a strict Morita
context. -/
noncomputable def twoSidedIdealOrderIso (C : MoritaContext R S P Q) :
    TwoSidedIdeal R ≃o TwoSidedIdeal S :=
  C.moritaEquivalence.twoSidedIdealOrderIso

/-- Simplicity of rings is invariant under strict Morita contexts. -/
theorem isSimpleRing_iff (C : MoritaContext R S P Q) : IsSimpleRing R ↔ IsSimpleRing S :=
  C.moritaEquivalence.isSimpleRing_iff

/-- Semisimplicity of rings is invariant under strict Morita contexts. -/
theorem isSemisimpleRing_iff (C : MoritaContext R S P Q) :
    IsSemisimpleRing R ↔ IsSemisimpleRing S :=
  C.moritaEquivalence.isSemisimpleRing_iff

/-- Left Noetherianity of rings is invariant under strict Morita contexts. -/
theorem isNoetherianRing_iff (C : MoritaContext R S P Q) :
    IsNoetherianRing R ↔ IsNoetherianRing S :=
  C.moritaEquivalence.isNoetherianRing_iff

/-- Left Artinianity of rings is invariant under strict Morita contexts. -/
theorem isArtinianRing_iff (C : MoritaContext R S P Q) : IsArtinianRing R ↔ IsArtinianRing S :=
  C.moritaEquivalence.isArtinianRing_iff

/-- Semiprimitivity (`Ring.jacobson = ⊥`) is invariant under strict Morita contexts. -/
theorem jacobson_eq_bot_iff (C : MoritaContext R S P Q) :
    Ring.jacobson R = ⊥ ↔ Ring.jacobson S = ⊥ :=
  C.moritaEquivalence.jacobson_eq_bot_iff

end Invariants

section Blocks

variable {R S P Q : Type u} [Ring R] [Ring S]
  [AddCommGroup P] [Module R P] [Module Sᵐᵒᵖ P] [SMulCommClass R Sᵐᵒᵖ P]
  [AddCommGroup Q] [Module S Q] [Module Rᵐᵒᵖ Q] [SMulCommClass S Rᵐᵒᵖ Q]

private lemma mem_centralIdempotents_of_center_idempotent {A : Type u} [Ring A]
    (z : Subring.center A) (hz : IsIdempotentElem z) :
    (z : A) ∈ TauCeti.centralIdempotents A :=
  TauCeti.mem_centralIdempotents.mpr ⟨congrArg Subtype.val hz, z.2⟩

/-- The canonical Boolean-algebra order isomorphism between the central idempotents of `R` and
those of `S` induced by `C.centerRingEquiv`. -/
noncomputable def centralIdempotentsOrderIso (C : MoritaContext R S P Q) :
    TauCeti.centralIdempotents R ≃o TauCeti.centralIdempotents S where
  toFun b :=
    let z : Subring.center R := ⟨b.1, (TauCeti.mem_centralIdempotents.mp b.2).2⟩
    have hz : IsIdempotentElem z :=
      Subtype.ext (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2)
    ⟨(C.centerRingEquiv z : S),
      mem_centralIdempotents_of_center_idempotent (C.centerRingEquiv z) (hz.map C.centerRingEquiv)⟩
  invFun c :=
    let w : Subring.center S := ⟨c.1, (TauCeti.mem_centralIdempotents.mp c.2).2⟩
    have hw : IsIdempotentElem w :=
      Subtype.ext (TauCeti.isIdempotentElem_of_mem_centralIdempotents c.2)
    ⟨(C.centerRingEquiv.symm w : R),
      mem_centralIdempotents_of_center_idempotent (C.centerRingEquiv.symm w)
        (hw.map C.centerRingEquiv.symm)⟩
  left_inv b := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      (C.centerRingEquiv.symm_apply_apply ⟨b.1, (TauCeti.mem_centralIdempotents.mp b.2).2⟩)
  right_inv c := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      (C.centerRingEquiv.apply_symm_apply ⟨c.1, (TauCeti.mem_centralIdempotents.mp c.2).2⟩)
  map_rel_iff' {b₁ b₂} := by
    rw [TauCeti.centralIdempotents_le_iff, TauCeti.centralIdempotents_le_iff]
    let z₁ : Subring.center R := ⟨b₁.1, (TauCeti.mem_centralIdempotents.mp b₁.2).2⟩
    let z₂ : Subring.center R := ⟨b₂.1, (TauCeti.mem_centralIdempotents.mp b₂.2).2⟩
    have h1 : (C.centerRingEquiv z₁ : S) * (C.centerRingEquiv z₂ : S) =
        (C.centerRingEquiv (z₁ * z₂) : S) := by rw [map_mul]; rfl
    change (C.centerRingEquiv z₁ : S) * (C.centerRingEquiv z₂ : S) = (C.centerRingEquiv z₁ : S) ↔
      (z₁ : R) * (z₂ : R) = (z₁ : R)
    rw [h1, ← Subtype.ext_iff, C.centerRingEquiv.injective.eq_iff, Subtype.ext_iff]; rfl

/-- Coercion of `C.centralIdempotentsOrderIso b` agrees with `C.centerRingEquiv`. -/
@[simp] theorem coe_centralIdempotentsOrderIso_apply (C : MoritaContext R S P Q)
    (b : TauCeti.centralIdempotents R) :
    (C.centralIdempotentsOrderIso b : S) =
      (C.centerRingEquiv ⟨b.1, (TauCeti.mem_centralIdempotents.mp b.2).2⟩ : S) := (rfl)

/-- Coercion of `(C.centralIdempotentsOrderIso).symm c` agrees with `C.centerRingEquiv.symm`. -/
@[simp] theorem coe_centralIdempotentsOrderIso_symm_apply (C : MoritaContext R S P Q)
    (c : TauCeti.centralIdempotents S) :
    (C.centralIdempotentsOrderIso.symm c : R) =
      (C.centerRingEquiv.symm ⟨c.1, (TauCeti.mem_centralIdempotents.mp c.2).2⟩ : R) := (rfl)

/-- `C.centralIdempotentsOrderIso` preserves the bottom central idempotent `0`. -/
theorem centralIdempotentsOrderIso_bot (C : MoritaContext R S P Q) :
    C.centralIdempotentsOrderIso ⊥ = ⊥ :=
  map_bot C.centralIdempotentsOrderIso

/-- `C.centralIdempotentsOrderIso` preserves the top central idempotent `1`. -/
theorem centralIdempotentsOrderIso_top (C : MoritaContext R S P Q) :
    C.centralIdempotentsOrderIso ⊤ = ⊤ :=
  map_top C.centralIdempotentsOrderIso

/-- `C.centralIdempotentsOrderIso` preserves meets (products) of central idempotents. -/
theorem centralIdempotentsOrderIso_inf (C : MoritaContext R S P Q)
    (b₁ b₂ : TauCeti.centralIdempotents R) :
    C.centralIdempotentsOrderIso (b₁ ⊓ b₂) =
      C.centralIdempotentsOrderIso b₁ ⊓ C.centralIdempotentsOrderIso b₂ :=
  map_inf C.centralIdempotentsOrderIso b₁ b₂

/-- `C.centralIdempotentsOrderIso` preserves joins of central idempotents. -/
theorem centralIdempotentsOrderIso_sup (C : MoritaContext R S P Q)
    (b₁ b₂ : TauCeti.centralIdempotents R) :
    C.centralIdempotentsOrderIso (b₁ ⊔ b₂) =
      C.centralIdempotentsOrderIso b₁ ⊔ C.centralIdempotentsOrderIso b₂ :=
  map_sup C.centralIdempotentsOrderIso b₁ b₂

/-- Left action of a central idempotent `b` on `P` equals right action of its image. -/
theorem centralIdempotentsOrderIso_smul_fst (C : MoritaContext R S P Q)
    (b : TauCeti.centralIdempotents R) (p : P) :
    (b : R) • p = op (C.centralIdempotentsOrderIso b : S) • p :=
  C.center_smul_fst ⟨b.1, (TauCeti.mem_centralIdempotents.mp b.2).2⟩ p

/-- Right action of a central idempotent `b` on `Q` equals left action of its image. -/
theorem centralIdempotentsOrderIso_smul_snd (C : MoritaContext R S P Q)
    (b : TauCeti.centralIdempotents R) (q : Q) :
    op (b : R) • q = (C.centralIdempotentsOrderIso b : S) • q :=
  C.center_smul_snd ⟨b.1, (TauCeti.mem_centralIdempotents.mp b.2).2⟩ q

/-- **Morita invariance of block idempotents**: a central idempotent `b` of `R` is a block
idempotent (primitive central idempotent) if and only if its image under
`C.centralIdempotentsOrderIso` is a block idempotent of `S`. -/
theorem isBlockIdempotent_map_iff (C : MoritaContext R S P Q)
    (b : TauCeti.centralIdempotents R) :
    Ring.IsBlockIdempotent (C.centralIdempotentsOrderIso b : S) ↔
      Ring.IsBlockIdempotent (b : R) := by
  rw [Ring.isBlockIdempotent_iff_exists_isAtom, Ring.isBlockIdempotent_iff_exists_isAtom]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨b.2, (OrderIso.isAtom_iff C.centralIdempotentsOrderIso b).mp h⟩
  · rintro ⟨_, h⟩
    exact ⟨(C.centralIdempotentsOrderIso b).2,
      (OrderIso.isAtom_iff C.centralIdempotentsOrderIso b).mpr h⟩

/-- The canonical bijection between the block idempotents of `R` and the block idempotents of `S`
induced by a strict Morita context. -/
noncomputable def blockIdempotentEquiv (C : MoritaContext R S P Q) :
    {b : R // Ring.IsBlockIdempotent b} ≃ {c : S // Ring.IsBlockIdempotent c} where
  toFun b :=
    let b' : TauCeti.centralIdempotents R := ⟨b.1, b.2.mem_centralIdempotents⟩
    ⟨(C.centralIdempotentsOrderIso b' : S), (C.isBlockIdempotent_map_iff b').mpr b.2⟩
  invFun c :=
    let c' : TauCeti.centralIdempotents S := ⟨c.1, c.2.mem_centralIdempotents⟩
    ⟨(C.centralIdempotentsOrderIso.symm c' : R), by
      have h := (C.isBlockIdempotent_map_iff (C.centralIdempotentsOrderIso.symm c')).mp
      rw [C.centralIdempotentsOrderIso.apply_symm_apply] at h
      exact h c.2⟩
  left_inv b := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      (C.centralIdempotentsOrderIso.symm_apply_apply ⟨b.1, b.2.mem_centralIdempotents⟩)
  right_inv c := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      (C.centralIdempotentsOrderIso.apply_symm_apply ⟨c.1, c.2.mem_centralIdempotents⟩)

/-- Coercion formula for `C.blockIdempotentEquiv`. -/
@[simp] theorem coe_blockIdempotentEquiv_apply (C : MoritaContext R S P Q)
    (b : {b : R // Ring.IsBlockIdempotent b}) :
    (C.blockIdempotentEquiv b : S) =
      (C.centralIdempotentsOrderIso ⟨b.1, b.2.mem_centralIdempotents⟩ : S) := (rfl)

/-- Coercion formula for `C.blockIdempotentEquiv.symm`. -/
@[simp] theorem coe_blockIdempotentEquiv_symm_apply (C : MoritaContext R S P Q)
    (c : {c : S // Ring.IsBlockIdempotent c}) :
    (C.blockIdempotentEquiv.symm c : R) =
      (C.centralIdempotentsOrderIso.symm ⟨c.1, c.2.mem_centralIdempotents⟩ : R) := (rfl)

/-- **Transport of complete block decompositions**: a strict Morita context transports any complete
orthogonal family of block idempotents of `R` to a complete orthogonal family of block idempotents
of `S`. -/
theorem completeOrthogonal_blockIdempotents (C : MoritaContext R S P Q) {I : Type*} [Fintype I]
    {b : I → R} (hb : CompleteOrthogonalIdempotents b)
    (hblock : ∀ i, Ring.IsBlockIdempotent (b i)) :
    let c : I → S := fun i ↦
      (C.centralIdempotentsOrderIso ⟨b i, (hblock i).mem_centralIdempotents⟩ : S)
    CompleteOrthogonalIdempotents c ∧ ∀ i, Ring.IsBlockIdempotent (c i) := by
  intro c
  let z : I → Subring.center R := fun i ↦
    ⟨b i, (TauCeti.mem_centralIdempotents.mp (hblock i).mem_centralIdempotents).2⟩
  have hcblock : ∀ i, Ring.IsBlockIdempotent (c i) := fun i ↦
    (C.isBlockIdempotent_map_iff ⟨b i, (hblock i).mem_centralIdempotents⟩).mpr (hblock i)
  refine ⟨⟨⟨fun i ↦ (hcblock i).isIdempotentElem, fun i j hij ↦ ?_⟩, ?_⟩, hcblock⟩
  · have hmap : C.centerRingEquiv (z i) * C.centerRingEquiv (z j) = 0 := by
      rw [← map_mul, show z i * z j = 0 from Subtype.ext (hb.ortho hij), map_zero]
    exact congrArg Subtype.val hmap
  · have hsum : ∑ i, z i = 1 := Subtype.ext (by simpa [z] using hb.complete)
    have hmap : ∑ i, C.centerRingEquiv (z i) = 1 := by rw [← map_sum, hsum, map_one]
    simpa [c, z] using congrArg Subtype.val hmap

end Blocks

end MoritaContext

/-! ### 3. Corner Rings, Full Idempotents, and Block Cut-Downs -/

/-- The corner ring `eRe` associated to an idempotent element `e : R`. -/
abbrev cornerRing (R : Type u) [Ring R] {e : R} (he : IsIdempotentElem e) : Type u :=
  he.Corner

/-- An element `e : R` is a *full idempotent* if `e` is idempotent and generates `R` as a two-sided
ideal (`ReR = R`). -/
def IsFullIdempotent (R : Type u) [Ring R] (e : R) : Prop :=
  IsIdempotentElem e ∧ TwoSidedIdeal.span ({e} : Set R) = ⊤

/-- Definitional equation for `ModularRep.IsFullIdempotent`. -/
theorem isFullIdempotent_def (R : Type u) [Ring R] (e : R) :
    IsFullIdempotent R e = (IsIdempotentElem e ∧ TwoSidedIdeal.span ({e} : Set R) = ⊤) := (rfl)

/-- Characterization of `ModularRep.IsFullIdempotent`. -/
theorem isFullIdempotent_iff {R : Type u} [Ring R] {e : R} :
    IsFullIdempotent R e ↔ IsIdempotentElem e ∧ TwoSidedIdeal.span ({e} : Set R) = ⊤ := Iff.rfl

/-- A full idempotent is in particular idempotent. -/
theorem IsFullIdempotent.isIdempotentElem {R : Type u} [Ring R] {e : R}
    (hf : IsFullIdempotent R e) : IsIdempotentElem e :=
  hf.1

/-- The two-sided ideal generated by a full idempotent is `⊤`. -/
theorem IsFullIdempotent.twoSidedIdeal_span_eq_top {R : Type u} [Ring R] {e : R}
    (hf : IsFullIdempotent R e) : TwoSidedIdeal.span ({e} : Set R) = ⊤ :=
  hf.2

/-- The multiplicative identity `1 : R` is a full idempotent. -/
@[simp] theorem isFullIdempotent_one (R : Type u) [Ring R] : IsFullIdempotent R (1 : R) :=
  ⟨IsIdempotentElem.one, eq_top_iff.mpr fun r _ ↦ by
    simpa using TwoSidedIdeal.mul_mem_left _ r _
      (TwoSidedIdeal.subset_span (s := ({1} : Set R)) rfl)⟩

/-- In a nontrivial ring `R`, `0` is not a full idempotent. -/
@[simp] theorem not_isFullIdempotent_zero (R : Type u) [Ring R] [Nontrivial R] :
    ¬ IsFullIdempotent R (0 : R) := fun hf ↦ by
  have h1 : (1 : R) ∈ TwoSidedIdeal.span ({0} : Set R) := by
    rw [hf.twoSidedIdeal_span_eq_top]; trivial
  have hspan : TwoSidedIdeal.span ({0} : Set R) = ⊥ :=
    eq_bot_iff.mpr <| TwoSidedIdeal.span_le.mpr fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]
  rw [hspan] at h1; simp at h1

/-- Explicit finite-sum characterization of full idempotents: `e` is full if and only if `e` is
idempotent and `1 = ∑ i, a i * e * b i` for some finite families `a, b : Fin n → R`. -/
theorem isFullIdempotent_iff_exists_sum_mul_mul {R : Type u} [Ring R] {e : R} :
    IsFullIdempotent R e ↔
      IsIdempotentElem e ∧ ∃ (n : ℕ) (a b : Fin n → R), ∑ i, a i * e * b i = 1 := by
  constructor
  · intro hf
    refine ⟨hf.isIdempotentElem, ?_⟩
    have h1 : (1 : R) ∈
        (Algebra.MoritaPairing.ofIdempotent ℤ hf.isIdempotentElem).fstTraceIdeal := by
      rw [Algebra.MoritaPairing.fstTraceIdeal_ofIdempotent, hf.twoSidedIdeal_span_eq_top]
      trivial
    rcases (Algebra.MoritaPairing.mem_fstTraceIdeal_iff _).mp h1 with ⟨n, p, q, hsum⟩
    have hp : ∀ i, ∃ a : R, (p i : R) = a * e := fun i ↦ by
      rcases Ideal.mem_span_singleton'.mp (p i).2 with ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
    have hq : ∀ i, ∃ b : R, (q i : R) = e * b := fun i ↦
      ⟨(q i : R), (hf.isIdempotentElem.smul_eq_self_of_mem_smul_top (q i).2).symm⟩
    choose a ha using hp
    choose b hb using hq
    refine ⟨n, a, b, ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.MoritaPairing.ofIdempotent_fstPairing_apply, ha i, hb i]
    calc
      a i * e * b i = a i * (e * e) * b i := by rw [hf.isIdempotentElem.eq]
      _ = a i * e * (e * b i) := by simp [mul_assoc]
  · rintro ⟨he, n, a, b, hsum⟩
    refine ⟨he, ?_⟩
    rw [eq_top_iff]
    intro r _
    have h1 : (1 : R) ∈ TwoSidedIdeal.span ({e} : Set R) := by
      rw [← hsum]
      refine Finset.sum_induction (fun i ↦ a i * e * b i)
        (fun x ↦ x ∈ TwoSidedIdeal.span ({e} : Set R))
        (fun _ _ hx hy ↦ TwoSidedIdeal.add_mem _ hx hy)
        (TwoSidedIdeal.zero_mem _) (fun i _ ↦ ?_)
      have he_mem : e ∈ TwoSidedIdeal.span ({e} : Set R) := TwoSidedIdeal.subset_span rfl
      exact TwoSidedIdeal.mul_mem_right _ _ (b i) (TwoSidedIdeal.mul_mem_left _ (a i) _ he_mem)
    simpa using TwoSidedIdeal.mul_mem_left _ r _ h1

/-- The strict Morita context between `R` and its corner ring `eRe` associated to a full idempotent
`e : R`, across the bimodules `Re` and `eR`. -/
def IsFullIdempotent.moritaContext {R : Type u} [Ring R] {e : R} (hf : IsFullIdempotent R e) :
    MoritaContext R (cornerRing R hf.isIdempotentElem)
      ↥(Ideal.span ({e} : Set R)) ↥(e • (⊤ : Submodule ℤ R)) :=
  mkMoritaContextInt
    (Algebra.MoritaPairing.ofIdempotent ℤ hf.isIdempotentElem)
    ((Algebra.MoritaPairing.isStrict_ofIdempotent_iff (R := ℤ) hf.isIdempotentElem).mpr
      hf.twoSidedIdeal_span_eq_top)

/-- A full idempotent `e : R` yields a `ℤ`-linear Morita equivalence between `R` and `eRe`. -/
theorem IsFullIdempotent.isMoritaEquivalent_cornerRing {R : Type u} [Ring R] {e : R}
    (hf : IsFullIdempotent R e) :
    IsMoritaEquivalent ℤ R (cornerRing R hf.isIdempotentElem) :=
  isMoritaEquivalent_int_congr hf.moritaContext.isMoritaEquivalent

/-- Over any commutative semiring `R₀`, a full idempotent `e` in an `R₀`-algebra `R` induces an
`R₀`-linear `MoritaEquivalence R₀ R (cornerRing R hf.isIdempotentElem)`. -/
noncomputable def IsFullIdempotent.moritaEquivalenceCornerRing (R₀ : Type v) [CommSemiring R₀]
    {R : Type u} [Ring R] [Algebra R₀ R] {e : R} (hf : IsFullIdempotent R e) :
    MoritaEquivalence R₀ R (cornerRing R hf.isIdempotentElem) :=
  hf.isIdempotentElem.moritaEquivalenceCorner R₀ hf.twoSidedIdeal_span_eq_top

/-! #### Block-by-block Morita context cut-down -/

namespace MoritaContext

section BlockCutDown

variable {R S P Q : Type u} [Ring R] [Ring S]
  [AddCommGroup P] [Module R P] [Module Sᵐᵒᵖ P] [SMulCommClass R Sᵐᵒᵖ P]
  [AddCommGroup Q] [Module S Q] [Module Rᵐᵒᵖ Q] [SMulCommClass S Rᵐᵒᵖ Q]

private lemma corner_val_sum {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    {ι : Type*} (s : Finset ι) (f : ι → he.Corner) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [IsIdempotentElem.Corner.val_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, IsIdempotentElem.Corner.val_add, ih]

private lemma corner_val_zsmul {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (n : ℤ) (y : he.Corner) : (n • y).1 = n • y.1 :=
  map_zsmul
    ({ toFun := Subtype.val
       map_zero' := IsIdempotentElem.Corner.val_zero
       map_add' := IsIdempotentElem.Corner.val_add } : he.Corner →+ A) n y

/-- The cut-down `(bRb, cSc)`-bimodule `b • P` associated to a strict Morita context `C` and a
central idempotent `b` of `R`. -/
@[ext]
structure BlockFstModule (C : MoritaContext R S P Q) (b : TauCeti.centralIdempotents R) where
  /-- The underlying element of `b • P`. -/
  val : ↥((b : R) • (⊤ : Submodule ℤ P))

/-- The cut-down `(cSc, bRb)`-bimodule `c • Q` associated to a strict Morita context `C` and a
central idempotent `b` of `R`, where `c = C.centralIdempotentsOrderIso b`. -/
@[ext]
structure BlockSndModule (C : MoritaContext R S P Q) (b : TauCeti.centralIdempotents R) where
  /-- The underlying element of `c • Q`. -/
  val : ↥((C.centralIdempotentsOrderIso b : S) • (⊤ : Submodule ℤ Q))

namespace BlockFstModule

variable {C : MoritaContext R S P Q} {b : TauCeti.centralIdempotents R}

instance instAddCommGroup : AddCommGroup (BlockFstModule C b) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := BlockFstModule.ext (add_assoc _ _ _)
  zero_add _ := BlockFstModule.ext (zero_add _)
  add_zero _ := BlockFstModule.ext (add_zero _)
  add_comm _ _ := BlockFstModule.ext (add_comm _ _)
  neg_add_cancel _ := BlockFstModule.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := BlockFstModule.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := BlockFstModule.ext (zero_smul _ _)
  nsmul_succ _ _ := BlockFstModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := BlockFstModule.ext (zero_zsmul _)
  zsmul_succ' n x := BlockFstModule.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := BlockFstModule.ext (SubNegMonoid.zsmul_neg' n x.val)

instance instModuleLeft :
    Module (cornerRing R (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2))
      (BlockFstModule C b) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := BlockFstModule.ext (one_smul _ _)
  mul_smul _ _ _ := BlockFstModule.ext (mul_smul _ _ _)
  smul_zero _ := BlockFstModule.ext (smul_zero _)
  smul_add _ _ _ := BlockFstModule.ext (smul_add _ _ _)
  add_smul _ _ _ := BlockFstModule.ext (add_smul _ _ _)
  zero_smul _ := BlockFstModule.ext (zero_smul _ _)

noncomputable instance instModuleRight :
    Module (cornerRing S (TauCeti.isIdempotentElem_of_mem_centralIdempotents
      (C.centralIdempotentsOrderIso b).2))ᵐᵒᵖ (BlockFstModule C b) where
  smul y x :=
    let hb := TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2
    ⟨⟨op y.unop.1 • x.val.1, hb.mem_smul_top_iff_smul_eq_self.mpr <| by
      rw [smul_comm, hb.smul_eq_self_of_mem_smul_top x.val.2]⟩⟩
  one_smul x := BlockFstModule.ext <| Subtype.ext <| by
    have hb := TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2
    change op (1 : (TauCeti.isIdempotentElem_of_mem_centralIdempotents
      (C.centralIdempotentsOrderIso b).2).Corner).1 • x.val.1 = x.val.1
    rw [IsIdempotentElem.Corner.val_one, ← C.centralIdempotentsOrderIso_smul_fst b x.val.1]
    exact hb.smul_eq_self_of_mem_smul_top x.val.2
  mul_smul y₁ y₂ x := BlockFstModule.ext <| Subtype.ext <| by
    change op (y₁ * y₂).unop.1 • x.val.1 = op y₁.unop.1 • (op y₂.unop.1 • x.val.1)
    rw [unop_mul, IsIdempotentElem.Corner.val_mul, op_mul, mul_smul]
  smul_zero _ := BlockFstModule.ext <| Subtype.ext (smul_zero _)
  smul_add _ _ _ := BlockFstModule.ext <| Subtype.ext (smul_add _ _ _)
  add_smul y₁ y₂ x := BlockFstModule.ext <| Subtype.ext <| by
    change op (y₁ + y₂).unop.1 • x.val.1 = op y₁.unop.1 • x.val.1 + op y₂.unop.1 • x.val.1
    rw [MulOpposite.unop_add, IsIdempotentElem.Corner.val_add, MulOpposite.op_add, add_smul]
  zero_smul x := BlockFstModule.ext <| Subtype.ext <| by
    change op (0 : (TauCeti.isIdempotentElem_of_mem_centralIdempotents
      (C.centralIdempotentsOrderIso b).2).Corner).1 • x.val.1 = 0
    rw [IsIdempotentElem.Corner.val_zero, op_zero, zero_smul]

instance instSMulCommClass :
    SMulCommClass (cornerRing R (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2))
      (cornerRing S (TauCeti.isIdempotentElem_of_mem_centralIdempotents
        (C.centralIdempotentsOrderIso b).2))ᵐᵒᵖ (BlockFstModule C b) where
  smul_comm r s x := BlockFstModule.ext <| Subtype.ext (smul_comm r.1 (op s.unop.1) x.val.1)

end BlockFstModule

namespace BlockSndModule

variable {C : MoritaContext R S P Q} {b : TauCeti.centralIdempotents R}

noncomputable instance instAddCommGroup : AddCommGroup (BlockSndModule C b) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := BlockSndModule.ext (add_assoc _ _ _)
  zero_add _ := BlockSndModule.ext (zero_add _)
  add_zero _ := BlockSndModule.ext (add_zero _)
  add_comm _ _ := BlockSndModule.ext (add_comm _ _)
  neg_add_cancel _ := BlockSndModule.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := BlockSndModule.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := BlockSndModule.ext (zero_smul _ _)
  nsmul_succ _ _ := BlockSndModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := BlockSndModule.ext (zero_zsmul _)
  zsmul_succ' n x := BlockSndModule.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := BlockSndModule.ext (SubNegMonoid.zsmul_neg' n x.val)

noncomputable instance instModuleLeft :
    Module (cornerRing S (TauCeti.isIdempotentElem_of_mem_centralIdempotents
      (C.centralIdempotentsOrderIso b).2)) (BlockSndModule C b) where
  smul s x := ⟨s • x.val⟩
  one_smul _ := BlockSndModule.ext (one_smul _ _)
  mul_smul _ _ _ := BlockSndModule.ext (mul_smul _ _ _)
  smul_zero _ := BlockSndModule.ext (smul_zero _)
  smul_add _ _ _ := BlockSndModule.ext (smul_add _ _ _)
  add_smul _ _ _ := BlockSndModule.ext (add_smul _ _ _)
  zero_smul _ := BlockSndModule.ext (zero_smul _ _)

noncomputable instance instModuleRight :
    Module (cornerRing R (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2))ᵐᵒᵖ
      (BlockSndModule C b) where
  smul x q :=
    let hc := TauCeti.isIdempotentElem_of_mem_centralIdempotents (C.centralIdempotentsOrderIso b).2
    ⟨⟨op x.unop.1 • q.val.1, hc.mem_smul_top_iff_smul_eq_self.mpr <| by
      rw [smul_comm, hc.smul_eq_self_of_mem_smul_top q.val.2]⟩⟩
  one_smul q := BlockSndModule.ext <| Subtype.ext <| by
    have hc := TauCeti.isIdempotentElem_of_mem_centralIdempotents (C.centralIdempotentsOrderIso b).2
    change op (1 : (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2).Corner).1 • q.val.1 =
      q.val.1
    rw [IsIdempotentElem.Corner.val_one, C.centralIdempotentsOrderIso_smul_snd b q.val.1]
    exact hc.smul_eq_self_of_mem_smul_top q.val.2
  mul_smul x₁ x₂ q := BlockSndModule.ext <| Subtype.ext <| by
    change op (x₁ * x₂).unop.1 • q.val.1 = op x₁.unop.1 • (op x₂.unop.1 • q.val.1)
    rw [unop_mul, IsIdempotentElem.Corner.val_mul, op_mul, mul_smul]
  smul_zero _ := BlockSndModule.ext <| Subtype.ext (smul_zero _)
  smul_add _ _ _ := BlockSndModule.ext <| Subtype.ext (smul_add _ _ _)
  add_smul x₁ x₂ q := BlockSndModule.ext <| Subtype.ext <| by
    change op (x₁ + x₂).unop.1 • q.val.1 = op x₁.unop.1 • q.val.1 + op x₂.unop.1 • q.val.1
    rw [MulOpposite.unop_add, IsIdempotentElem.Corner.val_add, MulOpposite.op_add, add_smul]
  zero_smul q := BlockSndModule.ext <| Subtype.ext <| by
    change op (0 : (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2).Corner).1 • q.val.1 = 0
    rw [IsIdempotentElem.Corner.val_zero, op_zero, zero_smul]

instance instSMulCommClass :
    SMulCommClass (cornerRing S (TauCeti.isIdempotentElem_of_mem_centralIdempotents
      (C.centralIdempotentsOrderIso b).2))
      (cornerRing R (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2))ᵐᵒᵖ
      (BlockSndModule C b) where
  smul_comm s r q := BlockSndModule.ext <| Subtype.ext (smul_comm s.1 (op r.unop.1) q.val.1)

end BlockSndModule

private def compressBilin {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    {M₁ M₂ : Type u} [AddCommGroup M₁] [AddCommGroup M₂]
    (B : M₁ →ₗ[ℤ] M₂ →ₗ[ℤ] A) : M₁ →ₗ[ℤ] M₂ →ₗ[ℤ] he.Corner where
  toFun x :=
    { toFun := fun y ↦ he.compress (B x y)
      map_add' := fun _ _ ↦ by rw [map_add, he.compress_add]
      map_smul' := fun n y ↦ Subtype.ext <| by
        change (he.compress (B x (n • y))).1 = (n • he.compress (B x y)).1
        rw [map_zsmul, corner_val_zsmul, he.val_compress, he.val_compress,
          mul_smul_comm, smul_mul_assoc] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change he.compress (B (x₁ + x₂) y) = he.compress (B x₁ y) + he.compress (B x₂ y)
    rw [map_add, LinearMap.add_apply, he.compress_add]
  map_smul' n x := LinearMap.ext fun y ↦ Subtype.ext <| by
    change (he.compress (B (n • x) y)).1 = (n • he.compress (B x y)).1
    rw [map_zsmul, LinearMap.smul_apply, corner_val_zsmul, he.val_compress, he.val_compress,
      mul_smul_comm, smul_mul_assoc]

/-- **Block-by-block Morita context cut-down**: for any central idempotent `b` of `R` with image
`c = C.centralIdempotentsOrderIso b` in `S`, cutting `P` and `Q` by `b` and `c` yields a strict
Morita context between the corner rings `bRb` and `cSc`. -/
noncomputable def blockCutDown (C : MoritaContext R S P Q) (b : TauCeti.centralIdempotents R) :
    MoritaContext
      (cornerRing R (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2))
      (cornerRing S
        (TauCeti.isIdempotentElem_of_mem_centralIdempotents
          (C.centralIdempotentsOrderIso b).2))
      (C.BlockFstModule b) (C.BlockSndModule b) := by
  let c := C.centralIdempotentsOrderIso b
  let hb : IsIdempotentElem (b : R) := TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2
  let hc : IsIdempotentElem (c : S) := TauCeti.isIdempotentElem_of_mem_centralIdempotents c.2
  have hfst_val : ∀ (p : C.BlockFstModule b) (q : C.BlockSndModule b),
      (hb.compress (C.pairing.fstPairing p.val.1 q.val.1)).1 =
        C.pairing.fstPairing p.val.1 q.val.1 := fun p q ↦ by
    rw [hb.val_compress, ← C.pairing.fstPairing_smul_left,
      hb.smul_eq_self_of_mem_smul_top p.val.2, ← C.pairing.fstPairing_smul_right,
      C.centralIdempotentsOrderIso_smul_snd b q.val.1, hc.smul_eq_self_of_mem_smul_top q.val.2]
  have hsnd_val : ∀ (q : C.BlockSndModule b) (p : C.BlockFstModule b),
      (hc.compress (C.pairing.sndPairing q.val.1 p.val.1)).1 =
        C.pairing.sndPairing q.val.1 p.val.1 := fun q p ↦ by
    rw [hc.val_compress, ← C.pairing.sndPairing_smul_left,
      hc.smul_eq_self_of_mem_smul_top q.val.2, ← C.pairing.sndPairing_smul_right,
      ← C.centralIdempotentsOrderIso_smul_fst b p.val.1, hb.smul_eq_self_of_mem_smul_top p.val.2]
  let toP : C.BlockFstModule b →ₗ[ℤ] P :=
    { toFun := fun p ↦ p.val.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let toQ : C.BlockSndModule b →ₗ[ℤ] Q :=
    { toFun := fun q ↦ q.val.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fstP := compressBilin hb ((C.pairing.fstPairing.comp toP).flip.comp toQ).flip
  let sndP := compressBilin hc ((C.pairing.sndPairing.comp toQ).flip.comp toP).flip
  let pairingCut :
      Algebra.MoritaPairing ℤ hb.Corner hc.Corner (C.BlockFstModule b) (C.BlockSndModule b) :=
    { fstPairing := fstP
      sndPairing := sndP
      fstPairing_smul_left := fun r p q ↦ Subtype.ext <| by
        change (hb.compress (C.pairing.fstPairing (r • p : C.BlockFstModule b).val.1 q.val.1)).1 =
          r.1 * (hb.compress (C.pairing.fstPairing p.val.1 q.val.1)).1
        rw [hfst_val (r • p) q, hfst_val p q]
        change C.pairing.fstPairing (r • p.val).1 q.val.1 = _
        rw [IsIdempotentElem.Corner.coe_smul, C.pairing.fstPairing_smul_left]
      fstPairing_smul_right := fun r p q ↦ Subtype.ext <| by
        change (hb.compress (C.pairing.fstPairing p.val.1 (op r • q).val.1)).1 =
          (hb.compress (C.pairing.fstPairing p.val.1 q.val.1)).1 * r.1
        rw [hfst_val p (op r • q), hfst_val p q]
        exact C.pairing.fstPairing_smul_right r.1 p.val.1 q.val.1
      fstPairing_balance := fun s p q ↦ Subtype.ext <| by
        change (hb.compress (C.pairing.fstPairing (op s • p).val.1 q.val.1)).1 =
          (hb.compress (C.pairing.fstPairing p.val.1 (s • q : C.BlockSndModule b).val.1)).1
        rw [hfst_val (op s • p) q, hfst_val p (s • q)]
        change C.pairing.fstPairing (op s.1 • p.val.1) q.val.1 =
          C.pairing.fstPairing p.val.1 (s • q.val).1
        rw [IsIdempotentElem.Corner.coe_smul]
        exact C.pairing.fstPairing_balance s.1 p.val.1 q.val.1
      sndPairing_smul_left := fun s q p ↦ Subtype.ext <| by
        change (hc.compress (C.pairing.sndPairing (s • q : C.BlockSndModule b).val.1 p.val.1)).1 =
          s.1 * (hc.compress (C.pairing.sndPairing q.val.1 p.val.1)).1
        rw [hsnd_val (s • q) p, hsnd_val q p]
        change C.pairing.sndPairing (s • q.val).1 p.val.1 = _
        rw [IsIdempotentElem.Corner.coe_smul, C.pairing.sndPairing_smul_left]
      sndPairing_smul_right := fun s q p ↦ Subtype.ext <| by
        change (hc.compress (C.pairing.sndPairing q.val.1 (op s • p).val.1)).1 =
          (hc.compress (C.pairing.sndPairing q.val.1 p.val.1)).1 * s.1
        rw [hsnd_val q (op s • p), hsnd_val q p]
        exact C.pairing.sndPairing_smul_right s.1 q.val.1 p.val.1
      sndPairing_balance := fun r q p ↦ Subtype.ext <| by
        change (hc.compress (C.pairing.sndPairing (op r • q).val.1 p.val.1)).1 =
          (hc.compress (C.pairing.sndPairing q.val.1 (r • p : C.BlockFstModule b).val.1)).1
        rw [hsnd_val (op r • q) p, hsnd_val q (r • p)]
        change C.pairing.sndPairing (op r.1 • q.val.1) p.val.1 =
          C.pairing.sndPairing q.val.1 (r • p.val).1
        rw [IsIdempotentElem.Corner.coe_smul]
        exact C.pairing.sndPairing_balance r.1 q.val.1 p.val.1
      fstPairing_smul_eq_sndPairing := fun p p' q ↦ BlockFstModule.ext <| Subtype.ext <| by
        change (hb.compress (C.pairing.fstPairing p.val.1 q.val.1)).1 • p'.val.1 =
          op (hc.compress (C.pairing.sndPairing q.val.1 p'.val.1)).1 • p.val.1
        rw [hfst_val p q, hsnd_val q p', C.pairing.fstPairing_smul_eq_sndPairing]
      sndPairing_smul_eq_fstPairing := fun q q' p ↦ BlockSndModule.ext <| Subtype.ext <| by
        change (hc.compress (C.pairing.sndPairing q.val.1 p.val.1)).1 • q'.val.1 =
          op (hb.compress (C.pairing.fstPairing p.val.1 q'.val.1)).1 • q.val.1
        rw [hsnd_val q p, hfst_val p q', C.pairing.sndPairing_smul_eq_fstPairing] }
  let mkP : P → C.BlockFstModule b := fun p ↦
    ⟨⟨(b : R) • p, hb.mem_smul_top_iff_smul_eq_self.mpr (by rw [smul_smul, hb.eq])⟩⟩
  let mkQ : Q → C.BlockSndModule b := fun q ↦
    ⟨⟨(c : S) • q, hc.mem_smul_top_iff_smul_eq_self.mpr (by rw [smul_smul, hc.eq])⟩⟩
  have hstrict : pairingCut.IsStrict := by
    rw [pairingCut.isStrict_iff, pairingCut.mem_fstTraceIdeal_iff, pairingCut.mem_sndTraceIdeal_iff]
    obtain ⟨h1, h2⟩ := C.pairing.isStrict_iff.mp C.isStrict
    rcases C.pairing.mem_fstTraceIdeal_iff.mp h1 with ⟨n, p, q, hsum1⟩
    rcases C.pairing.mem_sndTraceIdeal_iff.mp h2 with ⟨m, q', p', hsum2⟩
    refine ⟨⟨n, fun i ↦ mkP (p i), fun i ↦ mkQ (q i), Subtype.ext ?_⟩,
      ⟨m, fun j ↦ mkQ (q' j), fun j ↦ mkP (p' j), Subtype.ext ?_⟩⟩
    · rw [corner_val_sum hb]
      have hterm : ∀ i : Fin n, (pairingCut.fstPairing (mkP (p i)) (mkQ (q i))).1 =
          (b : R) * C.pairing.fstPairing (p i) (q i) * (b : R) := fun i ↦ by
        change (hb.compress (C.pairing.fstPairing ((b : R) • p i) ((c : S) • q i))).1 = _
        rw [hb.val_compress, C.pairing.fstPairing_smul_left,
          ← C.centralIdempotentsOrderIso_smul_snd b (q i), C.pairing.fstPairing_smul_right,
          ← mul_assoc, hb.eq, mul_assoc, mul_assoc, hb.eq, ← mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one, hb.eq,
        IsIdempotentElem.Corner.val_one]
    · rw [corner_val_sum hc]
      have hterm : ∀ j : Fin m, (pairingCut.sndPairing (mkQ (q' j)) (mkP (p' j))).1 =
          (c : S) * C.pairing.sndPairing (q' j) (p' j) * (c : S) := fun j ↦ by
        change (hc.compress (C.pairing.sndPairing ((c : S) • q' j) ((b : R) • p' j))).1 = _
        rw [hc.val_compress, C.pairing.sndPairing_smul_left,
          C.centralIdempotentsOrderIso_smul_fst b (p' j), C.pairing.sndPairing_smul_right,
          ← mul_assoc, hc.eq, mul_assoc, mul_assoc, hc.eq, ← mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hsum2, mul_one, hc.eq,
        IsIdempotentElem.Corner.val_one]
  exact mkMoritaContextInt pairingCut hstrict

/-- **Block-by-block Morita equivalence**: corresponding central-idempotent corner rings `bRb` and
`cSc` under a strict Morita context are Morita equivalent. -/
theorem isMoritaEquivalent_blockCorner (C : MoritaContext R S P Q)
    (b : TauCeti.centralIdempotents R) :
    IsMoritaEquivalent ℤ
      (cornerRing R (TauCeti.isIdempotentElem_of_mem_centralIdempotents b.2))
      (cornerRing S
        (TauCeti.isIdempotentElem_of_mem_centralIdempotents
          (C.centralIdempotentsOrderIso b).2)) :=
  isMoritaEquivalent_int_congr (C.blockCutDown b).isMoritaEquivalent

end BlockCutDown

end MoritaContext

/-! ### 4. Green's Condensation Functor and Simple Modules -/

section Condensation

variable {R : Type u} [Ring R]

/-- The condensation `eM = e • ⊤` of an `R`-module `M` by an idempotent `e : R`, regarded as a
module over `cornerRing R he = eRe`. -/
abbrev condensationModule {e : R} (_he : IsIdempotentElem e) (M : Type v)
    [AddCommGroup M] [Module R M] : Type v :=
  ↥(e • (⊤ : Submodule ℤ M))

/-- Green's condensation functor `M ↦ eM : ModuleCat R ⥤ ModuleCat (eRe)` for an arbitrary
idempotent `e : R`. -/
abbrev condensationFunctor {e : R} (he : IsIdempotentElem e) :
    ModuleCat.{v} R ⥤ ModuleCat.{v} (cornerRing R he) :=
  he.cornerFunctor

/-- `condensationModule he M` is nontrivial if and only if `e` does not annihilate `M`. -/
theorem nontrivial_condensationModule_iff {e : R} (he : IsIdempotentElem e) (M : Type v)
    [AddCommGroup M] [Module R M] :
    Nontrivial (condensationModule he M) ↔ ∃ m : M, e • m ≠ 0 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : condensationModule he M)
    refine ⟨x.1, ?_⟩
    rw [he.smul_eq_self_of_mem_smul_top x.2]
    exact fun h0 ↦ hx (Subtype.ext h0)
  · rintro ⟨m, hm⟩
    refine ⟨⟨⟨e • m, he.mem_smul_top_iff_smul_eq_self.mpr (by rw [smul_smul, he.eq])⟩, 0, ?_⟩⟩
    intro h0
    exact hm (congrArg Subtype.val h0)

/-- An `R`-linear isomorphism `M₁ ≃ₗ[R] M₂` induces an `eRe`-linear isomorphism between their
condensation modules. -/
def condensationLinearEquiv {e : R} (he : IsIdempotentElem e) {M₁ : Type v} {M₂ : Type v'}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (f : M₁ ≃ₗ[R] M₂) :
    condensationModule he M₁ ≃ₗ[cornerRing R he] condensationModule he M₂ where
  toFun x := ⟨f x.1, he.mem_smul_top_iff_smul_eq_self.mpr <| by
    rw [← f.map_smul, he.smul_eq_self_of_mem_smul_top x.2]⟩
  invFun y := ⟨f.symm y.1, he.mem_smul_top_iff_smul_eq_self.mpr <| by
    rw [← f.symm.map_smul, he.smul_eq_self_of_mem_smul_top y.2]⟩
  map_add' _ _ := Subtype.ext (f.map_add _ _)
  map_smul' b x := Subtype.ext <| by
    simp [IsIdempotentElem.Corner.coe_smul]
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)

/-- Coercion of `condensationLinearEquiv he f x` equals `f x.1`. -/
@[simp] theorem coe_condensationLinearEquiv_apply {e : R} (he : IsIdempotentElem e)
    {M₁ : Type v} {M₂ : Type v'} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (f : M₁ ≃ₗ[R] M₂) (x : condensationModule he M₁) :
    (condensationLinearEquiv he f x : M₂) = f x.1 := (rfl)

private lemma isSimpleModule_of_linearEquiv {A : Type u} [Ring A] {M₁ : Type v} {M₂ : Type v'}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    (f : M₁ ≃ₗ[A] M₂) [IsSimpleModule A M₁] : IsSimpleModule A M₂ := by
  have : Nontrivial (Submodule A M₂) := (Submodule.orderIsoMapComap f).injective.nontrivial
  refine { eq_bot_or_eq_top := fun L ↦ ?_ }
  rcases eq_bot_or_eq_top ((Submodule.orderIsoMapComap f).symm L) with h | h
  · left
    have h' := congrArg (Submodule.orderIsoMapComap f) h
    rw [OrderIso.apply_symm_apply, map_bot] at h'
    exact h'
  · right
    have h' := congrArg (Submodule.orderIsoMapComap f) h
    rw [OrderIso.apply_symm_apply, map_top] at h'
    exact h'

private lemma nontrivial_of_isSimpleModule {A : Type u} [Ring A] {M : Type v}
    [AddCommGroup M] [Module A M] [IsSimpleModule A M] : Nontrivial M := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact bot_ne_top (Submodule.ext fun x ↦ by simp [Subsingleton.elim x 0] : (⊥ : Submodule A M) = ⊤)

private lemma toSpanSingleton_surjective_of_isSimpleModule {A : Type u} [Ring A] {M : Type v}
    [AddCommGroup M] [Module A M] [IsSimpleModule A M] {x : M} (hx : x ≠ 0) :
    Function.Surjective (LinearMap.toSpanSingleton A M x) := by
  rw [← LinearMap.range_eq_top]
  rcases eq_bot_or_eq_top (LinearMap.range (LinearMap.toSpanSingleton A M x)) with hbot | htop
  · exfalso
    have hmem : x ∈ (⊥ : Submodule A M) := hbot ▸ ⟨1, by simp⟩
    exact hx ((Submodule.mem_bot A).mp hmem)
  · exact htop

private lemma isSimpleModule_of_forall_smul {A : Type u} [Ring A] {M : Type v}
    [AddCommGroup M] [Module A M] [Nontrivial M]
    (h : ∀ x y : M, x ≠ 0 → ∃ r : A, r • x = y) : IsSimpleModule A M := by
  have : Nontrivial (Submodule A M) := inferInstance
  refine { eq_bot_or_eq_top := fun L ↦ ?_ }
  by_cases hL : L = ⊥
  · exact Or.inl hL
  · right; rw [eq_top_iff]; intro y _
    have hex : ∃ x ∈ L, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hL (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr (hall x hx))
    rcases hex with ⟨x, hxL, hx0⟩
    rcases h x y hx0 with ⟨r, rfl⟩
    exact L.smul_mem r hxL

/-- **Green's condensation theorem (Part 1)**: if `M` is a simple `R`-module and `eM` is nontrivial
(equivalently `∃ m : M, e • m ≠ 0`), then `eM` is a simple `eRe`-module. -/
theorem isSimpleModule_condensation_of_nontrivial {e : R} (he : IsIdempotentElem e)
    {M : Type v} [AddCommGroup M] [Module R M] [IsSimpleModule R M]
    [Nontrivial (condensationModule he M)] :
    IsSimpleModule (cornerRing R he) (condensationModule he M) :=
  isSimpleModule_of_forall_smul fun x y hx0 ↦ by
    rcases toSpanSingleton_surjective_of_isSimpleModule (A := R)
      (fun h0 ↦ hx0 (Subtype.ext h0)) (y : M) with ⟨r, hr⟩
    rw [LinearMap.toSpanSingleton_apply] at hr
    refine ⟨he.compress r, Subtype.ext ?_⟩
    rw [IsIdempotentElem.Corner.coe_smul, he.val_compress, mul_smul, mul_smul,
      he.smul_eq_self_of_mem_smul_top x.2, hr, he.smul_eq_self_of_mem_smul_top y.2]

private lemma smul_eq_zero_of_condensation_equiv {e : R} (he : IsIdempotentElem e)
    {S₁ : Type v} {S₂ : Type v'} [AddCommGroup S₁] [Module R S₁]
    [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₂]
    (φ : condensationModule he S₁ ≃ₗ[cornerRing R he] condensationModule he S₂)
    {x : condensationModule he S₁} (hx : x ≠ 0) {r : R} (hr : r • (x : S₁) = 0) :
    r • (φ x : S₂) = 0 := by
  by_contra hne
  rcases toSpanSingleton_surjective_of_isSimpleModule (A := R) hne (φ x : S₂) with ⟨a, ha⟩
  rw [LinearMap.toSpanSingleton_apply] at ha
  let c : cornerRing R he := he.compress (a * r)
  have hcx : c • x = 0 := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.coe_smul, he.val_compress, mul_assoc, mul_smul, mul_smul,
      mul_smul, he.smul_eq_self_of_mem_smul_top x.2, hr, smul_zero, smul_zero]; rfl
  have hcy : c • φ x = φ x := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.coe_smul, he.val_compress, mul_assoc, mul_smul, mul_smul,
      mul_smul, he.smul_eq_self_of_mem_smul_top (φ x).2, ha,
      he.smul_eq_self_of_mem_smul_top (φ x).2]
  exact hx (φ.injective ((by rw [← hcy, ← φ.map_smul, hcx, map_zero] : φ x = 0).trans
    (map_zero φ).symm))

/-- **Green's condensation theorem (Part 2 — injectivity on simple isomorphism classes)**: if
`S₁` and `S₂` are simple `R`-modules with `eS₁` nontrivial and `eS₁ ≃ₗ[eRe] eS₂`, then
`S₁ ≃ₗ[R] S₂`. -/
theorem nonempty_linearEquiv_of_condensation_linearEquiv {e : R} (he : IsIdempotentElem e)
    {S₁ : Type v} {S₂ : Type v'} [AddCommGroup S₁] [Module R S₁]
    [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₁] [IsSimpleModule R S₂]
    [Nontrivial (condensationModule he S₁)]
    (φ : condensationModule he S₁ ≃ₗ[cornerRing R he] condensationModule he S₂) :
    Nonempty (S₁ ≃ₗ[R] S₂) := by
  obtain ⟨x, hx0⟩ := exists_ne (0 : condensationModule he S₁)
  let y := φ x
  have hy0 : y ≠ 0 := fun h ↦ hx0 (φ.injective (h.trans (map_zero φ).symm))
  let f₁ : R →ₗ[R] S₁ := LinearMap.toSpanSingleton R S₁ (x : S₁)
  let f₂ : R →ₗ[R] S₂ := LinearMap.toSpanSingleton R S₂ (y : S₂)
  have hf₁_surj : Function.Surjective f₁ :=
    toSpanSingleton_surjective_of_isSimpleModule fun h ↦ hx0 (Subtype.ext h)
  have hf₂_surj : Function.Surjective f₂ :=
    toSpanSingleton_surjective_of_isSimpleModule fun h ↦ hy0 (Subtype.ext h)
  have hker : LinearMap.ker f₁ = LinearMap.ker f₂ := by
    ext r
    simp only [LinearMap.mem_ker, f₁, f₂, LinearMap.toSpanSingleton_apply]
    exact ⟨smul_eq_zero_of_condensation_equiv he φ hx0, fun hr ↦ by
      simpa [y] using smul_eq_zero_of_condensation_equiv he φ.symm hy0 hr⟩
  exact ⟨(f₁.quotKerEquivOfSurjective hf₁_surj).symm.trans <|
    (Submodule.quotEquivOfEq _ _ hker).trans (f₂.quotKerEquivOfSurjective hf₂_surj)⟩

/-- **Green's condensation theorem (Part 3 — essential surjectivity on simple modules)**: every
simple `eRe`-module `T` arises as the condensation `eS` of a simple `R`-module `S` (living in the
same universe as `R`). -/
theorem exists_isSimpleModule_condensation_linearEquiv {e : R} (he : IsIdempotentElem e)
    (T : Type v) [AddCommGroup T] [Module (cornerRing R he) T]
    [IsSimpleModule (cornerRing R he) T] :
    ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module R S),
      IsSimpleModule R S ∧ Nontrivial (condensationModule he S) ∧
        Nonempty (condensationModule he S ≃ₗ[cornerRing R he] T) := by
  let U := ↥(e • (⊤ : Submodule ℤ R)) →ₗ[cornerRing R he] T
  let eU_equiv : condensationModule he U ≃ₗ[cornerRing R he] T := he.smulTopCoindEquiv T
  have : IsSimpleModule (cornerRing R he) (condensationModule he U) :=
    isSimpleModule_of_linearEquiv eU_equiv.symm
  have : Nontrivial T := nontrivial_of_isSimpleModule (A := cornerRing R he)
  have : Nontrivial (condensationModule he U) := eU_equiv.symm.injective.nontrivial
  let N : Submodule R U := Submodule.span R (e • (⊤ : Submodule ℤ U) : Set U)
  let eN_to_eU : condensationModule he N ≃ₗ[cornerRing R he] condensationModule he U :=
    { toFun := fun x ↦ ⟨x.1.1, he.mem_smul_top_iff_smul_eq_self.mpr <|
        congrArg Subtype.val (he.smul_eq_self_of_mem_smul_top x.2)⟩
      invFun := fun u ↦ ⟨⟨u.1, Submodule.subset_span u.2⟩,
        he.mem_smul_top_iff_smul_eq_self.mpr (Subtype.ext (he.smul_eq_self_of_mem_smul_top u.2))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [IsIdempotentElem.Corner.coe_smul])
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let W : Submodule R N :=
    { carrier := {x : N | ∃ L : Submodule R N, (∀ y ∈ L, e • (y : U) = 0) ∧ x ∈ L}
      zero_mem' := ⟨⊥, fun y hy ↦ by rw [(Submodule.mem_bot R).mp hy]; simp, Submodule.zero_mem ⊥⟩
      add_mem' := by
        rintro x₁ x₂ ⟨L₁, hL₁, hx₁⟩ ⟨L₂, hL₂, hx₂⟩
        refine ⟨L₁ ⊔ L₂, fun y hy ↦ ?_, Submodule.add_mem_sup hx₁ hx₂⟩
        rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        change e • ((y₁ : U) + (y₂ : U)) = 0
        rw [smul_add, hL₁ y₁ hy₁, hL₂ y₂ hy₂, add_zero]
      smul_mem' := by rintro r x ⟨L, hL, hx⟩; exact ⟨L, hL, L.smul_mem r hx⟩ }
  have hW_ann : ∀ x ∈ W, e • (x : U) = 0 := by rintro x ⟨L, hL, hx⟩; exact hL x hx
  have hW_ne_top : W ≠ ⊤ := by
    obtain ⟨u, hu0⟩ := exists_ne (0 : condensationModule he U)
    intro htop
    have h0 := hW_ann ⟨u.1, Submodule.subset_span u.2⟩ (by rw [htop]; trivial)
    rw [he.smul_eq_self_of_mem_smul_top u.2] at h0
    exact hu0 (Subtype.ext h0)
  have hW_coatom : IsCoatom W := by
    refine ⟨hW_ne_top, fun L hWL ↦ ?_⟩
    have hL_not_ann : ∃ x ∈ L, e • (x : U) ≠ 0 := by
      by_contra hall; push Not at hall
      exact (lt_irrefl W) (lt_of_lt_of_le hWL fun x hx ↦ ⟨L, hall, hx⟩)
    rcases hL_not_ann with ⟨x, hxL, hxne⟩
    let J : Submodule (cornerRing R he) (condensationModule he U) :=
      { carrier := {v | ∃ l ∈ L, (l : U) = v.1}
        zero_mem' := ⟨0, L.zero_mem, rfl⟩
        add_mem' := by
          rintro v₁ v₂ ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩
          exact ⟨l₁ + l₂, L.add_mem hl₁ hl₂, by simp [h₁, h₂]⟩
        smul_mem' := by
          rintro b v ⟨l, hl, hlv⟩
          exact ⟨b.1 • l, L.smul_mem b.1 hl, by simp [IsIdempotentElem.Corner.coe_smul, hlv]⟩ }
    have hJ_ne_bot : J ≠ ⊥ := by
      intro hbot
      let v : condensationModule he U :=
        ⟨e • (x : U), he.mem_smul_top_iff_smul_eq_self.mpr (by rw [smul_smul, he.eq])⟩
      have hvJ : v ∈ (⊥ : Submodule (cornerRing R he) (condensationModule he U)) :=
        hbot ▸ ⟨e • x, L.smul_mem e hxL, rfl⟩
      exact hxne (congrArg Subtype.val ((Submodule.mem_bot (cornerRing R he)).mp hvJ))
    have hJ_top : J = ⊤ := (eq_bot_or_eq_top J).resolve_left hJ_ne_bot
    rw [eq_top_iff]
    intro z _
    have hle : N ≤ Submodule.map N.subtype L := Submodule.span_le.mpr fun u hu ↦ by
      rcases (by rw [hJ_top]; trivial : (⟨u, hu⟩ : condensationModule he U) ∈ J) with ⟨l, hlL, hlu⟩
      exact ⟨l, hlL, hlu⟩
    rcases hle z.2 with ⟨l, hlL, hlz⟩
    exact (Subtype.ext hlz : l = z) ▸ hlL
  have : IsSimpleModule R (N ⧸ W) := isSimpleModule_iff_isCoatom.mpr hW_coatom
  have : Nontrivial (N ⧸ W) := nontrivial_of_isSimpleModule (A := R)
  let q_e : condensationModule he N →ₗ[cornerRing R he] condensationModule he (N ⧸ W) :=
    { toFun := fun x ↦ ⟨W.mkQ x.1, he.mem_smul_top_iff_smul_eq_self.mpr <| by
        rw [← W.mkQ.map_smul, he.smul_eq_self_of_mem_smul_top x.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (W.mkQ.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [IsIdempotentElem.Corner.coe_smul]) }
  have hqe_inj : Function.Injective q_e := by
    intro x₁ x₂ h
    have hmk : W.mkQ (x₁.1 - x₂.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
    have hann := hW_ann _ ((Submodule.Quotient.mk_eq_zero W).mp hmk)
    have hsub : e • ((x₁.1 - x₂.1 : N) : U) = (x₁.1 : U) - (x₂.1 : U) := by
      change e • ((x₁.1 : U) - (x₂.1 : U)) = (x₁.1 : U) - (x₂.1 : U)
      rw [smul_sub]
      exact congrArg₂ (· - ·) (congrArg Subtype.val (he.smul_eq_self_of_mem_smul_top x₁.2))
        (congrArg Subtype.val (he.smul_eq_self_of_mem_smul_top x₂.2))
    rw [hsub, sub_eq_zero] at hann
    exact Subtype.ext (Subtype.ext hann)
  have hqe_surj : Function.Surjective q_e := by
    intro y
    rcases Submodule.Quotient.mk_surjective W y.1 with ⟨n, hn⟩
    refine ⟨⟨e • n, he.mem_smul_top_iff_smul_eq_self.mpr (by rw [smul_smul, he.eq])⟩,
      Subtype.ext ?_⟩
    change W.mkQ (e • n) = y.1
    rw [W.mkQ.map_smul]
    change e • Submodule.Quotient.mk n = y.1
    rw [hn, he.smul_eq_self_of_mem_smul_top y.2]
  let eNW_equiv : condensationModule he (N ⧸ W) ≃ₗ[cornerRing R he] T :=
    ((LinearEquiv.ofBijective q_e ⟨hqe_inj, hqe_surj⟩).symm.trans eN_to_eU).trans eU_equiv
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : N ⧸ W)
  let π : R →ₗ[R] (N ⧸ W) := LinearMap.toSpanSingleton R (N ⧸ W) s₀
  let S := R ⧸ LinearMap.ker π
  let eS : S ≃ₗ[R] (N ⧸ W) :=
    π.quotKerEquivOfSurjective (toSpanSingleton_surjective_of_isSimpleModule hs₀)
  have hS_simple : IsSimpleModule R S := isSimpleModule_of_linearEquiv eS.symm
  let ψ : condensationModule he S ≃ₗ[cornerRing R he] T :=
    (condensationLinearEquiv he eS).trans eNW_equiv
  exact ⟨S, inferInstance, inferInstance, hS_simple, ψ.symm.injective.nontrivial, ⟨ψ⟩⟩

end Condensation

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The top-left matrix unit `E₀₀` in `Matrix (Fin 2) (Fin 2) ℚ` is idempotent. -/
theorem isIdempotentElem_matrixSingle_zero_rat :
    IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) := by
  change Matrix.single (0 : Fin 2) 0 (1 : ℚ) * Matrix.single 0 0 1 = Matrix.single 0 0 1
  simp [Matrix.single_mul_single_same]

/-- The top-left matrix unit `E₀₀` in `Matrix (Fin 2) (Fin 2) ℚ` is a full idempotent. -/
theorem isFullIdempotent_matrixSingle_zero_rat :
    IsFullIdempotent (Matrix (Fin 2) (Fin 2) ℚ)
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) := by
  rw [isFullIdempotent_iff_exists_sum_mul_mul]
  refine ⟨isIdempotentElem_matrixSingle_zero_rat, 2,
    fun i ↦ Matrix.single i 0 1, fun i ↦ Matrix.single 0 i 1, ?_⟩
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two, Matrix.single_mul_single_same]

/-- Concrete strict Morita context between `Matrix (Fin 2) (Fin 2) ℚ` and its corner ring at
`E₀₀`. -/
def moritaContextMatrixFinTwoRat :
    MoritaContext (Matrix (Fin 2) (Fin 2) ℚ)
      (cornerRing (Matrix (Fin 2) (Fin 2) ℚ) isIdempotentElem_matrixSingle_zero_rat)
      ↥(Ideal.span ({Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)} :
        Set (Matrix (Fin 2) (Fin 2) ℚ)))
      ↥(Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) •
        (⊤ : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ))) :=
  isFullIdempotent_matrixSingle_zero_rat.moritaContext

/-- The corner ring `E₀₀ M₂(ℚ) E₀₀` is isomorphic as a ring to `ℚ`. -/
def cornerRingMatrixSingleZeroRatRingEquiv :
    cornerRing (Matrix (Fin 2) (Fin 2) ℚ) isIdempotentElem_matrixSingle_zero_rat ≃+* ℚ where
  toFun x := x.1 0 0
  invFun q := isIdempotentElem_matrixSingle_zero_rat.compress (Matrix.single 0 0 q)
  left_inv x := Subtype.ext <| by
    dsimp only
    have hmul : Matrix.single (0 : Fin 2) 0 (1 : ℚ) * x.1 * Matrix.single 0 0 1 = x.1 := by
      rw [isIdempotentElem_matrixSingle_zero_rat.mul_corner_val x,
        isIdempotentElem_matrixSingle_zero_rat.corner_val_mul x]
    rw [IsIdempotentElem.val_compress, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
      one_mul, mul_one]
    refine Eq.trans ?_ hmul
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Fin.isValue] <;>
      norm_num
  right_inv q := by
    dsimp only; rw [IsIdempotentElem.val_compress]; simp [Matrix.single_mul_single_same]
  map_mul' x y := by
    have hx01 : x.1 0 1 = 0 := by
      have := congrFun (congrFun (isIdempotentElem_matrixSingle_zero_rat.corner_val_mul x) 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using this.symm
    have hy10 : y.1 1 0 = 0 := by
      have := congrFun (congrFun (isIdempotentElem_matrixSingle_zero_rat.mul_corner_val y) 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using this.symm
    change (x.1 * y.1) 0 0 = x.1 0 0 * y.1 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx01, hy10]
  map_add' _ _ := rfl

/-- Positive non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℚ`: `E₀₀` is a full idempotent, yields
a strict Morita context with its corner ring, and that corner ring is isomorphic to `ℚ`. -/
theorem moritaContext_positive_witness_matrixFinTwoRat :
    IsFullIdempotent (Matrix (Fin 2) (Fin 2) ℚ) (Matrix.single (0 : Fin 2) 0 (1 : ℚ)) ∧
      IsMoritaEquivalent ℤ (Matrix (Fin 2) (Fin 2) ℚ)
        (cornerRing (Matrix (Fin 2) (Fin 2) ℚ) isIdempotentElem_matrixSingle_zero_rat) ∧
      Nonempty (cornerRing (Matrix (Fin 2) (Fin 2) ℚ) isIdempotentElem_matrixSingle_zero_rat ≃+*
        ℚ) :=
  ⟨isFullIdempotent_matrixSingle_zero_rat,
    isMoritaEquivalent_int_congr moritaContextMatrixFinTwoRat.isMoritaEquivalent,
    ⟨cornerRingMatrixSingleZeroRatRingEquiv⟩⟩

/-- `(1, 0)` is an idempotent in `ℚ × ℚ`. -/
theorem isIdempotentElem_fst_prodRat : IsIdempotentElem ((1 : ℚ), (0 : ℚ)) := by ext <;> simp

/-- `(1, 0)` is not a full idempotent in `ℚ × ℚ`. -/
theorem not_isFullIdempotent_fst_prodRat : ¬ IsFullIdempotent (ℚ × ℚ) ((1 : ℚ), (0 : ℚ)) := by
  rw [isFullIdempotent_iff_exists_sum_mul_mul]
  rintro ⟨_, n, a, b, hsum⟩
  have h2 := congrArg Prod.snd hsum
  simp [Prod.snd_sum] at h2

/-- `(1, 0)` is a block idempotent of `ℚ × ℚ`. -/
theorem isBlockIdempotent_fst_prodRat : Ring.IsBlockIdempotent ((1 : ℚ), (0 : ℚ)) := by
  rw [Ring.isBlockIdempotent_iff]
  refine ⟨TauCeti.mem_centralIdempotents.mpr ⟨isIdempotentElem_fst_prodRat,
    Subring.mem_center_iff.mpr fun x ↦ mul_comm x _⟩, by decide, ?_⟩
  intro c₁ c₂ hc₁ _ hmul hadd
  have hj₁ : c₁.2 * c₁.2 = c₁.2 :=
    congrArg Prod.snd (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁)
  have h12 : c₁.1 * c₂.1 = 0 := congrArg Prod.fst hmul
  have h22 : c₁.2 * c₂.2 = 0 := congrArg Prod.snd hmul
  have ha2 : c₁.2 + c₂.2 = 0 := congrArg Prod.snd hadd
  have hc12 : c₁.2 = 0 := by
    have : c₁.2 * (c₁.2 + c₂.2) = 0 := by rw [ha2, mul_zero]
    rwa [mul_add, hj₁, h22, add_zero] at this
  have hc22 : c₂.2 = 0 := by rwa [hc12, zero_add] at ha2
  rcases mul_eq_zero.mp h12 with h1 | h2
  · exact Or.inl (Prod.ext h1 hc12)
  · exact Or.inr (Prod.ext h2 hc22)

/-- `(0, 1)` is a block idempotent of `ℚ × ℚ`. -/
theorem isBlockIdempotent_snd_prodRat : Ring.IsBlockIdempotent ((0 : ℚ), (1 : ℚ)) := by
  let σ : (ℚ × ℚ) ≃+* (ℚ × ℚ) := RingEquiv.prodComm
  simpa [σ] using isBlockIdempotent_fst_prodRat.map σ

/-- `ℚ × ℚ` is not Morita equivalent to `ℚ` (they have non-isomorphic centers). -/
theorem not_isMoritaEquivalent_prodRat_rat : ¬ IsMoritaEquivalent ℤ (ℚ × ℚ) ℚ := by
  intro h
  rcases (isMoritaEquivalent_iff_nonempty_algEquiv_of_commRing (R := ℤ)).mp h with ⟨e⟩
  have hmul : e (1, 0) * e (0, 1) = 0 := by
    rw [← map_mul, show ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 by ext <;> simp, map_zero]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst (e.injective (h1.trans (map_zero e).symm)))
  · exact one_ne_zero (congrArg Prod.snd (e.injective (h2.trans (map_zero e).symm)))

/-- Negative and block-separation witness on `ℚ × ℚ`: `(1, 0)` is an idempotent that is not full,
`(1, 0)` and `(0, 1)` are two distinct block idempotents, and `ℚ × ℚ` is not Morita equivalent to
`ℚ`. -/
theorem block_negative_witness_prodRat :
    IsIdempotentElem ((1 : ℚ), (0 : ℚ)) ∧
      ¬ IsFullIdempotent (ℚ × ℚ) ((1 : ℚ), (0 : ℚ)) ∧
      Ring.IsBlockIdempotent ((1 : ℚ), (0 : ℚ)) ∧
      Ring.IsBlockIdempotent ((0 : ℚ), (1 : ℚ)) ∧
      ((1 : ℚ), (0 : ℚ)) ≠ ((0 : ℚ), (1 : ℚ)) ∧
      ¬ IsMoritaEquivalent ℤ (ℚ × ℚ) ℚ :=
  ⟨isIdempotentElem_fst_prodRat, not_isFullIdempotent_fst_prodRat,
    isBlockIdempotent_fst_prodRat, isBlockIdempotent_snd_prodRat, by decide,
    not_isMoritaEquivalent_prodRat_rat⟩

/-- Condensation witness on `ℚ × ℚ` with `e = (1, 0)`: the simple module `ℚ × {0}` condenses to a
simple `e(ℚ × ℚ)e`-module, while the simple module `{0} × ℚ` is annihilated by `e`. -/
theorem condensation_witness_prodRat :
    let M₁ := ↥(Ideal.span ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) : Ideal (ℚ × ℚ))
    let M₂ := ↥(Ideal.span ({((0 : ℚ), (1 : ℚ))} : Set (ℚ × ℚ)) : Ideal (ℚ × ℚ))
    IsSimpleModule (ℚ × ℚ) M₁ ∧
      IsSimpleModule (ℚ × ℚ) M₂ ∧
      IsSimpleModule (cornerRing (ℚ × ℚ) isIdempotentElem_fst_prodRat)
        (condensationModule isIdempotentElem_fst_prodRat M₁) ∧
      Subsingleton (condensationModule isIdempotentElem_fst_prodRat M₂) := by
  intro M₁ M₂
  have : Nontrivial M₁ :=
    ⟨⟨⟨((1 : ℚ), (0 : ℚ)), Ideal.subset_span rfl⟩, 0,
      fun h ↦ one_ne_zero (congrArg (fun z : M₁ ↦ z.1.1) h)⟩⟩
  have hM₁_simple : IsSimpleModule (ℚ × ℚ) M₁ := isSimpleModule_of_forall_smul fun x y hx0 ↦ by
    rcases Ideal.mem_span_singleton'.mp x.2 with ⟨a, ha⟩
    rcases Ideal.mem_span_singleton'.mp y.2 with ⟨b, hb⟩
    have hx2 : x.1.2 = 0 := by rw [← ha]; simp
    have hx1 : x.1.1 ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (Prod.ext h0 hx2))
    refine ⟨(y.1.1 * (x.1.1)⁻¹, (0 : ℚ)), Subtype.ext <| Prod.ext ?_ ?_⟩
    · change y.1.1 * (x.1.1)⁻¹ * x.1.1 = y.1.1; rw [mul_assoc, inv_mul_cancel₀ hx1, mul_one]
    · change 0 * x.1.2 = y.1.2; rw [zero_mul, ← hb]; simp
  have : Nontrivial M₂ :=
    ⟨⟨⟨((0 : ℚ), (1 : ℚ)), Ideal.subset_span rfl⟩, 0,
      fun h ↦ one_ne_zero (congrArg (fun z : M₂ ↦ z.1.2) h)⟩⟩
  have hM₂_simple : IsSimpleModule (ℚ × ℚ) M₂ := isSimpleModule_of_forall_smul fun x y hx0 ↦ by
    rcases Ideal.mem_span_singleton'.mp x.2 with ⟨a, ha⟩
    rcases Ideal.mem_span_singleton'.mp y.2 with ⟨b, hb⟩
    have hx1 : x.1.1 = 0 := by rw [← ha]; simp
    have hx2 : x.1.2 ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (Prod.ext hx1 h0))
    refine ⟨((0 : ℚ), y.1.2 * (x.1.2)⁻¹), Subtype.ext <| Prod.ext ?_ ?_⟩
    · change 0 * x.1.1 = y.1.1; rw [zero_mul, ← hb]; simp
    · change y.1.2 * (x.1.2)⁻¹ * x.1.2 = y.1.2; rw [mul_assoc, inv_mul_cancel₀ hx2, mul_one]
  have hM₁_nontriv : Nontrivial (condensationModule isIdempotentElem_fst_prodRat M₁) := by
    rw [nontrivial_condensationModule_iff]
    refine ⟨⟨((1 : ℚ), (0 : ℚ)), Ideal.subset_span rfl⟩, fun h0 ↦ ?_⟩
    have h1 := congrArg (fun z : M₁ ↦ z.1.1) h0
    change (1 : ℚ) * 1 = 0 at h1; norm_num at h1
  have hM₂_zero : ∀ z : condensationModule isIdempotentElem_fst_prodRat M₂, (z.1 : ℚ × ℚ) = 0 := by
    intro z
    have h1 := congrArg Subtype.val
      (isIdempotentElem_fst_prodRat.smul_eq_self_of_mem_smul_top z.2)
    rcases Ideal.mem_span_singleton'.mp z.1.2 with ⟨a, ha⟩
    rw [← h1]; change ((1 : ℚ), (0 : ℚ)) * (z.1 : ℚ × ℚ) = 0; rw [← ha]; ext <;> simp
  exact ⟨hM₁_simple, hM₂_simple,
    isSimpleModule_condensation_of_nontrivial isIdempotentElem_fst_prodRat,
    ⟨fun x y ↦ Subtype.ext (Subtype.ext ((hM₂_zero x).trans (hM₂_zero y).symm))⟩⟩

end Witnesses

end ModularRep
