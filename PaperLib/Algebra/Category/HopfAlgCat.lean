module

public import PaperLib.Algebra.Coalgebra.Basic
public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.Algebra.Category.HopfAlgCat.Basic
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.GroupLike.Map

import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# Categories of Coalgebras, Bialgebras, and Hopf Algebras

Group-like adjunction ladder, opposite/coopposite equivalences, zero/terminal objects, and
naturality of the antipode across `CoalgCat`, `BialgCat`, and `HopfAlgCat`.

## Main declarations

- `PUnit.instCoalgebra`, `PUnit.zeroCoalgHom`, `CoalgCat.isInitialPUnit`, `CoalgCat.isTerminalRing`,
  `BialgCat.isZero_ring`, `HopfAlgCat.isZero_ring`, `CoalgCat.not_preservesTerminal_forget`,
  `BialgCat.not_preservesTerminal_forget`, `HopfAlgCat.not_preservesTerminal_forget`,
  `HopfAlgCat.fullyFaithfulForget₂ToBialgCat`, `HopfAlgCat.fullyFaithfulForget₂ToBialgCat_def`,
  `CoalgCat.isIso_iff_bijective`, `BialgCat.isIso_iff_bijective`, `HopfAlgCat.isIso_iff_bijective`.
- `CoalgCat.finsuppFunctor`, `CoalgCat.groupLikeFunctor`, `CoalgCat.finsuppGroupLikeAdjunction`,
  `BialgCat.monoidAlgebraFunctor`, `BialgCat.groupLikeMonFunctor`,
  `BialgCat.monoidAlgebraGroupLikeAdjunction`, `HopfAlgCat.groupAlgebraFunctor`,
  `HopfAlgCat.groupLikeGrpFunctor`, `HopfAlgCat.groupAlgebraGroupLikeAdjunction`.
- `CoalgCat.coopFunctor`, `CoalgCat.coopEquivalence`, `BialgCat.opFunctor`,
  `BialgCat.opEquivalence`, `BialgCat.coopFunctor`, `BialgCat.coopEquivalence`,
  `BialgCat.opCompCoopIso`, `HopfAlgCat.opCoopFunctor`, `HopfAlgCat.antipodeNatTrans`,
  `HopfAlgCat.antipodeIsoOfBijective`, `HopfAlgCat.isIso_antipodeNatTrans_app_iff`.
-/

@[expose] public section
open CategoryTheory Coalgebra Bialgebra HopfAlgebra
universe v u
/-! ### 1. Algebraic preliminaries: trivial coalgebra, monoid-algebra lifts, and op/coop maps -/
namespace PUnit
section Coalgebra
variable {R : Type u} [CommSemiring R]
/-- Trivial `R`-coalgebra structure on `PUnit` with zero comultiplication and zero counit. -/
instance instCoalgebra : Coalgebra R PUnit.{v + 1} where
  comul := 0
  counit := 0
  coassoc := Subsingleton.elim _ _
  rTensor_counit_comp_comul := Subsingleton.elim _ _
  lTensor_counit_comp_comul := Subsingleton.elim _ _

/-- Comultiplication on the trivial `R`-coalgebra `PUnit` is zero. -/
@[simp, grind =] theorem comul_eq_zero : Coalgebra.comul (R := R) (A := PUnit.{v + 1}) = 0 := rfl

/-- Counit on the trivial `R`-coalgebra `PUnit` is zero. -/
@[simp, grind =] theorem counit_eq_zero : Coalgebra.counit (R := R) (A := PUnit.{v + 1}) = 0 := rfl

variable (R) in
/-- Unique `R`-coalgebra homomorphism `0 : PUnit →ₗc[R] C` into any `R`-coalgebra `C`. -/
def zeroCoalgHom (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    PUnit.{v + 1} →ₗc[R] C where
  toLinearMap := 0
  counit_comp := Subsingleton.elim _ _
  map_comp_comul := LinearMap.ext fun x ↦ PUnit.casesOn x (by simp)

/-- Underlying linear map of `PUnit.zeroCoalgHom R C` is `0`. -/
theorem zeroCoalgHom_def (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    (zeroCoalgHom.{v} R C : PUnit.{v + 1} →ₗ[R] C) = 0 := rfl

/-- Pointwise evaluation of `PUnit.zeroCoalgHom R C`. -/
@[simp, grind =] theorem zeroCoalgHom_apply (C : Type*) [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (x : PUnit.{v + 1}) : zeroCoalgHom.{v} R C x = 0 := rfl

/-- Uniqueness of `R`-coalgebra homomorphisms out of `PUnit`. -/
theorem coalgHom_eq_zeroCoalgHom {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (f : PUnit.{v + 1} →ₗc[R] C) : f = zeroCoalgHom.{v} R C :=
  CoalgHom.ext fun x ↦ PUnit.casesOn x (map_zero f)
end Coalgebra
end PUnit

namespace MonoidAlgebra
section GroupLikeLift
variable {R : Type u} [CommSemiring R]
variable (R) in
/-- Canonical `R`-coalgebra isomorphism `MonoidAlgebra R X ≃ₗc[R] (X →₀ R)`. -/
noncomputable def coeffCoalgEquiv (X : Type v) : MonoidAlgebra R X ≃ₗc[R] (X →₀ R) where
  __ := MonoidAlgebra.coeffLinearEquiv R (M := X)
  counit_comp := by
    ext
    simp
  map_comp_comul := by
    ext
    simp

/-- Underlying linear equivalence of `coeffCoalgEquiv R X`. -/
theorem coeffCoalgEquiv_def (X : Type v) :
    (coeffCoalgEquiv R X).toLinearEquiv = MonoidAlgebra.coeffLinearEquiv R (M := X) := rfl

/-- Forward application of `coeffCoalgEquiv R X` extracts coefficients. -/
@[simp, grind =] theorem coeffCoalgEquiv_apply (X : Type v) (f : MonoidAlgebra R X) :
    coeffCoalgEquiv R X f = f.coeff := rfl

/-- Inverse of `coeffCoalgEquiv R X` sends coefficients back via `MonoidAlgebra.ofCoeff`. -/
@[simp, grind =] theorem coeffCoalgEquiv_symm_apply (X : Type v) (f : X →₀ R) :
    (coeffCoalgEquiv R X).symm f = MonoidAlgebra.ofCoeff f := rfl

variable (R) in
/-- Group-like monoid homomorphism `M →* GroupLike R (MonoidAlgebra R M)` sending `m` to
`MonoidAlgebra.single m 1`, factored through `Finsupp.singleGroupLike R m` via
`(MonoidAlgebra.coeffCoalgEquiv R M).symm`. -/
noncomputable def singleGroupLikeHom (M : Type v) [Monoid M] :
    M →* GroupLike R (MonoidAlgebra R M) where
  toFun m := CoalgEquiv.mapGroupLike (coeffCoalgEquiv R M).symm (Finsupp.singleGroupLike R m)
  map_one' := GroupLike.ext <| by
    simp only [CoalgEquiv.val_mapGroupLike, coeffCoalgEquiv_symm_apply, Finsupp.val_singleGroupLike,
      MonoidAlgebra.ofCoeff_single]
    exact MonoidAlgebra.one_def.symm
  map_mul' m₁ m₂ := GroupLike.ext <| by
    simp only [CoalgEquiv.val_mapGroupLike, coeffCoalgEquiv_symm_apply, Finsupp.val_singleGroupLike,
      GroupLike.val_mul, MonoidAlgebra.ofCoeff_single, MonoidAlgebra.single_mul_single, one_mul]

/-- Definitional bridge expressing `singleGroupLikeHom R M m` as the coalgebra-equivalence
transport of `Finsupp.singleGroupLike R m` along `(coeffCoalgEquiv R M).symm`. -/
theorem singleGroupLikeHom_apply {M : Type v} [Monoid M] (m : M) :
    singleGroupLikeHom R M m =
      CoalgEquiv.mapGroupLike (coeffCoalgEquiv R M).symm (Finsupp.singleGroupLike R m) := rfl

/-- Transporting `singleGroupLikeHom R M m` along `coeffCoalgEquiv R M` recovers the canonical
`Finsupp.singleGroupLike R m`. -/
@[simp, grind =] theorem mapGroupLike_coeffCoalgEquiv_singleGroupLikeHom {M : Type v} [Monoid M]
    (m : M) :
    CoalgEquiv.mapGroupLike (coeffCoalgEquiv R M) (singleGroupLikeHom R M m) =
      Finsupp.singleGroupLike R m := by
  ext
  simp [singleGroupLikeHom_apply]

/-- Underlying element of `singleGroupLikeHom R M m` is `MonoidAlgebra.single m 1`. -/
@[simp, grind =] theorem val_singleGroupLikeHom {M : Type v} [Monoid M] (m : M) :
    (singleGroupLikeHom R M m : MonoidAlgebra R M) = MonoidAlgebra.single m 1 := by
  simp [singleGroupLikeHom_apply]

/-- Universal lifting of `σ : M →* GroupLike R B` to `MonoidAlgebra R M →ₐc[R] B`. -/
noncomputable def liftGroupLikeMonBialgHom {M : Type v} [Monoid M] {B : Type*} [Semiring B]
    [Bialgebra R B] (σ : M →* GroupLike R B) : MonoidAlgebra R M →ₐc[R] B :=
  (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := B)).comp (MonoidAlgebra.mapDomainBialgHom R σ)

/-- Definitional unfolding of `liftGroupLikeMonBialgHom σ`. -/
theorem liftGroupLikeMonBialgHom_def {M : Type v} [Monoid M] {B : Type*} [Semiring B]
    [Bialgebra R B] (σ : M →* GroupLike R B) :
    liftGroupLikeMonBialgHom σ = (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := B)).comp
      (MonoidAlgebra.mapDomainBialgHom R σ) := rfl

/-- Evaluating `liftGroupLikeMonBialgHom σ` on a single monomial `MonoidAlgebra.single m r`. -/
@[simp, grind =] theorem liftGroupLikeMonBialgHom_single {M : Type v} [Monoid M] {B : Type*}
    [Semiring B] [Bialgebra R B] (σ : M →* GroupLike R B) (m : M) (r : R) :
    liftGroupLikeMonBialgHom σ (MonoidAlgebra.single m r) = r • (σ m : B) := by
  rw [liftGroupLikeMonBialgHom_def, BialgHom.comp_apply, MonoidAlgebra.mapDomainBialgHom_single,
    MonoidAlgebra.liftGroupLikeBialgHom_single]

/-- Restricting `liftGroupLikeMonBialgHom σ` to group-like basis elements recovers `σ`. -/
@[simp, grind =]
theorem mapGroupLike_comp_singleGroupLikeHom_liftGroupLikeMonBialgHom {M : Type v} [Monoid M]
    {B : Type*} [Semiring B] [Bialgebra R B] (σ : M →* GroupLike R B) :
    (liftGroupLikeMonBialgHom σ).mapGroupLike.comp (singleGroupLikeHom R M) = σ :=
  MonoidHom.ext fun m ↦ GroupLike.ext <| by simp

/-- Two `R`-bialgebra homomorphisms out of `MonoidAlgebra R M` agree whenever they agree on all
group-like basis elements `MonoidAlgebra.single m 1`. -/
theorem bialgHom_ext_single_one {M : Type v} [Monoid M] {B : Type*} [Semiring B] [Bialgebra R B]
    {f g : MonoidAlgebra R M →ₐc[R] B}
    (h : ∀ m : M, f (MonoidAlgebra.single m 1) = g (MonoidAlgebra.single m 1)) : f = g :=
  MonoidAlgebra.bialgHom_ext h <| AlgHom.ext fun r ↦ by
    have h1 : MonoidAlgebra.single (1 : M) r = r • (1 : MonoidAlgebra R M) := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MonoidAlgebra.singleOneAlgHom_apply, h1,
      BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, map_smul, map_smul, map_one, map_one]

variable (R) in
/-- Bijection `(MonoidAlgebra R M →ₐc[R] B) ≃ (M →* GroupLike R B)` via evaluation on basis. -/
noncomputable def liftGroupLikeMonBialgHomEquiv (M : Type v) [Monoid M] (B : Type*) [Semiring B]
    [Bialgebra R B] : (MonoidAlgebra R M →ₐc[R] B) ≃ (M →* GroupLike R B) where
  toFun f := f.mapGroupLike.comp (singleGroupLikeHom R M)
  invFun := liftGroupLikeMonBialgHom
  left_inv f := bialgHom_ext_single_one fun m ↦ by simp
  right_inv := mapGroupLike_comp_singleGroupLikeHom_liftGroupLikeMonBialgHom

/-- Definitional unfolding of `liftGroupLikeMonBialgHomEquiv R M B f`. -/
theorem liftGroupLikeMonBialgHomEquiv_def (M : Type v) [Monoid M] (B : Type*) [Semiring B]
    [Bialgebra R B] (f : MonoidAlgebra R M →ₐc[R] B) :
    liftGroupLikeMonBialgHomEquiv R M B f = f.mapGroupLike.comp (singleGroupLikeHom R M) := rfl

/-- Forward evaluation of `liftGroupLikeMonBialgHomEquiv R M B f` at `m : M`. -/
@[simp, grind =] theorem liftGroupLikeMonBialgHomEquiv_apply {M : Type v} [Monoid M] {B : Type*}
    [Semiring B] [Bialgebra R B] (f : MonoidAlgebra R M →ₐc[R] B) (m : M) :
    (liftGroupLikeMonBialgHomEquiv R M B f m : B) = f (MonoidAlgebra.single m 1) := by
  rw [liftGroupLikeMonBialgHomEquiv_def, MonoidHom.comp_apply, BialgHom.val_mapGroupLike,
    val_singleGroupLikeHom]

/-- Inverse of `liftGroupLikeMonBialgHomEquiv R M B` is `liftGroupLikeMonBialgHom`. -/
@[simp, grind =] theorem liftGroupLikeMonBialgHomEquiv_symm_apply {M : Type v} [Monoid M]
    {B : Type*} [Semiring B] [Bialgebra R B] (σ : M →* GroupLike R B) :
    (liftGroupLikeMonBialgHomEquiv R M B).symm σ = liftGroupLikeMonBialgHom σ := rfl
end GroupLikeLift
end MonoidAlgebra

namespace CoalgHom
section Coop
variable {R C D E : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid E] [Module R E] [Coalgebra R E]
/-- Coopposite `R`-coalgebra homomorphism `Coop C →ₗc[R] Coop D` induced by `f : C →ₗc[R] D`. -/
noncomputable def coop (f : C →ₗc[R] D) : Coalgebra.Coop C →ₗc[R] Coalgebra.Coop D where
  toLinearMap := (Coop.coopLinearEquiv R).toLinearMap ∘ₗ f.toLinearMap ∘ₗ
    (Coop.coopLinearEquiv R).symm.toLinearMap
  counit_comp := LinearMap.ext fun ⟨c⟩ ↦ CoalgHomClass.counit_comp_apply f c
  map_comp_comul := LinearMap.ext fun ⟨c⟩ ↦ by
    let g : Coalgebra.Coop C →ₗ[R] Coalgebra.Coop D := (Coop.coopLinearEquiv R).toLinearMap ∘ₗ
      f.toLinearMap ∘ₗ (Coop.coopLinearEquiv R).symm.toLinearMap
    change TensorProduct.map g g (comul (R := R) (Coop.cop c)) = comul (R := R) (Coop.cop (f c))
    have hfc := (CoalgHomClass.map_comp_comul_apply f c).symm
    rw [Coop.comul_cop, Coop.comul_cop, hfc, ← (ℛ R c).eq]
    simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Underlying linear map of `f.coop`. -/
theorem coop_def (f : C →ₗc[R] D) :
    (f.coop : Coalgebra.Coop C →ₗ[R] Coalgebra.Coop D) = (Coop.coopLinearEquiv R).toLinearMap ∘ₗ
      f.toLinearMap ∘ₗ (Coop.coopLinearEquiv R).symm.toLinearMap := rfl

/-- Pointwise evaluation of `CoalgHom.coop f`. -/
@[simp, grind =] theorem coop_apply (f : C →ₗc[R] D) (x : Coalgebra.Coop C) :
    f.coop x = Coop.cop (f x.uncop) := rfl

/-- `CoalgHom.coop` preserves the identity coalgebra homomorphism. -/
@[simp, grind =] theorem coop_id : (CoalgHom.id R C).coop = CoalgHom.id R (Coalgebra.Coop C) :=
  CoalgHom.ext fun ⟨c⟩ ↦ Eq.refl (Coop.cop c)

/-- `CoalgHom.coop` preserves composition of coalgebra homomorphisms. -/
@[simp, grind =] theorem coop_comp (g : D →ₗc[R] E) (f : C →ₗc[R] D) :
    (g.comp f).coop = g.coop.comp f.coop := CoalgHom.ext fun ⟨c⟩ ↦ Eq.refl (Coop.cop (g (f c)))
end Coop
end CoalgHom

namespace BialgHom
section OpCoop
variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B] [Semiring C] [Bialgebra R C]
/-- Opposite `R`-bialgebra homomorphism `Aᵐᵒᵖ →ₐc[R] Bᵐᵒᵖ` induced by `f : A →ₐc[R] B`. -/
noncomputable def op (f : A →ₐc[R] B) : Aᵐᵒᵖ →ₐc[R] Bᵐᵒᵖ :=
  BialgHom.ofAlgHom f.toAlgHom.op
    (AlgHom.toLinearMap_injective <| LinearMap.ext fun x ↦
      MulOpposite.rec' (fun a ↦ CoalgHomClass.counit_comp_apply f a) x)
    (AlgHom.toLinearMap_injective <| LinearMap.ext fun x ↦ by
      refine MulOpposite.rec' (fun a ↦ ?_) x
      change (Algebra.TensorProduct.map f.toAlgHom.op f.toAlgHom.op)
        (comul (MulOpposite.op a)) = comul (MulOpposite.op (f a))
      rw [MulOpposite.comul_op, MulOpposite.comul_op,
        (CoalgHomClass.map_comp_comul_apply f a).symm, ← (ℛ R a).eq, map_sum, map_sum, map_sum,
        map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- Underlying algebra homomorphism of `BialgHom.op f`. -/
theorem op_def (f : A →ₐc[R] B) : (f.op : Aᵐᵒᵖ →ₐ[R] Bᵐᵒᵖ) = f.toAlgHom.op :=
  AlgHom.ext fun x ↦ MulOpposite.rec' (fun a ↦ Eq.refl (MulOpposite.op (f a))) x

/-- Pointwise evaluation of `BialgHom.op f`. -/
@[simp, grind =] theorem op_apply (f : A →ₐc[R] B) (x : Aᵐᵒᵖ) :
    f.op x = MulOpposite.op (f x.unop) := rfl

/-- `BialgHom.op` preserves the identity bialgebra homomorphism. -/
@[simp, grind =] theorem op_id : (BialgHom.id R A).op = BialgHom.id R Aᵐᵒᵖ :=
  BialgHom.ext fun x ↦ MulOpposite.rec' (fun a ↦ Eq.refl (MulOpposite.op a)) x

/-- `BialgHom.op` preserves composition of bialgebra homomorphisms. -/
@[simp, grind =] theorem op_comp (g : B →ₐc[R] C) (f : A →ₐc[R] B) :
    (g.comp f).op = g.op.comp f.op :=
  BialgHom.ext fun x ↦ MulOpposite.rec' (fun a ↦ Eq.refl (MulOpposite.op (g (f a)))) x

/-- Coopposite `R`-bialgebra homomorphism `Coop A →ₐc[R] Coop B` induced by `f : A →ₐc[R] B`. -/
noncomputable def coop (f : A →ₐc[R] B) : Coalgebra.Coop A →ₐc[R] Coalgebra.Coop B where
  __ := f.toCoalgHom.coop
  map_one' := Coop.ext (map_one f)
  map_mul' x y := Coop.ext (map_mul f x.uncop y.uncop)

/-- Underlying coalgebra homomorphism of `BialgHom.coop f`. -/
theorem coop_def (f : A →ₐc[R] B) :
    (f.coop : Coalgebra.Coop A →ₗc[R] Coalgebra.Coop B) = f.toCoalgHom.coop := rfl

/-- Pointwise evaluation of `BialgHom.coop f`. -/
@[simp, grind =] theorem coop_apply (f : A →ₐc[R] B) (x : Coalgebra.Coop A) :
    f.coop x = Coop.cop (f x.uncop) := rfl

/-- `BialgHom.coop` preserves the identity bialgebra homomorphism. -/
@[simp, grind =] theorem coop_id : (BialgHom.id R A).coop = BialgHom.id R (Coalgebra.Coop A) :=
  BialgHom.ext fun ⟨a⟩ ↦ Eq.refl (Coop.cop a)

/-- `BialgHom.coop` preserves composition of bialgebra homomorphisms. -/
@[simp, grind =] theorem coop_comp (g : B →ₐc[R] C) (f : A →ₐc[R] B) :
    (g.comp f).coop = g.coop.comp f.coop := BialgHom.ext fun ⟨a⟩ ↦ Eq.refl (Coop.cop (g (f a)))
end OpCoop
end BialgHom

namespace BialgEquiv
section OpOp
variable (R B : Type*) [CommSemiring R] [Semiring B] [Bialgebra R B]
/-- Double-opposite `R`-bialgebra isomorphism `(Bᵐᵒᵖ)ᵐᵒᵖ ≃ₐc[R] B`. -/
noncomputable def opOp : Bᵐᵒᵖᵐᵒᵖ ≃ₐc[R] B :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.opOp R B).symm
    (AlgHom.toLinearMap_injective <| LinearMap.ext fun x ↦
      MulOpposite.rec' (fun y ↦ MulOpposite.rec' (fun b ↦ Eq.refl (counit (R := R) b)) y) x)
    (AlgHom.toLinearMap_injective <| LinearMap.ext fun x ↦ by
      refine MulOpposite.rec' (fun y ↦ MulOpposite.rec' (fun b ↦ ?_) y) x
      change (Algebra.TensorProduct.map (AlgEquiv.opOp R B).symm.toAlgHom
        (AlgEquiv.opOp R B).symm.toAlgHom) (comul (MulOpposite.op (MulOpposite.op b))) = comul b
      rw [MulOpposite.comul_op, MulOpposite.comul_op, ← (ℛ R b).eq, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- Underlying algebra equivalence of `BialgEquiv.opOp R B`. -/
theorem opOp_def : (opOp R B).toAlgEquiv = (AlgEquiv.opOp R B).symm :=
  AlgEquiv.ext fun x ↦ MulOpposite.rec' (fun y ↦ MulOpposite.rec' (fun b ↦ Eq.refl b) y) x

/-- Pointwise evaluation of `BialgEquiv.opOp R B`. -/
@[simp, grind =] theorem opOp_apply (x : Bᵐᵒᵖᵐᵒᵖ) : opOp R B x = x.unop.unop := rfl

/-- Pointwise evaluation of `(BialgEquiv.opOp R B).symm`. -/
@[simp, grind =] theorem opOp_symm_apply (b : B) :
    (opOp R B).symm b = MulOpposite.op (MulOpposite.op b) := rfl
end OpOp
end BialgEquiv
/-! ### 2. `CoalgCat`: isomorphism reflection, initial/terminal objects, adjunction, and coop -/
namespace CoalgCat
section Basic
variable {R : Type u} [CommRing R]
/-- The forgetful functor `CoalgCat R ⥤ ModuleCat R` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂ToModuleCat :
    (forget₂ (CoalgCat.{v} R) (ModuleCat.{v} R)).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let i := asIso ((forget₂ (CoalgCat.{v} R) (ModuleCat.{v} R)).map f)
    let e : X ≃ₗc[R] Y := { f.toCoalgHom, i.toLinearEquiv with }
    exact e.toCoalgIso.isIso_hom

/-- A morphism in `CoalgCat R` is an isomorphism if and only if its underlying map is bijective. -/
theorem isIso_iff_bijective {C D : CoalgCat.{v} R} (f : C ⟶ D) :
    IsIso f ↔ Function.Bijective f := ConcreteCategory.isIso_iff_bijective f

variable (R) in
/-- `PUnit` with zero comultiplication and zero counit is initial in `CoalgCat R`. -/
def isInitialPUnit : Limits.IsInitial (CoalgCat.of R PUnit.{v + 1}) :=
  Limits.IsInitial.ofUniqueHom (fun C ↦ ofHom (PUnit.zeroCoalgHom R C)) fun C f ↦
    hom_ext f (ofHom (PUnit.zeroCoalgHom R C)) (PUnit.coalgHom_eq_zeroCoalgHom f.toCoalgHom)

/-- Unique morphism out of `PUnit` in `CoalgCat R` is `PUnit.zeroCoalgHom R C`. -/
theorem isInitialPUnit_def (C : CoalgCat.{v} R) :
    (isInitialPUnit.{v} R).to C = ofHom (PUnit.zeroCoalgHom R C) := rfl

/-- Underlying coalgebra homomorphism of `(isInitialPUnit R).to C`. -/
@[simp, grind =] theorem isInitialPUnit_to_toCoalgHom (C : CoalgCat.{v} R) :
    ((isInitialPUnit.{v} R).to C).toCoalgHom = PUnit.zeroCoalgHom R C := rfl

/-- `CoalgCat R` has an initial object. -/
instance instHasInitial : Limits.HasInitial (CoalgCat.{v} R) :=
  Limits.IsInitial.hasInitial (isInitialPUnit.{v} R)

variable (R) in
/-- The base ring `R` is terminal in `CoalgCat.{u} R`, with unique morphism `C ⟶ of R R` given by
`Coalgebra.counitCoalgHom R C`. -/
noncomputable def isTerminalRing : Limits.IsTerminal (CoalgCat.of.{u} R R) :=
  Limits.IsTerminal.ofUniqueHom (fun C ↦ ofHom (Coalgebra.counitCoalgHom R C)) fun C f ↦
    hom_ext f _ (Coalgebra.ext_to_ring (A := C) f.toCoalgHom (Coalgebra.counitCoalgHom R C))

/-- Unique morphism into `of R R` in `CoalgCat.{u} R` is `Coalgebra.counitCoalgHom R C`. -/
theorem isTerminalRing_def (C : CoalgCat.{u} R) :
    (isTerminalRing R).from C = ofHom (Coalgebra.counitCoalgHom R C) := rfl

/-- Underlying coalgebra homomorphism of `(isTerminalRing R).from C`. -/
@[simp, grind =] theorem isTerminalRing_from_toCoalgHom (C : CoalgCat.{u} R) :
    ((isTerminalRing R).from C).toCoalgHom = Coalgebra.counitCoalgHom R C := rfl

/-- `CoalgCat.{u} R` has a terminal object. -/
instance instHasTerminal : Limits.HasTerminal (CoalgCat.{u} R) :=
  Limits.IsTerminal.hasTerminal (isTerminalRing R)

/-- Over a nontrivial commutative ring `R`, `forget (CoalgCat.{u} R)` does not preserve terminal
objects. -/
theorem not_preservesTerminal_forget [Nontrivial R] :
    ¬ Limits.PreservesLimit (Functor.empty.{0} (CoalgCat.{u} R)) (forget (CoalgCat.{u} R)) := by
  intro hP
  let uR : Unique R := @Limits.Concrete.uniqueOfTerminalOfPreserves _ _ _ _ _ _ hP
    (CoalgCat.of.{u} R R) (isTerminalRing R)
  exact zero_ne_one ((uR.uniq 0).trans (uR.uniq 1).symm)
end Basic

section AdjunctionAndCoop
variable (R : Type u) [CommRing R]
/-- The set-like coalgebra functor `Type v ⥤ CoalgCat.{max u v} R` sending `X` to `X →₀ R`. -/
noncomputable def finsuppFunctor : Type v ⥤ CoalgCat.{max u v} R where
  obj X := of R (X →₀ R)
  map φ := ofHom (Finsupp.mapDomainCoalgHom R φ)
  map_id X := hom_ext _ _ (Finsupp.mapDomainCoalgHom_id R (X := X))
  map_comp f g := hom_ext _ _ (Finsupp.mapDomainCoalgHom_comp R g f)

/-- Object action of `CoalgCat.finsuppFunctor R`. -/
theorem finsuppFunctor_def (X : Type v) : (finsuppFunctor.{v} R).obj X = of R (X →₀ R) := rfl

/-- Morphism action of `CoalgCat.finsuppFunctor R`. -/
@[simp, grind =] theorem finsuppFunctor_map_toCoalgHom {X Y : Type v} (φ : X ⟶ Y) :
    ((finsuppFunctor.{v} R).map φ).toCoalgHom = Finsupp.mapDomainCoalgHom R φ := rfl

/-- The group-like set functor `CoalgCat.{v} R ⥤ Type v` sending `C` to `GroupLike R C`. -/
def groupLikeFunctor : CoalgCat.{v} R ⥤ Type v where
  obj C := GroupLike R C
  map f := TypeCat.ofHom fun g ↦ ⟨f.toCoalgHom g.val, g.isGroupLikeElem_val.map f.toCoalgHom⟩

/-- Object action of `CoalgCat.groupLikeFunctor R`. -/
theorem groupLikeFunctor_def (C : CoalgCat.{v} R) :
    (groupLikeFunctor.{v} R).obj C = GroupLike R C := rfl

/-- Underlying element of `(groupLikeFunctor R).map f g`. -/
@[simp, grind =] theorem val_groupLikeFunctor_map_apply {C D : CoalgCat.{v} R} (f : C ⟶ D)
    (g : (groupLikeFunctor.{v} R).obj C) :
    ((groupLikeFunctor.{v} R).map f g).val = f.toCoalgHom g.val := rfl

/-- Canonical adjunction `finsuppFunctor R ⊣ groupLikeFunctor R` between `Type u` and
`CoalgCat.{u} R`. -/
noncomputable def finsuppGroupLikeAdjunction :
    finsuppFunctor.{u} R ⊣ groupLikeFunctor.{u} R where
  unit :=
    { app := fun X ↦ TypeCat.ofHom (Finsupp.singleGroupLike R (X := X))
      naturality := fun {X Y} φ ↦ by
        ext x
        exact GroupLike.ext ((Finsupp.val_singleGroupLike R (φ x)).trans <| by
          change _ = Finsupp.mapDomainCoalgHom R φ (Finsupp.singleGroupLike R x).val
          simp) }
  counit :=
    { app := fun C ↦ ofHom (Finsupp.liftGroupLikeCoalgHom (id : GroupLike R C → GroupLike R C))
      naturality := fun {C D} f ↦ hom_ext _ _ <|
        Finsupp.coalgHom_ext_single fun (g : GroupLike R C) ↦ by
          let gf : GroupLike R C → GroupLike R D :=
            fun x ↦ ⟨f.toCoalgHom x.val, x.isGroupLikeElem_val.map f.toCoalgHom⟩
          change Finsupp.liftGroupLikeCoalgHom (id : GroupLike R D → GroupLike R D)
              (Finsupp.mapDomainCoalgHom R gf (Finsupp.single g 1)) =
            f.toCoalgHom (Finsupp.liftGroupLikeCoalgHom (id : GroupLike R C → GroupLike R C)
              (Finsupp.single g 1))
          rw [Finsupp.mapDomainCoalgHom_single, Finsupp.liftGroupLikeCoalgHom_single,
            Finsupp.liftGroupLikeCoalgHom_single, one_smul, one_smul]
          rfl }
  left_triangle_components X := hom_ext _ _ <| Finsupp.coalgHom_ext_single fun x ↦ by
    change Finsupp.liftGroupLikeCoalgHom (id : GroupLike R (X →₀ R) → GroupLike R (X →₀ R))
        (Finsupp.mapDomainCoalgHom R (Finsupp.singleGroupLike R) (Finsupp.single x 1)) =
      Finsupp.single x 1
    simp
  right_triangle_components C := by
    ext (g : GroupLike R C)
    apply GroupLike.ext
    change Finsupp.liftGroupLikeCoalgHom (id : GroupLike R C → GroupLike R C)
      ((Finsupp.singleGroupLike R g : GroupLike R (GroupLike R C →₀ R)) : GroupLike R C →₀ R) =
      g.val
    rw [Finsupp.val_singleGroupLike, Finsupp.liftGroupLikeCoalgHom_single, one_smul, id_eq]

/-- Unit component of `finsuppGroupLikeAdjunction R` at `X`. -/
@[simp, grind =] theorem finsuppGroupLikeAdjunction_unit_app (X : Type u) :
    (finsuppGroupLikeAdjunction R).unit.app X = TypeCat.ofHom (Finsupp.singleGroupLike R) := (rfl)

/-- Counit component of `finsuppGroupLikeAdjunction R` at `C`. -/
@[simp, grind =] theorem finsuppGroupLikeAdjunction_counit_app_toCoalgHom (C : CoalgCat.{u} R) :
    ((finsuppGroupLikeAdjunction R).counit.app C).toCoalgHom =
      Finsupp.liftGroupLikeCoalgHom (id : GroupLike R C → GroupLike R C) := (rfl)

/-- Forward hom-set bijection of `finsuppGroupLikeAdjunction R` evaluated at `x : X`. -/
@[simp, grind =] theorem finsuppGroupLikeAdjunction_homEquiv_apply (X : Type u)
    (C : CoalgCat.{u} R) (f : (finsuppFunctor.{u} R).obj X ⟶ C) (x : X) :
    (((finsuppGroupLikeAdjunction R).homEquiv X C f) x).val =
      (Finsupp.liftGroupLikeCoalgHomEquiv R X C f.toCoalgHom x : C) := by
  rw [Adjunction.homEquiv_unit]
  let fc : (X →₀ R) →ₗc[R] C := f.toCoalgHom
  change fc ((Finsupp.singleGroupLike R x).val) = Finsupp.liftGroupLikeCoalgHomEquiv R X C fc x
  rw [Finsupp.val_singleGroupLike, Finsupp.liftGroupLikeCoalgHomEquiv_apply]

/-- Inverse hom-set bijection of `finsuppGroupLikeAdjunction R`. -/
@[simp, grind =] theorem finsuppGroupLikeAdjunction_homEquiv_symm_toCoalgHom (X : Type u)
    (C : CoalgCat.{u} R) (σ : X ⟶ (groupLikeFunctor.{u} R).obj C) :
    ((finsuppGroupLikeAdjunction R).homEquiv X C |>.symm σ).toCoalgHom =
      (Finsupp.liftGroupLikeCoalgHomEquiv R X C).symm (fun x ↦ σ x) := by
  rw [Adjunction.homEquiv_counit]
  let s : X → GroupLike R C := fun x ↦ σ x
  change (Finsupp.liftGroupLikeCoalgHom (id : GroupLike R C → GroupLike R C)).comp
    (Finsupp.mapDomainCoalgHom R s) = (Finsupp.liftGroupLikeCoalgHomEquiv R X C).symm s
  rw [Finsupp.liftGroupLikeCoalgHomEquiv_symm_apply]
  exact Finsupp.coalgHom_ext_single fun x ↦ by
    rw [CoalgHom.comp_apply, Finsupp.mapDomainCoalgHom_single,
      Finsupp.liftGroupLikeCoalgHom_single, Finsupp.liftGroupLikeCoalgHom_single, id_eq]

/-- Coopposite endofunctor `CoalgCat.{v} R ⥤ CoalgCat.{v} R` sending `C` to `Coalgebra.Coop C`. -/
noncomputable def coopFunctor : CoalgCat.{v} R ⥤ CoalgCat.{v} R where
  obj C := of R (Coalgebra.Coop C)
  map f := ofHom f.toCoalgHom.coop
  map_id C := hom_ext _ _ (CoalgHom.coop_id (R := R) (C := C))
  map_comp f g := hom_ext _ _ (CoalgHom.coop_comp g.toCoalgHom f.toCoalgHom)

/-- Object action of `CoalgCat.coopFunctor R`. -/
theorem coopFunctor_def (C : CoalgCat.{v} R) :
    (coopFunctor.{v} R).obj C = of R (Coalgebra.Coop C) := rfl

/-- Morphism action of `CoalgCat.coopFunctor R`. -/
@[simp, grind =] theorem coopFunctor_map_toCoalgHom {C D : CoalgCat.{v} R} (f : C ⟶ D) :
    ((coopFunctor.{v} R).map f).toCoalgHom = f.toCoalgHom.coop := rfl

/-- Self-inverse categorical equivalence `CoalgCat.{v} R ≌ CoalgCat.{v} R` via `coopFunctor`. -/
noncomputable def coopEquivalence : CoalgCat.{v} R ≌ CoalgCat.{v} R where
  functor := coopFunctor.{v} R
  inverse := coopFunctor.{v} R
  unitIso := NatIso.ofComponents (fun C ↦ (Coop.coopCoopCoalgEquiv R C).symm.toCoalgIso)
    fun f ↦ hom_ext _ _ <| CoalgHom.ext fun c ↦ Eq.refl (Coop.cop (Coop.cop (f.toCoalgHom c)))
  counitIso := NatIso.ofComponents (fun C ↦ (Coop.coopCoopCoalgEquiv R C).toCoalgIso)
    fun f ↦ hom_ext _ _ <| CoalgHom.ext fun x ↦ Coop.casesOn x fun y ↦
      Coop.casesOn y fun c ↦ Eq.refl (f.toCoalgHom c)
  functor_unitIso_comp C := hom_ext _ _ <|
    CoalgHom.ext fun x ↦ Coop.casesOn x fun c ↦ Eq.refl (Coop.cop (c : C))

/-- Forward functor of `CoalgCat.coopEquivalence R`. -/
@[simp, grind =] theorem coopEquivalence_functor :
    (coopEquivalence.{v} R).functor = coopFunctor.{v} R := rfl

/-- Inverse functor of `CoalgCat.coopEquivalence R`. -/
@[simp, grind =] theorem coopEquivalence_inverse :
    (coopEquivalence.{v} R).inverse = coopFunctor.{v} R := rfl

/-- Unit component of `CoalgCat.coopEquivalence R` at `C`. -/
@[simp, grind =] theorem coopEquivalence_unitIso_hom_app_toCoalgHom (C : CoalgCat.{v} R) :
    ((coopEquivalence.{v} R).unitIso.hom.app C).toCoalgHom =
      (Coop.coopCoopCoalgEquiv R C).symm.toCoalgHom := rfl

/-- Counit component of `CoalgCat.coopEquivalence R` at `C`. -/
@[simp, grind =] theorem coopEquivalence_counitIso_hom_app_toCoalgHom (C : CoalgCat.{v} R) :
    ((coopEquivalence.{v} R).counitIso.hom.app C).toCoalgHom =
      (Coop.coopCoopCoalgEquiv R C).toCoalgHom := rfl
end AdjunctionAndCoop
end CoalgCat
/-! ### 3. `BialgCat`: zero object, monoid-algebra adjunction, and op/coop equivalences -/
namespace BialgCat
section Basic
variable {R : Type u} [CommRing R]
/-- The forgetful functor `BialgCat R ⥤ AlgCat R` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂ToAlgCat :
    (forget₂ (BialgCat.{v} R) (AlgCat.{v} R)).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let i := asIso ((forget₂ (BialgCat.{v} R) (AlgCat.{v} R)).map f)
    let e : X ≃ₐc[R] Y := { f.toBialgHom, i.toAlgEquiv with }
    exact e.toBialgIso.isIso_hom

/-- The forgetful functor `BialgCat R ⥤ CoalgCat R` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂ToCoalgCat :
    (forget₂ (BialgCat.{v} R) (CoalgCat.{v} R)).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let i := asIso ((forget₂ (BialgCat.{v} R) (CoalgCat.{v} R)).map f)
    let e : X ≃ₐc[R] Y := { f.toBialgHom, i.toCoalgEquiv with }
    exact e.toBialgIso.isIso_hom

/-- A morphism in `BialgCat R` is an isomorphism if and only if its underlying map is bijective. -/
theorem isIso_iff_bijective {A B : BialgCat.{v} R} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f := ConcreteCategory.isIso_iff_bijective f

variable (R) in
/-- The base ring `R` is a zero object in `BialgCat.{u} R`: initial via `Bialgebra.unitBialgHom`
and terminal via `Bialgebra.counitBialgHom`. -/
theorem isZero_ring : Limits.IsZero (BialgCat.of.{u} R R) where
  unique_to B := ⟨⟨ofHom (Bialgebra.unitBialgHom R B)⟩, fun f ↦ hom_ext f _ BialgHom.ext_of_ring⟩
  unique_from B := ⟨⟨ofHom (Bialgebra.counitBialgHom R B)⟩, fun f ↦ hom_ext f _ <|
    BialgHom.coe_coalgHom_injective
      (Coalgebra.ext_to_ring (A := B.carrier) f.toBialgHom.toCoalgHom _)⟩

/-- `BialgCat.{u} R` has a zero object. -/
instance instHasZeroObject : Limits.HasZeroObject (BialgCat.{u} R) :=
  ⟨⟨BialgCat.of.{u} R R, isZero_ring R⟩⟩

/-- Over a nontrivial commutative ring `R`, `forget (BialgCat.{u} R)` does not preserve terminal
objects. -/
theorem not_preservesTerminal_forget [Nontrivial R] :
    ¬ Limits.PreservesLimit (Functor.empty.{0} (BialgCat.{u} R)) (forget (BialgCat.{u} R)) := by
  intro hP
  let uR : Unique R := @Limits.Concrete.uniqueOfTerminalOfPreserves _ _ _ _ _ _ hP
    (BialgCat.of.{u} R R) (isZero_ring R).isTerminal
  exact zero_ne_one ((uR.uniq 0).trans (uR.uniq 1).symm)
end Basic

section AdjunctionAndDuality
variable (R : Type u) [CommRing R]
/-- The monoid bialgebra functor `MonCat.{v} ⥤ BialgCat.{max u v} R` (`M ↦ MonoidAlgebra R M`). -/
noncomputable def monoidAlgebraFunctor : MonCat.{v} ⥤ BialgCat.{max u v} R where
  obj M := of R (MonoidAlgebra R M)
  map φ := ofHom (MonoidAlgebra.mapDomainBialgHom R φ.hom)
  map_id M := hom_ext _ _ (MonoidAlgebra.mapDomainBialgHom_id (R := R) (M := M))
  map_comp f g := hom_ext _ _ (MonoidAlgebra.mapDomainBialgHom_comp g.hom f.hom)

/-- Object action of `BialgCat.monoidAlgebraFunctor R`. -/
theorem monoidAlgebraFunctor_def (M : MonCat.{v}) :
    (monoidAlgebraFunctor.{v} R).obj M = of R (MonoidAlgebra R M) := rfl

/-- Morphism action of `BialgCat.monoidAlgebraFunctor R`. -/
@[simp, grind =] theorem monoidAlgebraFunctor_map_toBialgHom {M N : MonCat.{v}} (φ : M ⟶ N) :
    ((monoidAlgebraFunctor.{v} R).map φ).toBialgHom = MonoidAlgebra.mapDomainBialgHom R φ.hom := rfl

/-- The group-like monoid functor `BialgCat.{v} R ⥤ MonCat.{v}` sending `B` to `GroupLike R B`. -/
def groupLikeMonFunctor : BialgCat.{v} R ⥤ MonCat.{v} where
  obj B := MonCat.of (GroupLike R B)
  map f := MonCat.ofHom f.toBialgHom.mapGroupLike

/-- Object action of `BialgCat.groupLikeMonFunctor R`. -/
theorem groupLikeMonFunctor_def (B : BialgCat.{v} R) :
    (groupLikeMonFunctor.{v} R).obj B = MonCat.of (GroupLike R B) := rfl

/-- Morphism action of `BialgCat.groupLikeMonFunctor R`. -/
@[simp, grind =] theorem groupLikeMonFunctor_map_hom {A B : BialgCat.{v} R} (f : A ⟶ B) :
    ((groupLikeMonFunctor.{v} R).map f).hom = f.toBialgHom.mapGroupLike := rfl

/-- Natural isomorphism identifying `groupLikeMonFunctor R ⋙ forget MonCat` with
`forget₂ (BialgCat R) (CoalgCat R) ⋙ CoalgCat.groupLikeFunctor R`. -/
def groupLikeMonFunctorCompForgetIso :
    groupLikeMonFunctor.{v} R ⋙ forget MonCat.{v} ≅
      forget₂ (BialgCat.{v} R) (CoalgCat.{v} R) ⋙ CoalgCat.groupLikeFunctor.{v} R :=
  NatIso.ofComponents (fun B ↦ Iso.refl (GroupLike R B)) fun f ↦ by
    ext g
    exact GroupLike.ext (BialgHom.val_mapGroupLike f.toBialgHom g)

/-- Component of `groupLikeMonFunctorCompForgetIso R` at `B`. -/
theorem groupLikeMonFunctorCompForgetIso_def (B : BialgCat.{v} R) :
    (groupLikeMonFunctorCompForgetIso.{v} R).app B = Iso.refl (GroupLike R B) := rfl

/-- Forward component of `groupLikeMonFunctorCompForgetIso R` at `B` is the identity. -/
@[simp, grind =] theorem groupLikeMonFunctorCompForgetIso_hom_app (B : BialgCat.{v} R) :
    (groupLikeMonFunctorCompForgetIso.{v} R).hom.app B = 𝟙 (GroupLike R B) := rfl

/-- Natural isomorphism identifying `monoidAlgebraFunctor R ⋙ forget₂ _ (CoalgCat R)` with
`forget MonCat ⋙ CoalgCat.finsuppFunctor R` via `MonoidAlgebra.coeffCoalgEquiv`. -/
noncomputable def monoidAlgebraCompForget₂Iso :
    monoidAlgebraFunctor.{v} R ⋙ forget₂ (BialgCat.{max u v} R) (CoalgCat.{max u v} R) ≅
      forget MonCat.{v} ⋙ CoalgCat.finsuppFunctor.{v} R :=
  NatIso.ofComponents (fun M ↦ (MonoidAlgebra.coeffCoalgEquiv R M).toCoalgIso) fun φ ↦
    CoalgCat.hom_ext _ _ <| CoalgHom.ext fun m ↦ by
      change (MonoidAlgebra.mapDomainBialgHom R φ.hom m).coeff =
        Finsupp.mapDomainCoalgHom R φ.hom m.coeff
      induction m using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, MonoidAlgebra.coeff_add, hx, hy, ← map_add, ← MonoidAlgebra.coeff_add]
      | single a r => simp

/-- Component of `monoidAlgebraCompForget₂Iso R` at `M`. -/
theorem monoidAlgebraCompForget₂Iso_def (M : MonCat.{v}) :
    (monoidAlgebraCompForget₂Iso.{v} R).app M =
      (MonoidAlgebra.coeffCoalgEquiv R M).toCoalgIso := rfl

/-- Forward component of `monoidAlgebraCompForget₂Iso R` at `M`. -/
@[simp, grind =] theorem monoidAlgebraCompForget₂Iso_hom_app_toCoalgHom (M : MonCat.{v}) :
    ((monoidAlgebraCompForget₂Iso.{v} R).hom.app M).toCoalgHom =
      (MonoidAlgebra.coeffCoalgEquiv R M).toCoalgHom := rfl

/-- Inverse component of `monoidAlgebraCompForget₂Iso R` at `M`. -/
@[simp, grind =] theorem monoidAlgebraCompForget₂Iso_inv_app_toCoalgHom (M : MonCat.{v}) :
    ((monoidAlgebraCompForget₂Iso.{v} R).inv.app M).toCoalgHom =
      (MonoidAlgebra.coeffCoalgEquiv R M).symm.toCoalgHom := rfl

/-- Canonical adjunction `monoidAlgebraFunctor R ⊣ groupLikeMonFunctor R` between `MonCat.{u}` and
`BialgCat.{u} R`. -/
noncomputable def monoidAlgebraGroupLikeAdjunction :
    monoidAlgebraFunctor.{u} R ⊣ groupLikeMonFunctor.{u} R where
  unit :=
    { app := fun M ↦ MonCat.ofHom (MonoidAlgebra.singleGroupLikeHom R M)
      naturality := fun {M N} φ ↦ MonCat.Hom.ext <| MonoidHom.ext fun m ↦ GroupLike.ext <| by
        change (MonoidAlgebra.singleGroupLikeHom R N (φ.hom m)).val =
          (BialgHom.mapGroupLike (MonoidAlgebra.mapDomainBialgHom R φ.hom)
            (MonoidAlgebra.singleGroupLikeHom R M m)).val
        simp }
  counit :=
    { app := fun B ↦ ofHom (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := B))
      naturality := fun {A B} f ↦ hom_ext _ _ <|
        MonoidAlgebra.bialgHom_ext_single_one fun (g : GroupLike R A) ↦ by
          change MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := B)
              (MonoidAlgebra.mapDomainBialgHom R f.toBialgHom.mapGroupLike
                (MonoidAlgebra.single g 1)) =
            f.toBialgHom (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := A)
              (MonoidAlgebra.single g 1))
          rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.liftGroupLikeBialgHom_single,
            MonoidAlgebra.liftGroupLikeBialgHom_single, one_smul, one_smul,
            BialgHom.val_mapGroupLike] }
  left_triangle_components M := hom_ext _ _ <| MonoidAlgebra.bialgHom_ext_single_one fun m ↦ by
    change MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := MonoidAlgebra R M)
        (MonoidAlgebra.mapDomainBialgHom R (MonoidAlgebra.singleGroupLikeHom R M)
          (MonoidAlgebra.single m 1)) = MonoidAlgebra.single m 1
    simp
  right_triangle_components B := MonCat.Hom.ext <| MonoidHom.ext fun (g : GroupLike R B) ↦
    GroupLike.ext <| by
      change (BialgHom.mapGroupLike (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := B))
        (MonoidAlgebra.singleGroupLikeHom R (GroupLike R B) g)).val = g.val
      simp

/-- Unit component of `monoidAlgebraGroupLikeAdjunction R` at `M`. -/
@[simp, grind =] theorem monoidAlgebraGroupLikeAdjunction_unit_app_hom (M : MonCat.{u}) :
    ((monoidAlgebraGroupLikeAdjunction R).unit.app M).hom =
      MonoidAlgebra.singleGroupLikeHom R M := rfl

/-- Counit component of `monoidAlgebraGroupLikeAdjunction R` at `B`. -/
@[simp, grind =] theorem monoidAlgebraGroupLikeAdjunction_counit_app_toBialgHom
    (B : BialgCat.{u} R) :
    ((monoidAlgebraGroupLikeAdjunction R).counit.app B).toBialgHom =
      MonoidAlgebra.liftGroupLikeBialgHom := rfl

/-- Forward hom-set bijection of `monoidAlgebraGroupLikeAdjunction R`. -/
@[simp, grind =] theorem monoidAlgebraGroupLikeAdjunction_homEquiv_hom (M : MonCat.{u})
    (B : BialgCat.{u} R) (f : (monoidAlgebraFunctor.{u} R).obj M ⟶ B) :
    ((monoidAlgebraGroupLikeAdjunction R).homEquiv M B f).hom =
      MonoidAlgebra.liftGroupLikeMonBialgHomEquiv R M B f.toBialgHom := by
  rw [Adjunction.homEquiv_unit]
  exact (rfl)

/-- Inverse hom-set bijection of `monoidAlgebraGroupLikeAdjunction R`. -/
@[simp, grind =] theorem monoidAlgebraGroupLikeAdjunction_homEquiv_symm_toBialgHom (M : MonCat.{u})
    (B : BialgCat.{u} R) (σ : M ⟶ (groupLikeMonFunctor.{u} R).obj B) :
    ((monoidAlgebraGroupLikeAdjunction R).homEquiv M B |>.symm σ).toBialgHom =
      (MonoidAlgebra.liftGroupLikeMonBialgHomEquiv R M B).symm σ.hom := by
  rw [Adjunction.homEquiv_counit]
  exact (rfl)

/-- Opposite endofunctor `BialgCat.{v} R ⥤ BialgCat.{v} R` sending `B` to `Bᵐᵒᵖ`. -/
noncomputable def opFunctor : BialgCat.{v} R ⥤ BialgCat.{v} R where
  obj B := of R Bᵐᵒᵖ
  map f := ofHom f.toBialgHom.op
  map_id B := hom_ext _ _ (BialgHom.op_id (R := R) (A := B))
  map_comp f g := hom_ext _ _ (BialgHom.op_comp g.toBialgHom f.toBialgHom)

/-- Object action of `BialgCat.opFunctor R`. -/
theorem opFunctor_def (B : BialgCat.{v} R) : (opFunctor.{v} R).obj B = of R Bᵐᵒᵖ := rfl

/-- Morphism action of `BialgCat.opFunctor R`. -/
@[simp, grind =] theorem opFunctor_map_toBialgHom {A B : BialgCat.{v} R} (f : A ⟶ B) :
    ((opFunctor.{v} R).map f).toBialgHom = f.toBialgHom.op := rfl

/-- Self-inverse categorical equivalence `BialgCat.{v} R ≌ BialgCat.{v} R` via `opFunctor`. -/
noncomputable def opEquivalence : BialgCat.{v} R ≌ BialgCat.{v} R where
  functor := opFunctor.{v} R
  inverse := opFunctor.{v} R
  unitIso := NatIso.ofComponents (fun B ↦ (BialgEquiv.opOp R B).symm.toBialgIso) fun f ↦
    hom_ext _ _ <| BialgHom.ext fun b ↦ Eq.refl (MulOpposite.op (MulOpposite.op (f.toBialgHom b)))
  counitIso := NatIso.ofComponents (fun B ↦ (BialgEquiv.opOp R B).toBialgIso) fun f ↦
    hom_ext _ _ <| BialgHom.ext fun x ↦ MulOpposite.rec' (fun y ↦ MulOpposite.rec'
      (fun b ↦ Eq.refl (f.toBialgHom b)) y) x
  functor_unitIso_comp B := hom_ext _ _ <|
    BialgHom.ext fun x ↦ MulOpposite.rec' (fun (b : B) ↦ Eq.refl (MulOpposite.op b)) x

/-- Forward functor of `BialgCat.opEquivalence R`. -/
@[simp, grind =] theorem opEquivalence_functor :
    (opEquivalence.{v} R).functor = opFunctor.{v} R := rfl

/-- Inverse functor of `BialgCat.opEquivalence R`. -/
@[simp, grind =] theorem opEquivalence_inverse :
    (opEquivalence.{v} R).inverse = opFunctor.{v} R := rfl

/-- Unit component of `BialgCat.opEquivalence R` at `B`. -/
@[simp, grind =] theorem opEquivalence_unitIso_hom_app_toBialgHom (B : BialgCat.{v} R) :
    ((opEquivalence.{v} R).unitIso.hom.app B).toBialgHom =
      (BialgEquiv.opOp R B).symm.toBialgHom := rfl

/-- Counit component of `BialgCat.opEquivalence R` at `B`. -/
@[simp, grind =] theorem opEquivalence_counitIso_hom_app_toBialgHom (B : BialgCat.{v} R) :
    ((opEquivalence.{v} R).counitIso.hom.app B).toBialgHom =
      (BialgEquiv.opOp R B).toBialgHom := rfl

/-- Coopposite endofunctor `BialgCat.{v} R ⥤ BialgCat.{v} R` sending `B` to `Coalgebra.Coop B`. -/
noncomputable def coopFunctor : BialgCat.{v} R ⥤ BialgCat.{v} R where
  obj B := of R (Coalgebra.Coop B)
  map f := ofHom f.toBialgHom.coop
  map_id B := hom_ext _ _ (BialgHom.coop_id (R := R) (A := B))
  map_comp f g := hom_ext _ _ (BialgHom.coop_comp g.toBialgHom f.toBialgHom)

/-- Object action of `BialgCat.coopFunctor R`. -/
theorem coopFunctor_def (B : BialgCat.{v} R) :
    (coopFunctor.{v} R).obj B = of R (Coalgebra.Coop B) := rfl

/-- Morphism action of `BialgCat.coopFunctor R`. -/
@[simp, grind =] theorem coopFunctor_map_toBialgHom {A B : BialgCat.{v} R} (f : A ⟶ B) :
    ((coopFunctor.{v} R).map f).toBialgHom = f.toBialgHom.coop := rfl

/-- Compatibility of `BialgCat.coopFunctor` with `forget₂` to `CoalgCat R`. -/
theorem coopFunctor_comp_forget₂ :
    coopFunctor.{v} R ⋙ forget₂ (BialgCat.{v} R) (CoalgCat.{v} R) =
      forget₂ (BialgCat.{v} R) (CoalgCat.{v} R) ⋙ CoalgCat.coopFunctor.{v} R := rfl

/-- Self-inverse categorical equivalence `BialgCat.{v} R ≌ BialgCat.{v} R` via `coopFunctor`. -/
noncomputable def coopEquivalence : BialgCat.{v} R ≌ BialgCat.{v} R where
  functor := coopFunctor.{v} R
  inverse := coopFunctor.{v} R
  unitIso := NatIso.ofComponents (fun B ↦ (Coop.coopCoopBialgEquiv R B).symm.toBialgIso) fun f ↦
    hom_ext _ _ <| BialgHom.ext fun b ↦ Eq.refl (Coop.cop (Coop.cop (f.toBialgHom b)))
  counitIso := NatIso.ofComponents (fun B ↦ (Coop.coopCoopBialgEquiv R B).toBialgIso) fun f ↦
    hom_ext _ _ <| BialgHom.ext fun x ↦ Coop.casesOn x fun y ↦ Coop.casesOn y fun b ↦
      Eq.refl (f.toBialgHom b)
  functor_unitIso_comp B := hom_ext _ _ <|
    BialgHom.ext fun x ↦ Coop.casesOn x fun (b : B) ↦ Eq.refl (Coop.cop b)

/-- Forward functor of `BialgCat.coopEquivalence R`. -/
@[simp, grind =] theorem coopEquivalence_functor :
    (coopEquivalence.{v} R).functor = coopFunctor.{v} R := rfl

/-- Inverse functor of `BialgCat.coopEquivalence R`. -/
@[simp, grind =] theorem coopEquivalence_inverse :
    (coopEquivalence.{v} R).inverse = coopFunctor.{v} R := rfl

/-- Unit component of `BialgCat.coopEquivalence R` at `B`. -/
@[simp, grind =] theorem coopEquivalence_unitIso_hom_app_toBialgHom (B : BialgCat.{v} R) :
    ((coopEquivalence.{v} R).unitIso.hom.app B).toBialgHom =
      (Coop.coopCoopBialgEquiv R B).symm.toBialgHom := rfl

/-- Counit component of `BialgCat.coopEquivalence R` at `B`. -/
@[simp, grind =] theorem coopEquivalence_counitIso_hom_app_toBialgHom (B : BialgCat.{v} R) :
    ((coopEquivalence.{v} R).counitIso.hom.app B).toBialgHom =
      (Coop.coopCoopBialgEquiv R B).toBialgHom := rfl

/-- Natural commuting isomorphism `opFunctor R ⋙ coopFunctor R ≅ coopFunctor R ⋙ opFunctor R`
on `BialgCat.{v} R` induced by `Coalgebra.Coop.opCoopBialgEquiv`. -/
noncomputable def opCompCoopIso :
    opFunctor.{v} R ⋙ coopFunctor.{v} R ≅ coopFunctor.{v} R ⋙ opFunctor.{v} R :=
  NatIso.ofComponents (fun B ↦ (Coop.opCoopBialgEquiv R B).toBialgIso) fun f ↦ hom_ext _ _ <|
    BialgHom.ext fun ⟨x⟩ ↦ MulOpposite.rec'
      (fun b ↦ Eq.refl (MulOpposite.op (Coop.cop (f.toBialgHom b)))) x

/-- Component of `BialgCat.opCompCoopIso R` at `B`. -/
theorem opCompCoopIso_def (B : BialgCat.{v} R) :
    (opCompCoopIso.{v} R).app B = (Coop.opCoopBialgEquiv R B).toBialgIso := rfl

/-- Forward component of `BialgCat.opCompCoopIso R` at `B`. -/
@[simp, grind =] theorem opCompCoopIso_hom_app_toBialgHom (B : BialgCat.{v} R) :
    ((opCompCoopIso.{v} R).hom.app B).toBialgHom = (Coop.opCoopBialgEquiv R B).toBialgHom := rfl

/-- Inverse component of `BialgCat.opCompCoopIso R` at `B`. -/
@[simp, grind =] theorem opCompCoopIso_inv_app_toBialgHom (B : BialgCat.{v} R) :
    ((opCompCoopIso.{v} R).inv.app B).toBialgHom =
      (Coop.opCoopBialgEquiv R B).symm.toBialgHom := rfl
end AdjunctionAndDuality
end BialgCat
/-! ### 4. `HopfAlgCat`: full faithfulness, zero object, group-algebra adjunction, and antipode -/
namespace HopfAlgCat
section Basic
variable {R : Type u} [CommRing R]
variable (R) in
/-- Full-and-faithful structure on `forget₂ (HopfAlgCat R) (BialgCat R)`. -/
def fullyFaithfulForget₂ToBialgCat :
    (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).FullyFaithful where
  preimage f := ⟨f.toBialgHom⟩

/-- Preimage of a morphism under `fullyFaithfulForget₂ToBialgCat R`. -/
theorem fullyFaithfulForget₂ToBialgCat_def {H₁ H₂ : HopfAlgCat.{v} R}
    (f : (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).obj H₁ ⟶
      (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).obj H₂) :
    (fullyFaithfulForget₂ToBialgCat.{v} R).preimage f = ⟨f.toBialgHom⟩ := rfl

/-- Underlying bialgebra homomorphism of `(fullyFaithfulForget₂ToBialgCat R).preimage f`. -/
@[simp, grind =]
theorem fullyFaithfulForget₂ToBialgCat_preimage_toBialgHom {H₁ H₂ : HopfAlgCat.{v} R}
    (f : (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).obj H₁ ⟶
      (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).obj H₂) :
    ((fullyFaithfulForget₂ToBialgCat.{v} R).preimage f).toBialgHom = f.toBialgHom := rfl

/-- The forgetful functor `HopfAlgCat R ⥤ BialgCat R` is full. -/
instance instFullForget₂ToBialgCat : (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).Full :=
  (fullyFaithfulForget₂ToBialgCat.{v} R).full

/-- The forgetful functor `HopfAlgCat R ⥤ BialgCat R` is faithful. -/
instance instFaithfulForget₂ToBialgCat : (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).Faithful :=
  (fullyFaithfulForget₂ToBialgCat.{v} R).faithful

/-- The forgetful functor `HopfAlgCat R ⥤ BialgCat R` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂ToBialgCat :
    (forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R)).ReflectsIsomorphisms :=
  (fullyFaithfulForget₂ToBialgCat.{v} R).reflectsIsomorphisms

/-- A morphism in `HopfAlgCat R` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {H₁ H₂ : HopfAlgCat.{v} R} (f : H₁ ⟶ H₂) :
    IsIso f ↔ Function.Bijective f := ConcreteCategory.isIso_iff_bijective f

variable (R) in
/-- The base ring `R` is a zero object in `HopfAlgCat.{u} R`: initial via `Bialgebra.unitBialgHom`
and terminal via `Bialgebra.counitBialgHom`. -/
theorem isZero_ring : Limits.IsZero (HopfAlgCat.of.{u} R R) where
  unique_to H := ⟨⟨ofHom (Bialgebra.unitBialgHom R H)⟩, fun f ↦ hom_ext f _ BialgHom.ext_of_ring⟩
  unique_from H := ⟨⟨ofHom (Bialgebra.counitBialgHom R H)⟩, fun f ↦ hom_ext f _ <|
    BialgHom.coe_coalgHom_injective
      (Coalgebra.ext_to_ring (A := H.carrier) f.toBialgHom.toCoalgHom _)⟩

/-- `HopfAlgCat.{u} R` has a zero object. -/
instance instHasZeroObject : Limits.HasZeroObject (HopfAlgCat.{u} R) :=
  ⟨⟨HopfAlgCat.of.{u} R R, isZero_ring R⟩⟩

/-- Over a nontrivial commutative ring `R`, `forget (HopfAlgCat.{u} R)` does not preserve terminal
objects. -/
theorem not_preservesTerminal_forget [Nontrivial R] :
    ¬ Limits.PreservesLimit (Functor.empty.{0} (HopfAlgCat.{u} R)) (forget (HopfAlgCat.{u} R)) := by
  intro hP
  let uR : Unique R := @Limits.Concrete.uniqueOfTerminalOfPreserves _ _ _ _ _ _ hP
    (HopfAlgCat.of.{u} R R) (isZero_ring R).isTerminal
  exact zero_ne_one ((uR.uniq 0).trans (uR.uniq 1).symm)
end Basic

section AdjunctionAndAntipode
variable (R : Type u) [CommRing R]
/-- Group Hopf algebra functor `GrpCat.{v} ⥤ HopfAlgCat.{max u v} R` (`G ↦ MonoidAlgebra R G`). -/
noncomputable def groupAlgebraFunctor : GrpCat.{v} ⥤ HopfAlgCat.{max u v} R where
  obj G := of R (MonoidAlgebra R G)
  map φ := ofHom (MonoidAlgebra.mapDomainBialgHom R φ.hom)
  map_id G := hom_ext _ _ (MonoidAlgebra.mapDomainBialgHom_id (R := R) (M := G))
  map_comp f g := hom_ext _ _ (MonoidAlgebra.mapDomainBialgHom_comp g.hom f.hom)

/-- Object action of `HopfAlgCat.groupAlgebraFunctor R`. -/
theorem groupAlgebraFunctor_def (G : GrpCat.{v}) :
    (groupAlgebraFunctor.{v} R).obj G = of R (MonoidAlgebra R G) := rfl

/-- Morphism action of `HopfAlgCat.groupAlgebraFunctor R`. -/
@[simp, grind =] theorem groupAlgebraFunctor_map_toBialgHom {G H : GrpCat.{v}} (φ : G ⟶ H) :
    ((groupAlgebraFunctor.{v} R).map φ).toBialgHom = MonoidAlgebra.mapDomainBialgHom R φ.hom := rfl

/-- The group-like group functor `HopfAlgCat.{v} R ⥤ GrpCat.{v}` sending `H` to `GroupLike R H`. -/
noncomputable def groupLikeGrpFunctor : HopfAlgCat.{v} R ⥤ GrpCat.{v} where
  obj H := GrpCat.of (GroupLike R H)
  map f := GrpCat.ofHom f.toBialgHom.mapGroupLike

/-- Object action of `HopfAlgCat.groupLikeGrpFunctor R`. -/
theorem groupLikeGrpFunctor_def (H : HopfAlgCat.{v} R) :
    (groupLikeGrpFunctor.{v} R).obj H = GrpCat.of (GroupLike R H) := rfl

/-- Morphism action of `HopfAlgCat.groupLikeGrpFunctor R`. -/
@[simp, grind =] theorem groupLikeGrpFunctor_map_hom {H₁ H₂ : HopfAlgCat.{v} R} (f : H₁ ⟶ H₂) :
    ((groupLikeGrpFunctor.{v} R).map f).hom = f.toBialgHom.mapGroupLike := rfl

/-- Compatibility of `groupAlgebraFunctor` with `forget₂` to `MonCat` and `BialgCat R`. -/
theorem groupAlgebraFunctor_comp_forget₂ :
    groupAlgebraFunctor.{v} R ⋙ forget₂ (HopfAlgCat.{max u v} R) (BialgCat.{max u v} R) =
      forget₂ GrpCat.{v} MonCat.{v} ⋙ BialgCat.monoidAlgebraFunctor.{v} R := rfl

/-- Compatibility of `groupLikeGrpFunctor` with `forget₂` to `BialgCat R` and `MonCat`. -/
theorem groupLikeGrpFunctor_comp_forget₂ :
    groupLikeGrpFunctor.{v} R ⋙ forget₂ GrpCat.{v} MonCat.{v} =
      forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R) ⋙ BialgCat.groupLikeMonFunctor.{v} R := rfl

/-- Canonical adjunction `groupAlgebraFunctor R ⊣ groupLikeGrpFunctor R` between `GrpCat.{u}` and
`HopfAlgCat.{u} R`. -/
noncomputable def groupAlgebraGroupLikeAdjunction :
    groupAlgebraFunctor.{u} R ⊣ groupLikeGrpFunctor.{u} R where
  unit :=
    { app := fun G ↦ GrpCat.ofHom (MonoidAlgebra.singleGroupLikeHom R G)
      naturality := fun {G H} φ ↦ GrpCat.Hom.ext <|
        congrArg MonCat.Hom.hom ((BialgCat.monoidAlgebraGroupLikeAdjunction R).unit.naturality
          ((forget₂ GrpCat MonCat).map (φ : G ⟶ H))) }
  counit :=
    { app := fun H ↦ ofHom (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H))
      naturality := fun {H₁ H₂} f ↦ hom_ext _ _ <|
        congrArg BialgCat.Hom.toBialgHom
          ((BialgCat.monoidAlgebraGroupLikeAdjunction R).counit.naturality
            ((forget₂ (HopfAlgCat R) (BialgCat R)).map (f : H₁ ⟶ H₂))) }
  left_triangle_components G := hom_ext _ _ <| congrArg BialgCat.Hom.toBialgHom
    ((BialgCat.monoidAlgebraGroupLikeAdjunction R).left_triangle_components
      ((forget₂ GrpCat MonCat).obj G))
  right_triangle_components H := GrpCat.Hom.ext <| congrArg MonCat.Hom.hom
    ((BialgCat.monoidAlgebraGroupLikeAdjunction R).right_triangle_components
      ((forget₂ (HopfAlgCat R) (BialgCat R)).obj H))

/-- Unit component of `groupAlgebraGroupLikeAdjunction R` at `G`. -/
@[simp, grind =] theorem groupAlgebraGroupLikeAdjunction_unit_app_hom (G : GrpCat.{u}) :
    ((groupAlgebraGroupLikeAdjunction R).unit.app G).hom =
      MonoidAlgebra.singleGroupLikeHom R G := rfl

/-- Counit component of `groupAlgebraGroupLikeAdjunction R` at `H`. -/
@[simp, grind =] theorem groupAlgebraGroupLikeAdjunction_counit_app_toBialgHom
    (H : HopfAlgCat.{u} R) :
    ((groupAlgebraGroupLikeAdjunction R).counit.app H).toBialgHom =
      MonoidAlgebra.liftGroupLikeBialgHom := rfl

/-- Forward hom-set bijection of `groupAlgebraGroupLikeAdjunction R`. -/
@[simp, grind =] theorem groupAlgebraGroupLikeAdjunction_homEquiv_hom (G : GrpCat.{u})
    (H : HopfAlgCat.{u} R) (f : (groupAlgebraFunctor.{u} R).obj G ⟶ H) :
    ((groupAlgebraGroupLikeAdjunction R).homEquiv G H f).hom =
      MonoidAlgebra.liftGroupLikeMonBialgHomEquiv R G H f.toBialgHom := by
  rw [Adjunction.homEquiv_unit]
  exact (rfl)

/-- Inverse hom-set bijection of `groupAlgebraGroupLikeAdjunction R`. -/
@[simp, grind =] theorem groupAlgebraGroupLikeAdjunction_homEquiv_symm_toBialgHom (G : GrpCat.{u})
    (H : HopfAlgCat.{u} R) (σ : G ⟶ (groupLikeGrpFunctor.{u} R).obj H) :
    ((groupAlgebraGroupLikeAdjunction R).homEquiv G H |>.symm σ).toBialgHom =
      (MonoidAlgebra.liftGroupLikeMonBialgHomEquiv R G H).symm σ.hom := by
  rw [Adjunction.homEquiv_counit]
  exact (rfl)

/-- Opposite-coopposite endofunctor `HopfAlgCat.{v} R ⥤ HopfAlgCat.{v} R` (`H ↦ Coop Hᵐᵒᵖ`). -/
noncomputable def opCoopFunctor : HopfAlgCat.{v} R ⥤ HopfAlgCat.{v} R where
  obj H := of R (Coalgebra.Coop Hᵐᵒᵖ)
  map f := ofHom f.toBialgHom.op.coop
  map_id H := hom_ext _ _ ((congrArg BialgHom.coop (BialgHom.op_id (R := R) (A := H))).trans
    BialgHom.coop_id)
  map_comp f g := hom_ext _ _ ((congrArg BialgHom.coop
    (BialgHom.op_comp g.toBialgHom f.toBialgHom)).trans (BialgHom.coop_comp _ _))

/-- Object action of `HopfAlgCat.opCoopFunctor R`. -/
theorem opCoopFunctor_def (H : HopfAlgCat.{v} R) :
    (opCoopFunctor.{v} R).obj H = of R (Coalgebra.Coop Hᵐᵒᵖ) := rfl

/-- Morphism action of `HopfAlgCat.opCoopFunctor R`. -/
@[simp, grind =] theorem opCoopFunctor_map_toBialgHom {H₁ H₂ : HopfAlgCat.{v} R} (f : H₁ ⟶ H₂) :
    ((opCoopFunctor.{v} R).map f).toBialgHom = f.toBialgHom.op.coop := rfl

/-- Compatibility of `HopfAlgCat.opCoopFunctor` with `forget₂` to `BialgCat R`. -/
theorem opCoopFunctor_comp_forget₂ :
    opCoopFunctor.{v} R ⋙ forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R) =
      forget₂ (HopfAlgCat.{v} R) (BialgCat.{v} R) ⋙
        BialgCat.opFunctor.{v} R ⋙ BialgCat.coopFunctor.{v} R := rfl

/-- Antipode natural transformation `𝟭 (HopfAlgCat R) ⟶ opCoopFunctor R` whose component at `H` is
the Hopf algebra morphism `HopfAlgebra.antipodeBialgHomOpCoop R H : H →ₐc[R] Coop Hᵐᵒᵖ`. -/
noncomputable def antipodeNatTrans : 𝟭 (HopfAlgCat.{v} R) ⟶ opCoopFunctor.{v} R where
  app H := ofHom (HopfAlgebra.antipodeBialgHomOpCoop R H)
  naturality {H₁ H₂} f := hom_ext _ _ <| BialgHom.ext fun (h : H₁) ↦ by
    change Coop.cop (MulOpposite.op (HopfAlgebra.antipode R ((f.toBialgHom : H₁ →ₐc[R] H₂) h))) =
      Coop.cop (MulOpposite.op ((f.toBialgHom : H₁ →ₐc[R] H₂) (HopfAlgebra.antipode R h)))
    rw [BialgHomClass.map_antipode]

/-- Component of `antipodeNatTrans R` at `H`. -/
theorem antipodeNatTrans_def (H : HopfAlgCat.{v} R) :
    (antipodeNatTrans.{v} R).app H = ofHom (HopfAlgebra.antipodeBialgHomOpCoop R H) := rfl

/-- Underlying bialgebra homomorphism of `(antipodeNatTrans R).app H`. -/
@[simp, grind =] theorem antipodeNatTrans_app_toBialgHom (H : HopfAlgCat.{v} R) :
    ((antipodeNatTrans.{v} R).app H).toBialgHom = HopfAlgebra.antipodeBialgHomOpCoop R H := rfl
variable {R}
/-- Explicit isomorphism `H ≅ (opCoopFunctor R).obj H` in `HopfAlgCat R` built from
`HopfAlgebra.antipodeBialgEquivOpCoop` when `HopfAlgebra.antipode R` is bijective on `H`. -/
noncomputable def antipodeIsoOfBijective {H : HopfAlgCat.{v} R}
    (hS : Function.Bijective (HopfAlgebra.antipode R : H → H)) :
    H ≅ (opCoopFunctor.{v} R).obj H :=
  (HopfAlgebra.antipodeBialgEquivOpCoop (R := R) (H := H) hS).toHopfAlgIso

/-- Definitional unfolding of `antipodeIsoOfBijective hS`. -/
theorem antipodeIsoOfBijective_def {H : HopfAlgCat.{v} R}
    (hS : Function.Bijective (HopfAlgebra.antipode R : H → H)) :
    antipodeIsoOfBijective hS =
      (HopfAlgebra.antipodeBialgEquivOpCoop (R := R) (H := H) hS).toHopfAlgIso := rfl

/-- Forward morphism of `antipodeIsoOfBijective hS` equals `(antipodeNatTrans R).app H`. -/
@[simp, grind =] theorem antipodeIsoOfBijective_hom {H : HopfAlgCat.{v} R}
    (hS : Function.Bijective (HopfAlgebra.antipode R : H → H)) :
    (antipodeIsoOfBijective hS).hom = (antipodeNatTrans.{v} R).app H :=
  hom_ext _ _ <| BialgHom.ext fun h ↦ Eq.refl (Coop.cop (MulOpposite.op (HopfAlgebra.antipode R h)))

/-- Underlying bialgebra homomorphism of `(antipodeIsoOfBijective hS).inv`. -/
@[simp, grind =] theorem antipodeIsoOfBijective_inv_toBialgHom {H : HopfAlgCat.{v} R}
    (hS : Function.Bijective (HopfAlgebra.antipode R : H → H)) :
    (antipodeIsoOfBijective hS).inv.toBialgHom =
      (HopfAlgebra.antipodeBialgEquivOpCoop (R := R) (H := H) hS).symm.toBialgHom := rfl

/-- For any `H : HopfAlgCat R`, the antipode component `(antipodeNatTrans R).app H` is an
isomorphism in `HopfAlgCat R` if and only if `HopfAlgebra.antipode R` is bijective on `H`. -/
theorem isIso_antipodeNatTrans_app_iff (H : HopfAlgCat.{v} R) :
    IsIso ((antipodeNatTrans.{v} R).app H) ↔
      Function.Bijective (HopfAlgebra.antipode R : H → H) := by
  refine ⟨fun hI ↦ ?_, fun hS ↦
    antipodeIsoOfBijective_hom hS ▸ (antipodeIsoOfBijective hS).isIso_hom⟩
  have hbij : Function.Bijective (HopfAlgebra.antipodeBialgHomOpCoop R H) :=
    (isIso_iff_bijective ((antipodeNatTrans.{v} R).app H)).mp hI
  have heq : (HopfAlgebra.antipodeBialgHomOpCoop R H : H → Coop Hᵐᵒᵖ) =
      (Coop.coopLinearEquiv R (C := Hᵐᵒᵖ)) ∘ MulOpposite.op ∘ (HopfAlgebra.antipode R : H → H) :=
    rfl
  rw [heq] at hbij
  exact (((Coop.coopLinearEquiv R (C := Hᵐᵒᵖ)).bijective.of_comp_iff' _).trans
    (MulOpposite.op_bijective.of_comp_iff' _)).mp hbij

/-- Every cocommutative `R`-Hopf algebra `H : HopfAlgCat R` has an invertible antipode component
`(antipodeNatTrans R).app H` in `HopfAlgCat R`. -/
instance instIsIsoAntipodeNatTransAppOfIsCocomm (H : HopfAlgCat.{v} R) [Coalgebra.IsCocomm R H] :
    IsIso ((antipodeNatTrans.{v} R).app H) :=
  (isIso_antipodeNatTrans_app_iff H).mpr HopfAlgebra.antipode_bijective_of_isCocomm
end AdjunctionAndAntipode
/-! ### 5. Non-vacuity witnesses -/
section Witnesses
/-- Concrete cocommutative witness: `MonoidAlgebra ℤ (Multiplicative ℤ)` is nontrivial and
cocommutative, its antipode component in `HopfAlgCat ℤ` is an isomorphism, and its antipode is
involutive yet distinct from `LinearMap.id`. -/
theorem monoidAlgebra_int_antipode_iso_involutive_witness :
    Nontrivial (MonoidAlgebra ℤ (Multiplicative ℤ)) ∧
      Coalgebra.IsCocomm ℤ (MonoidAlgebra ℤ (Multiplicative ℤ)) ∧
      IsIso ((antipodeNatTrans.{0} ℤ).app (of ℤ (MonoidAlgebra ℤ (Multiplicative ℤ)))) ∧
      Function.Involutive (HopfAlgebra.antipode ℤ :
        MonoidAlgebra ℤ (Multiplicative ℤ) → MonoidAlgebra ℤ (Multiplicative ℤ)) ∧
      (HopfAlgebra.antipode ℤ : MonoidAlgebra ℤ (Multiplicative ℤ) →ₗ[ℤ]
        MonoidAlgebra ℤ (Multiplicative ℤ)) ≠ LinearMap.id := by
  refine ⟨inferInstance, inferInstance, inferInstance, HopfAlgebra.antipode_involutive_of_isCocomm,
    fun h ↦ ?_⟩
  have h1 := LinearMap.congr_fun h (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)
  rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, LinearMap.id_apply] at h1
  have hcoeff := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative ℤ) ↦
    f.coeff (Multiplicative.ofAdd (1 : ℤ))) h1
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ (Multiplicative.ofAdd (1 : ℤ))⁻¹ := fun heq ↦ by
    have hadd : (1 : ℤ) = -1 := congrArg Multiplicative.toAdd heq
    omega
  simp only [MonoidAlgebra.single, MonoidAlgebra.coeff_ofCoeff] at hcoeff
  rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at hcoeff
  exact zero_ne_one hcoeff

/-- Concrete non-cocommutative non-involutive witness: Sweedler's `4`-dimensional Hopf algebra
`SweedlerFour ℤ` is nontrivial, its antipode component in `HopfAlgCat ℤ` is an isomorphism, and its
antipode is non-involutive (`S ∘ S ≠ id`). -/
theorem sweedlerFour_int_antipode_iso_non_involutive_witness :
    Nontrivial (SweedlerFour ℤ) ∧
      IsIso ((antipodeNatTrans.{0} ℤ).app (of ℤ (SweedlerFour ℤ))) ∧
      (HopfAlgebra.antipode ℤ).comp (HopfAlgebra.antipode ℤ) ≠
        (LinearMap.id : SweedlerFour ℤ →ₗ[ℤ] SweedlerFour ℤ) := by
  obtain ⟨hnt, hbij, hsq⟩ := HopfAlgebra.sweedlerFour_bijective_antipode_witness
  exact ⟨hnt, (isIso_antipodeNatTrans_app_iff (of ℤ (SweedlerFour ℤ))).mpr hbij, hsq⟩
end Witnesses
end HopfAlgCat
