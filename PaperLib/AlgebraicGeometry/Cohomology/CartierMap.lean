module

public import PaperLib.RingTheory.Kaehler.DeRham
public import Mathlib.FieldTheory.Perfect
public import TauCeti.AlgebraicGeometry.Frobenius.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Frobenius Twist and the Inverse Cartier Homomorphism

Over a perfect field `κ` of prime characteristic `p` and a commutative `κ`-algebra `B`, this
module constructs the Frobenius-twisted algebra `FrobTwist κ p B` (same underlying ring as `B`,
with `κ` acting through the inverse Frobenius `(frobeniusEquiv κ p).symm`), the relative Frobenius
`relFrob κ p B : FrobTwist κ p B →ₐ[κ] B` (`b ↦ b ^ p`), the graded multiplication on
algebraic de Rham cohomology `DeRhamCohomology κ B i`, and the `FrobTwist κ p B`-linear inverse
Cartier homomorphism

`invCartier κ p B i :`
`  ⋀^i Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] DeRhamCohomology κ B i`.

## Main declarations

* `AlgebraicGeometry.Cohomology.CartierMap.FrobTwist`: Frobenius-twisted `κ`-algebra wrapper
  around `B`, avoiding typeclass diamonds with the untwisted `Algebra κ B`.
* `AlgebraicGeometry.Cohomology.CartierMap.relFrob`: relative Frobenius
  `FrobTwist κ p B →ₐ[κ] B`.
* `AlgebraicGeometry.Cohomology.CartierMap.frobTwistMap`: functorial map on `FrobTwist`.
* `AlgebraicGeometry.Cohomology.CartierMap.kaehlerFrobTwistEquiv` and
  `AlgebraicGeometry.Cohomology.CartierMap.exteriorPowerFrobTwistEquiv`: canonical `B`-linear
  identifications between differentials/exterior powers of `FrobTwist κ p B` and of `B`.
* `AlgebraicGeometry.Cohomology.CartierMap.cohomologyMul` and
  `AlgebraicGeometry.Cohomology.CartierMap.cohomologyProd`: graded product on `DeRhamCohomology`.
* `AlgebraicGeometry.Cohomology.CartierMap.invCartierOne`: degree-`1` inverse Cartier map
  `d b ↦ [b ^ (p - 1) db]`, proved additive via the binomial identity for `p ∣ p.choose k`.
* `AlgebraicGeometry.Cohomology.CartierMap.invCartier`: inverse Cartier map in all degrees `i`,
  together with `invCartier_naturality` and explicit evaluation on wedges of `d a_k`.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential

universe u

namespace AlgebraicGeometry.Cohomology.CartierMap

/-! ### 1. Frobenius twist `FrobTwist κ p B` and relative Frobenius -/

/-- Wrapper type equipping a commutative `κ`-algebra `B` with the Frobenius-twisted `κ`-algebra
structure `c •' b = (frobeniusEquiv κ p).symm c • b`. Using a one-field structure prevents any
typeclass diamond with the untwisted `Algebra κ B` structure. -/
@[ext]
structure FrobTwist (κ : Type u) (p : ℕ) (B : Type u) where
  /-- The underlying element of `B`. -/
  val : B

namespace FrobTwist

variable {κ : Type u} {p : ℕ} {B : Type u}

/-- Underlying `Equiv` between `FrobTwist κ p B` and `B`. -/
def equiv (κ : Type u) (p : ℕ) (B : Type u) : FrobTwist κ p B ≃ B where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equiv_apply (x : FrobTwist κ p B) : equiv κ p B x = x.val := rfl

@[simp] lemma equiv_symm_apply (b : B) : (equiv κ p B).symm b = ⟨b⟩ := rfl

/-- Commutative ring structure on `FrobTwist κ p B` transferred from `B`. -/
instance instCommRing [CommRing B] : CommRing (FrobTwist κ p B) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc _ _ _ := FrobTwist.ext (add_assoc _ _ _)
  zero_add _ := FrobTwist.ext (zero_add _)
  add_zero _ := FrobTwist.ext (add_zero _)
  nsmul_zero _ := FrobTwist.ext (zero_smul ℕ _)
  nsmul_succ n _ := FrobTwist.ext (succ_nsmul _ n)
  neg_add_cancel _ := FrobTwist.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := FrobTwist.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := FrobTwist.ext (zero_smul ℤ _)
  zsmul_succ' n _ := FrobTwist.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := FrobTwist.ext (SubNegMonoid.zsmul_neg' n _)
  add_comm _ _ := FrobTwist.ext (add_comm _ _)
  left_distrib _ _ _ := FrobTwist.ext (mul_add _ _ _)
  right_distrib _ _ _ := FrobTwist.ext (add_mul _ _ _)
  zero_mul _ := FrobTwist.ext (zero_mul _)
  mul_zero _ := FrobTwist.ext (mul_zero _)
  mul_assoc _ _ _ := FrobTwist.ext (mul_assoc _ _ _)
  one_mul _ := FrobTwist.ext (one_mul _)
  mul_one _ := FrobTwist.ext (mul_one _)
  mul_comm _ _ := FrobTwist.ext (mul_comm _ _)
  npow_zero _ := FrobTwist.ext (pow_zero _)
  npow_succ n _ := FrobTwist.ext (pow_succ _ n)
  natCast_zero := FrobTwist.ext Nat.cast_zero
  natCast_succ n := FrobTwist.ext (Nat.cast_succ n)
  intCast_ofNat n := FrobTwist.ext (Int.cast_natCast n)
  intCast_negSucc n := FrobTwist.ext (Int.cast_negSucc n)

@[simp] lemma val_zero [CommRing B] : (0 : FrobTwist κ p B).val = 0 := rfl

@[simp] lemma val_one [CommRing B] : (1 : FrobTwist κ p B).val = 1 := rfl

@[simp] lemma val_add [CommRing B] (x y : FrobTwist κ p B) : (x + y).val = x.val + y.val := rfl

@[simp] lemma val_neg [CommRing B] (x : FrobTwist κ p B) : (-x).val = -x.val := rfl

@[simp] lemma val_sub [CommRing B] (x y : FrobTwist κ p B) : (x - y).val = x.val - y.val := rfl

@[simp] lemma val_mul [CommRing B] (x y : FrobTwist κ p B) : (x * y).val = x.val * y.val := rfl

@[simp] lemma val_pow [CommRing B] (x : FrobTwist κ p B) (n : ℕ) : (x ^ n).val = x.val ^ n := rfl

@[simp] lemma val_natCast [CommRing B] (n : ℕ) : (n : FrobTwist κ p B).val = (n : B) := rfl

/-- The underlying ring isomorphism `FrobTwist κ p B ≃+* B`. -/
def toRingEquiv (κ : Type u) (p : ℕ) (B : Type u) [CommRing B] :
    FrobTwist κ p B ≃+* B where
  toEquiv := equiv κ p B
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma toRingEquiv_apply [CommRing B] (x : FrobTwist κ p B) :
    toRingEquiv κ p B x = x.val := rfl

@[simp] lemma toRingEquiv_symm_apply [CommRing B] (b : B) :
    (toRingEquiv κ p B).symm b = ⟨b⟩ := rfl

/-- Left/right inverse ring-hom pair for `FrobTwist.toRingEquiv`. -/
instance instRingHomInvPair [CommRing B] :
    RingHomInvPair (toRingEquiv κ p B).toRingHom (toRingEquiv κ p B).symm.toRingHom :=
  ⟨RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl⟩

/-- Symmetric inverse ring-hom pair for `FrobTwist.toRingEquiv`. -/
instance instRingHomInvPairSymm [CommRing B] :
    RingHomInvPair (toRingEquiv κ p B).symm.toRingHom (toRingEquiv κ p B).toRingHom :=
  ⟨RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl⟩

/-- Frobenius-twisted `κ`-algebra structure on `FrobTwist κ p B`. -/
instance instAlgebra [Field κ] [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    [CommRing B] [Algebra κ B] :
    Algebra κ (FrobTwist κ p B) :=
  ((toRingEquiv κ p B).symm.toRingHom.comp
    ((algebraMap κ B).comp (frobeniusEquiv κ p).symm.toRingHom)).toAlgebra

@[simp] lemma val_algebraMap [Field κ] [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    [CommRing B] [Algebra κ B] (c : κ) :
    (algebraMap κ (FrobTwist κ p B) c).val = algebraMap κ B ((frobeniusEquiv κ p).symm c) := rfl

@[simp] lemma val_smul [Field κ] [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    [CommRing B] [Algebra κ B] (c : κ) (x : FrobTwist κ p B) :
    (c • x).val = (frobeniusEquiv κ p).symm c • x.val := by
  rw [Algebra.smul_def, val_mul, val_algebraMap, ← Algebra.smul_def]

end FrobTwist

private lemma mapExteriorGraded_ιMulti {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (g : S →ₐ[R] T) (i : ℕ) (w : Fin i → Ω[S⁄R]) :
    mapExteriorGraded g i (exteriorPower.ιMulti S i w) =
      exteriorPower.ιMulti T i (fun k ↦ mapSemilinear g (w k)) := by
  apply Subtype.ext
  simp only [coe_mapExteriorGraded_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply]
  rw [map_list_prod, List.map_ofFn]
  exact congrArg List.prod (List.ext_getElem (by simp) fun n hn _ ↦ by simp [Function.comp_def])

section RelFrob

variable (κ : Type u) [Field κ] (p : ℕ) [CharP κ p]

private lemma natCast_prime_eq_zero (B : Type u) [CommRing B] [Algebra κ B] : (p : B) = 0 := by
  rw [← map_natCast (algebraMap κ B), CharP.cast_eq_zero, map_zero]

variable [Fact p.Prime] [PerfectRing κ p]

/-- Relative Frobenius `κ`-algebra map `FrobTwist κ p B →ₐ[κ] B`,
sending `⟨b⟩` to `b ^ p`. -/
def relFrob (B : Type u) [CommRing B] [Algebra κ B] : FrobTwist κ p B →ₐ[κ] B where
  toFun x := x.val ^ p
  map_one' := one_pow p
  map_mul' x y := mul_pow x.val y.val p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' x y := by
    change (x.val + y.val) ^ p = x.val ^ p + y.val ^ p
    have h := (TauCeti.powRingHom B p (natCast_prime_eq_zero κ p B)).map_add x.val y.val
    simpa only [TauCeti.powRingHom_apply] using h
  commutes' c := by
    change (algebraMap κ B ((frobeniusEquiv κ p).symm c)) ^ p = algebraMap κ B c
    rw [← map_pow]
    congr 1
    exact (frobeniusEquiv κ p).apply_symm_apply c

@[simp] lemma relFrob_apply {B : Type u} [CommRing B] [Algebra κ B] (x : FrobTwist κ p B) :
    relFrob κ p B x = x.val ^ p := rfl

/-- Functoriality of `FrobTwist κ p` on `κ`-algebra homomorphisms. -/
def frobTwistMap {A B : Type u} [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    (f : A →ₐ[κ] B) : FrobTwist κ p A →ₐ[κ] FrobTwist κ p B where
  toFun x := ⟨f x.val⟩
  map_one' := FrobTwist.ext (map_one f)
  map_mul' x y := FrobTwist.ext (map_mul f x.val y.val)
  map_zero' := FrobTwist.ext (map_zero f)
  map_add' x y := FrobTwist.ext (map_add f x.val y.val)
  commutes' c := FrobTwist.ext (f.commutes ((frobeniusEquiv κ p).symm c))

@[simp] lemma frobTwistMap_val {A B : Type u} [CommRing A] [CommRing B] [Algebra κ A]
    [Algebra κ B] (f : A →ₐ[κ] B) (x : FrobTwist κ p A) :
    (frobTwistMap κ p f x).val = f x.val := rfl

@[simp] lemma frobTwistMap_id (A : Type u) [CommRing A] [Algebra κ A] :
    frobTwistMap κ p (AlgHom.id κ A) = AlgHom.id κ (FrobTwist κ p A) :=
  AlgHom.ext fun _ ↦ rfl

@[simp] lemma frobTwistMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra κ A] [Algebra κ B] [Algebra κ C] (g : B →ₐ[κ] C) (f : A →ₐ[κ] B) :
    frobTwistMap κ p (g.comp f) = (frobTwistMap κ p g).comp (frobTwistMap κ p f) :=
  AlgHom.ext fun _ ↦ rfl

/-- Naturality of the relative Frobenius homomorphism `relFrob`. -/
lemma relFrob_naturality {A B : Type u} [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    (f : A →ₐ[κ] B) (x : FrobTwist κ p A) :
    f (relFrob κ p A x) = relFrob κ p B (frobTwistMap κ p f x) := by
  simp [map_pow]

/-- Module wrapper transferring a `B`-module `M` (with `IsScalarTower κ B M`) to a
`FrobTwist κ p B`-module with twisted `κ`-action, preventing any `Module κ` typeclass diamond. -/
@[ext]
structure TwistMod (κ : Type u) (p : ℕ) (B M : Type u) where
  /-- The underlying element of `M`. -/
  val : M

/-- Additive group structure on `TwistMod κ p B M` transferred from `M`. -/
instance instAddCommGroupTwistMod {B M : Type u} [AddCommGroup M] :
    AddCommGroup (TwistMod κ p B M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := TwistMod.ext (add_assoc _ _ _)
  zero_add _ := TwistMod.ext (zero_add _)
  add_zero _ := TwistMod.ext (add_zero _)
  nsmul_zero _ := TwistMod.ext (zero_smul ℕ _)
  nsmul_succ n _ := TwistMod.ext (succ_nsmul _ n)
  neg_add_cancel _ := TwistMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := TwistMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := TwistMod.ext (zero_smul ℤ _)
  zsmul_succ' n _ := TwistMod.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := TwistMod.ext (SubNegMonoid.zsmul_neg' n _)
  add_comm _ _ := TwistMod.ext (add_comm _ _)

/-- `FrobTwist κ p B`-module structure on `TwistMod κ p B M`. -/
instance instModuleFrobTwistTwistMod {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M] :
    Module (FrobTwist κ p B) (TwistMod κ p B M) where
  smul b x := ⟨b.val • x.val⟩
  one_smul _ := TwistMod.ext (one_smul _ _)
  mul_smul _ _ _ := TwistMod.ext (mul_smul _ _ _)
  smul_zero _ := TwistMod.ext (smul_zero _)
  smul_add _ _ _ := TwistMod.ext (smul_add _ _ _)
  add_smul _ _ _ := TwistMod.ext (add_smul _ _ _)
  zero_smul _ := TwistMod.ext (zero_smul _ _)

/-- Frobenius-twisted `κ`-module structure on `TwistMod κ p B M`. -/
instance instModuleBaseTwistMod {B M : Type u} [AddCommGroup M] [Module κ M] :
    Module κ (TwistMod κ p B M) where
  smul c x := ⟨(frobeniusEquiv κ p).symm c • x.val⟩
  one_smul _ := congrArg TwistMod.mk (by rw [map_one, one_smul])
  mul_smul _ _ _ := congrArg TwistMod.mk (by rw [map_mul, mul_smul]; rfl)
  smul_zero _ := TwistMod.ext (smul_zero _)
  smul_add _ _ _ := TwistMod.ext (smul_add _ _ _)
  add_smul _ _ _ := congrArg TwistMod.mk (by rw [map_add, add_smul]; rfl)
  zero_smul _ := congrArg TwistMod.mk (by rw [map_zero, zero_smul])

/-- Scalar tower `κ → FrobTwist κ p B → TwistMod κ p B M`. -/
instance instIsScalarTowerTwistMod {B M : Type u} [CommRing B] [Algebra κ B] [AddCommGroup M]
    [Module B M] [Module κ M] [IsScalarTower κ B M] :
    IsScalarTower κ (FrobTwist κ p B) (TwistMod κ p B M) where
  smul_assoc c b x := TwistMod.ext (by
    change (c • b).val • x.val = (frobeniusEquiv κ p).symm c • (b.val • x.val)
    rw [FrobTwist.val_smul, smul_assoc])

/-- Module wrapper transferring a `FrobTwist κ p B`-module `M` (with
`IsScalarTower κ (FrobTwist κ p B) M`) to a `B`-module with untwisted `κ`-action. -/
@[ext]
structure UntwistMod (κ : Type u) (p : ℕ) (B M : Type u) where
  /-- The underlying element of `M`. -/
  val : M

/-- Additive group structure on `UntwistMod κ p B M` transferred from `M`. -/
instance instAddCommGroupUntwistMod {B M : Type u} [AddCommGroup M] :
    AddCommGroup (UntwistMod κ p B M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := UntwistMod.ext (add_assoc _ _ _)
  zero_add _ := UntwistMod.ext (zero_add _)
  add_zero _ := UntwistMod.ext (add_zero _)
  nsmul_zero _ := UntwistMod.ext (zero_smul ℕ _)
  nsmul_succ n _ := UntwistMod.ext (succ_nsmul _ n)
  neg_add_cancel _ := UntwistMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := UntwistMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := UntwistMod.ext (zero_smul ℤ _)
  zsmul_succ' n _ := UntwistMod.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := UntwistMod.ext (SubNegMonoid.zsmul_neg' n _)
  add_comm _ _ := UntwistMod.ext (add_comm _ _)

/-- `B`-module structure on `UntwistMod κ p B M`. -/
instance instModuleUntwistMod {B M : Type u} [CommRing B] [AddCommGroup M]
    [Module (FrobTwist κ p B) M] : Module B (UntwistMod κ p B M) where
  smul b x := ⟨(⟨b⟩ : FrobTwist κ p B) • x.val⟩
  one_smul _ := UntwistMod.ext (one_smul _ _)
  mul_smul _ _ _ := UntwistMod.ext (mul_smul _ _ _)
  smul_zero _ := UntwistMod.ext (smul_zero _)
  smul_add _ _ _ := UntwistMod.ext (smul_add _ _ _)
  add_smul _ _ _ := UntwistMod.ext (add_smul _ _ _)
  zero_smul _ := UntwistMod.ext (zero_smul _ _)

/-- Untwisted `κ`-module structure on `UntwistMod κ p B M`. -/
instance instModuleBaseUntwistMod {B M : Type u} [AddCommGroup M] [Module κ M] :
    Module κ (UntwistMod κ p B M) where
  smul c x := ⟨frobeniusEquiv κ p c • x.val⟩
  one_smul _ := congrArg UntwistMod.mk (by rw [map_one, one_smul])
  mul_smul _ _ _ := congrArg UntwistMod.mk (by rw [map_mul, mul_smul]; rfl)
  smul_zero _ := UntwistMod.ext (smul_zero _)
  smul_add _ _ _ := UntwistMod.ext (smul_add _ _ _)
  add_smul _ _ _ := congrArg UntwistMod.mk (by rw [map_add, add_smul]; rfl)
  zero_smul _ := congrArg UntwistMod.mk (by rw [map_zero, zero_smul])

/-- Scalar tower `κ → B → UntwistMod κ p B M`. -/
instance instIsScalarTowerUntwistMod {B M : Type u} [CommRing B] [Algebra κ B] [AddCommGroup M]
    [Module (FrobTwist κ p B) M] [Module κ M] [IsScalarTower κ (FrobTwist κ p B) M] :
    IsScalarTower κ B (UntwistMod κ p B M) where
  smul_assoc c b x := UntwistMod.ext <| by
    have hcb : (⟨c • b⟩ : FrobTwist κ p B) = frobeniusEquiv κ p c • ⟨b⟩ := by ext; simp
    exact (congrArg (· • x.val) hcb).trans (smul_assoc _ _ _)

/-- Auxiliary `κ`-derivation `FrobTwist κ p B → TwistMod κ p B Ω[B⁄κ]`. -/
def kaehlerFrobTwistDer₁ (B : Type u) [CommRing B] [Algebra κ B] :
    Derivation κ (FrobTwist κ p B) (TwistMod κ p B Ω[B⁄κ]) where
  toFun x := ⟨D κ B x.val⟩
  map_add' x y := TwistMod.ext ((D κ B).map_add x.val y.val)
  map_smul' c x := TwistMod.ext <| by
    change D κ B (c • x).val = (frobeniusEquiv κ p).symm c • D κ B x.val
    rw [FrobTwist.val_smul, (D κ B).map_smul]
  map_one_eq_zero' := TwistMod.ext (D κ B).map_one_eq_zero
  leibniz' x y := TwistMod.ext ((D κ B).leibniz x.val y.val)

/-- Auxiliary `κ`-derivation `B → UntwistMod κ p B Ω[FrobTwist κ p B⁄κ]`. -/
def kaehlerFrobTwistDer₂ (B : Type u) [CommRing B] [Algebra κ B] :
    Derivation κ B (UntwistMod κ p B Ω[FrobTwist κ p B⁄κ]) where
  toFun b := ⟨D κ (FrobTwist κ p B) ⟨b⟩⟩
  map_add' a b := UntwistMod.ext ((D κ (FrobTwist κ p B)).map_add ⟨a⟩ ⟨b⟩)
  map_smul' c b := UntwistMod.ext <| by
    have hc : (⟨c • b⟩ : FrobTwist κ p B) = frobeniusEquiv κ p c • ⟨b⟩ := by ext; simp
    exact (congrArg (D κ (FrobTwist κ p B)) hc).trans ((D κ (FrobTwist κ p B)).map_smul _ _)
  map_one_eq_zero' := UntwistMod.ext (D κ (FrobTwist κ p B)).map_one_eq_zero
  leibniz' a b := UntwistMod.ext ((D κ (FrobTwist κ p B)).leibniz ⟨a⟩ ⟨b⟩)

/-- Canonical semilinear isomorphism `Ω[FrobTwist κ p B⁄κ] ≃ₛₗ Ω[B⁄κ]`,
sending `d ⟨b⟩` to `d b`. -/
def kaehlerFrobTwistEquiv (B : Type u) [CommRing B] [Algebra κ B] :
    Ω[FrobTwist κ p B⁄κ] ≃ₛₗ[(FrobTwist.toRingEquiv κ p B).toRingHom] Ω[B⁄κ] where
  toFun ω := ((kaehlerFrobTwistDer₁ κ p B).liftKaehlerDifferential ω).val
  invFun ω := ((kaehlerFrobTwistDer₂ κ p B).liftKaehlerDifferential ω).val
  map_add' x y := congrArg TwistMod.val
    ((kaehlerFrobTwistDer₁ κ p B).liftKaehlerDifferential.map_add x y)
  map_smul' x ω := congrArg TwistMod.val
    ((kaehlerFrobTwistDer₁ κ p B).liftKaehlerDifferential.map_smul x ω)
  left_inv ω := by
    let f₁ := (kaehlerFrobTwistDer₁ κ p B).liftKaehlerDifferential
    let f₂ := (kaehlerFrobTwistDer₂ κ p B).liftKaehlerDifferential
    obtain ⟨g, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p B) ω
    induction g using Finsupp.induction_linear with
    | zero => simp only [map_zero]; rfl
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [map_add]
      exact (congrArg UntwistMod.val (f₂.map_add _ _)).trans (congrArg₂ (· + ·) ih₁ ih₂)
    | single b a =>
      rw [Finsupp.linearCombination_single]
      have h1 : (f₁ (a • D κ (FrobTwist κ p B) b)).val = a.val • D κ B b.val := by
        rw [f₁.map_smul]; exact congrArg (a.val • ·) (congrArg TwistMod.val
          (Derivation.liftKaehlerDifferential_comp_D (kaehlerFrobTwistDer₁ κ p B) b))
      change (f₂ (f₁ (a • D κ (FrobTwist κ p B) b)).val).val = a • D κ (FrobTwist κ p B) b
      rw [h1, f₂.map_smul]
      exact congrArg (a • ·) (congrArg UntwistMod.val
        (Derivation.liftKaehlerDifferential_comp_D (kaehlerFrobTwistDer₂ κ p B) b.val))
  right_inv ω := by
    let f₁ := (kaehlerFrobTwistDer₁ κ p B).liftKaehlerDifferential
    let f₂ := (kaehlerFrobTwistDer₂ κ p B).liftKaehlerDifferential
    obtain ⟨g, rfl⟩ := linearCombination_surjective κ B ω
    induction g using Finsupp.induction_linear with
    | zero => simp only [map_zero]; rfl
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [map_add]
      exact (congrArg TwistMod.val (f₁.map_add _ _)).trans (congrArg₂ (· + ·) ih₁ ih₂)
    | single b a =>
      rw [Finsupp.linearCombination_single]
      have h2 : (f₂ (a • D κ B b)).val =
          (⟨a⟩ : FrobTwist κ p B) • D κ (FrobTwist κ p B) ⟨b⟩ := by
        rw [f₂.map_smul]; exact congrArg ((⟨a⟩ : FrobTwist κ p B) • ·) (congrArg UntwistMod.val
          (Derivation.liftKaehlerDifferential_comp_D (kaehlerFrobTwistDer₂ κ p B) b))
      change (f₁ (f₂ (a • D κ B b)).val).val = a • D κ B b
      rw [h2, f₁.map_smul]
      exact congrArg (a • ·) (congrArg TwistMod.val
        (Derivation.liftKaehlerDifferential_comp_D (kaehlerFrobTwistDer₁ κ p B) ⟨b⟩))

@[simp] lemma kaehlerFrobTwistEquiv_D {B : Type u} [CommRing B] [Algebra κ B]
    (x : FrobTwist κ p B) :
    kaehlerFrobTwistEquiv κ p B (D κ (FrobTwist κ p B) x) = D κ B x.val :=
  congrArg TwistMod.val (Derivation.liftKaehlerDifferential_comp_D _ x)

@[simp] lemma kaehlerFrobTwistEquiv_symm_D {B : Type u} [CommRing B] [Algebra κ B] (b : B) :
    (kaehlerFrobTwistEquiv κ p B).symm (D κ B b) = D κ (FrobTwist κ p B) ⟨b⟩ :=
  congrArg UntwistMod.val (Derivation.liftKaehlerDifferential_comp_D _ b)

/-- Naturality of `kaehlerFrobTwistEquiv` along `κ`-algebra homomorphisms. -/
lemma kaehlerFrobTwistEquiv_naturality {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (ω : Ω[FrobTwist κ p A⁄κ]) :
    kaehlerFrobTwistEquiv κ p B (mapSemilinear (frobTwistMap κ p f) ω) =
      mapSemilinear f (kaehlerFrobTwistEquiv κ p A ω) := by
  obtain ⟨g, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p A) ω
  induction g using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  | single b a =>
    rw [Finsupp.linearCombination_single, mapSemilinear_smul, mapSemilinear_D, map_smulₛₗ,
      map_smulₛₗ, kaehlerFrobTwistEquiv_D, kaehlerFrobTwistEquiv_D, mapSemilinear_smul,
      mapSemilinear_D]
    rfl

/-- Canonical semilinear isomorphism on `i`-th exterior powers of Kähler differentials. -/
def exteriorPowerFrobTwistEquiv (B : Type u) [CommRing B] [Algebra κ B] (i : ℕ) :
    ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ])
      ≃ₛₗ[(FrobTwist.toRingEquiv κ p B).toRingHom] ↥(⋀[B]^i Ω[B⁄κ]) := by
  let e := kaehlerFrobTwistEquiv κ p B
  have hupd₁ [DecidableEq (Fin i)] (m : Fin i → Ω[FrobTwist κ p B⁄κ]) (k : Fin i) (z) :
      (fun j ↦ e (Function.update m k z j)) = Function.update (fun j ↦ e (m j)) k (e z) := by
    ext j; by_cases hjk : j = k <;> simp [hjk]
  have hupd₂ [DecidableEq (Fin i)] (m : Fin i → Ω[B⁄κ]) (k : Fin i) (z) :
      (fun j ↦ e.symm (Function.update m k z j)) =
        Function.update (fun j ↦ e.symm (m j)) k (e.symm z) := by
    ext j; by_cases hjk : j = k <;> simp [hjk]
  let alt₁ : (Ω[FrobTwist κ p B⁄κ]) [⋀^Fin i]→ₗ[FrobTwist κ p B]
      TwistMod κ p B ↥(⋀[B]^i Ω[B⁄κ]) :=
    { toFun := fun v ↦ ⟨exteriorPower.ιMulti B i (fun k ↦ e (v k))⟩
      map_update_add' := fun m k x y ↦ congrArg TwistMod.mk <| by
        rw [hupd₁, e.map_add, AlternatingMap.map_update_add, ← hupd₁, ← hupd₁]
      map_update_smul' := fun m k r x ↦ congrArg TwistMod.mk <| by
        rw [hupd₁, e.map_smulₛₗ, AlternatingMap.map_update_smul, ← hupd₁]; rfl
      map_eq_zero_of_eq' := fun m {j₁ j₂} hm hne ↦ TwistMod.ext
        ((exteriorPower.ιMulti B i).map_eq_zero_of_eq _ (congrArg e hm) hne) }
  let alt₂ : (Ω[B⁄κ]) [⋀^Fin i]→ₗ[B]
      UntwistMod κ p B ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ]) :=
    { toFun := fun v ↦ ⟨exteriorPower.ιMulti (FrobTwist κ p B) i (fun k ↦ e.symm (v k))⟩
      map_update_add' := fun m k x y ↦ congrArg UntwistMod.mk <| by
        rw [hupd₂, e.symm.map_add, AlternatingMap.map_update_add, ← hupd₂, ← hupd₂]
      map_update_smul' := fun m k r x ↦ congrArg UntwistMod.mk <| by
        rw [hupd₂, e.symm.map_smulₛₗ, AlternatingMap.map_update_smul, ← hupd₂]; rfl
      map_eq_zero_of_eq' := fun m {j₁ j₂} hm hne ↦ UntwistMod.ext
        ((exteriorPower.ιMulti (FrobTwist κ p B) i).map_eq_zero_of_eq _
          (congrArg e.symm hm) hne) }
  let f₁ := exteriorPower.alternatingMapLinearEquiv alt₁
  let f₂ := exteriorPower.alternatingMapLinearEquiv alt₂
  have hleft : ∀ x, (f₂ (f₁ x).val).val = x := fun x ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (show x ∈ Submodule.span (FrobTwist κ p B) _ by rw [exteriorPower.ιMulti_span]; trivial)
    · rintro _ ⟨v, rfl⟩
      have h1 : (f₁ (exteriorPower.ιMulti (FrobTwist κ p B) i v)).val =
          exteriorPower.ιMulti B i (fun k ↦ e (v k)) :=
        congrArg TwistMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt₁ v)
      have h2 : (f₂ (exteriorPower.ιMulti B i (fun k ↦ e (v k)))).val =
          exteriorPower.ιMulti (FrobTwist κ p B) i (fun k ↦ e.symm (e (v k))) :=
        congrArg UntwistMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt₂ _)
      rw [h1, h2]
      exact congrArg (exteriorPower.ιMulti (FrobTwist κ p B) i)
        (funext fun k ↦ e.symm_apply_apply (v k))
    · change (f₂ (f₁ 0).val).val = 0
      rw [f₁.map_zero]; exact congrArg UntwistMod.val f₂.map_zero
    · intro u w _ _ ihu ihw
      change (f₂ (f₁ (u + w)).val).val = u + w
      rw [f₁.map_add]; exact (congrArg UntwistMod.val (f₂.map_add _ _)).trans
        (congrArg₂ (· + ·) ihu ihw)
    · intro a u _ ihu
      rw [f₁.map_smul]; change (f₂ (a.val • (f₁ u).val)).val = a • u
      rw [f₂.map_smul]; exact congrArg (a • ·) ihu
  have hright : ∀ y, (f₁ (f₂ y).val).val = y := fun y ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (show y ∈ Submodule.span B _ by rw [exteriorPower.ιMulti_span]; trivial)
    · rintro _ ⟨v, rfl⟩
      have h2 : (f₂ (exteriorPower.ιMulti B i v)).val =
          exteriorPower.ιMulti (FrobTwist κ p B) i (fun k ↦ e.symm (v k)) :=
        congrArg UntwistMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt₂ v)
      have h1 : (f₁ (exteriorPower.ιMulti (FrobTwist κ p B) i (fun k ↦ e.symm (v k)))).val =
          exteriorPower.ιMulti B i (fun k ↦ e (e.symm (v k))) :=
        congrArg TwistMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt₁ _)
      rw [h2, h1]
      exact congrArg (exteriorPower.ιMulti B i) (funext fun k ↦ e.apply_symm_apply (v k))
    · change (f₁ (f₂ 0).val).val = 0
      rw [f₂.map_zero]; exact congrArg TwistMod.val f₁.map_zero
    · intro u w _ _ ihu ihw
      change (f₁ (f₂ (u + w)).val).val = u + w
      rw [f₂.map_add]; exact (congrArg TwistMod.val (f₁.map_add _ _)).trans
        (congrArg₂ (· + ·) ihu ihw)
    · intro a u _ ihu
      rw [f₂.map_smul]; change (f₁ ((⟨a⟩ : FrobTwist κ p B) • (f₂ u).val)).val = a • u
      rw [f₁.map_smul]; exact congrArg (a • ·) ihu
  exact
    { toFun := fun x ↦ (f₁ x).val
      invFun := fun y ↦ (f₂ y).val
      map_add' := fun x y ↦ congrArg TwistMod.val (f₁.map_add x y)
      map_smul' := fun x u ↦ congrArg TwistMod.val (f₁.map_smul x u)
      left_inv := hleft
      right_inv := hright }

@[simp] lemma exteriorPowerFrobTwistEquiv_ιMulti {B : Type u} [CommRing B] [Algebra κ B] {i : ℕ}
    (v : Fin i → Ω[FrobTwist κ p B⁄κ]) :
    exteriorPowerFrobTwistEquiv κ p B i (exteriorPower.ιMulti (FrobTwist κ p B) i v) =
      exteriorPower.ιMulti B i (fun k ↦ kaehlerFrobTwistEquiv κ p B (v k)) :=
  congrArg TwistMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v)

@[simp] lemma exteriorPowerFrobTwistEquiv_symm_ιMulti {B : Type u} [CommRing B] [Algebra κ B]
    {i : ℕ} (v : Fin i → Ω[B⁄κ]) :
    (exteriorPowerFrobTwistEquiv κ p B i).symm (exteriorPower.ιMulti B i v) =
      exteriorPower.ιMulti (FrobTwist κ p B) i
        (fun k ↦ (kaehlerFrobTwistEquiv κ p B).symm (v k)) :=
  congrArg UntwistMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v)

/-- Naturality of `exteriorPowerFrobTwistEquiv` along `κ`-algebra homomorphisms. -/
lemma exteriorPowerFrobTwistEquiv_naturality {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (i : ℕ)
    (x : ↥(⋀[FrobTwist κ p A]^i Ω[FrobTwist κ p A⁄κ])) :
    exteriorPowerFrobTwistEquiv κ p B i (mapExteriorGraded (frobTwistMap κ p f) i x) =
      mapExteriorGraded f i (exteriorPowerFrobTwistEquiv κ p A i x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_
    (show x ∈ Submodule.span (FrobTwist κ p A) _ by rw [exteriorPower.ιMulti_span]; trivial)
  · rintro _ ⟨v, rfl⟩
    rw [mapExteriorGraded_ιMulti, exteriorPowerFrobTwistEquiv_ιMulti,
      exteriorPowerFrobTwistEquiv_ιMulti, mapExteriorGraded_ιMulti]
    exact congrArg (exteriorPower.ιMulti B i)
      (funext fun k ↦ kaehlerFrobTwistEquiv_naturality κ p f (v k))
  · rw [map_zero, map_zero, map_zero, map_zero]
  · intro u w _ _ ihu ihw
    rw [map_add, map_add, map_add, map_add, ihu, ihw]
  · intro a u _ ihu
    have h1 : mapExteriorGraded (frobTwistMap κ p f) i (a • u) =
        frobTwistMap κ p f a • mapExteriorGraded (frobTwistMap κ p f) i u :=
      Subtype.ext (mapExterior_smul (frobTwistMap κ p f) a u.1)
    have h2 : mapExteriorGraded f i (a.val • exteriorPowerFrobTwistEquiv κ p A i u) =
        f a.val • mapExteriorGraded f i (exteriorPowerFrobTwistEquiv κ p A i u) :=
      Subtype.ext (mapExterior_smul f a.val _)
    rw [h1, map_smulₛₗ, map_smulₛₗ]
    change f a.val • exteriorPowerFrobTwistEquiv κ p B i
        (mapExteriorGraded (frobTwistMap κ p f) i u) =
      mapExteriorGraded f i (a.val • exteriorPowerFrobTwistEquiv κ p A i u)
    rw [h2, ihu]

end RelFrob

/-! ### 2. `FrobTwist`-module structure on the de Rham complex and cohomology -/

section DeRhamFrobTwistModule

variable (κ : Type u) [Field κ] (p : ℕ) [CharP κ p]

private lemma D_pow_prime {B : Type u} [CommRing B] [Algebra κ B] (b : B) :
    D κ B (b ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, natCast_prime_eq_zero κ p B, zero_smul]

/-- The de Rham differential vanishes on `p`-th powers in characteristic `p`. -/
lemma deRhamDiff_pow_prime {B : Type u} [CommRing B] [Algebra κ B] (b : B) :
    deRhamDiff κ B (algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (b ^ p)) = 0 := by
  rw [deRhamDiff_algebraMap, D_pow_prime κ p b, map_zero]

/-- The de Rham differential is linear with respect to scalar multiplication by `p`-th powers. -/
lemma deRhamDiff_smul_pow_prime {B : Type u} [CommRing B] [Algebra κ B] (b : B)
    (x : ExteriorAlgebra B Ω[B⁄κ]) :
    deRhamDiff κ B (b ^ p • x) = b ^ p • deRhamDiff κ B x := by
  rw [deRhamDiff_smul, D_pow_prime κ p b, map_zero, zero_mul, zero_add]

section Instances

variable {κ p} [Fact p.Prime] [PerfectRing κ p] {B : Type u} [CommRing B] [Algebra κ B]

/-- `FrobTwist κ p B`-module structure on `ExteriorAlgebra B Ω[B⁄κ]` via `relFrob κ p B`. -/
instance instModuleFrobTwistExteriorAlgebra :
    Module (FrobTwist κ p B) (ExteriorAlgebra B Ω[B⁄κ]) :=
  Module.compHom (ExteriorAlgebra B Ω[B⁄κ]) (relFrob κ p B).toRingHom

/-- `FrobTwist κ p B`-module structure on `⋀[B]^i Ω[B⁄κ]` via `relFrob κ p B`. -/
instance instModuleFrobTwistExteriorPower (i : ℕ) :
    Module (FrobTwist κ p B) ↥(⋀[B]^i Ω[B⁄κ]) :=
  Module.compHom ↥(⋀[B]^i Ω[B⁄κ]) (relFrob κ p B).toRingHom

@[simp] lemma frobTwist_smul_exteriorPower {i : ℕ} (b : FrobTwist κ p B)
    (x : ↥(⋀[B]^i Ω[B⁄κ])) :
    b • x = b.val ^ p • x := rfl

/-- Scalar tower `κ → FrobTwist κ p B → ⋀[B]^i Ω[B⁄κ]`. -/
instance instIsScalarTowerExteriorPower (i : ℕ) :
    IsScalarTower κ (FrobTwist κ p B) ↥(⋀[B]^i Ω[B⁄κ]) where
  smul_assoc c b x := by
    apply Subtype.ext
    change (c • b).val ^ p • x.1 = c • (b.val ^ p • x.1)
    have hcp : ((frobeniusEquiv κ p).symm c) ^ p = c :=
      (frobeniusEquiv κ p).apply_symm_apply c
    have hpow : (c • b).val ^ p = algebraMap κ B c * b.val ^ p := by
      rw [FrobTwist.val_smul, Algebra.smul_def, mul_pow, ← map_pow, hcp]
    rw [hpow, mul_smul, algebraMap_smul]

/-- The graded de Rham differential is `FrobTwist κ p B`-linear. -/
lemma deRhamGradedDiff_frobTwist_smul (i : ℕ) (b : FrobTwist κ p B)
    (x : ↥(⋀[B]^i Ω[B⁄κ])) :
    deRhamGradedDiff κ B i (b • x) = b • deRhamGradedDiff κ B i x :=
  Subtype.ext (deRhamDiff_smul_pow_prime κ p b.val x.1)

/-- `FrobTwist κ p B`-module structure on `deRhamCocycle κ B i`. -/
instance instModuleFrobTwistDeRhamCocycle (i : ℕ) :
    Module (FrobTwist κ p B) ↥(deRhamCocycle κ B i) where
  smul b z := ⟨b • z.1, by
    rw [mem_deRhamCocycle_iff]
    exact (deRhamDiff_smul_pow_prime κ p b.val z.1.1).trans
      (by rw [(mem_deRhamCocycle_iff).mp z.2, smul_zero])⟩
  one_smul z := Subtype.ext (one_smul _ z.1)
  mul_smul a b z := Subtype.ext (mul_smul a b z.1)
  smul_zero b := Subtype.ext (smul_zero b)
  smul_add b z₁ z₂ := Subtype.ext (smul_add b z₁.1 z₂.1)
  add_smul a b z := Subtype.ext (add_smul a b z.1)
  zero_smul z := Subtype.ext (zero_smul _ z.1)

@[simp] lemma coe_frobTwist_smul_deRhamCocycle {i : ℕ} (b : FrobTwist κ p B)
    (z : ↥(deRhamCocycle κ B i)) :
    ((b • z : ↥(deRhamCocycle κ B i)) : ↥(⋀[B]^i Ω[B⁄κ])) = b • z.1 := rfl

/-- Scalar tower `κ → FrobTwist κ p B → deRhamCocycle κ B i`. -/
instance instIsScalarTowerDeRhamCocycle (i : ℕ) :
    IsScalarTower κ (FrobTwist κ p B) ↥(deRhamCocycle κ B i) where
  smul_assoc c b z := Subtype.ext (smul_assoc c b z.1)

/-- The de Rham coboundaries are closed under scalar multiplication by `FrobTwist κ p B`. -/
lemma frobTwist_smul_mem_deRhamCoboundary {i : ℕ} (b : FrobTwist κ p B)
    {x : ↥(⋀[B]^i Ω[B⁄κ])} (hx : x ∈ deRhamCoboundary κ B i) :
    b • x ∈ deRhamCoboundary κ B i := by
  cases i with
  | zero =>
    rw [deRhamCoboundary_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, smul_zero]
  | succ j =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨b • y, deRhamGradedDiff_frobTwist_smul j b y⟩

/-- `FrobTwist κ p B`-module structure on `DeRhamCohomology κ B i`. -/
instance instModuleFrobTwistDeRhamCohomology (i : ℕ) :
    Module (FrobTwist κ p B) (DeRhamCohomology κ B i) where
  smul b q := Quotient.liftOn' q (fun z ↦ deRhamCohomologyMk κ B i (b • z))
    fun z₁ z₂ h ↦ by
    have hsub : z₁ - z₂ ∈ (deRhamCoboundary κ B i).comap (deRhamCocycle κ B i).subtype :=
      (Submodule.quotientRel_def _).mp h
    change deRhamCohomologyMk κ B i (b • z₁) = deRhamCohomologyMk κ B i (b • z₂)
    rw [← sub_eq_zero, ← map_sub, deRhamCohomologyMk_eq_zero_iff]
    change b • z₁.1 - b • z₂.1 ∈ deRhamCoboundary κ B i
    rw [← smul_sub]
    exact frobTwist_smul_mem_deRhamCoboundary b hsub
  one_smul q := Quotient.inductionOn' q fun z ↦ congrArg (deRhamCohomologyMk κ B i) (one_smul _ z)
  mul_smul a b q := Quotient.inductionOn' q fun z ↦
    congrArg (deRhamCohomologyMk κ B i) (mul_smul a b z)
  smul_zero b := by
    change deRhamCohomologyMk κ B i (b • (0 : ↥(deRhamCocycle κ B i))) = 0
    rw [smul_zero, map_zero]
  smul_add b q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun z₁ z₂ ↦
    (congrArg (deRhamCohomologyMk κ B i) (smul_add b z₁ z₂)).trans (map_add _ _ _)
  add_smul a b q := Quotient.inductionOn' q fun z ↦
    (congrArg (deRhamCohomologyMk κ B i) (add_smul a b z)).trans (map_add _ _ _)
  zero_smul q := Quotient.inductionOn' q fun z ↦
    (congrArg (deRhamCohomologyMk κ B i) (zero_smul _ z)).trans (map_zero _)

@[simp] lemma frobTwist_smul_deRhamCohomologyMk {i : ℕ} (b : FrobTwist κ p B)
    (z : ↥(deRhamCocycle κ B i)) :
    b • deRhamCohomologyMk κ B i z = deRhamCohomologyMk κ B i (b • z) := rfl

/-- Scalar tower `κ → FrobTwist κ p B → DeRhamCohomology κ B i`. -/
instance instIsScalarTowerDeRhamCohomology (i : ℕ) :
    IsScalarTower κ (FrobTwist κ p B) (DeRhamCohomology κ B i) where
  smul_assoc c b q := Quotient.inductionOn' q fun z ↦ by
    change deRhamCohomologyMk κ B i ((c • b) • z) = c • deRhamCohomologyMk κ B i (b • z)
    rw [← map_smul, smul_assoc]

end Instances

section

variable {κ p} [Fact p.Prime] [PerfectRing κ p]

/-- Induced maps on de Rham cohomology are `frobTwistMap`-semilinear. -/
lemma mapDeRhamCohomology_frobTwist_smul {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (i : ℕ) (a : FrobTwist κ p A)
    (q : DeRhamCohomology κ A i) :
    mapDeRhamCohomology f i (a • q) = frobTwistMap κ p f a • mapDeRhamCohomology f i q := by
  refine Quotient.inductionOn' q fun z ↦ ?_
  change mapDeRhamCohomology f i (deRhamCohomologyMk κ A i (a • z)) =
    frobTwistMap κ p f a • mapDeRhamCohomology f i (deRhamCohomologyMk κ A i z)
  rw [mapDeRhamCohomology_mk, mapDeRhamCohomology_mk, frobTwist_smul_deRhamCohomologyMk]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  change mapExterior f (a.val ^ p • z.1.1) = (f a.val) ^ p • mapExterior f z.1.1
  rw [mapExterior_smul, map_pow]

end

end DeRhamFrobTwistModule

/-! ### 3. Graded multiplication on algebraic de Rham cohomology -/

section CohomologyProduct

section Cocycle

variable {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
variable {B : Type u} [CommRing B] [Algebra κ B]

/-- Multiplication of homogeneous de Rham cocycles. -/
def cocycleMul {i j : ℕ} (z₁ : ↥(deRhamCocycle κ B i)) (z₂ : ↥(deRhamCocycle κ B j)) :
    ↥(deRhamCocycle κ B (i + j)) :=
  ⟨⟨z₁.1.1 * z₂.1.1, SetLike.mul_mem_graded z₁.1.2 z₂.1.2⟩, by
    rw [mem_deRhamCocycle_iff]
    have h1 : deRhamDiff κ B z₁.1.1 = 0 := (mem_deRhamCocycle_iff).mp z₁.2
    have h2 : deRhamDiff κ B z₂.1.1 = 0 := (mem_deRhamCocycle_iff).mp z₂.2
    rw [deRhamDiff_mul, h1, h2, zero_mul, mul_zero, add_zero]⟩

private lemma mem_deRhamCoboundary_cast {n m : ℕ} (h : n = m) {x : ExteriorAlgebra B Ω[B⁄κ]}
    (hx : x ∈ ⋀[B]^n Ω[B⁄κ]) (hx' : x ∈ ⋀[B]^m Ω[B⁄κ]) :
    (⟨x, hx⟩ : ↥(⋀[B]^n Ω[B⁄κ])) ∈ deRhamCoboundary κ B n ↔
      (⟨x, hx'⟩ : ↥(⋀[B]^m Ω[B⁄κ])) ∈ deRhamCoboundary κ B m := by
  subst h
  rfl

private lemma cocycleMul_mem_coboundary_left {i j : ℕ} {z₁ : ↥(deRhamCocycle κ B i)}
    (hz₁ : z₁.1 ∈ deRhamCoboundary κ B i) (z₂ : ↥(deRhamCocycle κ B j)) :
    (cocycleMul z₁ z₂).1 ∈ deRhamCoboundary κ B (i + j) := by
  cases i with
  | zero =>
    rw [deRhamCoboundary_zero, Submodule.mem_bot] at hz₁
    have hz1' : z₁.1.1 = 0 := congrArg Subtype.val hz₁
    have h0 : (cocycleMul z₁ z₂).1 = 0 :=
      Subtype.ext (by change z₁.1.1 * z₂.1.1 = 0; rw [hz1', zero_mul])
    rw [h0]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨y, hy⟩ := hz₁
    have hy' : deRhamDiff κ B y.1 = z₁.1.1 := congrArg Subtype.val hy
    have hz₂ : deRhamDiff κ B z₂.1.1 = 0 := (mem_deRhamCocycle_iff).mp z₂.2
    have hdeg : k + 1 + j = (k + j) + 1 := by omega
    have hmem : z₁.1.1 * z₂.1.1 ∈ ⋀[B]^((k + j) + 1) Ω[B⁄κ] := by
      rw [← hdeg]
      exact SetLike.mul_mem_graded z₁.1.2 z₂.1.2
    refine (mem_deRhamCoboundary_cast hdeg (SetLike.mul_mem_graded z₁.1.2 z₂.1.2) hmem).mpr ?_
    refine ⟨⟨y.1 * z₂.1.1, SetLike.mul_mem_graded y.2 z₂.1.2⟩, ?_⟩
    apply Subtype.ext
    change deRhamDiff κ B (y.1 * z₂.1.1) = z₁.1.1 * z₂.1.1
    rw [deRhamDiff_mul, hy', hz₂, mul_zero, add_zero]

private lemma cocycleMul_mem_coboundary_right {i j : ℕ} (z₁ : ↥(deRhamCocycle κ B i))
    {z₂ : ↥(deRhamCocycle κ B j)} (hz₂ : z₂.1 ∈ deRhamCoboundary κ B j) :
    (cocycleMul z₁ z₂).1 ∈ deRhamCoboundary κ B (i + j) := by
  cases j with
  | zero =>
    rw [deRhamCoboundary_zero, Submodule.mem_bot] at hz₂
    have hz2' : z₂.1.1 = 0 := congrArg Subtype.val hz₂
    have h0 : (cocycleMul z₁ z₂).1 = 0 :=
      Subtype.ext (by change z₁.1.1 * z₂.1.1 = 0; rw [hz2', mul_zero])
    rw [h0]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨y, hy⟩ := hz₂
    have hy' : deRhamDiff κ B y.1 = z₂.1.1 := congrArg Subtype.val hy
    have hz₁ : deRhamDiff κ B z₁.1.1 = 0 := (mem_deRhamCocycle_iff).mp z₁.2
    refine ⟨⟨(-1 : B) ^ i • (z₁.1.1 * y.1),
      Submodule.smul_mem _ _ (SetLike.mul_mem_graded z₁.1.2 y.2)⟩, ?_⟩
    apply Subtype.ext
    change deRhamDiff κ B ((-1 : B) ^ i • (z₁.1.1 * y.1)) = z₁.1.1 * z₂.1.1
    have hsmul : deRhamDiff κ B ((-1 : B) ^ i • (z₁.1.1 * y.1)) =
        (-1 : B) ^ i • deRhamDiff κ B (z₁.1.1 * y.1) := by
      have h1 : ((-1 : B) ^ i : B) = algebraMap κ B ((-1 : κ) ^ i) := by simp
      rw [h1, algebraMap_smul, (deRhamDiff κ B).map_smul, ← algebraMap_smul B]
    rw [hsmul, deRhamDiff_mul_of_mem_exteriorPower z₁.1.2, hz₁, zero_mul, zero_add, hy',
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Cocycle

/-- `FrobTwist κ p B`-bilinear graded wedge product on algebraic de Rham cohomology
`H^i_dR(B/κ) × H^j_dR(B/κ) → H^{i + j}_dR(B/κ)`. -/
def cohomologyMul (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (B : Type u) [CommRing B] [Algebra κ B] (i j : ℕ) :
    DeRhamCohomology κ B i →ₗ[FrobTwist κ p B]
      DeRhamCohomology κ B j →ₗ[FrobTwist κ p B] DeRhamCohomology κ B (i + j) where
  toFun q₁ :=
    Quotient.liftOn' q₁
      (fun z₁ ↦
          { toFun := fun q₂ ↦
              Quotient.liftOn' q₂
                (fun z₂ ↦ deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂))
                fun z₂ z₂' h ↦ by
                  have hsub : z₂ - z₂' ∈
                      (deRhamCoboundary κ B j).comap (deRhamCocycle κ B j).subtype :=
                    (Submodule.quotientRel_def _).mp h
                  change deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂) =
                    deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂')
                  rw [← sub_eq_zero, ← map_sub, deRhamCohomologyMk_eq_zero_iff]
                  have heq : (cocycleMul z₁ z₂ - cocycleMul z₁ z₂').1 =
                      (cocycleMul z₁ (z₂ - z₂')).1 :=
                    Subtype.ext (by change z₁.1.1 * z₂.1.1 - z₁.1.1 * z₂'.1.1 =
                      z₁.1.1 * (z₂.1.1 - z₂'.1.1); rw [mul_sub])
                  rw [heq]
                  exact cocycleMul_mem_coboundary_right z₁ hsub
            map_add' := fun q₂ q₂' ↦ Quotient.inductionOn₂' q₂ q₂' fun z₂ z₂' ↦ by
              change deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ (z₂ + z₂')) =
                deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂) +
                  deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂')
              rw [← map_add]
              exact congrArg _ (Subtype.ext (Subtype.ext (mul_add z₁.1.1 z₂.1.1 z₂'.1.1)))
            map_smul' := fun b q₂ ↦ Quotient.inductionOn' q₂ fun z₂ ↦ by
              change deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ (b • z₂)) =
                b • deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂)
              rw [frobTwist_smul_deRhamCohomologyMk]
              exact congrArg _
                (Subtype.ext (Subtype.ext (mul_smul_comm (b.val ^ p) z₁.1.1 z₂.1.1))) })
      fun z₁ z₁' h ↦ by
        have hsub : z₁ - z₁' ∈
            (deRhamCoboundary κ B i).comap (deRhamCocycle κ B i).subtype :=
          (Submodule.quotientRel_def _).mp h
        apply LinearMap.ext; intro q₂
        refine Quotient.inductionOn' q₂ fun z₂ ↦ ?_
        change deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂) =
          deRhamCohomologyMk κ B (i + j) (cocycleMul z₁' z₂)
        rw [← sub_eq_zero, ← map_sub, deRhamCohomologyMk_eq_zero_iff]
        have heq : (cocycleMul z₁ z₂ - cocycleMul z₁' z₂).1 =
            (cocycleMul (z₁ - z₁') z₂).1 :=
          Subtype.ext (by change z₁.1.1 * z₂.1.1 - z₁'.1.1 * z₂.1.1 =
            (z₁.1.1 - z₁'.1.1) * z₂.1.1; rw [sub_mul])
        rw [heq]
        exact cocycleMul_mem_coboundary_left (Submodule.mem_comap.mp hsub) z₂
  map_add' q₁ q₁' := Quotient.inductionOn₂' q₁ q₁' fun z₁ z₁' ↦ by
    apply LinearMap.ext; intro q₂
    refine Quotient.inductionOn' q₂ fun z₂ ↦ ?_
    change deRhamCohomologyMk κ B (i + j) (cocycleMul (z₁ + z₁') z₂) =
      deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂) +
        deRhamCohomologyMk κ B (i + j) (cocycleMul z₁' z₂)
    rw [← map_add]
    exact congrArg _ (Subtype.ext (Subtype.ext (add_mul z₁.1.1 z₁'.1.1 z₂.1.1)))
  map_smul' b q₁ := Quotient.inductionOn' q₁ fun z₁ ↦ by
    apply LinearMap.ext; intro q₂
    refine Quotient.inductionOn' q₂ fun z₂ ↦ ?_
    change deRhamCohomologyMk κ B (i + j) (cocycleMul (b • z₁) z₂) =
      b • deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂)
    rw [frobTwist_smul_deRhamCohomologyMk]
    exact congrArg _ (Subtype.ext (Subtype.ext (smul_mul_assoc (b.val ^ p) z₁.1.1 z₂.1.1)))

@[simp] lemma cohomologyMul_mk {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    [PerfectRing κ p] {B : Type u} [CommRing B] [Algebra κ B] {i j : ℕ}
    (z₁ : ↥(deRhamCocycle κ B i)) (z₂ : ↥(deRhamCocycle κ B j)) :
    cohomologyMul κ p B i j (deRhamCohomologyMk κ B i z₁) (deRhamCohomologyMk κ B j z₂) =
      deRhamCohomologyMk κ B (i + j) (cocycleMul z₁ z₂) := rfl

/-- Induced maps on de Rham cohomology preserve the graded wedge product `cohomologyMul`. -/
lemma mapDeRhamCohomology_cohomologyMul {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (i j : ℕ)
    (q₁ : DeRhamCohomology κ A i) (q₂ : DeRhamCohomology κ A j) :
    mapDeRhamCohomology f (i + j) (cohomologyMul κ p A i j q₁ q₂) =
      cohomologyMul κ p B i j (mapDeRhamCohomology f i q₁) (mapDeRhamCohomology f j q₂) := by
  refine Quotient.inductionOn₂' q₁ q₂ fun z₁ z₂ ↦ ?_
  change mapDeRhamCohomology f (i + j)
      (cohomologyMul κ p A i j (deRhamCohomologyMk κ A i z₁) (deRhamCohomologyMk κ A j z₂)) =
    cohomologyMul κ p B i j (mapDeRhamCohomology f i (deRhamCohomologyMk κ A i z₁))
      (mapDeRhamCohomology f j (deRhamCohomologyMk κ A j z₂))
  rw [cohomologyMul_mk, mapDeRhamCohomology_mk, mapDeRhamCohomology_mk, mapDeRhamCohomology_mk,
    cohomologyMul_mk]
  exact congrArg _ (Subtype.ext (Subtype.ext (map_mul (mapExterior f) z₁.1.1 z₂.1.1)))

/-- Unit class `1 ∈ H^0_dR(B / κ)`. -/
def cohomologyOne (κ : Type u) [Field κ] (B : Type u) [CommRing B] [Algebra κ B] :
    DeRhamCohomology κ B 0 :=
  deRhamCohomologyMk κ B 0 ⟨⟨1, by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩⟩, by
    rw [mem_deRhamCocycle_iff]
    exact deRhamDiff_one⟩

/-- Iterated `i`-fold wedge product of degree-`1` de Rham cohomology classes, built by left
recursion so degrees match `i + 1` definitionally. -/
def cohomologyProdFun (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    [PerfectRing κ p] (B : Type u) [CommRing B] [Algebra κ B] :
    ∀ i : ℕ, (Fin i → DeRhamCohomology κ B 1) → DeRhamCohomology κ B i
  | 0, _ => cohomologyOne κ B
  | i + 1, f =>
      cohomologyMul κ p B i 1 (cohomologyProdFun κ p B i (f ∘ Fin.castSucc)) (f (Fin.last i))

section ProdHelpers

variable {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
variable {B : Type u} [CommRing B] [Algebra κ B]

private lemma cohomologyProdFun_mk (i : ℕ) (z : Fin i → ↥(deRhamCocycle κ B 1)) :
    ∃ hz : ⟨(List.ofFn fun k ↦ (z k).1.1).prod, by
        have h : ∀ (n : ℕ) (w : Fin n → ↥(⋀[B]^1 Ω[B⁄κ])),
            (List.ofFn fun k ↦ (w k).1).prod ∈ ⋀[B]^n Ω[B⁄κ] := by
          intro n
          induction n with
          | zero =>
            intro _
            rw [List.ofFn_zero, List.prod_nil, ExteriorAlgebra.exteriorPower, pow_zero]
            exact Submodule.mem_one.mpr ⟨1, map_one _⟩
          | succ n ih =>
            intro w
            rw [List.ofFn_succ', List.prod_concat]
            exact SetLike.mul_mem_graded (ih (w ∘ Fin.castSucc)) (w (Fin.last n)).2
        exact h i (fun k ↦ (z k).1)⟩ ∈ deRhamCocycle κ B i,
      cohomologyProdFun κ p B i (fun k ↦ deRhamCohomologyMk κ B 1 (z k)) =
        deRhamCohomologyMk κ B i ⟨_, hz⟩ := by
  induction i with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [mem_deRhamCocycle_iff]
      simp
    · rfl
  | succ i ih =>
    obtain ⟨hz, heq⟩ := ih (fun k ↦ z k.castSucc)
    have hprod : (List.ofFn fun k : Fin (i + 1) ↦ (z k).1.1).prod =
        (List.ofFn fun k : Fin i ↦ (z k.castSucc).1.1).prod * (z (Fin.last i)).1.1 := by
      rw [List.ofFn_succ', List.prod_concat]
    have hdz : deRhamDiff κ B (List.ofFn fun k : Fin i ↦ (z k.castSucc).1.1).prod = 0 :=
      (mem_deRhamCocycle_iff).mp hz
    have hmem : deRhamDiff κ B (List.ofFn fun k ↦ (z k).1.1).prod = 0 := by
      rw [hprod, deRhamDiff_mul, hdz,
        (mem_deRhamCocycle_iff).mp (z (Fin.last i)).2, zero_mul, mul_zero, add_zero]
    refine ⟨(mem_deRhamCocycle_iff).mpr hmem, ?_⟩
    change cohomologyMul κ p B i 1
      (cohomologyProdFun κ p B i (fun k ↦ deRhamCohomologyMk κ B 1 (z k.castSucc)))
      (deRhamCohomologyMk κ B 1 (z (Fin.last i))) = _
    rw [heq, cohomologyMul_mk]
    exact congrArg _ (Subtype.ext (Subtype.ext hprod.symm))

private lemma update_last_comp_castSucc {α : Type*} {i : ℕ}
    (m : Fin (i + 1) → α) (z : α) :
    Function.update m (Fin.last i) z ∘ Fin.castSucc = m ∘ Fin.castSucc := by
  funext j
  rw [Function.comp_apply, Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last j))]
  rfl

private lemma update_castSucc_last {α : Type*} {i : ℕ}
    (m : Fin (i + 1) → α) (j : Fin i) (z : α) :
    Function.update m j.castSucc z (Fin.last i) = m (Fin.last i) := by
  rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last j)).symm]

private lemma update_castSucc_comp_castSucc {α : Type*} {i : ℕ}
    (m : Fin (i + 1) → α) (j : Fin i) (z : α) :
    Function.update m j.castSucc z ∘ Fin.castSucc = Function.update (m ∘ Fin.castSucc) j z := by
  funext l
  by_cases hlj : l = j
  · subst hlj
    rw [Function.comp_apply, Function.update_self, Function.update_self]
  · rw [Function.comp_apply, Function.update_of_ne (fun h ↦ hlj (Fin.castSucc_inj.mp h)),
      Function.update_of_ne hlj]
    rfl

private lemma cohomologyProdFun_update_add (i : ℕ)
    (m : Fin i → DeRhamCohomology κ B 1) (k : Fin i) (x y : DeRhamCohomology κ B 1) :
    cohomologyProdFun κ p B i (Function.update m k (x + y)) =
      cohomologyProdFun κ p B i (Function.update m k x) +
        cohomologyProdFun κ p B i (Function.update m k y) := by
  induction i with
  | zero => exact Fin.elim0 k
  | succ i ih =>
    refine Fin.lastCases ?_ ?_ k
    · simp only [cohomologyProdFun, update_last_comp_castSucc, Function.update_self]
      exact (cohomologyMul κ p B i 1 _).map_add x y
    · intro j
      simp only [cohomologyProdFun, update_castSucc_last, update_castSucc_comp_castSucc]
      rw [ih (m ∘ Fin.castSucc) j]
      exact congrArg (fun f ↦ f (m (Fin.last i))) ((cohomologyMul κ p B i 1).map_add _ _)

private lemma cohomologyProdFun_update_smul (i : ℕ)
    (m : Fin i → DeRhamCohomology κ B 1) (k : Fin i) (r : FrobTwist κ p B)
    (x : DeRhamCohomology κ B 1) :
    cohomologyProdFun κ p B i (Function.update m k (r • x)) =
      r • cohomologyProdFun κ p B i (Function.update m k x) := by
  induction i with
  | zero => exact Fin.elim0 k
  | succ i ih =>
    refine Fin.lastCases ?_ ?_ k
    · simp only [cohomologyProdFun, update_last_comp_castSucc, Function.update_self]
      exact (cohomologyMul κ p B i 1 _).map_smul r x
    · intro j
      simp only [cohomologyProdFun, update_castSucc_last, update_castSucc_comp_castSucc]
      rw [ih (m ∘ Fin.castSucc) j]
      exact congrArg (fun f ↦ f (m (Fin.last i))) ((cohomologyMul κ p B i 1).map_smul r _)

end ProdHelpers

/-- The `i`-fold wedge product on degree-`1` de Rham cohomology classes is an alternating
`FrobTwist κ p B`-multilinear map in arbitrary prime characteristic (including `p = 2`). -/
def cohomologyProd (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (B : Type u) [CommRing B] [Algebra κ B] (i : ℕ) :
    (DeRhamCohomology κ B 1) [⋀^Fin i]→ₗ[FrobTwist κ p B] DeRhamCohomology κ B i where
  toFun := cohomologyProdFun κ p B i
  map_update_add' := fun {inst} m k x y ↦ by
    rw [Subsingleton.elim inst (instDecidableEqFin i)]
    exact cohomologyProdFun_update_add i m k x y
  map_update_smul' := fun {inst} m k r x ↦ by
    rw [Subsingleton.elim inst (instDecidableEqFin i)]
    exact cohomologyProdFun_update_smul i m k r x
  map_eq_zero_of_eq' := fun m {j₁ j₂} hm hne ↦ by
    choose lift hlift using deRhamCohomologyMk_surjective (R := κ) (S := B) 1
    let z : Fin i → ↥(deRhamCocycle κ B 1) := fun k ↦ lift (m k)
    have hz_mk : (fun k ↦ deRhamCohomologyMk κ B 1 (z k)) = m := funext fun k ↦ hlift (m k)
    let ω' : Fin i → Ω[B⁄κ] := fun k ↦ ExteriorAlgebra.ιInv (z k).1.1
    have hω' : ∀ k, ExteriorAlgebra.ι B (ω' k) = (z k).1.1 := fun k ↦
      TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one (z k).1.2
    have hprod_eq : (List.ofFn fun k ↦ (z k).1.1).prod = ExteriorAlgebra.ιMulti B i ω' := by
      rw [ExteriorAlgebra.ιMulti_apply]
      congr 1
      refine List.ext_getElem (by simp) fun n hn _ ↦ ?_
      simp [hω']
    have hzero : ExteriorAlgebra.ιMulti B i ω' = 0 :=
      (ExteriorAlgebra.ιMulti B i).map_eq_zero_of_eq ω'
        (by simp [ω', z, hm]) hne
    obtain ⟨hz, heq⟩ := cohomologyProdFun_mk (κ := κ) (p := p) (B := B) i z
    rw [← hz_mk, heq]
    have hz0 : (⟨⟨(List.ofFn fun k ↦ (z k).1.1).prod, _⟩, hz⟩ :
        ↥(deRhamCocycle κ B i)) = 0 :=
      Subtype.ext (Subtype.ext (hprod_eq.trans hzero))
    rw [hz0, map_zero]

/-- Induced maps on de Rham cohomology preserve the iterated wedge product `cohomologyProd`. -/
lemma mapDeRhamCohomology_cohomologyProd {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (i : ℕ)
    (v : Fin i → DeRhamCohomology κ A 1) :
    mapDeRhamCohomology f i (cohomologyProd κ p A i v) =
      cohomologyProd κ p B i (fun k ↦ mapDeRhamCohomology f 1 (v k)) := by
  induction i with
  | zero =>
    change mapDeRhamCohomology f 0 (cohomologyOne κ A) = cohomologyOne κ B
    rw [cohomologyOne, cohomologyOne, mapDeRhamCohomology_mk]
    exact congrArg _ (Subtype.ext (Subtype.ext (map_one (mapExterior f))))
  | succ i ih =>
    change mapDeRhamCohomology f (i + 1)
      (cohomologyMul κ p A i 1 (cohomologyProd κ p A i (v ∘ Fin.castSucc)) (v (Fin.last i))) =
      cohomologyMul κ p B i 1
        (cohomologyProd κ p B i (fun k ↦ mapDeRhamCohomology f 1 (v k.castSucc)))
        (mapDeRhamCohomology f 1 (v (Fin.last i)))
    rw [mapDeRhamCohomology_cohomologyMul, ih (v ∘ Fin.castSucc)]
    rfl

end CohomologyProduct

/-! ### 4. Inverse Cartier homomorphism in degree 1 and all degrees -/

section InverseCartier

/-- Exact arithmetic identity `k * (p.choose k / p) = (p - 1).choose (k - 1)` for `0 < k < p`
with `p` prime. -/
private lemma mul_choose_div_prime_left (p : ℕ) (hp : p.Prime) {k : ℕ} (hk0 : 0 < k)
    (hkp : k < p) :
    k * (p.choose k / p) = (p - 1).choose (k - 1) := by
  have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
  have hmul : k * p.choose k = p * (p - 1).choose (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk0
    rw [hp1, hk1] at h
    linarith
  have hp0 : 0 < p := hp.pos
  have h1 : p * (k * (p.choose k / p)) = p * (p - 1).choose (k - 1) := by
    calc p * (k * (p.choose k / p))
        = k * (p * (p.choose k / p)) := by ring
      _ = k * p.choose k := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (p - 1).choose (k - 1) := hmul
  exact Nat.eq_of_mul_eq_mul_left hp0 h1

/-- Symmetric arithmetic identity `(p - k) * (p.choose k / p) = (p - 1).choose k` for `0 < k < p`
with `p` prime. -/
private lemma mul_choose_div_prime_right (p : ℕ) (hp : p.Prime) {k : ℕ} (hk0 : 0 < k)
    (hkp : k < p) :
    (p - k) * (p.choose k / p) = (p - 1).choose k := by
  have hsym : p.choose (p - k) = p.choose k := Nat.choose_symm (le_of_lt hkp)
  have h := mul_choose_div_prime_left p hp (k := p - k) (by omega) (by omega)
  rw [hsym] at h
  have hsub : (p - 1) - (p - k - 1) = k := by omega
  have hchoose : (p - 1).choose (p - k - 1) = (p - 1).choose k := by
    rw [← Nat.choose_symm (by omega : p - k - 1 ≤ p - 1), hsub]
  exact h.trans hchoose

variable (κ : Type u) [Field κ] (p : ℕ)

/-- The degree-`1` de Rham cocycle `b ^ (p - 1) • d b`. -/
def invCartierOneCocycle {B : Type u} [CommRing B] [Algebra κ B] (b : B) :
    ↥(deRhamCocycle κ B 1) :=
  ⟨⟨ExteriorAlgebra.ι B (b ^ (p - 1) • D κ B b),
    TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _⟩, by
    rw [mem_deRhamCocycle_iff, deRhamDiff_ι, extDeriv_smul_D, Derivation.leibniz_pow]
    have hsmul : ExteriorAlgebra.ι B ((p - 1) • b ^ (p - 1 - 1) • D κ B b) *
        ExteriorAlgebra.ι B (D κ B b) =
        ((p - 1 : ℕ) : B) • (b ^ (p - 1 - 1) •
          (ExteriorAlgebra.ι B (D κ B b) * ExteriorAlgebra.ι B (D κ B b))) := by
      rw [← Nat.cast_smul_eq_nsmul B, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc]
    rw [hsmul, ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]⟩

@[simp] lemma invCartierOneCocycle_coe {B : Type u} [CommRing B] [Algebra κ B] (b : B) :
    ((invCartierOneCocycle κ p b : ↥(deRhamCocycle κ B 1)) : ExteriorAlgebra B Ω[B⁄κ]) =
      ExteriorAlgebra.ι B (b ^ (p - 1) • D κ B b) := rfl

variable [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

/-- Explicit coboundary primitive witnessing additivity of `b ↦ [b ^ (p - 1) db]` in char `p`. -/
private def cartierAddPrimitive {B : Type u} [CommRing B] (a b : B) : B :=
  ∑ k ∈ Finset.Ioo 0 p, ((p.choose k / p : ℕ) : B) * a ^ k * b ^ (p - k)

omit [CharP κ p] [PerfectRing κ p] in
private lemma D_cartierAddPrimitive {B : Type u} [CommRing B] [Algebra κ B] (a b : B) :
    D κ B (cartierAddPrimitive p a b) =
      (a + b) ^ (p - 1) • D κ B (a + b) - a ^ (p - 1) • D κ B a -
        b ^ (p - 1) • D κ B b := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [cartierAddPrimitive, map_sum]
  have hterm : ∀ k ∈ Finset.Ioo 0 p,
      D κ B (((p.choose k / p : ℕ) : B) * a ^ k * b ^ (p - k)) =
        (((p - 1).choose (k - 1) : ℕ) : B) • (a ^ (k - 1) * b ^ (p - k)) • D κ B a +
        (((p - 1).choose k : ℕ) : B) • (a ^ k * b ^ (p - k - 1)) • D κ B b := by
    intro k hk
    rw [Finset.mem_Ioo] at hk
    have hnat : D κ B ((p.choose k / p : ℕ) : B) = 0 := by
      have h : ((p.choose k / p : ℕ) : B) = algebraMap κ B ((p.choose k / p : ℕ) : κ) := by
        simp
      rw [h, Derivation.map_algebraMap]
    rw [Derivation.leibniz, Derivation.leibniz, hnat, smul_zero, add_zero,
      Derivation.leibniz_pow, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B,
      ← Nat.cast_smul_eq_nsmul B]
    have hL : (k : B) * ((p.choose k / p : ℕ) : B) = (((p - 1).choose (k - 1) : ℕ) : B) := by
      rw [← Nat.cast_mul, mul_choose_div_prime_left p hp hk.1 hk.2]
    have hR : ((p - k : ℕ) : B) * ((p.choose k / p : ℕ) : B) =
        (((p - 1).choose k : ℕ) : B) := by
      rw [← Nat.cast_mul, mul_choose_div_prime_right p hp hk.1 hk.2]
    rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hc1 : ((p.choose k / p : ℕ) : B) * a ^ k * ((p - k : ℕ) : B) * b ^ (p - k - 1) =
        (((p - 1).choose k : ℕ) : B) * (a ^ k * b ^ (p - k - 1)) := by
      rw [← hR]; ring
    have hc2 : b ^ (p - k) * ((p.choose k / p : ℕ) : B) * (k : B) * a ^ (k - 1) =
        (((p - 1).choose (k - 1) : ℕ) : B) * (a ^ (k - 1) * b ^ (p - k)) := by
      rw [← hL]; ring
    rw [hc1, hc2, add_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsumA : ∑ k ∈ Finset.Ioo 0 p,
      (((p - 1).choose (k - 1) : ℕ) : B) • (a ^ (k - 1) * b ^ (p - k)) • D κ B a =
      ((a + b) ^ (p - 1) - a ^ (p - 1)) • D κ B a := by
    simp_rw [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have hshift : ∑ k ∈ Finset.Ioo 0 p,
        (((p - 1).choose (k - 1) : ℕ) : B) * (a ^ (k - 1) * b ^ (p - k)) =
        ∑ j ∈ Finset.range (p - 1),
          a ^ j * b ^ ((p - 1) - j) * (((p - 1).choose j : ℕ) : B) := by
      refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ioo] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel j 1⟩
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        have hexp : p - k = (p - 1) - (k - 1) := by omega
        rw [hexp]; ring
    rw [hshift]
    have hpow := add_pow a b (p - 1)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one] at hpow
    rw [hpow, add_sub_cancel_right]
  have hsumB : ∑ k ∈ Finset.Ioo 0 p,
      (((p - 1).choose k : ℕ) : B) • (a ^ k * b ^ (p - k - 1)) • D κ B b =
      ((a + b) ^ (p - 1) - b ^ (p - 1)) • D κ B b := by
    simp_rw [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have hpow := add_pow a b (p - 1)
    have hsplit : Finset.range (p - 1 + 1) = insert 0 (Finset.Ioo 0 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at hpow
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one] at hpow
    have hcongr : ∑ k ∈ Finset.Ioo 0 p,
        (((p - 1).choose k : ℕ) : B) * (a ^ k * b ^ (p - k - 1)) =
        ∑ k ∈ Finset.Ioo 0 p, a ^ k * b ^ (p - 1 - k) * (((p - 1).choose k : ℕ) : B) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hexp : p - k - 1 = p - 1 - k := by omega
      rw [hexp]; ring
    rw [hcongr, hpow, add_sub_cancel_left]
  rw [hsumA, hsumB, map_add, smul_add, sub_smul, sub_smul]
  abel

/-- The `κ`-derivation `FrobTwist κ p B → DeRhamCohomology κ B 1`,
sending `⟨b⟩` to `[b ^ (p - 1) db]`. -/
def invCartierOneDer (B : Type u) [CommRing B] [Algebra κ B] :
    Derivation κ (FrobTwist κ p B) (DeRhamCohomology κ B 1) where
  toFun x := deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p x.val)
  map_add' x y := by
    rw [FrobTwist.val_add, ← sub_eq_zero]
    have hsub : deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p (x.val + y.val)) -
        (deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p x.val) +
          deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p y.val)) =
        deRhamCohomologyMk κ B 1
          (invCartierOneCocycle κ p (x.val + y.val) - invCartierOneCocycle κ p x.val -
            invCartierOneCocycle κ p y.val) := by
      rw [map_sub, map_sub, sub_add_eq_sub_sub]
    rw [hsub, deRhamCohomologyMk_eq_zero_iff]
    refine ⟨⟨algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (cartierAddPrimitive p x.val y.val), by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem _⟩, ?_⟩
    apply Subtype.ext
    change deRhamDiff κ B (algebraMap B _ (cartierAddPrimitive p x.val y.val)) =
      ExteriorAlgebra.ι B ((x.val + y.val) ^ (p - 1) • D κ B (x.val + y.val)) -
        ExteriorAlgebra.ι B (x.val ^ (p - 1) • D κ B x.val) -
        ExteriorAlgebra.ι B (y.val ^ (p - 1) • D κ B y.val)
    rw [deRhamDiff_algebraMap, D_cartierAddPrimitive κ p x.val y.val, map_sub, map_sub]
  map_smul' c x := by
    have hp : p.Prime := Fact.out
    rw [FrobTwist.val_smul]
    change deRhamCohomologyMk κ B 1
        (invCartierOneCocycle κ p ((frobeniusEquiv κ p).symm c • x.val)) =
      c • deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p x.val)
    rw [← map_smul]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change ExteriorAlgebra.ι B (((frobeniusEquiv κ p).symm c • x.val) ^ (p - 1) •
        D κ B ((frobeniusEquiv κ p).symm c • x.val)) =
      c • ExteriorAlgebra.ι B (x.val ^ (p - 1) • D κ B x.val)
    have hc : ((frobeniusEquiv κ p).symm c) ^ p = c := (frobeniusEquiv κ p).apply_symm_apply c
    rw [← (ExteriorAlgebra.ι B).map_smul_of_tower c]
    congr 1
    rw [(D κ B).map_smul, smul_pow, Algebra.smul_def,
      ← algebraMap_smul B ((frobeniusEquiv κ p).symm c), smul_smul]
    have hcoef : algebraMap κ B (((frobeniusEquiv κ p).symm c) ^ (p - 1)) * x.val ^ (p - 1) *
        algebraMap κ B ((frobeniusEquiv κ p).symm c) = algebraMap κ B c * x.val ^ (p - 1) := by
      calc algebraMap κ B (((frobeniusEquiv κ p).symm c) ^ (p - 1)) * x.val ^ (p - 1) *
            algebraMap κ B ((frobeniusEquiv κ p).symm c)
          = (algebraMap κ B (((frobeniusEquiv κ p).symm c) ^ (p - 1)) *
              algebraMap κ B ((frobeniusEquiv κ p).symm c)) * x.val ^ (p - 1) := by ring
        _ = algebraMap κ B (((frobeniusEquiv κ p).symm c) ^ (p - 1) *
              (frobeniusEquiv κ p).symm c) * x.val ^ (p - 1) := by rw [← map_mul]
        _ = algebraMap κ B c * x.val ^ (p - 1) := by
            rw [← pow_succ, Nat.sub_add_cancel hp.pos, hc]
    rw [hcoef, mul_smul, algebraMap_smul]
  map_one_eq_zero' := by
    change deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p 1) = 0
    have h0 : invCartierOneCocycle κ p (1 : B) = 0 := Subtype.ext (Subtype.ext (by
      change ExteriorAlgebra.ι B ((1 : B) ^ (p - 1) • D κ B 1) = 0
      rw [Derivation.map_one_eq_zero, smul_zero, map_zero]))
    rw [h0, map_zero]
  leibniz' x y := by
    have hp : p.Prime := Fact.out
    change deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p (x.val * y.val)) =
      x • deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p y.val) +
        y • deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p x.val)
    rw [frobTwist_smul_deRhamCohomologyMk, frobTwist_smul_deRhamCohomologyMk, ← map_add]
    refine congrArg _ (Subtype.ext (Subtype.ext ?_))
    change ExteriorAlgebra.ι B ((x.val * y.val) ^ (p - 1) • D κ B (x.val * y.val)) =
      x.val ^ p • ExteriorAlgebra.ι B (y.val ^ (p - 1) • D κ B y.val) +
        y.val ^ p • ExteriorAlgebra.ι B (x.val ^ (p - 1) • D κ B x.val)
    rw [Derivation.leibniz, smul_add, map_add, ← (ExteriorAlgebra.ι B).map_smul,
      ← (ExteriorAlgebra.ι B).map_smul]
    have hpow (a : B) : a ^ (p - 1) * a = a ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    congr 1
    · rw [mul_pow, smul_smul, smul_smul]
      exact congrArg (ExteriorAlgebra.ι B) (congrArg (· • D κ B y.val)
        (by rw [← hpow x.val]; ring))
    · rw [mul_pow, smul_smul, smul_smul]
      exact congrArg (ExteriorAlgebra.ι B) (congrArg (· • D κ B x.val)
        (by rw [← hpow y.val]; ring))

/-- Degree-`1` inverse Cartier map `C⁻¹ : Ω[FrobTwist κ p B⁄κ] →ₗ H¹_dR(B / κ)`,
sending `d ⟨b⟩` to `[b ^ (p - 1) db]`. -/
def invCartierOne (B : Type u) [CommRing B] [Algebra κ B] :
    Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] DeRhamCohomology κ B 1 :=
  (invCartierOneDer κ p B).liftKaehlerDifferential

@[simp] lemma invCartierOne_D {B : Type u} [CommRing B] [Algebra κ B] (x : FrobTwist κ p B) :
    invCartierOne κ p B (D κ (FrobTwist κ p B) x) =
      deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p x.val) :=
  Derivation.liftKaehlerDifferential_comp_D (invCartierOneDer κ p B) x

/-- Naturality of the degree-`1` inverse Cartier map `invCartierOne`. -/
lemma invCartierOne_naturality {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (ω : Ω[FrobTwist κ p A⁄κ]) :
    mapDeRhamCohomology f 1 (invCartierOne κ p A ω) =
      invCartierOne κ p B (mapSemilinear (frobTwistMap κ p f) ω) := by
  obtain ⟨g, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p A) ω
  induction g using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  | single b a =>
    rw [Finsupp.linearCombination_single, map_smul, mapDeRhamCohomology_frobTwist_smul,
      invCartierOne_D, mapSemilinear_smul, mapSemilinear_D, map_smul, invCartierOne_D,
      mapDeRhamCohomology_mk]
    refine congrArg _ (congrArg _ (Subtype.ext (Subtype.ext ?_)))
    change mapExterior f (ExteriorAlgebra.ι A (b.val ^ (p - 1) • D κ A b.val)) =
      ExteriorAlgebra.ι B ((f b.val) ^ (p - 1) • D κ B (f b.val))
    rw [mapExterior_ι, mapSemilinear_smul, mapSemilinear_D, map_pow]

/-- The `FrobTwist κ p B`-linear inverse Cartier homomorphism in every degree `i`:
`C⁻¹ : ⋀^i Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] H^i_dR(B / κ)`. -/
def invCartier (B : Type u) [CommRing B] [Algebra κ B] (i : ℕ) :
    ↥(⋀[FrobTwist κ p B]^i Ω[FrobTwist κ p B⁄κ]) →ₗ[FrobTwist κ p B]
      DeRhamCohomology κ B i :=
  exteriorPower.alternatingMapLinearEquiv
    ((cohomologyProd κ p B i).compLinearMap (invCartierOne κ p B))

@[simp] lemma invCartier_ιMulti {B : Type u} [CommRing B] [Algebra κ B] {i : ℕ}
    (v : Fin i → Ω[FrobTwist κ p B⁄κ]) :
    invCartier κ p B i (exteriorPower.ιMulti (FrobTwist κ p B) i v) =
      cohomologyProd κ p B i (fun k ↦ invCartierOne κ p B (v k)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- In degree `0`, `invCartier` sends `x` to the cohomology class of `x.val ^ p`. -/
lemma invCartier_zero_algebraMap {B : Type u} [CommRing B] [Algebra κ B]
    (x : FrobTwist κ p B) :
    invCartier κ p B 0 ⟨algebraMap (FrobTwist κ p B) _ x, by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem x⟩ =
    deRhamCohomologyMk κ B 0 ⟨⟨algebraMap B _ (x.val ^ p), by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem _⟩, by
      rw [mem_deRhamCocycle_iff]
      exact deRhamDiff_pow_prime κ p x.val⟩ := by
  have hx : (⟨algebraMap (FrobTwist κ p B) _ x, by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem x⟩ :
        ↥(⋀[FrobTwist κ p B]^0 Ω[FrobTwist κ p B⁄κ])) =
      x • exteriorPower.ιMulti (FrobTwist κ p B) 0 Fin.elim0 := by
    apply Subtype.ext
    change algebraMap (FrobTwist κ p B) _ x = x • (1 : ExteriorAlgebra _ _)
    rw [Algebra.smul_def, mul_one]
  rw [hx, map_smul, invCartier_ιMulti]
  change x • cohomologyOne κ B = _
  rw [cohomologyOne, frobTwist_smul_deRhamCohomologyMk]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  change x.val ^ p • (1 : ExteriorAlgebra B Ω[B⁄κ]) = algebraMap B _ (x.val ^ p)
  rw [Algebra.smul_def, mul_one]

/-- In degree `1`, `invCartier` agrees with `invCartierOne`. -/
lemma invCartier_one_ι {B : Type u} [CommRing B] [Algebra κ B] (ω : Ω[FrobTwist κ p B⁄κ]) :
    invCartier κ p B 1 ⟨ExteriorAlgebra.ι (FrobTwist κ p B) ω,
      TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one ω⟩ = invCartierOne κ p B ω := by
  have h1 : (⟨ExteriorAlgebra.ι (FrobTwist κ p B) ω,
      TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one ω⟩ :
      ↥(⋀[FrobTwist κ p B]^1 Ω[FrobTwist κ p B⁄κ])) =
      exteriorPower.ιMulti (FrobTwist κ p B) 1 (fun _ ↦ ω) := by
    apply Subtype.ext
    simp [ExteriorAlgebra.ιMulti_apply]
  rw [h1, invCartier_ιMulti]
  change cohomologyMul κ p B 0 1 (cohomologyOne κ B) (invCartierOne κ p B ω) =
    invCartierOne κ p B ω
  obtain ⟨z, hz⟩ := deRhamCohomologyMk_surjective (R := κ) (S := B) 1 (invCartierOne κ p B ω)
  rw [← hz, cohomologyOne, cohomologyMul_mk]
  exact congrArg _ (Subtype.ext (Subtype.ext (one_mul z.1.1)))

/-- Explicit evaluation of `invCartier` on wedge products of Kähler differentials `d ⟨a k⟩`. -/
lemma invCartier_ιMulti_D {B : Type u} [CommRing B] [Algebra κ B] {i : ℕ}
    (a : Fin i → B) :
    ∃ hz : exteriorPower.ιMulti B i (fun k ↦ a k ^ (p - 1) • D κ B (a k)) ∈
        deRhamCocycle κ B i,
      invCartier κ p B i
        (exteriorPower.ιMulti (FrobTwist κ p B) i (fun k ↦ D κ (FrobTwist κ p B) ⟨a k⟩)) =
        deRhamCohomologyMk κ B i ⟨_, hz⟩ := by
  rw [invCartier_ιMulti]
  have hfn : (fun k ↦ invCartierOne κ p B (D κ (FrobTwist κ p B) ⟨a k⟩)) =
      fun k ↦ deRhamCohomologyMk κ B 1 (invCartierOneCocycle κ p (a k)) := by
    ext k; exact invCartierOne_D κ p ⟨a k⟩
  rw [hfn]
  obtain ⟨hz, heq⟩ := cohomologyProdFun_mk (κ := κ) (p := p) (B := B) i
    (fun k ↦ invCartierOneCocycle κ p (a k))
  have hprod : (List.ofFn fun k ↦ (invCartierOneCocycle κ p (a k)).1.1).prod =
      (exteriorPower.ιMulti B i (fun k ↦ a k ^ (p - 1) • D κ B (a k))).1 := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rw [mem_deRhamCocycle_iff, ← hprod]
    exact (mem_deRhamCocycle_iff).mp hz
  · change cohomologyProdFun κ p B i _ = _
    rw [heq]
    exact congrArg _ (Subtype.ext (Subtype.ext hprod))

/-- Functoriality (naturality) of the inverse Cartier homomorphism along any `κ`-algebra
homomorphism `f : A →ₐ[κ] B`. -/
theorem invCartier_naturality {A B : Type u} [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (f : A →ₐ[κ] B) (i : ℕ)
    (x : ↥(⋀[FrobTwist κ p A]^i Ω[FrobTwist κ p A⁄κ])) :
    mapDeRhamCohomology f i (invCartier κ p A i x) =
      invCartier κ p B i (mapExteriorGraded (frobTwistMap κ p f) i x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_
    (show x ∈ Submodule.span (FrobTwist κ p A) _ by rw [exteriorPower.ιMulti_span]; trivial)
  · rintro _ ⟨v, rfl⟩
    rw [mapExteriorGraded_ιMulti, invCartier_ιMulti, invCartier_ιMulti,
      mapDeRhamCohomology_cohomologyProd]
    exact congrArg (cohomologyProd κ p B i) (funext fun k ↦ invCartierOne_naturality κ p f (v k))
  · simp
  · intro u w _ _ ihu ihw
    simp [map_add, ihu, ihw]
  · intro a u _ ihu
    have hsmul : mapExteriorGraded (frobTwistMap κ p f) i (a • u) =
        frobTwistMap κ p f a • mapExteriorGraded (frobTwistMap κ p f) i u :=
      Subtype.ext (mapExterior_smul (frobTwistMap κ p f) a u.1)
    rw [map_smul, mapDeRhamCohomology_frobTwist_smul, hsmul, map_smul, ihu]

end InverseCartier

end AlgebraicGeometry.Cohomology.CartierMap

end
