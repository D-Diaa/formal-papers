/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DerivedCategory.TwistedWeight
public import PaperLib.AlgebraicGeometry.PicardFunctor.EllipticJacobian
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kummer Exact Sequence, Picard Torsion Identification, and Curve Tate Modules

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module develops the
Kummer comparison linking small étale cohomology of a smooth proper geometrically connected curve
$X / \overline{K}$ with the $p$-adic Tate module of its Jacobian $J(X) = \mathrm{Pic}^0(X)$:

1. **Kummer short exact sequence and trivial connecting map on smooth proper curves**:
   - `smallEtalePowHom_eq_nsmul_id`, `H_map_smallEtalePowHom_eq_nsmul`: the $m$-th power map
     on $\mathbb{G}_m$ acts by scalar multiplication by $m$ on all étale cohomology groups
     $H^q_{\text{ét}}(X, \mathbb{G}_m)$.
   - `globalSectionsRingEquivOfIsAlgClosed`, `surjective_pow_globalSectionsUnits_of_isAlgClosed`,
     `kummerDelta_eq_zero_of_smoothProperCurve`: for a smooth proper geometrically connected curve
     $X / L$ over an algebraically closed field $L$ with $(p : L) \ne 0$, the global functions
     $\Gamma(X, \mathcal{O}_X) \simeq L$ are $p^n$-divisible, forcing the Kummer boundary map
     $\delta_{p^n} : \Gamma(X, \mathcal{O}_X)^\times \to H^1_{\text{ét}}(X, \mu_{p^n})$ to vanish.
   - `kummerH1MuEquivGmTorsion`: exactness of the Kummer long exact cohomology sequence yields the
     canonical isomorphism $H^1_{\text{ét}}(X, \mu_{p^n}) \simeq_+ H^1_{\text{ét}}(X,
     \mathbb{G}_m)[p^n]$.
2. **Identification with $\mathrm{Pic}^0(X)[p^n]$ and level transition compatibility**:
   - `smallEtaleMuPowTransition`, `kummerH1MuTransition`: the $p$-th power sheaf transition
     $\mu_{p^{n+1}} \to \mu_{p^n}$ induces transition maps on $H^1_{\text{ét}}(X, \mu_{p^n})$
     intertwining with `TauCeti.tateModuleTransition` on $H^1_{\text{ét}}(X, \mathbb{G}_m)[p^n]$.
   - `picTorsionEquivPicZeroTorsion`, `kummerH1MuEquivPicZeroTorsion`,
     `kummerH1MuEquivRelativePicZeroTorsion`: torsion line bundles on a smooth proper geometrically
     connected curve automatically have degree $0$, yielding $H^1_{\text{ét}}(X, \mu_{p^n})
     \simeq_+ \mathrm{Pic}^0(X)[p^n]$ compatibly across all levels $n$.
3. **Inverse limit $H^1_{\text{ét}}(X, \mathbb{Z}_p(1)) \simeq_{\mathbb{Z}_p} T_p(J(X))$**:
   - `EtaleH1ZpTwist`: the inverse limit $\varprojlim_n H^1_{\text{ét}}(X, \mu_{p^n})$ equipped with
     its canonical $\mathbb{Z}_p$-module structure via `PadicInt.toZModPow`.
   - `kummerZpTwistEquivGmTateModule`, `kummerZpTwistEquivPicZeroTateModule`,
     `kummerZpTwistEquivJacobianTateModule`: canonical $\mathbb{Z}_p$-linear isomorphisms
     $H^1_{\text{ét}}(X, \mathbb{Z}_p(1)) \simeq_{\mathbb{Z}_p} T_p(\mathrm{Pic}^0(X))
     \simeq_{\mathbb{Z}_p} T_p(J(X))$, with group/Galois equivariance.
4. **Contravariant/covariant compatibility with finite morphisms, correspondences, and elliptic
   curves**:
   - `smallEtaleMuCohomologyMap`, `etaleH1ZpTwistPullback`,
     `kummerZpTwistEquivGmTateModule_pullback`, `kummerZpTwistEquivJacobianTateModule_pullback`:
     natural contravariant pullback compatibility for arbitrary morphisms $f : X \to Y$.
   - `CurveCorrespondenceTate`, `kummerZpTwistEquiv_pushforward_comm`,
     `kummerZpTwistEquiv_correspondence_comm`, `etalePushforward_comp_pullback_eq_degree`:
     covariant Albanese/norm pushforward and curve-correspondence compatibility with the degree-$d$
     projection formula $\pi_{1,*} \circ \pi_1^* = d \cdot \mathrm{id}$.
   - `ellipticPicZeroTateEquiv`, `ellipticPicZeroTate_free_and_finrank`: concrete identification
     $T_p(\mathrm{Pic}^0(E_L)) \simeq_{\mathbb{Z}_p} T_p(E(L))$ of free rank $2$ for any elliptic
     curve $E$ over an algebraically closed field $L$ with $(p : L) \ne 0$.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TauCeti
open TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison

universe u

private theorem hasExt_smallEtale (S : Scheme.{u}) :
    HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance

attribute [local instance 2000] hasExt_smallEtale

/-- Bundled `AddCommGrpCat` object for `H¹(X_ét, μ_{p^n})` so inverse-limit and `TateModule`
constructions carry its bundled `.str` instance without unfolding `sheafIsAbelian`. -/
@[expose] def etaleH1MuObj (p : ℕ) (X : Scheme.{u}) (n : ℕ) : AddCommGrpCat.{u} :=
  (Sheaf.functorH X.smallEtaleTopology 1).obj (X.smallEtaleMu (p ^ n))

/-- Bundled `AddCommGrpCat` object for `H¹(X_ét, 𝔾_m)` so `TateModule` and torsion subgroups carry
its bundled `.str` instance without unfolding `sheafIsAbelian`. -/
@[expose] def etaleH1GmObj (X : Scheme.{u}) : AddCommGrpCat.{u} :=
  (Sheaf.functorH X.smallEtaleTopology 1).obj X.smallEtaleGm

/-- Underlying abelian group of `H¹(X_ét, μ_{p^n})` via `etaleH1MuObj`. -/
abbrev EtaleH1Mu (p : ℕ) (X : Scheme.{u}) (n : ℕ) : Type u :=
  etaleH1MuObj p X n

/-- Underlying abelian group of `H¹(X_ét, 𝔾_m)` via `etaleH1GmObj`. -/
abbrev EtaleH1Gm (X : Scheme.{u}) : Type u :=
  etaleH1GmObj X

/-- Polymorphic helper: builds `A ≃+ B[p^n]` from an injective homomorphism `f : A →+ B` whose
range equals `AddSubgroup.torsionBy B (p ^ n)`. -/
def equivTorsionByOfInjRange {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (p n : ℕ) (hinj : Function.Injective f)
    (hrng : ∀ y : B, (∃ x : A, f x = y) ↔ y ∈ AddSubgroup.torsionBy B ((p ^ n : ℕ) : ℤ)) :
    A ≃+ TateModuleLevel p B n :=
  let φ : A →+ TateModuleLevel p B n :=
    { toFun := fun x ↦ ⟨f x, (hrng _).mp ⟨x, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x y) }
  AddEquiv.ofBijective φ
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hrng y).mpr hy; ⟨x, Subtype.ext hx⟩⟩

/-- Polymorphic helper: lifts an additive equivalence `A ≃+ B` to `p ^ n`-torsion levels. -/
def tateModuleLevelEquivOfAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) (e : A ≃+ B) :
    TateModuleLevel p A n ≃+ TateModuleLevel p B n :=
  AddEquiv.ofBijective (TateModule.levelMap (p := p) e.toAddMonoidHom n)
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (by
      simpa only [TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom] using
        congrArg Subtype.val h)),
     fun y ↦ ⟨TateModule.levelMap (p := p) e.symm.toAddMonoidHom n y,
       Subtype.ext (by
         simp only [TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom,
           AddEquiv.apply_symm_apply])⟩⟩

/-- Value of `tateModuleLevelEquivOfAddEquiv` on underlying elements. -/
@[simp]
private theorem coe_tateModuleLevelEquivOfAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) (e : A ≃+ B) (x : TateModuleLevel p A n) :
    (tateModuleLevelEquivOfAddEquiv p n e x : B) = e x.1 := by
  change (TateModule.levelMap (p := p) e.toAddMonoidHom n x : B) = e x.1
  rw [TateModule.levelMap_apply]
  rfl

/-- Polymorphic inverse-limit subgroup of a sequential system `trans : H (n + 1) →+ H n`. -/
@[expose] def zpInvLimitSubgroup (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (trans : ∀ n : ℕ, H (n + 1) →+ H n) : AddSubgroup (∀ n : ℕ, H n) where
  carrier := {x | ∀ n : ℕ, trans n (x (n + 1)) = x n}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy n := by
    change trans n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' {x} hx n := by
    change trans n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

/-- Polymorphic level-`n` projection from `zpInvLimitSubgroup H trans`. -/
def zpInvLimitProj (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (trans : ∀ n : ℕ, H (n + 1) →+ H n) (n : ℕ) :
    zpInvLimitSubgroup H trans →+ H n where
  toFun x := x.1 n
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Polymorphic constructor for `zpInvLimitSubgroup H trans`. -/
def zpInvLimitMk (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    {trans : ∀ n : ℕ, H (n + 1) →+ H n}
    (x : ∀ n : ℕ, H n) (hx : ∀ n : ℕ, trans n (x (n + 1)) = x n) :
    zpInvLimitSubgroup H trans :=
  ⟨x, hx⟩

/-- Polymorphic universal lift into `zpInvLimitSubgroup H trans`. -/
def zpInvLimitLift (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    {trans : ∀ n : ℕ, H (n + 1) →+ H n} {B : Type*} [AddCommGroup B]
    (f : ∀ n : ℕ, B →+ H n) (hf : ∀ n : ℕ, (trans n).comp (f (n + 1)) = f n) :
    B →+ zpInvLimitSubgroup H trans where
  toFun b := ⟨fun n ↦ f n b, fun n ↦ DFunLike.congr_fun (hf n) b⟩
  map_zero' := Subtype.ext <| funext fun n ↦ map_zero (f n)
  map_add' b₁ b₂ := Subtype.ext <| funext fun n ↦ map_add (f n) b₁ b₂

/-- Polymorphic extensionality for `zpInvLimitSubgroup H trans`. -/
theorem zpInvLimitExt (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    {trans : ∀ n : ℕ, H (n + 1) →+ H n} {x y : zpInvLimitSubgroup H trans}
    (h : ∀ n : ℕ, zpInvLimitProj H trans n x = zpInvLimitProj H trans n y) : x = y :=
  Subtype.ext (funext h)

/-- Polymorphic `p`-th power homomorphism on additive roots of unity. -/
def rootsOfUnityPowHom (R : Type u) [CommRing R] (p n : ℕ) :
    Additive (rootsOfUnity (p ^ (n + 1)) R) →+ Additive (rootsOfUnity (p ^ n) R) where
  toFun u := Additive.ofMul ⟨(u.toMul : Rˣ) ^ p, by
    rw [mem_rootsOfUnity, ← pow_mul, mul_comm, ← pow_succ]
    exact (mem_rootsOfUnity (p ^ (n + 1)) _).mp u.toMul.2⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact one_pow p
  map_add' u v := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact mul_pow _ _ p

private lemma nsmul_rootsOfUnity_eq_zero (R : Type u) [CommRing R] (m : ℕ)
    (a : Additive (rootsOfUnity m R)) : m • a = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  simpa [toMul_nsmul] using (mem_rootsOfUnity m _).mp a.toMul.2

private lemma tateModuleLevel_coe_zmod_smul {p n : ℕ} {A : Type*} [AddCommGroup A] [Fact p.Prime]
    (c : ZMod (p ^ n)) (y : TateModuleLevel p A n) :
    ((c • y : TateModuleLevel p A n) : A) = c.val • (y : A) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]

private lemma zpInvLimit_nsmul_eq_of_modeq {p n a b : ℕ} {A : Type*} [AddCommGroup A]
    (hkill : ∀ x : A, (p ^ n) • x = 0)
    (h : (a : ZMod (p ^ n)) = (b : ZMod (p ^ n))) (x : A) :
    a • x = b • x := by
  have hdvd : ((p ^ n : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have h0 : ((a - b : ℤ) : ZMod (p ^ n)) = 0 := by
      push_cast
      exact sub_eq_zero.mpr h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  rcases hdvd with ⟨k, hk⟩
  have ha : (a : ℤ) = (b : ℤ) + ((p ^ n : ℕ) : ℤ) * k := by linarith
  have hk' : ((p ^ n : ℕ) : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact hkill x
  rw [← natCast_zsmul, ← natCast_zsmul, ha, add_zsmul, mul_comm, mul_zsmul, hk', zsmul_zero,
    add_zero]

/-- Canonical `ℤ_[p]`-scalar multiplication on a `p^n`-torsion sequential inverse limit. -/
@[expose, instance_reducible]
def zpInvLimitSMul {p : ℕ} [Fact p.Prime] (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (trans : ∀ n : ℕ, H (n + 1) →+ H n) (hkill : ∀ n (x : H n), (p ^ n) • x = 0) :
    SMul ℤ_[p] (zpInvLimitSubgroup H trans) where
  smul r x := ⟨fun n ↦ (PadicInt.toZModPow n r).val • x.1 n, fun n ↦ by
    rw [map_nsmul, x.2 n]
    refine zpInvLimit_nsmul_eq_of_modeq (hkill n) ?_ (x.1 n)
    have hcast :
        (((PadicInt.toZModPow (n + 1) r).val : ℕ) : ZMod (p ^ n)) =
          ZMod.cast (PadicInt.toZModPow (n + 1) r) := by
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)))
        (ZMod.natCast_zmod_val (PadicInt.toZModPow (n + 1) r))
      simpa only [map_natCast, ZMod.castHom_apply] using h1
    rw [hcast, PadicInt.cast_toZModPow n (n + 1) n.le_succ r, ZMod.natCast_zmod_val]⟩

/-- Canonical `ℤ_[p]`-module structure on a `p^n`-torsion sequential inverse limit. -/
@[expose, instance_reducible]
def zpInvLimitModule {p : ℕ} [Fact p.Prime] (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (trans : ∀ n : ℕ, H (n + 1) →+ H n) (hkill : ∀ n (x : H n), (p ^ n) • x = 0) :
    let _ : SMul ℤ_[p] (zpInvLimitSubgroup H trans) := zpInvLimitSMul (p := p) H trans hkill
    Module ℤ_[p] (zpInvLimitSubgroup H trans) :=
  let _ : SMul ℤ_[p] (zpInvLimitSubgroup H trans) := zpInvLimitSMul (p := p) H trans hkill
  { one_smul x := Subtype.ext <| funext fun n ↦ by
      change (PadicInt.toZModPow n 1).val • x.1 n = x.1 n
      rw [map_one]
      refine (zpInvLimit_nsmul_eq_of_modeq (hkill n) ?_ (x.1 n)).trans (one_nsmul _)
      rw [ZMod.natCast_zmod_val, Nat.cast_one]
    mul_smul r s x := Subtype.ext <| funext fun n ↦ by
      change (PadicInt.toZModPow n (r * s)).val • x.1 n =
        (PadicInt.toZModPow n r).val • ((PadicInt.toZModPow n s).val • x.1 n)
      rw [← mul_nsmul', map_mul]
      refine zpInvLimit_nsmul_eq_of_modeq (hkill n) ?_ (x.1 n)
      rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    smul_zero r := Subtype.ext <| funext fun n ↦ smul_zero _
    smul_add r x y := Subtype.ext <| funext fun n ↦ smul_add _ _ _
    add_smul r s x := Subtype.ext <| funext fun n ↦ by
      change (PadicInt.toZModPow n (r + s)).val • x.1 n =
        (PadicInt.toZModPow n r).val • x.1 n + (PadicInt.toZModPow n s).val • x.1 n
      rw [← add_nsmul, map_add]
      refine zpInvLimit_nsmul_eq_of_modeq (hkill n) ?_ (x.1 n)
      rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    zero_smul x := Subtype.ext <| funext fun n ↦ by
      change (PadicInt.toZModPow n 0).val • x.1 n = 0
      rw [map_zero, ZMod.val_zero, zero_nsmul] }

/-- Canonical `ℤ_[p]`-linear equivalence between a sequential inverse limit and `TateModule p A`.
-/
def zpInvLimitEquivTateModule {p : ℕ} [Fact p.Prime] (H : ℕ → Type*)
    [∀ n, AddCommGroup (H n)] (trans : ∀ n : ℕ, H (n + 1) →+ H n)
    (hkill : ∀ n (x : H n), (p ^ n) • x = 0)
    {A : Type*} [AddCommGroup A]
    (e : ∀ n : ℕ, H n ≃+ TateModuleLevel p A n)
    (htrans : ∀ (n : ℕ) (x : H (n + 1)),
      e n (trans n x) = tateModuleTransition p A n (e (n + 1) x)) :
    let _ : SMul ℤ_[p] (zpInvLimitSubgroup H trans) := zpInvLimitSMul (p := p) H trans hkill
    let _ : Module ℤ_[p] (zpInvLimitSubgroup H trans) :=
      zpInvLimitModule (p := p) H trans hkill
    zpInvLimitSubgroup H trans ≃ₗ[ℤ_[p]] TateModule p A :=
  let _ : SMul ℤ_[p] (zpInvLimitSubgroup H trans) := zpInvLimitSMul (p := p) H trans hkill
  let _ : Module ℤ_[p] (zpInvLimitSubgroup H trans) :=
    zpInvLimitModule (p := p) H trans hkill
  let toAdd : zpInvLimitSubgroup H trans →+ TateModule p A :=
    TateModule.lift (fun n ↦ (e n).toAddMonoidHom.comp (zpInvLimitProj H trans n)) fun n ↦
      AddMonoidHom.ext fun x ↦ (htrans n (x.1 (n + 1))).symm.trans (congrArg (e n) (x.2 n))
  let invAdd : TateModule p A →+ zpInvLimitSubgroup H trans :=
    { toFun y := ⟨fun n ↦ (e n).symm (TateModule.proj n y), fun n ↦ by
        apply (e n).injective
        rw [htrans, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, TateModule.proj_succ]⟩
      map_zero' := Subtype.ext <| funext fun n ↦ by
        change (e n).symm (TateModule.proj n 0) = 0
        rw [map_zero, map_zero]
      map_add' y₁ y₂ := Subtype.ext <| funext fun n ↦ by
        change (e n).symm (TateModule.proj n (y₁ + y₂)) =
          (e n).symm (TateModule.proj n y₁) + (e n).symm (TateModule.proj n y₂)
        rw [map_add, map_add] }
  { toFun := toAdd
    invFun := invAdd
    map_add' := toAdd.map_add
    map_smul' r x := by
      apply TateModule.ext
      intro n
      apply Subtype.ext
      have h1 : TateModule.proj n (toAdd (r • x)) =
          e n ((PadicInt.toZModPow n r).val • x.1 n) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) (r • x)
      have h2 : TateModule.proj n (toAdd x) = e n (x.1 n) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) x
      rw [RingHom.id_apply, h1, TateModule.proj_smul, h2, tateModuleLevel_coe_zmod_smul,
        map_nsmul, AddSubgroup.coe_nsmul]
    left_inv x := Subtype.ext <| funext fun n ↦ by
      have h1 : TateModule.proj n (toAdd x) = e n (x.1 n) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) x
      change (e n).symm (TateModule.proj n (toAdd x)) = x.1 n
      rw [h1]
      exact (e n).symm_apply_apply (x.1 n)
    right_inv y := TateModule.ext fun n ↦ by
      have h1 : TateModule.proj n (toAdd (invAdd y)) = e n ((invAdd y).1 n) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) (invAdd y)
      rw [h1]
      exact (e n).apply_symm_apply (TateModule.proj n y) }

/-- Level-`n` projection formula for `zpInvLimitEquivTateModule`. -/
@[simp]
theorem proj_zpInvLimitEquivTateModule {p : ℕ} [Fact p.Prime] (H : ℕ → Type*)
    [∀ n, AddCommGroup (H n)] (trans : ∀ n : ℕ, H (n + 1) →+ H n)
    (hkill : ∀ n (x : H n), (p ^ n) • x = 0)
    {A : Type*} [AddCommGroup A]
    (e : ∀ n : ℕ, H n ≃+ TateModuleLevel p A n)
    (htrans : ∀ (n : ℕ) (x : H (n + 1)),
      e n (trans n x) = tateModuleTransition p A n (e (n + 1) x))
    (x : zpInvLimitSubgroup H trans) (n : ℕ) :
    TateModule.proj n (zpInvLimitEquivTateModule H trans hkill e htrans x) =
      e n (zpInvLimitProj H trans n x) :=
  DFunLike.congr_fun (TateModule.proj_lift _ _ n) x

/-- Induced `ℤ_[p]`-linear map between sequential inverse limits from compatible level homs. -/
def zpInvLimitMapLinear {p : ℕ} [Fact p.Prime] (H₁ H₂ : ℕ → Type*)
    [∀ n, AddCommGroup (H₁ n)] [∀ n, AddCommGroup (H₂ n)]
    {trans₁ : ∀ n : ℕ, H₁ (n + 1) →+ H₁ n} {trans₂ : ∀ n : ℕ, H₂ (n + 1) →+ H₂ n}
    (hkill₁ : ∀ n (x : H₁ n), (p ^ n) • x = 0) (hkill₂ : ∀ n (x : H₂ n), (p ^ n) • x = 0)
    (f : ∀ n : ℕ, H₁ n →+ H₂ n)
    (hf : ∀ (n : ℕ) (x : H₁ (n + 1)), trans₂ n (f (n + 1) x) = f n (trans₁ n x)) :
    let _ : SMul ℤ_[p] (zpInvLimitSubgroup H₁ trans₁) := zpInvLimitSMul (p := p) H₁ trans₁ hkill₁
    let _ : Module ℤ_[p] (zpInvLimitSubgroup H₁ trans₁) :=
      zpInvLimitModule (p := p) H₁ trans₁ hkill₁
    let _ : SMul ℤ_[p] (zpInvLimitSubgroup H₂ trans₂) := zpInvLimitSMul (p := p) H₂ trans₂ hkill₂
    let _ : Module ℤ_[p] (zpInvLimitSubgroup H₂ trans₂) :=
      zpInvLimitModule (p := p) H₂ trans₂ hkill₂
    zpInvLimitSubgroup H₁ trans₁ →ₗ[ℤ_[p]] zpInvLimitSubgroup H₂ trans₂ :=
  let _ : SMul ℤ_[p] (zpInvLimitSubgroup H₁ trans₁) := zpInvLimitSMul (p := p) H₁ trans₁ hkill₁
  let _ : Module ℤ_[p] (zpInvLimitSubgroup H₁ trans₁) :=
    zpInvLimitModule (p := p) H₁ trans₁ hkill₁
  let _ : SMul ℤ_[p] (zpInvLimitSubgroup H₂ trans₂) := zpInvLimitSMul (p := p) H₂ trans₂ hkill₂
  let _ : Module ℤ_[p] (zpInvLimitSubgroup H₂ trans₂) :=
    zpInvLimitModule (p := p) H₂ trans₂ hkill₂
  { toFun y := ⟨fun n ↦ f n (y.1 n), fun n ↦ (hf n (y.1 (n + 1))).trans (congrArg (f n) (y.2 n))⟩
    map_add' y₁ y₂ := Subtype.ext <| funext fun n ↦ map_add (f n) (y₁.1 n) (y₂.1 n)
    map_smul' _ y := Subtype.ext <| funext fun n ↦ map_nsmul (f n) _ (y.1 n) }

private theorem zpInvLimitEquivTateModule_mapLinear {p : ℕ} [Fact p.Prime] (H₁ H₂ : ℕ → Type*)
    [∀ n, AddCommGroup (H₁ n)] [∀ n, AddCommGroup (H₂ n)]
    {trans₁ : ∀ n : ℕ, H₁ (n + 1) →+ H₁ n} {trans₂ : ∀ n : ℕ, H₂ (n + 1) →+ H₂ n}
    (hkill₁ : ∀ n (x : H₁ n), (p ^ n) • x = 0) (hkill₂ : ∀ n (x : H₂ n), (p ^ n) • x = 0)
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (e₁ : ∀ n : ℕ, H₁ n ≃+ TateModuleLevel p A₁ n)
    (e₂ : ∀ n : ℕ, H₂ n ≃+ TateModuleLevel p A₂ n)
    (ht₁ : ∀ n x, e₁ n (trans₁ n x) = tateModuleTransition p A₁ n (e₁ (n + 1) x))
    (ht₂ : ∀ n x, e₂ n (trans₂ n x) = tateModuleTransition p A₂ n (e₂ (n + 1) x))
    (f : ∀ n : ℕ, H₁ n →+ H₂ n)
    (hf : ∀ n x, trans₂ n (f (n + 1) x) = f n (trans₁ n x))
    (g : A₁ →+ A₂)
    (hfg : ∀ (n : ℕ) (x : H₁ n), (e₂ n (f n x) : A₂) = g (e₁ n x : A₁))
    (y : zpInvLimitSubgroup H₁ trans₁) :
    zpInvLimitEquivTateModule H₂ trans₂ hkill₂ e₂ ht₂
        (zpInvLimitMapLinear H₁ H₂ hkill₁ hkill₂ f hf y) =
      TateModule.mapLinearMap (p := p) g
        (zpInvLimitEquivTateModule H₁ trans₁ hkill₁ e₁ ht₁ y) := by
  apply TateModule.ext
  intro n
  apply Subtype.ext
  rw [proj_zpInvLimitEquivTateModule, TateModule.mapLinearMap_apply, TateModule.proj_map,
    TateModule.levelMap_apply, proj_zpInvLimitEquivTateModule]
  exact hfg n (y.1 n)

/-! ### 1. Kummer Short Exact Sequence and Trivial Connecting Map on Smooth Proper Curves -/

section KummerSequenceCurves

/-- On any scheme `X`, the `m`-th power morphism `X.smallEtalePowHom m : 𝔾_m ⟶ 𝔾_m` equals
`m • 𝟙 X.smallEtaleGm` in `Sheaf X.smallEtaleTopology AddCommGrpCat.{u}`. -/
theorem smallEtalePowHom_eq_nsmul_id (X : Scheme.{u}) (m : ℕ) :
    X.smallEtalePowHom m = m • 𝟙 X.smallEtaleGm := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext a
  induction m with
  | zero =>
    rw [zero_nsmul]
    change (X.smallEtalePowHom 0).hom.app U a = 0
    rw [X.smallEtalePowHom_app_apply 0 U.unop a, pow_zero]
    rfl
  | succ k ih =>
    rw [succ_nsmul]
    change (X.smallEtalePowHom (k + 1)).hom.app U a =
      ((k • 𝟙 X.smallEtaleGm).hom.app U a) + a
    rw [← ih, X.smallEtalePowHom_app_apply (k + 1) U.unop a,
      X.smallEtalePowHom_app_apply k U.unop a, pow_succ]
    rfl

/-- On any scheme `X`, `X.smallEtalePowHom m` induces multiplication by `m` on étale cohomology
`H^q(X_ét, 𝔾_m)` in every degree `q : ℕ`. -/
theorem H_map_smallEtalePowHom_eq_nsmul (X : Scheme.{u}) (m q : ℕ) (x : X.smallEtaleGm.H q) :
    Sheaf.H.map (X.smallEtalePowHom m) q x = m • x := by
  rw [smallEtalePowHom_eq_nsmul_id]
  induction m with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact congrArg (fun f : X.smallEtaleGm.H q →+ X.smallEtaleGm.H q ↦ f x)
      ((Sheaf.functorH X.smallEtaleTopology q).map_zero X.smallEtaleGm X.smallEtaleGm |>
        congrArg AddCommGrpCat.Hom.hom)
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, Sheaf.H.map_add_apply, ih, Sheaf.H.map_id_apply]

/-- For any scheme `X` over a field `L` in which `(p : L) ≠ 0`, every prime power `p ^ n` is a
unit in `Γ(X, ⊤)`. -/
theorem isUnit_primePow_globalSections_of_field {L : Type u} [Field L] (X : Scheme.{u})
    [X.Over (Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ) :
    IsUnit ((p ^ n : ℕ) : Γ(X, ⊤)) := by
  have hL : IsUnit ((p ^ n : ℕ) : L) := by
    rw [Nat.cast_pow]
    exact (IsUnit.mk0 (p : L) hp).pow n
  have hmap := hL.map ((Scheme.ΓSpecIso (.of L)).inv ≫ (X ↘ Spec (.of L)).appTop).hom
  simpa [map_natCast] using hmap

/-- The Kummer short exact sequence `0 ⟶ μ_{p^n} ⟶ 𝔾_m ⟶ 𝔾_m ⟶ 0` on the small étale site
of a scheme `X` over a field `L` with `(p : L) ≠ 0`. -/
theorem shortExact_curveKummer {L : Type u} [Field L] (X : Scheme.{u})
    [X.Over (Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ) :
    (X.smallEtaleKummerShortComplex (p ^ n)).ShortExact :=
  X.shortExact_smallEtaleKummerShortComplex (p ^ n) (isUnit_primePow_globalSections_of_field X hp n)

/-- Over an algebraically closed field `L`, the global functions `Γ(X, ⊤)` of a smooth proper
geometrically connected curve `X / L` identify canonically with `L`. -/
def globalSectionsRingEquivOfIsAlgClosed {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] :
    L ≃+* Γ(X, ⊤) := by
  have : AlgebraicGeometry.IsIntegral X := isIntegral_of_smoothCurve L X
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of L))
  have hbij : Function.Bijective ((Scheme.ΓSpecIso (.of L)).inv ≫ (X ↘ Spec (.of L)).appTop).hom :=
    (Scheme.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace X L).comp
      (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.symm.bijective
  exact RingEquiv.ofBijective _ hbij

/-- Over an algebraically closed field `L`, every global unit of a smooth proper geometrically
connected curve `X / L` admits an `m`-th root in `Γ(X, ⊤)ˣ` for every `m ≥ 1`. -/
theorem surjective_pow_globalSectionsUnits_of_isAlgClosed {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {m : ℕ} (hm : 1 ≤ m) (u : Γ(X, ⊤)ˣ) :
    ∃ v : Γ(X, ⊤)ˣ, v ^ m = u := by
  let e : L ≃+* Γ(X, ⊤) := globalSectionsRingEquivOfIsAlgClosed X
  have : Nontrivial Γ(X, ⊤) := e.injective.nontrivial
  let a : L := e.symm (u : Γ(X, ⊤))
  have ha_ne : a ≠ 0 := by
    intro h0
    have hu0 : (u : Γ(X, ⊤)) = 0 := by
      simpa [a] using congrArg e h0
    exact u.ne_zero hu0
  have hdeg : (Polynomial.X ^ m - Polynomial.C a : Polynomial L).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < m) a]
    exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Polynomial.X ^ m - Polynomial.C a) hdeg
  have hbm : b ^ m = a := by
    have h0 : b ^ m - a = 0 := by simpa [Polynomial.IsRoot] using hb
    exact sub_eq_zero.mp h0
  have hb_ne : b ≠ 0 := by
    intro hb0
    have : a = 0 := by
      rw [← hbm, hb0, zero_pow (by omega : m ≠ 0)]
    exact ha_ne this
  let v : Γ(X, ⊤)ˣ := Units.map e.toMonoidHom (Units.mk0 b hb_ne)
  refine ⟨v, Units.ext ?_⟩
  change (e b) ^ m = (u : Γ(X, ⊤))
  rw [← map_pow, hbm]
  exact e.apply_symm_apply (u : Γ(X, ⊤))

/-- **Vanishing of the Kummer connecting homomorphism on smooth proper geometric curves**:
for any smooth proper geometrically connected curve `X / L` over an algebraically closed field `L`
with `(p : L) ≠ 0`, `X.kummerDelta (p ^ n) hpn = 0`. -/
theorem kummerDelta_eq_zero_of_smoothProperCurve {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ)
    (u : Additive Γ(X, ⊤)ˣ) :
    X.kummerDelta (p ^ n) (isUnit_primePow_globalSections_of_field X hp n) u = 0 := by
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, Nat.cast_zero] at hp
    exact hp rfl
  rw [X.kummerDelta_eq_zero_iff]
  exact surjective_pow_globalSectionsUnits_of_isAlgClosed (L := L) X
    (Nat.one_le_pow n p hp_pos) u.toMul

/-- **Injectivity of `H¹(X_ét, μ_{p^n}) → H¹(X_ét, 𝔾_m)`** on any smooth proper geometrically
connected curve `X / L` over an algebraically closed field `L` with `(p : L) ≠ 0`. -/
theorem injective_H1_smallEtaleMuToGm_of_smoothProperCurve {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ) :
    Function.Injective (Sheaf.H.map (X.smallEtaleMuToGm (p ^ n)) 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hS := shortExact_curveKummer X hp n
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ hS x hx rfl
  have hδ0 : Sheaf.H.δ hS 0 1 rfl y = 0 := by
    let y' : X.smallEtaleGm.H 0 := y
    have h0 := kummerDelta_eq_zero_of_smoothProperCurve X hp n (X.smallEtaleGmH0AddEquiv y')
    rw [Scheme.kummerDelta_apply, X.smallEtaleGmH0AddEquiv.symm_apply_apply] at h0
    exact h0
  exact hy.symm.trans hδ0

/-- **Exact torsion image of `H¹(X_ét, μ_{p^n}) → H¹(X_ét, 𝔾_m)`**: an element of
`H¹(X_ét, 𝔾_m)` lies in the image of `H¹(X_ét, μ_{p^n})` if and only if it is killed by `p ^ n`. -/
theorem mem_range_H1_smallEtaleMuToGm_iff {L : Type u} [Field L] (X : Scheme.{u})
    [X.Over (Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ) (y : X.smallEtaleGm.H 1) :
    (∃ x : (X.smallEtaleMu (p ^ n)).H 1, Sheaf.H.map (X.smallEtaleMuToGm (p ^ n)) 1 x = y) ↔
      y ∈ AddSubgroup.torsionBy (X.smallEtaleGm.H 1) ((p ^ n : ℕ) : ℤ) := by
  have hS := shortExact_curveKummer X hp n
  rw [AddSubgroup.torsionBy.nsmul_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← H_map_smallEtalePowHom_eq_nsmul X (p ^ n) 1, ← Sheaf.H.map_comp_apply,
      X.smallEtaleMuToGm_comp_powHom]
    exact congrArg (fun f : (X.smallEtaleMu (p ^ n)).H 1 →+ X.smallEtaleGm.H 1 ↦ f x)
      ((Sheaf.functorH X.smallEtaleTopology 1).map_zero _ _ |> congrArg AddCommGrpCat.Hom.hom)
  · intro hy
    have hy' : Sheaf.H.map (X.smallEtalePowHom (p ^ n)) 1 y = 0 := by
      rw [H_map_smallEtalePowHom_eq_nsmul]
      exact hy
    exact Sheaf.H.longSequence_exact₂ hS y hy'

/-- **Canonical Kummer torsion isomorphism `H¹(X_ét, μ_{p^n}) ≃+ H¹(X_ét, 𝔾_m)[p^n]`** for any
smooth proper geometrically connected curve `X / L` over an algebraically closed field `L` with
`(p : L) ≠ 0`. -/
def kummerH1MuEquivGmTorsion {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ) :
    EtaleH1Mu p X n ≃+ TateModuleLevel p (EtaleH1Gm X) n :=
  equivTorsionByOfInjRange
    ((Sheaf.functorH X.smallEtaleTopology 1).map (X.smallEtaleMuToGm (p ^ n)) :
      etaleH1MuObj p X n ⟶ etaleH1GmObj X).hom p n
    (injective_H1_smallEtaleMuToGm_of_smoothProperCurve X hp n)
    (mem_range_H1_smallEtaleMuToGm_iff X hp n)

/-- Underlying value of `kummerH1MuEquivGmTorsion X hp n x` in `H¹(X_ét, 𝔾_m)`. -/
@[simp]
theorem coe_kummerH1MuEquivGmTorsion_apply {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ)
    (x : EtaleH1Mu p X n) :
    (kummerH1MuEquivGmTorsion X hp n x : EtaleH1Gm X) =
      Sheaf.H.map (X.smallEtaleMuToGm (p ^ n)) 1 x := by rfl

end KummerSequenceCurves

/-! ### 2. Level Transitions and Identification with `Pic⁰(X)[p^n]` -/

section PicardTorsionBridge

/-- The `p`-th power transition morphism `μ_{p^(n+1)} ⟶ μ_{p^n}` on the small étale site of `X`.
-/
def smallEtaleMuPowTransition (X : Scheme.{u}) (p n : ℕ) :
    X.smallEtaleMu (p ^ (n + 1)) ⟶ X.smallEtaleMu (p ^ n) where
  hom :=
    { app U := AddCommGrpCat.ofHom (rootsOfUnityPowHom Γ(U.unop.left, ⊤) p n)
      naturality {U V} f := by
        ext a
        let a' : Additive (rootsOfUnity (p ^ (n + 1)) Γ(U.unop.left, ⊤)) := a
        apply Additive.toMul.injective
        apply Subtype.ext
        exact (map_pow (Units.map f.unop.left.appTop.hom.toMonoidHom) a'.toMul.val p).symm }

/-- On sections over `U`, `smallEtaleMuPowTransition X p n` raises a `p^(n+1)`-th root of unity to
its `p`-th power. -/
@[simp]
theorem smallEtaleMuPowTransition_app_apply (X : Scheme.{u}) (p n : ℕ) (U : X.Etale)
    (u : Additive (rootsOfUnity (p ^ (n + 1)) Γ(U.left, ⊤))) :
    (smallEtaleMuPowTransition X p n).hom.app (op U) u =
      rootsOfUnityPowHom Γ(U.left, ⊤) p n u := by rfl

/-- Sheaf-level compatibility of `μ_{p^(n+1)} → μ_{p^n}` with `μ_{p^k} ↪ 𝔾_m` and `(-)^p`. -/
@[reassoc]
theorem smallEtaleMuPowTransition_comp_muToGm (X : Scheme.{u}) (p n : ℕ) :
    smallEtaleMuPowTransition X p n ≫ X.smallEtaleMuToGm (p ^ n) =
      X.smallEtaleMuToGm (p ^ (n + 1)) ≫ X.smallEtalePowHom p := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext a
  let a' : Additive (rootsOfUnity (p ^ (n + 1)) Γ(U.unop.left, ⊤)) := a
  let b' : Additive (rootsOfUnity (p ^ n) Γ(U.unop.left, ⊤)) :=
    rootsOfUnityPowHom Γ(U.unop.left, ⊤) p n a'
  change (X.smallEtaleMuToGm (p ^ n)).hom.app U b' =
    (X.smallEtalePowHom p).hom.app U ((X.smallEtaleMuToGm (p ^ (n + 1))).hom.app U a')
  rw [X.smallEtaleMuToGm_app_apply (p ^ n) U.unop b',
    X.smallEtaleMuToGm_app_apply (p ^ (n + 1)) U.unop a',
    X.smallEtalePowHom_app_apply p U.unop]
  rfl

/-- Cohomological transition homomorphism `H¹(X_ét, μ_{p^(n+1)}) →+ H¹(X_ét, μ_{p^n})`. -/
def kummerH1MuTransition (X : Scheme.{u}) (p n : ℕ) :
    EtaleH1Mu p X (n + 1) →+ EtaleH1Mu p X n :=
  ((Sheaf.functorH X.smallEtaleTopology 1).map (smallEtaleMuPowTransition X p n) :
    etaleH1MuObj p X (n + 1) ⟶ etaleH1MuObj p X n).hom

/-- Every element of `H^q(X_ét, μ_m)` is annihilated by `m`. -/
theorem nsmul_smallEtaleMu_H_eq_zero (X : Scheme.{u}) (m q : ℕ) (x : (X.smallEtaleMu m).H q) :
    m • x = 0 := by
  have hm : (m • 𝟙 (X.smallEtaleMu m) : X.smallEtaleMu m ⟶ X.smallEtaleMu m) = 0 := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    ext a
    have happ : ∀ k : ℕ, (k • 𝟙 (X.smallEtaleMu m)).hom.app U a = k • a := by
      intro k
      induction k with
      | zero =>
        rw [zero_nsmul, zero_nsmul]
        rfl
      | succ j ih =>
        rw [succ_nsmul, succ_nsmul]
        change (j • 𝟙 (X.smallEtaleMu m)).hom.app U a + a = j • a + a
        rw [ih]
    exact (happ m).trans (nsmul_rootsOfUnity_eq_zero Γ(U.unop.left, ⊤) m a)
  have hmap : ∀ k : ℕ, Sheaf.H.map (k • 𝟙 (X.smallEtaleMu m)) q x = k • x := by
    intro k
    induction k with
    | zero =>
      rw [zero_nsmul, zero_nsmul]
      exact congrArg (fun f : (X.smallEtaleMu m).H q →+ (X.smallEtaleMu m).H q ↦ f x)
        ((Sheaf.functorH X.smallEtaleTopology q).map_zero _ _ |> congrArg AddCommGrpCat.Hom.hom)
    | succ j ih =>
      rw [succ_nsmul, succ_nsmul, Sheaf.H.map_add_apply, ih, Sheaf.H.map_id_apply]
  rw [← hmap m, hm]
  exact congrArg (fun f : (X.smallEtaleMu m).H q →+ (X.smallEtaleMu m).H q ↦ f x)
    ((Sheaf.functorH X.smallEtaleTopology q).map_zero _ _ |> congrArg AddCommGrpCat.Hom.hom)

/-- Level-`n` annihilation on `EtaleH1Mu p X n`. -/
theorem nsmul_etaleH1Mu_eq_zero (p : ℕ) (X : Scheme.{u}) (n : ℕ) (x : EtaleH1Mu p X n) :
    (p ^ n) • x = 0 :=
  nsmul_smallEtaleMu_H_eq_zero X (p ^ n) 1 x

/-- Transition compatibility between `kummerH1MuEquivGmTorsion` and `TauCeti.tateModuleTransition`.
-/
theorem kummerH1MuEquivGmTorsion_transition {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ)
    (x : EtaleH1Mu p X (n + 1)) :
    kummerH1MuEquivGmTorsion X hp n (kummerH1MuTransition X p n x) =
      tateModuleTransition p (EtaleH1Gm X) n
        (kummerH1MuEquivGmTorsion X hp (n + 1) x) := by
  apply Subtype.ext
  rw [coe_kummerH1MuEquivGmTorsion_apply, tateModuleTransition_apply,
    coe_kummerH1MuEquivGmTorsion_apply]
  let x' : (X.smallEtaleMu (p ^ (n + 1))).H.{u} 1 := x
  change Sheaf.H.map (X.smallEtaleMuToGm (p ^ n)) 1
      (Sheaf.H.map (smallEtaleMuPowTransition X p n) 1 x') =
    p • Sheaf.H.map (X.smallEtaleMuToGm (p ^ (n + 1))) 1 x'
  rw [← Sheaf.H.map_comp_apply, smallEtaleMuPowTransition_comp_muToGm, Sheaf.H.map_comp_apply,
    H_map_smallEtalePowHom_eq_nsmul]

/-- **Torsion classes in `Pic(X)` have degree `0`**: for a smooth proper geometrically connected
curve `X / L` over any field `L` and any positive integer `p > 0`, the inclusion
`Pic⁰(X) ↪ Pic(X)` induces a canonical isomorphism `Pic(X)[p^n] ≃+ Pic⁰(X)[p^n]`. -/
def picTorsionEquivPicZeroTorsion {L : Type u} [Field L] (X : Scheme.{u})
    [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : 0 < p) (n : ℕ) :
    TateModuleLevel p (Additive (LineBundleClass X)) n ≃+
      TateModuleLevel p (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))) n :=
  have hmem : ∀ a : Additive (LineBundleClass X),
      a ∈ AddSubgroup.torsionBy (Additive (LineBundleClass X)) ((p ^ n : ℕ) : ℤ) →
        a ∈ LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) := by
    intro a ha
    have : AlgebraicGeometry.IsIntegral X := isIntegral_of_smoothCurve L X
    have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
      isDiscreteValuationRing_stalk_of_smoothCurve L X
    have hcoh : Fact (∀ y : X, Order.coheight y ≤ 1) := fact_coheight_le_one_of_smoothCurve L X
    have : FiniteDimensional L (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
      finiteDimensional_cohomology_one_of_smoothCurve L X
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of L))
    rw [LineBundleClass.mem_picZeroOfHom_iff]
    have hpow : a.toMul ^ (p ^ n) = 1 := by
      have h0 : (p ^ n) • a = 0 := AddSubgroup.torsionBy.nsmul_iff.mp ha
      exact Additive.ofMul.injective (by simpa [ofMul_pow] using h0)
    have hdeg_pow_nat : ∀ k : ℕ, LineBundleClass.eulerDegree L (a.toMul ^ k) =
        (k : ℤ) * LineBundleClass.eulerDegree L a.toMul := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, LineBundleClass.eulerDegree_one, Nat.cast_zero, zero_mul]
      | succ j ih =>
        rw [pow_succ, LineBundleClass.eulerDegree_mul L hcoh.out, ih, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
    have hdeg_pow : ((p ^ n : ℕ) : ℤ) * LineBundleClass.eulerDegree L a.toMul = 0 := by
      rw [← hdeg_pow_nat (p ^ n), hpow, LineBundleClass.eulerDegree_one]
    have hpn_ne : ((p ^ n : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.pow_pos hp).ne'
    exact (mul_eq_zero.mp hdeg_pow).resolve_left hpn_ne
  { toFun x := ⟨⟨x.1, hmem x.1 x.2⟩, by
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      apply Subtype.ext
      exact AddSubgroup.torsionBy.nsmul_iff.mp x.2⟩
    invFun y := ⟨y.1.1, by
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp y.2)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl }

/-- Transition compatibility of `picTorsionEquivPicZeroTorsion`. -/
theorem picTorsionEquivPicZeroTorsion_transition {L : Type u} [Field L] (X : Scheme.{u})
    [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : 0 < p) (n : ℕ)
    (x : TateModuleLevel p (Additive (LineBundleClass X)) (n + 1)) :
    picTorsionEquivPicZeroTorsion (L := L) X hp n (tateModuleTransition p _ n x) =
      tateModuleTransition p _ n (picTorsionEquivPicZeroTorsion (L := L) X hp (n + 1) x) := by
  apply Subtype.ext
  apply Subtype.ext
  simp [picTorsionEquivPicZeroTorsion, tateModuleTransition_apply]

/-- **Finite-level Kummer–Picard isomorphism `H¹(X_ét, μ_{p^n}) ≃+ Pic⁰(X)[p^n]`**: given the
Hilbert 90 identification `h90 : H¹(X_ét, 𝔾_m) ≃+ Pic(X)`, identifies `H¹(X_ét, μ_{p^n})`
canonically with the `p^n`-torsion of `Pic⁰(X)`. -/
def kummerH1MuEquivPicZeroTorsion {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X)) (n : ℕ) :
    EtaleH1Mu p X n ≃+
      TateModuleLevel p (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))) n :=
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, Nat.cast_zero] at hp
    exact hp rfl
  ((kummerH1MuEquivGmTorsion X hp n).trans (tateModuleLevelEquivOfAddEquiv p n h90)).trans
    (picTorsionEquivPicZeroTorsion (L := L) X hp_pos n)

/-- Transition compatibility of `kummerH1MuEquivPicZeroTorsion` with `tateModuleTransition`. -/
theorem kummerH1MuEquivPicZeroTorsion_transition {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X)) (n : ℕ)
    (x : EtaleH1Mu p X (n + 1)) :
    kummerH1MuEquivPicZeroTorsion X hp h90 n (kummerH1MuTransition X p n x) =
      tateModuleTransition p _ n (kummerH1MuEquivPicZeroTorsion X hp h90 (n + 1) x) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [kummerH1MuEquivPicZeroTorsion, AddEquiv.trans_apply, picTorsionEquivPicZeroTorsion,
    AddEquiv.coe_mk, Equiv.coe_fn_mk, coe_tateModuleLevelEquivOfAddEquiv,
    tateModuleTransition_apply, AddSubgroup.coe_nsmul, kummerH1MuEquivGmTorsion_transition,
    map_nsmul]

/-- Identification of `H¹(X_ét, μ_{p^n})` with the `p^n`-torsion of the relative degree-zero
Picard functor `Pic⁰_{X/L}(Spec L)`. -/
def kummerH1MuEquivRelativePicZeroTorsion {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] {p : ℕ} (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X)) (n : ℕ) :
    EtaleH1Mu p X n ≃+
      TateModuleLevel p
        (Additive ((relativePicardDegreeZeroFunctor (X ↘ Spec (.of L))).obj
          (Opposite.op (Over.mk (𝟙 (Spec (.of L))))))) n :=
  (kummerH1MuEquivPicZeroTorsion X hp h90 n).trans
    (tateModuleLevelEquivOfAddEquiv p n
      (relativePicardDegreeZeroSpecAddEquiv (K := L) (X := X)).symm)

end PicardTorsionBridge

/-! ### 3. Inverse Limit `H¹(X_ét, ℤ_p(1)) ≃ₗ[ℤ_p] T_p(J(X))` and Galois Equivariance -/

section InverseLimitTateModule

/-- Subgroup of compatible families `(x_n) ∈ ∏_n H¹(X_ét, μ_{p^n})` satisfying
`kummerH1MuTransition X p n (x_{n+1}) = x_n`. -/
abbrev etaleH1ZpTwistSubgroup (p : ℕ) (X : Scheme.{u}) :
    AddSubgroup (∀ n : ℕ, EtaleH1Mu p X n) :=
  zpInvLimitSubgroup (EtaleH1Mu p X) (kummerH1MuTransition X p)

/-- **Continuous `p`-adic twisted étale cohomology `H¹(X_ét, ℤ_p(1)) = lim_n H¹(X_ét, μ_{p^n})`**.
-/
abbrev EtaleH1ZpTwist (p : ℕ) (X : Scheme.{u}) : Type u :=
  etaleH1ZpTwistSubgroup p X

namespace EtaleH1ZpTwist

/-- Level-`n` projection `H¹(X_ét, ℤ_p(1)) →+ H¹(X_ét, μ_{p^n})`. -/
def proj (p : ℕ) (X : Scheme.{u}) (n : ℕ) :
    EtaleH1ZpTwist p X →+ EtaleH1Mu p X n :=
  zpInvLimitProj (EtaleH1Mu p X) (kummerH1MuTransition X p) n

/-- Transition compatibility of `EtaleH1ZpTwist.proj`. -/
@[simp]
theorem proj_succ {p : ℕ} {X : Scheme.{u}} (x : EtaleH1ZpTwist p X) (n : ℕ) :
    kummerH1MuTransition X p n (proj p X (n + 1) x) = proj p X n x :=
  x.2 n

/-- Extensionality for `EtaleH1ZpTwist p X` via its finite-level projections. -/
@[ext]
theorem ext {p : ℕ} {X : Scheme.{u}} {x y : EtaleH1ZpTwist p X}
    (h : ∀ n : ℕ, proj p X n x = proj p X n y) : x = y :=
  zpInvLimitExt (EtaleH1Mu p X) h

/-- Constructor from a compatible family of classes in `H¹(X_ét, μ_{p^n})`. -/
def mk {p : ℕ} {X : Scheme.{u}} (x : ∀ n : ℕ, EtaleH1Mu p X n)
    (hx : ∀ n : ℕ, kummerH1MuTransition X p n (x (n + 1)) = x n) :
    EtaleH1ZpTwist p X :=
  zpInvLimitMk (EtaleH1Mu p X) x hx

@[simp]
theorem proj_mk {p : ℕ} {X : Scheme.{u}} (x : ∀ n : ℕ, EtaleH1Mu p X n)
    (hx : ∀ n : ℕ, kummerH1MuTransition X p n (x (n + 1)) = x n) (n : ℕ) :
    proj p X n (mk x hx) = x n := by rfl

/-- Universal lift into `H¹(X_ét, ℤ_p(1))` from a compatible family of additive homomorphisms. -/
def lift {p : ℕ} {X : Scheme.{u}} {B : Type*} [AddCommGroup B]
    (f : ∀ n : ℕ, B →+ EtaleH1Mu p X n)
    (hf : ∀ n : ℕ, (kummerH1MuTransition X p n).comp (f (n + 1)) = f n) :
    B →+ EtaleH1ZpTwist p X :=
  zpInvLimitLift (EtaleH1Mu p X) f hf

@[simp]
theorem proj_lift {p : ℕ} {X : Scheme.{u}} {B : Type*} [AddCommGroup B]
    (f : ∀ n : ℕ, B →+ EtaleH1Mu p X n)
    (hf : ∀ n : ℕ, (kummerH1MuTransition X p n).comp (f (n + 1)) = f n) (n : ℕ) (b : B) :
    proj p X n (lift f hf b) = f n b := by rfl

/-- Canonical `ℤ_[p]`-scalar multiplication on `H¹(X_ét, ℤ_p(1))`, acting at level `n` through
reduction `PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)`. -/
instance instSMulPadicInt (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) :
    SMul ℤ_[p] (EtaleH1ZpTwist p X) :=
  zpInvLimitSMul (EtaleH1Mu p X) (kummerH1MuTransition X p) (nsmul_etaleH1Mu_eq_zero p X)

@[simp]
theorem proj_smul {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (r : ℤ_[p]) (x : EtaleH1ZpTwist p X)
    (n : ℕ) :
    proj p X n (r • x) = (PadicInt.toZModPow n r).val • proj p X n x := by rfl

/-- Canonical `ℤ_[p]`-module structure on `H¹(X_ét, ℤ_p(1))`. -/
instance instModulePadicInt (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) :
    Module ℤ_[p] (EtaleH1ZpTwist p X) :=
  zpInvLimitModule (EtaleH1Mu p X) (kummerH1MuTransition X p) (nsmul_etaleH1Mu_eq_zero p X)

end EtaleH1ZpTwist

/-- **Kummer inverse-limit isomorphism `H¹(X_ét, ℤ_p(1)) ≃ₗ[ℤ_p] T_p(H¹(X_ét, 𝔾_m))`**:
unconditional `ℤ_[p]`-linear equivalence for any smooth proper geometrically connected curve
`X / L` over an algebraically closed field `L` with `(p : L) ≠ 0`. -/
def kummerZpTwistEquivGmTateModule {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0) :
    EtaleH1ZpTwist p X ≃ₗ[ℤ_[p]] TateModule p (EtaleH1Gm X) :=
  zpInvLimitEquivTateModule (EtaleH1Mu p X) (kummerH1MuTransition X p)
    (nsmul_etaleH1Mu_eq_zero p X)
    (kummerH1MuEquivGmTorsion X hp) (kummerH1MuEquivGmTorsion_transition X hp)

/-- Level-`n` projection formula for `kummerZpTwistEquivGmTateModule`. -/
@[simp]
theorem proj_kummerZpTwistEquivGmTateModule {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (x : EtaleH1ZpTwist p X) (n : ℕ) :
    TateModule.proj n (kummerZpTwistEquivGmTateModule X p hp x) =
      kummerH1MuEquivGmTorsion X hp n (EtaleH1ZpTwist.proj p X n x) :=
  proj_zpInvLimitEquivTateModule (EtaleH1Mu p X) (kummerH1MuTransition X p)
    (nsmul_etaleH1Mu_eq_zero p X)
    (kummerH1MuEquivGmTorsion X hp) (kummerH1MuEquivGmTorsion_transition X hp) x n

/-- Canonical `ℤ_[p]`-linear isomorphism `T_p(Pic(X)) ≃ₗ[ℤ_p] T_p(Pic⁰(X))` for any smooth proper
geometrically connected curve `X / L` over any field `L` and prime `p`. -/
def picTateModuleEquivPicZeroTateModule {L : Type u} [Field L] (X : Scheme.{u})
    [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] :
    TateModule p (Additive (LineBundleClass X)) ≃ₗ[ℤ_[p]]
      TateModule p (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))) :=
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let toAdd : TateModule p (Additive (LineBundleClass X)) →+
      TateModule p (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))) :=
    TateModule.lift (fun n ↦ (picTorsionEquivPicZeroTorsion (L := L) X hp_pos n).toAddMonoidHom.comp
      (TateModule.proj n)) fun n ↦
      AddMonoidHom.ext fun x ↦
        (picTorsionEquivPicZeroTorsion_transition (L := L) X hp_pos n _).symm.trans
          (congrArg (picTorsionEquivPicZeroTorsion (L := L) X hp_pos n) (TateModule.proj_succ x n))
  let invAdd : TateModule p (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))) →+
      TateModule p (Additive (LineBundleClass X)) :=
    TateModule.map (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))).subtype
  { toFun := toAdd
    invFun := invAdd
    map_add' := toAdd.map_add
    map_smul' r x := by
      apply TateModule.ext
      intro n
      apply Subtype.ext
      apply Subtype.ext
      have h1 : TateModule.proj n (toAdd (r • x)) =
          picTorsionEquivPicZeroTorsion (L := L) X hp_pos n (TateModule.proj n (r • x)) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) (r • x)
      have h2 : TateModule.proj n (toAdd x) =
          picTorsionEquivPicZeroTorsion (L := L) X hp_pos n (TateModule.proj n x) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) x
      rw [RingHom.id_apply, h1, TateModule.proj_smul, TateModule.proj_smul, h2,
        tateModuleLevel_coe_zmod_smul, AddSubgroup.coe_nsmul]
      simp only [picTorsionEquivPicZeroTorsion, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        tateModuleLevel_coe_zmod_smul]
    left_inv x := TateModule.ext fun n ↦ Subtype.ext <| by
      have h1 : TateModule.proj n (toAdd x) =
          picTorsionEquivPicZeroTorsion (L := L) X hp_pos n (TateModule.proj n x) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) x
      change (TateModule.proj n (TateModule.map (p := p)
        (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))).subtype (toAdd x))).1 = _
      rw [TateModule.proj_map, TateModule.levelMap_apply, h1]
      rfl
    right_inv y := TateModule.ext fun n ↦ Subtype.ext <| Subtype.ext <| by
      have h1 : TateModule.proj n (toAdd (invAdd y)) =
          picTorsionEquivPicZeroTorsion (L := L) X hp_pos n (TateModule.proj n (invAdd y)) :=
        DFunLike.congr_fun (TateModule.proj_lift _ _ n) (invAdd y)
      rw [h1]
      change (TateModule.proj n (TateModule.map (p := p)
        (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))).subtype y)).1 = _
      rw [TateModule.proj_map, TateModule.levelMap_apply]
      rfl }

/-- **Kummer–Picard inverse-limit isomorphism `H¹(X_ét, ℤ_p(1)) ≃ₗ[ℤ_p] T_p(Pic⁰(X))`**:
combines `kummerZpTwistEquivGmTateModule`, Hilbert 90 `h90 : H¹(X_ét, 𝔾_m) ≃+ Pic(X)`, and
`picTateModuleEquivPicZeroTateModule`. -/
def kummerZpTwistEquivPicZeroTateModule {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X)) :
    EtaleH1ZpTwist p X ≃ₗ[ℤ_[p]]
      TateModule p (LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))) :=
  ((kummerZpTwistEquivGmTateModule X p hp).trans (TateModule.mapLinearEquiv (p := p) h90)).trans
    (picTateModuleEquivPicZeroTateModule X p)

/-- **Kummer–Jacobian inverse-limit isomorphism `H¹(X_ét, ℤ_p(1)) ≃ₗ[ℤ_p] T_p(J(X))`**:
for any abelian group `J` representing `Pic⁰(X)` via `eJ : Pic⁰(X) ≃+ J`. -/
def kummerZpTwistEquivJacobianTateModule {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X))
    {J : Type*} [AddCommGroup J]
    (eJ : LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) ≃+ J) :
    EtaleH1ZpTwist p X ≃ₗ[ℤ_[p]] TateModule p J :=
  (kummerZpTwistEquivPicZeroTateModule X p hp h90).trans (TateModule.mapLinearEquiv (p := p) eJ)

/-- Level-`n` characterization of `kummerZpTwistEquivJacobianTateModule`. -/
theorem coe_proj_kummerZpTwistEquivJacobianTateModule {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X))
    {J : Type*} [AddCommGroup J]
    (eJ : LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) ≃+ J)
    (x : EtaleH1ZpTwist p X) (n : ℕ) :
    (TateModule.proj n (kummerZpTwistEquivJacobianTateModule X p hp h90 eJ x) : J) =
      eJ (kummerH1MuEquivPicZeroTorsion X hp h90 n (EtaleH1ZpTwist.proj p X n x)).1 := by
  simp only [kummerZpTwistEquivJacobianTateModule, kummerZpTwistEquivPicZeroTateModule,
    LinearEquiv.trans_apply, TateModule.mapLinearEquiv_apply, TateModule.proj_map,
    TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom]
  congr 1
  apply Subtype.ext
  have h1 :
      TateModule.proj n (picTateModuleEquivPicZeroTateModule X p
        (TateModule.map (p := p) h90.toAddMonoidHom (kummerZpTwistEquivGmTateModule X p hp x))) =
      picTorsionEquivPicZeroTorsion (L := L) X (Fact.out : p.Prime).pos n
        (TateModule.proj n (TateModule.map (p := p) h90.toAddMonoidHom
          (kummerZpTwistEquivGmTateModule X p hp x))) :=
    DFunLike.congr_fun (TateModule.proj_lift _ _ n) _
  rw [h1]
  simp only [picTorsionEquivPicZeroTorsion, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    TateModule.proj_map, TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom,
    proj_kummerZpTwistEquivGmTateModule, kummerH1MuEquivPicZeroTorsion, AddEquiv.trans_apply,
    coe_tateModuleLevelEquivOfAddEquiv]

/-- **Galois / group equivariance of `kummerZpTwistEquivJacobianTateModule`**: if a group `G`
acts on `H¹(X_ét, ℤ_p(1))` and on `J` compatibly with `kummerH1MuEquivPicZeroTorsion` and `eJ`
at every finite level `p^n`, then `kummerZpTwistEquivJacobianTateModule` intertwines the two
`ℤ_[p]`-linear `G`-representations. -/
theorem kummerZpTwistEquivJacobianTateModule_equivariant {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X))
    {J : Type*} [AddCommGroup J]
    (eJ : LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) ≃+ J)
    {G : Type*} [Group G]
    (ρ_et : Representation ℤ_[p] G (EtaleH1ZpTwist p X))
    (actJ : G →* AddMonoid.End J)
    (hcompat : ∀ (g : G) (x : EtaleH1ZpTwist p X) (n : ℕ),
      eJ (kummerH1MuEquivPicZeroTorsion X hp h90 n (EtaleH1ZpTwist.proj p X n (ρ_et g x))).1 =
        actJ g (eJ (kummerH1MuEquivPicZeroTorsion X hp h90 n (EtaleH1ZpTwist.proj p X n x)).1))
    (g : G) (x : EtaleH1ZpTwist p X) :
    kummerZpTwistEquivJacobianTateModule X p hp h90 eJ (ρ_et g x) =
      TateModule.mapLinearMap (p := p) (actJ g)
        (kummerZpTwistEquivJacobianTateModule X p hp h90 eJ x) := by
  apply TateModule.ext
  intro n
  apply Subtype.ext
  let φ : J →+ J := actJ g
  change (TateModule.proj n (kummerZpTwistEquivJacobianTateModule X p hp h90 eJ (ρ_et g x)) : J) =
    (TateModule.proj n (TateModule.mapLinearMap (p := p) φ
      (kummerZpTwistEquivJacobianTateModule X p hp h90 eJ x)) : J)
  rw [coe_proj_kummerZpTwistEquivJacobianTateModule, TateModule.mapLinearMap_apply,
    TateModule.proj_map, TateModule.levelMap_apply,
    coe_proj_kummerZpTwistEquivJacobianTateModule]
  exact hcompat g x n

end InverseLimitTateModule

/-! ### 4. Contravariant/Covariant Compatibility with Finite Morphisms & Curve Correspondences -/

section MorphismsAndCorrespondences

/-- Covariant sheaf morphism `μ_{m, Y_ét} ⟶ f_{*,ét} μ_{m, X_ét}` induced by `f : X ⟶ Y` on
roots of unity. -/
def smallEtaleMuPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y) (m : ℕ) :
    Y.smallEtaleMu m ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj (X.smallEtaleMu m) where
  hom :=
    { app U := AddCommGrpCat.ofHom
        (restrictRootsOfUnity (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom m).toAdditive
      naturality {U V} φ := by
        ext a
        let a' : Additive (rootsOfUnity m Γ(U.unop.left, ⊤)) := a
        apply Additive.toMul.injective
        apply Subtype.ext
        apply Units.ext
        exact congr($(f.smallEtaleStructureSheafPushforwardHom.hom.naturality φ) a'.toMul.val.val) }

/-- Adjoint pullback morphism `f^*_ét μ_{m, Y_ét} ⟶ μ_{m, X_ét}`. -/
def smallEtaleMuPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (m : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (Y.smallEtaleMu m) ⟶ X.smallEtaleMu m :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv (Y.smallEtaleMu m)
    (X.smallEtaleMu m)).symm (smallEtaleMuPushforwardHom f m)

/-- Contravariant étale cohomology pullback `H^q(Y_ét, μ_m) →+ H^q(X_ét, μ_m)` along `f : X ⟶ Y`.
-/
def smallEtaleMuCohomologyMap {X Y : Scheme.{u}} (f : X ⟶ Y) (m q : ℕ) :
    (Y.smallEtaleMu m).H.{u} q →+ (X.smallEtaleMu m).H.{u} q :=
  (Sheaf.H.map (smallEtaleMuPullbackHom f m) q).comp
    (f.smallEtaleCohomologyPullback (Y.smallEtaleMu m) q)

/-- Naturality of `smallEtaleMuPushforwardHom` with the inclusion `μ_m ↪ 𝔾_m`. -/
private lemma smallEtaleMuPushforwardHom_comp_muToGm {X Y : Scheme.{u}} (f : X ⟶ Y) (m : ℕ) :
    Y.smallEtaleMuToGm m ≫ f.smallEtaleGmPushforwardHom =
      smallEtaleMuPushforwardHom f m ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map (X.smallEtaleMuToGm m) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext a
  let a' : Additive (rootsOfUnity m Γ(U.unop.left, ⊤)) := a
  have h1 := Y.smallEtaleMuToGm_app_apply m U.unop a'
  have h2 := f.smallEtaleGmPushforwardHom_app_apply U.unop (Additive.ofMul a'.toMul.1)
  have h3 := X.smallEtaleMuToGm_app_apply m ((f.smallEtaleBaseChange).obj U.unop)
    ((smallEtaleMuPushforwardHom f m).hom.app U a')
  refine (congrArg (f.smallEtaleGmPushforwardHom.hom.app U) h1).trans
    (h2.trans (Eq.trans ?_ h3.symm))
  apply Additive.toMul.injective
  apply Units.ext
  rfl

/-- Naturality of `smallEtaleMuPullbackHom` with the inclusion `μ_m ↪ 𝔾_m`. -/
private lemma smallEtaleMuPullbackHom_comp_muToGm {X Y : Scheme.{u}} (f : X ⟶ Y) (m : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (Y.smallEtaleMuToGm m) ≫
        f.smallEtaleGmPullbackHom =
      smallEtaleMuPullbackHom f m ≫ X.smallEtaleMuToGm m := by
  let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}
  apply (adj.homEquiv (Y.smallEtaleMu m) X.smallEtaleGm).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  have hL : adj.homEquiv Y.smallEtaleGm X.smallEtaleGm f.smallEtaleGmPullbackHom =
      f.smallEtaleGmPushforwardHom := Equiv.apply_symm_apply _ _
  have hR : adj.homEquiv (Y.smallEtaleMu m) (X.smallEtaleMu m) (smallEtaleMuPullbackHom f m) =
      smallEtaleMuPushforwardHom f m := Equiv.apply_symm_apply _ _
  rw [hL, hR]
  exact smallEtaleMuPushforwardHom_comp_muToGm f m

/-- Naturality of `smallEtaleMuCohomologyMap` with `μ_m ↪ 𝔾_m` on étale cohomology. -/
theorem smallEtaleMuCohomologyMap_comp_muToGm {X Y : Scheme.{u}} (f : X ⟶ Y) (m q : ℕ)
    (y : (Y.smallEtaleMu m).H.{u} q) :
    Sheaf.H.map (X.smallEtaleMuToGm m) q (smallEtaleMuCohomologyMap f m q y) =
      f.smallEtaleGmCohomologyMap q (Sheaf.H.map (Y.smallEtaleMuToGm m) q y) := by
  rw [smallEtaleMuCohomologyMap, AddMonoidHom.comp_apply,
    Scheme.Hom.smallEtaleGmCohomologyMap_apply,
    ← Sheaf.H.map_comp_apply, ← smallEtaleMuPullbackHom_comp_muToGm, Sheaf.H.map_comp_apply,
    f.smallEtaleCohomologyPullback_naturality]

/-- Naturality of `smallEtaleMuPushforwardHom` with the `p`-th power transition
`μ_{p^(n+1)} ⟶ μ_{p^n}`. -/
private lemma smallEtaleMuPushforwardHom_comp_transition {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p n : ℕ) :
    smallEtaleMuPowTransition Y p n ≫ smallEtaleMuPushforwardHom f (p ^ n) =
      smallEtaleMuPushforwardHom f (p ^ (n + 1)) ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map (smallEtaleMuPowTransition X p n) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext a
  let a' : Additive (rootsOfUnity (p ^ (n + 1)) Γ(U.unop.left, ⊤)) := a
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact map_pow (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom a'.toMul.val.val p

/-- Naturality of `smallEtaleMuPullbackHom` with `μ_{p^(n+1)} ⟶ μ_{p^n}`. -/
private lemma smallEtaleMuPullbackHom_comp_transition {X Y : Scheme.{u}} (f : X ⟶ Y) (p n : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (smallEtaleMuPowTransition Y p n) ≫
        smallEtaleMuPullbackHom f (p ^ n) =
      smallEtaleMuPullbackHom f (p ^ (n + 1)) ≫ smallEtaleMuPowTransition X p n := by
  let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}
  apply (adj.homEquiv (Y.smallEtaleMu (p ^ (n + 1))) (X.smallEtaleMu (p ^ n))).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  have h1 : adj.homEquiv (Y.smallEtaleMu (p ^ n)) (X.smallEtaleMu (p ^ n))
      (smallEtaleMuPullbackHom f (p ^ n)) = smallEtaleMuPushforwardHom f (p ^ n) :=
    Equiv.apply_symm_apply _ _
  have h2 : adj.homEquiv (Y.smallEtaleMu (p ^ (n + 1))) (X.smallEtaleMu (p ^ (n + 1)))
      (smallEtaleMuPullbackHom f (p ^ (n + 1))) = smallEtaleMuPushforwardHom f (p ^ (n + 1)) :=
    Equiv.apply_symm_apply _ _
  rw [h1, h2]
  exact smallEtaleMuPushforwardHom_comp_transition f p n

/-- Transition compatibility of `smallEtaleMuCohomologyMap` along `μ_{p^(n+1)} ⟶ μ_{p^n}`. -/
theorem smallEtaleMuCohomologyMap_comp_transition {X Y : Scheme.{u}} (f : X ⟶ Y) (p n : ℕ)
    (y : (Y.smallEtaleMu (p ^ (n + 1))).H.{u} 1) :
    Sheaf.H.map (smallEtaleMuPowTransition X p n) 1
        (smallEtaleMuCohomologyMap f (p ^ (n + 1)) 1 y) =
      smallEtaleMuCohomologyMap f (p ^ n) 1
        (Sheaf.H.map (smallEtaleMuPowTransition Y p n) 1 y) := by
  rw [smallEtaleMuCohomologyMap, smallEtaleMuCohomologyMap, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, ← Sheaf.H.map_comp_apply, ← smallEtaleMuPullbackHom_comp_transition,
    Sheaf.H.map_comp_apply, f.smallEtaleCohomologyPullback_naturality]

/-- Level-`n` `H¹` pullback `EtaleH1Mu p Y n →+ EtaleH1Mu p X n`. -/
def etaleH1MuPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (p n : ℕ) :
    EtaleH1Mu p Y n →+ EtaleH1Mu p X n :=
  (AddCommGrpCat.ofHom (smallEtaleMuCohomologyMap f (p ^ n) 1) :
    etaleH1MuObj p Y n ⟶ etaleH1MuObj p X n).hom

/-- `H¹` `𝔾_m`-pullback `EtaleH1Gm Y →+ EtaleH1Gm X`. -/
def etaleH1GmPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    EtaleH1Gm Y →+ EtaleH1Gm X :=
  (AddCommGrpCat.ofHom (f.smallEtaleGmCohomologyMap 1) :
    etaleH1GmObj Y ⟶ etaleH1GmObj X).hom

/-- Transition compatibility of `etaleH1MuPullback`. -/
theorem etaleH1MuPullback_comp_transition {X Y : Scheme.{u}} (f : X ⟶ Y) (p n : ℕ)
    (y : EtaleH1Mu p Y (n + 1)) :
    kummerH1MuTransition X p n (etaleH1MuPullback f p (n + 1) y) =
      etaleH1MuPullback f p n (kummerH1MuTransition Y p n y) :=
  smallEtaleMuCohomologyMap_comp_transition f p n y

/-- Kummer compatibility of `etaleH1MuPullback` with `etaleH1GmPullback`. -/
theorem etaleH1MuPullback_comp_muToGm {L : Type u} [Field L] [IsAlgClosed L]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of L))] [Scheme.Over Y (Spec (.of L))]
    [IsProper (X ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))]
    [IsProper (Y ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of L))]
    [GeometricallyConnected (Y ↘ Spec (.of L))]
    (f : X ⟶ Y) {p : ℕ} (hp : (p : L) ≠ 0) (n : ℕ) (y : EtaleH1Mu p Y n) :
    (kummerH1MuEquivGmTorsion X hp n (etaleH1MuPullback f p n y) : EtaleH1Gm X) =
      etaleH1GmPullback f (kummerH1MuEquivGmTorsion Y hp n y : EtaleH1Gm Y) :=
  smallEtaleMuCohomologyMap_comp_muToGm f (p ^ n) 1 y

/-- Contravariant `ℤ_[p]`-linear pullback `f^* : H¹(Y_ét, ℤ_p(1)) →ₗ[ℤ_p] H¹(X_ét, ℤ_p(1))`
induced by any morphism of schemes `f : X ⟶ Y`. -/
def etaleH1ZpTwistPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] :
    EtaleH1ZpTwist p Y →ₗ[ℤ_[p]] EtaleH1ZpTwist p X :=
  zpInvLimitMapLinear (EtaleH1Mu p Y) (EtaleH1Mu p X)
    (nsmul_etaleH1Mu_eq_zero p Y) (nsmul_etaleH1Mu_eq_zero p X)
    (etaleH1MuPullback f p) (etaleH1MuPullback_comp_transition f p)

/-- **Contravariant pullback compatibility of the Kummer inverse-limit isomorphism**:
for any morphism `f : X ⟶ Y` between smooth proper geometrically connected curves over an
algebraically closed field `L` with `(p : L) ≠ 0`, `kummerZpTwistEquivGmTateModule` intertwines
`etaleH1ZpTwistPullback f p` with `TateModule.mapLinearMap (etaleH1GmPullback f)`. -/
theorem kummerZpTwistEquivGmTateModule_pullback {L : Type u} [Field L] [IsAlgClosed L]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of L))] [Scheme.Over Y (Spec (.of L))]
    [IsProper (X ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))]
    [IsProper (Y ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of L))]
    [GeometricallyConnected (Y ↘ Spec (.of L))]
    (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0) (y : EtaleH1ZpTwist p Y) :
    kummerZpTwistEquivGmTateModule X p hp (etaleH1ZpTwistPullback f p y) =
      TateModule.mapLinearMap (p := p) (etaleH1GmPullback f)
        (kummerZpTwistEquivGmTateModule Y p hp y) :=
  zpInvLimitEquivTateModule_mapLinear (EtaleH1Mu p Y) (EtaleH1Mu p X)
    (nsmul_etaleH1Mu_eq_zero p Y) (nsmul_etaleH1Mu_eq_zero p X)
    (kummerH1MuEquivGmTorsion Y hp) (kummerH1MuEquivGmTorsion X hp)
    (kummerH1MuEquivGmTorsion_transition Y hp) (kummerH1MuEquivGmTorsion_transition X hp)
    (etaleH1MuPullback f p) (etaleH1MuPullback_comp_transition f p)
    (etaleH1GmPullback f) (etaleH1MuPullback_comp_muToGm f hp) y

/-- **Contravariant Jacobian pullback compatibility**: whenever Hilbert 90 identifications `h90X`,
`h90Y` and Jacobian models `eJX`, `eJY` match `f.smallEtaleGmCohomologyMap 1` with `fPullJ`,
`kummerZpTwistEquivJacobianTateModule` intertwines `etaleH1ZpTwistPullback f p` with
`TateModule.mapLinearMap fPullJ`. -/
theorem kummerZpTwistEquivJacobianTateModule_pullback {L : Type u} [Field L] [IsAlgClosed L]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of L))] [Scheme.Over Y (Spec (.of L))]
    [IsProper (X ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))]
    [IsProper (Y ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of L))]
    [GeometricallyConnected (Y ↘ Spec (.of L))]
    (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (h90X : EtaleH1Gm X ≃+ Additive (LineBundleClass X))
    (h90Y : EtaleH1Gm Y ≃+ Additive (LineBundleClass Y))
    {JX JY : Type*} [AddCommGroup JX] [AddCommGroup JY]
    (eJX : LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) ≃+ JX)
    (eJY : LineBundleClass.picZeroOfHom (Y ↘ Spec (.of L)) ≃+ JY)
    (fPullJ : JY →+ JX)
    (hcompat : ∀ (c : LineBundleClass.picZeroOfHom (Y ↘ Spec (.of L)))
      (hc : h90X (etaleH1GmPullback f (h90Y.symm c.1)) ∈
        LineBundleClass.picZeroOfHom (X ↘ Spec (.of L))),
      eJX ⟨h90X (etaleH1GmPullback f (h90Y.symm c.1)), hc⟩ = fPullJ (eJY c))
    (y : EtaleH1ZpTwist p Y) :
    kummerZpTwistEquivJacobianTateModule X p hp h90X eJX (etaleH1ZpTwistPullback f p y) =
      TateModule.mapLinearMap (p := p) fPullJ
        (kummerZpTwistEquivJacobianTateModule Y p hp h90Y eJY y) := by
  apply TateModule.ext
  intro n
  apply Subtype.ext
  rw [coe_proj_kummerZpTwistEquivJacobianTateModule, TateModule.mapLinearMap_apply,
    TateModule.proj_map, TateModule.levelMap_apply,
    coe_proj_kummerZpTwistEquivJacobianTateModule]
  let cY := (kummerH1MuEquivPicZeroTorsion Y hp h90Y n (EtaleH1ZpTwist.proj p Y n y)).1
  have hcX_val :
      ((kummerH1MuEquivPicZeroTorsion X hp h90X n
          (EtaleH1ZpTwist.proj p X n (etaleH1ZpTwistPullback f p y))).1 :
        Additive (LineBundleClass X)) =
      h90X (etaleH1GmPullback f (h90Y.symm cY.1)) := by
    have hpull := congrArg (fun z : TateModule p (EtaleH1Gm X) ↦ (TateModule.proj n z).1)
      (kummerZpTwistEquivGmTateModule_pullback f p hp y)
    rw [proj_kummerZpTwistEquivGmTateModule, TateModule.mapLinearMap_apply, TateModule.proj_map,
      TateModule.levelMap_apply, proj_kummerZpTwistEquivGmTateModule] at hpull
    have hcY_eq : (cY : Additive (LineBundleClass Y)) =
        h90Y (kummerH1MuEquivGmTorsion Y hp n (EtaleH1ZpTwist.proj p Y n y)).1 := by
      simp only [cY, kummerH1MuEquivPicZeroTorsion, AddEquiv.trans_apply,
        picTorsionEquivPicZeroTorsion, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        coe_tateModuleLevelEquivOfAddEquiv]
    have hcX_eq :
        ((kummerH1MuEquivPicZeroTorsion X hp h90X n
            (EtaleH1ZpTwist.proj p X n (etaleH1ZpTwistPullback f p y))).1 :
          Additive (LineBundleClass X)) =
        h90X (kummerH1MuEquivGmTorsion X hp n
          (EtaleH1ZpTwist.proj p X n (etaleH1ZpTwistPullback f p y))).1 := by
      simp only [kummerH1MuEquivPicZeroTorsion, AddEquiv.trans_apply,
        picTorsionEquivPicZeroTorsion, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        coe_tateModuleLevelEquivOfAddEquiv]
    rw [hcX_eq, hcY_eq, h90Y.symm_apply_apply]
    exact congrArg h90X hpull
  have hcX_mem : h90X (etaleH1GmPullback f (h90Y.symm cY.1)) ∈
      LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) :=
    hcX_val ▸ (kummerH1MuEquivPicZeroTorsion X hp h90X n
      (EtaleH1ZpTwist.proj p X n (etaleH1ZpTwistPullback f p y))).1.2
  have hsub :
      (kummerH1MuEquivPicZeroTorsion X hp h90X n
          (EtaleH1ZpTwist.proj p X n (etaleH1ZpTwistPullback f p y))).1 =
        ⟨h90X (etaleH1GmPullback f (h90Y.symm cY.1)), hcX_mem⟩ :=
    Subtype.ext hcX_val
  rw [hsub]
  exact hcompat cY hcX_mem

/-- **Curve Correspondence Package on $T_p(J(X))$ and $H^1_{\text{ét}}(X, \mathbb{Z}_p(1))$**:
bundles a correspondence `(W, π₁, π₂ : W ⟶ X)` of degree `d` together with the Kummer-Jacobian
identifications on `W` and `X`, contravariant pullbacks `π₁^*, π₂^*` on `T_p(J)`, and covariant
Albanese/norm pushforward `π_{1,*} : T_p(J(W)) →ₗ[ℤ_p] T_p(J(X))` satisfying the degree-`d`
projection law `π_{1,*} ∘ π₁^* = d • id`. -/
structure CurveCorrespondenceTate {L : Type u} [Field L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (W X : Scheme.{u}) [Scheme.Over W (Spec (.of L))] [Scheme.Over X (Spec (.of L))]
    [IsProper (W ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (W ↘ Spec (.of L))]
    [GeometricallyConnected (W ↘ Spec (.of L))]
    [IsProper (X ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))]
    (JW JX : Type*) [AddCommGroup JW] [AddCommGroup JX] where
  /-- First projection `π₁ : W ⟶ X`. -/
  π₁ : W ⟶ X
  /-- Second projection `π₂ : W ⟶ X`. -/
  π₂ : W ⟶ X
  /-- Degree of the finite morphism `π₁`. -/
  deg : ℕ
  /-- Hilbert 90 identification on `W`. -/
  h90W : EtaleH1Gm W ≃+ Additive (LineBundleClass W)
  /-- Hilbert 90 identification on `X`. -/
  h90X : EtaleH1Gm X ≃+ Additive (LineBundleClass X)
  /-- Jacobian identification on `W`. -/
  eJW : LineBundleClass.picZeroOfHom (W ↘ Spec (.of L)) ≃+ JW
  /-- Jacobian identification on `X`. -/
  eJX : LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) ≃+ JX
  /-- Contravariant Jacobian pullback `π₁^* : T_p(J(X)) →ₗ[ℤ_p] T_p(J(W))`. -/
  pull₁Tate : TateModule p JX →ₗ[ℤ_[p]] TateModule p JW
  /-- Contravariant Jacobian pullback `π₂^* : T_p(J(X)) →ₗ[ℤ_p] T_p(J(W))`. -/
  pull₂Tate : TateModule p JX →ₗ[ℤ_[p]] TateModule p JW
  /-- Covariant Albanese/norm pushforward `π_{1,*} : T_p(J(W)) →ₗ[ℤ_p] T_p(J(X))`. -/
  push₁Tate : TateModule p JW →ₗ[ℤ_[p]] TateModule p JX
  /-- Compatibility of `π₁^*` with the Kummer isomorphism. -/
  pull₁_compat : ∀ x : EtaleH1ZpTwist p X,
    kummerZpTwistEquivJacobianTateModule W p hp h90W eJW (etaleH1ZpTwistPullback π₁ p x) =
      pull₁Tate (kummerZpTwistEquivJacobianTateModule X p hp h90X eJX x)
  /-- Compatibility of `π₂^*` with the Kummer isomorphism. -/
  pull₂_compat : ∀ x : EtaleH1ZpTwist p X,
    kummerZpTwistEquivJacobianTateModule W p hp h90W eJW (etaleH1ZpTwistPullback π₂ p x) =
      pull₂Tate (kummerZpTwistEquivJacobianTateModule X p hp h90X eJX x)
  /-- Degree-`d` projection formula `π_{1,*} ∘ π₁^* = deg • id` on `T_p(J(X))`. -/
  push₁_pull₁ : push₁Tate.comp pull₁Tate = (deg : ℤ_[p]) • LinearMap.id

namespace CurveCorrespondenceTate

variable {L : Type u} [Field L] [IsAlgClosed L] {p : ℕ} [Fact p.Prime] {hp : (p : L) ≠ 0}
  {W X : Scheme.{u}} [Scheme.Over W (Spec (.of L))] [Scheme.Over X (Spec (.of L))]
  [IsProper (W ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (W ↘ Spec (.of L))]
  [GeometricallyConnected (W ↘ Spec (.of L))]
  [IsProper (X ↘ Spec (.of L))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
  [GeometricallyConnected (X ↘ Spec (.of L))]
  {JW JX : Type*} [AddCommGroup JW] [AddCommGroup JX]

/-- Induced covariant pushforward `π_{1,*} : H¹(W_ét, ℤ_p(1)) →ₗ[ℤ_p] H¹(X_ét, ℤ_p(1))`
transported along the Kummer–Jacobian isomorphism. -/
def etalePushforward (C : CurveCorrespondenceTate p hp W X JW JX) :
    EtaleH1ZpTwist p W →ₗ[ℤ_[p]] EtaleH1ZpTwist p X :=
  (kummerZpTwistEquivJacobianTateModule X p hp C.h90X C.eJX).symm.toLinearMap.comp
    (C.push₁Tate.comp (kummerZpTwistEquivJacobianTateModule W p hp C.h90W C.eJW).toLinearMap)

/-- Curve correspondence endomorphism `[Γ]^* = π_{1,*} ∘ π₂^*` on `H¹(X_ét, ℤ_p(1))`. -/
def correspondenceOnEtale (C : CurveCorrespondenceTate p hp W X JW JX) :
    Module.End ℤ_[p] (EtaleH1ZpTwist p X) :=
  C.etalePushforward.comp (etaleH1ZpTwistPullback C.π₂ p)

/-- Curve correspondence endomorphism `[Γ]^* = π_{1,*} ∘ π₂^*` on `T_p(J(X))`. -/
def correspondenceOnTate (C : CurveCorrespondenceTate p hp W X JW JX) :
    Module.End ℤ_[p] (TateModule p JX) :=
  C.push₁Tate.comp C.pull₂Tate

/-- **Covariant pushforward compatibility** of `kummerZpTwistEquivJacobianTateModule`. -/
theorem kummerZpTwistEquiv_pushforward_comm (C : CurveCorrespondenceTate p hp W X JW JX)
    (w : EtaleH1ZpTwist p W) :
    kummerZpTwistEquivJacobianTateModule X p hp C.h90X C.eJX (C.etalePushforward w) =
      C.push₁Tate (kummerZpTwistEquivJacobianTateModule W p hp C.h90W C.eJW w) := by
  simp [etalePushforward]

/-- **Curve correspondence compatibility** between `H¹(X_ét, ℤ_p(1))` and `T_p(J(X))`. -/
theorem kummerZpTwistEquiv_correspondence_comm (C : CurveCorrespondenceTate p hp W X JW JX)
    (x : EtaleH1ZpTwist p X) :
    kummerZpTwistEquivJacobianTateModule X p hp C.h90X C.eJX (C.correspondenceOnEtale x) =
      C.correspondenceOnTate (kummerZpTwistEquivJacobianTateModule X p hp C.h90X C.eJX x) := by
  rw [correspondenceOnEtale, LinearMap.comp_apply, kummerZpTwistEquiv_pushforward_comm,
    C.pull₂_compat]
  rfl

/-- **Degree-`d` projection formula on étale cohomology**: `π_{1,*} (π₁^* x) = deg • x` on
`H¹(X_ét, ℤ_p(1))`. -/
theorem etalePushforward_comp_pullback_eq_degree (C : CurveCorrespondenceTate p hp W X JW JX) :
    C.etalePushforward.comp (etaleH1ZpTwistPullback C.π₁ p) = (C.deg : ℤ_[p]) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (kummerZpTwistEquivJacobianTateModule X p hp C.h90X C.eJX).injective
  rw [LinearMap.comp_apply, kummerZpTwistEquiv_pushforward_comm, C.pull₁_compat,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  exact LinearMap.congr_fun C.push₁_pull₁
    (kummerZpTwistEquivJacobianTateModule X p hp C.h90X C.eJX x)

end CurveCorrespondenceTate

/-! ### 5. Concrete Elliptic-Curve `Pic⁰` / Jacobian Tate-Module Realization -/

section EllipticCurveBridge

/-- For any elliptic curve `W / L` over a field `L`, its projective model `W.projModel` has
canonical degree-zero Picard identification `Pic⁰(W.projModel) ≃+ W.toAffine.Point`. -/
def ellipticPicZeroEquivPoint {L : Type u} [Field L] [DecidableEq L]
    (W : WeierstrassCurve L) [W.IsElliptic] :
    LineBundleClass.picZeroOfHom (W.projModel ↘ Spec (.of L)) ≃+ W.toAffine.Point :=
  (relativePicardDegreeZeroSpecAddEquiv (K := L) (X := W.projModel)).symm.trans
    (WeierstrassCurve.pointAddEquivRelativePicardDegreeZero W).symm

/-- For any elliptic curve `W / L`, `T_p(Pic⁰(W.projModel)) ≃ₗ[ℤ_p] T_p(W(L))`. -/
def ellipticPicZeroTateEquiv {L : Type u} [Field L] [DecidableEq L]
    (W : WeierstrassCurve L) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    TateModule p (LineBundleClass.picZeroOfHom (W.projModel ↘ Spec (.of L))) ≃ₗ[ℤ_[p]]
      TateModule p W.toAffine.Point :=
  TateModule.mapLinearEquiv (p := p) (ellipticPicZeroEquivPoint W)

/-- Over an algebraically closed field `L` with `(p : L) ≠ 0`, `T_p(Pic⁰(W.projModel))` is a free
`ℤ_[p]`-module of exact rank `2` for every elliptic curve `W / L`. -/
theorem ellipticPicZeroTate_free_and_finrank {L : Type u} [Field L] [IsAlgClosed L]
    (W : WeierstrassCurve L) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0) :
    Module.Free ℤ_[p] (TateModule p (LineBundleClass.picZeroOfHom (W.projModel ↘ Spec (.of L)))) ∧
    Module.Finite ℤ_[p]
      (TateModule p (LineBundleClass.picZeroOfHom (W.projModel ↘ Spec (.of L)))) ∧
    Module.finrank ℤ_[p]
      (TateModule p (LineBundleClass.picZeroOfHom (W.projModel ↘ Spec (.of L)))) = 2 := by
  classical
  have : Module.Free ℤ_[p] (TateModule p W.toAffine.Point) := W.free_tateModule hp
  have : Module.Finite ℤ_[p] (TateModule p W.toAffine.Point) := W.finite_tateModule hp
  let e := ellipticPicZeroTateEquiv W p
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq]
  exact W.finrank_tateModule hp

end EllipticCurveBridge

end MorphismsAndCorrespondences

end PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
end
